module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineIwahori
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
import TauCeti.LinearAlgebra.RootSystem.Height
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Affine Simple Reflections, Iwahori Splitting, and Tits Axioms

Establishes the local structure of the Iwahori subgroup `I = D.iwahoriSubgroup F` relative to the
affine simple reflection lifts `n_a = D.affineSimpleRep F π a`:

1. **Root conjugacy and centrality of `U_{-θ}`**: every root is `W₀`-conjugate to a simple root,
   and `U_{-θ}` commutes with all negative root subgroups.
2. **Exact Iwahori root-subgroup criteria**: `x_γ(c) ∈ I ↔ c ∈ 𝒪[F]` for positive roots
   `γ` and `x_γ(c) ∈ I ↔ c ∈ maximalIdeal 𝒪[F]` for negative roots `γ`.
3. **Affine simple lifts and wall conjugation**: constructs `affineSimpleRep F π a ∈ N(F)`
   lifting each affine wall reflection `s_a`, proves
   `n_a x_{p_a}(π^{-k_a} c) n_a⁻¹ ∈ I ↔ c ∈ 𝔪`, rank-one exchange, Iwahori splitting `g = g' * u`,
   `(I n_a I)(I n I) ⊆ I (n_a n) I ∪ I n I`, and nondegeneracy `n_a I n_a⁻¹ ≠ I`.
-/

public section

open Multiplicative
open scoped ValuativeRel Pointwise
open TauCeti
open RootPairing.AffineCoxeter
open AlgebraicGeometry.Parahoric

namespace TauCeti.DynkinType.ChevalleyDatum

universe u v

/-! ### Part 1: Root Conjugacy and Centrality of `U_{-θ}` in `U⁻` -/

section RootConjugacy

variable {t : DynkinType} {ht : t.Valid}

/-- Every root `γ` is `W₀`-conjugate to some simple root `t.simpleIndex ht i`. -/
theorem exists_weylGroupToPerm_simpleIndex_eq (γ : Fin t.numRoots) :
    ∃ (w : (t.simplyConnectedRootDatum ht).weylGroup) (i : Fin t.rank),
      (t.simplyConnectedRootDatum ht).weylGroupToPerm w (t.simpleIndex ht i) = γ := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨j, hj, w, hw⟩ := TauCeti.exists_mem_support_weylGroupToPerm_eq b γ
  obtain ⟨i, hi⟩ := t.exists_simpleIndex_eq_of_mem_support (ht := ht) hj
  refine ⟨(scToRatWeylEquiv (ht := ht)).symm w, i, ?_⟩
  rw [← weylGroupToPerm_scToRatWeylEquiv (ht := ht), MulEquiv.apply_symm_apply, hi]
  exact hw

/-- The lowest root subgroup `U_{-θ}` commutes with every negative root subgroup `U_γ`. -/
theorem commute_rootSubgroup_negHighestRoot (D : ChevalleyDatum t ht)
    (A : Type v) [CommRing A] {γ : Fin t.numRoots}
    (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) (a b : A) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let P := t.rationalRootSystem ht
    let negθ := P.reflectionPerm (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot
    Commute (D.rootSubgroupPoints negθ A (ofAdd a)) (D.rootSubgroupPoints γ A (ofAdd b)) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let negθ := P.reflectionPerm rb.highestRoot rb.highestRoot
  have hθ_pos : 0 < rb.height rb.highestRoot := rb.isPos_iff.mp rb.isPos_highestRoot
  have hnegθ_ht : rb.height negθ = -rb.height rb.highestRoot := by
    rw [rb.height_reflectionPerm, P.pairingIn_same]; ring
  have hγ_ht : rb.height γ < 0 := by
    have hnot : ¬ rb.IsPos γ := (mem_negRoots P rb γ).mp hγ
    have hne := rb.height_ne_zero γ
    have hle : ¬ 0 < rb.height γ := fun h => hnot (rb.isPos_iff.mpr h)
    omega
  have hsum_ht :
      TauCeti.heightLinearMap P rb (P.root negθ + P.root γ) <
        (-(rb.height rb.highestRoot) : ℚ) := by
    rw [map_add, TauCeti.heightLinearMap_root, TauCeti.heightLinearMap_root,
      hnegθ_ht, Int.cast_neg]
    have hγq : (rb.height γ : ℚ) < 0 := by exact_mod_cast hγ_ht
    linarith
  have hnot_range : (t.simplyConnectedRootDatum ht).root negθ +
      (t.simplyConnectedRootDatum ht).root γ ∉
      Set.range (t.simplyConnectedRootDatum ht).root := by
    rintro ⟨δ, hδ⟩
    have hrat : P.root δ = P.root negθ + P.root γ := by
      ext k
      have hk : (t.simplyConnectedRootDatum ht).root δ k =
          (t.simplyConnectedRootDatum ht).root negθ k +
            (t.simplyConnectedRootDatum ht).root γ k := congrFun hδ k
      change (t.rationalRootSystem ht).root δ k =
        (t.rationalRootSystem ht).root negθ k + (t.rationalRootSystem ht).root γ k
      simp only [t.root_rationalRootSystem ht]
      exact_mod_cast hk
    have hδ_lo := rb.neg_height_highestRoot_le_height δ
    have hδ_q : (-(rb.height rb.highestRoot) : ℚ) ≤ rb.height δ := by exact_mod_cast hδ_lo
    have hval := congrArg (TauCeti.heightLinearMap P rb) hrat
    rw [TauCeti.heightLinearMap_root] at hval
    linarith
  have hne_zero : (t.simplyConnectedRootDatum ht).root negθ +
      (t.simplyConnectedRootDatum ht).root γ ≠ 0 := by
    intro h0
    have hrat : P.root negθ + P.root γ = 0 := by
      ext k
      have hk : ((t.simplyConnectedRootDatum ht).root negθ k +
          (t.simplyConnectedRootDatum ht).root γ k : ℤ) = 0 := congrFun h0 k
      change (t.rationalRootSystem ht).root negθ k + (t.rationalRootSystem ht).root γ k = 0
      simp only [t.root_rationalRootSystem ht]
      exact_mod_cast hk
    have hval := congrArg (TauCeti.heightLinearMap P rb) hrat
    rw [map_zero] at hval
    have hθq : (0 : ℚ) < rb.height rb.highestRoot := by exact_mod_cast hθ_pos
    linarith
  exact D.commute_rootSubgroup hnot_range hne_zero A a b

private theorem list_prod_map_eq_mul_erase_of_commute {α G : Type*} [DecidableEq α] [Group G]
    (f : α → G) {l : List α} (hl : l.Nodup) {a : α} (ha : a ∈ l)
    (hcomm : ∀ x ∈ l, Commute (f a) (f x)) :
    (l.map f).prod = f a * ((l.erase a).map f).prod := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    rw [List.nodup_cons] at hl
    by_cases hab : b = a
    · subst hab
      simp [List.erase_cons_head]
    · have ha' : a ∈ tl := by
        rcases List.mem_cons.mp ha with rfl | hmem
        · exact absurd rfl hab
        · exact hmem
      have hcomm' : ∀ x ∈ tl, Commute (f a) (f x) := fun x hx =>
        hcomm x (List.mem_cons_of_mem b hx)
      have hba : f b * f a = f a * f b := (hcomm b List.mem_cons_self).eq.symm
      rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hab),
        List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih hl.2 ha' hcomm',
        ← mul_assoc, hba, mul_assoc]

end RootConjugacy

/-! ### Part 2: Root Subgroup Iwahori Criterion, Affine Simple Lifts, and Tits Axioms -/

section AffineSimpleAndTitsAxioms

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Exact Iwahori membership criterion for positive root subgroups:
`x_γ(c) ∈ I ↔ c ∈ 𝒪[F]`. -/
theorem rootSubgroupPoints_mem_iwahoriSubgroup_iff_pos (F : Type u) [Field F] [ValuativeRel F]
    {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) (c : F) :
    D.rootSubgroupPoints γ F (ofAdd c) ∈ D.iwahoriSubgroup F ↔ c ∈ 𝒪[F] := by
  constructor
  · intro hmem
    obtain ⟨y, hy, hy_eq⟩ := (D.mem_iwahoriSubgroup_iff F _).mp hmem
    obtain ⟨uNeg, huNeg, _, s, uPos, huPos, rfl⟩ :=
      D.exists_iwahoriIntegral_factorization F ((D.mem_iwahoriIntegralSubgroup_iff F y).mpr hy)
    rw [map_mul, map_mul, D.integralPointsHom_torusPoints] at hy_eq
    have h1 : (1 : D.points F) * D.torusPoints F 1 * D.rootSubgroupPoints γ F (ofAdd c) =
        D.integralPointsHom F uNeg *
          D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)) *
          D.integralPointsHom F uPos := by
      rw [map_one, one_mul, one_mul, hy_eq]
    have hN2 : D.integralPointsHom F uNeg ∈ D.negativePoints F := by
      rw [D.integralPointsHom_def]
      exact D.map_negativePoints_le 𝒪[F].subtype (Subgroup.mem_map_of_mem _ huNeg)
    have hP1 : D.rootSubgroupPoints γ F (ofAdd c) ∈ D.positivePoints F :=
      D.positivePoints_le_iff.mp le_rfl γ hγ (ofAdd c)
    have hP2 : D.integralPointsHom F uPos ∈ D.positivePoints F := by
      rw [D.integralPointsHom_def]
      exact D.map_positivePoints_le 𝒪[F].subtype (Subgroup.mem_map_of_mem _ huPos)
    have hPosEq : D.rootSubgroupPoints γ F (ofAdd c) = D.integralPointsHom F uPos :=
      (D.bigCell_factorization_unique (one_mem _) hN2 hP1 hP2 h1).2.2
    obtain ⟨u, hu⟩ := (D.mem_positivePoints_iff_exists_prod 𝒪[F] D.sortedPosRoots
      D.sortedPosRoots_nodup (fun δ => D.mem_sortedPosRoots_iff δ) uPos).mp huPos
    classical
    let v : Fin t.numRoots → F := fun δ => if δ = γ then c else 0
    have hv_prod : (D.sortedPosRoots.map fun δ => D.rootSubgroupPoints δ F (ofAdd (v δ))).prod =
        D.rootSubgroupPoints γ F (ofAdd c) := by
      have hcomm : ∀ δ ∈ D.sortedPosRoots,
          Commute (D.rootSubgroupPoints γ F (ofAdd (v γ)))
            (D.rootSubgroupPoints δ F (ofAdd (v δ))) := by
        intro δ _
        by_cases hδ : δ = γ
        · subst hδ; exact Commute.refl _
        · simp [v, hδ, ofAdd_zero]
      rw [list_prod_map_eq_mul_erase_of_commute _ D.sortedPosRoots_nodup
        ((D.mem_sortedPosRoots_iff γ).mpr hγ) hcomm]
      have herase : ((D.sortedPosRoots.erase γ).map
          fun δ => D.rootSubgroupPoints δ F (ofAdd (v δ))).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hx
        have hne : δ ≠ γ := ((D.sortedPosRoots_nodup).mem_erase_iff.mp hδ).1
        simp [v, hne, ofAdd_zero]
      simp [v, herase]
    have hu_prod :
        (D.sortedPosRoots.map fun δ => D.rootSubgroupPoints δ F (ofAdd (u δ : F))).prod =
          D.integralPointsHom F uPos := by
      rw [← hu, map_list_prod, List.map_map]
      simp only [Function.comp_def, D.integralPointsHom_rootSubgroupPoints]
    have hpt := (D.list_prod_map_rootSubgroupPoints_pos_inj F D.sortedPosRoots_nodup
      (fun δ hδ => (D.mem_sortedPosRoots_iff δ).mp hδ)).mp
      (hv_prod.trans (hPosEq.trans hu_prod.symm))
      γ ((D.mem_sortedPosRoots_iff γ).mpr hγ)
    simp only [v, ↓reduceIte] at hpt
    rw [hpt]
    exact (u γ).2
  · intro hc
    exact D.rootSubgroupPoints_mem_iwahoriSubgroup_of_isPos F hγ ⟨c, hc⟩

/-- Exact Iwahori membership criterion for negative root subgroups:
`x_γ(c) ∈ I ↔ c ∈ maximalIdeal 𝒪[F]`. -/
theorem rootSubgroupPoints_mem_iwahoriSubgroup_iff_neg (F : Type u) [Field F] [ValuativeRel F]
    {γ : Fin t.numRoots}
    (hγ : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht)) (c : F) :
    D.rootSubgroupPoints γ F (ofAdd c) ∈ D.iwahoriSubgroup F ↔
      ∃ a : 𝒪[F], a ∈ IsLocalRing.maximalIdeal 𝒪[F] ∧ (a : F) = c := by
  constructor
  · intro hmem
    obtain ⟨y, hy, hy_eq⟩ := (D.mem_iwahoriSubgroup_iff F _).mp hmem
    obtain ⟨uNeg, huNeg, hker, s, uPos, huPos, rfl⟩ :=
      D.exists_iwahoriIntegral_factorization F ((D.mem_iwahoriIntegralSubgroup_iff F y).mpr hy)
    rw [map_mul, map_mul, D.integralPointsHom_torusPoints] at hy_eq
    have h1 : D.rootSubgroupPoints γ F (ofAdd c) * D.torusPoints F 1 * (1 : D.points F) =
        D.integralPointsHom F uNeg *
          D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)) *
          D.integralPointsHom F uPos := by
      rw [map_one, mul_one, mul_one, hy_eq]
    have hN1 : D.rootSubgroupPoints γ F (ofAdd c) ∈ D.negativePoints F :=
      D.negativePoints_le_iff.mp le_rfl γ hγ (ofAdd c)
    have hN2 : D.integralPointsHom F uNeg ∈ D.negativePoints F := by
      rw [D.integralPointsHom_def]
      exact D.map_negativePoints_le 𝒪[F].subtype (Subgroup.mem_map_of_mem _ huNeg)
    have hP2 : D.integralPointsHom F uPos ∈ D.positivePoints F := by
      rw [D.integralPointsHom_def]
      exact D.map_positivePoints_le 𝒪[F].subtype (Subgroup.mem_map_of_mem _ huPos)
    have hNegEq : D.rootSubgroupPoints γ F (ofAdd c) = D.integralPointsHom F uNeg :=
      (D.bigCell_factorization_unique hN1 hN2 (one_mem _) hP2 h1).1
    obtain ⟨v, hv_max, hv_eq⟩ :=
      D.exists_prod_maximalIdeal_of_mem_negativePoints_ker F huNeg hker
    classical
    let w : Fin t.numRoots → F := fun δ => if δ = γ then c else 0
    have hw_prod : (D.sortedNegRoots.map fun δ => D.rootSubgroupPoints δ F (ofAdd (w δ))).prod =
        D.rootSubgroupPoints γ F (ofAdd c) := by
      have hcomm : ∀ δ ∈ D.sortedNegRoots,
          Commute (D.rootSubgroupPoints γ F (ofAdd (w γ)))
            (D.rootSubgroupPoints δ F (ofAdd (w δ))) := by
        intro δ _
        by_cases hδ : δ = γ
        · subst hδ; exact Commute.refl _
        · simp [w, hδ, ofAdd_zero]
      rw [list_prod_map_eq_mul_erase_of_commute _ D.sortedNegRoots_nodup
        ((D.mem_sortedNegRoots_iff γ).mpr hγ) hcomm]
      have herase : ((D.sortedNegRoots.erase γ).map
          fun δ => D.rootSubgroupPoints δ F (ofAdd (w δ))).prod = 1 := by
        apply List.prod_eq_one
        intro x hx
        obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hx
        have hne : δ ≠ γ := ((D.sortedNegRoots_nodup).mem_erase_iff.mp hδ).1
        simp [w, hne, ofAdd_zero]
      simp [w, herase]
    have hv_prod :
        (D.sortedNegRoots.map fun δ => D.rootSubgroupPoints δ F (ofAdd (v δ : F))).prod =
          D.integralPointsHom F uNeg := by
      rw [hv_eq, map_list_prod, List.map_map]
      simp only [Function.comp_def, D.integralPointsHom_rootSubgroupPoints]
    have hpt := (D.list_prod_map_rootSubgroupPoints_neg_inj F D.sortedNegRoots_nodup
      (fun δ hδ => (D.mem_sortedNegRoots_iff δ).mp hδ)).mp
      (hw_prod.trans (hNegEq.trans hv_prod.symm))
      γ ((D.mem_sortedNegRoots_iff γ).mpr hγ)
    simp only [w, ↓reduceIte] at hpt
    exact ⟨v γ, hv_max γ hγ, hpt.symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact D.rootSubgroupPoints_mem_iwahoriSubgroup_of_mem_maximalIdeal F γ ha

private noncomputable def negHighestConjWeyl : (t.simplyConnectedRootDatum ht).weylGroup :=
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let negθ := P.reflectionPerm (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot
  (exists_weylGroupToPerm_simpleIndex_eq (ht := ht) negθ).choose

private noncomputable def negHighestConjIdx : Fin t.rank :=
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let negθ := P.reflectionPerm (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot
  (exists_weylGroupToPerm_simpleIndex_eq (ht := ht) negθ).choose_spec.choose

private theorem negHighestConj_spec :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let P := t.rationalRootSystem ht
    let negθ := P.reflectionPerm (t.rationalBase ht).highestRoot (t.rationalBase ht).highestRoot
    (t.simplyConnectedRootDatum ht).weylGroupToPerm (negHighestConjWeyl (ht := ht))
        (t.simpleIndex ht (negHighestConjIdx (ht := ht))) = negθ :=
  (exists_weylGroupToPerm_simpleIndex_eq (ht := ht) _).choose_spec.choose_spec

/-- Canonical representative `n_a ∈ N(F)` of the affine simple reflection `s_a` for each wall
node `a : Option (t.rationalBase ht).support`. -/
noncomputable def affineSimpleRep (F : Type u) [Field F] (π : Fˣ)
    (a : Option (t.rationalBase ht).support) : D.weylSubgroup F :=
  match a with
  | some j =>
    let i := (t.simpleSupportEquiv ht).symm j
    ⟨D.weylElement (t.simpleIndex ht i) F 1, D.weylElement_mem_weylSubgroup F i⟩
  | none =>
    let v := negHighestConjWeyl (ht := ht)
    let i := negHighestConjIdx (ht := ht)
    let gv : D.weylSubgroup F := ⟨D.weylRep F v, D.weylRep_mem_weylSubgroup F v⟩
    let h0 : D.weylSubgroup F :=
      gv * ⟨D.simpleCorootPoints i F π, by
        rw [D.simpleCorootPoints_eq_torusPoints]
        exact D.torusPoints_mem_weylSubgroup F _⟩ * gv⁻¹
    let m : D.weylSubgroup F :=
      gv * ⟨D.weylElement (t.simpleIndex ht i) F 1,
        D.weylElement_mem_weylSubgroup F i⟩ * gv⁻¹
    h0 * m

theorem affineSimpleRep_some (F : Type u) [Field F] (π : Fˣ) (j : (t.rationalBase ht).support) :
    (D.affineSimpleRep F π (some j) : D.points F) =
      D.weylElement (t.simpleIndex ht ((t.simpleSupportEquiv ht).symm j)) F 1 := (rfl)

private theorem affineSimpleRep_none (F : Type u) [Field F] (π : Fˣ) :
    (D.affineSimpleRep F π none : D.points F) =
      (D.weylRep F (negHighestConjWeyl (ht := ht)) *
        D.simpleCorootPoints (negHighestConjIdx (ht := ht)) F π *
        (D.weylRep F (negHighestConjWeyl (ht := ht)))⁻¹) *
      (D.weylRep F (negHighestConjWeyl (ht := ht)) *
        D.weylElement (t.simpleIndex ht (negHighestConjIdx (ht := ht))) F 1 *
        (D.weylRep F (negHighestConjWeyl (ht := ht)))⁻¹) := (rfl)

/-- Every `affineSimpleRep F π a` projects to the corresponding affine simple reflection `s_a`. -/
theorem affineWeylProj_affineSimpleRep (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (a : Option (t.rationalBase ht).support) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    (D.affineWeylProj F (D.affineSimpleRep F π a)).1 =
      (affineSimpleRefl (t.rationalRootSystem ht) (t.rationalBase ht) a).1 := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  have hweyl_proj : ∀ i : Fin t.rank,
      D.affineWeylProj F
        ⟨D.weylElement (t.simpleIndex ht i) F 1, D.weylElement_mem_weylSubgroup F i⟩ =
      D.finWeylAff (RootPairing.weylGroup.ofIdx P (t.simpleIndex ht i)) := by
    intro i
    let n : D.weylSubgroup F :=
      ⟨D.weylElement (t.simpleIndex ht i) F 1, D.weylElement_mem_weylSubgroup F i⟩
    have hn_int : (n : D.points F) ∈ (D.integralPointsHom F).range := by
      refine ⟨D.weylElement (t.simpleIndex ht i) 𝒪[F] 1, ?_⟩
      apply Subtype.ext
      rw [D.integralPointsHom_def, GeneralLinear.IntegralPointsPresentation.coe_map,
        D.map_weylElement, map_one]
    have hwp : D.weylProjection F n =
        RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) (t.simpleIndex ht i) :=
      D.weylProjection_weylElement F i
    have htor_int : D.torusPoints F (D.weylTorusPart F n) ∈ (D.integralPointsHom F).range := by
      have heq : D.torusPoints F (D.weylTorusPart F n) =
          (n : D.points F) * (D.weylRep F (D.weylProjection F n))⁻¹ := by
        rw [D.eq_torusPoints_weylTorusPart_mul_weylRep F n]; group
      rw [heq]
      exact mul_mem hn_int (inv_mem ⟨D.weylRep 𝒪[F] _, D.integralPointsHom_weylRep F _⟩)
    have hval0 : torusVal F (D.weylTorusPart F n) = 0 :=
      (D.torusPoints_mem_integralRange_iff F _).mp htor_int
    rw [D.affineWeylProj_apply, hval0, neg_zero, D.transAff_zero, one_mul, hwp,
      scToRatWeylEquiv_ofIdx]
  rcases a with _ | j
  · let v := negHighestConjWeyl (ht := ht)
    let i := negHighestConjIdx (ht := ht)
    let vr := scToRatWeylEquiv (ht := ht) v
    let negθ := P.reflectionPerm b.highestRoot b.highestRoot
    have hvr : P.weylGroupToPerm vr (t.simpleIndex ht i) = negθ := by
      rw [weylGroupToPerm_scToRatWeylEquiv]
      exact negHighestConj_spec (ht := ht)
    have hsc_coroot :
        D.affineWeylProj F ⟨D.simpleCorootPoints i F π, by
          rw [D.simpleCorootPoints_eq_torusPoints]; exact D.torusPoints_mem_weylSubgroup F _⟩ =
        D.transAff (-D.simpleCorootCoord i) := by
      have heq : (⟨D.simpleCorootPoints i F π, by
            rw [D.simpleCorootPoints_eq_torusPoints]; exact D.torusPoints_mem_weylSubgroup F _⟩ :
          D.weylSubgroup F) =
          ⟨D.torusPoints F (fun k => π ^ D.simpleCorootCoord i k),
            D.torusPoints_mem_weylSubgroup F _⟩ := by
        apply Subtype.ext
        change D.simpleCorootPoints i F π = _
        rw [D.simpleCorootPoints_eq_torusPoints]
        congr 1
        ext k
        simp [D.simpleCorootParameter_apply]
      rw [heq]
      exact D.affineWeylProj_cocharacter F hπ (D.simpleCorootCoord i)
    have hproj_n : D.affineWeylProj F (D.affineSimpleRep F π none) =
        (D.finWeylAff vr * D.transAff (-D.simpleCorootCoord i) * (D.finWeylAff vr)⁻¹) *
        (D.finWeylAff vr * D.finWeylAff (RootPairing.weylGroup.ofIdx P (t.simpleIndex ht i)) *
          (D.finWeylAff vr)⁻¹) := by
      change D.affineWeylProj F (_ * _) = _
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, D.affineWeylProj_weylRep,
        hsc_coroot, hweyl_proj i]
    rw [hproj_n]
    have htrans : D.finWeylAff vr * D.transAff (-D.simpleCorootCoord i) * (D.finWeylAff vr)⁻¹ =
        D.transAff (D.weylActCoweight vr (-D.simpleCorootCoord i)) :=
      D.finWeylAff_mul_transAff_mul_inv vr (-D.simpleCorootCoord i)
    have hcoroot_eq : D.coweightEmbed (D.weylActCoweight vr (-D.simpleCorootCoord i)) =
        P.coroot b.highestRoot := by
      rw [D.coweightEmbed_weylActCoweight, map_neg, D.coweightEmbed_simpleCorootCoord, map_neg]
      have hcw := ratWeylCoweightHom_coroot (ht := ht) vr (t.simpleIndex ht i)
      rw [hcw, hvr, P.coroot_reflectionPerm, P.coreflection_apply_self, neg_neg]
    have hrefl_eq : vr * RootPairing.weylGroup.ofIdx P (t.simpleIndex ht i) * vr⁻¹ =
        RootPairing.weylGroup.ofIdx P b.highestRoot := by
      rw [← RootPairing.weylGroup.ofIdx_weylGroupToPerm_eq_conj, hvr]
      apply RootPairing.weylGroup.ext
      intro x
      rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.weylGroup.ofIdx_smul,
        RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.reflection_apply, RootPairing.reflection_apply]
      dsimp only [negθ]
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
        RootPairing.coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_smul, smul_neg, neg_neg]
    rw [htrans, ← map_mul, ← map_inv, ← map_mul, hrefl_eq]
    ext z k
    rw [Subgroup.coe_mul, coe_transAff, coe_finWeylAff, AffineEquiv.coe_mul,
      Function.comp_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, hcoroot_eq,
      LinearEquiv.coe_toAffineEquiv, coe_affineSimpleRefl, b.affineWallReflection_none,
      P.affineCoreflection_apply]
    have hcf : ratWeylCoweightHom (ht := ht) (RootPairing.weylGroup.ofIdx P b.highestRoot) z =
        P.coreflection b.highestRoot z := by
      rw [ratWeylCoweightHom_ofIdx]
    rw [hcf, P.coreflection_apply]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · let i := (t.simpleSupportEquiv ht).symm j
    have hi : t.simpleIndex ht i = j.1 := by
      rw [← t.coe_simpleSupportEquiv ht, Equiv.apply_symm_apply]
    change (D.affineWeylProj F ⟨D.weylElement (t.simpleIndex ht i) F 1,
      D.weylElement_mem_weylSubgroup F i⟩).1 = _
    rw [hweyl_proj i, hi]
    ext z k
    rw [coe_finWeylAff, LinearEquiv.coe_toAffineEquiv, coe_affineSimpleRefl,
      b.affineWallReflection_some, LinearEquiv.coe_toAffineEquiv, ratWeylCoweightHom_ofIdx]

theorem affineSimpleRep_mul_self_mem_iwahoriSubgroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support) :
    (D.affineSimpleRep F π a : D.points F) * (D.affineSimpleRep F π a : D.points F) ∈
      D.iwahoriSubgroup F := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  rw [← Subgroup.coe_mul, ← D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F]
  apply Subtype.ext
  rw [map_mul, Subgroup.coe_mul, D.affineWeylProj_affineSimpleRep F hπ a,
    ← Subgroup.coe_mul, affineSimpleRefl_mul_self]
  rfl

private theorem affRootNeg_eq (p : Fin t.numRoots × ℤ) :
    affRootNeg (t.rationalRootSystem ht) p =
      ((t.rationalRootSystem ht).reflectionPerm p.1 p.1, -p.2) := by
  let P := t.rationalRootSystem ht
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  rw [root'_affRootNeg_sub, RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply,
    Int.cast_neg]
  ring

private theorem affWallPerm_eq (j₀ : Fin t.numRoots) (c : ℤ) (p : Fin t.numRoots × ℤ) :
    affWallPerm (t.rationalRootSystem ht) j₀ c p =
      ((t.rationalRootSystem ht).reflectionPerm j₀ p.1,
        p.2 - c * (t.rationalRootSystem ht).pairingIn ℤ p.1 j₀) := by
  let P := t.rationalRootSystem ht
  have hf := P.affineWeylGroup_le_extendedAffineWeylGroup
    (P.affineCoreflection_mem_affineWeylGroup j₀ c)
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  rw [← affRootAct_affineCoreflection P j₀ c p]
  have h1 := root'_affRootAct_sub P hf p (P.affineCoreflection j₀ c z)
  have hinv : P.affineCoreflection j₀ c (P.affineCoreflection j₀ c z) = z := by
    rw [P.affineCoreflection_apply, P.affineCoreflection_apply, P.coreflection_apply,
      P.coreflection_apply]
    have hr : P.root' j₀ (P.coroot j₀) = 2 := by
      rw [P.root'_coroot_eq_pairing, ← P.algebraMap_pairingIn (S := ℤ), P.pairingIn_same]
      norm_num
    simp only [map_add, map_sub, map_smul, hr, smul_eq_mul]
    module
  rw [hinv] at h1
  rw [h1, P.affineCoreflection_apply, map_add, P.root'_coreflection, map_smul, smul_eq_mul]
  have hpair : P.root' p.1 (P.coroot j₀) = (P.pairingIn ℤ p.1 j₀ : ℚ) := by
    rw [P.root'_coroot_eq_pairing, ← P.algebraMap_pairingIn (S := ℤ)]
    simp
  rw [hpair]
  simp only [Int.cast_sub, Int.cast_mul]
  ring

private theorem affRootAct_affRootNeg {f : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)}
    (hf : f ∈ (t.rationalRootSystem ht).extendedAffineWeylGroup) (p : Fin t.numRoots × ℤ) :
    affRootAct (t.rationalRootSystem ht) hf (affRootNeg (t.rationalRootSystem ht) p) =
      affRootNeg (t.rationalRootSystem ht) (affRootAct (t.rationalRootSystem ht) hf p) := by
  let P := t.rationalRootSystem ht
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  have h1 := root'_affRootAct_sub P hf (affRootNeg P p) (f⁻¹ z)
  have h2 := root'_affRootAct_sub P hf p (f⁻¹ z)
  have hff : f (f⁻¹ z) = z := f.apply_symm_apply z
  rw [hff] at h1 h2
  rw [h1, root'_affRootNeg_sub, root'_affRootNeg_sub, h2]

private theorem affRootAct_affineSimpleRep_eq_affWallPerm (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support)
    (p : Fin t.numRoots × ℤ) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let P := t.rationalRootSystem ht
    let b := t.rationalBase ht
    affRootAct P
        (D.mem_extAffineWeylSubgroup_iff.mp
          (D.affineWeylProj F (D.affineSimpleRep F π a)).2).1 p =
      affWallPerm P (wallParam P b a).1 (wallParam P b a).2 p := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  have hf_eq : (D.affineWeylProj F (D.affineSimpleRep F π a)).1 =
      P.affineCoreflection (wallParam P b a).1 (wallParam P b a).2 := by
    rw [D.affineWeylProj_affineSimpleRep F hπ a, coe_affineSimpleRefl,
      affineWallReflection_eq_wallParam]
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  have h1 := root'_affRootAct_sub P
    (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F (D.affineSimpleRep F π a)).2).1 p
    ((D.affineWeylProj F (D.affineSimpleRep F π a)).1⁻¹ z)
  have h2 := root'_affRootAct_sub P
    (P.affineWeylGroup_le_extendedAffineWeylGroup
      (P.affineCoreflection_mem_affineWeylGroup (wallParam P b a).1 (wallParam P b a).2)) p
    ((P.affineCoreflection (wallParam P b a).1 (wallParam P b a).2)⁻¹ z)
  rw [affRootAct_affineCoreflection] at h2
  have hff1 : (D.affineWeylProj F (D.affineSimpleRep F π a)).1
      ((D.affineWeylProj F (D.affineSimpleRep F π a)).1⁻¹ z) = z :=
    AffineEquiv.apply_symm_apply _ z
  have hff2 : P.affineCoreflection (wallParam P b a).1 (wallParam P b a).2
      ((P.affineCoreflection (wallParam P b a).1 (wallParam P b a).2)⁻¹ z) = z :=
    AffineEquiv.apply_symm_apply _ z
  rw [hff1] at h1
  rw [hff2] at h2
  rw [h1, hf_eq, ← h2]

private theorem affWallPerm_wallParam_wallPosRoot (a : Option (t.rationalBase ht).support) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let P := t.rationalRootSystem ht
    let b := t.rationalBase ht
    affWallPerm P (wallParam P b a).1 (wallParam P b a).2 (wallPosRoot P b a) =
      affRootNeg P (wallPosRoot P b a) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  dsimp only
  rcases a with _ | j
  · rw [wallParam_none, wallPosRoot_none, affRootNeg_eq (ht := ht)]
    simpa only [RootPairing.reflectionPerm_reflectionPerm_self, neg_neg] using
      affWallPerm_wall' P b.highestRoot 1
  · rw [wallParam_some, wallPosRoot_some, affRootNeg_eq (ht := ht)]
    simpa only [neg_zero] using affWallPerm_wall P j.1 0

/-- Exact criterion for an element of `U_{wallPosRoot a}` to stay inside `I` under conjugation by
`n_a`: `n_a * x_{p_a}(π^{-k_a} c) * n_a⁻¹ ∈ I ↔ c ∈ maximalIdeal 𝒪[F]`. -/
theorem conj_wallPosRoot_mem_iwahoriSubgroup_iff (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support)
    (c : 𝒪[F]) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let p := wallPosRoot (t.rationalRootSystem ht) (t.rationalBase ht) a
    (D.affineSimpleRep F π a : D.points F) *
        D.rootSubgroupPoints p.1 F (ofAdd (((π ^ (-p.2) : Fˣ) : F) * (c : F))) *
        (D.affineSimpleRep F π a : D.points F)⁻¹ ∈ D.iwahoriSubgroup F ↔
      c ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
  rcases a with _ | j
  · dsimp only
    rw [wallPosRoot_none]
    dsimp only
    let negθ := P.reflectionPerm rb.highestRoot rb.highestRoot
    have hwall : affWallPerm P (wallParam P rb none).1 (wallParam P rb none).2 (negθ, -2) =
        (rb.highestRoot, 0) := by
      have hpair : P.pairingIn ℤ negθ rb.highestRoot = -2 := by
        apply FaithfulSMul.algebraMap_injective ℤ ℚ
        rw [P.algebraMap_pairingIn (S := ℤ), ← P.root'_coroot_eq_pairing,
          RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply,
          P.root'_coroot_eq_pairing, ← P.algebraMap_pairingIn (S := ℤ), P.pairingIn_same]
        norm_num
      rw [wallParam_none]
      dsimp only
      rw [affWallPerm_eq (ht := ht)]
      refine Prod.ext ?_ ?_
      · exact RootPairing.reflectionPerm_self P rb.highestRoot rb.highestRoot
      · change -2 - 1 * P.pairingIn ℤ negθ rb.highestRoot = 0
        rw [hpair]; norm_num
    constructor
    · intro hmem
      have hu_mem : D.rootSubgroupPoints negθ F
            (ofAdd (((π ^ (-(-1 : ℤ)) : Fˣ) : F) * (c : F))) ∈
          D.affRootSubgroup F π (wallPosRoot P rb none) := by
        rw [wallPosRoot_none, D.mem_affRootSubgroup_iff]
        exact ⟨c, rfl⟩
      have hconj_neg := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π none)
        (wallPosRoot P rb none) _).mpr hu_mem
      rw [D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ none,
        affWallPerm_wallParam_wallPosRoot (ht := ht) none, wallPosRoot_none,
        affRootNeg_eq (ht := ht)] at hconj_neg
      dsimp only at hconj_neg
      rw [RootPairing.reflectionPerm_reflectionPerm_self] at hconj_neg
      obtain ⟨d, hd⟩ := (D.mem_affRootSubgroup_iff F π _ _).mp hconj_neg
      dsimp only at hd
      simp only [neg_neg] at hd
      change (D.affineSimpleRep F π none : D.points F) *
          D.rootSubgroupPoints negθ F (ofAdd (((π ^ (-(-1 : ℤ)) : Fˣ) : F) * (c : F))) *
          (D.affineSimpleRep F π none : D.points F)⁻¹ =
        D.rootSubgroupPoints rb.highestRoot F
          (ofAdd (((π ^ (-(1 : ℤ)) : Fˣ) : F) * (d : F))) at hd
      have hrO : ((π ^ (-(1 : ℤ)) : Fˣ) : F) * (d : F) ∈ 𝒪[F] := by
        rw [← D.rootSubgroupPoints_mem_iwahoriSubgroup_iff_pos F
          ((mem_posRoots P rb _).mpr rb.isPos_highestRoot)]
        rw [← hd]
        exact hmem
      have hv_aff0 : (D.affineSimpleRep F π none : D.points F) *
            D.rootSubgroupPoints negθ F (ofAdd (((π ^ (-(-1 : ℤ)) : Fˣ) : F) * (c : F))) *
            (D.affineSimpleRep F π none : D.points F)⁻¹ ∈
          D.affRootSubgroup F π (rb.highestRoot, 0) := by
        rw [D.mem_affRootSubgroup_iff]
        refine ⟨⟨((π ^ (-(1 : ℤ)) : Fˣ) : F) * (d : F), hrO⟩, ?_⟩
        simpa only [neg_zero, zpow_zero, Units.val_one, one_mul] using hd
      rw [← hwall, ← D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ none] at hv_aff0
      have hu_aff2 := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π none)
        (negθ, -2) _).mp hv_aff0
      obtain ⟨c₁, hc₁⟩ := (D.mem_affRootSubgroup_iff F π _ _).mp hu_aff2
      have hval := congrArg toAdd (D.rootSubgroupPoints_injective negθ F hc₁)
      simp only [toAdd_ofAdd, neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val, pow_one] at hval
      have hce : (π : F) * (c₁ : F) = (c : F) :=
        mul_left_cancel₀ π.ne_zero (by linear_combination -hval)
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
      refine ⟨c₁, Subtype.ext ?_⟩
      rw [Subring.coe_mul, hϖπ, hce]
    · intro hc
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hc
      obtain ⟨c₁, hc₁⟩ := hc
      have hmem2 : D.rootSubgroupPoints negθ F
            (ofAdd (((π ^ (-(-1 : ℤ)) : Fˣ) : F) * (c : F))) ∈
          D.affRootSubgroup F π (negθ, -2) := by
        rw [D.mem_affRootSubgroup_iff]
        refine ⟨c₁, ?_⟩
        congr 1; congr 1
        rw [hc₁, Subring.coe_mul, hϖπ]
        simp only [neg_neg, zpow_ofNat, Units.val_pow_eq_pow_val, pow_one]
        ring
      have hconj := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π none) (negθ, -2) _).mpr
        hmem2
      rw [D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ none, hwall] at hconj
      have hpos : IsAffineRootPos P rb (rb.highestRoot, 0) :=
        (isAffineRootPos_iff P rb _).mpr (Or.inr ⟨rfl, rb.isPos_iff.mp rb.isPos_highestRoot⟩)
      exact D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ hpos hconj
  · dsimp only
    rw [wallPosRoot_some]
    dsimp only
    let negj := P.reflectionPerm j.1 j.1
    have hwall : affWallPerm P (wallParam P rb (some j)).1 (wallParam P rb (some j)).2 (j.1, -1) =
        (negj, -1) := by
      rw [wallParam_some]
      dsimp only
      rw [affWallPerm_eq (ht := ht)]
      exact Prod.ext rfl (by simp)
    have hnegj : negj ∈ negRoots P rb := by
      rw [mem_negRoots, rb.isPos_iff, rb.height_reflectionPerm, P.pairingIn_same]
      have hj := rb.isPos_iff.mp (rb.isPos_of_mem_support j.2)
      omega
    constructor
    · intro hmem
      have hu_mem : D.rootSubgroupPoints j.1 F
            (ofAdd (((π ^ (-(0 : ℤ)) : Fˣ) : F) * (c : F))) ∈
          D.affRootSubgroup F π (wallPosRoot P rb (some j)) := by
        rw [wallPosRoot_some, D.mem_affRootSubgroup_iff]
        exact ⟨c, rfl⟩
      have hconj_neg := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π (some j))
        (wallPosRoot P rb (some j)) _).mpr hu_mem
      rw [D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ (some j),
        affWallPerm_wallParam_wallPosRoot (ht := ht) (some j), wallPosRoot_some,
        affRootNeg_eq (ht := ht)] at hconj_neg
      dsimp only at hconj_neg
      rw [neg_zero] at hconj_neg
      obtain ⟨d, hd⟩ := (D.mem_affRootSubgroup_iff F π _ _).mp hconj_neg
      dsimp only at hd
      simp only [neg_zero, zpow_zero, Units.val_one, one_mul] at hd
      have hmax :
          ∃ a₁ : 𝒪[F], a₁ ∈ IsLocalRing.maximalIdeal 𝒪[F] ∧ (a₁ : F) = (d : F) := by
        rw [← D.rootSubgroupPoints_mem_iwahoriSubgroup_iff_neg F hnegj]
        rw [← hd]
        simpa only [neg_zero, zpow_zero, Units.val_one, one_mul] using hmem
      obtain ⟨a₁, ha₁_max, ha₁_eq⟩ := hmax
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at ha₁_max
      obtain ⟨a₂, ha₂⟩ := ha₁_max
      have hv_aff1 : (D.affineSimpleRep F π (some j) : D.points F) *
            D.rootSubgroupPoints j.1 F (ofAdd (((π ^ (-(0 : ℤ)) : Fˣ) : F) * (c : F))) *
            (D.affineSimpleRep F π (some j) : D.points F)⁻¹ ∈
          D.affRootSubgroup F π (negj, -1) := by
        rw [D.mem_affRootSubgroup_iff]
        refine ⟨a₂, ?_⟩
        simp only [neg_zero, zpow_zero, Units.val_one, one_mul]
        rw [hd]
        congr 1; congr 1
        rw [← ha₁_eq, ha₂, Subring.coe_mul, hϖπ]
        simp
      rw [← hwall, ← D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ (some j)] at hv_aff1
      have hu_aff1 := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π (some j))
        (j.1, -1) _).mp hv_aff1
      obtain ⟨c₁, hc₁⟩ := (D.mem_affRootSubgroup_iff F π _ _).mp hu_aff1
      have hval := congrArg toAdd (D.rootSubgroupPoints_injective j.1 F hc₁)
      simp only [toAdd_ofAdd, neg_neg, zpow_one, neg_zero, zpow_zero, Units.val_one,
        one_mul] at hval
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton]
      refine ⟨c₁, Subtype.ext ?_⟩
      rw [Subring.coe_mul, hϖπ, hval]
    · intro hc
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hc
      obtain ⟨c₁, hc₁⟩ := hc
      have hmem1 : D.rootSubgroupPoints j.1 F
            (ofAdd (((π ^ (-(0 : ℤ)) : Fˣ) : F) * (c : F))) ∈
          D.affRootSubgroup F π (j.1, -1) := by
        rw [D.mem_affRootSubgroup_iff]
        refine ⟨c₁, ?_⟩
        congr 1; congr 1
        rw [hc₁, Subring.coe_mul, hϖπ]
        simp
      have hconj := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π (some j)) (j.1, -1) _).mpr
        hmem1
      rw [D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ (some j), hwall] at hconj
      have hpos : IsAffineRootPos P rb (negj, -1) :=
        (isAffineRootPos_iff P rb _).mpr (Or.inl (by norm_num))
      exact D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ hpos hconj

/-- **Rank-one exchange for affine simple reflections**: for `u ∈ U_{p_a}`, either
`n_a u n_a⁻¹ ∈ I` or `n_a * u = i_L * v` with `i_L ∈ I` and `v ∈ U_{-p_a}`. -/
theorem exists_rankOne_exchange (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (a : Option (t.rationalBase ht).support) {u : D.points F}
    (hu : u ∈ let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
      D.affRootSubgroup F π (wallPosRoot (t.rationalRootSystem ht) (t.rationalBase ht) a)) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    let P := t.rationalRootSystem ht
    let b := t.rationalBase ht
    (D.affineSimpleRep F π a : D.points F) * u * (D.affineSimpleRep F π a : D.points F)⁻¹ ∈
        D.iwahoriSubgroup F ∨
      ∃ iL ∈ D.iwahoriSubgroup F,
        ∃ v ∈ D.affRootSubgroup F π (affRootNeg P (wallPosRoot P b a)),
          (D.affineSimpleRep F π a : D.points F) * u = iL * v := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  rcases a with _ | j
  · obtain ⟨a₀, rfl⟩ := (D.mem_affRootSubgroup_iff F π _ _).mp
      (by simpa only [wallPosRoot_none] using hu)
    by_cases ha₀ : a₀ ∈ IsLocalRing.maximalIdeal 𝒪[F]
    · left
      have hiff := D.conj_wallPosRoot_mem_iwahoriSubgroup_iff F hπ none a₀
      dsimp only at hiff
      rw [wallPosRoot_none] at hiff
      exact hiff.mpr ha₀
    · right
      have hunit : IsUnit a₀ := by
        by_contra hnot
        exact ha₀ ((IsLocalRing.mem_maximalIdeal _).mpr hnot)
      let v := negHighestConjWeyl (ht := ht)
      let i := negHighestConjIdx (ht := ht)
      let negθ := P.reflectionPerm b.highestRoot b.highestRoot
      obtain ⟨ε, hε⟩ := D.weylRep_conj_rootSubgroupPoints F v (t.simpleIndex ht i)
      have hε_root : (t.simplyConnectedRootDatum ht).weylGroupToPerm v (t.simpleIndex ht i) =
          negθ := negHighestConj_spec (ht := ht)
      rw [hε_root] at hε
      let cO : 𝒪[F]ˣ := Units.map (Int.castRingHom 𝒪[F]).toMonoidHom ε * hunit.unit
      let cF : Fˣ := Units.map 𝒪[F].subtype.toMonoidHom cO
      let uF : Fˣ := π * cF
      let gv := D.weylRep F v
      let x0 : F → D.points F := fun r =>
        gv * D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd r) * gv⁻¹
      let h0 : Fˣ → D.points F := fun s => gv * D.simpleCorootPoints i F s * gv⁻¹
      let m := gv * D.weylElement (t.simpleIndex ht i) F 1 * gv⁻¹
      have hx0_eq : ∀ r : F,
          x0 r = D.rootSubgroupPoints negθ F (ofAdd (((ε : ℤ) : F) * r)) := fun r => hε r
      have hε_sq : ((ε : ℤ) : F) * ((ε : ℤ) : F) = 1 := by
        rcases Int.units_eq_one_or ε with h1 | h1 <;> simp [h1]
      have hu_eq : D.rootSubgroupPoints negθ F
            (ofAdd (((π ^ (-(-1 : ℤ)) : Fˣ) : F) * (a₀ : F))) = x0 (uF : F) := by
        rw [hx0_eq]
        congr 1; congr 1
        simp only [uF, cF, cO, Units.val_mul, Units.coe_map, IsUnit.unit_spec, neg_neg, zpow_one]
        change (π : F) * (a₀ : F) =
          ((ε : ℤ) : F) * ((π : F) * ((((ε : ℤ) : 𝒪[F]) * a₀ : 𝒪[F]) : F))
        rw [Subring.coe_mul, Subring.coe_intCast]
        calc (π : F) * (a₀ : F)
            = (((ε : ℤ) : F) * ((ε : ℤ) : F)) * ((π : F) * (a₀ : F)) := by
                rw [hε_sq, one_mul]
          _ = ((ε : ℤ) : F) * ((π : F) * (((ε : ℤ) : F) * (a₀ : F))) := by ring
      have hexch_base := D.weylElement_mul_rootSubgroup_mul_weylElement i F uF
      dsimp only at hexch_base
      have hexch : m * x0 (uF : F) =
          x0 (-((uF⁻¹ : Fˣ) : F)) * h0 (-uF⁻¹) *
            (m * x0 (-((uF⁻¹ : Fˣ) : F)) * m⁻¹) := by
        have h1 := congrArg (fun g => gv * g * gv⁻¹) hexch_base
        have h2 : m * x0 (uF : F) * m =
            x0 (-((uF⁻¹ : Fˣ) : F)) * h0 (-uF⁻¹) * m * x0 (-((uF⁻¹ : Fˣ) : F)) := by
          simpa only [m, x0, h0, mul_assoc, inv_mul_cancel_left] using h1
        calc m * x0 (uF : F) = (m * x0 (uF : F) * m) * m⁻¹ := by group
          _ = x0 (-((uF⁻¹ : Fˣ) : F)) * h0 (-uF⁻¹) * m *
                x0 (-((uF⁻¹ : Fˣ) : F)) * m⁻¹ := by rw [h2]
          _ = _ := by group
      have hpush : h0 π * x0 (-((uF⁻¹ : Fˣ) : F)) =
          x0 (((π : F) ^ 2) * (-((uF⁻¹ : Fˣ) : F))) * h0 π := by
        have h1 := congrArg (fun g => gv * g * gv⁻¹)
          (D.simpleCorootPoints_mul_rootSubgroup i F π (-((uF⁻¹ : Fˣ) : F)))
        simpa only [h0, x0, mul_assoc, inv_mul_cancel_left] using h1
      have hcoeff1 : ((π : F) ^ 2) * (-((uF⁻¹ : Fˣ) : F)) =
          -((π : F) * ((cF⁻¹ : Fˣ) : F)) := by
        have huf : ((uF⁻¹ : Fˣ) : F) = ((cF⁻¹ : Fˣ) : F) * ((π⁻¹ : Fˣ) : F) := by
          simp [uF, mul_inv_rev]
        rw [huf]
        have hpi : (π : F) * ((π⁻¹ : Fˣ) : F) = 1 := Units.mul_inv π
        calc (π : F) ^ 2 * -(((cF⁻¹ : Fˣ) : F) * ((π⁻¹ : Fˣ) : F))
            = -((π : F) * ((cF⁻¹ : Fˣ) : F) * ((π : F) * ((π⁻¹ : Fˣ) : F))) := by ring
          _ = _ := by rw [hpi, mul_one]
      have hh0_mul : h0 π * h0 (-uF⁻¹) = h0 (-cF⁻¹) := by
        have hunit_eq : π * (-uF⁻¹) = -cF⁻¹ := by
          apply Units.ext
          simp only [Units.val_mul, Units.val_neg, uF, mul_inv_rev, Units.val_inv_eq_inv_val]
          have hpi : (π : F) * (π : F)⁻¹ = 1 := mul_inv_cancel₀ π.ne_zero
          calc (π : F) * -((cF : F)⁻¹ * (π : F)⁻¹)
              = -((cF : F)⁻¹ * ((π : F) * (π : F)⁻¹)) := by ring
            _ = -(cF : F)⁻¹ := by rw [hpi, mul_one]
        calc h0 π * h0 (-uF⁻¹) = gv * (D.simpleCorootPoints i F π *
              D.simpleCorootPoints i F (-uF⁻¹)) * gv⁻¹ := by simp only [h0]; group
          _ = gv * D.simpleCorootPoints i F (π * (-uF⁻¹)) * gv⁻¹ := by rw [← map_mul]
          _ = h0 (-cF⁻¹) := by rw [hunit_eq]
      have hm_swap : h0 π * m = m * h0 π⁻¹ := by
        have h1 := congrArg (fun g => gv * g * gv⁻¹)
          (D.weylElement_mul_simpleCorootPoints i F π⁻¹)
        simpa only [h0, m, inv_inv, mul_assoc, inv_mul_cancel_left] using h1.symm
      have hconj_v : (D.affineSimpleRep F π none : D.points F) *
            x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) *
            (D.affineSimpleRep F π none : D.points F)⁻¹ =
          m * x0 (-((uF⁻¹ : Fˣ) : F)) * m⁻¹ := by
        have hn_eq : (D.affineSimpleRep F π none : D.points F) = m * h0 π⁻¹ := by
          rw [D.affineSimpleRep_none]; exact hm_swap
        rw [hn_eq]
        have hconj_inner :
            h0 π⁻¹ * x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) * (h0 π⁻¹)⁻¹ =
              x0 ((((π⁻¹ : Fˣ) : F) ^ 2) * (-((π : F) * ((cF⁻¹ : Fˣ) : F)))) := by
          have h1 := congrArg (fun g => gv * g * gv⁻¹)
            (D.simpleCorootPoints_conj_rootSubgroup i F π⁻¹
              (-((π : F) * ((cF⁻¹ : Fˣ) : F))))
          simpa only [h0, x0, mul_assoc, inv_mul_cancel_left, mul_inv_rev, inv_inv] using h1
        have hcoeff2 : (((π⁻¹ : Fˣ) : F) ^ 2) * (-((π : F) * ((cF⁻¹ : Fˣ) : F))) =
            -((uF⁻¹ : Fˣ) : F) := by
          have huf : ((uF⁻¹ : Fˣ) : F) = ((cF⁻¹ : Fˣ) : F) * ((π⁻¹ : Fˣ) : F) := by
            simp [uF, mul_inv_rev]
          have hpi : ((π⁻¹ : Fˣ) : F) * (π : F) = 1 := Units.inv_mul π
          rw [huf]
          calc ((π⁻¹ : Fˣ) : F) ^ 2 * -((π : F) * ((cF⁻¹ : Fˣ) : F))
              = -(((cF⁻¹ : Fˣ) : F) * ((π⁻¹ : Fˣ) : F) *
                  (((π⁻¹ : Fˣ) : F) * (π : F))) := by ring
            _ = _ := by rw [hpi, mul_one]
        calc m * h0 π⁻¹ * x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) * (m * h0 π⁻¹)⁻¹
            = m * (h0 π⁻¹ * x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) *
                (h0 π⁻¹)⁻¹) * m⁻¹ := by group
          _ = m * x0 (-((uF⁻¹ : Fˣ) : F)) * m⁻¹ := by rw [hconj_inner, hcoeff2]
      have hx0_mem : x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) ∈
          D.affRootSubgroup F π (wallPosRoot P b none) := by
        rw [hx0_eq, wallPosRoot_none, D.mem_affRootSubgroup_iff]
        refine ⟨-(((ε : ℤ) : 𝒪[F]) * ((cO⁻¹ : 𝒪[F]ˣ) : 𝒪[F])), ?_⟩
        congr 1; congr 1
        have hc_inv : ((cF⁻¹ : Fˣ) : F) = (((cO⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
          have heq : cF⁻¹ = Units.map 𝒪[F].subtype.toMonoidHom cO⁻¹ := (map_inv _ cO).symm
          rw [heq]; rfl
        dsimp only
        rw [hc_inv, Subring.coe_neg, Subring.coe_mul, Subring.coe_intCast, neg_neg, zpow_one]
        ring
      have hh0_mem : h0 (-cF⁻¹) ∈ D.iwahoriSubgroup F := by
        let gvW : D.weylSubgroup F := ⟨gv, D.weylRep_mem_weylSubgroup F v⟩
        let tW : D.weylSubgroup F := ⟨D.simpleCorootPoints i F (-cF⁻¹), by
          rw [D.simpleCorootPoints_eq_torusPoints]; exact D.torusPoints_mem_weylSubgroup F _⟩
        change ((gvW * tW * gvW⁻¹ : D.weylSubgroup F) : D.points F) ∈ D.iwahoriSubgroup F
        rw [← D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F, map_mul, map_mul, map_inv]
        have ht1 : D.affineWeylProj F tW = 1 := by
          rw [D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F]
          change D.simpleCorootPoints i F (-cF⁻¹) ∈ D.iwahoriSubgroup F
          rw [D.simpleCorootPoints_eq_torusPoints]
          have hcf_map : -cF⁻¹ = Units.map 𝒪[F].subtype.toMonoidHom (-cO⁻¹) := by
            apply Units.ext; simp [cF]
          have hfn : D.simpleCorootParameter i F (-cF⁻¹) =
              fun k => Units.map 𝒪[F].subtype.toMonoidHom
                (D.simpleCorootParameter i 𝒪[F] (-cO⁻¹) k) := by
            ext k; simp [hcf_map, D.simpleCorootParameter_apply, map_zpow]
          rw [hfn]
          exact D.torusPoints_unitsMap_mem_iwahoriSubgroup F _
        rw [ht1, mul_one, mul_inv_cancel]
      have hv_mem : (D.affineSimpleRep F π none : D.points F) *
            x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) *
            (D.affineSimpleRep F π none : D.points F)⁻¹ ∈
          D.affRootSubgroup F π (affRootNeg P (wallPosRoot P b none)) := by
        have h := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π none)
          (wallPosRoot P b none) _).mpr hx0_mem
        rwa [D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ none,
          affWallPerm_wallParam_wallPosRoot (ht := ht) none] at h
      refine ⟨x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) * h0 (-cF⁻¹),
        mul_mem (D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ
          (isAffineRootPos_wallPosRoot P b none) hx0_mem) hh0_mem,
        _, hv_mem, ?_⟩
      rw [hu_eq, hconj_v, D.affineSimpleRep_none]
      calc (h0 π * m) * x0 (uF : F)
          = h0 π * (m * x0 (uF : F)) := by group
        _ = (h0 π * x0 (-((uF⁻¹ : Fˣ) : F))) * h0 (-uF⁻¹) *
            (m * x0 (-((uF⁻¹ : Fˣ) : F)) * m⁻¹) := by rw [hexch]; group
        _ = x0 (-((π : F) * ((cF⁻¹ : Fˣ) : F))) * (h0 π * h0 (-uF⁻¹)) *
            (m * x0 (-((uF⁻¹ : Fˣ) : F)) * m⁻¹) := by rw [hpush, hcoeff1]; group
        _ = _ := by rw [hh0_mul]
  · obtain ⟨a₀, rfl⟩ := (D.mem_affRootSubgroup_iff F π _ _).mp
      (by simpa only [wallPosRoot_some] using hu)
    let i := (t.simpleSupportEquiv ht).symm j
    have hi : t.simpleIndex ht i = j.1 := by
      rw [← t.coe_simpleSupportEquiv ht, Equiv.apply_symm_apply]
    by_cases ha₀ : a₀ ∈ IsLocalRing.maximalIdeal 𝒪[F]
    · left
      have hiff := D.conj_wallPosRoot_mem_iwahoriSubgroup_iff F hπ (some j) a₀
      dsimp only at hiff
      rw [wallPosRoot_some] at hiff
      exact hiff.mpr ha₀
    · right
      have hunit : IsUnit a₀ := by
        by_contra hnot
        exact ha₀ ((IsLocalRing.mem_maximalIdeal _).mpr hnot)
      let cO : 𝒪[F]ˣ := hunit.unit
      let cF : Fˣ := Units.map 𝒪[F].subtype.toMonoidHom cO
      have hexch_base := D.weylElement_mul_rootSubgroup_mul_weylElement i F cF
      dsimp only at hexch_base
      have hu_eq :
          D.rootSubgroupPoints j.1 F (ofAdd (((π ^ (-(0 : ℤ)) : Fˣ) : F) * (a₀ : F))) =
            D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (cF : F)) := by
        rw [hi]; simp [cF, cO]
      have hx_mem : D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((cF⁻¹ : Fˣ) : F))) ∈
          D.affRootSubgroup F π (wallPosRoot P b (some j)) := by
        rw [wallPosRoot_some, D.mem_affRootSubgroup_iff, ← hi]
        refine ⟨-((cO⁻¹ : 𝒪[F]ˣ) : 𝒪[F]), ?_⟩
        congr 1; congr 1
        have hc_inv : ((cF⁻¹ : Fˣ) : F) = (((cO⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) := by
          have heq : cF⁻¹ = Units.map 𝒪[F].subtype.toMonoidHom cO⁻¹ := (map_inv _ cO).symm
          rw [heq]; rfl
        rw [hc_inv, neg_zero, zpow_zero, Units.val_one, one_mul, Subring.coe_neg]
      have hh_mem : D.simpleCorootPoints i F (-cF⁻¹) ∈ D.iwahoriSubgroup F := by
        rw [D.simpleCorootPoints_eq_torusPoints]
        have hcf_map : -cF⁻¹ = Units.map 𝒪[F].subtype.toMonoidHom (-cO⁻¹) := by
          apply Units.ext; simp [cF]
        have hfn : D.simpleCorootParameter i F (-cF⁻¹) =
            fun k => Units.map 𝒪[F].subtype.toMonoidHom
              (D.simpleCorootParameter i 𝒪[F] (-cO⁻¹) k) := by
          ext k; simp [hcf_map, D.simpleCorootParameter_apply, map_zpow]
        rw [hfn]
        exact D.torusPoints_unitsMap_mem_iwahoriSubgroup F _
      have hv_mem : (D.affineSimpleRep F π (some j) : D.points F) *
            D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((cF⁻¹ : Fˣ) : F))) *
            (D.affineSimpleRep F π (some j) : D.points F)⁻¹ ∈
          D.affRootSubgroup F π (affRootNeg P (wallPosRoot P b (some j))) := by
        have h := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π (some j))
          (wallPosRoot P b (some j)) _).mpr hx_mem
        rwa [D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ (some j),
          affWallPerm_wallParam_wallPosRoot (ht := ht) (some j)] at h
      refine ⟨D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (-((cF⁻¹ : Fˣ) : F))) *
          D.simpleCorootPoints i F (-cF⁻¹),
        mul_mem (D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ
          (isAffineRootPos_wallPosRoot P b (some j)) hx_mem) hh_mem,
        _, hv_mem, ?_⟩
      rw [hu_eq, D.affineSimpleRep_some]
      calc D.weylElement (t.simpleIndex ht i) F 1 *
            D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (cF : F))
          = (D.weylElement (t.simpleIndex ht i) F 1 *
              D.rootSubgroupPoints (t.simpleIndex ht i) F (ofAdd (cF : F)) *
              D.weylElement (t.simpleIndex ht i) F 1) *
            (D.weylElement (t.simpleIndex ht i) F 1)⁻¹ := by group
        _ = _ := by rw [hexch_base]; dsimp only [i]; group

/-- **Iwahori splitting across a simple wall**: every `g ∈ I` factors as `g = g' * u` with
`g' ∈ I ∩ n_a⁻¹ I n_a` and `u ∈ U_{wallPosRoot a}`. -/
theorem exists_iwahori_split (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (a : Option (t.rationalBase ht).support) {g : D.points F} (hg : g ∈ D.iwahoriSubgroup F) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    ∃ g' ∈ D.iwahoriSubgroup F,
      ∃ u ∈ D.affRootSubgroup F π
          (wallPosRoot (t.rationalRootSystem ht) (t.rationalBase ht) a),
        g = g' * u ∧
        (D.affineSimpleRep F π a : D.points F) * g' *
          (D.affineSimpleRep F π a : D.points F)⁻¹ ∈ D.iwahoriSubgroup F := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
  have hconj_tor : ∀ s : Fin t.rank → 𝒪[F]ˣ,
      (D.affineSimpleRep F π a : D.points F) *
        D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)) *
        (D.affineSimpleRep F π a : D.points F)⁻¹ ∈ D.iwahoriSubgroup F := by
    intro s
    let tW : D.weylSubgroup F := ⟨D.torusPoints F
      (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)), D.torusPoints_mem_weylSubgroup F _⟩
    change ((D.affineSimpleRep F π a * tW * (D.affineSimpleRep F π a)⁻¹ : D.weylSubgroup F) :
      D.points F) ∈ D.iwahoriSubgroup F
    rw [← D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F, map_mul, map_mul, map_inv]
    have ht1 : D.affineWeylProj F tW = 1 :=
      (D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F tW).mpr
        (D.torusPoints_unitsMap_mem_iwahoriSubgroup F s)
    rw [ht1, mul_one, mul_inv_cancel]
  have hconj_aff : ∀ p : Fin t.numRoots × ℤ, IsAffineRootPos P b p →
      p ≠ wallParam P b a →
      p ≠ (P.reflectionPerm (wallParam P b a).1 (wallParam P b a).1, -(wallParam P b a).2) →
      ∀ x ∈ D.affRootSubgroup F π p,
        (D.affineSimpleRep F π a : D.points F) * x *
          (D.affineSimpleRep F π a : D.points F)⁻¹ ∈ D.iwahoriSubgroup F := by
    intro p hp hp1 hp2 x hx
    have h := (D.conj_affRootSubgroup F hπ (D.affineSimpleRep F π a) p x).mpr hx
    rw [D.affRootAct_affineSimpleRep_eq_affWallPerm F hπ a] at h
    have hp' : IsAffineRootPos P b (affWallPerm P (wallParam P b a).1 (wallParam P b a).2 p) :=
      (isAffineRootPos_affWallPerm_wallParam P b a hp1 hp2).mpr hp
    exact D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ hp' h
  rcases a with _ | j
  · obtain ⟨y, hy, hy_eq⟩ := (D.mem_iwahoriSubgroup_iff F _).mp (inv_mem hg)
    obtain ⟨uNeg, huNeg, hker, s, uPos, huPos, rfl⟩ :=
      D.exists_iwahoriIntegral_factorization F ((D.mem_iwahoriIntegralSubgroup_iff F y).mpr hy)
    obtain ⟨v, hv_max, hv_eq⟩ :=
      D.exists_prod_maximalIdeal_of_mem_negativePoints_ker F huNeg hker
    let negθ := P.reflectionPerm b.highestRoot b.highestRoot
    have hnegθ_mem : negθ ∈ negRoots P b := by
      rw [mem_negRoots, b.isPos_iff, b.height_reflectionPerm, P.pairingIn_same]
      have hθ := b.isPos_iff.mp b.isPos_highestRoot
      omega
    have huNeg_split : uNeg = D.rootSubgroupPoints negθ 𝒪[F] (ofAdd (v negθ)) *
        ((D.sortedNegRoots.erase negθ).map
          fun γ => D.rootSubgroupPoints γ 𝒪[F] (ofAdd (v γ))).prod := by
      rw [hv_eq]
      exact list_prod_map_eq_mul_erase_of_commute _ D.sortedNegRoots_nodup
        ((D.mem_sortedNegRoots_iff negθ).mpr hnegθ_mem) fun γ hγ =>
        D.commute_rootSubgroup_negHighestRoot 𝒪[F] ((D.mem_sortedNegRoots_iff γ).mp hγ) _ _
    let uNegRest : D.points 𝒪[F] :=
      ((D.sortedNegRoots.erase negθ).map
        fun γ => D.rootSubgroupPoints γ 𝒪[F] (ofAdd (v γ))).prod
    let u1 : D.points F :=
      D.integralPointsHom F (D.rootSubgroupPoints negθ 𝒪[F] (ofAdd (v negθ)))
    let g1 : D.points F := D.integralPointsHom F (uNegRest * D.torusPoints 𝒪[F] s * uPos)
    have hu1_mem : u1 ∈ D.affRootSubgroup F π (wallPosRoot P b none) := by
      rw [wallPosRoot_none, D.mem_affRootSubgroup_iff]
      have hmax := hv_max negθ hnegθ_mem
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
      obtain ⟨c, hc⟩ := hmax
      refine ⟨c, ?_⟩
      change D.integralPointsHom F (D.rootSubgroupPoints negθ 𝒪[F] (ofAdd (v negθ))) = _
      rw [D.integralPointsHom_rootSubgroupPoints]
      congr 1; congr 1
      rw [hc, Subring.coe_mul, neg_neg, zpow_one, hϖπ]
    have hg1_I : g1 ∈ D.iwahoriSubgroup F := by
      rw [show g1 = D.integralPointsHom F uNegRest *
          D.integralPointsHom F (D.torusPoints 𝒪[F] s) *
          D.integralPointsHom F uPos by simp [g1]]
      refine mul_mem (mul_mem ?_ ?_) ?_
      · rw [show D.integralPointsHom F uNegRest = ((D.sortedNegRoots.erase negθ).map
            fun γ => D.rootSubgroupPoints γ F (ofAdd (v γ : F))).prod by
          simp [uNegRest, map_list_prod, List.map_map, Function.comp_def]]
        refine Subgroup.list_prod_mem _ fun x hx => ?_
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
        exact D.rootSubgroupPoints_mem_iwahoriSubgroup_of_mem_maximalIdeal F γ
          (hv_max γ ((D.mem_sortedNegRoots_iff γ).mp (List.mem_of_mem_erase hγ)))
      · rw [D.integralPointsHom_torusPoints]
        exact D.torusPoints_unitsMap_mem_iwahoriSubgroup F s
      · exact (D.mem_iwahoriSubgroup_iff F _).mpr
          ⟨uPos, (D.mem_iwahoriIntegralSubgroup_iff F uPos).mp
            (D.positivePoints_le_iwahoriIntegralSubgroup F huPos), rfl⟩
    have hg1_conj : (D.affineSimpleRep F π none : D.points F) * g1 *
        (D.affineSimpleRep F π none : D.points F)⁻¹ ∈ D.iwahoriSubgroup F := by
      have hprod : (D.affineSimpleRep F π none : D.points F) * g1 *
            (D.affineSimpleRep F π none : D.points F)⁻¹ =
          ((D.affineSimpleRep F π none : D.points F) * D.integralPointsHom F uNegRest *
            (D.affineSimpleRep F π none : D.points F)⁻¹) *
          ((D.affineSimpleRep F π none : D.points F) *
            D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)) *
            (D.affineSimpleRep F π none : D.points F)⁻¹) *
          ((D.affineSimpleRep F π none : D.points F) * D.integralPointsHom F uPos *
            (D.affineSimpleRep F π none : D.points F)⁻¹) := by
        simp only [g1, map_mul, D.integralPointsHom_torusPoints]; group
      rw [hprod]
      refine mul_mem (mul_mem ?_ (hconj_tor s)) ?_
      · rw [show D.integralPointsHom F uNegRest = ((D.sortedNegRoots.erase negθ).map
            fun γ => D.rootSubgroupPoints γ F (ofAdd (v γ : F))).prod by
          simp [uNegRest, map_list_prod, List.map_map, Function.comp_def]]
        have hconj_list : (D.affineSimpleRep F π none : D.points F) *
              ((D.sortedNegRoots.erase negθ).map
                fun γ => D.rootSubgroupPoints γ F (ofAdd (v γ : F))).prod *
              (D.affineSimpleRep F π none : D.points F)⁻¹ =
            ((D.sortedNegRoots.erase negθ).map fun γ =>
              (D.affineSimpleRep F π none : D.points F) *
                D.rootSubgroupPoints γ F (ofAdd (v γ : F)) *
                (D.affineSimpleRep F π none : D.points F)⁻¹).prod := by
          rw [← MulAut.conj_apply (D.affineSimpleRep F π none : D.points F), map_list_prod,
            List.map_map]
          rfl
        rw [hconj_list]
        refine Subgroup.list_prod_mem _ fun x hx => ?_
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
        have hne : γ ≠ negθ := ((D.sortedNegRoots_nodup).mem_erase_iff.mp hγ).1
        have hmax := hv_max γ ((D.mem_sortedNegRoots_iff γ).mp (List.mem_of_mem_erase hγ))
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
        obtain ⟨c, hc⟩ := hmax
        have hx_aff : D.rootSubgroupPoints γ F (ofAdd (v γ : F)) ∈
            D.affRootSubgroup F π (γ, -1) :=
          (D.mem_affRootSubgroup_iff F π _ _).mpr ⟨c, by
            congr 1; congr 1; rw [hc, Subring.coe_mul, neg_neg, zpow_one, hϖπ]⟩
        exact hconj_aff (γ, -1) ((isAffineRootPos_iff P b _).mpr (Or.inl (by norm_num)))
          (by simp [wallParam_none]) (by simp [wallParam_none, negθ, hne]) _ hx_aff
      · obtain ⟨up, hup⟩ := (D.mem_positivePoints_iff_exists_prod 𝒪[F] D.sortedPosRoots
          D.sortedPosRoots_nodup (fun γ => D.mem_sortedPosRoots_iff γ) uPos).mp huPos
        rw [← hup, map_list_prod, List.map_map]
        have hconj_list : (D.affineSimpleRep F π none : D.points F) *
              (D.sortedPosRoots.map (D.integralPointsHom F ∘
                fun γ => D.rootSubgroupPoints γ 𝒪[F] (ofAdd (up γ)))).prod *
              (D.affineSimpleRep F π none : D.points F)⁻¹ =
            (D.sortedPosRoots.map fun γ =>
              (D.affineSimpleRep F π none : D.points F) *
                D.rootSubgroupPoints γ F (ofAdd (up γ : F)) *
                (D.affineSimpleRep F π none : D.points F)⁻¹).prod := by
          rw [← MulAut.conj_apply (D.affineSimpleRep F π none : D.points F), map_list_prod,
            List.map_map]
          simp only [Function.comp_def, D.integralPointsHom_rootSubgroupPoints, MulAut.conj_apply]
        rw [hconj_list]
        refine Subgroup.list_prod_mem _ fun x hx => ?_
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
        have hγpos : b.IsPos γ := (mem_posRoots P b γ).mp ((D.mem_sortedPosRoots_iff γ).mp hγ)
        have hx_aff : D.rootSubgroupPoints γ F (ofAdd (up γ : F)) ∈
            D.affRootSubgroup F π (γ, 0) :=
          (D.mem_affRootSubgroup_iff F π _ _).mpr ⟨up γ, by simp⟩
        exact hconj_aff (γ, 0)
          ((isAffineRootPos_iff P b _).mpr (Or.inr ⟨rfl, b.isPos_iff.mp hγpos⟩))
          (by simp [wallParam_none]) (by simp [wallParam_none]) _ hx_aff
    have hg_eq : g = g1⁻¹ * u1⁻¹ := by
      have hinv_eq : g⁻¹ = u1 * g1 := by
        rw [← hy_eq, huNeg_split]
        simp only [u1, g1, uNegRest, map_mul]; group
      rw [← inv_inv g, hinv_eq, mul_inv_rev]
    refine ⟨g1⁻¹, inv_mem hg1_I, u1⁻¹, inv_mem hu1_mem, hg_eq, ?_⟩
    have hconj_inv : (D.affineSimpleRep F π none : D.points F) * g1⁻¹ *
        (D.affineSimpleRep F π none : D.points F)⁻¹ =
        ((D.affineSimpleRep F π none : D.points F) * g1 *
          (D.affineSimpleRep F π none : D.points F)⁻¹)⁻¹ := by group
    rw [hconj_inv]
    exact inv_mem hg1_conj
  · obtain ⟨y, hy, rfl⟩ := (D.mem_iwahoriSubgroup_iff F _).mp hg
    obtain ⟨uNeg, huNeg, hker, s, uPos, huPos, rfl⟩ :=
      D.exists_iwahoriIntegral_factorization F ((D.mem_iwahoriIntegralSubgroup_iff F y).mpr hy)
    classical
    let S : Finset (Fin t.numRoots) := (Finset.univ.filter fun γ => γ ∈ posRoots P b).erase j.1
    let Tset : Finset (Fin t.numRoots) := {j.1}
    have hdisj : Disjoint S Tset := by simp [S, Tset]
    have hcover : ∀ γ, γ ∈ S ∨ γ ∈ Tset ↔ γ ∈ posRoots P b := by
      intro γ
      simp only [S, Tset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro (⟨_, h⟩ | rfl)
        · exact h
        · exact (mem_posRoots P b _).mpr (b.isPos_of_mem_support j.2)
      · intro h; by_cases hγ : γ = j.1 <;> simp [hγ, h]
    obtain ⟨uS, huS, uT, huT, huST⟩ :=
      D.exists_mul_of_mem_positivePoints_partition 𝒪[F] S Tset hdisj hcover huPos
    let g' : D.points F := D.integralPointsHom F (uNeg * D.torusPoints 𝒪[F] s * uS)
    let u : D.points F := D.integralPointsHom F uT
    have hu_aff : u ∈ D.affRootSubgroup F π (wallPosRoot P b (some j)) := by
      rw [wallPosRoot_some, D.mem_affRootSubgroup_iff]
      simp only [Tset, Finset.mem_singleton, iSup_iSup_eq_left] at huT
      obtain ⟨c, hc⟩ := huT
      refine ⟨toAdd c, ?_⟩
      change D.integralPointsHom F uT = _
      rw [← hc, ← ofAdd_toAdd c, D.integralPointsHom_rootSubgroupPoints]
      simp
    have huS_pos : uS ∈ D.positivePoints 𝒪[F] := by
      have hle :
          (⨆ γ ∈ S, (D.rootSubgroupPoints γ 𝒪[F]).range) ≤ D.positivePoints 𝒪[F] := by
        refine iSup₂_le fun γ hγ => ?_
        rintro _ ⟨c, rfl⟩
        exact D.positivePoints_le_iff.mp le_rfl γ
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hγ)).2 c
      exact hle huS
    have hg'_I : g' ∈ D.iwahoriSubgroup F := by
      refine (D.mem_iwahoriSubgroup_iff F _).mpr ⟨uNeg * D.torusPoints 𝒪[F] s * uS, ?_, rfl⟩
      rw [map_mul, map_mul, hker, one_mul]
      exact mul_mem
        ((D.mem_iwahoriIntegralSubgroup_iff F _).mp (D.torusPoints_mem_iwahoriIntegralSubgroup F s))
        ((D.mem_iwahoriIntegralSubgroup_iff F _).mp
          (D.positivePoints_le_iwahoriIntegralSubgroup F huS_pos))
    have hg'_conj : (D.affineSimpleRep F π (some j) : D.points F) * g' *
        (D.affineSimpleRep F π (some j) : D.points F)⁻¹ ∈ D.iwahoriSubgroup F := by
      have hprod : (D.affineSimpleRep F π (some j) : D.points F) * g' *
            (D.affineSimpleRep F π (some j) : D.points F)⁻¹ =
          ((D.affineSimpleRep F π (some j) : D.points F) * D.integralPointsHom F uNeg *
            (D.affineSimpleRep F π (some j) : D.points F)⁻¹) *
          ((D.affineSimpleRep F π (some j) : D.points F) *
            D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)) *
            (D.affineSimpleRep F π (some j) : D.points F)⁻¹) *
          ((D.affineSimpleRep F π (some j) : D.points F) * D.integralPointsHom F uS *
            (D.affineSimpleRep F π (some j) : D.points F)⁻¹) := by
        simp only [g', map_mul, D.integralPointsHom_torusPoints]; group
      rw [hprod]
      refine mul_mem (mul_mem ?_ (hconj_tor s)) ?_
      · obtain ⟨v, hv_max, hv_eq⟩ :=
          D.exists_prod_maximalIdeal_of_mem_negativePoints_ker F huNeg hker
        rw [hv_eq, map_list_prod, List.map_map]
        have hconj_list : (D.affineSimpleRep F π (some j) : D.points F) *
              (D.sortedNegRoots.map (D.integralPointsHom F ∘
                fun γ => D.rootSubgroupPoints γ 𝒪[F] (ofAdd (v γ)))).prod *
              (D.affineSimpleRep F π (some j) : D.points F)⁻¹ =
            (D.sortedNegRoots.map fun γ =>
              (D.affineSimpleRep F π (some j) : D.points F) *
                D.rootSubgroupPoints γ F (ofAdd (v γ : F)) *
                (D.affineSimpleRep F π (some j) : D.points F)⁻¹).prod := by
          rw [← MulAut.conj_apply (D.affineSimpleRep F π (some j) : D.points F), map_list_prod,
            List.map_map]
          simp only [Function.comp_def, D.integralPointsHom_rootSubgroupPoints, MulAut.conj_apply]
        rw [hconj_list]
        refine Subgroup.list_prod_mem _ fun x hx => ?_
        obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
        have hmax := hv_max γ ((D.mem_sortedNegRoots_iff γ).mp hγ)
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
        obtain ⟨c, hc⟩ := hmax
        have hx_aff : D.rootSubgroupPoints γ F (ofAdd (v γ : F)) ∈
            D.affRootSubgroup F π (γ, -1) :=
          (D.mem_affRootSubgroup_iff F π _ _).mpr ⟨c, by
            congr 1; congr 1; rw [hc, Subring.coe_mul, neg_neg, zpow_one, hϖπ]⟩
        exact hconj_aff (γ, -1) ((isAffineRootPos_iff P b _).mpr (Or.inl (by norm_num)))
          (by simp [wallParam_some]) (by simp [wallParam_some]) _ hx_aff
      · have hle : (⨆ γ ∈ S, (D.rootSubgroupPoints γ 𝒪[F]).range) ≤
            Subgroup.comap
              ((MulAut.conj (D.affineSimpleRep F π (some j) : D.points F)).toMonoidHom.comp
                (D.integralPointsHom F))
              (D.iwahoriSubgroup F) := by
          refine iSup₂_le fun γ hγ => ?_
          rintro _ ⟨c, rfl⟩
          change (D.affineSimpleRep F π (some j) : D.points F) *
              D.integralPointsHom F (D.rootSubgroupPoints γ 𝒪[F] c) *
              (D.affineSimpleRep F π (some j) : D.points F)⁻¹ ∈ D.iwahoriSubgroup F
          rw [← ofAdd_toAdd c, D.integralPointsHom_rootSubgroupPoints]
          have hγne : γ ≠ j.1 := (Finset.mem_erase.mp hγ).1
          have hγpos : b.IsPos γ :=
            (mem_posRoots P b γ).mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hγ)).2
          have hγne_neg : γ ≠ P.reflectionPerm j.1 j.1 := by
            intro hneg
            have h1 := b.isPos_iff.mp hγpos
            have h2 := b.isPos_iff.mp (b.isPos_of_mem_support j.2)
            rw [hneg, b.height_reflectionPerm, P.pairingIn_same] at h1
            omega
          have hx_aff : D.rootSubgroupPoints γ F (ofAdd ((toAdd c : 𝒪[F]) : F)) ∈
              D.affRootSubgroup F π (γ, 0) :=
            (D.mem_affRootSubgroup_iff F π _ _).mpr ⟨toAdd c, by simp⟩
          exact hconj_aff (γ, 0)
            ((isAffineRootPos_iff P b _).mpr (Or.inr ⟨rfl, b.isPos_iff.mp hγpos⟩))
            (by simp [wallParam_some, hγne]) (by simp [wallParam_some, hγne_neg]) _ hx_aff
        exact hle huS
    refine ⟨g', hg'_I, u, hu_aff, ?_, hg'_conj⟩
    simp only [g', u, ← map_mul, mul_assoc, huST]

/-- **Tits multiplication axiom for affine simple reflections**:
`(I n_a I)(I n I) ⊆ I (n_a n) I ∪ I n I` for every `n ∈ N(F)`. -/
theorem mul_doubleCoset_subset_affineSimpleRep (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support)
    (n : D.weylSubgroup F) :
    DoubleCoset.doubleCoset (D.affineSimpleRep F π a : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) *
      DoubleCoset.doubleCoset (n : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ⊆
      DoubleCoset.doubleCoset ((D.affineSimpleRep F π a * n : D.weylSubgroup F) : D.points F)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) ∪
      DoubleCoset.doubleCoset (n : D.points F) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let I := D.iwahoriSubgroup F
  let na := D.affineSimpleRep F π a
  rintro x ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  dsimp only
  obtain ⟨i₁, hi₁, i₂, hi₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₁
  obtain ⟨i₃, hi₃, i₄, hi₄, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hy₂
  obtain ⟨g', hg', u, hu, hsplit, hg'_conj⟩ :=
    D.exists_iwahori_split F hπ a (mul_mem hi₂ hi₃)
  have hmid : i₁ * (na : D.points F) * i₂ * (i₃ * (n : D.points F) * i₄) =
      (i₁ * ((na : D.points F) * g' * (na : D.points F)⁻¹)) *
        ((na : D.points F) * u * (n : D.points F)) * i₄ := by
    have h1 : i₂ * i₃ = g' * u := hsplit
    calc i₁ * (na : D.points F) * i₂ * (i₃ * (n : D.points F) * i₄)
        = i₁ * (na : D.points F) * (i₂ * i₃) * (n : D.points F) * i₄ := by group
      _ = i₁ * (na : D.points F) * (g' * u) * (n : D.points F) * i₄ := by rw [h1]
      _ = _ := by group
  rw [hmid]
  set iL0 := i₁ * ((na : D.points F) * g' * (na : D.points F)⁻¹)
  have hiL0 : iL0 ∈ I := mul_mem hi₁ hg'_conj
  let q := affRootAct P (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n⁻¹).2).1
    (wallPosRoot P b a)
  by_cases hq : IsAffineRootPos P b q
  · left
    have hu_conj : (n : D.points F)⁻¹ * u * (n : D.points F) ∈ I := by
      have h := (D.conj_affRootSubgroup F hπ n⁻¹ (wallPosRoot P b a) u).mpr hu
      simp only [Subgroup.coe_inv, inv_inv] at h
      exact D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ hq h
    refine DoubleCoset.mem_doubleCoset.mpr ⟨iL0, hiL0,
      ((n : D.points F)⁻¹ * u * (n : D.points F)) * i₄, mul_mem hu_conj hi₄, ?_⟩
    simp only [Subgroup.coe_mul, na]; group
  · rcases D.exists_rankOne_exchange F hπ a hu with hu_conj | ⟨iL, hiL, v, hv, hexch⟩
    · left
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨iL0 * ((na : D.points F) * u * (na : D.points F)⁻¹),
          mul_mem hiL0 hu_conj, i₄, hi₄, ?_⟩
      simp only [Subgroup.coe_mul, na]; group
    · right
      have hneg_pos : IsAffineRootPos P b (affRootNeg P q) := by
        rcases isAffineRootPos_xor_neg P b q.1 q.2 with ⟨hp, _⟩ | ⟨hneg, _⟩
        · exact absurd hp hq
        · rwa [affRootNeg_eq (ht := ht)]
      have hv_conj : (n : D.points F)⁻¹ * v * (n : D.points F) ∈ I := by
        have h := (D.conj_affRootSubgroup F hπ n⁻¹ (affRootNeg P (wallPosRoot P b a)) v).mpr hv
        simp only [Subgroup.coe_inv, inv_inv] at h
        rw [affRootAct_affRootNeg (ht := ht)] at h
        exact D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ hneg_pos h
      refine DoubleCoset.mem_doubleCoset.mpr
        ⟨iL0 * iL, mul_mem hiL0 hiL, ((n : D.points F)⁻¹ * v * (n : D.points F)) * i₄,
          mul_mem hv_conj hi₄, ?_⟩
      rw [hexch]; group

/-- **Tits nondegeneracy axiom**: no affine simple reflection normalizes `I`. -/
theorem exists_conj_not_mem_affineSimpleRep (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (a : Option (t.rationalBase ht).support) :
    ∃ b ∈ D.iwahoriSubgroup F,
      (D.affineSimpleRep F π a : D.points F) * b * (D.affineSimpleRep F π a : D.points F)⁻¹ ∉
        D.iwahoriSubgroup F := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let rb := t.rationalBase ht
  let p := wallPosRoot P rb a
  refine ⟨D.rootSubgroupPoints p.1 F (ofAdd (((π ^ (-p.2) : Fˣ) : F) * ((1 : 𝒪[F]) : F))),
    D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ
      (isAffineRootPos_wallPosRoot P rb a)
      ((D.mem_affRootSubgroup_iff F π _ _).mpr ⟨1, rfl⟩), ?_⟩
  have hiff := D.conj_wallPosRoot_mem_iwahoriSubgroup_iff F hπ a 1
  dsimp only at hiff
  rw [hiff]
  exact fun h1 => ((IsLocalRing.mem_maximalIdeal _).mp h1) isUnit_one

end AffineSimpleAndTitsAxioms

end TauCeti.DynkinType.ChevalleyDatum
