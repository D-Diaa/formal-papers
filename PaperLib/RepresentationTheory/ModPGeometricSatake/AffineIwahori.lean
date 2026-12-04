module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.AffineWeyl
public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyPoints
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.PGroup
public import TauCeti.NumberTheory.LocalField.Uniformizer

/-!
# Iwahori Subgroup, Extended Affine Weyl Projection, and Mod-`p` Index

Constructs the Iwahori subgroup `D.iwahoriSubgroup F ≤ G(𝒪[F]) ≤ G(F)` for a Chevalley datum `D`
over a non-Archimedean local field `F`, proves its big-cell Iwahori factorization, establishes
`IsHeckeTriple ⊤ I I` and `[K : I] ≡ 1 (mod p)`, defines the canonical uniformizer-independent
projection `D.affineWeylProj F : D.weylSubgroup F →* D.extAffineWeylSubgroup`, and proves the
affine root subgroup conjugation law together with `Ω_D`-normalization of `I`.

## Main declarations

* `TauCeti.DynkinType.ChevalleyDatum.integralPointsHom`,
  `TauCeti.DynkinType.ChevalleyDatum.residuePointsHom`,
  `TauCeti.DynkinType.ChevalleyDatum.iwahoriIntegralSubgroup`,
  `TauCeti.DynkinType.ChevalleyDatum.iwahoriSubgroup`
* `TauCeti.DynkinType.ChevalleyDatum.exists_iwahoriIntegral_factorization`
* `TauCeti.DynkinType.ChevalleyDatum.isHeckeTriple_iwahoriSubgroup`,
  `TauCeti.DynkinType.ChevalleyDatum.relIndex_iwahoriSubgroup_modEq_one`,
  `TauCeti.DynkinType.ChevalleyDatum.cast_relIndex_iwahoriSubgroup_eq_one`
* `TauCeti.DynkinType.ChevalleyDatum.torusVal`,
  `TauCeti.DynkinType.ChevalleyDatum.affineWeylProj`,
  `TauCeti.DynkinType.ChevalleyDatum.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup`
* `TauCeti.DynkinType.ChevalleyDatum.affRootSubgroup`,
  `TauCeti.DynkinType.ChevalleyDatum.conj_affRootSubgroup`,
  `TauCeti.DynkinType.ChevalleyDatum.mem_normalizer_iwahoriSubgroup_of_mem_alcoveStabSubgroup`
-/

public section

open TauCeti Multiplicative
open RootPairing.AffineCoxeter
open scoped ValuativeRel Pointwise

namespace TauCeti.DynkinType.ChevalleyDatum

universe u

/-! ### Part 1: Integral Points, Residue Reduction, and Iwahori Subgroup -/

section IwahoriDef

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Canonical inclusion `G(𝒪[F]) →* G(F)` induced by `𝒪[F].subtype`. -/
noncomputable def integralPointsHom (F : Type u) [Field F] [ValuativeRel F] :
    D.points 𝒪[F] →* D.points F :=
  (D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype

theorem integralPointsHom_def (F : Type u) [Field F] [ValuativeRel F] :
    D.integralPointsHom F =
      (D.pointsPresentation 𝒪[F]).map (D.pointsPresentation F) 𝒪[F].subtype := (rfl)

/-- Canonical reduction homomorphism `G(𝒪[F]) →* G(𝓀[F])` induced by `IsLocalRing.residue 𝒪[F]`. -/
noncomputable def residuePointsHom (F : Type u) [Field F] [ValuativeRel F] :
    D.points 𝒪[F] →* D.points 𝓀[F] :=
  (D.pointsPresentation 𝒪[F]).map (D.pointsPresentation 𝓀[F]) (IsLocalRing.residue 𝒪[F])

theorem residuePointsHom_def (F : Type u) [Field F] [ValuativeRel F] :
    D.residuePointsHom F =
      (D.pointsPresentation 𝒪[F]).map (D.pointsPresentation 𝓀[F])
        (IsLocalRing.residue 𝒪[F]) := (rfl)

theorem integralPointsHom_injective (F : Type u) [Field F] [ValuativeRel F] :
    Function.Injective (D.integralPointsHom F) := by
  intro x y hxy
  apply Subtype.ext
  apply Units.ext
  ext i j
  have hmat := congrArg (fun g : D.points F =>
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) F) : Matrix (Fin D.dim) (Fin D.dim) F) i j) hxy
  have hx := GeneralLinear.IntegralPointsPresentation.coe_map_apply
    (D.pointsPresentation 𝒪[F]) (D.pointsPresentation F) 𝒪[F].subtype x i j
  have hy := GeneralLinear.IntegralPointsPresentation.coe_map_apply
    (D.pointsPresentation 𝒪[F]) (D.pointsPresentation F) 𝒪[F].subtype y i j
  exact hx.symm.trans (hmat.trans hy)

@[simp]
theorem integralPointsHom_rootSubgroupPoints (F : Type u) [Field F] [ValuativeRel F]
    (γ : Fin t.numRoots) (a : 𝒪[F]) :
    D.integralPointsHom F (D.rootSubgroupPoints γ 𝒪[F] (ofAdd a)) =
      D.rootSubgroupPoints γ F (ofAdd (a : F)) := by
  simpa [integralPointsHom] using D.map_rootSubgroupPoints 𝒪[F].subtype γ (ofAdd a)

@[simp]
theorem integralPointsHom_torusPoints (F : Type u) [Field F] [ValuativeRel F]
    (s : Fin t.rank → 𝒪[F]ˣ) :
    D.integralPointsHom F (D.torusPoints 𝒪[F] s) =
      D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)) := by
  simpa [integralPointsHom] using D.map_torusPoints 𝒪[F].subtype s

@[simp]
theorem integralPointsHom_weylRep (F : Type u) [Field F] [ValuativeRel F]
    (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    D.integralPointsHom F (D.weylRep 𝒪[F] w) = D.weylRep F w :=
  D.map_weylRep 𝒪[F].subtype w

@[simp]
theorem residuePointsHom_rootSubgroupPoints (F : Type u) [Field F] [ValuativeRel F]
    (γ : Fin t.numRoots) (a : 𝒪[F]) :
    D.residuePointsHom F (D.rootSubgroupPoints γ 𝒪[F] (ofAdd a)) =
      D.rootSubgroupPoints γ 𝓀[F] (ofAdd (IsLocalRing.residue 𝒪[F] a)) := by
  simpa [residuePointsHom] using D.map_rootSubgroupPoints (IsLocalRing.residue 𝒪[F]) γ (ofAdd a)

@[simp]
theorem residuePointsHom_torusPoints (F : Type u) [Field F] [ValuativeRel F]
    (s : Fin t.rank → 𝒪[F]ˣ) :
    D.residuePointsHom F (D.torusPoints 𝒪[F] s) =
      D.torusPoints 𝓀[F] (fun k => Units.map (IsLocalRing.residue 𝒪[F]).toMonoidHom (s k)) := by
  simpa [residuePointsHom] using D.map_torusPoints (IsLocalRing.residue 𝒪[F]) s

@[simp]
theorem residuePointsHom_weylRep (F : Type u) [Field F] [ValuativeRel F]
    (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    D.residuePointsHom F (D.weylRep 𝒪[F] w) = D.weylRep 𝓀[F] w :=
  D.map_weylRep (IsLocalRing.residue 𝒪[F]) w

theorem residuePointsHom_surjective (F : Type u) [Field F] [ValuativeRel F] :
    Function.Surjective (D.residuePointsHom F) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← D.generatedSubgroup_eq_top_of_isLocalRing 𝓀[F],
    D.generatedSubgroup_le_iff 𝓀[F]]
  refine ⟨fun γ u => ?_, fun s => ?_⟩
  · obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (toAdd u)
    refine ⟨D.rootSubgroupPoints γ 𝒪[F] (ofAdd a), ?_⟩
    rw [D.residuePointsHom_rootSubgroupPoints, ha, ofAdd_toAdd]
  · have hlift : ∀ k : Fin t.rank, ∃ u : 𝒪[F]ˣ,
        Units.map (IsLocalRing.residue 𝒪[F]).toMonoidHom u = s k := by
      intro k
      obtain ⟨a, ha⟩ := IsLocalRing.residue_surjective (s k : 𝓀[F])
      have hua : IsUnit a := by
        rw [← IsLocalRing.notMem_maximalIdeal]
        intro hmem
        have h0 : IsLocalRing.residue 𝒪[F] a = 0 :=
          (IsLocalRing.residue_eq_zero_iff a).mpr hmem
        rw [ha] at h0
        exact (s k).ne_zero h0
      exact ⟨hua.unit, Units.ext (by simpa using ha)⟩
    choose u hu using hlift
    refine ⟨D.torusPoints 𝒪[F] u, ?_⟩
    rw [D.residuePointsHom_torusPoints]
    congr 1; exact funext hu

/-- The integral Iwahori subgroup `I₀ ≤ G(𝒪[F])`: preimage of `B(𝓀[F])` under reduction. -/
noncomputable def iwahoriIntegralSubgroup (F : Type u) [Field F] [ValuativeRel F] :
    Subgroup (D.points 𝒪[F]) :=
  (D.borelSubgroup 𝓀[F]).comap (D.residuePointsHom F)

@[simp]
theorem mem_iwahoriIntegralSubgroup_iff (F : Type u) [Field F] [ValuativeRel F]
    (x : D.points 𝒪[F]) :
    x ∈ D.iwahoriIntegralSubgroup F ↔ D.residuePointsHom F x ∈ D.borelSubgroup 𝓀[F] :=
  Iff.rfl

/-- The Iwahori subgroup `I ≤ G(F)`: image of `I₀` under `D.integralPointsHom F`. -/
noncomputable def iwahoriSubgroup (F : Type u) [Field F] [ValuativeRel F] :
    Subgroup (D.points F) :=
  (D.iwahoriIntegralSubgroup F).map (D.integralPointsHom F)

@[simp]
theorem mem_iwahoriSubgroup_iff (F : Type u) [Field F] [ValuativeRel F] (g : D.points F) :
    g ∈ D.iwahoriSubgroup F ↔
      ∃ x : D.points 𝒪[F], D.residuePointsHom F x ∈ D.borelSubgroup 𝓀[F] ∧
        D.integralPointsHom F x = g :=
  Iff.rfl

theorem integralPointsHom_mem_iwahoriSubgroup_iff (F : Type u) [Field F] [ValuativeRel F]
    (x : D.points 𝒪[F]) :
    D.integralPointsHom F x ∈ D.iwahoriSubgroup F ↔ x ∈ D.iwahoriIntegralSubgroup F := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    rwa [← D.integralPointsHom_injective F hxy]
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem iwahoriSubgroup_le_integralRange (F : Type u) [Field F] [ValuativeRel F] :
    D.iwahoriSubgroup F ≤ (D.integralPointsHom F).range := by
  rintro g ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

theorem positivePoints_le_iwahoriIntegralSubgroup (F : Type u) [Field F] [ValuativeRel F] :
    D.positivePoints 𝒪[F] ≤ D.iwahoriIntegralSubgroup F := by
  rw [D.positivePoints_le_iff]
  intro γ hγ u
  rw [D.mem_iwahoriIntegralSubgroup_iff, ← ofAdd_toAdd u, D.residuePointsHom_rootSubgroupPoints]
  exact D.positivePoints_le_borelSubgroup 𝓀[F]
    (D.positivePoints_le_iff.mp le_rfl γ hγ _)

theorem torusPoints_mem_iwahoriIntegralSubgroup (F : Type u) [Field F] [ValuativeRel F]
    (s : Fin t.rank → 𝒪[F]ˣ) :
    D.torusPoints 𝒪[F] s ∈ D.iwahoriIntegralSubgroup F := by
  rw [D.mem_iwahoriIntegralSubgroup_iff, D.residuePointsHom_torusPoints]
  exact D.range_torusPoints_le_borelSubgroup 𝓀[F] ⟨_, rfl⟩

theorem torusPoints_unitsMap_mem_iwahoriSubgroup (F : Type u) [Field F] [ValuativeRel F]
    (s : Fin t.rank → 𝒪[F]ˣ) :
    D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (s k)) ∈ D.iwahoriSubgroup F :=
  ⟨D.torusPoints 𝒪[F] s, D.torusPoints_mem_iwahoriIntegralSubgroup F s,
    D.integralPointsHom_torusPoints F s⟩

theorem rootSubgroupPoints_mem_iwahoriSubgroup_of_isPos (F : Type u) [Field F] [ValuativeRel F]
    {γ : Fin t.numRoots} (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (a : 𝒪[F]) :
    D.rootSubgroupPoints γ F (ofAdd (a : F)) ∈ D.iwahoriSubgroup F :=
  ⟨D.rootSubgroupPoints γ 𝒪[F] (ofAdd a),
    D.positivePoints_le_iwahoriIntegralSubgroup F (D.positivePoints_le_iff.mp le_rfl γ hγ _),
    D.integralPointsHom_rootSubgroupPoints F γ a⟩

theorem rootSubgroupPoints_mem_iwahoriSubgroup_of_mem_maximalIdeal (F : Type u) [Field F]
    [ValuativeRel F] (γ : Fin t.numRoots) {a : 𝒪[F]} (ha : a ∈ IsLocalRing.maximalIdeal 𝒪[F]) :
    D.rootSubgroupPoints γ F (ofAdd (a : F)) ∈ D.iwahoriSubgroup F := by
  refine ⟨D.rootSubgroupPoints γ 𝒪[F] (ofAdd a), ?_, D.integralPointsHom_rootSubgroupPoints F γ a⟩
  change D.residuePointsHom F (D.rootSubgroupPoints γ 𝒪[F] (ofAdd a)) ∈ D.borelSubgroup 𝓀[F]
  rw [D.residuePointsHom_rootSubgroupPoints, (IsLocalRing.residue_eq_zero_iff a).mpr ha,
    ofAdd_zero, map_one]
  exact one_mem _

end IwahoriDef

/-! ### Part 2: Iwahori Big-Cell Factorization -/

section IwahoriFactorization

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- **Iwahori factorization**: every `x ∈ D.iwahoriIntegralSubgroup F` factors uniquely as
`uNeg * T(s) * uPos` with `uNeg ∈ U⁻(𝒪[F]) ∩ ker(residuePointsHom)`, `s : Fin t.rank → 𝒪[F]ˣ`,
and `uPos ∈ U⁺(𝒪[F])`; moreover the root coordinates of `uNeg` lie in `IsLocalRing.maximalIdeal`. -/
theorem exists_iwahoriIntegral_factorization (F : Type u) [Field F] [ValuativeRel F]
    {x : D.points 𝒪[F]} (hx : x ∈ D.iwahoriIntegralSubgroup F) :
    ∃ (uNeg : D.points 𝒪[F]) (_ : uNeg ∈ D.negativePoints 𝒪[F])
      (_ : D.residuePointsHom F uNeg = 1)
      (s : Fin t.rank → 𝒪[F]ˣ)
      (uPos : D.points 𝒪[F]) (_ : uPos ∈ D.positivePoints 𝒪[F]),
      x = uNeg * D.torusPoints 𝒪[F] s * uPos := by
  obtain ⟨uP_k, huP_k, s_k, hxk⟩ := (D.mem_borelSubgroup_iff 𝓀[F]).mp hx
  have hbig_k : D.residuePointsHom F x =
      1 * D.torusPoints 𝓀[F] s_k *
        ((D.torusPoints 𝓀[F] s_k)⁻¹ * uP_k * D.torusPoints 𝓀[F] s_k) := by
    rw [← hxk]; group
  have hconj_pos : (D.torusPoints 𝓀[F] s_k)⁻¹ * uP_k * D.torusPoints 𝓀[F] s_k ∈
      D.positivePoints 𝓀[F] := by
    have hcl : D.positivePoints 𝓀[F] ≤
        Subgroup.comap (MulAut.conj (D.torusPoints 𝓀[F] s_k)⁻¹).toMonoidHom
          (D.positivePoints 𝓀[F]) := by
      rw [D.positivePoints_le_iff]
      intro γ hγ v
      change (D.torusPoints 𝓀[F] s_k)⁻¹ * D.rootSubgroupPoints γ 𝓀[F] v *
          ((D.torusPoints 𝓀[F] s_k)⁻¹)⁻¹ ∈ D.positivePoints 𝓀[F]
      rw [← map_inv, ← ofAdd_toAdd v, D.torusPoints_conj_rootSubgroupPoints]
      exact D.positivePoints_le_iff.mp le_rfl γ hγ _
    simpa [MulAut.conj_apply] using hcl huP_k
  have hmin_k : ∀ i : Fin D.dim,
      IsUnit (((D.residuePointsHom F x : Matrix.GeneralLinearGroup (Fin D.dim) 𝓀[F]) :
        Matrix (Fin D.dim) (Fin D.dim) 𝓀[F]).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
    intro i
    rw [hbig_k]
    exact D.isUnit_leading_minors_of_bigCell (one_mem _) s_k hconj_pos i
  have hmin : ∀ i : Fin D.dim,
      IsUnit (((x : Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F]) :
        Matrix (Fin D.dim) (Fin D.dim) 𝒪[F]).toSquareBlockProp
          fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
    intro i
    apply isUnit_of_map_unit (IsLocalRing.residue 𝒪[F])
    have hmap_det :
        IsLocalRing.residue 𝒪[F]
          (((x : Matrix.GeneralLinearGroup (Fin D.dim) 𝒪[F]) :
            Matrix (Fin D.dim) (Fin D.dim) 𝒪[F]).toSquareBlockProp
              fun j => D.weightRankFun j ≤ D.weightRankFun i).det =
        (((D.residuePointsHom F x : Matrix.GeneralLinearGroup (Fin D.dim) 𝓀[F]) :
          Matrix (Fin D.dim) (Fin D.dim) 𝓀[F]).toSquareBlockProp
            fun j => D.weightRankFun j ≤ D.weightRankFun i).det := by
      rw [RingHom.map_det]
      congr 1
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.toSquareBlockProp]
      exact (GeneralLinear.IntegralPointsPresentation.coe_map_apply
        (D.pointsPresentation 𝒪[F]) (D.pointsPresentation 𝓀[F])
        (IsLocalRing.residue 𝒪[F]) x a.1 b.1).symm
    rw [hmap_det]
    exact hmin_k i
  obtain ⟨uNeg, huNeg, s, uPos, huPos, hfac⟩ :=
    D.exists_bigCell_factorization_of_isUnit_leading_minors x hmin
  have hres_uNeg : D.residuePointsHom F uNeg = 1 := by
    have hmem_neg : D.residuePointsHom F uNeg ∈ D.negativePoints 𝓀[F] :=
      D.map_negativePoints_le (IsLocalRing.residue 𝒪[F]) (Subgroup.mem_map_of_mem _ huNeg)
    have hmem_bor : D.residuePointsHom F uNeg ∈ D.borelSubgroup 𝓀[F] := by
      have hts : D.residuePointsHom F (D.torusPoints 𝒪[F] s) ∈ D.borelSubgroup 𝓀[F] :=
        D.torusPoints_mem_iwahoriIntegralSubgroup F s
      have hup : D.residuePointsHom F uPos ∈ D.borelSubgroup 𝓀[F] :=
        D.positivePoints_le_iwahoriIntegralSubgroup F huPos
      have hmul : D.residuePointsHom F uNeg =
          D.residuePointsHom F x * (D.residuePointsHom F uPos)⁻¹ *
            (D.residuePointsHom F (D.torusPoints 𝒪[F] s))⁻¹ := by
        rw [hfac, map_mul, map_mul]; group
      rw [hmul]
      exact mul_mem (mul_mem hx (inv_mem hup)) (inv_mem hts)
    have hbot : D.residuePointsHom F uNeg ∈ (⊥ : Subgroup (D.points 𝓀[F])) := by
      rw [← D.negativePoints_inf_borelSubgroup_eq_bot 𝓀[F]]
      exact ⟨hmem_neg, hmem_bor⟩
    exact Subgroup.mem_bot.mp hbot
  exact ⟨uNeg, huNeg, hres_uNeg, s, uPos, huPos, hfac⟩

/-- Every element of `U⁻(𝒪[F]) ∩ ker(residuePointsHom)` is a product of negative root subgroup
elements with parameters in `IsLocalRing.maximalIdeal 𝒪[F]`. -/
theorem exists_prod_maximalIdeal_of_mem_negativePoints_ker (F : Type u) [Field F] [ValuativeRel F]
    {uNeg : D.points 𝒪[F]} (huNeg : uNeg ∈ D.negativePoints 𝒪[F])
    (hker : D.residuePointsHom F uNeg = 1) :
    ∃ v : Fin t.numRoots → 𝒪[F],
      (∀ γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht),
        v γ ∈ IsLocalRing.maximalIdeal 𝒪[F]) ∧
      uNeg = (D.sortedNegRoots.map fun γ => D.rootSubgroupPoints γ 𝒪[F] (ofAdd (v γ))).prod := by
  obtain ⟨v, hv⟩ := (D.mem_negativePoints_iff_exists_prod 𝒪[F] D.sortedNegRoots
    D.sortedNegRoots_nodup (fun γ => D.mem_sortedNegRoots_iff γ) uNeg).mp huNeg
  refine ⟨v, fun γ hγ => ?_, hv.symm⟩
  rw [← IsLocalRing.residue_eq_zero_iff]
  have h1 : (D.sortedNegRoots.map fun δ =>
      D.rootSubgroupPoints δ 𝓀[F] (ofAdd (IsLocalRing.residue 𝒪[F] (v δ)))).prod =
      (D.sortedNegRoots.map fun δ => D.rootSubgroupPoints δ 𝓀[F] (ofAdd (0 : 𝓀[F]))).prod := by
    have hlhs : D.residuePointsHom F uNeg = (D.sortedNegRoots.map fun δ =>
        D.rootSubgroupPoints δ 𝓀[F] (ofAdd (IsLocalRing.residue 𝒪[F] (v δ)))).prod := by
      rw [← hv, map_list_prod, List.map_map]
      congr 1; refine List.map_congr_left fun δ _ => ?_
      exact D.residuePointsHom_rootSubgroupPoints F δ (v δ)
    have hrhs : (D.sortedNegRoots.map fun δ =>
        D.rootSubgroupPoints δ 𝓀[F] (ofAdd (0 : 𝓀[F]))).prod = 1 := by
      refine List.prod_eq_one fun y hy => ?_
      obtain ⟨δ, _, rfl⟩ := List.mem_map.mp hy
      rw [ofAdd_zero, map_one]
    rw [← hlhs, hker, hrhs]
  exact (D.list_prod_map_rootSubgroupPoints_neg_inj 𝓀[F] D.sortedNegRoots_nodup
    (fun δ hδ => (D.mem_sortedNegRoots_iff δ).mp hδ)).mp h1 γ ((D.mem_sortedNegRoots_iff γ).mpr hγ)

end IwahoriFactorization

/-! ### Part 3: Finite Bruhat Lift, Hecke Triple `IsHeckeTriple ⊤ I I`, and `[K : I] ≡ 1 (mod p)` -/

section IndexAndHeckeTriple

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

theorem relIndex_iwahoriSubgroup_eq_index_borel (F : Type u) [Field F] [ValuativeRel F] :
    (D.iwahoriSubgroup F).relIndex (D.integralPointsHom F).range =
      (D.borelSubgroup 𝓀[F]).index := by
  have hcomap : (D.iwahoriSubgroup F).comap (D.integralPointsHom F) =
      D.iwahoriIntegralSubgroup F := by
    ext x
    exact D.integralPointsHom_mem_iwahoriSubgroup_iff F x
  rw [← Subgroup.index_comap (H := D.iwahoriSubgroup F) (D.integralPointsHom F), hcomap,
    iwahoriIntegralSubgroup,
    (D.borelSubgroup 𝓀[F]).index_comap_of_surjective (D.residuePointsHom_surjective F)]

theorem finite_points_residueField (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : Finite (D.points 𝓀[F]) := by
  let _ : Finite 𝓀[F] := inferInstance
  let _ : Finite (Matrix (Fin D.dim) (Fin D.dim) 𝓀[F]) :=
    inferInstanceAs (Finite (Fin D.dim → Fin D.dim → 𝓀[F]))
  let _ : Finite (Matrix.GeneralLinearGroup (Fin D.dim) 𝓀[F]) :=
    Finite.of_injective (fun u : Matrix.GeneralLinearGroup (Fin D.dim) 𝓀[F] =>
      (u : Matrix (Fin D.dim) (Fin D.dim) 𝓀[F])) Units.val_injective
  exact Subtype.finite

theorem commensurable_iwahoriSubgroup_integralRange (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Subgroup.Commensurable (D.iwahoriSubgroup F) (D.integralPointsHom F).range := by
  let _ : Finite (D.points 𝓀[F]) := D.finite_points_residueField F
  refine ⟨?_, ?_⟩
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, D.relIndex_iwahoriSubgroup_eq_index_borel F]
    exact Subgroup.index_ne_zero_of_finite
  · rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero,
      Subgroup.relIndex_eq_one.mpr (D.iwahoriSubgroup_le_integralRange F)]
    exact one_ne_zero

/-- The Iwahori subgroup `I ≤ G(F)` forms a diagonal Hecke triple `IsHeckeTriple ⊤ I I`. -/
theorem isHeckeTriple_iwahoriSubgroup (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    IsHeckeTriple (⊤ : Submonoid (D.points F)) (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  have hK : IsHeckeTriple (⊤ : Submonoid (D.points F))
      (D.integralPointsHom F).range (D.integralPointsHom F).range :=
    D.isHeckeTriple_integralPoints F
  refine IsHeckeTriple.of_diagonal le_top ?_
  rw [Subgroup.Commensurable.eq (D.commensurable_iwahoriSubgroup_integralRange F)]
  exact hK.le_commensurator_right

private theorem exists_posRoot_mapped_neg_of_ne_one (D : ChevalleyDatum t ht)
    {w : (t.simplyConnectedRootDatum ht).weylGroup} (hw : w ≠ 1) :
    ∃ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      (t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ ∈
        negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  by_contra hall
  push Not at hall
  let wr := scToRatWeylEquiv (ht := ht) w
  have hwr_ne : wr ≠ 1 := fun h =>
    hw ((scToRatWeylEquiv (ht := ht)).injective (by simpa [wr] using h))
  have hsep_empty : affineSepSet P b ((D.finWeylAff wr⁻¹).1 (alcoveBasepoint P b)) = ∅ := by
    ext ⟨j, k⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hmem
    rw [mem_affineSepSet_iff_lt_lt, ← isAffineRootPos_iff_lt_alcoveBasepoint] at hmem
    rcases hmem with ⟨hpos, hlt⟩
    have hx₀ := alcoveBasepoint_mem P b
    have hact : P.root' j ((D.finWeylAff wr⁻¹).1 (alcoveBasepoint P b)) =
        P.root' (P.weylGroupToPerm wr j) (alcoveBasepoint P b) := by
      simp only [coe_finWeylAff, LinearEquiv.coe_toAffineEquiv]
      rw [root'_ratWeylCoweightHom, inv_inv]
    rw [hact] at hlt
    rw [isAffineRootPos_iff] at hpos
    rcases hpos with hk | ⟨rfl, hj⟩
    · have hk' : (k : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
      have hlo := RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hx₀ (P.weylGroupToPerm wr j)
      linarith
    · have hjpos : j ∈ posRoots P b := (mem_posRoots P b j).mpr ((b.isPos_iff).mpr hj)
      have hperm_inv : ∀ γ ∈ posRoots P b, P.weylGroupToPerm wr⁻¹ γ ∈ posRoots P b := by
        intro γ hγ
        have hnot := hall γ hγ
        rw [← weylGroupToPerm_scToRatWeylEquiv (ht := ht) w⁻¹, map_inv] at hnot
        rw [mem_posRoots]
        rwa [mem_negRoots, not_not] at hnot
      have hperm : P.weylGroupToPerm wr j ∈ posRoots P b := by
        have hfin : Finite (posRoots P b) := Subtype.finite
        let f : posRoots P b → posRoots P b :=
          fun x => ⟨P.weylGroupToPerm wr⁻¹ x.1, hperm_inv x.1 x.2⟩
        have hfinj : Function.Injective f := fun x y hxy =>
          Subtype.ext ((P.weylGroupToPerm wr⁻¹).injective (congrArg Subtype.val hxy))
        obtain ⟨⟨δ, hδ⟩, hδeq⟩ := Finite.surjective_of_injective hfinj ⟨j, hjpos⟩
        have hδeq' : P.weylGroupToPerm wr⁻¹ δ = j := congrArg Subtype.val hδeq
        have heq : P.weylGroupToPerm wr j = δ := by
          rw [← hδeq', ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Equiv.Perm.one_apply]
        rw [heq]; exact hδ
      have hgt := (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hx₀
        (P.weylGroupToPerm wr j) ((mem_posRoots P b _).mp hperm)).1
      simp only [Int.cast_zero] at hlt
      linarith
  have hlen0 : alcoveLength P b (D.finWeylAff wr⁻¹).1 = 0 := by
    rw [alcoveLength_def, hsep_empty, Set.ncard_empty]
  have h1 : (⟨(D.finWeylAff wr⁻¹).1, D.finWeylAff_mem_affineWeylGroup wr⁻¹⟩ :
      P.affineWeylGroup) = 1 := by
    rw [← (affineCoxeterSystem P b).length_eq_zero_iff, length_affineCoxeterSystem]
    exact hlen0
  have hwr1 : D.finWeylAff wr⁻¹ = 1 := Subtype.ext (show (D.finWeylAff wr⁻¹).1 = 1 from
    congrArg Subtype.val h1)
  have hwr_inv1 : wr⁻¹ = 1 := D.finWeylAff_injective (by rwa [map_one])
  exact hwr_ne (inv_eq_one.mp hwr_inv1)

/-- In characteristic `p`, the index `[K : I] = [G(𝓀[F]) : B(𝓀[F])]` satisfies `[K : I] ≡ 1 [MOD p]`
by the fixed-point congruence for the `p`-group `U⁺(𝓀[F])` acting on `G(𝓀[F]) / B(𝓀[F])`. -/
theorem relIndex_iwahoriSubgroup_modEq_one (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] :
    (D.iwahoriSubgroup F).relIndex (D.integralPointsHom F).range ≡ 1 [MOD p] := by
  rw [D.relIndex_iwahoriSubgroup_eq_index_borel F]
  let _ : Finite 𝓀[F] := inferInstance
  let _ : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  let _ : Finite (D.points 𝓀[F]) := D.finite_points_residueField F
  obtain ⟨f, _, hcard_k⟩ := FiniteField.card 𝓀[F] p
  -- 1. `D.positivePoints 𝓀[F]` is a `p`-group of cardinality `(Nat.card 𝓀[F]) ^ |Φ⁺|`.
  let ePos : ({γ // γ ∈ D.sortedPosRoots} → 𝓀[F]) ≃ D.positivePoints 𝓀[F] := by
    classical
    refine Equiv.ofBijective (fun u =>
      ⟨(D.sortedPosRoots.map fun γ => D.rootSubgroupPoints γ 𝓀[F]
          (ofAdd (if h : γ ∈ D.sortedPosRoots then u ⟨γ, h⟩ else 0))).prod,
        Subgroup.list_prod_mem _ fun y hy => by
          obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
          exact D.positivePoints_le_iff.mp le_rfl γ ((D.mem_sortedPosRoots_iff γ).mp hγ) _⟩)
      ⟨?_, ?_⟩
    · intro u₁ u₂ h
      have hval := congrArg Subtype.val h
      funext ⟨γ, hγ⟩
      have hpt := (D.list_prod_map_rootSubgroupPoints_pos_inj 𝓀[F] D.sortedPosRoots_nodup
        (fun δ hδ => (D.mem_sortedPosRoots_iff δ).mp hδ)).mp hval γ hγ
      simpa [hγ] using hpt
    · rintro ⟨g, hg⟩
      obtain ⟨u, hu⟩ := (D.mem_positivePoints_iff_exists_prod 𝓀[F] D.sortedPosRoots
        D.sortedPosRoots_nodup (fun δ => D.mem_sortedPosRoots_iff δ) g).mp hg
      refine ⟨fun ⟨γ, _⟩ => u γ, Subtype.ext ?_⟩
      change (D.sortedPosRoots.map fun γ => D.rootSubgroupPoints γ 𝓀[F]
          (ofAdd (if h : γ ∈ D.sortedPosRoots then u γ else 0))).prod = g
      rw [← hu]; congr 1
      refine List.map_congr_left fun γ hγ => ?_
      simp [hγ]
  have hcard_pos : Nat.card (D.positivePoints 𝓀[F]) =
      p ^ ((f : ℕ) * Nat.card {γ // γ ∈ D.sortedPosRoots}) := by
    rw [← Nat.card_congr ePos, Nat.card_fun, Nat.card_eq_fintype_card, hcard_k, ← pow_mul]
  have hP : IsPGroup p (D.positivePoints 𝓀[F]) := IsPGroup.of_card hcard_pos
  -- 2. The unique fixed point of `U⁺(𝓀[F])` acting on `G(𝓀[F]) ⧸ B(𝓀[F])` is `1`.
  let X := D.points 𝓀[F] ⧸ D.borelSubgroup 𝓀[F]
  have hfix : MulAction.fixedPoints (D.positivePoints 𝓀[F]) X =
      {((1 : D.points 𝓀[F]) : X)} := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
      constructor
      · intro hq
        have hg_gen : g ∈ D.generatedSubgroup 𝓀[F] := by
          rw [D.generatedSubgroup_eq_top_of_isLocalRing 𝓀[F]]; trivial
        obtain ⟨w, b₁, hb₁, b₂, hb₂, rfl⟩ := D.exists_bruhat_of_mem_generatedSubgroup 𝓀[F] hg_gen
        have hw1 : w = 1 := by
          by_contra hw
          obtain ⟨γ, hγpos, hγneg⟩ := D.exists_posRoot_mapped_neg_of_ne_one hw
          have hb₁_norm : ∀ u ∈ D.positivePoints 𝓀[F], b₁ * u * b₁⁻¹ ∈ D.positivePoints 𝓀[F] := by
            obtain ⟨u₁, hu₁, s₁, rfl⟩ := (D.mem_borelSubgroup_iff 𝓀[F]).mp hb₁
            intro u hu
            have hs : D.torusPoints 𝓀[F] s₁ * u * (D.torusPoints 𝓀[F] s₁)⁻¹ ∈
                D.positivePoints 𝓀[F] := by
              have hcl : D.positivePoints 𝓀[F] ≤
                  Subgroup.comap (MulAut.conj (D.torusPoints 𝓀[F] s₁)).toMonoidHom
                    (D.positivePoints 𝓀[F]) := by
                rw [D.positivePoints_le_iff]
                intro δ hδ v
                change D.torusPoints 𝓀[F] s₁ * D.rootSubgroupPoints δ 𝓀[F] v *
                    (D.torusPoints 𝓀[F] s₁)⁻¹ ∈ D.positivePoints 𝓀[F]
                rw [← ofAdd_toAdd v, D.torusPoints_conj_rootSubgroupPoints]
                exact D.positivePoints_le_iff.mp le_rfl δ hδ _
              exact hcl hu
            have hre : u₁ * D.torusPoints 𝓀[F] s₁ * u * (u₁ * D.torusPoints 𝓀[F] s₁)⁻¹ =
                u₁ * (D.torusPoints 𝓀[F] s₁ * u * (D.torusPoints 𝓀[F] s₁)⁻¹) * u₁⁻¹ := by group
            rw [hre]
            exact mul_mem (mul_mem hu₁ hs) (inv_mem hu₁)
          let u₀ : D.points 𝓀[F] := b₁ * D.rootSubgroupPoints γ 𝓀[F] (ofAdd 1) * b₁⁻¹
          have hu₀ : u₀ ∈ D.positivePoints 𝓀[F] :=
            hb₁_norm _ (D.positivePoints_le_iff.mp le_rfl γ hγpos _)
          have hfix0 := hq ⟨u₀, hu₀⟩
          change (↑(u₀ * (b₁ * D.weylRep 𝓀[F] w * b₂)) : X) =
              (↑(b₁ * D.weylRep 𝓀[F] w * b₂) : X) at hfix0
          rw [QuotientGroup.eq] at hfix0
          have hconj_mem :
              (D.weylRep 𝓀[F] w)⁻¹ * D.rootSubgroupPoints γ 𝓀[F] (ofAdd 1) *
                D.weylRep 𝓀[F] w ∈ D.borelSubgroup 𝓀[F] := by
            have hre : (D.weylRep 𝓀[F] w)⁻¹ * D.rootSubgroupPoints γ 𝓀[F] (ofAdd 1) *
                D.weylRep 𝓀[F] w =
                b₂ * ((u₀ * (b₁ * D.weylRep 𝓀[F] w * b₂))⁻¹ *
                  (b₁ * D.weylRep 𝓀[F] w * b₂))⁻¹ * b₂⁻¹ := by
              dsimp only [u₀]; group
            rw [hre]
            exact mul_mem (mul_mem hb₂ (inv_mem hfix0)) (inv_mem hb₂)
          obtain ⟨ε, hε⟩ := D.weylRep_inv_conj_rootSubgroupPoints 𝓀[F] w γ
          rw [hε 1] at hconj_mem
          have hmem_neg : D.rootSubgroupPoints
              ((t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ) 𝓀[F]
              (ofAdd (((ε : ℤ) : 𝓀[F]) * 1)) ∈ D.negativePoints 𝓀[F] :=
            D.rootSubgroupPoints_mem_negativePoints 𝓀[F] hγneg _
          have hbot : D.rootSubgroupPoints
              ((t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ) 𝓀[F]
              (ofAdd (((ε : ℤ) : 𝓀[F]) * 1)) = 1 := by
            refine Subgroup.mem_bot.mp ?_
            rw [← D.negativePoints_inf_borelSubgroup_eq_bot 𝓀[F]]
            exact ⟨hmem_neg, hconj_mem⟩
          rw [← map_one (D.rootSubgroupPoints _ 𝓀[F]), ← ofAdd_zero] at hbot
          have h0 : (((ε : ℤ) : 𝓀[F]) * 1) = 0 := by
            have hinj := D.rootSubgroupPoints_injective
              ((t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ) 𝓀[F] hbot
            simpa using congrArg toAdd hinj
          rcases Int.units_eq_one_or ε with hε1 | hε1 <;> simp [hε1] at h0
        have hw_bor : D.weylRep 𝓀[F] w ∈ D.borelSubgroup 𝓀[F] := by
          rw [hw1]
          have hproj : D.weylProjection 𝓀[F]
              ⟨D.weylRep 𝓀[F] 1, D.weylRep_mem_weylSubgroup 𝓀[F] 1⟩ = 1 :=
            D.weylProjection_weylRep 𝓀[F] 1
          exact D.range_torusPoints_le_borelSubgroup 𝓀[F]
            ((D.weylProjection_eq_one_iff_mem_range_torusPoints 𝓀[F] _).mp hproj)
        change (↑(b₁ * D.weylRep 𝓀[F] w * b₂) : X) = (↑(1 : D.points 𝓀[F]) : X)
        rw [QuotientGroup.eq]
        simpa using inv_mem (mul_mem (mul_mem hb₁ hw_bor) hb₂)
      · intro h1 ⟨u, hu⟩
        change (↑(u * g) : X) = (↑g : X)
        have hgB : g ∈ D.borelSubgroup 𝓀[F] := by
          change (↑g : X) = (↑(1 : D.points 𝓀[F]) : X) at h1
          rw [QuotientGroup.eq] at h1
          simpa using inv_mem h1
        rw [QuotientGroup.eq]
        have hre : (u * g)⁻¹ * g = g⁻¹ * u⁻¹ * g := by group
        rw [hre]
        exact mul_mem (mul_mem (inv_mem hgB) (inv_mem (D.positivePoints_le_borelSubgroup 𝓀[F] hu)))
          hgB
  -- 3. Apply `IsPGroup.card_modEq_card_fixedPoints`.
  have hmod := hP.card_modEq_card_fixedPoints X
  rw [hfix, Nat.card_coe_set_eq, Set.ncard_singleton] at hmod
  simpa only [Subgroup.index] using hmod

theorem cast_relIndex_iwahoriSubgroup_eq_one (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p : ℕ) [Fact p.Prime] [CharP 𝓀[F] p] :
    (((D.iwahoriSubgroup F).relIndex (D.integralPointsHom F).range : ℕ) : ZMod p) = 1 := by
  have hmod := D.relIndex_iwahoriSubgroup_modEq_one F p
  simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod

/-- Lifting finite Bruhat decomposition of `G(𝓀[F])` to `G(𝒪[F])`: every element of `K = G(𝒪[F])`
lies in `I * D.weylRep F w * I` for a unique `w : (t.simplyConnectedRootDatum ht).weylGroup`. -/
theorem existsUnique_weylRep_mem_doubleCoset_iwahori (F : Type u) [Field F] [ValuativeRel F]
    {g : D.points F} (hg : g ∈ (D.integralPointsHom F).range) :
    ∃! w : (t.simplyConnectedRootDatum ht).weylGroup,
      g ∈ DoubleCoset.doubleCoset (D.weylRep F w)
        (D.iwahoriSubgroup F) (D.iwahoriSubgroup F) := by
  obtain ⟨x, rfl⟩ := hg
  have hx_gen : D.residuePointsHom F x ∈ D.generatedSubgroup 𝓀[F] := by
    rw [D.generatedSubgroup_eq_top_of_isLocalRing 𝓀[F]]; trivial
  obtain ⟨w, b₁, hb₁, b₂, hb₂, hbruhat⟩ :=
    D.exists_bruhat_of_mem_generatedSubgroup 𝓀[F] hx_gen
  obtain ⟨y₁, hy₁⟩ := D.residuePointsHom_surjective F b₁
  let y₂ : D.points 𝒪[F] := (D.weylRep 𝒪[F] w)⁻¹ * y₁⁻¹ * x
  have hy₁I : y₁ ∈ D.iwahoriIntegralSubgroup F := by
    rw [D.mem_iwahoriIntegralSubgroup_iff, hy₁]; exact hb₁
  have hy₂I : y₂ ∈ D.iwahoriIntegralSubgroup F := by
    rw [D.mem_iwahoriIntegralSubgroup_iff]
    dsimp only [y₂]
    rw [map_mul, map_mul, map_inv, map_inv, D.residuePointsHom_weylRep, hy₁, hbruhat]
    have hre : (D.weylRep 𝓀[F] w)⁻¹ * b₁⁻¹ * (b₁ * D.weylRep 𝓀[F] w * b₂) = b₂ := by group
    rwa [hre]
  refine ⟨w, DoubleCoset.mem_doubleCoset.mpr ⟨D.integralPointsHom F y₁,
      (D.integralPointsHom_mem_iwahoriSubgroup_iff F y₁).mpr hy₁I,
      D.integralPointsHom F y₂,
      (D.integralPointsHom_mem_iwahoriSubgroup_iff F y₂).mpr hy₂I, ?_⟩, ?_⟩
  · rw [← D.integralPointsHom_weylRep F w, ← map_mul, ← map_mul]
    congr 1; dsimp only [y₂]; group
  · intro w' hw'
    obtain ⟨i₁, hi₁, i₂, hi₂, heq⟩ := DoubleCoset.mem_doubleCoset.mp hw'
    obtain ⟨z₁, hz₁, rfl⟩ := hi₁
    obtain ⟨z₂, hz₂, rfl⟩ := hi₂
    have hx_eq : x = z₁ * D.weylRep 𝒪[F] w' * z₂ := by
      apply D.integralPointsHom_injective F
      rw [map_mul, map_mul, D.integralPointsHom_weylRep]
      exact heq
    have hres := congrArg (D.residuePointsHom F) hx_eq
    rw [map_mul, map_mul, D.residuePointsHom_weylRep, hbruhat] at hres
    let T := D.finiteTitsSystem 𝓀[F]
    let nw : T.subgroupN :=
      ⟨⟨D.weylRep 𝓀[F] w, D.weylRep_mem_generatedSubgroup 𝓀[F] w⟩,
        (D.mem_finiteTitsSystem_subgroupN 𝓀[F] _).mpr (D.weylRep_mem_weylSubgroup 𝓀[F] w)⟩
    let nw' : T.subgroupN :=
      ⟨⟨D.weylRep 𝓀[F] w', D.weylRep_mem_generatedSubgroup 𝓀[F] w'⟩,
        (D.mem_finiteTitsSystem_subgroupN 𝓀[F] _).mpr (D.weylRep_mem_weylSubgroup 𝓀[F] w')⟩
    have hq_eq : (QuotientGroup.mk nw' : T.WeylGroup) = QuotientGroup.mk nw := by
      have hmem1 : (⟨b₁ * D.weylRep 𝓀[F] w * b₂,
          mul_mem (mul_mem (D.borelSubgroup_le_generatedSubgroup 𝓀[F] hb₁)
            (D.weylRep_mem_generatedSubgroup 𝓀[F] w))
            (D.borelSubgroup_le_generatedSubgroup 𝓀[F] hb₂)⟩ : D.generatedSubgroup 𝓀[F]) ∈
          T.bruhatCell (QuotientGroup.mk nw) := by
        rw [T.bruhatCell_mk]
        exact DoubleCoset.mem_doubleCoset.mpr
          ⟨⟨b₁, D.borelSubgroup_le_generatedSubgroup 𝓀[F] hb₁⟩,
           (D.mem_finiteTitsSystem_subgroupB 𝓀[F] _).mpr hb₁,
           ⟨b₂, D.borelSubgroup_le_generatedSubgroup 𝓀[F] hb₂⟩,
           (D.mem_finiteTitsSystem_subgroupB 𝓀[F] _).mpr hb₂, rfl⟩
      have hmem2 : (⟨b₁ * D.weylRep 𝓀[F] w * b₂,
          mul_mem (mul_mem (D.borelSubgroup_le_generatedSubgroup 𝓀[F] hb₁)
            (D.weylRep_mem_generatedSubgroup 𝓀[F] w))
            (D.borelSubgroup_le_generatedSubgroup 𝓀[F] hb₂)⟩ : D.generatedSubgroup 𝓀[F]) ∈
          T.bruhatCell (QuotientGroup.mk nw') := by
        rw [T.bruhatCell_mk]
        exact DoubleCoset.mem_doubleCoset.mpr
          ⟨⟨D.residuePointsHom F z₁, D.borelSubgroup_le_generatedSubgroup 𝓀[F] hz₁⟩,
           (D.mem_finiteTitsSystem_subgroupB 𝓀[F] _).mpr hz₁,
           ⟨D.residuePointsHom F z₂, D.borelSubgroup_le_generatedSubgroup 𝓀[F] hz₂⟩,
           (D.mem_finiteTitsSystem_subgroupB 𝓀[F] _).mpr hz₂,
           Subtype.ext hres⟩
      have hnotdisj : ¬ Disjoint (T.bruhatCell (QuotientGroup.mk nw'))
          (T.bruhatCell (QuotientGroup.mk nw)) :=
        Set.not_disjoint_iff.mpr ⟨_, hmem2, hmem1⟩
      exact Classical.byContradiction fun hne =>
        hnotdisj (T.disjoint_bruhatCell_iff.mpr hne)
    rw [QuotientGroup.eq] at hq_eq
    have hinf : ((D.weylRep 𝓀[F] w')⁻¹ * D.weylRep 𝓀[F] w) ∈
        D.borelSubgroup 𝓀[F] ⊓ D.weylSubgroup 𝓀[F] := by
      have hB : ((nw'⁻¹ * nw : T.subgroupN) : D.generatedSubgroup 𝓀[F]) ∈ T.subgroupB :=
        (T.mem_intersection _).mp hq_eq
      exact Subgroup.mem_inf.mpr ⟨(D.mem_finiteTitsSystem_subgroupB 𝓀[F] _).mp hB,
        mul_mem (inv_mem (D.weylRep_mem_weylSubgroup 𝓀[F] w'))
          (D.weylRep_mem_weylSubgroup 𝓀[F] w)⟩
    rw [D.borelSubgroup_inf_weylSubgroup_eq_range_torusPoints 𝓀[F]] at hinf
    have hproj1 : D.weylProjection 𝓀[F]
        (⟨D.weylRep 𝓀[F] w', D.weylRep_mem_weylSubgroup 𝓀[F] w'⟩⁻¹ *
          ⟨D.weylRep 𝓀[F] w, D.weylRep_mem_weylSubgroup 𝓀[F] w⟩) = 1 :=
      (D.weylProjection_eq_one_iff_mem_range_torusPoints 𝓀[F] _).mpr hinf
    rw [map_mul, map_inv, D.weylProjection_weylRep, D.weylProjection_weylRep] at hproj1
    exact inv_mul_eq_one.mp hproj1

end IndexAndHeckeTriple

/-! ### Part 4: Extended Affine Weyl Projection `N(F) →* W_D` -/

section AffineWeylProjection

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Componentwise additive normalized valuation of a torus parameter `s : Fin t.rank → Fˣ`. -/
noncomputable def torusVal (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (s : Fin t.rank → Fˣ) (k : Fin t.rank) : ℤ :=
  (TauCeti.normalizedValuation F (s k)).toAdd

@[simp]
theorem torusVal_one (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    torusVal (t := t) F 1 = 0 := by
  ext k; simp [torusVal]

@[simp]
theorem torusVal_mul (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (s₁ s₂ : Fin t.rank → Fˣ) :
    torusVal F (s₁ * s₂) = torusVal F s₁ + torusVal F s₂ := by
  ext k; simp [torusVal]

@[simp]
theorem torusVal_inv (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (s : Fin t.rank → Fˣ) :
    torusVal F s⁻¹ = -torusVal F s := by
  ext k; simp [torusVal]

theorem torusVal_cocharacter (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (μ : Fin t.rank → ℤ) :
    torusVal F (fun k => π ^ μ k) = μ := by
  ext k
  simp [torusVal, map_zpow, (TauCeti.isUniformizer_def π).mp hπ]

theorem torusVal_unitsMap (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (u : Fin t.rank → 𝒪[F]ˣ) :
    torusVal F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u k)) = 0 := by
  ext k
  simp only [torusVal, Pi.zero_apply, toAdd_eq_zero, TauCeti.normalizedValuation_eq_one_iff]
  have h1 : ValuativeRel.valuation F ((u k : 𝒪[F]) : F) ≤ 1 :=
    (Valuation.mem_integer_iff _ _).mp (u k : 𝒪[F]).2
  have h2 : ValuativeRel.valuation F ((((u k)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) ≤ 1 :=
    (Valuation.mem_integer_iff _ _).mp (((u k)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2
  have hinv : ((((u k)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = ((u k : 𝒪[F]) : F)⁻¹ := by
    have hmul : ((u k : 𝒪[F]) : F) * ((((u k)⁻¹ : 𝒪[F]ˣ) : 𝒪[F]) : F) = 1 := by
      exact_mod_cast congrArg Subtype.val (Units.mul_inv (u k))
    exact eq_inv_of_mul_eq_one_right hmul
  rw [hinv, map_inv₀] at h2
  have hne : ValuativeRel.valuation F ((u k : 𝒪[F]) : F) ≠ 0 := by
    intro h0
    have hzero : ((u k : 𝒪[F]) : F) = 0 := (Valuation.zero_iff _).mp h0
    exact (u k).ne_zero (Subtype.ext hzero)
  have hge : (1 : ValuativeRel.ValueGroupWithZero F) ≤
      ValuativeRel.valuation F ((u k : 𝒪[F]) : F) := by
    rw [← inv_one] at h2
    exact (inv_le_inv₀ (zero_lt_iff.mpr hne) zero_lt_one).mp h2
  exact le_antisymm h1 hge

theorem exists_unitsMap_of_torusVal_eq_zero (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {s : Fin t.rank → Fˣ}
    (hs : torusVal F s = 0) :
    ∃ u : Fin t.rank → 𝒪[F]ˣ,
      s = fun k => Units.map 𝒪[F].subtype.toMonoidHom (u k) := by
  have hval : ∀ k, ValuativeRel.valuation F (s k : F) = 1 := fun k => by
    have h0 : (TauCeti.normalizedValuation F (s k)).toAdd = 0 := congrFun hs k
    exact (TauCeti.normalizedValuation_eq_one_iff (s k)).mp (toAdd_eq_zero.mp h0)
  refine ⟨fun k =>
    ⟨⟨(s k : F), (Valuation.mem_integer_iff _ _).mpr (hval k).le⟩,
     ⟨((s k : F))⁻¹, (Valuation.mem_integer_iff _ _).mpr
       (by rw [map_inv₀, hval k, inv_one])⟩,
     Subtype.ext (mul_inv_cancel₀ (s k).ne_zero),
     Subtype.ext (inv_mul_cancel₀ (s k).ne_zero)⟩, funext fun k => Units.ext rfl⟩

theorem torusPoints_mem_integralRange_iff (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (s : Fin t.rank → Fˣ) :
    D.torusPoints F s ∈ (D.integralPointsHom F).range ↔ torusVal F s = 0 := by
  constructor
  · intro hmem
    obtain ⟨h1, h2⟩ := (D.mem_range_map_integer_iff F (D.torusPoints F s)).mp hmem
    have hdiag : ∀ j : Fin D.dim,
        TauCeti.normalizedValuation F (torusCharacter s (D.coordinateWeight j)) = 1 := by
      intro j
      rw [TauCeti.normalizedValuation_eq_one_iff]
      have ha : ((torusCharacter s (D.coordinateWeight j) : Fˣ) : F) ∈ 𝒪[F] := by
        have h1j := h1 j j
        rw [D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
          diagGL_apply] at h1j
        simpa only [↓reduceIte] using h1j
      have hchar_inv : torusCharacter s⁻¹ (D.coordinateWeight j) =
          (torusCharacter s (D.coordinateWeight j))⁻¹ := by
        rw [torusCharacter_def, torusCharacter_def, ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        simp only [Pi.inv_apply, inv_zpow]
      have hb : (((torusCharacter s (D.coordinateWeight j))⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
        have hinv : (D.torusPoints F s)⁻¹ = D.torusPoints F s⁻¹ := (map_inv _ _).symm
        have h2j := h2 j j
        rw [hinv, D.coe_torusPoints, UniversalEnvelopingAlgebra.kostantTorusMatrix_apply,
          diagGL_apply] at h2j
        simpa only [↓reduceIte, hchar_inv] using h2j
      have hle1 : ValuativeRel.valuation F (torusCharacter s (D.coordinateWeight j) : F) ≤ 1 :=
        (Valuation.mem_integer_iff _ _).mp ha
      have hle2 :
          (ValuativeRel.valuation F (torusCharacter s (D.coordinateWeight j) : F))⁻¹ ≤ 1 := by
        have hb' := (Valuation.mem_integer_iff _ _).mp hb
        rwa [Units.val_inv_eq_inv_val, map_inv₀] at hb'
      have hne : ValuativeRel.valuation F (torusCharacter s (D.coordinateWeight j) : F) ≠ 0 := by
        simp
      have hge1 : 1 ≤ ValuativeRel.valuation F (torusCharacter s (D.coordinateWeight j) : F) := by
        rw [← inv_one] at hle2
        exact (inv_le_inv₀ (zero_lt_iff.mpr hne) zero_lt_one).mp hle2
      exact le_antisymm hle1 hge1
    have hdu : ∀ j : Fin D.dim, ∃ u : 𝒪[F]ˣ,
        Units.map 𝒪[F].subtype.toMonoidHom u = torusCharacter s (D.coordinateWeight j) := by
      intro j
      have hv := (TauCeti.normalizedValuation_eq_one_iff _).mp (hdiag j)
      have hv' : ValuativeRel.valuation F
          (((torusCharacter s (D.coordinateWeight j))⁻¹ : Fˣ) : F) ≤ 1 := by
        rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]
      refine ⟨⟨⟨(torusCharacter s (D.coordinateWeight j) : F),
          (Valuation.mem_integer_iff _ _).mpr hv.le⟩,
        ⟨((torusCharacter s (D.coordinateWeight j))⁻¹ : Fˣ),
          (Valuation.mem_integer_iff _ _).mpr hv'⟩,
        Subtype.ext (Units.mul_inv _), Subtype.ext (Units.inv_mul _)⟩, Units.ext rfl⟩
    choose u hu using hdu
    have hs_eq : s = fun k => Units.map 𝒪[F].subtype.toMonoidHom (D.extractTorusCoord u k) := by
      funext k
      calc s k = D.extractTorusCoord (fun j => torusCharacter s (D.coordinateWeight j)) k := by
            rw [D.extractTorusCoord_torusCharacter]
        _ = D.extractTorusCoord (fun j => Units.map 𝒪[F].subtype.toMonoidHom (u j)) k := by
            simp_rw [hu]
        _ = Units.map 𝒪[F].subtype.toMonoidHom (D.extractTorusCoord u k) :=
            (D.map_extractTorusCoord 𝒪[F].subtype u k).symm
    rw [hs_eq]
    exact torusVal_unitsMap F (D.extractTorusCoord u)
  · intro hs
    obtain ⟨u, rfl⟩ := exists_unitsMap_of_torusVal_eq_zero F hs
    exact ⟨D.torusPoints 𝒪[F] u, D.integralPointsHom_torusPoints F u⟩

private theorem existsUnique_weylTorusPart (F : Type u) [Field F] (n : D.weylSubgroup F) :
    ∃! s : Fin t.rank → Fˣ,
      (n : D.points F) = D.torusPoints F s * D.weylRep F (D.weylProjection F n) := by
  set w := D.weylProjection F n
  have hproj : D.weylProjection F (n * ⟨D.weylRep F w, D.weylRep_mem_weylSubgroup F w⟩⁻¹) = 1 := by
    rw [map_mul, map_inv, D.weylProjection_weylRep, mul_inv_cancel]
  obtain ⟨s, hs⟩ := (D.weylProjection_eq_one_iff_mem_range_torusPoints F _).mp hproj
  refine ⟨s, ?_, fun s' hs' => D.torusPoints_injective F ?_⟩
  · change D.torusPoints F s = (n : D.points F) * (D.weylRep F w)⁻¹ at hs
    rw [hs]; group
  · have heq : D.torusPoints F s' * D.weylRep F w = D.torusPoints F s * D.weylRep F w := by
      rw [← hs']
      change D.torusPoints F s = (n : D.points F) * (D.weylRep F w)⁻¹ at hs
      rw [hs]; group
    exact mul_right_cancel heq

/-- The unique torus factor `s` in `n = D.torusPoints F s * D.weylRep F (D.weylProjection F n)`. -/
noncomputable def weylTorusPart (F : Type u) [Field F] (n : D.weylSubgroup F) :
    Fin t.rank → Fˣ :=
  (D.existsUnique_weylTorusPart F n).choose

theorem eq_torusPoints_weylTorusPart_mul_weylRep (F : Type u) [Field F] (n : D.weylSubgroup F) :
    (n : D.points F) =
      D.torusPoints F (D.weylTorusPart F n) * D.weylRep F (D.weylProjection F n) :=
  (D.existsUnique_weylTorusPart F n).choose_spec.1

theorem weylTorusPart_unique (F : Type u) [Field F] (n : D.weylSubgroup F)
    {s : Fin t.rank → Fˣ}
    (hs : (n : D.points F) = D.torusPoints F s * D.weylRep F (D.weylProjection F n)) :
    D.weylTorusPart F n = s :=
  ((D.existsUnique_weylTorusPart F n).choose_spec.2 s hs).symm

/-- Canonical uniformizer-independent projection `N(F) →* W_D` sending `T(s) * n_w` to
`t_{-v(s)} * w`. -/
noncomputable def affineWeylProj (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    D.weylSubgroup F →* D.extAffineWeylSubgroup where
  toFun n :=
    D.transAff (-torusVal F (D.weylTorusPart F n)) *
      D.finWeylAff (scToRatWeylEquiv (ht := ht) (D.weylProjection F n))
  map_one' := by
    have h1 : D.weylRep F 1 ∈ (D.torusPoints F).range :=
      (D.weylProjection_eq_one_iff_mem_range_torusPoints F
        ⟨D.weylRep F 1, D.weylRep_mem_weylSubgroup F 1⟩).mp (D.weylProjection_weylRep F 1)
    obtain ⟨s₁, hs₁⟩ := h1
    have hval1 : torusVal F s₁ = 0 :=
      (D.torusPoints_mem_integralRange_iff F s₁).mp
        ⟨D.weylRep 𝒪[F] 1, by rw [D.integralPointsHom_weylRep, hs₁]⟩
    have hpart : D.weylTorusPart F 1 = s₁⁻¹ := by
      apply D.weylTorusPart_unique F 1
      rw [map_one, OneMemClass.coe_one, ← hs₁, map_inv, inv_mul_cancel]
    rw [hpart, torusVal_inv, hval1, neg_zero, neg_zero, D.transAff_zero, map_one, map_one,
      map_one, one_mul]
  map_mul' n₁ n₂ := by
    obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
    set s₁ := D.weylTorusPart F n₁
    set w₁ := D.weylProjection F n₁
    set s₂ := D.weylTorusPart F n₂
    set w₂ := D.weylProjection F n₂
    set μ₂ := torusVal F s₂
    have hu₀_val : torusVal F (s₂ * (fun k => π ^ μ₂ k)⁻¹) = 0 := by
      rw [torusVal_mul, torusVal_inv, torusVal_cocharacter F hπ, add_neg_cancel]
    obtain ⟨u₀, hu₀⟩ := exists_unitsMap_of_torusVal_eq_zero F hu₀_val
    have hs₂_eq : s₂ =
        (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u₀ k)) * fun k => π ^ μ₂ k := by
      rw [← hu₀]; group
    have hconj_u₀_mem : D.weylRep F w₁ *
        D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u₀ k)) *
        (D.weylRep F w₁)⁻¹ ∈ (D.torusPoints F).range :=
      (Subgroup.mem_normalizer_iff.mp
        (D.weylSubgroup_le_normalizer_range_torusPoints F (D.weylRep_mem_weylSubgroup F w₁)) _).mp
        ⟨_, rfl⟩
    obtain ⟨u₀', hu₀'⟩ := hconj_u₀_mem
    have hval_u₀' : torusVal F u₀' = 0 := by
      rw [← D.torusPoints_mem_integralRange_iff F u₀', hu₀']
      refine ⟨D.weylRep 𝒪[F] w₁ * D.torusPoints 𝒪[F] u₀ * (D.weylRep 𝒪[F] w₁)⁻¹, ?_⟩
      simp only [map_mul, map_inv, D.integralPointsHom_weylRep, D.integralPointsHom_torusPoints]
    have hcoc_mem : D.weylRep F w₁ * D.weylRep F w₂ * (D.weylRep F (w₁ * w₂))⁻¹ ∈
        (D.torusPoints F).range := by
      have hproj : D.weylProjection F
          (⟨D.weylRep F w₁, D.weylRep_mem_weylSubgroup F w₁⟩ *
            ⟨D.weylRep F w₂, D.weylRep_mem_weylSubgroup F w₂⟩ *
            ⟨D.weylRep F (w₁ * w₂), D.weylRep_mem_weylSubgroup F (w₁ * w₂)⟩⁻¹) = 1 := by
        rw [map_mul, map_mul, map_inv, D.weylProjection_weylRep, D.weylProjection_weylRep,
          D.weylProjection_weylRep, mul_inv_cancel]
      exact (D.weylProjection_eq_one_iff_mem_range_torusPoints F _).mp hproj
    obtain ⟨c, hc⟩ := hcoc_mem
    have hval_c : torusVal F c = 0 := by
      rw [← D.torusPoints_mem_integralRange_iff F c, hc]
      refine ⟨D.weylRep 𝒪[F] w₁ * D.weylRep 𝒪[F] w₂ * (D.weylRep 𝒪[F] (w₁ * w₂))⁻¹, ?_⟩
      simp only [map_mul, map_inv, D.integralPointsHom_weylRep]
    let sProd : Fin t.rank → Fˣ :=
      s₁ * u₀' * (fun j => π ^ D.weylActCoweight (scToRatWeylEquiv (ht := ht) w₁) μ₂ j) * c
    have hprod : ((n₁ * n₂ : D.weylSubgroup F) : D.points F) =
        D.torusPoints F sProd * D.weylRep F (D.weylProjection F (n₁ * n₂)) := by
      rw [Subgroup.coe_mul, map_mul (D.weylProjection F),
        D.eq_torusPoints_weylTorusPart_mul_weylRep F n₁,
        D.eq_torusPoints_weylTorusPart_mul_weylRep F n₂]
      change D.torusPoints F s₁ * D.weylRep F w₁ * (D.torusPoints F s₂ * D.weylRep F w₂) =
        D.torusPoints F sProd * D.weylRep F (w₁ * w₂)
      rw [hs₂_eq, map_mul]
      have hconj_π := D.weylRep_conj_cocharacter F w₁ π μ₂
      have hre : D.torusPoints F s₁ * D.weylRep F w₁ *
            (D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u₀ k)) *
              D.torusPoints F (fun k => π ^ μ₂ k) * D.weylRep F w₂) =
          D.torusPoints F s₁ *
            (D.weylRep F w₁ *
              D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u₀ k)) *
              (D.weylRep F w₁)⁻¹) *
            (D.weylRep F w₁ * D.torusPoints F (fun k => π ^ μ₂ k) * (D.weylRep F w₁)⁻¹) *
            (D.weylRep F w₁ * D.weylRep F w₂ * (D.weylRep F (w₁ * w₂))⁻¹) *
            D.weylRep F (w₁ * w₂) := by group
      rw [hre, ← hu₀', hconj_π, ← hc]
      simp only [sProd, map_mul]
    have hpart := D.weylTorusPart_unique F (n₁ * n₂) hprod
    have hval_prod : torusVal F (D.weylTorusPart F (n₁ * n₂)) =
        torusVal F s₁ + D.weylActCoweight (scToRatWeylEquiv (ht := ht) w₁) μ₂ := by
      rw [hpart]
      simp only [sProd, torusVal_mul, hval_u₀', hval_c, torusVal_cocharacter F hπ,
        add_zero]
    rw [hval_prod, map_mul, map_mul, map_mul]
    have hneg_add :
        -(torusVal F s₁ + D.weylActCoweight (scToRatWeylEquiv (ht := ht) w₁) μ₂) =
        -torusVal F s₁ + D.weylActCoweight (scToRatWeylEquiv (ht := ht) w₁) (-μ₂) := by
      rw [map_neg]; abel
    rw [hneg_add, D.transAff_add, mul_assoc (D.transAff (-torusVal F s₁)),
      ← mul_assoc (D.transAff (D.weylActCoweight (scToRatWeylEquiv (ht := ht) w₁) (-μ₂))),
      ← D.finWeylAff_mul_transAff, mul_assoc, mul_assoc]

theorem affineWeylProj_apply (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : D.weylSubgroup F) :
    D.affineWeylProj F n =
      D.transAff (-torusVal F (D.weylTorusPart F n)) *
        D.finWeylAff (scToRatWeylEquiv (ht := ht) (D.weylProjection F n)) :=
  (rfl)

@[simp]
theorem affineWeylProj_weylRep (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    D.affineWeylProj F ⟨D.weylRep F w, D.weylRep_mem_weylSubgroup F w⟩ =
      D.finWeylAff (scToRatWeylEquiv (ht := ht) w) := by
  rw [D.affineWeylProj_apply]
  have hpart : D.weylTorusPart F ⟨D.weylRep F w, D.weylRep_mem_weylSubgroup F w⟩ = 1 := by
    apply D.weylTorusPart_unique
    rw [D.weylProjection_weylRep, map_one, one_mul]
  rw [hpart, torusVal_one, neg_zero, D.transAff_zero, one_mul, D.weylProjection_weylRep]

@[simp]
theorem affineWeylProj_torusPoints (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (s : Fin t.rank → Fˣ) :
    D.affineWeylProj F ⟨D.torusPoints F s, D.torusPoints_mem_weylSubgroup F s⟩ =
      D.transAff (-torusVal F s) := by
  rw [D.affineWeylProj_apply]
  have h1 : D.weylRep F 1 ∈ (D.torusPoints F).range :=
    (D.weylProjection_eq_one_iff_mem_range_torusPoints F
      ⟨D.weylRep F 1, D.weylRep_mem_weylSubgroup F 1⟩).mp (D.weylProjection_weylRep F 1)
  obtain ⟨s₁, hs₁⟩ := h1
  have hval1 : torusVal F s₁ = 0 :=
    (D.torusPoints_mem_integralRange_iff F s₁).mp
      ⟨D.weylRep 𝒪[F] 1, by rw [D.integralPointsHom_weylRep, hs₁]⟩
  have hpart : D.weylTorusPart F ⟨D.torusPoints F s, D.torusPoints_mem_weylSubgroup F s⟩ =
      s * s₁⁻¹ := by
    apply D.weylTorusPart_unique
    rw [D.weylProjection_torusPoints, ← hs₁, map_mul, map_inv, mul_assoc, inv_mul_cancel, mul_one]
  rw [hpart, torusVal_mul, torusVal_inv, hval1, neg_zero, add_zero,
    D.weylProjection_torusPoints, map_one, map_one, mul_one]

theorem affineWeylProj_cocharacter (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (μ : Fin t.rank → ℤ) :
    D.affineWeylProj F
        ⟨D.torusPoints F (fun k => π ^ μ k), D.torusPoints_mem_weylSubgroup F _⟩ =
      D.transAff (-μ) := by
  rw [D.affineWeylProj_torusPoints, torusVal_cocharacter F hπ]

theorem affineWeylProj_surjective (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] :
    Function.Surjective (D.affineWeylProj F) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  intro x
  obtain ⟨⟨μ, w⟩, rfl, -⟩ := D.existsUnique_transAff_mul_finWeylAff x
  let w_sc := (scToRatWeylEquiv (ht := ht)).symm w
  refine ⟨⟨D.torusPoints F (fun k => π ^ (-μ) k), D.torusPoints_mem_weylSubgroup F _⟩ *
      ⟨D.weylRep F w_sc, D.weylRep_mem_weylSubgroup F w_sc⟩, ?_⟩
  rw [map_mul, D.affineWeylProj_cocharacter F hπ (-μ), neg_neg, D.affineWeylProj_weylRep,
    MulEquiv.apply_symm_apply]

/-- The kernel of `D.affineWeylProj F` equals `I ∩ N(F)`, which is precisely `T(𝒪[F])`. -/
theorem affineWeylProj_eq_one_iff_mem_iwahoriSubgroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : D.weylSubgroup F) :
    D.affineWeylProj F n = 1 ↔ (n : D.points F) ∈ D.iwahoriSubgroup F := by
  set s := D.weylTorusPart F n
  set w := D.weylProjection F n
  have hn : (n : D.points F) = D.torusPoints F s * D.weylRep F w :=
    D.eq_torusPoints_weylTorusPart_mul_weylRep F n
  constructor
  · intro h1
    rw [D.affineWeylProj_apply] at h1
    have huniq := D.existsUnique_transAff_mul_finWeylAff 1
    have hp1 : (-torusVal F s, scToRatWeylEquiv (ht := ht) w) = (0, 1) :=
      huniq.unique (y₁ := (-torusVal F s, scToRatWeylEquiv (ht := ht) w)) (y₂ := (0, 1))
        h1.symm (by simp)
    have hval0 : torusVal F s = 0 := by
      have := congrArg Prod.fst hp1
      dsimp only at this
      exact neg_eq_zero.mp this
    have hw1 : w = 1 := (scToRatWeylEquiv (ht := ht)).injective (by
      simpa using congrArg Prod.snd hp1)
    obtain ⟨u, hu⟩ := exists_unitsMap_of_torusVal_eq_zero F hval0
    have hw_tor : D.weylRep F 1 ∈ (D.torusPoints F).range :=
      (D.weylProjection_eq_one_iff_mem_range_torusPoints F
        ⟨D.weylRep F 1, D.weylRep_mem_weylSubgroup F 1⟩).mp (D.weylProjection_weylRep F 1)
    obtain ⟨s₁, hs₁⟩ := hw_tor
    have hval1 : torusVal F s₁ = 0 :=
      (D.torusPoints_mem_integralRange_iff F s₁).mp
        ⟨D.weylRep 𝒪[F] 1, by rw [D.integralPointsHom_weylRep, hs₁]⟩
    obtain ⟨u₁, hu₁⟩ := exists_unitsMap_of_torusVal_eq_zero F hval1
    rw [hn, hu, hw1, ← hs₁, hu₁]
    exact mul_mem (D.torusPoints_unitsMap_mem_iwahoriSubgroup F u)
      (D.torusPoints_unitsMap_mem_iwahoriSubgroup F u₁)
  · intro hnI
    have hts_K : D.torusPoints F s ∈ (D.integralPointsHom F).range := by
      have hre : D.torusPoints F s = (n : D.points F) * (D.weylRep F w)⁻¹ := by
        rw [hn]; group
      rw [hre]
      exact mul_mem (D.iwahoriSubgroup_le_integralRange F hnI)
        (inv_mem ⟨D.weylRep 𝒪[F] w, D.integralPointsHom_weylRep F w⟩)
    have hval0 : torusVal F s = 0 := (D.torusPoints_mem_integralRange_iff F s).mp hts_K
    obtain ⟨u, hu⟩ := exists_unitsMap_of_torusVal_eq_zero F hval0
    have hn_img : (n : D.points F) =
        D.integralPointsHom F (D.torusPoints 𝒪[F] u * D.weylRep 𝒪[F] w) := by
      rw [map_mul, D.integralPointsHom_torusPoints, D.integralPointsHom_weylRep, ← hu, hn]
    rw [hn_img, D.integralPointsHom_mem_iwahoriSubgroup_iff, D.mem_iwahoriIntegralSubgroup_iff,
      map_mul, D.residuePointsHom_weylRep] at hnI
    have hw_bor : D.weylRep 𝓀[F] w ∈ D.borelSubgroup 𝓀[F] := by
      have htu : D.residuePointsHom F (D.torusPoints 𝒪[F] u) ∈ D.borelSubgroup 𝓀[F] :=
        D.torusPoints_mem_iwahoriIntegralSubgroup F u
      simpa [mul_assoc] using mul_mem (inv_mem htu) hnI
    have hw_tor : D.weylRep 𝓀[F] w ∈ (D.torusPoints 𝓀[F]).range := by
      rw [← D.borelSubgroup_inf_weylSubgroup_eq_range_torusPoints 𝓀[F]]
      exact ⟨hw_bor, D.weylRep_mem_weylSubgroup 𝓀[F] w⟩
    have hw1 : w = 1 := by
      rw [← D.weylProjection_weylRep 𝓀[F] w]
      exact (D.weylProjection_eq_one_iff_mem_range_torusPoints 𝓀[F] _).mpr hw_tor
    rw [D.affineWeylProj_apply]
    change D.transAff (-torusVal F s) * D.finWeylAff (scToRatWeylEquiv (ht := ht) w) = 1
    rw [hval0, neg_zero, D.transAff_zero, hw1, map_one, map_one, one_mul]

theorem mem_iwahoriSubgroup_iff_exists_torusPoints_of_mem_weylSubgroup (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : D.weylSubgroup F) :
    (n : D.points F) ∈ D.iwahoriSubgroup F ↔
      ∃ u : Fin t.rank → 𝒪[F]ˣ,
        (n : D.points F) = D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u k)) := by
  constructor
  · intro hnI
    have h1 := (D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F n).mpr hnI
    rw [D.affineWeylProj_apply] at h1
    have hp1 : (-torusVal F (D.weylTorusPart F n),
        scToRatWeylEquiv (ht := ht) (D.weylProjection F n)) = (0, 1) :=
      (D.existsUnique_transAff_mul_finWeylAff 1).unique
        (y₁ := (-torusVal F (D.weylTorusPart F n),
          scToRatWeylEquiv (ht := ht) (D.weylProjection F n))) (y₂ := (0, 1)) h1.symm (by simp)
    have hw1 : D.weylProjection F n = 1 :=
      (scToRatWeylEquiv (ht := ht)).injective (by simpa using congrArg Prod.snd hp1)
    obtain ⟨s, hs⟩ := (D.weylProjection_eq_one_iff_mem_range_torusPoints F n).mp hw1
    have hval_s : torusVal F s = 0 :=
      (D.torusPoints_mem_integralRange_iff F s).mp
        (hs.symm ▸ D.iwahoriSubgroup_le_integralRange F hnI)
    obtain ⟨u, hu⟩ := exists_unitsMap_of_torusVal_eq_zero F hval_s
    exact ⟨u, by rw [← hs, hu]⟩
  · rintro ⟨u, hu⟩
    rw [hu]
    exact D.torusPoints_unitsMap_mem_iwahoriSubgroup F u

end AffineWeylProjection

/-! ### Part 5: Affine Root Subgroups, Conjugation Law, and `Ω_D`-Normalization -/

section AffineRootSubgroups

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The affine root subgroup `U_{γ, k} = {x_γ(π^{-k} a) | a ∈ 𝒪[F]}` associated to `p = (γ, k)`. -/
noncomputable def affRootSubgroup (F : Type u) [Field F] [ValuativeRel F]
    (π : Fˣ) (p : Fin t.numRoots × ℤ) : Subgroup (D.points F) where
  carrier := {g | ∃ a : 𝒪[F], g = D.rootSubgroupPoints p.1 F (ofAdd (((π ^ (-p.2) : Fˣ) : F) * a))}
  one_mem' := ⟨0, by simp only [Subring.coe_zero, mul_zero, ofAdd_zero, map_one]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, ?_⟩
    rw [← map_mul, ← ofAdd_add, Subring.coe_add, mul_add]
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    refine ⟨-a, ?_⟩
    rw [← map_inv, ← ofAdd_neg, Subring.coe_neg, mul_neg]

@[simp]
theorem mem_affRootSubgroup_iff (F : Type u) [Field F] [ValuativeRel F]
    (π : Fˣ) (p : Fin t.numRoots × ℤ) (g : D.points F) :
    g ∈ D.affRootSubgroup F π p ↔
      ∃ a : 𝒪[F], g = D.rootSubgroupPoints p.1 F (ofAdd (((π ^ (-p.2) : Fˣ) : F) * a)) :=
  Iff.rfl

theorem affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {p : Fin t.numRoots × ℤ}
    (hp : IsAffineRootPos (t.rationalRootSystem ht) (t.rationalBase ht) p) :
    D.affRootSubgroup F π p ≤ D.iwahoriSubgroup F := by
  rintro _ ⟨a, rfl⟩
  rw [isAffineRootPos_iff] at hp
  rcases hp with hk | ⟨hk0, hht⟩
  · obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
    have hpos : 0 < -p.2 := by omega
    let n : ℕ := (-p.2).toNat
    have hnat : n ≥ 1 := by omega
    have hpow : ((π ^ (-p.2) : Fˣ) : F) = (ϖ : F) ^ n := by
      have hz : (-p.2 : ℤ) = (n : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [hz, zpow_natCast, Units.val_pow_eq_pow_val, ← hϖπ]
    let m : 𝒪[F] := ϖ ^ n * a
    have hm_max : m ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
      have h1 : ϖ ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
        rw [hϖ.maximalIdeal_eq]; exact Ideal.subset_span rfl
      have hpow_max : ϖ ^ n ∈ IsLocalRing.maximalIdeal 𝒪[F] := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hnat
        rw [hd, pow_succ]
        exact Ideal.mul_mem_left _ _ h1
      exact Ideal.mul_mem_right a _ hpow_max
    have hm_coe : (m : F) = ((π ^ (-p.2) : Fˣ) : F) * (a : F) := by
      simp only [m, Subring.coe_mul, Subring.coe_pow, hpow]
    rw [← hm_coe]
    exact D.rootSubgroupPoints_mem_iwahoriSubgroup_of_mem_maximalIdeal F p.1 hm_max
  · have hpos : p.1 ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
      (mem_posRoots _ _ _).mpr ((t.rationalBase ht).isPos_iff.mpr hht)
    have hcoe : ((π ^ (-p.2) : Fˣ) : F) * (a : F) = (a : F) := by
      rw [hk0, neg_zero, zpow_zero, Units.val_one, one_mul]
    rw [hcoe]
    exact D.rootSubgroupPoints_mem_iwahoriSubgroup_of_isPos F hpos a

theorem affRootSubgroup_le_of_le (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (γ : Fin t.numRoots) {k₁ k₂ : ℤ} (hle : k₁ ≤ k₂) :
    D.affRootSubgroup F π (γ, k₁) ≤ D.affRootSubgroup F π (γ, k₂) := by
  rintro _ ⟨a, rfl⟩
  obtain ⟨ϖ, _, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
  let d : ℕ := (k₂ - k₁).toNat
  have hd : (d : ℤ) = k₂ - k₁ := Int.toNat_of_nonneg (by omega)
  refine ⟨ϖ ^ d * a, ?_⟩
  congr 1; congr 1
  have hexp : -k₁ = -k₂ + (d : ℤ) := by omega
  rw [hexp, zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, ← hϖπ]
  simp [mul_assoc]

/-- The Iwahori subgroup `I` is generated by `I ∩ N(F)` and all positive affine root subgroups. -/
theorem iwahoriSubgroup_le_of_torus_and_affRootSubgroup (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {H : Subgroup (D.points F)}
    (hT : ∀ u : Fin t.rank → 𝒪[F]ˣ,
      D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u k)) ∈ H)
    (hU : ∀ p : Fin t.numRoots × ℤ,
      IsAffineRootPos (t.rationalRootSystem ht) (t.rationalBase ht) p →
      D.affRootSubgroup F π p ≤ H) :
    D.iwahoriSubgroup F ≤ H := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨uNeg, huNeg, hker, s, uPos, huPos, rfl⟩ :=
    D.exists_iwahoriIntegral_factorization F hx
  rw [map_mul, map_mul, D.integralPointsHom_torusPoints]
  refine mul_mem (mul_mem ?_ (hT s)) ?_
  · obtain ⟨v, hv_max, rfl⟩ :=
      D.exists_prod_maximalIdeal_of_mem_negativePoints_ker F huNeg hker
    rw [map_list_prod]
    refine Subgroup.list_prod_mem H fun y hy => ?_
    rw [List.map_map] at hy
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
    dsimp only [Function.comp_apply]
    rw [D.integralPointsHom_rootSubgroupPoints]
    have hγneg := (D.mem_sortedNegRoots_iff γ).mp hγ
    have hmax := hv_max γ hγneg
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
    obtain ⟨a, ha⟩ := hmax
    have hmem : D.rootSubgroupPoints γ F (ofAdd (v γ : F)) ∈ D.affRootSubgroup F π (γ, -1) := by
      refine ⟨a, ?_⟩
      congr 1; congr 1
      rw [ha, Subring.coe_mul, neg_neg, zpow_one, ← hϖπ]
    exact hU (γ, -1) ((isAffineRootPos_iff _ _ _).mpr (Or.inl (by norm_num))) hmem
  · obtain ⟨u, hu⟩ := (D.mem_positivePoints_iff_exists_prod 𝒪[F] D.sortedPosRoots
      D.sortedPosRoots_nodup (fun γ => D.mem_sortedPosRoots_iff γ) uPos).mp huPos
    rw [← hu, map_list_prod]
    refine Subgroup.list_prod_mem H fun y hy => ?_
    rw [List.map_map] at hy
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hy
    dsimp only [Function.comp_apply]
    rw [D.integralPointsHom_rootSubgroupPoints]
    have hγpos : (t.rationalBase ht).IsPos γ :=
      (mem_posRoots _ _ _).mp ((D.mem_sortedPosRoots_iff γ).mp hγ)
    have hmem : D.rootSubgroupPoints γ F (ofAdd (u γ : F)) ∈ D.affRootSubgroup F π (γ, 0) :=
      ⟨u γ, by simp⟩
    exact hU (γ, 0) ((isAffineRootPos_iff _ _ _).mpr
      (Or.inr ⟨rfl, (t.rationalBase ht).isPos_iff.mp hγpos⟩)) hmem

/-- Explicit formula for `affRootAct` on `D.transAff (-μ) * D.finWeylAff w`. -/
theorem affRootAct_transAff_mul_finWeylAff (μ : Fin t.rank → ℤ)
    (w : (t.rationalRootSystem ht).weylGroup) (p : Fin t.numRoots × ℤ) :
    affRootAct (t.rationalRootSystem ht)
        (D.mem_extAffineWeylSubgroup_iff.mp (D.transAff (-μ) * D.finWeylAff w).2).1 p =
      ((t.rationalRootSystem ht).weylGroupToPerm w p.1,
        p.2 - D.coordinateRoot ((t.rationalRootSystem ht).weylGroupToPerm w p.1) ⬝ᵥ μ) := by
  let P := t.rationalRootSystem ht
  apply affRoot_eq_of_forall_sub_eq P
  intro z
  set f := (D.transAff (-μ) * D.finWeylAff w).1
  have h1 := root'_affRootAct_sub P
    (D.mem_extAffineWeylSubgroup_iff.mp (D.transAff (-μ) * D.finWeylAff w).2).1 p
    (ratWeylCoweightHom (ht := ht) w⁻¹ (z + D.coweightEmbed μ))
  have hf : f (ratWeylCoweightHom (ht := ht) w⁻¹ (z + D.coweightEmbed μ)) = z := by
    simp only [f, Subgroup.coe_mul, coe_transAff, coe_finWeylAff, AffineEquiv.coe_mul,
      Function.comp_apply, LinearEquiv.coe_toAffineEquiv, AffineEquiv.constVAdd_apply,
      vadd_eq_add, map_neg, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
      FunLike.coe_one_eq_id, id_eq]
    abel
  rw [hf] at h1
  rw [h1, root'_ratWeylCoweightHom, inv_inv, map_add, D.root'_coweightEmbed, Int.cast_sub]
  ring

/-- **Affine root subgroup conjugation law**: conjugating `U_p` by `n ∈ N(F)` yields
`U_{affRootAct (ν n) p}`. -/
theorem conj_affRootSubgroup (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (n : D.weylSubgroup F) (p : Fin t.numRoots × ℤ) (g : D.points F) :
    (n : D.points F) * g * (n : D.points F)⁻¹ ∈
        D.affRootSubgroup F π
          (affRootAct (t.rationalRootSystem ht)
            (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n).2).1 p) ↔
      g ∈ D.affRootSubgroup F π p := by
  suffices hdir : ∀ (m : D.weylSubgroup F) (q : Fin t.numRoots × ℤ) (x : D.points F),
      x ∈ D.affRootSubgroup F π q →
      (m : D.points F) * x * (m : D.points F)⁻¹ ∈
        D.affRootSubgroup F π
          (affRootAct (t.rationalRootSystem ht)
            (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F m).2).1 q) by
    refine ⟨fun h => ?_, hdir n p g⟩
    have h' := hdir n⁻¹
      (affRootAct (t.rationalRootSystem ht)
        (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n).2).1 p)
      ((n : D.points F) * g * (n : D.points F)⁻¹) h
    have hact : affRootAct (t.rationalRootSystem ht)
        (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n⁻¹).2).1
        (affRootAct (t.rationalRootSystem ht)
          (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n).2).1 p) = p := by
      have hm := affRootAct_mul (t.rationalRootSystem ht)
        (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n⁻¹).2).1
        (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n).2).1 p
      rw [← hm]
      have h1 : (D.affineWeylProj F n⁻¹).1 * (D.affineWeylProj F n).1 = 1 := by
        rw [← Subgroup.coe_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
      apply affRoot_eq_of_forall_sub_eq (t.rationalRootSystem ht)
      intro z
      have hsub := root'_affRootAct_sub (t.rationalRootSystem ht)
        (mul_mem (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n⁻¹).2).1
          (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F n).2).1) p z
      have hz : ((D.affineWeylProj F n⁻¹).1 * (D.affineWeylProj F n).1) z = z := by
        rw [h1, AffineEquiv.coe_one, id_eq]
      rw [hz] at hsub
      exact hsub
    rw [hact] at h'
    simpa [mul_assoc] using h'
  intro m q x hx
  obtain ⟨a, rfl⟩ := hx
  set s := D.weylTorusPart F m
  set w_sc := D.weylProjection F m
  set w := scToRatWeylEquiv (ht := ht) w_sc
  set μ := torusVal F s
  have hm_eq : (m : D.points F) = D.torusPoints F s * D.weylRep F w_sc :=
    D.eq_torusPoints_weylTorusPart_mul_weylRep F m
  have hact_eq : affRootAct (t.rationalRootSystem ht)
        (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F m).2).1 q =
      ((t.rationalRootSystem ht).weylGroupToPerm w q.1,
        q.2 - D.coordinateRoot ((t.rationalRootSystem ht).weylGroupToPerm w q.1) ⬝ᵥ μ) :=
    D.affRootAct_transAff_mul_finWeylAff μ w q
  rw [hact_eq, D.mem_affRootSubgroup_iff]
  set γ' := (t.rationalRootSystem ht).weylGroupToPerm w q.1
  have hγ'_sc : (t.simplyConnectedRootDatum ht).weylGroupToPerm w_sc q.1 = γ' := by
    rw [← weylGroupToPerm_scToRatWeylEquiv (ht := ht) w_sc]
  obtain ⟨ε, hε⟩ := D.weylRep_conj_rootSubgroupPoints F w_sc q.1
  have hconj : (m : D.points F) *
        D.rootSubgroupPoints q.1 F (ofAdd (((π ^ (-q.2) : Fˣ) : F) * a)) * (m : D.points F)⁻¹ =
      D.rootSubgroupPoints γ' F (ofAdd
        (((torusCharacter s (D.coordinateRoot γ') : Fˣ) : F) *
          (((ε : ℤ) : F) * (((π ^ (-q.2) : Fˣ) : F) * a)))) := by
    have hassoc :
        D.torusPoints F s * D.weylRep F w_sc *
          D.rootSubgroupPoints q.1 F (ofAdd (((π ^ (-q.2) : Fˣ) : F) * a)) *
          (D.torusPoints F s * D.weylRep F w_sc)⁻¹ =
        D.torusPoints F s *
          (D.weylRep F w_sc * D.rootSubgroupPoints q.1 F (ofAdd (((π ^ (-q.2) : Fˣ) : F) * a)) *
            (D.weylRep F w_sc)⁻¹) * (D.torusPoints F s)⁻¹ := by group
    rw [hm_eq, hassoc, hε, hγ'_sc, D.torusPoints_conj_rootSubgroupPoints]
  rw [hconj]
  set k' : ℤ := D.coordinateRoot γ' ⬝ᵥ μ
  let εF : Fˣ := Units.map (Int.castRingHom F).toMonoidHom ε
  let uF : Fˣ := torusCharacter s (D.coordinateRoot γ') * εF * π ^ (-k')
  have huF_val : TauCeti.normalizedValuation F uF = 1 := by
    rw [← toAdd_eq_zero]
    have hch : (TauCeti.normalizedValuation F (torusCharacter s (D.coordinateRoot γ'))).toAdd =
        k' := by
      rw [torusCharacter_def, map_prod, toAdd_prod]
      simp only [map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id, k', dotProduct, μ, torusVal]
    have hε_val : (TauCeti.normalizedValuation F εF).toAdd = 0 := by
      have hsq : (TauCeti.normalizedValuation F εF) ^ 2 = 1 := by
        rw [← map_pow]
        have h2 : εF ^ 2 = 1 := by
          rcases Int.units_eq_one_or ε with h1 | h1 <;> apply Units.ext <;> simp [εF, h1, sq]
        rw [h2, map_one]
      have hadd : (2 : ℕ) • (TauCeti.normalizedValuation F εF).toAdd = 0 := by
        simpa [toAdd_pow] using congrArg toAdd hsq
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at hadd
      omega
    have hπ_val : (TauCeti.normalizedValuation F (π ^ (-k'))).toAdd = -k' := by
      simp [map_zpow, (TauCeti.isUniformizer_def π).mp hπ]
    simp only [uF, map_mul, toAdd_mul, hch, hε_val, hπ_val]
    omega
  have huF_v1 : ValuativeRel.valuation F (uF : F) = 1 :=
    (TauCeti.normalizedValuation_eq_one_iff uF).mp huF_val
  let c : 𝒪[F] := ⟨(uF : F), (Valuation.mem_integer_iff _ _).mpr huF_v1.le⟩
  refine ⟨c * a, ?_⟩
  congr 1; congr 1
  have hexp : -(q.2 - k') = k' + (-q.2) := by omega
  rw [hexp, zpow_add, Units.val_mul, Subring.coe_mul]
  have hcoeff : ((π ^ k' : Fˣ) : F) * (c : F) =
      ((torusCharacter s (D.coordinateRoot γ') : Fˣ) : F) * ((ε : ℤ) : F) := by
    have h1 : (c : F) = ((torusCharacter s (D.coordinateRoot γ') : Fˣ) : F) *
        ((ε : ℤ) : F) * ((π ^ (-k') : Fˣ) : F) := by
      simp [c, uF, εF]
    rw [h1]
    have hpi : ((π ^ k' : Fˣ) : F) * ((π ^ (-k') : Fˣ) : F) = 1 := by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    calc
      ((π ^ k' : Fˣ) : F) * (((torusCharacter s (D.coordinateRoot γ') : Fˣ) : F) *
          ((ε : ℤ) : F) * ((π ^ (-k') : Fˣ) : F))
          = ((torusCharacter s (D.coordinateRoot γ') : Fˣ) : F) * ((ε : ℤ) : F) *
              (((π ^ k' : Fˣ) : F) * ((π ^ (-k') : Fˣ) : F)) := by ring
      _ = _ := by rw [hpi, mul_one]
  calc
    ((torusCharacter s (D.coordinateRoot γ') : Fˣ) : F) *
        (((ε : ℤ) : F) * (((π ^ (-q.2) : Fˣ) : F) * (a : F)))
        = (((torusCharacter s (D.coordinateRoot γ') : Fˣ) : F) * ((ε : ℤ) : F)) *
            ((π ^ (-q.2) : Fˣ) : F) * (a : F) := by ring
    _ = ((π ^ k' : Fˣ) : F) * (c : F) * ((π ^ (-q.2) : Fˣ) : F) * (a : F) := by rw [← hcoeff]
    _ = ((π ^ k' : Fˣ) : F) * ((π ^ (-q.2) : Fˣ) : F) * ((c : F) * (a : F)) := by ring

theorem isAffineRootPos_affRootAct_of_mem_alcoveStabSubgroup {ω : D.alcoveStabSubgroup}
    (p : Fin t.numRoots × ℤ) :
    let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
    IsAffineRootPos (t.rationalRootSystem ht) (t.rationalBase ht)
      (affRootAct (t.rationalRootSystem ht)
        (D.mem_extAffineWeylSubgroup_iff.mp
          (D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2)).1 p) ↔
    IsAffineRootPos (t.rationalRootSystem ht) (t.rationalBase ht) p := by
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let y := ω.1 (alcoveBasepoint P b)
  have hy : y ∈ RootPairing.fundamentalAlcove P b :=
    ((P.mem_fundamentalAlcoveStabilizer b).mp
      (D.alcoveStabSubgroup_le_fundamentalAlcoveStabilizer ω.2)).2 ▸
      Set.mem_image_of_mem _ (alcoveBasepoint_mem P b)
  have hpos_y : ∀ q : Fin t.numRoots × ℤ, IsAffineRootPos P b q ↔ (q.2 : ℚ) < P.root' q.1 y := by
    rintro ⟨j, k⟩
    have hlo := RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hy j
    have hhi := RootPairing.root'_lt_one_of_mem_fundamentalAlcove hy j
    simp only [isAffineRootPos_iff]
    constructor
    · rintro (hk | ⟨rfl, hj⟩)
      · have hk' : (k : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
        linarith
      · simpa using (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hy j
          ((RootPairing.Base.isPos_iff b).mpr hj)).1
    · intro hlt
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · exact Or.inl hk
      · refine Or.inr ⟨rfl, ?_⟩
        by_contra hnot
        have hht : b.height (P.reflectionPerm j j) = -b.height j := by
          rw [b.height_reflectionPerm, P.pairingIn_same]; ring
        have hneg := (RootPairing.mem_fundamentalAlcove_iff_forall_isPos.mp hy
          (P.reflectionPerm j j) (by
            rw [RootPairing.Base.isPos_iff, hht]
            have hne := b.height_ne_zero j
            omega)).1
        simp only [RootPairing.root'_reflectionPerm_self, LinearMap.neg_apply] at hneg
        simp only [Int.cast_zero] at hlt
        linarith
      · have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
        linarith
  rw [hpos_y, isAffineRootPos_iff_lt_alcoveBasepoint P b p]
  have hsub := root'_affRootAct_sub P
    (D.mem_extAffineWeylSubgroup_iff.mp
      (D.alcoveStabSubgroup_le_extAffineWeylSubgroup ω.2)).1 p (alcoveBasepoint P b)
  change (affRootAct P _ p).2 < P.root' (affRootAct P _ p).1 y ↔ _
  dsimp only [y]
  constructor <;> intro h <;> linarith

/-- Every lift `n ∈ N(F)` of an alcove-stabilizer element `ω ∈ Ω_D` normalizes the Iwahori
subgroup `I`. -/
theorem mem_normalizer_iwahoriSubgroup_of_mem_alcoveStabSubgroup (F : Type u) [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : D.weylSubgroup F} (hω : (D.affineWeylProj F n).1 ∈ D.alcoveStabSubgroup) :
    (n : D.points F) ∈ Subgroup.normalizer (D.iwahoriSubgroup F : Set (D.points F)) := by
  obtain ⟨π, hπ⟩ := TauCeti.exists_isUniformizer F
  let _ : Nonempty (Fin t.numRoots) := nonempty_fin_numRoots t ht
  suffices hdir : ∀ (m : D.weylSubgroup F),
      (D.affineWeylProj F m).1 ∈ D.alcoveStabSubgroup →
      ∀ g ∈ D.iwahoriSubgroup F,
        (m : D.points F) * g * (m : D.points F)⁻¹ ∈ D.iwahoriSubgroup F by
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · intro hg; exact hdir n hω g hg
    · intro hg
      have hω_inv : (D.affineWeylProj F n⁻¹).1 ∈ D.alcoveStabSubgroup := by
        rw [map_inv]; exact inv_mem hω
      simpa [mul_assoc] using hdir n⁻¹ hω_inv _ hg
  intro m hmω g hg
  have hle : D.iwahoriSubgroup F ≤
      Subgroup.comap (MulAut.conj (m : D.points F)).toMonoidHom (D.iwahoriSubgroup F) := by
    refine D.iwahoriSubgroup_le_of_torus_and_affRootSubgroup F hπ (fun u => ?_) (fun p hp => ?_)
    · change (m : D.points F) *
          D.torusPoints F (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u k)) *
          (m : D.points F)⁻¹ ∈ D.iwahoriSubgroup F
      let tEl : D.weylSubgroup F := ⟨D.torusPoints F
        (fun k => Units.map 𝒪[F].subtype.toMonoidHom (u k)),
        D.torusPoints_mem_weylSubgroup F _⟩
      have hproj : D.affineWeylProj F (m * tEl * m⁻¹) = 1 := by
        have ht1 : D.affineWeylProj F tEl = 1 :=
          (D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F tEl).mpr
            (D.torusPoints_unitsMap_mem_iwahoriSubgroup F u)
        simp [ht1]
      exact (D.affineWeylProj_eq_one_iff_mem_iwahoriSubgroup F (m * tEl * m⁻¹)).mp hproj
    · intro x hx
      change (m : D.points F) * x * (m : D.points F)⁻¹ ∈ D.iwahoriSubgroup F
      have hconj := (D.conj_affRootSubgroup F hπ m p x).mpr hx
      have hpos' : IsAffineRootPos (t.rationalRootSystem ht) (t.rationalBase ht)
          (affRootAct (t.rationalRootSystem ht)
            (D.mem_extAffineWeylSubgroup_iff.mp (D.affineWeylProj F m).2).1 p) :=
        (D.isAffineRootPos_affRootAct_of_mem_alcoveStabSubgroup
          (ω := ⟨(D.affineWeylProj F m).1, hmω⟩) p).mpr hp
      exact D.affRootSubgroup_le_iwahoriSubgroup_of_isAffineRootPos F hπ hpos' hconj
  exact hle hg

end AffineRootSubgroups

end TauCeti.DynkinType.ChevalleyDatum
