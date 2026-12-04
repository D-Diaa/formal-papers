/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.AffineWeyl
public import PaperLib.AlgebraicGeometry.ParahoricFlag.AlcoveFacet
public import PaperLib.AlgebraicGeometry.ParahoricFlag.ExtendedBruhat
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Iwahori Subgroup, Affine Root Conjugation, and Affine Simple Reflections

For a valid Dynkin type `t`, Chevalley datum `D : t.ChevalleyDatum ht`, and field `k`, this
module establishes the structural properties of the standard Iwahori subgroup `chevalleyIwahori k D`
and the affine simple reflection representatives in `D.weylSubgroup (LaurentSeries k)`:

1. Exact forward and reverse Iwahori factorizations `I₀ = U⁻(t O) · T_D(O) · U⁺(O)` and
   `I₀ = U⁺(O) · T_D(O) · U⁻(t O)`, showing `I₀ ≤ G₀` and `I₀ ⊓ N = T_D(O)`.
2. Exact valuation-shift conjugation action of `D.weylSubgroup (LaurentSeries k)` on root
   subgroups, yielding `chevalleyKottwitzComplement k D ≤ Subgroup.normalizer I₀`.
3. Generation of `P.affineWeylGroup` by `b.affineWallReflection`, infinitude of `W_aff`,
   explicit affine simple reflection representatives `affineSimpleRep k D`, and the fact that no
   affine simple reflection normalizes `chevalleyIwahori k D`.

## Main declarations

* `ev0PointsMap`, `chevalleyIwahori`, `integralPosPoints`, `strictNegIwahori`: constant-term
  evaluation, standard Iwahori subgroup `I₀`, and integral/strictly negative unipotent factors.
* `mem_chevalleyIwahori_iff_exists_neg_torus_pos`, `exists_pos_torus_neg_of_mem_chevalleyIwahori`,
  `chevalleyIwahori_le_affineConnected`, `chevalleyIwahori_inf_weylSubgroup`: forward/reverse
  Iwahori factorizations, containment `I₀ ≤ G₀`, and `I₀ ⊓ N = T_D(O)`.
* `isPosAffineRootVal`, `rootSubgroupPoints_mem_chevalleyIwahori_iff`,
  `weylSubgroup_conj_rootSubgroupPoints_order`, `chevalleyKottwitzComplement_le_normalizer_iwahori`:
  affine root valuation characterization and `Ω`-normalization of `I₀`.
* `closure_range_affineWallReflection`, `infinite_affineWeylGroup`, `affineNodeEquiv`,
  `affineSimpleRep`, `affineWeylProj_affineSimpleRep`, `exists_conj_not_mem_chevalleyIwahori`:
  generation and infinitude of `W_aff`, affine simple reflection lifts, and non-normalization.
-/

public section

open Multiplicative TauCeti TauCeti.DynkinType
open scoped Matrix Pointwise

namespace AlgebraicGeometry.Parahoric

universe u v

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Power-Series Order Helpers and Exact Iwahori Factorization -/

section Iwahori

variable (k : Type u) [Field k]

/-- Constant-term evaluation homomorphism `D.points (PowerSeries k) →* D.points k`. -/
noncomputable def ev0PointsMap (D : t.ChevalleyDatum ht) :
    D.points (PowerSeries k) →* D.points k :=
  (D.pointsPresentation (PowerSeries k)).map (D.pointsPresentation k) PowerSeries.constantCoeff

/-- Underlying matrix formula for constant-term evaluation `ev0PointsMap k D`. -/
theorem coe_ev0PointsMap (D : t.ChevalleyDatum ht) (g : D.points (PowerSeries k)) :
    (ev0PointsMap k D g : Matrix.GeneralLinearGroup (Fin D.dim) k) =
      Matrix.GeneralLinearGroup.map PowerSeries.constantCoeff
        (g : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) :=
  GeneralLinear.IntegralPointsPresentation.coe_map
    (D.pointsPresentation (PowerSeries k)) (D.pointsPresentation k) PowerSeries.constantCoeff g

/-- Constant-term evaluation maps `x_γ(a)` to `x_γ(constantCoeff a)`. -/
theorem ev0PointsMap_rootSubgroupPoints (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    (a : PowerSeries k) :
    ev0PointsMap k D (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd a)) =
      D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff a)) := by
  simpa only [ev0PointsMap, toAdd_ofAdd] using
    D.map_rootSubgroupPoints PowerSeries.constantCoeff γ (ofAdd a)

/-- Constant-term evaluation maps integral torus points componentwise via `constantCoeff`. -/
theorem ev0PointsMap_torusPoints (D : t.ChevalleyDatum ht) (s : Fin t.rank → (PowerSeries k)ˣ) :
    ev0PointsMap k D (D.torusPoints (PowerSeries k) s) =
      D.torusPoints k (fun r => Units.map PowerSeries.constantCoeff.toMonoidHom (s r)) :=
  Subtype.ext (by rw [coe_ev0PointsMap]; exact map_torusPoints_eq D PowerSeries.constantCoeff s)

/-- Constant-term evaluation preserves Chevalley Weyl word elements `weylWordElem`. -/
theorem ev0PointsMap_weylWordElem (D : t.ChevalleyDatum ht) (l : List (Fin t.rank)) :
    ev0PointsMap k D (weylWordElem D (PowerSeries k) l) = weylWordElem D k l :=
  Subtype.ext (by rw [coe_ev0PointsMap, map_weylWordElem])

/-- The standard Iwahori subgroup `I₀ = ev₀⁻¹(B(k)) ⊆ D.points (PowerSeries k) ↪ D.points K`. -/
noncomputable def chevalleyIwahori (D : t.ChevalleyDatum ht) :
    Subgroup (D.points (LaurentSeries k)) :=
  ((D.borelSubgroup k).comap (ev0PointsMap k D)).map (powerSeriesPointsMap k D)

/-- Membership criterion for the standard Iwahori subgroup `chevalleyIwahori k D`. -/
theorem mem_chevalleyIwahori_iff (D : t.ChevalleyDatum ht) (g : D.points (LaurentSeries k)) :
    g ∈ chevalleyIwahori k D ↔
      ∃ h : D.points (PowerSeries k),
        ev0PointsMap k D h ∈ D.borelSubgroup k ∧ powerSeriesPointsMap k D h = g := by
  simp only [chevalleyIwahori, Subgroup.mem_map, Subgroup.mem_comap]

/-- Positive integral unipotent subgroup `U⁺(k[[t]]) ⊆ D.points (LaurentSeries k)`. -/
noncomputable def integralPosPoints (D : t.ChevalleyDatum ht) :
    Subgroup (D.points (LaurentSeries k)) :=
  (D.positivePoints (PowerSeries k)).map (powerSeriesPointsMap k D)

/-- Membership criterion for the positive integral unipotent subgroup `integralPosPoints k D`. -/
theorem mem_integralPosPoints_iff (D : t.ChevalleyDatum ht) (g : D.points (LaurentSeries k)) :
    g ∈ integralPosPoints k D ↔
      ∃ u ∈ D.positivePoints (PowerSeries k), powerSeriesPointsMap k D u = g := by
  simp only [integralPosPoints, Subgroup.mem_map]

/-- Strictly negative Iwahori unipotent subgroup `U⁻(t k[[t]]) ⊆ D.points (LaurentSeries k)`. -/
noncomputable def strictNegIwahori (D : t.ChevalleyDatum ht) :
    Subgroup (D.points (LaurentSeries k)) :=
  Subgroup.closure
    {g : D.points (LaurentSeries k) |
      ∃ (γ : Fin t.numRoots) (a : PowerSeries k),
        γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧
        PowerSeries.constantCoeff a = 0 ∧
        g = D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.ofPowerSeries ℤ k a))}

/-- Definitional characterization of `strictNegIwahori k D` as a root-subgroup closure. -/
theorem strictNegIwahori_def (D : t.ChevalleyDatum ht) :
    strictNegIwahori k D =
      Subgroup.closure
        {g : D.points (LaurentSeries k) |
          ∃ (γ : Fin t.numRoots) (a : PowerSeries k),
            γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧
            PowerSeries.constantCoeff a = 0 ∧
            g = D.rootSubgroupPoints γ (LaurentSeries k)
              (ofAdd (HahnSeries.ofPowerSeries ℤ k a))} := by rfl

/-- A Laurent series lies in `k[[t]]` iff it is zero or has nonnegative order. -/
theorem mem_ofPowerSeries_range_iff {a : LaurentSeries k} :
    a ∈ (HahnSeries.ofPowerSeries ℤ k).range ↔ a = 0 ∨ 0 ≤ a.order := by
  constructor
  · rintro ⟨b, rfl⟩
    by_cases hb : HahnSeries.ofPowerSeries ℤ k b = 0
    · exact Or.inl hb
    · right
      by_contra hlt; push Not at hlt
      have hne : (HahnSeries.ofPowerSeries ℤ k b).coeff
          (HahnSeries.ofPowerSeries ℤ k b).order ≠ 0 :=
        HahnSeries.coeff_order_eq_zero.not.mpr hb
      have hzero : (HahnSeries.ofPowerSeries ℤ k b).coeff
          (HahnSeries.ofPowerSeries ℤ k b).order = 0 := by
        have hlt' : (HahnSeries.embDomain (Nat.castOrderEmbedding (α := ℤ))
            (HahnSeries.toPowerSeries.symm b)).order < 0 := by
          simpa only [HahnSeries.ofPowerSeries_apply] using hlt
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨n, hn⟩; rw [Nat.castOrderEmbedding_apply] at hn; omega
      exact hne hzero
  · rintro (rfl | hord)
    · exact ⟨0, map_zero _⟩
    · refine ⟨PowerSeries.X ^ a.order.toNat * a.powerSeriesPart, ?_⟩
      rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, nsmul_eq_mul,
        mul_one, one_pow, Int.toNat_of_nonneg hord]
      exact LaurentSeries.single_order_mul_powerSeriesPart a

/-- A Laurent series lies in `t k[[t]]` iff it is zero or has order at least `1`. -/
theorem exists_ofPowerSeries_const_zero_iff {a : LaurentSeries k} :
    (∃ b : PowerSeries k, PowerSeries.constantCoeff b = 0 ∧
        HahnSeries.ofPowerSeries ℤ k b = a) ↔
      a = 0 ∨ 1 ≤ a.order := by
  constructor
  · rintro ⟨b, hb0, rfl⟩
    by_cases ha : HahnSeries.ofPowerSeries ℤ k b = 0
    · exact Or.inl ha
    · right
      have hnn : 0 ≤ (HahnSeries.ofPowerSeries ℤ k b).order :=
        ((mem_ofPowerSeries_range_iff k).mp ⟨b, rfl⟩).resolve_left ha
      have hne0 : (HahnSeries.ofPowerSeries ℤ k b).order ≠ 0 := by
        intro h0
        have hne : (HahnSeries.ofPowerSeries ℤ k b).coeff 0 ≠ 0 := by
          rw [← h0]; exact HahnSeries.coeff_order_eq_zero.not.mpr ha
        have hc0 : (HahnSeries.ofPowerSeries ℤ k b).coeff ((0 : ℕ) : ℤ) =
            PowerSeries.constantCoeff b := by
          rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
        exact hne (by simpa [hb0] using hc0)
      omega
  · rintro (rfl | hord)
    · exact ⟨0, map_zero _, map_zero _⟩
    · refine ⟨PowerSeries.X ^ a.order.toNat * a.powerSeriesPart, ?_, ?_⟩
      · rw [map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), zero_mul]
      · rw [map_mul, map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, nsmul_eq_mul,
          mul_one, one_pow, Int.toNat_of_nonneg (by omega)]
        exact LaurentSeries.single_order_mul_powerSeriesPart a

/-- Every unit sign `ε : ℤˣ` has Laurent order `0` in `LaurentSeries k`. -/
theorem laurent_order_intCast_unit (ε : ℤˣ) :
    (((ε : ℤ) : LaurentSeries k)).order = 0 := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [HahnSeries.order_neg, HahnSeries.order_one]

/-- If a sorted product of negative root elements over `k` equals `1`, every coordinate is `0`. -/
theorem negRoot_coords_eq_zero_of_prod_eq_one (D : t.ChevalleyDatum ht)
    {l : List (Fin t.numRoots)} (hl_nodup : l.Nodup)
    (hl_neg : ∀ γ ∈ l, γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (hl_sorted : l.Pairwise fun γ₁ γ₂ =>
      -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₁) ≤
        -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₂))
    (a : Fin t.numRoots → k)
    (hprod : (l.map fun γ => D.rootSubgroupPoints γ k (ofAdd (a γ))).prod = 1) :
    ∀ γ ∈ l, a γ = 0 := by
  let K := LaurentSeries k
  let φ : k →+* K := HahnSeries.C
  let s : Fin t.rank → Kˣ :=
    fun r => laurentUniformizer k ^ (chevalleyIntDeg t ht (D.weightLatticeBasis r))
  have hchar : ∀ γ : Fin t.numRoots,
      (torusCharacter s (D.coordinateRoot γ) : K) =
        HahnSeries.single (chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ)) 1 := by
    intro γ
    have hsum : ∑ r : Fin t.rank, D.coordinateRoot γ r *
        chevalleyIntDeg t ht (D.weightLatticeBasis r) =
        chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ) := by
      rw [← D.sum_coordinateRoot_smul γ, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
    rw [torusCharacter_def, ← Units.coeHom_apply, map_prod]
    have hprod_s : ∀ S : Finset (Fin t.rank),
        ∏ r ∈ S, ((s r ^ D.coordinateRoot γ r : Kˣ) : K) =
          HahnSeries.single (∑ r ∈ S, D.coordinateRoot γ r *
            chevalleyIntDeg t ht (D.weightLatticeBasis r)) 1 := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp [HahnSeries.single_zero_one]
      | insert r S hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr, ih]
        have hs_pow : ((s r ^ D.coordinateRoot γ r : Kˣ) : K) =
            HahnSeries.single (D.coordinateRoot γ r *
              chevalleyIntDeg t ht (D.weightLatticeBasis r)) 1 := by
          dsimp only [s]
          rw [← zpow_mul, mul_comm, laurentUniformizer_zpow]
        rw [hs_pow, HahnSeries.single_mul_single, one_mul]
    simp only [Units.coeHom_apply]
    rw [hprod_s Finset.univ, hsum]
  let c : Fin t.numRoots → K := fun γ =>
    HahnSeries.single (chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ)) (a γ)
  have hprod_K : (l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (c γ))).prod = 1 := by
    let mapφ := (D.pointsPresentation k).map (D.pointsPresentation K) φ
    have h1 : mapφ ((l.map fun γ => D.rootSubgroupPoints γ k (ofAdd (a γ))).prod) = 1 := by
      rw [hprod, map_one]
    have hconj : D.torusPoints K s *
        mapφ ((l.map fun γ => D.rootSubgroupPoints γ k (ofAdd (a γ))).prod) *
        (D.torusPoints K s)⁻¹ = 1 := by
      rw [h1]; simp
    have hmap_prod : ∀ l' : List (Fin t.numRoots),
        D.torusPoints K s *
          mapφ ((l'.map fun γ => D.rootSubgroupPoints γ k (ofAdd (a γ))).prod) *
          (D.torusPoints K s)⁻¹ =
        (l'.map fun γ => D.rootSubgroupPoints γ K (ofAdd (c γ))).prod := by
      intro l'
      induction l' with
      | nil => simp
      | cons γ tl ih =>
        rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.prod_cons, ← ih]
        have hstep : D.torusPoints K s *
              (mapφ (D.rootSubgroupPoints γ k (ofAdd (a γ))) *
                mapφ ((tl.map fun δ => D.rootSubgroupPoints δ k (ofAdd (a δ))).prod)) *
              (D.torusPoints K s)⁻¹ =
            (D.torusPoints K s * mapφ (D.rootSubgroupPoints γ k (ofAdd (a γ))) *
              (D.torusPoints K s)⁻¹) *
            (D.torusPoints K s *
              mapφ ((tl.map fun δ => D.rootSubgroupPoints δ k (ofAdd (a δ))).prod) *
              (D.torusPoints K s)⁻¹) := by group
        rw [hstep]
        congr 1
        have hmap_γ : mapφ (D.rootSubgroupPoints γ k (ofAdd (a γ))) =
            D.rootSubgroupPoints γ K (ofAdd (φ (a γ))) := by
          simpa only [mapφ, toAdd_ofAdd] using D.map_rootSubgroupPoints φ γ (ofAdd (a γ))
        rw [hmap_γ, D.torusPoints_conj_rootSubgroupPoints, hchar γ]
        congr 2
        dsimp only [c, φ]
        rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
    rw [← hmap_prod l, hconj]
  have hmem : ∀ r s' : Fin D.dim,
      (((l.map fun γ => D.rootSubgroupPoints γ K (ofAdd (c γ))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s' ∈
        (HahnSeries.ofPowerSeries ℤ k).range := by
    intro r s'
    rw [hprod_K]
    change (1 : Matrix (Fin D.dim) (Fin D.dim) K) r s' ∈ _
    by_cases hrs : r = s'
    · subst hrs; simp
    · simp [Matrix.one_apply_ne hrs]
  have hex := extract_negRoot_coords_mem_subring D (HahnSeries.ofPowerSeries ℤ k).range
    (chevalleyIntDeg t ht) (fun γ hγ => chevalleyIntDeg_neg_of_negRoot t ht hγ)
    hl_nodup hl_neg hl_sorted c hmem
  intro γ hγ
  by_contra ha
  have hord := ((mem_ofPowerSeries_range_iff k).mp (hex γ hγ)).resolve_left
    (HahnSeries.single_ne_zero ha)
  rw [HahnSeries.order_single ha] at hord
  have hneg := chevalleyIntDeg_neg_of_negRoot t ht (hl_neg γ hγ)
  omega

private theorem negPoints_inf_borelSubgroup_eq_bot (D : t.ChevalleyDatum ht) (F : Type v)
    [Field F] :
    chevalleyNegPoints D F ⊓ D.borelSubgroup F = ⊥ := by
  rw [eq_bot_iff]; intro g ⟨hgN, hgB⟩; rw [Subgroup.mem_bot]
  obtain ⟨u, hu, s, hs⟩ := (D.mem_borelSubgroup_iff F).mp hgB
  have hlow := blockUnitriangular_chevalleyNegPoints D F hgN
  have hup : (((g : Matrix.GeneralLinearGroup (Fin D.dim) F) :
      Matrix (Fin D.dim) (Fin D.dim) F)).BlockTriangular (chevalleyWeightRank D) :=
    hs ▸ (blockUnitriangular_positivePoints D F hu).blockTriangular.mul
      (blockTriangular_torusPoints D F s).1
  apply Subtype.ext; apply Units.ext
  refine Matrix.ext fun i j => ?_
  change (((g : Matrix.GeneralLinearGroup (Fin D.dim) F) :
      Matrix (Fin D.dim) (Fin D.dim) F) i j) = (1 : Matrix (Fin D.dim) (Fin D.dim) F) i j
  by_cases hij : chevalleyWeightRank D i = chevalleyWeightRank D j
  · simpa [Matrix.one_apply] using hlow.apply_of_eq hij
  · rw [Matrix.one_apply_ne (fun h => hij (congrArg _ h))]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hlow.blockTriangular hlt
    · exact hup hgt

/-- **Forward Iwahori factorization**: every element of `chevalleyIwahori k D` factors as
`uNeg * t₀ * uPos` with `uNeg ∈ strictNegIwahori k D`, `t₀ ∈ integralTorus k D`, and
`uPos ∈ integralPosPoints k D`. -/
theorem mem_chevalleyIwahori_iff_exists_neg_torus_pos (D : t.ChevalleyDatum ht)
    (g : D.points (LaurentSeries k)) :
    g ∈ chevalleyIwahori k D ↔
      ∃ uNeg ∈ strictNegIwahori k D, ∃ t₀ ∈ integralTorus k D, ∃ uPos ∈ integralPosPoints k D,
        g = uNeg * t₀ * uPos := by
  constructor
  · rintro ⟨h, hhB, rfl⟩
    have hev_big : ev0PointsMap k D h ∈ chevalleyBigCell D k := by
      obtain ⟨u, hu, s, hs⟩ := (D.mem_borelSubgroup_iff k).mp hhB
      rw [mem_chevalleyBigCell_iff]
      refine ⟨1, Subgroup.one_mem _, s,
        (D.torusPoints k s)⁻¹ * u * D.torusPoints k s, ?_, by rw [← hs]; group⟩
      exact (Subgroup.mem_normalizer_iff.mp
        (Subgroup.inv_mem _ (D.range_torusPoints_le_normalizer_positivePoints k ⟨s, rfl⟩)) u).mp hu
    have hh_big : h ∈ chevalleyBigCell D (PowerSeries k) := by
      have hevk := (mem_chevalleyBigCell_iff_isUnit_denom D (ev0PointsMap k D h)).mp hev_big
      rw [eval_chevalleyBigCellDenom_of_point] at hevk
      rw [mem_chevalleyBigCell_iff_isUnit_denom, PowerSeries.isUnit_iff_constantCoeff,
        eval_chevalleyBigCellDenom_of_point, map_prod]
      convert hevk using 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [RingHom.map_det, coe_ev0PointsMap]; rfl
    obtain ⟨uNeg, huNeg, s, uPos, huPos, hh_eq⟩ := (mem_chevalleyBigCell_iff D _ h).mp hh_big
    have hev_uNeg : ev0PointsMap k D uNeg = 1 := by
      have hB : ev0PointsMap k D uNeg ∈ D.borelSubgroup k := by
        have h1 : ev0PointsMap k D uNeg = ev0PointsMap k D h *
            (ev0PointsMap k D uPos)⁻¹ * (ev0PointsMap k D (D.torusPoints (PowerSeries k) s))⁻¹ := by
          rw [hh_eq, map_mul, map_mul]; group
        rw [h1]
        have huPos_k : ev0PointsMap k D uPos ∈ D.positivePoints k :=
          D.map_positivePoints_le PowerSeries.constantCoeff ⟨uPos, huPos, rfl⟩
        have hs_k : ev0PointsMap k D (D.torusPoints (PowerSeries k) s) ∈ D.borelSubgroup k := by
          rw [ev0PointsMap_torusPoints]; exact D.range_torusPoints_le_borelSubgroup k ⟨_, rfl⟩
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hhB
          (Subgroup.inv_mem _ (D.positivePoints_le_borelSubgroup k huPos_k)))
          (Subgroup.inv_mem _ hs_k)
      have hN : ev0PointsMap k D uNeg ∈ chevalleyNegPoints D k := by
        have hsub : chevalleyNegPoints D (PowerSeries k) ≤
            (chevalleyNegPoints D k).comap (ev0PointsMap k D) :=
          (chevalleyNegPoints_le_iff D).mpr fun γ hγ u => by
            change ev0PointsMap k D (D.rootSubgroupPoints γ (PowerSeries k) u) ∈
              chevalleyNegPoints D k
            rw [← ofAdd_toAdd u, ev0PointsMap_rootSubgroupPoints]
            exact rootSubgroupPoints_mem_chevalleyNegPoints D k hγ _
        exact hsub huNeg
      exact (Subgroup.mem_bot.mp <| negPoints_inf_borelSubgroup_eq_bot D k ▸ ⟨hN, hB⟩)
    let lNeg : List (Fin t.numRoots) :=
      (negRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList.insertionSort
        fun γ₁ γ₂ => -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₁) ≤
          -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₂)
    have hl_nodup : lNeg.Nodup :=
      (List.perm_insertionSort _ _).nodup_iff.mpr (Finset.nodup_toList _)
    have hl_cover : ∀ γ, γ ∈ lNeg ↔
        γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := fun γ => by
      dsimp only [lNeg]; rw [List.mem_insertionSort, Finset.mem_toList, mem_negRootsFinset]
    have hl_sorted : lNeg.Pairwise fun γ₁ γ₂ =>
        -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₁) ≤
          -chevalleyIntDeg t ht ((t.simplyConnectedRootDatum ht).root γ₂) :=
      List.pairwise_insertionSort _ _
    obtain ⟨c, hc⟩ := (mem_chevalleyNegPoints_iff_exists_prod D (PowerSeries k) hl_nodup hl_cover
      uNeg).mp huNeg
    have hprod_k : (lNeg.map fun γ =>
        D.rootSubgroupPoints γ k (ofAdd (PowerSeries.constantCoeff (c γ)))).prod = 1 := by
      have hmap : ev0PointsMap k D
          ((lNeg.map fun γ => D.rootSubgroupPoints γ (PowerSeries k) (ofAdd (c γ))).prod) = 1 := by
        rw [hc, hev_uNeg]
      rw [map_list_prod, List.map_map] at hmap
      simpa only [Function.comp_def, ev0PointsMap_rootSubgroupPoints] using hmap
    have hc0 := negRoot_coords_eq_zero_of_prod_eq_one k D hl_nodup
      (fun γ hγ => (hl_cover γ).mp hγ) hl_sorted (fun γ => PowerSeries.constantCoeff (c γ)) hprod_k
    refine ⟨powerSeriesPointsMap k D uNeg, ?_,
      powerSeriesPointsMap k D (D.torusPoints (PowerSeries k) s),
      (mem_integralTorus_iff k D _).mpr ⟨s, rfl⟩,
      powerSeriesPointsMap k D uPos, ⟨uPos, huPos, rfl⟩, by rw [hh_eq, map_mul, map_mul]⟩
    rw [← hc, map_list_prod, List.map_map]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hx
    rw [Function.comp_apply, powerSeriesPointsMap_rootSubgroupPoints]
    exact Subgroup.subset_closure ⟨γ, c γ, (hl_cover γ).mp hγ, hc0 γ hγ, rfl⟩
  · rintro ⟨uNeg, huNeg, t₀, ht₀, uPos, huPos, rfl⟩
    have hsubN : strictNegIwahori k D ≤ chevalleyIwahori k D := by
      rw [strictNegIwahori, Subgroup.closure_le]
      rintro _ ⟨γ, a, _, ha0, rfl⟩
      refine ⟨D.rootSubgroupPoints γ (PowerSeries k) (ofAdd a), ?_,
        powerSeriesPointsMap_rootSubgroupPoints k D γ a⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, ev0PointsMap_rootSubgroupPoints, ha0, ofAdd_zero,
        map_one]; exact Subgroup.one_mem _
    have hsubT : integralTorus k D ≤ chevalleyIwahori k D := by
      intro x hx
      obtain ⟨s, rfl⟩ := (mem_integralTorus_iff k D x).mp hx
      refine ⟨D.torusPoints (PowerSeries k) s, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, ev0PointsMap_torusPoints]
      exact D.range_torusPoints_le_borelSubgroup k ⟨_, rfl⟩
    have hsubP : integralPosPoints k D ≤ chevalleyIwahori k D := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨u, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap]
      exact D.positivePoints_le_borelSubgroup k
        (D.map_positivePoints_le PowerSeries.constantCoeff ⟨u, hu, rfl⟩)
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hsubN huNeg) (hsubT ht₀)) (hsubP huPos)

/-- **Reverse Iwahori factorization**: every element of `chevalleyIwahori k D` also factors as
`uPos * t₀ * uNeg`. -/
theorem exists_pos_torus_neg_of_mem_chevalleyIwahori (D : t.ChevalleyDatum ht)
    {g : D.points (LaurentSeries k)} (hg : g ∈ chevalleyIwahori k D) :
    ∃ uPos ∈ integralPosPoints k D, ∃ t₀ ∈ integralTorus k D, ∃ uNeg ∈ strictNegIwahori k D,
      g = uPos * t₀ * uNeg := by
  obtain ⟨uNeg, huNeg, t₀, ht₀, uPos, huPos, hinv⟩ :=
    (mem_chevalleyIwahori_iff_exists_neg_torus_pos k D g⁻¹).mp (Subgroup.inv_mem _ hg)
  exact ⟨uPos⁻¹, Subgroup.inv_mem _ huPos, t₀⁻¹, Subgroup.inv_mem _ ht₀,
    uNeg⁻¹, Subgroup.inv_mem _ huNeg, by simpa [mul_assoc] using congrArg Inv.inv hinv⟩

/-- The Iwahori subgroup `chevalleyIwahori k D` is contained in `chevalleyAffineConnected k D`. -/
theorem chevalleyIwahori_le_affineConnected (D : t.ChevalleyDatum ht) :
    chevalleyIwahori k D ≤ chevalleyAffineConnected k D := by
  intro g hg
  rw [chevalleyAffineConnected_def]
  obtain ⟨uNeg, huNeg, t₀, ht₀, uPos, huPos, rfl⟩ :=
    (mem_chevalleyIwahori_iff_exists_neg_torus_pos k D g).mp hg
  have hN : strictNegIwahori k D ≤ chevalleyElemPoints D (LaurentSeries k) := by
    rw [strictNegIwahori, Subgroup.closure_le]
    rintro _ ⟨γ, a, _, _, rfl⟩
    exact rootSubgroupPoints_mem_chevalleyElemPoints D _ γ _
  have hP : integralPosPoints k D ≤ chevalleyElemPoints D (LaurentSeries k) := by
    rintro _ ⟨u, hu, rfl⟩
    have hpos : powerSeriesPointsMap k D u ∈ D.positivePoints (LaurentSeries k) := by
      rw [powerSeriesPointsMap_def]
      exact D.map_positivePoints_le (HahnSeries.ofPowerSeries ℤ k) ⟨u, hu, rfl⟩
    exact positivePoints_le_chevalleyElemPoints D _ hpos
  exact Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.mem_sup_left (hN huNeg)) (Subgroup.mem_sup_right ht₀))
    (Subgroup.mem_sup_left (hP huPos))

/-- The intersection of `chevalleyIwahori k D` with `D.weylSubgroup (LaurentSeries k)` is
precisely `integralTorus k D`. -/
theorem chevalleyIwahori_inf_weylSubgroup (D : t.ChevalleyDatum ht) :
    chevalleyIwahori k D ⊓ D.weylSubgroup (LaurentSeries k) = integralTorus k D := by
  apply le_antisymm
  · rintro n ⟨⟨h, hhB, hn_eq⟩, hnW⟩
    obtain ⟨l, s, hls⟩ := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D _ n).mp hnW
    have hs_memO : D.torusPoints (LaurentSeries k) s ∈ (powerSeriesPointsMap k D).range := by
      have hrew : D.torusPoints (LaurentSeries k) s =
          (weylWordElem D (LaurentSeries k) l)⁻¹ * n := by rw [hls]; group
      rw [hrew, ← hn_eq, ← powerSeriesPointsMap_weylWordElem k D l, ← map_inv, ← map_mul]
      exact ⟨_, rfl⟩
    have hs_int : D.torusPoints (LaurentSeries k) s ∈ integralTorus k D :=
      torusPoints_mem_integralTorus_of_mem_powerSeries k D hs_memO
    obtain ⟨v, hv⟩ := (mem_integralTorus_iff k D _).mp hs_int
    have hh_eq : h = weylWordElem D (PowerSeries k) l * D.torusPoints (PowerSeries k) v := by
      apply powerSeriesPointsMap_injective k D
      rw [hn_eq, map_mul, powerSeriesPointsMap_weylWordElem, hv, hls]
    have hwl_B : weylWordElem D k l ∈ D.borelSubgroup k := by
      have h1 : ev0PointsMap k D h ∈ D.borelSubgroup k := hhB
      rw [hh_eq, map_mul, ev0PointsMap_weylWordElem, ev0PointsMap_torusPoints] at h1
      have h2 : D.torusPoints k (fun r => Units.map PowerSeries.constantCoeff.toMonoidHom (v r)) ∈
          D.borelSubgroup k := D.range_torusPoints_le_borelSubgroup k ⟨_, rfl⟩
      exact (Subgroup.mul_mem_cancel_right _ h2).mp h1
    have hwl_one : t.geckWeylWordProd ht l = 1 :=
      weylWordElem_eq_one_of_mem_borelSubgroup D k hwl_B
    obtain ⟨u_int, hu_int⟩ := weylWordElem_mem_torusPoints_int_of_eq_one D hwl_one
    have hwl_int : weylWordElem D (LaurentSeries k) l ∈ integralTorus k D := by
      have hmap : weylWordElem D (LaurentSeries k) l =
          D.torusPoints (LaurentSeries k)
            (fun r => Units.map (Int.castRingHom (LaurentSeries k)).toMonoidHom (u_int r)) := by
        apply Subtype.ext
        rw [← map_weylWordElem D (Int.castRingHom (LaurentSeries k)) l, ← hu_int]
        exact map_torusPoints_eq D (Int.castRingHom (LaurentSeries k)) u_int
      rw [hmap]; exact torusPoints_int_mem_integralTorus k D u_int
    rw [hls]; exact Subgroup.mul_mem _ hwl_int hs_int
  · refine le_inf ?_ ?_
    · intro x hx
      obtain ⟨v, rfl⟩ := (mem_integralTorus_iff k D x).mp hx
      refine ⟨D.torusPoints (PowerSeries k) v, ?_, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, ev0PointsMap_torusPoints]
      exact D.range_torusPoints_le_borelSubgroup k ⟨_, rfl⟩
    · intro x hx
      obtain ⟨v, rfl⟩ := (mem_integralTorus_iff k D x).mp hx
      rw [powerSeriesPointsMap_torusPoints]; exact D.torusPoints_mem_weylSubgroup _ _

end Iwahori

/-! ### 2. Affine Conjugation on Root Subgroups and `Ω`-Normalization of `I₀` -/

section AffineRootAction

variable (k : Type u) [Field k]

/-- Positive affine-root condition on `(γ, m)` relative to the fundamental alcove: `m ≥ 0` for
positive roots `γ` and `m ≥ 1` for negative roots `γ`. -/
def isPosAffineRootVal (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) (m : ℤ) : Prop :=
  (γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧ 0 ≤ m) ∨
    (γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧ 1 ≤ m)

/-- Unfolding equivalence for the positive affine-root valuation predicate `isPosAffineRootVal`. -/
theorem isPosAffineRootVal_iff (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) (m : ℤ) :
    isPosAffineRootVal t ht γ m ↔
      (γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧ 0 ≤ m) ∨
        (γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) ∧ 1 ≤ m) := Iff.rfl

/-- On any point `x₀` of the open fundamental alcove, `isPosAffineRootVal t ht γ m` is equivalent
to `0 < P.root' γ x₀ + m`. -/
theorem isPosAffineRootVal_iff_root'_add_pos {x₀ : Fin t.rank → ℚ}
    (hx₀ : let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
      x₀ ∈ RootPairing.fundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht))
    (γ : Fin t.numRoots) (m : ℤ) :
    isPosAffineRootVal t ht γ m ↔ 0 < (t.rationalRootSystem ht).root' γ x₀ + (m : ℚ) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  have hlt1 := RootPairing.root'_lt_one_of_mem_fundamentalAlcove hx₀ γ
  have hgt1 := RootPairing.neg_one_lt_root'_of_mem_fundamentalAlcove hx₀ γ
  by_cases hγ : (t.rationalBase ht).IsPos γ
  · have hpos : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
      (mem_posRoots _ _ _).mpr hγ
    have hnotneg : γ ∉ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
      rw [mem_negRoots]; exact not_not.mpr hγ
    have h0 : 0 < (t.rationalRootSystem ht).root' γ x₀ :=
      ((RootPairing.mem_fundamentalAlcove_iff_forall_isPos).mp hx₀ γ hγ).1
    simp only [isPosAffineRootVal, hpos, hnotneg, true_and, false_and, or_false]
    refine ⟨fun hm => by have : (0 : ℚ) ≤ m := (by exact_mod_cast hm); linarith, fun h => ?_⟩
    have h2 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℚ) < m)
    omega
  · have hneg : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
      (mem_negRoots _ _ _).mpr hγ
    have hnotpos : γ ∉ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
      rw [mem_posRoots]; exact hγ
    have h0 : (t.rationalRootSystem ht).root' γ x₀ < 0 :=
      RootPairing.root'_neg_of_not_isPos (fun j hj =>
        ((RootPairing.mem_fundamentalAlcove_iff_forall_isPos).mp hx₀ j
          (RootPairing.Base.isPos_of_mem_support hj)).1) hγ
    simp only [isPosAffineRootVal, hneg, hnotpos, true_and, false_and, false_or]
    refine ⟨fun hm => by have : (1 : ℚ) ≤ m := (by exact_mod_cast hm); linarith, fun h => ?_⟩
    have h2 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℚ) < m)
    omega

/-- Exact valuation characterization of `x_γ(a) ∈ chevalleyIwahori k D`. -/
theorem rootSubgroupPoints_mem_chevalleyIwahori_iff (D : t.ChevalleyDatum ht)
    (γ : Fin t.numRoots) (a : LaurentSeries k) :
    D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) ∈ chevalleyIwahori k D ↔
      a = 0 ∨ isPosAffineRootVal t ht γ a.order := by
  constructor
  · intro hmem
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      obtain ⟨h, hhB, hh_eq⟩ := hmem
      have hent : ∀ r s : Fin D.dim,
          ((([γ].map fun δ => D.rootSubgroupPoints δ (LaurentSeries k) (ofAdd a)).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
            Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) r s ∈
          (HahnSeries.ofPowerSeries ℤ k).range := by
        intro r s
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← hh_eq,
          coe_powerSeriesPointsMap]
        exact ⟨((h : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) :
          Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)) r s, rfl⟩
      by_cases hγ : (t.rationalBase ht).IsPos γ
      · have hpos : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
          (mem_posRoots _ _ _).mpr hγ
        have hS := extract_posRoot_coords_mem_subring D (HahnSeries.ofPowerSeries ℤ k).range
          (chevalleyIntDeg t ht) (fun δ hδ => chevalleyIntDeg_pos_of_posRoot t ht hδ)
          (List.nodup_singleton γ) (fun _ h => by rw [List.mem_singleton.mp h]; exact hpos)
          (List.pairwise_singleton _ γ) (fun _ => a) hent γ (List.mem_singleton_self γ)
        exact Or.inl ⟨hpos, ((mem_ofPowerSeries_range_iff k).mp hS).resolve_left ha⟩
      · have hneg : γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
          (mem_negRoots _ _ _).mpr hγ
        have hS := extract_negRoot_coords_mem_subring D (HahnSeries.ofPowerSeries ℤ k).range
          (chevalleyIntDeg t ht) (fun δ hδ => chevalleyIntDeg_neg_of_negRoot t ht hδ)
          (List.nodup_singleton γ) (fun _ h => by rw [List.mem_singleton.mp h]; exact hneg)
          (List.pairwise_singleton _ γ) (fun _ => a) hent γ (List.mem_singleton_self γ)
        obtain ⟨b, rfl⟩ := hS
        have hh_eq' : h = D.rootSubgroupPoints γ (PowerSeries k) (ofAdd b) := by
          apply powerSeriesPointsMap_injective k D
          rw [hh_eq, powerSeriesPointsMap_rootSubgroupPoints]
        have hev_one : ev0PointsMap k D h = 1 := by
          have hN : ev0PointsMap k D h ∈ chevalleyNegPoints D k := by
            rw [hh_eq', ev0PointsMap_rootSubgroupPoints]
            exact rootSubgroupPoints_mem_chevalleyNegPoints D k hneg _
          exact Subgroup.mem_bot.mp <| negPoints_inf_borelSubgroup_eq_bot D k ▸ ⟨hN, hhB⟩
        rw [hh_eq', ev0PointsMap_rootSubgroupPoints] at hev_one
        have hb0 : PowerSeries.constantCoeff b = 0 :=
          negRoot_coords_eq_zero_of_prod_eq_one k D (List.nodup_singleton γ)
            (fun _ h => by rw [List.mem_singleton.mp h]; exact hneg)
            (List.pairwise_singleton _ γ) (fun _ => PowerSeries.constantCoeff b)
            (by simpa using hev_one) γ (List.mem_singleton_self γ)
        exact Or.inr ⟨hneg,
          ((exists_ofPowerSeries_const_zero_iff k).mp ⟨b, hb0, rfl⟩).resolve_left ha⟩
  · rintro (rfl | (⟨hpos, hord⟩ | ⟨hneg, hord⟩))
    · simp
    · obtain ⟨b, rfl⟩ := (mem_ofPowerSeries_range_iff k).mpr (Or.inr hord)
      refine ⟨D.rootSubgroupPoints γ (PowerSeries k) (ofAdd b), ?_,
        powerSeriesPointsMap_rootSubgroupPoints k D γ b⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, ev0PointsMap_rootSubgroupPoints]
      exact D.positivePoints_le_borelSubgroup k (D.rootSubgroupPoints_mem_positivePoints k hpos _)
    · obtain ⟨b, hb0, rfl⟩ := (exists_ofPowerSeries_const_zero_iff k).mpr (Or.inr hord)
      refine ⟨D.rootSubgroupPoints γ (PowerSeries k) (ofAdd b), ?_,
        powerSeriesPointsMap_rootSubgroupPoints k D γ b⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, ev0PointsMap_rootSubgroupPoints, hb0, ofAdd_zero,
        map_one]
      exact Subgroup.one_mem _

/-- Conjugating a root subgroup by `weylWordElem D A l` scales the parameter by a sign `ε : ℤˣ`. -/
theorem weylWordElem_conj_rootSubgroupPoints (D : t.ChevalleyDatum ht) (A : Type v) [CommRing A]
    (l : List (Fin t.rank)) (β : Fin t.numRoots) :
    ∃ ε : ℤˣ, ∀ b : A,
      weylWordElem D A l * D.rootSubgroupPoints β A (ofAdd b) * (weylWordElem D A l)⁻¹ =
        D.rootSubgroupPoints
          ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) β) A
          (ofAdd (((ε : ℤ) : A) * b)) := by
  induction l with
  | nil =>
    refine ⟨1, fun b => by simp⟩
  | cons i tl ih =>
    obtain ⟨ε₁, hε₁⟩ := ih
    let δ := (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht tl) β
    let ε₂ := t.chevalleyWeylSign ht (t.simpleIndex ht i) δ
    refine ⟨ε₂ * ε₁, fun b => ?_⟩
    rw [weylWordElem_cons, geckWeylWordProd_cons, map_mul, Equiv.Perm.mul_apply]
    have hassoc : D.weylElement (t.simpleIndex ht i) A 1 * weylWordElem D A tl *
          D.rootSubgroupPoints β A (ofAdd b) *
          (D.weylElement (t.simpleIndex ht i) A 1 * weylWordElem D A tl)⁻¹ =
        D.weylElement (t.simpleIndex ht i) A 1 *
          (weylWordElem D A tl * D.rootSubgroupPoints β A (ofAdd b) * (weylWordElem D A tl)⁻¹) *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by group
    rw [hassoc, hε₁ b, D.weylElement_conj_rootSubgroupPoints]
    change D.rootSubgroupPoints _ A (ofAdd (((ε₂ : ℤ) : A) * (((ε₁ : ℤ) : A) * b))) = _
    rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
    rfl

/-- Exact affine-root conjugation formula for `n ∈ D.weylSubgroup (LaurentSeries k)`: conjugating
`x_γ(a)` produces `x_{γ'}(u * a)` with a unit `u : (LaurentSeries k)ˣ` satisfying the exact
affine invariance `P.root' γ' (affProj n x) + (u : K).order = P.root' γ x` for all `x`. -/
theorem weylSubgroup_conj_rootSubgroupPoints_order (D : t.ChevalleyDatum ht)
    (n : D.weylSubgroup (LaurentSeries k)) (γ : Fin t.numRoots) :
    ∃ (γ' : Fin t.numRoots) (u : (LaurentSeries k)ˣ),
      (∀ a : LaurentSeries k,
        (n : D.points (LaurentSeries k)) * D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) *
          (n : D.points (LaurentSeries k))⁻¹ =
        D.rootSubgroupPoints γ' (LaurentSeries k) (ofAdd ((u : LaurentSeries k) * a))) ∧
      (∀ x : Fin t.rank → ℚ,
        (t.rationalRootSystem ht).root' γ' (affineWeylProj k D n x) +
          ((u : LaurentSeries k).order : ℚ) =
        (t.rationalRootSystem ht).root' γ x) := by
  let K := LaurentSeries k
  obtain ⟨l, s, hls⟩ := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D K n.1).mp n.2
  have hnEq : n = ⟨weylWordElem D K l, weylWordElem_mem_weylSubgroup D K l⟩ *
      ⟨D.torusPoints K s, D.torusPoints_mem_weylSubgroup K s⟩ := Subtype.ext hls
  obtain ⟨ε, hε⟩ := weylWordElem_conj_rootSubgroupPoints D K l γ
  let u_ε : Kˣ := Units.map (Int.castRingHom K).toMonoidHom ε
  let u_s : Kˣ := torusCharacter s (D.coordinateRoot γ)
  let γ' := (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ
  refine ⟨γ', u_ε * u_s, fun a => ?_, fun x => ?_⟩
  · have hstep : n.1 * D.rootSubgroupPoints γ K (ofAdd a) * n.1⁻¹ =
        weylWordElem D K l *
          (D.torusPoints K s * D.rootSubgroupPoints γ K (ofAdd a) * (D.torusPoints K s)⁻¹) *
          (weylWordElem D K l)⁻¹ := by rw [hls]; group
    rw [hstep, D.torusPoints_conj_rootSubgroupPoints, hε]
    have hval : ((u_ε * u_s : Kˣ) : K) * a = ((ε : ℤ) : K) * ((u_s : K) * a) := by
      change ((Int.castRingHom K) (ε : ℤ) * (u_s : K)) * a = ((ε : ℤ) : K) * ((u_s : K) * a)
      simp [mul_assoc]
    rw [hval]
  · have hord_s : ((u_s : K).order : ℚ) =
        (t.rationalRootSystem ht).root' γ
          (cocharRat D (Multiplicative.toAdd (torusValVec k s))) := by
      have hchar : (u_s : K).order =
          ∑ m, D.coordinateRoot γ m * Multiplicative.toAdd (torusValVec k s) m := by
        dsimp only [u_s]
        rw [torusCharacter_def, ← Units.coeHom_apply, map_prod]
        have hprod : ∀ S : Finset (Fin t.rank),
            (∏ m ∈ S, ((s m ^ D.coordinateRoot γ m : Kˣ) : K)).order =
            ∑ m ∈ S, D.coordinateRoot γ m * (s m : K).order := by
          intro S
          classical
          induction S using Finset.induction_on with
          | empty => simp [HahnSeries.order_one]
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
              HahnSeries.order_mul (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun m _ =>
                Units.ne_zero _), ih, Units.val_zpow_eq_zpow_val]
            have hzpow : ∀ (v : Kˣ) (z : ℤ), ((v : K) ^ z).order = z * (v : K).order := by
              intro v z
              have hnat : ∀ m : ℕ, ((v : K) ^ m).order = (m : ℤ) * (v : K).order := fun m => by
                induction m with
                | zero => simp [HahnSeries.order_one]
                | succ m ih' =>
                  rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m (Units.ne_zero v))
                    (Units.ne_zero v), ih', Nat.cast_succ, add_mul, one_mul]
              have hinv : ∀ w : Kˣ, ((w : K)⁻¹).order = -(w : K).order := fun w => by
                have h0 : ((w : K) * (w : K)⁻¹).order = 0 := by
                  rw [mul_inv_cancel₀ (Units.ne_zero w), HahnSeries.order_one]
                rw [HahnSeries.order_mul (Units.ne_zero w) (inv_ne_zero (Units.ne_zero w))] at h0
                omega
              cases z with
              | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat m
              | negSucc m =>
                have hrew : ((v : K) ^ (m + 1))⁻¹ = ((v ^ (m + 1) : Kˣ) : K)⁻¹ := by
                  rw [Units.val_pow_eq_pow_val]
                rw [zpow_negSucc, hrew, hinv (v ^ (m + 1)), Units.val_pow_eq_pow_val,
                  hnat (m + 1), Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
                ring
            rw [hzpow]
        simpa only [Units.coeHom_apply, torusValVec_apply] using hprod Finset.univ
      rw [hchar, root'_cocharRat]
    have hord_u : (((u_ε * u_s : Kˣ) : K).order : ℚ) = ((u_s : K).order : ℚ) := by
      rw [Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _), Int.cast_add]
      have hε0 : ((u_ε : K).order : ℚ) = 0 := by
        have hval : (u_ε : K) = ((ε : ℤ) : K) := by
          change (Int.castRingHom K) (ε : ℤ) = ((ε : ℤ) : K)
          simp
        rw [hval]
        exact_mod_cast laurent_order_intCast_unit k ε
      rw [hε0, zero_add]
    rw [hnEq, map_mul, affineWeylProj_weylWordElem, affineWeylProj_torusPoints,
      AffineEquiv.coe_mul, Function.comp_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.constVAdd_apply, vadd_eq_add, root'_weylToCorefl]
    have hinv_γ' : (t.simplyConnectedRootDatum ht).weylGroupToPerm
        (t.geckWeylWordProd ht l)⁻¹ γ' = γ := by
      dsimp only [γ']
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    rw [hinv_γ', map_add, map_neg, hord_u, hord_s]
    ring

/-- The Kottwitz complement `Ω` normalizes the Iwahori subgroup `chevalleyIwahori k D`. -/
theorem chevalleyKottwitzComplement_le_normalizer_iwahori (D : t.ChevalleyDatum ht) :
    chevalleyKottwitzComplement k D ≤
      Subgroup.normalizer (chevalleyIwahori k D : Set (D.points (LaurentSeries k))) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty (t.rationalBase ht)
  have hconj_mem : ∀ ω ∈ chevalleyKottwitzComplement k D, ∀ g ∈ chevalleyIwahori k D,
      ω * g * ω⁻¹ ∈ chevalleyIwahori k D := by
    intro ω hω g hg
    obtain ⟨n, hn, rfl⟩ := (mem_chevalleyKottwitzComplement_iff k D ω).mp hω
    have hfx₀ : affineWeylProj k D n x₀ ∈
        RootPairing.fundamentalAlcove (t.rationalRootSystem ht) (t.rationalBase ht) :=
      ((RootPairing.mem_fundamentalAlcoveStabilizer_iff_apply_mem hx₀).mp hn).2
    obtain ⟨uNeg, huNeg, t₀, ht₀, uPos, huPos, rfl⟩ :=
      (mem_chevalleyIwahori_iff_exists_neg_torus_pos k D g).mp hg
    have hconj_root : ∀ (γ : Fin t.numRoots) (a : LaurentSeries k),
        D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) ∈ chevalleyIwahori k D →
        (n : D.points (LaurentSeries k)) * D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd a) *
          (n : D.points (LaurentSeries k))⁻¹ ∈ chevalleyIwahori k D := by
      intro γ a ha
      obtain ⟨γ', u, hconj, hord⟩ := weylSubgroup_conj_rootSubgroupPoints_order k D n γ
      rw [hconj, rootSubgroupPoints_mem_chevalleyIwahori_iff]
      rcases (rootSubgroupPoints_mem_chevalleyIwahori_iff k D γ a).mp ha with rfl | hpos
      · exact Or.inl (mul_zero _)
      · by_cases ha0 : a = 0
        · exact Or.inl (by simp [ha0])
        · right
          rw [isPosAffineRootVal_iff_root'_add_pos hfx₀,
            HahnSeries.order_mul (Units.ne_zero u) ha0, Int.cast_add, ← add_assoc, hord x₀]
          exact (isPosAffineRootVal_iff_root'_add_pos hx₀ γ a.order).mp hpos
    have ht₀' : (n : D.points (LaurentSeries k)) * t₀ *
        (n : D.points (LaurentSeries k))⁻¹ ∈ chevalleyIwahori k D := by
      have htW : t₀ ∈ D.weylSubgroup (LaurentSeries k) :=
        (chevalleyIwahori_inf_weylSubgroup k D ▸ ht₀).2
      have hker : ⟨t₀, htW⟩ ∈ (affineWeylProj k D).ker :=
        (mem_ker_affineWeylProj_iff k D ⟨t₀, htW⟩).mpr ht₀
      have hconj_ker : n * ⟨t₀, htW⟩ * n⁻¹ ∈ (affineWeylProj k D).ker :=
        (affineWeylProj k D).normal_ker.conj_mem _ hker n
      have hmem_int : (n : D.points (LaurentSeries k)) * t₀ *
          (n : D.points (LaurentSeries k))⁻¹ ∈ integralTorus k D :=
        (mem_ker_affineWeylProj_iff k D _).mp hconj_ker
      exact (chevalleyIwahori_inf_weylSubgroup k D ▸ hmem_int).1
    have huNeg' : (n : D.points (LaurentSeries k)) * uNeg *
        (n : D.points (LaurentSeries k))⁻¹ ∈ chevalleyIwahori k D := by
      clear hg
      rw [strictNegIwahori] at huNeg
      induction huNeg using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨γ, a, hγ, ha0, rfl⟩ := hx
        refine hconj_root γ _ ?_
        rw [rootSubgroupPoints_mem_chevalleyIwahori_iff]
        rcases (exists_ofPowerSeries_const_zero_iff k).mp ⟨a, ha0, rfl⟩ with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inr ⟨hγ, h1⟩)
      | one => simp
      | mul x y _ _ ihx ihy =>
        have : (n : D.points (LaurentSeries k)) * (x * y) * (n : D.points (LaurentSeries k))⁻¹ =
            ((n : D.points (LaurentSeries k)) * x * (n : D.points (LaurentSeries k))⁻¹) *
            ((n : D.points (LaurentSeries k)) * y * (n : D.points (LaurentSeries k))⁻¹) := by group
        rw [this]; exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx =>
        have : (n : D.points (LaurentSeries k)) * x⁻¹ * (n : D.points (LaurentSeries k))⁻¹ =
            ((n : D.points (LaurentSeries k)) * x * (n : D.points (LaurentSeries k))⁻¹)⁻¹ := by
          group
        rw [this]; exact Subgroup.inv_mem _ ihx
    have huPos' : (n : D.points (LaurentSeries k)) * uPos *
        (n : D.points (LaurentSeries k))⁻¹ ∈ chevalleyIwahori k D := by
      clear hg
      obtain ⟨u, hu, rfl⟩ := huPos
      rw [D.positivePoints_eq_closure] at hu
      induction hu using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨γ, hγ, a, rfl⟩ := hx
        rw [← ofAdd_toAdd a, powerSeriesPointsMap_rootSubgroupPoints]
        refine hconj_root γ _ ?_
        rw [rootSubgroupPoints_mem_chevalleyIwahori_iff]
        rcases (mem_ofPowerSeries_range_iff k).mp ⟨a.toAdd, rfl⟩ with h0 | h0
        · exact Or.inl h0
        · exact Or.inr (Or.inl ⟨hγ, h0⟩)
      | one => simp
      | mul x y _ _ ihx ihy =>
        rw [map_mul]
        have : (n : D.points (LaurentSeries k)) *
              (powerSeriesPointsMap k D x * powerSeriesPointsMap k D y) *
              (n : D.points (LaurentSeries k))⁻¹ =
            ((n : D.points (LaurentSeries k)) * powerSeriesPointsMap k D x *
              (n : D.points (LaurentSeries k))⁻¹) *
            ((n : D.points (LaurentSeries k)) * powerSeriesPointsMap k D y *
              (n : D.points (LaurentSeries k))⁻¹) := by group
        rw [this]; exact Subgroup.mul_mem _ ihx ihy
      | inv x _ ihx =>
        rw [map_inv]
        have : (n : D.points (LaurentSeries k)) * (powerSeriesPointsMap k D x)⁻¹ *
              (n : D.points (LaurentSeries k))⁻¹ =
            ((n : D.points (LaurentSeries k)) * powerSeriesPointsMap k D x *
              (n : D.points (LaurentSeries k))⁻¹)⁻¹ := by group
        rw [this]; exact Subgroup.inv_mem _ ihx
    have hrew : (n : D.points (LaurentSeries k)) * (uNeg * t₀ * uPos) *
          (n : D.points (LaurentSeries k))⁻¹ =
        ((n : D.points (LaurentSeries k)) * uNeg * (n : D.points (LaurentSeries k))⁻¹) *
        ((n : D.points (LaurentSeries k)) * t₀ * (n : D.points (LaurentSeries k))⁻¹) *
        ((n : D.points (LaurentSeries k)) * uPos * (n : D.points (LaurentSeries k))⁻¹) := by group
    rw [hrew]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ huNeg' ht₀') huPos'
  intro ω hω
  rw [Subgroup.mem_normalizer_iff]
  intro g
  refine ⟨hconj_mem ω hω g, fun hg => ?_⟩
  have hinv := hconj_mem ω⁻¹ (Subgroup.inv_mem _ hω) _ hg
  simpa [mul_assoc] using hinv

end AffineRootAction

/-! ### 3. Affine Simple Reflections, Generation of `W_aff`, and Infinitude -/

section AffineReflections

/-- Every root index is reached from a simple root by a `geckWeylWordProd` word. -/
theorem exists_weylWord_simple_eq (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    ∃ (l : List (Fin t.rank)) (i : Fin t.rank),
      (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l)
        (t.simpleIndex ht i) = γ := by
  induction γ using (t.rationalBase ht).induction_simple_reflect with
  | h₁ γ hγ =>
    obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hγ
    exact ⟨[], i, by simp⟩
  | h₂ γ α ih hα =>
    obtain ⟨l, i, hli⟩ := ih
    obtain ⟨j, rfl⟩ := exists_simpleIndex_eq_of_mem_support hα
    refine ⟨j :: l, i, ?_⟩
    rw [geckWeylWordProd_cons, map_mul, Equiv.Perm.mul_apply, hli]
    simp [DynkinType.reflectionPerm_rationalRootSystem]

private theorem weylToCorefl_coroot (t : DynkinType) (ht : t.Valid)
    (l : List (Fin t.rank)) (γ : Fin t.numRoots) :
    weylToCorefl t ht (t.geckWeylWordProd ht l) ((t.rationalRootSystem ht).coroot γ) =
      (t.rationalRootSystem ht).coroot
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ) := by
  induction l generalizing γ with
  | nil => simp
  | cons i tl ih =>
    rw [geckWeylWordProd_cons, map_mul, map_mul, Equiv.Perm.mul_apply, mul_apply_eq_comp,
      weylToCorefl_ofIdx, ih, RootPairing.weylGroupToPerm_ofIdx_apply,
      ← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.coroot_reflectionPerm]

private theorem weylToCorefl_conj_coreflection (t : DynkinType) (ht : t.Valid)
    (l : List (Fin t.rank)) (γ : Fin t.numRoots) :
    weylToCorefl t ht (t.geckWeylWordProd ht l) * (t.rationalRootSystem ht).coreflection γ *
        (weylToCorefl t ht (t.geckWeylWordProd ht l))⁻¹ =
      (t.rationalRootSystem ht).coreflection
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ) := by
  ext x j
  have h1 : ∀ y : Fin t.rank → ℚ,
      weylToCorefl t ht (t.geckWeylWordProd ht l)
        ((t.rationalRootSystem ht).coreflection γ
          ((weylToCorefl t ht (t.geckWeylWordProd ht l))⁻¹ y)) =
      (t.rationalRootSystem ht).coreflection
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht l) γ) y := by
    intro y
    rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, map_sub, map_smul,
      weylToCorefl_coroot]
    have hinv : weylToCorefl t ht (t.geckWeylWordProd ht l)
        ((weylToCorefl t ht (t.geckWeylWordProd ht l))⁻¹ y) = y :=
      LinearEquiv.apply_symm_apply _ y
    rw [hinv]
    congr 2
    rw [← map_inv, root'_weylToCorefl, inv_inv]
  exact congrFun (h1 x) j

/-- The affine wall reflections `b.affineWallReflection` generate the full affine Weyl group
`P.affineWeylGroup`. -/
theorem closure_range_affineWallReflection (t : DynkinType) (ht : t.Valid) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    Subgroup.closure (Set.range (t.rationalBase ht).affineWallReflection) =
      (t.rationalRootSystem ht).affineWeylGroup := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let P := t.rationalRootSystem ht
  let b := t.rationalBase ht
  let H := Subgroup.closure (Set.range b.affineWallReflection)
  apply le_antisymm
  · exact Subgroup.closure_le (K := P.affineWeylGroup) |>.mpr fun _ ⟨k, hk⟩ =>
      hk ▸ b.affineWallReflection_mem_affineWeylGroup k
  · have hlin_H : ∀ w ∈ Subgroup.closure (Set.range P.coreflection), w.toAffineEquiv ∈ H := by
      intro w hw
      rw [← range_weylToCorefl t ht] at hw
      obtain ⟨g, rfl⟩ := hw
      obtain ⟨l, rfl⟩ := t.geckWeylWordProd_surjective ht g
      induction l with
      | nil => rw [geckWeylWordProd_nil, map_one]; exact Subgroup.one_mem H
      | cons i tl ih =>
        rw [geckWeylWordProd_cons, map_mul, weylToCorefl_ofIdx]
        have hmul : (P.coreflection (t.simpleIndex ht i) *
            weylToCorefl t ht (t.geckWeylWordProd ht tl)).toAffineEquiv =
            (P.coreflection (t.simpleIndex ht i)).toAffineEquiv *
            (weylToCorefl t ht (t.geckWeylWordProd ht tl)).toAffineEquiv := by ext x; simp
        rw [hmul]
        refine Subgroup.mul_mem H ?_ ih
        exact Subgroup.subset_closure
          ⟨some ⟨t.simpleIndex ht i, DynkinType.simpleIndex_mem_support i⟩,
            b.affineWallReflection_some _⟩
    let M : Set (Fin t.rank → ℚ) :=
      {v | AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) v ∈ H}
    have hM_zero : (0 : Fin t.rank → ℚ) ∈ M := by
      change AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) 0 ∈ H
      rw [AffineEquiv.constVAdd_zero, ← AffineEquiv.one_def]; exact Subgroup.one_mem H
    have hM_add : ∀ {u v}, u ∈ M → v ∈ M → u + v ∈ M := fun {u v} hu hv => by
      change AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (u + v) ∈ H
      rw [AffineEquiv.constVAdd_add]; exact Subgroup.mul_mem H hu hv
    have hM_neg : ∀ {u}, u ∈ M → -u ∈ M := fun {u} hu => by
      change AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (-u) ∈ H
      have hinv : AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (-u) =
          (AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) u)⁻¹ := by ext x; simp [AffineEquiv.inv_def]
      rw [hinv]; exact Subgroup.inv_mem H hu
    have hM_sub : ∀ {u v}, u ∈ M → v ∈ M → u - v ∈ M := fun hu hv => by
      rw [sub_eq_add_neg]; exact hM_add hu (hM_neg hv)
    have hM_corefl : ∀ (γ : Fin t.numRoots) {v}, v ∈ M → P.coreflection γ v ∈ M := by
      intro γ v hv
      change AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (P.coreflection γ v) ∈ H
      have hconj : (P.coreflection γ).toAffineEquiv *
            AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) v *
            ((P.coreflection γ).toAffineEquiv)⁻¹ =
          AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (P.coreflection γ v) := by
        ext x i
        simp only [AffineEquiv.coe_mul, Function.comp_apply, LinearEquiv.coe_toAffineEquiv,
          AffineEquiv.constVAdd_apply, vadd_eq_add, AffineEquiv.inv_def, map_add, Pi.add_apply]
        have hsymm : (P.coreflection γ) ((P.coreflection γ).toAffineEquiv.symm x) = x :=
          LinearEquiv.apply_symm_apply (P.coreflection γ) x
        rw [hsymm]
      rw [← hconj]
      have hγ : (P.coreflection γ).toAffineEquiv ∈ H :=
        hlin_H _ (Subgroup.subset_closure ⟨γ, rfl⟩)
      exact Subgroup.mul_mem H (Subgroup.mul_mem H hγ hv) (Subgroup.inv_mem H hγ)
    have hθ_M : P.coroot b.highestRoot ∈ M := by
      change AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (P.coroot b.highestRoot) ∈ H
      have hmul : AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (P.coroot b.highestRoot) =
          P.affineCoreflection b.highestRoot 1 * P.affineCoreflection b.highestRoot 0 := by
        rw [P.affineCoreflection_mul_affineCoreflection, sub_zero, one_smul]
      rw [hmul, P.affineCoreflection_zero]
      exact Subgroup.mul_mem H (Subgroup.subset_closure ⟨none, b.affineWallReflection_none⟩)
        (hlin_H _ (Subgroup.subset_closure ⟨b.highestRoot, rfl⟩))
    have horb_M : ∀ w : P.weylGroup, P.coroot (P.weylGroupToPerm w b.highestRoot) ∈ M := by
      intro w
      have hrange :
          P.weylGroupToPerm w ∈ (t.simplyConnectedRootDatum ht).weylGroupToPerm.range := by
        rw [RootPairing.range_weylGroupToPerm]
        have hmem : P.weylGroupToPerm w ∈ Subgroup.closure (Set.range P.reflectionPerm) := by
          rw [← P.range_weylGroupToPerm]; exact ⟨w, rfl⟩
        have hEq : P.reflectionPerm = (t.simplyConnectedRootDatum ht).reflectionPerm :=
          DynkinType.reflectionPerm_rationalRootSystem t ht
        rwa [← hEq]
      obtain ⟨w', hw'⟩ := hrange
      obtain ⟨l, rfl⟩ := t.geckWeylWordProd_surjective ht w'
      rw [← hw']
      clear hw'
      induction l with
      | nil => simpa using hθ_M
      | cons i tl ih =>
        rw [geckWeylWordProd_cons, map_mul, Equiv.Perm.mul_apply,
          RootPairing.weylGroupToPerm_ofIdx_apply]
        have hEq : P.coroot ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i)
            ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.geckWeylWordProd ht tl)
              b.highestRoot)) =
            P.coreflection (t.simpleIndex ht i)
              (P.coroot ((t.simplyConnectedRootDatum ht).weylGroupToPerm
                (t.geckWeylWordProd ht tl) b.highestRoot)) := by
          rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.coroot_reflectionPerm]
        rw [hEq]
        exact hM_corefl (t.simpleIndex ht i) ih
    have hex_pair : ∀ k : b.support,
        ∃ w : P.weylGroup, P.pairingIn ℤ k.1 (P.weylGroupToPerm w b.highestRoot) ≠ 0 := by
      obtain ⟨k₀, hk₀, hpos₀⟩ := b.isPos_highestRoot.exists_mem_support_pos_pairingIn
      intro k
      refine b.induction_on_cartanMatrix
        (fun x : b.support => ∃ w : P.weylGroup,
          P.pairingIn ℤ x.1 (P.weylGroupToPerm w b.highestRoot) ≠ 0)
        (i := ⟨k₀, hk₀⟩) (j := k) ⟨1, by rw [map_one, Equiv.Perm.one_apply]; exact hpos₀.ne'⟩ ?_
      rintro ⟨l, hl⟩ ⟨m, hm⟩ ⟨w, hw⟩ hml
      by_cases hmw : P.pairingIn ℤ m (P.weylGroupToPerm w b.highestRoot) ≠ 0
      · exact ⟨w, hmw⟩
      · push Not at hmw
        refine ⟨RootPairing.weylGroup.ofIdx P l * w, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, RootPairing.weylGroupToPerm_ofIdx_apply]
        have hrefl : P.pairingIn ℤ m (P.reflectionPerm l (P.weylGroupToPerm w b.highestRoot)) =
            P.pairingIn ℤ (P.reflectionPerm l m) (P.weylGroupToPerm w b.highestRoot) :=
          P.pairingIn_reflectionPerm ℤ l m (P.weylGroupToPerm w b.highestRoot)
        have hlin_p : P.pairingIn ℤ (P.reflectionPerm l m) (P.weylGroupToPerm w b.highestRoot) =
            P.pairingIn ℤ m (P.weylGroupToPerm w b.highestRoot) -
              P.pairingIn ℤ m l * P.pairingIn ℤ l (P.weylGroupToPerm w b.highestRoot) := by
          apply FaithfulSMul.algebraMap_injective ℤ ℚ
          simp only [map_sub, map_mul, RootPairing.algebraMap_pairingIn,
            ← RootPairing.root_coroot'_eq_pairing, RootPairing.root_reflectionPerm,
            RootPairing.reflection_apply, map_sub, map_smul, smul_eq_mul]
        rw [hrefl, hlin_p, hmw, zero_sub, neg_ne_zero]
        have hml' : P.pairingIn ℤ m l ≠ 0 := by
          rw [RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def] at hml
          exact hml
        exact mul_ne_zero hml' hw
    have hsimple_M : ∀ i : Fin t.rank, P.coroot (t.simpleIndex ht i) ∈ M := by
      intro i
      obtain ⟨w, hw⟩ := hex_pair ⟨t.simpleIndex ht i, DynkinType.simpleIndex_mem_support i⟩
      let β := P.weylGroupToPerm w b.highestRoot
      have hβM : P.coroot β ∈ M := horb_M w
      let k := t.simpleIndex ht i
      have hpair_inv :
          P.pairingIn ℤ k β = P.pairingIn ℤ (P.weylGroupToPerm w⁻¹ k) b.highestRoot := by
        have h := w⁻¹.val.toHom.pairingIn_indexEquiv ℤ k β
        have hk' : w⁻¹.val.indexEquiv k = P.weylGroupToPerm w⁻¹ k :=
          (RootPairing.weylGroupToPerm_apply P w⁻¹ k).symm
        have hβ' : w⁻¹.val.indexEquiv β = b.highestRoot := by
          rw [← RootPairing.weylGroupToPerm_apply]
          dsimp only [β]
          rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
        rw [hk', hβ'] at h
        exact h.symm
      by_cases h1 : P.root (P.weylGroupToPerm w⁻¹ k) = P.root b.highestRoot
      · have hEq : k = β := by
          have hk' : P.weylGroupToPerm w⁻¹ k = b.highestRoot := P.root.injective h1
          calc k = P.weylGroupToPerm w (P.weylGroupToPerm w⁻¹ k) := by
                rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
                  Equiv.Perm.one_apply]
            _ = β := by rw [hk']
        change P.coroot k ∈ M
        rwa [hEq]
      · by_cases h2 : P.root (P.weylGroupToPerm w⁻¹ k) = -P.root b.highestRoot
        · have hEq : P.coroot k = -P.coroot β := by
            have hk_eq : k = P.reflectionPerm β β := by
              apply P.root.injective
              have hact : P.root k = w • P.root (P.weylGroupToPerm w⁻¹ k) := by
                rw [RootPairing.weylGroup_apply_root, ← Equiv.Perm.mul_apply, ← map_mul,
                  mul_inv_cancel, map_one, Equiv.Perm.one_apply]
              rw [hact, h2, smul_neg, RootPairing.weylGroup_apply_root,
                RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
            rw [hk_eq, RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self]
          change P.coroot k ∈ M
          rw [hEq]
          exact hM_neg hβM
        · have hmem := b.pairingIn_highestRoot_right_mem h1 h2
          rw [← hpair_inv] at hmem
          have hdiff : P.coroot β - P.coreflection k (P.coroot β) =
              ((P.pairingIn ℤ k β : ℤ) : ℚ) • P.coroot k := by
            rw [RootPairing.coreflection_apply, sub_sub_cancel, RootPairing.root'_coroot_eq_pairing,
              ← P.algebraMap_pairingIn ℤ, algebraMap_int_eq, eq_intCast]
          have hdiffM : ((P.pairingIn ℤ k β : ℤ) : ℚ) • P.coroot k ∈ M := by
            rw [← hdiff]; exact hM_sub hβM (hM_corefl k hβM)
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          rcases hmem with hneg1 | hzero | hpos1
          · rw [hneg1] at hdiffM
            have : P.coroot k = -(((-1 : ℤ) : ℚ) • P.coroot k) := by simp
            change P.coroot k ∈ M
            rw [this]; exact hM_neg hdiffM
          · exact absurd hzero hw
          · rw [hpos1] at hdiffM
            simpa using hdiffM
    have hcorootSpan_M : ∀ v ∈ P.corootSpan ℤ, v ∈ M := by
      intro v hv
      obtain ⟨c, rfl⟩ := (mem_corootSpan_rationalRootSystem_iff v).mp hv
      have hsum : (fun j => (c j : ℚ)) =
          ∑ i : Fin t.rank, c i • P.coroot (t.simpleIndex ht i) := by
        ext j
        dsimp only [P]
        simp [Pi.single_apply]
      rw [hsum]
      have hM_zsmul : ∀ (z : ℤ) {u}, u ∈ M → z • u ∈ M := fun z {u} hu => by
        change AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (z • u) ∈ H
        rw [AffineEquiv.constVAdd_zsmul]
        exact Subgroup.zpow_mem H hu z
      have hprod : ∀ S : Finset (Fin t.rank),
          (∑ i ∈ S, c i • P.coroot (t.simpleIndex ht i)) ∈ M := fun S => by
        classical
        induction S using Finset.induction_on with
        | empty => simpa using hM_zero
        | insert a S ha ih =>
          rw [Finset.sum_insert ha]
          exact hM_add (hM_zsmul (c a) (hsimple_M a)) ih
      exact hprod Finset.univ
    intro f hf
    obtain ⟨hlin, h0⟩ := (RootPairing.mem_affineWeylGroup_iff P).mp hf
    have hdecomp : f = AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (f 0) * f.linear.toAffineEquiv := by
      ext x i
      simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.constVAdd_apply,
        LinearEquiv.coe_toAffineEquiv, vadd_eq_add, Pi.add_apply]
      have h := congrFun (f.map_vadd (0 : Fin t.rank → ℚ) x) i
      simp only [vadd_eq_add, add_zero, Pi.add_apply] at h
      linarith
    rw [hdecomp]
    exact Subgroup.mul_mem H (hcorootSpan_M (f 0) h0) (hlin_H f.linear hlin)

/-- The affine Weyl group of any valid Dynkin type is infinite. -/
theorem infinite_affineWeylGroup (t : DynkinType) (ht : t.Valid) :
    Infinite (t.rationalRootSystem ht).affineWeylGroup := by
  let i₀ : Fin t.rank := ⟨0, t.rank_pos ht⟩
  let φ : ℤ → (t.rationalRootSystem ht).affineWeylGroup := fun m =>
    ⟨AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ)
      (m • (t.rationalRootSystem ht).coroot (t.simpleIndex ht i₀)),
      (t.rationalRootSystem ht).constVAdd_mem_affineWeylGroup
        (Submodule.smul_mem _ m (Submodule.subset_span ⟨t.simpleIndex ht i₀, rfl⟩))⟩
  refine Infinite.of_injective φ fun m₁ m₂ h => ?_
  have h0 := congrArg (fun f : (t.rationalRootSystem ht).affineWeylGroup => (f.1 0) i₀) h
  dsimp only [φ] at h0
  rw [AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero, Pi.smul_apply, zsmul_eq_mul,
    AffineEquiv.constVAdd_apply, vadd_eq_add, add_zero, Pi.smul_apply, zsmul_eq_mul,
    coroot_rationalRootSystem, t.coroot_simpleIndex ht, Pi.single_eq_same, Int.cast_one,
    mul_one, mul_one] at h0
  exact Int.cast_injective h0

/-- Chosen Weyl word `l₀` and simple index `i₀` conjugating `α_{i₀}` to the highest root `θ`. -/
noncomputable def highestRootWeylWord (t : DynkinType) (ht : t.Valid) : List (Fin t.rank) :=
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  (exists_weylWord_simple_eq t ht (t.rationalBase ht).highestRoot).choose

/-- Chosen simple index `i₀` conjugated to `θ` by `highestRootWeylWord t ht`. -/
noncomputable def highestRootSimpleIndex (t : DynkinType) (ht : t.Valid) : Fin t.rank :=
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  (exists_weylWord_simple_eq t ht (t.rationalBase ht).highestRoot).choose_spec.choose

/-- `highestRootWeylWord t ht` sends `highestRootSimpleIndex t ht` to the highest root `θ`. -/
theorem highestRootWeylWord_spec (t : DynkinType) (ht : t.Valid) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    (t.simplyConnectedRootDatum ht).weylGroupToPerm
        (t.geckWeylWordProd ht (highestRootWeylWord t ht))
        (t.simpleIndex ht (highestRootSimpleIndex t ht)) =
      (t.rationalBase ht).highestRoot := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  exact (exists_weylWord_simple_eq t ht (t.rationalBase ht).highestRoot).choose_spec.choose_spec

private theorem simpleIndex_inj {i j : Fin t.rank} (h : t.simpleIndex ht i = t.simpleIndex ht j) :
    i = j := by
  have hcor := congrArg (fun γ => (t.simplyConnectedRootDatum ht).coroot γ j) h
  rw [t.coroot_simpleIndex ht, t.coroot_simpleIndex ht, Pi.single_eq_same] at hcor
  by_contra hij
  rw [Pi.single_eq_of_ne (Ne.symm hij)] at hcor
  omega

/-- Canonical bijection between `Option (Fin t.rank)` and `Option (t.rationalBase ht).support`. -/
noncomputable def affineNodeEquiv (t : DynkinType) (ht : t.Valid) :
    Option (Fin t.rank) ≃ Option (t.rationalBase ht).support :=
  Equiv.optionCongr
    { toFun := fun i => ⟨t.simpleIndex ht i, DynkinType.simpleIndex_mem_support i⟩
      invFun := fun s => (exists_simpleIndex_eq_of_mem_support s.2).choose
      left_inv := fun i =>
        simpleIndex_inj (exists_simpleIndex_eq_of_mem_support
          (DynkinType.simpleIndex_mem_support (t := t) (ht := ht) i)).choose_spec
      right_inv := fun s => Subtype.ext (exists_simpleIndex_eq_of_mem_support s.2).choose_spec }

/-- `affineNodeEquiv t ht` sends the affine node `none` to `none`. -/
@[simp] theorem affineNodeEquiv_none (t : DynkinType) (ht : t.Valid) :
    affineNodeEquiv t ht none = none := by rfl

/-- `affineNodeEquiv t ht` sends `some i` to the simple-root support element `some α_i`. -/
@[simp] theorem affineNodeEquiv_some (t : DynkinType) (ht : t.Valid) (i : Fin t.rank) :
    affineNodeEquiv t ht (some i) =
      some ⟨t.simpleIndex ht i, DynkinType.simpleIndex_mem_support i⟩ := by rfl

/-- Explicit lift of each affine simple reflection `a : Option (Fin t.rank)` into
`D.weylSubgroup (LaurentSeries k)`. -/
noncomputable def affineSimpleRep (k : Type u) [Field k] (D : t.ChevalleyDatum ht) :
    Option (Fin t.rank) → D.weylSubgroup (LaurentSeries k)
  | some i =>
      ⟨D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1,
        D.weylElement_mem_weylSubgroup (LaurentSeries k) i⟩
  | none =>
      let l₀ := highestRootWeylWord t ht
      let i₀ := highestRootSimpleIndex t ht
      let m₀ : D.weylSubgroup (LaurentSeries k) :=
        ⟨weylWordElem D (LaurentSeries k) l₀, weylWordElem_mem_weylSubgroup D _ l₀⟩
      let n₀ : D.weylSubgroup (LaurentSeries k) :=
        ⟨D.weylElement (t.simpleIndex ht i₀) (LaurentSeries k) 1,
          D.weylElement_mem_weylSubgroup _ i₀⟩ *
        ⟨D.simpleCorootPoints i₀ (LaurentSeries k) (laurentUniformizer k), by
          rw [D.simpleCorootPoints_eq_torusPoints]
          exact D.torusPoints_mem_weylSubgroup _ _⟩
      m₀ * n₀ * m₀⁻¹

/-- On a finite simple index `some i`, `affineSimpleRep k D` is `D.weylElement α_i K 1`. -/
theorem affineSimpleRep_some (k : Type u) [Field k] (D : t.ChevalleyDatum ht) (i : Fin t.rank) :
    (affineSimpleRep k D (some i) : D.points (LaurentSeries k)) =
      D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 := by rfl

/-- Formula for the affine simple reflection lift `affineSimpleRep k D none`. -/
theorem affineSimpleRep_none (k : Type u) [Field k] (D : t.ChevalleyDatum ht) :
    (affineSimpleRep k D none : D.points (LaurentSeries k)) =
      weylWordElem D (LaurentSeries k) (highestRootWeylWord t ht) *
        (D.weylElement (t.simpleIndex ht (highestRootSimpleIndex t ht)) (LaurentSeries k) 1 *
          D.simpleCorootPoints (highestRootSimpleIndex t ht) (LaurentSeries k)
            (laurentUniformizer k)) *
        (weylWordElem D (LaurentSeries k) (highestRootWeylWord t ht))⁻¹ := by rfl

/-- `affineWeylProj k D` carries `affineSimpleRep k D a` to the affine wall reflection
`b.affineWallReflection (affineNodeEquiv t ht a)`. -/
theorem affineWeylProj_affineSimpleRep (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (a : Option (Fin t.rank)) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    affineWeylProj k D (affineSimpleRep k D a) =
      (t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht a) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  cases a with
  | some i => simp [affineSimpleRep, affineNodeEquiv]
  | none =>
    dsimp only [affineSimpleRep]
    set l₀ := highestRootWeylWord t ht
    set i₀ := highestRootSimpleIndex t ht
    have hθ := highestRootWeylWord_spec t ht
    have hcor : affineWeylProj k D
        ⟨D.simpleCorootPoints i₀ (LaurentSeries k) (laurentUniformizer k), by
          rw [D.simpleCorootPoints_eq_torusPoints]; exact D.torusPoints_mem_weylSubgroup _ _⟩ =
        AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ)
          (-((t.rationalRootSystem ht).coroot (t.simpleIndex ht i₀))) := by
      have hEq : (⟨D.simpleCorootPoints i₀ (LaurentSeries k) (laurentUniformizer k), by
            rw [D.simpleCorootPoints_eq_torusPoints]; exact D.torusPoints_mem_weylSubgroup _ _⟩ :
            D.weylSubgroup (LaurentSeries k)) =
          ⟨D.torusPoints (LaurentSeries k)
              (D.simpleCorootParameter i₀ (LaurentSeries k) (laurentUniformizer k)),
            D.torusPoints_mem_weylSubgroup _ _⟩ :=
        Subtype.ext (D.simpleCorootPoints_eq_torusPoints i₀ _ _)
      rw [hEq, affineWeylProj_torusPoints]
      congr 2
      have hvec : Multiplicative.toAdd (torusValVec k
          (D.simpleCorootParameter i₀ (LaurentSeries k) (laurentUniformizer k))) =
          (weightBasisMatrix D) *ᵥ Pi.single i₀ (1 : ℤ) := by
        ext r
        rw [torusValVec_apply, D.simpleCorootParameter_apply, Units.val_zpow_eq_zpow_val,
          ← Units.val_zpow_eq_zpow_val, order_laurentUniformizer_zpow]
        simp [weightBasisMatrix_apply, Matrix.mulVec, dotProduct_single]
      rw [hvec, cocharRat_mulVec_eq]
      ext j; simp [coroot_rationalRootSystem, t.coroot_simpleIndex ht, Pi.single_apply]
    rw [map_mul, map_mul, map_mul, map_inv, affineWeylProj_weylWordElem,
      affineWeylProj_weylElement_simple, hcor, affineNodeEquiv_none,
      RootPairing.Base.affineWallReflection_none]
    ext x j
    have hinner : ∀ y : Fin t.rank → ℚ,
        ((t.rationalRootSystem ht).coreflection (t.simpleIndex ht i₀)).toAffineEquiv
          (AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ)
            (-((t.rationalRootSystem ht).coroot (t.simpleIndex ht i₀))) y) =
        (t.rationalRootSystem ht).coreflection (t.simpleIndex ht i₀) y +
          (t.rationalRootSystem ht).coroot (t.simpleIndex ht i₀) := fun y => by
      simp only [LinearEquiv.coe_toAffineEquiv, AffineEquiv.constVAdd_apply, vadd_eq_add,
        map_add, map_neg, RootPairing.coreflection_apply_self, neg_neg, add_comm]
    simp only [AffineEquiv.coe_mul, Function.comp_apply, LinearEquiv.coe_toAffineEquiv,
      AffineEquiv.inv_def, RootPairing.affineCoreflection_apply, one_smul]
    rw [show ((weylToCorefl t ht (t.geckWeylWordProd ht l₀)).toAffineEquiv).symm x =
        (weylToCorefl t ht (t.geckWeylWordProd ht l₀))⁻¹ x by rfl]
    have hstep := hinner ((weylToCorefl t ht (t.geckWeylWordProd ht l₀))⁻¹ x)
    simp only [LinearEquiv.coe_toAffineEquiv] at hstep
    rw [hstep, map_add, weylToCorefl_coroot, hθ]
    have hconj := congrFun (DFunLike.congr_fun
      (weylToCorefl_conj_coreflection t ht l₀ (t.simpleIndex ht i₀)) x) j
    rw [hθ] at hconj
    simpa only [Pi.add_apply, mul_apply_eq_comp] using congrArg (· +
      ((t.rationalRootSystem ht).coroot (t.rationalBase ht).highestRoot j)) hconj

/-- Every affine simple reflection representative lies in `chevalleyAffineWeylSubgroup k D`. -/
theorem affineSimpleRep_mem_affineWeylSubgroup (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (a : Option (Fin t.rank)) :
    (affineSimpleRep k D a : D.points (LaurentSeries k)) ∈ chevalleyAffineWeylSubgroup k D := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rw [mem_chevalleyAffineWeylSubgroup_iff]
  refine ⟨affineSimpleRep k D a, ?_, rfl⟩
  rw [affineWeylProj_affineSimpleRep]
  exact (t.rationalBase ht).affineWallReflection_mem_affineWeylGroup _

/-- The square of every affine simple reflection representative lies in `integralTorus k D`. -/
theorem affineSimpleRep_mul_self_mem_integralTorus (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (a : Option (Fin t.rank)) :
    ((affineSimpleRep k D a * affineSimpleRep k D a : D.weylSubgroup (LaurentSeries k)) :
      D.points (LaurentSeries k)) ∈ integralTorus k D := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rw [← mem_ker_affineWeylProj_iff, MonoidHom.mem_ker, map_mul, affineWeylProj_affineSimpleRep]
  exact (t.rationalBase ht).affineWallReflection_mul_self _

/-- Distinct affine Dynkin nodes induce distinct affine wall reflections. -/
theorem affineWallReflection_injective (t : DynkinType) (ht : t.Valid) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    Function.Injective (fun a : Option (Fin t.rank) =>
      (t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht a)) := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  have hne_none : ∀ j : Fin t.rank,
      (t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht none) ≠
        (t.rationalBase ht).affineWallReflection (affineNodeEquiv t ht (some j)) := by
    intro j hab
    have h0 := congrArg (fun f : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) => f 0) hab
    simp only [affineNodeEquiv_none, affineNodeEquiv_some,
      RootPairing.Base.affineWallReflection_none, RootPairing.Base.affineWallReflection_some,
      RootPairing.affineCoreflection_apply, map_zero, zero_add, one_smul,
      LinearEquiv.coe_toAffineEquiv] at h0
    have h2 := (t.rationalRootSystem ht).pairing_same (t.rationalBase ht).highestRoot
    rw [← RootPairing.root'_coroot_eq_pairing, h0, map_zero] at h2
    norm_num at h2
  dsimp only
  intro a b hab
  cases a with
  | none => cases b with | none => rfl | some j => exact absurd hab (hne_none j)
  | some i =>
    cases b with
    | none => exact absurd hab.symm (hne_none i)
    | some j =>
      congr 1; by_contra hij
      have h0 := congrArg (fun f : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) =>
        f ((t.rationalRootSystem ht).coroot (t.simpleIndex ht i)) i) hab
      simp only [affineNodeEquiv_some, RootPairing.Base.affineWallReflection_some,
        LinearEquiv.coe_toAffineEquiv, RootPairing.coreflection_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same,
        coroot_rationalRootSystem, t.coroot_simpleIndex ht, Pi.single_eq_same, Int.cast_one] at h0
      rw [Pi.single_eq_of_ne hij] at h0
      norm_num at h0

/-- No affine simple reflection normalizes the Iwahori subgroup `chevalleyIwahori k D`. -/
theorem exists_conj_not_mem_chevalleyIwahori (k : Type u) [Field k] (D : t.ChevalleyDatum ht)
    (a : Option (Fin t.rank)) :
    ∃ b ∈ chevalleyIwahori k D,
      (affineSimpleRep k D a : D.points (LaurentSeries k)) * b *
        (affineSimpleRep k D a : D.points (LaurentSeries k))⁻¹ ∉ chevalleyIwahori k D := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  let K := LaurentSeries k
  obtain ⟨x₀, hx₀⟩ := RootPairing.fundamentalAlcove_nonempty (t.rationalBase ht)
  cases a with
  | some i =>
    let α := t.simpleIndex ht i
    have hαpos : α ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
      (mem_posRoots _ _ _).mpr (RootPairing.Base.isPos_of_mem_support
        (DynkinType.simpleIndex_mem_support i))
    refine ⟨D.rootSubgroupPoints α K (ofAdd (1 : K)), ?_, ?_⟩
    · rw [rootSubgroupPoints_mem_chevalleyIwahori_iff]
      exact Or.inr (Or.inl ⟨hαpos, by simp [HahnSeries.order_one]⟩)
    · dsimp only [affineSimpleRep]
      rw [D.weylElement_conj_rootSubgroupPoints, mul_one,
        rootSubgroupPoints_mem_chevalleyIwahori_iff]
      have hne0 : ((t.chevalleyWeylSign ht α α : ℤ) : K) ≠ 0 := by
        rcases Int.units_eq_one_or (t.chevalleyWeylSign ht α α) with h | h <;> simp [h]
      have hmαneg : (t.simplyConnectedRootDatum ht).reflectionPerm α α ∈
          negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
        rw [← DynkinType.reflectionPerm_rationalRootSystem]
        exact (mem_negRoots _ _ _).mpr
          ((TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots _ _ _).not.mpr
            (by rw [mem_negRoots]; exact not_not.mpr ((mem_posRoots _ _ _).mp hαpos)))
      have hmαnotpos : (t.simplyConnectedRootDatum ht).reflectionPerm α α ∉
          posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
        rw [mem_posRoots]
        exact (mem_negRoots _ _ _).mp hmαneg
      rw [laurent_order_intCast_unit k]
      rintro (h0 | (⟨hp, _⟩ | ⟨_, h1⟩))
      · exact hne0 h0
      · exact hmαnotpos hp
      · omega
  | none =>
    let θ := (t.rationalBase ht).highestRoot
    let mθ := (t.simplyConnectedRootDatum ht).reflectionPerm θ θ
    have hmθ_neg : mθ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
      dsimp only [mθ]
      rw [← DynkinType.reflectionPerm_rationalRootSystem]
      exact (mem_negRoots _ _ _).mpr
        ((TauCeti.isPos_reflectionPerm_self_iff_mem_negRoots _ _ _).not.mpr
          (by rw [mem_negRoots]; exact not_not.mpr (t.rationalBase ht).isPos_highestRoot))
    refine ⟨D.rootSubgroupPoints mθ K (ofAdd (laurentUniformizer k : K)), ?_, ?_⟩
    · rw [rootSubgroupPoints_mem_chevalleyIwahori_iff]
      exact Or.inr (Or.inr ⟨hmθ_neg, by
        simpa [zpow_one] using (order_laurentUniformizer_zpow k 1).ge⟩)
    · obtain ⟨γ', u, hconj, hord⟩ :=
        weylSubgroup_conj_rootSubgroupPoints_order k D (affineSimpleRep k D none) mθ
      rw [hconj, rootSubgroupPoints_mem_chevalleyIwahori_iff]
      have hne0 : (u : K) * (laurentUniformizer k : K) ≠ 0 :=
        mul_ne_zero (Units.ne_zero u) (Units.ne_zero (laurentUniformizer k))
      rintro (h0 | hpos)
      · exact hne0 h0
      · have hpos' := (isPosAffineRootVal_iff_root'_add_pos hx₀ γ' _).mp hpos
        rw [HahnSeries.order_mul (Units.ne_zero u) (Units.ne_zero _),
          show ((laurentUniformizer k : K)).order = 1 by
            simpa [zpow_one] using order_laurentUniformizer_zpow k 1,
          Int.cast_add, Int.cast_one] at hpos'
        have hstep := hord ((t.rationalRootSystem ht).affineCoreflection θ 1 x₀)
        rw [affineWeylProj_affineSimpleRep,
          show affineNodeEquiv t ht none = none from rfl,
          RootPairing.Base.affineWallReflection_none,
          RootPairing.affineCoreflection_affineCoreflection] at hstep
        have hmθ_val : (t.rationalRootSystem ht).root' mθ
            ((t.rationalRootSystem ht).affineCoreflection θ 1 x₀) =
            (t.rationalRootSystem ht).root' θ x₀ - 2 := by
          dsimp only [mθ]
          rw [← DynkinType.reflectionPerm_rationalRootSystem, RootPairing.root'_reflectionPerm_self,
            LinearMap.neg_apply, RootPairing.root'_affineCoreflection_self]
          ring
        have hlt1 := RootPairing.root'_lt_one_of_mem_fundamentalAlcove hx₀ θ
        linarith

end AffineReflections

end AlgebraicGeometry.Parahoric
