/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyWeyl
public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyCoweight
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Alcove
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl

/-!
# Affine Weyl Projection, Connected Loop Subgroup `G₀`, and Kottwitz Quotient

For a valid Dynkin type `t`, Chevalley datum `D : t.ChevalleyDatum ht`, and field `k`, this
module constructs the loop-group decomposition inside `D.points (LaurentSeries k)`:
the integral torus `T_D(k[[t]])`, the affine Weyl projection on `D.weylSubgroup (LaurentSeries k)`
with kernel `T_D(k[[t]])` and image between `W_aff` and `W_ext`, the normal connected loop
subgroup `G₀ = G_elem(k((t))) ⊔ T_D(k[[t]])`, the Kottwitz complement `Ω`, and the Kottwitz
quotient isomorphism `G_D(k((t))) ⧸ G₀ ≃* Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)`.

## Main declarations

* `powerSeriesPointsMap`, `integralTorus`, `torusValVec`, `laurentUniformizer`:
  power-series inclusion into loop points, integral torus `T_D(k[[t]])`, and torus valuation map.
* `weylToCorefl`, `affineWeylProj`, `mem_ker_affineWeylProj_iff`,
  `range_affineWeylProj_le_extendedAffineWeylGroup`, `affineWeylGroup_le_range_affineWeylProj`:
  affine Weyl projection on `D.weylSubgroup (LaurentSeries k)` with kernel `integralTorus k D`.
* `chevalleyAffineConnected`, `chevalleyAffineConnected_normal`, `chevalleyAffineWeylSubgroup`,
  `chevalleyKottwitzComplement`, `chevalleyAffineConnected_sup_kottwitzComplement`,
  `torusPoints_mem_chevalleyAffineConnected_iff`, `kottwitzQuotientEquiv`:
  connected loop subgroup `G₀`, Kottwitz complement `Ω`, and Kottwitz component isomorphism.
-/

public section

open Multiplicative TauCeti TauCeti.DynkinType
open scoped Matrix

namespace AlgebraicGeometry.Parahoric

universe u v

variable {t : DynkinType} {ht : t.Valid}

/-! ### Affine Weyl Projection, `G₀`, `Ω`, and Kottwitz Isomorphism -/

section AffineWeylAndKottwitz

variable (k : Type u) [Field k]

/-- Canonical injective homomorphism `D.points (PowerSeries k) →* D.points (LaurentSeries k)`
induced by `HahnSeries.ofPowerSeries ℤ k`. -/
noncomputable def powerSeriesPointsMap (D : t.ChevalleyDatum ht) :
    D.points (PowerSeries k) →* D.points (LaurentSeries k) :=
  (D.pointsPresentation (PowerSeries k)).map
    (D.pointsPresentation (LaurentSeries k))
    (HahnSeries.ofPowerSeries ℤ k)

/-- Definitional unfolding of `powerSeriesPointsMap`. -/
theorem powerSeriesPointsMap_def (D : t.ChevalleyDatum ht) :
    powerSeriesPointsMap k D =
      (D.pointsPresentation (PowerSeries k)).map
        (D.pointsPresentation (LaurentSeries k))
        (HahnSeries.ofPowerSeries ℤ k) := by
  rfl

/-- Matrix coercion of `powerSeriesPointsMap k D g` is `GeneralLinearGroup.map` on `g`. -/
theorem coe_powerSeriesPointsMap (D : t.ChevalleyDatum ht) (g : D.points (PowerSeries k)) :
    (powerSeriesPointsMap k D g : Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) =
      Matrix.GeneralLinearGroup.map (HahnSeries.ofPowerSeries ℤ k)
        (g : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) := by
  rw [powerSeriesPointsMap]
  exact GeneralLinear.IntegralPointsPresentation.coe_map
    (D.pointsPresentation (PowerSeries k)) (D.pointsPresentation (LaurentSeries k))
    (HahnSeries.ofPowerSeries ℤ k) g

/-- The inclusion `powerSeriesPointsMap k D` is injective. -/
theorem powerSeriesPointsMap_injective (D : t.ChevalleyDatum ht) :
    Function.Injective (powerSeriesPointsMap k D) := by
  intro g₁ g₂ h
  apply Subtype.ext
  apply Matrix.GeneralLinearGroup.map_injective (f := HahnSeries.ofPowerSeries ℤ k)
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k))
  rw [← coe_powerSeriesPointsMap, ← coe_powerSeriesPointsMap, h]

/-- Mapping `D.torusPoints A s` along a ring hom `φ` applies `Units.map φ` to `s`. -/
theorem map_torusPoints_eq (D : t.ChevalleyDatum ht) {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (φ : A →+* B) (s : Fin t.rank → Aˣ) :
    Matrix.GeneralLinearGroup.map φ
        (D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) =
      (D.torusPoints B (fun r => Units.map φ.toMonoidHom (s r)) :
        Matrix.GeneralLinearGroup (Fin D.dim) B) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.GeneralLinearGroup.map_apply, D.coe_torusPoints,
    UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe,
    Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    exact congrArg Units.val (map_torusCharacter φ s (D.coordinateWeight i))
  · exact map_zero _

/-- `powerSeriesPointsMap k D` maps power-series torus points to Laurent-series torus points. -/
theorem powerSeriesPointsMap_torusPoints (D : t.ChevalleyDatum ht)
    (s : Fin t.rank → (PowerSeries k)ˣ) :
    powerSeriesPointsMap k D (D.torusPoints (PowerSeries k) s) =
      D.torusPoints (LaurentSeries k)
        (fun r => Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k)
          (s r)) := by
  apply Subtype.ext
  rw [coe_powerSeriesPointsMap]
  exact map_torusPoints_eq D (HahnSeries.ofPowerSeries ℤ k) s

/-- `powerSeriesPointsMap k D` commutes with root-subgroup embeddings on `PowerSeries k`. -/
theorem powerSeriesPointsMap_rootSubgroupPoints (D : t.ChevalleyDatum ht) (γ : Fin t.numRoots)
    (u : PowerSeries k) :
    powerSeriesPointsMap k D (D.rootSubgroupPoints γ (PowerSeries k) (ofAdd u)) =
      D.rootSubgroupPoints γ (LaurentSeries k) (ofAdd (HahnSeries.ofPowerSeries ℤ k u)) := by
  simpa only [powerSeriesPointsMap, toAdd_ofAdd] using
    D.map_rootSubgroupPoints (HahnSeries.ofPowerSeries ℤ k) γ (ofAdd u)

/-- `powerSeriesPointsMap k D` preserves Weyl-word elements `weylWordElem`. -/
theorem powerSeriesPointsMap_weylWordElem (D : t.ChevalleyDatum ht) (l : List (Fin t.rank)) :
    powerSeriesPointsMap k D (weylWordElem D (PowerSeries k) l) =
      weylWordElem D (LaurentSeries k) l := by
  apply Subtype.ext
  rw [coe_powerSeriesPointsMap, map_weylWordElem]

/-- Integral torus `T_D(k[[t]])` inside `D.points (LaurentSeries k)`. -/
noncomputable def integralTorus (D : t.ChevalleyDatum ht) :
    Subgroup (D.points (LaurentSeries k)) :=
  (D.torusPoints (PowerSeries k)).range.map (powerSeriesPointsMap k D)

/-- Membership in `integralTorus k D` characterizes images of power-series torus points. -/
theorem mem_integralTorus_iff (D : t.ChevalleyDatum ht) (g : D.points (LaurentSeries k)) :
    g ∈ integralTorus k D ↔
      ∃ s : Fin t.rank → (PowerSeries k)ˣ,
        powerSeriesPointsMap k D (D.torusPoints (PowerSeries k) s) = g := by
  simp only [integralTorus, Subgroup.mem_map, MonoidHom.mem_range]
  exact ⟨fun ⟨_, ⟨s, rfl⟩, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨_, ⟨s, rfl⟩, h⟩⟩

/-- Valuation vector `s ↦ (r ↦ order (s r))` on `Fin t.rank → (LaurentSeries k)ˣ`. -/
noncomputable def torusValVec :
    (Fin t.rank → (LaurentSeries k)ˣ) →* Multiplicative (Fin t.rank → ℤ) where
  toFun s := Multiplicative.ofAdd (fun r => (s r : LaurentSeries k).order)
  map_one' := by
    change Multiplicative.ofAdd (fun _ => (1 : LaurentSeries k).order) = Multiplicative.ofAdd 0
    congr 1; ext r; exact HahnSeries.order_one
  map_mul' s₁ s₂ := by
    change Multiplicative.ofAdd
        (fun r => ((s₁ r : LaurentSeries k) * (s₂ r : LaurentSeries k)).order) =
      Multiplicative.ofAdd ((fun r => (s₁ r : LaurentSeries k).order) +
        (fun r => (s₂ r : LaurentSeries k).order))
    congr 1; ext r
    exact HahnSeries.order_mul (Units.ne_zero (s₁ r)) (Units.ne_zero (s₂ r))

/-- Coordinate `r` of `torusValVec k s` is the Laurent-series order of `s r`. -/
theorem torusValVec_apply (s : Fin t.rank → (LaurentSeries k)ˣ) (r : Fin t.rank) :
    Multiplicative.toAdd (torusValVec k s) r = (s r : LaurentSeries k).order := by
  rfl

private theorem laurent_order_inv (u : (LaurentSeries k)ˣ) :
    ((u : LaurentSeries k)⁻¹).order = -(u : LaurentSeries k).order := by
  have h : ((u : LaurentSeries k) * (u : LaurentSeries k)⁻¹).order = 0 := by
    rw [mul_inv_cancel₀ (Units.ne_zero u), HahnSeries.order_one]
  rw [HahnSeries.order_mul (Units.ne_zero u) (inv_ne_zero (Units.ne_zero u))] at h
  omega

private theorem laurent_order_zpow (u : (LaurentSeries k)ˣ) (n : ℤ) :
    ((u : LaurentSeries k) ^ n).order = n * (u : LaurentSeries k).order := by
  have hnat : ∀ m : ℕ,
      ((u : LaurentSeries k) ^ m).order = (m : ℤ) * (u : LaurentSeries k).order := by
    intro m
    induction m with
    | zero => simp [HahnSeries.order_one]
    | succ m ih =>
      rw [pow_succ, HahnSeries.order_mul (pow_ne_zero m (Units.ne_zero u)) (Units.ne_zero u),
        ih, Nat.cast_succ, add_mul, one_mul]
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat m
  | negSucc m =>
    rw [zpow_negSucc, show ((u : LaurentSeries k) ^ (m + 1))⁻¹ =
        ((u ^ (m + 1) : (LaurentSeries k)ˣ) : LaurentSeries k)⁻¹ by simp,
      laurent_order_inv, Units.val_pow_eq_pow_val, hnat (m + 1), Int.negSucc_eq,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The uniformizer `t = HahnSeries.single 1 1` as a unit of `LaurentSeries k`. -/
noncomputable def laurentUniformizer : (LaurentSeries k)ˣ :=
  Units.mk0 (HahnSeries.single (1 : ℤ) (1 : k)) (HahnSeries.single_ne_zero one_ne_zero)

/-- Integer powers of `laurentUniformizer k` are the monomials `HahnSeries.single n 1`. -/
theorem laurentUniformizer_zpow (n : ℤ) :
    ((laurentUniformizer k ^ n : (LaurentSeries k)ˣ) : LaurentSeries k) =
      HahnSeries.single n (1 : k) := by
  have hnat : ∀ m : ℕ, ((laurentUniformizer k : LaurentSeries k)) ^ m =
      HahnSeries.single (m : ℤ) (1 : k) := fun m => by
    induction m with
    | zero => simp [HahnSeries.single_zero_one]
    | succ m ih =>
      rw [pow_succ, ih, laurentUniformizer, Units.val_mk0, HahnSeries.single_mul_single, one_mul,
        Nat.cast_succ]
  rw [Units.val_zpow_eq_zpow_val]
  cases n with
  | ofNat m => simp [hnat m]
  | negSucc m =>
    rw [zpow_negSucc, hnat (m + 1)]
    exact inv_eq_of_mul_eq_one_right (by
      rw [HahnSeries.single_mul_single, one_mul,
        show ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 by omega, HahnSeries.single_zero_one])

/-- The Laurent-series order of `laurentUniformizer k ^ n` is `n`. -/
theorem order_laurentUniformizer_zpow (n : ℤ) :
    ((laurentUniformizer k ^ n : (LaurentSeries k)ˣ) : LaurentSeries k).order = n := by
  rw [laurentUniformizer_zpow, HahnSeries.order_single one_ne_zero]

/-- Every unit of `LaurentSeries k` with order `0` lifts to a unit of `PowerSeries k`. -/
theorem exists_powerSeriesUnit_of_order_eq_zero {u : (LaurentSeries k)ˣ}
    (hu : (u : LaurentSeries k).order = 0) :
    ∃ v : (PowerSeries k)ˣ,
      Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) v = u := by
  have hpart := LaurentSeries.single_order_mul_powerSeriesPart (u : LaurentSeries k)
  rw [hu, HahnSeries.single_zero_one, one_mul] at hpart
  have hconst : PowerSeries.constantCoeff (u : LaurentSeries k).powerSeriesPart ≠ 0 := by
    have hcoeff : PowerSeries.constantCoeff (u : LaurentSeries k).powerSeriesPart =
        (u : LaurentSeries k).coeff 0 := by
      have h0 := congrArg (fun f : LaurentSeries k => f.coeff ((0 : ℕ) : ℤ)) hpart
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff] at h0
      exact h0
    rw [hcoeff, ← hu]
    exact HahnSeries.coeff_order_eq_zero.not.mpr (Units.ne_zero u)
  have hisu : IsUnit (u : LaurentSeries k).powerSeriesPart :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hconst)
  refine ⟨hisu.unit, ?_⟩
  apply Units.ext
  simpa only [Units.coe_map, MonoidHom.coe_ofClass, IsUnit.unit_spec] using hpart

/-- Every unit of `PowerSeries k` has order `0` in `LaurentSeries k`. -/
theorem order_ofPowerSeries_unit (v : (PowerSeries k)ˣ) :
    (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order = 0 := by
  have h0 : (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).coeff 0 ≠ 0 := by
    have hconst : IsUnit (PowerSeries.constantCoeff (v : PowerSeries k)) :=
      PowerSeries.isUnit_iff_constantCoeff.mp v.isUnit
    have hEq : (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).coeff 0 =
        PowerSeries.constantCoeff (v : PowerSeries k) := by
      change (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).coeff ((0 : ℕ) : ℤ) = _
      rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [hEq]
    exact hconst.ne_zero
  apply le_antisymm
  · exact HahnSeries.order_le_of_coeff_ne_zero h0
  · by_contra hlt; push Not at hlt
    set o : ℤ := (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).order
    have hne : (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).coeff o ≠ 0 :=
      HahnSeries.coeff_order_eq_zero.not.mpr fun h => by
        apply h0; rw [h]; simp
    have hzero : (HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k)).coeff o = 0 := by
      rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
      rintro ⟨n, hn⟩; rw [Nat.castOrderEmbedding_apply] at hn; omega
    exact hne hzero

/-- A torus point lies in `integralTorus k D` iff every coordinate has Laurent order `0`. -/
theorem torusPoints_mem_integralTorus_iff (D : t.ChevalleyDatum ht)
    (s : Fin t.rank → (LaurentSeries k)ˣ) :
    D.torusPoints (LaurentSeries k) s ∈ integralTorus k D ↔
      ∀ r : Fin t.rank, (s r : LaurentSeries k).order = 0 := by
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩
    rw [powerSeriesPointsMap_torusPoints] at hv
    have hs := chevalley_torusPoints_injective D (LaurentSeries k) hv
    intro r
    have hr := congrFun hs r
    rw [← hr]
    exact order_ofPowerSeries_unit k (v r)
  · intro hord
    choose v hv using fun r => exists_powerSeriesUnit_of_order_eq_zero k (hord r)
    refine ⟨D.torusPoints (PowerSeries k) v, ⟨v, rfl⟩, ?_⟩
    rw [powerSeriesPointsMap_torusPoints]
    congr 1; funext r; exact hv r

/-- Torus points with entries in `ℤˣ` lie in `integralTorus k D`. -/
theorem torusPoints_int_mem_integralTorus (D : t.ChevalleyDatum ht) (u : Fin t.rank → ℤˣ) :
    D.torusPoints (LaurentSeries k)
        (fun r => Units.map (Int.castRingHom (LaurentSeries k)).toMonoidHom (u r)) ∈
      integralTorus k D := by
  rw [torusPoints_mem_integralTorus_iff]
  intro r
  rcases Int.units_eq_one_or (u r) with h | h
  · rw [h]; simp [HahnSeries.order_one]
  · rw [h]; simp [HahnSeries.order_neg, HahnSeries.order_one]

/-- Every element of `D.points (PowerSeries k)` mapped to `D.points (LaurentSeries k)` that lies
in `(D.torusPoints (LaurentSeries k)).range` actually lies in `integralTorus k D`. -/
theorem torusPoints_mem_integralTorus_of_mem_powerSeries (D : t.ChevalleyDatum ht)
    {s : Fin t.rank → (LaurentSeries k)ˣ}
    (hs : D.torusPoints (LaurentSeries k) s ∈ (powerSeriesPointsMap k D).range) :
    D.torusPoints (LaurentSeries k) s ∈ integralTorus k D := by
  obtain ⟨g, hg⟩ := hs
  let R : Subring (LaurentSeries k) := (HahnSeries.ofPowerSeries ℤ k).range
  have hmem : ∀ i, (((D.torusPoints (LaurentSeries k) s :
      Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
      Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i i) ∈ R := by
    intro i
    rw [← hg, coe_powerSeriesPointsMap]
    exact ⟨((g : Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) :
      Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)) i i, rfl⟩
  have hmem_inv : ∀ i, ((((D.torusPoints (LaurentSeries k) s :
      Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k))⁻¹ :
      Matrix.GeneralLinearGroup (Fin D.dim) (LaurentSeries k)) :
      Matrix (Fin D.dim) (Fin D.dim) (LaurentSeries k)) i i) ∈ R := by
    intro i
    rw [← Subgroup.coe_inv, ← hg, ← map_inv, coe_powerSeriesPointsMap]
    exact ⟨(((g⁻¹ : D.points (PowerSeries k)) :
      Matrix.GeneralLinearGroup (Fin D.dim) (PowerSeries k)) :
      Matrix (Fin D.dim) (Fin D.dim) (PowerSeries k)) i i, rfl⟩
  have hcoords := torusPoints_coords_mem_subring D R s hmem hmem_inv
  rw [torusPoints_mem_integralTorus_iff]
  intro r
  obtain ⟨a, ha⟩ := (hcoords r).1
  obtain ⟨b, hb⟩ := (hcoords r).2
  have hab : a * b = 1 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
    rw [map_mul, map_one, ha, hb, Units.mul_inv]
  let v : (PowerSeries k)ˣ := ⟨a, b, hab, by rw [mul_comm, hab]⟩
  have hv : (s r : LaurentSeries k) = HahnSeries.ofPowerSeries ℤ k (v : PowerSeries k) := ha.symm
  rw [hv]
  exact order_ofPowerSeries_unit k v

/-- The coweight-space homomorphism from the integral Weyl group to linear automorphisms of
`Fin t.rank → ℚ`, sending `ofIdx γ` to `(t.rationalRootSystem ht).coreflection γ`. -/
noncomputable def weylToCorefl (t : DynkinType) (ht : t.Valid) :
    (t.simplyConnectedRootDatum ht).weylGroup →*
      ((Fin t.rank → ℚ) ≃ₗ[ℚ] (Fin t.rank → ℚ)) where
  toFun w :=
    { toFun := fun x j =>
        ∑ i, (((w⁻¹.val.coweightEquiv (Pi.single i (1 : ℤ))) j : ℤ) : ℚ) * x i
      map_add' := fun x y => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      invFun := fun x j =>
        ∑ i, (((w.val.coweightEquiv (Pi.single i (1 : ℤ))) j : ℤ) : ℚ) * x i
      left_inv := fun x => by
        ext j
        have hlin (y : Fin t.rank → ℤ) :
            w.val.coweightEquiv (w⁻¹.val.coweightEquiv y) = y := by
          have hm := congrArg MulOpposite.unop
            (map_mul (RootPairing.Equiv.coweightHom (t.simplyConnectedRootDatum ht))
              w⁻¹.val w.val)
          have h1 : w⁻¹.val * w.val = 1 := congrArg Subtype.val (inv_mul_cancel w)
          rw [h1, map_one, MulOpposite.unop_one, MulOpposite.unop_mul,
            RootPairing.Equiv.coweightHom_op, RootPairing.Equiv.coweightHom_op] at hm
          have hmy := DFunLike.congr_fun hm y
          rw [mul_apply_eq_comp] at hmy
          exact hmy.symm
        have hsum : ∀ i : Fin t.rank,
            ∑ m : Fin t.rank,
              (((w.val.coweightEquiv (Pi.single m (1 : ℤ))) j : ℤ) : ℚ) *
              (((w⁻¹.val.coweightEquiv (Pi.single i (1 : ℤ))) m : ℤ) : ℚ) =
              if j = i then 1 else 0 := by
          intro i
          have h1 := congrFun (hlin (Pi.single i 1)) j
          have hdec : w⁻¹.val.coweightEquiv (Pi.single i 1) =
              ∑ m : Fin t.rank,
                (w⁻¹.val.coweightEquiv (Pi.single i 1) m) • Pi.single m (1 : ℤ) := by
            ext m; simp [Pi.single_apply]
          rw [hdec, map_sum] at h1
          simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
          have hq := congrArg (fun z : ℤ => (z : ℚ)) h1
          simpa [Pi.single_apply, eq_comm, mul_comm] using hq
        calc ∑ m, (((w.val.coweightEquiv (Pi.single m 1)) j : ℤ) : ℚ) *
              (∑ i, (((w⁻¹.val.coweightEquiv (Pi.single i 1)) m : ℤ) : ℚ) * x i)
            = ∑ i, (∑ m, (((w.val.coweightEquiv (Pi.single m 1)) j : ℤ) : ℚ) *
                (((w⁻¹.val.coweightEquiv (Pi.single i 1)) m : ℤ) : ℚ)) * x i := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              simp_rw [← mul_assoc, ← Finset.sum_mul]
          _ = ∑ i, (if j = i then (1 : ℚ) else 0) * x i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hsum i]
          _ = x j := by simp
      right_inv := fun x => by
        ext j
        have hlin (y : Fin t.rank → ℤ) :
            w⁻¹.val.coweightEquiv (w.val.coweightEquiv y) = y := by
          have hm := congrArg MulOpposite.unop
            (map_mul (RootPairing.Equiv.coweightHom (t.simplyConnectedRootDatum ht))
              w.val w⁻¹.val)
          have h1 : w.val * w⁻¹.val = 1 := congrArg Subtype.val (mul_inv_cancel w)
          rw [h1, map_one, MulOpposite.unop_one, MulOpposite.unop_mul,
            RootPairing.Equiv.coweightHom_op, RootPairing.Equiv.coweightHom_op] at hm
          have hmy := DFunLike.congr_fun hm y
          rw [mul_apply_eq_comp] at hmy
          exact hmy.symm
        have hsum : ∀ i : Fin t.rank,
            ∑ m : Fin t.rank,
              (((w⁻¹.val.coweightEquiv (Pi.single m (1 : ℤ))) j : ℤ) : ℚ) *
              (((w.val.coweightEquiv (Pi.single i (1 : ℤ))) m : ℤ) : ℚ) =
              if j = i then 1 else 0 := by
          intro i
          have h1 := congrFun (hlin (Pi.single i 1)) j
          have hdec : w.val.coweightEquiv (Pi.single i 1) =
              ∑ m : Fin t.rank,
                (w.val.coweightEquiv (Pi.single i 1) m) • Pi.single m (1 : ℤ) := by
            ext m; simp [Pi.single_apply]
          rw [hdec, map_sum] at h1
          simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
          have hq := congrArg (fun z : ℤ => (z : ℚ)) h1
          simpa [Pi.single_apply, eq_comm, mul_comm] using hq
        calc ∑ m, (((w⁻¹.val.coweightEquiv (Pi.single m 1)) j : ℤ) : ℚ) *
              (∑ i, (((w.val.coweightEquiv (Pi.single i 1)) m : ℤ) : ℚ) * x i)
            = ∑ i, (∑ m, (((w⁻¹.val.coweightEquiv (Pi.single m 1)) j : ℤ) : ℚ) *
                (((w.val.coweightEquiv (Pi.single i 1)) m : ℤ) : ℚ)) * x i := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              simp_rw [← mul_assoc, ← Finset.sum_mul]
          _ = ∑ i, (if j = i then (1 : ℚ) else 0) * x i := by
              refine Finset.sum_congr rfl fun i _ => by rw [hsum i]
          _ = x j := by simp }
  map_one' := by
    ext x j
    simp [Pi.single_apply]
  map_mul' w₁ w₂ := by
    ext x j
    have hsum : ∀ i : Fin t.rank,
        ∑ m : Fin t.rank,
          (((w₁⁻¹.val.coweightEquiv (Pi.single m (1 : ℤ))) j : ℤ) : ℚ) *
          (((w₂⁻¹.val.coweightEquiv (Pi.single i (1 : ℤ))) m : ℤ) : ℚ) =
          ((((w₁ * w₂)⁻¹.val.coweightEquiv (Pi.single i (1 : ℤ))) j : ℤ) : ℚ) := by
      intro i
      have h1 : (w₁ * w₂)⁻¹.val.coweightEquiv (Pi.single i 1) =
          w₁⁻¹.val.coweightEquiv (w₂⁻¹.val.coweightEquiv (Pi.single i 1)) := by
        have hm := congrArg MulOpposite.unop
          (map_mul (RootPairing.Equiv.coweightHom (t.simplyConnectedRootDatum ht))
            w₂⁻¹.val w₁⁻¹.val)
        rw [MulOpposite.unop_mul, RootPairing.Equiv.coweightHom_op,
          RootPairing.Equiv.coweightHom_op, RootPairing.Equiv.coweightHom_op] at hm
        have hinv : (w₁ * w₂)⁻¹.val = w₂⁻¹.val * w₁⁻¹.val :=
          congrArg Subtype.val (mul_inv_rev w₁ w₂)
        rw [hinv]
        exact DFunLike.congr_fun hm (Pi.single i 1)
      have hdec : w₂⁻¹.val.coweightEquiv (Pi.single i 1) =
          ∑ m : Fin t.rank,
            (w₂⁻¹.val.coweightEquiv (Pi.single i 1) m) • Pi.single m (1 : ℤ) := by
        ext m; simp [Pi.single_apply]
      rw [hdec, map_sum] at h1
      have h1j := congrFun h1 j
      simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1j
      have hq := congrArg (fun z : ℤ => (z : ℚ)) h1j
      simpa [mul_comm] using hq.symm
    change ∑ i, ((((w₁ * w₂)⁻¹.val.coweightEquiv (Pi.single i 1)) j : ℤ) : ℚ) * x i =
      ∑ m, (((w₁⁻¹.val.coweightEquiv (Pi.single m 1)) j : ℤ) : ℚ) *
        (∑ i, (((w₂⁻¹.val.coweightEquiv (Pi.single i 1)) m : ℤ) : ℚ) * x i)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [hsum i]

/-- `weylToCorefl` sends `ofIdx γ` to the rational root-system coreflection at `γ`. -/
@[simp]
theorem weylToCorefl_ofIdx (t : DynkinType) (ht : t.Valid) (γ : Fin t.numRoots) :
    weylToCorefl t ht (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ) =
      (t.rationalRootSystem ht).coreflection γ := by
  ext x j
  have hinv : (RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ)⁻¹ =
      RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ :=
    RootPairing.weylGroup.ofIdx_inv_eq _ γ
  change ∑ i : Fin t.rank,
      ((((RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ)⁻¹.val.coweightEquiv
        (Pi.single i (1 : ℤ))) j : ℤ) : ℚ) * x i =
    ((t.rationalRootSystem ht).coreflection γ x) j
  rw [hinv]
  change ∑ i : Fin t.rank,
      ((((t.simplyConnectedRootDatum ht).coreflection γ
        (Pi.single i (1 : ℤ))) j : ℤ) : ℚ) * x i =
    ((t.rationalRootSystem ht).coreflection γ x) j
  have h1 : ∀ i : Fin t.rank,
      ((((t.simplyConnectedRootDatum ht).coreflection γ
        (Pi.single i (1 : ℤ))) j : ℤ) : ℚ) =
      (if j = i then 1 else 0) -
        ((t.simplyConnectedRootDatum ht).root γ i : ℚ) *
        ((t.simplyConnectedRootDatum ht).coroot γ j : ℚ) := by
    intro i
    rw [RootPairing.coreflection_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RootPairing.root',
      t.toLinearMap_simplyConnectedRootDatum ht, dotProduct_single, mul_one,
      Pi.single_apply, Int.cast_sub, Int.cast_mul, apply_ite (Int.cast (R := ℚ)),
      Int.cast_one, Int.cast_zero]
  simp_rw [h1, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [RootPairing.coreflection_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    RootPairing.root', toLinearMap_rationalRootSystem, dotProduct,
    coroot_rationalRootSystem, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by
    rw [root_rationalRootSystem]; ring

/-- Every value of `weylToCorefl` lies in the subgroup generated by rational coreflections. -/
theorem weylToCorefl_mem_closure_coreflection (t : DynkinType) (ht : t.Valid)
    (w : (t.simplyConnectedRootDatum ht).weylGroup) :
    weylToCorefl t ht w ∈
      Subgroup.closure (Set.range (t.rationalRootSystem ht).coreflection) := by
  obtain ⟨l, rfl⟩ := t.geckWeylWordProd_surjective ht w
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [geckWeylWordProd_cons, map_mul, weylToCorefl_ofIdx]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨t.simpleIndex ht i, rfl⟩) ih

/-- The range of `weylToCorefl` equals the subgroup generated by rational coreflections. -/
theorem range_weylToCorefl (t : DynkinType) (ht : t.Valid) :
    (weylToCorefl t ht).range =
      Subgroup.closure (Set.range (t.rationalRootSystem ht).coreflection) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩; exact weylToCorefl_mem_closure_coreflection t ht w
  · rw [Subgroup.closure_le]
    rintro _ ⟨γ, rfl⟩
    exact ⟨RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ,
      weylToCorefl_ofIdx t ht γ⟩

/-- Evaluating a rational root after `weylToCorefl t ht w` permutes the root index by `w⁻¹`. -/
theorem root'_weylToCorefl (t : DynkinType) (ht : t.Valid)
    (w : (t.simplyConnectedRootDatum ht).weylGroup) (γ : Fin t.numRoots) (x : Fin t.rank → ℚ) :
    (t.rationalRootSystem ht).root' γ (weylToCorefl t ht w x) =
      (t.rationalRootSystem ht).root'
        ((t.simplyConnectedRootDatum ht).weylGroupToPerm w⁻¹ γ) x := by
  obtain ⟨l, rfl⟩ := t.geckWeylWordProd_surjective ht w
  induction l generalizing γ x with
  | nil => simp
  | cons i l ih =>
    rw [geckWeylWordProd_cons, map_mul, mul_inv_rev, map_mul, Equiv.Perm.mul_apply,
      mul_apply_eq_comp, weylToCorefl_ofIdx, RootPairing.root'_coreflection, ih]
    simp [RootPairing.weylGroup.ofIdx_inv_eq]

/-- Simple reflection on torus valuation vectors matches `coreflection` on `cocharRat`. -/
theorem cocharRat_simpleReflection_valVec (D : t.ChevalleyDatum ht) (i : Fin t.rank)
    (s : Fin t.rank → (LaurentSeries k)ˣ) :
    cocharRat D
        (Multiplicative.toAdd (torusValVec k (D.simpleReflectionTorusParameter i _ s))) =
      (t.rationalRootSystem ht).coreflection (t.simpleIndex ht i)
        (cocharRat D (Multiplicative.toAdd (torusValVec k s))) := by
  have hunit : IsUnit ((weightBasisMatrix D).map (Int.castRingHom ℚ)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [show ((weightBasisMatrix D).map (Int.castRingHom ℚ)).det =
          (Int.castRingHom ℚ) (weightBasisMatrix D).det from
        (RingHom.map_det (Int.castRingHom ℚ) (weightBasisMatrix D)).symm]
      exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr (weightBasisMatrix_det_ne_zero D))
  apply Matrix.mulVec_injective_of_isUnit hunit
  ext r
  have hL : (((weightBasisMatrix D).map (Int.castRingHom ℚ)) *ᵥ
      cocharRat D
        (Multiplicative.toAdd (torusValVec k (D.simpleReflectionTorusParameter i _ s)))) r =
      (Multiplicative.toAdd (torusValVec k (D.simpleReflectionTorusParameter i _ s)) r : ℚ) := by
    simpa [weightBasisMatrix_apply, Matrix.mulVec, dotProduct] using
      weightBasisMatrix_mulVec_cocharRat D _ r
  rw [hL]
  have hord :
      Multiplicative.toAdd (torusValVec k (D.simpleReflectionTorusParameter i _ s)) r =
      Multiplicative.toAdd (torusValVec k s) r -
        (∑ m, D.coordinateRoot (t.simpleIndex ht i) m *
          Multiplicative.toAdd (torusValVec k s) m) *
          (D.weightLatticeBasis r : Fin t.rank → ℤ) i := by
    rw [torusValVec_apply, D.simpleReflectionTorusParameter_apply, div_eq_mul_inv,
      Units.val_mul, HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, laurent_order_inv, Units.val_zpow_eq_zpow_val,
      laurent_order_zpow]
    have hchar : (torusCharacter s (D.coordinateRoot (t.simpleIndex ht i)) :
        LaurentSeries k).order =
        ∑ m, D.coordinateRoot (t.simpleIndex ht i) m *
          Multiplicative.toAdd (torusValVec k s) m := by
      rw [torusCharacter_def, ← Units.coeHom_apply, map_prod]
      have hprod : ∀ S : Finset (Fin t.rank),
          (∏ m ∈ S, ((s m ^ D.coordinateRoot (t.simpleIndex ht i) m : (LaurentSeries k)ˣ) :
            LaurentSeries k)).order =
          ∑ m ∈ S, D.coordinateRoot (t.simpleIndex ht i) m * (s m : LaurentSeries k).order := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp [HahnSeries.order_one]
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            HahnSeries.order_mul (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr fun m _ =>
              Units.ne_zero _), ih, Units.val_zpow_eq_zpow_val, laurent_order_zpow]
      simpa only [Units.coeHom_apply, torusValVec_apply] using hprod Finset.univ
    rw [hchar, sub_eq_add_neg, mul_comm]
    rfl
  rw [hord, Int.cast_sub, Int.cast_mul, ← root'_cocharRat]
  have hR : (((weightBasisMatrix D).map (Int.castRingHom ℚ)) *ᵥ
      (t.rationalRootSystem ht).coreflection (t.simpleIndex ht i)
        (cocharRat D (Multiplicative.toAdd (torusValVec k s)))) r =
      (Multiplicative.toAdd (torusValVec k s) r : ℚ) -
        (t.rationalRootSystem ht).root' (t.simpleIndex ht i)
          (cocharRat D (Multiplicative.toAdd (torusValVec k s))) *
          ((D.weightLatticeBasis r : Fin t.rank → ℤ) i : ℚ) := by
    simp only [weightBasisMatrix_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Int.coe_castRingHom, RootPairing.coreflection_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, coroot_rationalRootSystem, t.coroot_simpleIndex ht, mul_sub,
      Finset.sum_sub_distrib]
    rw [weightBasisMatrix_mulVec_cocharRat]
    congr 1
    simp [Pi.single_apply, mul_comm]
  rw [hR]

/-- Conjugation by a Weyl-word element acts on torus valuations via `weylToCorefl`. -/
theorem cocharRat_weylWordConj_valVec (D : t.ChevalleyDatum ht)
    (l : List (Fin t.rank)) (s s' : Fin t.rank → (LaurentSeries k)ˣ)
    (hword : weylWordElem D (LaurentSeries k) l * D.torusPoints (LaurentSeries k) s *
        (weylWordElem D (LaurentSeries k) l)⁻¹ = D.torusPoints (LaurentSeries k) s') :
    cocharRat D (Multiplicative.toAdd (torusValVec k s')) =
      weylToCorefl t ht (t.geckWeylWordProd ht l)
        (cocharRat D (Multiplicative.toAdd (torusValVec k s))) := by
  induction l generalizing s s' with
  | nil =>
    simp only [weylWordElem_nil, one_mul, inv_one, mul_one] at hword
    have hs := chevalley_torusPoints_injective D (LaurentSeries k) hword
    simp [hs]
  | cons i tl ih =>
    have hnorm : weylWordElem D (LaurentSeries k) tl ∈
        Subgroup.normalizer (D.torusPoints (LaurentSeries k)).range :=
      D.weylSubgroup_le_normalizer_range_torusPoints _
        (weylWordElem_mem_weylSubgroup D (LaurentSeries k) tl)
    obtain ⟨s₁, hs₁⟩ := (Subgroup.mem_normalizer_iff.mp hnorm _).mp ⟨s, rfl⟩
    have hih := ih s s₁ hs₁.symm
    have hstep : D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
        D.torusPoints (LaurentSeries k) s₁ *
        (D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1)⁻¹ =
        D.torusPoints (LaurentSeries k) s' := by
      rw [hs₁]
      calc D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1 *
            (weylWordElem D (LaurentSeries k) tl * D.torusPoints (LaurentSeries k) s *
              (weylWordElem D (LaurentSeries k) tl)⁻¹) *
            (D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1)⁻¹
          = weylWordElem D (LaurentSeries k) (i :: tl) * D.torusPoints (LaurentSeries k) s *
              (weylWordElem D (LaurentSeries k) (i :: tl))⁻¹ := by
            rw [weylWordElem_cons]; group
        _ = D.torusPoints (LaurentSeries k) s' := hword
    rw [D.weylElement_conj_torusPoints] at hstep
    have hs' := chevalley_torusPoints_injective D (LaurentSeries k) hstep
    rw [← hs', cocharRat_simpleReflection_valVec, hih, geckWeylWordProd_cons, map_mul,
      mul_apply_eq_comp, weylToCorefl_ofIdx]

/-- The affine Weyl projection `affProj : D.weylSubgroup (LaurentSeries k) →*
((Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ))`, sending `w(l) * t_s` to
`weylToCorefl w ∘ constVAdd (-cocharRat (valVec s))`. -/
noncomputable def affineWeylProj (D : t.ChevalleyDatum ht) :
    D.weylSubgroup (LaurentSeries k) →*
      ((Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ)) := by
  let valOf : D.weylSubgroup (LaurentSeries k) → Fin t.rank → ℚ := fun n =>
    let h := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D (LaurentSeries k) n.1).mp n.2
    cocharRat D (Multiplicative.toAdd (torusValVec k h.choose_spec.choose))
  have hvalOf_eq : ∀ (n : D.weylSubgroup (LaurentSeries k)) (l : List (Fin t.rank))
      (s : Fin t.rank → (LaurentSeries k)ˣ),
      (n : D.points (LaurentSeries k)) = weylWordElem D (LaurentSeries k) l *
        D.torusPoints (LaurentSeries k) s →
      valOf n = cocharRat D (Multiplicative.toAdd (torusValVec k s)) := by
    intro n l s hls
    dsimp only [valOf]
    set h := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D (LaurentSeries k) n.1).mp n.2
    set l₀ := h.choose
    set s₀ := h.choose_spec.choose
    have h0 : (n : D.points (LaurentSeries k)) =
        weylWordElem D (LaurentSeries k) l₀ * D.torusPoints (LaurentSeries k) s₀ :=
      h.choose_spec.choose_spec
    have hdiff : (weylWordElem D (LaurentSeries k) l)⁻¹ * weylWordElem D (LaurentSeries k) l₀ =
        D.torusPoints (LaurentSeries k) (s * s₀⁻¹) := by
      rw [map_mul, map_inv]
      have : weylWordElem D (LaurentSeries k) l * D.torusPoints (LaurentSeries k) s =
          weylWordElem D (LaurentSeries k) l₀ * D.torusPoints (LaurentSeries k) s₀ :=
        hls.symm.trans h0
      calc (weylWordElem D (LaurentSeries k) l)⁻¹ * weylWordElem D (LaurentSeries k) l₀
          = (weylWordElem D (LaurentSeries k) l)⁻¹ *
              (weylWordElem D (LaurentSeries k) l₀ * D.torusPoints (LaurentSeries k) s₀) *
              (D.torusPoints (LaurentSeries k) s₀)⁻¹ := by group
        _ = (weylWordElem D (LaurentSeries k) l)⁻¹ *
              (weylWordElem D (LaurentSeries k) l * D.torusPoints (LaurentSeries k) s) *
              (D.torusPoints (LaurentSeries k) s₀)⁻¹ := by rw [← this]
        _ = D.torusPoints (LaurentSeries k) s *
              (D.torusPoints (LaurentSeries k) s₀)⁻¹ := by group
    have hmemO : D.torusPoints (LaurentSeries k) (s * s₀⁻¹) ∈
        (powerSeriesPointsMap k D).range := by
      rw [← hdiff]
      refine ⟨(weylWordElem D (PowerSeries k) l)⁻¹ * weylWordElem D (PowerSeries k) l₀, ?_⟩
      rw [map_mul, map_inv, powerSeriesPointsMap_weylWordElem, powerSeriesPointsMap_weylWordElem]
    have hint := torusPoints_mem_integralTorus_of_mem_powerSeries k D hmemO
    have hord := (torusPoints_mem_integralTorus_iff k D (s * s₀⁻¹)).mp hint
    have hsub : Multiplicative.toAdd (torusValVec k s) =
        Multiplicative.toAdd (torusValVec k s₀) := by
      ext r
      have hr := hord r
      rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul,
        HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val,
        laurent_order_inv] at hr
      change (s r : LaurentSeries k).order = (s₀ r : LaurentSeries k).order
      omega
    rw [hsub]
  refine
    { toFun := fun n =>
        (weylToCorefl t ht (D.weylProjection (LaurentSeries k) n)).toAffineEquiv *
          AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) (-valOf n)
      map_one' := by
        have h1 : valOf 1 = 0 := by
          rw [hvalOf_eq 1 [] 1 (by simp)]
          simp
        rw [map_one, map_one, h1, neg_zero]
        refine AffineEquiv.ext fun x => ?_
        simp
      map_mul' := fun n₁ n₂ => by
        obtain ⟨l₁, s₁, hl₁⟩ :=
          (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D _ n₁.1).mp n₁.2
        obtain ⟨l₂, s₂, hl₂⟩ :=
          (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D _ n₂.1).mp n₂.2
        have hnorm : weylWordElem D (LaurentSeries k) l₂ ∈
            Subgroup.normalizer (D.torusPoints (LaurentSeries k)).range :=
          D.weylSubgroup_le_normalizer_range_torusPoints _
            (weylWordElem_mem_weylSubgroup D _ l₂)
        obtain ⟨s₁', hs₁'⟩ :=
          (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hnorm) _).mp ⟨s₁, rfl⟩
        have hmul : ((n₁ * n₂ : D.weylSubgroup (LaurentSeries k)) :
              D.points (LaurentSeries k)) =
            weylWordElem D (LaurentSeries k) (l₁ ++ l₂) *
              D.torusPoints (LaurentSeries k) (s₁' * s₂) := by
          change n₁.1 * n₂.1 = _
          rw [hl₁, hl₂, weylWordElem_append, map_mul]
          have hconj' : D.torusPoints (LaurentSeries k) s₁ *
                weylWordElem D (LaurentSeries k) l₂ =
              weylWordElem D (LaurentSeries k) l₂ * D.torusPoints (LaurentSeries k) s₁' := by
            rw [hs₁']; group
          calc weylWordElem D (LaurentSeries k) l₁ * D.torusPoints (LaurentSeries k) s₁ *
                (weylWordElem D (LaurentSeries k) l₂ * D.torusPoints (LaurentSeries k) s₂)
              = weylWordElem D (LaurentSeries k) l₁ *
                  (D.torusPoints (LaurentSeries k) s₁ * weylWordElem D (LaurentSeries k) l₂) *
                  D.torusPoints (LaurentSeries k) s₂ := by group
            _ = weylWordElem D (LaurentSeries k) l₁ * weylWordElem D (LaurentSeries k) l₂ *
                  (D.torusPoints (LaurentSeries k) s₁' *
                    D.torusPoints (LaurentSeries k) s₂) := by
                rw [hconj']; group
        have hv1 := hvalOf_eq n₁ l₁ s₁ hl₁
        have hv2 := hvalOf_eq n₂ l₂ s₂ hl₂
        have hv12 := hvalOf_eq (n₁ * n₂) (l₁ ++ l₂) (s₁' * s₂) hmul
        have hcs₁' : cocharRat D (Multiplicative.toAdd (torusValVec k s₁')) =
            weylToCorefl t ht (D.weylProjection (LaurentSeries k) n₂)⁻¹
              (cocharRat D (Multiplicative.toAdd (torusValVec k s₁))) := by
          have hn2_proj : D.weylProjection (LaurentSeries k) n₂ = t.geckWeylWordProd ht l₂ := by
            have hEq : n₂ = ⟨weylWordElem D _ l₂, weylWordElem_mem_weylSubgroup D _ l₂⟩ *
                ⟨D.torusPoints _ s₂, D.torusPoints_mem_weylSubgroup _ s₂⟩ := by
              apply Subtype.ext; exact hl₂
            rw [hEq, map_mul, weylProjection_weylWordElem, D.weylProjection_torusPoints, mul_one]
          have hfwd := cocharRat_weylWordConj_valVec k D l₂ s₁' s₁ (by
            have h1 := congrArg (fun x => weylWordElem D (LaurentSeries k) l₂ * x *
              (weylWordElem D (LaurentSeries k) l₂)⁻¹) hs₁'
            simpa [mul_assoc] using h1)
          rw [hn2_proj, map_inv, hfwd]
          exact (LinearEquiv.symm_apply_apply _ _).symm
        rw [hv1, hv2, hv12, map_mul, map_mul]
        have hadd : cocharRat D (Multiplicative.toAdd (torusValVec k (s₁' * s₂))) =
            cocharRat D (Multiplicative.toAdd (torusValVec k s₁')) +
            cocharRat D (Multiplicative.toAdd (torusValVec k s₂)) := by
          rw [map_mul, toAdd_mul, map_add]
        rw [hadd, hcs₁']
        refine AffineEquiv.ext fun x => ?_
        simp only [AffineEquiv.coe_mul, Function.comp_apply, LinearEquiv.coe_toAffineEquiv,
          AffineEquiv.constVAdd_apply, vadd_eq_add, map_add, map_neg, mul_apply_eq_comp,
          map_inv]
        have hcancel : weylToCorefl t ht (D.weylProjection (LaurentSeries k) n₂)
            ((weylToCorefl t ht (D.weylProjection (LaurentSeries k) n₂))⁻¹
              (cocharRat D (Multiplicative.toAdd (torusValVec k s₁)))) =
            cocharRat D (Multiplicative.toAdd (torusValVec k s₁)) :=
          LinearEquiv.apply_symm_apply _ _
        rw [hcancel]
        abel }

/-- `affineWeylProj k D` sends a Weyl-word element to the linear affine equiv `weylToCorefl`. -/
theorem affineWeylProj_weylWordElem (D : t.ChevalleyDatum ht) (l : List (Fin t.rank)) :
    affineWeylProj k D ⟨weylWordElem D (LaurentSeries k) l,
        weylWordElem_mem_weylSubgroup D (LaurentSeries k) l⟩ =
      (weylToCorefl t ht (t.geckWeylWordProd ht l)).toAffineEquiv := by
  have h1 : affineWeylProj k D ⟨weylWordElem D (LaurentSeries k) l,
      weylWordElem_mem_weylSubgroup D (LaurentSeries k) l⟩ =
      (weylToCorefl t ht (t.geckWeylWordProd ht l)).toAffineEquiv *
        AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ) 0 := by
    induction l with
    | nil =>
      rw [show (⟨weylWordElem D (LaurentSeries k) [],
          weylWordElem_mem_weylSubgroup D (LaurentSeries k) []⟩ :
          D.weylSubgroup (LaurentSeries k)) = 1 from Subtype.ext (weylWordElem_nil D _),
        map_one]
      refine AffineEquiv.ext fun x => ?_
      simp
    | cons i tl ih =>
      have hcons : (⟨weylWordElem D (LaurentSeries k) (i :: tl),
          weylWordElem_mem_weylSubgroup D (LaurentSeries k) (i :: tl)⟩ :
          D.weylSubgroup (LaurentSeries k)) =
        ⟨D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1,
          D.weylElement_mem_weylSubgroup _ i⟩ *
        ⟨weylWordElem D (LaurentSeries k) tl,
          weylWordElem_mem_weylSubgroup D (LaurentSeries k) tl⟩ := by
        apply Subtype.ext; simp [weylWordElem_cons]
      rw [hcons, map_mul, ih]
      have hsingle : affineWeylProj k D
          ⟨D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1,
            D.weylElement_mem_weylSubgroup _ i⟩ =
          ((t.rationalRootSystem ht).coreflection (t.simpleIndex ht i)).toAffineEquiv := by
        dsimp only [affineWeylProj, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [D.weylProjection_weylElement, weylToCorefl_ofIdx]
        set h := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D (LaurentSeries k)
          (D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1)).mp
          (D.weylElement_mem_weylSubgroup _ i)
        have hEq : weylWordElem D (LaurentSeries k) [i] * D.torusPoints _ 1 =
            weylWordElem D (LaurentSeries k) h.choose * D.torusPoints _ h.choose_spec.choose := by
          simpa using h.choose_spec.choose_spec
        have hdiff : (weylWordElem D (LaurentSeries k) [i])⁻¹ *
            weylWordElem D (LaurentSeries k) h.choose =
            D.torusPoints (LaurentSeries k) h.choose_spec.choose⁻¹ := by
          rw [map_inv]
          calc (weylWordElem D (LaurentSeries k) [i])⁻¹ *
                weylWordElem D (LaurentSeries k) h.choose
              = (weylWordElem D (LaurentSeries k) [i])⁻¹ *
                  (weylWordElem D (LaurentSeries k) h.choose *
                    D.torusPoints _ h.choose_spec.choose) *
                  (D.torusPoints _ h.choose_spec.choose)⁻¹ := by group
            _ = (weylWordElem D (LaurentSeries k) [i])⁻¹ *
                  (weylWordElem D (LaurentSeries k) [i] * D.torusPoints _ 1) *
                  (D.torusPoints _ h.choose_spec.choose)⁻¹ := by rw [← hEq]
            _ = (D.torusPoints _ h.choose_spec.choose)⁻¹ := by simp
        have hmemO : D.torusPoints (LaurentSeries k) h.choose_spec.choose⁻¹ ∈
            (powerSeriesPointsMap k D).range := by
          rw [← hdiff]
          refine ⟨(weylWordElem D (PowerSeries k) [i])⁻¹ *
            weylWordElem D (PowerSeries k) h.choose, ?_⟩
          rw [map_mul, map_inv, powerSeriesPointsMap_weylWordElem,
            powerSeriesPointsMap_weylWordElem]
        have hord := (torusPoints_mem_integralTorus_iff k D _).mp
          (torusPoints_mem_integralTorus_of_mem_powerSeries k D hmemO)
        have hv0 : Multiplicative.toAdd (torusValVec k h.choose_spec.choose) = 0 := by
          ext r
          have hr := hord r
          rw [Pi.inv_apply, Units.val_inv_eq_inv_val, laurent_order_inv, neg_eq_zero] at hr
          exact hr
        rw [hv0, map_zero, neg_zero]
        refine AffineEquiv.ext fun x => ?_
        simp
      rw [hsingle, geckWeylWordProd_cons, map_mul, weylToCorefl_ofIdx]
      refine AffineEquiv.ext fun x => ?_
      simp
  rw [h1]
  refine AffineEquiv.ext fun x => ?_
  simp

/-- `affineWeylProj k D` sends a simple Weyl element to the simple rational coreflection. -/
@[simp]
theorem affineWeylProj_weylElement_simple (D : t.ChevalleyDatum ht) (i : Fin t.rank) :
    affineWeylProj k D ⟨D.weylElement (t.simpleIndex ht i) (LaurentSeries k) 1,
        D.weylElement_mem_weylSubgroup _ i⟩ =
      ((t.rationalRootSystem ht).coreflection (t.simpleIndex ht i)).toAffineEquiv := by
  have h := affineWeylProj_weylWordElem k D [i]
  simpa [weylWordElem_cons, weylWordElem_nil, geckWeylWordProd_cons, geckWeylWordProd_nil,
    weylToCorefl_ofIdx] using h

/-- `affineWeylProj k D` sends a torus point to translation by `-cocharRat` of its valuations. -/
@[simp]
theorem affineWeylProj_torusPoints (D : t.ChevalleyDatum ht)
    (s : Fin t.rank → (LaurentSeries k)ˣ) :
    affineWeylProj k D ⟨D.torusPoints (LaurentSeries k) s,
        D.torusPoints_mem_weylSubgroup _ s⟩ =
      AffineEquiv.constVAdd ℚ (Fin t.rank → ℚ)
        (-cocharRat D (Multiplicative.toAdd (torusValVec k s))) := by
  dsimp only [affineWeylProj, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [D.weylProjection_torusPoints, map_one]
  set h := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D (LaurentSeries k)
    (D.torusPoints (LaurentSeries k) s)).mp (D.torusPoints_mem_weylSubgroup _ s)
  have hdiff : weylWordElem D (LaurentSeries k) h.choose =
      D.torusPoints (LaurentSeries k) (s * h.choose_spec.choose⁻¹) := by
    rw [map_mul, map_inv]
    have h0 := h.choose_spec.choose_spec
    calc weylWordElem D (LaurentSeries k) h.choose
        = (weylWordElem D (LaurentSeries k) h.choose * D.torusPoints _ h.choose_spec.choose) *
            (D.torusPoints _ h.choose_spec.choose)⁻¹ := by group
      _ = D.torusPoints _ s * (D.torusPoints _ h.choose_spec.choose)⁻¹ := by rw [← h0]
  have hmemO : D.torusPoints (LaurentSeries k) (s * h.choose_spec.choose⁻¹) ∈
      (powerSeriesPointsMap k D).range := by
    rw [← hdiff]
    exact ⟨weylWordElem D (PowerSeries k) h.choose, powerSeriesPointsMap_weylWordElem k D _⟩
  have hord := (torusPoints_mem_integralTorus_iff k D _).mp
    (torusPoints_mem_integralTorus_of_mem_powerSeries k D hmemO)
  have hvEq : Multiplicative.toAdd (torusValVec k h.choose_spec.choose) =
      Multiplicative.toAdd (torusValVec k s) := by
    ext r
    have hr := hord r
    rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul,
      HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val,
      laurent_order_inv] at hr
    change (h.choose_spec.choose r : LaurentSeries k).order = (s r : LaurentSeries k).order
    omega
  rw [hvEq]
  refine AffineEquiv.ext fun x => ?_
  simp

/-- The kernel of `affineWeylProj k D` is precisely `integralTorus k D`. -/
theorem mem_ker_affineWeylProj_iff (D : t.ChevalleyDatum ht)
    (n : D.weylSubgroup (LaurentSeries k)) :
    n ∈ (affineWeylProj k D).ker ↔ (n : D.points (LaurentSeries k)) ∈ integralTorus k D := by
  rw [MonoidHom.mem_ker]
  obtain ⟨l, s, hls⟩ := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D _ n.1).mp n.2
  have hnEq : n = ⟨weylWordElem D _ l, weylWordElem_mem_weylSubgroup D _ l⟩ *
      ⟨D.torusPoints _ s, D.torusPoints_mem_weylSubgroup _ s⟩ := by
    apply Subtype.ext; exact hls
  constructor
  · intro hker
    rw [hnEq, map_mul, affineWeylProj_weylWordElem, affineWeylProj_torusPoints] at hker
    have hw_lin : weylToCorefl t ht (t.geckWeylWordProd ht l) = 1 := by
      ext x j
      have h0 := congrArg
        (fun f : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) => f x - f 0) hker
      simp only [AffineEquiv.coe_mul, Function.comp_apply, LinearEquiv.coe_toAffineEquiv,
        AffineEquiv.constVAdd_apply, vadd_eq_add, AffineEquiv.coe_one, id_eq, map_add, map_neg,
        add_zero, add_sub_cancel_left, sub_zero] at h0
      exact congrFun h0 j
    have hw_one : t.geckWeylWordProd ht l = 1 := by
      have hfix_root : ∀ γ : Fin t.numRoots,
          (t.simplyConnectedRootDatum ht).weylGroupToPerm
            (t.geckWeylWordProd ht l)⁻¹ γ = γ := by
        intro γ
        apply (t.rationalRootSystem ht).root.injective
        ext j
        have h2 := root'_weylToCorefl t ht (t.geckWeylWordProd ht l) γ (Pi.single j 1)
        rw [hw_lin] at h2
        simpa [RootPairing.root', toLinearMap_rationalRootSystem, dotProduct_single] using h2.symm
      have hw_inv : (t.geckWeylWordProd ht l)⁻¹ = 1 := by
        apply Subtype.ext
        apply RootPairing.Equiv.indexHom_injective_of_corootSpan_eq_top
          (t.simplyConnectedRootDatum ht) (t.span_coroot_simplyConnectedRootDatum ht)
        refine Equiv.ext fun γ => ?_
        exact hfix_root γ
      exact inv_eq_one.mp hw_inv
    rw [hw_one, map_one] at hker
    have hval0 : cocharRat D (Multiplicative.toAdd (torusValVec k s)) = 0 := by
      have h0 := congrArg
        (fun f : (Fin t.rank → ℚ) ≃ᵃ[ℚ] (Fin t.rank → ℚ) => f 0) hker
      simpa using h0
    have hs0 : ∀ r, (s r : LaurentSeries k).order = 0 := by
      intro r
      have := cocharRat_injective D (hval0.trans (map_zero _).symm)
      exact congrFun this r
    obtain ⟨u, hu⟩ := weylWordElem_mem_torusPoints_int_of_eq_one D hw_one
    have hwl_int : weylWordElem D (LaurentSeries k) l ∈ integralTorus k D := by
      have hmap : weylWordElem D (LaurentSeries k) l =
          D.torusPoints (LaurentSeries k)
            (fun r => Units.map (Int.castRingHom (LaurentSeries k)).toMonoidHom (u r)) := by
        apply Subtype.ext
        rw [← map_weylWordElem D (Int.castRingHom (LaurentSeries k)) l, ← hu]
        exact map_torusPoints_eq D (Int.castRingHom (LaurentSeries k)) u
      rw [hmap]
      exact torusPoints_int_mem_integralTorus k D u
    rw [hls]
    exact Subgroup.mul_mem _ hwl_int ((torusPoints_mem_integralTorus_iff k D s).mpr hs0)
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩
    rw [powerSeriesPointsMap_torusPoints] at hv
    have hEq : n = ⟨D.torusPoints (LaurentSeries k)
        (fun r => Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k)
          (v r)), D.torusPoints_mem_weylSubgroup _ _⟩ := by
      apply Subtype.ext; exact hv.symm
    rw [hEq, affineWeylProj_torusPoints]
    have h0 : Multiplicative.toAdd (torusValVec k
        (fun r => Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k)
          (v r))) = 0 := by
      ext r; exact order_ofPowerSeries_unit k (v r)
    rw [h0, map_zero, neg_zero]
    refine AffineEquiv.ext fun x => ?_
    simp

/-- The range of `affineWeylProj k D` is contained in `extendedAffineWeylGroup`. -/
theorem range_affineWeylProj_le_extendedAffineWeylGroup (D : t.ChevalleyDatum ht) :
    (affineWeylProj k D).range ≤ (t.rationalRootSystem ht).extendedAffineWeylGroup := by
  rintro _ ⟨n, rfl⟩
  obtain ⟨l, s, hls⟩ := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D _ n.1).mp n.2
  have hnEq : n = ⟨weylWordElem D _ l, weylWordElem_mem_weylSubgroup D _ l⟩ *
      ⟨D.torusPoints _ s, D.torusPoints_mem_weylSubgroup _ s⟩ := by
    apply Subtype.ext; exact hls
  rw [hnEq, map_mul, affineWeylProj_weylWordElem, affineWeylProj_torusPoints]
  refine Subgroup.mul_mem _ ?_ ?_
  · exact (t.rationalRootSystem ht).toAffineEquiv_mem_extendedAffineWeylGroup
      (weylToCorefl_mem_closure_coreflection t ht _)
  · rw [RootPairing.constVAdd_mem_extendedAffineWeylGroup_iff]
    exact Submodule.neg_mem _ (cocharRat_mem_coweightLattice D _)

/-- The affine Weyl group `affineWeylGroup` is contained in the range of `affineWeylProj k D`. -/
theorem affineWeylGroup_le_range_affineWeylProj (D : t.ChevalleyDatum ht) :
    (t.rationalRootSystem ht).affineWeylGroup ≤ (affineWeylProj k D).range := by
  intro f hf
  obtain ⟨hlin, htrans⟩ := (RootPairing.mem_affineWeylGroup_iff (t.rationalRootSystem ht)).mp hf
  have hw_ex : ∃ w, weylToCorefl t ht w = f.linear := by
    rw [← range_weylToCorefl t ht] at hlin
    exact hlin
  obtain ⟨w, hw⟩ := hw_ex
  obtain ⟨l, rfl⟩ := t.geckWeylWordProd_surjective ht w
  obtain ⟨c, hc⟩ := (mem_corootSpan_rationalRootSystem_iff (f 0)).mp htrans
  let v : Fin t.rank → ℤ := (weightBasisMatrix D) *ᵥ (-c)
  let s : Fin t.rank → (LaurentSeries k)ˣ := fun r => laurentUniformizer k ^ (v r)
  have hcochar : -cocharRat D (Multiplicative.toAdd (torusValVec k s)) = f 0 := by
    have hv : Multiplicative.toAdd (torusValVec k s) = v := by
      ext r; exact order_laurentUniformizer_zpow k (v r)
    rw [hv]
    change -cocharRat D ((weightBasisMatrix D) *ᵥ (-c)) = f 0
    rw [cocharRat_mulVec_eq, hc]
    ext j; simp
  refine ⟨⟨D.torusPoints (LaurentSeries k) s, D.torusPoints_mem_weylSubgroup _ s⟩ *
      ⟨weylWordElem D (LaurentSeries k) l, weylWordElem_mem_weylSubgroup D _ l⟩, ?_⟩
  rw [map_mul, affineWeylProj_torusPoints, affineWeylProj_weylWordElem, hcochar, hw]
  refine AffineEquiv.ext fun x => ?_
  simp only [AffineEquiv.coe_mul, Function.comp_apply, AffineEquiv.constVAdd_apply,
    LinearEquiv.coe_toAffineEquiv, vadd_eq_add]
  have haff := f.map_vadd (0 : Fin t.rank → ℚ) x
  simpa [add_comm] using haff.symm

/-- The connected loop subgroup `G₀ := G_elem(k((t))) ⊔ T_D(k[[t]])` inside
`D.points (LaurentSeries k)`. -/
noncomputable def chevalleyAffineConnected (D : t.ChevalleyDatum ht) :
    Subgroup (D.points (LaurentSeries k)) :=
  chevalleyElemPoints D (LaurentSeries k) ⊔ integralTorus k D

/-- Definitional unfolding of `chevalleyAffineConnected`. -/
theorem chevalleyAffineConnected_def (D : t.ChevalleyDatum ht) :
    chevalleyAffineConnected k D =
      chevalleyElemPoints D (LaurentSeries k) ⊔ integralTorus k D := by
  rfl

/-- `G₀` is normal in `D.points (LaurentSeries k)`. -/
theorem chevalleyAffineConnected_normal (D : t.ChevalleyDatum ht) :
    (chevalleyAffineConnected k D).Normal := by
  have hnorm_G : (chevalleyElemPoints D (LaurentSeries k)).Normal :=
    chevalleyElemPoints_normal D (LaurentSeries k)
  rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff,
    ← chevalleyGenPoints_eq_top D (LaurentSeries k),
    ← chevalleyElemPoints_sup_torusPoints_eq_gen D (LaurentSeries k)]
  refine sup_le ?_ ?_
  · exact le_trans le_sup_left (chevalleyAffineConnected k D).le_normalizer
  · rintro _ ⟨s, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro g
    have hconj (u : Fin t.rank → (LaurentSeries k)ˣ) :
        ∀ x ∈ chevalleyAffineConnected k D,
          D.torusPoints (LaurentSeries k) u * x * (D.torusPoints (LaurentSeries k) u)⁻¹ ∈
            chevalleyAffineConnected k D := by
      intro x hx
      rw [chevalleyAffineConnected_def, ← SetLike.mem_coe,
        Subgroup.coe_mul_of_right_le_normalizer_left _ _ (by
          rw [Subgroup.normalizer_eq_top_iff.mpr hnorm_G]; exact le_top)] at hx
      obtain ⟨e, he, t₀, ht₀, rfl⟩ := hx
      have he' : D.torusPoints (LaurentSeries k) u * e *
            (D.torusPoints (LaurentSeries k) u)⁻¹ ∈
          chevalleyElemPoints D (LaurentSeries k) := hnorm_G.conj_mem e he _
      have ht₀' : D.torusPoints (LaurentSeries k) u * t₀ *
          (D.torusPoints (LaurentSeries k) u)⁻¹ = t₀ := by
        obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := ht₀
        rw [powerSeriesPointsMap_torusPoints]
        let s₀ : Fin t.rank → (LaurentSeries k)ˣ :=
          fun r => Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) (v r)
        have hc := (Commute.all u s₀).map (D.torusPoints (LaurentSeries k))
        exact hc.mul_inv_cancel
      have hrew : D.torusPoints (LaurentSeries k) u * (e * t₀) *
          (D.torusPoints (LaurentSeries k) u)⁻¹ =
          (D.torusPoints (LaurentSeries k) u * e * (D.torusPoints (LaurentSeries k) u)⁻¹) *
          (D.torusPoints (LaurentSeries k) u * t₀ *
            (D.torusPoints (LaurentSeries k) u)⁻¹) := by
        group
      rw [hrew, ht₀']
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left he') (Subgroup.mem_sup_right ht₀)
    refine ⟨hconj s g, fun hg => ?_⟩
    have hinv := hconj s⁻¹ _ hg
    have : D.torusPoints (LaurentSeries k) s⁻¹ *
        (D.torusPoints (LaurentSeries k) s * g * (D.torusPoints (LaurentSeries k) s)⁻¹) *
        (D.torusPoints (LaurentSeries k) s⁻¹)⁻¹ = g := by
      simp only [map_inv]; group
    rwa [this] at hinv

/-- The affine Weyl normalizer `N₀ := affProj⁻¹(W_aff)` inside `D.points (LaurentSeries k)`. -/
noncomputable def chevalleyAffineWeylSubgroup (D : t.ChevalleyDatum ht) :
    Subgroup (D.points (LaurentSeries k)) :=
  ((t.rationalRootSystem ht).affineWeylGroup.comap (affineWeylProj k D)).map
    (D.weylSubgroup (LaurentSeries k)).subtype

/-- Membership in `chevalleyAffineWeylSubgroup k D` via `affineWeylProj`. -/
theorem mem_chevalleyAffineWeylSubgroup_iff (D : t.ChevalleyDatum ht)
    (g : D.points (LaurentSeries k)) :
    g ∈ chevalleyAffineWeylSubgroup k D ↔
      ∃ n : D.weylSubgroup (LaurentSeries k),
        affineWeylProj k D n ∈ (t.rationalRootSystem ht).affineWeylGroup ∧
          (n : D.points (LaurentSeries k)) = g := by
  simp only [chevalleyAffineWeylSubgroup, Subgroup.mem_map, Subgroup.mem_comap,
    Subgroup.coe_subtype]

/-- Every element of `N₀` lies in `G₀`. -/
theorem chevalleyAffineWeylSubgroup_le_affineConnected (D : t.ChevalleyDatum ht) :
    chevalleyAffineWeylSubgroup k D ≤ chevalleyAffineConnected k D := by
  rintro _ ⟨n, hn, rfl⟩
  obtain ⟨l, s, hls⟩ := (mem_weylSubgroup_iff_exists_weylWordElem_mul_torus D _ n.1).mp n.2
  have hnEq : n = ⟨weylWordElem D _ l, weylWordElem_mem_weylSubgroup D _ l⟩ *
      ⟨D.torusPoints _ s, D.torusPoints_mem_weylSubgroup _ s⟩ := by
    apply Subtype.ext; exact hls
  have hs_aff : affineWeylProj k D
      ⟨D.torusPoints _ s, D.torusPoints_mem_weylSubgroup _ s⟩ ∈
      (t.rationalRootSystem ht).affineWeylGroup := by
    have hwl : affineWeylProj k D
        ⟨weylWordElem D _ l, weylWordElem_mem_weylSubgroup D _ l⟩ ∈
        (t.rationalRootSystem ht).affineWeylGroup := by
      rw [affineWeylProj_weylWordElem]
      exact (t.rationalRootSystem ht).toAffineEquiv_mem_affineWeylGroup
        (weylToCorefl_mem_closure_coreflection t ht _)
    have hprod : affineWeylProj k D n ∈ (t.rationalRootSystem ht).affineWeylGroup := hn
    rw [hnEq, map_mul] at hprod
    exact (Subgroup.mul_mem_cancel_left _ hwl).mp hprod
  rw [affineWeylProj_torusPoints, RootPairing.constVAdd_mem_affineWeylGroup_iff,
    Submodule.neg_mem_iff, cocharRat_mem_corootSpan_iff, LinearMap.mem_range] at hs_aff
  obtain ⟨c, hc⟩ := hs_aff
  let s_sc : Fin t.rank → (LaurentSeries k)ˣ :=
    ∏ i : Fin t.rank, D.simpleCorootParameter i (LaurentSeries k) (laurentUniformizer k ^ c i)
  have hsc_mem : D.torusPoints (LaurentSeries k) s_sc ∈
      chevalleyScTorusPoints D (LaurentSeries k) := by
    have hprod : ∀ S : Finset (Fin t.rank),
        D.torusPoints (LaurentSeries k)
          (∏ i ∈ S,
            D.simpleCorootParameter i (LaurentSeries k) (laurentUniformizer k ^ c i)) ∈
        chevalleyScTorusPoints D (LaurentSeries k) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, map_mul, ← D.simpleCorootPoints_eq_torusPoints]
        exact Subgroup.mul_mem _ (simpleCorootPoints_mem_chevalleyScTorusPoints D _ a _) ih
    exact hprod Finset.univ
  have hord_eq : ∀ r, (s r : LaurentSeries k).order = (s_sc r : LaurentSeries k).order := by
    intro r
    have hval : Multiplicative.toAdd (torusValVec k s_sc) r =
        ((weightBasisMatrix D).mulVecLin c) r := by
      dsimp only [s_sc]
      rw [map_prod]
      have hprod : ∀ S : Finset (Fin t.rank),
          Multiplicative.toAdd (∏ i ∈ S, torusValVec k
            (D.simpleCorootParameter i (LaurentSeries k) (laurentUniformizer k ^ c i))) r =
          ∑ i ∈ S, c i * (D.weightLatticeBasis r : Fin t.rank → ℤ) i := by
        intro S
        classical
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, toAdd_mul, Pi.add_apply, ih]
          congr 1
          rw [torusValVec_apply, D.simpleCorootParameter_apply, Units.val_zpow_eq_zpow_val,
            laurent_order_zpow, order_laurentUniformizer_zpow, mul_comm]
      simpa [weightBasisMatrix_apply, Matrix.mulVec, dotProduct, mul_comm] using hprod Finset.univ
    have hc_r := congrFun hc r
    rw [← hval] at hc_r
    exact hc_r.symm
  have hs_div : D.torusPoints (LaurentSeries k) (s * s_sc⁻¹) ∈ integralTorus k D := by
    rw [torusPoints_mem_integralTorus_iff]
    intro r
    rw [Pi.mul_apply, Pi.inv_apply, Units.val_mul,
      HahnSeries.order_mul (Units.ne_zero _) (Units.ne_zero _), Units.val_inv_eq_inv_val,
      laurent_order_inv, hord_eq r, add_neg_cancel]
  change n.1 ∈ chevalleyAffineConnected k D
  rw [hls]
  have hrew : weylWordElem D (LaurentSeries k) l * D.torusPoints (LaurentSeries k) s =
      (weylWordElem D (LaurentSeries k) l * D.torusPoints (LaurentSeries k) s_sc) *
      D.torusPoints (LaurentSeries k) (s * s_sc⁻¹) := by
    rw [mul_assoc, ← map_mul]
    congr 2
    rw [mul_comm s s_sc⁻¹, mul_inv_cancel_left]
  rw [hrew]
  exact Subgroup.mul_mem _
    (Subgroup.mem_sup_left (Subgroup.mul_mem _ (weylWordElem_mem_chevalleyElemPoints D _ l)
      (chevalleyScTorusPoints_le_chevalleyElemPoints D _ hsc_mem)))
    (Subgroup.mem_sup_right hs_div)

/-- The Kottwitz complement `Ω := affProj⁻¹(fundamentalAlcoveStabilizer)` inside
`D.points (LaurentSeries k)`. -/
noncomputable def chevalleyKottwitzComplement (D : t.ChevalleyDatum ht) :
    Subgroup (D.points (LaurentSeries k)) :=
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  (((t.rationalRootSystem ht).fundamentalAlcoveStabilizer (t.rationalBase ht)).comap
    (affineWeylProj k D)).map (D.weylSubgroup (LaurentSeries k)).subtype

/-- Membership in `chevalleyKottwitzComplement k D` via `affineWeylProj`. -/
theorem mem_chevalleyKottwitzComplement_iff (D : t.ChevalleyDatum ht)
    (g : D.points (LaurentSeries k)) :
    let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
    g ∈ chevalleyKottwitzComplement k D ↔
      ∃ n : D.weylSubgroup (LaurentSeries k),
        affineWeylProj k D n ∈
          (t.rationalRootSystem ht).fundamentalAlcoveStabilizer (t.rationalBase ht) ∧
          (n : D.points (LaurentSeries k)) = g := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  simp only [chevalleyKottwitzComplement, Subgroup.mem_map, Subgroup.mem_comap,
    Subgroup.coe_subtype]

/-- `G₀ ⊔ Ω = ⊤` inside `D.points (LaurentSeries k)`. -/
theorem chevalleyAffineConnected_sup_kottwitzComplement (D : t.ChevalleyDatum ht) :
    chevalleyAffineConnected k D ⊔ chevalleyKottwitzComplement k D = ⊤ := by
  let _ : Nonempty (Fin t.numRoots) := ⟨t.simpleIndex ht ⟨0, t.rank_pos ht⟩⟩
  rw [eq_top_iff, ← chevalleyGenPoints_eq_top D (LaurentSeries k),
    ← chevalleyElemPoints_sup_torusPoints_eq_gen D (LaurentSeries k)]
  refine sup_le (le_trans le_sup_left le_sup_left) ?_
  rintro _ ⟨s, rfl⟩
  let f := affineWeylProj k D ⟨D.torusPoints _ s, D.torusPoints_mem_weylSubgroup _ s⟩
  have hf_ext : f ∈ (t.rationalRootSystem ht).extendedAffineWeylGroup :=
    range_affineWeylProj_le_extendedAffineWeylGroup k D ⟨_, rfl⟩
  obtain ⟨g, hg, hgf⟩ :=
    RootPairing.exists_mem_affineWeylGroup_mul_mem_fundamentalAlcoveStabilizer
      (t.rationalBase ht) hf_ext
  obtain ⟨n₀, hn₀⟩ := affineWeylGroup_le_range_affineWeylProj k D (Subgroup.inv_mem _ hg)
  have hn₀_G₀ : (n₀ : D.points (LaurentSeries k)) ∈ chevalleyAffineConnected k D :=
    chevalleyAffineWeylSubgroup_le_affineConnected k D
      ⟨n₀, by simp only [SetLike.mem_coe, Subgroup.mem_comap, hn₀, Subgroup.inv_mem_iff]; exact hg,
        rfl⟩
  let n_ω : D.weylSubgroup (LaurentSeries k) :=
    n₀⁻¹ * ⟨D.torusPoints _ s, D.torusPoints_mem_weylSubgroup _ s⟩
  have hnω_Ω : (n_ω : D.points (LaurentSeries k)) ∈ chevalleyKottwitzComplement k D := by
    refine ⟨n_ω, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    dsimp only [n_ω]
    rw [map_mul, map_inv, hn₀, inv_inv]
    exact hgf
  have hmul : D.torusPoints (LaurentSeries k) s = (n₀ : D.points (LaurentSeries k)) *
      (n_ω : D.points (LaurentSeries k)) := by
    dsimp only [n_ω]; simp
  rw [hmul]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn₀_G₀) (Subgroup.mem_sup_right hnω_Ω)

/-- Exact membership criterion for torus points in `G₀`: `D.torusPoints K s ∈ G₀` iff the
valuation vector of `s` lies in `Q^∨ = range (weightBasisMatrix D)`. -/
theorem torusPoints_mem_chevalleyAffineConnected_iff (D : t.ChevalleyDatum ht)
    (s : Fin t.rank → (LaurentSeries k)ˣ) :
    D.torusPoints (LaurentSeries k) s ∈ chevalleyAffineConnected k D ↔
      Multiplicative.toAdd (torusValVec k s) ∈
        LinearMap.range (weightBasisMatrix D).mulVecLin := by
  constructor
  · intro hs
    have hnorm : (chevalleyElemPoints D (LaurentSeries k)).Normal :=
      chevalleyElemPoints_normal D (LaurentSeries k)
    rw [chevalleyAffineConnected_def, ← SetLike.mem_coe,
      Subgroup.coe_mul_of_right_le_normalizer_left _ _ (by
        rw [Subgroup.normalizer_eq_top_iff.mpr hnorm]; exact le_top)] at hs
    obtain ⟨g, hg, t₀, ht₀, hEq⟩ := hs
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := ht₀
    rw [powerSeriesPointsMap_torusPoints] at hEq
    let s₀ : Fin t.rank → (LaurentSeries k)ˣ :=
      fun r => Units.map (HahnSeries.ofPowerSeries ℤ k : PowerSeries k →* LaurentSeries k) (v r)
    have hg_eq : g = D.torusPoints (LaurentSeries k) (s * s₀⁻¹) := by
      rw [map_mul, map_inv]
      exact eq_mul_inv_of_mul_eq hEq
    obtain ⟨u₁, u₂, l, t_sc, hu₁, hu₂, ht_sc, hbru⟩ :=
      (mem_chevalleyElemPoints_iff_exists_scBruhat D (LaurentSeries k) g).mp hg
    have hwl_B : weylWordElem D (LaurentSeries k) l ∈ D.borelSubgroup (LaurentSeries k) := by
      have hsc_B : t_sc ∈ D.borelSubgroup (LaurentSeries k) :=
        D.range_torusPoints_le_borelSubgroup _
          (chevalleyScTorusPoints_le_range_torusPoints D _ ht_sc)
      have hg_B : g ∈ D.borelSubgroup (LaurentSeries k) := by
        rw [hg_eq]; exact D.range_torusPoints_le_borelSubgroup _ ⟨_, rfl⟩
      have hrew : weylWordElem D (LaurentSeries k) l = u₁⁻¹ * g * u₂⁻¹ * t_sc⁻¹ := by
        rw [hbru]; group
      rw [hrew]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (D.positivePoints_le_borelSubgroup _ (Subgroup.inv_mem _ hu₁)) hg_B)
        (D.positivePoints_le_borelSubgroup _ (Subgroup.inv_mem _ hu₂)))
        (Subgroup.inv_mem _ hsc_B)
    have hwl_one : t.geckWeylWordProd ht l = 1 :=
      weylWordElem_eq_one_of_mem_borelSubgroup D (LaurentSeries k) hwl_B
    obtain ⟨u_int, hu_int⟩ := weylWordElem_mem_torusPoints_int_of_eq_one D hwl_one
    let s_int : Fin t.rank → (LaurentSeries k)ˣ :=
      fun r => Units.map (Int.castRingHom (LaurentSeries k)).toMonoidHom (u_int r)
    have hwl_tor : weylWordElem D (LaurentSeries k) l =
        D.torusPoints (LaurentSeries k) s_int := by
      apply Subtype.ext
      rw [← map_weylWordElem D (Int.castRingHom (LaurentSeries k)) l, ← hu_int]
      exact map_torusPoints_eq D (Int.castRingHom (LaurentSeries k)) u_int
    obtain ⟨s_sc, hs_sc⟩ := chevalleyScTorusPoints_le_range_torusPoints D _ ht_sc
    have hdiag_eq : D.torusPoints (LaurentSeries k) (s * s₀⁻¹) =
        D.torusPoints (LaurentSeries k) (s_int * s_sc) := by
      have hmid : u₁ * (D.torusPoints (LaurentSeries k) (s_int * s_sc) * u₂ *
          (D.torusPoints (LaurentSeries k) (s_int * s_sc))⁻¹) =
          D.torusPoints (LaurentSeries k) (s * s₀⁻¹) *
            (D.torusPoints (LaurentSeries k) (s_int * s_sc))⁻¹ := by
        rw [← hg_eq, hbru, hwl_tor, ← hs_sc, map_mul]; group
      have hpos_mem : u₁ * (D.torusPoints (LaurentSeries k) (s_int * s_sc) * u₂ *
          (D.torusPoints (LaurentSeries k) (s_int * s_sc))⁻¹) ∈
          D.positivePoints (LaurentSeries k) :=
        Subgroup.mul_mem _ hu₁
          ((Subgroup.mem_normalizer_iff.mp
            (D.range_torusPoints_le_normalizer_positivePoints _ ⟨_, rfl⟩) u₂).mp hu₂)
      have h1 : D.torusPoints (LaurentSeries k) (s * s₀⁻¹) *
          (D.torusPoints (LaurentSeries k) (s_int * s_sc))⁻¹ = 1 := by
        apply Subtype.ext; apply Units.ext
        refine Matrix.ext fun i j => ?_
        have htri := blockUnitriangular_positivePoints D (LaurentSeries k) hpos_mem
        rw [hmid] at htri
        rw [← map_inv, ← map_mul, D.coe_torusPoints,
          UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe,
          Matrix.diagonal_apply]
        split_ifs with hij
        · subst hij
          have hd := htri.apply_of_eq (rfl : chevalleyWeightRank D i = chevalleyWeightRank D i)
          simpa [← map_inv, ← map_mul, D.coe_torusPoints,
            UniversalEnvelopingAlgebra.kostantTorusMatrix_apply, TauCeti.diagGL_coe] using hd
        · simp [Matrix.one_apply_ne hij]
      exact mul_inv_eq_one.mp h1
    have hs_eq : s * s₀⁻¹ = s_int * s_sc := chevalley_torusPoints_injective D _ hdiag_eq
    have hval_s₀ : Multiplicative.toAdd (torusValVec k s₀) = 0 := by
      ext r; exact order_ofPowerSeries_unit k (v r)
    have hval_int : Multiplicative.toAdd (torusValVec k s_int) = 0 := by
      ext r
      exact (torusPoints_mem_integralTorus_iff k D s_int).mp
        (torusPoints_int_mem_integralTorus k D u_int) r
    have hval_eq : Multiplicative.toAdd (torusValVec k s) =
        Multiplicative.toAdd (torusValVec k s_sc) := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (torusValVec k x)) hs_eq
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hval_s₀, hval_int, neg_zero, add_zero,
        zero_add] at h1
      exact h1
    rw [hval_eq]
    have hsc_val : ∀ x ∈ chevalleyScTorusPoints D (LaurentSeries k),
        ∀ s' : Fin t.rank → (LaurentSeries k)ˣ, D.torusPoints _ s' = x →
        Multiplicative.toAdd (torusValVec k s') ∈
          LinearMap.range (weightBasisMatrix D).mulVecLin := by
      intro x hx
      rw [chevalleyScTorusPoints_def] at hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hy
        intro s' hs'
        rw [D.simpleCorootPoints_eq_torusPoints] at hs'
        have hEq' := chevalley_torusPoints_injective D _ hs'
        subst hEq'
        refine ⟨Pi.single i (a : LaurentSeries k).order, ?_⟩
        ext r
        simp only [torusValVec_apply, D.simpleCorootParameter_apply, Units.val_zpow_eq_zpow_val,
          laurent_order_zpow, Matrix.mulVecLin_apply, weightBasisMatrix_apply, Matrix.mulVec,
          dotProduct, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true, mul_comm]
      | one =>
        intro s' hs'
        have hEq' := chevalley_torusPoints_injective D _ (hs'.trans (map_one _).symm)
        subst hEq'
        simp
      | mul x y hx hy ihx ihy =>
        intro s' hs'
        rw [← chevalleyScTorusPoints_def] at hx hy
        obtain ⟨sx, hsx⟩ := chevalleyScTorusPoints_le_range_torusPoints D _ hx
        obtain ⟨sy, hsy⟩ := chevalleyScTorusPoints_le_range_torusPoints D _ hy
        have hEq' : s' = sx * sy :=
          chevalley_torusPoints_injective D _ (by rw [hs', map_mul, hsx, hsy])
        subst hEq'
        rw [map_mul, toAdd_mul]
        exact Submodule.add_mem _ (ihx sx hsx) (ihy sy hsy)
      | inv x hx ihx =>
        intro s' hs'
        rw [← chevalleyScTorusPoints_def] at hx
        obtain ⟨sx, hsx⟩ := chevalleyScTorusPoints_le_range_torusPoints D _ hx
        have hEq' : s' = sx⁻¹ :=
          chevalley_torusPoints_injective D _ (by rw [hs', map_inv, hsx])
        subst hEq'
        rw [map_inv, toAdd_inv]
        exact Submodule.neg_mem _ (ihx sx hsx)
    exact hsc_val t_sc ht_sc s_sc hs_sc
  · intro hv
    have haff : affineWeylProj k D ⟨D.torusPoints _ s, D.torusPoints_mem_weylSubgroup _ s⟩ ∈
        (t.rationalRootSystem ht).affineWeylGroup := by
      rw [affineWeylProj_torusPoints, RootPairing.constVAdd_mem_affineWeylGroup_iff,
        Submodule.neg_mem_iff, cocharRat_mem_corootSpan_iff]
      exact hv
    exact chevalleyAffineWeylSubgroup_le_affineConnected k D ⟨_, haff, rfl⟩

/-- **Kottwitz component isomorphism**: `D.points (LaurentSeries k) ⧸ G₀ ≃*
Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)`. -/
theorem kottwitzQuotientEquiv (D : t.ChevalleyDatum ht) :
    let _ : (chevalleyAffineConnected k D).Normal := chevalleyAffineConnected_normal k D
    Nonempty ((D.points (LaurentSeries k) ⧸ chevalleyAffineConnected k D) ≃*
      Multiplicative ((Fin t.rank → ℤ) ⧸ D.weightLattice)) := by
  let _ : (chevalleyAffineConnected k D).Normal := chevalleyAffineConnected_normal k D
  let G₀ := chevalleyAffineConnected k D
  let LB := (LinearMap.range (weightBasisMatrix D).mulVecLin).toAddSubgroup
  let LBT := (LinearMap.range (weightBasisMatrix D)ᵀ.mulVecLin).toAddSubgroup
  let φT : (Fin t.rank → (LaurentSeries k)ˣ) →* (D.points (LaurentSeries k) ⧸ G₀) :=
    (QuotientGroup.mk' G₀).comp (D.torusPoints (LaurentSeries k))
  have hφT_surj : Function.Surjective φT := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hg : g ∈ chevalleyElemPoints D (LaurentSeries k) ⊔
          (D.torusPoints (LaurentSeries k)).range := by
        rw [chevalleyElemPoints_sup_torusPoints_eq_gen, chevalleyGenPoints_eq_top]; trivial
      have hnorm := chevalleyElemPoints_normal D (LaurentSeries k)
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ (by
        rw [Subgroup.normalizer_eq_top_iff.mpr hnorm]; exact le_top)] at hg
      obtain ⟨e, he, _, ⟨s, rfl⟩, rfl⟩ := hg
      refine ⟨s, ?_⟩
      dsimp only [φT, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
      rw [QuotientGroup.eq]
      have hrew : (D.torusPoints (LaurentSeries k) s)⁻¹ *
            (e * D.torusPoints (LaurentSeries k) s) =
          (D.torusPoints (LaurentSeries k) s)⁻¹ * e *
            D.torusPoints (LaurentSeries k) s := by group
      rw [hrew]
      exact Subgroup.mem_sup_left
        (by simpa using hnorm.conj_mem e he (D.torusPoints (LaurentSeries k) s)⁻¹)
  let ψT : (Fin t.rank → (LaurentSeries k)ˣ) →*
      Multiplicative ((Fin t.rank → ℤ) ⧸ LB) :=
    (AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' LB)).comp (torusValVec k)
  have hψT_surj : Function.Surjective ψT := by
    intro y
    obtain ⟨v, hv⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd y)
    refine ⟨fun r => laurentUniformizer k ^ (v r), ?_⟩
    apply Multiplicative.toAdd.injective
    have hord : Multiplicative.toAdd
        (torusValVec k (fun r => laurentUniformizer k ^ (v r))) = v := by
      ext r; exact order_laurentUniformizer_zpow k (v r)
    simpa [ψT, hord] using hv
  have hker_eq : φT.ker = ψT.ker := by
    ext s
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    change (QuotientGroup.mk (D.torusPoints (LaurentSeries k) s) :
        D.points (LaurentSeries k) ⧸ G₀) = 1 ↔
      Multiplicative.ofAdd
        (QuotientAddGroup.mk (Multiplicative.toAdd (torusValVec k s)) :
          (Fin t.rank → ℤ) ⧸ LB) = 1
    rw [QuotientGroup.eq_one_iff, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]
    exact torusPoints_mem_chevalleyAffineConnected_iff k D s
  let e1 : (D.points (LaurentSeries k) ⧸ G₀) ≃*
      Multiplicative ((Fin t.rank → ℤ) ⧸ LB) :=
    (QuotientGroup.quotientKerEquivOfSurjective φT hφT_surj).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker_eq).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψT hψT_surj))
  obtain ⟨e2⟩ :=
    nonempty_coker_transpose_equiv (weightBasisMatrix D) (weightBasisMatrix_det_ne_zero D)
  have hLBT_eq : LBT = D.weightLattice.toAddSubgroup :=
    congrArg Submodule.toAddSubgroup (range_transpose_weightBasisMatrix_eq_weightLattice D)
  let e3 : ((Fin t.rank → ℤ) ⧸ LBT) ≃+ ((Fin t.rank → ℤ) ⧸ D.weightLattice) :=
    QuotientAddGroup.quotientAddEquivOfEq hLBT_eq
  exact ⟨e1.trans (AddEquiv.toMultiplicative (e2.trans e3))⟩

end AffineWeylAndKottwitz

end AlgebraicGeometry.Parahoric
