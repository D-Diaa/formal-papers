module

public import PaperLib.Topology.Surface.KleinBottle.Basic
public import TauCeti.Topology.Constructions.DoubleAlong.Basic

import TauCeti.Topology.Homeomorph.Semiconj

/-!
# The Closed Möbius Band and Its Schottky Double

This module constructs the closed Möbius band (`TauCeti.ClosedMoebiusBand`) as the mapping torus of
reflection on `[-1, 1]`, establishes its homotopy equivalence with `UnitAddCircle`, identifies its
connected compact boundary circle, and proves that its canonical Schottky double
(`TauCeti.DoubleAlong`) along the boundary is sheet-equivariantly homeomorphic to
`TauCeti.KleinBottle`.

## Main declarations

* `TauCeti.moebiusInterval`, `TauCeti.moebiusReflectHomeomorph`, `TauCeti.ClosedMoebiusBand`,
  `TauCeti.ClosedMoebiusBand.instSecondCountableTopology`, `TauCeti.ClosedMoebiusBand.corePoint`,
  `TauCeti.ClosedMoebiusBand.coreSection`, `TauCeti.ClosedMoebiusBand.circleHomotopyEquiv`:
  closed Möbius band and its homotopy equivalence with `UnitAddCircle`.
* `TauCeti.ClosedMoebiusBand.boundary`, `TauCeti.ClosedMoebiusBand.isClosed_boundary`,
  `TauCeti.ClosedMoebiusBand.topEndpoint`, `TauCeti.ClosedMoebiusBand.boundaryHomeomorph`,
  `TauCeti.ClosedMoebiusBand.instCompactSpaceBoundary`,
  `TauCeti.ClosedMoebiusBand.instConnectedSpaceBoundary`: connected compact boundary circle of
  `ClosedMoebiusBand`.
* `TauCeti.ClosedMoebiusBand.SchottkyDouble`, `TauCeti.ClosedMoebiusBand.rightSemicircle`,
  `TauCeti.ClosedMoebiusBand.leftSemicircle`,
  `TauCeti.ClosedMoebiusBand.doubleHomeomorphKleinBottle`,
  `TauCeti.ClosedMoebiusBand.doubleHomeomorphKleinBottle_inl_mk`,
  `TauCeti.ClosedMoebiusBand.doubleHomeomorphKleinBottle_inr_mk`,
  `TauCeti.ClosedMoebiusBand.doubleHomeomorphKleinBottle_swap`: canonical `TauCeti.DoubleAlong`
  pushout double of `ClosedMoebiusBand` along `boundary` and its sheet-equivariant homeomorphism
  with `KleinBottle`.
-/

public section

noncomputable section

open Function Set Topology
open scoped unitInterval ContinuousMap PaperLib.MappingTorus

namespace TauCeti

/-- The compact interval `[-1, 1] ⊆ ℝ` serving as the fiber of the closed Möbius band. -/
abbrev moebiusInterval : Type :=
  Icc (-1 : ℝ) 1

/-- The compact interval `[-1, 1]` is path-connected. -/
instance instPathConnectedSpaceMoebiusInterval : PathConnectedSpace moebiusInterval :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (-1 : ℝ) 1).isPathConnected ⟨0, by norm_num, by norm_num⟩)

/-- The reflection homeomorphism `ρ : [-1, 1] ≃ₜ [-1, 1]` sending `y ↦ -y`. -/
def moebiusReflectHomeomorph : moebiusInterval ≃ₜ moebiusInterval where
  toFun y := ⟨-(y : ℝ), by constructor <;> linarith [y.2.1, y.2.2]⟩
  invFun y := ⟨-(y : ℝ), by constructor <;> linarith [y.2.1, y.2.2]⟩
  left_inv y := Subtype.ext (neg_neg _)
  right_inv y := Subtype.ext (neg_neg _)
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk fun y ↦ by
    change -(y : ℝ) ∈ Icc (-1 : ℝ) 1; constructor <;> linarith [y.2.1, y.2.2]
  continuous_invFun := (continuous_subtype_val.neg).subtype_mk fun y ↦ by
    change -(y : ℝ) ∈ Icc (-1 : ℝ) 1; constructor <;> linarith [y.2.1, y.2.2]

/-- `moebiusReflectHomeomorph` negates the underlying real coordinate in `[-1, 1]`. -/
@[simp, grind =] theorem coe_moebiusReflectHomeomorph (y : moebiusInterval) :
    (moebiusReflectHomeomorph y : ℝ) = -(y : ℝ) := by
  change (⟨-(y : ℝ), _⟩ : moebiusInterval).1 = -(y : ℝ); rfl

/-- `moebiusReflectHomeomorph` is its own inverse homeomorphism. -/
@[simp, grind =] theorem moebiusReflectHomeomorph_symm :
    moebiusReflectHomeomorph.symm = moebiusReflectHomeomorph := by ext y; rfl

/-- The group inverse of `moebiusReflectHomeomorph` is itself. -/
@[simp, grind =] theorem moebiusReflectHomeomorph_inv :
    moebiusReflectHomeomorph⁻¹ = moebiusReflectHomeomorph := by ext y; rfl

/-- The *closed Möbius band* `B := M_ρ`, defined as the mapping torus of the reflection
homeomorphism `moebiusReflectHomeomorph` on `[-1, 1]`. -/
abbrev ClosedMoebiusBand : Type :=
  MappingTorus moebiusReflectHomeomorph

namespace ClosedMoebiusBand

/-- `ClosedMoebiusBand` is second-countable, as an open quotient of `[-1, 1] × ℝ`. -/
instance instSecondCountableTopology : SecondCountableTopology ClosedMoebiusBand :=
  (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (MappingTorus.isOpenMap_mk _)
    ((MappingTorus.isOpenMap_mk _).isQuotientMap (MappingTorus.continuous_mk _)
      (MappingTorus.mk_surjective _))).secondCountableTopology

private lemma moebiusReflect_zpow_val (n : ℤ) (y : moebiusInterval) :
    (((moebiusReflectHomeomorph ^ n) y : moebiusInterval) : ℝ) = (-1 : ℝ) ^ n * (y : ℝ) := by
  induction n using Int.induction_on generalizing y with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ih, coe_moebiusReflectHomeomorph,
      zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]; ring
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add moebiusReflectHomeomorph, zpow_neg_one,
      moebiusReflectHomeomorph_inv, Homeomorph.mul_apply, ih, coe_moebiusReflectHomeomorph,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_neg_one]; ring

/-- The midpoint `0 ∈ [-1, 1]` fixed by `moebiusReflectHomeomorph`. -/
def corePoint : moebiusInterval :=
  ⟨0, by norm_num, by norm_num⟩

/-- The underlying real value of `corePoint` is `0`. -/
@[simp, grind =] theorem coe_corePoint : (corePoint : ℝ) = 0 := by
  change (⟨0, _⟩ : moebiusInterval).1 = 0; rfl

private lemma coreSection_respects (t s : ℝ)
    (hts : QuotientAddGroup.leftRel (AddSubgroup.zmultiples (1 : ℝ)) t s) :
    MappingTorus.mk moebiusReflectHomeomorph corePoint t =
      MappingTorus.mk moebiusReflectHomeomorph corePoint s := by
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hts)
  have hst : s = t + (n : ℝ) := by
    have hn' : (n : ℝ) * 1 = -t + s := by simpa [zsmul_eq_mul] using hn
    linarith
  have hfix : (moebiusReflectHomeomorph ^ n) corePoint = corePoint := by
    apply Subtype.ext; rw [moebiusReflect_zpow_val, coe_corePoint, mul_zero]
  calc
    MappingTorus.mk moebiusReflectHomeomorph corePoint t
      = MappingTorus.mk moebiusReflectHomeomorph
          ((moebiusReflectHomeomorph ^ n) corePoint) (t + n) :=
          (MappingTorus.mk_vadd _ n corePoint t).symm
    _ = MappingTorus.mk moebiusReflectHomeomorph corePoint s := by rw [hfix, ← hst]

/-- The core circle section `σ : UnitAddCircle → ClosedMoebiusBand` sending `[t] ↦ [0, t]_ρ`. -/
def coreSection : C(UnitAddCircle, ClosedMoebiusBand) where
  toFun θ := Quotient.liftOn' θ
    (fun t : ℝ ↦ MappingTorus.mk moebiusReflectHomeomorph corePoint t) coreSection_respects
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr
    ((MappingTorus.continuous_mk _).comp (continuous_const.prodMk continuous_id))

/-- `ClosedMoebiusBand.coreSection` maps `[t]` to `[0, t]_ρ`. -/
@[simp, grind =] theorem coreSection_coe (t : ℝ) :
    coreSection (t : UnitAddCircle) = MappingTorus.mk moebiusReflectHomeomorph corePoint t := by
  change Quotient.liftOn' (t : UnitAddCircle) _ coreSection_respects = _; rfl

private lemma scaleMoebius_mem (u : I) (y : moebiusInterval) :
    (u : ℝ) * (y : ℝ) ∈ Icc (-1 : ℝ) 1 := by
  constructor <;> nlinarith [y.2.1, y.2.2, u.2.1, u.2.2]

private def scaleHomotopyFun (u : I) : ClosedMoebiusBand → ClosedMoebiusBand :=
  MappingTorus.lift moebiusReflectHomeomorph
    (fun q ↦ MappingTorus.mk moebiusReflectHomeomorph
      ⟨(u : ℝ) * (q.1 : ℝ), scaleMoebius_mem u q.1⟩ q.2)
    fun n y t ↦ by
      have h1 : (⟨(u : ℝ) * (((moebiusReflectHomeomorph ^ n) y : moebiusInterval) : ℝ),
          scaleMoebius_mem u ((moebiusReflectHomeomorph ^ n) y)⟩ : moebiusInterval) =
        (moebiusReflectHomeomorph ^ n) ⟨(u : ℝ) * (y : ℝ), scaleMoebius_mem u y⟩ := by
        apply Subtype.ext
        change (u : ℝ) * (((moebiusReflectHomeomorph ^ n) y : moebiusInterval) : ℝ) =
          (((moebiusReflectHomeomorph ^ n)
            ⟨(u : ℝ) * (y : ℝ), scaleMoebius_mem u y⟩ : moebiusInterval) : ℝ)
        rw [moebiusReflect_zpow_val, moebiusReflect_zpow_val]
        dsimp only; ring
      rw [h1, MappingTorus.mk_vadd]

/-- Homotopy equivalence `ClosedMoebiusBand ≃ₕ UnitAddCircle` with forward map
`MappingTorus.proj moebiusReflectHomeomorph` and homotopy inverse `coreSection`. -/
def circleHomotopyEquiv : ClosedMoebiusBand ≃ₕ UnitAddCircle where
  toFun := ⟨MappingTorus.proj moebiusReflectHomeomorph,
    MappingTorus.continuous_proj moebiusReflectHomeomorph⟩
  invFun := coreSection
  left_inv := ⟨
    { toFun p := scaleHomotopyFun p.1 p.2
      continuous_toFun := by
        have hq : IsOpenQuotientMap
            (Prod.map (id : I → I)
              (fun q : moebiusInterval × ℝ ↦ MappingTorus.mk moebiusReflectHomeomorph q.1 q.2)) :=
          IsOpenQuotientMap.id.prodMap
            ⟨MappingTorus.mk_surjective _, MappingTorus.continuous_mk _,
              MappingTorus.isOpenMap_mk _⟩
        rw [hq.isQuotientMap.continuous_iff]
        have hmul : Continuous (fun p : I × (moebiusInterval × ℝ) ↦ (p.1 : ℝ) * (p.2.1 : ℝ)) :=
          (continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
        have hsub : Continuous (fun p : I × (moebiusInterval × ℝ) ↦
            (⟨(p.1 : ℝ) * (p.2.1 : ℝ), scaleMoebius_mem p.1 p.2.1⟩ : moebiusInterval)) :=
          hmul.subtype_mk fun p ↦ scaleMoebius_mem p.1 p.2.1
        refine ((MappingTorus.continuous_mk moebiusReflectHomeomorph).comp
          (hsub.prodMk (continuous_snd.comp continuous_snd))).congr fun ⟨u, y, t⟩ ↦ ?_
        dsimp only [Function.comp_apply, Prod.map_apply, id_eq, scaleHomotopyFun]
        rw [MappingTorus.lift_mk]
      map_zero_left z := by
        obtain ⟨⟨y, t⟩, hz⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z
        rw [← hz]
        dsimp only [scaleHomotopyFun, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [MappingTorus.lift_mk, MappingTorus.proj_mk, coreSection_coe]
        congr 1
        exact Subtype.ext (by simp)
      map_one_left z := by
        obtain ⟨⟨y, t⟩, hz⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z
        rw [← hz]
        dsimp only [scaleHomotopyFun, ContinuousMap.id_apply]
        rw [MappingTorus.lift_mk]
        congr 1
        exact Subtype.ext (by simp) }⟩
  right_inv := ⟨
    { toFun p := p.2
      continuous_toFun := continuous_snd
      map_zero_left θ := by
        obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
        dsimp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        rw [coreSection_coe, MappingTorus.proj_mk]
      map_one_left _ := rfl }⟩

/-- The forward map of `circleHomotopyEquiv` is the mapping-torus projection to `UnitAddCircle`. -/
@[simp, grind =] theorem circleHomotopyEquiv_apply (z : ClosedMoebiusBand) :
    circleHomotopyEquiv z = MappingTorus.proj moebiusReflectHomeomorph z := by
  change (⟨MappingTorus.proj moebiusReflectHomeomorph, _⟩ : C(ClosedMoebiusBand, UnitAddCircle)) z =
    _
  rfl

/-- The homotopy inverse of `circleHomotopyEquiv` is `coreSection`. -/
@[simp, grind =] theorem circleHomotopyEquiv_symm_apply (θ : UnitAddCircle) :
    circleHomotopyEquiv.symm θ = coreSection θ := by
  change circleHomotopyEquiv.invFun θ = coreSection θ
  rfl

/-! ### Boundary Circle of the Closed Möbius Band -/

/-- The boundary circle `∂B = {[y, t]_ρ ∈ B : y = 1 ∨ y = -1}` of `ClosedMoebiusBand`. -/
def boundary : Set ClosedMoebiusBand :=
  {z | ∃ (y : moebiusInterval) (t : ℝ),
    z = MappingTorus.mk moebiusReflectHomeomorph y t ∧ ((y : ℝ) = 1 ∨ (y : ℝ) = -1)}

/-- Definitional unfolding of `ClosedMoebiusBand.boundary`. -/
theorem boundary_def :
    boundary =
      {z | ∃ (y : moebiusInterval) (t : ℝ),
        z = MappingTorus.mk moebiusReflectHomeomorph y t ∧ ((y : ℝ) = 1 ∨ (y : ℝ) = -1)} := by
  ext z; rfl

/-- Membership in `ClosedMoebiusBand.boundary` via cylinder representatives. -/
theorem mem_boundary_iff {z : ClosedMoebiusBand} :
    z ∈ boundary ↔
      ∃ (y : moebiusInterval) (t : ℝ),
        z = MappingTorus.mk moebiusReflectHomeomorph y t ∧ ((y : ℝ) = 1 ∨ (y : ℝ) = -1) := by
  rw [boundary_def]; rfl

/-- A cylinder class `[y, t]_ρ` belongs to `ClosedMoebiusBand.boundary` if and only if `y = 1` or
`y = -1`. -/
@[simp, grind =] theorem mk_mem_boundary_iff (y : moebiusInterval) (t : ℝ) :
    MappingTorus.mk moebiusReflectHomeomorph y t ∈ boundary ↔
      (y : ℝ) = 1 ∨ (y : ℝ) = -1 := by
  refine ⟨?_, fun h ↦ mem_boundary_iff.mpr ⟨y, t, rfl, h⟩⟩
  intro hmem
  obtain ⟨y', t', heq, hy'⟩ := mem_boundary_iff.mp hmem
  obtain ⟨n, hn, -⟩ := (MappingTorus.mk_eq_iff moebiusReflectHomeomorph).mp heq
  have hval : (y : ℝ) = (-1 : ℝ) ^ n * (y' : ℝ) := by rw [← hn]; exact moebiusReflect_zpow_val n y'
  have hsq : (y : ℝ) ^ 2 = 1 := by
    rw [hval, mul_pow]
    have hneg1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [show m + m = 2 * m by omega, zpow_mul]; norm_num
      · rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul, zpow_one]; norm_num
    rw [hneg1, one_mul]
    rcases hy' with h1 | h1 <;> rw [h1] <;> norm_num
  exact sq_eq_one_iff.mp hsq

/-- `ClosedMoebiusBand.boundary` is closed in `ClosedMoebiusBand`. -/
theorem isClosed_boundary : IsClosed boundary := by
  let q : moebiusInterval × ℝ → ClosedMoebiusBand :=
    fun p ↦ MappingTorus.mk moebiusReflectHomeomorph p.1 p.2
  have hq : IsQuotientMap q :=
    (MappingTorus.isOpenMap_mk _).isQuotientMap (MappingTorus.continuous_mk _)
      (MappingTorus.mk_surjective _)
  rw [← hq.isClosed_preimage]
  have hpre : q ⁻¹' boundary =
      {p : moebiusInterval × ℝ | (p.1 : ℝ) = 1 ∨ (p.1 : ℝ) = -1} := by
    ext ⟨y, t⟩; exact mk_mem_boundary_iff y t
  rw [hpre]
  exact (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).union
    (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const)

/-- The upper endpoint `1 ∈ [-1, 1]`. -/
def topEndpoint : moebiusInterval :=
  ⟨1, by norm_num, by norm_num⟩

/-- The underlying real value of `topEndpoint` is `1`. -/
@[simp, grind =] theorem coe_topEndpoint : (topEndpoint : ℝ) = 1 := by
  change (⟨1, _⟩ : moebiusInterval).1 = 1; rfl

private def boundaryMap : C(UnitAddCircle, boundary) where
  toFun θ := Quotient.liftOn' θ
    (fun s : ℝ ↦ ⟨MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * s),
      (mk_mem_boundary_iff topEndpoint (2 * s)).mpr (Or.inl coe_topEndpoint)⟩)
    fun s₁ s₂ hs ↦ by
      apply Subtype.ext
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hs)
      have hs₂ : 2 * s₂ = 2 * s₁ + ((2 * n : ℤ) : ℝ) := by
        have hn' : (n : ℝ) * 1 = -s₁ + s₂ := by simpa [zsmul_eq_mul] using hn
        push_cast; linarith
      have hfix : (moebiusReflectHomeomorph ^ (2 * n)) topEndpoint = topEndpoint := by
        apply Subtype.ext; rw [moebiusReflect_zpow_val, zpow_mul, coe_topEndpoint]; norm_num
      calc
        MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * s₁)
          = MappingTorus.mk moebiusReflectHomeomorph
              ((moebiusReflectHomeomorph ^ (2 * n)) topEndpoint) (2 * s₁ + (2 * n : ℤ)) :=
              (MappingTorus.mk_vadd _ (2 * n) topEndpoint (2 * s₁)).symm
        _ = MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * s₂) := by rw [hfix, ← hs₂]
  continuous_toFun := isQuotientMap_quotient_mk'.continuous_iff.mpr <|
    Continuous.subtype_mk
      ((MappingTorus.continuous_mk _).comp
        (continuous_const.prodMk (continuous_const.mul continuous_id))) _

private lemma boundaryMap_bijective : Bijective boundaryMap := by
  constructor
  · intro θ₁ θ₂ h
    obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
    obtain ⟨s₂, rfl⟩ := QuotientAddGroup.mk_surjective θ₂
    have heq : MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * s₁) =
        MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * s₂) := congrArg Subtype.val h
    obtain ⟨n, hn_y, hn_s⟩ := (MappingTorus.mk_eq_iff moebiusReflectHomeomorph).mp heq
    have hn_even : Even n := by
      have hval : (1 : ℝ) = (-1 : ℝ) ^ n * 1 := by
        have hv := congrArg Subtype.val hn_y.symm
        rwa [moebiusReflect_zpow_val, coe_topEndpoint] at hv
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m, rfl⟩
      · exfalso
        rw [zpow_add₀ (by norm_num), zpow_mul, zpow_one] at hval; norm_num at hval
    obtain ⟨m, rfl⟩ := hn_even
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, mul_one]; push_cast at hn_s ⊢; linarith
  · rintro ⟨z, hz⟩
    obtain ⟨y, t, rfl, hy⟩ := mem_boundary_iff.mp hz
    rcases hy with hy1 | hyn1
    · have hy_eq : y = topEndpoint := Subtype.ext (hy1.trans coe_topEndpoint.symm)
      refine ⟨((t / 2 : ℝ) : UnitAddCircle), Subtype.ext ?_⟩
      change MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * (t / 2)) =
        MappingTorus.mk moebiusReflectHomeomorph y t
      rw [hy_eq, show 2 * (t / 2) = t by ring]
    · have hy_eq : moebiusReflectHomeomorph y = topEndpoint := by
        apply Subtype.ext; rw [coe_moebiusReflectHomeomorph, hyn1, coe_topEndpoint]; norm_num
      refine ⟨(((t + 1) / 2 : ℝ) : UnitAddCircle), Subtype.ext ?_⟩
      change MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * ((t + 1) / 2)) =
        MappingTorus.mk moebiusReflectHomeomorph y t
      rw [show 2 * ((t + 1) / 2) = t + 1 by ring, ← hy_eq, MappingTorus.mk_apply_add_one]

/-- Homeomorphism `β : UnitAddCircle ≃ₜ ClosedMoebiusBand.boundary` sending `[s] ↦ [1, 2s]_ρ`. -/
def boundaryHomeomorph : UnitAddCircle ≃ₜ boundary :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective boundaryMap boundaryMap_bijective)
    boundaryMap.continuous

/-- `boundaryHomeomorph` maps `(s : UnitAddCircle)` to `[1, 2s]_ρ` in `ClosedMoebiusBand`. -/
@[simp, grind =] theorem coe_boundaryHomeomorph_coe (s : ℝ) :
    (boundaryHomeomorph (s : UnitAddCircle) : ClosedMoebiusBand) =
      MappingTorus.mk moebiusReflectHomeomorph topEndpoint (2 * s) := by
  change (boundaryMap (s : UnitAddCircle)).1 = _; rfl

/-- `ClosedMoebiusBand.boundary` is compact. -/
instance instCompactSpaceBoundary : CompactSpace boundary :=
  boundaryHomeomorph.compactSpace

/-- `ClosedMoebiusBand.boundary` is connected. -/
instance instConnectedSpaceBoundary : ConnectedSpace boundary :=
  boundaryHomeomorph.surjective.connectedSpace boundaryHomeomorph.continuous

/-! ### Schottky Double of the Closed Möbius Band and Homeomorphism with the Klein Bottle -/

/-- The *Schottky double* `B ∪_{∂B} B` of `ClosedMoebiusBand` glued along `boundary` by the
identity map, modeled on the canonical `TopCat` pushout `TauCeti.DoubleAlong boundary`. -/
abbrev SchottkyDouble : Type :=
  DoubleAlong boundary

/-- Right semicircle parametrization `f_+ : [-1, 1] → Circle` sending `y ↦ √(1 - y²) + i y`. -/
def rightSemicircle : C(moebiusInterval, Circle) :=
  ⟨fun y ↦ Circle.exp (Real.arcsin (y : ℝ)),
    Circle.exp.continuous.comp (Real.continuous_arcsin.comp continuous_subtype_val)⟩

/-- Left semicircle parametrization `f_- : [-1, 1] → Circle` sending `y ↦ -√(1 - y²) + i y`. -/
def leftSemicircle : C(moebiusInterval, Circle) :=
  ⟨fun y ↦ -(rightSemicircle y)⁻¹, (continuous_inv.neg).comp rightSemicircle.continuous⟩

/-- Complex coordinate formula for `rightSemicircle y`. -/
@[simp, grind =] theorem coe_rightSemicircle (y : moebiusInterval) :
    (rightSemicircle y : ℂ) =
      ((Real.sqrt (1 - (y : ℝ) ^ 2) : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I := by
  change (Circle.exp (Real.arcsin (y : ℝ)) : ℂ) = _
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_arcsin, Real.sin_arcsin y.2.1 y.2.2]

/-- Complex coordinate formula for `leftSemicircle y`. -/
@[simp, grind =] theorem coe_leftSemicircle (y : moebiusInterval) :
    (leftSemicircle y : ℂ) =
      (-(Real.sqrt (1 - (y : ℝ) ^ 2) : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I := by
  change ((-(rightSemicircle y)⁻¹ : Circle) : ℂ) = _
  rw [Circle.coe_neg, Circle.coe_inv_eq_conj, coe_rightSemicircle]
  simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I, mul_neg, neg_add_rev, neg_neg]
  ring

private lemma semiconj_rightSemicircle :
    Semiconj rightSemicircle moebiusReflectHomeomorph circleInvHomeomorph := fun y ↦ by
  apply Circle.ext
  rw [circleInvHomeomorph_apply, Circle.coe_inv_eq_conj, coe_rightSemicircle, coe_rightSemicircle,
    coe_moebiusReflectHomeomorph]
  simp

private lemma semiconj_leftSemicircle :
    Semiconj leftSemicircle moebiusReflectHomeomorph circleInvHomeomorph := fun y ↦ by
  apply Circle.ext
  rw [circleInvHomeomorph_apply, Circle.coe_inv_eq_conj, coe_leftSemicircle, coe_leftSemicircle,
    coe_moebiusReflectHomeomorph]
  simp

private def rightHalfKlein : C(ClosedMoebiusBand, KleinBottle) :=
  MappingTorus.map moebiusReflectHomeomorph circleInvHomeomorph
    rightSemicircle semiconj_rightSemicircle

private def leftHalfKlein : C(ClosedMoebiusBand, KleinBottle) :=
  MappingTorus.map moebiusReflectHomeomorph circleInvHomeomorph
    leftSemicircle semiconj_leftSemicircle

private lemma rightHalfKlein_eq_leftHalfKlein_of_mem_boundary
    {z : ClosedMoebiusBand} (hz : z ∈ boundary) :
    rightHalfKlein z = leftHalfKlein z := by
  obtain ⟨y, t, rfl, hy⟩ := mem_boundary_iff.mp hz
  change MappingTorus.map _ _ _ _ _ = MappingTorus.map _ _ _ _ _
  rw [MappingTorus.map_mk, MappingTorus.map_mk]
  congr 1; apply Circle.ext; rw [coe_rightSemicircle, coe_leftSemicircle]
  have hsq : 1 - (y : ℝ) ^ 2 = 0 := by rcases hy with h1 | h1 <;> rw [h1] <;> norm_num
  simp [hsq]

private def doubleToKlein : C(DoubleAlong boundary, KleinBottle) :=
  DoubleAlong.desc boundary rightHalfKlein leftHalfKlein
    fun b ↦ rightHalfKlein_eq_leftHalfKlein_of_mem_boundary b.2

private lemma doubleToKlein_bijective : Bijective doubleToKlein := by
  have key : ∀ (s₁ s₂ : Bool) (y₁ y₂ : moebiusInterval) (t₁ t₂ : ℝ),
      (if s₁ then rightHalfKlein else leftHalfKlein)
        (MappingTorus.mk moebiusReflectHomeomorph y₁ t₁) =
      (if s₂ then rightHalfKlein else leftHalfKlein)
        (MappingTorus.mk moebiusReflectHomeomorph y₂ t₂) →
      MappingTorus.mk moebiusReflectHomeomorph y₁ t₁ =
        MappingTorus.mk moebiusReflectHomeomorph y₂ t₂ ∧
        (s₁ = s₂ ∨ MappingTorus.mk moebiusReflectHomeomorph y₁ t₁ ∈ boundary) := by
    intro s₁ s₂ y₁ y₂ t₁ t₂ heq
    let f₁ := if s₁ then rightSemicircle else leftSemicircle
    let f₂ := if s₂ then rightSemicircle else leftSemicircle
    have hsem₂ : Semiconj f₂ moebiusReflectHomeomorph circleInvHomeomorph := by
      cases s₂; exacts [semiconj_leftSemicircle, semiconj_rightSemicircle]
    have hmk : MappingTorus.mk circleInvHomeomorph (f₁ y₁) t₁ =
        MappingTorus.mk circleInvHomeomorph (f₂ y₂) t₂ := by
      cases s₁ <;> cases s₂ <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, f₁, f₂, rightHalfKlein, leftHalfKlein,
           MappingTorus.map_mk] at heq ⊢;
         exact heq)
    obtain ⟨n, hn_z, hn_t⟩ := (MappingTorus.mk_eq_iff circleInvHomeomorph).mp hmk
    have hf₂_zpow : (circleInvHomeomorph ^ n) (f₂ y₂) = f₂ ((moebiusReflectHomeomorph ^ n) y₂) :=
      (hsem₂.homeomorph_zpow_right n y₂).symm
    rw [hf₂_zpow] at hn_z
    have him : ((f₂ ((moebiusReflectHomeomorph ^ n) y₂) : Circle) : ℂ).im =
        ((f₁ y₁ : Circle) : ℂ).im := congrArg Complex.im (congrArg Subtype.val hn_z)
    have him₁ : ((f₁ y₁ : Circle) : ℂ).im = (y₁ : ℝ) := by cases s₁ <;> simp [f₁]
    have him₂ : ((f₂ ((moebiusReflectHomeomorph ^ n) y₂) : Circle) : ℂ).im =
        (((moebiusReflectHomeomorph ^ n) y₂ : moebiusInterval) : ℝ) := by cases s₂ <;> simp [f₂]
    rw [him₁, him₂] at him
    have hy_eq : (moebiusReflectHomeomorph ^ n) y₂ = y₁ := Subtype.ext him
    refine ⟨(MappingTorus.mk_eq_iff moebiusReflectHomeomorph).mpr ⟨n, hy_eq, hn_t⟩, ?_⟩
    by_cases hs : s₁ = s₂
    · exact Or.inl hs
    · right
      rw [hy_eq] at hn_z
      have hre := congrArg Complex.re (congrArg Subtype.val hn_z)
      have hsqrt0 : Real.sqrt (1 - (y₁ : ℝ) ^ 2) = 0 := by
        cases s₁ <;> cases s₂
        · exact (hs rfl).elim
        · simp [f₁, f₂] at hre; linarith
        · simp [f₁, f₂] at hre; linarith
        · exact (hs rfl).elim
      have h0 : 1 - (y₁ : ℝ) ^ 2 = 0 :=
        (Real.sqrt_eq_zero (by nlinarith [y₁.2.1, y₁.2.2])).mp hsqrt0
      exact (mk_mem_boundary_iff y₁ t₁).mpr (sq_eq_one_iff.mp (by linarith))
  constructor
  · intro q₁ q₂ hq
    induction q₁ using DoubleAlong.induction_on boundary with
    | hl z₁ =>
      induction q₂ using DoubleAlong.induction_on boundary with
      | hl z₂ =>
        obtain ⟨⟨y₁, t₁⟩, hz₁⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₁
        obtain ⟨⟨y₂, t₂⟩, hz₂⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₂
        rw [← hz₁, ← hz₂] at hq ⊢
        simp only [doubleToKlein, DoubleAlong.desc_inl, DoubleAlong.inl_eq_inl_iff] at hq ⊢
        exact (key true true y₁ y₂ t₁ t₂ hq).1
      | hr z₂ =>
        obtain ⟨⟨y₁, t₁⟩, hz₁⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₁
        obtain ⟨⟨y₂, t₂⟩, hz₂⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₂
        rw [← hz₁, ← hz₂] at hq ⊢
        simp only [doubleToKlein, DoubleAlong.desc_inl, DoubleAlong.desc_inr,
          DoubleAlong.inl_eq_inr_iff] at hq ⊢
        exact ⟨(key true false y₁ y₂ t₁ t₂ hq).1,
          (key true false y₁ y₂ t₁ t₂ hq).2.resolve_left Bool.noConfusion⟩
    | hr z₁ =>
      induction q₂ using DoubleAlong.induction_on boundary with
      | hl z₂ =>
        obtain ⟨⟨y₁, t₁⟩, hz₁⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₁
        obtain ⟨⟨y₂, t₂⟩, hz₂⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₂
        rw [← hz₁, ← hz₂] at hq ⊢
        simp only [doubleToKlein, DoubleAlong.desc_inr, DoubleAlong.desc_inl,
          DoubleAlong.inr_eq_inl_iff] at hq ⊢
        exact ⟨(key false true y₁ y₂ t₁ t₂ hq).1,
          (key false true y₁ y₂ t₁ t₂ hq).2.resolve_left Bool.noConfusion⟩
      | hr z₂ =>
        obtain ⟨⟨y₁, t₁⟩, hz₁⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₁
        obtain ⟨⟨y₂, t₂⟩, hz₂⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z₂
        rw [← hz₁, ← hz₂] at hq ⊢
        simp only [doubleToKlein, DoubleAlong.desc_inr, DoubleAlong.inr_eq_inr_iff] at hq ⊢
        exact (key false false y₁ y₂ t₁ t₂ hq).1
  · intro w
    obtain ⟨⟨z, t⟩, hw⟩ := MappingTorus.mk_surjective circleInvHomeomorph w
    rw [← hw]; dsimp only
    have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have hns := Circle.normSq_coe z; rw [Complex.normSq_apply] at hns; nlinarith
    let y : moebiusInterval := ⟨(z : ℂ).im, by constructor <;> nlinarith⟩
    have habs_re : |(z : ℂ).re| = Real.sqrt (1 - (y : ℝ) ^ 2) := by
      rw [← (show (z : ℂ).re ^ 2 = 1 - (y : ℝ) ^ 2 by change _ = 1 - (z : ℂ).im ^ 2; linarith),
        Real.sqrt_sq_eq_abs]
    rcases le_total 0 (z : ℂ).re with hre | hre
    · refine ⟨DoubleAlong.inl boundary (MappingTorus.mk moebiusReflectHomeomorph y t), ?_⟩
      simp only [doubleToKlein, DoubleAlong.desc_inl, rightHalfKlein, MappingTorus.map_mk]
      congr 1; apply Circle.ext; apply Complex.ext
      · rw [coe_rightSemicircle]; simp [← habs_re, abs_of_nonneg hre]
      · rw [coe_rightSemicircle]; simp [y]
    · refine ⟨DoubleAlong.inr boundary (MappingTorus.mk moebiusReflectHomeomorph y t), ?_⟩
      simp only [doubleToKlein, DoubleAlong.desc_inr, leftHalfKlein, MappingTorus.map_mk]
      congr 1; apply Circle.ext; apply Complex.ext
      · rw [coe_leftSemicircle]; simp [← habs_re, abs_of_nonpos hre]
      · rw [coe_leftSemicircle]; simp [y]

/-- Explicit homeomorphism `DoubleAlong ClosedMoebiusBand.boundary ≃ₜ KleinBottle` gluing two
closed Möbius bands along their common boundary circle onto the Klein bottle. -/
def doubleHomeomorphKleinBottle : DoubleAlong boundary ≃ₜ KleinBottle :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective doubleToKlein doubleToKlein_bijective)
    doubleToKlein.continuous

/-- On the first Möbius sheet, `doubleHomeomorphKleinBottle` sends `[y, t]_ρ` to
`[√(1 - y²) + i y, t]_ι`. -/
@[simp, grind =] theorem doubleHomeomorphKleinBottle_inl_mk (y : moebiusInterval) (t : ℝ) :
    doubleHomeomorphKleinBottle
        (DoubleAlong.inl boundary (MappingTorus.mk moebiusReflectHomeomorph y t)) =
      MappingTorus.mk circleInvHomeomorph (rightSemicircle y) t := by
  change doubleToKlein
      (DoubleAlong.inl boundary (MappingTorus.mk moebiusReflectHomeomorph y t)) = _
  simp only [doubleToKlein, DoubleAlong.desc_inl, rightHalfKlein, MappingTorus.map_mk]

/-- On the second Möbius sheet, `doubleHomeomorphKleinBottle` sends `[y, t]_ρ` to
`[-√(1 - y²) + i y, t]_ι`. -/
@[simp, grind =] theorem doubleHomeomorphKleinBottle_inr_mk (y : moebiusInterval) (t : ℝ) :
    doubleHomeomorphKleinBottle
        (DoubleAlong.inr boundary (MappingTorus.mk moebiusReflectHomeomorph y t)) =
      MappingTorus.mk circleInvHomeomorph (leftSemicircle y) t := by
  change doubleToKlein
      (DoubleAlong.inr boundary (MappingTorus.mk moebiusReflectHomeomorph y t)) = _
  simp only [doubleToKlein, DoubleAlong.desc_inr, leftHalfKlein, MappingTorus.map_mk]

/-- `doubleHomeomorphKleinBottle` intertwines the sheet-exchange involution
`DoubleAlong.swap boundary` with `KleinBottle.horizontalReflect`. -/
@[simp, grind =] theorem doubleHomeomorphKleinBottle_swap (q : DoubleAlong boundary) :
    doubleHomeomorphKleinBottle (DoubleAlong.swap boundary q) =
      KleinBottle.horizontalReflect (doubleHomeomorphKleinBottle q) := by
  induction q using DoubleAlong.induction_on boundary with
  | hl z =>
    obtain ⟨⟨y, t⟩, hz⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z
    rw [← hz, DoubleAlong.swap_inl, doubleHomeomorphKleinBottle_inr_mk,
      doubleHomeomorphKleinBottle_inl_mk, KleinBottle.horizontalReflect_apply_mk]
    rfl
  | hr z =>
    obtain ⟨⟨y, t⟩, hz⟩ := MappingTorus.mk_surjective moebiusReflectHomeomorph z
    rw [← hz, DoubleAlong.swap_inr, doubleHomeomorphKleinBottle_inl_mk,
      doubleHomeomorphKleinBottle_inr_mk, KleinBottle.horizontalReflect_apply_mk]
    change MappingTorus.mk circleInvHomeomorph (rightSemicircle y) t =
      MappingTorus.mk circleInvHomeomorph (-(-(rightSemicircle y)⁻¹)⁻¹) t
    simp

end ClosedMoebiusBand

end TauCeti

end

end
