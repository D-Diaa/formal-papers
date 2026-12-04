/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw.LocalHasseInvariant
public import PaperLib.NumberTheory.Iwasawa.BeilinsonZeta.AdicTwistCarriers
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Cyclotomic
public import TauCeti.NumberTheory.LocalField.Unramified.ZHat
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Inflation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Rational and Adic Local Tate–Hasse Isomorphisms and Unramified Inflation Vanishing

Building on `LocalHasseInvariant`, this module passes from the integral local Tate–Hasse isomorphism
$\mathrm{inv}_F : H^2_{\mathrm{cont}}(G_F, \mathbb{Z}_p(1)) \xrightarrow{\sim}_{\mathbb{Z}_p}
\mathbb{Z}_p$ to rational $p$-adic and $\mathfrak{p}$-adic local Tate–Hasse isomorphisms over every
characteristic-zero nonarchimedean local field $F$, proves Sah's central-element vanishing theorem
on continuous degree-two cohomology, and deduces vanishing of unramified degree-two cohomology and
inflation $H^2_{\mathrm{cont}}(G_F / I_F, M^{I_F}) = 0$ away from residue characteristic $p$
(Serre, *Local Fields*, Ch. XIII–XIV, Neukirch, Schmidt, and Wingberg, *Cohomology of Number
Fields*, 2nd ed., Ch. VII, §1–§2, and Kato, *Astérisque* 295, 2004, §12–§14).

## Main declarations

* `PadicTateVector`, `PadicTateH2`, `integralToPadicTateH2`,
  `exists_pow_smul_eq_integralToPadicTateH2`, `localPadicHasseLinearEquiv`.
* `continuous_padicToAdicCompletion`, `AdicTateTwist`, `AdicTateCohomologyH2`,
  `localAdicHasseLinearEquiv`, `apply_localAdicHasseLinearEquiv`.
* `subsingleton_H2_of_central_smul_sub_one_isUnit`, `subsingleton_unramified_H2_padicTateVector`,
  `subsingleton_unramified_H2_adicTateTwist`, `explicitInfl2_inertiaSubgroup_adicTateTwist_eq_zero`,
  `padicLocalHasse_producers_distinct_nonzero`, `adicLocalHasse_producers_distinct_nonzero`.
-/

public section
noncomputable section

open IsDedekindDomain MulAction NumberField PaperLib.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist Polynomial TauCeti TauCeti.ContCohomology
  ValuativeRel
open scoped NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw

universe u

theorem continuous_coe_charPow_padic {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) :
    Continuous (fun g : G ↦ (((χ g ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])) :=
  let c1 : Continuous (fun u : ℤ_[p] ↦ (u : ℚ_[p])) := continuous_subtype_val
  let c2 : Continuous (fun u : ℤ_[p]ˣ ↦ (u : ℤ_[p])) := Units.continuous_val
  c1.comp (c2.comp ((continuous_zpow r).comp χ.continuous))

private lemma padicTateLine_val_nsmul {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (n : ℕ) (x : PadicTateLine χ r) :
    (n • x).val = n • x.val :=
  map_nsmul (PadicTateLine.toPadicIntLinearEquiv χ r) n x

/-! ### 1. Rational $p$-Adic Tate Vectors, Compact Denominator Clearing, and Local Isomorphism -/

section LocalPadicHasse

variable {p : ℕ} [hp : Fact p.Prime]

/-- Rational $p$-adic cyclotomic twist space $\mathbb{Q}_p(\chi^r)$ over `ℚ_[p]`. -/
@[scoped ext]
structure PadicTateVector {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Type where
  /-- Underlying rational $p$-adic coordinate in `ℚ_[p]`. -/
  val : ℚ_[p]

section PadicTateVector
variable {G : Type u} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
/-- Scoped additive commutative group structure on `PadicTateVector χ r`. -/
scoped instance instAddCommGroupPadicTateVector : AddCommGroup (PadicTateVector χ r) :=
  Equiv.addCommGroup ⟨PadicTateVector.val, PadicTateVector.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[scoped simp] theorem padicTateVector_val_zero : (0 : PadicTateVector χ r).val = 0 := rfl
@[scoped simp] theorem padicTateVector_val_add (x y : PadicTateVector χ r) :
    (x + y).val = x.val + y.val := rfl
@[scoped simp] theorem padicTateVector_val_neg (x : PadicTateVector χ r) :
    (-x).val = -x.val := rfl
@[scoped simp] theorem padicTateVector_val_sub (x y : PadicTateVector χ r) :
    (x - y).val = x.val - y.val := rfl
/-- Scoped `ℚ_[p]`-vector space structure on `PadicTateVector χ r`. -/
scoped instance instModulePadicPadicTateVector : Module ℚ_[p] (PadicTateVector χ r) :=
  AddEquiv.module ℚ_[p]
    ⟨⟨PadicTateVector.val, PadicTateVector.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[scoped simp] theorem padicTateVector_val_smul_padic (c : ℚ_[p]) (x : PadicTateVector χ r) :
    (c • x).val = c * x.val := rfl
/-- Scoped $p$-adic topology on `PadicTateVector χ r`. -/
scoped instance instTopologicalSpacePadicTateVector : TopologicalSpace (PadicTateVector χ r) :=
  TopologicalSpace.induced PadicTateVector.val inferInstance
/-- Homeomorphism between `PadicTateVector χ r` and `ℚ_[p]`. -/
@[expose] def PadicTateVector.toPadicHomeomorph : PadicTateVector χ r ≃ₜ ℚ_[p] :=
  ⟨⟨PadicTateVector.val, PadicTateVector.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩
scoped instance instT2SpacePadicTateVector : T2Space (PadicTateVector χ r) :=
  (PadicTateVector.toPadicHomeomorph χ r).symm.t2Space
scoped instance instIsTopologicalAddGroupPadicTateVector :
    IsTopologicalAddGroup (PadicTateVector χ r) :=
  Topology.IsInducing.isTopologicalAddGroup
    (⟨⟨PadicTateVector.val, rfl⟩, fun _ _ ↦ rfl⟩ : PadicTateVector χ r →+ ℚ_[p]) ⟨rfl⟩
scoped instance instContinuousConstSMulPadicPadicTateVector :
    ContinuousConstSMul ℚ_[p] (PadicTateVector χ r) :=
  ⟨fun _ ↦ continuous_induced_rng.mpr (continuous_const.mul continuous_induced_dom)⟩
/-- Scoped twisted `G`-action on `PadicTateVector χ r`. -/
scoped instance instSMulGroupPadicTateVector : SMul G (PadicTateVector χ r) :=
  ⟨fun g x ↦ ⟨(((χ g ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * x.val⟩⟩
@[scoped simp] theorem padicTateVector_val_smul (g : G) (x : PadicTateVector χ r) :
    (g • x).val = (((χ g ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * x.val := rfl
/-- Scoped distributive `G`-action on `PadicTateVector χ r`. -/
scoped instance instDistribMulActionPadicTateVector : DistribMulAction G (PadicTateVector χ r) where
  one_smul _ := PadicTateVector.ext (by simp)
  mul_smul g h _ := PadicTateVector.ext <| by
    simp only [padicTateVector_val_smul, map_mul, (Commute.all (χ g) (χ h)).mul_zpow r,
      Units.val_mul, PadicInt.coe_mul, mul_assoc]
  smul_zero _ := PadicTateVector.ext (by simp)
  smul_add _ _ _ :=
    PadicTateVector.ext (by simp only [padicTateVector_val_smul, padicTateVector_val_add, mul_add])
scoped instance instSMulCommClassPadicTateVector : SMulCommClass G ℚ_[p] (PadicTateVector χ r) where
  smul_comm _ _ _ := PadicTateVector.ext (mul_left_comm _ _ _)
scoped instance instContinuousSMulPadicTateVector : ContinuousSMul G (PadicTateVector χ r) where
  continuous_smul := continuous_induced_rng.mpr <|
    ((continuous_coe_charPow_padic χ r).comp continuous_fst).mul
      (continuous_induced_dom.comp continuous_snd)
end PadicTateVector

/-- Inclusion of the integral Tate lattice `PadicTateLine χ r` into `PadicTateVector χ r`. -/
@[expose] def padicLineToVector {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : PadicTateLine χ r →+ PadicTateVector χ r where
  toFun x := ⟨(x.val : ℚ_[p])⟩
  map_zero' := PadicTateVector.ext PadicInt.coe_zero
  map_add' x y := PadicTateVector.ext (PadicInt.coe_add x.val y.val)
@[scoped simp] theorem val_padicLineToVector {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (x : PadicTateLine χ r) :
    (padicLineToVector χ r x).val = (x.val : ℚ_[p]) := by rfl
theorem continuous_padicLineToVector {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Continuous (padicLineToVector χ r) :=
  let c : Continuous (fun u : ℤ_[p] ↦ (u : ℚ_[p])) := continuous_subtype_val
  continuous_induced_rng.mpr (c.comp (PadicTateLine.toPadicIntHomeomorph χ r).continuous)
theorem padicLineToVector_smul {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (g : G) (x : PadicTateLine χ r) :
    padicLineToVector χ r (ContinuousMonoidHom.id G g • x) = g • padicLineToVector χ r x := by
  change padicLineToVector χ r (g • x) = _
  ext1
  rw [val_padicLineToVector, padicTateVector_val_smul, PadicTateLine.val_smul,
    charPow_apply, PadicInt.coe_mul, val_padicLineToVector]

/-- `ℚ_[p]`-vector space wrapping `ContCohomology.H2 G (PadicTateVector χ r)`. -/
@[scoped ext]
structure PadicTateH2 (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Type u where
  /-- Underlying explicit continuous second cohomology class. -/
  val : H2 G (PadicTateVector χ r)

section PadicTateH2
variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
/-- Scoped additive commutative group structure on `PadicTateH2 G χ r`. -/
scoped instance instAddCommGroupPadicTateH2 : AddCommGroup (PadicTateH2 G χ r) :=
  Equiv.addCommGroup ⟨PadicTateH2.val, PadicTateH2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[scoped simp] theorem padicTateH2_val_zero : (0 : PadicTateH2 G χ r).val = 0 := rfl
@[scoped simp] theorem padicTateH2_val_add (x y : PadicTateH2 G χ r) :
    (x + y).val = x.val + y.val := rfl
@[scoped simp] theorem padicTateH2_val_neg (x : PadicTateH2 G χ r) : (-x).val = -x.val := rfl
@[scoped simp] theorem padicTateH2_val_sub (x y : PadicTateH2 G χ r) :
    (x - y).val = x.val - y.val := rfl
/-- Scoped `ℚ_[p]`-scalar multiplication on `PadicTateH2 G χ r`. -/
scoped instance instSMulPadicPadicTateH2 : SMul ℚ_[p] (PadicTateH2 G χ r) :=
  ⟨fun c x ↦ ⟨explicitMap2 G (PadicTateVector χ r) G (PadicTateVector χ r)
    (ContinuousMonoidHom.id G) (h2ScaleHom c) (continuous_h2ScaleHom c)
    (h2ScaleHom_smul G c) x.val⟩⟩
theorem PadicTateH2.val_smul (c : ℚ_[p]) (x : PadicTateH2 G χ r) :
    (c • x).val =
      explicitMap2 G (PadicTateVector χ r) G (PadicTateVector χ r) (ContinuousMonoidHom.id G)
        (h2ScaleHom c) (continuous_h2ScaleHom c) (h2ScaleHom_smul G c) x.val := rfl
/-- Scoped `ℚ_[p]`-module structure on `PadicTateH2 G χ r`. -/
scoped instance instModulePadicPadicTateH2 : Module ℚ_[p] (PadicTateH2 G χ r) :=
  moduleOnWrappedH2 ⟨⟨PadicTateH2.val, PadicTateH2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ rfl)
end PadicTateH2

/-- Canonical coefficient pushforward from `IntegralTateH2 G χ r` to `PadicTateH2 G χ r`. -/
@[expose] def integralToPadicTateH2 {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : IntegralTateH2 G χ r →+ PadicTateH2 G χ r where
  toFun x :=
    ⟨explicitMap2 G (PadicTateLine χ r) G (PadicTateVector χ r) (ContinuousMonoidHom.id G)
      (padicLineToVector χ r) (continuous_padicLineToVector χ r)
      (padicLineToVector_smul χ r) x.val⟩
  map_zero' := PadicTateH2.ext (map_zero _)
  map_add' x y := PadicTateH2.ext (map_add _ x.val y.val)

@[scoped simp] theorem val_integralToPadicTateH2_apply {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (x : IntegralTateH2 G χ r) :
    (integralToPadicTateH2 χ r x).val =
      explicitMap2 G (PadicTateLine χ r) G (PadicTateVector χ r) (ContinuousMonoidHom.id G)
        (padicLineToVector χ r) (continuous_padicLineToVector χ r)
        (padicLineToVector_smul χ r) x.val := rfl

theorem integralToPadicTateH2_smul {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (c : ℤ_[p]) (x : IntegralTateH2 G χ r) :
    integralToPadicTateH2 χ r (c • x) = (c : ℚ_[p]) • integralToPadicTateH2 χ r x := by
  rcases x with ⟨vx⟩
  induction vx using QuotientAddGroup.induction_on with
  | H z =>
    ext1
    dsimp only [integralToPadicTateH2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [IntegralTateH2.val_smul, PadicTateH2.val_smul]
    erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    ext1
    simp only [h2ScaleHom_apply, val_padicLineToVector,
      PadicTateLine.val_smul_padic, padicTateVector_val_smul_padic, PadicInt.coe_mul]

theorem exists_pow_mul_norm_le_one_of_bounded {X : Type u} [TopologicalSpace X]
    [CompactSpace X] {f : X → ℚ_[p]} (hf : Continuous f) :
    ∃ k : ℕ, ∀ x : X, ‖((p : ℚ_[p]) ^ k) * f x‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.subset_closedBall (0 : ℚ_[p])
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p)
  refine ⟨k, fun x ↦ ?_⟩
  have hfx : ‖f x‖ ≤ C := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_range_self x)
  rw [norm_mul, norm_pow, Padic.norm_p]
  calc ((p : ℝ)⁻¹) ^ k * ‖f x‖
    _ ≤ ((p : ℝ)⁻¹) ^ k * C :=
        mul_le_mul_of_nonneg_left hfx (pow_nonneg (inv_nonneg.mpr (by positivity)) k)
    _ ≤ ((p : ℝ)⁻¹) ^ k * (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left hk.le (pow_nonneg (inv_nonneg.mpr (by positivity)) k)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by exact_mod_cast hp.out.ne_zero), one_pow]

/-- **Compact Denominator Clearing on `H²`**: for any compact group `G`, every rational class in
`PadicTateH2 G χ r` becomes integral after scaling by a suitable power `(p : ℚ_[p]) ^ k`. -/
theorem exists_pow_smul_eq_integralToPadicTateH2 {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    (w : PadicTateH2 G χ r) :
    ∃ (k : ℕ) (x : IntegralTateH2 G χ r),
      ((p : ℚ_[p]) ^ k) • w = integralToPadicTateH2 χ r x := by
  rcases w with ⟨vw⟩
  induction vw using QuotientAddGroup.induction_on with
  | H z =>
    have hz_cont : Continuous (fun gh : G × G ↦ ((z : G × G → PadicTateVector χ r) gh).val) :=
      (PadicTateVector.toPadicHomeomorph χ r).continuous.comp (mem_Z2_iff.mp z.2).1
    obtain ⟨k, hk⟩ := exists_pow_mul_norm_le_one_of_bounded (p := p) hz_cont
    let rawInt : G × G → PadicTateLine χ r := fun gh ↦
      ⟨Padic.lift (((p : ℚ_[p]) ^ k) * ((z : G × G → PadicTateVector χ r) gh).val) (hk gh)⟩
    have hraw_cont : Continuous rawInt :=
      (PadicTateLine.toPadicIntHomeomorph χ r).symm.continuous.comp
        (Continuous.subtype_mk (continuous_const.mul hz_cont) hk)
    have hraw_coc : groupCohomology.IsCocycle₂ rawInt := fun g₁ g₂ g₃ ↦ by
      apply PadicTateLine.ext
      apply PadicInt.ext
      have hval := congrArg (fun v : PadicTateVector χ r ↦ ((p : ℚ_[p]) ^ k) * v.val)
        ((mem_Z2_iff.mp z.2).2 g₁ g₂ g₃)
      simp only [padicTateVector_val_add, padicTateVector_val_smul, mul_add] at hval
      rw [PadicTateLine.val_add, PadicTateLine.val_add, PadicTateLine.val_smul, charPow_apply,
        PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_mul]
      dsimp only [rawInt]
      rw [PadicInt.coe_lift, PadicInt.coe_lift, PadicInt.coe_lift, PadicInt.coe_lift]
      linear_combination hval
    let zInt : Z2 G (PadicTateLine χ r) := ⟨rawInt, mem_Z2_iff.mpr ⟨hraw_cont, hraw_coc⟩⟩
    refine ⟨k, ⟨(zInt : H2 G (PadicTateLine χ r))⟩, ?_⟩
    ext1
    dsimp only [integralToPadicTateH2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [PadicTateH2.val_smul]
    erw [explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g₁, g₂⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply]
    rfl

/-- **Compact Torsion Kernel from `IntegralTateH2` to `PadicTateH2`**: any integral class in the
kernel of `integralToPadicTateH2` is killed by a power `p ^ k`. -/
theorem exists_pow_nsmul_zero_of_integralToPadicH2_zero {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
    {x : IntegralTateH2 G χ r} (hx : integralToPadicTateH2 χ r x = 0) :
    ∃ k : ℕ, (p ^ k) • x = 0 := by
  rcases x with ⟨vx⟩
  induction vx using QuotientAddGroup.induction_on with
  | H z =>
    have hmemB : cocyclesMap2 G (PadicTateLine χ r) G (PadicTateVector χ r)
        (ContinuousMonoidHom.id G) (padicLineToVector χ r) (continuous_padicLineToVector χ r)
        (padicLineToVector_smul χ r) z ∈
        (B2 G (PadicTateVector χ r)).addSubgroupOf (Z2 G (PadicTateVector χ r)) := by
      rw [← QuotientAddGroup.eq_zero_iff]
      have h0 : explicitMap2 G (PadicTateLine χ r) G (PadicTateVector χ r)
          (ContinuousMonoidHom.id G) (padicLineToVector χ r) (continuous_padicLineToVector χ r)
          (padicLineToVector_smul χ r) (z : H2 G (PadicTateLine χ r)) = 0 :=
        congrArg PadicTateH2.val hx
      rwa [explicitMap2_mk] at h0
    obtain ⟨c, hc_cont, hc_eq⟩ := mem_B2_iff'.mp (AddSubgroup.mem_addSubgroupOf.mp hmemB)
    have hc_val_cont : Continuous (fun g : G ↦ (c g).val) :=
      (PadicTateVector.toPadicHomeomorph χ r).continuous.comp hc_cont
    obtain ⟨k, hk⟩ := exists_pow_mul_norm_le_one_of_bounded (p := p) hc_val_cont
    let cInt : G → PadicTateLine χ r :=
      fun g ↦ ⟨Padic.lift (((p : ℚ_[p]) ^ k) * (c g).val) (hk g)⟩
    have hcInt_cont : Continuous cInt :=
      (PadicTateLine.toPadicIntHomeomorph χ r).symm.continuous.comp
        (Continuous.subtype_mk (continuous_const.mul hc_val_cont) hk)
    refine ⟨k, ?_⟩
    ext1
    change (p ^ k) • (z : H2 G (PadicTateLine χ r)) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      mem_B2_iff']
    refine ⟨cInt, hcInt_cont, fun g₁ g₂ ↦ ?_⟩
    apply PadicTateLine.ext
    apply PadicInt.ext
    have hpt : (g₁ • c g₂ - c (g₁ * g₂) + c g₁).val =
        (((z : G × G → PadicTateLine χ r) (g₁, g₂)).val : ℚ_[p]) := by
      have h1 := congrArg PadicTateVector.val (hc_eq g₁ g₂)
      erw [cocyclesMap2_apply] at h1
      exact h1
    have hmul := congrArg (((p : ℚ_[p]) ^ k) * ·) hpt
    simp only [padicTateVector_val_add, padicTateVector_val_sub, padicTateVector_val_smul,
      mul_add, mul_sub] at hmul
    rw [PadicTateLine.val_add, PadicTateLine.val_sub, PadicTateLine.val_smul, charPow_apply,
      AddSubgroup.coe_nsmul, Pi.smul_apply, padicTateLine_val_nsmul, nsmul_eq_mul, Nat.cast_pow,
      PadicInt.coe_add, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast]
    dsimp only [cInt]
    rw [PadicInt.coe_lift, PadicInt.coe_lift, PadicInt.coe_lift]
    linear_combination hmul

section LocalPadicEquiv

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F]

private lemma localPadicHasse_wellDefined {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ)
    {w : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1}
    {k₁ k₂ : ℕ}
    {x₁ x₂ : IntegralTateH2 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1}
    (h₁ : ((p : ℚ_[p]) ^ k₁) • w =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x₁)
    (h₂ : ((p : ℚ_[p]) ^ k₂) • w =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x₂) :
    (((p : ℚ_[p]) ^ k₁)⁻¹ * (localIntegralHasseLinearEquiv hζ x₁ : ℚ_[p])) =
      (((p : ℚ_[p]) ^ k₂)⁻¹ * (localIntegralHasseLinearEquiv hζ x₂ : ℚ_[p])) := by
  let χF := continuousLocalCyclotomicCharacter p F
  have hker : integralToPadicTateH2 χF 1
      (((p : ℤ_[p]) ^ k₂) • x₁ - ((p : ℤ_[p]) ^ k₁) • x₂) = 0 := by
    rw [map_sub, integralToPadicTateH2_smul, integralToPadicTateH2_smul]
    push_cast
    rw [← h₁, ← h₂, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm k₂ k₁, sub_self]
  obtain ⟨m, hm⟩ := exists_pow_nsmul_zero_of_integralToPadicH2_zero χF 1 hker
  have hinv0 : (p ^ m) • localIntegralHasseLinearEquiv hζ
      (((p : ℤ_[p]) ^ k₂) • x₁ - ((p : ℤ_[p]) ^ k₁) • x₂) = 0 := by
    rw [← map_nsmul, hm, map_zero]
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at hinv0
  have hcoe0 : ((p : ℚ_[p]) ^ m) *
      (((p : ℚ_[p]) ^ k₂) * (localIntegralHasseLinearEquiv hζ x₁ : ℚ_[p]) -
        ((p : ℚ_[p]) ^ k₁) * (localIntegralHasseLinearEquiv hζ x₂ : ℚ_[p])) = 0 := by
    exact_mod_cast congrArg (fun z : ℤ_[p] ↦ (z : ℚ_[p])) hinv0
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hcoe0).resolve_left (pow_ne_zero m hp_ne))
  have hk₁ : (p : ℚ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ hp_ne
  have hk₂ : (p : ℚ_[p]) ^ k₂ ≠ 0 := pow_ne_zero k₂ hp_ne
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hk₁ hk₂]
  linear_combination heq

/-- Underlying function of the local rational Tate–Hasse isomorphism. -/
@[expose] def localPadicHasseFun {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ)
    (w : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    ℚ_[p] :=
  let h := exists_pow_smul_eq_integralToPadicTateH2
    (continuousLocalCyclotomicCharacter p F) 1 w
  ((p : ℚ_[p]) ^ Classical.choose h)⁻¹ *
    (localIntegralHasseLinearEquiv hζ (Classical.choose (Classical.choose_spec h)) : ℚ_[p])

private lemma localPadicHasseFun_eq_of_pow_smul {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ)
    {w : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1}
    {k : ℕ}
    {x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1}
    (h : ((p : ℚ_[p]) ^ k) • w =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x) :
    localPadicHasseFun hζ w =
      ((p : ℚ_[p]) ^ k)⁻¹ * (localIntegralHasseLinearEquiv hζ x : ℚ_[p]) :=
  localPadicHasse_wellDefined hζ
    (Classical.choose_spec (Classical.choose_spec
      (exists_pow_smul_eq_integralToPadicTateH2 _ 1 w))) h

/-- Forward `ℚ_[p]`-linear map of the local rational Tate–Hasse isomorphism. -/
@[expose] def localPadicHasseLinearMap {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) :
    PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1 →ₗ[ℚ_[p]]
      ℚ_[p] where
  toFun := localPadicHasseFun hζ
  map_add' w₁ w₂ := by
    obtain ⟨k₁, x₁, hx₁⟩ :=
      exists_pow_smul_eq_integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 w₁
    obtain ⟨k₂, x₂, hx₂⟩ :=
      exists_pow_smul_eq_integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 w₂
    have hsum : ((p : ℚ_[p]) ^ (k₁ + k₂)) • (w₁ + w₂) =
        integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1
          (((p : ℤ_[p]) ^ k₂) • x₁ + ((p : ℤ_[p]) ^ k₁) • x₂) := by
      rw [smul_add, map_add, integralToPadicTateH2_smul, integralToPadicTateH2_smul]
      push_cast
      rw [← hx₁, ← hx₂, smul_smul, smul_smul, pow_add, mul_comm ((p : ℚ_[p]) ^ k₁)]
    rw [localPadicHasseFun_eq_of_pow_smul hζ hsum, localPadicHasseFun_eq_of_pow_smul hζ hx₁,
      localPadicHasseFun_eq_of_pow_smul hζ hx₂, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow,
      PadicInt.coe_natCast]
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hk₁ : (p : ℚ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ hp_ne
    have hk₂ : (p : ℚ_[p]) ^ k₂ ≠ 0 := pow_ne_zero k₂ hp_ne
    rw [pow_add]
    field_simp [hk₁, hk₂]
  map_smul' c w := by
    obtain ⟨k₁, x₁, hx₁⟩ :=
      exists_pow_smul_eq_integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 w
    obtain ⟨k₂, hk₂_le⟩ := exists_pow_mul_norm_le_one_of_bounded (p := p)
      (X := Field.absoluteGaloisGroup F) (f := fun _ ↦ c) continuous_const
    let cInt : ℤ_[p] := ⟨((p : ℚ_[p]) ^ k₂) * c, hk₂_le 1⟩
    have hcInt_coe : (cInt : ℚ_[p]) = ((p : ℚ_[p]) ^ k₂) * c := rfl
    have hc_smul : ((p : ℚ_[p]) ^ (k₂ + k₁)) • (c • w) =
        integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 (cInt • x₁) := by
      rw [integralToPadicTateH2_smul, hcInt_coe, ← hx₁, pow_add, smul_smul, smul_smul]
      congr 1
      ring
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [localPadicHasseFun_eq_of_pow_smul hζ hc_smul, localPadicHasseFun_eq_of_pow_smul hζ hx₁,
      map_smul, smul_eq_mul, PadicInt.coe_mul, hcInt_coe]
    have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hk₁ : (p : ℚ_[p]) ^ k₁ ≠ 0 := pow_ne_zero k₁ hp_ne
    have hk₂ : (p : ℚ_[p]) ^ k₂ ≠ 0 := pow_ne_zero k₂ hp_ne
    rw [pow_add]
    field_simp [hk₁, hk₂]

theorem localPadicHasseLinearMap_eq_of_pow_smul {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ)
    {w : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1}
    {k : ℕ}
    {x : IntegralTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1}
    (h : ((p : ℚ_[p]) ^ k) • w =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x) :
    localPadicHasseLinearMap hζ w =
      ((p : ℚ_[p]) ^ k)⁻¹ * (localIntegralHasseLinearEquiv hζ x : ℚ_[p]) :=
  localPadicHasseFun_eq_of_pow_smul hζ h

/-- **Local Rational Tate–Hasse Invariant Isomorphism** over nonarchimedean local fields $F$. -/
@[expose]
def localPadicHasseLinearEquiv {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) :
    PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1 ≃ₗ[ℚ_[p]]
      ℚ_[p] :=
  LinearEquiv.ofBijective (localPadicHasseLinearMap hζ)
    ⟨(injective_iff_map_eq_zero _).mpr fun w hw ↦ by
      obtain ⟨k, x, hx⟩ :=
        exists_pow_smul_eq_integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 w
      rw [localPadicHasseLinearMap_eq_of_pow_smul hζ hx] at hw
      have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hpk_ne : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k hp_ne
      have hx_coe0 : (localIntegralHasseLinearEquiv hζ x : ℚ_[p]) = 0 :=
        (mul_eq_zero.mp hw).resolve_left (inv_ne_zero hpk_ne)
      have hx0 : x = 0 := (localIntegralHasseLinearEquiv hζ).map_eq_zero_iff.mp
        (Subtype.ext hx_coe0)
      rw [hx0, map_zero] at hx
      simpa [smul_smul, inv_mul_cancel₀ hpk_ne] using congrArg (((p : ℚ_[p]) ^ k)⁻¹ • ·) hx,
     fun q ↦ by
      obtain ⟨k, hk⟩ := exists_pow_mul_norm_le_one_of_bounded (p := p)
        (X := Field.absoluteGaloisGroup F) (f := fun _ ↦ q) continuous_const
      let z : ℤ_[p] := ⟨((p : ℚ_[p]) ^ k) * q, hk 1⟩
      let x := (localIntegralHasseLinearEquiv hζ).symm z
      let w := (((p : ℚ_[p]) ^ k)⁻¹) •
        integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x
      have hpk_ne : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      have hw : ((p : ℚ_[p]) ^ k) • w =
          integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x := by
        simp [w, smul_smul, mul_inv_cancel₀ hpk_ne]
      refine ⟨w, ?_⟩
      rw [localPadicHasseLinearMap_eq_of_pow_smul hζ hw, LinearEquiv.apply_symm_apply]
      change ((p : ℚ_[p]) ^ k)⁻¹ * (((p : ℚ_[p]) ^ k) * q) = q
      rw [← mul_assoc, inv_mul_cancel₀ hpk_ne, one_mul]⟩

@[scoped simp]
theorem localPadicHasseLinearEquiv_integralToPadicTateH2 {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ)
    (x : IntegralTateH2 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1) :
    localPadicHasseLinearEquiv hζ
        (integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x) =
      (localIntegralHasseLinearEquiv hζ x : ℚ_[p]) := by
  change localPadicHasseLinearMap hζ _ = _
  have h0 : ((p : ℚ_[p]) ^ 0) •
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x =
      integralToPadicTateH2 (continuousLocalCyclotomicCharacter p F) 1 x := by simp
  rw [localPadicHasseLinearMap_eq_of_pow_smul hζ h0]
  simp

end LocalPadicEquiv

end LocalPadicHasse

/-! ### 2. Scalar Extension to $\mathfrak{p}$-Adic Completions and Local Adic Hasse Isomorphism -/

section LocalAdicPrelim

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)

theorem continuous_padicIntToAdicCompletionIntegers_of_mem :
    Continuous (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭) := by
  have hp_mem : (p : 𝔭.adicCompletionIntegers K) ∈
      IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) := by
    have hunder := 𝔭.under_maximalIdeal_adicCompletionIntegers (K := K)
    rwa [← hunder, Ideal.mem_under, map_natCast] at hp𝔭
  refine continuous_of_continuousAt_zero (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭) ?_
  rw [ContinuousAt, map_zero]
  have hbasis := (𝔭.isAdic_maximalIdeal_adicCompletionIntegers (K := K)).hasBasis_nhds_zero
  refine hbasis.tendsto_right_iff.mpr fun n _ ↦ ?_
  filter_upwards [((isOpen_discrete {0}).preimage (PadicInt.continuous_toZModPow n)).mem_nhds
    (map_zero _)] with z hz
  rcases (PadicInt.toZModPow_eq_zero_iff_dvd n z).mp hz with ⟨w, rfl⟩
  rw [map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp_mem n)

/-- Continuity of the canonical field embedding `padicToAdicCompletion p 𝔭 hp𝔭`. -/
theorem continuous_padicToAdicCompletion :
    Continuous (padicToAdicCompletion p 𝔭 hp𝔭) := by
  refine continuous_of_continuousAt_zero (padicToAdicCompletion p 𝔭 hp𝔭) ?_
  have hmem : ∀ q : Metric.closedBall (0 : ℚ_[p]) 1, ‖q.1‖ ≤ 1 := fun q ↦ by
    have hq := q.2
    rwa [Metric.mem_closedBall, dist_zero_right] at hq
  let fBall : Metric.closedBall (0 : ℚ_[p]) 1 → 𝔭.adicCompletion K := fun q ↦
    (padicIntToAdicCompletionIntegers p 𝔭 hp𝔭 ⟨q.1, hmem q⟩ : 𝔭.adicCompletion K)
  have hfBall_cont : Continuous fBall :=
    continuous_subtype_val.comp
      ((continuous_padicIntToAdicCompletionIntegers_of_mem p 𝔭 hp𝔭).comp
        (Continuous.subtype_mk continuous_subtype_val hmem))
  have hcontOn : ContinuousOn (padicToAdicCompletion p 𝔭 hp𝔭)
      (Metric.closedBall (0 : ℚ_[p]) 1) :=
    continuousOn_iff_continuous_domRestrict.mpr <| hfBall_cont.congr fun q ↦
      (padicToAdicCompletion_coe p 𝔭 hp𝔭 ⟨q.1, hmem q⟩).symm
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds 0 one_pos)

/-- Canonical `ℚ_[p]`-algebra structure on `𝔭.adicCompletion K` via `padicToAdicCompletion`. -/
@[expose, instance_reducible]
def adicCompletionPadicAlgebra : Algebra ℚ_[p] (𝔭.adicCompletion K) :=
  (padicToAdicCompletion p 𝔭 hp𝔭).toAlgebra

/-- Finite-dimensionality of `𝔭.adicCompletion K` over `ℚ_[p]` along
`padicToAdicCompletion p 𝔭 hp𝔭`. -/
theorem finiteDimensional_adicCompletion_over_padic :
    @FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) _ _
      (adicCompletionPadicAlgebra p 𝔭 hp𝔭).toModule := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : ContinuousSMul ℚ_[p] (𝔭.adicCompletion K) :=
    ⟨((continuous_padicToAdicCompletion p 𝔭 hp𝔭).comp continuous_fst).mul continuous_snd⟩
  obtain ⟨S₀, hS₀⟩ := (Module.Finite.fg_top (R := ℚ) (M := K))
  classical
  let S : Finset (𝔭.adicCompletion K) := S₀.image (algebraMap K (𝔭.adicCompletion K))
  let W : Submodule ℚ_[p] (𝔭.adicCompletion K) :=
    Submodule.span ℚ_[p] (S : Set (𝔭.adicCompletion K))
  have : FiniteDimensional ℚ_[p] W := Module.Finite.span_of_finite ℚ_[p] S.finite_toSet
  have hW_closed : IsClosed (W : Set (𝔭.adicCompletion K)) := W.isClosed_of_finiteDimensional
  have hrange : Set.range (algebraMap K (𝔭.adicCompletion K)) ⊆ (W : Set (𝔭.adicCompletion K)) := by
    rintro _ ⟨y, rfl⟩
    have hy : y ∈ Submodule.span ℚ (S₀ : Set K) := hS₀.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ ↦ algebraMap K (𝔭.adicCompletion K) z ∈ W)
      (fun z hz ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hz)))
      (by simp)
      (fun z₁ z₂ _ _ hz₁ hz₂ ↦ by
        rw [map_add]
        exact W.add_mem hz₁ hz₂)
      (fun q z _ hz ↦ ?_) hy
    have hq_smul : algebraMap K (𝔭.adicCompletion K) (q • z) =
        (q : ℚ_[p]) • algebraMap K (𝔭.adicCompletion K) z := by
      have h1 := map_ratCast ((algebraMap K (𝔭.adicCompletion K)).comp (algebraMap ℚ K)) q
      have h2 := map_ratCast (padicToAdicCompletion p 𝔭 hp𝔭) q
      rw [Rat.cast_id] at h1
      rw [Algebra.smul_def, map_mul, Algebra.smul_def]
      change ((algebraMap K (𝔭.adicCompletion K)).comp (algebraMap ℚ K)) q * _ =
        padicToAdicCompletion p 𝔭 hp𝔭 (q : ℚ_[p]) * _
      rw [h1, h2]
    exact hq_smul ▸ W.smul_mem (q : ℚ_[p]) hz
  have hdense : DenseRange (algebraMap K (𝔭.adicCompletion K)) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K 𝔭
  have hW_top : W = ⊤ := by
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx_cl : x ∈ closure (Set.range (algebraMap K (𝔭.adicCompletion K))) := by
      rw [hdense.closure_range]
      trivial
    exact hW_closed.closure_subset (closure_mono hrange hx_cl)
  exact Module.Finite.equiv (LinearEquiv.ofTop W hW_top)

/-- Separation of `𝔭.adicCompletion K` by continuous `ℚ_[p]`-linear functionals. -/
theorem ext_adicCompletion_over_padic {x y : 𝔭.adicCompletion K}
    (h : ∀ (φ : 𝔭.adicCompletion K →+ ℚ_[p]), Continuous φ →
      (∀ (c : ℚ_[p]) (z : 𝔭.adicCompletion K),
        φ (padicToAdicCompletion p 𝔭 hp𝔭 c * z) = c * φ z) → φ x = φ y) :
    x = y := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : ContinuousSMul ℚ_[p] (𝔭.adicCompletion K) :=
    ⟨((continuous_padicToAdicCompletion p 𝔭 hp𝔭).comp continuous_fst).mul continuous_snd⟩
  have : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
    finiteDimensional_adicCompletion_over_padic p 𝔭 hp𝔭
  let b := Module.Basis.ofVectorSpace ℚ_[p] (𝔭.adicCompletion K)
  exact b.ext_elem fun i ↦ h (b.coord i).toAddMonoidHom (b.coord i).continuous_of_finiteDimensional
    (fun c z ↦ (b.coord i).map_smul c z)

end LocalAdicPrelim

/-- Continuous Galois Tate-twist line $K_{\mathfrak{p}}(\chi^r)$ over `𝔭.adicCompletion K`. -/
@[scoped ext]
structure AdicTateTwist (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Type _ where
  /-- Underlying scalar in `𝔭.adicCompletion K`. -/
  val : 𝔭.adicCompletion K

section AdicTateTwist
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  {G : Type u} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
/-- Scoped additive commutative group structure on `AdicTateTwist p 𝔭 hp𝔭 χ r`. -/
scoped instance instAddCommGroupAdicTateTwist : AddCommGroup (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  Equiv.addCommGroup ⟨AdicTateTwist.val, AdicTateTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[scoped simp] theorem adicTateTwist_val_zero : (0 : AdicTateTwist p 𝔭 hp𝔭 χ r).val = 0 := rfl
@[scoped simp] theorem adicTateTwist_val_add (x y : AdicTateTwist p 𝔭 hp𝔭 χ r) :
    (x + y).val = x.val + y.val := rfl
@[scoped simp] theorem adicTateTwist_val_neg (x : AdicTateTwist p 𝔭 hp𝔭 χ r) :
    (-x).val = -x.val := rfl
@[scoped simp] theorem adicTateTwist_val_sub (x y : AdicTateTwist p 𝔭 hp𝔭 χ r) :
    (x - y).val = x.val - y.val := rfl
/-- Scoped `𝔭.adicCompletion K`-module structure on `AdicTateTwist p 𝔭 hp𝔭 χ r`. -/
scoped instance instModuleAdicAdicTateTwist :
    Module (𝔭.adicCompletion K) (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  AddEquiv.module (𝔭.adicCompletion K)
    ⟨⟨AdicTateTwist.val, AdicTateTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
@[scoped simp] theorem adicTateTwist_val_smul_adic (c : 𝔭.adicCompletion K)
    (x : AdicTateTwist p 𝔭 hp𝔭 χ r) : (c • x).val = c * x.val := rfl
/-- Scoped `ℚ_[p]`-module structure on `AdicTateTwist p 𝔭 hp𝔭 χ r`. -/
scoped instance instModulePadicAdicTateTwist : Module ℚ_[p] (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  Module.compHom (AdicTateTwist p 𝔭 hp𝔭 χ r) (padicToAdicCompletion p 𝔭 hp𝔭)
@[scoped simp] theorem adicTateTwist_val_smul_padic (c : ℚ_[p]) (x : AdicTateTwist p 𝔭 hp𝔭 χ r) :
    (c • x).val = padicToAdicCompletion p 𝔭 hp𝔭 c * x.val := rfl
/-- Scoped $\mathfrak{p}$-adic topology on `AdicTateTwist p 𝔭 hp𝔭 χ r`. -/
scoped instance instTopologicalSpaceAdicTateTwist : TopologicalSpace (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  TopologicalSpace.induced AdicTateTwist.val inferInstance
/-- Homeomorphism between `AdicTateTwist p 𝔭 hp𝔭 χ r` and `𝔭.adicCompletion K`. -/
@[expose] def AdicTateTwist.toAdicHomeomorph : AdicTateTwist p 𝔭 hp𝔭 χ r ≃ₜ 𝔭.adicCompletion K :=
  ⟨⟨AdicTateTwist.val, AdicTateTwist.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩, continuous_induced_dom,
    continuous_induced_rng.mpr continuous_id⟩
scoped instance instT2SpaceAdicTateTwist : T2Space (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  (AdicTateTwist.toAdicHomeomorph p 𝔭 hp𝔭 χ r).symm.t2Space
scoped instance instIsTopologicalAddGroupAdicTateTwist :
    IsTopologicalAddGroup (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  Topology.IsInducing.isTopologicalAddGroup
    (⟨⟨AdicTateTwist.val, rfl⟩, fun _ _ ↦ rfl⟩ :
      AdicTateTwist p 𝔭 hp𝔭 χ r →+ 𝔭.adicCompletion K) ⟨rfl⟩
scoped instance instContinuousConstSMulAdicAdicTateTwist :
    ContinuousConstSMul (𝔭.adicCompletion K) (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  ⟨fun _ ↦ continuous_induced_rng.mpr (continuous_const.mul continuous_induced_dom)⟩
scoped instance instContinuousConstSMulPadicAdicTateTwist :
    ContinuousConstSMul ℚ_[p] (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  ⟨fun _ ↦ continuous_induced_rng.mpr (continuous_const.mul continuous_induced_dom)⟩
/-- Scoped twisted `G`-action on `AdicTateTwist p 𝔭 hp𝔭 χ r`. -/
scoped instance instSMulGroupAdicTateTwist : SMul G (AdicTateTwist p 𝔭 hp𝔭 χ r) :=
  ⟨fun g x ↦
    ⟨padicToAdicCompletion p 𝔭 hp𝔭 (((χ g ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * x.val⟩⟩
@[scoped simp] theorem adicTateTwist_val_smul (g : G) (x : AdicTateTwist p 𝔭 hp𝔭 χ r) :
    (g • x).val =
      padicToAdicCompletion p 𝔭 hp𝔭 (((χ g ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) * x.val := rfl
/-- Scoped distributive `G`-action on `AdicTateTwist p 𝔭 hp𝔭 χ r`. -/
scoped instance instDistribMulActionAdicTateTwist :
    DistribMulAction G (AdicTateTwist p 𝔭 hp𝔭 χ r) where
  one_smul _ := AdicTateTwist.ext (by simp)
  mul_smul g h _ := AdicTateTwist.ext <| by
    simp only [adicTateTwist_val_smul, map_mul, (Commute.all (χ g) (χ h)).mul_zpow r,
      Units.val_mul, PadicInt.coe_mul, mul_assoc]
  smul_zero _ := AdicTateTwist.ext (by simp)
  smul_add _ _ _ :=
    AdicTateTwist.ext (by simp only [adicTateTwist_val_smul, adicTateTwist_val_add, mul_add])
scoped instance instSMulCommClassAdicAdicTateTwist :
    SMulCommClass G (𝔭.adicCompletion K) (AdicTateTwist p 𝔭 hp𝔭 χ r) where
  smul_comm _ _ _ := AdicTateTwist.ext (mul_left_comm _ _ _)
scoped instance instSMulCommClassPadicAdicTateTwist :
    SMulCommClass G ℚ_[p] (AdicTateTwist p 𝔭 hp𝔭 χ r) where
  smul_comm _ _ _ := AdicTateTwist.ext (mul_left_comm _ _ _)
scoped instance instContinuousSMulAdicTateTwist : ContinuousSMul G (AdicTateTwist p 𝔭 hp𝔭 χ r) where
  continuous_smul := continuous_induced_rng.mpr <|
    (((continuous_padicToAdicCompletion p 𝔭 hp𝔭).comp
      (continuous_coe_charPow_padic χ r)).comp continuous_fst).mul
      (continuous_induced_dom.comp continuous_snd)
end AdicTateTwist

/-- `𝔭.adicCompletion K`-vector space wrapping
`ContCohomology.H2 G (AdicTateTwist p 𝔭 hp𝔭 χ r)`. -/
@[scoped ext]
structure AdicTateCohomologyH2 (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) : Type _ where
  /-- Underlying explicit continuous second cohomology class. -/
  val : H2 G (AdicTateTwist p 𝔭 hp𝔭 χ r)

section AdicTateCohomologyH2
variable (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
  {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ)
/-- Scoped additive commutative group structure on `AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r`. -/
scoped instance instAddCommGroupAdicTateCohomologyH2 :
    AddCommGroup (AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) :=
  Equiv.addCommGroup
    ⟨AdicTateCohomologyH2.val, AdicTateCohomologyH2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[scoped simp] theorem adicTateCohomologyH2_val_zero :
    (0 : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r).val = 0 := rfl
@[scoped simp] theorem adicTateCohomologyH2_val_add
    (x y : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) : (x + y).val = x.val + y.val := rfl
@[scoped simp] theorem adicTateCohomologyH2_val_neg
    (x : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) : (-x).val = -x.val := rfl
@[scoped simp] theorem adicTateCohomologyH2_val_sub
    (x y : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) : (x - y).val = x.val - y.val := rfl
/-- Scoped `𝔭.adicCompletion K`-scalar multiplication on `AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r`. -/
scoped instance instSMulAdicAdicTateCohomologyH2 :
    SMul (𝔭.adicCompletion K) (AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) :=
  ⟨fun c x ↦ ⟨explicitMap2 G (AdicTateTwist p 𝔭 hp𝔭 χ r) G (AdicTateTwist p 𝔭 hp𝔭 χ r)
    (ContinuousMonoidHom.id G) (h2ScaleHom c) (continuous_h2ScaleHom c)
    (h2ScaleHom_smul G c) x.val⟩⟩
theorem AdicTateCohomologyH2.val_smul (c : 𝔭.adicCompletion K)
    (x : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) :
    (c • x).val = explicitMap2 G (AdicTateTwist p 𝔭 hp𝔭 χ r) G (AdicTateTwist p 𝔭 hp𝔭 χ r)
      (ContinuousMonoidHom.id G) (h2ScaleHom c) (continuous_h2ScaleHom c)
      (h2ScaleHom_smul G c) x.val := rfl
/-- Scoped `𝔭.adicCompletion K`-module structure on `AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r`. -/
scoped instance instModuleAdicAdicTateCohomologyH2 :
    Module (𝔭.adicCompletion K) (AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) :=
  moduleOnWrappedH2
    ⟨⟨AdicTateCohomologyH2.val, AdicTateCohomologyH2.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl)
end AdicTateCohomologyH2

section LocalAdicHasse

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] [NumberField K]
  (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)

/-- Additive coefficient map `AdicTateTwist →+ PadicTateVector` induced by `φ`. -/
@[expose] def adicFuncCoeff {G : Type u} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (r : ℤ) (φ : 𝔭.adicCompletion K →+ ℚ_[p]) :
    AdicTateTwist p 𝔭 hp𝔭 χ r →+ PadicTateVector χ r where
  toFun x := ⟨φ x.val⟩
  map_zero' := PadicTateVector.ext (map_zero φ)
  map_add' x y := PadicTateVector.ext (map_add φ x.val y.val)

theorem adicFuncCoeff_smul {G : Type u} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (r : ℤ) (φ : 𝔭.adicCompletion K →+ ℚ_[p])
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x)
    (g : G) (x : AdicTateTwist p 𝔭 hp𝔭 χ r) :
    adicFuncCoeff p 𝔭 hp𝔭 χ r φ (ContinuousMonoidHom.id G g • x) =
      g • adicFuncCoeff p 𝔭 hp𝔭 χ r φ x :=
  PadicTateVector.ext (hφ_padic _ x.val)

/-- Additive coefficient embedding `PadicTateVector →+ AdicTateTwist` along `v`. -/
@[expose] def embedPadicCoeff {G : Type u} [Group G] [TopologicalSpace G] (χ : G →ₜ* ℤ_[p]ˣ)
    (r : ℤ) (v : 𝔭.adicCompletion K) :
    PadicTateVector χ r →+ AdicTateTwist p 𝔭 hp𝔭 χ r where
  toFun x := ⟨padicToAdicCompletion p 𝔭 hp𝔭 x.val * v⟩
  map_zero' := AdicTateTwist.ext (by simp)
  map_add' x y := AdicTateTwist.ext (by simp [add_mul])

/-- Pushforward on `H²` induced by a continuous `ℚ_[p]`-linear functional on
`𝔭.adicCompletion K`. -/
@[expose] def adicFunctionalMapH2 {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (φ : 𝔭.adicCompletion K →+ ℚ_[p]) (hφ_cont : Continuous φ)
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r →+ PadicTateH2 G χ r where
  toFun w :=
    ⟨explicitMap2 G (AdicTateTwist p 𝔭 hp𝔭 χ r) G (PadicTateVector χ r)
      (ContinuousMonoidHom.id G) (adicFuncCoeff p 𝔭 hp𝔭 χ r φ)
      ((PadicTateVector.toPadicHomeomorph χ r).symm.continuous.comp
        (hφ_cont.comp (AdicTateTwist.toAdicHomeomorph p 𝔭 hp𝔭 χ r).continuous))
      (adicFuncCoeff_smul p 𝔭 hp𝔭 χ r φ hφ_padic) w.val⟩
  map_zero' := PadicTateH2.ext (map_zero _)
  map_add' x y := PadicTateH2.ext (map_add _ x.val y.val)

@[scoped simp] theorem val_adicFunctionalMapH2_apply {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (φ : 𝔭.adicCompletion K →+ ℚ_[p])
    (hφ_cont : Continuous φ)
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x)
    (w : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r) :
    (adicFunctionalMapH2 p 𝔭 hp𝔭 χ r φ hφ_cont hφ_padic w).val =
      explicitMap2 G (AdicTateTwist p 𝔭 hp𝔭 χ r) G (PadicTateVector χ r)
        (ContinuousMonoidHom.id G) (adicFuncCoeff p 𝔭 hp𝔭 χ r φ)
        ((PadicTateVector.toPadicHomeomorph χ r).symm.continuous.comp
          (hφ_cont.comp (AdicTateTwist.toAdicHomeomorph p 𝔭 hp𝔭 χ r).continuous))
        (adicFuncCoeff_smul p 𝔭 hp𝔭 χ r φ hφ_padic) w.val := rfl

/-- Embedding `PadicTateH2 G χ r →+ AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r` along a scalar
`v : 𝔭.adicCompletion K`. -/
@[expose] def embedPadicToAdicH2 {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (v : 𝔭.adicCompletion K) :
    PadicTateH2 G χ r →+ AdicTateCohomologyH2 p 𝔭 hp𝔭 G χ r where
  toFun u :=
    ⟨explicitMap2 G (PadicTateVector χ r) G (AdicTateTwist p 𝔭 hp𝔭 χ r)
      (ContinuousMonoidHom.id G) (embedPadicCoeff p 𝔭 hp𝔭 χ r v)
      ((AdicTateTwist.toAdicHomeomorph p 𝔭 hp𝔭 χ r).symm.continuous.comp
        (((continuous_padicToAdicCompletion p 𝔭 hp𝔭).comp
          (PadicTateVector.toPadicHomeomorph χ r).continuous).mul continuous_const))
      (fun _ x ↦ AdicTateTwist.ext (by simp [embedPadicCoeff, mul_assoc])) u.val⟩
  map_zero' := AdicTateCohomologyH2.ext (map_zero _)
  map_add' x y := AdicTateCohomologyH2.ext (map_add _ x.val y.val)

theorem adicFunctionalMapH2_embedPadicToAdicH2 {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[p]ˣ) (r : ℤ) (φ : 𝔭.adicCompletion K →+ ℚ_[p])
    (hφ_cont : Continuous φ)
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x)
    (v : 𝔭.adicCompletion K) (u : PadicTateH2 G χ r) :
    adicFunctionalMapH2 p 𝔭 hp𝔭 χ r φ hφ_cont hφ_padic (embedPadicToAdicH2 p 𝔭 hp𝔭 χ r v u) =
      (φ v) • u := by
  rcases u with ⟨vu⟩
  induction vu using QuotientAddGroup.induction_on with
  | H z =>
    ext1
    dsimp only [adicFunctionalMapH2, embedPadicToAdicH2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [PadicTateH2.val_smul]
    erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
    ext1
    change φ (padicToAdicCompletion p 𝔭 hp𝔭
        (((z : G × G → PadicTateVector χ r) (g, h)).val) * v) =
      φ v * ((z : G × G → PadicTateVector χ r) (g, h)).val
    rw [hφ_padic, mul_comm]

private lemma adicPadicContSMul :
    @ContinuousSMul ℚ_[p] (𝔭.adicCompletion K)
      (adicCompletionPadicAlgebra p 𝔭 hp𝔭).toSMul _ _ := by
  let _ : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  exact ⟨((continuous_padicToAdicCompletion p 𝔭 hp𝔭).comp continuous_fst).mul continuous_snd⟩

theorem continuous_adicPadicLinearMap
    (L : @LinearMap ℚ_[p] ℚ_[p] _ _ (RingHom.id ℚ_[p]) (𝔭.adicCompletion K) ℚ_[p] _ _
      (adicCompletionPadicAlgebra p 𝔭 hp𝔭).toModule _) :
    Continuous L.toAddMonoidHom := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : ContinuousSMul ℚ_[p] (𝔭.adicCompletion K) := adicPadicContSMul p 𝔭 hp𝔭
  have : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
    finiteDimensional_adicCompletion_over_padic p 𝔭 hp𝔭
  exact L.continuous_of_finiteDimensional

theorem toAddMonoidHom_padic_mul
    (L : @LinearMap ℚ_[p] ℚ_[p] _ _ (RingHom.id ℚ_[p]) (𝔭.adicCompletion K) ℚ_[p] _ _
      (adicCompletionPadicAlgebra p 𝔭 hp𝔭).toModule _)
    (c : ℚ_[p]) (x : 𝔭.adicCompletion K) :
    L.toAddMonoidHom (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * L.toAddMonoidHom x := by
  let _ : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  exact L.map_smul c x

section LocalAdicEquiv
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F]

/-- Pushforward on `H²` induced by a `ℚ_[p]`-linear functional on `𝔭.adicCompletion K`. -/
@[expose] def adicLinMapH2
    (L : @LinearMap ℚ_[p] ℚ_[p] _ _ (RingHom.id ℚ_[p]) (𝔭.adicCompletion K) ℚ_[p] _ _
      (adicCompletionPadicAlgebra p 𝔭 hp𝔭).toModule _) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1 →+
      PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1 :=
  adicFunctionalMapH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) 1 L.toAddMonoidHom
    (continuous_adicPadicLinearMap p 𝔭 hp𝔭 L)
    (toAddMonoidHom_padic_mul p 𝔭 hp𝔭 L)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
private lemma sum_embed_coord_adicTateCohomologyH2 {ι : Type*} [Fintype ι]
    (b : @Module.Basis ι ℚ_[p] (𝔭.adicCompletion K) _ _
      (adicCompletionPadicAlgebra p 𝔭 hp𝔭).toModule)
    (w : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1) :
    ∑ i : ι, embedPadicToAdicH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) 1 (b i)
      (adicLinMapH2 p 𝔭 hp𝔭 (@Module.Basis.coord ι ℚ_[p] (𝔭.adicCompletion K) _ _
        (adicCompletionPadicAlgebra p 𝔭 hp𝔭).toModule b i) w) = w := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  let χF := continuousLocalCyclotomicCharacter p F
  let G := Field.absoluteGaloisGroup F
  rcases w with ⟨vw⟩
  induction vw using QuotientAddGroup.induction_on with
  | H z =>
    ext1
    let fc : ι → Z2 G (AdicTateTwist p 𝔭 hp𝔭 χF 1) := fun i ↦
      cocyclesMap2 G (PadicTateVector χF 1) G (AdicTateTwist p 𝔭 hp𝔭 χF 1)
        (ContinuousMonoidHom.id G) (embedPadicCoeff p 𝔭 hp𝔭 χF 1 (b i))
        ((AdicTateTwist.toAdicHomeomorph p 𝔭 hp𝔭 χF 1).symm.continuous.comp
          (((continuous_padicToAdicCompletion p 𝔭 hp𝔭).comp
            (PadicTateVector.toPadicHomeomorph χF 1).continuous).mul continuous_const))
        (fun _ x ↦ AdicTateTwist.ext (by simp [embedPadicCoeff, mul_assoc]))
        (cocyclesMap2 G (AdicTateTwist p 𝔭 hp𝔭 χF 1) G (PadicTateVector χF 1)
          (ContinuousMonoidHom.id G) (adicFuncCoeff p 𝔭 hp𝔭 χF 1 (b.coord i).toAddMonoidHom)
          ((PadicTateVector.toPadicHomeomorph χF 1).symm.continuous.comp
            ((continuous_adicPadicLinearMap p 𝔭 hp𝔭 (b.coord i)).comp
              (AdicTateTwist.toAdicHomeomorph p 𝔭 hp𝔭 χF 1).continuous))
          (adicFuncCoeff_smul p 𝔭 hp𝔭 χF 1 (b.coord i).toAddMonoidHom
            (toAddMonoidHom_padic_mul p 𝔭 hp𝔭 (b.coord i))) z)
    let valHom : AdicTateCohomologyH2 p 𝔭 hp𝔭 G χF 1 →+ H2 G (AdicTateTwist p 𝔭 hp𝔭 χF 1) :=
      ⟨⟨AdicTateCohomologyH2.val, rfl⟩, fun _ _ ↦ rfl⟩
    change valHom (∑ i : ι, _) = _
    rw [map_sum valHom]
    let qm := QuotientAddGroup.mk'
      ((B2 G (AdicTateTwist p 𝔭 hp𝔭 χF 1)).addSubgroupOf (Z2 G (AdicTateTwist p 𝔭 hp𝔭 χF 1)))
    have hterm : ∀ i : ι, valHom (embedPadicToAdicH2 p 𝔭 hp𝔭 χF 1 (b i)
        (adicLinMapH2 p 𝔭 hp𝔭 (b.coord i) ⟨(z : H2 G _)⟩)) = qm (fc i) := fun i ↦ by
      dsimp only [valHom, adicLinMapH2, embedPadicToAdicH2, adicFunctionalMapH2,
        AddMonoidHom.coe_mk, ZeroHom.coe_mk, fc, qm]
      erw [explicitMap2_mk, explicitMap2_mk]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← map_sum qm]
    refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
    have hsum := congrFun (map_sum (AddSubgroup.subtype _) fc Finset.univ) (g, h)
    simp only [AddSubgroup.coe_subtype, Finset.sum_apply] at hsum
    rw [hsum]
    ext1
    let valT : AdicTateTwist p 𝔭 hp𝔭 χF 1 →+ 𝔭.adicCompletion K :=
      ⟨⟨AdicTateTwist.val, rfl⟩, fun _ _ ↦ rfl⟩
    change valT (∑ i : ι, _) = ((z : _ → AdicTateTwist p 𝔭 hp𝔭 χF 1) (g, h)).val
    rw [map_sum valT]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (b.sum_repr _)
    dsimp only [fc]
    erw [cocyclesMap2_apply, cocyclesMap2_apply]
    change padicToAdicCompletion p 𝔭 hp𝔭
        (b.coord i ((z : G × G → AdicTateTwist p 𝔭 hp𝔭 χF 1) (g, h)).val) * b i =
      (b.repr ((z : G × G → AdicTateTwist p 𝔭 hp𝔭 χF 1) (g, h)).val i) • b i
    rw [b.coord_apply]
    rfl

/-- Underlying additive map of the local `𝔭`-adic Tate–Hasse isomorphism. -/
@[expose] def localAdicHasseAddHom {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1 →+ 𝔭.adicCompletion K := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
    finiteDimensional_adicCompletion_over_padic p 𝔭 hp𝔭
  let ι := Module.Basis.ofVectorSpaceIndex ℚ_[p] (𝔭.adicCompletion K)
  let instFin : Fintype ι := Fintype.ofFinite ι
  let b := Module.Basis.ofVectorSpace ℚ_[p] (𝔭.adicCompletion K)
  exact
    { toFun := fun w ↦ ∑ i : ι,
        (localPadicHasseLinearEquiv hζ (adicLinMapH2 p 𝔭 hp𝔭 (b.coord i) w)) • b i
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib] }

private lemma localAdicHasseAddHom_embed {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) (v : 𝔭.adicCompletion K)
    (u : PadicTateH2 (Field.absoluteGaloisGroup F) (continuousLocalCyclotomicCharacter p F) 1) :
    localAdicHasseAddHom p 𝔭 hp𝔭 hζ
        (embedPadicToAdicH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) 1 v u) =
      padicToAdicCompletion p 𝔭 hp𝔭 (localPadicHasseLinearEquiv hζ u) * v := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
    finiteDimensional_adicCompletion_over_padic p 𝔭 hp𝔭
  let ι := Module.Basis.ofVectorSpaceIndex ℚ_[p] (𝔭.adicCompletion K)
  let instFin : Fintype ι := Fintype.ofFinite ι
  let b := Module.Basis.ofVectorSpace ℚ_[p] (𝔭.adicCompletion K)
  have hterm : ∀ i : ι,
      (localPadicHasseLinearEquiv hζ
        (adicLinMapH2 p 𝔭 hp𝔭 (b.coord i)
          (embedPadicToAdicH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) 1 v u))) • b i =
      (localPadicHasseLinearEquiv hζ u) • ((b.repr v i) • b i) := fun i ↦ by
    dsimp only [adicLinMapH2]
    rw [adicFunctionalMapH2_embedPadicToAdicH2, LinearMap.toAddMonoidHom_coe, b.coord_apply,
      map_smul, smul_eq_mul, mul_comm (b.repr v i), smul_smul]
  change ∑ i : ι, _ = (localPadicHasseLinearEquiv hζ u) • v
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.smul_sum, b.sum_repr]

private lemma apply_localAdicHasseAddHom {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ) (φ : 𝔭.adicCompletion K →+ ℚ_[p]) (hφ_cont : Continuous φ)
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x)
    (w : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1) :
    φ (localAdicHasseAddHom p 𝔭 hp𝔭 hζ w) =
      localPadicHasseLinearEquiv hζ
        (adicFunctionalMapH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) 1
          φ hφ_cont hφ_padic w) := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
    finiteDimensional_adicCompletion_over_padic p 𝔭 hp𝔭
  let ι := Module.Basis.ofVectorSpaceIndex ℚ_[p] (𝔭.adicCompletion K)
  let instFin : Fintype ι := Fintype.ofFinite ι
  let b := Module.Basis.ofVectorSpace ℚ_[p] (𝔭.adicCompletion K)
  have hsum := sum_embed_coord_adicTateCohomologyH2 p 𝔭 hp𝔭 b w
  conv_lhs => rw [← hsum]
  conv_rhs => rw [← hsum]
  rw [map_sum (localAdicHasseAddHom p 𝔭 hp𝔭 hζ), map_sum φ,
    map_sum (adicFunctionalMapH2 p 𝔭 hp𝔭 _ 1 φ hφ_cont hφ_padic),
    map_sum (localPadicHasseLinearEquiv hζ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localAdicHasseAddHom_embed, hφ_padic, adicFunctionalMapH2_embedPadicToAdicH2,
    (localPadicHasseLinearEquiv hζ).map_smul, smul_eq_mul, mul_comm]

/-- **Local $\mathfrak{p}$-Adic Tate–Hasse Invariant Isomorphism**:
$H^2_{\mathrm{cont}}(G_F, K_{\mathfrak{p}}(1)) \xrightarrow{\sim}_{K_{\mathfrak{p}}}
K_{\mathfrak{p}}$ over every characteristic-zero nonarchimedean local field $F$, uniquely
characterized by commuting with every `ℚ_[p]`-linear functional on `𝔭.adicCompletion K`. -/
@[expose]
def localAdicHasseLinearEquiv {ζ : ℕ → SeparableClosure F} (hζ : IsCompatibleRootTower p ζ) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
        (continuousLocalCyclotomicCharacter p F) 1 ≃ₗ[𝔭.adicCompletion K]
      𝔭.adicCompletion K := by
  let instAlg : Algebra ℚ_[p] (𝔭.adicCompletion K) := adicCompletionPadicAlgebra p 𝔭 hp𝔭
  have : FiniteDimensional ℚ_[p] (𝔭.adicCompletion K) :=
    finiteDimensional_adicCompletion_over_padic p 𝔭 hp𝔭
  let ι := Module.Basis.ofVectorSpaceIndex ℚ_[p] (𝔭.adicCompletion K)
  let instFin : Fintype ι := Fintype.ofFinite ι
  let b := Module.Basis.ofVectorSpace ℚ_[p] (𝔭.adicCompletion K)
  let χF := continuousLocalCyclotomicCharacter p F
  let fwdLin :
      AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F) χF 1 →ₗ[𝔭.adicCompletion K]
        𝔭.adicCompletion K :=
    { localAdicHasseAddHom p 𝔭 hp𝔭 hζ with
      map_smul' := fun a w ↦ by
        simp only [RingHom.id_apply]
        refine b.ext_elem fun i ↦ ?_
        let φa : (𝔭.adicCompletion K) →ₗ[ℚ_[p]] ℚ_[p] :=
          (b.coord i).comp (LinearMap.mulLeft ℚ_[p] a)
        have hsmul_func :
            adicLinMapH2 p 𝔭 hp𝔭 (b.coord i) (a • w) = adicLinMapH2 p 𝔭 hp𝔭 φa w := by
          rcases w with ⟨vw⟩
          induction vw using QuotientAddGroup.induction_on with
          | H z =>
            ext1
            dsimp only [adicLinMapH2, adicFunctionalMapH2, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [AdicTateCohomologyH2.val_smul]
            erw [explicitMap2_mk, explicitMap2_mk, explicitMap2_mk]
            refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
            erw [cocyclesMap2_apply, cocyclesMap2_apply, cocyclesMap2_apply]
            rfl
        have h1 := apply_localAdicHasseAddHom p 𝔭 hp𝔭 hζ (b.coord i).toAddMonoidHom
          (continuous_adicPadicLinearMap p 𝔭 hp𝔭 (b.coord i))
          (toAddMonoidHom_padic_mul p 𝔭 hp𝔭 (b.coord i)) (a • w)
        have h2 := apply_localAdicHasseAddHom p 𝔭 hp𝔭 hζ φa.toAddMonoidHom
          (continuous_adicPadicLinearMap p 𝔭 hp𝔭 φa)
          (toAddMonoidHom_padic_mul p 𝔭 hp𝔭 φa) w
        change b.coord i (localAdicHasseAddHom p 𝔭 hp𝔭 hζ (a • w)) =
          φa (localAdicHasseAddHom p 𝔭 hp𝔭 hζ w)
        exact h1.trans ((congrArg (localPadicHasseLinearEquiv hζ) hsmul_func).trans h2.symm) }
  exact LinearEquiv.ofBijective fwdLin
    ⟨(injective_iff_map_eq_zero _).mpr fun w hw ↦ by
      rw [← sum_embed_coord_adicTateCohomologyH2 p 𝔭 hp𝔭 b w]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : localPadicHasseLinearEquiv hζ (adicLinMapH2 p 𝔭 hp𝔭 (b.coord i) w) = 0 := by
        have happ := apply_localAdicHasseAddHom p 𝔭 hp𝔭 hζ (b.coord i).toAddMonoidHom
          (continuous_adicPadicLinearMap p 𝔭 hp𝔭 (b.coord i))
          (toAddMonoidHom_padic_mul p 𝔭 hp𝔭 (b.coord i)) w
        dsimp only [adicLinMapH2]
        rw [← happ]
        change b.coord i (fwdLin w) = 0
        rw [hw, map_zero]
      rw [(localPadicHasseLinearEquiv hζ).map_eq_zero_iff.mp hi, map_zero],
     fun a ↦
      ⟨embedPadicToAdicH2 p 𝔭 hp𝔭 χF 1 a ((localPadicHasseLinearEquiv hζ).symm 1), by
        change localAdicHasseAddHom p 𝔭 hp𝔭 hζ _ = a
        rw [localAdicHasseAddHom_embed, LinearEquiv.apply_symm_apply, map_one, one_mul]⟩⟩

/-- **Universal Functional Duality for `localAdicHasseLinearEquiv`**: for every continuous
`ℚ_[p]`-linear functional `φ : 𝔭.adicCompletion K →+ ℚ_[p]`, applying `φ` to
`localAdicHasseLinearEquiv` equals `localPadicHasseLinearEquiv` applied to `φ_* w`. -/
theorem apply_localAdicHasseLinearEquiv {ζ : ℕ → SeparableClosure F}
    (hζ : IsCompatibleRootTower p ζ)
    (φ : 𝔭.adicCompletion K →+ ℚ_[p]) (hφ_cont : Continuous φ)
    (hφ_padic : ∀ (c : ℚ_[p]) (x : 𝔭.adicCompletion K),
      φ (padicToAdicCompletion p 𝔭 hp𝔭 c * x) = c * φ x)
    (w : AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup F)
      (continuousLocalCyclotomicCharacter p F) 1) :
    φ (localAdicHasseLinearEquiv p 𝔭 hp𝔭 hζ w) =
      localPadicHasseLinearEquiv hζ
        (adicFunctionalMapH2 p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) 1
          φ hφ_cont hφ_padic w) :=
  apply_localAdicHasseAddHom p 𝔭 hp𝔭 hζ φ hφ_cont hφ_padic w

end LocalAdicEquiv

end LocalAdicHasse

/-! ### 3. Sah's Central Vanishing Lemma and Unramified Local `H²` Vanishing Away from `p` -/

section UnramifiedVanishing

/-- Quotient action of `G ⧸ N` on the invariants `FixedPoints.addSubgroup N M` is jointly
continuous for any topological `G`-module `M`. -/
scoped instance instContinuousSMulQuotientFixedPoints (G : Type*) [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (M : Type*) [AddCommGroup M] [TopologicalSpace M]
    [DistribMulAction G M] [ContinuousSMul G M] (N : Subgroup G) [N.Normal] :
    ContinuousSMul (G ⧸ N) (FixedPoints.addSubgroup N M) := by
  refine ⟨?_⟩
  have hq : Topology.IsQuotientMap
      (Prod.map (QuotientGroup.mk : G → G ⧸ N)
        (id : FixedPoints.addSubgroup N M → FixedPoints.addSubgroup N M)) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := N)).prodMap IsOpenQuotientMap.id |>.isQuotientMap
  rw [hq.continuous_iff]
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  exact (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).congr fun ⟨_, _⟩ ↦ rfl

/-- **Sah's Central-Element Vanishing Theorem for Continuous `H²`**: if a central element `γ` of a
topological group `Γ` acts on a topological `R`-module `V` as multiplication by a scalar `c : R`
such that `c - 1` is a unit of `R`, then `ContCohomology.H2 Γ V` is a subsingleton. -/
theorem subsingleton_H2_of_central_smul_sub_one_isUnit
    {R : Type*} [CommRing R] {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
    {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module R V] [ContinuousConstSMul R V] [DistribMulAction Γ V] [ContinuousSMul Γ V]
    [SMulCommClass Γ R V] (γ : Γ) (hγ : ∀ g : Γ, γ * g = g * γ) (c : R)
    (hc : ∀ v : V, γ • v = c • v) (hunit : IsUnit (c - 1)) :
    Subsingleton (H2 Γ V) := by
  obtain ⟨u, hu⟩ := hunit
  refine subsingleton_iff_forall_eq 0 |>.mpr fun w ↦ ?_
  induction w using QuotientAddGroup.induction_on with
  | H z =>
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, mem_B2_iff']
    have hz_cont : Continuous (z : Γ × Γ → V) := (mem_Z2_iff.mp z.2).1
    have hz_coc : groupCohomology.IsCocycle₂ (z : Γ × Γ → V) := (mem_Z2_iff.mp z.2).2
    let ψ : Γ → V := fun x ↦ ((u⁻¹ : Rˣ) : R) • ((z : Γ × Γ → V) (γ, x) - (z : Γ × Γ → V) (x, γ))
    have hψ_cont : Continuous ψ :=
      continuous_const_smul ((u⁻¹ : Rˣ) : R) |>.comp <|
        (hz_cont.comp (continuous_const.prodMk continuous_id)).sub
          (hz_cont.comp (continuous_id.prodMk continuous_const))
    refine ⟨ψ, hψ_cont, fun g h ↦ ?_⟩
    let f : Γ × Γ → V := z
    have s1 : f (g * γ, h) + f (γ, g) - (γ • f (g, h) + f (γ, g * h)) = 0 := by
      have eq1 := hz_coc γ g h
      rw [hγ g] at eq1
      exact sub_eq_zero.mpr eq1
    have s2 : f (g * γ, h) + f (g, γ) - (g • f (γ, h) + f (g, h * γ)) = 0 := by
      have eq2 := hz_coc g γ h
      rw [hγ h] at eq2
      exact sub_eq_zero.mpr eq2
    have s3 : f (g * h, γ) + f (g, h) - (g • f (h, γ) + f (g, h * γ)) = 0 :=
      sub_eq_zero.mpr (hz_coc g h γ)
    have htel : g • (f (γ, h) - f (h, γ)) - (f (γ, g * h) - f (g * h, γ)) +
        (f (γ, g) - f (g, γ)) = (c - 1) • f (g, h) := by
      have hid : (g • (f (γ, h) - f (h, γ)) - (f (γ, g * h) - f (g * h, γ)) +
          (f (γ, g) - f (g, γ))) - (γ • f (g, h) - f (g, h)) =
          (f (g * γ, h) + f (γ, g) - (γ • f (g, h) + f (γ, g * h))) -
            (f (g * γ, h) + f (g, γ) - (g • f (γ, h) + f (g, h * γ))) +
            (f (g * h, γ) + f (g, h) - (g • f (h, γ) + f (g, h * γ))) := by
        rw [smul_sub]
        abel
      rw [s1, s2, s3] at hid
      have hzero : g • (f (γ, h) - f (h, γ)) - (f (γ, g * h) - f (g * h, γ)) +
          (f (γ, g) - f (g, γ)) = γ • f (g, h) - f (g, h) :=
        sub_eq_zero.mp (hid.trans (by abel))
      rw [hzero, hc, sub_smul, one_smul]
    dsimp only [ψ]
    change g • (((u⁻¹ : Rˣ) : R) • (f (γ, h) - f (h, γ))) -
        ((u⁻¹ : Rˣ) : R) • (f (γ, g * h) - f (g * h, γ)) +
        ((u⁻¹ : Rˣ) : R) • (f (γ, g) - f (g, γ)) = f (g, h)
    rw [smul_comm g ((u⁻¹ : Rˣ) : R), ← smul_sub, ← smul_add, htel, ← hu, smul_smul,
      Units.inv_mul, one_smul]

private lemma frob_cyclotomic_zpow_sub_one_ne_zero (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hpF : p.Coprime (ringChar 𝓀[F])) {φ : Field.absoluteGaloisGroup F}
    (hφ : IsArithFrobeniusLift F φ) {r : ℤ} (hr : r ≠ 0) :
    (((continuousLocalCyclotomicCharacter p F φ ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) - 1 ≠ 0 := by
  have hunit_coe : (((continuousLocalCyclotomicCharacter p F φ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      (Nat.card 𝓀[F] : ℚ_[p]) := by
    rw [continuousLocalCyclotomicCharacter_apply, hφ.coe_localCyclotomicCharacter p hpF,
      PadicInt.coe_natCast]
  have hc_eq : (((continuousLocalCyclotomicCharacter p F φ ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) =
      ((Nat.card 𝓀[F] : ℚ_[p]) ^ r) := by
    rcases le_or_gt 0 r with hr0 | hr0
    · lift r to ℕ using hr0
      rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, PadicInt.coe_pow, hunit_coe]
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = -(k : ℤ) := ⟨(-r).toNat, by omega⟩
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hmul : (((continuousLocalCyclotomicCharacter p F φ ^ k : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
          ((((continuousLocalCyclotomicCharacter p F φ ^ k : ℤ_[p]ˣ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :
            ℚ_[p]) = 1 := by
        rw [← PadicInt.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, PadicInt.coe_one]
      rw [Units.val_pow_eq_pow_val, PadicInt.coe_pow, hunit_coe] at hmul
      exact eq_inv_of_mul_eq_one_right hmul
  rw [hc_eq]
  have hrat_ne : ((Nat.card 𝓀[F] : ℚ) ^ r) - 1 ≠ 0 := by
    intro h
    have h1 : (Nat.card 𝓀[F] : ℚ) ^ r = 1 := sub_eq_zero.mp h
    have hq1 : (1 : ℚ) < (Nat.card 𝓀[F] : ℚ) := by
      have : (2 : ℚ) ≤ (Nat.card 𝓀[F] : ℚ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
      linarith
    rcases lt_or_gt_of_ne hr with hneg | hpos
    · exact ne_of_lt (zpow_lt_one_of_neg₀ hq1 hneg) h1
    · exact ne_of_gt (one_lt_zpow₀ hq1 hpos) h1
  simpa using (Rat.cast_ne_zero (α := ℚ_[p]).mpr hrat_ne)

private lemma subsingleton_unramified_H2_of_trivial_inertia
    {R : Type*} [CommRing R] {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [Module R M] [ContinuousConstSMul R M]
    [DistribMulAction (Field.absoluteGaloisGroup F) M]
    [ContinuousSMul (Field.absoluteGaloisGroup F) M]
    [SMulCommClass (Field.absoluteGaloisGroup F) R M]
    (htriv : ∀ (σ : inertiaSubgroup F) (x : M), σ • x = x)
    (hfrob : ∀ φ : Field.absoluteGaloisGroup F, IsArithFrobeniusLift F φ →
      ∃ c : R, IsUnit (c - 1) ∧ ∀ x : M, φ • x = c • x) :
    Subsingleton (H2 (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F)
      (FixedPoints.addSubgroup (inertiaSubgroup F) M)) := by
  let V := FixedPoints.addSubgroup (inertiaSubgroup F) M
  let modV : Module R V :=
    { smul := fun c v ↦ ⟨c • v.1, (FixedPoints.mem_addSubgroup _ _ _).mpr fun σ ↦ htriv σ _⟩
      one_smul := fun v ↦ Subtype.ext (one_smul R v.1)
      mul_smul := fun a b v ↦ Subtype.ext (mul_smul a b v.1)
      smul_zero := fun c ↦ Subtype.ext (smul_zero c)
      smul_add := fun c x y ↦ Subtype.ext (smul_add c x.1 y.1)
      add_smul := fun a b v ↦ Subtype.ext (add_smul a b v.1)
      zero_smul := fun v ↦ Subtype.ext (zero_smul R v.1) }
  have : ContinuousConstSMul R V :=
    ⟨fun c ↦ Topology.IsInducing.subtypeVal.continuous_iff.mpr
      ((continuous_const_smul c).comp continuous_subtype_val)⟩
  have : SMulCommClass (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F) R V :=
    ⟨fun g c v ↦ QuotientGroup.induction_on g fun σ ↦ Subtype.ext (smul_comm σ c v.1)⟩
  obtain ⟨φ, hφ⟩ := exists_isArithFrobeniusLift F
  obtain ⟨c, hunit, hc⟩ := hfrob φ hφ
  let γ : Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F := QuotientGroup.mk φ
  have hcomm : ∀ g : Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F, γ * g = g * γ := fun g ↦ by
    apply (quotientInertiaSubgroupEquiv F).injective
    rw [map_mul, map_mul]
    exact mul_comm' _ _
  exact @subsingleton_H2_of_central_smul_sub_one_isUnit R _ _ _ _ _ V _ _ _ modV _ _ _ _
    γ hcomm c (fun v ↦ Subtype.ext (hc v.1)) hunit

/-- **Unramified `H²` Vanishing for `PadicTateVector` Away from `p`**: over any nonarchimedean
local field `F` with `p.Coprime (ringChar 𝓀[F])` and nonzero twist `r ≠ 0`,
`H²(G_F ⧸ I_F, ℚ_p(r)^{I_F})` is trivial. -/
theorem subsingleton_unramified_H2_padicTateVector (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hpF : p.Coprime (ringChar 𝓀[F])) {r : ℤ} (hr : r ≠ 0) :
    Subsingleton (H2 (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F)
      (FixedPoints.addSubgroup (inertiaSubgroup F)
        (PadicTateVector (continuousLocalCyclotomicCharacter p F) r))) :=
  subsingleton_unramified_H2_of_trivial_inertia (R := ℚ_[p])
    (fun σ x ↦ PadicTateVector.ext <| by
      rw [Subgroup.smul_def, padicTateVector_val_smul, continuousLocalCyclotomicCharacter_apply,
        localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup p hpF σ.2]
      simp)
    (fun φ hφ ↦ ⟨(((continuousLocalCyclotomicCharacter p F φ ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]),
      IsUnit.mk0 _ (frob_cyclotomic_zpow_sub_one_ne_zero p hpF hφ hr), fun _ ↦ rfl⟩)

/-- **Unramified `H²` Vanishing for `AdicTateTwist` Away from `p`**: over any nonarchimedean
local field `F` with `p.Coprime (ringChar 𝓀[F])` and nonzero twist `r ≠ 0`,
`H²(G_F ⧸ I_F, K_𝔭(r)^{I_F})` is trivial. -/
theorem subsingleton_unramified_H2_adicTateTwist (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hpF : p.Coprime (ringChar 𝓀[F])) {r : ℤ} (hr : r ≠ 0) :
    Subsingleton (H2 (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F)
      (FixedPoints.addSubgroup (inertiaSubgroup F)
        (AdicTateTwist p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) r))) :=
  subsingleton_unramified_H2_of_trivial_inertia (R := 𝔭.adicCompletion K)
    (fun σ x ↦ AdicTateTwist.ext <| by
      rw [Subgroup.smul_def, adicTateTwist_val_smul, continuousLocalCyclotomicCharacter_apply,
        localCyclotomicCharacter_eq_one_of_mem_inertiaSubgroup p hpF σ.2]
      simp)
    (fun φ hφ ↦
      let c0 : ℚ_[p] := (((continuousLocalCyclotomicCharacter p F φ ^ r : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
      ⟨padicToAdicCompletion p 𝔭 hp𝔭 c0,
        IsUnit.mk0 _ <| by
          rw [show padicToAdicCompletion p 𝔭 hp𝔭 c0 - 1 =
            padicToAdicCompletion p 𝔭 hp𝔭 (c0 - 1) by simp]
          exact (map_ne_zero (padicToAdicCompletion p 𝔭 hp𝔭)).mpr
            (frob_cyclotomic_zpow_sub_one_ne_zero p hpF hφ hr),
        fun _ ↦ rfl⟩)

/-- Degree-two inflation from `G_F ⧸ I_F` into `AdicTateTwist p 𝔭 hp𝔭 χ_F r` vanishes identically
whenever `p.Coprime (ringChar 𝓀[F])` and `r ≠ 0`. -/
theorem explicitInfl2_inertiaSubgroup_adicTateTwist_eq_zero (p : ℕ) [Fact p.Prime]
    {K : Type*} [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal)
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hpF : p.Coprime (ringChar 𝓀[F])) {r : ℤ} (hr : r ≠ 0)
    (u : H2 (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F)
      (FixedPoints.addSubgroup (inertiaSubgroup F)
        (AdicTateTwist p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) r))) :
    explicitInfl2 (Field.absoluteGaloisGroup F)
      (AdicTateTwist p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) r)
      (inertiaSubgroup F) u = 0 := by
  have : Subsingleton (H2 (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F)
      (FixedPoints.addSubgroup (inertiaSubgroup F)
        (AdicTateTwist p 𝔭 hp𝔭 (continuousLocalCyclotomicCharacter p F) r))) :=
    subsingleton_unramified_H2_adicTateTwist p 𝔭 hp𝔭 hpF hr
  rw [Subsingleton.elim u 0, map_zero]

/-- Degree-two inflation from `G_F ⧸ I_F` into `PadicTateVector χ_F r` vanishes identically
whenever `p.Coprime (ringChar 𝓀[F])` and `r ≠ 0`. -/
theorem explicitInfl2_inertia_padicTateVector_eq_zero (p : ℕ) [Fact p.Prime]
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (hpF : p.Coprime (ringChar 𝓀[F])) {r : ℤ} (hr : r ≠ 0)
    (u : H2 (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F)
      (FixedPoints.addSubgroup (inertiaSubgroup F)
        (PadicTateVector (continuousLocalCyclotomicCharacter p F) r))) :
    explicitInfl2 (Field.absoluteGaloisGroup F)
      (PadicTateVector (continuousLocalCyclotomicCharacter p F) r)
      (inertiaSubgroup F) u = 0 := by
  have : Subsingleton (H2 (Field.absoluteGaloisGroup F ⧸ inertiaSubgroup F)
      (FixedPoints.addSubgroup (inertiaSubgroup F)
        (PadicTateVector (continuousLocalCyclotomicCharacter p F) r))) :=
    subsingleton_unramified_H2_padicTateVector p hpF hr
  rw [Subsingleton.elim u 0, map_zero]

end UnramifiedVanishing

/-! ### 4. Concrete `0`-Axiom Rational and Adic Local Hasse Producers -/

section ConcreteLocalProducers

/-- First concrete standard-axiom rational local `H²(ℚ_q, ℚ_p(1))` producer (`inv = 1`). -/
@[expose] def padicLocalFundamentalClass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[q]) (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 :=
  (localPadicHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).symm 1
/-- Second concrete standard-axiom rational local `H²(ℚ_q, ℚ_p(1))` producer (`inv = p⁻¹`). -/
@[expose] def padicLocalScaledClass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[q]) (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 :=
  (localPadicHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).symm
    ((p : ℚ_[p])⁻¹)
/-- First concrete standard-axiom adic local `H²(ℚ_q, K_𝔭(1))` producer (`inv = 1`). -/
@[expose]
def adicLocalFundamentalClass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ_[q])
      (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 :=
  (localAdicHasseLinearEquiv p 𝔭 hp𝔭
    (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).symm 1
/-- Second concrete standard-axiom adic local `H²(ℚ_q, K_𝔭(1))` producer (`inv = p`). -/
@[expose] def adicLocalScaledClass (p q : ℕ) [Fact p.Prime] [Fact q.Prime] {K : Type*} [Field K]
    [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K)) (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    AdicTateCohomologyH2 p 𝔭 hp𝔭 (Field.absoluteGaloisGroup ℚ_[q])
      (continuousLocalCyclotomicCharacter p ℚ_[q]) 1 :=
  (localAdicHasseLinearEquiv p 𝔭 hp𝔭
    (isCompatibleRootTower_chosenPadicCompatibleRoots p q)).symm (p : 𝔭.adicCompletion K)

/-- Non-vanishing and distinctness of the general-prime rational local Hasse producers. -/
theorem padicLocalHasse_producers_distinct_nonzero (p q : ℕ) [hp : Fact p.Prime] [Fact q.Prime] :
    padicLocalFundamentalClass p q ≠ 0 ∧ padicLocalScaledClass p q ≠ 0 ∧
      padicLocalFundamentalClass p q ≠ padicLocalScaledClass p q := by
  let ep := localPadicHasseLinearEquiv (isCompatibleRootTower_chosenPadicCompatibleRoots p q)
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨fun h ↦ by simpa [padicLocalFundamentalClass] using congrArg ep h,
    fun h ↦ inv_ne_zero hp_ne (by simpa [padicLocalScaledClass] using congrArg ep h), fun h ↦ ?_⟩
  have h1p : (1 : ℚ_[p]) = (p : ℚ_[p])⁻¹ := by
    simpa [padicLocalFundamentalClass, padicLocalScaledClass] using congrArg ep h
  have hp1 : (p : ℚ_[p]) = 1 := by
    simpa [mul_inv_cancel₀ hp_ne] using congrArg ((p : ℚ_[p]) * ·) h1p
  exact hp.out.ne_one (Nat.cast_injective (R := ℚ_[p]) (by simpa using hp1))
/-- Non-vanishing and distinctness of the general-prime `𝔭`-adic local Hasse producers. -/
theorem adicLocalHasse_producers_distinct_nonzero (p q : ℕ) [hp : Fact p.Prime] [Fact q.Prime]
    {K : Type*} [Field K] [NumberField K] (𝔭 : HeightOneSpectrum (𝓞 K))
    (hp𝔭 : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    adicLocalFundamentalClass p q 𝔭 hp𝔭 ≠ 0 ∧ adicLocalScaledClass p q 𝔭 hp𝔭 ≠ 0 ∧
      adicLocalFundamentalClass p q 𝔭 hp𝔭 ≠ adicLocalScaledClass p q 𝔭 hp𝔭 := by
  let ea := localAdicHasseLinearEquiv p 𝔭 hp𝔭
    (isCompatibleRootTower_chosenPadicCompatibleRoots p q)
  refine ⟨fun h ↦ by simpa [adicLocalFundamentalClass] using congrArg ea h,
    fun h ↦ hp.out.ne_zero (by simpa [adicLocalScaledClass] using congrArg ea h), fun h ↦ ?_⟩
  exact hp.out.ne_one (by
    simpa [adicLocalFundamentalClass, adicLocalScaledClass] using congrArg ea h.symm)

/-- Chosen height-one prime ideal of `𝓞 ℚ` above the rational prime `3`. -/
@[expose] def chosenRatPrimeThree : HeightOneSpectrum (𝓞 ℚ) :=
  Classical.choose (exists_heightOneSpectrum_above_prime (L := ℚ) Nat.prime_three)
/-- Membership of `(3 : 𝓞 ℚ)` in `chosenRatPrimeThree.asIdeal`. -/
theorem three_mem_chosenRatPrimeThree : (3 : 𝓞 ℚ) ∈ chosenRatPrimeThree.asIdeal :=
  Classical.choose_spec (exists_heightOneSpectrum_above_prime (L := ℚ) Nat.prime_three)
/-- First closed `0`-binder ground `PadicTateVector` producer over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose]
def padicTateVectorUnit : PadicTateVector (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 := ⟨1⟩
/-- Second closed `0`-binder ground `PadicTateVector` producer over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose]
def padicTateVectorInvThree : PadicTateVector (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 :=
  ⟨(3 : ℚ_[3])⁻¹⟩

/-- Non-vanishing and distinctness of the closed `0`-binder `PadicTateVector` producers. -/
theorem padicTateVector_producers_distinct_nonzero :
    padicTateVectorUnit ≠ 0 ∧ padicTateVectorInvThree ≠ 0 ∧
      padicTateVectorUnit ≠ padicTateVectorInvThree := by
  have h3_ne0 : (3 : ℚ_[3]) ≠ 0 := by norm_num
  refine ⟨fun h ↦ one_ne_zero (congrArg PadicTateVector.val h),
    fun h ↦ inv_ne_zero h3_ne0 (congrArg PadicTateVector.val h), fun h ↦ ?_⟩
  have hval : (1 : ℚ_[3]) = (3 : ℚ_[3])⁻¹ := congrArg PadicTateVector.val h
  have hmul : (3 : ℚ_[3]) = 1 := by
    simpa [mul_inv_cancel₀ h3_ne0] using congrArg ((3 : ℚ_[3]) * ·) hval
  exact (by norm_num : (3 : ℚ_[3]) ≠ 1) hmul

/-- First closed `0`-binder ground `PadicTateH2` producer over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose] def padicTernaryFundamentalClassTwo :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[2])
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 := padicLocalFundamentalClass 3 2
/-- Second closed `0`-binder ground `PadicTateH2` producer over $\mathbb{Q}_2$ at $p = 3$. -/
@[expose] def padicTernaryScaledClassTwo :
    PadicTateH2 (Field.absoluteGaloisGroup ℚ_[2])
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 := padicLocalScaledClass 3 2
/-- Non-vanishing and distinctness of the closed `0`-binder `PadicTateH2` producers. -/
theorem padicTernaryClassesTwo_distinct_nonzero :
    padicTernaryFundamentalClassTwo ≠ 0 ∧ padicTernaryScaledClassTwo ≠ 0 ∧
      padicTernaryFundamentalClassTwo ≠ padicTernaryScaledClassTwo :=
  padicLocalHasse_producers_distinct_nonzero 3 2

/-- First closed `0`-binder ground `AdicTateTwist` producer over $\mathbb{Q}$ at $p = 3$. -/
@[expose] def adicTateTwistUnit :
    AdicTateTwist 3 chosenRatPrimeThree three_mem_chosenRatPrimeThree
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 := ⟨1⟩
/-- Second closed `0`-binder ground `AdicTateTwist` producer over $\mathbb{Q}$ at $p = 3$. -/
@[expose] def adicTateTwistThree :
    AdicTateTwist 3 chosenRatPrimeThree three_mem_chosenRatPrimeThree
      (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 := ⟨3⟩
/-- Non-vanishing and distinctness of the closed `0`-binder `AdicTateTwist` producers. -/
theorem adicTateTwist_producers_distinct_nonzero :
    adicTateTwistUnit ≠ 0 ∧ adicTateTwistThree ≠ 0 ∧ adicTateTwistUnit ≠ adicTateTwistThree := by
  refine ⟨fun h ↦ one_ne_zero (congrArg AdicTateTwist.val h),
    fun h ↦ (by norm_num : (3 : chosenRatPrimeThree.adicCompletion ℚ) ≠ 0)
      (congrArg AdicTateTwist.val h),
    fun h ↦ (by norm_num : (1 : chosenRatPrimeThree.adicCompletion ℚ) ≠ 3)
      (congrArg AdicTateTwist.val h)⟩

/-- First closed `0`-binder ground `AdicTateCohomologyH2` producer over $\mathbb{Q}_2$ at
$p = 3$. -/
@[expose] def adicTernaryFundamentalClassTwo :
    AdicTateCohomologyH2 3 chosenRatPrimeThree three_mem_chosenRatPrimeThree
      (Field.absoluteGaloisGroup ℚ_[2]) (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 :=
  adicLocalFundamentalClass 3 2 chosenRatPrimeThree three_mem_chosenRatPrimeThree
/-- Second closed `0`-binder ground `AdicTateCohomologyH2` producer over $\mathbb{Q}_2$ at
$p = 3$. -/
@[expose] def adicTernaryScaledClassTwo :
    AdicTateCohomologyH2 3 chosenRatPrimeThree three_mem_chosenRatPrimeThree
      (Field.absoluteGaloisGroup ℚ_[2]) (continuousLocalCyclotomicCharacter 3 ℚ_[2]) 1 :=
  adicLocalScaledClass 3 2 chosenRatPrimeThree three_mem_chosenRatPrimeThree
/-- Non-vanishing and distinctness of the closed `0`-binder `AdicTateCohomologyH2` producers. -/
theorem adicTernaryClassesTwo_distinct_nonzero :
    adicTernaryFundamentalClassTwo ≠ 0 ∧ adicTernaryScaledClassTwo ≠ 0 ∧
      adicTernaryFundamentalClassTwo ≠ adicTernaryScaledClassTwo :=
  adicLocalHasse_producers_distinct_nonzero 3 2 chosenRatPrimeThree three_mem_chosenRatPrimeThree

end ConcreteLocalProducers

end PaperLib.NumberTheory.Iwasawa.BrauerReciprocityLaw

end
