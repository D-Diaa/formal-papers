/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.UnitaryCrystallineSelmer
public import PaperLib.NumberTheory.GaloisDeformation.PolarizedGroup
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CiWilesLenstra

import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Polarized Galois Cohomology Selmer Bounds, Inflation–Restriction, and Wiles–Lenstra Criteria
Textbook-general polarized Galois cohomology Selmer bounds, inflation–restriction embeddings of
finite unramified/crystalline and Tate–Shafarevich subquotient extension classes into the 3D
conjugate-self-dual adjoint Selmer group `H¹_pol(Γ, ad(r₀))`, and DVR cardinality, length,
Fitting-ideal, and Wiles–Lenstra numerical-criterion inequalities.
## Main definitions
* `QuotientFixedPoints`, `inflationCocycleLinearMap`, `inflationMap`,
  `unramifiedInflationEmbedding`, `shaInflationEmbedding`.
* `indexTwoConjInvolution`, `indexTwoCorestriction`, `indexTwoCohomologyEquivInvariants`,
  `polarizedCohomologyEquivEvenInvariants`.
* `polarizedSelmerLoc`, `polarizedSelmerModule`, `polarizedShaModule`,
  `polarizedCrystallineSelmerStructure`, `u3BlockDiagGL`, `u3UpperRightIncl`, `u3UpperRightProj`,
  `cohomMapEquivariant`, `u3BlockToPolarizedH1`, `cotangentMapOfAlgHom`.
## Main results
* `inflation_restriction_exact_general`, `normal_conj_mem`, `indexTwoCorestriction_comp_res`,
  `res_comp_indexTwoCorestriction`, `cohomPullback_indexTwo_injective_of_isUnit_two`.
* `u3BlockToPolarizedH1_leftInverse`, `u3BlockToPolarizedH1_injective`,
  `u3BlockToPolarizedH1_mem_unramifiedPolarizedSelmer`, `u3BlockToPolarizedH1_mem_polarizedSha`.
* `natCard_eq_resCard_pow_length_of_isLocalRing`, `dvr_fittingIdeal_zero_length_and_card`,
  `bijective_of_surjective_of_length_le`, `bijective_of_injective_of_length_le`.
* `wiles_lenstra_ci_numerical_criterion`, `u3_polarized_selmer_gma_bound_or_obstruction`,
  `u3_polarized_selmer_wiles_lenstra_criterion`.
-/

public section

noncomputable section

open scoped Matrix
open _root_.GaloisDeformation
open _root_.NumberTheory (IsOneCocycle FirstCohomology firstCohomologyMk firstCohomologyLinearMk
  firstCohomologyLinearMk_apply firstCohomologyLinearMk_surjective
  firstCohomologyMk_eq_zero_iff_exists oneCocycleSubmodule oneCoboundarySubmodule
  mem_oneCoboundarySubmodule_iff principalOneCoboundary_apply LinearSelmerStructure
  mem_selmerModule_iff tateShafarevichModule mem_tateShafarevichModule_iff
  tateShafarevichModule_le_selmerModule)
open _root_.NumberTheory.CrystallineGMASelmerFitting
open PaperLib.GaloisDeformation
open PaperLib.NumberTheory.GaloisDeformation.EndoCongruenceU3
open PaperLib.NumberTheory.GaloisDeformation.UnitarySelmerBridge
open PaperLib.NumberTheory.GaloisDeformation.UnitaryCrystallineSelmer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.CiWilesLenstra

namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching

/-! ### Section 1: General Inflation–Restriction Exact Sequence and Selmer Embeddings -/

section GeneralInflationRestriction

/-- The `Q`-module of `π.ker`-fixed points in a `G`-module `M` for a surjection `π : G ↠ Q`. -/
@[ext]
structure QuotientFixedPoints {G Q : Type*} [Group G] [Group Q] (π : G →* Q)
    (hπ : Function.Surjective π) (M : Type*) [AddCommGroup M] [DistribMulAction G M] where
  /-- Underlying `π.ker`-invariant element of `M`. -/
  val : M
  /-- Invariance under every element of `π.ker`. -/
  fixed : ∀ g ∈ π.ker, g • val = val

namespace QuotientFixedPoints

variable {R G Q M : Type*} [Group G] [Group Q] {π : G →* Q} {hπ : Function.Surjective π}
  [AddCommGroup M] [DistribMulAction G M]
/-- Pointwise additive commutative group structure on `QuotientFixedPoints π hπ M`. -/
instance instAddCommGroup : AddCommGroup (QuotientFixedPoints π hπ M) :=
  { zero := ⟨0, fun g _ ↦ smul_zero g⟩
    add := fun x y ↦ ⟨x.val + y.val, fun g hg ↦ by rw [smul_add, x.fixed g hg, y.fixed g hg]⟩
    neg := fun x ↦ ⟨-x.val, fun g hg ↦ by rw [smul_neg, x.fixed g hg]⟩
    sub := fun x y ↦ ⟨x.val - y.val, fun g hg ↦ by rw [smul_sub, x.fixed g hg, y.fixed g hg]⟩
    nsmul := fun k x ↦ ⟨k • x.val, fun g hg ↦ by rw [smul_comm, x.fixed g hg]⟩
    zsmul := fun k x ↦ ⟨k • x.val, fun g hg ↦ by rw [smul_comm, x.fixed g hg]⟩
    add_assoc := fun _ _ _ ↦ QuotientFixedPoints.ext (add_assoc _ _ _)
    zero_add := fun _ ↦ QuotientFixedPoints.ext (zero_add _)
    add_zero := fun _ ↦ QuotientFixedPoints.ext (add_zero _)
    nsmul_zero := fun _ ↦ QuotientFixedPoints.ext (zero_smul ℕ _)
    nsmul_succ := fun _ _ ↦ QuotientFixedPoints.ext (succ_nsmul _ _)
    sub_eq_add_neg := fun _ _ ↦ QuotientFixedPoints.ext (sub_eq_add_neg _ _)
    zsmul_zero' := fun _ ↦ QuotientFixedPoints.ext (zero_zsmul _)
    zsmul_succ' := fun _ _ ↦ QuotientFixedPoints.ext (SubNegMonoid.zsmul_succ' _ _)
    zsmul_neg' := fun _ _ ↦ QuotientFixedPoints.ext (SubNegMonoid.zsmul_neg' _ _)
    neg_add_cancel := fun _ ↦ QuotientFixedPoints.ext (neg_add_cancel _)
    add_comm := fun _ _ ↦ QuotientFixedPoints.ext (add_comm _ _) }
/-- Underlying value of `0 : QuotientFixedPoints π hπ M`. -/
@[simp] theorem val_zero : (0 : QuotientFixedPoints π hπ M).val = 0 := rfl
/-- Underlying value of `x + y`. -/
@[simp] theorem val_add (x y : QuotientFixedPoints π hπ M) : (x + y).val = x.val + y.val := rfl
/-- Underlying value of `x - y`. -/
@[simp] theorem val_sub (x y : QuotientFixedPoints π hπ M) : (x - y).val = x.val - y.val := rfl
private lemma choose_smul_fixed (g : G) {v : M} (hv : ∀ n ∈ π.ker, n • v = v) :
    (hπ (π g)).choose • v = g • v := by
  have hmem : g⁻¹ * (hπ (π g)).choose ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (hπ (π g)).choose_spec, inv_mul_cancel]
  rw [← mul_inv_cancel_left g (hπ (π g)).choose, mul_smul, hv _ hmem]
private lemma smul_fixed_ker (g : G) {v : M} (hv : ∀ n ∈ π.ker, n • v = v) :
    ∀ n ∈ π.ker, n • (g • v) = g • v := fun n hn ↦ by
  have hc : g⁻¹ * n * g ∈ π.ker := by
    rw [MonoidHom.mem_ker] at hn ⊢; rw [map_mul, map_mul, map_inv, hn, mul_one, inv_mul_cancel]
  rw [show n • (g • v) = (g * (g⁻¹ * n * g)) • v by rw [← mul_smul]; group, mul_smul, hv _ hc]
/-- Induced `Q`-action on `QuotientFixedPoints π hπ M` via any lift along `π : G ↠ Q`. -/
instance instDistribMulAction : DistribMulAction Q (QuotientFixedPoints π hπ M) where
  smul q x := ⟨(hπ q).choose • x.val, fun n hn ↦ by
    have hc : (hπ q).choose⁻¹ * n * (hπ q).choose ∈ π.ker := by
      rw [MonoidHom.mem_ker] at hn ⊢; rw [map_mul, map_mul, map_inv, hn, mul_one, inv_mul_cancel]
    rw [show n • ((hπ q).choose • x.val) = ((hπ q).choose * ((hπ q).choose⁻¹ * n * (hπ q).choose)) •
      x.val by rw [← mul_smul]; group, mul_smul, x.fixed _ hc]⟩
  one_smul x := QuotientFixedPoints.ext <| by
    change (hπ 1).choose • x.val = x.val
    rw [← map_one π, choose_smul_fixed (hπ := hπ) 1 x.fixed, one_smul]
  mul_smul q₁ q₂ x := QuotientFixedPoints.ext <| by
    obtain ⟨g₁, rfl⟩ := hπ q₁; obtain ⟨g₂, rfl⟩ := hπ q₂
    change (hπ (π g₁ * π g₂)).choose • x.val = (hπ (π g₁)).choose • ((hπ (π g₂)).choose • x.val)
    rw [← map_mul, choose_smul_fixed (hπ := hπ) (g₁ * g₂) x.fixed,
      choose_smul_fixed (hπ := hπ) g₂ x.fixed,
      choose_smul_fixed (hπ := hπ) g₁ (smul_fixed_ker g₂ x.fixed), mul_smul]
  smul_zero q := QuotientFixedPoints.ext <| smul_zero (hπ q).choose
  smul_add q x y := QuotientFixedPoints.ext <| smul_add (hπ q).choose x.val y.val
/-- Action of `π g : Q` on `QuotientFixedPoints π hπ M` coincides with the `G`-action of `g`. -/
@[simp] theorem val_smul_apply (g : G) (x : QuotientFixedPoints π hπ M) :
    (π g • x).val = g • x.val := choose_smul_fixed (hπ := hπ) g x.fixed
/-- Pointwise `R`-module structure on `QuotientFixedPoints π hπ M`. -/
instance instModule [Semiring R] [Module R M] [SMulCommClass G R M] :
    Module R (QuotientFixedPoints π hπ M) :=
  { smul := fun r x ↦ ⟨r • x.val, fun g hg ↦ by rw [smul_comm, x.fixed g hg]⟩
    one_smul := fun _ ↦ QuotientFixedPoints.ext (one_smul R _)
    mul_smul := fun _ _ _ ↦ QuotientFixedPoints.ext (mul_smul _ _ _)
    smul_zero := fun _ ↦ QuotientFixedPoints.ext (smul_zero _)
    smul_add := fun _ _ _ ↦ QuotientFixedPoints.ext (smul_add _ _ _)
    add_smul := fun _ _ _ ↦ QuotientFixedPoints.ext (add_smul _ _ _)
    zero_smul := fun _ ↦ QuotientFixedPoints.ext (zero_smul R _) }
/-- Underlying value of `r • x` (`r : R`). -/
@[simp] theorem val_smul_ring [Semiring R] [Module R M] [SMulCommClass G R M]
    (r : R) (x : QuotientFixedPoints π hπ M) : (r • x).val = r • x.val := rfl
/-- The `Q`-action on `QuotientFixedPoints π hπ M` commutes with `R`-scalar multiplication. -/
instance instSMulCommClass [Semiring R] [Module R M] [SMulCommClass G R M] :
    SMulCommClass Q R (QuotientFixedPoints π hπ M) where
  smul_comm q r x := QuotientFixedPoints.ext <| by
    obtain ⟨g, rfl⟩ := hπ q
    rw [val_smul_apply, val_smul_ring, val_smul_ring, val_smul_apply, smul_comm]
end QuotientFixedPoints

section InflationMaps
variable (R : Type*) [Ring R] {G Q : Type*} [Group G] [Group Q]
  (π : G →* Q) (hπ : Function.Surjective π)
  (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
/-- General inflation map on `1`-cocycles `Z¹(Q, M^{ker π}) →ₗ[R] Z¹(G, M)`. -/
def inflationCocycleLinearMap :
    oneCocycleSubmodule R Q (QuotientFixedPoints π hπ M) →ₗ[R] oneCocycleSubmodule R G M where
  toFun c := ⟨fun g ↦ (c.1 (π g)).val, fun g₁ g₂ ↦ by
    simpa only [map_mul, QuotientFixedPoints.val_add, QuotientFixedPoints.val_smul_apply] using
      congrArg QuotientFixedPoints.val (c.2 (π g₁) (π g₂))⟩
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl
/-- Evaluation of `inflationCocycleLinearMap` at `g : G`. -/
@[simp] theorem inflationCocycleLinearMap_apply
    (c : oneCocycleSubmodule R Q (QuotientFixedPoints π hπ M)) (g : G) :
    (inflationCocycleLinearMap R π hπ M c : G → M) g = (c.1 (π g)).val := by rfl
/-- General `R`-linear cohomology inflation map `H¹(Q, M^{ker π}) →ₗ[R] H¹(G, M)`. -/
def inflationMap : FirstCohomology Q (QuotientFixedPoints π hπ M) →ₗ[R] FirstCohomology G M :=
  Submodule.liftQ ((oneCoboundarySubmodule R Q (QuotientFixedPoints π hπ M)).comap
      (oneCocycleSubmodule R Q (QuotientFixedPoints π hπ M)).subtype)
    ((firstCohomologyLinearMk R G M).comp (inflationCocycleLinearMap R π hπ M)) fun c hc ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_oneCoboundarySubmodule_iff] at hc
      obtain ⟨m, hm⟩ := hc; rw [LinearMap.mem_ker, LinearMap.comp_apply,
        firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨m.val, fun g ↦ ?_⟩; rw [inflationCocycleLinearMap_apply]
      simpa only [principalOneCoboundary_apply, QuotientFixedPoints.val_sub,
        QuotientFixedPoints.val_smul_apply] using
        (congrArg QuotientFixedPoints.val (congrFun hm (π g))).symm
/-- Evaluation of `inflationMap` on a `1`-cocycle class. -/
theorem inflationMap_apply_mk (c : oneCocycleSubmodule R Q (QuotientFixedPoints π hπ M)) :
    inflationMap R π hπ M (firstCohomologyLinearMk R Q _ c) =
      firstCohomologyLinearMk R G M (inflationCocycleLinearMap R π hπ M c) := by rfl
/-- **General Inflation–Restriction Exact Sequence** (Serre, *Local Fields*, Ch. VII, §6, Prop. 4):
for surjective `π : G ↠ Q`, `inflationMap` is injective with image `ker (res : H¹(G) → H¹(ker π))`.
-/
theorem inflation_restriction_exact_general :
    Function.Injective (inflationMap R π hπ M) ∧
      LinearMap.range (inflationMap R π hπ M) =
        LinearMap.ker (cohomPullbackLinearMap R π.ker.subtype M) ∧
      Function.Exact (inflationMap R π hπ M) (cohomPullbackLinearMap R π.ker.subtype M) := by
  have hinj : Function.Injective (inflationMap R π hπ M) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := Q)
      (M := QuotientFixedPoints π hπ M) x
    rw [inflationMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists] at hx; obtain ⟨m, hm⟩ := hx
    have hm_fix : ∀ n ∈ π.ker, n • m = m := fun n hn ↦ by
      have h0 : (c.1 (π n)).val = n • m - m := by simpa using hm n
      rw [MonoidHom.mem_ker.mp hn, c.2.map_one, QuotientFixedPoints.val_zero] at h0
      exact sub_eq_zero.mp h0.symm
    rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨⟨m, hm_fix⟩, fun q ↦ QuotientFixedPoints.ext ?_⟩; obtain ⟨g, rfl⟩ := hπ q
    rw [QuotientFixedPoints.val_sub, QuotientFixedPoints.val_smul_apply]; simpa using hm g
  have hrange : LinearMap.range (inflationMap R π hπ M) =
      LinearMap.ker (cohomPullbackLinearMap R π.ker.subtype M) := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := Q)
        (M := QuotientFixedPoints π hπ M) y
      rw [LinearMap.mem_ker, inflationMap_apply_mk, cohomPullbackLinearMap_apply_mk,
        firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨0, fun n ↦ PullbackAction.ext ?_⟩
      rw [cocyclePullbackLinearMap_apply_val, inflationCocycleLinearMap_apply,
        PullbackAction.val_sub, PullbackAction.val_smul_group, PullbackAction.val_zero,
        Subgroup.coe_subtype, MonoidHom.mem_ker.mp n.2, c.2.map_one, QuotientFixedPoints.val_zero,
        smul_zero, sub_zero]
    · intro hx
      obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := G) (M := M) x
      rw [LinearMap.mem_ker, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
        firstCohomologyMk_eq_zero_iff_exists] at hx
      obtain ⟨m, hm⟩ := hx; let c' : G → M := fun g ↦ c.1 g - (g • m.val - m.val)
      have hc'_coc : IsOneCocycle G M c' := fun g₁ g₂ ↦ by
        simp only [c', c.2 g₁ g₂, smul_sub, mul_smul]; abel
      have hc'_ker : ∀ n ∈ π.ker, c' n = 0 := fun n hn ↦ by
        have hmn := congrArg PullbackAction.val (hm ⟨n, hn⟩)
        rw [cocyclePullbackLinearMap_apply_val, PullbackAction.val_sub,
          PullbackAction.val_smul_group] at hmn; exact sub_eq_zero.mpr hmn
      have hc'_right : ∀ g n, n ∈ π.ker → c' (g * n) = c' g := fun g n hn ↦ by
        rw [hc'_coc g n, hc'_ker n hn, smul_zero, add_zero]
      have hc'_fix : ∀ g n, n ∈ π.ker → n • c' g = c' g := fun g n hn ↦ by
        have hconj : g⁻¹ * n * g ∈ π.ker := by
          rw [MonoidHom.mem_ker] at hn ⊢
          rw [map_mul, map_mul, map_inv, hn, mul_one, inv_mul_cancel]
        rw [← show c' (n * g) = n • c' g by rw [hc'_coc n g, hc'_ker n hn, zero_add],
          show n * g = g * (g⁻¹ * n * g) by group, hc'_right g _ hconj]
      have hc'_desc : ∀ g₁ g₂, π g₁ = π g₂ → c' g₁ = c' g₂ := fun g₁ g₂ h12 ↦ by
        rw [show g₂ = g₁ * (g₁⁻¹ * g₂) by group, hc'_right g₁ _ (by
          rw [MonoidHom.mem_ker, map_mul, map_inv, h12, inv_mul_cancel])]
      let cQ : Q → QuotientFixedPoints π hπ M := fun q ↦ ⟨c' (hπ q).choose, hc'_fix _⟩
      have hcQ_eq : ∀ g, (cQ (π g)).val = c' g := fun g ↦ hc'_desc _ g (hπ (π g)).choose_spec
      have hcQ_coc : IsOneCocycle Q (QuotientFixedPoints π hπ M) cQ := fun q₁ q₂ ↦ by
        obtain ⟨g₁, rfl⟩ := hπ q₁; obtain ⟨g₂, rfl⟩ := hπ q₂; apply QuotientFixedPoints.ext
        rw [← map_mul, hcQ_eq, QuotientFixedPoints.val_add, QuotientFixedPoints.val_smul_apply,
          hcQ_eq, hcQ_eq]; exact hc'_coc g₁ g₂
      refine ⟨firstCohomologyLinearMk R Q _ ⟨cQ, hcQ_coc⟩, sub_eq_zero.mp ?_⟩
      rw [inflationMap_apply_mk, ← map_sub, firstCohomologyLinearMk_apply,
        firstCohomologyMk_eq_zero_iff_exists]; refine ⟨-m.val, fun g ↦ ?_⟩
      change (inflationCocycleLinearMap R π hπ M ⟨cQ, hcQ_coc⟩ : G → M) g - c.1 g =
        g • (-m.val) - (-m.val)
      rw [inflationCocycleLinearMap_apply, hcQ_eq g, smul_neg]; simp only [c']; abel
  exact ⟨hinj, hrange, LinearMap.exact_iff.mpr hrange.symm⟩
end InflationMaps

section SelmerInflation
variable (R : Type*) [CommRing R] {G Q M : Type*} [Group G] [Group Q]
  (π : G →* Q) (hπ : Function.Surjective π) [AddCommGroup M] [Module R M] [DistribMulAction G M]
  [SMulCommClass G R M] {V : Type*} {D_grp I_grp DQ_grp : V → Type*}
  [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)] [∀ v, Group (DQ_grp v)]
/-- Injective inflation embedding `H¹(Q, M^{ker π}) ↪ H¹_ur(G, M)` when `π` is unramified. -/
def unramifiedInflationEmbedding (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v)
    (hUnram : ∀ (v : V) (σ : I_grp v), π (δ v (ι v σ)) = 1) :
    FirstCohomology Q (QuotientFixedPoints π hπ M) →ₗ[R]
      _root_.NumberTheory.selmerModule (fun v ↦ cohomPullbackLinearMap R (δ v) M)
        (unramifiedBlockGMASelmerStructure R M δ ι) :=
  LinearMap.codRestrict _ (inflationMap R π hπ M) fun y ↦ by
    obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := Q)
      (M := QuotientFixedPoints π hπ M) y
    rw [mem_selmerModule_iff]; intro v; rw [unramifiedBlockGMASelmerStructure_localCond,
      inflationMap_apply_mk, cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply]
    refine firstCohomologyMk_mem_unramifiedH1_of_eq_zero R (ι v) _ fun σ ↦ PullbackAction.ext ?_
    rw [cocyclePullbackLinearMap_apply_val, inflationCocycleLinearMap_apply, hUnram v σ,
      c.2.map_one, QuotientFixedPoints.val_zero, PullbackAction.val_zero]
/-- `unramifiedInflationEmbedding` is injective. -/
theorem unramifiedInflationEmbedding_injective (δ : ∀ v, D_grp v →* G) (ι : ∀ v, I_grp v →* D_grp v)
    (hUnram : ∀ (v : V) (σ : I_grp v), π (δ v (ι v σ)) = 1) :
    Function.Injective (unramifiedInflationEmbedding R π hπ (M := M) δ ι hUnram) := fun _ _ h ↦
  (inflation_restriction_exact_general R π hπ M).1 (congrArg Subtype.val h)
/-- **Injective Tate–Shafarevich Inflation Embedding**: `Ш¹(Q, M^{ker π}) ↪ₗ[R] Ш¹(G, M)`. -/
def shaInflationEmbedding (δ : ∀ v, D_grp v →* G) (δQ : ∀ v, DQ_grp v →* Q)
    (p : ∀ v, D_grp v →* DQ_grp v) (hcomm : ∀ (v : V) (d : D_grp v), π (δ v d) = δQ v (p v d)) :
    tateShafarevichModule (fun v ↦ cohomPullbackLinearMap R (δQ v) (QuotientFixedPoints π hπ M))
      →ₗ[R] tateShafarevichModule (fun v ↦ cohomPullbackLinearMap R (δ v) M) :=
  LinearMap.codRestrict _ ((inflationMap R π hπ M).comp (Submodule.subtype _)) fun ⟨y, hy⟩ ↦ by
    obtain ⟨c, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := Q)
      (M := QuotientFixedPoints π hπ M) y
    rw [mem_tateShafarevichModule_iff] at hy ⊢; intro v; have hv := hy v
    rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists] at hv; obtain ⟨m, hm⟩ := hv
    rw [LinearMap.comp_apply, Submodule.coe_subtype, inflationMap_apply_mk,
      cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨PullbackAction.of m.val.val, fun d ↦ PullbackAction.ext ?_⟩
    have hd := congrArg (fun z : PullbackAction (δQ v) (QuotientFixedPoints π hπ M) ↦ z.val.val)
      (hm (p v d))
    rw [cocyclePullbackLinearMap_apply_val] at hd
    rw [cocyclePullbackLinearMap_apply_val, inflationCocycleLinearMap_apply,
      PullbackAction.val_sub, PullbackAction.val_smul_group, hcomm v d]
    simpa only [PullbackAction.val_sub, PullbackAction.val_smul_group,
      QuotientFixedPoints.val_sub, ← hcomm v d, QuotientFixedPoints.val_smul_apply] using hd
/-- `shaInflationEmbedding` is injective. -/
theorem shaInflationEmbedding_injective (δ : ∀ v, D_grp v →* G) (δQ : ∀ v, DQ_grp v →* Q)
    (p : ∀ v, D_grp v →* DQ_grp v) (hcomm : ∀ (v : V) (d : D_grp v), π (δ v d) = δQ v (p v d)) :
    Function.Injective (shaInflationEmbedding R π hπ (M := M) δ δQ p hcomm) := fun _ _ h ↦
  Subtype.ext ((inflation_restriction_exact_general R π hπ M).1 (congrArg Subtype.val h))
end SelmerInflation
end GeneralInflationRestriction

/-! ### Section 2: Index-2 Corestriction and Polarized Adjoint Cohomology Descent -/

section IndexTwoCorestriction

/-- Conjugation by `c₀⁻¹` preserves a normal subgroup `N ◁ Γ`. -/
theorem normal_conj_mem {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal] (c₀ : Γ) (n : N) :
    c₀⁻¹ * n.1 * c₀ ∈ N := by
  simpa [mul_assoc] using Subgroup.Normal.conj_mem' (inferInstance : N.Normal) n.1 n.2 c₀
/-- The even subgroup `evenSubgroup r₀` of any polarized representation is normal in `Γ`. -/
instance instNormalEvenSubgroup {Γ n S : Type*} [Group Γ] [DecidableEq n] [Fintype n] [CommRing S]
    (r₀ : Γ →* CHTGroup n S) : (evenSubgroup r₀).Normal where
  conj_mem g hg h := mem_evenSubgroup_iff.mpr <| by
    rw [map_mul, map_mul, map_inv, CHTGroup.mul_parity, CHTGroup.mul_parity, CHTGroup.inv_parity,
      mem_evenSubgroup_iff.mp hg]
    cases (r₀ h).parity <;> rfl

section IndexTwoCosets
variable {Γ : Type*} [Group Γ] (N : Subgroup Γ) (c₀ : Γ)
private lemma indexTwo_sq_mem (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) :
    c₀ * c₀ ∈ N := by
  have hinv : c₀⁻¹ ∉ N := fun h ↦ hc₀ (by simpa using N.inv_mem h)
  simpa [mul_inv_rev] using N.inv_mem ((hidx2 c₀⁻¹).resolve_left hinv)
private def cosetRep (γ : Γ) : Γ := by classical exact if γ ∈ N then 1 else c₀
private def cosetFac (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) (γ : Γ) : N := by
  classical exact if h : γ ∈ N then ⟨γ, h⟩ else ⟨c₀⁻¹ * γ, (hidx2 γ).resolve_left h⟩
private lemma cosetRep_mem {γ : Γ} (h : γ ∈ N) : cosetRep N c₀ γ = 1 := by
  classical simp [cosetRep, h]
private lemma cosetRep_notMem {γ : Γ} (h : γ ∉ N) : cosetRep N c₀ γ = c₀ := by
  classical simp [cosetRep, h]
private lemma cosetFac_mem (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) {γ : Γ} (h : γ ∈ N) :
    (cosetFac N c₀ hidx2 γ).1 = γ := by classical simp [cosetFac, h]
private lemma cosetFac_notMem (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) {γ : Γ} (h : γ ∉ N) :
    (cosetFac N c₀ hidx2 γ).1 = c₀⁻¹ * γ := by classical simp [cosetFac, h]
private lemma cosetRep_mul_fac (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) (γ : Γ) :
    cosetRep N c₀ γ * (cosetFac N c₀ hidx2 γ).1 = γ := by
  by_cases h : γ ∈ N
  · rw [cosetRep_mem N c₀ h, cosetFac_mem N c₀ hidx2 h, one_mul]
  · rw [cosetRep_notMem N c₀ h, cosetFac_notMem N c₀ hidx2 h, mul_inv_cancel_left]
private lemma mul_odd_mem [N.Normal] (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N)
    {γ : Γ} (hγ : γ ∉ N) : γ * c₀ ∈ N := by
  rw [show γ * c₀ = (c₀ * c₀) * (c₀⁻¹ * (c₀⁻¹ * γ) * c₀) by group]
  exact N.mul_mem (indexTwo_sq_mem N c₀ hc₀ hidx2)
    (normal_conj_mem N c₀ ⟨c₀⁻¹ * γ, (hidx2 γ).resolve_left hγ⟩)
private lemma mul_odd_notMem (hc₀ : c₀ ∉ N) {γ : Γ} (hγ : γ ∈ N) : γ * c₀ ∉ N :=
  fun hm ↦ hc₀ ((show c₀ = γ⁻¹ * (γ * c₀) by group) ▸ N.mul_mem (N.inv_mem hγ) hm)
private lemma cosetRep_mul_eq (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) (γ₁ γ₂ : Γ) :
    cosetRep N c₀ (γ₁ * γ₂) = cosetRep N c₀ (γ₁ * cosetRep N c₀ γ₂) ∧
    cosetFac N c₀ hidx2 (γ₁ * γ₂) =
      cosetFac N c₀ hidx2 (γ₁ * cosetRep N c₀ γ₂) * cosetFac N c₀ hidx2 γ₂ := by
  let s := cosetRep N c₀ (γ₁ * cosetRep N c₀ γ₂)
  let n₁ := cosetFac N c₀ hidx2 (γ₁ * cosetRep N c₀ γ₂); let n₂ := cosetFac N c₀ hidx2 γ₂
  have hprod : γ₁ * γ₂ = s * (n₁ * n₂).1 := by
    calc γ₁ * γ₂ = γ₁ * (cosetRep N c₀ γ₂ * n₂.1) := by rw [cosetRep_mul_fac]
      _ = (γ₁ * cosetRep N c₀ γ₂) * n₂.1 := (mul_assoc _ _ _).symm
      _ = (s * n₁.1) * n₂.1 := by rw [cosetRep_mul_fac]
      _ = s * (n₁ * n₂).1 := by rw [mul_assoc]; rfl
  by_cases hs : γ₁ * cosetRep N c₀ γ₂ ∈ N
  · have hs1 : s = 1 := cosetRep_mem N c₀ hs
    have hm : γ₁ * γ₂ ∈ N := by rw [hprod, hs1, one_mul]; exact (n₁ * n₂).2
    refine ⟨(cosetRep_mem N c₀ hm).trans hs1.symm, Subtype.ext ?_⟩
    rw [cosetFac_mem N c₀ hidx2 hm, hprod, hs1, one_mul]
  · have hsc : s = c₀ := cosetRep_notMem N c₀ hs
    have hnm : γ₁ * γ₂ ∉ N := fun hm ↦ hc₀ ((show c₀ = (γ₁ * γ₂) * (n₁ * n₂).1⁻¹ by
      rw [hprod, hsc]; group) ▸ N.mul_mem hm (N.inv_mem (n₁ * n₂).2))
    refine ⟨(cosetRep_notMem N c₀ hnm).trans hsc.symm, Subtype.ext ?_⟩
    rw [cosetFac_notMem N c₀ hidx2 hnm, hprod, hsc, inv_mul_cancel_left]
private lemma cosetRep_pair [N.Normal] (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N)
    (γ : Γ) : (cosetRep N c₀ γ = 1 ∧ cosetRep N c₀ (γ * c₀) = c₀) ∨
      (cosetRep N c₀ γ = c₀ ∧ cosetRep N c₀ (γ * c₀) = 1) := by
  by_cases h : γ ∈ N
  · exact Or.inl ⟨cosetRep_mem N c₀ h, cosetRep_notMem N c₀ (mul_odd_notMem N c₀ hc₀ h)⟩
  · exact Or.inr ⟨cosetRep_notMem N c₀ h, cosetRep_mem N c₀ (mul_odd_mem N c₀ hc₀ hidx2 h)⟩
end IndexTwoCosets

section IndexTwoMaps
variable (R : Type*) [CommRing R] {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal] (c₀ : Γ)
  (M : Type*) [AddCommGroup M] [Module R M] [DistribMulAction Γ M] [SMulCommClass Γ R M]
/-- Conjugation involution `z ↦ (n ↦ c₀ • z(c₀⁻¹ n c₀))` on `1`-cocycles of `N ◁ Γ`. -/
def indexTwoConjCocycleLinearMap :
    oneCocycleSubmodule R N (PullbackAction N.subtype M) →ₗ[R]
      oneCocycleSubmodule R N (PullbackAction N.subtype M) where
  toFun z := ⟨fun n ↦ PullbackAction.of (c₀ • (z.1 ⟨c₀⁻¹ * n.1 * c₀, normal_conj_mem N c₀ n⟩).val),
    fun n₁ n₂ ↦ PullbackAction.ext <| by
      dsimp only
      have hmul : (⟨c₀⁻¹ * (n₁ * n₂).1 * c₀, normal_conj_mem N c₀ (n₁ * n₂)⟩ : N) =
          ⟨c₀⁻¹ * n₁.1 * c₀, normal_conj_mem N c₀ n₁⟩ *
          ⟨c₀⁻¹ * n₂.1 * c₀, normal_conj_mem N c₀ n₂⟩ :=
        Subtype.ext (by
          change c₀⁻¹ * (n₁.1 * n₂.1) * c₀ = (c₀⁻¹ * n₁.1 * c₀) * (c₀⁻¹ * n₂.1 * c₀); group)
      rw [hmul, z.2, PullbackAction.val_add, PullbackAction.val_smul_group, smul_add]
      congr 1; change c₀ • ((c₀⁻¹ * n₁.1 * c₀) • _) = n₁.1 • (c₀ • _)
      rw [← mul_smul, ← mul_smul]; congr 1; group⟩
  map_add' _ _ := by ext n; exact smul_add c₀ _ _
  map_smul' r _ := by ext n; exact smul_comm c₀ r _
/-- Evaluation of `indexTwoConjCocycleLinearMap` at `n : N`. -/
@[simp] theorem indexTwoConjCocycleLinearMap_apply_val
    (z : oneCocycleSubmodule R N (PullbackAction N.subtype M)) (n : N) :
    ((indexTwoConjCocycleLinearMap R N c₀ M z).1 n).val =
      c₀ • (z.1 ⟨c₀⁻¹ * n.1 * c₀, normal_conj_mem N c₀ n⟩).val := by rfl
/-- Conjugation involution `τ([z]) = [n ↦ c₀ • z(c₀⁻¹ n c₀)]` on `H¹(N, M)`. -/
def indexTwoConjInvolution :
    FirstCohomology N (PullbackAction N.subtype M) →ₗ[R]
      FirstCohomology N (PullbackAction N.subtype M) :=
  Submodule.liftQ ((oneCoboundarySubmodule R N (PullbackAction N.subtype M)).comap
      (oneCocycleSubmodule R N (PullbackAction N.subtype M)).subtype)
    ((firstCohomologyLinearMk R N _).comp (indexTwoConjCocycleLinearMap R N c₀ M)) fun z hz ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_oneCoboundarySubmodule_iff] at hz
      obtain ⟨m, hm⟩ := hz; rw [LinearMap.mem_ker, LinearMap.comp_apply,
        firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨PullbackAction.of (c₀ • m.val), fun n ↦ PullbackAction.ext ?_⟩
      have hn := congrArg PullbackAction.val (congrFun hm ⟨c₀⁻¹ * n.1 * c₀, normal_conj_mem N c₀ n⟩)
      rw [indexTwoConjCocycleLinearMap_apply_val, PullbackAction.val_sub,
        PullbackAction.val_smul_group, ← hn, principalOneCoboundary_apply, PullbackAction.val_sub,
        PullbackAction.val_smul_group, smul_sub]
      congr 1; change c₀ • ((c₀⁻¹ * n.1 * c₀) • m.val) = n.1 • (c₀ • m.val)
      rw [← mul_smul, ← mul_smul]; congr 1; group
/-- Applying `indexTwoConjInvolution` to a `1`-cocycle class. -/
theorem indexTwoConjInvolution_apply_mk
    (z : oneCocycleSubmodule R N (PullbackAction N.subtype M)) :
    indexTwoConjInvolution R N c₀ M (firstCohomologyLinearMk R N _ z) =
      firstCohomologyLinearMk R N _ (indexTwoConjCocycleLinearMap R N c₀ M z) := by rfl
/-- Explicit index-2 corestriction map on `1`-cocycles `Z¹(N, M) →ₗ[R] Z¹(Γ, M)`. -/
def indexTwoCorestrictionCocycle (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) :
    oneCocycleSubmodule R N (PullbackAction N.subtype M) →ₗ[R] oneCocycleSubmodule R Γ M where
  toFun z := ⟨fun γ ↦ cosetRep N c₀ γ • (z.1 (cosetFac N c₀ hidx2 γ)).val +
      cosetRep N c₀ (γ * c₀) • (z.1 (cosetFac N c₀ hidx2 (γ * c₀))).val,
    fun γ₁ γ₂ ↦ by
      have hstep : ∀ t : Γ, cosetRep N c₀ (γ₁ * (γ₂ * t)) •
          (z.1 (cosetFac N c₀ hidx2 (γ₁ * (γ₂ * t)))).val =
        cosetRep N c₀ (γ₁ * cosetRep N c₀ (γ₂ * t)) •
          (z.1 (cosetFac N c₀ hidx2 (γ₁ * cosetRep N c₀ (γ₂ * t)))).val +
        γ₁ • (cosetRep N c₀ (γ₂ * t) • (z.1 (cosetFac N c₀ hidx2 (γ₂ * t))).val) := fun t ↦ by
        obtain ⟨hrep, hfac⟩ := cosetRep_mul_eq N c₀ hc₀ hidx2 γ₁ (γ₂ * t)
        rw [hrep, hfac, z.2, PullbackAction.val_add, PullbackAction.val_smul_group,
          Subgroup.coe_subtype, smul_add]; congr 1; rw [← mul_smul, ← mul_smul, cosetRep_mul_fac]
      have h1 := hstep 1; have hc := hstep c₀; rw [mul_one] at h1; rw [← mul_assoc] at hc
      change cosetRep N c₀ (γ₁ * γ₂) • _ + cosetRep N c₀ (γ₁ * γ₂ * c₀) • _ = _
      rw [h1, hc, smul_add]
      rcases cosetRep_pair N c₀ hc₀ hidx2 γ₂ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rw [h₁, h₂, mul_one] <;> ac_rfl⟩
  map_add' z₁ z₂ := by
    ext γ; simp only [Submodule.coe_add, Pi.add_apply, PullbackAction.val_add, smul_add]; abel
  map_smul' r z := by
    ext γ
    change cosetRep N c₀ γ • (r • (z.1 _).val) + cosetRep N c₀ (γ * c₀) • (r • (z.1 _).val) =
      r • (cosetRep N c₀ γ • (z.1 _).val + cosetRep N c₀ (γ * c₀) • (z.1 _).val)
    rw [smul_add, smul_comm _ r, smul_comm _ r]
/-- Pointwise evaluation of `indexTwoCorestrictionCocycle` on `n ∈ N` equals `z(n) + (τ z)(n)`. -/
theorem indexTwoCorestrictionCocycle_apply_mem (hc₀ : c₀ ∉ N)
    (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N)
    (z : oneCocycleSubmodule R N (PullbackAction N.subtype M)) (n : N) :
    (indexTwoCorestrictionCocycle R N c₀ M hc₀ hidx2 z).1 n.1 =
      (z.1 n).val + c₀ • (z.1 ⟨c₀⁻¹ * n.1 * c₀, normal_conj_mem N c₀ n⟩).val := by
  have hodd := mul_odd_notMem N c₀ hc₀ n.2
  change cosetRep N c₀ n.1 • (z.1 (cosetFac N c₀ hidx2 n.1)).val +
    cosetRep N c₀ (n.1 * c₀) • (z.1 (cosetFac N c₀ hidx2 (n.1 * c₀))).val = _
  rw [cosetRep_mem N c₀ n.2, one_smul, cosetRep_notMem N c₀ hodd,
    Subtype.ext (cosetFac_mem N c₀ hidx2 n.2),
    show cosetFac N c₀ hidx2 (n.1 * c₀) = ⟨c₀⁻¹ * n.1 * c₀, normal_conj_mem N c₀ n⟩ from
      Subtype.ext (by rw [cosetFac_notMem N c₀ hidx2 hodd]; group)]
/-- Explicit index-2 corestriction homomorphism `Cor : H¹(N, M) →ₗ[R] H¹(Γ, M)`. -/
def indexTwoCorestriction (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) :
    FirstCohomology N (PullbackAction N.subtype M) →ₗ[R] FirstCohomology Γ M :=
  Submodule.liftQ ((oneCoboundarySubmodule R N (PullbackAction N.subtype M)).comap
      (oneCocycleSubmodule R N (PullbackAction N.subtype M)).subtype)
    ((firstCohomologyLinearMk R Γ M).comp (indexTwoCorestrictionCocycle R N c₀ M hc₀ hidx2))
    fun z hz ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_oneCoboundarySubmodule_iff] at hz
      obtain ⟨m, hm⟩ := hz; rw [LinearMap.mem_ker, LinearMap.comp_apply,
        firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨m.val + c₀ • m.val, fun γ ↦ ?_⟩
      have hterm : ∀ t : Γ, cosetRep N c₀ (γ * t) • (z.1 (cosetFac N c₀ hidx2 (γ * t))).val =
            (γ * t) • m.val - cosetRep N c₀ (γ * t) • m.val := fun t ↦ by
        have ht := congrArg PullbackAction.val (congrFun hm (cosetFac N c₀ hidx2 (γ * t)))
        rw [← ht, principalOneCoboundary_apply, PullbackAction.val_sub,
          PullbackAction.val_smul_group, Subgroup.coe_subtype, smul_sub, ← mul_smul,
          cosetRep_mul_fac]
      have h1 := hterm 1; have hc := hterm c₀; rw [mul_one] at h1
      change cosetRep N c₀ γ • _ + cosetRep N c₀ (γ * c₀) • _ =
        γ • (m.val + c₀ • m.val) - (m.val + c₀ • m.val)
      rw [h1, hc, smul_add, mul_smul]
      rcases cosetRep_pair N c₀ hc₀ hidx2 γ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rw [h₁, h₂, one_smul] <;> abel
/-- Evaluation of `indexTwoCorestriction` on a `1`-cocycle class. -/
theorem indexTwoCorestriction_apply_mk (hc₀ : c₀ ∉ N)
    (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N)
    (z : oneCocycleSubmodule R N (PullbackAction N.subtype M)) :
    indexTwoCorestriction R N c₀ M hc₀ hidx2 (firstCohomologyLinearMk R N _ z) =
      firstCohomologyLinearMk R Γ M (indexTwoCorestrictionCocycle R N c₀ M hc₀ hidx2 z) := by rfl
/-- **Index-2 Corestriction–Restriction Law**: `Cor(res(x)) = 2 • x` in `H¹(Γ, M)`. -/
theorem indexTwoCorestriction_comp_res (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N)
    (x : FirstCohomology Γ M) :
    indexTwoCorestriction R N c₀ M hc₀ hidx2 (cohomPullbackLinearMap R N.subtype M x) =
      (2 : R) • x := by
  obtain ⟨w, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := Γ) (M := M) x
  rw [cohomPullbackLinearMap_apply_mk, indexTwoCorestriction_apply_mk]; refine sub_eq_zero.mp ?_
  rw [← map_smul, ← map_sub, firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨w.1 c₀, fun γ ↦ ?_⟩
  have hterm : ∀ t : Γ, cosetRep N c₀ (γ * t) •
      ((cocyclePullbackLinearMap R N.subtype M w).1 (cosetFac N c₀ hidx2 (γ * t))).val =
        w.1 (γ * t) - w.1 (cosetRep N c₀ (γ * t)) := fun t ↦ by
    rw [cocyclePullbackLinearMap_apply_val, Subgroup.coe_subtype]
    have h := w.2 (cosetRep N c₀ (γ * t)) (cosetFac N c₀ hidx2 (γ * t)).1
    rw [cosetRep_mul_fac] at h; exact eq_sub_of_add_eq' h.symm
  have h1 := hterm 1; have hc := hterm c₀; rw [mul_one] at h1
  change (cosetRep N c₀ γ • ((cocyclePullbackLinearMap R N.subtype M w).1 _).val +
    cosetRep N c₀ (γ * c₀) • ((cocyclePullbackLinearMap R N.subtype M w).1 _).val) -
    (2 : R) • w.1 γ = γ • w.1 c₀ - w.1 c₀
  rw [h1, hc, w.2 γ c₀, two_smul]
  rcases cosetRep_pair N c₀ hc₀ hidx2 γ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rw [h₁, h₂, w.2.map_one] <;> abel
/-- **Index-2 Restriction–Corestriction Law**: `res(Cor(y)) = y + τ(y)` in `H¹(N, M)`. -/
theorem res_comp_indexTwoCorestriction (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N)
    (y : FirstCohomology N (PullbackAction N.subtype M)) :
    cohomPullbackLinearMap R N.subtype M (indexTwoCorestriction R N c₀ M hc₀ hidx2 y) =
      y + indexTwoConjInvolution R N c₀ M y := by
  obtain ⟨z, rfl⟩ := firstCohomologyLinearMk_surjective (R := R) (G := N)
    (M := PullbackAction N.subtype M) y
  rw [indexTwoCorestriction_apply_mk, cohomPullbackLinearMap_apply_mk,
    indexTwoConjInvolution_apply_mk, ← map_add]
  congr 1; ext n; rw [cocyclePullbackLinearMap_apply_val, Subgroup.coe_subtype]
  exact indexTwoCorestrictionCocycle_apply_mem R N c₀ M hc₀ hidx2 z n
/-- **Index-2 Cohomology Descent Equivalence (`2 ∈ Rˣ`)**: `H¹(Γ, M) ≃ₗ[R] H¹(N, M)^{τ}`. -/
def indexTwoCohomologyEquivInvariants (hc₀ : c₀ ∉ N) (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N)
    (h2 : IsUnit (2 : R)) :
    FirstCohomology Γ M ≃ₗ[R] LinearMap.ker (indexTwoConjInvolution R N c₀ M - LinearMap.id) :=
  let u₂ : Rˣ := h2.unit
  let fwd := LinearMap.codRestrict (LinearMap.ker (indexTwoConjInvolution R N c₀ M - LinearMap.id))
      (cohomPullbackLinearMap R N.subtype M) fun x ↦ by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    have hcor := res_comp_indexTwoCorestriction R N c₀ M hc₀ hidx2
      (cohomPullbackLinearMap R N.subtype M x)
    rw [indexTwoCorestriction_comp_res, map_smul, two_smul] at hcor; exact add_left_cancel hcor.symm
  let bwd := (u₂⁻¹ : Rˣ).val •
    ((indexTwoCorestriction R N c₀ M hc₀ hidx2).comp (Submodule.subtype _))
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun y ↦ Subtype.ext <| by
      have hy : indexTwoConjInvolution R N c₀ M y.1 = y.1 :=
        sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
      change cohomPullbackLinearMap R N.subtype M
          ((u₂⁻¹ : Rˣ).val • indexTwoCorestriction R N c₀ M hc₀ hidx2 y.1) = y.1
      rw [map_smul, res_comp_indexTwoCorestriction, hy, ← two_smul R y.1, smul_smul,
        ← h2.unit_spec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
    (LinearMap.ext fun x ↦ by
      change (u₂⁻¹ : Rˣ).val • indexTwoCorestriction R N c₀ M hc₀ hidx2
        (cohomPullbackLinearMap R N.subtype M x) = x
      rw [indexTwoCorestriction_comp_res, smul_smul, ← h2.unit_spec, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_smul])
/-- **Injectivity of Index-2 Restriction When `2` Is a Unit**. -/
theorem cohomPullback_indexTwo_injective_of_isUnit_two (hc₀ : c₀ ∉ N)
    (hidx2 : ∀ γ : Γ, γ ∈ N ∨ c₀⁻¹ * γ ∈ N) (h2 : IsUnit (2 : R)) :
    Function.Injective (cohomPullbackLinearMap R N.subtype M) := fun _ _ h ↦
  (indexTwoCohomologyEquivInvariants R N c₀ M hc₀ hidx2 h2).injective (Subtype.ext h)
end IndexTwoMaps

private lemma evenSubgroup_notMem_of_odd {Γ n S : Type*} [Group Γ] [DecidableEq n] [Fintype n]
    [CommRing S] (r₀ : Γ →* CHTGroup n S) (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true) :
    c₀ ∉ evenSubgroup r₀ := fun h ↦ by
  have hp := mem_evenSubgroup_iff.mp h; rw [hc₀] at hp; exact Bool.noConfusion hp
private lemma evenSubgroup_idx2_of_odd {Γ n S : Type*} [Group Γ] [DecidableEq n] [Fintype n]
    [CommRing S] (r₀ : Γ →* CHTGroup n S) (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true) :
    ∀ γ : Γ, γ ∈ evenSubgroup r₀ ∨ c₀⁻¹ * γ ∈ evenSubgroup r₀ := fun γ ↦ by
  cases hγ : (r₀ γ).parity with
  | false => exact Or.inl (mem_evenSubgroup_iff.mpr hγ)
  | true =>
    refine Or.inr (mem_evenSubgroup_iff.mpr ?_)
    rw [map_mul, map_inv, CHTGroup.mul_parity, CHTGroup.inv_parity, hc₀, hγ]; rfl
/-- **Polarized Adjoint Cohomology Descent**: `H¹(Γ, ad(r₀)) ≃ₗ[S] H¹(Γ⁺, ad(r₀⁺))^{⟨c₀⟩}` when
`IsUnit (2 : S)`. -/
def polarizedCohomologyEquivEvenInvariants {Γ n S : Type*} [Group Γ] [DecidableEq n] [Fintype n]
    [CommRing S] (r₀ : Γ →* CHTGroup n S) (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true)
    (h2 : IsUnit (2 : S)) :
    FirstCohomology Γ (PolarizedAdjointModule r₀) ≃ₗ[S]
      LinearMap.ker (indexTwoConjInvolution S (evenSubgroup r₀) c₀
        (PolarizedAdjointModule r₀) - LinearMap.id) :=
  indexTwoCohomologyEquivInvariants S (evenSubgroup r₀) c₀ (PolarizedAdjointModule r₀)
    (evenSubgroup_notMem_of_odd r₀ c₀ hc₀) (evenSubgroup_idx2_of_odd r₀ c₀ hc₀) h2
end IndexTwoCorestriction

/-! ### Section 3: 3-Dimensional Polarized Selmer Group `H¹_pol` and `(2, 1)`-Block GMA Embedding -/

section PolarizedSelmerAndBlockGMA

section PolarizedSelmerDefs
variable (S : Type*) [CommRing S] {Γ n : Type*} [Group Γ] [DecidableEq n] [Fintype n]
  (r₀ : Γ →* CHTGroup n S) {V : Type*} {D_grp : V → Type*} [∀ v, Group (D_grp v)]
  (δ : ∀ v, D_grp v →* Γ)
/-- Local restriction map `H¹(Γ, ad(r₀)) →ₗ[S] H¹(D_v, PullbackAction (δ v) (ad(r₀)))`. -/
@[expose] def polarizedSelmerLoc (v : V) :
    FirstCohomology Γ (PolarizedAdjointModule r₀) →ₗ[S]
      FirstCohomology (D_grp v) (PullbackAction (δ v) (PolarizedAdjointModule r₀)) :=
  cohomPullbackLinearMap S (δ v) (PolarizedAdjointModule r₀)
/-- The polarized adjoint Selmer `S`-submodule `H¹_pol(Γ, ad(r₀))` cut out by `F`. -/
@[expose] def polarizedSelmerModule
    (F : LinearSelmerStructure S
      (fun v ↦ FirstCohomology (D_grp v) (PullbackAction (δ v) (PolarizedAdjointModule r₀)))) :
    Submodule S (FirstCohomology Γ (PolarizedAdjointModule r₀)) :=
  _root_.NumberTheory.selmerModule (polarizedSelmerLoc S r₀ δ) F
/-- The polarized Tate–Shafarevich `S`-submodule `Ш¹_pol(Γ, ad(r₀))`. -/
@[expose] def polarizedShaModule : Submodule S (FirstCohomology Γ (PolarizedAdjointModule r₀)) :=
  tateShafarevichModule (polarizedSelmerLoc S r₀ δ)
/-- Membership criterion for `polarizedSelmerModule`. -/
theorem mem_polarizedSelmerModule_iff
    {F : LinearSelmerStructure S
      (fun v ↦ FirstCohomology (D_grp v) (PullbackAction (δ v) (PolarizedAdjointModule r₀)))}
    {x : FirstCohomology Γ (PolarizedAdjointModule r₀)} :
    x ∈ polarizedSelmerModule S r₀ δ F ↔
      ∀ v : V, cohomPullbackLinearMap S (δ v) (PolarizedAdjointModule r₀) x ∈ F.localCond v :=
  mem_selmerModule_iff
/-- `polarizedShaModule` is contained in `polarizedSelmerModule` for every Selmer structure `F`. -/
theorem polarizedShaModule_le_polarizedSelmerModule
    (F : LinearSelmerStructure S
      (fun v ↦ FirstCohomology (D_grp v) (PullbackAction (δ v) (PolarizedAdjointModule r₀)))) :
    polarizedShaModule S r₀ δ ≤ polarizedSelmerModule S r₀ δ F :=
  tateShafarevichModule_le_selmerModule (polarizedSelmerLoc S r₀ δ) F
/-- Mixed unramified (`V_ur`) and crystalline (`V_p`) polarized Selmer structure on `V_ur ⊕ V_p`. -/
@[expose] def polarizedCrystallineSelmerStructure
    {V_ur V_p : Type*} {D_all : V_ur ⊕ V_p → Type*} [∀ v, Group (D_all v)]
    (δ_all : ∀ v, D_all v →* Γ) {I_ur : V_ur → Type*} [∀ v, Group (I_ur v)]
    (ι_ur : ∀ v, I_ur v →* D_all (.inl v))
    (L_cris : ∀ w : V_p, Submodule S (FirstCohomology (D_all (.inr w))
      (PullbackAction (δ_all (.inr w)) (PolarizedAdjointModule r₀)))) :
    LinearSelmerStructure S (fun v ↦ FirstCohomology (D_all v)
      (PullbackAction (δ_all v) (PolarizedAdjointModule r₀))) where
  localCond
    | .inl v => unramifiedH1 S (ι_ur v) (PullbackAction (δ_all (.inl v))
        (PolarizedAdjointModule r₀))
    | .inr w => L_cris w
end PolarizedSelmerDefs

section BlockDiagEmbedding
variable {S : Type*} [CommRing S]
/-- Canonical `(2, 1)` block-diagonal homomorphism `GL₂(S) × GL₁(S) →* GL₃(S)`. -/
@[expose] def u3BlockDiagGL :
    (Matrix.GeneralLinearGroup (Fin 2) S × Matrix.GeneralLinearGroup (Fin 1) S) →*
      Matrix.GeneralLinearGroup (Fin 3) S where
  toFun p :=
    { val := Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks p.1.val 0 0 p.2.val)
      inv := Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks p.1.inv 0 0 p.2.inv)
      val_inv := by
        rw [← map_mul, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.val_inv,
          Matrix.fromBlocks_one, map_one]
      inv_val := by
        rw [← map_mul, Matrix.fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Units.inv_val,
          Matrix.fromBlocks_one, map_one] }
  map_one' := Units.ext <| by
    change Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 1 0 0 1) = 1
    rw [Matrix.fromBlocks_one, map_one]
  map_mul' p q := Units.ext <| by
    change Matrix.reindexAlgEquiv S S u3IdxEquiv
        (Matrix.fromBlocks (p.1.val * q.1.val) 0 0 (p.2.val * q.2.val)) =
      Matrix.reindexAlgEquiv S S u3IdxEquiv _ * Matrix.reindexAlgEquiv S S u3IdxEquiv _
    rw [← map_mul, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
private lemma reindex_u3_fromBlocks_conj (A : Matrix.GeneralLinearGroup (Fin 2) S)
    (D : Matrix.GeneralLinearGroup (Fin 1) S) (X : Matrix (Fin 2) (Fin 1) S) :
    (u3BlockDiagGL (A, D)).val *
        Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 X 0 0) *
        ((u3BlockDiagGL (A, D))⁻¹).val =
      Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 (A.val * X * D.inv) 0 0) := by
  change Matrix.reindexAlgEquiv S S u3IdxEquiv _ * Matrix.reindexAlgEquiv S S u3IdxEquiv _ *
      Matrix.reindexAlgEquiv S S u3IdxEquiv _ = _
  rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc]
private lemma reindex_u3_fromBlocks_odd_upperRight_zero
    (J₂ : Matrix.GeneralLinearGroup (Fin 2) S) (j₁ : Matrix.GeneralLinearGroup (Fin 1) S)
    (X : Matrix (Fin 2) (Fin 1) S) (i : Fin 2) (j : Fin 1) :
    (-((u3BlockDiagGL (J₂, j₁)).val *
        (Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 X 0 0))ᵀ *
        ((u3BlockDiagGL (J₂, j₁))⁻¹).val)) (u3IdxEquiv (.inl i)) (u3IdxEquiv (.inr j)) = 0 := by
  have htr : (Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 X 0 0))ᵀ =
      Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 0 Xᵀ 0) := by
    ext a b; rcases u3IdxEquiv.surjective a with ⟨a', rfl⟩
    rcases u3IdxEquiv.surjective b with ⟨b', rfl⟩
    simp only [Matrix.transpose_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rcases a' with _ | _ <;> rcases b' with _ | _ <;> simp
  rw [htr]; change (-(Matrix.reindexAlgEquiv S S u3IdxEquiv _ *
    Matrix.reindexAlgEquiv S S u3IdxEquiv _ * Matrix.reindexAlgEquiv S S u3IdxEquiv _)) _ _ = 0
  rw [← map_mul, ← map_mul, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.neg_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_zero, Matrix.zero_apply]
variable {Γ : Type*} [Group Γ] (r₀ : Γ →* CHTGroup (Fin 3) S)
  (ρ₁ : evenSubgroup r₀ →* Matrix.GeneralLinearGroup (Fin 2) S)
  (ρ₂ : evenSubgroup r₀ →* Matrix.GeneralLinearGroup (Fin 1) S)
/-- Upper-right `(2 × 1)` block inclusion `BlockGMAAdjoint ρ₁ ρ₂ S →ₗ[S] ad(r₀)|_{Γ⁺}`. -/
@[expose] def u3UpperRightIncl :
    BlockGMAAdjoint ρ₁ ρ₂ S →ₗ[S]
      PullbackAction (evenSubgroup r₀).subtype (PolarizedAdjointModule r₀) where
  toFun X := PullbackAction.of ⟨Matrix.reindexAlgEquiv S S u3IdxEquiv
    (Matrix.fromBlocks 0 X.toMatrix 0 0)⟩
  map_add' _ _ := PullbackAction.ext <| PolarizedAdjointModule.ext <| by
    change Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 (_ + _) 0 0) =
      Matrix.reindexAlgEquiv S S u3IdxEquiv _ + Matrix.reindexAlgEquiv S S u3IdxEquiv _
    rw [← map_add]; congr 1; ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp
  map_smul' _ _ := PullbackAction.ext <| PolarizedAdjointModule.ext <| by
    change Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 (_ • _) 0 0) =
      _ • Matrix.reindexAlgEquiv S S u3IdxEquiv _
    rw [← map_smul]; congr 1; ext a b; rcases a with _ | _ <;> rcases b with _ | _ <;> simp
/-- Upper-right `(2 × 1)` block projection `ad(r₀)|_{Γ⁺} →ₗ[S] BlockGMAAdjoint ρ₁ ρ₂ S`. -/
@[expose] def u3UpperRightProj :
    PullbackAction (evenSubgroup r₀).subtype (PolarizedAdjointModule r₀) →ₗ[S]
      BlockGMAAdjoint ρ₁ ρ₂ S where
  toFun X := ⟨Matrix.of fun i j ↦ X.val.toMatrix (u3IdxEquiv (.inl i)) (u3IdxEquiv (.inr j))⟩
  map_add' _ _ := BlockGMAAdjoint.ext <| Matrix.ext fun _ _ ↦ rfl
  map_smul' _ _ := BlockGMAAdjoint.ext <| Matrix.ext fun _ _ ↦ rfl
/-- `u3UpperRightProj` is a left inverse to `u3UpperRightIncl`. -/
@[simp] theorem u3UpperRightProj_u3UpperRightIncl (X : BlockGMAAdjoint ρ₁ ρ₂ S) :
    u3UpperRightProj r₀ ρ₁ ρ₂ (u3UpperRightIncl r₀ ρ₁ ρ₂ X) = X := by
  apply BlockGMAAdjoint.ext; ext i j
  simp only [u3UpperRightProj, u3UpperRightIncl, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂]
/-- `u3UpperRightIncl` is `evenSubgroup r₀`-equivariant for `(2, 1)`-block diagonal `evenRep`. -/
theorem u3UpperRightIncl_equivariant
    (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g))
    (g : evenSubgroup r₀) (X : BlockGMAAdjoint ρ₁ ρ₂ S) :
    u3UpperRightIncl r₀ ρ₁ ρ₂ (g • X) = g • u3UpperRightIncl r₀ ρ₁ ρ₂ X := by
  apply PullbackAction.ext; apply PolarizedAdjointModule.ext
  change Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 (g • X).toMatrix 0 0) =
    chtAdjointAction (r₀ g.1)
      (Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks 0 X.toMatrix 0 0))
  rw [chtAdjointAction_of_parity_false (mem_evenSubgroup_iff.mp g.2),
    show (r₀ g.1).mat = u3BlockDiagGL (ρ₁ g, ρ₂ g) from heven g, reindex_u3_fromBlocks_conj]
  congr 2; rw [BlockGMAAdjoint.toMatrix_smul_group]; ext i j
  simp only [matMulLeft_apply, matMulRight_apply, Matrix.mul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
/-- `u3UpperRightProj` is `evenSubgroup r₀`-equivariant for `(2, 1)`-block diagonal `evenRep`. -/
theorem u3UpperRightProj_equivariant
    (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g))
    (g : evenSubgroup r₀)
    (X : PullbackAction (evenSubgroup r₀).subtype (PolarizedAdjointModule r₀)) :
    u3UpperRightProj r₀ ρ₁ ρ₂ (g • X) = g • u3UpperRightProj r₀ ρ₁ ρ₂ X := by
  apply BlockGMAAdjoint.ext; rw [BlockGMAAdjoint.toMatrix_smul_group]; ext i j
  change (chtAdjointAction (r₀ g.1) X.val.toMatrix) (u3IdxEquiv (.inl i)) (u3IdxEquiv (.inr j)) = _
  rw [chtAdjointAction_of_parity_false (mem_evenSubgroup_iff.mp g.2),
    show (r₀ g.1).mat = u3BlockDiagGL (ρ₁ g, ρ₂ g) from heven g]
  change (Matrix.reindexAlgEquiv S S u3IdxEquiv (Matrix.fromBlocks (ρ₁ g).val 0 0 (ρ₂ g).val) *
      X.val.toMatrix * Matrix.reindexAlgEquiv S S u3IdxEquiv
        (Matrix.fromBlocks (ρ₁ g).inv 0 0 (ρ₂ g).inv))
      (u3IdxEquiv (.inl i)) (u3IdxEquiv (.inr j)) = _
  simp only [Matrix.mul_apply, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, matMulLeft_apply, matMulRight_apply, smul_eq_mul, u3UpperRightProj,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  have hsum : ∀ f : Fin 3 → S, ∑ k : Fin 3, f k =
      (∑ k : Fin 2, f (u3IdxEquiv (.inl k))) + ∑ k : Fin 1, f (u3IdxEquiv (.inr k)) := fun f ↦ by
    rw [← Fintype.sum_equiv u3IdxEquiv (fun x ↦ f (u3IdxEquiv x)) f (fun _ ↦ rfl),
      Fintype.sum_sum_type]
  rw [hsum]; simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hsum]
  simp only [Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]; exact mul_comm _ _
/-- Functorial `S`-linear map `H¹(H, M₁) →ₗ[S] H¹(H, M₂)` induced by an equivariant linear map. -/
def cohomMapEquivariant {H M₁ M₂ : Type*} [Group H]
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction H M₁] [SMulCommClass H S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction H M₂] [SMulCommClass H S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ (h : H) (m : M₁), f (h • m) = h • f m) :
    FirstCohomology H M₁ →ₗ[S] FirstCohomology H M₂ :=
  let cocMap : oneCocycleSubmodule S H M₁ →ₗ[S] oneCocycleSubmodule S H M₂ :=
    { toFun := fun c ↦ ⟨fun h ↦ f (c.1 h), fun h₁ h₂ ↦ by
        change f (c.1 (h₁ * h₂)) = f (c.1 h₁) + h₁ • f (c.1 h₂); rw [c.2 h₁ h₂, map_add, hf]⟩
      map_add' := fun _ _ ↦ by ext h; exact map_add f _ _
      map_smul' := fun s _ ↦ by ext h; exact map_smul f s _ }
  Submodule.liftQ ((oneCoboundarySubmodule S H M₁).comap (oneCocycleSubmodule S H M₁).subtype)
    ((firstCohomologyLinearMk S H M₂).comp cocMap) fun c hc ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, mem_oneCoboundarySubmodule_iff] at hc
      obtain ⟨m, hm⟩ := hc; rw [LinearMap.mem_ker, LinearMap.comp_apply,
        firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨f m, fun h ↦ ?_⟩
      change f (c.1 h) = h • f m - f m; rw [← hm, principalOneCoboundary_apply, map_sub, hf]
/-- **Canonical Split-Injective `(2, 1)`-Block GMA to 3D Polarized Adjoint Cohomology Map**. -/
def u3BlockToPolarizedH1 (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g))
    (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true) :
    FirstCohomology (evenSubgroup r₀) (BlockGMAAdjoint ρ₁ ρ₂ S) →ₗ[S]
      FirstCohomology Γ (PolarizedAdjointModule r₀) :=
  (indexTwoCorestriction S (evenSubgroup r₀) c₀ (PolarizedAdjointModule r₀)
    (evenSubgroup_notMem_of_odd r₀ c₀ hc₀) (evenSubgroup_idx2_of_odd r₀ c₀ hc₀)).comp
    (cohomMapEquivariant (u3UpperRightIncl r₀ ρ₁ ρ₂) (u3UpperRightIncl_equivariant r₀ ρ₁ ρ₂ heven))
/-- **Exact Left-Inverse & Split-Injectivity Theorem** over any commutative ring `S`. -/
theorem u3BlockToPolarizedH1_leftInverse
    (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g))
    (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true)
    (J₂ : Matrix.GeneralLinearGroup (Fin 2) S) (j₁ : Matrix.GeneralLinearGroup (Fin 1) S)
    (hodd_mat : (r₀ c₀).mat = u3BlockDiagGL (J₂, j₁))
    (y : FirstCohomology (evenSubgroup r₀) (BlockGMAAdjoint ρ₁ ρ₂ S)) :
    cohomMapEquivariant (u3UpperRightProj r₀ ρ₁ ρ₂) (u3UpperRightProj_equivariant r₀ ρ₁ ρ₂ heven)
      (cohomPullbackLinearMap S (evenSubgroup r₀).subtype (PolarizedAdjointModule r₀)
        (u3BlockToPolarizedH1 r₀ ρ₁ ρ₂ heven c₀ hc₀ y)) = y := by
  obtain ⟨z, rfl⟩ := firstCohomologyLinearMk_surjective (R := S) (G := evenSubgroup r₀)
    (M := BlockGMAAdjoint ρ₁ ρ₂ S) y
  rw [u3BlockToPolarizedH1, LinearMap.comp_apply, res_comp_indexTwoCorestriction, map_add]
  have h2 : cohomMapEquivariant (u3UpperRightProj r₀ ρ₁ ρ₂)
      (u3UpperRightProj_equivariant r₀ ρ₁ ρ₂ heven)
      (indexTwoConjInvolution S (evenSubgroup r₀) c₀ (PolarizedAdjointModule r₀)
        (cohomMapEquivariant (u3UpperRightIncl r₀ ρ₁ ρ₂)
          (u3UpperRightIncl_equivariant r₀ ρ₁ ρ₂ heven)
          (firstCohomologyLinearMk S (evenSubgroup r₀) _ z))) = 0 := by
    change firstCohomologyLinearMk S (evenSubgroup r₀) (BlockGMAAdjoint ρ₁ ρ₂ S) _ = 0
    rw [firstCohomologyLinearMk_apply, firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨0, fun g ↦ ?_⟩; rw [smul_zero, sub_zero]; apply BlockGMAAdjoint.ext; ext i j
    change (chtAdjointAction (r₀ c₀) (Matrix.reindexAlgEquiv S S u3IdxEquiv
        (Matrix.fromBlocks 0 (z.1 ⟨c₀⁻¹ * g.1 * c₀, _⟩).toMatrix 0 0)))
        (u3IdxEquiv (.inl i)) (u3IdxEquiv (.inr j)) = 0
    rw [chtAdjointAction_of_parity_true hc₀, hodd_mat]
    exact reindex_u3_fromBlocks_odd_upperRight_zero J₂ j₁ _ i j
  rw [h2, add_zero]
  apply congrArg (firstCohomologyLinearMk S (evenSubgroup r₀) (BlockGMAAdjoint ρ₁ ρ₂ S))
  ext g i j; exact congrArg (fun M : BlockGMAAdjoint ρ₁ ρ₂ S ↦ M.toMatrix i j)
    (u3UpperRightProj_u3UpperRightIncl r₀ ρ₁ ρ₂ (z.1 g))
/-- **Injectivity of `u3BlockToPolarizedH1`** over any commutative ring `S`. -/
theorem u3BlockToPolarizedH1_injective
    (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g))
    (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true)
    (J₂ : Matrix.GeneralLinearGroup (Fin 2) S) (j₁ : Matrix.GeneralLinearGroup (Fin 1) S)
    (hodd_mat : (r₀ c₀).mat = u3BlockDiagGL (J₂, j₁)) :
    Function.Injective (u3BlockToPolarizedH1 r₀ ρ₁ ρ₂ heven c₀ hc₀) := fun y₁ y₂ h ↦ by
  rw [← u3BlockToPolarizedH1_leftInverse r₀ ρ₁ ρ₂ heven c₀ hc₀ J₂ j₁ hodd_mat y₁,
    ← u3BlockToPolarizedH1_leftInverse r₀ ρ₁ ρ₂ heven c₀ hc₀ J₂ j₁ hodd_mat y₂, h]
/-- **Unramified Polarized Selmer Membership of `u3BlockToPolarizedH1`**. -/
theorem u3BlockToPolarizedH1_mem_unramifiedPolarizedSelmer
    (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g))
    (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true)
    {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
    (δ : ∀ v, D_grp v →* evenSubgroup r₀) (ι : ∀ v, I_grp v →* D_grp v)
    (z : oneCocycleSubmodule S (evenSubgroup r₀) (BlockGMAAdjoint ρ₁ ρ₂ S))
    (hz : ∀ (v : V) (σ : I_grp v), z.1 (δ v (ι v σ)) = 0)
    (hz_conj : ∀ (v : V) (σ : I_grp v), z.1 ⟨c₀⁻¹ * (δ v (ι v σ)).1 * c₀,
      normal_conj_mem (evenSubgroup r₀) c₀ (δ v (ι v σ))⟩ = 0) :
    u3BlockToPolarizedH1 r₀ ρ₁ ρ₂ heven c₀ hc₀ (firstCohomologyLinearMk S (evenSubgroup r₀) _ z) ∈
      polarizedSelmerModule S r₀ (fun v ↦ (evenSubgroup r₀).subtype.comp (δ v))
        (unramifiedBlockGMASelmerStructure S (PolarizedAdjointModule r₀)
          (fun v ↦ (evenSubgroup r₀).subtype.comp (δ v)) ι) := by
  rw [mem_polarizedSelmerModule_iff]; intro v
  rw [unramifiedBlockGMASelmerStructure_localCond, u3BlockToPolarizedH1, LinearMap.comp_apply]
  change cohomPullbackLinearMap S ((evenSubgroup r₀).subtype.comp (δ v)) _
      (firstCohomologyLinearMk S Γ _ _) ∈ _
  rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply]
  refine firstCohomologyMk_mem_unramifiedH1_of_eq_zero S (ι v) _ fun σ ↦ PullbackAction.ext ?_
  rw [cocyclePullbackLinearMap_apply_val, PullbackAction.val_zero]
  change (indexTwoCorestrictionCocycle S (evenSubgroup r₀) c₀ _ _ _ _).1 (δ v (ι v σ)).1 = 0
  rw [indexTwoCorestrictionCocycle_apply_mem]
  change (u3UpperRightIncl r₀ ρ₁ ρ₂ (z.1 _)).val + c₀ • (u3UpperRightIncl r₀ ρ₁ ρ₂ (z.1 _)).val = 0
  rw [hz v σ, hz_conj v σ, map_zero, PullbackAction.val_zero, smul_zero, add_zero]
/-- **Polarized Tate–Shafarevich Membership of `u3BlockToPolarizedH1`**. -/
theorem u3BlockToPolarizedH1_mem_polarizedSha
    (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g))
    (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true)
    {V : Type*} {D_grp : V → Type*} [∀ v, Group (D_grp v)] (δ : ∀ v, D_grp v →* evenSubgroup r₀)
    (y : FirstCohomology (evenSubgroup r₀) (BlockGMAAdjoint ρ₁ ρ₂ S))
    (hsha : ∀ v : V, cohomPullbackLinearMap S (δ v) (BlockGMAAdjoint ρ₁ ρ₂ S) y = 0)
    (hsha_conj : ∀ v : V, cohomPullbackLinearMap S
      ({ toFun := fun d ↦ ⟨c₀⁻¹ * (δ v d).1 * c₀, normal_conj_mem (evenSubgroup r₀) c₀ (δ v d)⟩
         map_one' := Subtype.ext (by simp)
         map_mul' := fun _ _ ↦ Subtype.ext (by simp only [map_mul, Subgroup.coe_mul]; group) } :
        D_grp v →* evenSubgroup r₀) (BlockGMAAdjoint ρ₁ ρ₂ S) y = 0) :
    u3BlockToPolarizedH1 r₀ ρ₁ ρ₂ heven c₀ hc₀ y ∈
      polarizedShaModule S r₀ (fun v ↦ (evenSubgroup r₀).subtype.comp (δ v)) := by
  obtain ⟨z, rfl⟩ := firstCohomologyLinearMk_surjective (R := S) (G := evenSubgroup r₀)
    (M := BlockGMAAdjoint ρ₁ ρ₂ S) y
  rw [polarizedShaModule, mem_tateShafarevichModule_iff]; intro v
  have h1 := hsha v; have h2 := hsha_conj v
  rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
    firstCohomologyMk_eq_zero_iff_exists] at h1 h2
  obtain ⟨m₁, hm₁⟩ := h1; obtain ⟨m₂, hm₂⟩ := h2
  change cohomPullbackLinearMap S ((evenSubgroup r₀).subtype.comp (δ v)) _
      (firstCohomologyLinearMk S Γ _ _) = 0
  rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
    firstCohomologyMk_eq_zero_iff_exists]
  refine ⟨PullbackAction.of
      ((u3UpperRightIncl r₀ ρ₁ ρ₂ m₁.val).val + c₀ • (u3UpperRightIncl r₀ ρ₁ ρ₂ m₂.val).val),
    fun d ↦ PullbackAction.ext ?_⟩
  rw [cocyclePullbackLinearMap_apply_val, PullbackAction.val_sub, PullbackAction.val_smul_group]
  change (indexTwoCorestrictionCocycle S (evenSubgroup r₀) c₀ _ _ _ _).1 (δ v d).1 = _
  rw [indexTwoCorestrictionCocycle_apply_mem]
  have hd1 := congrArg PullbackAction.val (hm₁ d); have hd2 := congrArg PullbackAction.val (hm₂ d)
  rw [cocyclePullbackLinearMap_apply_val, PullbackAction.val_sub,
    PullbackAction.val_smul_group] at hd1 hd2
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk] at hd2
  change (u3UpperRightIncl r₀ ρ₁ ρ₂ (z.1 _)).val + c₀ • (u3UpperRightIncl r₀ ρ₁ ρ₂ (z.1 _)).val = _
  rw [hd1, hd2, map_sub, map_sub, u3UpperRightIncl_equivariant r₀ ρ₁ ρ₂ heven,
    u3UpperRightIncl_equivariant r₀ ρ₁ ρ₂ heven]
  simp only [PullbackAction.val_sub, PullbackAction.val_smul_group, Subgroup.coe_subtype,
    MonoidHom.comp_apply, smul_add, smul_sub]
  rw [show c₀ • ((c₀⁻¹ * (δ v d).1 * c₀) • (u3UpperRightIncl r₀ ρ₁ ρ₂ m₂.val).val) =
      (δ v d).1 • (c₀ • (u3UpperRightIncl r₀ ρ₁ ρ₂ m₂.val).val) by
    rw [← mul_smul, ← mul_smul]; congr 1; group]; abel
end BlockDiagEmbedding
end PolarizedSelmerAndBlockGMA

/-! ### Section 4: DVR Cardinality–Length–Fitting Laws and Wiles–Lenstra Numerical Criterion -/

section DvrLengthCardinalityWilesLenstra

/-- Every simple module over a commutative local ring `𝒪` is isomorphic to `𝒪 / 𝔪_𝒪`. -/
theorem simple_equiv_quot_maximalIdeal_of_isLocalRing {𝒪 M : Type*} [CommRing 𝒪]
    [IsLocalRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [IsSimpleModule 𝒪 M] :
    Nonempty (M ≃ₗ[𝒪] 𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) := by
  obtain ⟨I, hmax, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal (R := 𝒪) (M := M)).mp inferInstance
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ (IsLocalRing.eq_maximalIdeal hmax))⟩
private lemma enat_eq_zero_of_add_le {a b : ℕ∞} (h : a + b ≤ b) (hb : b < ⊤) : a = 0 := by
  have ha_ne : a ≠ ⊤ := fun ha ↦ hb.ne (top_unique (by rwa [ha, top_add] at h))
  rw [← ENat.natCast_toNat ha_ne, ← ENat.natCast_toNat hb.ne] at h
  have hnat : ENat.toNat a + ENat.toNat b ≤ ENat.toNat b := by exact_mod_cast h
  rw [← ENat.natCast_toNat ha_ne, show ENat.toNat a = 0 by omega]; rfl
private lemma dvr_length_quot_span_pow {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ) :
    Module.length 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ m}) = (m : ℕ∞) := by
  have heq : Ideal.span {ϖ ^ m} = IsLocalRing.maximalIdeal 𝒪 ^ m := by
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [(Submodule.quotEquivOfEq _ _ heq).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- **Local-Ring Cardinality–Length Formula**: `Nat.card M = Nat.card (𝒪 / 𝔪_𝒪) ^ length(M)`. -/
theorem natCard_eq_resCard_pow_length_of_isLocalRing {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)] :
    ∀ (n : ℕ) {M : Type*} [AddCommGroup M] [Module 𝒪 M],
      Module.length 𝒪 M = (n : ℕ∞) →
      Finite M ∧ Nat.card M = Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ n := by
  intro n; induction n with
  | zero =>
    intro M _ _ hlen; have : Subsingleton M := Module.length_eq_zero_iff.mp hlen
    exact ⟨Finite.of_subsingleton, by rw [pow_zero, Nat.card_unique]⟩
  | succ k ih =>
    intro M _ _ hlen
    have hfl : IsFiniteLength 𝒪 M := Module.length_ne_top_iff.mp (hlen ▸ ENat.natCast_ne_top _)
    obtain ⟨s, hs0, hsT⟩ := isFiniteLength_iff_exists_compositionSeries.mp hfl
    have hslen : s.length = k + 1 := by
      have := Module.length_compositionSeries s hs0 hsT; rw [hlen] at this; exact_mod_cast this
    let S : Submodule 𝒪 M := s ⟨1, by omega⟩
    have hS_simple : IsSimpleModule 𝒪 S := isSimpleModule_iff_isAtom.mpr (bot_covBy_iff.mp (by
      have hstep := s.step ⟨0, by omega⟩; change s.head ⋖ S at hstep; rwa [hs0] at hstep))
    obtain ⟨eS⟩ := simple_equiv_quot_maximalIdeal_of_isLocalRing (𝒪 := 𝒪) (M := S)
    have hQ_len : Module.length 𝒪 (M ⧸ S) = (k : ℕ∞) := by
      have hadd := Module.length_eq_add_of_exact S.subtype S.mkQ (Submodule.subtype_injective S)
        (Submodule.mkQ_surjective S) (LinearMap.exact_subtype_mkQ S)
      rw [hlen, Module.length_eq_one_iff.mpr hS_simple] at hadd
      have hne_top : Module.length 𝒪 (M ⧸ S) ≠ ⊤ := fun ht ↦ by
        rw [ht, add_top] at hadd; exact ENat.natCast_ne_top (k + 1) hadd
      rw [← ENat.natCast_toNat hne_top] at hadd ⊢
      have hnat : k + 1 = 1 + ENat.toNat (Module.length 𝒪 (M ⧸ S)) := by exact_mod_cast hadd
      congr 1; omega
    obtain ⟨hFinQ, hCardQ⟩ := ih hQ_len
    let eProd := S.toAddSubgroup.addGroupEquivQuotientProdAddSubgroup
    have : Finite (M ⧸ S.toAddSubgroup) := hFinQ
    have : Finite S.toAddSubgroup := Finite.of_equiv _ eS.symm.toEquiv
    refine ⟨Finite.of_equiv _ eProd.symm, ?_⟩
    rw [Nat.card_congr eProd, Nat.card_prod,
      show Nat.card (M ⧸ S.toAddSubgroup) = Nat.card (M ⧸ S) from rfl,
      show Nat.card S.toAddSubgroup = Nat.card S from rfl,
      hCardQ, Nat.card_congr eS.toEquiv, pow_succ]
/-- **DVR Prime-Power Quotient Cardinality**: `|𝒪 / (ϖ^m)| = |𝒪 / 𝔪|^m`. -/
theorem dvr_natCard_quot_pow_irreducible {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ) :
    Finite (𝒪 ⧸ Ideal.span {ϖ ^ m}) ∧
      Nat.card (𝒪 ⧸ Ideal.span {ϖ ^ m}) = Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ m :=
  natCard_eq_resCard_pow_length_of_isLocalRing m (dvr_length_quot_span_pow hϖ m)

private lemma fittingIdeal_pi_zero_aux' {R ι : Type*} [CommRing R] [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] :
    TauCeti.fittingIdeal R (∀ i, M i) 0 = ∏ i : ι, TauCeti.fittingIdeal R (M i) 0 := by
  classical
  have hfin : ∀ s : Finset ι,
      TauCeti.fittingIdeal R (∀ i : s, M i) 0 = ∏ i ∈ s, TauCeti.fittingIdeal R (M i) 0 := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top, TauCeti.fittingIdeal_zero_eq_top_iff]; infer_instance
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, ← ih]
      let e : (∀ i : (insert a s : Finset ι), M i) ≃ₗ[R] M a × (∀ i : s, M i) :=
        { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i ↦ if h : i.1 = a then cast (congrArg M h.symm) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun f ↦ funext fun ⟨i, _⟩ ↦
            if h : i = a then by subst h; simp else by simp [h]
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp)
            (funext fun i ↦ by simp [show i.1 ≠ a from fun h ↦ ha (h ▸ i.2)])
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      rw [TauCeti.fittingIdeal_congr e 0, TauCeti.fittingIdeal_prod_zero]
  let eUniv : (∀ i : ι, M i) ≃ₗ[R] (∀ i : (Finset.univ : Finset ι), M i) :=
    { toFun := fun f i ↦ f i.1, invFun := fun f i ↦ f ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [TauCeti.fittingIdeal_congr eUniv 0, hfin Finset.univ]
/-- **DVR Fitting–Length–Cardinality Identity**: for any fg torsion module `M` over a DVR `𝒪`,
`Fitt_0(M) = 𝔪^{length(M)}`, `length(M) = length(𝒪 / Fitt_0(M)) < ⊤`, and `|M| = |𝒪 / Fitt_0(M)|`.
-/
theorem dvr_fittingIdeal_zero_length_and_card {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] [Module.Finite 𝒪 M]
    (hM : Module.IsTorsion 𝒪 M) :
    TauCeti.fittingIdeal 𝒪 M 0 =
        IsLocalRing.maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 M) ∧
      Module.length 𝒪 M = Module.length 𝒪 (𝒪 ⧸ TauCeti.fittingIdeal 𝒪 M 0) ∧
      Module.length 𝒪 M < ⊤ ∧
      (Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) →
        Nat.card M = Nat.card (𝒪 ⧸ TauCeti.fittingIdeal 𝒪 M 0)) := by
  classical
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion hM
  have hI (i : ι) : 𝒪 ∙ q i ^ k i = IsLocalRing.maximalIdeal 𝒪 ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi := e.trans (DirectSum.linearEquivFunOnFintype 𝒪 ι _)
  have hlen : Module.length 𝒪 M = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (hI i)).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  have hfit : TauCeti.fittingIdeal 𝒪 M 0 =
      IsLocalRing.maximalIdeal 𝒪 ^ ENat.toNat (Module.length 𝒪 M) := by
    rw [hlen, ENat.toNat_natCast, TauCeti.fittingIdeal_congr ePi 0, fittingIdeal_pi_zero_aux',
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [TauCeti.fittingIdeal_congr (Submodule.quotEquivOfEq _ _ (hI i)) 0,
      TauCeti.fittingIdeal_quotient_zero]
  have hlen_q : Module.length 𝒪 (𝒪 ⧸ TauCeti.fittingIdeal 𝒪 M 0) = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [hfit, hlen, ENat.toNat_natCast, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  refine ⟨hfit, hlen.trans hlen_q.symm, hlen ▸ ENat.natCast_lt_top _, fun _ ↦ ?_⟩
  exact (natCard_eq_resCard_pow_length_of_isLocalRing (∑ i : ι, k i) hlen).2.trans
    (natCard_eq_resCard_pow_length_of_isLocalRing (∑ i : ι, k i) hlen_q).2.symm

/-- **Finite-Length Surjection Saturation**: surjection with `length M ≤ length N < ⊤` is bijective.
-/
theorem bijective_of_surjective_of_length_le {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hsurj : Function.Surjective f)
    (hle : Module.length R M ≤ Module.length R N) (hfin : Module.length R N < ⊤) :
    Function.Bijective f := by
  refine ⟨?_, hsurj⟩
  have hadd := Module.length_eq_add_of_exact (LinearMap.ker f).subtype f
    (Submodule.subtype_injective _) hsurj (LinearMap.exact_subtype_ker_map f)
  have : Subsingleton (LinearMap.ker f) :=
    Module.length_eq_zero_iff.mp (enat_eq_zero_of_add_le (hadd ▸ hle) hfin)
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
  exact (Submodule.mem_bot R).mpr
    (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker f) 0))
/-- **Finite-Length Injection Saturation**: injection with `length N ≤ length M < ⊤` is bijective.
-/
theorem bijective_of_injective_of_length_le {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hinj : Function.Injective f)
    (hle : Module.length R N ≤ Module.length R M) (hfin : Module.length R M < ⊤) :
    Function.Bijective f := by
  refine ⟨hinj, ?_⟩
  have hadd := Module.length_eq_add_of_exact f (LinearMap.range f).mkQ hinj
    (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range f)
  have hsub : Subsingleton (N ⧸ LinearMap.range f) :=
    Module.length_eq_zero_iff.mp (enat_eq_zero_of_add_le (by rwa [hadd, add_comm] at hle) hfin)
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hsub)

private def cotangentMapOfEq {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R] [CommRing T]
    [Algebra 𝒪 R] [Algebra 𝒪 T] (φ : R →ₐ[𝒪] T) (lamR : R →ₐ[𝒪] 𝒪) (lamT : T →ₐ[𝒪] 𝒪)
    (h : lamT.comp φ = lamR) :
    Ideal.Cotangent (heckeAugIdeal lamR) →ₗ[𝒪] Ideal.Cotangent (heckeAugIdeal lamT) :=
  let I_R := heckeAugIdeal lamR; let I_T := heckeAugIdeal lamT
  let hmem : ∀ r ∈ I_R, φ r ∈ I_T := fun r hr ↦ by
    change lamT (φ r) = 0; exact (congrArg (fun f : R →ₐ[𝒪] 𝒪 ↦ f r) h).trans hr
  let mapI : I_R →ₗ[𝒪] I_T :=
    { toFun := fun x ↦ ⟨φ x.1, hmem x.1 x.2⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add φ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul φ r _) }
  Submodule.liftQ ((I_R • ⊤ : Submodule R I_R).restrictScalars 𝒪)
    ((I_T.toCotangent.restrictScalars 𝒪).comp mapI) fun z hz ↦ by
      rw [Submodule.restrictScalars_mem] at hz; rw [LinearMap.mem_ker]
      refine Submodule.smul_induction_on hz (fun r hr y _ ↦ ?_)
        (fun _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      change I_T.toCotangent ⟨φ (r * y.1), _⟩ = 0; rw [Ideal.toCotangent_eq_zero]
      change φ (r * y.1) ∈ I_T ^ 2; rw [map_mul, pow_two]
      exact Ideal.mul_mem_mul (hmem r hr) (hmem y.1 y.2)
/-- Functorial `𝒪`-linear cotangent homomorphism induced by `φ : R →ₐ[𝒪] T`. -/
def cotangentMapOfAlgHom {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R] [CommRing T]
    [Algebra 𝒪 R] [Algebra 𝒪 T] (φ : R →ₐ[𝒪] T) (lam : T →ₐ[𝒪] 𝒪) :
    Ideal.Cotangent (heckeAugIdeal (lam.comp φ)) →ₗ[𝒪] Ideal.Cotangent (heckeAugIdeal lam) :=
  cotangentMapOfEq φ (lam.comp φ) lam rfl
/-- Evaluation of `cotangentMapOfAlgHom` on `Ideal.toCotangent`. -/
@[simp] theorem cotangentMapOfAlgHom_toCotangent {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R]
    [CommRing T] [Algebra 𝒪 R] [Algebra 𝒪 T] (φ : R →ₐ[𝒪] T) (lam : T →ₐ[𝒪] 𝒪)
    (x : heckeAugIdeal (lam.comp φ)) :
    cotangentMapOfAlgHom φ lam ((heckeAugIdeal (lam.comp φ)).toCotangent x) =
      (heckeAugIdeal lam).toCotangent ⟨φ x.1, x.2⟩ := by rfl
/-- If `φ : R →ₐ[𝒪] T` is surjective, then `cotangentMapOfAlgHom φ lam` is surjective. -/
theorem cotangentMapOfAlgHom_surjective {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R] [CommRing T]
    [Algebra 𝒪 R] [Algebra 𝒪 T] {φ : R →ₐ[𝒪] T} (hφ : Function.Surjective φ) (lam : T →ₐ[𝒪] 𝒪) :
    Function.Surjective (cotangentMapOfAlgHom φ lam) := fun y ↦ by
  obtain ⟨t, rfl⟩ := (heckeAugIdeal lam).toCotangent_surjective y; obtain ⟨r, hr⟩ := hφ t.1
  have hr_mem : r ∈ heckeAugIdeal (lam.comp φ) := by change lam (φ r) = 0; rw [hr]; exact t.2
  exact ⟨(heckeAugIdeal (lam.comp φ)).toCotangent ⟨r, hr_mem⟩,
    congrArg (heckeAugIdeal lam).toCotangent (Subtype.ext hr)⟩
private def cotangentEquivOfAlgEquiv {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R] [CommRing T]
    [Algebra 𝒪 R] [Algebra 𝒪 T] (e : R ≃ₐ[𝒪] T) (lam : R →ₐ[𝒪] 𝒪) :
    Ideal.Cotangent (heckeAugIdeal (lam.comp e.symm.toAlgHom)) ≃ₗ[𝒪]
      Ideal.Cotangent (heckeAugIdeal lam) :=
  LinearEquiv.ofLinearMap (cotangentMapOfAlgHom e.symm.toAlgHom lam)
    (cotangentMapOfEq e.toAlgHom lam (lam.comp e.symm.toAlgHom) (by ext x; simp))
    (LinearMap.ext fun y ↦ by
      obtain ⟨u, rfl⟩ := (heckeAugIdeal lam).toCotangent_surjective y
      exact congrArg (heckeAugIdeal lam).toCotangent (Subtype.ext (e.symm_apply_apply u.1)))
    (LinearMap.ext fun x ↦ by
      obtain ⟨u, rfl⟩ := (heckeAugIdeal (lam.comp e.symm.toAlgHom)).toCotangent_surjective x
      exact congrArg (heckeAugIdeal _).toCotangent (Subtype.ext (e.apply_symm_apply u.1)))
private lemma isTorsion_of_length_lt_top_dvr' {𝒪 M : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [AddCommGroup M] [Module 𝒪 M] (hlen : Module.length 𝒪 M < ⊤) :
    Module.IsTorsion 𝒪 M := by
  intro x; by_contra hntor
  have hinj : Function.Injective (LinearMap.toSpanSingleton 𝒪 M x) := fun a b hab ↦ by
    by_contra hne
    refine hntor ⟨⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)⟩, ?_⟩
    change (a - b) • x = 0; rw [sub_smul, show a • x = b • x from hab, sub_self]
  have htop : Module.length 𝒪 𝒪 = ⊤ := by
    by_contra hne; let k : ℕ := ENat.toNat (Module.length 𝒪 𝒪) + 1
    have hq := Module.length_le_of_surjective (IsLocalRing.maximalIdeal 𝒪 ^ k).mkQ
      (Submodule.mkQ_surjective _)
    rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal 𝒪 k, ← ENat.natCast_toNat hne,
      ENat.natCast_le_natCast] at hq; omega
  exact (not_lt_of_ge (htop ▸ Module.length_le_of_injective _ hinj)) hlen
private lemma hidaCongruenceIdeal_le_of_algEquiv {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R]
    [CommRing T] [Algebra 𝒪 R] [Algebra 𝒪 T] (e : R ≃ₐ[𝒪] T) (lam : T →ₐ[𝒪] 𝒪) :
    hidaCongruenceIdeal (lam.comp e.toAlgHom) ≤ hidaCongruenceIdeal lam := by
  intro a ha; rw [hidaCongruenceIdeal_eq_map] at ha ⊢
  refine Submodule.span_induction (fun y hy ↦ ?_) (Ideal.zero_mem _)
    (fun _ _ _ _ h₁ h₂ ↦ Ideal.add_mem _ h₁ h₂) (fun r _ _ h₁ ↦ Ideal.mul_mem_left _ r h₁) ha
  rcases hy with ⟨x, hx, rfl⟩; refine Ideal.mem_map_of_mem lam.toRingHom ?_
  rw [SetLike.mem_coe, Submodule.mem_annihilator] at hx; rw [Submodule.mem_annihilator]
  intro z hz; have hpre : e.symm z ∈ heckeAugIdeal (lam.comp e.toAlgHom) := by
    change lam (e (e.symm z)) = 0; rw [e.apply_symm_apply]; exact hz
  simpa [smul_eq_mul, map_mul] using congrArg e (hx (e.symm z) hpre)
private lemma hidaCongruenceIdeal_comp_algEquiv' {𝒪 R T : Type*} [CommRing 𝒪] [CommRing R]
    [CommRing T] [Algebra 𝒪 R] [Algebra 𝒪 T] (e : R ≃ₐ[𝒪] T) (lam : T →ₐ[𝒪] 𝒪) :
    hidaCongruenceIdeal (lam.comp e.toAlgHom) = hidaCongruenceIdeal lam := by
  refine le_antisymm (hidaCongruenceIdeal_le_of_algEquiv e lam) ?_
  have hcomp : (lam.comp e.toAlgHom).comp e.symm.toAlgHom = lam := by ext x; simp
  simpa only [hcomp] using hidaCongruenceIdeal_le_of_algEquiv e.symm (lam.comp e.toAlgHom)

/-- **Wiles–Lenstra Complete-Intersection Numerical Criterion (Length, Fitting, and Cardinality)**.
-/
theorem wiles_lenstra_ci_numerical_criterion
    {𝒪 R T : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [CommRing R] [CommRing T] [Algebra 𝒪 R] [Algebra 𝒪 T]
    (φ : R →ₐ[𝒪] T) (hφ : Function.Surjective φ) (lam : T →ₐ[𝒪] 𝒪)
    {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [IsReduced (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (eCI : T ≃ₐ[𝒪] (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)))
    (hf0 : ∀ i : Fin c, MvPowerSeries.constantCoeff (f i) = 0)
    (hlamX : ∀ j : Fin c,
      lam (eCI.symm (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j))) = 0) :
    let Φ_T := Ideal.Cotangent (heckeAugIdeal lam)
    let Φ_R := Ideal.Cotangent (heckeAugIdeal (lam.comp φ))
    ∃ (_ : Module.Finite 𝒪 Φ_T),
      hidaCongruenceIdeal lam ≠ ⊥ ∧ Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) < ⊤ ∧
      Module.length 𝒪 Φ_T = Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ∧
      Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ≤ Module.length 𝒪 Φ_R ∧
      TauCeti.fittingIdeal 𝒪 Φ_T 0 = hidaCongruenceIdeal lam ∧
      (∀ (_ : Module.Finite 𝒪 Φ_R), TauCeti.fittingIdeal 𝒪 Φ_R 0 ≤ hidaCongruenceIdeal lam) ∧
      (Module.length 𝒪 Φ_R ≤ Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) →
        Function.Bijective (cotangentMapOfAlgHom φ lam) ∧
          (∀ (_ : Module.Finite 𝒪 Φ_R), TauCeti.fittingIdeal 𝒪 Φ_R 0 = hidaCongruenceIdeal lam)) ∧
      (Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) →
        Nat.card (𝒪 ⧸ hidaCongruenceIdeal lam) = Nat.card Φ_T ∧
          (Module.length 𝒪 Φ_R < ⊤ → Nat.card (𝒪 ⧸ hidaCongruenceIdeal lam) ≤ Nat.card Φ_R ∧
            (Nat.card Φ_R ≤ Nat.card (𝒪 ⧸ hidaCongruenceIdeal lam) →
              Function.Bijective (cotangentMapOfAlgHom φ lam)))) := by
  intro Φ_T Φ_R; let lamCI := lam.comp eCI.symm.toAlgHom
  obtain ⟨hneCI, hlenCI⟩ :=
    completeIntersection_cotangent_length_eq_hidaCongruence f lamCI hf0 hlamX
  have hhida_eq := (hidaCongruenceIdeal_comp_algEquiv' eCI.symm lam).symm
  let eCot := cotangentEquivOfAlgEquiv eCI lam
  have hne : hidaCongruenceIdeal lam ≠ ⊥ := hhida_eq.symm ▸ hneCI
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪
  obtain ⟨d, hd⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
  have hhida_pow : hidaCongruenceIdeal lam = IsLocalRing.maximalIdeal 𝒪 ^ d := by
    rw [hd, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow]
  have hlen_quot : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) = (d : ℕ∞) := by
    rw [(Submodule.quotEquivOfEq _ _ hhida_pow).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  have hlen_lt : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) < ⊤ :=
    hlen_quot ▸ ENat.natCast_lt_top d
  have hlenT : Module.length 𝒪 Φ_T = Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) := by
    rw [eCot.symm.length_eq, hlenCI, hhida_eq]
  have hsurj_cot := cotangentMapOfAlgHom_surjective hφ lam
  have hlenR_ge := hlenT ▸ Module.length_le_of_surjective (cotangentMapOfAlgHom φ lam) hsurj_cot
  have : Module.Finite 𝒪 (heckeAugIdeal lamCI) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian ((heckeAugIdeal lamCI).restrictScalars 𝒪))
  have : Module.Finite 𝒪 (Ideal.Cotangent (heckeAugIdeal lamCI)) :=
    Module.Finite.of_surjective ((heckeAugIdeal lamCI).toCotangent.restrictScalars 𝒪)
      (heckeAugIdeal lamCI).toCotangent_surjective
  have hfinT : Module.Finite 𝒪 Φ_T := Module.Finite.equiv eCot
  have hfitT : TauCeti.fittingIdeal 𝒪 Φ_T 0 = hidaCongruenceIdeal lam := by
    rw [(dvr_fittingIdeal_zero_length_and_card (isTorsion_of_length_lt_top_dvr'
      (hlenT.symm ▸ hlen_lt))).1, hlenT, hlen_quot, ENat.toNat_natCast, hhida_pow]
  refine ⟨hfinT, hne, hlen_lt, hlenT, hlenR_ge, hfitT,
    fun _ ↦ (fittingIdeal_zero_le_of_surjective hsurj_cot).trans_eq hfitT, fun hsat ↦ ?_,
    fun _ ↦ ?_⟩
  · have hbij := bijective_of_surjective_of_length_le hsurj_cot
      (hlenT.symm ▸ hsat) (hlenT.symm ▸ hlen_lt)
    exact ⟨hbij, fun _ ↦ by
      rw [TauCeti.fittingIdeal_congr (LinearEquiv.ofBijective _ hbij) 0, hfitT]⟩
  · have : Nontrivial (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) :=
      Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal 𝒪).ne_top
    have hq_gt : 1 < Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) := Finite.one_lt_card
    have hcard_q := (natCard_eq_resCard_pow_length_of_isLocalRing d hlen_quot).2
    have hcard_T := (natCard_eq_resCard_pow_length_of_isLocalRing d (hlenT.trans hlen_quot)).2
    refine ⟨hcard_q.trans hcard_T.symm, fun hR_fin ↦ ?_⟩
    let r := ENat.toNat (Module.length 𝒪 Φ_R)
    have hr_eq : Module.length 𝒪 Φ_R = (r : ℕ∞) := (ENat.natCast_toNat hR_fin.ne).symm
    have hcard_R := (natCard_eq_resCard_pow_length_of_isLocalRing r hr_eq).2
    have hd_le_r : d ≤ r := ENat.natCast_le_natCast.mp (hlen_quot ▸ hr_eq ▸ hlenR_ge)
    refine ⟨hcard_q.symm ▸ hcard_R.symm ▸ Nat.pow_le_pow_right (by omega) hd_le_r, fun hle_c ↦ ?_⟩
    exact bijective_of_surjective_of_length_le hsurj_cot (by
      rw [hr_eq, hlenT, hlen_quot]
      exact_mod_cast (Nat.pow_le_pow_iff_right hq_gt).mp (hcard_R ▸ hcard_q ▸ hle_c))
      (hlenT.symm ▸ hlen_lt)
end DvrLengthCardinalityWilesLenstra

/-! ### Section 5: Polarized `U(3)` Selmer Bounds, `Ш` Embeddings, and Wiles–Lenstra Master -/

section PolarizedU3SelmerMaster
variable {𝒪 K Γ X : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  {ϖ : 𝒪} (hϖ : Irreducible ϖ) (m : ℕ) [Field K] [Algebra 𝒪 K] [Group Γ]
  (hinj : Function.Injective (algebraMap 𝒪 K)) (B C : Submodule 𝒪 K)
  (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap 𝒪 K))
  (hI : reducibilityIdeal B C ≤ Ideal.span {ϖ ^ m})
  (hIQ : ∀ r ∈ Ideal.span {ϖ ^ m}, algebraMap 𝒪 (𝒪 ⧸ Ideal.span {ϖ ^ m}) r = 0 :=
    fun _ hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  (r₀ : Γ →* CHTGroup (Fin 3) (𝒪 ⧸ Ideal.span {ϖ ^ m})) (c₀ : Γ) (hc₀ : (r₀ c₀).parity = true)
  (J₂ : Matrix.GeneralLinearGroup (Fin 2) (𝒪 ⧸ Ideal.span {ϖ ^ m}))
  (j₁ : Matrix.GeneralLinearGroup (Fin 1) (𝒪 ⧸ Ideal.span {ϖ ^ m}))
  (hodd_mat : (r₀ c₀).mat = u3BlockDiagGL (J₂, j₁))
  (ρ : evenSubgroup r₀ →* (blockGMA (Fin 2) (Fin 1) B C hBC)ˣ)
  (hsurj : Function.Surjective (MonoidAlgebra.lift 𝒪 (blockGMA (Fin 2) (Fin 1) B C hBC)
    (evenSubgroup r₀) ((Units.coeHom _).comp ρ)))
  (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g =
    u3BlockDiagGL (blockGMADiagLeftRep hinj hI hIQ ρ g, blockGMADiagRightRep hinj hI hIQ ρ g))
  {V : Type*} {D_grp I_grp : V → Type*} [∀ v, Group (D_grp v)] [∀ v, Group (I_grp v)]
  (δ : ∀ v, D_grp v →* evenSubgroup r₀) (ι : ∀ v, I_grp v →* D_grp v)
  (hCommUR : ∀ (v : V) (σ : I_grp v), Commute (ρ (δ v (ι v σ)) : blockGMA (Fin 2) (Fin 1) B C hBC)
    (blockIdemLeft (Fin 2) (Fin 1) B C hBC))
  (hCommUR_conj : ∀ (v : V) (σ : I_grp v), Commute (ρ ⟨c₀⁻¹ * (δ v (ι v σ)).1 * c₀,
    normal_conj_mem (evenSubgroup r₀) c₀ (δ v (ι v σ))⟩ : blockGMA (Fin 2) (Fin 1) B C hBC)
    (blockIdemLeft (Fin 2) (Fin 1) B C hBC))
  [AddCommGroup X] [Module 𝒪 X] [Module.Finite 𝒪 X]
  (p : X →ₗ[𝒪] (polarizedSelmerModule (𝒪 ⧸ Ideal.span {ϖ ^ m}) r₀
    (fun v ↦ (evenSubgroup r₀).subtype.comp (δ v))
    (unramifiedBlockGMASelmerStructure (𝒪 ⧸ Ideal.span {ϖ ^ m}) (PolarizedAdjointModule r₀)
      (fun v ↦ (evenSubgroup r₀).subtype.comp (δ v)) ι) →ₗ[𝒪 ⧸ Ideal.span {ϖ ^ m}]
    (𝒪 ⧸ Ideal.span {ϖ ^ m})))
  (hp : Function.Surjective p)

include hϖ hinj hI hIQ c₀ hc₀ J₂ j₁ hodd_mat ρ hsurj heven hCommUR hCommUR_conj p hp in
/-- **Automatic DVR Polarized `U(3)` Selmer Bound or Endoscopic GMA Obstruction**. -/
theorem u3_polarized_selmer_gma_bound_or_obstruction :
    let Q := 𝒪 ⧸ Ideal.span {ϖ ^ m}
    let δG := fun v ↦ (evenSubgroup r₀).subtype.comp (δ v)
    let H1_pol := polarizedSelmerModule Q r₀ δG
      (unramifiedBlockGMASelmerStructure Q (PolarizedAdjointModule r₀) δG ι)
    let _ : Module 𝒪 H1_pol := Module.compHom _ (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}))
    (reducibilityIdeal B C = ⊥ ∧ (B = ⊥ ∨ C = ⊥) ∧
      ∀ (H : Type) [Monoid H] (σ : H →* blockGMA (Fin 2) (Fin 1) B C hBC),
        ¬ IsIrreducibleThreeDim ((u3BlockMatrixHom hBC).toMonoidHom.comp σ)) ∨
    (reducibilityIdeal B C ≠ ⊥ ∧ (∃ j : Q →ₗ[Q] H1_pol, Function.Injective j) ∧
      (m : ℕ∞) ≤ Module.length 𝒪 H1_pol ∧ TauCeti.fittingIdeal 𝒪 X 0 ≤ Ideal.span {ϖ ^ m} ∧
      (m : ℕ∞) ≤ Module.length 𝒪 X ∧ (Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) → Finite H1_pol →
        Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ m ≤ Nat.card H1_pol)) := by
  intro Q δG H1_pol _
  by_cases hJ : reducibilityIdeal B C = ⊥
  · rcases u3_gma_irreducible_or_endoscopic_obstruction hinj B C (fun b hb c hc ↦ by
        simpa [LinearMap.mem_range] using hBC b hb c hc) with
      ⟨hJ', hBC_bot, -, hred⟩ | ⟨hJ', -, -⟩
    · exact Or.inl ⟨hJ', hBC_bot, hred⟩
    · exact False.elim (hJ' hJ)
  · right; obtain ⟨-, hexπ⟩ := exists_linearEquiv_of_dvr_reducibilityIdeal_ne_bot hinj hBC hJ
    obtain ⟨π, hπ⟩ := hexπ (Ideal.span {ϖ ^ m})
    let mulπ : Q →ₗ[Q] (B →ₗ[𝒪] Q) :=
      { toFun := fun q ↦ q • π, map_add' := fun q₁ q₂ ↦ by ext b; exact add_mul q₁ q₂ (π b)
        map_smul' := fun q₁ q₂ ↦ by ext b; exact mul_assoc q₁ q₂ (π b) }
    have hmulπ_inj : Function.Injective mulπ := fun q₁ q₂ h ↦ by
      obtain ⟨b, hb⟩ := hπ 1; simpa [mulπ, hb] using LinearMap.congr_fun h b
    let j : Q →ₗ[Q] H1_pol := LinearMap.codRestrict H1_pol
      ((u3BlockToPolarizedH1 r₀ _ _ heven c₀ hc₀).comp
        ((gmaCocycleClassSLinear hinj hI hIQ ρ Q).comp mulπ)) fun q ↦ by
      have hUR_of : ∀ g, Commute (ρ g : blockGMA (Fin 2) (Fin 1) B C hBC)
          (blockIdemLeft (Fin 2) (Fin 1) B C hBC) → gmaCocycle hinj hI hIQ ρ (mulπ q) g = 0 :=
        fun g hg ↦ by
          apply BlockGMAAdjoint.ext
          rw [toMatrix_gmaCocycle, ((commute_blockIdemLeft_iff _).mp hg).1,
            BlockGMAAdjoint.toMatrix_zero]; ext i j; simp [matMulRight_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply,
        show gmaCocycleClassSLinear hinj hI hIQ ρ Q (mulπ q) = firstCohomologyLinearMk Q _ _
          ⟨gmaCocycle hinj hI hIQ ρ (mulπ q), isOneCocycle_gmaCocycle hinj hI hIQ ρ (mulπ q)⟩ by
          rw [gmaCocycleClassSLinear_apply, gmaCocycleClass_apply, firstCohomologyLinearMk_apply]]
      exact u3BlockToPolarizedH1_mem_unramifiedPolarizedSelmer r₀ _ _ heven c₀ hc₀ δ ι _
        (fun v σ ↦ hUR_of _ (hCommUR v σ)) (fun v σ ↦ hUR_of _ (hCommUR_conj v σ))
    have hj : Function.Injective j := fun _ _ h ↦ hmulπ_inj (gmaCocycleClassSLinear_injective
      hinj hI hIQ ρ hsurj (u3BlockToPolarizedH1_injective r₀ _ _ heven c₀ hc₀ J₂ j₁ hodd_mat
        (congrArg Subtype.val h)))
    let jO : Q →ₗ[𝒪] H1_pol :=
      { toFun := j, map_add' := j.map_add',
        map_smul' := fun r q ↦ j.map_smul (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) r) q }
    have hev : Function.Surjective
        (((Module.Dual.eval Q H1_pol (j 1)).restrictScalars 𝒪).comp p) :=
      (exists_linearMap_surjective_dual_of_dvr_pow_embedding hϖ m j hj).comp hp
    refine ⟨hJ, ⟨j, hj⟩, dvr_length_quot_span_pow hϖ m ▸ Module.length_le_of_injective jO hj,
      fittingIdeal_zero_le_ideal_of_surjective_quotient hev,
      le_length_of_surjective_quotient_pow hϖ hev, fun _ _ ↦
        (dvr_natCard_quot_pow_irreducible hϖ m).2 ▸ Nat.card_le_card_of_injective j hj⟩

include hϖ hinj hI hIQ c₀ hc₀ J₂ j₁ hodd_mat ρ hsurj heven hCommUR hCommUR_conj p hp in
/-- **Unified Polarized `U(3)` Tate–Shafarevich Inflation, Selmer Length, and Wiles–Lenstra
Numerical Criterion Theorem**. -/
theorem u3_polarized_selmer_wiles_lenstra_criterion
    {R_def T Q_ext : Type*} [CommRing R_def] [CommRing T] [Algebra 𝒪 R_def] [Algebra 𝒪 T]
    (φ : R_def →ₐ[𝒪] T) (hφ : Function.Surjective φ) (lam : T →ₐ[𝒪] 𝒪)
    (hCong : hidaCongruenceIdeal lam = Ideal.span {ϖ ^ m})
    {c : ℕ} (f : Fin c → MvPowerSeries (Fin c) 𝒪)
    [Module.Finite 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [Module.Free 𝒪 (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    [IsReduced (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f))]
    (eCI : T ≃ₐ[𝒪] (MvPowerSeries (Fin c) 𝒪 ⧸ Ideal.span (Set.range f)))
    (hf0 : ∀ i : Fin c, MvPowerSeries.constantCoeff (f i) = 0)
    (hlamX : ∀ j : Fin c,
      lam (eCI.symm (Ideal.Quotient.mk (Ideal.span (Set.range f)) (MvPowerSeries.X j))) = 0)
    [Group Q_ext] (π_ext : Γ →* Q_ext) (hπ_ext : Function.Surjective π_ext)
    {DQ_grp : V → Type*} [∀ v, Group (DQ_grp v)]
    (δQ : ∀ v, DQ_grp v →* Q_ext) (p_loc : ∀ v, D_grp v →* DQ_grp v)
    (hloc_comm : ∀ (v : V) (d : D_grp v), π_ext (δ v d).1 = δQ v (p_loc v d)) :
    let Q := 𝒪 ⧸ Ideal.span {ϖ ^ m}
    let δG := fun v ↦ (evenSubgroup r₀).subtype.comp (δ v)
    let Sha_ext := tateShafarevichModule (fun v ↦ cohomPullbackLinearMap Q (δQ v)
        (QuotientFixedPoints π_ext hπ_ext (PolarizedAdjointModule r₀)))
    let H1_pol := polarizedSelmerModule Q r₀ δG
      (unramifiedBlockGMASelmerStructure Q (PolarizedAdjointModule r₀) δG ι)
    let Φ_T := Ideal.Cotangent (heckeAugIdeal lam)
    let Φ_R := Ideal.Cotangent (heckeAugIdeal (lam.comp φ))
    let _ : Module 𝒪 Sha_ext := Module.compHom _ (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}))
    let _ : Module 𝒪 H1_pol := Module.compHom _ (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}))
    Module.length 𝒪 Φ_T = Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) ∧
      Module.length 𝒪 Φ_T ≤ Module.length 𝒪 Φ_R ∧
      Module.length 𝒪 Sha_ext ≤ Module.length 𝒪 H1_pol ∧
      ((reducibilityIdeal B C = ⊥ ∧ (B = ⊥ ∨ C = ⊥) ∧
        ∀ (H : Type) [Monoid H] (σ : H →* blockGMA (Fin 2) (Fin 1) B C hBC),
          ¬ IsIrreducibleThreeDim ((u3BlockMatrixHom hBC).toMonoidHom.comp σ)) ∨
      (reducibilityIdeal B C ≠ ⊥ ∧ TauCeti.fittingIdeal 𝒪 X 0 ≤ hidaCongruenceIdeal lam ∧
        Module.length 𝒪 Φ_T ≤ Module.length 𝒪 X ∧ Module.length 𝒪 Φ_T ≤ Module.length 𝒪 H1_pol ∧
        (Module.length 𝒪 H1_pol ≤ Module.length 𝒪 Φ_T →
          Nonempty (Q ≃ₗ[Q] H1_pol) ∧ Module.length 𝒪 Sha_ext ≤ Module.length 𝒪 Φ_T) ∧
        (Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) → Finite H1_pol →
          Nat.card Φ_T ≤ Nat.card H1_pol ∧ Nat.card Sha_ext ≤ Nat.card H1_pol))) := by
  intro Q δG Sha_ext H1_pol Φ_T Φ_R _ _
  obtain ⟨_, _, _, hlenT, hlenR_ge, _, _, _, hCardWL⟩ :=
    wiles_lenstra_ci_numerical_criterion φ hφ lam f eCI hf0 hlamX
  have hlen_cong : Module.length 𝒪 (𝒪 ⧸ hidaCongruenceIdeal lam) = (m : ℕ∞) := by
    rw [(Submodule.quotEquivOfEq _ _ hCong).length_eq, dvr_length_quot_span_pow hϖ m]
  let hleSha := polarizedShaModule_le_polarizedSelmerModule Q r₀ δG
    (unramifiedBlockGMASelmerStructure Q (PolarizedAdjointModule r₀) δG ι)
  let shaToPol : Sha_ext →ₗ[Q] H1_pol :=
    (Submodule.inclusion hleSha).comp (shaInflationEmbedding Q π_ext hπ_ext δG δQ p_loc hloc_comm)
  have hsha_inj : Function.Injective shaToPol := (Submodule.inclusion_injective hleSha).comp
    (shaInflationEmbedding_injective Q π_ext hπ_ext δG δQ p_loc hloc_comm)
  let shaToPolO : Sha_ext →ₗ[𝒪] H1_pol :=
    { toFun := shaToPol, map_add' := shaToPol.map_add',
      map_smul' := fun r x ↦ shaToPol.map_smul (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) r) x }
  have hsha_len := Module.length_le_of_injective shaToPolO hsha_inj
  refine ⟨hlenT, hlenT.symm ▸ hlenR_ge, hsha_len, ?_⟩
  rcases u3_polarized_selmer_gma_bound_or_obstruction hϖ m hinj B C hBC hI hIQ r₀ c₀ hc₀ J₂ j₁
      hodd_mat ρ hsurj heven δ ι hCommUR hCommUR_conj p hp with
    hobs | ⟨hJ, ⟨j, hj⟩, hlenSel, hfit, hlenX, hcardSel⟩
  · exact Or.inl hobs
  · right; have hlenT_m : Module.length 𝒪 Φ_T = (m : ℕ∞) := hlenT.trans hlen_cong
    let jO : Q →ₗ[𝒪] H1_pol :=
      { toFun := j, map_add' := j.map_add',
        map_smul' := fun r q ↦ j.map_smul (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) r) q }
    refine ⟨hJ, hCong.symm ▸ hfit, hlenT_m.symm ▸ hlenX, hlenT_m.symm ▸ hlenSel,
      fun hsat ↦ ?_, fun hFinRes hFinH1 ↦ ?_⟩
    · have hbijO : Function.Bijective jO := bijective_of_injective_of_length_le hj
        (by rw [dvr_length_quot_span_pow hϖ m, ← hlenT_m]; exact hsat)
        (dvr_length_quot_span_pow hϖ m ▸ ENat.natCast_lt_top m)
      exact ⟨⟨LinearEquiv.ofBijective j hbijO⟩, hsha_len.trans hsat⟩
    · have hcardT : Nat.card Φ_T = Nat.card (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪) ^ m := by
        rw [← (hCardWL hFinRes).1, hCong]; exact (dvr_natCard_quot_pow_irreducible hϖ m).2
      exact ⟨hcardT ▸ hcardSel hFinRes hFinH1, Nat.card_le_card_of_injective shaToPol hsha_inj⟩
end PolarizedU3SelmerMaster

/-! ### Section 6: Ground Realizations and Sharpness Witnesses -/

section GroundRealizationsAndSharpness

private lemma zmodTwoJRep_even_toAdd_eq_zero (n : Type*) [DecidableEq n] [Fintype n]
    (S : Type*) [CommRing S] (g : evenSubgroup (zmodTwoJRep n S)) :
    Multiplicative.toAdd g.1 = 0 := by
  by_contra hne; have hp := mem_evenSubgroup_iff.mp g.2
  rw [zmodTwoJRep_apply n S g.1,
    show (if Multiplicative.toAdd g.1 = 0 then 1 else CHTGroup.jElem n S) = CHTGroup.jElem n S by
      simp only [hne, ↓reduceIte], CHTGroup.jElem_parity] at hp
  exact Bool.noConfusion hp

/-- **Sharpness of `IsUnit (2 : S)` in Polarized Descent**: over `S = ZMod 2`, for
`r₀ = zmodTwoJRep (Fin 1) (ZMod 2)`, restriction `H¹(Γ, ad(r₀)) → H¹(Γ⁺, ad(r₀⁺))` is not
injective. -/
theorem not_injective_polarized_res_charTwo :
    let r₀ := zmodTwoJRep (Fin 1) (ZMod 2)
    ¬ Function.Injective (cohomPullbackLinearMap (ZMod 2) (evenSubgroup r₀).subtype
        (PolarizedAdjointModule r₀)) := by
  intro r₀ hinj
  have htriv : ∀ (g : Multiplicative (ZMod 2)) (x : PolarizedAdjointModule r₀), g • x = x := by
    intro g x; apply PolarizedAdjointModule.ext; ext i j; fin_cases i; fin_cases j
    change (chtAdjointAction (r₀ g) x.toMatrix) 0 0 = x.toMatrix 0 0
    rw [show r₀ g = _ from zmodTwoJRep_apply (Fin 1) (ZMod 2) g]
    by_cases h0 : Multiplicative.toAdd g = 0
    · simp only [h0, ↓reduceIte, chtAdjointAction_of_parity_false CHTGroup.one_parity,
        CHTGroup.one_mat, Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one]
    · simp only [h0, ↓reduceIte, chtAdjointAction_of_parity_true CHTGroup.jElem_parity,
        CHTGroup.jElem_mat, Units.val_one, inv_one, Matrix.one_mul, Matrix.mul_one,
        Matrix.neg_apply, Matrix.transpose_apply]
      generalize x.toMatrix 0 0 = a; fin_cases a <;> rfl
  let c : oneCocycleSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (PolarizedAdjointModule r₀) :=
    ⟨fun g ↦ ⟨Matrix.of fun _ _ ↦ Multiplicative.toAdd g⟩, fun g₁ g₂ ↦ by
      rw [htriv]; apply PolarizedAdjointModule.ext; ext i j; exact toAdd_mul g₁ g₂⟩
  have hc_ne : firstCohomologyLinearMk (ZMod 2) _ _ c ≠ 0 := by
    rw [firstCohomologyLinearMk_apply, ne_eq, firstCohomologyMk_eq_zero_iff_exists]; rintro ⟨m, hm⟩
    have h1 := congrArg (fun x : PolarizedAdjointModule r₀ ↦ x.toMatrix 0 0)
      (hm (Multiplicative.ofAdd (1 : ZMod 2)))
    rw [htriv, sub_self] at h1; simp [c] at h1
  have hres0 : cohomPullbackLinearMap (ZMod 2) (evenSubgroup r₀).subtype _
      (firstCohomologyLinearMk (ZMod 2) _ _ c) = 0 := by
    rw [cohomPullbackLinearMap_apply_mk, firstCohomologyLinearMk_apply,
      firstCohomologyMk_eq_zero_iff_exists]
    refine ⟨0, fun n ↦ PullbackAction.ext <| PolarizedAdjointModule.ext <| Matrix.ext fun i j ↦ ?_⟩
    rw [cocyclePullbackLinearMap_apply_val, PullbackAction.val_sub, PullbackAction.val_smul_group,
      PullbackAction.val_zero, smul_zero, sub_zero]
    change Multiplicative.toAdd n.1 = (0 : ZMod 2)
    exact zmodTwoJRep_even_toAdd_eq_zero (Fin 1) (ZMod 2) n
  exact hc_ne (hinj (hres0.trans (map_zero _).symm))

/-- **Ground Realization over `ℤ_[p]` and `ZMod p`**: certifies `|ℤ_[p] / (p²)| = p²` and
split-injectivity of `u3BlockToPolarizedH1` on `PolarizedGroup.zmodTwoJRep (Fin 3) (ZMod p)`. -/
theorem ground_padic_card_and_polarized_u3_embedding (p : ℕ) [Fact p.Prime] :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 2}) = p ^ 2 ∧
      ∃ (r₀ : Multiplicative (ZMod 2) →* CHTGroup (Fin 3) (ZMod p))
        (c₀ : Multiplicative (ZMod 2)) (hc₀ : (r₀ c₀).parity = true)
        (ρ₁ : evenSubgroup r₀ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p))
        (ρ₂ : evenSubgroup r₀ →* Matrix.GeneralLinearGroup (Fin 1) (ZMod p))
        (heven : ∀ g : evenSubgroup r₀, evenRep r₀ g = u3BlockDiagGL (ρ₁ g, ρ₂ g)),
        Function.Injective (u3BlockToPolarizedH1 r₀ ρ₁ ρ₂ heven c₀ hc₀) := by
  have hres_equiv : (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) ≃+* ZMod p := PadicInt.residueField
  have : Finite (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) :=
    Finite.of_equiv (ZMod p) hres_equiv.symm.toEquiv
  have hcard : Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ 2}) = p ^ 2 := by
    rw [(dvr_natCard_quot_pow_irreducible PadicInt.irreducible_p 2).2,
      Nat.card_congr hres_equiv.toEquiv, Nat.card_zmod]
  let r₀ := zmodTwoJRep (Fin 3) (ZMod p); let c₀ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hc₀ : (r₀ c₀).parity = true :=
    (congrArg CHTGroup.parity (zmodTwoJRep_ofAdd_one (Fin 3) (ZMod p))).trans CHTGroup.jElem_parity
  have h1 : u3BlockDiagGL (1, 1) = (1 : Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) :=
    map_one u3BlockDiagGL
  have hodd_mat : (r₀ c₀).mat = u3BlockDiagGL (1, 1) := by
    rw [h1, show r₀ c₀ = _ from zmodTwoJRep_ofAdd_one _ _]; exact CHTGroup.jElem_mat
  have heven : ∀ g : evenSubgroup r₀, evenRep r₀ g =
      u3BlockDiagGL ((1 : evenSubgroup r₀ →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) g,
        (1 : evenSubgroup r₀ →* Matrix.GeneralLinearGroup (Fin 1) (ZMod p)) g) := fun g ↦ by
    rw [evenRep_apply, MonoidHom.one_apply, MonoidHom.one_apply, h1,
      show r₀ g.1 = _ from zmodTwoJRep_apply (Fin 3) (ZMod p) g.1]
    simp only [zmodTwoJRep_even_toAdd_eq_zero (Fin 3) (ZMod p) g, ↓reduceIte]
    exact CHTGroup.one_mat
  exact ⟨hcard, r₀, c₀, hc₀, 1, 1, heven,
    u3BlockToPolarizedH1_injective r₀ 1 1 heven c₀ hc₀ 1 1 hodd_mat⟩

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.GaloisDeformation.ThornePatching
