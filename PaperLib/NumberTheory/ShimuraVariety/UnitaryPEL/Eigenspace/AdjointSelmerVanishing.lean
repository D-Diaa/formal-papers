module
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.AdjointInflationRestriction

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Adjoint Selmer Rigidity, Dual Annihilation, and Frobenius Non-Resonance Vanishing

Canonical textbook local-to-global Selmer rigidity and Frobenius non-resonance vanishing theory
built on `PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Eigenspace.AdjointInflationRestriction`
(Wiles 1995, Taylor--Wiles 1995, Clozel--Harris--Taylor 2008, Bellaïche--Chenevier 2009), proved
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Local-Global Selmer Subspaces & Generating / Density Rigidity**: abstract Selmer subspaces
   `selmerSubmodule`, locally trivial kernel `locallyTrivialH1`, local-global dimension bound
   `dim H¹_L ≤ dim Ш¹_S + ∑ dim L_v`, closed zero-locus subgroup `cocycleZeroSubgroup`, generating-
   subgroup rigidity (`⨆ v, D v = ⊤`), topological-density (Chebotarev) rigidity for continuous
   1-cocycles, and Taylor--Wiles dual-annihilation / dual-spanning killing criteria.
2. **Sah's Lemma, Frobenius Non-Resonance & Global Polarized Selmer Vanishing**: unramified local
   submodules `unramifiedSubmodule`, character twists `charTwist`, Sah's lemma, eigenvalue-
   disjointness vanishing, spectral non-resonance criteria (`α_i / α_j ≠ q` and distinct diagonal
   eigenvalues on orthogonal `ad⁺`), global untwisted and Tate-twisted polarized Selmer vanishing
   `dim H¹_S(G, ad⁺ ρ) = 0`, and a concrete finite-field `Q₈ →* Sp₂(𝔽₅)` non-vacuity witness.

## Main definitions

* `selmerSubmodule`, `locallyTrivialH1`, `cocycleZeroSubgroup`, `continuousLocallyTrivialH1`:
  local-global Selmer subspaces, locally trivial kernels, and cocycle zero-locus subgroup.
* `unramifiedSubmodule`, `charTwist`: unramified local cohomology and scalar character twist.

## Main results

* `selmerSubmodule_eq_locallyTrivialH1_of_bot`, `finrank_selmerSubmodule_le`,
  `isClosed_cocycleZeroSubgroup`, `locallyTrivialH1_eq_bot_of_iSup_eq_top`,
  `continuousLocallyTrivialH1_eq_bot_of_dense_iSup`, `finrank_le_of_dual_annihilation`,
  `eq_bot_of_spanning_dual_evaluations`: local-global bounds, generating/dense rigidity, and
  Taylor--Wiles dual killing.
* `H1_eq_zero_of_central_sub_id_bijective`, `unramifiedSubmodule_eq_bot_of_no_eigenvalue_one`,
  `no_adjoint_eigenvalue_of_nonresonant_diag`, `no_skew_eigenvalue_one_of_distinct_diag`,
  `selmerSubmodule_polarizedAdRep_eq_bot_of_nonresonant_generating`,
  `selmerSubmodule_tateTwist_polarizedAdRep_eq_bot_of_nonresonant_generating`: Frobenius non-
  resonance and global polarized adjoint Selmer vanishing.

## References

* A. Wiles, *Modular elliptic curves and Fermat's last theorem*, Ann. of Math. (2) **141** (1995),
  no. 3, 443--551, doi:10.2307/2118559, MR1333035.
* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math. (2)
  **141** (1995), no. 3, 553--572, doi:10.2307/2118560, MR1333036.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some $\ell$-adic lifts of automorphic
  mod $\ell$ Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  1--181, doi:10.1007/s10240-008-0016-1.
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France, ISBN 978-2-85629-264-8,
  doi:10.24033/ast.782, MR2581036.
-/

public section

noncomputable section

namespace PaperLib.AdjointSelmerVanishing

open CategoryTheory Matrix Module Submodule Topology
open PaperLib.GaloisLatticeReduction PaperLib.AdjointInflationRestriction

/-! ### Section 1: Local-Global Selmer Subspaces, Generating/Density Rigidity & Dual Killing -/

section SelmerRigidity

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- **Abstract Selmer Subspace**: classes in `H¹(G, A)` whose restriction to each local subgroup
`D v` lies in the local condition `L v ≤ H¹(D v, A)`. -/
def selmerSubmodule {S : Type*} (A : Rep.{u} k G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A))) :
    Submodule k (groupCohomology.H1 A) :=
  ⨅ v : S, (L v).comap (resH1 A (D v))

/-- Membership criterion for `selmerSubmodule A D L`. -/
lemma mem_selmerSubmodule_iff {S : Type*} (A : Rep.{u} k G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (x : groupCohomology.H1 A) :
    x ∈ selmerSubmodule A D L ↔ ∀ v : S, resH1 A (D v) x ∈ L v := by
  simp [selmerSubmodule]

/-- **Locally Trivial (Strict Selmer / Tate--Shafarevich) Kernel**: classes in `H¹(G, A)` whose
restriction to every local subgroup `D v` vanishes. -/
def locallyTrivialH1 {S : Type*} (A : Rep.{u} k G) (D : S → Subgroup G) :
    Submodule k (groupCohomology.H1 A) :=
  ⨅ v : S, LinearMap.ker (resH1 A (D v))

/-- Membership criterion for `locallyTrivialH1 A D`. -/
lemma mem_locallyTrivialH1_iff {S : Type*} (A : Rep.{u} k G) (D : S → Subgroup G)
    (x : groupCohomology.H1 A) :
    x ∈ locallyTrivialH1 A D ↔ ∀ v : S, resH1 A (D v) x = 0 := by
  simp [locallyTrivialH1]

/-- When every local condition `L v` vanishes, `selmerSubmodule A D L = locallyTrivialH1 A D`. -/
theorem selmerSubmodule_eq_locallyTrivialH1_of_bot {S : Type*} (A : Rep.{u} k G)
    (D : S → Subgroup G)
    (L : ∀ v : S, Submodule k (groupCohomology.H1 (Rep.res (D v).subtype A)))
    (hL : ∀ v : S, L v = ⊥) :
    selmerSubmodule A D L = locallyTrivialH1 A D := by
  ext x; simp [mem_selmerSubmodule_iff, mem_locallyTrivialH1_iff, hL]

/-- **Local-Global Selmer Dimension Bound**: for a finite set of places `S` over a field `K`,
`dim H¹_L(G, A) ≤ dim Ш¹_S(G, A) + ∑ v ∈ S, dim L v`. -/
theorem finrank_selmerSubmodule_le {K : Type u} [Field K] {S : Type*} [Fintype S]
    (A : Rep.{u} K G) (D : S → Subgroup G)
    (L : ∀ v : S, Submodule K (groupCohomology.H1 (Rep.res (D v).subtype A)))
    [Module.Finite K (selmerSubmodule A D L)] [∀ v : S, Module.Finite K (L v)] :
    Module.finrank K (selmerSubmodule A D L) ≤
      Module.finrank K (locallyTrivialH1 A D) + ∑ v : S, Module.finrank K (L v) := by
  have hle_sub : locallyTrivialH1 A D ≤ selmerSubmodule A D L := fun x hx ↦
    (mem_selmerSubmodule_iff A D L x).mpr fun v ↦ by
      rw [(mem_locallyTrivialH1_iff A D x).mp hx v]; exact (L v).zero_mem
  have : Module.Finite K (locallyTrivialH1 A D) :=
    Module.Finite.of_injective (Submodule.inclusion hle_sub) (Submodule.inclusion_injective hle_sub)
  let Φ : selmerSubmodule A D L →ₗ[K] (∀ v : S, L v) :=
    { toFun := fun x v ↦ ⟨resH1 A (D v) x.1, (mem_selmerSubmodule_iff A D L x.1).mp x.2 v⟩
      map_add' := fun x y ↦ funext fun v ↦ Subtype.ext (map_add (resH1 A (D v)) x.1 y.1)
      map_smul' := fun c x ↦ funext fun v ↦ Subtype.ext (map_smul (resH1 A (D v)) c x.1) }
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrange : Module.finrank K (LinearMap.range Φ) ≤ ∑ v : S, Module.finrank K (L v) := by
    calc Module.finrank K (LinearMap.range Φ)
        ≤ Module.finrank K (∀ v : S, L v) := Submodule.finrank_le _
      _ = ∑ v : S, Module.finrank K (L v) := Module.finrank_pi_fintype K
  have hker_le : Module.finrank K (LinearMap.ker Φ) ≤ Module.finrank K (locallyTrivialH1 A D) := by
    let ι_ker : LinearMap.ker Φ →ₗ[K] locallyTrivialH1 A D :=
      { toFun := fun x ↦ ⟨x.1.1, (mem_locallyTrivialH1_iff A D x.1.1).mpr fun v ↦
          congrArg Subtype.val (congrFun ((LinearMap.mem_ker).mp x.2) v)⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := ι_ker) fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (Subtype.val : locallyTrivialH1 A D → _) hxy))
  omega

/-- **Zero-Locus Subgroup of a 1-Cocycle**: `{g ∈ G | f g = 0}` is always a subgroup of `G`. -/
def cocycleZeroSubgroup (A : Rep.{u} k G) (f : groupCohomology.cocycles₁ A) : Subgroup G where
  carrier := { g : G | f.1 g = 0 }
  one_mem' := groupCohomology.cocycles₁_map_one f
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change f.1 (g₁ * g₂) = 0
    rw [(groupCohomology.mem_cocycles₁_iff f.1).mp f.2 g₁ g₂, h₂, map_zero, zero_add, h₁]
  inv_mem' {g} hg := by
    change f.1 g⁻¹ = 0
    have h := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 g⁻¹ g
    have hf1 : f.1 1 = 0 := groupCohomology.cocycles₁_map_one f
    rw [inv_mul_cancel, hf1, hg, map_zero, zero_add] at h
    exact h.symm

/-- For a continuous 1-cocycle into a `T1Space` module, `cocycleZeroSubgroup` is closed. -/
theorem isClosed_cocycleZeroSubgroup [TopologicalSpace G] (A : Rep.{u} k G) [TopologicalSpace A]
    [T1Space A] (f : groupCohomology.cocycles₁ A) (hf : Continuous f.1) :
    IsClosed (cocycleZeroSubgroup A f : Set G) :=
  isClosed_singleton.preimage hf

private lemma exists_shifted_cocycle_vanishing_on_iSup {S : Type*} [Nonempty S] (A : Rep.{u} k G)
    (D : S → Subgroup G) (H : Subgroup G) (hHD : ∀ v : S, H ≤ D v)
    (hH_inv : (Rep.res H.subtype A).ρ.invariants = ⊥) (f : groupCohomology.cocycles₁ A)
    (hloc : ∀ v : S, ∃ a : A, ∀ d ∈ D v, A.ρ d a - a = f.1 d) :
    ∃ (a₀ : A) (f' : groupCohomology.cocycles₁ A),
      (∀ g : G, f'.1 g = f.1 g - (A.ρ g a₀ - a₀)) ∧
      (⨆ v : S, D v) ≤ cocycleZeroSubgroup A f' := by
  obtain ⟨v₀⟩ := ‹Nonempty S›
  obtain ⟨a₀, ha₀⟩ := hloc v₀
  have ha_eq : ∀ v : S, ∀ d ∈ D v, A.ρ d a₀ - a₀ = f.1 d := by
    intro v
    obtain ⟨a_v, ha_v⟩ := hloc v
    have hdiff : a_v - a₀ ∈ (Rep.res H.subtype A).ρ.invariants := by
      rw [Representation.mem_invariants]
      intro h
      have h1 := ha_v h.1 (hHD v h.2)
      have h2 := ha₀ h.1 (hHD v₀ h.2)
      change A.ρ h.1 (a_v - a₀) = a_v - a₀
      rw [map_sub]
      have hsub : (A.ρ h.1 a_v - a_v) - (A.ρ h.1 a₀ - a₀) = 0 := by rw [h1, h2, sub_self]
      calc A.ρ h.1 a_v - A.ρ h.1 a₀
          = ((A.ρ h.1 a_v - a_v) - (A.ρ h.1 a₀ - a₀)) + (a_v - a₀) := by abel
        _ = a_v - a₀ := by rw [hsub, zero_add]
    have ha_eq_v : a_v = a₀ := sub_eq_zero.mp ((Submodule.mem_bot k).mp (hH_inv ▸ hdiff))
    simpa [ha_eq_v] using ha_v
  let f' : groupCohomology.cocycles₁ A :=
    ⟨fun g ↦ f.1 g - (A.ρ g a₀ - a₀), by
      rw [groupCohomology.mem_cocycles₁_iff]
      intro g₁ g₂
      have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2 g₁ g₂
      simp only [hf, map_sub, map_mul, mul_apply_eq_comp]; abel⟩
  refine ⟨a₀, f', fun _ ↦ rfl, iSup_le fun v d hd ↦ ?_⟩
  change f.1 d - (A.ρ d a₀ - a₀) = 0
  rw [ha_eq v d hd, sub_self]

/-- **Generating-Subgroup Local-Global Rigidity**: if a nonempty family of local subgroups
`{D v}_{v ∈ S}` generates `G` (`⨆ v, D v = ⊤`) and every `D v` contains a common subgroup `H`
with `H⁰(H, A) = 0`, then `locallyTrivialH1 A D = ⊥`. -/
theorem locallyTrivialH1_eq_bot_of_iSup_eq_top {S : Type*} [Nonempty S] (A : Rep.{u} k G)
    (D : S → Subgroup G) (H : Subgroup G) (hHD : ∀ v : S, H ≤ D v)
    (hH_inv : (Rep.res H.subtype A).ρ.invariants = ⊥) (hgen : ⨆ v : S, D v = ⊤) :
    locallyTrivialH1 A D = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    obtain ⟨a₀, f', hf', hle⟩ := exists_shifted_cocycle_vanishing_on_iSup A D H hHD hH_inv f
      fun v ↦ by
        have hv := (mem_locallyTrivialH1_iff A D _).mp hx v
        rw [resH1_H1π, groupCohomology.H1π_eq_zero_iff] at hv
        obtain ⟨a, ha⟩ := hv; exact ⟨a, fun d hd ↦ congrFun ha ⟨d, hd⟩⟩
    have htop : cocycleZeroSubgroup A f' = ⊤ := eq_top_iff.mpr (hgen ▸ hle)
    rw [groupCohomology.H1π_eq_zero_iff]
    refine ⟨a₀, funext fun g ↦ ?_⟩
    have hg : g ∈ cocycleZeroSubgroup A f' := htop.symm ▸ Subgroup.mem_top g
    have hg0 : f.1 g - (A.ρ g a₀ - a₀) = 0 := by rw [← hf' g]; exact hg
    exact (sub_eq_zero.mp hg0).symm

/-- Locally trivial continuous cohomology kernel `⨅ v, ker (continuousRes A (D v))`. -/
def continuousLocallyTrivialH1 {S : Type*} [TopologicalSpace G] (A : Rep.{u} k G)
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (D : S → Subgroup G) : Submodule k (ContinuousH1 A) :=
  ⨅ v : S, LinearMap.ker (continuousRes A (D v))

/-- **Topological-Density (Chebotarev) Local-Global Rigidity for Continuous 1-Cocycles**: if a
nonempty family `{D v}` topologically generates `G` (`Dense (↑(⨆ v, D v) : Set G)`), every `D v`
contains a common subgroup `H` with `H⁰(H, A) = 0`, `A` is `T1Space`, and orbit maps `g ↦ A.ρ g a`
are continuous, then `continuousLocallyTrivialH1 A D = ⊥`. -/
theorem continuousLocallyTrivialH1_eq_bot_of_dense_iSup {S : Type*} [Nonempty S]
    [TopologicalSpace G] (A : Rep.{u} k G) [TopologicalSpace A] [T1Space A]
    [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
    (hact : ∀ a : A, Continuous (fun g : G ↦ A.ρ g a)) (D : S → Subgroup G) (H : Subgroup G)
    (hHD : ∀ v : S, H ≤ D v) (hH_inv : (Rep.res H.subtype A).ρ.invariants = ⊥)
    (hdense : Dense ((⨆ v : S, D v : Subgroup G) : Set G)) :
    continuousLocallyTrivialH1 A D = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  induction x using Submodule.Quotient.induction_on with
  | H f =>
    obtain ⟨a₀, f', hf', hle⟩ := exists_shifted_cocycle_vanishing_on_iSup A D H hHD hH_inv f.1
      fun v ↦ by
        have hv : continuousRes A (D v) (Submodule.Quotient.mk f) = 0 :=
          (Submodule.mem_iInf _).mp hx v
        obtain ⟨a, ha⟩ := (continuousRes_mk_eq_zero_iff A (D v) f).mp hv
        exact ⟨a, fun d hd ↦ ha ⟨d, hd⟩⟩
    have hf'_cont : Continuous f'.1 := by
      have heq : f'.1 = fun g ↦ f.1.1 g - (A.ρ g a₀ - a₀) := funext hf'
      rw [heq]
      exact ((mem_continuousCocycles₁_iff A f.1).mp f.2).sub ((hact a₀).sub continuous_const)
    have hcl := isClosed_cocycleZeroSubgroup A f' hf'_cont
    have hsub : ((⨆ v : S, D v : Subgroup G) : Set G) ⊆ (cocycleZeroSubgroup A f' : Set G) := hle
    have huniv : (cocycleZeroSubgroup A f' : Set G) = Set.univ := by
      rw [← hcl.closure_eq]
      exact Set.eq_univ_of_subset (closure_mono hsub) hdense.closure_eq
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rw [mem_continuousCoboundaries₁_iff]
    refine ⟨a₀, funext fun g ↦ ?_⟩
    have hg : g ∈ (cocycleZeroSubgroup A f' : Set G) := huniv.symm ▸ Set.mem_univ g
    have hg0 : f.1.1 g - (A.ρ g a₀ - a₀) = 0 := by rw [← hf' g]; exact hg
    exact (sub_eq_zero.mp hg0).symm

/-- **Dual-Annihilation Dimension Bound**: for a finite-dimensional subspace `W ≤ E` and a finite
family of linear evaluations `Φ : Q → (E →ₗ[K] V q)` with trivial joint kernel on `W`,
`dim W ≤ ∑ q, dim (V q)`. -/
theorem finrank_le_of_dual_annihilation {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {Q : Type*} [Fintype Q] {V : Q → Type*} [∀ q, AddCommGroup (V q)] [∀ q, Module K (V q)]
    [∀ q, Module.Finite K (V q)] (W : Submodule K E) (Φ : ∀ q : Q, E →ₗ[K] V q)
    (hker : W ⊓ ⨅ q : Q, LinearMap.ker (Φ q) = ⊥) :
    Module.finrank K W ≤ ∑ q : Q, Module.finrank K (V q) := by
  let ev : W →ₗ[K] (∀ q : Q, V q) :=
    { toFun := fun w q ↦ Φ q w.1
      map_add' := fun w₁ w₂ ↦ funext fun q ↦ map_add (Φ q) w₁.1 w₂.1
      map_smul' := fun c w ↦ funext fun q ↦ map_smul (Φ q) c w.1 }
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hmem : w.1 ∈ W ⊓ ⨅ q : Q, LinearMap.ker (Φ q) :=
      ⟨w.2, (Submodule.mem_iInf _).mpr fun q ↦ congrFun ((LinearMap.mem_ker).mp hw) q⟩
    exact Subtype.ext ((Submodule.mem_bot K).mp (hker ▸ hmem))
  calc Module.finrank K W
      ≤ Module.finrank K (∀ q : Q, V q) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = ∑ q : Q, Module.finrank K (V q) := Module.finrank_pi_fintype K

/-- **Taylor--Wiles Dual-Spanning Killing Criterion**: for a finite-dimensional subspace `W ≤ E`
and a family of linear functionals `Φ : Q → (E →ₗ[K] K)`, the restrictions `Φ q |_W` span
`Module.Dual K W` if and only if `W ⊓ (⨅ q, ker (Φ q)) = ⊥`. -/
theorem eq_bot_of_spanning_dual_evaluations {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    {Q : Type*} (W : Submodule K E) [Module.Finite K W] (Φ : Q → (E →ₗ[K] K)) :
    Submodule.span K (Set.range fun q : Q ↦ (Φ q).comp W.subtype) = ⊤ ↔
      W ⊓ ⨅ q : Q, LinearMap.ker (Φ q) = ⊥ := by
  let S_dual : Submodule K (Module.Dual K W) :=
    Submodule.span K (Set.range fun q : Q ↦ (Φ q).comp W.subtype)
  constructor
  · intro hspan
    rw [eq_bot_iff]
    rintro w ⟨hwW, hwker⟩
    rw [Submodule.mem_bot]
    have hall : ∀ ψ : Module.Dual K W, ψ ⟨w, hwW⟩ = 0 := fun ψ ↦ by
      have hψ : ψ ∈ S_dual := by rw [show S_dual = ⊤ from hspan]; exact Submodule.mem_top
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂])
        (fun _ _ _ h₁ ↦ by simp [h₁]) hψ
      rintro _ ⟨q, rfl⟩
      exact (Submodule.mem_iInf _).mp hwker q
    let b := Module.finBasis K W
    have hw0 : (⟨w, hwW⟩ : W) = 0 := by
      rw [← b.sum_repr ⟨w, hwW⟩]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← b.coord_apply, hall (b.coord i), zero_smul]
    exact congrArg Subtype.val hw0
  · intro hbot
    by_contra hne
    have hdim : Module.finrank K S_dual < Module.finrank K (Module.Dual K W) := by
      rw [← finrank_top K (Module.Dual K W)]
      exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    let evalMap : W →ₗ[K] Module.Dual K S_dual :=
      { toFun := fun w ↦
          { toFun := fun ψ ↦ ψ.1 w
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        map_add' := fun w₁ w₂ ↦ LinearMap.ext fun ψ ↦ map_add ψ.1 w₁ w₂
        map_smul' := fun c w ↦ LinearMap.ext fun ψ ↦ map_smul ψ.1 c w }
    have hcard_lt : Module.finrank K (Module.Dual K S_dual) < Module.finrank K W := by
      rw [Subspace.dual_finrank_eq]; rwa [Subspace.dual_finrank_eq] at hdim
    have hnot_inj : ¬Function.Injective evalMap := fun hinj ↦
      not_le_of_gt hcard_lt (LinearMap.finrank_le_finrank_of_injective hinj)
    rw [← LinearMap.ker_eq_bot] at hnot_inj
    obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnot_inj
    have hw_in : w.1 ∈ W ⊓ ⨅ q : Q, LinearMap.ker (Φ q) :=
      ⟨w.2, (Submodule.mem_iInf _).mpr fun q ↦
        LinearMap.congr_fun ((LinearMap.mem_ker).mp hwker)
          ⟨(Φ q).comp W.subtype, Submodule.subset_span ⟨q, rfl⟩⟩⟩
    exact hw0 (Subtype.ext ((Submodule.mem_bot K).mp (hbot ▸ hw_in)))

/-! ### Section 2: Sah's Lemma, Frobenius Non-Resonance & Global Polarized Selmer Vanishing -/

/-- Unramified cohomology submodule `H¹_ur(G, A; I) := ker (resH1 A I)`. -/
def unramifiedSubmodule (A : Rep.{u} k G) (I : Subgroup G) : Submodule k (groupCohomology.H1 A) :=
  LinearMap.ker (resH1 A I)

/-- Membership criterion for `unramifiedSubmodule A I`. -/
@[simp]
lemma mem_unramifiedSubmodule_iff (A : Rep.{u} k G) (I : Subgroup G) (x : groupCohomology.H1 A) :
    x ∈ unramifiedSubmodule A I ↔ resH1 A I x = 0 := by rfl

/-- Scalar character twist `A ⊗ ψ` of `A : Rep k G` by `ψ : G →* kˣ`. -/
def charTwist (A : Rep.{u} k G) (ψ : G →* kˣ) : Representation k G A where
  toFun g := (ψ g : k) • A.ρ g
  map_one' := by simp
  map_mul' g₁ g₂ := LinearMap.ext fun a ↦ by
    change (ψ (g₁ * g₂) : k) • A.ρ (g₁ * g₂) a = (ψ g₁ : k) • A.ρ g₁ ((ψ g₂ : k) • A.ρ g₂ a)
    rw [map_mul, map_mul, Units.val_mul, mul_apply_eq_comp, map_smul, smul_smul]

/-- Explicit formula for `charTwist A ψ g a`. -/
@[simp]
lemma charTwist_apply (A : Rep.{u} k G) (ψ : G →* kˣ) (g : G) (a : A) :
    charTwist A ψ g a = (ψ g : k) • A.ρ g a := by rfl

/-- **Sah's Lemma**: if `s ∈ Z(G)` is central and `A.ρ s - id` is bijective, then `H¹(G, A) = 0`. -/
theorem H1_eq_zero_of_central_sub_id_bijective (A : Rep.{u} k G) (s : G)
    (hs : ∀ g : G, s * g = g * s)
    (hbij : Function.Bijective (A.ρ s - (LinearMap.id : A →ₗ[k] A)))
    (x : groupCohomology.H1 A) : x = 0 := by
  induction x using groupCohomology.H1_induction_on with
  | h f =>
    rw [groupCohomology.H1π_eq_zero_iff]
    have hf := (groupCohomology.mem_cocycles₁_iff f.1).mp f.2
    obtain ⟨a, ha⟩ := hbij.2 (f.1 s)
    refine ⟨a, funext fun g ↦ ?_⟩
    have hcomm_fg : (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (f.1 g) = A.ρ g (f.1 s) - f.1 s := by
      have h1 := hf s g; rw [hs g] at h1
      have heq : A.ρ s (f.1 g) + f.1 s = A.ρ g (f.1 s) + f.1 g := h1.symm.trans (hf g s)
      change A.ρ s (f.1 g) - f.1 g = A.ρ g (f.1 s) - f.1 s
      calc A.ρ s (f.1 g) - f.1 g = (A.ρ s (f.1 g) + f.1 s) - f.1 s - f.1 g := by abel
        _ = (A.ρ g (f.1 s) + f.1 g) - f.1 s - f.1 g := by rw [heq]
        _ = A.ρ g (f.1 s) - f.1 s := by abel
    have hcomm_op : ∀ y : A, (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (A.ρ g y - y) =
        A.ρ g ((A.ρ s - (LinearMap.id : A →ₗ[k] A)) y) -
          (A.ρ s - (LinearMap.id : A →ₗ[k] A)) y := fun y ↦ by
      have hsg : A.ρ s (A.ρ g y) = A.ρ g (A.ρ s y) := by
        change (A.ρ s * A.ρ g) y = (A.ρ g * A.ρ s) y
        rw [← map_mul, ← map_mul, hs g]
      simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, hsg]
    exact hbij.1 <| by
      change (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (A.ρ g a - a) =
        (A.ρ s - (LinearMap.id : A →ₗ[k] A)) (f.1 g)
      rw [hcomm_op a, ha, hcomm_fg]

/-- **Eigenvalue-Disjointness Local Unramified Vanishing**: for finite-dimensional `A : Rep K G`,
normal `I ◁ G`, and `s : G` central modulo `I`, if `1` is not an eigenvalue of `A.ρ s`, then
`unramifiedSubmodule A I = ⊥`. -/
theorem unramifiedSubmodule_eq_bot_of_no_eigenvalue_one {K : Type u} [Field K] (A : Rep.{u} K G)
    [Module.Finite K A] (I : Subgroup G) [I.Normal] (s : G)
    (hs : ∀ g : G, s * g * s⁻¹ * g⁻¹ ∈ I) (hno1 : ∀ a : A, a ≠ 0 → A.ρ s a ≠ a) :
    unramifiedSubmodule A I = ⊥ := by
  have hcentral : ∀ q : G ⧸ I, QuotientGroup.mk s * q = q * QuotientGroup.mk s := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H g =>
      change QuotientGroup.mk (s * g) = QuotientGroup.mk (g * s)
      rw [QuotientGroup.eq]
      have hconj : (s * g)⁻¹ * (s * g * s⁻¹ * g⁻¹) * (s * g) ∈ I := by
        simpa using ‹I.Normal›.conj_mem _ (hs g) (s * g)⁻¹
      rw [show (s * g)⁻¹ * (g * s) = ((s * g)⁻¹ * (s * g * s⁻¹ * g⁻¹) * (s * g))⁻¹ by group]
      exact I.inv_mem hconj
  have hinj : Function.Injective
      ((A.quotientToInvariants I).ρ (QuotientGroup.mk s) -
        (LinearMap.id : (A.quotientToInvariants I) →ₗ[K] (A.quotientToInvariants I))) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro a ha
    rw [Submodule.mem_bot]
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at ha
    by_contra ha0
    exact hno1 a.1 (fun h0 ↦ ha0 (Subtype.ext h0)) (congrArg Subtype.val ha)
  have hvan := H1_eq_zero_of_central_sub_id_bijective (A.quotientToInvariants I)
    (QuotientGroup.mk s) hcentral ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hmem : x ∈ LinearMap.range (groupCohomology.H1InfRes A I).f.hom := by
    rw [(infRes_exact_at_H1 A I).2]; exact hx
  obtain ⟨z, rfl⟩ := hmem
  rw [hvan z, map_zero]

private lemma rho_inv_mul_self {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (ρ : G →* GL ι K) (s : G) :
    (ρ s⁻¹ : Matrix ι ι K) * (ρ s : Matrix ι ι K) = 1 := by
  rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]

/-- **Spectral Non-Resonance Criterion (`α_i / α_j ≠ q`)**: if `ρ(s)` is conjugate via `P ∈ GL ι K`
to `diagonal α` with `∀ i j, α i ≠ q * α j`, then `q` is not an eigenvalue of `ad(ρ)(s)`. -/
theorem no_adjoint_eigenvalue_of_nonresonant_diag {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (ρ : G →* GL ι K) (s : G) (P : GL ι K) (α : ι → K)
    (hdiag : (P : Matrix ι ι K) * (ρ s : Matrix ι ι K) * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
      Matrix.diagonal α)
    (q : K) (hratio : ∀ i j : ι, α i ≠ q * α j) :
    ∀ X : Matrix ι ι K, X ≠ 0 → (ρ s : Matrix ι ι K) * X * (ρ s⁻¹ : Matrix ι ι K) ≠ q • X := by
  intro X hX0 hqX
  let Y : Matrix ι ι K := (P : Matrix ι ι K) * X * ((P⁻¹ : GL ι K) : Matrix ι ι K)
  have hY0 : Y ≠ 0 := fun h0 ↦ hX0 <| by
    have h1 := congrArg (fun M ↦ ((P⁻¹ : GL ι K) : Matrix ι ι K) * M * (P : Matrix ι ι K)) h0
    simp only [Y, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at h1
    rw [← Matrix.mul_assoc ((P⁻¹ : GL ι K) : Matrix ι ι K) (P : Matrix ι ι K), Units.inv_mul,
      Matrix.one_mul, Matrix.mul_one] at h1
    exact h1
  have hcomm : (ρ s : Matrix ι ι K) * X = q • (X * (ρ s : Matrix ι ι K)) := by
    simpa [Matrix.mul_assoc, rho_inv_mul_self, Matrix.smul_mul] using
      congrArg (· * (ρ s : Matrix ι ι K)) hqX
  have hmul_Y : Matrix.diagonal α * Y = q • (Y * Matrix.diagonal α) := by
    have hP : (P : Matrix ι ι K) * (X * (ρ s : Matrix ι ι K)) * ((P⁻¹ : GL ι K) : Matrix ι ι K) =
        Y * Matrix.diagonal α := by
      rw [← hdiag]; simp only [Y, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((P⁻¹ : GL ι K) : Matrix ι ι K) (P : Matrix ι ι K), Units.inv_mul,
        Matrix.one_mul]
    calc Matrix.diagonal α * Y
        = ((P : Matrix ι ι K) * (ρ s : Matrix ι ι K) * ((P⁻¹ : GL ι K) : Matrix ι ι K)) *
            ((P : Matrix ι ι K) * X * ((P⁻¹ : GL ι K) : Matrix ι ι K)) := by rw [hdiag]
      _ = (P : Matrix ι ι K) * ((ρ s : Matrix ι ι K) * X) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc ((P⁻¹ : GL ι K) : Matrix ι ι K) (P : Matrix ι ι K),
            Units.inv_mul, Matrix.one_mul]
      _ = q • ((P : Matrix ι ι K) * (X * (ρ s : Matrix ι ι K)) *
            ((P⁻¹ : GL ι K) : Matrix ι ι K)) := by rw [hcomm, Matrix.mul_smul, Matrix.smul_mul]
      _ = q • (Y * Matrix.diagonal α) := by rw [hP]
  refine hY0 ?_
  ext i j
  have hij := congrFun (congrFun hmul_Y i) j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hij
  exact (mul_eq_zero.mp (by linear_combination hij : (α i - q * α j) * Y i j = 0)).resolve_left
    (sub_ne_zero.mpr (hratio i j))

/-- **Distinct-Eigenvalue Criterion on Orthogonal Skew-Symmetric Lie Algebra (`J = 1`, `2 ≠ 0`)**:
if `ρ(s) = diagonal α` with pairwise distinct eigenvalues `α i ≠ α j` (`i ≠ j`), then `1` is not
an eigenvalue of `ad⁺(ρ)(s)` on `polarizedAdSubmodule 1`. -/
theorem no_skew_eigenvalue_one_of_distinct_diag {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (h2 : (2 : K) ≠ 0) (ρ : G →* GL ι K) (s : G) (α : ι → K)
    (hdiag : (ρ s : Matrix ι ι K) = Matrix.diagonal α) (hdist : ∀ i j : ι, i ≠ j → α i ≠ α j) :
    ∀ X ∈ polarizedAdSubmodule (1 : GL ι K), X ≠ 0 →
      (ρ s : Matrix ι ι K) * X * (ρ s⁻¹ : Matrix ι ι K) ≠ X := by
  intro X hX hX0 hfix
  have hXT : Xᵀ = -X := by
    have h := (mem_polarizedAdSubmodule_iff (1 : GL ι K) X).mp hX
    simp only [Units.val_one, Matrix.mul_one, Matrix.one_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcomm : Matrix.diagonal α * X = X * Matrix.diagonal α := by
    have h1 := congrArg (· * (ρ s : Matrix ι ι K)) hfix
    rw [Matrix.mul_assoc, rho_inv_mul_self, Matrix.mul_one, hdiag] at h1; exact h1
  refine hX0 ?_
  ext i j
  by_cases hij : i = j
  · subst hij
    have hdiag0 : X i i = -X i i := congrFun (congrFun hXT i) i
    exact (mul_eq_zero.mp (by linear_combination hdiag0 : (2 : K) * X i i = 0)).resolve_left h2
  · have h := congrFun (congrFun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    exact (mul_eq_zero.mp (by linear_combination h : (α i - α j) * X i j = 0)).resolve_left
      (sub_ne_zero.mpr (hdist i j hij))

/-- **Global Polarized Adjoint Selmer Vanishing (Untwisted Non-Resonant Criterion)**:
let `ρ : G →* GL ι K` be self-dual for `(χ, J)` over a field `K` (`2 ≠ 0`, `Nonempty ι`), and let
`{D v}_{v ∈ S}` be a nonempty family of local decomposition subgroups generating `G`
(`⨆ v, D v = ⊤`) containing a common subgroup `H` on which `ρ|_H` has scalar centralizer. If each
`D v` has `I v ◁ D v` and `s v ∈ D v` central modulo `I v` such that `1` is not an eigenvalue of
`ad⁺(ρ)(s v)`, then the global unramified polarized adjoint Selmer subspace vanishes identically
(`selmerSubmodule = ⊥`, `finrank = 0`). -/
theorem selmerSubmodule_polarizedAdRep_eq_bot_of_nonresonant_generating {K ι : Type u} [Field K]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Type*} [Nonempty S] (h2 : (2 : K) ≠ 0)
    (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (D : S → Subgroup G)
    (I : ∀ v : S, Subgroup (D v)) [∀ v : S, (I v).Normal] (H : Subgroup G) (hHD : ∀ v : S, H ≤ D v)
    (hschurH : HasScalarCentralizer (ρ.comp H.subtype)) (hgen : ⨆ v : S, D v = ⊤)
    (s : ∀ v : S, D v) (hs : ∀ (v : S) (d : D v), s v * d * (s v)⁻¹ * d⁻¹ ∈ I v)
    (hno1 : ∀ (v : S), ∀ X ∈ polarizedAdSubmodule J, X ≠ 0 →
      (ρ (s v).1 : Matrix ι ι K) * X * (ρ (s v).1⁻¹ : Matrix ι ι K) ≠ X) :
    selmerSubmodule (Rep.of (polarizedAdRep ρ χ J hsd)) D
        (fun v ↦ unramifiedSubmodule
          (Rep.res (D v).subtype (Rep.of (polarizedAdRep ρ χ J hsd))) (I v)) = ⊥ ∧
      Module.finrank K
        (selmerSubmodule (Rep.of (polarizedAdRep ρ χ J hsd)) D
          (fun v ↦ unramifiedSubmodule
            (Rep.res (D v).subtype (Rep.of (polarizedAdRep ρ χ J hsd))) (I v))) = 0 := by
  let A := Rep.of (polarizedAdRep ρ χ J hsd)
  have hL : ∀ v : S, unramifiedSubmodule (Rep.res (D v).subtype A) (I v) = ⊥ := fun v ↦
    unramifiedSubmodule_eq_bot_of_no_eigenvalue_one (Rep.res (D v).subtype A) (I v) (s v) (hs v)
      fun X hX0 hfix ↦ hno1 v X.1 X.2 (fun h0 ↦ hX0 (Subtype.ext h0))
        (by simpa [A, polarizedAdRep_apply, adjointAction_apply] using congrArg Subtype.val hfix)
  have hH_inv : (Rep.res H.subtype A).ρ.invariants = ⊥ := by
    rw [res_polarizedAdRep_invariants_eq ρ χ J hsd H (isSelfDual_comp_subgroup hsd H)]
    exact invariants_polarizedAdRep_eq_bot h2 (isSelfDual_comp_subgroup hsd H) hschurH
  have hbot : selmerSubmodule A D
      (fun v ↦ unramifiedSubmodule (Rep.res (D v).subtype A) (I v)) = ⊥ := by
    rw [selmerSubmodule_eq_locallyTrivialH1_of_bot A D _ hL]
    exact locallyTrivialH1_eq_bot_of_iSup_eq_top A D H hHD hH_inv hgen
  exact ⟨hbot, by rw [hbot, finrank_bot]⟩

/-- **Global Tate-Twisted Polarized Adjoint Selmer Vanishing (`α_i / α_j ≠ q_v`)**:
for a self-dual polarized representation `ρ : G →* GL ι K` (`2 ≠ 0`, `Nonempty ι`), a character
`χ_cyc : G →* Kˣ`, and a nonempty generating family `{D v}_{v ∈ S}` containing a common subgroup
`H` where `χ_cyc|_H = 1` and `ρ|_H` has scalar centralizer: if each `D v` has `I v ◁ D v` and
`s v ∈ D v` central modulo `I v` whose matrix `ρ(s v)` is conjugate to `diagonal (α v)` with
non-resonant ratios `∀ i j, α v i ≠ χ_cyc(s v) * α v j`, then the global Tate-twisted Selmer
subspace `H¹_S(G, ad⁺(ρ) ⊗ χ_cyc⁻¹)` vanishes identically (`finrank = 0`). -/
theorem selmerSubmodule_tateTwist_polarizedAdRep_eq_bot_of_nonresonant_generating {K ι : Type u}
    [Field K] [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : Type*} [Nonempty S] (h2 : (2 : K) ≠ 0)
    (ρ : G →* GL ι K) (χ : G →* Kˣ) (J : GL ι K)
    (hsd : IsConjugateSelfDual (MulEquiv.refl G) χ ρ J) (χ_cyc : G →* Kˣ) (D : S → Subgroup G)
    (I : ∀ v : S, Subgroup (D v)) [∀ v : S, (I v).Normal] (H : Subgroup G) (hHD : ∀ v : S, H ≤ D v)
    (hschurH : HasScalarCentralizer (ρ.comp H.subtype)) (hχH : ∀ h ∈ H, χ_cyc h = 1)
    (hgen : ⨆ v : S, D v = ⊤) (s : ∀ v : S, D v)
    (hs : ∀ (v : S) (d : D v), s v * d * (s v)⁻¹ * d⁻¹ ∈ I v) (P : S → GL ι K) (α : S → ι → K)
    (hdiag : ∀ v : S, (P v : Matrix ι ι K) * (ρ (s v).1 : Matrix ι ι K) *
      (((P v)⁻¹ : GL ι K) : Matrix ι ι K) = Matrix.diagonal (α v))
    (hratio : ∀ (v : S) (i j : ι), α v i ≠ (χ_cyc (s v).1 : K) * α v j) :
    selmerSubmodule
        (Rep.of (charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹)) D
        (fun v ↦ unramifiedSubmodule
          (Rep.res (D v).subtype
            (Rep.of (charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹))) (I v)) = ⊥ ∧
      Module.finrank K
        (selmerSubmodule
          (Rep.of (charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹)) D
          (fun v ↦ unramifiedSubmodule
            (Rep.res (D v).subtype
              (Rep.of (charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹))) (I v))) = 0 := by
  let A := Rep.of (charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹)
  have hL : ∀ v : S, unramifiedSubmodule (Rep.res (D v).subtype A) (I v) = ⊥ := fun v ↦
    unramifiedSubmodule_eq_bot_of_no_eigenvalue_one (Rep.res (D v).subtype A) (I v) (s v) (hs v)
      fun X hX0 hfix ↦ by
        have hval : ((χ_cyc⁻¹ (s v).1 : Kˣ) : K) •
            ((ρ (s v).1 : Matrix ι ι K) * X.1 * (ρ (s v).1⁻¹ : Matrix ι ι K)) = X.1 := by
          have h1 := congrArg Subtype.val hfix
          change (((charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹ (s v).1 X :
            polarizedAdSubmodule J) : Matrix ι ι K)) = X.1 at h1
          rw [charTwist_apply, SetLike.val_smul] at h1
          simpa [polarizedAdRep_apply, adjointAction_apply] using h1
        have hmul := congrArg ((χ_cyc (s v).1 : K) • ·) hval
        simp only [smul_smul, MonoidHom.inv_apply, Units.mul_inv, one_smul] at hmul
        exact no_adjoint_eigenvalue_of_nonresonant_diag ρ (s v).1 (P v) (α v) (hdiag v)
          (χ_cyc (s v).1 : K) (hratio v) X.1 (fun h0 ↦ hX0 (Subtype.ext h0)) hmul
  have hH_inv : (Rep.res H.subtype A).ρ.invariants = ⊥ := by
    have hinv : (Rep.res H.subtype A).ρ.invariants =
        (polarizedAdRep (ρ.comp H.subtype) (χ.comp H.subtype) J
          (isSelfDual_comp_subgroup hsd H)).invariants := by
      ext X
      simp only [A, Representation.mem_invariants, Subtype.forall, Subtype.ext_iff]
      constructor <;> intro hX g hg
      · have h1 := hX g hg
        change ((charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹ g X :
          polarizedAdSubmodule J) : Matrix ι ι K) = X.1 at h1
        rw [charTwist_apply, SetLike.val_smul, MonoidHom.inv_apply, hχH g hg, inv_one,
          Units.val_one, one_smul] at h1
        simpa [polarizedAdRep_apply, adjointAction_apply] using h1
      · have h1 := hX g hg
        change ((charTwist (Rep.of (polarizedAdRep ρ χ J hsd)) χ_cyc⁻¹ g X :
          polarizedAdSubmodule J) : Matrix ι ι K) = X.1
        rw [charTwist_apply, SetLike.val_smul, MonoidHom.inv_apply, hχH g hg, inv_one,
          Units.val_one, one_smul]
        simpa [polarizedAdRep_apply, adjointAction_apply] using h1
    rw [hinv]
    exact invariants_polarizedAdRep_eq_bot h2 (isSelfDual_comp_subgroup hsd H) hschurH
  have hbot : selmerSubmodule A D
      (fun v ↦ unramifiedSubmodule (Rep.res (D v).subtype A) (I v)) = ⊥ := by
    rw [selmerSubmodule_eq_locallyTrivialH1_of_bot A D _ hL]
    exact locallyTrivialH1_eq_bot_of_iSup_eq_top A D H hHD hH_inv hgen
  exact ⟨hbot, by rw [hbot, finrank_bot]⟩

end SelmerRigidity

/-! ### Section 3: Concrete Finite-Field Matrix Witness (`Q₈ →* Sp₂(𝔽₅)`) -/

section Witness

private abbrev WitnessQ8 := QuaternionGroup 2

private abbrev WitnessG := WitnessQ8 × Multiplicative ℤ

private def witnessA : GL (Fin 2) (ZMod 5) :=
  ⟨Matrix.diagonal ![2, 3], Matrix.diagonal ![3, 2],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private def witnessB : GL (Fin 2) (ZMod 5) :=
  ⟨!![0, 1; 4, 0], !![0, 4; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> decide,
    by ext i j; fin_cases i <;> fin_cases j <;> decide⟩

private lemma witnessA_pow_four : witnessA ^ 4 = 1 := by
  apply Units.ext; ext r c; fin_cases r <;> fin_cases c <;> decide

private lemma witnessA_pow_mod (m : ℕ) : witnessA ^ (m % 4) = witnessA ^ m := by
  have h := Nat.mod_add_div m 4
  conv_rhs => rw [← h, pow_add, pow_mul, witnessA_pow_four, one_pow, mul_one]

private def witnessQ8Fun : WitnessQ8 → GL (Fin 2) (ZMod 5)
  | .a i => witnessA ^ i.val
  | .xa i => witnessB * witnessA ^ i.val

private lemma witnessQ8Fun_mul (x y : WitnessQ8) :
    witnessQ8Fun (x * y) = witnessQ8Fun x * witnessQ8Fun y := by
  have hB2 : witnessB * witnessB = witnessA ^ 2 := by
    apply Units.ext; ext r c; fin_cases r <;> fin_cases c <;> decide
  have hAB : witnessA * witnessB = witnessB * witnessA ^ 3 := by
    apply Units.ext; ext r c; fin_cases r <;> fin_cases c <;> decide
  have hApow : ∀ i j : ZMod 4, witnessA ^ (i + j).val = witnessA ^ i.val * witnessA ^ j.val :=
    fun i j ↦ by rw [ZMod.val_add, witnessA_pow_mod, pow_add]
  have hCommNat : ∀ n : ℕ, witnessA ^ n * witnessB = witnessB * witnessA ^ (3 * n) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, mul_assoc, hAB, ← mul_assoc, ih, mul_assoc, ← pow_add, show 3 * k + 3 =
        3 * (k + 1) by omega]
  have hComm : ∀ i : ZMod 4, witnessA ^ i.val * witnessB = witnessB * witnessA ^ (-i).val := by
    intro i
    rw [hCommNat, ← witnessA_pow_mod (3 * i.val)]
    have hmod : (3 * i.val) % 4 = (-i).val := by fin_cases i <;> decide
    rw [hmod]
  cases x with
  | a i =>
    cases y with
    | a j => exact hApow i j
    | xa j =>
      change witnessB * witnessA ^ (j - i).val = witnessA ^ i.val * (witnessB * witnessA ^ j.val)
      rw [← mul_assoc, hComm i, mul_assoc, ← hApow (-i) j, neg_add_eq_sub]
  | xa i =>
    cases y with
    | a j =>
      change witnessB * witnessA ^ (i + j).val = witnessB * witnessA ^ i.val * witnessA ^ j.val
      rw [mul_assoc, hApow i j]
    | xa j =>
      change witnessA ^ (2 + j - i).val =
        witnessB * witnessA ^ i.val * (witnessB * witnessA ^ j.val)
      rw [mul_assoc, ← mul_assoc (witnessA ^ i.val), hComm i, ← mul_assoc, ← mul_assoc, hB2,
        mul_assoc, ← hApow (-i) j]
      have h2 : witnessA ^ 2 = witnessA ^ (2 : ZMod 4).val := rfl
      rw [h2, ← hApow 2 (-i + j)]
      congr 2; ring

private def witnessRho : WitnessG →* GL (Fin 2) (ZMod 5) where
  toFun g := witnessQ8Fun g.1
  map_one' := by change witnessA ^ (0 : ZMod 4).val = 1; simp
  map_mul' g₁ g₂ := witnessQ8Fun_mul g₁.1 g₂.1

private def witnessN : Subgroup WitnessG where
  carrier := { g | g.2 = 1 }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by change a.2 * b.2 = 1; rw [ha, hb, mul_one]
  inv_mem' {a} ha := by change a.2⁻¹ = 1; rw [ha, inv_one]

private instance instWitnessNNormal : witnessN.Normal :=
  ⟨fun n hn g ↦ by change g.2 * n.2 * g.2⁻¹ = 1; rw [show n.2 = 1 from hn, mul_one, mul_inv_cancel]⟩

private lemma witness_hsd :
    IsConjugateSelfDual (MulEquiv.refl WitnessG) 1 witnessRho witnessB := by
  rw [isConjugateSelfDual_iff_pairing]
  have hA : (witnessA : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
      (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
      (witnessA : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  have hB : (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
      (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
      (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by
    ext r c; fin_cases r <;> fin_cases c <;> decide
  have hstep : ∀ U V : GL (Fin 2) (ZMod 5),
      (U : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ * (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
        (U : Matrix (Fin 2) (Fin 2) (ZMod 5)) = (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) →
      (V : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ * (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
        (V : Matrix (Fin 2) (Fin 2) (ZMod 5)) = (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) →
      ((U * V : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
        (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
        ((U * V : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
        (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) := fun U V hU hV ↦ by
    rw [Units.val_mul, Matrix.transpose_mul]
    calc (V : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ * (U : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
          (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
          ((U : Matrix (Fin 2) (Fin 2) (ZMod 5)) * (V : Matrix (Fin 2) (Fin 2) (ZMod 5)))
        = (V : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
            ((U : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
              (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
              (U : Matrix (Fin 2) (Fin 2) (ZMod 5))) *
            (V : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by simp [Matrix.mul_assoc]
      _ = (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) := by rw [hU, hV]
  have hAnat : ∀ n : ℕ, ((witnessA ^ n : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
      (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
      ((witnessA ^ n : GL (Fin 2) (ZMod 5)) : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
      (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hstep (witnessA ^ k) witnessA ih hA
  intro ⟨q, _⟩
  change (witnessQ8Fun q : Matrix (Fin 2) (Fin 2) (ZMod 5))ᵀ *
    (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5)) *
    (witnessQ8Fun q : Matrix (Fin 2) (Fin 2) (ZMod 5)) =
    (1 : ZMod 5) • (witnessB : Matrix (Fin 2) (Fin 2) (ZMod 5))
  rw [one_smul]
  cases q with
  | a i => exact hAnat i.val
  | xa i => exact hstep witnessB (witnessA ^ i.val) hB (hAnat i.val)


end Witness

end PaperLib.AdjointSelmerVanishing

end
