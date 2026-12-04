module

public import PaperLib.GroupTheory.Profinite.FreeProduct
public import Mathlib.LinearAlgebra.Basis.Prod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Character
public import TauCeti.Topology.Algebra.Group.Profinite.Free.ClosedSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.Free.PadicInt
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Pointed.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.H1Dual
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Surjective

import Mathlib.Topology.Algebra.Group.Quotient
import TauCeti.Topology.Algebra.Group.Generation
import TauCeti.Topology.Compactification.OnePoint.Cofinite

/-!
# Free Pro-$p$ Groups, Direct Factors, and Semidirect Factors of Profinite Groups

This module develops semidirect factors of profinite groups, free pro-$p$ groups at arbitrary rank,
direct factors and free pro-$p$ supplements, and the cohomological criterion for direct factors of
free pro-$p$ groups (Ribes–Zalesskii, *Profinite Groups*, 2nd ed., 2010, §§2.8, 3.3, 7.7; Serre,
*Galois Cohomology*, Ch. I, §§4.2, 5.9; Garuti, Prop. 1.8; Saïdi, §1.1):

1. **Semidirect factors & projective-limit criteria**: `ContinuousMonoidHom.IsSemidirectFactor`,
   `Subgroup.IsSemidirectFactor`, normal-complement characterization, and projective-limit
   criteria (`isSemidirectFactor_of_openNormalSubgroup`, `isSemidirectFactor_of_inverseSystem`).
2. **Free pro-$p$ groups at arbitrary rank**: `ProfiniteGrp.IsFreeProP`, four-way `List.TFAE`
   equivalence (`IsFreeProP`, `IsProjective`, `cd_p ≤ 1`, `H²(-, 𝔽_p) = 0`), and the pro-$p$
   Nielsen–Schreier closed subgroup theorem (`IsFreeProP.closedSubgroup`).
3. **Cohomological direct-factor criterion & free pro-$p$ supplements**: equivalence of
   `IsSemidirectFactor` with `H¹(-, 𝔽_p)` surjectivity
   (`isSemidirectFactor_iff_surjective_cohomFpMap_one`), plus free pro-$p$ supplements
   `F ≅ H *_p N`.
4. **Nontrivial witnesses**: `isSemidirectFactor_inl_zmodTwo`,
   `not_isSemidirectFactor_zmodTwo_zmodFour`, `isFreeProP_padicInt`, and `not_isFreeProP_zmod`.
-/

@[expose] public section

open CategoryTheory Filter Topology
open scoped OnePoint

universe u v w

/-! ### 1. Semidirect Factors of Topological and Profinite Groups -/

namespace ContinuousMonoidHom

section Basic

variable {H : Type u} {G : Type v} {K : Type w}
variable [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
variable [Group K] [TopologicalSpace K]

/-- A continuous homomorphism `τ : H →ₜ* G` makes `H` a **semidirect factor** of `G` if it
admits a continuous homomorphic retraction `σ : G →ₜ* H` with `σ.comp τ = id H`. -/
def IsSemidirectFactor (τ : H →ₜ* G) : Prop :=
  ∃ σ : G →ₜ* H, σ.comp τ = ContinuousMonoidHom.id H

theorem isSemidirectFactor_def (τ : H →ₜ* G) :
    τ.IsSemidirectFactor = (∃ σ : G →ₜ* H, σ.comp τ = ContinuousMonoidHom.id H) := rfl

theorem isSemidirectFactor_iff (τ : H →ₜ* G) :
    τ.IsSemidirectFactor ↔ ∃ σ : G →ₜ* H, σ.comp τ = ContinuousMonoidHom.id H := Iff.rfl

@[simp] theorem isSemidirectFactor_id : (ContinuousMonoidHom.id H).IsSemidirectFactor :=
  ⟨ContinuousMonoidHom.id H, by ext; rfl⟩

theorem isSemidirectFactor_of_equiv (e : H ≃ₜ* G) : (e : H →ₜ* G).IsSemidirectFactor :=
  ⟨e.symm, ContinuousMonoidHom.ext fun h ↦ e.symm_apply_apply h⟩

theorem IsSemidirectFactor.injective {τ : H →ₜ* G} (hτ : τ.IsSemidirectFactor) :
    Function.Injective τ :=
  let ⟨_, hσ⟩ := hτ; Function.LeftInverse.injective fun h ↦ DFunLike.congr_fun hσ h

theorem IsSemidirectFactor.isEmbedding {τ : H →ₜ* G} (hτ : τ.IsSemidirectFactor) :
    Topology.IsEmbedding τ :=
  let ⟨σ, hσ⟩ := hτ
  Function.LeftInverse.isEmbedding (fun h ↦ DFunLike.congr_fun hσ h) σ.continuous τ.continuous

theorem IsSemidirectFactor.isClosed_range [T2Space G] {τ : H →ₜ* G}
    (hτ : τ.IsSemidirectFactor) : IsClosed (τ.toMonoidHom.range : Set G) := by
  obtain ⟨σ, hσ⟩ := hτ
  have hcl : IsClosed (Set.range τ) := Function.LeftInverse.isClosed_range
    (fun h ↦ DFunLike.congr_fun hσ h) σ.continuous τ.continuous
  rwa [show (τ.toMonoidHom.range : Set G) = Set.range τ from Set.ext fun _ ↦ Iff.rfl]

/-- A semidirect factor `τ : H →ₜ* G` induces `H ≃ₜ* (τ : H →* G).range`. -/
noncomputable def IsSemidirectFactor.continuousMulEquivRange {τ : H →ₜ* G}
    (hτ : τ.IsSemidirectFactor) : H ≃ₜ* (τ : H →* G).range :=
  τ.equivRangeOfIsEmbedding hτ.isEmbedding

@[simp] theorem IsSemidirectFactor.continuousMulEquivRange_apply {τ : H →ₜ* G}
    (hτ : τ.IsSemidirectFactor) (h : H) : (hτ.continuousMulEquivRange h : G) = τ h := by
  simp [IsSemidirectFactor.continuousMulEquivRange]

@[simp] theorem IsSemidirectFactor.continuousMulEquivRange_symm_apply {τ : H →ₜ* G}
    (hτ : τ.IsSemidirectFactor) (h : H) :
    hτ.continuousMulEquivRange.symm ⟨τ h, ⟨h, rfl⟩⟩ = h := by
  simp [IsSemidirectFactor.continuousMulEquivRange]

theorem IsSemidirectFactor.comp {τ₁ : H →ₜ* G} {τ₂ : G →ₜ* K}
    (hτ₂ : τ₂.IsSemidirectFactor) (hτ₁ : τ₁.IsSemidirectFactor) :
    (τ₂.comp τ₁).IsSemidirectFactor := by
  obtain ⟨σ₁, hσ₁⟩ := hτ₁; obtain ⟨σ₂, hσ₂⟩ := hτ₂
  refine ⟨σ₁.comp σ₂, ContinuousMonoidHom.ext fun h ↦ ?_⟩
  simp only [coe_comp, Function.comp_apply]
  rw [show σ₂ (τ₂ (τ₁ h)) = τ₁ h from DFunLike.congr_fun hσ₂ (τ₁ h)]
  exact DFunLike.congr_fun hσ₁ h

theorem IsSemidirectFactor.of_comp {τ₁ : H →ₜ* G} {τ₂ : G →ₜ* K}
    (h : (τ₂.comp τ₁).IsSemidirectFactor) : τ₁.IsSemidirectFactor := by
  obtain ⟨σ, hσ⟩ := h; refine ⟨σ.comp τ₂, ContinuousMonoidHom.ext fun h ↦ ?_⟩
  simpa only [coe_comp, Function.comp_apply, id_apply] using DFunLike.congr_fun hσ h

theorem isSemidirectFactor_comp_equiv_left_iff (e : G ≃ₜ* K) (τ : H →ₜ* G) :
    ((e : G →ₜ* K).comp τ).IsSemidirectFactor ↔ τ.IsSemidirectFactor :=
  ⟨IsSemidirectFactor.of_comp, (isSemidirectFactor_of_equiv e).comp⟩

theorem isSemidirectFactor_comp_equiv_right_iff (e : H ≃ₜ* G) (τ : G →ₜ* K) :
    (τ.comp (e : H →ₜ* G)).IsSemidirectFactor ↔ τ.IsSemidirectFactor :=
  ⟨fun h ↦ by
    rw [show τ = (τ.comp (e : H →ₜ* G)).comp (e.symm : G →ₜ* H) by ext g; simp]
    exact h.comp (isSemidirectFactor_of_equiv e.symm),
   fun h ↦ h.comp (isSemidirectFactor_of_equiv e)⟩

/-- **Topological semidirect product characterization**: `τ : H →ₜ* G` is a semidirect factor
iff there is `N ⊴ G` such that `(n, h) ↦ n * τ h` is a homeomorphism `N × H ≃ₜ G`. -/
theorem isSemidirectFactor_iff_exists_normal_complement [IsTopologicalGroup G] (τ : H →ₜ* G) :
    τ.IsSemidirectFactor ↔
      ∃ (N : Subgroup G) (_ : N.Normal) (e : N × H ≃ₜ G),
        ∀ (n : N) (h : H), e (n, h) = (n : G) * τ h := by
  constructor
  · rintro ⟨σ, hσ⟩
    let N : Subgroup G := σ.toMonoidHom.ker
    have hσ_apply : ∀ h : H, σ (τ h) = h := fun h ↦ DFunLike.congr_fun hσ h
    have hmem : ∀ g : G, g * (τ (σ g))⁻¹ ∈ N := fun g ↦ by
      change σ (g * (τ (σ g))⁻¹) = 1; rw [map_mul, map_inv, hσ_apply, mul_inv_cancel]
    refine ⟨N, inferInstance,
      { toFun := fun p ↦ (p.1 : G) * τ p.2
        invFun := fun g ↦ (⟨g * (τ (σ g))⁻¹, hmem g⟩, σ g)
        left_inv := fun ⟨⟨n, hn⟩, h⟩ ↦ by
          have hσn : σ n = 1 := MonoidHom.mem_ker.mp hn
          have hσnh : σ (n * τ h) = h := by rw [map_mul, hσn, one_mul, hσ_apply]
          exact Prod.ext (Subtype.ext (by simp only [hσnh, mul_inv_cancel_right])) hσnh
        right_inv := fun g ↦ by simp only [inv_mul_cancel_right]
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_fst).mul (τ.continuous.comp continuous_snd)
        continuous_invFun := Continuous.prodMk
          (Continuous.subtype_mk
            (continuous_id.mul (τ.continuous.comp σ.continuous).inv) hmem) σ.continuous },
      fun _ _ ↦ rfl⟩
  · rintro ⟨N, hN, e, he⟩
    let σFun : G → H := fun g ↦ (e.symm g).2
    have he_inv : ∀ g : G, ((e.symm g).1 : G) * τ (σFun g) = g := fun g ↦ by
      simpa only [Prod.mk.eta, Homeomorph.apply_symm_apply] using
        (he (e.symm g).1 (e.symm g).2).symm
    have hσ_eq : ∀ (n : N) (h : H), σFun ((n : G) * τ h) = h := fun n h ↦ by
      have h' : e.symm ((n : G) * τ h) = (n, h) := by
        rw [← he n h, Homeomorph.symm_apply_apply]
      exact congrArg Prod.snd h'
    have hmul : ∀ g₁ g₂, σFun (g₁ * g₂) = σFun g₁ * σFun g₂ := fun g₁ g₂ ↦ by
      let n₁ := (e.symm g₁).1; let n₂ := (e.symm g₂).1
      let h₁ := σFun g₁; let h₂ := σFun g₂
      let nProd : G := (n₁ : G) * (τ h₁ * (n₂ : G) * (τ h₁)⁻¹)
      have hnProd : nProd ∈ N := N.mul_mem n₁.2 (hN.conj_mem (n₂ : G) n₂.2 (τ h₁))
      have hg : g₁ * g₂ = nProd * τ (h₁ * h₂) := by
        calc g₁ * g₂ = ((n₁ : G) * τ h₁) * ((n₂ : G) * τ h₂) := by
              rw [he_inv g₁, he_inv g₂]
          _ = nProd * (τ h₁ * τ h₂) := by simp only [nProd]; group
          _ = nProd * τ (h₁ * h₂) := by rw [map_mul]
      rw [hg]; exact hσ_eq ⟨nProd, hnProd⟩ (h₁ * h₂)
    refine ⟨⟨MonoidHom.mk' σFun hmul, continuous_snd.comp e.symm.continuous⟩,
      ContinuousMonoidHom.ext fun h ↦ ?_⟩
    change σFun (τ h) = h; simpa only [OneMemClass.coe_one, one_mul] using hσ_eq 1 h

end Basic

end ContinuousMonoidHom

namespace Subgroup

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A subgroup `H ≤ G` is a **semidirect factor** of `G` if its canonical continuous inclusion
`H →ₜ* G` admits a continuous homomorphic retraction `G →ₜ* H`. -/
def IsSemidirectFactor (H : Subgroup G) : Prop :=
  (TauCeti.ContinuousMonoidHom.subgroupSubtype H).IsSemidirectFactor

theorem isSemidirectFactor_def (H : Subgroup G) :
    H.IsSemidirectFactor =
      (TauCeti.ContinuousMonoidHom.subgroupSubtype H).IsSemidirectFactor := rfl

theorem isSemidirectFactor_iff (H : Subgroup G) :
    H.IsSemidirectFactor ↔ ∃ σ : G →ₜ* H, ∀ h : H, σ h = h := by
  rw [isSemidirectFactor_def, ContinuousMonoidHom.isSemidirectFactor_iff]
  exact exists_congr fun σ ↦ by simp [ContinuousMonoidHom.ext_iff]

/-- Every semidirect factor subgroup of a Hausdorff topological group is closed. -/
theorem IsSemidirectFactor.isClosed [T2Space G] {H : Subgroup G}
    (hH : H.IsSemidirectFactor) : IsClosed (H : Set G) := by
  have hcl := ContinuousMonoidHom.IsSemidirectFactor.isClosed_range hH
  have hrange : (TauCeti.ContinuousMonoidHom.subgroupSubtype H).toMonoidHom.range = H :=
    Subgroup.range_subtype H
  rwa [hrange] at hcl

/-- A subgroup `H ≤ G` is a semidirect factor iff there is `N ⊴ G` with `(n, h) ↦ n * h` a
homeomorphism `N × H ≃ₜ G`. -/
theorem isSemidirectFactor_iff_exists_normal_complement [IsTopologicalGroup G] (H : Subgroup G) :
    H.IsSemidirectFactor ↔
      ∃ (N : Subgroup G) (_ : N.Normal) (e : N × H ≃ₜ G),
        ∀ (n : N) (h : H), e (n, h) = (n : G) * (h : G) :=
  ContinuousMonoidHom.isSemidirectFactor_iff_exists_normal_complement _

/-- If `τ : H →ₜ* G` is a semidirect factor, then `τ.toMonoidHom.range` is a semidirect factor
subgroup of `G`. -/
theorem isSemidirectFactor_range {H : Type v} [Group H] [TopologicalSpace H]
    {τ : H →ₜ* G} (hτ : τ.IsSemidirectFactor) : τ.toMonoidHom.range.IsSemidirectFactor := by
  let e := hτ.continuousMulEquivRange
  have he_apply : ∀ h : H, (e h : G) = τ h := fun h ↦ hτ.continuousMulEquivRange_apply h
  obtain ⟨σ, hσ⟩ := hτ
  refine (isSemidirectFactor_iff _).mpr
    ⟨(ContinuousMonoidHom.toContinuousMonoidHom e).comp σ, fun y ↦ ?_⟩
  rcases y with ⟨_, ⟨h, rfl⟩⟩; apply Subtype.ext
  have hστ : σ (τ h) = h := DFunLike.congr_fun hσ h
  change (e (σ (τ h)) : G) = τ h; rw [hστ, he_apply h]

end Subgroup

/-! ### 2. Projective-Limit Criterion for Semidirect Factors -/

namespace ContinuousMonoidHom

section ProjectiveLimit

variable {H : Type u} {G : Type v}
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H]
variable [Group G] [TopologicalSpace G]

/-- **Projective-limit criterion for semidirect factors (open-normal-subgroup form).**
Compatible continuous homomorphisms `ψ U : G →ₜ* H ⧸ U` satisfying
`(ψ U).comp τ = Subgroup.quotientMkContinuousMonoidHom U.toSubgroup` make `τ : H →ₜ* G` a
semidirect factor. -/
theorem isSemidirectFactor_of_openNormalSubgroup (τ : H →ₜ* G)
    (ψ : ∀ U : OpenNormalSubgroup H, G →ₜ* H ⧸ U.toSubgroup)
    (hcomp : ∀ U : OpenNormalSubgroup H,
      (ψ U).comp τ = Subgroup.quotientMkContinuousMonoidHom U.toSubgroup)
    (hcompat : ∀ ⦃U V : OpenNormalSubgroup H⦄ (hle : U ≤ V),
      (TauCeti.QuotientGroup.mapOfLE hle).comp (ψ U).toMonoidHom = (ψ V).toMonoidHom) :
    τ.IsSemidirectFactor := by
  obtain ⟨σ₀, hσ₀, -⟩ := TauCeti.existsUnique_monoidHom_mk'_comp_eq
    (fun U ↦ (ψ U).toMonoidHom) hcompat
  have hcont : Continuous σ₀ := by
    rw [TauCeti.continuous_iff_forall_continuous_mk]; intro U
    rw [show (fun g : G ↦ (σ₀ g : H ⧸ U.toSubgroup)) = ⇑(ψ U) from
      funext fun g ↦ DFunLike.congr_fun (hσ₀ U) g]
    exact (ψ U).continuous
  refine ⟨⟨σ₀, hcont⟩, ContinuousMonoidHom.ext fun h ↦
    TauCeti.eq_of_forall_mk_eq fun U ↦ ?_⟩
  have h1 : (σ₀ (τ h) : H ⧸ U.toSubgroup) = ψ U (τ h) := DFunLike.congr_fun (hσ₀ U) (τ h)
  have h2 : ψ U (τ h) = (h : H ⧸ U.toSubgroup) := by
    simpa only [coe_comp, Function.comp_apply, Subgroup.quotientMkContinuousMonoidHom_apply]
      using DFunLike.congr_fun (hcomp U) h
  exact h1.trans h2

/-- **Projective-limit criterion for semidirect factors (directed inverse-system form).**
Let `τ : H →ₜ* G` be continuous from a profinite group `H` to `G`, and let `{Q j, φ_{j'j}}` be
a directed inverse system of discrete quotients `π j : H →ₜ* Q j` with `⨅ j, ker (π j) = ⊥`.
Compatible continuous `ψ j : G →ₜ* Q j` with `(ψ j).comp τ = π j` make `τ` a semidirect
factor. -/
theorem isSemidirectFactor_of_inverseSystem {J : Type w} [Preorder J] [IsDirectedOrder J]
    {Q : J → Type*} [∀ j, Group (Q j)] [∀ j, TopologicalSpace (Q j)]
    [∀ j, DiscreteTopology (Q j)]
    (π : ∀ j : J, H →ₜ* Q j) (hπ_surj : ∀ j : J, Function.Surjective (π j))
    (φ : ∀ ⦃j j' : J⦄, j ≤ j' → Q j' →* Q j)
    (hπ_compat : ∀ ⦃j j' : J⦄ (hle : j ≤ j'),
      (φ hle).comp (π j').toMonoidHom = (π j).toMonoidHom)
    (hlim : ⨅ j : J, (π j).toMonoidHom.ker = ⊥) (τ : H →ₜ* G)
    (ψ : ∀ j : J, G →ₜ* Q j) (hψ_tau : ∀ j : J, (ψ j).comp τ = π j)
    (hψ_compat : ∀ ⦃j j' : J⦄ (hle : j ≤ j'),
      (φ hle).comp (ψ j').toMonoidHom = (ψ j).toMonoidHom) :
    τ.IsSemidirectFactor := by
  rcases isEmpty_or_nonempty J with hEmpty | hNonempty
  · have htop : (⊤ : Subgroup H) = ⊥ := by simpa only [iInf_of_empty] using hlim
    refine ⟨1, ContinuousMonoidHom.ext fun h ↦ ?_⟩
    simp [Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top h)]
  · have hker_open : ∀ j, IsOpen ((π j).toMonoidHom.ker : Set H) := fun j ↦
      (MonoidHom.continuous_iff_isOpen_ker (π j).toMonoidHom).mp (π j).continuous
    have hker_closed : ∀ j, IsClosed ((π j).toMonoidHom.ker : Set H) := fun j ↦
      ((π j).toMonoidHom.ker).isClosed_of_isOpen (hker_open j)
    have hker_le : ∀ ⦃j j' : J⦄, j ≤ j' →
        (π j').toMonoidHom.ker ≤ (π j).toMonoidHom.ker := fun j j' hle h hh ↦ by
      rw [MonoidHom.mem_ker, ← hπ_compat hle, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hh,
        map_one]
    have hdir : Directed (· ≥ ·) (fun j : J ↦ (π j).toMonoidHom.ker) := fun j₁ j₂ ↦ by
      obtain ⟨j₃, h₁, h₂⟩ := directed_of (· ≤ ·) j₁ j₂
      exact ⟨j₃, hker_le h₁, hker_le h₂⟩
    let N : J → OpenNormalSubgroup H := fun j ↦
      ⟨⟨(π j).toMonoidHom.ker, hker_open j⟩, inferInstance⟩
    let eQ : ∀ j : J, (H ⧸ (N j).toSubgroup) ≃* Q j := fun j ↦
      QuotientGroup.quotientKerEquivOfSurjective (π j).toMonoidHom (hπ_surj j)
    have heQ_mk : ∀ (j : J) (h : H), eQ j (h : H ⧸ (N j).toSubgroup) = π j h := fun _ _ ↦ rfl
    have hcof : ∀ U : OpenNormalSubgroup H, ∃ j : J, N j ≤ U := fun U ↦
      Subgroup.exists_le_of_iInf_le_of_directed hker_closed hdir U.isOpen
        (by simpa only [N, hlim] using (bot_le : (⊥ : Subgroup H) ≤ U.toSubgroup))
    have hψ_eq_of_le : ∀ ⦃j₁ j₂ : J⦄ (hle : N j₁ ≤ N j₂),
        (TauCeti.QuotientGroup.mapOfLE hle).comp
            ((eQ j₁).symm.toMonoidHom.comp (ψ j₁).toMonoidHom) =
          (eQ j₂).symm.toMonoidHom.comp (ψ j₂).toMonoidHom := fun j₁ j₂ hle ↦ by
      obtain ⟨j₃, hj₁, hj₂⟩ := directed_of (· ≤ ·) j₁ j₂; ext g
      obtain ⟨h, hh⟩ := hπ_surj j₃ (ψ j₃ g)
      have h1 : π j₁ h = ψ j₁ g :=
        ((DFunLike.congr_fun (hπ_compat hj₁) h).symm.trans (congrArg (φ hj₁) hh)).trans
          (DFunLike.congr_fun (hψ_compat hj₁) g)
      have h2 : π j₂ h = ψ j₂ g :=
        ((DFunLike.congr_fun (hπ_compat hj₂) h).symm.trans (congrArg (φ hj₂) hh)).trans
          (DFunLike.congr_fun (hψ_compat hj₂) g)
      have he1 : (eQ j₁).symm (ψ j₁ g) = (h : H ⧸ (N j₁).toSubgroup) :=
        (eQ j₁).injective (by rw [MulEquiv.apply_symm_apply, heQ_mk, h1])
      have he2 : (eQ j₂).symm (ψ j₂ g) = (h : H ⧸ (N j₂).toSubgroup) :=
        (eQ j₂).injective (by rw [MulEquiv.apply_symm_apply, heQ_mk, h2])
      change TauCeti.QuotientGroup.mapOfLE hle ((eQ j₁).symm (ψ j₁ g)) =
        (eQ j₂).symm (ψ j₂ g)
      rw [he1, he2, TauCeti.QuotientGroup.mapOfLE_mk]
    obtain ⟨σ₀, hσ₀, -⟩ :=
      TauCeti.existsUnique_monoidHom_mk'_comp_eq_of_forall_exists_le hcof
        (fun j ↦ (eQ j).symm.toMonoidHom.comp (ψ j).toMonoidHom) hψ_eq_of_le
    have hcont : Continuous σ₀ := by
      rw [TauCeti.continuous_iff_forall_continuous_mk_of_iInf_eq_bot hker_closed hlim]; intro j
      rw [show (fun g : G ↦ (σ₀ g : H ⧸ (N j).toSubgroup)) = fun g ↦ (eQ j).symm (ψ j g)
        from funext fun g ↦ DFunLike.congr_fun (hσ₀ j) g]
      exact continuous_of_discreteTopology.comp (ψ j).continuous
    refine ⟨⟨σ₀, hcont⟩, ContinuousMonoidHom.ext fun h ↦
      TauCeti.eq_of_forall_mk_eq_of_iInf_eq_bot hlim fun j ↦ ?_⟩
    have h1 : (σ₀ (τ h) : H ⧸ (N j).toSubgroup) = (eQ j).symm (ψ j (τ h)) :=
      DFunLike.congr_fun (hσ₀ j) (τ h)
    have h3 : (eQ j).symm (π j h) = (h : H ⧸ (N j).toSubgroup) :=
      (eQ j).injective (by rw [MulEquiv.apply_symm_apply, heQ_mk])
    exact h1.trans ((congrArg (eQ j).symm (DFunLike.congr_fun (hψ_tau j) h)).trans h3)

end ProjectiveLimit

end ContinuousMonoidHom

/-! ### 3. Free Pro-$p$ Groups at Arbitrary Rank -/

namespace ProfiniteGrp

section FreeProP

/-- A topological group `G` is a **free pro-$p$ group** (at arbitrary rank) if it admits a subset
`s : Set G` converging to `1` whose pointed free pro-$p$ group `TauCeti.freeProPInsertOne p s`
is topologically isomorphic to `G` via an isomorphism extending the inclusion of `insert 1 s`. -/
def IsFreeProP (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ s : Set G, TauCeti.ConvergesToOne s ∧ ∃ e : TauCeti.freeProPInsertOne p s ≃ₜ* G,
    ∀ x : ↥(insert (1 : G) s),
      e (TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ x) = x

theorem isFreeProP_def (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    IsFreeProP p G =
      (∃ s : Set G, TauCeti.ConvergesToOne s ∧ ∃ e : TauCeti.freeProPInsertOne p s ≃ₜ* G,
        ∀ x : ↥(insert (1 : G) s),
          e (TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ x) = x) := rfl

theorem isFreeProP_iff (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] :
    IsFreeProP p G ↔
      ∃ s : Set G, TauCeti.ConvergesToOne s ∧ ∃ e : TauCeti.freeProPInsertOne p s ≃ₜ* G,
        ∀ x : ↥(insert (1 : G) s),
          e (TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ x) = x := Iff.rfl

variable {p : ℕ}

/-- Every free pro-$p$ group is a pro-$p$ group. -/
theorem IsFreeProP.isProP {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFreeProP p G) : TauCeti.IsProP p G := by
  obtain ⟨s, -, e, -⟩ := hG
  exact (TauCeti.freeProCPointed.isProP_finiteGroupClassP
    (⟨1, Set.mem_insert 1 s⟩ : ↥(insert (1 : G) s)) p).of_equiv e

/-- Every free pro-$p$ group is projective for pro-$p$ embedding problems. -/
theorem IsFreeProP.isProjective {G : Type u} [Group G] [TopologicalSpace G]
    (hG : IsFreeProP p G) : TauCeti.IsProjective.{u, v, w} p G := by
  obtain ⟨s, -, e, -⟩ := hG
  exact (TauCeti.isProjective_freeProCPointed.{u, v, w} p _).of_equiv e

/-- Transporting `IsFreeProP` along a topological group isomorphism. -/
theorem IsFreeProP.of_equiv {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsFreeProP p G) (φ : G ≃ₜ* H) : IsFreeProP p H := by
  obtain ⟨s, hs, e, he⟩ := hG
  refine ⟨φ '' s, (φ.convergesToOne_image_iff).mpr hs, ?_⟩
  let hIns : φ '' insert (1 : G) s = insert (1 : H) (φ '' s) := by
    rw [Set.image_insert_eq, map_one]
  let hHomeo : ↥(insert (1 : G) s) ≃ₜ ↥(insert (1 : H) (φ '' s)) :=
    (φ.toHomeomorph.image (insert (1 : G) s)).trans (Homeomorph.setCongr hIns)
  have hHomeo_one : hHomeo ⟨1, Set.mem_insert 1 s⟩ = ⟨1, Set.mem_insert 1 (φ '' s)⟩ :=
    Subtype.ext (map_one φ)
  let eF := TauCeti.freeProCPointed.congr (TauCeti.finiteGroupClassP.{u} p) hHomeo hHomeo_one
  refine ⟨eF.symm.trans (e.trans φ), fun y ↦ ?_⟩
  have hy : hHomeo (hHomeo.symm y) = y := hHomeo.apply_symm_apply y
  have heF_symm :
      eF.symm (TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ y) =
        TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ (hHomeo.symm y) :=
    eF.injective (by
      rw [ContinuousMulEquiv.apply_symm_apply]
      have hc := TauCeti.freeProCPointed.congr_of (TauCeti.finiteGroupClassP.{u} p)
        hHomeo hHomeo_one (hHomeo.symm y)
      rw [hy] at hc; exact hc.symm)
  simp only [ContinuousMulEquiv.trans_apply, heF_symm, he]
  exact congrArg Subtype.val hy

/-- `IsFreeProP` is invariant under topological group isomorphism. -/
theorem isFreeProP_congr {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) : IsFreeProP p G ↔ IsFreeProP p H :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

section Profinite

variable [Fact p.Prime]
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Characterizations of free pro-$p$ groups (Serre's theorem).**
For a profinite pro-$p$ group `G` and prime `p`, the following are equivalent:
1. `IsFreeProP p G`; 2. `TauCeti.IsProjective p G`;
3. `TauCeti.cohomologicalDimensionAt p G ≤ 1`; 4. `Subsingleton (TauCeti.cohomFp p G 2)`. -/
theorem isFreeProP_tfae (hG : TauCeti.IsProP p G) :
    List.TFAE
      [ IsFreeProP p G,
        TauCeti.IsProjective.{u, u, u} p G,
        TauCeti.cohomologicalDimensionAt.{u} p G ≤ 1,
        Subsingleton (TauCeti.cohomFp p G 2) ] := by
  tfae_have 1 → 2 := IsFreeProP.isProjective
  tfae_have 2 → 1 := fun hproj ↦ by
    obtain ⟨s, hs, e, he⟩ :=
      hG.exists_convergesToOne_continuousMulEquiv_presentation_of_isProjective hproj
    exact ⟨s, hs, e, fun x ↦ (congrFun he _).trans (hG.presentation_of s x)⟩
  tfae_have 2 ↔ 3 := hG.isProjective_iff_cohomologicalDimensionAt_le_one
  tfae_have 3 ↔ 4 := by simpa using hG.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 1
  tfae_finish

/-- Every free pro-$p$ group has $p$-cohomological dimension at most `1`. -/
theorem IsFreeProP.cohomologicalDimensionAt_le_one (hG : IsFreeProP p G) :
    TauCeti.cohomologicalDimensionAt.{u} p G ≤ 1 :=
  ((isFreeProP_tfae hG.isProP).out 1 3).mp hG

/-- Every free pro-$p$ group has trivial second mod-$p$ cohomology `H²(G, 𝔽_p)`. -/
theorem IsFreeProP.subsingleton_cohomFp_two (hG : IsFreeProP p G) :
    Subsingleton (TauCeti.cohomFp p G 2) :=
  ((isFreeProP_tfae hG.isProP).out 1 4).mp hG

/-- A profinite pro-$p$ group with `cd_p(G) ≤ 1` is a free pro-$p$ group. -/
theorem isFreeProP_of_cohomologicalDimensionAt_le_one (hG : TauCeti.IsProP p G)
    (hcd : TauCeti.cohomologicalDimensionAt.{u} p G ≤ 1) : IsFreeProP p G :=
  ((isFreeProP_tfae hG).out 3 1).mp hcd

/-- A projective profinite pro-$p$ group is a free pro-$p$ group. -/
theorem isFreeProP_of_isProjective (hG : TauCeti.IsProP p G)
    (hproj : TauCeti.IsProjective.{u, u, u} p G) : IsFreeProP p G :=
  ((isFreeProP_tfae hG).out 2 1).mp hproj

/-- **Pro-$p$ Nielsen–Schreier theorem**: every closed subgroup of a free pro-$p$ group is a
free pro-$p$ group. -/
theorem IsFreeProP.closedSubgroup (hG : IsFreeProP p G) {U : Subgroup G}
    (hU : IsClosed (U : Set G)) : IsFreeProP p U :=
  hG.isProP.exists_convergesToOne_continuousMulEquiv_of_cohomologicalDimensionAt_le_one_of_isClosed
    hG.cohomologicalDimensionAt_le_one hU

/-- The free pro-$p$ group on any type `X` satisfies `IsFreeProP`. -/
theorem isFreeProP_freeProP (X : Type u) : IsFreeProP p (TauCeti.freeProP p X) :=
  isFreeProP_of_cohomologicalDimensionAt_le_one (TauCeti.isProP_freeProP p X)
    (TauCeti.freeProP.cohomologicalDimensionAt_le_one (Fact.out : p.Prime).ne_zero)

/-- The pointed free pro-$p$ group on any pointed topological space `(X, x₀)` satisfies
`IsFreeProP`. -/
theorem isFreeProP_freeProCPointed {X : Type u} [TopologicalSpace X] (x₀ : X) :
    IsFreeProP p (TauCeti.freeProCPointed (TauCeti.finiteGroupClassP.{u} p) x₀) :=
  isFreeProP_of_isProjective (TauCeti.freeProCPointed.isProP_finiteGroupClassP x₀ p)
    (TauCeti.isProjective_freeProCPointed.{u, u, u} p x₀)

end Profinite

end FreeProP

/-! ### 4. Cohomological Direct-Factor Criterion and Free Pro-$p$ Supplements -/

section DirectFactor

variable {p : ℕ} [Fact p.Prime]
variable {H F : Type u}
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H]
variable [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F]

/-- Split a `ZMod p`-vector space `W` along a linear surjection `T : W →ₗ V` with right inverse
`r`, yielding bases `bH` of `V` and `bF` of `W` indexed by `ι ⊕ κ`. -/
private theorem exists_splitDualBasis {V W : Type u} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] [Module (ZMod p) W]
    (T : W →ₗ[ZMod p] V) (r : V →ₗ[ZMod p] W) (hr : T.comp r = LinearMap.id) :
    ∃ (ι κ : Type u) (bH : Module.Basis ι (ZMod p) V)
      (bF : Module.Basis (ι ⊕ κ) (ZMod p) W),
      (∀ i (w : W), bF.coord (Sum.inl i) w = bH.coord i (T w)) ∧
      (∀ j (v : V), bF.coord (Sum.inr j) (r v) = 0) := by
  classical
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) V
  let bH := Module.Basis.ofVectorSpace (ZMod p) V
  let K := LinearMap.ker T
  let κ := Module.Basis.ofVectorSpaceIndex (ZMod p) K
  let bK := Module.Basis.ofVectorSpace (ZMod p) K
  have hrT : ∀ v : V, T (r v) = v := fun v ↦ LinearMap.congr_fun hr v
  let e : (V × K) ≃ₗ[ZMod p] W :=
    { toFun := fun vk ↦ r vk.1 + (vk.2 : W)
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add]
                               abel
      map_smul' := fun c a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, RingHom.id_apply,
          smul_add]
      invFun := fun w ↦
        (T w, ⟨w - r (T w), by rw [LinearMap.mem_ker, map_sub, hrT, sub_self]⟩)
      left_inv := fun ⟨v, ⟨k, hk⟩⟩ ↦ by
        have hTv : T (r v + k) = v := by rw [map_add, hrT, LinearMap.mem_ker.mp hk, add_zero]
        exact Prod.ext hTv (Subtype.ext (by simp only [hTv, add_sub_cancel_left]))
      right_inv := fun w ↦ by simp only [add_sub_cancel] }
  refine ⟨ι, κ, bH, (bH.prod bK).map e, fun i w ↦ ?_, fun j v ↦ ?_⟩
  · rw [Module.Basis.coord_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      Module.Basis.prod_repr_inl]; rfl
  · rw [Module.Basis.coord_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
      Module.Basis.prod_repr_inr]
    have hinv : (e.symm (r v)).2 = 0 := Subtype.ext (by
      simp only [e, LinearEquiv.coe_symm_mk, hrT, sub_self, ZeroMemClass.coe_zero])
    rw [hinv, map_zero, Finsupp.zero_apply]

omit [CompactSpace F] in
/-- Lift cofinite-convergent maps `α : ι → P`, `β : κ → P` along a convergent injective
family `w : ι ⊕ κ → F` (all `w z ≠ 1`) to a continuous map `insert 1 (Set.range w) → P`. -/
private theorem exists_continuous_piecewise_lift {ι κ : Type u}
    {P : Type*} [Group P] [TopologicalSpace P]
    {w : ι ⊕ κ → F} (hw_tend : Tendsto w cofinite (𝓝 1)) (hw_ne : ∀ z, w z ≠ 1)
    (hw_inj : Function.Injective w) {α : ι → P} {β : κ → P}
    (hα : Tendsto α cofinite (𝓝 1)) (hβ : Tendsto β cofinite (𝓝 1)) :
    ∃ ρ : ↥(insert (1 : F) (Set.range w)) → P,
      Continuous ρ ∧ ρ ⟨1, Set.mem_insert 1 _⟩ = 1 ∧
      (∀ i, ρ ⟨w (Sum.inl i), Set.mem_insert_of_mem 1 ⟨Sum.inl i, rfl⟩⟩ = α i) ∧
      (∀ j, ρ ⟨w (Sum.inr j), Set.mem_insert_of_mem 1 ⟨Sum.inr j, rfl⟩⟩ = β j) := by
  classical
  let ρ : ↥(insert (1 : F) (Set.range w)) → P := fun x ↦
    if h : ∃ z : ι ⊕ κ, w z = x.1 then Sum.elim α β h.choose else 1
  have hρ_one : ρ ⟨1, Set.mem_insert 1 _⟩ = 1 := by
    simp only [ρ, dite_eq_right_iff]; rintro ⟨z, hz⟩; exact (hw_ne z hz).elim
  have hρ_w : ∀ z : ι ⊕ κ,
      ρ ⟨w z, Set.mem_insert_of_mem 1 ⟨z, rfl⟩⟩ = Sum.elim α β z := fun z ↦ by
    have hex : ∃ z' : ι ⊕ κ, w z' = w z := ⟨z, rfl⟩
    have hstep : ρ ⟨w z, Set.mem_insert_of_mem 1 ⟨z, rfl⟩⟩ = Sum.elim α β hex.choose := by
      simp only [ρ, hex, ↓reduceDIte]
    rw [hstep, hw_inj hex.choose_spec]
  have hconv : TauCeti.ConvergesToOne (Set.range w) := hw_tend.convergesToOne_range
  refine ⟨ρ, continuous_iff_continuousAt.mpr fun x ↦ ?_, hρ_one,
    fun i ↦ hρ_w (Sum.inl i), fun j ↦ hρ_w (Sum.inr j)⟩
  by_cases hx1 : (x : F) = 1
  · rw [(Subtype.ext hx1 : x = ⟨1, Set.mem_insert 1 _⟩), ContinuousAt, hρ_one, tendsto_def]
    intro U hU
    let bad : Set F := (fun i ↦ w (Sum.inl i)) '' {i | α i ∉ U} ∪
      (fun j ↦ w (Sum.inr j)) '' {j | β j ∉ U}
    have hbad_fin : bad.Finite :=
      ((mem_cofinite.mp (hα hU)).image _).union ((mem_cofinite.mp (hβ hU)).image _)
    have h1_not_bad : (1 : F) ∉ bad := by
      rintro (⟨i, -, hi⟩ | ⟨j, -, hj⟩)
      · exact hw_ne (Sum.inl i) hi
      · exact hw_ne (Sum.inr j) hj
    have hVopen : IsOpen (((↑) : ↥(insert (1 : F) (Set.range w)) → F) ⁻¹' badᶜ) :=
      hbad_fin.isClosed.isOpen_compl.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hVopen.mem_nhds h1_not_bad) fun y hy ↦ ?_
    rcases y.2 with hy1 | ⟨z, hz⟩
    · rw [Set.mem_preimage, (Subtype.ext hy1 : y = ⟨1, Set.mem_insert 1 _⟩), hρ_one]
      exact mem_of_mem_nhds hU
    · have hy_eq : y = ⟨w z, Set.mem_insert_of_mem 1 ⟨z, rfl⟩⟩ := Subtype.ext hz.symm
      rw [Set.mem_preimage, hy_eq, hρ_w z]
      cases z with
      | inl i => by_contra hnot; exact hy (Or.inl ⟨i, hnot, hz⟩)
      | inr j => by_contra hnot; exact hy (Or.inr ⟨j, hnot, hz⟩)
  · have _ : DiscreteTopology ↥(Set.range w \ {1}) :=
      Filter.Tendsto.discreteTopology_diff_singleton hconv.tendsto_coe
    let hHomeo := Filter.Tendsto.onePointHomeomorphInsert hconv.tendsto_coe
    have hx_mem : (x : F) ∈ Set.range w \ {1} := ⟨x.2.resolve_left hx1, hx1⟩
    let pt : OnePoint ↥(Set.range w \ {1}) := (⟨(x : F), hx_mem⟩ : ↥(Set.range w \ {1}))
    have hopen_pt : IsOpen ({pt} : Set (OnePoint ↥(Set.range w \ {1}))) :=
      (OnePoint.isOpen_iff_of_notMem (by simp [pt])).mpr (isOpen_discrete _)
    have himg : hHomeo '' ({pt} : Set (OnePoint ↥(Set.range w \ {1}))) = {x} := by
      rw [Set.image_singleton]; congr 1; apply Subtype.ext
      exact congrArg Subtype.val
        (Filter.Tendsto.onePointHomeomorphInsert_apply_coe hconv.tendsto_coe ⟨(x : F), hx_mem⟩)
    have hopen_x : IsOpen ({x} : Set ↥(insert (1 : F) (Set.range w))) :=
      himg ▸ hHomeo.isOpenMap _ hopen_pt
    rw [ContinuousAt, tendsto_def]; intro U hU
    refine Filter.mem_of_superset (hopen_x.mem_nhds rfl) fun y hy ↦ ?_
    rw [Set.mem_preimage, Set.mem_singleton_iff.mp hy]; exact mem_of_mem_nhds hU

omit [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] in
/-- Helper: `Sum.elim (σ ∘ g) f` tends to `1` along `cofinite` when `g` and `f` do. -/
private theorem tendsto_sum_elim_cofinite {ι κ : Type u} (σ : H →ₜ* F)
    {g : ι → H} {f : κ → F}
    (hg : Tendsto g cofinite (𝓝 1)) (hf : Tendsto f cofinite (𝓝 1)) :
    Tendsto (Sum.elim (σ ∘ g) f) cofinite (𝓝 1) := by
  rw [tendsto_def]; intro U hU
  have hσg : Tendsto (σ ∘ g) cofinite (𝓝 1) :=
    (show (1 : F) = σ 1 from (map_one σ).symm) ▸ (σ.continuous.tendsto 1).comp hg
  rw [mem_cofinite]
  refine (((mem_cofinite.mp (hσg hU)).image Sum.inl).union
    ((mem_cofinite.mp (hf hU)).image Sum.inr)).subset fun z hz ↦ ?_
  cases z with
  | inl i => exact Or.inl ⟨i, hz, rfl⟩
  | inr j => exact Or.inr ⟨j, hz, rfl⟩

/-- Core basis-splitting lemma for `σ : H →ₜ* F` from a pro-$p$ group `H` to a free pro-$p$
group `F` whose dual pullback `σ^*` has right inverse `r`: produces converging generating
families `g : ι → H`, `f : κ → F` presenting `F` via `w = Sum.elim (σ ∘ g) f` (with
`f j ∈ ker s` when a retraction `s` with `s^* = r` is supplied). -/
private theorem exists_split_freeProP_presentation (hH : TauCeti.IsProP p H) (hF : IsFreeProP p F)
    (σ : H →ₜ* F)
    (r : TauCeti.continuousZModDual p H →ₗ[ZMod p] TauCeti.continuousZModDual p F)
    (hr : (σ.continuousZModDualMap (n := p)).comp r = LinearMap.id)
    (s_opt : Option { s : F →ₜ* H // s.comp σ = ContinuousMonoidHom.id H ∧
      s.continuousZModDualMap (n := p) = r }) :
    ∃ (ι κ : Type u) (g : ι → H) (f : κ → F),
      Tendsto g cofinite (𝓝 1) ∧
      (Subgroup.closure (Set.range g)).topologicalClosure = ⊤ ∧
      Tendsto f cofinite (𝓝 1) ∧
      (∀ z : ι ⊕ κ, Sum.elim (σ ∘ g) f z ≠ 1) ∧
      Function.Injective (Sum.elim (σ ∘ g) f) ∧
      (∃ eF : TauCeti.freeProPInsertOne p (Set.range (Sum.elim (σ ∘ g) f)) ≃ₜ* F,
        ⇑eF = ⇑(hF.isProP.presentation (Set.range (Sum.elim (σ ∘ g) f)))) ∧
      (∀ s ∈ s_opt, ∀ j : κ, s.1 (f j) = 1) := by
  classical
  obtain ⟨ι, κ, bH, bF, hcoord_inl, hcoord_inr_r⟩ :=
    exists_splitDualBasis (σ.continuousZModDualMap (n := p)) r hr
  obtain ⟨g, hg_tend, hg_gen, hg_coord⟩ :=
    hH.exists_tendsto_cofinite_topologicallyGenerates_coord_eq bH
  obtain ⟨u, hu_tend, -, hu_coord⟩ :=
    hF.isProP.exists_tendsto_cofinite_topologicallyGenerates_coord_eq bF
  let f : κ → F := match s_opt with
    | none => fun j ↦ u (Sum.inr j)
    | some s => fun j ↦ u (Sum.inr j) * (σ (s.1 (u (Sum.inr j))))⁻¹
  have hu_inr_tend : Tendsto (fun j : κ ↦ u (Sum.inr j)) cofinite (𝓝 1) :=
    hu_tend.comp (Function.Injective.tendsto_cofinite Sum.inr_injective)
  have hf_tend : Tendsto f cofinite (𝓝 1) := by
    cases s_opt with
    | none => exact hu_inr_tend
    | some s =>
      rw [show (1 : F) = 1 * (σ (s.1 1))⁻¹ by simp]
      exact hu_inr_tend.mul
        ((σ.continuous.comp s.1.continuous).inv.tendsto 1 |>.comp hu_inr_tend)
  have hf_ker : ∀ s ∈ s_opt, ∀ j : κ, s.1 (f j) = 1 := fun s hs j ↦ by
    cases hopt : s_opt with
    | none => rw [hopt] at hs; cases hs
    | some s' =>
      rw [hopt, Option.mem_some_iff] at hs; rw [← hs]
      have hss : s'.1 (σ (s'.1 (u (Sum.inr j)))) = s'.1 (u (Sum.inr j)) :=
        DFunLike.congr_fun s'.2.1 _
      simp only [f, hopt, map_mul, map_inv, hss, mul_inv_cancel]
  let w : ι ⊕ κ → F := Sum.elim (σ ∘ g) f
  have hw_coord : ∀ (z : ι ⊕ κ) (χ : TauCeti.continuousZModDual p F),
      bF.coord z χ = Multiplicative.toAdd (Additive.toMul χ (w z)) := fun z χ ↦ by
    cases z with
    | inl i =>
      rw [hcoord_inl i χ, hg_coord i (σ.continuousZModDualMap χ),
        ContinuousMonoidHom.toMul_continuousZModDualMap_apply]; rfl
    | inr j =>
      cases hopt : s_opt with
      | none => simpa [w, f, hopt] using hu_coord (Sum.inr j) χ
      | some s =>
        have hcomp_val :
            Multiplicative.toAdd (Additive.toMul χ (σ (s.1 (u (Sum.inr j))))) = 0 := by
          have h1 : Additive.toMul χ (σ (s.1 (u (Sum.inr j)))) =
              Additive.toMul (s.1.continuousZModDualMap (σ.continuousZModDualMap χ))
                (u (Sum.inr j)) := by
            rw [ContinuousMonoidHom.toMul_continuousZModDualMap_apply,
              ContinuousMonoidHom.toMul_continuousZModDualMap_apply]
          rw [h1, s.2.2, ← hu_coord (Sum.inr j) (r (σ.continuousZModDualMap χ))]
          exact hcoord_inr_r j (σ.continuousZModDualMap χ)
        have hmul : Multiplicative.toAdd (Additive.toMul χ (f j)) =
            Multiplicative.toAdd (Additive.toMul χ (u (Sum.inr j))) -
              Multiplicative.toAdd (Additive.toMul χ (σ (s.1 (u (Sum.inr j))))) := by
          simp only [f, hopt, map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]
        change bF.coord (Sum.inr j) χ = Multiplicative.toAdd (Additive.toMul χ (f j))
        rw [hmul, hcomp_val, sub_zero, hu_coord (Sum.inr j) χ]
  have hw_tend : Tendsto w cofinite (𝓝 1) := tendsto_sum_elim_cofinite σ hg_tend hf_tend
  have hw_ne : ∀ z : ι ⊕ κ, w z ≠ 1 := fun z h1 ↦ by
    have hc : bF.coord z (bF z) = 1 := by simp [Module.Basis.coord_apply]
    rw [hw_coord z (bF z), h1, map_one, toAdd_one] at hc; exact zero_ne_one hc
  have hw_inj : Function.Injective w := fun z₁ z₂ heq ↦ by
    by_contra hne
    have h1 : bF.coord z₁ (bF z₁) = 1 := by simp [Module.Basis.coord_apply]
    have h0 : bF.coord z₂ (bF z₁) = 0 := by simp [Module.Basis.coord_apply, hne]
    rw [hw_coord z₁ (bF z₁), heq, ← hw_coord z₂ (bF z₁), h0] at h1; exact zero_ne_one h1
  have hw_gen : (Subgroup.closure (Set.range w)).topologicalClosure = ⊤ := by
    refine hF.isProP.eq_top_of_forall_not_le_openNormalSubgroup_index_eq
      (Subgroup.isClosed_topologicalClosure _) fun U hU hle ↦ ?_
    obtain ⟨φ, hφ⟩ := TauCeti.exists_continuousMonoidHom_ker_eq (p := p) hU
    have hcoord0 : ∀ z, bF.coord z (Additive.ofMul φ) = 0 := fun z ↦ by
      rw [hw_coord z (Additive.ofMul φ), toMul_ofMul]
      have hmem : w z ∈ U.toSubgroup :=
        hle (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨z, rfl⟩))
      rw [← hφ, MonoidHom.mem_ker] at hmem
      have hφz : φ (w z) = 1 := hmem; rw [hφz, toAdd_one]
    have hφ_one : φ = 1 := by
      have h := congrArg Additive.toMul (bF.forall_coord_eq_zero_iff.mp hcoord0)
      rwa [toMul_ofMul, toMul_zero] at h
    have hUtop : U.toSubgroup = ⊤ :=
      hφ ▸ hφ_one ▸ (Subgroup.eq_top_iff' _).mpr fun x ↦ by simp [MonoidHom.mem_ker]
    exact (Fact.out : p.Prime).ne_one (hU.symm.trans (Subgroup.index_eq_one.mpr hUtop))
  have hsurj : Function.Surjective (hF.isProP.presentation (Set.range w)) :=
    (hF.isProP.presentation_surjective_iff _).mpr hw_gen
  have hker : (hF.isProP.presentation (Set.range w)).ker ≤
      TauCeti.proPFrattini p (TauCeti.freeProPInsertOne p (Set.range w)) :=
    (hF.isProP.presentation _).ker_le_proPFrattini_of_forall_exists_comp_eq
      (hF.isProP.exists_comp_presentation_eq hw_tend bF hw_coord)
  have hFreeW : TauCeti.IsProP p (TauCeti.freeProPInsertOne p (Set.range w)) :=
    TauCeti.freeProCPointed.isProP_finiteGroupClassP _ p
  obtain ⟨sec, hsec⟩ := hF.isProjective.exists_continuous_lift hFreeW
    (hF.isProP.presentation (Set.range w)) hsurj (ContinuousMonoidHom.id F)
  have hleft : Function.LeftInverse (hF.isProP.presentation (Set.range w)) sec :=
    fun x ↦ DFunLike.congr_fun hsec x
  let eF := hFreeW.continuousMulEquivOfLeftInverse
    (hF.isProP.presentation (Set.range w)) sec hleft hker
  refine ⟨ι, κ, g, f, hg_tend, hg_gen, hf_tend, hw_ne, hw_inj,
    ⟨eF, funext (hFreeW.continuousMulEquivOfLeftInverse_apply _ _ hleft hker)⟩, hf_ker⟩

/-- **Cohomological criterion for direct factors (dual form).** For a profinite pro-$p$ group `H`,
free pro-$p$ group `F`, and continuous `σ : H →ₜ* F`, `σ` is a semidirect factor iff
`σ.continuousZModDualMap` is surjective. -/
theorem isSemidirectFactor_iff_surjective_continuousZModDualMap
    (hH : TauCeti.IsProP p H) (hF : IsFreeProP p F) (σ : H →ₜ* F) :
    σ.IsSemidirectFactor ↔ Function.Surjective (σ.continuousZModDualMap (n := p)) := by
  classical
  constructor
  · rintro ⟨s, hs⟩ χ
    refine ⟨s.continuousZModDualMap χ, ?_⟩
    have h1 := (LinearMap.congr_fun
      (ContinuousMonoidHom.continuousZModDualMap_comp (n := p) s σ) χ).symm
    rw [hs, ContinuousMonoidHom.continuousZModDualMap_id, LinearMap.id_apply] at h1
    exact h1
  · intro hsurj
    obtain ⟨r, hr⟩ := (σ.continuousZModDualMap (n := p)).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hsurj)
    obtain ⟨ι, κ, g, f, hg_tend, hg_gen, hf_tend, hw_ne, hw_inj, ⟨eF, heF⟩, -⟩ :=
      exists_split_freeProP_presentation hH hF σ r hr none
    let w : ι ⊕ κ → F := Sum.elim (σ ∘ g) f
    obtain ⟨ρ, hρ_cont, hρ_one, hρ_inl, -⟩ :=
      exists_continuous_piecewise_lift (tendsto_sum_elim_cofinite σ hg_tend hf_tend)
        hw_ne hw_inj hg_tend (tendsto_const_nhds (x := (1 : H)))
    let liftρ := TauCeti.freeProCPointed.lift
      (TauCeti.isProC_finiteGroupClassP_iff.mpr hH) ρ hρ_cont hρ_one
    let s : F →ₜ* H := liftρ.comp (ContinuousMonoidHom.toContinuousMonoidHom eF.symm)
    refine ⟨s, ContinuousMonoidHom.ext fun h ↦ ?_⟩
    refine MonoidHom.eqOn_topologicalClosure_closure (s.comp σ).continuous continuous_id ?_
      (hg_gen ▸ Subgroup.mem_top h)
    rintro _ ⟨i, rfl⟩
    have hsymm : eF.symm (σ (g i)) =
        TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _
          ⟨w (Sum.inl i), Set.mem_insert_of_mem 1 ⟨Sum.inl i, rfl⟩⟩ :=
      eF.injective (by
        rw [ContinuousMulEquiv.apply_symm_apply, congrFun heF _, hF.isProP.presentation_of]; rfl)
    change liftρ (eF.symm (σ (g i))) = g i
    rw [hsymm, TauCeti.freeProCPointed.lift_of, hρ_inl]

/-- **Cohomological criterion for direct factors of free pro-$p$ groups.**
For a profinite pro-$p$ group `H`, free pro-$p$ group `F`, and `σ : H →ₜ* F`, `σ` is a direct
(semidirect) factor of `F` iff `TauCeti.cohomFpMap p σ 1 : H¹(F, 𝔽_p) → H¹(H, 𝔽_p)` is
surjective. -/
theorem isSemidirectFactor_iff_surjective_cohomFpMap_one
    (hH : TauCeti.IsProP p H) (hF : IsFreeProP p F) (σ : H →ₜ* F) :
    σ.IsSemidirectFactor ↔ Function.Surjective (TauCeti.cohomFpMap p σ 1) := by
  rw [isSemidirectFactor_iff_surjective_continuousZModDualMap hH hF σ]
  let eH := TauCeti.cohomFpLinearEquivContinuousZModDual p H
  let eF := TauCeti.cohomFpLinearEquivContinuousZModDual p F
  have hcomm := TauCeti.cohomFpLinearEquivContinuousZModDual_cohomFpMap p σ
  refine ⟨fun hsurj y ↦ ?_, fun hsurj v ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hsurj (eH y)
    refine ⟨eF.symm w, eH.injective ?_⟩
    have hc : eH (TauCeti.cohomFpMap p σ 1 (eF.symm w)) =
        σ.continuousZModDualMap (eF (eF.symm w)) := hcomm (eF.symm w)
    rw [LinearEquiv.apply_symm_apply] at hc; exact hc.trans hw
  · obtain ⟨x, hx⟩ := hsurj (eH.symm v)
    refine ⟨eF x, ?_⟩
    have hc : eH (TauCeti.cohomFpMap p σ 1 x) = σ.continuousZModDualMap (eF x) := hcomm x
    rw [hx, LinearEquiv.apply_symm_apply] at hc; exact hc.symm

/-- If `σ : H →ₜ* F` from a pro-$p$ group `H` to a free pro-$p$ group `F` induces a surjection
`H¹(F, 𝔽_p) → H¹(H, 𝔽_p)`, then `H` is free pro-$p$. -/
theorem IsFreeProP.of_surjective_cohomFpMap_one (hH : TauCeti.IsProP p H) (hF : IsFreeProP p F)
    (σ : H →ₜ* F) (hsurj : Function.Surjective (TauCeti.cohomFpMap p σ 1)) :
    IsFreeProP p H := by
  have hsf := (isSemidirectFactor_iff_surjective_cohomFpMap_one hH hF σ).mpr hsurj
  exact (hF.closedSubgroup hsf.isClosed_range).of_equiv hsf.continuousMulEquivRange.symm

/-- **Free pro-$p$ supplement (unbundled universal form).**
For a free pro-$p$ group `F` and `τ : H →ₜ* F`, `s : F →ₜ* H` with `s.comp τ = id H`, there is
a closed subgroup `N ≤ s.ker` realizing `F` as the binary free pro-$p$ product `H *_p N`. -/
theorem exists_freeProPSupplement (hF : IsFreeProP p F) {τ : H →ₜ* F} {s : F →ₜ* H}
    (hs : s.comp τ = ContinuousMonoidHom.id H) :
    ∃ (N : Subgroup F), IsClosed (N : Set F) ∧ N ≤ s.toMonoidHom.ker ∧
      ∀ (P : Type u) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
        [TotallyDisconnectedSpace P],
        TauCeti.IsProP p P → ∀ (α : H →ₜ* P) (β : N →ₜ* P),
          ∃! φ : F →ₜ* P,
            φ.comp τ = α ∧ φ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype N) = β := by
  classical
  have hsf : τ.IsSemidirectFactor := ⟨s, hs⟩
  have hH_free : IsFreeProP p H :=
    (hF.closedSubgroup hsf.isClosed_range).of_equiv hsf.continuousMulEquivRange.symm
  have hr : (τ.continuousZModDualMap (n := p)).comp (s.continuousZModDualMap (n := p)) =
      LinearMap.id := by
    rw [← ContinuousMonoidHom.continuousZModDualMap_comp, hs,
      ContinuousMonoidHom.continuousZModDualMap_id]
  obtain ⟨ι, κ, g, f, hg_tend, hg_gen, hf_tend, hw_ne, hw_inj, ⟨eF, heF⟩, hf_ker⟩ :=
    exists_split_freeProP_presentation hH_free.isProP hF τ (s.continuousZModDualMap (n := p)) hr
      (some ⟨s, hs, rfl⟩)
  let w : ι ⊕ κ → F := Sum.elim (τ ∘ g) f
  let N : Subgroup F := (Subgroup.closure (Set.range f)).topologicalClosure
  have hN_closed : IsClosed (N : Set F) := Subgroup.isClosed_topologicalClosure _
  have hN_le_ker : N ≤ s.toMonoidHom.ker :=
    Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr
      (by rintro _ ⟨j, rfl⟩; exact hf_ker ⟨s, hs, rfl⟩ rfl j)) s.isClosed_ker
  let fSub : κ → N := fun j ↦
    ⟨f j, Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, rfl⟩)⟩
  have hf_sub_gen : (Subgroup.closure (Set.range fSub)).topologicalClosure = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have _ : CompactSpace N := isCompact_iff_compactSpace.mp hN_closed.isCompact
    have himg_cl : IsClosed
        ((((Subgroup.closure (Set.range fSub)).topologicalClosure).map N.subtype : Subgroup F) :
          Set F) :=
      ((Subgroup.isClosed_topologicalClosure _).isCompact.image continuous_subtype_val).isClosed
    have hsub : N ≤ ((Subgroup.closure (Set.range fSub)).topologicalClosure).map N.subtype :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr (by
        rintro _ ⟨j, rfl⟩
        exact ⟨fSub j, Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨j, rfl⟩),
          rfl⟩)) himg_cl
    obtain ⟨y, hy, hyx⟩ := hsub x.2; exact (Subtype.ext hyx : y = x) ▸ hy
  refine ⟨N, hN_closed, hN_le_ker, fun P _ _ _ _ _ hP α β ↦ ?_⟩
  have hα_tend : Tendsto (fun i : ι ↦ α (g i)) cofinite (𝓝 1) :=
    (show (1 : P) = α 1 from (map_one α).symm) ▸ (α.continuous.tendsto 1).comp hg_tend
  have hβ_tend : Tendsto (fun j : κ ↦ β (fSub j)) cofinite (𝓝 1) :=
    (show (1 : P) = β 1 from (map_one β).symm) ▸
      (β.continuous.tendsto 1).comp (tendsto_subtype_rng.mpr hf_tend)
  obtain ⟨ρ, hρ_cont, hρ_one, hρ_inl, hρ_inr⟩ :=
    exists_continuous_piecewise_lift (tendsto_sum_elim_cofinite τ hg_tend hf_tend)
      hw_ne hw_inj hα_tend hβ_tend
  let liftρ := TauCeti.freeProCPointed.lift
    (TauCeti.isProC_finiteGroupClassP_iff.mpr hP) ρ hρ_cont hρ_one
  let φ : F →ₜ* P := liftρ.comp (ContinuousMonoidHom.toContinuousMonoidHom eF.symm)
  have heF_symm_w : ∀ z : ι ⊕ κ,
      eF.symm (w z) = TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _
        ⟨w z, Set.mem_insert_of_mem 1 ⟨z, rfl⟩⟩ := fun z ↦
    eF.injective (by
      rw [ContinuousMulEquiv.apply_symm_apply, congrFun heF _, hF.isProP.presentation_of])
  have hφ_tau : φ.comp τ = α := by
    ext h
    refine MonoidHom.eqOn_topologicalClosure_closure (φ.comp τ).continuous α.continuous ?_
      (hg_gen ▸ Subgroup.mem_top h)
    rintro _ ⟨i, rfl⟩
    change liftρ (eF.symm (w (Sum.inl i))) = α (g i)
    rw [heF_symm_w (Sum.inl i), TauCeti.freeProCPointed.lift_of, hρ_inl]
  have hφ_N : φ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype N) = β := by
    ext n
    let subN := TauCeti.ContinuousMonoidHom.subgroupSubtype N
    refine MonoidHom.eqOn_topologicalClosure_closure (φ.comp subN).continuous β.continuous ?_
      (hf_sub_gen ▸ Subgroup.mem_top n)
    rintro _ ⟨j, rfl⟩
    change liftρ (eF.symm (w (Sum.inr j))) = β (fSub j)
    rw [heF_symm_w (Sum.inr j), TauCeti.freeProCPointed.lift_of, hρ_inr]
  refine ⟨φ, ⟨hφ_tau, hφ_N⟩, fun ψ ⟨hψ_tau, hψ_N⟩ ↦ ?_⟩
  let eFHom := ContinuousMonoidHom.toContinuousMonoidHom eF
  have hcomp_eq : ψ.comp eFHom = φ.comp eFHom := by
    apply TauCeti.freeProCPointed.hom_ext; intro x
    have heFx : eF (TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ x) = x.1 := by
      rw [congrFun heF _, hF.isProP.presentation_of]
    change ψ (eF (TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ x)) =
      φ (eF (TauCeti.freeProCPointed.of (TauCeti.finiteGroupClassP.{u} p) _ x))
    rw [heFx]
    rcases x.2 with hx1 | ⟨z, hz⟩
    · rw [hx1, map_one, map_one]
    · rw [← hz]
      cases z with
      | inl i =>
        exact (DFunLike.congr_fun hψ_tau (g i)).trans (DFunLike.congr_fun hφ_tau (g i)).symm
      | inr j =>
        exact (DFunLike.congr_fun hψ_N (fSub j)).trans (DFunLike.congr_fun hφ_N (fSub j)).symm
  ext y
  have h : ψ (eF (eF.symm y)) = φ (eF (eF.symm y)) := DFunLike.congr_fun hcomp_eq (eF.symm y)
  simpa only [ContinuousMulEquiv.apply_symm_apply] using h

/-- **Free pro-$p$ supplement for a direct factor subgroup.** -/
theorem exists_freeProPSupplement_subgroup (hF : IsFreeProP p F) {K : Subgroup F}
    (hK : K.IsSemidirectFactor) :
    ∃ (N : Subgroup F), IsClosed (N : Set F) ∧
      ∀ (P : Type u) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
        [TotallyDisconnectedSpace P],
        TauCeti.IsProP p P → ∀ (α : K →ₜ* P) (β : N →ₜ* P),
          ∃! φ : F →ₜ* P,
            φ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype K) = α ∧
            φ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype N) = β := by
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isClosed.isCompact
  obtain ⟨s, hs⟩ := hK
  obtain ⟨N, hN_closed, -, huniv⟩ := exists_freeProPSupplement hF hs
  exact ⟨N, hN_closed, huniv⟩

/-- **Bundled `ProfiniteGrp` free pro-$p$ supplement**: a direct factor `τ : H ⟶ F` of a
free pro-$p$ group admits a closed supplement `N` realizing `F` as `H *^p N`. -/
theorem exists_isBinaryFreeProCProduct_supplement {H F : ProfiniteGrp.{u}}
    (hF : IsFreeProP p F) {τ : H ⟶ F} (hτ : τ.hom.IsSemidirectFactor) :
    ∃ (N : ClosedSubgroup F),
      IsBinaryFreeProCProduct (fun G : FiniteGrp.{u} ↦ IsPGroup p G)
        H (ProfiniteGrp.ofClosedSubgroup N) F τ
        (ProfiniteGrp.ofHom (X := ProfiniteGrp.ofClosedSubgroup N) (Y := F)
          (TauCeti.ContinuousMonoidHom.subgroupSubtype N.toSubgroup)) := by
  obtain ⟨s, hs⟩ := hτ
  obtain ⟨N, hN_closed, -, huniv⟩ := exists_freeProPSupplement hF hs
  refine ⟨⟨N, hN_closed⟩, fun U ↦ TauCeti.isProP_iff.mp hF.isProP U,
    fun P hP f₁ f₂ ↦ ?_⟩
  obtain ⟨φ, ⟨hφ1, hφ2⟩, huniq⟩ :=
    huniv P (TauCeti.isProP_iff.mpr fun U ↦ hP U) f₁.hom f₂.hom
  refine ⟨ProfiniteGrp.ofHom φ,
    ⟨by ext h; exact DFunLike.congr_fun hφ1 h, by ext n; exact DFunLike.congr_fun hφ2 n⟩,
    fun ψ ⟨hψ1, hψ2⟩ ↦ ?_⟩
  have heq : ψ.hom = φ := huniq ψ.hom
    ⟨ContinuousMonoidHom.ext fun h ↦ CategoryTheory.congr_fun hψ1 h,
     ContinuousMonoidHom.ext fun n ↦ CategoryTheory.congr_fun hψ2 n⟩
  ext y; exact DFunLike.congr_fun heq y

end DirectFactor

end ProfiniteGrp

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

namespace ContinuousMonoidHom

/-- Positive witness: `inl : ℤ/2ℤ →ₜ* ℤ/2ℤ × ℤ/2ℤ` is a semidirect factor. -/
theorem isSemidirectFactor_inl_zmodTwo :
    (ContinuousMonoidHom.inl (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 2))).IsSemidirectFactor :=
  ⟨ContinuousMonoidHom.fst _ _, ContinuousMonoidHom.ext fun _ ↦ rfl⟩

/-- The canonical closed embedding `2ℤ/4ℤ ↪ ℤ/4ℤ` (`Multiplicative (ZMod 2) →ₜ*
Multiplicative (ZMod 4)`). -/
def zmodTwoToZModFour : Multiplicative (ZMod 2) →ₜ* Multiplicative (ZMod 4) where
  toMonoidHom := MonoidHom.mk'
    (fun x ↦ Multiplicative.ofAdd (2 * ZMod.cast (Multiplicative.toAdd x) : ZMod 4))
    (fun x y ↦ Multiplicative.toAdd.injective (by fin_cases x <;> fin_cases y <;> decide))
  continuous_toFun := continuous_of_discreteTopology

@[simp] theorem zmodTwoToZModFour_apply (x : Multiplicative (ZMod 2)) :
    zmodTwoToZModFour x =
      Multiplicative.ofAdd (2 * ZMod.cast (Multiplicative.toAdd x) : ZMod 4) := rfl

/-- `zmodTwoToZModFour` is injective (hence a closed embedding with closed range). -/
theorem zmodTwoToZModFour_injective : Function.Injective zmodTwoToZModFour := fun x y h ↦ by
  have h' := congrArg Multiplicative.toAdd h
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h' (by decide)

/-- Negative witness: `2ℤ/4ℤ ↪ ℤ/4ℤ` is injective with closed range yet not a semidirect
factor. -/
theorem not_isSemidirectFactor_zmodTwo_zmodFour : ¬ zmodTwoToZModFour.IsSemidirectFactor := by
  rintro ⟨σ, hσ⟩
  have h1 : σ (zmodTwoToZModFour (Multiplicative.ofAdd (1 : ZMod 2))) =
      Multiplicative.ofAdd (1 : ZMod 2) := DFunLike.congr_fun hσ _
  have h2 : zmodTwoToZModFour (Multiplicative.ofAdd (1 : ZMod 2)) =
      Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd (1 : ZMod 4) :=
    Multiplicative.toAdd.injective (by decide)
  rw [h2, map_mul] at h1
  have hsq : ∀ y : Multiplicative (ZMod 2), y * y = 1 := fun y ↦ by fin_cases y <;> decide
  rw [hsq] at h1
  exact (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2)) h1

end ContinuousMonoidHom

namespace ProfiniteGrp

/-- Positive witness: `Multiplicative ℤ_[p]` is a free pro-$p$ group. -/
theorem isFreeProP_padicInt (p : ℕ) [Fact p.Prime] : IsFreeProP p (Multiplicative ℤ_[p]) :=
  (isFreeProP_freeProP (p := p) PUnit.{1}).of_equiv (TauCeti.freeProP.equivPadicInt p PUnit.{1})

/-- Negative witness: for every prime `p`, the nontrivial finite cyclic group
`Multiplicative (ZMod p)` is not a free pro-$p$ group. -/
theorem not_isFreeProP_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsFreeProP p (Multiplicative (ZMod p)) := by
  intro hfree
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.out.ne_zero⟩
  have hproP_sq : TauCeti.IsProP p (Multiplicative (ZMod (p ^ 2))) :=
    (IsPGroup.iff_card.mpr ⟨2, by simp [Nat.card_eq_fintype_card, ZMod.card]⟩).isProP
  let cSq : ZMod (p ^ 2) →+* ZMod p :=
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let α : Multiplicative (ZMod (p ^ 2)) →ₜ* Multiplicative (ZMod p) :=
    ⟨cSq.toAddMonoidHom.toMultiplicative, continuous_of_discreteTopology⟩
  have hα_surj : Function.Surjective α := fun y ↦ by
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective cSq (Multiplicative.toAdd y)
    exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective (by simpa [α] using hx)⟩
  obtain ⟨φ, hφ⟩ := (hfree.isProjective.{0, 0}).exists_continuous_lift hproP_sq α hα_surj
    (ContinuousMonoidHom.id (Multiplicative (ZMod p)))
  let g : Multiplicative (ZMod p) := Multiplicative.ofAdd (1 : ZMod p)
  have hpow : g ^ p = 1 := Multiplicative.toAdd.injective (by simp [g, nsmul_eq_mul])
  let a : ZMod (p ^ 2) := Multiplicative.toAdd (φ g)
  have ha_mul : (p : ZMod (p ^ 2)) * a = 0 := by
    have hφ_pow : (φ g) ^ p = 1 := by rw [← map_pow, hpow, map_one]
    simpa [a, nsmul_eq_mul] using congrArg Multiplicative.toAdd hφ_pow
  have ha_cast : cSq a = 1 := by
    simpa [α, a, g] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hφ g)
  have h1 : p ^ 2 ∣ p * a.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using ha_mul
  have hp_dvd_a : p ∣ a.val :=
    (Nat.mul_dvd_mul_iff_left hp.out.pos).mp (by simpa only [sq] using h1)
  have hzero : cSq a = 0 := by
    have hnat : cSq (a.val : ZMod (p ^ 2)) = (a.val : ZMod p) := map_natCast cSq a.val
    rw [ZMod.natCast_zmod_val] at hnat
    exact hnat.trans ((ZMod.natCast_eq_zero_iff a.val p).mpr hp_dvd_a)
  exact zero_ne_one (hzero.symm.trans ha_cast)

end ProfiniteGrp

