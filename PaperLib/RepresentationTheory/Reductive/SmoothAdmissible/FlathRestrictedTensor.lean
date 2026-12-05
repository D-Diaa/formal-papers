/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Restricted Tensor Products and Binary Factorization of Admissible Representations
Compact-open boxes in restricted direct products, Schur's lemma, binary factorization on
`G₁ × G₂`, restricted tensor products `⨂'_v π_v`, and finite-product representations
(Flath, PSPM 33.1, 1979, 179--183; Bump, CSAM 55, 1997, §3.3).
-/

public section
noncomputable section
open Filter Topology TensorProduct Finset
open Representation (invariants smoothAverage smoothAverage_mem_invariants
  smoothAverage_eq_self_of_mem IntertwiningMap isSmooth_iff isAdmissible_iff isSmooth_trivial
  externalTensor_apply_tmul exists_compact_openSubgroup_subset asAlgebraHom_single
  asModuleEquiv_symm_map_rho asModuleEquiv_map_smul isSmooth_iff_smoothSubmodule_eq_top
  mem_smoothSubmodule_iff mem_smoothSubmodule_iff_exists_compact_openSubgroup
  irreducible_iff_isSimpleModule_asModule ρ_apply_smoothAverage isIrreducible_trivial_self)
open Subrepresentation (toSubmodule_injective toSubmodule_top toSubmodule_bot)
open PiTensorProduct (tprod map_tprod reindex_tprod subsingletonEquiv
  subsingletonEquiv_apply_tprod tmulEquivDep tmulEquivDep_symm_apply isEmptyEquiv induction_on)
open TensorProduct (lid rid inductionOn comm assoc)
open TauCeti (awayDecomposition awayDecomposition_fst awayDecomposition_snd
  awayDecomposition_symm_apply_of_mem awayDecomposition_symm_apply_of_notMem tmul_ne_zero
  tensor_eq_zero_of_forall_rTensor_eq_zero continuous_awayDecomposition
  continuous_awayDecomposition_symm)
open Submodule (span span_induction subset_span eq_top_of_finrank_eq mem_span_singleton
  map_subtype_le exists_mem_ne_zero_of_ne_bot finrank_lt_finrank_of_lt span_le)
open Module (finrank finrank_pos finrank_self finrank_tensorProduct nontrivial_of_finrank_pos
  nontrivial_of_finrank_eq_succ)
open Module.Projective (exists_dual_eq_one)
open LinearMap (comp_apply id_apply flip_apply codRestrict_apply rTensor_add rTensor_smul
  ker_eq_bot)
open scoped RestrictedProduct MonoidAlgebra
namespace PaperLib.SmoothAdmissible

local infixl:70 " ⊠ " => Representation.externalTensor

section CoreHelpers
variable {k G H V W : Type*}
section RingCore
variable [CommRing k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
private abbrev iSub (ρ : Representation k G V) (U : OpenSubgroup G) :=
  invariants (ρ.comp U.toSubgroup.subtype)

private theorem memInv {ρ : Representation k G V} {U : OpenSubgroup G} {v : V}
    (hv : v ∈ iSub ρ U) {u : G} (hu : u ∈ U) : ρ u v = v := hv ⟨u, hu⟩
end RingCore
section SemiringCore
variable [Semiring k] [Group G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
private theorem mRho {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) (g : G) (v : V) : f (ρ g v) = σ g (f v) :=
  IntertwiningMap.isIntertwining ρ σ f g v

private theorem eRho {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (g : G) (v : V) : e (ρ g v) = σ g (e v) :=
  IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v
end SemiringCore
private theorem eInl {G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Group G₁] [Group G₂]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂] (ρ₁ : Representation k G₁ V₁)
    (ρ₂ : Representation k G₂ V₂) (g₁ : G₁) : (ρ₁ ⊠ ρ₂) (g₁, 1) = (ρ₁ g₁).rTensor V₂ :=
  TensorProduct.ext' fun _ _ ↦ by simp
variable [Field k] [AddCommGroup V] [Module k V]
private theorem irrEq [Group G] [Group H] {ρ : Representation k G V} (h : ρ.IsIrreducible)
    (φ : H ≃* G) : Representation.IsIrreducible (ρ.comp φ.toMonoidHom) :=
  have := h.nontrivial; ⟨fun P ↦ (h.eq_bot_or_eq_top ⟨P.toSubmodule, fun g x hx ↦ by
    simpa using P.apply_mem_toSubmodule (φ.symm g) hx⟩).imp
    (toSubmodule_injective <| congrArg (·.toSubmodule) ·)
    (toSubmodule_injective <| congrArg (·.toSubmodule) ·)⟩

private theorem irrAll [Group G] {ρ : Representation k G V} (hirr : ρ.IsIrreducible)
    {P : Submodule k V} {v : V} (hv : v ≠ 0) (hG : ∀ g : G, ρ g v ∈ P) (w : V) : w ∈ P := by
  have := (irreducible_iff_isSimpleModule_asModule ρ).mp hirr
  obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective k[G]
    (show ρ.asModuleEquiv.symm v ≠ 0 from fun h ↦ hv (by simpa using congrArg ρ.asModuleEquiv h))
    (ρ.asModuleEquiv.symm w)
  have hm : ∀ s : k[G], ρ.asAlgebraHom s v ∈ P := fun s ↦ by
    induction s using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ a b => rw [map_add, LinearMap.add_apply]; exact add_mem a b
    | single g c => rw [asAlgebraHom_single]; exact P.smul_mem c (hG g)
  exact (by simpa [LinearMap.toSpanSingleton_apply] using congrArg ρ.asModuleEquiv hr :
    ρ.asAlgebraHom r v = w) ▸ hm r

private theorem lidR {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (α : Module.Dual k A) (f : Module.End k B) (t : A ⊗[k] B) :
    lid k B (α.rTensor B (f.lTensor A t)) = f (lid k B (α.rTensor B t)) := by
  induction t using inductionOn with | tmul _ _ => simp | add _ _ a b => simp [a, b]

private theorem tProj {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {M : Submodule k B} (p : B →ₗ[k] M) (hp : ∀ x ∈ M, (p x : B) = x) {z : A ⊗[k] B}
    (hz : ∀ α : Module.Dual k A, lid k B (α.rTensor B z) ∈ M) : (M.subtype ∘ₗ p).lTensor A z = z :=
  sub_eq_zero.mp <| tensor_eq_zero_of_forall_rTensor_eq_zero (fun f : Module.Dual k A ↦ f)
    (fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff k v).1 hv) _ fun α ↦ (lid k B).injective <| by
      rw [map_zero, map_sub, map_sub, lidR, comp_apply, Submodule.coe_subtype, hp _ (hz α),
        sub_self]
end CoreHelpers

/-! ### Section 1: Restricted direct products and compact-open boxes -/
section RestrictedGroupTopology
universe u v
variable {ι : Type u} (G : ι → Type v) [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
/-- The restricted direct product `Πʳ v, [G v, K v]` relative to open subgroups `K v`. -/
abbrev RestrictedGroup (K : ∀ v, OpenSubgroup (G v)) : Type (max u v) :=
  TauCeti.RestrictedProductGroup fun v ↦ (K v).toSubgroup
variable {G} (K : ∀ v, OpenSubgroup (G v))
private abbrev RGA (S : Finset ι) := RestrictedGroup (fun v : {v // v ∉ S} ↦ G v.1) (fun v ↦ K v.1)

/-- Open subgroup box in `RestrictedGroup G K`: `g v ∈ U v` on `S` and `g v ∈ K v` off `S`. -/
def openSubgroupBox (S : Finset ι) (U : ∀ v : S, OpenSubgroup (G v)) :
    OpenSubgroup (RestrictedGroup G K) := by
  classical
  exact ⟨TauCeti.integralSubgroupOf (fun v ↦ (K v).toSubgroup)
    (fun v ↦ if hv : v ∈ S then (U ⟨v, hv⟩).toSubgroup else K v),
    TauCeti.isOpen_integralSubgroupOf_of_eventually_le _ _ (fun v ↦ by
      by_cases hv : v ∈ S <;> simp [hv, (K v).isOpen, OpenSubgroup.isOpen])
      ((eventually_cofinite.mpr (by simp)).mono fun v (hv : v ∉ S) ↦ by simp [hv])⟩

/-- Membership criterion for `openSubgroupBox`. -/
@[simp] theorem mem_openSubgroupBox {K : ∀ v, OpenSubgroup (G v)} {S : Finset ι}
    {U : ∀ v : S, OpenSubgroup (G v)} {x : RestrictedGroup G K} :
    x ∈ openSubgroupBox K S U ↔ (∀ v : S, x v.1 ∈ U v) ∧ (∀ v, v ∉ S → x v ∈ K v) := by
  classical
  rw [show x ∈ openSubgroupBox K S U ↔ ∀ v, x v ∈ if hv : v ∈ S then (U ⟨v, hv⟩).toSubgroup else
    (K v).toSubgroup from by unfold openSubgroupBox; exact TauCeti.mem_integralSubgroupOf _ _ x]
  exact ⟨fun h ↦ ⟨fun v ↦ by simpa [v.2] using h v.1, fun v hv ↦ by simpa [hv] using h v⟩,
    fun ⟨h1, h2⟩ v ↦ by by_cases hv : v ∈ S <;> [simpa [hv] using h1 ⟨v, hv⟩;
      simpa [hv] using h2 v hv]⟩

/-- `openSubgroupBox K S U` is compact when every `U v` and `K v` is compact. -/
theorem isCompact_openSubgroupBox {K : ∀ v, OpenSubgroup (G v)}
    (hK : ∀ v, IsCompact (K v : Set (G v))) {S : Finset ι} {U : ∀ v : S, OpenSubgroup (G v)}
    (hU : ∀ v : S, IsCompact (U v : Set (G v))) :
    IsCompact (openSubgroupBox K S U : Set (RestrictedGroup G K)) := by
  classical
  exact TauCeti.isCompact_integralSubgroupOf_of_eventually_le (fun v ↦ (K v).toSubgroup) _
    (fun v ↦ by by_cases hv : v ∈ S <;> [simpa [hv] using hU ⟨v, hv⟩; simpa [hv] using hK v])
    ((eventually_cofinite.mpr (by simp)).mono fun v (hv : v ∉ S) ↦ by simp [hv])

/-- Every neighborhood of `1` in `RestrictedGroup G K` contains a compact `openSubgroupBox`. -/
theorem exists_openSubgroupBox_subset [∀ v, NonarchimedeanGroup (G v)]
    [∀ v, LocallyCompactSpace (G v)] {Ω : Set (RestrictedGroup G K)}
    (hΩ : Ω ∈ 𝓝 (1 : RestrictedGroup G K)) :
    ∃ (S : Finset ι) (U : ∀ v : S, OpenSubgroup (G v)),
      (∀ v : S, IsCompact (U v : Set (G v)) ∧ U v ≤ K v.1) ∧
      (openSubgroupBox K S U : Set (RestrictedGroup G K)) ⊆ Ω := by
  classical
  obtain ⟨W, hWs, hWo, h1W⟩ := mem_nhds_iff.mp hΩ
  obtain ⟨C, h1C, hCo, hCK, hCs⟩ := RestrictedProduct.exists_open_box_subset_of_isOpen
    (Eventually.of_forall fun v ↦ (K v).isOpen) h1W hWo
  let S := (eventually_cofinite.mp hCK).toFinset
  choose U hUc hUle hUs using fun v : S ↦ (by
    obtain ⟨U, hc, hs⟩ := exists_compact_openSubgroup_subset
      (((hCo v.1).inter (K v.1).isOpen).mem_nhds ⟨h1C v.1, (K v.1).one_mem⟩)
    exact ⟨U, hc, fun _ hx ↦ (hs hx).2, fun _ hx ↦ (hs hx).1⟩ :
      ∃ U : OpenSubgroup (G v.1), IsCompact (U : Set (G v.1)) ∧ U ≤ K v.1 ∧ (U : Set _) ⊆ C v.1)
  refine ⟨S, U, fun v ↦ ⟨hUc v, hUle v⟩, fun x hx ↦ hWs <| hCs <| RestrictedProduct.mem_box.mpr
    fun v ↦ ?_⟩; rw [SetLike.mem_coe, mem_openSubgroupBox] at hx
  exact if hv : v ∈ S then hUs ⟨v, hv⟩ (hx.1 ⟨v, hv⟩) else (by_contra fun hn ↦ hv
    ((eventually_cofinite.mp hCK).mem_toFinset.mpr hn) : C v = ((K v).toSubgroup : Set _)).symm ▸
    hx.2 v hv

/-- The restricted direct product of locally compact nonarchimedean groups is nonarchimedean. -/
theorem nonarchimedeanGroup_restrictedGroup [∀ v, NonarchimedeanGroup (G v)]
    [∀ v, LocallyCompactSpace (G v)] : NonarchimedeanGroup (RestrictedGroup G K) :=
  have : Fact (∀ v, IsOpen ((K v).toSubgroup : Set (G v))) := ⟨fun v ↦ (K v).isOpen⟩
  ⟨fun _ hΩ ↦ let ⟨_, _, _, hs⟩ := exists_openSubgroupBox_subset K hΩ; ⟨_, hs⟩⟩
end RestrictedGroupTopology

/-! ### Section 2: Schur's lemma and invariants of external tensor products -/
/-- The external tensor product of smooth representations of `G₁` and `G₂` is smooth. -/
theorem isSmooth_externalTensor {k G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Group G₁] [Group G₂]
    [TopologicalSpace G₁] [TopologicalSpace G₂] [AddCommMonoid V₁] [Module k V₁]
    [AddCommMonoid V₂] [Module k V₂] {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hρ₁ : ρ₁.IsSmooth) (hρ₂ : ρ₂.IsSmooth) : (ρ₁ ⊠ ρ₂).IsSmooth := by
  rw [isSmooth_iff_smoothSubmodule_eq_top, eq_top_iff]; intro z _
  induction z using inductionOn with
  | tmul v₁ v₂ =>
    obtain ⟨U₁, h₁⟩ := isSmooth_iff.mp hρ₁ v₁; obtain ⟨U₂, h₂⟩ := isSmooth_iff.mp hρ₂ v₂
    exact ⟨U₁.prod U₂, fun g hg ↦ by simp [h₁ g.1 hg.1, h₂ g.2 hg.2]⟩
  | add _ _ a b => exact add_mem (a trivial) (b trivial)

section SchurAndInvariants
variable {k G G₁ G₂ V V₁ V₂ : Type*} [Field k] [Group G] [Group G₁] [Group G₂]
  [AddCommGroup V] [Module k V] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂] [Module k V₂]
/-- **Schur's lemma**: every intertwining endomorphism of an irred. admissible rep is scalar. -/
theorem admissible_schur_lemma [IsAlgClosed k] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] {ρ : Representation k G V} (hadm : ρ.IsAdmissible)
    (hirr : ρ.IsIrreducible) (f : IntertwiningMap ρ ρ) : ∃ c : k, ∀ v : V, f v = c • v := by
  have := hirr.nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨U, hUc, hv₀U⟩ := (mem_smoothSubmodule_iff_exists_compact_openSubgroup ρ v₀).mp
    (mem_smoothSubmodule_iff.mpr (isSmooth_iff.mp hadm.isSmooth v₀))
  have := hadm.finite_invariants U hUc
  have : Nontrivial (iSub ρ U) := ⟨⟨⟨v₀, hv₀U⟩, 0, fun h ↦ hv₀ (congrArg Subtype.val h)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((f.toLinearMap.comp (iSub ρ U).subtype
    ).codRestrict _ fun w u ↦ by change ρ u.1 (f w.1) = f w.1; rw [← mRho f, memInv w.2 u.2])
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  exact ⟨c, fun v ↦ sub_eq_zero.mp (congrArg (fun φ : IntertwiningMap ρ ρ ↦ φ v) <|
    (hirr.injective_or_eq_zero (f - c • IntertwiningMap.id ρ)).resolve_left fun hinj ↦ hw.2 <|
      Subtype.ext (hinj <| (sub_eq_zero.mpr (congrArg Subtype.val hw.apply_eq_smul) :
        (f - c • IntertwiningMap.id ρ) w.1 = 0).trans (map_zero _).symm))⟩

private theorem pCm (ρ : Representation k (G₁ × G₂) V) (g₁ : G₁) (g₂ : G₂) (v : V) :
    ρ (1, g₂) (ρ (g₁, 1) v) = ρ (g₁, 1) (ρ (1, g₂) v) ∧ ρ (g₁, g₂) v = ρ (g₁, 1) (ρ (1, g₂) v) :=
  ⟨by rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; simp,
   by rw [show ((g₁, g₂) : G₁ × G₂) = (g₁, 1) * (1, g₂) by simp, map_mul, mul_apply_eq_comp]⟩
variable [TopologicalSpace G] [TopologicalSpace G₁] [TopologicalSpace G₂]
private theorem smC {ρ : Representation k G V} (hρ : ρ.IsSmooth) (φ : G₁ →* G)
    (hφ : Continuous φ) : Representation.IsSmooth (ρ.comp φ) :=
  isSmooth_iff.mpr fun v ↦ let ⟨U, hU⟩ := isSmooth_iff.mp hρ v; ⟨U.comap φ hφ, fun _ hh ↦ hU _ hh⟩

private def invE {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂} {φ : G₁ ≃* G₂}
    (e : ρ₁.Equiv (ρ₂.comp φ.toMonoidHom)) {U₁ : OpenSubgroup G₁} {U₂ : OpenSubgroup G₂}
    (hU : ∀ g, g ∈ U₁ ↔ φ g ∈ U₂) : iSub ρ₁ U₁ ≃ₗ[k] iSub ρ₂ U₂ :=
  LinearEquiv.ofLinearMap ((e.toLinearEquiv.toLinearMap.comp (iSub ρ₁ U₁).subtype).codRestrict _
    fun w ⟨p, hp⟩ ↦ by
      have hc := eRho e (φ.symm p) w.1; rw [memInv w.2 ((hU _).mpr (by simpa))] at hc
      change ρ₂ p (e w.1) = e w.1; simpa [φ.apply_symm_apply] using hc.symm)
    ((e.symm.toLinearEquiv.toLinearMap.comp (iSub ρ₂ U₂).subtype).codRestrict _ fun w ⟨g, hg⟩ ↦
      e.injective <| by change e (ρ₁ g (e.symm w.1)) = e (e.symm w.1)
                        rw [eRho e g, e.apply_symm_apply]; exact memInv w.2 ((hU g).mp hg))
    (LinearMap.ext fun _ ↦ Subtype.ext (e.apply_symm_apply _))
    (LinearMap.ext fun _ ↦ Subtype.ext (e.symm_apply_apply _))

/-- Canonical linear equivalence `(V₁^{U₁}) ⊗ (V₂^{U₂}) ≃ₗ (V₁ ⊗ V₂)^{U₁ × U₂}`. -/
def externalTensorInvariantsEquiv (ρ₁ : Representation k G₁ V₁) (ρ₂ : Representation k G₂ V₂)
    (U₁ : OpenSubgroup G₁) (U₂ : OpenSubgroup G₂) :
    invariants (ρ₁.comp U₁.toSubgroup.subtype) ⊗[k] invariants (ρ₂.comp U₂.toSubgroup.subtype)
      ≃ₗ[k] invariants ((ρ₁ ⊠ ρ₂).comp (U₁.prod U₂).toSubgroup.subtype) := by
  let M₁ := iSub ρ₁ U₁; let M₂ := iSub ρ₂ U₂
  let h₁ := M₁.exists_isCompl.choose_spec; let h₂ := M₂.exists_isCompl.choose_spec
  let p₁ := M₁.projectionOnto _ h₁; let p₂ := M₂.projectionOnto _ h₂
  have hp₁ : ∀ x ∈ M₁, (p₁ x : V₁) = x := fun x hx ↦ congrArg Subtype.val
    (Submodule.projectionOnto_apply_left h₁ ⟨x, hx⟩)
  have hp₂ : ∀ y ∈ M₂, (p₂ y : V₂) = y := fun y hy ↦ congrArg Subtype.val
    (Submodule.projectionOnto_apply_left h₂ ⟨y, hy⟩)
  refine LinearEquiv.ofLinearMap ((TensorProduct.map M₁.subtype M₂.subtype).codRestrict _ fun z ↦ by
      induction z using inductionOn with
      | tmul a b => rintro ⟨⟨u₁, u₂⟩, ⟨q₁, q₂⟩⟩; change (ρ₁ ⊠ ρ₂) (u₁, u₂) _ = _
                    rw [map_tmul, externalTensor_apply_tmul]
                    exact congrArg₂ (· ⊗ₜ[k] ·) (memInv a.2 q₁) (memInv b.2 q₂)
      | add _ _ a b => rw [map_add]; exact add_mem a b)
    ((TensorProduct.map p₁ p₂).comp (iSub _ _).subtype) (LinearMap.ext fun w ↦ Subtype.ext <| by
      change ((TensorProduct.map M₁.subtype M₂.subtype).comp (TensorProduct.map p₁ p₂)) w.1 = w.1
      rw [← TensorProduct.map_comp, show TensorProduct.map (M₁.subtype ∘ₗ p₁) (M₂.subtype ∘ₗ p₂) =
        ((comm k V₂ V₁).toLinearMap ∘ₗ (M₁.subtype ∘ₗ p₁).lTensor V₂ ∘ₗ (comm k V₁ V₂).toLinearMap)
          ∘ₗ (M₂.subtype ∘ₗ p₂).lTensor V₁ from TensorProduct.ext' fun _ _ ↦ by simp, comp_apply,
        tProj p₂ hp₂ fun α ⟨u₂, hu₂⟩ ↦ by
          change ρ₂ u₂ (lid k V₂ (α.rTensor V₂ w.1)) = _; rw [← lidR α (ρ₂ u₂) w.1]; congr 2
          exact (congrArg (fun f : Module.End k (V₁ ⊗[k] V₂) ↦ f w.1) (TensorProduct.ext'
            fun _ _ ↦ by simp : (ρ₂ u₂).lTensor V₁ = (ρ₁ ⊠ ρ₂) (1, u₂))).trans
            (memInv w.2 ⟨U₁.one_mem, hu₂⟩),
        comp_apply, comp_apply, tProj p₁ hp₁ fun β ⟨u₁, hu₁⟩ ↦ by
          change ρ₁ u₁ (lid k V₁ (β.rTensor V₁ (comm k V₁ V₂ w.1))) = _
          rw [← lidR β (ρ₁ u₁)]; congr 2
          exact (congrArg (fun f : V₁ ⊗[k] V₂ →ₗ[k] V₂ ⊗[k] V₁ ↦ f w.1) (TensorProduct.ext'
            fun _ _ ↦ by simp : (ρ₁ u₁).lTensor V₂ ∘ₗ (comm k V₁ V₂).toLinearMap =
              (comm k V₁ V₂).toLinearMap ∘ₗ (ρ₁ ⊠ ρ₂) (u₁, 1))).trans
            (congrArg (comm k V₁ V₂) (memInv w.2 ⟨hu₁, U₂.one_mem⟩))]
      exact (comm k V₁ V₂).symm_apply_apply w.1)
    (TensorProduct.ext' fun a b ↦ by
      change (TensorProduct.map p₁ p₂) (a.1 ⊗ₜ[k] b.1) = _; rw [map_tmul]
      exact congrArg₂ (· ⊗ₜ[k] ·) (Subtype.ext (hp₁ a.1 a.2)) (Subtype.ext (hp₂ b.1 b.2)))

/-- Action of `externalTensorInvariantsEquiv` on a pure tensor of invariant vectors. -/
theorem externalTensorInvariantsEquiv_tmul (ρ₁ : Representation k G₁ V₁)
    (ρ₂ : Representation k G₂ V₂) (U₁ : OpenSubgroup G₁) (U₂ : OpenSubgroup G₂)
    (a : invariants (ρ₁.comp U₁.toSubgroup.subtype))
    (b : invariants (ρ₂.comp U₂.toSubgroup.subtype)) :
    (externalTensorInvariantsEquiv ρ₁ ρ₂ U₁ U₂ (a ⊗ₜ[k] b) : V₁ ⊗[k] V₂) = a.1 ⊗ₜ[k] b.1 := by
  rfl

private theorem avgN [CharZero k] [IsTopologicalGroup G] {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) {U : OpenSubgroup G} (hU : IsCompact (U : Set G)) (N : Subrepresentation ρ)
    {x : V} (hx : x ∈ N.toSubmodule) : smoothAverage ρ hρ U hU x ∈ N.toSubmodule :=
  have hN := hρ.of_injective N.subtype N.subtype_injective
  (by simpa [Subrepresentation.coe_subtype] using N.subtype.map_smoothAverage hN hρ U hU ⟨x, hx⟩ :
    (smoothAverage N.toRepresentation hN U hU ⟨x, hx⟩ : V) = smoothAverage ρ hρ U hU x) ▸
    (smoothAverage N.toRepresentation hN U hU ⟨x, hx⟩).2
end SchurAndInvariants

/-! ### Section 3: Jacobson density and binary factorization on `G₁ × G₂` -/
section BinaryFactorization
section BinaryCore
variable {k G₁ G₂ V₁ V₂ N : Type*} [Field k] [Group G₁] [Group G₂] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup V₂] [Module k V₂] [AddCommGroup N] [Module k N]
private theorem tMem [IsAlgClosed k] [TopologicalSpace G₁] [NonarchimedeanGroup G₁]
    [LocallyCompactSpace G₁] {ρ₁ : Representation k G₁ V₁} (ha₁ : ρ₁.IsAdmissible)
    (hi₁ : ρ₁.IsIrreducible) (P : Submodule k (V₁ ⊗[k] N))
    (hP : ∀ g₁ : G₁, ∀ z ∈ P, (ρ₁ g₁).rTensor N z ∈ P) {z : V₁ ⊗[k] N} (hzP : z ∈ P) (hz : z ≠ 0) :
    ∃ (v₁ : V₁) (n : N), v₁ ≠ 0 ∧ n ≠ 0 ∧ v₁ ⊗ₜ[k] n ∈ P := by
  classical
  have := (irreducible_iff_isSimpleModule_asModule ρ₁).mp hi₁; have := hi₁.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V₁)
  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual k V₁, lid k N (lam.rTensor N z) ≠ 0 := by_contra fun h ↦
    hz <| tensor_eq_zero_of_forall_rTensor_eq_zero (fun f : Module.Dual k V₁ ↦ f)
      (fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff k v).1 hv) z fun f ↦
        (lid k N).injective (by simpa using not_exists.mp h f)
  have hs0 : ∀ t : V₁ ⊗[k] N, ∃ s : Finset V₁, ∀ f₁ f₂ : Module.End k V₁,
      (∀ v ∈ s, f₁ v = f₂ v) → f₁.rTensor N t = f₂.rTensor N t := fun t ↦ by
    induction t using inductionOn with
    | tmul v _ => exact ⟨{v}, fun _ _ h ↦ by simp [h v (mem_singleton_self v)]⟩
    | add _ _ a b => obtain ⟨s₁, h₁⟩ := a; obtain ⟨s₂, h₂⟩ := b; exact ⟨s₁ ∪ s₂, fun _ _ h ↦ by
        simp only [map_add, h₁ _ _ fun v hv ↦ h v (mem_union_left s₂ hv),
          h₂ _ _ fun v hv ↦ h v (mem_union_right s₁ hv)]⟩
  obtain ⟨s, hs⟩ := hs0 z
  let T : Module.End (Module.End k[G₁] ρ₁.asModule) ρ₁.asModule :=
    ⟨⟨fun m ↦ ρ₁.asModuleEquiv.symm (lam (ρ₁.asModuleEquiv m) • v₀), fun _ _ ↦ by simp [add_smul]⟩,
      fun g m ↦ by
        obtain ⟨c, hc⟩ := admissible_schur_lemma ha₁ hi₁
          ⟨ρ₁.asModuleEquiv.toLinearMap ∘ₗ g.restrictScalars k ∘ₗ ρ₁.asModuleEquiv.symm.toLinearMap,
            fun x ↦ LinearMap.ext fun v ↦ by
              change ρ₁.asModuleEquiv (g (ρ₁.asModuleEquiv.symm (ρ₁ x v))) = _
              rw [asModuleEquiv_symm_map_rho, g.map_smul, asModuleEquiv_map_smul]
              simp [MonoidAlgebra.of_apply, asAlgebraHom_single]⟩
        simp [Module.End.smul_def, mul_smul, show ∀ x, g x = c • x from fun x ↦
          ρ₁.asModuleEquiv.injective (by simpa using hc (ρ₁.asModuleEquiv x))]⟩
  obtain ⟨r, hr⟩ := jacobson_density (R := k[G₁]) T (s.image ρ₁.asModuleEquiv.symm)
  have hPalg : ∀ a : k[G₁], (ρ₁.asAlgebraHom a).rTensor N z ∈ P := fun a ↦ by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ a b => rw [map_add, rTensor_add]; exact add_mem a b
    | single g c => rw [asAlgebraHom_single, rTensor_smul]; exact P.smul_mem c (hP g z hzP)
  have hkey : ∀ t : V₁ ⊗[k] N, (lam.smulRight v₀).rTensor N t =
      v₀ ⊗ₜ[k] lid k N (lam.rTensor N t) := fun t ↦ by
    induction t using inductionOn with
    | tmul _ _ => simp [smul_tmul] | add _ _ a b => simp only [map_add, tmul_add, a, b]
  exact ⟨v₀, lid k N (lam.rTensor N z), hv₀, hlam, ((hs _ _ fun v hv ↦ by
    simpa [T, LinearMap.smulRight_apply] using (congrArg ρ₁.asModuleEquiv
      (hr (ρ₁.asModuleEquiv.symm v) (mem_image_of_mem _ hv))).symm).trans (hkey z)) ▸ hPalg r⟩

/-- The external tensor product of admissible representations is admissible. -/
theorem isAdmissible_externalTensor [TopologicalSpace G₁] [TopologicalSpace G₂]
    [NonarchimedeanGroup G₁] [LocallyCompactSpace G₁] [NonarchimedeanGroup G₂]
    [LocallyCompactSpace G₂] {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hρ₁ : ρ₁.IsAdmissible) (hρ₂ : ρ₂.IsAdmissible) : (ρ₁ ⊠ ρ₂).IsAdmissible :=
  isAdmissible_iff.mpr ⟨isSmooth_externalTensor hρ₁.isSmooth hρ₂.isSmooth, fun K _ ↦ by
    obtain ⟨U₁', U₂', hsub'⟩ := NonarchimedeanGroup.prod_subset (K.isOpen.mem_nhds K.one_mem)
    obtain ⟨U₁, h1c, h1s⟩ := exists_compact_openSubgroup_subset (U₁'.isOpen.mem_nhds U₁'.one_mem)
    obtain ⟨U₂, h2c, h2s⟩ := exists_compact_openSubgroup_subset (U₂'.isOpen.mem_nhds U₂'.one_mem)
    have := hρ₁.finite_invariants U₁ h1c; have := hρ₂.finite_invariants U₂ h2c
    have := Module.Finite.equiv (externalTensorInvariantsEquiv ρ₁ ρ₂ U₁ U₂)
    exact Module.Finite.of_injective (Submodule.inclusion (show iSub (ρ₁ ⊠ ρ₂) K ≤
      iSub (ρ₁ ⊠ ρ₂) (U₁.prod U₂) from fun _ hv ⟨g, hg⟩ ↦ hv ⟨g, hsub' ⟨h1s hg.1, h2s hg.2⟩⟩))
      (Submodule.inclusion_injective _)⟩

/-- External tensor product of an irred. admissible rep with an irred. rep is irreducible. -/
theorem isIrreducible_externalTensor_of_isAdmissible [IsAlgClosed k] [TopologicalSpace G₁]
    [NonarchimedeanGroup G₁] [LocallyCompactSpace G₁]
    {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂}
    (hadm₁ : ρ₁.IsAdmissible) (hirr₁ : ρ₁.IsIrreducible) (hirr₂ : ρ₂.IsIrreducible) :
    (ρ₁ ⊠ ρ₂).IsIrreducible := by
  have := hirr₁.nontrivial; have := hirr₂.nontrivial
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V₁); obtain ⟨y₀, hy₀⟩ := exists_ne (0 : V₂)
  have : Nontrivial (V₁ ⊗[k] V₂) := ⟨⟨x₀ ⊗ₜ[k] y₀, 0, tmul_ne_zero hx₀ hy₀⟩⟩
  refine ⟨fun P ↦ or_iff_not_imp_left.mpr fun hPbot ↦ ?_⟩
  obtain ⟨z, hzP, hz0⟩ := exists_mem_ne_zero_of_ne_bot (hPbot <| toSubmodule_injective ·)
  obtain ⟨v₁, v₂, hv₁, hv₂, hv₁₂⟩ := tMem hadm₁ hirr₁ P.toSubmodule (fun g₁ u hu ↦
    eInl ρ₁ ρ₂ g₁ ▸ P.apply_mem_toSubmodule (g₁, 1) hu) hzP hz0
  have hL : ∀ x : V₁, x ⊗ₜ[k] v₂ ∈ P.toSubmodule := irrAll hirr₁
    (P := P.toSubmodule.comap ((TensorProduct.mk k V₁ V₂).flip v₂)) hv₁
    fun g₁ ↦ by simpa using P.apply_mem_toSubmodule (g₁, 1) hv₁₂
  apply toSubmodule_injective; rw [toSubmodule_top, eq_top_iff]; intro t _
  induction t using inductionOn with
  | tmul x y => exact irrAll hirr₂ (P := P.toSubmodule.comap (TensorProduct.mk k V₁ V₂ x)) hv₂
                  (fun g₂ ↦ by simpa using P.apply_mem_toSubmodule (1, g₂) (hL x)) y
  | add _ _ a b => exact add_mem (a trivial) (b trivial)

/-- An injective `G₁`-equivariant map `V₁ →ₗ V₂ ⊗ N` between irreducibles yields `ρ₁ ≃ ρ₂`. -/
theorem equiv_of_injective_rTensor {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₁ V₂}
    (hi₁ : ρ₁.IsIrreducible) (hi₂ : ρ₂.IsIrreducible) (F : V₁ →ₗ[k] V₂ ⊗[k] N)
    (hFi : Function.Injective F) (hF : ∀ (g : G₁) (x : V₁), F (ρ₁ g x) = (ρ₂ g).rTensor N (F x)) :
    Nonempty (ρ₁.Equiv ρ₂) := by
  have := hi₁.nontrivial; obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V₁)
  let cF := (comm k V₂ N).toLinearMap ∘ₗ F
  obtain ⟨lam, hlam⟩ : ∃ lam : Module.Dual k N, lid k V₂ (lam.rTensor V₂ (cF x₀)) ≠ 0 := by_contra
    fun h ↦ hx₀ <| hFi <| (comm k V₂ N).injective <| (tensor_eq_zero_of_forall_rTensor_eq_zero
      (fun f : Module.Dual k N ↦ f) (fun w hw ↦ (Module.forall_dual_apply_eq_zero_iff k w).1 hw)
      (cF x₀) fun f ↦ (lid k V₂).injective (by simpa using not_exists.mp h f)).trans (by simp)
  let f : IntertwiningMap ρ₁ ρ₂ := ⟨(lid k V₂).toLinearMap ∘ₗ lam.rTensor V₂ ∘ₗ cF, fun g ↦
    LinearMap.ext fun x ↦ by
      change lid k V₂ (lam.rTensor V₂ (comm k V₂ N (F (ρ₁ g x)))) =
        ρ₂ g (lid k V₂ (lam.rTensor V₂ (comm k V₂ N (F x))))
      rw [hF g x]; generalize F x = t
      induction t using inductionOn with | tmul _ _ => simp | add _ _ a b => simp [a, b]⟩
  exact ⟨f.ofBijective ((hi₁.bijective_or_eq_zero (σ := ρ₂) f).resolve_right fun h ↦
    hlam (congrArg (fun φ : IntertwiningMap ρ₁ ρ₂ ↦ φ x₀) h))⟩

private theorem irrR {ρ₁ : Representation k G₁ V₁} {ρ₂ : Representation k G₂ V₂} [Nontrivial V₁]
    [Nontrivial V₂] (hirr : (ρ₁ ⊠ ρ₂).IsIrreducible) : ρ₂.IsIrreducible := by
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : V₁); refine ⟨fun N₂ ↦ or_iff_not_imp_left.mpr fun hN₂bot ↦ ?_⟩
  let P : Subrepresentation (ρ₁ ⊠ ρ₂) := ⟨LinearMap.range (N₂.toSubmodule.subtype.lTensor V₁), by
    rintro ⟨g₁, g₂⟩ _ ⟨t, rfl⟩
    refine ⟨((ρ₁ g₁).rTensor _ ∘ₗ (N₂.toRepresentation g₂).lTensor V₁) t, ?_⟩
    induction t using inductionOn with
    | tmul _ _ => simp [Subrepresentation.toRepresentation_apply]
    | add _ _ a b => simp only [map_add, a, b]⟩
  have hPtop : P = ⊤ := (hirr.eq_bot_or_eq_top P).resolve_left fun hbot ↦ by
    obtain ⟨y, hyN₂, hyne⟩ := exists_mem_ne_zero_of_ne_bot (hN₂bot <| toSubmodule_injective ·)
    have hm : x₁ ⊗ₜ[k] y ∈ P.toSubmodule := ⟨x₁ ⊗ₜ[k] ⟨y, hyN₂⟩, rfl⟩
    rw [hbot] at hm; exact tmul_ne_zero hx₁ hyne hm
  apply toSubmodule_injective; rw [toSubmodule_top, eq_top_iff]; intro φ _
  obtain ⟨t, ht⟩ : x₁ ⊗ₜ[k] φ ∈ P.toSubmodule := by rw [hPtop]; trivial
  obtain ⟨lam, hlam⟩ := exists_dual_eq_one k hx₁
  have hs : ∀ s : V₁ ⊗[k] N₂.toSubmodule,
      lid k V₂ (lam.rTensor V₂ (N₂.toSubmodule.subtype.lTensor V₁ s)) ∈ N₂.toSubmodule := fun s ↦ by
    induction s using inductionOn with
    | tmul x y => simpa using N₂.toSubmodule.smul_mem (lam x) y.2
    | add _ _ a b => simp only [map_add]; exact add_mem a b
  exact (show lid k V₂ (lam.rTensor V₂ (x₁ ⊗ₜ[k] φ)) = φ by simp [hlam]) ▸
    (congrArg (fun z ↦ lid k V₂ (lam.rTensor V₂ z)) ht).symm ▸ hs t
end BinaryCore

private def oSub {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (S : Set V) : Subrepresentation ρ :=
  ⟨span k {x : V | ∃ g : G, ∃ s ∈ S, ρ g s = x}, fun g _ hv ↦ span_induction
    (by rintro _ ⟨h, s, hs, rfl⟩; exact subset_span ⟨g * h, s, hs, by simp⟩) (by simp)
    (fun _ _ _ _ a b ↦ by rw [map_add]; exact add_mem a b)
    (fun c _ _ ih ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ih) hv⟩

/-- **Binary factorization**: over an algebraically closed field of char 0, every irreducible
admissible representation of `G₁ × G₂` decomposes as `ρ₁ ⊠ ρ₂` with `ρ₁, ρ₂` irred. admissible. -/
theorem binary_admissible_factorization.{u, v₁, v₂, w}
    {k : Type u} {G₁ : Type v₁} {G₂ : Type v₂} {V : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    [Group G₁] [Group G₂] [TopologicalSpace G₁] [TopologicalSpace G₂] [NonarchimedeanGroup G₁]
    [LocallyCompactSpace G₁] [NonarchimedeanGroup G₂] [LocallyCompactSpace G₂] [AddCommGroup V]
    [Module k V] {ρ : Representation k (G₁ × G₂) V} (hadm : ρ.IsAdmissible)
    (hirr : ρ.IsIrreducible) :
    ∃ (V₁ : Type w) (_ : AddCommGroup V₁) (_ : Module k V₁)
      (V₂ : Type w) (_ : AddCommGroup V₂) (_ : Module k V₂)
      (ρ₁ : Representation k G₁ V₁) (ρ₂ : Representation k G₂ V₂),
      ρ₁.IsIrreducible ∧ ρ₁.IsAdmissible ∧ ρ₂.IsIrreducible ∧ ρ₂.IsAdmissible ∧
        Nonempty (ρ.Equiv (ρ₁ ⊠ ρ₂)) := by
  classical
  have := hirr.nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨U, _, hv₀U⟩ := (mem_smoothSubmodule_iff_exists_compact_openSubgroup ρ v₀).mp
    (mem_smoothSubmodule_iff.mpr (isSmooth_iff.mp hadm.isSmooth v₀))
  obtain ⟨U₁', U₂', hU's⟩ := NonarchimedeanGroup.prod_subset (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨U₁, hc₁, hs₁⟩ := exists_compact_openSubgroup_subset (U₁'.isOpen.mem_nhds U₁'.one_mem)
  obtain ⟨U₂, hc₂, hs₂⟩ := exists_compact_openSubgroup_subset (U₂'.isOpen.mem_nhds U₂'.one_mem)
  let P := U₁.prod U₂; set M := iSub ρ P
  have hv₀M : v₀ ∈ M := fun g ↦ hv₀U ⟨g.1, hU's ⟨hs₁ g.2.1, hs₂ g.2.2⟩⟩
  have := hadm.finite_invariants P (hc₁.prod hc₂)
  have : Nontrivial M := ⟨⟨⟨v₀, hv₀M⟩, 0, fun h ↦ hv₀ (congrArg Subtype.val h)⟩⟩
  set ρG₁ := ρ.comp (MonoidHom.inl G₁ G₂); set ρG₂ := ρ.comp (MonoidHom.inr G₁ G₂)
  have hρG₁ := smC hadm.isSmooth (MonoidHom.inl G₁ G₂) (continuous_id.prodMk continuous_const)
  have hρG₂ := smC hadm.isSmooth (MonoidHom.inr G₁ G₂) (continuous_const.prodMk continuous_id)
  set avg₁ := smoothAverage ρG₁ hρG₁ U₁ hc₁
  have havgC : ∀ g₂ v, ρG₂ g₂ (avg₁ v) = avg₁ (ρG₂ g₂ v) := fun g₂ ↦
    (ρG₂ g₂).map_smoothAverage_of_comm hρG₁ hρG₁ U₁ hc₁ fun u₁ _ w ↦ (pCm ρ u₁ g₂ w).1
  let T₁ : G₁ → Module.End k M := fun g₁ ↦ ((avg₁.comp (ρG₁ g₁)).comp M.subtype).codRestrict M
    fun w ⟨⟨u₁, u₂⟩, ⟨h₁, h₂⟩⟩ ↦ by
      change ρ (u₁, u₂) (avg₁ (ρ (g₁, 1) w.1)) = _; rw [(pCm ρ u₁ u₂ _).2]
      change ρG₁ u₁ (ρG₂ u₂ (avg₁ (ρ (g₁, 1) w.1))) = _; rw [havgC u₂]
      change ρG₁ u₁ (avg₁ (ρ (1, u₂) (ρ (g₁, 1) w.1))) = _
      rw [(pCm ρ g₁ u₂ w.1).1, memInv w.2 (u := (1, u₂)) ⟨U₁.one_mem, h₂⟩,
        ρ_apply_smoothAverage ρG₁ hρG₁ U₁ hc₁ h₁]; rfl
  have hex : ∃ n : ℕ, ∃ W : Submodule k M, W ≠ ⊥ ∧ (∀ g₁, ∀ w ∈ W, T₁ g₁ w ∈ W) ∧ finrank k W = n :=
    ⟨_, ⊤, top_ne_bot, fun _ _ _ ↦ trivial, rfl⟩
  obtain ⟨W₁, hWne, hWi, hWd⟩ := Nat.find_spec hex
  have hWm : ∀ N : Submodule k M, N < W₁ → (∀ g₁, ∀ w ∈ N, T₁ g₁ w ∈ N) → N = ⊥ := fun N hN h ↦
    by_contra fun hn ↦ Nat.find_min hex (hWd ▸ finrank_lt_finrank_of_lt hN) ⟨N, hn, h, rfl⟩
  let X := oSub ρG₁ (Subtype.val '' (W₁ : Set M))
  have hXU₂ : X.toSubmodule ≤ iSub ρG₂ U₂ := span_le.mpr <| by
    rintro _ ⟨g₁, _, ⟨w, _, rfl⟩, rfl⟩ u₂; change ρ (1, u₂.1) (ρ (g₁, 1) w.1) = _
    rw [(pCm ρ g₁ u₂.1 w.1).1, memInv w.2 ⟨U₁.one_mem, u₂.2⟩]; rfl
  have hXinv : ∀ (x : V) (hxX : x ∈ X.toSubmodule) (hxU₁ : x ∈ iSub ρG₁ U₁),
      (⟨x, fun ⟨⟨u₁, u₂⟩, ⟨h₁, h₂⟩⟩ ↦ by
        change ρ (u₁, u₂) x = x; rw [(pCm ρ u₁ u₂ x).2,
          show ρ (1, u₂) x = x from memInv (hXU₂ hxX) h₂,
          show ρ (u₁, 1) x = x from memInv hxU₁ h₁]⟩ : M) ∈ W₁ := fun x hxX hxU₁ ↦ by
    obtain ⟨w, hwW₁, hew⟩ : ∃ w : M, w ∈ W₁ ∧ (w : V) = avg₁ x := span_induction
      (by rintro _ ⟨g₁, _, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨T₁ g₁ w, hWi g₁ w hw, rfl⟩)
      ⟨0, W₁.zero_mem, by simp⟩ (fun _ _ _ _ ⟨a, h1, e1⟩ ⟨b, h2, e2⟩ ↦
        ⟨a + b, add_mem h1 h2, by simp [e1, e2]⟩)
      (fun c _ _ ⟨w, hw, he⟩ ↦ ⟨c • w, W₁.smul_mem c hw, by simp [he]⟩) hxX
    rw [smoothAverage_eq_self_of_mem ρG₁ hρG₁ U₁ hc₁ hxU₁] at hew
    exact (Subtype.ext hew : w = ⟨x, _⟩) ▸ hwW₁
  obtain ⟨w₁, hw₁W, hw₁ne⟩ := exists_mem_ne_zero_of_ne_bot hWne
  let x₁ : X.toSubmodule := ⟨w₁.1, subset_span ⟨1, w₁.1, ⟨w₁, hw₁W, rfl⟩, by simp⟩⟩
  have hx₁ne : x₁ ≠ 0 := fun h ↦ hw₁ne (Subtype.ext (by simpa [x₁] using congrArg Subtype.val h))
  have : Nontrivial X.toSubmodule := ⟨⟨x₁, 0, hx₁ne⟩⟩
  have hXirr : X.toRepresentation.IsIrreducible := ⟨fun N ↦ or_iff_not_imp_right.mpr fun hNtop ↦ by
    let Ns := N.toSubmodule.map X.toSubmodule.subtype
    have hNG₁ : ∀ (g₁ : G₁) {x : V}, x ∈ Ns → ρG₁ g₁ x ∈ Ns := by
      rintro g₁ _ ⟨y, hy, rfl⟩; exact ⟨X.toRepresentation g₁ y, N.apply_mem_toSubmodule g₁ hy, rfl⟩
    have hNavg : ∀ x ∈ Ns, avg₁ x ∈ Ns := fun _ ↦ avgN hρG₁ hc₁ ⟨Ns, fun g₁ _ ↦ hNG₁ g₁⟩
    let NW : Submodule k M := W₁ ⊓ Ns.comap M.subtype
    have hNWbot : NW = ⊥ := (lt_or_eq_of_le inf_le_left).elim
      (fun hlt ↦ hWm NW hlt fun g₁ w hw ↦ ⟨hWi g₁ w hw.1, hNavg _ (hNG₁ g₁ hw.2)⟩)
      fun heq ↦ False.elim <| hNtop <| toSubmodule_injective <| by
        rw [toSubmodule_top, eq_top_iff]; intro y _
        obtain ⟨y', hy', hy'eq⟩ := (span_le.mpr (by
          rintro _ ⟨g₁, _, ⟨w, hw, rfl⟩, rfl⟩
          exact hNG₁ g₁ ((heq.symm ▸ hw : w ∈ W₁ ⊓ Ns.comap M.subtype)).2) : X.toSubmodule ≤ Ns) y.2
        exact (Subtype.ext hy'eq : y' = y) ▸ hy'
    have hNavg0 : ∀ x ∈ Ns, avg₁ x = 0 := fun x hx ↦ by
      have hm : (⟨avg₁ x, _⟩ : M) ∈ NW := ⟨hXinv _ (map_subtype_le _ _ (hNavg x hx))
        (smoothAverage_mem_invariants ρG₁ hρG₁ U₁ hc₁ x), hNavg x hx⟩
      rw [hNWbot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm
    let Y : Subrepresentation ρ := ⟨(oSub ρG₂ (Ns : Set V)).toSubmodule, fun ⟨g₁, g₂⟩ _ hy ↦
      span_induction (by
        rintro _ ⟨h₂, n, hn, rfl⟩; refine subset_span ⟨g₂ * h₂, ρG₁ g₁ n, hNG₁ g₁ hn, ?_⟩
        change ρ (1, g₂ * h₂) (ρ (g₁, 1) n) = ρ (g₁, g₂) (ρ (1, h₂) n)
        rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]; simp) (by simp)
        (fun _ _ _ _ a b ↦ by rw [map_add]; exact add_mem a b)
        (fun c _ _ ih ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ih) hy⟩
    have hYbot : Y = ⊥ := (hirr.eq_bot_or_eq_top Y).resolve_right fun htop ↦ hv₀ <|
      (smoothAverage_eq_self_of_mem ρG₁ hρG₁ U₁ hc₁ fun u₁ ↦ hv₀M ⟨(u₁.1, 1), ⟨u₁.2, U₂.one_mem⟩⟩
        ).symm.trans <| span_induction
        (by rintro _ ⟨h₂, n, hn, rfl⟩; rw [← havgC h₂ n, hNavg0 n hn, map_zero]) (map_zero _)
        (fun _ _ _ _ a b ↦ by rw [map_add, a, b, add_zero])
        (fun c _ _ ih ↦ by rw [map_smul, ih, smul_zero])
        (by rw [htop]; trivial : v₀ ∈ Y.toSubmodule)
    apply toSubmodule_injective; rw [toSubmodule_bot, eq_bot_iff]; intro y hy
    have hyY : (y : V) ∈ Y.toSubmodule := subset_span ⟨1, y.1, ⟨y, hy, rfl⟩, by simp⟩
    rw [hYbot] at hyY; exact Subtype.ext hyY⟩
  have hXadm : X.toRepresentation.IsAdmissible := isAdmissible_iff.mpr
    ⟨hρG₁.of_injective X.subtype X.subtype_injective, fun K₁ hK₁c ↦ by
      have := hadm.finite_invariants (K₁.prod U₂) (hK₁c.prod hc₂)
      exact Module.Finite.of_injective (LinearMap.mk ⟨fun x ↦ ⟨x.1.1, fun ⟨⟨k₁, u₂⟩, ⟨h₁, h₂⟩⟩ ↦ by
          change ρ (k₁, u₂) x.1.1 = x.1.1; rw [(pCm ρ k₁ u₂ x.1.1).2,
            show ρ (1, u₂) x.1.1 = x.1.1 from memInv (hXU₂ x.1.2) h₂,
            show ρ (k₁, 1) x.1.1 = x.1.1 from congrArg Subtype.val (memInv x.2 h₁)]⟩,
          fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) : iSub X.toRepresentation K₁ →ₗ[k] iSub ρ (K₁.prod U₂))
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : _ ↦ u.1) h))⟩
  set ρ₁ := X.toRepresentation; let V₂ := IntertwiningMap ρ₁ ρG₁
  let ρ₂ : Representation k G₂ V₂ :=
    ⟨⟨fun g₂ ↦ ⟨⟨fun φ ↦ ⟨(ρG₂ g₂).comp φ.toLinearMap, fun g₁ ↦ LinearMap.ext fun x ↦ by
          change ρ (1, g₂) (φ (ρ₁ g₁ x)) = _; rw [mRho φ g₁ x]; exact (pCm ρ g₁ g₂ _).1⟩,
        fun _ _ ↦ by ext x; exact map_add (ρG₂ g₂) _ _⟩,
      fun _ _ ↦ by ext x; exact map_smul (ρG₂ g₂) _ _⟩,
      LinearMap.ext fun φ ↦ by ext x; exact congrArg (· (φ x)) ρG₂.map_one⟩,
     fun g₂ h₂ ↦ LinearMap.ext fun φ ↦ by ext x; exact congrArg (· (φ x)) (ρG₂.map_mul g₂ h₂)⟩
  have hρ₂a : ρ₂.IsAdmissible := isAdmissible_iff.mpr ⟨isSmooth_iff.mpr fun φ ↦ by
      obtain ⟨U₂', hU₂'⟩ := isSmooth_iff.mp hρG₂ (φ x₁); refine ⟨U₂', fun u₂ hu₂ ↦ ?_⟩; ext x
      exact sub_eq_zero.mp (irrAll hXirr
        (P := LinearMap.ker ((ρG₂ u₂).comp φ.toLinearMap - φ.toLinearMap)) hx₁ne (fun g₁ ↦ by
          rw [LinearMap.mem_ker, LinearMap.sub_apply, comp_apply, sub_eq_zero]
          change ρ (1, u₂) (φ (ρ₁ g₁ x₁)) = φ (ρ₁ g₁ x₁); rw [mRho φ g₁ x₁]
          change ρ (1, u₂) (ρ (g₁, 1) (φ x₁)) = ρ (g₁, 1) (φ x₁)
          rw [(pCm ρ g₁ u₂ _).1]; exact congrArg (ρ (g₁, 1)) (hU₂' u₂ hu₂)) x),
     fun K₂ hK₂c ↦ by
      have := hadm.finite_invariants (U₁.prod K₂) (hc₁.prod hK₂c)
      refine Module.Finite.of_injective (LinearMap.mk ⟨fun φ ↦
          ⟨φ.1 x₁, fun ⟨⟨u₁, k₂⟩, ⟨h₁, h₂⟩⟩ ↦ by
            change ρ (u₁, k₂) (φ.1 x₁) = _; rw [(pCm ρ u₁ k₂ _).2,
              show ρ (1, k₂) (φ.1 x₁) = φ.1 x₁ from congrArg (fun ψ : V₂ ↦ ψ x₁) (memInv φ.2 h₂)]
            change ρG₁ u₁ (φ.1 x₁) = _; rw [← mRho φ.1 u₁ x₁]
            exact congrArg φ.1 (Subtype.ext (memInv w₁.2 ⟨h₁, U₂.one_mem⟩))⟩,
          fun _ _ ↦ rfl⟩ (fun _ _ ↦ rfl) : iSub ρ₂ K₂ →ₗ[k] iSub ρ (U₁.prod K₂))
        fun φ₁ φ₂ h ↦ Subtype.ext <| sub_eq_zero.mp
          ((hXirr.injective_or_eq_zero (φ₁.1 - φ₂.1)).resolve_left fun hinj ↦ hx₁ne <|
            hinj ((sub_eq_zero.mpr (congrArg (fun u : _ ↦ u.1) h)).trans (map_zero _).symm))⟩
  let Φ : IntertwiningMap (ρ₁ ⊠ ρ₂) ρ :=
    ⟨TensorProduct.lift ⟨⟨fun x ↦ ⟨⟨fun φ ↦ φ x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
        fun x y ↦ LinearMap.ext fun φ ↦ map_add φ x y⟩,
        fun c x ↦ LinearMap.ext fun φ ↦ map_smul φ c x⟩,
      fun ⟨g₁, g₂⟩ ↦ TensorProduct.ext' fun x φ ↦ by
        rw [comp_apply, comp_apply, externalTensor_apply_tmul]
        change ρ (1, g₂) (φ (ρ₁ g₁ x)) = ρ (g₁, g₂) (φ x); rw [mRho φ g₁ x]
        change ρ (1, g₂) (ρ (g₁, 1) (φ x)) = _; rw [(pCm ρ g₁ g₂ _).1, (pCm ρ g₁ g₂ _).2]⟩
  have hΦs : Function.Surjective Φ := (hirr.surjective_or_eq_zero Φ).resolve_right fun h0 ↦
    hx₁ne (X.subtype_injective ((congrArg (fun f : IntertwiningMap _ _ ↦
      f (x₁ ⊗ₜ[k] X.subtype)) h0 : X.subtype x₁ = 0).trans (map_zero X.subtype).symm))
  have hΦi : Function.Injective Φ := by
    change Function.Injective Φ.toLinearMap; rw [← ker_eq_bot, eq_bot_iff]; intro z hz; by_contra h0
    obtain ⟨x, φ, hxne, hφne, hmem⟩ := tMem hXadm hXirr (LinearMap.ker Φ.toLinearMap)
      (fun g₁ t ht ↦ by change Φ ((ρ₁ g₁).rTensor V₂ t) = 0; rw [← eInl ρ₁ ρ₂ g₁,
        mRho Φ (g₁, 1) t, show Φ t = 0 from ht, map_zero]) hz h0
    exact (hXirr.injective_or_eq_zero φ).elim
      (fun hi ↦ hxne (hi ((show φ x = 0 from hmem).trans (map_zero φ).symm))) hφne
  let eΦ := Φ.ofBijective ⟨hΦi, hΦs⟩
  have : Nontrivial V₂ := ⟨⟨X.subtype, 0, fun h ↦ hx₁ne (X.subtype_injective
    ((congrArg (fun f : V₂ ↦ f x₁) h : X.subtype x₁ = 0).trans (map_zero X.subtype).symm))⟩⟩
  exact ⟨X.toSubmodule, _, _, V₂, _, _, ρ₁, ρ₂, hXirr, hXadm,
    irrR (eΦ.symm.isIrreducible hirr), hρ₂a, ⟨eΦ.symm⟩⟩
end BinaryFactorization

/-! ### Section 4: Restricted tensor products and finite-product representations -/
section RestrictedTensorProduct
section PiSplit
variable {k ι : Type*} [CommSemiring k] (V : ι → Type*) [∀ i, AddCommMonoid (V i)]
  [∀ i, Module k (V i)] (p : ι → Prop) [DecidablePred p]
private def piSplit :
    (⨂[k] i, V i) ≃ₗ[k] (⨂[k] i : {i // p i}, V i.1) ⊗[k] (⨂[k] i : {i // ¬ p i}, V i.1) :=
  (PiTensorProduct.reindex k V (Equiv.sumCompl p).symm).trans
    (tmulEquivDep k (fun j : {i // p i} ⊕ {i // ¬ p i} ↦ V (Equiv.sumCompl p j))).symm

private theorem piSplit_tprod (f : ∀ i, V i) : piSplit V p (tprod k f) =
    (tprod k fun i : {i // p i} ↦ f i.1) ⊗ₜ[k] (tprod k fun i : {i // ¬ p i} ↦ f i.1) := by
  change (tmulEquivDep k _).symm (PiTensorProduct.reindex k V (Equiv.sumCompl p).symm (tprod k f)) =
    _; rw [reindex_tprod, tmulEquivDep_symm_apply]; rfl

private theorem piSplit_symm (f₁ : ∀ i : {i // p i}, V i.1) (f₂ : ∀ i : {i // ¬ p i}, V i.1) :
    (piSplit V p).symm ((tprod k f₁) ⊗ₜ[k] (tprod k f₂)) =
      tprod k (fun i ↦ if hi : p i then f₁ ⟨i, hi⟩ else f₂ ⟨i, hi⟩) := by
  apply (piSplit V p).injective; rw [(piSplit V p).apply_symm_apply, piSplit_tprod]
  congr 1 <;> [congr 1; congr 1] <;> ext i <;> simp [i.2]
end PiSplit

/-- Submodule of `⨂[k] v, V v` spanned by pure tensors equal to `ξ v` cofinitely often. -/
def restrictedTensorSubmodule {ι : Type*} (k : Type*) [CommSemiring k] (V : ι → Type*)
    [∀ v, AddCommMonoid (V v)] [∀ v, Module k (V v)] (ξ : ∀ v, V v) : Submodule k (⨂[k] v, V v) :=
  Submodule.span k {z | ∃ f : ∀ v, V v, (∀ᶠ v in cofinite, f v = ξ v) ∧ tprod k f = z}

/-- The restricted tensor product `⨂'_v (V v, ξ v)`. -/
abbrev RestrictedTensor {ι : Type*} (k : Type*) [CommSemiring k] (V : ι → Type*)
    [∀ v, AddCommMonoid (V v)] [∀ v, Module k (V v)] (ξ : ∀ v, V v) :=
  ↥(restrictedTensorSubmodule k V ξ)

section RTDef
variable {k ι : Type*} [CommSemiring k] (V : ι → Type*) [∀ v, AddCommMonoid (V v)]
  [∀ v, Module k (V v)] (ξ : ∀ v, V v)
/-- Canonical inclusion `⨂_{v ∈ S} V v →ₗ[k] ⨂'_v (V v, ξ v)` inserting `ξ v` off `S`. -/
def restrictedTensorOf (S : Finset ι) : (⨂[k] v : S, V v.1) →ₗ[k] RestrictedTensor k V ξ := by
  classical
  refine (((piSplit V (· ∈ S)).symm.toLinearMap).comp ((TensorProduct.mk k _ _).flip
    (tprod k fun v : {v // v ∉ S} ↦ ξ v.1))).codRestrict _ fun z ↦ ?_
  induction z using induction_on with
  | smul_tprod c f =>
    simp only [comp_apply, flip_apply, mk_apply, map_smul, LinearEquiv.coe_coe, piSplit_symm]
    exact Submodule.smul_mem _ c (subset_span ⟨_, eventually_cofinite.mpr
      (S.finite_toSet.subset fun v (hv : ¬ (if hv' : v ∈ S then _ else _) = _) ↦
        by_contra fun hS ↦ hv (by simp [show v ∉ S from hS])), rfl⟩)
  | add _ _ i₁ i₂ => rw [map_add]; exact Submodule.add_mem _ i₁ i₂

/-- Value of `restrictedTensorOf` on a pure tensor in `⨂[k] v : S, V v.1`. -/
@[simp] theorem restrictedTensorOf_tprod (S : Finset ι) [DecidablePred (· ∈ S)]
    (f : ∀ v : S, V v.1) :
    (restrictedTensorOf V ξ S (tprod k f) : ⨂[k] v, V v) =
      tprod k fun v ↦ if hv : v ∈ S then f ⟨v, hv⟩ else ξ v := by
  classical
  simp only [restrictedTensorOf, codRestrict_apply, comp_apply, flip_apply, mk_apply,
    LinearEquiv.coe_coe, piSplit_symm]

/-- Transition map `⨂_{v ∈ S} V v →ₗ[k] ⨂_{v ∈ T} V v` inserting `ξ v` on `T \ S`. -/
def restrictedTensorPush {S T : Finset ι} (hST : S ⊆ T) :
    (⨂[k] v : S, V v.1) →ₗ[k] (⨂[k] v : T, V v.1) := by
  classical
  exact ((piSplit (fun v : T ↦ V v.1) (fun v ↦ v.1 ∈ S)).symm.toLinearMap).comp
    (((TensorProduct.mk k _ _).flip (tprod k fun v : {v : T // v.1 ∉ S} ↦ ξ v.1.1)).comp
      (PiTensorProduct.reindex k (fun v : S ↦ V v.1) ⟨fun v : S ↦ (⟨⟨v.1, hST v.2⟩, v.2⟩ :
        {v : T // v.1 ∈ S}), fun v ↦ ⟨v.1.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).toLinearMap)

/-- Value of `restrictedTensorPush` on a pure tensor. -/
@[simp] theorem restrictedTensorPush_tprod {S T : Finset ι} (hST : S ⊆ T)
    [DecidablePred (· ∈ S)] (f : ∀ v : S, V v.1) : restrictedTensorPush V ξ hST (tprod k f) =
      tprod k fun v : T ↦ if hv : v.1 ∈ S then f ⟨v.1, hv⟩ else ξ v.1 := by
  classical
  simp only [restrictedTensorPush, comp_apply, LinearEquiv.coe_coe, reindex_tprod, flip_apply,
    mk_apply, piSplit_symm]; rfl

/-- Compatibility of `restrictedTensorOf` with the transition maps `restrictedTensorPush`. -/
@[simp] theorem restrictedTensorOf_push {S T : Finset ι} (hST : S ⊆ T) (z : ⨂[k] v : S, V v.1) :
    restrictedTensorOf V ξ T (restrictedTensorPush V ξ hST z) = restrictedTensorOf V ξ S z := by
  classical
  induction z using induction_on with
  | smul_tprod c f =>
    simp only [map_smul]; congr 1; apply Subtype.ext
    rw [restrictedTensorPush_tprod, restrictedTensorOf_tprod, restrictedTensorOf_tprod]; congr 1
    funext v; by_cases hS : v ∈ S <;> [simp [hS, hST hS]; by_cases hT : v ∈ T <;> simp [hS, hT]]
  | add _ _ i₁ i₂ => simp only [map_add, i₁, i₂]

/-- Every element of `RestrictedTensor k V ξ` lies in the image of a finite stage `S ⊇ S₀`. -/
theorem exists_restrictedTensorOf (x : RestrictedTensor k V ξ) (S₀ : Finset ι) :
    ∃ (S : Finset ι) (_ : S₀ ⊆ S) (z : ⨂[k] v : S, V v.1), restrictedTensorOf V ξ S z = x := by
  classical
  obtain ⟨v, hv⟩ := x
  refine span_induction (p := fun v hv ↦ ∃ (S : Finset ι) (_ : S₀ ⊆ S) (z : ⨂[k] i : S, V i.1),
      restrictedTensorOf V ξ S z = ⟨v, hv⟩) ?_ ⟨S₀, subset_rfl, 0, map_zero _⟩
      (fun _ _ _ _ ⟨S₁, h1, z₁, e1⟩ ⟨S₂, h2, z₂, e2⟩ ↦ ⟨S₁ ∪ S₂, h1.trans subset_union_left,
        restrictedTensorPush V ξ subset_union_left z₁ +
          restrictedTensorPush V ξ subset_union_right z₂,
        by rw [map_add, restrictedTensorOf_push, restrictedTensorOf_push, e1, e2]; rfl⟩)
      (fun c _ _ ⟨S, hS, z, ez⟩ ↦ ⟨S, hS, c • z, by rw [map_smul, ez]; rfl⟩) hv
  rintro _ ⟨f, hf, rfl⟩; let S := S₀ ∪ (eventually_cofinite.mp hf).toFinset
  refine ⟨S, subset_union_left, tprod k fun i : S ↦ f i.1, Subtype.ext ?_⟩
  rw [restrictedTensorOf_tprod]; congr 1; funext i; by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ↓reduceDIte]; exact (by_contra fun hne ↦ hi (mem_union_right S₀
      ((eventually_cofinite.mp hf).mem_toFinset.mpr hne)) : f i = ξ i).symm
end RTDef

/-- A pure tensor of nonzero vectors in an arbitrary `PiTensorProduct` over a field is nonzero. -/
theorem tprod_ne_zero_of_ne_zero {k α : Type*} [Field k] (W : α → Type*) [∀ a, AddCommGroup (W a)]
    [∀ a, Module k (W a)] (w : ∀ a, W a) (hw : ∀ a, w a ≠ 0) : tprod k w ≠ 0 := by
  classical
  choose φ hφ using fun a ↦ Module.Projective.exists_dual_eq_one k (hw a)
  have hfin : ∀ [DecidableEq α] (f : ∀ a, W a) (a₀ : α) (z : W a₀),
      Set.Finite {a | Function.update f a₀ z a ≠ w a} ↔ Set.Finite {a | a ≠ a₀ ∧ f a ≠ w a} :=
    fun f a₀ z ↦ ⟨fun h ↦ h.subset fun a ⟨ha, hfa⟩ ↦ by simpa [ha] using hfa, fun h ↦
      (h.insert a₀).subset fun a ha ↦ by
        by_cases h0 : a = a₀ <;> [exact Or.inl h0; exact Or.inr ⟨h0, by simpa [h0] using ha⟩]⟩
  have hmul : ∀ [DecidableEq α] (f : ∀ a, W a) (a₀ : α) (z : W a₀),
      Set.Finite {a | a ≠ a₀ ∧ f a ≠ w a} →
      ∏ᶠ a, φ a (Function.update f a₀ z a) = φ a₀ z * ∏ᶠ (a) (_ : a ≠ a₀), φ a (f a) :=
    fun f a₀ z hS ↦ by
      rw [← mul_finprod_cond_ne a₀ (((hfin f a₀ z).mpr hS).subset fun a ha heq ↦ ha (by
        simp [heq, hφ a]))]; simp only [Function.update_self]; congr 1
      exact finprod_congr fun a ↦ by by_cases ha : a = a₀ <;> [subst ha; simp [ha]]; simp
  let M : MultilinearMap (RingHom.id k) W k :=
    ⟨fun f ↦ if Set.Finite {a | f a ≠ w a} then ∏ᶠ a, φ a (f a) else 0,
     fun f a₀ x y ↦ by by_cases hS : Set.Finite {a | a ≠ a₀ ∧ f a ≠ w a}
                       · simp only [(hfin f a₀ _).mpr hS, ↓reduceIte, hmul f a₀ _ hS, map_add,
                           add_mul]
                       · simp [hfin, hS],
     fun f a₀ c x ↦ by by_cases hS : Set.Finite {a | a ≠ a₀ ∧ f a ≠ w a}
                       · simp only [(hfin f a₀ _).mpr hS, ↓reduceIte, hmul f a₀ _ hS, map_smul,
                           smul_eq_mul, RingHom.id_apply, mul_assoc]
                       · simp [hfin, hS]⟩
  exact fun h0 ↦ one_ne_zero <| (by simp [M, hφ] : M w = 1).symm.trans <| by
    simpa [PiTensorProduct.lift.tprod] using congrArg (PiTensorProduct.lift M) h0

/-- For nonzero reference vectors `ξ v ≠ 0`, `restrictedTensorOf V ξ S` is injective. -/
theorem restrictedTensorOf_injective {k ι : Type*} [Field k] (V : ι → Type*)
    [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)] (ξ : ∀ v, V v) (hξ : ∀ v, ξ v ≠ 0)
    (S : Finset ι) : Function.Injective (restrictedTensorOf (k := k) V ξ S) := by
  classical
  intro z₁ z₂ hz; apply sub_eq_zero.mp; by_contra hne
  have h0 : piSplit (k := k) V (· ∈ S) (restrictedTensorOf (k := k) V ξ S (z₁ - z₂)).1 = 0 := by
    rw [map_sub, hz, sub_self]; simp
  simp only [restrictedTensorOf, codRestrict_apply, comp_apply, flip_apply, mk_apply,
    LinearEquiv.coe_coe, (piSplit (k := k) V (· ∈ S)).apply_symm_apply] at h0
  exact tmul_ne_zero (R := k) hne (tprod_ne_zero_of_ne_zero (k := k) _ _ fun v ↦ hξ v.1) h0

section RTRep
variable {k ι : Type*} [CommSemiring k] {G : ι → Type*} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] {V : ι → Type*} [∀ v, AddCommMonoid (V v)] [∀ v, Module k (V v)]
/-- Restricted tensor product representation `⨂'_v π_v` of `RestrictedGroup G K`. -/
def restrictedTensorRep (π : ∀ v, Representation k (G v) (V v)) (K : ∀ v, OpenSubgroup (G v))
    (ξ : ∀ v, V v) (hξK : ∀ᶠ v in cofinite, ∀ u ∈ K v, π v u (ξ v) = ξ v) :
    Representation k (RestrictedGroup G K) (RestrictedTensor k V ξ) where
  toFun g := ((PiTensorProduct.map fun v ↦ π v (g v)).comp
    (restrictedTensorSubmodule k V ξ).subtype).codRestrict _ fun x ↦ span_induction (p := fun z _ ↦
        PiTensorProduct.map (fun v ↦ π v (g v)) z ∈ restrictedTensorSubmodule k V ξ)
        (by rintro _ ⟨f, hf, rfl⟩; rw [map_tprod]; exact subset_span ⟨_, by
              filter_upwards [hf, g.2, hξK] with v hfv hgv hKv; rw [hfv, hKv (g v) hgv], rfl⟩)
        (by simp) (fun _ _ _ _ a b ↦ by rw [map_add]; exact Submodule.add_mem _ a b)
        (fun c _ _ ih ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ih) x.2
  map_one' := LinearMap.ext fun x ↦ Subtype.ext <| by
    change PiTensorProduct.map (fun v ↦ π v 1) x.1 = x.1; generalize x.1 = z
    induction z using induction_on with
    | smul_tprod _ _ => simp | add _ _ i₁ i₂ => simp only [map_add, i₁, i₂]
  map_mul' g h := LinearMap.ext fun x ↦ Subtype.ext <| by
    change PiTensorProduct.map (fun v ↦ π v (g v * h v)) x.1 =
      PiTensorProduct.map (fun v ↦ π v (g v)) (PiTensorProduct.map (fun v ↦ π v (h v)) x.1)
    generalize x.1 = z
    induction z using induction_on with
    | smul_tprod _ _ => simp [map_mul] | add _ _ i₁ i₂ => simp only [map_add, i₁, i₂]

/-- Underlying element of `⨂[k] v, V v` for the action of `restrictedTensorRep`. -/
@[simp] theorem restrictedTensorRep_apply_val (π : ∀ v, Representation k (G v) (V v))
    (K : ∀ v, OpenSubgroup (G v)) (ξ : ∀ v, V v)
    (hξK : ∀ᶠ v in cofinite, ∀ u ∈ K v, π v u (ξ v) = ξ v) (g : RestrictedGroup G K)
    (x : RestrictedTensor k V ξ) :
    (restrictedTensorRep π K ξ hξK g x : ⨂[k] v, V v) =
      PiTensorProduct.map (fun v ↦ π v (g v)) x.1 := by rfl

omit [∀ v, TopologicalSpace (G v)] in
/-- Finite external tensor product representation `⨂_{v ∈ S} π_v` of `∀ v : S, G v.1`. -/
def finiteProductRep (π : ∀ v, Representation k (G v) (V v)) (S : Finset ι) :
    Representation k (∀ v : S, G v.1) (⨂[k] v : S, V v.1) where
  toFun g := PiTensorProduct.map fun v : S ↦ π v.1 (g v)
  map_one' := PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp)
  map_mul' _ _ := PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp [map_mul])

omit [∀ v, TopologicalSpace (G v)] in
/-- Action of `finiteProductRep` on `⨂[k] v : S, V v.1`. -/
@[simp] theorem finiteProductRep_apply (π : ∀ v, Representation k (G v) (V v)) (S : Finset ι)
    (g : ∀ v : S, G v.1) (z : ⨂[k] v : S, V v.1) :
    finiteProductRep π S g z = PiTensorProduct.map (fun v : S ↦ π v.1 (g v)) z := by rfl

omit [∀ v, TopologicalSpace (G v)] in
/-- Equivariance of `restrictedTensorPush` for elements fixing `ξ` on `T \ S`. -/
theorem restrictedTensorPush_equivariant (π : ∀ v, Representation k (G v) (V v)) (ξ : ∀ v, V v)
    {S T : Finset ι}
    (hST : S ⊆ T) (g : ∀ v : T, G v.1) (hg : ∀ v : T, v.1 ∉ S → π v.1 (g v) (ξ v.1) = ξ v.1)
    (z : ⨂[k] v : S, V v.1) : finiteProductRep π T g (restrictedTensorPush V ξ hST z) =
      restrictedTensorPush V ξ hST (finiteProductRep π S (fun v : S ↦ g ⟨v.1, hST v.2⟩) z) := by
  classical
  induction z using induction_on with
  | smul_tprod c f =>
    simp only [map_smul]; congr 1
    change PiTensorProduct.map _ (restrictedTensorPush V ξ hST (tprod k f)) =
      restrictedTensorPush V ξ hST (PiTensorProduct.map _ (tprod k f))
    rw [restrictedTensorPush_tprod, map_tprod, map_tprod, restrictedTensorPush_tprod]
    congr 1; funext v
    by_cases hv : v.1 ∈ S <;> [simp [hv]; simp [hv, hg v hv]]
  | add _ _ i₁ i₂ => simp only [map_add, i₁, i₂]

/-- Action of `restrictedTensorRep` on `restrictedTensorOf` when `g` fixes `ξ` off `S`. -/
theorem restrictedTensorRep_of (π : ∀ v, Representation k (G v) (V v)) (K : ∀ v, OpenSubgroup (G v))
    (ξ : ∀ v, V v) (hξK : ∀ᶠ v in cofinite, ∀ u ∈ K v, π v u (ξ v) = ξ v) (S : Finset ι)
    (g : RestrictedGroup G K) (hg : ∀ v, v ∉ S → π v (g v) (ξ v) = ξ v) (z : ⨂[k] v : S, V v.1) :
    restrictedTensorRep π K ξ hξK g (restrictedTensorOf V ξ S z) =
      restrictedTensorOf V ξ S (finiteProductRep π S (fun v : S ↦ g v.1) z) := by
  classical
  induction z using induction_on with
  | smul_tprod c f =>
    simp only [map_smul]; congr 1; apply Subtype.ext
    change PiTensorProduct.map (fun v ↦ π v (g v)) (restrictedTensorOf V ξ S (tprod k f)).1 =
      (restrictedTensorOf V ξ S (PiTensorProduct.map (fun v : S ↦ π v.1 (g v.1)) (tprod k f))).1
    rw [restrictedTensorOf_tprod, map_tprod, map_tprod, restrictedTensorOf_tprod]; congr 1; funext v
    by_cases hv : v ∈ S <;> [simp [hv]; simp [hv, hg v hv]]
  | add _ _ i₁ i₂ => simp only [map_add, i₁, i₂]
end RTRep

section PiOpenHelpers
variable {α : Type*} [Finite α] {H : α → Type*} [∀ a, Group (H a)] [∀ a, TopologicalSpace (H a)]
/-- Product open subgroup `∏_a U_a` in a finite product of topological groups. -/
def piOpenSubgroup (U : ∀ a, OpenSubgroup (H a)) : OpenSubgroup (∀ a, H a) :=
  ⟨Subgroup.pi Set.univ fun a ↦ (U a).toSubgroup,
   isOpen_set_pi Set.finite_univ fun a _ ↦ (U a).isOpen⟩

/-- Membership criterion for `piOpenSubgroup`. -/
@[simp] theorem mem_piOpenSubgroup {U : ∀ a, OpenSubgroup (H a)} {g : ∀ a, H a} :
    g ∈ piOpenSubgroup U ↔ ∀ a, g a ∈ U a := by
  exact ⟨fun h a ↦ h a trivial, fun h a _ ↦ h a⟩

/-- Underlying set of `piOpenSubgroup U`. -/
@[simp] theorem coe_piOpenSubgroup (U : ∀ a, OpenSubgroup (H a)) :
    (piOpenSubgroup U : Set (∀ a, H a)) = Set.univ.pi fun a ↦ (U a : Set (H a)) := by rfl

/-- A finite product of nonarchimedean groups is nonarchimedean. -/
theorem nonarchimedeanGroup_pi (H : α → Type*) [∀ a, Group (H a)] [∀ a, TopologicalSpace (H a)]
    [∀ a, NonarchimedeanGroup (H a)] : NonarchimedeanGroup (∀ a, H a) :=
  ⟨fun _ hΩ ↦ by
    rw [nhds_pi, Filter.mem_pi] at hΩ; obtain ⟨I, _, t, ht, hsub⟩ := hΩ
    choose U hU using fun a ↦ NonarchimedeanGroup.is_nonarchimedean (t a) (ht a)
    exact ⟨piOpenSubgroup U, fun g hg ↦ hsub fun a _ ↦ hU a (hg a trivial)⟩⟩
end PiOpenHelpers

section AwayAndFinProd
variable {ι : Type*} {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  (K : ∀ v, OpenSubgroup (G v))
private def awEq (S : Finset ι) : RestrictedGroup G K ≃* (∀ v : S, G v.1) × RGA K S :=
  awayDecomposition (S : Set ι) S.finite_toSet (fun v ↦ (K v).toSubgroup)

private def mFin (S : Finset ι) : (∀ v : S, G v.1) →* RestrictedGroup G K :=
  (awEq K S).symm.toMonoidHom.comp (MonoidHom.inl _ _)

private theorem mFinM (S : Finset ι) (g : ∀ v : S, G v.1) (v : S) : mFin K S g v.1 = g v :=
  awayDecomposition_symm_apply_of_mem (S : Set ι) S.finite_toSet _ (g, 1) v.1 v.2

private theorem mFinN (S : Finset ι) (g : ∀ v : S, G v.1) {v : ι} (hv : v ∉ S) : mFin K S g v = 1 :=
  awayDecomposition_symm_apply_of_notMem (S : Set ι) S.finite_toSet _ (g, 1) v hv

private theorem admEq {k H₁ H₂ V : Type*} [Field k] [Group H₁] [Group H₂] [TopologicalSpace H₁]
    [TopologicalSpace H₂] [AddCommGroup V] [Module k V] {ρ : Representation k H₁ V}
    (hadm : ρ.IsAdmissible) (φ : H₂ ≃* H₁) (hφ : Continuous φ) (hφs : Continuous φ.symm) :
    Representation.IsAdmissible (ρ.comp φ.toMonoidHom) :=
  isAdmissible_iff.mpr ⟨smC hadm.isSmooth φ.toMonoidHom hφ, fun K hKc ↦ by
    let K' : OpenSubgroup H₁ := K.comap φ.symm.toMonoidHom hφs
    have hK'c : IsCompact (K' : Set H₁) := (by ext g; exact ⟨fun hg ↦ ⟨φ.symm g, hg,
      φ.apply_symm_apply g⟩, fun ⟨h, hh, he⟩ ↦ by simpa [K', ← he] using hh⟩ :
        (K' : Set H₁) = φ '' (K : Set H₂)) ▸ hKc.image hφ
    have := hadm.finite_invariants K' hK'c
    exact Module.Finite.equiv (invE (ρ₁ := ρ.comp φ.toMonoidHom) (ρ₂ := ρ) (.refl _) (U₁ := K)
      (U₂ := K') (fun g ↦ by simp [K'])).symm⟩

private def insEq [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S) :
    (∀ v : (insert a S : Finset ι), G v.1) ≃* G a × (∀ v : S, G v.1) where
  toFun g := (g ⟨a, mem_insert_self a S⟩, fun v ↦ g ⟨v.1, mem_insert_of_mem v.2⟩)
  invFun p v := if hv : v.1 = a then hv.symm ▸ p.1
    else p.2 ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩
  left_inv g := funext fun v ↦ by
    by_cases hv : v.1 = a
    · cases v with | mk x hx => simp only at hv; subst hv; simp
    · simp [hv]
  right_inv p := Prod.ext (by simp) (funext fun v ↦ by
    have : v.1 ≠ a := fun h ↦ ha (h ▸ v.2); simp [this])
  map_mul' _ _ := rfl

private theorem insPi [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S)
    (U : ∀ v, OpenSubgroup (G v)) (g : ∀ v : (insert a S : Finset ι), G v.1) :
    g ∈ piOpenSubgroup (fun v : (insert a S : Finset ι) ↦ U v.1) ↔
      insEq ha g ∈ (U a).prod (piOpenSubgroup fun v : S ↦ U v.1) :=
  ⟨fun hg ↦ ⟨hg ⟨a, mem_insert_self a S⟩ trivial,
      fun v _ ↦ hg ⟨v.1, mem_insert_of_mem v.2⟩ trivial⟩,
   fun ⟨h1, h2⟩ v _ ↦ by
    by_cases hv : v.1 = a
    · cases v with | mk x hx => simp only at hv; subst hv; exact h1
    · exact h2 ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩ trivial⟩

private theorem cIns [DecidableEq ι] {a : ι} {S : Finset ι} (ha : a ∉ S) :
    Continuous (insEq (G := G) ha) ∧ Continuous (insEq (G := G) ha).symm :=
  ⟨(continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _), continuous_pi fun v ↦ by
    by_cases hv : v.1 = a
    · cases v with | mk x hx => simp only at hv; subst hv; simpa [insEq] using continuous_fst
    · exact (funext fun p ↦ by simp [insEq, hv] : (fun p : G a × (∀ w : S, G w.1) ↦
        (insEq ha).symm p v) = (fun q : ∀ w : S, G w.1 ↦
        q ⟨v.1, (mem_insert.mp v.2).resolve_left hv⟩) ∘ Prod.snd) ▸
        (continuous_apply _).comp continuous_snd⟩

private def fp0 {k : Type*} [CommSemiring k] {V : ι → Type*} [∀ v, AddCommMonoid (V v)]
    [∀ v, Module k (V v)] (π : ∀ v, Representation k (G v) (V v)) :
    (finiteProductRep π ∅).Equiv (Representation.trivial k (∀ v : (∅ : Finset ι), G v.1) k) :=
  have : IsEmpty (∅ : Finset ι) := ⟨fun v ↦ notMem_empty v.1 v.2⟩
  Representation.Equiv.mk (isEmptyEquiv (ι := (∅ : Finset ι))) fun _ ↦
    PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp [finiteProductRep])

private def fpIns [DecidableEq ι] {k : Type*} [CommSemiring k] {V : ι → Type*}
    [∀ v, AddCommMonoid (V v)] [∀ v, Module k (V v)] (π : ∀ v, Representation k (G v) (V v))
    {a : ι} {S : Finset ι} (ha : a ∉ S) : (finiteProductRep π (insert a S)).Equiv
      (((π a) ⊠ (finiteProductRep π S)).comp (insEq ha).toMonoidHom) := by
  let e1 := piSplit (k := k) (fun v : (insert a S : Finset ι) ↦ V v.1) (fun v ↦ v.1 = a)
  have : Subsingleton {v : (insert a S : Finset ι) // v.1 = a} :=
    ⟨fun x y ↦ Subtype.ext (Subtype.ext (x.2.trans y.2.symm))⟩
  let eL : (⨂[k] v : {v : (insert a S : Finset ι) // v.1 = a}, V v.1.1) ≃ₗ[k] V a :=
    subsingletonEquiv (⟨⟨a, mem_insert_self a S⟩, rfl⟩ : {v : (insert a S : Finset ι) // v.1 = a})
  let eqR : {v : (insert a S : Finset ι) // v.1 ≠ a} ≃ S :=
    ⟨fun v ↦ ⟨v.1.1, (mem_insert.mp v.1.2).resolve_left v.2⟩,
     fun v ↦ ⟨⟨v.1, mem_insert_of_mem v.2⟩, fun h ↦ ha (h ▸ v.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eR := PiTensorProduct.reindex k
    (fun v : {v : (insert a S : Finset ι) // v.1 ≠ a} ↦ V v.1.1) eqR
  refine Representation.Equiv.mk (e1.trans (TensorProduct.congr eL eR)) fun g ↦
    PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
  change TensorProduct.congr eL eR (e1 (PiTensorProduct.map (fun v ↦ π v.1 (g v)) (tprod k f))) =
    ((π a) ⊠ (finiteProductRep π S)) (insEq ha g) (TensorProduct.congr eL eR (e1 (tprod k f)))
  rw [map_tprod, piSplit_tprod, piSplit_tprod]
  simp only [congr_tmul, eL, eR, eqR, subsingletonEquiv_apply_tprod, reindex_tprod,
    externalTensor_apply_tmul, insEq, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  change _ = _ ⊗ₜ[k] PiTensorProduct.map _ (tprod k _); rw [map_tprod]; rfl
section FPProps
variable {k : Type*} [Field k] [∀ v, NonarchimedeanGroup (G v)] [∀ v, LocallyCompactSpace (G v)]
  {V : ι → Type*} [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)]
/-- Finite external tensor product of admissible representations is admissible. -/
theorem isAdmissible_finiteProductRep (π : ∀ v, Representation k (G v) (V v))
    (hadm : ∀ v, (π v).IsAdmissible) (S : Finset ι) : (finiteProductRep π S).IsAdmissible := by
  classical
  induction S using Finset.induction with
  | empty =>
    exact (isAdmissible_iff.mpr ⟨isSmooth_trivial (k := k) (G := ∀ v : (∅ : Finset ι), G v.1)
      (V := k), fun _ _ ↦ inferInstance⟩).of_equiv (fp0 π).symm
  | @insert a S ha ih =>
    have := nonarchimedeanGroup_pi (fun v : S ↦ G v.1)
    exact (admEq (isAdmissible_externalTensor (hadm a) ih) (insEq ha) (cIns ha).1
      (cIns ha).2).of_equiv (fpIns π ha).symm

/-- Finite external tensor product of irreducible admissible representations is irreducible. -/
theorem isIrreducible_finiteProductRep [IsAlgClosed k] (π : ∀ v, Representation k (G v) (V v))
    (hadm : ∀ v, (π v).IsAdmissible) (hirr : ∀ v, (π v).IsIrreducible) (S : Finset ι) :
    (finiteProductRep π S).IsIrreducible := by
  classical
  induction S using Finset.induction with
  | empty => exact (fp0 π).symm.isIrreducible isIrreducible_trivial_self
  | @insert a S ha ih =>
    exact (fpIns π ha).symm.isIrreducible <| irrEq
      (isIrreducible_externalTensor_of_isAdmissible (hadm a) (hirr a) ih) (insEq ha)

omit [∀ v, NonarchimedeanGroup (G v)] [∀ v, LocallyCompactSpace (G v)] in
/-- Dimension of product-open-subgroup invariants of `finiteProductRep` is multiplicative. -/
theorem finrank_invariants_finiteProductRep (π : ∀ v, Representation k (G v) (V v)) (S : Finset ι)
    (U : ∀ v, OpenSubgroup (G v)) :
    finrank k (invariants ((finiteProductRep π S).comp
        (piOpenSubgroup fun v : S ↦ U v.1).toSubgroup.subtype)) =
      ∏ v ∈ S, finrank k (invariants ((π v).comp (U v).toSubgroup.subtype)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    have ht : invariants ((finiteProductRep π ∅).comp
        (piOpenSubgroup fun v : (∅ : Finset ι) ↦ U v.1).toSubgroup.subtype) = ⊤ :=
      eq_top_iff.mpr fun _ _ ⟨g, _⟩ ↦ by
        have hg1 : g = 1 := funext fun v ↦ False.elim (notMem_empty v.1 v.2)
        change finiteProductRep π ∅ g _ = _; rw [hg1, map_one]; rfl
    rw [ht, finrank_top, (fp0 π).toLinearEquiv.finrank_eq, finrank_self, prod_empty]
  | @insert a S ha ih =>
    rw [(invE (fpIns π ha) (insPi ha U)).finrank_eq,
      ← (externalTensorInvariantsEquiv (π a) (finiteProductRep π S) (U a)
        (piOpenSubgroup fun v : S ↦ U v.1)).finrank_eq,
      finrank_tensorProduct, ih, prod_insert ha]

/-- Over an algebraically closed field, `⨂'_v π_v` of irred. admissible reps is irreducible. -/
theorem isIrreducible_restrictedTensorRep [IsAlgClosed k] (π : ∀ v, Representation k (G v) (V v))
    (K : ∀ v, OpenSubgroup (G v)) (ξ : ∀ v, V v) (hξne : ∀ v, ξ v ≠ 0)
    (hξK : ∀ᶠ v in cofinite, ∀ u ∈ K v, π v u (ξ v) = ξ v)
    (hadm : ∀ v, (π v).IsAdmissible) (hirr : ∀ v, (π v).IsIrreducible) :
    (restrictedTensorRep π K ξ hξK).IsIrreducible := by
  classical
  have : Nontrivial (RestrictedTensor k V ξ) := ⟨⟨⟨tprod k ξ, subset_span
    ⟨ξ, Eventually.of_forall fun _ ↦ rfl, rfl⟩⟩, 0,
    fun h ↦ tprod_ne_zero_of_ne_zero V ξ hξne (congrArg Subtype.val h)⟩⟩
  refine ⟨fun P ↦ or_iff_not_imp_left.mpr fun hPbot ↦ ?_⟩
  obtain ⟨x₀, hx₀P, hx₀ne⟩ := exists_mem_ne_zero_of_ne_bot (hPbot <| toSubmodule_injective ·)
  obtain ⟨S₀, _, z₀, hz₀⟩ := exists_restrictedTensorOf V ξ x₀ ∅
  apply toSubmodule_injective; rw [toSubmodule_top, eq_top_iff]
  intro y _; obtain ⟨T, hS₀T, w, rfl⟩ := exists_restrictedTensorOf V ξ y S₀
  let Q : Subrepresentation (finiteProductRep π T) :=
    ⟨P.toSubmodule.comap (restrictedTensorOf V ξ T),
    fun g z hz ↦ by
      change restrictedTensorOf V ξ T (finiteProductRep π T g z) ∈ P.toSubmodule
      have hact := restrictedTensorRep_of π K ξ hξK T (mFin K T g)
        (fun v hv ↦ by rw [mFinN K T g hv, map_one]; rfl) z
      rw [(funext fun v ↦ mFinM K T g v : (fun v : T ↦ mFin K T g v.1) = g)] at hact
      rw [← hact]; exact P.apply_mem_toSubmodule (mFin K T g) hz⟩
  have hQtop : Q = ⊤ :=
    ((isIrreducible_finiteProductRep π hadm hirr T).eq_bot_or_eq_top Q).resolve_left fun hbot ↦
    hx₀ne <| by
      have hm : restrictedTensorPush V ξ hS₀T z₀ ∈ Q.toSubmodule := by
        change restrictedTensorOf V ξ T (restrictedTensorPush V ξ hS₀T z₀) ∈ P.toSubmodule
        rw [restrictedTensorOf_push, hz₀]; exact hx₀P
      rw [hbot] at hm; rw [← hz₀, ← restrictedTensorOf_push V ξ hS₀T, hm, map_zero]
  exact show w ∈ Q.toSubmodule by rw [hQtop]; trivial
end FPProps
end AwayAndFinProd
end RestrictedTensorProduct

end PaperLib.SmoothAdmissible
