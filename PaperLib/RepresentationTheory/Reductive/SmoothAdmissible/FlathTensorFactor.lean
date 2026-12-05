/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.FlathRestrictedTensor

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition
import TauCeti.Topology.Algebra.RestrictedProduct.Box
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Flath's Restricted Tensor Product Factorization Theorem
Unique restricted tensor product factorization of irreducible admissible representations
(Flath, PSPM 33.1, 1979, 179--183; Bump, CSAM 55, 1997, §3.3), together with concrete
zero-binder ground witnesses and drop-one sharpness counterexamples.
-/

public section
noncomputable section
open Filter Topology TensorProduct Finset
open Representation (invariants IntertwiningMap isSmooth_iff isAdmissible_iff isSmooth_trivial
  isSmooth_of_discreteTopology isAdmissible_of_finite externalTensor_apply_tmul
  asAlgebraHom_single irreducible_iff_isSimpleModule_asModule isIrreducible_trivial_self)
open Subrepresentation (toSubmodule_injective toSubmodule_top)
open PiTensorProduct (tprod map_tprod reindex_tprod subsingletonEquiv
  subsingletonEquiv_apply_tprod tmulEquivDep tmulEquivDep_symm_apply isEmptyEquiv induction_on)
open TensorProduct (lid rid inductionOn comm assoc)
open TauCeti (awayDecomposition awayDecomposition_fst awayDecomposition_snd
  awayDecomposition_symm_apply_of_mem awayDecomposition_symm_apply_of_notMem tmul_ne_zero
  tensor_eq_zero_of_forall_rTensor_eq_zero continuous_awayDecomposition
  continuous_awayDecomposition_symm)
open Submodule (span eq_top_of_finrank_eq mem_span_singleton)
open Module (finrank finrank_pos finrank_tensorProduct nontrivial_of_finrank_pos
  nontrivial_of_finrank_eq_succ)
open Module.Projective (exists_dual_eq_one)
open LinearMap (comp_apply)
open scoped RestrictedProduct MonoidAlgebra
namespace PaperLib.SmoothAdmissible

local infixl:70 " ⊠ " => Representation.externalTensor

section FactorPlumbing
variable {k G H V W : Type*}
section RingPlumbing
variable [CommRing k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
private abbrev iSub (ρ : Representation k G V) (U : OpenSubgroup G) :=
  invariants (ρ.comp U.toSubgroup.subtype)

private theorem memInv {ρ : Representation k G V} {U : OpenSubgroup G} {v : V}
    (hv : v ∈ iSub ρ U) {u : G} (hu : u ∈ U) : ρ u v = v := hv ⟨u, hu⟩
end RingPlumbing
private abbrev iDim [Field k] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (U : OpenSubgroup G) := finrank k (iSub ρ U)
section SemiringPlumbing
variable [Semiring k] [Group G] [Group H] [AddCommMonoid V] [Module k V] [AddCommMonoid W]
  [Module k W]
private theorem mRho {ρ : Representation k G V} {σ : Representation k G W}
    (f : IntertwiningMap ρ σ) (g : G) (v : V) : f (ρ g v) = σ g (f v) :=
  IntertwiningMap.isIntertwining ρ σ f g v

private theorem eRho {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (g : G) (v : V) : e (ρ g v) = σ g (e v) :=
  IntertwiningMap.isIntertwining ρ σ e.toIntertwiningMap g v

private def eComp {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ)
    (φ : H →* G) : Representation.Equiv (ρ.comp φ) (σ.comp φ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g ↦ e.isIntertwining' (φ g)
end SemiringPlumbing
private theorem eInl {G₁ G₂ V₁ V₂ : Type*} [CommSemiring k] [Group G₁] [Group G₂]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂] (ρ₁ : Representation k G₁ V₁)
    (ρ₂ : Representation k G₂ V₂) (g₁ : G₁) : (ρ₁ ⊠ ρ₂) (g₁, 1) = (ρ₁ g₁).rTensor V₂ :=
  TensorProduct.ext' fun _ _ ↦ by simp

private theorem rConj {A B C N : Type*} [CommSemiring k] [AddCommMonoid A] [Module k A]
    [AddCommMonoid B] [Module k B] [AddCommMonoid C] [Module k C] [AddCommMonoid N] [Module k N]
    (e : A ≃ₗ[k] B ⊗[k] C) (T : Module.End k A) (S : Module.End k B)
    (h : ∀ u, e (T u) = S.rTensor C (e u)) (t : A ⊗[k] N) :
    ((e.rTensor N).trans (assoc k B C N)) (T.rTensor N t) =
      S.rTensor (C ⊗[k] N) (((e.rTensor N).trans (assoc k B C N)) t) := by
  induction t using inductionOn with
  | tmul u n =>
    change assoc k B C N (e (T u) ⊗ₜ[k] n) = S.rTensor (C ⊗[k] N) (assoc k B C N (e u ⊗ₜ[k] n))
    rw [h u]; generalize e u = y
    induction y using inductionOn with | tmul _ _ => simp | add _ _ a b => simp [add_tmul, a, b]
  | add _ _ a b => simp only [map_add, a, b]
section FieldPlumbing
variable [Field k] [AddCommGroup V] [Module k V]
private theorem tInj [AddCommGroup W] [Module k W] {y : W} (hy : y ≠ 0) :
    Function.Injective ((TensorProduct.mk k V W).flip y) := fun _ _ h ↦ sub_eq_zero.mp <|
  by_contra fun hn ↦ tmul_ne_zero (R := k) hn hy (by rw [sub_tmul]; exact sub_eq_zero.mpr h)

private theorem irrEq [Group G] [Group H] {ρ : Representation k G V} (h : ρ.IsIrreducible)
    (φ : H ≃* G) : Representation.IsIrreducible (ρ.comp φ.toMonoidHom) :=
  have := h.nontrivial; ⟨fun P ↦ (h.eq_bot_or_eq_top ⟨P.toSubmodule, fun g x hx ↦ by
    simpa using P.apply_mem_toSubmodule (φ.symm g) hx⟩).imp
    (toSubmodule_injective <| congrArg (·.toSubmodule) ·)
    (toSubmodule_injective <| congrArg (·.toSubmodule) ·)⟩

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

private theorem smC [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) (φ : H →* G) (hφ : Continuous φ) :
    Representation.IsSmooth (ρ.comp φ) :=
  isSmooth_iff.mpr fun v ↦ let ⟨U, hU⟩ := isSmooth_iff.mp hρ v; ⟨U.comap φ hφ, fun _ hh ↦ hU _ hh⟩

private def invE [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H] [AddCommGroup W]
    [Module k W] {ρ₁ : Representation k G V} {ρ₂ : Representation k H W} {φ : G ≃* H}
    (e : ρ₁.Equiv (ρ₂.comp φ.toMonoidHom)) {U₁ : OpenSubgroup G} {U₂ : OpenSubgroup H}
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

private theorem admEq [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {ρ : Representation k G V} (hadm : ρ.IsAdmissible) (φ : H ≃* G) (hφ : Continuous φ)
    (hφs : Continuous φ.symm) : Representation.IsAdmissible (ρ.comp φ.toMonoidHom) :=
  isAdmissible_iff.mpr ⟨smC hadm.isSmooth φ.toMonoidHom hφ, fun K hKc ↦ by
    let K' : OpenSubgroup G := K.comap φ.symm.toMonoidHom hφs
    have hK'c : IsCompact (K' : Set G) := (by ext g; exact ⟨fun hg ↦ ⟨φ.symm g, hg,
      φ.apply_symm_apply g⟩, fun ⟨h, hh, he⟩ ↦ by simpa [K', ← he] using hh⟩ :
        (K' : Set G) = φ '' (K : Set H)) ▸ hKc.image hφ
    have := hadm.finite_invariants K' hK'c
    exact Module.Finite.equiv (invE (ρ₁ := ρ.comp φ.toMonoidHom) (ρ₂ := ρ) (.refl _) (U₁ := K)
      (U₂ := K') (fun g ↦ by simp [K'])).symm⟩
end FieldPlumbing
private def piSplit {k ι : Type*} [CommSemiring k] (V : ι → Type*) [∀ i, AddCommMonoid (V i)]
    [∀ i, Module k (V i)] (p : ι → Prop) [DecidablePred p] :
    (⨂[k] i, V i) ≃ₗ[k] (⨂[k] i : {i // p i}, V i.1) ⊗[k] (⨂[k] i : {i // ¬ p i}, V i.1) :=
  (PiTensorProduct.reindex k V (Equiv.sumCompl p).symm).trans
    (tmulEquivDep k (fun j : {i // p i} ⊕ {i // ¬ p i} ↦ V (Equiv.sumCompl p j))).symm

private theorem piSplit_tprod {k ι : Type*} [CommSemiring k] (V : ι → Type*)
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)] (p : ι → Prop) [DecidablePred p]
    (f : ∀ i, V i) : piSplit V p (tprod k f) =
      (tprod k fun i : {i // p i} ↦ f i.1) ⊗ₜ[k] (tprod k fun i : {i // ¬ p i} ↦ f i.1) := by
  change (tmulEquivDep k _).symm (PiTensorProduct.reindex k V (Equiv.sumCompl p).symm (tprod k f)) =
    _; rw [reindex_tprod, tmulEquivDep_symm_apply]; rfl
section AwayPlumbing
variable {ι : Type*} {G : ι → Type*} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  (K : ∀ v, OpenSubgroup (G v))
private abbrev RGA (S : Finset ι) := RestrictedGroup (fun v : {v // v ∉ S} ↦ G v.1) (fun v ↦ K v.1)

private def boxE := openSubgroupBox K ∅ fun v ↦ False.elim (notMem_empty v.1 v.2)

@[simp] private theorem mBoxE {K : ∀ v, OpenSubgroup (G v)} {x : RestrictedGroup G K} :
    x ∈ boxE K ↔ ∀ v, x v ∈ K v := by simp [boxE, mem_openSubgroupBox]

private theorem lcRG [∀ v, IsTopologicalGroup (G v)]
    (hK : ∀ v, IsCompact (K v : Set (G v))) : LocallyCompactSpace (RestrictedGroup G K) :=
  have : Fact (∀ v, IsOpen ((K v).toSubgroup : Set (G v))) := ⟨fun v ↦ (K v).isOpen⟩
  have : ∀ v, CompactSpace (K v).toSubgroup := fun v ↦ isCompact_iff_compactSpace.mp (hK v)
  inferInstance

private theorem tgRG [∀ v, IsTopologicalGroup (G v)] : IsTopologicalGroup (RestrictedGroup G K) :=
  have : Fact (∀ v, IsOpen ((K v).toSubgroup : Set (G v))) := ⟨fun v ↦ (K v).isOpen⟩; inferInstance

private def awEq (S : Finset ι) : RestrictedGroup G K ≃* (∀ v : S, G v.1) × RGA K S :=
  awayDecomposition (S : Set ι) S.finite_toSet (fun v ↦ (K v).toSubgroup)

@[simp] private theorem aw1 (S : Finset ι) (x) (v : S) :
    (awEq K S x).1 v = x v.1 := awayDecomposition_fst (S : Set ι) S.finite_toSet _ x v

@[simp] private theorem aw2 (S : Finset ι) (x) (v : {v // v ∉ S}) :
    (awEq K S x).2 v = x v.1 := awayDecomposition_snd (S : Set ι) S.finite_toSet _ x v

private def mFin (S : Finset ι) : (∀ v : S, G v.1) →* RestrictedGroup G K :=
  (awEq K S).symm.toMonoidHom.comp (MonoidHom.inl _ _)

private theorem mFinM (S : Finset ι) (g : ∀ v : S, G v.1) (v : S) : mFin K S g v.1 = g v :=
  awayDecomposition_symm_apply_of_mem (S : Set ι) S.finite_toSet _ (g, 1) v.1 v.2

private theorem mFinN (S : Finset ι) (g : ∀ v : S, G v.1) {v : ι} (hv : v ∉ S) : mFin K S g v = 1 :=
  awayDecomposition_symm_apply_of_notMem (S : Set ι) S.finite_toSet _ (g, 1) v hv

private def mSgl (a : ι) : G a →* RestrictedGroup G K := by
  classical
  exact ⟨⟨fun g ↦ RestrictedProduct.mk (fun v ↦ if hv : v = a then hv ▸ g else 1) <|
            (eventually_cofinite.mpr (by simp)).mono fun v (hv : v ≠ a) ↦ by simp [hv],
          by ext v; by_cases hv : v = a <;> [subst hv; simp [hv]]; simp⟩,
         fun g h ↦ by ext v; by_cases hv : v = a <;> [subst hv; simp [hv]]; simp⟩

@[simp] private theorem mSglS (a : ι) (g : G a) : mSgl K a g a = g := by unfold mSgl; simp

@[simp] private theorem mSglN {a v : ι} (h : v ≠ a) (g : G a) : mSgl K a g v = 1 := by
  unfold mSgl; simp [h]

private theorem awBox (S : Finset ι) (U : ∀ v : S, OpenSubgroup (G v.1))
    (x : RestrictedGroup G K) : x ∈ openSubgroupBox K S U ↔
      awEq K S x ∈ (piOpenSubgroup U).prod (boxE (fun v : {v // v ∉ S} ↦ K v.1)) := by
  rw [mem_openSubgroupBox]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨mem_piOpenSubgroup.mpr fun v ↦ by simpa using h1 v,
      mBoxE.mpr fun v ↦ by simpa using h2 v.1 v.2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ by simpa using (mem_piOpenSubgroup.mp h1) v,
      fun v hv ↦ by simpa using mBoxE.mp h2 ⟨v, hv⟩⟩⟩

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
    PiTensorProduct.ext (MultilinearMap.ext fun _ ↦ by simp)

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
  change TensorProduct.congr eL eR (e1 (finiteProductRep π (insert a S) g (tprod k f))) =
    ((π a) ⊠ (finiteProductRep π S)) (insEq ha g) (TensorProduct.congr eL eR (e1 (tprod k f)))
  rw [finiteProductRep_apply, map_tprod, piSplit_tprod, piSplit_tprod]
  simp only [congr_tmul, eL, eR, eqR, subsingletonEquiv_apply_tprod, reindex_tprod,
    externalTensor_apply_tmul, insEq, MulEquiv.coe_mk, Equiv.coe_fn_mk, finiteProductRep_apply,
    map_tprod]; rfl
end AwayPlumbing
end FactorPlumbing

/-! ### Section 5: Flath's Restricted Tensor Product Factorization Theorem -/
section FlathFactorization
/-- **Uniqueness of restricted tensor product factorization**: if `⨂'_v π_v ≃ ⨂'_v π'_v` with all
local factors irreducible and nonzero reference vectors, then `π_v ≃ π'_v` at every place `v`. -/
theorem flath_restrictedTensor_unique {k ι : Type*} [Field k] {G : ι → Type*} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] (K : ∀ v, OpenSubgroup (G v)) {V V' : ι → Type*}
    [∀ v, AddCommGroup (V v)] [∀ v, Module k (V v)] [∀ v, AddCommGroup (V' v)]
    [∀ v, Module k (V' v)] (π : ∀ v, Representation k (G v) (V v))
    (π' : ∀ v, Representation k (G v) (V' v)) (ξ : ∀ v, V v) (ξ' : ∀ v, V' v) (hξ : ∀ v, ξ v ≠ 0)
    (hξK : ∀ᶠ v in cofinite, ∀ u ∈ K v, π v u (ξ v) = ξ v)
    (hξK' : ∀ᶠ v in cofinite, ∀ u ∈ K v, π' v u (ξ' v) = ξ' v)
    (hirr : ∀ v, (π v).IsIrreducible) (hirr' : ∀ v, (π' v).IsIrreducible)
    (e : (restrictedTensorRep π K ξ hξK).Equiv (restrictedTensorRep π' K ξ' hξK')) (v₀ : ι) :
    Nonempty ((π v₀).Equiv (π' v₀)) := by
  classical
  have : Subsingleton ({v₀} : Finset ι) :=
    ⟨fun x y ↦ Subtype.ext ((mem_singleton.mp x.2).trans (mem_singleton.mp y.2).symm)⟩
  have : Subsingleton {v : ι // v = v₀} := ⟨fun x y ↦ Subtype.ext (x.2.trans y.2.symm)⟩
  let I0 : V v₀ ≃ₗ[k] (⨂[k] v : ({v₀} : Finset ι), V v.1) :=
    (subsingletonEquiv (⟨v₀, mem_singleton_self v₀⟩ : ({v₀} : Finset ι)) : _ ≃ₗ[k] V v₀).symm
  let J0 : (⨂[k] v : {v : ι // v = v₀}, V' v.1) ≃ₗ[k] V' v₀ :=
    subsingletonEquiv (⟨v₀, rfl⟩ : {v : ι // v = v₀})
  let P0 := (piSplit (k := k) V' (· = v₀)).trans (J0.rTensor _)
  let of := restrictedTensorOf (k := k) V ξ {v₀}
  refine equiv_of_injective_rTensor (hirr v₀) (hirr' v₀) (P0.toLinearMap ∘ₗ
    (restrictedTensorSubmodule k V' ξ').subtype ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ of ∘ₗ
    I0.toLinearMap) (P0.injective.comp (Subtype.val_injective.comp (e.injective.comp
      ((restrictedTensorOf_injective V ξ hξ {v₀}).comp I0.injective)))) fun g x ↦ ?_
  have hI0 : ∀ y, I0 y = tprod k (fun v : ({v₀} : Finset ι) ↦ (mem_singleton.mp v.2).symm ▸ y) :=
    fun y ↦ I0.symm.injective (by simp [I0])
  have h1 : of (I0 (π v₀ g x)) = restrictedTensorRep π K ξ hξK (mSgl K v₀ g) (of (I0 x)) := by
    rw [restrictedTensorRep_of π K ξ hξK {v₀} _ (fun v hv ↦ by
      rw [mSglN K (by simpa using hv), map_one]; rfl)]
    congr 1; rw [hI0, hI0, finiteProductRep_apply, map_tprod]
    congr 1; funext ⟨y, hy⟩; obtain rfl := mem_singleton.mp hy; simp
  change P0 (e (of (I0 (π v₀ g x)))).1 = (π' v₀ g).rTensor _ (P0 (e (of (I0 x))).1)
  rw [h1, eRho e (mSgl K v₀ g), restrictedTensorRep_apply_val]
  generalize (e (of (I0 x))).1 = w; induction w using induction_on with
  | smul_tprod c f =>
    simp only [map_smul]; congr 1
    change (J0.rTensor _) (piSplit V' (· = v₀) (PiTensorProduct.map _ (tprod k f))) =
      (π' v₀ g).rTensor _ ((J0.rTensor _) (piSplit V' (· = v₀) (tprod k f)))
    rw [map_tprod, piSplit_tprod, piSplit_tprod]
    simp only [LinearEquiv.rTensor_tmul, LinearMap.rTensor_tmul, J0,
      subsingletonEquiv_apply_tprod, mSglS]; congr 2; funext v; simp [mSglN K v.2]
  | add _ _ a b => simp only [map_add, a, b]

section FlathCore
universe u v w uι
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {ι : Type uι} {G : ι → Type v}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, NonarchimedeanGroup (G i)]
  [∀ i, LocallyCompactSpace (G i)] (K : ∀ i, OpenSubgroup (G i)) {V : Type w} [AddCommGroup V]
  [Module k V] {ρ : Representation k (RestrictedGroup G K) V}
private def sMul (i : ι) : (∀ v : ({i} : Finset ι), G v.1) ≃* G i :=
  ⟨⟨fun f ↦ f ⟨i, mem_singleton_self i⟩, fun g v ↦ (mem_singleton.mp v.2).symm ▸ g,
    fun f ↦ funext fun ⟨_, hx⟩ ↦ by obtain rfl := mem_singleton.mp hx; rfl, fun _ ↦ rfl⟩,
   fun _ _ ↦ rfl⟩

private def sFin [DecidableEq ι] (S : Finset ι) (v : S) (g : G v.1) : ∀ w : S, G w.1 :=
  fun w ↦ if h : w = v then h ▸ g else 1

omit [∀ i, NonarchimedeanGroup (G i)] [∀ i, LocallyCompactSpace (G i)] in
private theorem awSgl [DecidableEq ι] (S : Finset ι) (v : S) (g : G v.1) :
    awEq K S (mSgl K v.1 g) = (sFin S v g, 1) := Prod.ext (funext fun w ↦ by
  rw [aw1]; by_cases hw : w = v
  · subst hw; simp [sFin]
  · simp [sFin, hw, mSglN K (fun h ↦ hw (Subtype.ext h))])
  (by ext j; rw [aw2]; exact mSglN K (show j.1 ≠ v.1 from fun h ↦ j.2 (h ▸ v.2)) g)

private theorem spFin (hK : ∀ i, IsCompact (K i : Set (G i))) (hadm : ρ.IsAdmissible)
    (hirr : ρ.IsIrreducible) (S : Finset ι) : ∃ (A : Type w) (_ : AddCommGroup A) (_ : Module k A)
      (B : Type w) (_ : AddCommGroup B) (_ : Module k B)
      (τ : Representation k (∀ v : S, G v.1) A) (σ : Representation k (RGA K S) B),
      τ.IsIrreducible ∧ τ.IsAdmissible ∧ σ.IsIrreducible ∧ σ.IsAdmissible ∧
      Nonempty (ρ.Equiv ((τ ⊠ σ).comp (awEq K S).toMonoidHom)) := by
  have := tgRG K; have := tgRG (fun j : {j // j ∉ S} ↦ K j.1)
  have := nonarchimedeanGroup_pi (fun j : S ↦ G j.1)
  have := nonarchimedeanGroup_restrictedGroup (fun j : {j // j ∉ S} ↦ K j.1)
  have := lcRG (fun j : {j // j ∉ S} ↦ K j.1) (fun j ↦ hK j.1)
  obtain ⟨A, _, _, B, _, _, τ, σ, hi₁, ha₁, hi₂, ha₂, ⟨e₀⟩⟩ := binary_admissible_factorization
    (admEq hadm (awEq K S).symm (continuous_awayDecomposition_symm _ _ _ fun v _ ↦ (K v).isOpen)
      (continuous_awayDecomposition _ _ _)) (irrEq hirr (awEq K S).symm)
  exact ⟨A, _, _, B, _, _, τ, σ, hi₁, ha₁, hi₂, ha₂, ⟨Representation.Equiv.mk e₀.toLinearEquiv
    fun x ↦ by simpa [MulEquiv.symm_apply_apply] using e₀.isIntertwining' (awEq K S x)⟩⟩

private theorem fMatch [DecidableEq ι] {W : ι → Type w} [∀ i, AddCommGroup (W i)]
    [∀ i, Module k (W i)] (π : ∀ i, Representation k (G i) (W i)) (hπi : ∀ i, (π i).IsIrreducible)
    (S : Finset ι) : ∀ {A : Type w} [AddCommGroup A] [Module k A]
      {τ : Representation k (∀ v : S, G v.1) A}, τ.IsAdmissible → τ.IsIrreducible →
      (∀ v : S, ∃ (N : Type (max u w)) (_ : AddCommGroup N) (_ : Module k N)
        (F : W v.1 →ₗ[k] A ⊗[k] N), Function.Injective F ∧
        ∀ (g : G v.1) (x : W v.1), F (π v.1 g x) = (τ (sFin S v g)).rTensor N (F x)) →
      Nonempty (τ.Equiv (finiteProductRep π S)) := by
  induction S using Finset.induction with
  | empty =>
    intro A _ _ τ _ hτi _; have := hτi.nontrivial; obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
    let f : IntertwiningMap (Representation.trivial k (∀ v : (∅ : Finset ι), G v.1) k) τ :=
      ⟨LinearMap.toSpanSingleton k A a₀, fun g ↦ LinearMap.ext fun _ ↦ by
        have hg : g = 1 := funext fun v ↦ False.elim (notMem_empty v.1 v.2); simp [hg]⟩
    exact ⟨(f.ofBijective ((isIrreducible_trivial_self.bijective_or_eq_zero (σ := τ) f
      ).resolve_right fun h ↦ ha₀ (by simpa [f] using congrArg (· (1 : k)) h))).symm.trans
      (fp0 π).symm⟩
  | @insert a S ha ih =>
    intro A _ _ τ hτa hτi hmatch; have := nonarchimedeanGroup_pi (fun j : S ↦ G j.1)
    obtain ⟨Wa, _, _, A', _, _, πa, τ', hia, _, hi', ha', ⟨e₀⟩⟩ := binary_admissible_factorization
      (admEq hτa (insEq ha).symm (cIns ha).2 (cIns ha).1) (irrEq hτi (insEq ha).symm)
    let e : τ.Equiv ((πa ⊠ τ').comp (insEq ha).toMonoidHom) :=
      Representation.Equiv.mk e₀.toLinearEquiv fun x ↦ by
        simpa [MulEquiv.symm_apply_apply] using e₀.isIntertwining' (insEq ha x)
    obtain ⟨N₀, _, _, F₀, hF₀i, hF₀⟩ := hmatch ⟨a, mem_insert_self a S⟩
    let E₀ := (e.toLinearEquiv.rTensor N₀).trans (assoc k Wa A' N₀)
    obtain ⟨ea⟩ := equiv_of_injective_rTensor (hπi a) hia (E₀.toLinearMap ∘ₗ F₀)
      (E₀.injective.comp hF₀i) fun g x ↦ by
        change E₀ (F₀ (π a g x)) = (πa g).rTensor (A' ⊗[k] N₀) (E₀ (F₀ x)); rw [hF₀ g x]
        have hs : insEq ha (sFin (insert a S) ⟨a, mem_insert_self a S⟩ g) = (g, 1) :=
          Prod.ext (by simp [insEq, sFin]) (funext fun v ↦ by
            have : v.1 ≠ a := fun h ↦ ha (h ▸ v.2); simp [insEq, sFin, this])
        exact rConj e.toLinearEquiv _ _ (fun u ↦ by
          change e (τ _ u) = (πa g).rTensor A' (e u); rw [eRho e]
          change (πa ⊠ τ') (insEq ha _) (e u) = _; rw [hs, eInl]) _
    obtain ⟨e'⟩ := ih ha' hi' fun v ↦ by
      obtain ⟨Nv, _, _, Fv, hFvi, hFv⟩ := hmatch ⟨v.1, mem_insert_of_mem v.2⟩
      let Ev := ((e.toLinearEquiv.trans (comm k Wa A')).rTensor Nv).trans (assoc k A' Wa Nv)
      refine ⟨Wa ⊗[k] Nv, _, _, Ev.toLinearMap ∘ₗ Fv, Ev.injective.comp hFvi, fun g x ↦ ?_⟩
      change Ev (Fv (π v.1 g x)) = (τ' (sFin S v g)).rTensor (Wa ⊗[k] Nv) (Ev (Fv x)); rw [hFv]
      have hs : insEq ha (sFin (insert a S) ⟨v.1, mem_insert_of_mem v.2⟩ g) = (1, sFin S v g) :=
        Prod.ext (by have : a ≠ v.1 := fun h ↦ ha (h.symm ▸ v.2); simp [insEq, sFin, this])
          (funext fun w ↦ by by_cases hw : w = v
                             · subst hw; simp [insEq, sFin]
                             · simp [insEq, sFin, hw])
      exact rConj (e.toLinearEquiv.trans (comm k Wa A')) _ _ (fun u ↦ by
        change comm k Wa A' (e (τ _ u)) = (τ' (sFin S v g)).rTensor Wa (comm k Wa A' (e u))
        rw [eRho e]; change comm k Wa A' ((πa ⊠ τ') (insEq ha _) (e u)) = _; rw [hs]
        generalize e u = q; induction q using inductionOn with
        | tmul _ _ => simp | add _ _ a b => simp only [map_add, a, b]) _
    exact ⟨e.trans ((eComp (ea.symm.externalTensor e') (insEq ha).toMonoidHom).trans
      (fpIns π ha).symm)⟩

private theorem fSplit (hK : ∀ i, IsCompact (K i : Set (G i))) (hadm : ρ.IsAdmissible)
    (hirr : ρ.IsIrreducible) {W : ι → Type w} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (π : ∀ i, Representation k (G i) (W i)) (hπi : ∀ i, (π i).IsIrreducible)
    (hact1 : ∀ i, ∃ f : W i →ₗ[k] V, Function.Injective f ∧
      ∀ g x, f (π i g x) = ρ (mSgl K i g) (f x)) (S : Finset ι) :
    ∃ (VS : Type w) (_ : AddCommGroup VS) (_ : Module k VS) (σS : Representation k (RGA K S) VS),
      σS.IsIrreducible ∧ σS.IsAdmissible ∧
        Nonempty (ρ.Equiv (((finiteProductRep π S) ⊠ σS).comp (awEq K S).toMonoidHom)) := by
  classical
  obtain ⟨A, _, _, B, _, _, τS, σS, hτSi, hτSa, hσi, hσa, ⟨eS⟩⟩ := spFin K hK hadm hirr S
  obtain ⟨eτ⟩ := fMatch π hπi S hτSa hτSi fun v ↦ by
    obtain ⟨f, hfi, hfg⟩ := hact1 v.1; let liftB := (lid k B).symm.lTensor A
    refine ⟨k ⊗[k] B, _, _, liftB.toLinearMap ∘ₗ eS.toLinearEquiv.toLinearMap ∘ₗ f,
      liftB.injective.comp (eS.injective.comp hfi), fun g x ↦ ?_⟩
    change liftB (eS (f (π v.1 g x))) = (τS (sFin S v g)).rTensor (k ⊗[k] B) (liftB (eS (f x)))
    rw [hfg g x, eRho eS]; change liftB ((τS ⊠ σS) (awEq K S (mSgl K v.1 g)) (eS (f x))) = _
    rw [awSgl K S v g, eInl]; generalize eS (f x) = t
    induction t using inductionOn with | tmul _ _ => simp [liftB] | add _ _ a b => simp [a, b]
  exact ⟨B, _, _, σS, hσi, hσa,
    ⟨eS.trans (eComp (eτ.externalTensor (.refl σS)) (awEq K S).toMonoidHom)⟩⟩

omit [IsAlgClosed k] [CharZero k] [∀ i, NonarchimedeanGroup (G i)]
  [∀ i, LocallyCompactSpace (G i)] in
private theorem tAct1 {W : ι → Type w} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    (π : ∀ i, Representation k (G i) (W i)) (hπi : ∀ i, (π i).IsIrreducible)
    (hact1 : ∀ i, ∃ f : W i →ₗ[k] V, Function.Injective f ∧
      ∀ g x, f (π i g x) = ρ (mSgl K i g) (f x)) (S : Finset ι) {VS : Type w} [AddCommGroup VS]
    [Module k VS] (σS : Representation k (RGA K S) VS)
    (eS : ρ.Equiv (((finiteProductRep π S) ⊠ σS).comp (awEq K S).toMonoidHom)) :
    ∀ j : {j // j ∉ S}, ∃ f' : W j.1 →ₗ[k] VS, Function.Injective f' ∧
      ∀ g x, f' (π j.1 g x) = σS (mSgl (fun l : {l // l ∉ S} ↦ K l.1) j g) (f' x) := fun j ↦ by
  classical
  let KS := fun l : {l // l ∉ S} ↦ K l.1
  obtain ⟨f, hfi, hfg⟩ := hact1 j.1; have := (hπi j.1).nontrivial
  obtain ⟨x₁, hx₁⟩ := exists_ne (0 : W j.1)
  obtain ⟨β, hβ⟩ : ∃ β : Module.Dual k (⨂[k] i : S, W i.1),
      lid k VS (β.rTensor VS (eS (f x₁))) ≠ 0 := by_contra fun h ↦ hx₁ <| hfi <| eS.injective <|
    (tensor_eq_zero_of_forall_rTensor_eq_zero (fun φ : Module.Dual k _ ↦ φ)
      (fun v hv ↦ (Module.forall_dual_apply_eq_zero_iff k v).1 hv) (eS (f x₁)) fun φ ↦
        (lid k VS).injective (by simpa using not_exists.mp h φ)).trans (by simp)
  let F : IntertwiningMap (π j.1) (σS.comp (mSgl KS j)) :=
    ⟨(lid k VS).toLinearMap ∘ₗ β.rTensor VS ∘ₗ eS.toLinearEquiv.toLinearMap ∘ₗ f, fun g ↦
      LinearMap.ext fun x ↦ by
        change lid k VS (β.rTensor VS (eS (f (π j.1 g x)))) =
          σS (mSgl KS j g) (lid k VS (β.rTensor VS (eS (f x))))
        rw [hfg g x, eRho eS]; dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        have haS : awEq K S (mSgl K j.1 g) = (1, mSgl KS j g) := Prod.ext (funext fun i ↦ by
            rw [aw1]; exact mSglN K (fun h : i.1 = j.1 ↦ j.2 (h ▸ i.2)) g)
          (by ext l; rw [aw2]; by_cases hl : l = j
              · subst hl; rw [mSglS, mSglS]
              · rw [mSglN K (fun h ↦ hl (Subtype.ext h)), mSglN KS hl])
        rw [haS, show ((finiteProductRep π S) ⊠ σS) (1, mSgl KS j g) =
          (σS (mSgl KS j g)).lTensor _ from TensorProduct.ext' fun _ _ ↦ by simp, lidR]⟩
  exact ⟨F.toLinearMap, ((hπi j.1).injective_or_eq_zero F).resolve_right fun h0 ↦
    hβ (congrArg (fun φ : IntertwiningMap _ _ ↦ φ x₁) h0), fun g x ↦ mRho F g x⟩

private theorem tDim1 (hK : ∀ i, IsCompact (K i : Set (G i))) {W : ι → Type w}
    [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)] (π : ∀ i, Representation k (G i) (W i))
    (hπi : ∀ i, (π i).IsIrreducible) (hπa : ∀ i, (π i).IsAdmissible)
    (hact1 : ∀ i, ∃ f : W i →ₗ[k] V, Function.Injective f ∧
      ∀ g x, f (π i g x) = ρ (mSgl K i g) (f x)) (S₂ : Finset ι)
    (hS₂d : ∀ i, i ∉ S₂ → iDim (π i) (K i) = 1) (S : Finset ι) (hS : S₂ ⊆ S) {VS : Type w}
    [AddCommGroup VS] [Module k VS] (σS : Representation k (RGA K S) VS) (hσi : σS.IsIrreducible)
    (hσa : σS.IsAdmissible)
    (eS : ρ.Equiv (((finiteProductRep π S) ⊠ σS).comp (awEq K S).toMonoidHom))
    (hpos : 0 < iDim σS (boxE fun j : {j // j ∉ S} ↦ K j.1)) :
    iDim σS (boxE fun j : {j // j ∉ S} ↦ K j.1) = 1 := by
  classical
  let KS := fun j : {j // j ∉ S} ↦ K j.1; let π' := fun j : {j // j ∉ S} ↦ π j.1
  have hact1' := tAct1 K π hπi hact1 S σS eS
  have : Nontrivial (iSub σS (boxE KS)) := nontrivial_of_finrank_pos hpos
  obtain ⟨w₁, hw₁⟩ := exists_ne (0 : iSub σS (boxE KS))
  have ht : span k ({w₁} : Set _) = ⊤ := eq_top_iff.mpr fun w₂ _ ↦ by
    have := (irreducible_iff_isSimpleModule_asModule σS).mp hσi
    obtain ⟨r, hr⟩ := IsSimpleModule.toSpanSingleton_surjective k[RGA K S]
      (show σS.asModuleEquiv.symm w₁.1 ≠ 0 from fun h ↦ hw₁ (Subtype.ext
        (by simpa using congrArg σS.asModuleEquiv h))) (σS.asModuleEquiv.symm w₂.1)
    have hrw : σS.asAlgebraHom r w₁.1 = w₂.1 := by
      simpa [LinearMap.toSpanSingleton_apply] using congrArg σS.asModuleEquiv hr
    let F' : Finset {j // j ∉ S} :=
      r.coeff.support.biUnion fun g ↦ (eventually_cofinite.mp g.2).toFinset
    obtain ⟨B, _, _, σ', _, _, ⟨E⟩⟩ :=
      fSplit KS (fun j ↦ hK j.1) hσa hσi π' (fun j ↦ hπi j.1) hact1' F'
    have h1F' : iDim (finiteProductRep π' F') (piOpenSubgroup fun v : F' ↦ K v.1.1) = 1 :=
      (finrank_invariants_finiteProductRep π' F' KS).trans
        (prod_eq_one fun v _ ↦ hS₂d v.1 fun h ↦ v.2 (hS h))
    have := (isAdmissible_finiteProductRep π' (fun j ↦ hπa j.1) F').finite_invariants
      (piOpenSubgroup fun v : F' ↦ K v.1.1)
      (coe_piOpenSubgroup (fun v : F' ↦ K v.1.1) ▸ isCompact_univ_pi fun v ↦ hK v.1.1)
    have := nontrivial_of_finrank_eq_succ h1F'
    obtain ⟨x₀, hx₀⟩ := exists_ne
      (0 : iSub (finiteProductRep π' F') (piOpenSubgroup fun v : F' ↦ K v.1.1))
    have hxt : span k ({x₀} : Set _) = ⊤ := eq_top_of_finrank_eq
      (by rw [finrank_span_singleton hx₀]; exact h1F'.symm)
    let eX := externalTensorInvariantsEquiv (finiteProductRep π' F') σ'
      (piOpenSubgroup fun v : F' ↦ K v.1.1) (boxE fun j : {j // j ∉ F'} ↦ K j.1.1)
    have hstep : ∀ z, ∃ b : iSub σ' (boxE fun j : {j // j ∉ F'} ↦ K j.1.1),
        (eX z).1 = x₀.1 ⊗ₜ[k] b.1 := fun z ↦ by
      induction z using inductionOn with
      | tmul a b =>
        obtain ⟨c, hc⟩ := mem_span_singleton.mp (hxt.symm ▸ Submodule.mem_top (x := a))
        refine ⟨c • b, ?_⟩
        rw [externalTensorInvariantsEquiv_tmul]
        simp only [← hc, Submodule.coe_smul, smul_tmul]
      | add _ _ a b =>
        obtain ⟨b₁, h1⟩ := a; obtain ⟨b₂, h2⟩ := b
        exact ⟨b₁ + b₂, by simp only [map_add, Submodule.coe_add, h1, h2, tmul_add]⟩
    have hfact : ∀ w : iSub σS (boxE KS),
        ∃ b : iSub σ' (boxE fun j : {j // j ∉ F'} ↦ K j.1.1), E w.1 = x₀.1 ⊗ₜ[k] b.1 := fun w ↦ by
      let eI := invE E (U₁ := boxE KS) fun x ↦ by
        rw [← awBox KS F' (fun v : F' ↦ K v.1.1), mBoxE, mem_openSubgroupBox]
        exact ⟨fun h ↦ ⟨fun v ↦ h v.1, fun v _ ↦ h v⟩,
          fun ⟨h1, h2⟩ v ↦ if hv : v ∈ F' then h1 ⟨v, hv⟩ else h2 v hv⟩
      obtain ⟨b, hb⟩ := hstep (eX.symm (eI w))
      exact ⟨b, by rw [← hb, eX.apply_symm_apply]; rfl⟩
    obtain ⟨b₁, hb₁⟩ := hfact w₁; obtain ⟨b₂, hb₂⟩ := hfact w₂
    let y : ⨂[k] v : F', W v.1.1 :=
      ∑ g ∈ r.coeff.support, r.coeff g • finiteProductRep π' F' (awEq KS F' g).1 x₀.1
    have hy : E w₂.1 = y ⊗ₜ[k] b₁.1 := by
      rw [← hrw, ← r.sum_coeff_single, Finsupp.sum, map_sum, LinearMap.sum_apply, map_sum, sum_tmul]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [asAlgebraHom_single, LinearMap.smul_apply, map_smul, eRho E, hb₁]
      change r.coeff g • ((finiteProductRep π' F') ⊠ σ') (awEq KS F' g) (x₀.1 ⊗ₜ[k] b₁.1) = _
      rw [externalTensor_apply_tmul, memInv b₁.2 (mBoxE.mpr fun j ↦ by
        rw [aw2]; exact by_contra fun hn ↦ j.2 (mem_biUnion.mpr
          ⟨g, hg, (eventually_cofinite.mp g.2).mem_toFinset.mpr hn⟩)), smul_tmul']
    obtain ⟨α, hα⟩ := exists_dual_eq_one k (fun h ↦ hx₀ (Subtype.ext h))
    have hb21 : b₂.1 = α y • b₁.1 := by
      simpa [hα] using congrArg (fun z ↦ lid k B (α.rTensor B z)) (hb₂.symm.trans hy)
    exact mem_span_singleton.mpr ⟨α y, Subtype.ext <| E.injective <| by
      change E (α y • w₁.1) = E w₂.1; rw [map_smul, hb₁, hb₂, hb21, tmul_smul]⟩
  rw [iDim, ← finrank_top, ← ht, finrank_span_singleton hw₁]
section FlathGlue
variable {W : ι → Type w} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  (π : ∀ i, Representation k (G i) (W i)) (hπi : ∀ i, (π i).IsIrreducible)
  (hπa : ∀ i, (π i).IsAdmissible) (ξ : ∀ i, W i) (hξne : ∀ i, ξ i ≠ 0) (S₂ : Finset ι)
  (hξfix : ∀ i, i ∉ S₂ → ∀ u ∈ K i, π i u (ξ i) = ξ i)
  (Ψ : ∀ A : {A : Finset ι // S₂ ⊆ A}, (⨂[k] i : A.1, W i.1) →ₗ[k] V)
  (hΨ_inj : ∀ A, Function.Injective (Ψ A))
omit [CharZero k] in
include hπi hπa hξne hξfix hΨ_inj in
private theorem stRel (hΨ_act : ∀ (A : {A : Finset ι // S₂ ⊆ A}) (g : RestrictedGroup G K) (z),
      (∀ i, i ∉ A.1 → g i ∈ K i) →
      ρ g (Ψ A z) = Ψ A (finiteProductRep π A.1 (fun i : A.1 ↦ g i.1) z))
    (hK : ∀ i, IsCompact (K i : Set (G i))) {VS : Finset ι → Type w}
    [∀ S, AddCommGroup (VS S)] [∀ S, Module k (VS S)] (σS : ∀ S, Representation k (RGA K S) (VS S))
    (hσa : ∀ S, (σS S).IsAdmissible)
    (eS : ∀ S, ρ.Equiv (((finiteProductRep π S) ⊠ (σS S)).comp (awEq K S).toMonoidHom))
    (hσ1 : ∀ S, S₂ ⊆ S → iDim (σS S) (boxE fun j : {j // j ∉ S} ↦ K j.1) = 1)
    (wS : ∀ S : {S // S₂ ⊆ S}, iSub (σS S.1) (boxE fun j : {j // j ∉ S.1} ↦ K j.1))
    (hwSne : ∀ S, wS S ≠ 0) (hΨdef : ∀ A z, Ψ A z = (eS A.1).symm (z ⊗ₜ[k] (wS A).1))
    (S T : {S // S₂ ⊆ S}) (hST : S.1 ⊆ T.1) :
    ∃ c : k, c ≠ 0 ∧ ∀ z, Ψ T (restrictedTensorPush W ξ hST z) = c • Ψ S z := by
  classical
  let KS := fun j : {j // j ∉ S.1} ↦ K j.1; let e := eS S.1; let P := finiteProductRep π S.1
  let σ := σS S.1; let q := restrictedTensorPush (k := k) W ξ hST
  have := (hσa S.1).finite_invariants (boxE KS) (isCompact_openSubgroupBox (K := KS)
    (fun j ↦ hK j.1) fun v ↦ False.elim (notMem_empty v.1 v.2))
  have htop : span k ({wS S} : Set _) = ⊤ := eq_top_of_finrank_eq
    (by rw [finrank_span_singleton (hwSne S)]; exact (hσ1 S.1 S.2).symm)
  obtain ⟨μ, hμ⟩ := exists_dual_eq_one k (fun h ↦ hwSne S (Subtype.ext h))
  let p : VS S.1 →ₗ[k] iSub σ (boxE KS) := μ.smulRight (wS S)
  have hp : ∀ y ∈ iSub σ (boxE KS), (p y : VS S.1) = y := fun y hy ↦ by
    obtain ⟨r, hr⟩ := mem_span_singleton.mp
      (htop.symm ▸ Submodule.mem_top (x := (⟨y, hy⟩ : iSub σ (boxE KS))))
    have hrv : r • (wS S).1 = y := congrArg Subtype.val hr; simp [p, ← hrv, hμ]
  have hcol : ∀ t : (⨂[k] i : S.1, W i.1) ⊗[k] VS S.1, ((iSub σ (boxE KS)).subtype ∘ₗ p).lTensor _
      t = rid k _ (μ.lTensor _ t) ⊗ₜ[k] (wS S).1 := fun t ↦ by
    induction t using inductionOn with
    | tmul _ _ => simp [p, smul_tmul] | add _ _ a b => simp [add_tmul, a, b]
  have hfix : ∀ z, rid k _ (μ.lTensor _ (e (Ψ T (q z)))) ⊗ₜ[k] (wS S).1 = e (Ψ T (q z)) :=
    fun z ↦ (hcol _).symm.trans <| tProj p hp fun α ⟨k₂, hk₂⟩ ↦ by
      change σ k₂ (lid k _ (α.rTensor _ _)) = _; rw [← lidR α (σ k₂)]; congr 2
      let g := (awEq K S.1).symm (1, k₂); have hga := (awEq K S.1).apply_symm_apply (1, k₂)
      have hg1 : ∀ i : S.1, g i.1 = 1 := fun i ↦ by rw [← aw1 K S.1 g i, hga]; rfl
      have hgK : ∀ i, i ∉ S.1 → g i ∈ K i := fun i hi ↦ by
        rw [← aw2 K S.1 g ⟨i, hi⟩, hga]; exact mBoxE.mp hk₂ ⟨i, hi⟩
      refine (congrArg (· (e (Ψ T (q z)))) (TensorProduct.ext' fun _ _ ↦ by
        simp : (σ k₂).lTensor _ = (P ⊠ σ) (1, k₂))).trans ?_
      rw [← hga]; change ((P ⊠ σ).comp (awEq K S.1).toMonoidHom) g (e _) = _
      rw [← eRho e g, hΨ_act T g _ (fun i hi ↦ hgK i (fun h ↦ hi (hST h))),
        restrictedTensorPush_equivariant π ξ hST _
          (fun i hi ↦ hξfix i.1 (fun h ↦ hi (S.2 h)) (g i.1) (hgK i.1 hi)),
        show (fun i : S.1 ↦ g i.1) = 1 from funext hg1, map_one, one_apply_eq_self]
  let F : IntertwiningMap P P := ⟨(rid k _).toLinearMap ∘ₗ μ.lTensor _ ∘ₗ
    e.toLinearEquiv.toLinearMap ∘ₗ Ψ T ∘ₗ q, fun g ↦ LinearMap.ext fun z ↦ by
      have hact : Ψ T (q (P g z)) = ρ (mFin K S.1 g) (Ψ T (q z)) := by
        rw [hΨ_act T (mFin K S.1 g) _ (fun i hi ↦ by
          rw [mFinN K S.1 g (fun h ↦ hi (hST h))]; exact (K i).one_mem),
          restrictedTensorPush_equivariant π ξ hST _
            (fun i hi ↦ by rw [mFinN K S.1 g hi, map_one]; rfl),
          show (fun i : S.1 ↦ mFin K S.1 g i.1) = g from funext (mFinM K S.1 g)]
      change rid k _ (μ.lTensor _ (e (Ψ T (q (P g z))))) =
        P g (rid k _ (μ.lTensor _ (e (Ψ T (q z)))))
      rw [hact, eRho e]
      change rid k _ (μ.lTensor _ ((P ⊠ σ) (awEq K S.1 (mFin K S.1 g)) _)) = _
      rw [show awEq K S.1 (mFin K S.1 g) = (g, 1) from (awEq K S.1).apply_symm_apply (g, 1),
        eInl]; generalize e (Ψ T (q z)) = t
      induction t using inductionOn with | tmul _ _ => simp | add _ _ a b => simp [a, b]⟩
  have := nonarchimedeanGroup_pi (fun i : S.1 ↦ G i.1)
  obtain ⟨c, hc⟩ := admissible_schur_lemma (isAdmissible_finiteProductRep π hπa S.1)
    (isIrreducible_finiteProductRep π hπa hπi S.1) F
  have hrel : ∀ z, Ψ T (q z) = c • Ψ S z := fun z ↦ e.injective <| by
    change e _ = e _; rw [← hfix z, show rid k _ (μ.lTensor _ (e (Ψ T (q z)))) = c • z from hc z,
      ← smul_tmul', map_smul, hΨdef S z]; change _ = c • e (e.symm _); rw [e.apply_symm_apply]
  refine ⟨c, fun hc0 ↦ ?_, hrel⟩
  have hne : q (tprod k fun i : S.1 ↦ ξ i.1) ≠ 0 := by
    rw [restrictedTensorPush_tprod]
    exact tprod_ne_zero_of_ne_zero _ _ fun i ↦ by by_cases hi : i.1 ∈ S.1 <;> simp [hi, hξne]
  exact hne (hΨ_inj T ((by rw [hrel, hc0, zero_smul] : Ψ T _ = 0).trans (map_zero _).symm))

omit [CharZero k] in
include hπi hπa hξne hξfix hΨ_inj in
private theorem glueEq
    (hΨ_act : ∀ (A : {A : Finset ι // S₂ ⊆ A}) (g : RestrictedGroup G K) (z),
      (∀ i, i ∉ A.1 → g i ∈ K i) →
      ρ g (Ψ A z) = Ψ A (finiteProductRep π A.1 (fun i : A.1 ↦ g i.1) z))
    (hirr : ρ.IsIrreducible) (hξK : ∀ᶠ i in cofinite, ∀ u ∈ K i, π i u (ξ i) = ξ i)
    (hΨ_rel : ∀ (S T : {S // S₂ ⊆ S}) (hST : S.1 ⊆ T.1),
      ∃ c : k, c ≠ 0 ∧ ∀ z, Ψ T (restrictedTensorPush W ξ hST z) = c • Ψ S z) :
    Nonempty (ρ.Equiv (restrictedTensorRep π K ξ hξK)) := by
  classical
  let S₂' : {S : Finset ι // S₂ ⊆ S} := ⟨S₂, subset_rfl⟩
  let z₀ : ⨂[k] i : S₂, W i.1 := tprod k fun i : S₂ ↦ ξ i.1
  choose cS hcSne hcSeq using fun S : {S : Finset ι // S₂ ⊆ S} ↦ hΨ_rel S₂' S S.2
  let Φ : ∀ S : {S : Finset ι // S₂ ⊆ S}, (⨂[k] i : S.1, W i.1) →ₗ[k] V := fun S ↦ (cS S)⁻¹ • Ψ S
  have hΦc : ∀ (S T : {S // S₂ ⊆ S}) (hST : S.1 ⊆ T.1) (z),
      Φ T (restrictedTensorPush W ξ hST z) = Φ S z := by
    intro S T hST z; obtain ⟨lam, _, hlam⟩ := hΨ_rel S T hST
    have hpp : restrictedTensorPush W ξ hST (restrictedTensorPush W ξ S.2 z₀) =
        restrictedTensorPush W ξ T.2 z₀ :=
      restrictedTensorOf_injective W ξ hξne T.1
        (by rw [restrictedTensorOf_push, restrictedTensorOf_push, restrictedTensorOf_push])
    have hev : (cS T)⁻¹ * lam = (cS S)⁻¹ := by
      have h1 := congrArg ((cS T)⁻¹ • ·) (hlam (restrictedTensorPush W ξ S.2 z₀))
      rw [hpp, hcSeq T z₀, hcSeq S z₀, smul_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ (hcSne T), one_smul] at h1
      have hnz : Ψ S₂' z₀ ≠ 0 := fun h ↦
        tprod_ne_zero_of_ne_zero _ (fun i : S₂ ↦ ξ i.1) (fun i ↦ hξne i.1)
        (hΨ_inj S₂' (h.trans (map_zero _).symm))
      have h3 : (cS T)⁻¹ * lam * cS S = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
        rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h1.symm)).resolve_right hnz)
      rw [← one_mul (cS S)⁻¹, ← h3, mul_assoc, mul_inv_cancel₀ (hcSne S), mul_one]
    change (cS T)⁻¹ • Ψ T (restrictedTensorPush W ξ hST z) = (cS S)⁻¹ • Ψ S z
    rw [hlam z, smul_smul, hev]
  let raw : RestrictedTensor k W ξ → V := fun x ↦
    let h := exists_restrictedTensorOf W ξ x S₂
    Φ ⟨h.choose, h.choose_spec.choose⟩ h.choose_spec.choose_spec.choose
  have hraw : ∀ (S : {S // S₂ ⊆ S}) (z), raw (restrictedTensorOf W ξ S.1 z) = Φ S z := by
    intro S z; dsimp only [raw]
    set h := exists_restrictedTensorOf W ξ (restrictedTensorOf W ξ S.1 z) S₂
    let S' : {A : Finset ι // S₂ ⊆ A} := ⟨h.choose, h.choose_spec.choose⟩
    let T : {A : Finset ι // S₂ ⊆ A} := ⟨S.1 ∪ S'.1, S.2.trans subset_union_left⟩
    rw [← hΦc S' T subset_union_right, restrictedTensorOf_injective W ξ hξne T.1
      (by rw [restrictedTensorOf_push, restrictedTensorOf_push,
          h.choose_spec.choose_spec.choose_spec] :
        restrictedTensorOf W ξ T.1
          (restrictedTensorPush W ξ subset_union_right h.choose_spec.choose_spec.choose) =
        restrictedTensorOf W ξ T.1 (restrictedTensorPush W ξ subset_union_left z)),
      hΦc S T subset_union_left]
  let Φg : IntertwiningMap (restrictedTensorRep π K ξ hξK) ρ :=
    ⟨{ toFun := raw
       map_add' := fun x y ↦ by
        obtain ⟨S₁', h₁, z₁, rfl⟩ := exists_restrictedTensorOf W ξ x S₂
        obtain ⟨S₂', h₂, z₂, rfl⟩ := exists_restrictedTensorOf W ξ y S₂
        let T : {A : Finset ι // S₂ ⊆ A} := ⟨S₁' ∪ S₂', h₁.trans subset_union_left⟩
        rw [← restrictedTensorOf_push W ξ (subset_union_left (s₂ := S₂')) z₁,
          ← restrictedTensorOf_push W ξ (subset_union_right (s₁ := S₁')) z₂,
          ← map_add, hraw T, map_add, ← hraw T, ← hraw T]
       map_smul' := fun c x ↦ by
        obtain ⟨S, hS, z, rfl⟩ := exists_restrictedTensorOf W ξ x S₂
        rw [← map_smul, hraw ⟨S, hS⟩, map_smul, ← hraw ⟨S, hS⟩]; rfl },
     fun g ↦ LinearMap.ext fun x ↦ by
      obtain ⟨S, hS, z, rfl⟩ :=
        exists_restrictedTensorOf W ξ x (S₂ ∪ (eventually_cofinite.mp g.2).toFinset)
      have hS₂ : S₂ ⊆ S := subset_union_left.trans hS
      have hgS : ∀ i, i ∉ S → g i ∈ K i := fun i hi ↦ by_contra fun hn ↦ hi
        (hS (mem_union_right _ ((eventually_cofinite.mp g.2).mem_toFinset.mpr hn)))
      change raw (restrictedTensorRep π K ξ hξK g (restrictedTensorOf W ξ S z)) =
        ρ g (raw (restrictedTensorOf W ξ S z))
      rw [restrictedTensorRep_of π K ξ hξK S g
          (fun i hi ↦ hξfix i (fun h ↦ hi (hS₂ h)) (g i) (hgS i hi)),
        hraw ⟨S, hS₂⟩, hraw ⟨S, hS₂⟩]
      change (cS ⟨S, hS₂⟩)⁻¹ • Ψ ⟨S, hS₂⟩ (finiteProductRep π S (fun i : S ↦ g i.1) z) =
        ρ g ((cS ⟨S, hS₂⟩)⁻¹ • Ψ ⟨S, hS₂⟩ z)
      rw [map_smul, hΨ_act ⟨S, hS₂⟩ g z hgS]⟩
  have hΦg_ne : Φg ≠ 0 := fun h0 ↦ by
    have h0' : (cS S₂')⁻¹ • Ψ S₂' z₀ = 0 := by
      rw [← show Φ S₂' z₀ = (cS S₂')⁻¹ • Ψ S₂' z₀ from rfl, ← hraw S₂' z₀]
      exact congrArg (fun f : IntertwiningMap _ _ ↦ f (restrictedTensorOf W ξ S₂ z₀)) h0
    exact tprod_ne_zero_of_ne_zero _ (fun i : S₂ ↦ ξ i.1) (fun i ↦ hξne i.1)
      (hΨ_inj S₂' (((smul_eq_zero.mp h0').resolve_left (inv_ne_zero (hcSne S₂'))).trans
        (map_zero _).symm))
  exact ⟨(Φg.ofBijective (((isIrreducible_restrictedTensorRep π K ξ hξne hξK hπa hπi
    ).bijective_or_eq_zero (σ := ρ) Φg).resolve_right hΦg_ne)).symm⟩
end FlathGlue
end FlathCore

/-- **Flath's Restricted Tensor Product Factorization Theorem**: over an algebraically closed field
of characteristic zero, every irreducible admissible representation of a restricted direct product
`Πʳ_v [G_v, K_v]` of locally compact nonarchimedean groups with compact open subgroups `K_v`
decomposes uniquely up to local isomorphism as a restricted tensor product `⨂'_v π_v` of
irreducible admissible local representations that are spherical (`dim (W_v)^{K_v} = 1`) at
cofinitely many places. -/
theorem flath_restrictedTensor_factorization.{u, v, w, uι}
    {k : Type u} {ι : Type uι} {G : ι → Type v} {V : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, NonarchimedeanGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] (K : ∀ i, OpenSubgroup (G i))
    (hK : ∀ i, IsCompact (K i : Set (G i))) [AddCommGroup V] [Module k V]
    {ρ : Representation k (RestrictedGroup G K) V} (hadm : ρ.IsAdmissible)
    (hirr : ρ.IsIrreducible) :
    ∃ (W : ι → Type w) (_ : ∀ i, AddCommGroup (W i)) (_ : ∀ i, Module k (W i))
      (π : ∀ i, Representation k (G i) (W i)) (ξ : ∀ i, W i)
      (hξK : ∀ᶠ i in cofinite, ∀ u ∈ K i, π i u (ξ i) = ξ i),
      (∀ i, ξ i ≠ 0) ∧ (∀ i, (π i).IsIrreducible) ∧ (∀ i, (π i).IsAdmissible) ∧
      (∀ᶠ i in cofinite, finrank k (invariants ((π i).comp (K i).toSubgroup.subtype)) = 1) ∧
      Nonempty (ρ.Equiv (restrictedTensorRep π K ξ hξK)) ∧
      (∀ (W' : ι → Type w) [∀ i, AddCommGroup (W' i)] [∀ i, Module k (W' i)]
        (π' : ∀ i, Representation k (G i) (W' i)) (ξ' : ∀ i, W' i)
        (hξK' : ∀ᶠ i in cofinite, ∀ u ∈ K i, π' i u (ξ' i) = ξ' i),
        (∀ i, ξ' i ≠ 0) → (∀ i, (π' i).IsIrreducible) →
        Nonempty (ρ.Equiv (restrictedTensorRep π' K ξ' hξK')) →
        ∀ i, Nonempty ((π i).Equiv (π' i))) := by
  classical
  have := tgRG K; have := hirr.nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨Ω, hΩ⟩ := isSmooth_iff.mp hadm.isSmooth v₀
  obtain ⟨S₁, U₁, hU₁, hbox⟩ := exists_openSubgroupBox_subset K (Ω.isOpen.mem_nhds Ω.one_mem)
  let box1 := openSubgroupBox K S₁ U₁; have hbox1c := isCompact_openSubgroupBox hK fun i ↦ (hU₁ i).1
  let U : ∀ i, OpenSubgroup (G i) := fun i ↦ if hi : i ∈ S₁ then U₁ ⟨i, hi⟩ else K i
  have hboxS : ∀ S : Finset ι, S₁ ⊆ S → openSubgroupBox K S (fun i : S ↦ U i.1) = box1 :=
    fun S hS ↦ by ext x; simp only [box1, mem_openSubgroupBox]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by
      simpa [U, i.2] using h1 ⟨i.1, hS i.2⟩, fun i hi ↦ if hiS : i ∈ S then by
        simpa [U, hi] using h1 ⟨i, hiS⟩ else h2 i hiS⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ by
      by_cases hi : i.1 ∈ S₁ <;> [simpa [U, hi] using h1 ⟨i.1, hi⟩; simpa [U, hi] using h2 i.1 hi],
      fun i hi ↦ h2 i (fun h ↦ hi (hS h))⟩⟩
  have := hadm.finite_invariants box1 hbox1c
  have hd_pos : 0 < iDim ρ box1 :=
    have : Nontrivial (iSub ρ box1) := ⟨⟨⟨v₀, fun ⟨g, hg⟩ ↦ hΩ g (hbox hg)⟩, 0,
      fun h ↦ hv₀ (congrArg Subtype.val h)⟩⟩; finrank_pos
  choose W _ _ Ui _ _ τi σi hτi hτa hσii _ he1 using fun i : ι ↦ spFin K hK hadm hirr {i}
  let π : ∀ i, Representation k (G i) (W i) := fun i ↦ (τi i).comp (sMul i).symm.toMonoidHom
  have hπi : ∀ i, (π i).IsIrreducible := fun i ↦ irrEq (hτi i) (sMul i).symm
  have hπa : ∀ i, (π i).IsAdmissible := fun i ↦ admEq (hτa i) (sMul i).symm
    (continuous_pi fun ⟨_, hx⟩ ↦ by obtain rfl := mem_singleton.mp hx; exact continuous_id)
    (continuous_apply _)
  have hact1 : ∀ i, ∃ f : W i →ₗ[k] V, Function.Injective f ∧
      ∀ g x, f (π i g x) = ρ (mSgl K i g) (f x) := fun i ↦ by
    obtain ⟨ei⟩ := he1 i; have := (hσii i).nontrivial; obtain ⟨u₀, hu₀⟩ := exists_ne (0 : Ui i)
    refine ⟨ei.symm.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.mk k (W i) (Ui i)).flip u₀,
      ei.symm.injective.comp (tInj hu₀), fun g x ↦ ei.injective <| by
        change ei (ei.symm (π i g x ⊗ₜ[k] u₀)) = ei (ρ _ (ei.symm (x ⊗ₜ[k] u₀)))
        rw [ei.apply_symm_apply, eRho ei, ei.apply_symm_apply]
        change _ = (((τi i) ⊠ (σi i)) (awEq K {i} (mSgl K i g))) _
        rw [externalTensor_apply_tmul, show (awEq K {i} (mSgl K i g)).2 = 1 by
          ext j; rw [aw2]; exact mSglN K (show j.1 ≠ i by simpa using j.2) g,
          show (awEq K {i} (mSgl K i g)).1 = (sMul i).symm g from
            funext fun ⟨y, hy⟩ ↦ by obtain rfl := mem_singleton.mp hy; simp [sMul]]; simp [π]⟩
  choose VS _ _ σS hσi hσa heS using fun S : Finset ι ↦ fSplit K hK hadm hirr π hπi hact1 S
  let eS := fun S ↦ Classical.choice (heS S)
  let KS : ∀ S : Finset ι, ∀ j : {j // j ∉ S}, OpenSubgroup (G j.1) := fun _ j ↦ K j.1
  have hprod : ∀ S : Finset ι, S₁ ⊆ S → iDim ρ box1 =
      (∏ i ∈ S, iDim (π i) (U i)) * iDim (σS S) (boxE (KS S)) := fun S hS ↦ by
    have e1 := invE (eS S) (fun x ↦ hboxS S hS ▸ awBox K S (fun i : S ↦ U i.1) x)
    rw [iDim, e1.finrank_eq,
      ← (externalTensorInvariantsEquiv (finiteProductRep π S) (σS S) _ _).finrank_eq,
      finrank_tensorProduct]; exact congrArg (· * _) (finrank_invariants_finiteProductRep π S U)
  have hge1 : ∀ i, i ∉ S₁ → 0 < iDim (π i) (K i) := fun i hi ↦ by
    have hp := hprod (insert i S₁) (subset_insert i S₁); rw [prod_insert hi] at hp
    have hne : iDim (π i) (U i) ≠ 0 := fun h0 ↦ by rw [h0, zero_mul, zero_mul] at hp; omega
    rw [show U i = K i by simp [U, hi]] at hne; exact Nat.pos_of_ne_zero hne
  choose ξ hξne hξfix using fun i : ι ↦ show ∃ x : W i, x ≠ 0 ∧ (i ∉ S₁ → ∀ u ∈ K i, π i u x = x)
      from by
    by_cases hi : i ∈ S₁
    · have := (hπi i).nontrivial; obtain ⟨x, hx⟩ := exists_ne (0 : W i)
      exact ⟨x, hx, fun h ↦ False.elim (h hi)⟩
    · have : Nontrivial (iSub (π i) (K i)) := nontrivial_of_finrank_pos (hge1 i hi)
      obtain ⟨x, hx⟩ := exists_ne (0 : iSub (π i) (K i))
      exact ⟨x.1, fun h ↦ hx (Subtype.ext h), fun _ u hu ↦ memInv x.2 hu⟩
  have hξK : ∀ᶠ i in cofinite, ∀ u ∈ K i, π i u (ξ i) = ξ i :=
    (eventually_cofinite.mpr (by simp : {i | ¬ i ∉ S₁}.Finite)).mono fun i hi ↦ hξfix i hi
  have hBfin : {i | i ∉ S₁ ∧ 2 ≤ iDim (π i) (K i)}.Finite := by
    by_contra hinf
    obtain ⟨T, hTB, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf (iDim ρ box1 + 1)
    have hdisj : Disjoint T S₁ := disjoint_left.mpr fun i hiT hiS ↦ (hTB hiT).1 hiS
    have hp := hprod (S₁ ∪ T) subset_union_left
    have hle1 : 2 ^ T.card ≤ ∏ i ∈ T, iDim (π i) (U i) := by
      rw [← prod_const]; exact prod_le_prod fun i hi ↦ by
        have := hTB hi; rw [show U i = K i by simp [U, this.1]]; exact this.2
    have hle2 : ∏ i ∈ T, iDim (π i) (U i) ≤ iDim ρ box1 := le_trans (by
      rw [prod_union hdisj.symm]
      exact Nat.le_mul_of_pos_left _ (prod_pos fun i hi ↦ Nat.pos_of_ne_zero fun h0 ↦ by
        rw [prod_eq_zero (mem_union_left T hi) h0, zero_mul] at hp; omega))
      (hp ▸ Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun h0 ↦ by
        rw [h0, mul_zero] at hp; omega))
    have hpow := Nat.lt_two_pow_self (n := iDim ρ box1); rw [hTc, Nat.pow_succ] at hle1; omega
  let S₂ := S₁ ∪ hBfin.toFinset
  have hS₂d : ∀ i, i ∉ S₂ → iDim (π i) (K i) = 1 := fun i hi ↦ by
    have hi1 : i ∉ S₁ := fun h ↦ hi (mem_union_left _ h); have h1 := hge1 i hi1
    have h2 : ¬ 2 ≤ iDim (π i) (K i) := fun h ↦
      hi (mem_union_right _ (hBfin.mem_toFinset.mpr ⟨hi1, h⟩)); omega
  have hσ1 : ∀ S : Finset ι, S₂ ⊆ S → iDim (σS S) (boxE (KS S)) = 1 := fun S hS ↦
    tDim1 K hK π hπi hπa hact1 S₂ hS₂d S hS (σS S) (hσi S) (hσa S) (eS S) <|
      Nat.pos_of_ne_zero fun h0 ↦ by
        have hp := hprod S (subset_union_left.trans hS); rw [h0, mul_zero] at hp; omega
  choose wS hwSne using fun S : {S : Finset ι // S₂ ⊆ S} ↦
    have : Nontrivial (iSub (σS S.1) (boxE (KS S.1))) := nontrivial_of_finrank_eq_succ (hσ1 S.1 S.2)
    exists_ne (0 : iSub (σS S.1) (boxE (KS S.1)))
  let Ψ : ∀ S : {S : Finset ι // S₂ ⊆ S}, (⨂[k] i : S.1, W i.1) →ₗ[k] V :=
    fun S ↦ (eS S.1).symm.toLinearEquiv.toLinearMap ∘ₗ (TensorProduct.mk k _ _).flip (wS S).1
  have hΨ_inj : ∀ S, Function.Injective (Ψ S) :=
    fun S ↦ (eS S.1).symm.injective.comp (tInj fun h ↦ hwSne S (Subtype.ext h))
  have hΨ_act : ∀ (S : {S // S₂ ⊆ S}) (g : RestrictedGroup G K) (z), (∀ i, i ∉ S.1 → g i ∈ K i) →
      ρ g (Ψ S z) = Ψ S (finiteProductRep π S.1 (fun i : S.1 ↦ g i.1) z) := fun S g z hg ↦
    (eS S.1).injective <| by
      change eS S.1 (ρ g ((eS S.1).symm (z ⊗ₜ[k] (wS S).1))) = eS S.1 ((eS S.1).symm _)
      rw [eRho (eS S.1) g, (eS S.1).apply_symm_apply, (eS S.1).apply_symm_apply]
      change ((finiteProductRep π S.1) ⊠ (σS S.1)) (awEq K S.1 g) (z ⊗ₜ[k] (wS S).1) = _
      rw [externalTensor_apply_tmul, memInv (wS S).2 (mBoxE.mpr fun j ↦ by
        rw [aw2]; exact hg j.1 j.2), show (awEq K S.1 g).1 = fun i : S.1 ↦ g i.1 from
        funext fun i ↦ aw1 K S.1 g i]; rfl
  have hξ₂ : ∀ i, i ∉ S₂ → ∀ u ∈ K i, π i u (ξ i) = ξ i :=
    fun i hi ↦ hξfix i (fun h ↦ hi (mem_union_left _ h))
  obtain ⟨eG⟩ := glueEq K π hπi hπa ξ hξne S₂ hξ₂ Ψ hΨ_inj hΨ_act hirr hξK
    fun S T hST ↦ stRel K π hπi hπa ξ hξne S₂ hξ₂ Ψ hΨ_inj hΨ_act hK σS hσa eS hσ1
      wS hwSne (fun _ _ ↦ rfl) S T hST
  exact ⟨W, _, _, π, ξ, hξK, hξne, hπi, hπa,
    (eventually_cofinite.mpr (by simp : {i | ¬ i ∉ S₂}.Finite)).mono fun i hi ↦ hS₂d i hi, ⟨eG⟩,
    fun W' _ _ π' ξ' hξK' hξ' hirr' ⟨e'⟩ i ↦
      flath_restrictedTensor_unique K π π' ξ ξ' hξne hξK hξK' hπi hirr' (eG.symm.trans e') i⟩
end FlathFactorization

/-! ### Section 6: Concrete zero-binder ground witnesses and drop-one sharpness counterexamples -/
section WitnessesAndSharpness
private theorem irr_oneDim {k G : Type*} [Field k] [Group G] (ρ : Representation k G k) :
    ρ.IsIrreducible := ⟨fun P ↦ or_iff_not_imp_left.mpr fun hbot ↦ by
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hbot <| toSubmodule_injective ·)
  apply toSubmodule_injective; rw [toSubmodule_top, eq_top_iff]; intro y _
  simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0] using P.toSubmodule.smul_mem (y * x⁻¹) hxP⟩

private theorem end_eq_smul_of_finrank_one {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (h1 : finrank k V = 1) (T : Module.End k V) : ∃ c : k, ∀ v : V, T v = c • v := by
  have : Module.Finite k V := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial V := nontrivial_of_finrank_eq_succ h1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have htop : span k ({v₀} : Set V) = ⊤ := eq_top_of_finrank_eq
    (by rw [finrank_span_singleton hv₀]; exact h1.symm)
  obtain ⟨c, hc⟩ := mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top (x := T v₀))
  refine ⟨c, fun v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top (x := v))
  rw [map_smul, ← hc, smul_comm]

/-- Concrete 0-binder witness: the restricted tensor product of `ℚ^2`, `ℚ^3`, and countably many
copies of `(ℚ^1, 1)` has `ℚ`-dimension `2 * 3 = 6`. -/
theorem groundWitness_restrictedTensor_finrank :
    let d : ℕ → ℕ := fun n ↦ if n = 0 then 2 else if n = 1 then 3 else 1
    let V : ℕ → Type := fun n ↦ Fin (d n) → ℚ
    let ξ : ∀ n, V n := fun _ _ ↦ (1 : ℚ)
    finrank ℚ (RestrictedTensor ℚ V ξ) = 6 := by
  classical
  intro d V ξ
  have hξne : ∀ n, ξ n ≠ 0 := fun n h ↦
    one_ne_zero (congrFun h ⟨0, by dsimp [d]; split_ifs <;> omega⟩)
  let S : Finset ℕ := {0, 1}
  have hsurj : Function.Surjective (restrictedTensorOf (k := ℚ) V ξ S) := fun x ↦ by
    obtain ⟨T, hST, z, rfl⟩ := exists_restrictedTensorOf V ξ x S
    suffices hs : ∀ y : ⨂[ℚ] i : T, V i.1,
        ∃ w : ⨂[ℚ] i : S, V i.1, restrictedTensorPush (k := ℚ) V ξ hST w = y by
      obtain ⟨w, hw⟩ := hs z; exact ⟨w, by rw [← restrictedTensorOf_push V ξ hST, hw]⟩
    intro y; induction y using induction_on with
    | smul_tprod c f =>
      let a : T → ℚ := fun j ↦ if h : j.1 ∈ S then 1 else f j ⟨0, by
        have h0 : j.1 ≠ 0 := fun e ↦ h (by simp [S, e])
        have h1 : j.1 ≠ 1 := fun e ↦ h (by simp [S, e])
        simp [d, h0, h1]⟩
      let f' : ∀ j : T, V j.1 := fun j ↦ if h : j.1 ∈ S then f j else ξ j.1
      have hfac : f = fun j ↦ a j • f' j := funext fun j ↦ by
        by_cases hj : j.1 ∈ S
        · simp [a, f', hj]
        · have h0 : j.1 ≠ 0 := fun e ↦ hj (by simp [S, e])
          have h1 : j.1 ≠ 1 := fun e ↦ hj (by simp [S, e])
          have hd1 : d j.1 = 1 := by simp [d, h0, h1]
          funext idx
          have hidx : idx = ⟨0, by rw [hd1]; exact Nat.zero_lt_one⟩ :=
            Fin.ext (by have hlt : idx.val < 1 := hd1 ▸ idx.2; omega)
          dsimp only [a, f', ξ]; simp only [hj, ↓reduceDIte, hidx]; exact (mul_one _).symm
      refine ⟨(c * ∏ j : T, a j) • tprod ℚ (fun i : S ↦ f ⟨i.1, hST i.2⟩), ?_⟩
      conv_rhs => rw [hfac, MultilinearMap.map_smul_univ (tprod ℚ) a f']
      rw [map_smul, restrictedTensorPush_tprod, mul_smul]; congr 2
    | add _ _ ih₁ ih₂ =>
      obtain ⟨w₁, h1⟩ := ih₁; obtain ⟨w₂, h2⟩ := ih₂; exact ⟨w₁ + w₂, by rw [map_add, h1, h2]⟩
  let eRT := LinearEquiv.ofBijective (restrictedTensorOf (k := ℚ) V ξ S)
    ⟨restrictedTensorOf_injective V ξ hξne S, hsurj⟩
  let e1 := piSplit (k := ℚ) (fun i : S ↦ V i.1) (fun i ↦ i.1 = 0)
  have : Subsingleton {i : S // i.1 = 0} :=
    ⟨fun x y ↦ Subtype.ext (Subtype.ext (x.2.trans y.2.symm))⟩
  have : Subsingleton {i : S // i.1 ≠ 0} := ⟨fun x y ↦ Subtype.ext (Subtype.ext <| by
    have hx : x.1.1 = 1 := by
      have h1 := x.1.2; have h2 := x.2; simp only [S, mem_insert, mem_singleton] at h1; omega
    have hy : y.1.1 = 1 := by
      have h1 := y.1.2; have h2 := y.2; simp only [S, mem_insert, mem_singleton] at h1; omega
    exact hx.trans hy.symm)⟩
  let eL : (⨂[ℚ] i : {i : S // i.1 = 0}, V i.1.1) ≃ₗ[ℚ] V 0 :=
    subsingletonEquiv (⟨⟨0, by simp [S]⟩, rfl⟩ : {i : S // i.1 = 0})
  let eR : (⨂[ℚ] i : {i : S // i.1 ≠ 0}, V i.1.1) ≃ₗ[ℚ] V 1 :=
    subsingletonEquiv (⟨⟨1, by simp [S]⟩, by decide⟩ : {i : S // i.1 ≠ 0})
  rw [← eRT.finrank_eq, (e1.trans (TensorProduct.congr eL eR)).finrank_eq, finrank_tensorProduct]
  change finrank ℚ (Fin 2 → ℚ) * finrank ℚ (Fin 3 → ℚ) = 6
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- Concrete 0-binder witness: Flath factorization and local-factor uniqueness applied to the
coordinate-0 sign character of `∏_{n : ℕ} (ℤ/2ℤ)` over `AlgebraicClosure ℚ`. -/
theorem groundWitness_profinite_factorization :
    let k := AlgebraicClosure ℚ
    let G : ℕ → Type := fun _ ↦ Multiplicative (ZMod 2)
    let K : ∀ n : ℕ, OpenSubgroup (G n) := fun _ ↦ ⊤
    let sgn : Representation k (Multiplicative (ZMod 2)) k :=
      { toFun := fun g ↦ (if Multiplicative.toAdd g = 0 then (1 : k) else (-1 : k)) • LinearMap.id
        map_one' := LinearMap.ext fun _ ↦ by simp
        map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
          have hg : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 :=
            match Multiplicative.toAdd g with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
          have hh : Multiplicative.toAdd h = 0 ∨ Multiplicative.toAdd h = 1 :=
            match Multiplicative.toAdd h with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
          rcases hg with hg | hg <;> rcases hh with hh | hh <;>
            simp [hg, hh, show (1 : ZMod 2) + 1 = 0 by decide] }
    let ρ : Representation k (RestrictedGroup G K) k :=
      sgn.comp ⟨⟨fun g ↦ g 0, rfl⟩, fun _ _ ↦ rfl⟩
    ∃ (W : ℕ → Type) (_ : ∀ n, AddCommGroup (W n)) (_ : ∀ n, Module k (W n))
      (π : ∀ n, Representation k (G n) (W n)) (ξ : ∀ n, W n)
      (hξK : ∀ᶠ n in cofinite, ∀ u ∈ K n, π n u (ξ n) = ξ n),
      (∀ n, (π n).IsIrreducible) ∧ (∀ n, (π n).IsAdmissible) ∧
      Nonempty (ρ.Equiv (restrictedTensorRep π K ξ hξK)) ∧
      Nonempty ((π 0).Equiv sgn) ∧
      (∀ n, n ≠ 0 → Nonempty ((π n).Equiv (Representation.trivial k (G n) k))) := by
  classical
  intro k G K sgn ρ
  have : NonarchimedeanGroup (Multiplicative (ZMod 2)) :=
    ⟨fun _ h ↦ ⟨⟨⊥, isOpen_discrete _⟩, fun x hx ↦ by
      rw [show x = 1 from hx]; exact mem_of_mem_nhds h⟩⟩
  let U0 : OpenSubgroup (Multiplicative (ZMod 2)) := ⟨⊥, isOpen_discrete _⟩
  have hρsm : ρ.IsSmooth := isSmooth_iff.mpr fun x ↦
    ⟨openSubgroupBox K {0} (fun _ ↦ U0), fun g hg ↦ by
      have hg0 : g 0 = 1 := (mem_openSubgroupBox.mp hg).1 ⟨0, mem_singleton_self 0⟩
      change sgn (g 0) x = x; rw [hg0, map_one]; rfl⟩
  have hρadm : ρ.IsAdmissible := isAdmissible_iff.mpr ⟨hρsm, fun _ _ ↦ inferInstance⟩
  have hρirr : ρ.IsIrreducible := irr_oneDim ρ
  obtain ⟨W, _, _, π, ξ, hξK, hξne, hπi, hπa, _, ⟨e⟩, huniq⟩ :=
    flath_restrictedTensor_factorization K (fun _ ↦ isCompact_univ) hρadm hρirr
  let π₀ : ∀ n : ℕ, Representation k (G n) k := fun n ↦
    if n = 0 then sgn else Representation.trivial k (G n) k
  let ξ₀ : ∀ _ : ℕ, k := fun _ ↦ 1
  have hξK₀ : ∀ᶠ n in cofinite, ∀ u ∈ K n, π₀ n u (ξ₀ n) = ξ₀ n :=
    (eventually_cofinite.mpr (by simp : {n : ℕ | ¬ n ≠ 0}.Finite)).mono fun n (hn : n ≠ 0) u _ ↦ by
      simp [π₀, hn, ξ₀]
  have hπ₀i : ∀ n, (π₀ n).IsIrreducible := fun n ↦ irr_oneDim (π₀ n)
  let x₀ : RestrictedTensor k (fun _ : ℕ ↦ k) ξ₀ :=
    restrictedTensorOf (k := k) (fun _ : ℕ ↦ k) ξ₀ ∅ (tprod k fun v : (∅ : Finset ℕ) ↦ (1 : k))
  have hx₀val : (x₀ : ⨂[k] _ : ℕ, k) = tprod k ξ₀ := by
    dsimp only [x₀]; rw [restrictedTensorOf_tprod]; rfl
  have hx₀ne : x₀ ≠ 0 := fun h ↦
    tprod_ne_zero_of_ne_zero (fun _ : ℕ ↦ k) ξ₀ (fun _ ↦ one_ne_zero)
      (hx₀val ▸ congrArg Subtype.val h)
  have hact₀ : ∀ g : RestrictedGroup G K,
      restrictedTensorRep π₀ K ξ₀ hξK₀ g x₀ =
        (if Multiplicative.toAdd (g 0) = 0 then (1 : k) else (-1 : k)) • x₀ := fun g ↦ by
    apply Subtype.ext; rw [restrictedTensorRep_apply_val, Submodule.coe_smul, hx₀val, map_tprod]
    let c : k := if Multiplicative.toAdd (g 0) = 0 then 1 else -1
    have hfun : (fun n : ℕ ↦ π₀ n (g n) (ξ₀ n)) = Function.update ξ₀ 0 (c • ξ₀ 0) :=
      funext fun n ↦ by
        by_cases hn : n = 0
        · subst hn; rw [Function.update_self]; change c * 1 = c * 1; rfl
        · simp [hn, π₀, ξ₀]
    rw [hfun, MultilinearMap.map_update_smul, Function.update_eq_self]; rfl
  let F : IntertwiningMap ρ (restrictedTensorRep π₀ K ξ₀ hξK₀) :=
    ⟨LinearMap.toSpanSingleton k _ x₀, fun g ↦ LinearMap.ext fun c ↦ by
      change (ρ g c) • x₀ = restrictedTensorRep π₀ K ξ₀ hξK₀ g (c • x₀)
      rw [map_smul, hact₀ g, smul_smul]
      change ((if Multiplicative.toAdd (g 0) = 0 then (1 : k) else -1) * c) • x₀ = _; rw [mul_comm]⟩
  have hπ₀adm : ∀ n, (π₀ n).IsAdmissible := fun n ↦
    isAdmissible_of_finite (isSmooth_of_discreteTopology (π₀ n))
  have hσ₀irr := isIrreducible_restrictedTensorRep (V := fun _ : ℕ ↦ k) π₀ K ξ₀
    (fun _ ↦ one_ne_zero) hξK₀ hπ₀adm hπ₀i
  have hFinj : Function.Injective F := fun a b h ↦ by_contra fun hne ↦ hx₀ne <| Subtype.ext <| by
    have h0 : (a - b) • x₀.1 = 0 := by
      simpa [F] using congrArg Subtype.val ((map_sub F.toLinearMap a b).trans (sub_eq_zero.mpr h))
    exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
  have hFsurj : Function.Surjective F := fun y ↦ by
    let Q : Subrepresentation (restrictedTensorRep π₀ K ξ₀ hξK₀) :=
      ⟨LinearMap.range F.toLinearMap, by rintro g _ ⟨c, rfl⟩; exact ⟨ρ g c, mRho F g c⟩⟩
    have hQtop : Q = ⊤ := (hσ₀irr.eq_bot_or_eq_top Q).resolve_left fun hbot ↦ hx₀ne <| by
      have hm : x₀ ∈ Q.toSubmodule := ⟨1, by simp [F]⟩; rw [hbot] at hm; exact hm
    exact show y ∈ LinearMap.range F.toLinearMap by change y ∈ Q.toSubmodule; rw [hQtop]; trivial
  have hu := huniq (fun _ ↦ k) π₀ ξ₀ hξK₀ (fun _ ↦ one_ne_zero) hπ₀i ⟨F.ofBijective ⟨hFinj, hFsurj⟩⟩
  exact ⟨W, _, _, π, ξ, hξK, hπi, hπa, ⟨e⟩, by simpa [π₀] using hu 0,
    fun n hn ↦ by simpa [π₀, hn] using hu n⟩

/-- Drop-one sharpness (dropping irreducibility): the admissible representation
`(1 ⊠ 1) ⊕ (sgn ⊠ sgn)` of `(ℤ/2ℤ) × (ℤ/2ℤ)` over `AlgebraicClosure ℚ` does not factor as
`ρ₁ ⊠ ρ₂`. -/
theorem sharpness_drop_irreducible :
    let k := AlgebraicClosure ℚ
    let G := Multiplicative (ZMod 2)
    let sg : G → k := fun g ↦ if Multiplicative.toAdd g = 0 then 1 else -1
    let ρ : Representation k (G × G) (k × k) :=
      { toFun := fun g ↦
          { toFun := fun p ↦ (p.1, sg g.1 * sg g.2 * p.2)
            map_add' := fun _ _ ↦ Prod.ext rfl (by simp only [Prod.snd_add]; ring)
            map_smul' := fun c p ↦ Prod.ext rfl
              (by change sg g.1 * sg g.2 * (c * p.2) = c * (sg g.1 * sg g.2 * p.2); ring) }
        map_one' := LinearMap.ext fun p ↦ by ext <;> simp [sg]
        map_mul' := fun g h ↦ LinearMap.ext fun p ↦ by
          have hmul : ∀ a b : G, sg (a * b) = sg a * sg b := fun a b ↦ by
            have ha : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 :=
              match Multiplicative.toAdd a with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
            have hb : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 :=
              match Multiplicative.toAdd b with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
            rcases ha with ha | ha <;> rcases hb with hb | hb <;>
              · dsimp only [sg]; rw [toAdd_mul, ha, hb]
                simp [show (1 : ZMod 2) + 1 = 0 by rfl]
          exact Prod.ext rfl (by
            change sg (g.1 * h.1) * sg (g.2 * h.2) * p.2 =
              sg g.1 * sg g.2 * (sg h.1 * sg h.2 * p.2)
            rw [hmul, hmul]; ring) }
    ρ.IsAdmissible ∧ ¬ ρ.IsIrreducible ∧
      ¬ ∃ (V₁ : Type) (_ : AddCommGroup V₁) (_ : Module k V₁)
          (V₂ : Type) (_ : AddCommGroup V₂) (_ : Module k V₂)
          (ρ₁ : Representation k G V₁) (ρ₂ : Representation k G V₂),
          Nonempty (ρ.Equiv (ρ₁ ⊠ ρ₂)) := by
  intro k G sg ρ
  refine ⟨isAdmissible_of_finite (isSmooth_of_discreteTopology ρ), ?_, ?_⟩
  · intro hirr
    let v10 : k × k := (1, 0)
    let P : Subrepresentation ρ :=
      ⟨Submodule.span k {v10}, fun g _ hx ↦ Submodule.span_induction
        (by rintro _ rfl; exact Submodule.subset_span (by simp [ρ, v10]))
        (by simp) (fun _ _ _ _ a b ↦ by rw [map_add]; exact add_mem a b)
        (fun c _ _ ih ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ih) hx⟩
    rcases hirr.eq_bot_or_eq_top P with hbot | htop
    · have hm : v10 ∈ P.toSubmodule := Submodule.subset_span rfl
      rw [hbot] at hm; exact one_ne_zero (congrArg Prod.fst hm)
    · have hm : ((0, 1) : k × k) ∈ P.toSubmodule := by rw [htop]; trivial
      obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
      exact (one_ne_zero : (1 : k) ≠ 0) (by simpa [v10] using (congrArg Prod.snd hc).symm)
  · rintro ⟨V₁, _, _, V₂, _, _, ρ₁, ρ₂, ⟨e⟩⟩
    have hmul : finrank k V₁ * finrank k V₂ = 2 := by
      rw [← finrank_tensorProduct, ← e.toLinearEquiv.finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    have h12 : finrank k V₁ = 1 ∨ finrank k V₂ = 1 := by
      have hle : finrank k V₁ ≤ 2 := Nat.le_of_dvd (by decide) ⟨finrank k V₂, hmul.symm⟩
      interval_cases h : finrank k V₁ <;> omega
    let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
    have hne : (1 : k) ≠ -1 := fun h ↦ by
      have : (2 : k) = 0 := by linear_combination h
      exact two_ne_zero this
    rcases h12 with h1 | h2
    · obtain ⟨c, hc⟩ := end_eq_smul_of_finrank_one h1 (ρ₁ g₁)
      have hsc : ∀ p : k × k, ρ (g₁, 1) p = c • p := fun p ↦ e.injective <| by
        change e (ρ (g₁, 1) p) = e (c • p); rw [eRho e (g₁, 1) p, map_smul, eInl]
        generalize e p = t
        induction t using inductionOn with
        | tmul x y => simp [hc x, smul_tmul']
        | add _ _ a b => simp only [map_add, smul_add, a, b]
      have h10 : (1 : k) = c := by simpa [ρ, sg, g₁] using (congrArg Prod.fst (hsc (1, 0)))
      have h01 : (-1 : k) = c := by simpa [ρ, sg, g₁] using (congrArg Prod.snd (hsc (0, 1)))
      exact hne (h10.trans h01.symm)
    · obtain ⟨c, hc⟩ := end_eq_smul_of_finrank_one h2 (ρ₂ g₁)
      have hsc : ∀ p : k × k, ρ (1, g₁) p = c • p := fun p ↦ e.injective <| by
        change e (ρ (1, g₁) p) = e (c • p); rw [eRho e (1, g₁) p, map_smul]
        generalize e p = t
        induction t using inductionOn with
        | tmul x y => simp [hc y, tmul_smul]
        | add _ _ a b => simp only [map_add, smul_add, a, b]
      have h10 : (1 : k) = c := by simpa [ρ, sg, g₁] using (congrArg Prod.fst (hsc (1, 0)))
      have h01 : (-1 : k) = c := by simpa [ρ, sg, g₁] using (congrArg Prod.snd (hsc (0, 1)))
      exact hne (h10.trans h01.symm)

/-- Drop-one sharpness (dropping `IsAlgClosed`): the irreducible admissible `ℚ`-representation of
`(ℤ/4ℤ) × (ℤ/4ℤ)` on `ℚ × ℚ` via quarter-turn rotations does not factor over `ℚ`. -/
theorem sharpness_drop_isAlgClosed :
    let G := Multiplicative (ZMod 4)
    let rot : Module.End ℚ (ℚ × ℚ) :=
      { toFun := fun p ↦ (-p.2, p.1)
        map_add' := fun p q ↦ Prod.ext (by change -(p.2 + q.2) = -p.2 + -q.2; ring) rfl
        map_smul' := fun _ _ ↦ by ext <;> simp }
    let ρ : Representation ℚ (G × G) (ℚ × ℚ) :=
      { toFun := fun g ↦ rot ^ ((Multiplicative.toAdd g.1 + Multiplicative.toAdd g.2).val)
        map_one' := by simp
        map_mul' := fun g h ↦ by
          have h4 : rot ^ 4 = 1 := LinearMap.ext fun p ↦ by
            ext <;> simp [pow_succ, rot]
          have hpow : ∀ n : ℕ, rot ^ n = rot ^ (n % 4) := fun n ↦ by
            conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, h4, one_pow, one_mul]
          simp only [Prod.fst_mul, Prod.snd_mul]
          rw [toAdd_mul, toAdd_mul, ← pow_add, hpow, hpow (_ + _)]
          congr 1
          have hadd : ((Multiplicative.toAdd g.1 + Multiplicative.toAdd h.1) +
              (Multiplicative.toAdd g.2 + Multiplicative.toAdd h.2)).val =
              ((Multiplicative.toAdd g.1 + Multiplicative.toAdd g.2).val +
               (Multiplicative.toAdd h.1 + Multiplicative.toAdd h.2).val) % 4 := by
            rw [show (Multiplicative.toAdd g.1 + Multiplicative.toAdd h.1) +
                (Multiplicative.toAdd g.2 + Multiplicative.toAdd h.2) =
                (Multiplicative.toAdd g.1 + Multiplicative.toAdd g.2) +
                (Multiplicative.toAdd h.1 + Multiplicative.toAdd h.2) by abel]
            exact ZMod.val_add _ _
          rw [hadd, Nat.mod_mod] }
    ρ.IsAdmissible ∧ ρ.IsIrreducible ∧
      ¬ ∃ (V₁ : Type) (_ : AddCommGroup V₁) (_ : Module ℚ V₁)
          (V₂ : Type) (_ : AddCommGroup V₂) (_ : Module ℚ V₂)
          (ρ₁ : Representation ℚ G V₁) (ρ₂ : Representation ℚ G V₂),
          Nonempty (ρ.Equiv (ρ₁ ⊠ ρ₂)) := by
  intro G rot ρ
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod 4)
  have hrot1 : ρ (g₁, 1) = rot := by
    change rot ^ ((1 + 0 : ZMod 4).val) = rot
    rw [add_zero, show ZMod.val (1 : ZMod 4) = 1 from rfl, pow_one]
  have hrot2 : ρ (1, g₁) = rot := by
    change rot ^ ((0 + 1 : ZMod 4).val) = rot
    rw [zero_add, show ZMod.val (1 : ZMod 4) = 1 from rfl, pow_one]
  refine ⟨isAdmissible_of_finite (isSmooth_of_discreteTopology ρ),
    ⟨fun P ↦ or_iff_not_imp_left.mpr fun hbot ↦ ?_⟩, ?_⟩
  · obtain ⟨⟨x, y⟩, hxyP, hxy0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hbot <| toSubmodule_injective ·)
    have hrotP : (-y, x) ∈ P.toSubmodule := by
      simpa [hrot1, rot] using P.apply_mem_toSubmodule (g₁, 1) hxyP
    have hdet : x ^ 2 + y ^ 2 ≠ 0 := by
      intro h0
      have hx0 : x = 0 := by nlinarith
      have hy0 : y = 0 := by nlinarith
      exact hxy0 (Prod.ext hx0 hy0)
    apply toSubmodule_injective; rw [toSubmodule_top, eq_top_iff]; rintro ⟨a, b⟩ _
    let u : ℚ := (a * x + b * y) / (x ^ 2 + y ^ 2)
    let v : ℚ := (b * x - a * y) / (x ^ 2 + y ^ 2)
    have hcomb : u • (x, y) + v • (-y, x) = (a, b) := by
      ext <;> simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, u, v] <;>
        field_simp [hdet] <;> ring
    exact hcomb ▸ add_mem (P.toSubmodule.smul_mem u hxyP) (P.toSubmodule.smul_mem v hrotP)
  · rintro ⟨V₁, _, _, V₂, _, _, ρ₁, ρ₂, ⟨e⟩⟩
    have hmul : finrank ℚ V₁ * finrank ℚ V₂ = 2 := by
      rw [← finrank_tensorProduct, ← e.toLinearEquiv.finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    have h12 : finrank ℚ V₁ = 1 ∨ finrank ℚ V₂ = 1 := by
      have hle : finrank ℚ V₁ ≤ 2 := Nat.le_of_dvd (by decide) ⟨finrank ℚ V₂, hmul.symm⟩
      interval_cases h : finrank ℚ V₁ <;> omega
    rcases h12 with h1 | h2
    · obtain ⟨c, hc⟩ := end_eq_smul_of_finrank_one h1 (ρ₁ g₁)
      have hsc : ∀ p : ℚ × ℚ, rot p = c • p := fun p ↦ e.injective <| by
        change e (rot p) = e (c • p); rw [← hrot1, eRho e (g₁, 1) p, map_smul, eInl]
        generalize e p = t
        induction t using inductionOn with
        | tmul x y => simp [hc x, smul_tmul']
        | add _ _ a b => simp only [map_add, smul_add, a, b]
      exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [rot] using congrArg Prod.snd (hsc (1, 0)))
    · obtain ⟨c, hc⟩ := end_eq_smul_of_finrank_one h2 (ρ₂ g₁)
      have hsc : ∀ p : ℚ × ℚ, rot p = c • p := fun p ↦ e.injective <| by
        change e (rot p) = e (c • p); rw [← hrot2, eRho e (1, g₁) p, map_smul]
        generalize e p = t
        induction t using inductionOn with
        | tmul x y => simp [hc y, tmul_smul]
        | add _ _ a b => simp only [map_add, smul_add, a, b]
      exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [rot] using congrArg Prod.snd (hsc (1, 0)))

/-- Drop-one sharpness (dropping smoothness): there exists a discontinuous irreducible 1-dimensional
character of `∏_{n : ℕ} (ℤ/2ℤ)` over `AlgebraicClosure ℚ` that is not equivalent to any
restricted tensor product of smooth local representations. -/
theorem sharpness_drop_smooth :
    let k := AlgebraicClosure ℚ
    let G : ℕ → Type := fun _ ↦ Multiplicative (ZMod 2)
    let K : ∀ n : ℕ, OpenSubgroup (G n) := fun _ ↦ ⊤
    ∃ χ : Representation k (RestrictedGroup G K) k,
      χ.IsIrreducible ∧ ¬ χ.IsSmooth ∧
      ¬ ∃ (W : ℕ → Type) (_ : ∀ n, AddCommGroup (W n)) (_ : ∀ n, Module k (W n))
          (π : ∀ n, Representation k (G n) (W n)) (ξ : ∀ n, W n)
          (hξK : ∀ᶠ n in cofinite, ∀ u ∈ K n, π n u (ξ n) = ξ n),
          (∀ n, (π n).IsSmooth) ∧ Nonempty (χ.Equiv (restrictedTensorRep π K ξ hξK)) := by
  classical
  intro k G K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : NonarchimedeanGroup (Multiplicative (ZMod 2)) :=
    ⟨fun _ h ↦ ⟨⟨⊥, isOpen_discrete _⟩, fun x hx ↦ by
      rw [show x = 1 from hx]; exact mem_of_mem_nhds h⟩⟩
  let F : Submodule (ZMod 2) (ℕ → ZMod 2) :=
    { carrier := {f | Set.Finite {n | f n ≠ 0}}
      add_mem' := fun {f g} hf hg ↦ (hf.union hg).subset fun n hn ↦ by
        by_cases hf0 : f n = 0
        · by_cases hg0 : g n = 0
          · exact False.elim (hn (by simp [hf0, hg0]))
          · exact Or.inr hg0
        · exact Or.inl hf0
      zero_mem' := by simp
      smul_mem' := fun c {f} hf ↦ hf.subset fun n hn ↦ fun h0 ↦ hn (by simp [h0]) }
  let ones : ℕ → ZMod 2 := fun _ ↦ 1
  have hones : Submodule.Quotient.mk (p := F) ones ≠ 0 := fun h ↦ by
    have hfin : Set.Finite {n : ℕ | ones n ≠ 0} := (Submodule.Quotient.mk_eq_zero F).mp h
    have : Set.Finite (Set.univ : Set ℕ) := hfin.subset fun _ _ ↦ by simp [ones]
    exact Set.infinite_univ this
  obtain ⟨ψ, hψ⟩ := exists_dual_eq_one (ZMod 2) hones
  let ℓ : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ψ.comp F.mkQ
  have hℓF : ∀ f ∈ F, ℓ f = 0 := fun f hf ↦ by
    change ψ (Submodule.Quotient.mk f) = 0; rw [(Submodule.Quotient.mk_eq_zero F).mpr hf, map_zero]
  have hℓ1 : ℓ ones = 1 := hψ
  let χ : Representation k (RestrictedGroup G K) k :=
    { toFun := fun g ↦ (if ℓ (fun n ↦ Multiplicative.toAdd (g n)) = 0 then (1 : k) else -1) •
        LinearMap.id
      map_one' := LinearMap.ext fun x ↦ by
        change (if ℓ (0 : ℕ → ZMod 2) = 0 then (1 : k) else -1) • x = x; simp
      map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by
        have hm : ℓ (fun n ↦ Multiplicative.toAdd ((g * h) n)) =
            ℓ (fun n ↦ Multiplicative.toAdd (g n)) + ℓ (fun n ↦ Multiplicative.toAdd (h n)) := by
          rw [← map_add]; rfl
        rw [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          LinearMap.id_apply, LinearMap.id_apply, hm, smul_smul]
        have h11 : (1 : ZMod 2) + 1 = 0 := rfl
        have ha : ℓ (fun n ↦ Multiplicative.toAdd (g n)) = 0 ∨
            ℓ (fun n ↦ Multiplicative.toAdd (g n)) = 1 :=
          match ℓ (fun n ↦ Multiplicative.toAdd (g n)) with
          | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        have hb : ℓ (fun n ↦ Multiplicative.toAdd (h n)) = 0 ∨
            ℓ (fun n ↦ Multiplicative.toAdd (h n)) = 1 :=
          match ℓ (fun n ↦ Multiplicative.toAdd (h n)) with
          | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h11] }
  have hnsm : ¬ χ.IsSmooth := fun hsm ↦ by
    obtain ⟨Ω, hΩ⟩ := isSmooth_iff.mp hsm (1 : k)
    obtain ⟨S, U, _, hsub⟩ := exists_openSubgroupBox_subset K (Ω.isOpen.mem_nhds Ω.one_mem)
    let g : RestrictedGroup G K :=
      RestrictedProduct.mk (fun n ↦ if n ∈ S then 1 else Multiplicative.ofAdd (1 : ZMod 2))
        (Eventually.of_forall fun _ ↦ trivial)
    have hgΩ : g ∈ Ω := hsub (mem_openSubgroupBox.mpr ⟨fun v ↦ by
      simp [g, v.2], fun _ _ ↦ trivial⟩)
    have h1 : χ g 1 = 1 := hΩ g hgΩ
    let indS : ℕ → ZMod 2 := fun n ↦ if n ∈ S then 1 else 0
    have hindF : indS ∈ F := S.finite_toSet.subset fun n hn ↦ by
      by_contra h; exact hn (by simp [indS, show n ∉ S from h])
    have hsum : (fun n ↦ Multiplicative.toAdd (g n)) + indS = ones := funext fun n ↦ by
      by_cases hn : n ∈ S <;> simp [g, indS, ones, hn]
    have hℓg : ℓ (fun n ↦ Multiplicative.toAdd (g n)) = 1 := by
      have := congrArg ℓ hsum; rw [map_add, hℓF indS hindF, add_zero, hℓ1] at this; exact this
    have hneg : (-1 : k) = 1 := by simpa [χ, hℓg] using h1
    have : (2 : k) = 0 := by linear_combination -hneg
    exact two_ne_zero this
  refine ⟨χ, irr_oneDim χ, hnsm, ?_⟩
  rintro ⟨W, _, _, π, ξ, hξK, hπsm, ⟨e⟩⟩
  refine hnsm (Representation.IsSmooth.of_equiv ?_ e.symm)
  rw [Representation.isSmooth_iff_smoothSubmodule_eq_top, eq_top_iff]
  intro x _
  obtain ⟨S, hS, z, rfl⟩ := exists_restrictedTensorOf W ξ x (eventually_cofinite.mp hξK).toFinset
  induction z using induction_on with
  | smul_tprod c f =>
    rw [map_smul]; refine Submodule.smul_mem _ c ?_
    choose U hU using fun v : S ↦ isSmooth_iff.mp (hπsm v.1) (f v)
    refine ⟨openSubgroupBox K S U, fun g hg ↦ ?_⟩
    have hmem := mem_openSubgroupBox.mp hg
    rw [restrictedTensorRep_of π K ξ hξK S g fun v hv ↦ by
      have hKv : ∀ u ∈ K v, π v u (ξ v) = ξ v := by_contra fun hn ↦ hv
        (hS ((eventually_cofinite.mp hξK).mem_toFinset.mpr hn))
      exact hKv (g v) (hmem.2 v hv)]
    congr 1; rw [finiteProductRep_apply, map_tprod]; congr 1
    exact funext fun v ↦ hU v (g v.1) (hmem.1 v)
  | add _ _ a b => rw [map_add]; exact add_mem (a trivial) (b trivial)

/-- Drop-one sharpness (dropping admissibility): the smooth irreducible action of `Fˣ × Fˣ`
(discrete) on `F = RatFunc (AlgebraicClosure ℚ)` by `(g₁, g₂) • f = g₁ * g₂ * f` is not
admissible and does not factor as `ρ₁ ⊠ ρ₂`. -/
theorem sharpness_drop_admissible :
    let k := AlgebraicClosure ℚ
    let F := RatFunc k
    let : TopologicalSpace Fˣ := ⊥
    let ρ : Representation k (Fˣ × Fˣ) F :=
      { toFun := fun g ↦
          { toFun := fun x ↦ (g.1 : F) * (g.2 : F) * x
            map_add' := fun _ _ ↦ by ring
            map_smul' := fun c x ↦ by
              simp only [RingHom.id_apply, Algebra.smul_def]; ring }
        map_one' := LinearMap.ext fun x ↦ by simp
        map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by simp; ring }
    ρ.IsSmooth ∧ ρ.IsIrreducible ∧ ¬ ρ.IsAdmissible ∧
      ¬ ∃ (V₁ : Type) (_ : AddCommGroup V₁) (_ : Module k V₁)
          (V₂ : Type) (_ : AddCommGroup V₂) (_ : Module k V₂)
          (ρ₁ : Representation k Fˣ V₁) (ρ₂ : Representation k Fˣ V₂),
          Nonempty (ρ.Equiv (ρ₁ ⊠ ρ₂)) := by
  intro k F _ ρ
  have : DiscreteTopology Fˣ := ⟨rfl⟩
  have hnotfin : ¬ Module.Finite k F := fun hF ↦
    Module.not_finite_of_infinite_basis (Polynomial.basisMonomials k) <|
      Module.Finite.of_injective (IsScalarTower.toAlgHom k (Polynomial k) F).toLinearMap
        (IsFractionRing.injective (Polynomial k) F)
  have hirr_side : ∀ (φ : Fˣ →* Fˣ × Fˣ) (hφ : ∀ u : Fˣ, (φ u).1 * (φ u).2 = u),
      Representation.IsIrreducible (ρ.comp φ) := fun φ hφ ↦
    ⟨fun P ↦ or_iff_not_imp_left.mpr fun hbot ↦ by
      obtain ⟨x, hxP, hx0⟩ :=
        Submodule.exists_mem_ne_zero_of_ne_bot (hbot <| toSubmodule_injective ·)
      apply toSubmodule_injective; rw [toSubmodule_top, eq_top_iff]; intro y _
      by_cases hy : y = 0
      · subst hy; exact P.toSubmodule.zero_mem
      · let u : Fˣ := Units.mk0 (y * x⁻¹) (mul_ne_zero hy (inv_ne_zero hx0))
        have hu : ρ (φ u) x = y := by
          change ((φ u).1 : F) * ((φ u).2 : F) * x = y
          rw [← Units.val_mul, hφ u]; simp [u, mul_assoc, inv_mul_cancel₀ hx0]
        exact hu ▸ P.apply_mem_toSubmodule u hxP⟩
  have hirrL := hirr_side (MonoidHom.inl Fˣ Fˣ) (fun _ ↦ mul_one _)
  have hirrR := hirr_side (MonoidHom.inr Fˣ Fˣ) (fun _ ↦ one_mul _)
  have hirr : ρ.IsIrreducible := ⟨fun P ↦ by
    let PL : Subrepresentation (ρ.comp (MonoidHom.inl Fˣ Fˣ)) :=
      ⟨P.toSubmodule, fun g _ hx ↦ P.apply_mem_toSubmodule (g, 1) hx⟩
    exact (hirrL.eq_bot_or_eq_top PL).imp
      (fun h ↦ toSubmodule_injective (congrArg (·.toSubmodule) h))
      (fun h ↦ toSubmodule_injective (congrArg (·.toSubmodule) h))⟩
  have hnadm : ¬ ρ.IsAdmissible := fun hadm ↦ by
    let U0 : OpenSubgroup (Fˣ × Fˣ) := ⟨⊥, isOpen_discrete _⟩
    have hfin := hadm.finite_invariants U0 isCompact_singleton
    have htop : invariants (ρ.comp U0.toSubgroup.subtype) = ⊤ := eq_top_iff.mpr fun _ _ ⟨g, hg⟩ ↦ by
      have hg1 : g = 1 := hg; change ρ g _ = _; rw [hg1, map_one]; rfl
    rw [htop] at hfin; exact hnotfin (Module.Finite.equiv Submodule.topEquiv)
  refine ⟨isSmooth_of_discreteTopology ρ, hirr, hnadm, ?_⟩
  rintro ⟨V₁, _, _, V₂, _, _, ρ₁, ρ₂, ⟨e⟩⟩
  have : Nontrivial (V₁ ⊗[k] V₂) := ⟨⟨e 1, e 0, fun h ↦ one_ne_zero (e.injective h)⟩⟩
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : V₁ ⊗[k] V₂)
  have hv₁ne : ∃ v₁ : V₁, v₁ ≠ 0 := by_contra fun h ↦ hz₀ <| by
    clear hz₀; induction z₀ using inductionOn with
    | tmul x _ => rw [not_not.mp (not_exists.mp h x), zero_tmul]
    | add _ _ a b => rw [a, b, add_zero]
  have hv₂ne : ∃ v₂ : V₂, v₂ ≠ 0 := by_contra fun h ↦ hz₀ <| by
    clear hz₀; induction z₀ using inductionOn with
    | tmul _ y => rw [not_not.mp (not_exists.mp h y), tmul_zero]
    | add _ _ a b => rw [a, b, add_zero]
  obtain ⟨v₁, hv₁⟩ := hv₁ne; obtain ⟨v₂, hv₂⟩ := hv₂ne
  have hfin₂ : Module.Finite k V₂ := by
    have hirrL' := (eComp e (MonoidHom.inl Fˣ Fˣ)).isIrreducible hirrL
    let Q : Subrepresentation ((ρ₁ ⊠ ρ₂).comp (MonoidHom.inl Fˣ Fˣ)) :=
      ⟨LinearMap.range ((TensorProduct.mk k V₁ V₂).flip v₂), by
        rintro g₁ _ ⟨x, rfl⟩; exact ⟨ρ₁ g₁ x, by simp⟩⟩
    have hQtop : Q = ⊤ := (hirrL'.eq_bot_or_eq_top Q).resolve_left fun hbot ↦ by
      have hm : v₁ ⊗ₜ[k] v₂ ∈ Q.toSubmodule := ⟨v₁, rfl⟩
      rw [hbot] at hm; exact tmul_ne_zero hv₁ hv₂ hm
    obtain ⟨α, hα⟩ := exists_dual_eq_one k hv₁
    have hspan : span k ({v₂} : Set V₂) = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      obtain ⟨x, hx⟩ : v₁ ⊗ₜ[k] y ∈ Q.toSubmodule := by rw [hQtop]; trivial
      exact mem_span_singleton.mpr ⟨α x, by
        simpa [hα] using congrArg (fun t ↦ lid k V₂ (α.rTensor V₂ t)) hx⟩
    exact Module.finite_def.mpr (hspan ▸ Submodule.fg_span_singleton v₂)
  have hfin₁ : Module.Finite k V₁ := by
    have hirrR' := (eComp e (MonoidHom.inr Fˣ Fˣ)).isIrreducible hirrR
    let Q : Subrepresentation ((ρ₁ ⊠ ρ₂).comp (MonoidHom.inr Fˣ Fˣ)) :=
      ⟨LinearMap.range (TensorProduct.mk k V₁ V₂ v₁), by
        rintro g₂ _ ⟨y, rfl⟩; exact ⟨ρ₂ g₂ y, by simp⟩⟩
    have hQtop : Q = ⊤ := (hirrR'.eq_bot_or_eq_top Q).resolve_left fun hbot ↦ by
      have hm : v₁ ⊗ₜ[k] v₂ ∈ Q.toSubmodule := ⟨v₂, rfl⟩
      rw [hbot] at hm; exact tmul_ne_zero hv₁ hv₂ hm
    obtain ⟨β, hβ⟩ := exists_dual_eq_one k hv₂
    have hspan : span k ({v₁} : Set V₁) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨y, hy⟩ : x ⊗ₜ[k] v₂ ∈ Q.toSubmodule := by rw [hQtop]; trivial
      exact mem_span_singleton.mpr ⟨β y, by
        simpa [hβ] using congrArg (fun t ↦ rid k V₁ (β.lTensor V₁ t)) hy⟩
    exact Module.finite_def.mpr (hspan ▸ Submodule.fg_span_singleton v₁)
  exact hnotfin (Module.Finite.equiv e.toLinearEquiv.symm)

end WitnessesAndSharpness

end PaperLib.SmoothAdmissible
