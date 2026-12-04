/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Normed.Module.Alternating.TopDegree
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Curvilinear Webs, Differential Form Pullbacks, and Abelian Relations

Foundational theory of real-analytic (`ℝ`) and complex-analytic (`ℂ`) curvilinear `d`-webs on a
nonempty open preconnected domain `U ⊆ (Fin n → 𝕜)` over an arbitrary `[RCLike 𝕜]`.

A curvilinear `d`-web `W : CurvilinearWeb 𝕜 n d U` is specified by `d` analytic regular submersions
`u_i : (Fin n → 𝕜) → (Fin (n - 1) → 𝕜)` on `U` whose one-dimensional tangent kernel distributions
`ker (D u_i(x))` are in general position at every point `x ∈ U`: any `m ≤ n` nonzero tangent
vectors drawn from distinct foliation kernels at `x` are linearly independent over `𝕜`.

## Main declarations

* `CurvilinearWeb`: structure of a curvilinear `d`-web in dimension `n` on `U ⊆ (Fin n → 𝕜)`.
* `CurvilinearWeb.tangentSpace`: the 1-dimensional tangent kernel `ker (D u_i(x))` of the `i`-th
  foliation at `x`, with `CurvilinearWeb.finrank_tangentSpace_eq_one` and
  `CurvilinearWeb.exists_nonzero_tangentVector`.
* `CurvilinearWeb.restrict`, `CurvilinearWeb.permute`, `CurvilinearWeb.subweb`: domain restriction,
  foliation permutation, and `d'`-subweb operations.
* `CurvilinearWeb.wedgeBasis`: elementary coordinate `k`-forms `dy^{I_1} ∧ ⋯ ∧ dy^{I_k}` indexed by
  tuples `I : Fin k → Fin m`, with `CurvilinearWeb.alternating_eq_sum_wedgeBasis`.
* `CurvilinearWeb.DifferentialFormOn`: sections `U → ((Fin n → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)` of continuous
  alternating `k`-forms over `U`.
* `CurvilinearWeb.pullbackFormOn`, `CurvilinearWeb.IsPulledBackAnalyticForm`: analytic pullback of
  `k`-forms along `u_i`.
* `CurvilinearWeb.kAbelianRelationSpace`, `CurvilinearWeb.abelianRelationSpace`: the `𝕜`-vector
  spaces `AR^{(k)}(W)` and `AR(W) = AR^{(n-1)}(W)` of `k`-th and top-degree abelian relations.
* `CurvilinearWeb.volumePullbackOn`, `CurvilinearWeb.scalarPullbackTopForm`,
  `CurvilinearWeb.isPulledBackAnalyticForm_top_iff`: top-degree pulled-back volume `(n - 1)`-forms
  `du_i^1 ∧ ⋯ ∧ du_i^{n-1}` and scalar coefficient characterization.
* `CurvilinearWeb.subwebKAbelianRelationLinearMap`,
  `CurvilinearWeb.subwebAbelianRelationLinearMap`: canonical injective zero-extension embeddings of
  subweb abelian relations into ambient abelian relations.
* `CurvilinearWeb.permuteKAbelianRelationEquiv`, `CurvilinearWeb.OrderedIso`, `CurvilinearWeb.Iso`,
  `CurvilinearWeb.IsIso`: web equivalences and induced `𝕜`-linear isomorphisms on `k`-th and
  top-degree abelian relation spaces.
-/

public section

noncomputable section

open scoped BigOperators

/-- A curvilinear `d`-web on a nonempty open preconnected domain `U ⊆ (Fin n → 𝕜)`, defined by `d`
analytic regular submersions `firstIntegral i : (Fin n → 𝕜) → (Fin (n - 1) → 𝕜)` whose tangent
kernels are in general position at every point of `U`. -/
structure CurvilinearWeb (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) (U : Set (Fin n → 𝕜)) where
  /-- Defining analytic first-integral submersions `u_1, ..., u_d`. -/
  firstIntegral : Fin d → (Fin n → 𝕜) → (Fin (n - 1) → 𝕜)
  /-- Openness of the domain `U`. -/
  isOpen_domain : IsOpen U
  /-- Nonemptiness of the domain `U`. -/
  nonempty_domain : U.Nonempty
  /-- Preconnectedness of the domain `U`. -/
  isPreconnected_domain : IsPreconnected U
  /-- Analyticity of each first integral at every point of `U`. -/
  analyticAt_firstIntegral : ∀ (i : Fin d), ∀ x ∈ U, AnalyticAt 𝕜 (firstIntegral i) x
  /-- Surjectivity of the Fréchet derivative `D(u_i)_x` at every point `x ∈ U`. -/
  surjective_fderiv : ∀ (i : Fin d), ∀ x ∈ U, Function.Surjective (fderiv 𝕜 (firstIntegral i) x)
  /-- General position of tangent kernels: any `m ≤ n` nonzero tangent vectors drawn from distinct
  foliation kernels at `x ∈ U` are linearly independent over `𝕜`. -/
  generalPosition :
    ∀ x ∈ U, ∀ {m : ℕ}, m ≤ n → ∀ (e : Fin m ↪ Fin d) (v : Fin m → (Fin n → 𝕜)),
      (∀ j : Fin m, fderiv 𝕜 (firstIntegral (e j)) x (v j) = 0 ∧ v j ≠ 0) →
        LinearIndependent 𝕜 v

namespace CurvilinearWeb

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} {U : Set (Fin n → 𝕜)}

/-- Every first integral of a curvilinear web is `AnalyticOnNhd` on its domain `U`. -/
theorem analyticOnNhd_firstIntegral (W : CurvilinearWeb 𝕜 n d U) (i : Fin d) :
    AnalyticOnNhd 𝕜 (W.firstIntegral i) U :=
  W.analyticAt_firstIntegral i

/-- The tangent line `ker (D(u_i)_x) ≤ (Fin n → 𝕜)` of the `i`-th foliation at `x`. -/
def tangentSpace (W : CurvilinearWeb 𝕜 n d U) (i : Fin d) (x : Fin n → 𝕜) :
    Submodule 𝕜 (Fin n → 𝕜) :=
  LinearMap.ker (fderiv 𝕜 (W.firstIntegral i) x).toLinearMap

@[simp, grind =]
theorem mem_tangentSpace_iff (W : CurvilinearWeb 𝕜 n d U) (i : Fin d) (x v : Fin n → 𝕜) :
    v ∈ W.tangentSpace i x ↔ fderiv 𝕜 (W.firstIntegral i) x v = 0 := by
  rfl

/-- For `1 ≤ n` and `x ∈ U`, each foliation tangent kernel `W.tangentSpace i x` has `finrank` 1. -/
theorem finrank_tangentSpace_eq_one (W : CurvilinearWeb 𝕜 n d U) (hn : 1 ≤ n) (i : Fin d)
    {x : Fin n → 𝕜} (hx : x ∈ U) :
    Module.finrank 𝕜 (W.tangentSpace i x) = 1 := by
  let L : (Fin n → 𝕜) →ₗ[𝕜] (Fin (n - 1) → 𝕜) := (fderiv 𝕜 (W.firstIntegral i) x).toLinearMap
  have hsurj : Function.Surjective L := W.surjective_fderiv i x hx
  have hrange : Module.finrank 𝕜 (LinearMap.range L) = n - 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, Module.finrank_fin_fun] at hsum
  change Module.finrank 𝕜 (LinearMap.ker L) = 1
  omega

/-- At every `x ∈ U` (`1 ≤ n`), each foliation admits a nonzero tangent vector in its kernel. -/
theorem exists_nonzero_tangentVector (W : CurvilinearWeb 𝕜 n d U) (hn : 1 ≤ n) (i : Fin d)
    {x : Fin n → 𝕜} (hx : x ∈ U) :
    ∃ v : Fin n → 𝕜, fderiv 𝕜 (W.firstIntegral i) x v = 0 ∧ v ≠ 0 := by
  have hpos : 0 < Module.finrank 𝕜 (W.tangentSpace i x) := by
    rw [W.finrank_tangentSpace_eq_one hn i hx]
    exact Nat.zero_lt_one
  obtain ⟨⟨v, hv⟩, hne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  exact ⟨v, hv, fun hv0 ↦ hne (Subtype.ext hv0)⟩

/-- Restriction of a curvilinear `d`-web on `U` to a nonempty open preconnected subset `V ⊆ U`. -/
def restrict (W : CurvilinearWeb 𝕜 n d U) {V : Set (Fin n → 𝕜)} (hVU : V ⊆ U)
    (hopen : IsOpen V) (hne : V.Nonempty) (hconn : IsPreconnected V) :
    CurvilinearWeb 𝕜 n d V where
  firstIntegral := W.firstIntegral
  isOpen_domain := hopen
  nonempty_domain := hne
  isPreconnected_domain := hconn
  analyticAt_firstIntegral i x hx := W.analyticAt_firstIntegral i x (hVU hx)
  surjective_fderiv i x hx := W.surjective_fderiv i x (hVU hx)
  generalPosition x hx _ hm e v hv := W.generalPosition x (hVU hx) hm e v hv

@[simp, grind =]
theorem restrict_firstIntegral (W : CurvilinearWeb 𝕜 n d U) {V : Set (Fin n → 𝕜)} (hVU : V ⊆ U)
    (hopen : IsOpen V) (hne : V.Nonempty) (hconn : IsPreconnected V) :
    (W.restrict hVU hopen hne hconn).firstIntegral = W.firstIntegral := by
  rfl

/-- Permutation of the foliations of a curvilinear `d`-web by `σ : Equiv.Perm (Fin d)`. -/
def permute (W : CurvilinearWeb 𝕜 n d U) (σ : Equiv.Perm (Fin d)) :
    CurvilinearWeb 𝕜 n d U where
  firstIntegral i := W.firstIntegral (σ i)
  isOpen_domain := W.isOpen_domain
  nonempty_domain := W.nonempty_domain
  isPreconnected_domain := W.isPreconnected_domain
  analyticAt_firstIntegral i := W.analyticAt_firstIntegral (σ i)
  surjective_fderiv i := W.surjective_fderiv (σ i)
  generalPosition x hx _ hm e v hv :=
    W.generalPosition x hx hm (e.trans σ.toEmbedding) v hv

@[simp, grind =]
theorem permute_firstIntegral (W : CurvilinearWeb 𝕜 n d U) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (W.permute σ).firstIntegral i = W.firstIntegral (σ i) := by
  rfl

/-- The `d'`-subweb obtained by selecting a subset of foliations along an injection
`e : Fin d' ↪ Fin d`. -/
def subweb {d' : ℕ} (W : CurvilinearWeb 𝕜 n d U) (e : Fin d' ↪ Fin d) :
    CurvilinearWeb 𝕜 n d' U where
  firstIntegral i := W.firstIntegral (e i)
  isOpen_domain := W.isOpen_domain
  nonempty_domain := W.nonempty_domain
  isPreconnected_domain := W.isPreconnected_domain
  analyticAt_firstIntegral i := W.analyticAt_firstIntegral (e i)
  surjective_fderiv i := W.surjective_fderiv (e i)
  generalPosition x hx _ hm f v hv :=
    W.generalPosition x hx hm (f.trans e) v hv

@[simp, grind =]
theorem subweb_firstIntegral {d' : ℕ} (W : CurvilinearWeb 𝕜 n d U) (e : Fin d' ↪ Fin d)
    (i : Fin d') : (W.subweb e).firstIntegral i = W.firstIntegral (e i) := by
  rfl

end Basic

section WedgeBasis

/-- Coordinate projection `(Fin m → 𝕜) →L[𝕜] (Fin k → 𝕜)` along `I : Fin k → Fin m`. -/
def coordProjCLM (𝕜 : Type*) [RCLike 𝕜] {m k : ℕ} (I : Fin k → Fin m) :
    (Fin m → 𝕜) →L[𝕜] (Fin k → 𝕜) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj (I j)

@[simp, grind =]
theorem coordProjCLM_apply {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ} (I : Fin k → Fin m) (v : Fin m → 𝕜)
    (j : Fin k) :
    coordProjCLM 𝕜 I v j = v (I j) := by
  rfl

/-- Elementary alternating `k`-form `dy^{I_1} ∧ ⋯ ∧ dy^{I_k}` on `Fin m → 𝕜` associated to an
index tuple `I : Fin k → Fin m`. -/
def wedgeBasis (𝕜 : Type*) [RCLike 𝕜] {m k : ℕ} (I : Fin k → Fin m) :
    (Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜 :=
  ((Pi.basisFun 𝕜 (Fin k)).continuousDet).compContinuousLinearMap (coordProjCLM 𝕜 I)

variable {𝕜 : Type*} [RCLike 𝕜] {m k : ℕ}

@[simp, grind =]
theorem wedgeBasis_apply (I : Fin k → Fin m) (v : Fin k → (Fin m → 𝕜)) :
    wedgeBasis 𝕜 I v =
      (Pi.basisFun 𝕜 (Fin k)).det (fun j₁ j₂ : Fin k ↦ v j₁ (I j₂)) := by
  simp only [wedgeBasis, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Module.Basis.continuousDet_apply]
  rfl

/-- The finset of strictly increasing index tuples `I : Fin k → Fin m`. -/
def strictMonoTuples (k m : ℕ) : Finset (Fin k → Fin m) :=
  Finset.univ.filter fun I : Fin k → Fin m ↦ StrictMono I

@[simp, grind =]
theorem mem_strictMonoTuples_iff {I : Fin k → Fin m} :
    I ∈ strictMonoTuples k m ↔ StrictMono I := by
  simp [strictMonoTuples]

private lemma continuousAlternating_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → ((Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)) (v : Fin k → (Fin m → 𝕜)) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ContinuousAlternatingMap.add_apply, ih]

private lemma wedgeBasis_apply_basis_self {I : Fin k → Fin m} (hI : StrictMono I) :
    wedgeBasis 𝕜 I (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) = 1 := by
  rw [wedgeBasis_apply]
  have hmat : (fun j₁ j₂ : Fin k ↦ (Pi.basisFun 𝕜 (Fin m) (I j₁)) (I j₂)) =
      Pi.basisFun 𝕜 (Fin k) := by
    ext j₁ j₂
    simp [Pi.basisFun_apply, Pi.single_apply, hI.injective.eq_iff]
  rw [hmat, Module.Basis.det_self]

private lemma strictMono_eq_of_range_eq :
    ∀ {q : ℕ} {I I₀ : Fin q → Fin m}, StrictMono I → StrictMono I₀ →
      Set.range I = Set.range I₀ → I = I₀
  | 0, I, I₀, _, _, _ => funext fun j ↦ Fin.elim0 j
  | q + 1, I, I₀, hI, hI₀, hrange => by
    have h0_mem : I 0 ∈ Set.range I₀ := hrange ▸ ⟨0, rfl⟩
    obtain ⟨a, ha⟩ := h0_mem
    have h0'_mem : I₀ 0 ∈ Set.range I := hrange.symm ▸ ⟨0, rfl⟩
    obtain ⟨b, hb⟩ := h0'_mem
    have hle1 : I₀ 0 ≤ I 0 := by
      rw [← ha]
      exact hI₀.monotone (Fin.zero_le a)
    have hle2 : I 0 ≤ I₀ 0 := by
      rw [← hb]
      exact hI.monotone (Fin.zero_le b)
    have h0_eq : I 0 = I₀ 0 := le_antisymm hle2 hle1
    have htail_range : Set.range (Fin.tail I) = Set.range (Fin.tail I₀) := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        have hx_gt : I₀ 0 < I t.succ := h0_eq ▸ hI (Fin.succ_pos t)
        have hmem : I t.succ ∈ Set.range I₀ := hrange ▸ ⟨t.succ, rfl⟩
        obtain ⟨u, hu⟩ := hmem
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨t', rfl⟩
        · rw [← hu] at hx_gt
          exact absurd hx_gt (lt_irrefl _)
        · exact ⟨t', hu⟩
      · rintro ⟨t, rfl⟩
        have hx_gt : I 0 < I₀ t.succ := h0_eq.symm ▸ hI₀ (Fin.succ_pos t)
        have hmem : I₀ t.succ ∈ Set.range I := hrange.symm ▸ ⟨t.succ, rfl⟩
        obtain ⟨u, hu⟩ := hmem
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨t', rfl⟩
        · rw [← hu] at hx_gt
          exact absurd hx_gt (lt_irrefl _)
        · exact ⟨t', hu⟩
    have htail := strictMono_eq_of_range_eq (fun a b hab ↦ hI (Fin.succ_lt_succ_iff.mpr hab))
      (fun a b hab ↦ hI₀ (Fin.succ_lt_succ_iff.mpr hab)) htail_range
    funext j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
    · exact h0_eq
    · exact congrFun htail t

private lemma wedgeBasis_apply_basis_of_ne {I I₀ : Fin k → Fin m}
    (hI : StrictMono I) (hI₀ : StrictMono I₀) (hne : I ≠ I₀) :
    wedgeBasis 𝕜 I (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I₀ j)) = 0 := by
  rw [wedgeBasis_apply, Module.Basis.det_apply]
  have hex : ∃ j₂ : Fin k, I j₂ ∉ Set.range I₀ := by
    by_contra hsub
    push Not at hsub
    have hcard_eq : (Finset.univ.image I).card = (Finset.univ.image I₀).card := by
      rw [Finset.card_image_of_injective _ hI.injective,
        Finset.card_image_of_injective _ hI₀.injective]
    have hfin_sub : Finset.univ.image I ⊆ Finset.univ.image I₀ := by
      intro x hx
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j₁, hj₁⟩ := hsub j₂
      exact Finset.mem_image.mpr ⟨j₁, Finset.mem_univ j₁, hj₁⟩
    have hfin_eq := Finset.eq_of_subset_of_card_le hfin_sub hcard_eq.ge
    have hrange_eq : Set.range I = Set.range I₀ := by
      simpa [Finset.coe_image] using congrArg (fun s : Finset (Fin m) ↦ (s : Set (Fin m))) hfin_eq
    exact hne (strictMono_eq_of_range_eq hI hI₀ hrange_eq)
  obtain ⟨j₂, hj₂⟩ := hex
  have hrow : ∀ j₁ : Fin k,
      (Pi.basisFun 𝕜 (Fin k)).toMatrix
        (fun a b : Fin k ↦ (Pi.basisFun 𝕜 (Fin m) (I₀ a)) (I b)) j₂ j₁ = 0 := by
    intro j₁
    have hne_idx : I j₂ ≠ I₀ j₁ := fun h ↦ hj₂ ⟨j₁, h.symm⟩
    simp [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, hne_idx]
  exact Matrix.det_eq_zero_of_row_eq_zero j₂ hrow

private lemma alternating_eq_on_basis (α β : (Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)
    (h : ∀ I ∈ strictMonoTuples k m,
      α (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) = β (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)))
    (r : Fin k → Fin m) :
    α (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j)) = β (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j)) := by
  by_cases hinj : Function.Injective r
  · let σ : Equiv.Perm (Fin k) := Tuple.sort r
    have hmono : StrictMono (r ∘ σ) :=
      (Tuple.monotone_sort r).strictMono_of_injective (hinj.comp σ.injective)
    let I : Fin k → Fin m := r ∘ σ
    have hcomp : ((fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) ∘ σ.symm) =
        fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j) := by
      ext j s
      simp [I]
    have hα := α.toAlternatingMap.map_perm (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) σ.symm
    have hβ := β.toAlternatingMap.map_perm (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) σ.symm
    rw [← hcomp]
    change α.toAlternatingMap _ = β.toAlternatingMap _
    rw [hα, hβ]
    exact congrArg (Equiv.Perm.sign σ.symm • ·) (h I (mem_strictMonoTuples_iff.mpr hmono))
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    have hα0 := α.toAlternatingMap.map_eq_zero_of_eq (fun t ↦ Pi.basisFun 𝕜 (Fin m) (r t))
      (by simp [hij]) hne
    have hβ0 := β.toAlternatingMap.map_eq_zero_of_eq (fun t ↦ Pi.basisFun 𝕜 (Fin m) (r t))
      (by simp [hij]) hne
    exact hα0.trans hβ0.symm

private lemma multilinear_eq_of_eq_on_basis :
    ∀ {q : ℕ} (f g : MultilinearMap (RingHom.id 𝕜) (fun _ : Fin q ↦ (Fin m → 𝕜)) 𝕜),
      (∀ r : Fin q → Fin m,
        f (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j)) = g (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j))) →
      ∀ v : Fin q → (Fin m → 𝕜), f v = g v
  | 0, f, g, h, v => by
    have hv : v = fun j ↦ Pi.basisFun 𝕜 (Fin m) (Fin.elim0 j) := funext fun j ↦ Fin.elim0 j
    rw [hv]
    exact h Fin.elim0
  | q + 1, f, g, h, v => by
    have hv0 : v 0 = ∑ s : Fin m, v 0 s • Pi.basisFun 𝕜 (Fin m) s := by
      ext t
      simp [Pi.basisFun_apply, Pi.single_apply]
    have hcons : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hcons, ← MultilinearMap.curryLeft_apply f, ← MultilinearMap.curryLeft_apply g, hv0,
      map_sum, map_sum, _root_.sum_apply, _root_.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_smul, map_smul, _root_.smul_apply, _root_.smul_apply]
    congr 1
    exact multilinear_eq_of_eq_on_basis
      (f.curryLeft (Pi.basisFun 𝕜 (Fin m) s))
      (g.curryLeft (Pi.basisFun 𝕜 (Fin m) s))
      (fun r' ↦ by
        let r : Fin (q + 1) → Fin m := Fin.cons s r'
        have hcons_fn :
            Fin.cons (Pi.basisFun 𝕜 (Fin m) s) (fun j ↦ Pi.basisFun 𝕜 (Fin m) (r' j)) =
              fun j ↦ Pi.basisFun 𝕜 (Fin m) (r j) := by
          funext j
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩ <;> rfl
        rw [MultilinearMap.curryLeft_apply, MultilinearMap.curryLeft_apply, hcons_fn]
        exact h r)
      (Fin.tail v)

/-- Every continuous alternating `k`-form `α` on `Fin m → 𝕜` expands uniquely in the elementary
wedge basis `{wedgeBasis 𝕜 I}_{I ∈ strictMonoTuples k m}`. -/
theorem alternating_eq_sum_wedgeBasis (α : (Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜) :
    α = ∑ I ∈ strictMonoTuples k m,
      α (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) • wedgeBasis 𝕜 I := by
  let rhs := ∑ I ∈ strictMonoTuples k m,
    α (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) • wedgeBasis 𝕜 I
  have h_inc : ∀ I₀ ∈ strictMonoTuples k m,
      α (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I₀ j)) = rhs (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I₀ j)) := by
    intro I₀ hI₀
    have hI₀_mono : StrictMono I₀ := mem_strictMonoTuples_iff.mp hI₀
    rw [continuousAlternating_sum_apply, Finset.sum_eq_single I₀]
    · rw [ContinuousAlternatingMap.smul_apply, wedgeBasis_apply_basis_self hI₀_mono, smul_eq_mul,
        mul_one]
    · intro I hI hne
      rw [ContinuousAlternatingMap.smul_apply,
        wedgeBasis_apply_basis_of_ne (mem_strictMonoTuples_iff.mp hI) hI₀_mono hne, smul_zero]
    · intro hmem
      exact absurd hI₀ hmem
  have h_all := alternating_eq_on_basis α rhs h_inc
  ext v
  exact multilinear_eq_of_eq_on_basis α.toAlternatingMap.toMultilinearMap
    rhs.toAlternatingMap.toMultilinearMap h_all v

/-- A `k`-form-valued map `η` into `(Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜` is analytic at `y₀` iff each
strictly increasing basis coefficient `y ↦ η y (e_{I_1}, ..., e_{I_k})` is analytic at `y₀`. -/
theorem analyticAt_alternating_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {η : E → ((Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)} {y₀ : E} :
    AnalyticAt 𝕜 η y₀ ↔
      ∀ I ∈ strictMonoTuples k m,
        AnalyticAt 𝕜 (fun y ↦ η y (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j))) y₀ := by
  constructor
  · intro hη I _
    exact ((ContinuousAlternatingMap.apply 𝕜 (Fin m → 𝕜) 𝕜
      (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j))).analyticAt (η y₀)).comp hη
  · intro hcoeff
    have heq : η = ∑ I ∈ strictMonoTuples k m,
        fun y ↦ η y (fun j ↦ Pi.basisFun 𝕜 (Fin m) (I j)) • wedgeBasis 𝕜 I := by
      ext y v
      simpa [Finset.sum_apply, continuousAlternating_sum_apply] using
        congrArg (fun α : (Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜 ↦ α v)
          (alternating_eq_sum_wedgeBasis (η y))
    rw [heq]
    exact Finset.analyticAt_sum (strictMonoTuples k m) fun I hI ↦
      (hcoeff I hI).smul analyticAt_const

private lemma analyticAt_det_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {A : E → Matrix (Fin k) (Fin k) 𝕜} {y₀ : E}
    (hA : ∀ j₁ j₂ : Fin k, AnalyticAt 𝕜 (fun y ↦ A y j₁ j₂) y₀) :
    AnalyticAt 𝕜 (fun y ↦ (A y).det) y₀ := by
  have heq : (fun y ↦ (A y).det) =
      ∑ σ : Equiv.Perm (Fin k), fun y ↦ (Equiv.Perm.sign σ : 𝕜) * ∏ j : Fin k, A y (σ j) j := by
    ext y
    simp [Matrix.det_apply', Finset.sum_apply]
  rw [heq]
  refine Finset.analyticAt_sum Finset.univ fun σ _ ↦ ?_
  have hprod : AnalyticAt 𝕜 (fun y ↦ ∏ j : Fin k, A y (σ j) j) y₀ := by
    have hfin : ∀ s : Finset (Fin k), AnalyticAt 𝕜 (fun y ↦ ∏ j ∈ s, A y (σ j) j) y₀ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using analyticAt_const
      | cons j s hjs ih =>
        have hcons_prod : (fun y ↦ ∏ x ∈ Finset.cons j s hjs, A y (σ x) x) =
            fun y ↦ A y (σ j) j * ∏ x ∈ s, A y (σ x) x := by
          ext y
          exact Finset.prod_cons hjs
        rw [hcons_prod]
        exact (hA (σ j) j).mul ih
    exact hfin Finset.univ
  exact analyticAt_const.mul hprod

private lemma analyticAt_comp_pullback {m₁ m₂ : ℕ}
    {η : (Fin m₂ → 𝕜) → ((Fin m₂ → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)}
    {g : (Fin m₁ → 𝕜) → (Fin m₂ → 𝕜)} {y₀ : Fin m₁ → 𝕜}
    (hη : AnalyticAt 𝕜 η (g y₀)) (hg : AnalyticAt 𝕜 g y₀) :
    AnalyticAt 𝕜 (fun y ↦ (η (g y)).compContinuousLinearMap (fderiv 𝕜 g y)) y₀ := by
  rw [analyticAt_alternating_iff]
  intro I _
  have hexp : (fun y ↦ ((η (g y)).compContinuousLinearMap (fderiv 𝕜 g y))
      (fun j ↦ Pi.basisFun 𝕜 (Fin m₁) (I j))) =
      ∑ J ∈ strictMonoTuples k m₂,
        fun y ↦ η (g y) (fun j ↦ Pi.basisFun 𝕜 (Fin m₂) (J j)) *
          (Matrix.of fun j₁ j₂ : Fin k ↦
            fderiv 𝕜 g y (Pi.basisFun 𝕜 (Fin m₁) (I j₂)) (J j₁)).det := by
    ext y
    rw [Finset.sum_apply]
    conv_lhs => rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
      alternating_eq_sum_wedgeBasis (η (g y))]
    rw [continuousAlternating_sum_apply]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, wedgeBasis_apply]
    congr 1
  rw [hexp]
  refine Finset.analyticAt_sum (strictMonoTuples k m₂) fun J hJ ↦ ?_
  have h1 : AnalyticAt 𝕜 (fun y ↦ η (g y) (fun j ↦ Pi.basisFun 𝕜 (Fin m₂) (J j))) y₀ :=
    (analyticAt_alternating_iff.mp hη J hJ).comp hg
  have h2 : AnalyticAt 𝕜 (fun y ↦ (Matrix.of fun j₁ j₂ : Fin k ↦
      fderiv 𝕜 g y (Pi.basisFun 𝕜 (Fin m₁) (I j₂)) (J j₁)).det) y₀ := by
    refine analyticAt_det_matrix fun j₁ j₂ ↦ ?_
    have hfd : AnalyticAt 𝕜 (fderiv 𝕜 g) y₀ := hg.fderiv
    let evalCLM : ((Fin m₁ → 𝕜) →L[𝕜] (Fin m₂ → 𝕜)) →L[𝕜] 𝕜 :=
      (ContinuousLinearMap.proj (J j₁)).comp
        (ContinuousLinearMap.apply 𝕜 (Fin m₂ → 𝕜) (Pi.basisFun 𝕜 (Fin m₁) (I j₂)))
    exact (evalCLM.analyticAt (fderiv 𝕜 g y₀)).comp hfd
  exact h1.mul h2

end WedgeBasis

section DifferentialFormsAndARs

/-- Differential `k`-forms defined on a domain `U ⊆ (Fin n → 𝕜)`, represented without exterior junk
values as sections `U → ((Fin n → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)`. -/
abbrev DifferentialFormOn (𝕜 : Type*) [RCLike 𝕜] (n k : ℕ) (U : Set (Fin n → 𝕜)) : Type _ :=
  U → ((Fin n → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)

variable {𝕜 : Type*} [RCLike 𝕜] {n d k : ℕ} {U : Set (Fin n → 𝕜)}

/-- Pullback on `U` of a `k`-form `η` on `Fin m → 𝕜` along a map `u : (Fin n → 𝕜) → (Fin m → 𝕜)`. -/
def pullbackFormOn {m : ℕ} (u : (Fin n → 𝕜) → (Fin m → 𝕜))
    (η : (Fin m → 𝕜) → ((Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)) :
    DifferentialFormOn 𝕜 n k U :=
  fun x ↦ (η (u x.1)).compContinuousLinearMap (fderiv 𝕜 u x.1)

@[simp, grind =]
theorem pullbackFormOn_apply {m : ℕ} (u : (Fin n → 𝕜) → (Fin m → 𝕜))
    (η : (Fin m → 𝕜) → ((Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)) (x : U) (v : Fin k → (Fin n → 𝕜)) :
    pullbackFormOn u η x v = η (u x.1) (fun j ↦ fderiv 𝕜 u x.1 (v j)) := by
  rfl

@[simp]
theorem pullbackFormOn_zero {m : ℕ} (u : (Fin n → 𝕜) → (Fin m → 𝕜)) :
    pullbackFormOn (U := U) (k := k) u 0 = 0 := by
  ext x v
  rfl

@[simp]
theorem pullbackFormOn_add {m : ℕ} (u : (Fin n → 𝕜) → (Fin m → 𝕜))
    (η₁ η₂ : (Fin m → 𝕜) → ((Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)) :
    pullbackFormOn (U := U) u (η₁ + η₂) =
      pullbackFormOn (U := U) u η₁ + pullbackFormOn (U := U) u η₂ := by
  ext x v
  rfl

@[simp]
theorem pullbackFormOn_smul {m : ℕ} (u : (Fin n → 𝕜) → (Fin m → 𝕜)) (c : 𝕜)
    (η : (Fin m → 𝕜) → ((Fin m → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜)) :
    pullbackFormOn (U := U) u (c • η) = c • pullbackFormOn (U := U) u η := by
  ext x v
  rfl

/-- Predicate that a `k`-form `ω_i` on `U` is the pullback along `W.firstIntegral i` of an analytic
`k`-form on the leaf-space image `W.firstIntegral i '' U`. -/
def IsPulledBackAnalyticForm (W : CurvilinearWeb 𝕜 n d U) (k : ℕ) (i : Fin d)
    (ω : DifferentialFormOn 𝕜 n k U) : Prop :=
  ∃ η : (Fin (n - 1) → 𝕜) → ((Fin (n - 1) → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜),
    AnalyticOnNhd 𝕜 η (W.firstIntegral i '' U) ∧ ω = pullbackFormOn (W.firstIntegral i) η

theorem isPulledBackAnalyticForm_iff (W : CurvilinearWeb 𝕜 n d U) (k : ℕ) (i : Fin d)
    (ω : DifferentialFormOn 𝕜 n k U) :
    W.IsPulledBackAnalyticForm k i ω ↔
      ∃ η : (Fin (n - 1) → 𝕜) → ((Fin (n - 1) → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜),
        AnalyticOnNhd 𝕜 η (W.firstIntegral i '' U) ∧ ω = pullbackFormOn (W.firstIntegral i) η := by
  rfl

theorem isPulledBackAnalyticForm_zero (W : CurvilinearWeb 𝕜 n d U) (k : ℕ) (i : Fin d) :
    W.IsPulledBackAnalyticForm k i 0 :=
  ⟨0, fun _ _ ↦ analyticAt_const, (pullbackFormOn_zero (W.firstIntegral i)).symm⟩

theorem IsPulledBackAnalyticForm.add {W : CurvilinearWeb 𝕜 n d U} {k : ℕ} {i : Fin d}
    {ω₁ ω₂ : DifferentialFormOn 𝕜 n k U}
    (h₁ : W.IsPulledBackAnalyticForm k i ω₁) (h₂ : W.IsPulledBackAnalyticForm k i ω₂) :
    W.IsPulledBackAnalyticForm k i (ω₁ + ω₂) := by
  rcases h₁ with ⟨η₁, hη₁, rfl⟩
  rcases h₂ with ⟨η₂, hη₂, rfl⟩
  exact ⟨η₁ + η₂, fun y hy ↦ (hη₁ y hy).add (hη₂ y hy),
    (pullbackFormOn_add (W.firstIntegral i) η₁ η₂).symm⟩

theorem IsPulledBackAnalyticForm.smul {W : CurvilinearWeb 𝕜 n d U} {k : ℕ} {i : Fin d}
    (c : 𝕜) {ω : DifferentialFormOn 𝕜 n k U} (h : W.IsPulledBackAnalyticForm k i ω) :
    W.IsPulledBackAnalyticForm k i (c • ω) := by
  rcases h with ⟨η, hη, rfl⟩
  exact ⟨c • η, fun y hy ↦ analyticAt_const.smul (hη y hy),
    (pullbackFormOn_smul (W.firstIntegral i) c η).symm⟩

/-- The `𝕜`-vector space `AR^{(k)}(W)` of `k`-th abelian relations of a curvilinear `d`-web `W`,
consisting of `d`-tuples `(ω_1, ..., ω_d)` of pulled-back analytic `k`-forms summing to `0` on
`U`. -/
def kAbelianRelationSpace (W : CurvilinearWeb 𝕜 n d U) (k : ℕ) :
    Submodule 𝕜 (Fin d → DifferentialFormOn 𝕜 n k U) where
  carrier := { ω | (∀ i : Fin d, W.IsPulledBackAnalyticForm k i (ω i)) ∧ ∑ i : Fin d, ω i = 0 }
  zero_mem' := ⟨fun i ↦ W.isPulledBackAnalyticForm_zero k i, by simp⟩
  add_mem' {ω₁ ω₂} h₁ h₂ :=
    ⟨fun i ↦ (h₁.1 i).add (h₂.1 i), by simp [Finset.sum_add_distrib, h₁.2, h₂.2]⟩
  smul_mem' c {ω} h :=
    ⟨fun i ↦ (h.1 i).smul c, by simp [← Finset.smul_sum, h.2]⟩

theorem mem_kAbelianRelationSpace_iff (W : CurvilinearWeb 𝕜 n d U) (k : ℕ)
    (ω : Fin d → DifferentialFormOn 𝕜 n k U) :
    ω ∈ W.kAbelianRelationSpace k ↔
      (∀ i : Fin d, W.IsPulledBackAnalyticForm k i (ω i)) ∧ ∑ i : Fin d, ω i = 0 := by
  rfl

/-- The space `AR(W) := AR^{(n - 1)}(W)` of top-degree `(n - 1)`-th abelian relations of `W`. -/
def abelianRelationSpace (W : CurvilinearWeb 𝕜 n d U) :
    Submodule 𝕜 (Fin d → DifferentialFormOn 𝕜 n (n - 1) U) :=
  W.kAbelianRelationSpace (n - 1)

theorem abelianRelationSpace_def (W : CurvilinearWeb 𝕜 n d U) :
    W.abelianRelationSpace = W.kAbelianRelationSpace (n - 1) := by
  rfl

theorem mem_abelianRelationSpace_iff (W : CurvilinearWeb 𝕜 n d U)
    (ω : Fin d → DifferentialFormOn 𝕜 n (n - 1) U) :
    ω ∈ W.abelianRelationSpace ↔
      (∀ i : Fin d, W.IsPulledBackAnalyticForm (n - 1) i (ω i)) ∧ ∑ i : Fin d, ω i = 0 := by
  rfl

/-- The fundamental top-degree pulled-back `(n - 1)`-form `du_i^1 ∧ ⋯ ∧ du_i^{n-1}` of the `i`-th
foliation on `U`. -/
def volumePullbackOn (W : CurvilinearWeb 𝕜 n d U) (i : Fin d) :
    DifferentialFormOn 𝕜 n (n - 1) U :=
  pullbackFormOn (W.firstIntegral i)
    (fun _ ↦ (Pi.basisFun 𝕜 (Fin (n - 1))).continuousDet)

@[simp, grind =]
theorem volumePullbackOn_apply (W : CurvilinearWeb 𝕜 n d U) (i : Fin d) (x : U)
    (v : Fin (n - 1) → (Fin n → 𝕜)) :
    W.volumePullbackOn i x v =
      (Pi.basisFun 𝕜 (Fin (n - 1))).det (fun j ↦ fderiv 𝕜 (W.firstIntegral i) x.1 (v j)) := by
  simp only [volumePullbackOn, pullbackFormOn_apply, Module.Basis.continuousDet_apply]

/-- Because `D(u_i)_x` is surjective at every `x ∈ U`, the pulled-back volume form
`W.volumePullbackOn i x` never vanishes on `U`. -/
theorem volumePullbackOn_ne_zero (W : CurvilinearWeb 𝕜 n d U) (i : Fin d) (x : U) :
    W.volumePullbackOn i x ≠ 0 := by
  have hsurj := W.surjective_fderiv i x.1 x.2
  choose w hw using fun j : Fin (n - 1) ↦ hsurj (Pi.basisFun 𝕜 (Fin (n - 1)) j)
  intro hzero
  have heval : W.volumePullbackOn i x w = 0 := by
    rw [hzero]
    rfl
  rw [volumePullbackOn_apply] at heval
  have hbasis : (fun j ↦ fderiv 𝕜 (W.firstIntegral i) x.1 (w j)) = Pi.basisFun 𝕜 (Fin (n - 1)) :=
    funext hw
  rw [hbasis, Module.Basis.det_self] at heval
  exact one_ne_zero heval

/-- Construct a pulled-back top-degree `(n - 1)`-form `f(u_i(x)) • (du_i^1 ∧ ⋯ ∧ du_i^{n-1})` from
a scalar coefficient function `f : (Fin (n - 1) → 𝕜) → 𝕜`. -/
def scalarPullbackTopForm (W : CurvilinearWeb 𝕜 n d U) (i : Fin d)
    (f : (Fin (n - 1) → 𝕜) → 𝕜) : DifferentialFormOn 𝕜 n (n - 1) U :=
  fun x ↦ f (W.firstIntegral i x.1) • W.volumePullbackOn i x

@[simp, grind =]
theorem scalarPullbackTopForm_apply (W : CurvilinearWeb 𝕜 n d U) (i : Fin d)
    (f : (Fin (n - 1) → 𝕜) → 𝕜) (x : U) :
    W.scalarPullbackTopForm i f x = f (W.firstIntegral i x.1) • W.volumePullbackOn i x := by
  rfl

/-- A top-degree `(n - 1)`-form `ω` on `U` belongs to `IsPulledBackAnalyticForm W (n - 1) i` iff
`ω = W.scalarPullbackTopForm i f` for some scalar `f` analytic on `W.firstIntegral i '' U`. -/
theorem isPulledBackAnalyticForm_top_iff (W : CurvilinearWeb 𝕜 n d U) (i : Fin d)
    (ω : DifferentialFormOn 𝕜 n (n - 1) U) :
    W.IsPulledBackAnalyticForm (n - 1) i ω ↔
      ∃ f : (Fin (n - 1) → 𝕜) → 𝕜,
        AnalyticOnNhd 𝕜 f (W.firstIntegral i '' U) ∧ ω = W.scalarPullbackTopForm i f := by
  let b := Pi.basisFun 𝕜 (Fin (n - 1))
  constructor
  · rintro ⟨η, hη, rfl⟩
    refine ⟨fun y ↦ b.topFormEquiv (η y),
      fun y hy ↦ (b.topFormEquiv.toContinuousLinearMap.analyticAt (η y)).comp (hη y hy), ?_⟩
    ext x v
    have hη_eq : η (W.firstIntegral i x.1) =
        b.topFormEquiv (η (W.firstIntegral i x.1)) • b.continuousDet := by
      rw [← b.topFormEquiv_symm_eq_smul, ContinuousLinearEquiv.symm_apply_apply]
    simp only [pullbackFormOn_apply, scalarPullbackTopForm_apply,
      ContinuousAlternatingMap.smul_apply, volumePullbackOn_apply]
    rw [congrArg (fun α : (Fin (n - 1) → 𝕜) [⋀^Fin (n - 1)]→L[𝕜] 𝕜 ↦
      α (fun j ↦ fderiv 𝕜 (W.firstIntegral i) x.1 (v j))) hη_eq]
    simp only [ContinuousAlternatingMap.smul_apply, Module.Basis.continuousDet_apply]
    rfl
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun y ↦ f y • b.continuousDet, fun y hy ↦ (hf y hy).smul analyticAt_const, ?_⟩
    ext x v
    rfl

end DifferentialFormsAndARs

section SubwebsAndEquivalence

variable {𝕜 : Type*} [RCLike 𝕜] {n d d' k : ℕ} {U : Set (Fin n → 𝕜)}

/-- Zero-extension of a `d'`-tuple of `k`-forms along an injection `e : Fin d' ↪ Fin d`. -/
def extendZeroForms (e : Fin d' ↪ Fin d)
    (ω : Fin d' → DifferentialFormOn 𝕜 n k U) : Fin d → DifferentialFormOn 𝕜 n k U :=
  fun i ↦ if h : ∃ j : Fin d', e j = i then ω h.choose else 0

@[simp, grind =]
theorem extendZeroForms_apply_emb (e : Fin d' ↪ Fin d)
    (ω : Fin d' → DifferentialFormOn 𝕜 n k U) (j : Fin d') :
    extendZeroForms e ω (e j) = ω j := by
  have hex : ∃ j' : Fin d', e j' = e j := ⟨j, rfl⟩
  simp only [extendZeroForms, dite_eq_left hex]
  rw [e.injective hex.choose_spec]

theorem extendZeroForms_apply_of_forall_ne (e : Fin d' ↪ Fin d)
    (ω : Fin d' → DifferentialFormOn 𝕜 n k U) {i : Fin d} (hi : ∀ j : Fin d', e j ≠ i) :
    extendZeroForms e ω i = 0 := by
  have hne : ¬∃ j : Fin d', e j = i := fun ⟨j, hj⟩ ↦ hi j hj
  simp only [extendZeroForms, dite_eq_right hne]

private lemma sum_extendZeroForms (e : Fin d' ↪ Fin d)
    (ω : Fin d' → DifferentialFormOn 𝕜 n k U) :
    ∑ i : Fin d, extendZeroForms e ω i = ∑ j : Fin d', ω j := by
  classical
  have hmap : ∑ i ∈ Finset.univ.map e, extendZeroForms e ω i = ∑ j : Fin d', ω j := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact extendZeroForms_apply_emb e ω j
  rw [← hmap]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  refine extendZeroForms_apply_of_forall_ne e ω fun j hj ↦ hi ?_
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ j, hj⟩

/-- Canonical linear map embedding `AR^{(k)}(W.subweb e)` into `AR^{(k)}(W)` by extending with `0`
on omitted foliations. -/
def subwebKAbelianRelationLinearMap (W : CurvilinearWeb 𝕜 n d U) (e : Fin d' ↪ Fin d) (k : ℕ) :
    (W.subweb e).kAbelianRelationSpace k →ₗ[𝕜] W.kAbelianRelationSpace k where
  toFun ω :=
    ⟨extendZeroForms e ω.1, by
      classical
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases h : ∃ j : Fin d', e j = i
        · rcases h with ⟨j, rfl⟩
          rw [extendZeroForms_apply_emb]
          exact ω.2.1 j
        · rw [extendZeroForms_apply_of_forall_ne e ω.1 fun j hj ↦ h ⟨j, hj⟩]
          exact W.isPulledBackAnalyticForm_zero k i
      · rw [sum_extendZeroForms, ω.2.2]⟩
  map_add' ω₁ ω₂ := by
    classical
    ext i x v
    change extendZeroForms e (ω₁.1 + ω₂.1) i x v =
      extendZeroForms e ω₁.1 i x v + extendZeroForms e ω₂.1 i x v
    by_cases h : ∃ j : Fin d', e j = i
    · rcases h with ⟨j, rfl⟩
      simp
    · have hne : ∀ j : Fin d', e j ≠ i := fun j hj ↦ h ⟨j, hj⟩
      rw [extendZeroForms_apply_of_forall_ne e _ hne,
        extendZeroForms_apply_of_forall_ne e _ hne,
        extendZeroForms_apply_of_forall_ne e _ hne]
      simp
  map_smul' c ω := by
    classical
    ext i x v
    change extendZeroForms e (c • ω.1) i x v = c * extendZeroForms e ω.1 i x v
    by_cases h : ∃ j : Fin d', e j = i
    · rcases h with ⟨j, rfl⟩
      simp
    · have hne : ∀ j : Fin d', e j ≠ i := fun j hj ↦ h ⟨j, hj⟩
      rw [extendZeroForms_apply_of_forall_ne e _ hne,
        extendZeroForms_apply_of_forall_ne e _ hne]
      simp

@[simp, grind =]
theorem subwebKAbelianRelationLinearMap_apply_coe (W : CurvilinearWeb 𝕜 n d U) (e : Fin d' ↪ Fin d)
    (k : ℕ) (ω : (W.subweb e).kAbelianRelationSpace k) :
    (W.subwebKAbelianRelationLinearMap e k ω).1 = extendZeroForms e ω.1 := by
  rfl

/-- The zero-extension map from `AR^{(k)}(W.subweb e)` to `AR^{(k)}(W)` is injective. -/
theorem subwebKAbelianRelationLinearMap_injective (W : CurvilinearWeb 𝕜 n d U) (e : Fin d' ↪ Fin d)
    (k : ℕ) : Function.Injective (W.subwebKAbelianRelationLinearMap e k) := by
  intro ω₁ ω₂ h
  ext j x v
  have hj := congrFun (congrArg Subtype.val h) (e j)
  rw [subwebKAbelianRelationLinearMap_apply_coe, subwebKAbelianRelationLinearMap_apply_coe,
    extendZeroForms_apply_emb, extendZeroForms_apply_emb] at hj
  exact DFunLike.congr_fun (congrArg (fun f : DifferentialFormOn 𝕜 n k U ↦ f x) hj) v

/-- Canonical injective linear map embedding top-degree `AR(W.subweb e)` into `AR(W)`. -/
def subwebAbelianRelationLinearMap (W : CurvilinearWeb 𝕜 n d U) (e : Fin d' ↪ Fin d) :
    (W.subweb e).abelianRelationSpace →ₗ[𝕜] W.abelianRelationSpace :=
  W.subwebKAbelianRelationLinearMap e (n - 1)

@[simp, grind =]
theorem subwebAbelianRelationLinearMap_apply_coe (W : CurvilinearWeb 𝕜 n d U) (e : Fin d' ↪ Fin d)
    (ω : (W.subweb e).abelianRelationSpace) :
    (W.subwebAbelianRelationLinearMap e ω).1 = extendZeroForms e ω.1 := by
  rfl

theorem subwebAbelianRelationLinearMap_injective (W : CurvilinearWeb 𝕜 n d U)
    (e : Fin d' ↪ Fin d) : Function.Injective (W.subwebAbelianRelationLinearMap e) :=
  W.subwebKAbelianRelationLinearMap_injective e (n - 1)

/-- Permuting the foliations of `W` by `σ : Equiv.Perm (Fin d)` induces a `𝕜`-linear isomorphism
`(W.permute σ).kAbelianRelationSpace k ≃ₗ[𝕜] W.kAbelianRelationSpace k`. -/
def permuteKAbelianRelationEquiv (W : CurvilinearWeb 𝕜 n d U) (σ : Equiv.Perm (Fin d)) (k : ℕ) :
    (W.permute σ).kAbelianRelationSpace k ≃ₗ[𝕜] W.kAbelianRelationSpace k where
  toFun ω :=
    ⟨fun i ↦ ω.1 (σ.symm i), by
      refine ⟨fun i ↦ ?_, ?_⟩
      · rcases ω.2.1 (σ.symm i) with ⟨η, hη, hω⟩
        exact ⟨η, by simpa [permute_firstIntegral] using hη,
          by simpa [permute_firstIntegral] using hω⟩
      · rw [Equiv.sum_comp σ.symm, ω.2.2]⟩
  invFun ω :=
    ⟨fun i ↦ ω.1 (σ i), by
      refine ⟨fun i ↦ ?_, ?_⟩
      · rcases ω.2.1 (σ i) with ⟨η, hη, hω⟩
        exact ⟨η, by simpa [permute_firstIntegral] using hη,
          by simpa [permute_firstIntegral] using hω⟩
      · rw [Equiv.sum_comp σ, ω.2.2]⟩
  left_inv ω := by ext i x v; simp
  right_inv ω := by ext i x v; simp
  map_add' _ _ := by ext i x v; rfl
  map_smul' _ _ := by ext i x v; rfl

@[simp, grind =]
theorem permuteKAbelianRelationEquiv_apply (W : CurvilinearWeb 𝕜 n d U) (σ : Equiv.Perm (Fin d))
    (k : ℕ) (ω : (W.permute σ).kAbelianRelationSpace k) (i : Fin d) :
    (W.permuteKAbelianRelationEquiv σ k ω).1 i = ω.1 (σ.symm i) := by
  rfl

/-- An ordered analytic web isomorphism between `W₁` on `U₁` and `W₂` on `U₂`, consisting of
mutually inverse analytic maps between `U₁` and `U₂` together with analytic leaf-space maps
intertwining each `i`-th first integral. -/
structure OrderedIso {U₁ U₂ : Set (Fin n → 𝕜)}
    (W₁ : CurvilinearWeb 𝕜 n d U₁) (W₂ : CurvilinearWeb 𝕜 n d U₂) where
  /-- Forward analytic diffeomorphism from `U₁` to `U₂`. -/
  toFun : (Fin n → 𝕜) → (Fin n → 𝕜)
  /-- Inverse analytic diffeomorphism from `U₂` to `U₁`. -/
  invFun : (Fin n → 𝕜) → (Fin n → 𝕜)
  /-- `toFun` maps `U₁` into `U₂`. -/
  mapsTo_toFun : Set.MapsTo toFun U₁ U₂
  /-- `invFun` maps `U₂` into `U₁`. -/
  mapsTo_invFun : Set.MapsTo invFun U₂ U₁
  /-- Left-inverse identity on `U₁`. -/
  left_inv : ∀ x ∈ U₁, invFun (toFun x) = x
  /-- Right-inverse identity on `U₂`. -/
  right_inv : ∀ y ∈ U₂, toFun (invFun y) = y
  /-- Analyticity of `toFun` on `U₁`. -/
  analyticOnNhd_toFun : AnalyticOnNhd 𝕜 toFun U₁
  /-- Analyticity of `invFun` on `U₂`. -/
  analyticOnNhd_invFun : AnalyticOnNhd 𝕜 invFun U₂
  /-- Forward leaf-space reparametrizations on `W₁.firstIntegral i '' U₁`. -/
  leafMap : Fin d → (Fin (n - 1) → 𝕜) → (Fin (n - 1) → 𝕜)
  /-- Inverse leaf-space reparametrizations on `W₂.firstIntegral i '' U₂`. -/
  leafInv : Fin d → (Fin (n - 1) → 𝕜) → (Fin (n - 1) → 𝕜)
  /-- Analyticity of `leafMap i` on `W₁.firstIntegral i '' U₁`. -/
  analyticOnNhd_leafMap : ∀ i : Fin d, AnalyticOnNhd 𝕜 (leafMap i) (W₁.firstIntegral i '' U₁)
  /-- Analyticity of `leafInv i` on `W₂.firstIntegral i '' U₂`. -/
  analyticOnNhd_leafInv : ∀ i : Fin d, AnalyticOnNhd 𝕜 (leafInv i) (W₂.firstIntegral i '' U₂)
  /-- Intertwining of `firstIntegral i` along `toFun` on `U₁`. -/
  firstIntegral_toFun : ∀ (i : Fin d), ∀ x ∈ U₁,
    W₂.firstIntegral i (toFun x) = leafMap i (W₁.firstIntegral i x)
  /-- Intertwining of `firstIntegral i` along `invFun` on `U₂`. -/
  firstIntegral_invFun : ∀ (i : Fin d), ∀ y ∈ U₂,
    W₁.firstIntegral i (invFun y) = leafInv i (W₂.firstIntegral i y)

/-- Symmetric reversal of an `OrderedIso`. -/
def OrderedIso.symm {U₁ U₂ : Set (Fin n → 𝕜)} {W₁ : CurvilinearWeb 𝕜 n d U₁}
    {W₂ : CurvilinearWeb 𝕜 n d U₂} (Φ : OrderedIso W₁ W₂) : OrderedIso W₂ W₁ where
  toFun := Φ.invFun
  invFun := Φ.toFun
  mapsTo_toFun := Φ.mapsTo_invFun
  mapsTo_invFun := Φ.mapsTo_toFun
  left_inv := Φ.right_inv
  right_inv := Φ.left_inv
  analyticOnNhd_toFun := Φ.analyticOnNhd_invFun
  analyticOnNhd_invFun := Φ.analyticOnNhd_toFun
  leafMap := Φ.leafInv
  leafInv := Φ.leafMap
  analyticOnNhd_leafMap := Φ.analyticOnNhd_leafInv
  analyticOnNhd_leafInv := Φ.analyticOnNhd_leafMap
  firstIntegral_toFun := Φ.firstIntegral_invFun
  firstIntegral_invFun := Φ.firstIntegral_toFun

private lemma pullback_isPulledBack {U₁ U₂ : Set (Fin n → 𝕜)}
    {W₁ : CurvilinearWeb 𝕜 n d U₁} {W₂ : CurvilinearWeb 𝕜 n d U₂}
    (Φ : OrderedIso W₁ W₂) (k : ℕ) (i : Fin d) {ω : DifferentialFormOn 𝕜 n k U₂}
    (hω : W₂.IsPulledBackAnalyticForm k i ω) :
    W₁.IsPulledBackAnalyticForm k i
      (fun x ↦ (ω ⟨Φ.toFun x.1, Φ.mapsTo_toFun x.2⟩).compContinuousLinearMap
        (fderiv 𝕜 Φ.toFun x.1)) := by
  rcases hω with ⟨η, hη, rfl⟩
  let η' : (Fin (n - 1) → 𝕜) → ((Fin (n - 1) → 𝕜) [⋀^Fin k]→L[𝕜] 𝕜) :=
    fun y ↦ (η (Φ.leafMap i y)).compContinuousLinearMap (fderiv 𝕜 (Φ.leafMap i) y)
  refine ⟨η', fun y hy ↦ ?_, ?_⟩
  · rcases hy with ⟨x, hx, rfl⟩
    have hleaf_an : AnalyticAt 𝕜 (Φ.leafMap i) (W₁.firstIntegral i x) :=
      Φ.analyticOnNhd_leafMap i _ ⟨x, hx, rfl⟩
    have hη_an : AnalyticAt 𝕜 η (Φ.leafMap i (W₁.firstIntegral i x)) := by
      rw [← Φ.firstIntegral_toFun i x hx]
      exact hη _ ⟨Φ.toFun x, Φ.mapsTo_toFun hx, rfl⟩
    exact analyticAt_comp_pullback hη_an hleaf_an
  · ext x v
    have heq : (W₂.firstIntegral i ∘ Φ.toFun) =ᶠ[nhds x.1] (Φ.leafMap i ∘ W₁.firstIntegral i) :=
      Filter.eventuallyEq_of_mem (W₁.isOpen_domain.mem_nhds x.2) fun z hz ↦
        Φ.firstIntegral_toFun i z hz
    have hdf1 : DifferentiableAt 𝕜 (W₂.firstIntegral i) (Φ.toFun x.1) :=
      (W₂.analyticAt_firstIntegral i _ (Φ.mapsTo_toFun x.2)).differentiableAt
    have hdf2 : DifferentiableAt 𝕜 Φ.toFun x.1 :=
      (Φ.analyticOnNhd_toFun x.1 x.2).differentiableAt
    have hdf3 : DifferentiableAt 𝕜 (Φ.leafMap i) (W₁.firstIntegral i x.1) :=
      (Φ.analyticOnNhd_leafMap i _ ⟨x.1, x.2, rfl⟩).differentiableAt
    have hdf4 : DifferentiableAt 𝕜 (W₁.firstIntegral i) x.1 :=
      (W₁.analyticAt_firstIntegral i x.1 x.2).differentiableAt
    have hchain : (fderiv 𝕜 (W₂.firstIntegral i) (Φ.toFun x.1)).comp (fderiv 𝕜 Φ.toFun x.1) =
        (fderiv 𝕜 (Φ.leafMap i) (W₁.firstIntegral i x.1)).comp
          (fderiv 𝕜 (W₁.firstIntegral i) x.1) := by
      rw [← fderiv_comp x.1 hdf1 hdf2, heq.fderiv_eq, fderiv_comp x.1 hdf3 hdf4]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, pullbackFormOn_apply, η']
    rw [Φ.firstIntegral_toFun i x.1 x.2]
    congr 1
    funext j
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hchain (v j)

/-- Pullback `𝕜`-linear isomorphism `W₂.kAbelianRelationSpace k ≃ₗ[𝕜] W₁.kAbelianRelationSpace k`
induced by an ordered web isomorphism `Φ : OrderedIso W₁ W₂`. -/
def OrderedIso.kAbelianRelationEquiv {U₁ U₂ : Set (Fin n → 𝕜)}
    {W₁ : CurvilinearWeb 𝕜 n d U₁} {W₂ : CurvilinearWeb 𝕜 n d U₂}
    (Φ : OrderedIso W₁ W₂) (k : ℕ) :
    W₂.kAbelianRelationSpace k ≃ₗ[𝕜] W₁.kAbelianRelationSpace k where
  toFun ω :=
    ⟨fun i x ↦ (ω.1 i ⟨Φ.toFun x.1, Φ.mapsTo_toFun x.2⟩).compContinuousLinearMap
        (fderiv 𝕜 Φ.toFun x.1), by
      refine ⟨fun i ↦ pullback_isPulledBack Φ k i (ω.2.1 i), ?_⟩
      ext x v
      rw [Finset.sum_apply, continuousAlternating_sum_apply]
      have hsum0 := DFunLike.congr_fun
        (congrArg (fun F : DifferentialFormOn 𝕜 n k U₂ ↦
          F ⟨Φ.toFun x.1, Φ.mapsTo_toFun x.2⟩) ω.2.2)
        (⇑(fderiv 𝕜 Φ.toFun x.1) ∘ v)
      rw [Finset.sum_apply, continuousAlternating_sum_apply] at hsum0
      exact hsum0⟩
  invFun ω :=
    ⟨fun i y ↦ (ω.1 i ⟨Φ.invFun y.1, Φ.mapsTo_invFun y.2⟩).compContinuousLinearMap
        (fderiv 𝕜 Φ.invFun y.1), by
      refine ⟨fun i ↦ pullback_isPulledBack Φ.symm k i (ω.2.1 i), ?_⟩
      ext y v
      rw [Finset.sum_apply, continuousAlternating_sum_apply]
      have hsum0 := DFunLike.congr_fun
        (congrArg (fun F : DifferentialFormOn 𝕜 n k U₁ ↦
          F ⟨Φ.invFun y.1, Φ.mapsTo_invFun y.2⟩) ω.2.2)
        (⇑(fderiv 𝕜 Φ.invFun y.1) ∘ v)
      rw [Finset.sum_apply, continuousAlternating_sum_apply] at hsum0
      exact hsum0⟩
  left_inv ω := by
    ext i y v
    have heq : (Φ.toFun ∘ Φ.invFun) =ᶠ[nhds y.1] fun z ↦ z :=
      Filter.eventuallyEq_of_mem (W₂.isOpen_domain.mem_nhds y.2) fun z hz ↦ Φ.right_inv z hz
    have hdf1 : DifferentiableAt 𝕜 Φ.toFun (Φ.invFun y.1) :=
      (Φ.analyticOnNhd_toFun _ (Φ.mapsTo_invFun y.2)).differentiableAt
    have hdf2 : DifferentiableAt 𝕜 Φ.invFun y.1 :=
      (Φ.analyticOnNhd_invFun y.1 y.2).differentiableAt
    have hcomp : (fderiv 𝕜 Φ.toFun (Φ.invFun y.1)).comp (fderiv 𝕜 Φ.invFun y.1) =
        ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) := by
      rw [← fderiv_comp y.1 hdf1 hdf2, heq.fderiv_eq, fderiv_fun_id]
    have hpt : (⟨Φ.toFun (Φ.invFun y.1), Φ.mapsTo_toFun (Φ.mapsTo_invFun y.2)⟩ : U₂) = y :=
      Subtype.ext (Φ.right_inv y.1 y.2)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [hpt]
    congr 1
    funext j
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun hcomp (v j)
  right_inv ω := by
    ext i x v
    have heq : (Φ.invFun ∘ Φ.toFun) =ᶠ[nhds x.1] fun z ↦ z :=
      Filter.eventuallyEq_of_mem (W₁.isOpen_domain.mem_nhds x.2) fun z hz ↦ Φ.left_inv z hz
    have hdf1 : DifferentiableAt 𝕜 Φ.invFun (Φ.toFun x.1) :=
      (Φ.analyticOnNhd_invFun _ (Φ.mapsTo_toFun x.2)).differentiableAt
    have hdf2 : DifferentiableAt 𝕜 Φ.toFun x.1 :=
      (Φ.analyticOnNhd_toFun x.1 x.2).differentiableAt
    have hcomp : (fderiv 𝕜 Φ.invFun (Φ.toFun x.1)).comp (fderiv 𝕜 Φ.toFun x.1) =
        ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) := by
      rw [← fderiv_comp x.1 hdf1 hdf2, heq.fderiv_eq, fderiv_fun_id]
    have hpt : (⟨Φ.invFun (Φ.toFun x.1), Φ.mapsTo_invFun (Φ.mapsTo_toFun x.2)⟩ : U₁) = x :=
      Subtype.ext (Φ.left_inv x.1 x.2)
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    rw [hpt]
    congr 1
    funext j
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using DFunLike.congr_fun hcomp (v j)
  map_add' _ _ := by ext i x v; rfl
  map_smul' _ _ := by ext i x v; rfl

/-- An analytic web isomorphism between `W₁` and `W₂`, allowing relabeling of the `d` foliations
by a permutation `perm : Equiv.Perm (Fin d)`. -/
structure Iso {U₁ U₂ : Set (Fin n → 𝕜)}
    (W₁ : CurvilinearWeb 𝕜 n d U₁) (W₂ : CurvilinearWeb 𝕜 n d U₂) where
  /-- Relabeling permutation of the `d` foliations. -/
  perm : Equiv.Perm (Fin d)
  /-- Ordered analytic web isomorphism between `W₁` and `W₂.permute perm`. -/
  orderedIso : OrderedIso W₁ (W₂.permute perm)

/-- Prop-valued equivalence predicate for curvilinear `d`-webs. -/
def IsIso {U₁ U₂ : Set (Fin n → 𝕜)}
    (W₁ : CurvilinearWeb 𝕜 n d U₁) (W₂ : CurvilinearWeb 𝕜 n d U₂) : Prop :=
  Nonempty (Iso W₁ W₂)

theorem isIso_iff {U₁ U₂ : Set (Fin n → 𝕜)}
    (W₁ : CurvilinearWeb 𝕜 n d U₁) (W₂ : CurvilinearWeb 𝕜 n d U₂) :
    IsIso W₁ W₂ ↔ Nonempty (Iso W₁ W₂) := by
  rfl

/-- An analytic web isomorphism `Φ : Iso W₁ W₂` induces a canonical `𝕜`-linear isomorphism
`W₂.kAbelianRelationSpace k ≃ₗ[𝕜] W₁.kAbelianRelationSpace k`. -/
def Iso.kAbelianRelationEquiv {U₁ U₂ : Set (Fin n → 𝕜)}
    {W₁ : CurvilinearWeb 𝕜 n d U₁} {W₂ : CurvilinearWeb 𝕜 n d U₂}
    (Φ : Iso W₁ W₂) (k : ℕ) :
    W₂.kAbelianRelationSpace k ≃ₗ[𝕜] W₁.kAbelianRelationSpace k :=
  (W₂.permuteKAbelianRelationEquiv Φ.perm k).symm.trans (Φ.orderedIso.kAbelianRelationEquiv k)

/-- Induced `𝕜`-linear isomorphism on top-degree abelian relation spaces `AR(W₂) ≃ₗ[𝕜] AR(W₁)`. -/
def Iso.abelianRelationEquiv {U₁ U₂ : Set (Fin n → 𝕜)}
    {W₁ : CurvilinearWeb 𝕜 n d U₁} {W₂ : CurvilinearWeb 𝕜 n d U₂}
    (Φ : Iso W₁ W₂) :
    W₂.abelianRelationSpace ≃ₗ[𝕜] W₁.abelianRelationSpace :=
  Φ.kAbelianRelationEquiv (n - 1)

/-- Equivalent curvilinear `d`-webs have equal `k`-th `finrank`s. -/
theorem IsIso.finrank_kAbelianRelation_eq {U₁ U₂ : Set (Fin n → 𝕜)}
    {W₁ : CurvilinearWeb 𝕜 n d U₁} {W₂ : CurvilinearWeb 𝕜 n d U₂}
    (h : IsIso W₁ W₂) (k : ℕ) :
    Module.finrank 𝕜 (W₁.kAbelianRelationSpace k) =
      Module.finrank 𝕜 (W₂.kAbelianRelationSpace k) := by
  obtain ⟨Φ⟩ := h
  exact (Φ.kAbelianRelationEquiv k).symm.finrank_eq

/-- Equivalent curvilinear `d`-webs have equal top-degree `finrank`s. -/
theorem IsIso.finrank_abelianRelation_eq {U₁ U₂ : Set (Fin n → 𝕜)}
    {W₁ : CurvilinearWeb 𝕜 n d U₁} {W₂ : CurvilinearWeb 𝕜 n d U₂}
    (h : IsIso W₁ W₂) :
    Module.finrank 𝕜 W₁.abelianRelationSpace = Module.finrank 𝕜 W₂.abelianRelationSpace :=
  h.finrank_kAbelianRelation_eq (n - 1)

end SubwebsAndEquivalence

end CurvilinearWeb
