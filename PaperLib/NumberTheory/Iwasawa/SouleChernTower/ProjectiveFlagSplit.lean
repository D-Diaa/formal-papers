/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern

import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# Projective Bundles, Flag Splitting Principle, and Grothendieck Chern Classes

Constructs the projective bundle `projBundle f`, proves its compactness, local triviality, and
Leray–Hirsch theorem, establishes the open-cover zero-product lemma and the iterated flag-bundle
Splitting Principle, and defines Grothendieck's universal and general integral Chern classes
`chernClass` and `totalChernClass` together with uniqueness and fiberwise isomorphism invariance.

## References

* A. Grothendieck, *La théorie des classes de Chern*, Bull. Soc. Math. France **86** (1958),
  137–154.
* A. Hatcher, *Vector Bundles and K-Theory*, §3.1.
-/

public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Matrix Module MonoidalCategory
open CartesianMonoidalCategory Set Topology TauCeti
open TauCeti.finiteGrassmannian TauCeti.finiteOrthonormalFrame
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.CompactLerayHirsch
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open scoped BigOperators DirectSum Matrix

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

section ProjectiveAndFlagBundles

attribute [local instance high] ModuleCat.hasColimitsOfShape

/-- Projective bundle `P(f) = {(b, L) ∈ B × Gr₁(ℂ^N) | L ⊆ f(b)}` of a rank-`(r + 1)` complex
bundle `f : B → Gr_{r+1}(ℂ^N)` (`\label{def:sct-ccc-proj}`). -/
@[ext]
structure projBundle {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) : Type where
  /-- Base point `b ∈ B`. -/
  base : B
  /-- Complex line `L ∈ Gr₁(ℂ^N)` inside the fiber `f b`. -/
  line : finiteGrassmannian ℂ 1 N
  /-- Containment `L ⊆ f b`. -/
  le_fiber : line.1 ≤ (f base).1

/-- Subspace topology on `projBundle f` induced from `B × Gr₁(ℂ^N)`. -/
instance instTopologicalSpaceProjBundle {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) : TopologicalSpace (projBundle f) :=
  TopologicalSpace.induced (fun p ↦ (p.base, p.line)) inferInstance

/-- Continuity of the base projection `projBundle f → B`. -/
@[fun_prop] theorem continuous_projBundle_base {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    Continuous (fun p : projBundle f ↦ p.base) :=
  continuous_fst.comp (continuous_induced_dom (f := fun p : projBundle f ↦ (p.base, p.line)))

/-- Continuity of the line projection `projBundle f → Gr₁(ℂ^N)`. -/
@[fun_prop] theorem continuous_projBundle_line {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    Continuous (fun p : projBundle f ↦ p.line) :=
  continuous_snd.comp (continuous_induced_dom (f := fun p : projBundle f ↦ (p.base, p.line)))

/-- Continuity criterion for maps into `projBundle f`. -/
theorem continuous_projBundle_mk {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {r N : ℕ}
    {f : C(B, finiteGrassmannian ℂ (r + 1) N)}
    {b : X → B} {L : X → finiteGrassmannian ℂ 1 N} (h : ∀ x, (L x).1 ≤ (f (b x)).1)
    (hb : Continuous b) (hL : Continuous L) :
    Continuous (fun x ↦ (⟨b x, L x, h x⟩ : projBundle f)) :=
  (continuous_induced_rng (f := fun p : projBundle f ↦ (p.base, p.line))).2 (hb.prodMk hL)

/-- Compactness of `projBundle f` over any compact base `B` (`\label{thm:sct-ccc-proj}`). -/
instance instCompactSpaceProjBundle {B : Type} [TopologicalSpace B] [CompactSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) : CompactSpace (projBundle f) := by
  let S := {p : B × finiteGrassmannian ℂ 1 N | p.2.1 ≤ (f p.1).1}
  have hEq : S = {p : B × finiteGrassmannian ℂ 1 N |
        (f p.1).toEuclidean.starProjection.comp p.2.toEuclidean.starProjection =
          p.2.toEuclidean.starProjection} := by
    ext ⟨b, L⟩; simp only [S, Set.mem_ofPred_eq]
    constructor
    · intro hle
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx : L.toEuclidean.starProjection x ∈ (f b).toEuclidean :=
        finiteGrassmannian.mem_toEuclidean.mpr
          (hle (finiteGrassmannian.mem_toEuclidean.mp
            (Submodule.starProjection_apply_mem L.toEuclidean x)))
      exact Submodule.starProjection_eq_self_iff.mpr hx
    · intro hEq v hv
      have hvE : WithLp.toLp 2 v ∈ L.toEuclidean := finiteGrassmannian.mem_toEuclidean.mpr hv
      have h1 := DFunLike.congr_fun hEq (WithLp.toLp 2 v)
      rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr hvE] at h1
      exact finiteGrassmannian.mem_toEuclidean.mp (Submodule.starProjection_eq_self_iff.mp h1)
  have hClosed : IsClosed S := by
    rw [hEq]
    exact isClosed_eq
      (((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
        (f.continuous.comp continuous_fst)).clm_comp
        ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp continuous_snd))
      ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp continuous_snd)
  have : CompactSpace ↥S := isCompact_iff_compactSpace.mp hClosed.isCompact
  let e : ↥S ≃ₜ projBundle f :=
    { toFun := fun q ↦ ⟨q.1.1, q.1.2, q.2⟩
      invFun := fun p ↦ ⟨(p.base, p.line), p.le_fiber⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_projBundle_mk _ continuous_subtype_val.fst
        continuous_subtype_val.snd
      continuous_invFun :=
        ((continuous_projBundle_base f).prodMk (continuous_projBundle_line f)).subtype_mk _ }
  exact e.compactSpace

/-- Projection morphism `π : P(f) ⟶ B` (`\label{def:sct-ccc-proj}`). -/
def projBundleProj {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    TopCat.of (projBundle f) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨fun p ↦ p.base, continuous_projBundle_base f⟩

@[simp] theorem projBundleProj_apply {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) (p : projBundle f) :
    (projBundleProj f).hom p = p.base := by rfl

/-- Tautological line bundle `O(-1) : P(f) → Gr₁(ℂ^N)` (`\label{def:sct-ccc-proj}`). -/
def tautLineProj {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    C(projBundle f, finiteGrassmannian ℂ 1 N) :=
  ⟨fun p ↦ p.line, continuous_projBundle_line f⟩

@[simp] theorem tautLineProj_apply {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) (p : projBundle f) :
    tautLineProj f p = p.line := by rfl

/-- Canonical hyperplane class `x = -c₁(O(-1)) ∈ H²(P(f); ℤ)` (`\label{def:sct-ccc-proj}`). -/
def projBundleHyperplane {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    (TopCat.of (projBundle f)).singularCohomology mZ ℤ mZ 2 :=
  -(firstChernLine (tautLineProj f))

@[simp] theorem projBundleHyperplane_eq {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    projBundleHyperplane f = -(firstChernLine (tautLineProj f)) := by rfl

private lemma inner_starProjection_right_eq {N : ℕ}
    {K : Submodule ℂ (EuclideanSpace ℂ (Fin N))} {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ K) (u : EuclideanSpace ℂ (Fin N)) :
    inner ℂ w (K.starProjection u) = inner ℂ w u := by
  have h0 : inner ℂ w (u - K.starProjection u) = 0 :=
    Submodule.sub_starProjection_mem_orthogonal (K := K) u w hw
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

private lemma starProjection_eq_of_mem_of_orth {N : ℕ}
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (x y : EuclideanSpace ℂ (Fin N))
    (hy : y ∈ K) (horth : ∀ w ∈ K, inner ℂ w (x - y) = 0) :
    K.starProjection x = y := by
  have h0 : K.starProjection (x - y) = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [inner_starProjection_right_eq (Submodule.starProjection_apply_mem K (x - y))]
    exact horth _ (Submodule.starProjection_apply_mem K (x - y))
  have hdecomp : x = y + (x - y) := (add_sub_cancel y x).symm
  conv_lhs => rw [hdecomp]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hy, h0, add_zero]

private lemma finrank_quotBundle {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) (p : projBundle f) :
    finrank ℂ ↥(((f p.base).toEuclidean ⊓ p.line.toEuclideanᗮ).map
      (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap) = r := by
  rw [LinearEquiv.finrank_map_eq]
  have hle : p.line.toEuclidean ≤ (f p.base).toEuclidean := fun v hv ↦
    finiteGrassmannian.mem_toEuclidean.mpr (p.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hv))
  have hsup : (f p.base).toEuclidean ⊓ p.line.toEuclideanᗮ ⊔ p.line.toEuclidean =
      (f p.base).toEuclidean := by
    refine le_antisymm (sup_le inf_le_left hle) fun x hx ↦ ?_
    have hx' : x = (x - p.line.toEuclidean.starProjection x) +
        p.line.toEuclidean.starProjection x := by abel
    rw [hx']
    refine Submodule.add_mem_sup ⟨?_, ?_⟩ (Submodule.starProjection_apply_mem _ x)
    · exact Submodule.sub_mem _ hx (hle (Submodule.starProjection_apply_mem _ x))
    · exact Submodule.sub_starProjection_mem_orthogonal x
  have hinf : (f p.base).toEuclidean ⊓ p.line.toEuclideanᗮ ⊓ p.line.toEuclidean = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨⟨_, h1⟩, h2⟩
    have hx : x ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
      (Submodule.inf_orthogonal_eq_bot p.line.toEuclidean) ▸ ⟨h2, h1⟩
    exact hx
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    ((f p.base).toEuclidean ⊓ p.line.toEuclideanᗮ) p.line.toEuclidean
  rw [hsup, hinf, finrank_bot, add_zero, finrank_toEuclidean, finrank_toEuclidean] at hdim
  exact Nat.add_right_cancel hdim.symm

/-- Orthogonal quotient bundle `Q(f) = f(b) ∩ Lᗮ : P(f) → Gr_r(ℂ^N)`
(`\label{def:sct-ccc-proj}`). -/
def quotBundleMap {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    C(projBundle f, finiteGrassmannian ℂ r N) :=
  ⟨fun p ↦ ⟨((f p.base).toEuclidean ⊓ p.line.toEuclideanᗮ).map
      (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap, finrank_quotBundle f p⟩, by
    refine (isClosedEmbedding_starProjection_toEuclidean r N).continuous_iff.mpr ?_
    have hCont : Continuous (fun p : projBundle f ↦
        (f p.base).toEuclidean.starProjection - p.line.toEuclidean.starProjection) :=
      ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
        (f.continuous.comp (continuous_projBundle_base f))).sub
      ((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
        (continuous_projBundle_line f))
    refine hCont.congr fun p ↦ ?_
    let Q : finiteGrassmannian ℂ r N :=
      ⟨((f p.base).toEuclidean ⊓ p.line.toEuclideanᗮ).map
        (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap, finrank_quotBundle f p⟩
    have hSubEq : Q.toEuclidean = (f p.base).toEuclidean ⊓ p.line.toEuclideanᗮ := by
      ext x; simp only [finiteGrassmannian.mem_toEuclidean, Q, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hxy⟩ ↦ (WithLp.ofLp_injective 2 hxy) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    change (f p.base).toEuclidean.starProjection - p.line.toEuclidean.starProjection =
      Q.toEuclidean.starProjection
    rw [hSubEq]
    have hle : p.line.toEuclidean ≤ (f p.base).toEuclidean := fun v hv ↦
      finiteGrassmannian.mem_toEuclidean.mpr (p.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hv))
    refine ContinuousLinearMap.ext fun x ↦ ?_
    symm
    refine starProjection_eq_of_mem_of_orth _ x _ ?_ ?_
    · refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ x)
        (hle (Submodule.starProjection_apply_mem _ x)), fun y hy ↦ ?_⟩
      change inner ℂ y ((f p.base).toEuclidean.starProjection x -
        p.line.toEuclidean.starProjection x) = 0
      rw [inner_sub_right, inner_starProjection_right_eq (hle hy),
        inner_starProjection_right_eq hy, sub_self]
    · intro y ⟨hyV, hyL⟩
      change inner ℂ y (x - ((f p.base).toEuclidean.starProjection x -
        p.line.toEuclidean.starProjection x)) = 0
      have h1 : x - ((f p.base).toEuclidean.starProjection x -
          p.line.toEuclidean.starProjection x) =
          (x - (f p.base).toEuclidean.starProjection x) + p.line.toEuclidean.starProjection x := by
        abel
      rw [h1, inner_add_right,
        Submodule.sub_starProjection_mem_orthogonal (K := (f p.base).toEuclidean) x y hyV,
        (inner_eq_zero_symm (𝕜 := ℂ)).mpr (hyL _ (Submodule.starProjection_apply_mem _ x)),
        add_zero]⟩

private lemma firstChernLine_eq_of_clm {X : Type} [TopologicalSpace X] {N₁ N₂ : ℕ}
    (L₁ : C(X, finiteGrassmannian ℂ 1 N₁)) (L₂ : C(X, finiteGrassmannian ℂ 1 N₂))
    (A : X → EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₂))
    (hAcont : Continuous A)
    (hAmap : ∀ x, (L₂ x).toEuclidean = (L₁ x).toEuclidean.map (A x).toLinearMap)
    (hAinj : ∀ x {v : EuclideanSpace ℂ (Fin N₁)}, v ∈ (L₁ x).toEuclidean → A x v = 0 → v = 0) :
    firstChernLine L₂ = firstChernLine L₁ := by
  rw [firstChernLine_eq_complexLineEuler, firstChernLine_eq_complexLineEuler]
  let φ : ∀ x : X, Tautological ℂ 1 N₁ (L₁ x) ≃L[ℂ] Tautological ℂ 1 N₂ (L₂ x) := fun x ↦ by
    let M : Tautological ℂ 1 N₁ (L₁ x) →ₗ[ℂ] Tautological ℂ 1 N₂ (L₂ x) :=
      { toFun := fun v ↦ ⟨A x v.1, by
          rw [Submodule.range_starProjection, hAmap x]
          exact ⟨v.1, (SetLike.ext_iff.mp (Submodule.range_starProjection (L₁ x).toEuclidean) _).mp
            v.2, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    have hInj : Function.Injective M := fun u v huv ↦ Subtype.ext <| sub_eq_zero.mp <| by
      have hu := (SetLike.ext_iff.mp (Submodule.range_starProjection (L₁ x).toEuclidean) _).mp u.2
      have hv := (SetLike.ext_iff.mp (Submodule.range_starProjection (L₁ x).toEuclidean) _).mp v.2
      have hval : A x u.1 = A x v.1 :=
        congrArg (fun w : Tautological ℂ 1 N₂ (L₂ x) ↦ (w : EuclideanSpace ℂ (Fin N₂))) huv
      exact hAinj x (Submodule.sub_mem _ hu hv) (by rw [map_sub, hval, sub_self])
    have hFr : finrank ℂ (Tautological ℂ 1 N₁ (L₁ x)) = finrank ℂ (Tautological ℂ 1 N₂ (L₂ x)) := by
      rw [(tautologicalEquiv ℂ 1 N₁ _).finrank_eq, (L₁ x).2,
        (tautologicalEquiv ℂ 1 N₂ _).finrank_eq, (L₂ x).2]
    exact (LinearEquiv.ofBijective M
      ⟨hInj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hFr).1 hInj⟩)
        |>.toContinuousLinearEquiv
  let p₁ : finiteGrassmannian ℂ 1 N₁ →
      EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₁) :=
    fun V ↦ V.toEuclidean.starProjection
  let p₂ : finiteGrassmannian ℂ 1 N₂ →
      EuclideanSpace ℂ (Fin N₂) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
    fun V ↦ V.toEuclidean.starProjection
  have hφ : Continuous fun v : TotalSpace (Fin 1 → ℂ) ((⇑L₁) *ᵖ (Tautological ℂ 1 N₁)) ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := (⇑L₂) *ᵖ (Tautological ℂ 1 N₂)) v.proj (φ v.proj v.2) := by
    rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin 1 → ℂ)
      (E := Tautological ℂ 1 N₂) _).continuous_iff, continuous_prodMk]
    refine ⟨FiberBundle.continuous_proj _ _, ?_⟩
    rw [(isEmbedding_totalSpace_range (Fin 1 → ℂ) p₂).continuous_iff]
    have hE := (isEmbedding_totalSpace_range (Fin 1 → ℂ) p₁).continuous.comp
      (Pullback.continuous_lift (Fin 1 → ℂ) (Tautological ℂ 1 N₁) (⇑L₁))
    refine ((L₂.continuous.comp (FiberBundle.continuous_proj _ _)).prodMk
      ((hAcont.comp (FiberBundle.continuous_proj _ _)).clm_apply (continuous_snd.comp hE))).congr
      fun _ ↦ Prod.ext rfl rfl
  exact ((complexLineEuler_eq_singularCohomologyMap_of_fiberwise (finrank_fin_fun ℂ)
    (finrank_fin_fun ℂ) (g := ContinuousMap.id _) (φ := φ) hφ).trans
    (by rw [show TopCat.ofHom (ContinuousMap.id _) = 𝟙 _ from rfl,
          TopCat.singularCohomologyMap_id, ModuleCat.id_apply])).symm

/-- Local triviality of `projBundleProj f` with fiber `ℂP^r` and fiberwise identification of
`projBundleHyperplane f` (`\label{thm:sct-ccc-proj}`). -/
private lemma projBundle_localTriv {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) (b₀ : B) :
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧
      ∃ t : LocalTrivOver (projBundleProj f) (TopCat.of (ComplexProjectiveSpace r)) U,
        ∀ x : ↥U,
          TopCat.singularCohomologyMap (t.fiberIncl x) 2 (projBundleHyperplane f) =
            -(firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph r,
              (ComplexProjectiveSpace.grassmannianHomeomorph r).continuous⟩) := by
  let P : B → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    fun b ↦ (f b).toEuclidean.starProjection
  have hPcont : Continuous P :=
    (finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp f.continuous
  have hPidem (b : B) : IsIdempotentElem (P b) := (f b).toEuclidean.isIdempotentElem_starProjection
  let U : Set B := {b | IsUnit (P b * P b₀ + (1 - P b) * (1 - P b₀))}
  have hUopen : IsOpen U := isOpen_setOf_isUnit_intertwiner hPcont b₀
  have hb₀U : b₀ ∈ U :=
    ContinuousLinearMap.IsIdempotentElem.isUnit_mul_self_add_one_sub_mul_one_sub (hPidem b₀)
  let φ0 : EuclideanSpace ℂ (Fin (r + 1)) ≃L[ℂ] (P b₀).range :=
    (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, Submodule.range_starProjection,
        finrank_toEuclidean])).some
  -- Forward map `T_fwd x : ℂ^{r+1} →L[ℂ] ℂ^N` and backward map `T_bwd x : ℂ^N →L[ℂ] ℂ^{r+1}`.
  let intOp (b : B) := P b * P b₀ + (1 - P b) * (1 - P b₀)
  let T_fwd (x : ↥U) : EuclideanSpace ℂ (Fin (r + 1)) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
    (intOp x.1).comp (((P b₀).range).subtypeL.comp (φ0 : _ →L[ℂ] _))
  let T_bwd (x : ↥U) : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin (r + 1)) :=
    (φ0.symm : _ →L[ℂ] _).comp (((P b₀).rangeRestrict).comp (Ring.inverse (intOp x.1)))
  have hTfwd_cont : Continuous T_fwd :=
    ((continuous_intertwiner hPcont b₀).comp continuous_subtype_val).clm_comp continuous_const
  have hTbwd_cont : Continuous T_bwd :=
    continuous_const.clm_comp (continuous_const.clm_comp
      ((continuousOn_inverse_intertwiner hPcont b₀).comp_continuous continuous_subtype_val
        fun x ↦ x.2))
  have hTfwd_mem (x : ↥U) (v : EuclideanSpace ℂ (Fin (r + 1))) :
      T_fwd x v ∈ (f x.1).toEuclidean := by
    let eR := ContinuousLinearMap.IsIdempotentElem.rangeEquiv (hPidem b₀) (hPidem x.1) x.2
    have h1 := ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_apply
      (hPidem b₀) (hPidem x.1) x.2 (φ0 v)
    have h2 : (eR (φ0 v) : EuclideanSpace ℂ (Fin N)) ∈ (f x.1).toEuclidean :=
      (SetLike.ext_iff.mp (Submodule.range_starProjection (f x.1).toEuclidean) _).mp (eR (φ0 v)).2
    exact h1 ▸ h2
  have hTfwd_bwd (x : ↥U) {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ (f x.1).toEuclidean) :
      T_fwd x (T_bwd x w) = w := by
    let eR := ContinuousLinearMap.IsIdempotentElem.rangeEquiv (hPidem b₀) (hPidem x.1) x.2
    have hwP : w ∈ (P x.1).range :=
      (SetLike.ext_iff.mp (Submodule.range_starProjection (f x.1).toEuclidean) w).mpr hw
    let w' : (P x.1).range := ⟨w, hwP⟩
    have h1 : T_bwd x w = φ0.symm (eR.symm w') := by
      apply congrArg φ0.symm; apply Subtype.ext
      change P b₀ (Ring.inverse (intOp x.1) w) = _
      rw [← ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_symm_apply
        (hPidem b₀) (hPidem x.1) x.2 w']
      exact ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hPidem b₀) _
    rw [h1]
    change intOp x.1 (φ0 (φ0.symm (eR.symm w'))) = w
    rw [ContinuousLinearEquiv.apply_symm_apply,
      ← ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_apply
        (hPidem b₀) (hPidem x.1) x.2, ContinuousLinearEquiv.apply_symm_apply]
  have hTbwd_fwd (x : ↥U) (v : EuclideanSpace ℂ (Fin (r + 1))) :
      T_bwd x (T_fwd x v) = v := by
    let eR := ContinuousLinearMap.IsIdempotentElem.rangeEquiv (hPidem b₀) (hPidem x.1) x.2
    have h1 : intOp x.1 (φ0 v) = (eR (φ0 v) : EuclideanSpace ℂ (Fin N)) :=
      (ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_apply
        (hPidem b₀) (hPidem x.1) x.2 (φ0 v)).symm
    change φ0.symm ((P b₀).rangeRestrict (Ring.inverse (intOp x.1) (intOp x.1 (φ0 v)))) = v
    rw [h1]
    have h2 : (P b₀).rangeRestrict (Ring.inverse (intOp x.1) (eR (φ0 v))) = φ0 v := by
      apply Subtype.ext
      change P b₀ (Ring.inverse (intOp x.1) _) = _
      rw [← ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_symm_apply
        (hPidem b₀) (hPidem x.1) x.2, ContinuousLinearEquiv.symm_apply_apply]
      exact ContinuousLinearMap.IsIdempotentElem.apply_coe_range (hPidem b₀) (φ0 v)
    rw [h2, ContinuousLinearEquiv.symm_apply_apply]
  have hTfwd_inj (x : ↥U) (v : EuclideanSpace ℂ (Fin (r + 1))) (hv : T_fwd x v = 0) : v = 0 := by
    have := congrArg (T_bwd x) hv; rwa [hTbwd_fwd, map_zero] at this
  have hTbwd_inj (x : ↥U) {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ (f x.1).toEuclidean)
      (h0 : T_bwd x w = 0) : w = 0 := by
    have := congrArg (T_fwd x) h0; rwa [hTfwd_bwd x hw, map_zero] at this
  let eCP := ComplexProjectiveSpace.grassmannianHomeomorph r
  let fwdLine (x : ↥U) (p : ComplexProjectiveSpace r) : finiteGrassmannian ℂ 1 N :=
    ⟨((eCP p).toEuclidean.map (T_fwd x).toLinearMap).map
        (WithLp.linearEquiv 2 ℂ (Fin N → ℂ)).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq,
        (Submodule.equivMapOfInjective _ (fun a b h ↦ sub_eq_zero.mp
          (hTfwd_inj x (a - b) (by
            change T_fwd x a = T_fwd x b at h
            rw [map_sub, h, sub_self]))) _).symm.finrank_eq,
        finrank_toEuclidean]⟩
  have hfwdLine_euc (x : ↥U) (p : ComplexProjectiveSpace r) :
      (fwdLine x p).toEuclidean = (eCP p).toEuclidean.map (T_fwd x).toLinearMap := by
    ext z; simp only [finiteGrassmannian.mem_toEuclidean, fwdLine, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hzy⟩ ↦ (WithLp.ofLp_injective 2 hzy) ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hfwdLine_le (x : ↥U) (p : ComplexProjectiveSpace r) : (fwdLine x p).1 ≤ (f x.1).1 := by
    intro v hv
    have hv' : WithLp.toLp 2 v ∈ (fwdLine x p).toEuclidean :=
      finiteGrassmannian.mem_toEuclidean.mpr hv
    rw [hfwdLine_euc] at hv'
    obtain ⟨w, _, hw⟩ := hv'
    exact finiteGrassmannian.mem_toEuclidean.mp (hw ▸ hTfwd_mem x w)
  let bwdLine (q : ↥((projBundleProj f) ⁻¹' U)) : finiteGrassmannian ℂ 1 (r + 1) :=
    ⟨(q.1.line.toEuclidean.map (T_bwd ⟨q.1.base, q.2⟩).toLinearMap).map
        (WithLp.linearEquiv 2 ℂ (Fin (r + 1) → ℂ)).toLinearMap, by
      rw [LinearEquiv.finrank_map_eq]
      have hInj : LinearMap.ker ((T_bwd ⟨q.1.base, q.2⟩).toLinearMap.domRestrict
          q.1.line.toEuclidean) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro v hv
        exact Subtype.ext (hTbwd_inj ⟨q.1.base, q.2⟩
          (finiteGrassmannian.mem_toEuclidean.mpr
            (q.1.le_fiber (finiteGrassmannian.mem_toEuclidean.mp v.2))) hv)
      have hMap : q.1.line.toEuclidean.map (T_bwd ⟨q.1.base, q.2⟩).toLinearMap =
          LinearMap.range ((T_bwd ⟨q.1.base, q.2⟩).toLinearMap.domRestrict q.1.line.toEuclidean) :=
        (LinearMap.range_domRestrict _ _).symm
      rw [hMap, ← (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp hInj)).finrank_eq,
        finrank_toEuclidean]⟩
  have hbwdLine_euc (q : ↥((projBundleProj f) ⁻¹' U)) :
      (bwdLine q).toEuclidean = q.1.line.toEuclidean.map (T_bwd ⟨q.1.base, q.2⟩).toLinearMap := by
    ext z; simp only [finiteGrassmannian.mem_toEuclidean, bwdLine, Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hzy⟩ ↦ (WithLp.ofLp_injective 2 hzy) ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
  have hContFwd : Continuous (fun p : ↥U × ComplexProjectiveSpace r ↦ fwdLine p.1 p.2) :=
    continuous_mapLine (hTfwd_cont.comp continuous_fst) (eCP.continuous.comp continuous_snd)
      (fun p v _ hv ↦ hTfwd_inj p.1 v hv) (fun p ↦ fwdLine p.1 p.2) (fun p ↦ hfwdLine_euc p.1 p.2)
  have hContBwd : Continuous bwdLine :=
    continuous_mapLine
      (hTbwd_cont.comp (((continuous_projBundle_base f).comp continuous_subtype_val)
        |>.subtype_mk fun q ↦ q.2))
      ((continuous_projBundle_line f).comp continuous_subtype_val)
      (fun (q : ↥((projBundleProj f) ⁻¹' U)) v hv h0 ↦ hTbwd_inj ⟨q.1.base, q.2⟩
        (finiteGrassmannian.mem_toEuclidean.mpr
          (q.1.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hv))) h0) bwdLine hbwdLine_euc
  let tr : LocalTrivOver (projBundleProj f) (TopCat.of (ComplexProjectiveSpace r)) U :=
    ⟨{ toFun := fun q ↦ (⟨q.1.base, q.2⟩, eCP.symm (bwdLine q))
       invFun := fun p ↦ ⟨⟨p.1.1, fwdLine p.1 p.2, hfwdLine_le p.1 p.2⟩, p.1.2⟩
       left_inv := fun q ↦ Subtype.ext <| projBundle.ext rfl <|
         finiteGrassmannian.toEuclidean_injective <| by
           dsimp only
           rw [hfwdLine_euc, Homeomorph.apply_symm_apply, hbwdLine_euc]
           ext z; simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
           constructor
           · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
             rwa [hTfwd_bwd ⟨q.1.base, q.2⟩ (finiteGrassmannian.mem_toEuclidean.mpr
               (q.1.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hw)))]
           · intro hz
             exact ⟨T_bwd ⟨q.1.base, q.2⟩ z, ⟨z, hz, rfl⟩, hTfwd_bwd ⟨q.1.base, q.2⟩
               (finiteGrassmannian.mem_toEuclidean.mpr
                 (q.1.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hz)))⟩
       right_inv := fun ⟨x, p⟩ ↦ Prod.ext rfl <| eCP.injective <| by
         dsimp only
         rw [Homeomorph.apply_symm_apply]
         refine finiteGrassmannian.toEuclidean_injective ?_
         rw [hbwdLine_euc, hfwdLine_euc]
         ext z; simp only [Submodule.mem_map, ContinuousLinearMap.coe_coe]
         constructor
         · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hTbwd_fwd x w]
         · intro hz; exact ⟨T_fwd x z, ⟨z, hz, rfl⟩, hTbwd_fwd x z⟩
       continuous_toFun :=
         (((continuous_projBundle_base f).comp continuous_subtype_val).subtype_mk
           fun q ↦ q.2).prodMk (eCP.symm.continuous.comp hContBwd)
       continuous_invFun := (continuous_projBundle_mk _
         (continuous_subtype_val.comp continuous_fst) hContFwd).subtype_mk _ }, fun _ ↦ rfl⟩
  refine ⟨U, hUopen, hb₀U, tr, fun x ↦ ?_⟩
  simp only [projBundleHyperplane, map_neg]
  congr 1
  have hfi : tr.fiberIncl x = TopCat.ofHom (tr.fiberIncl x).hom := rfl
  rw [hfi, ← firstChernLine_comp]
  exact firstChernLine_eq_of_clm ⟨eCP, eCP.continuous⟩ ((tautLineProj f).comp (tr.fiberIncl x).hom)
    (fun _ ↦ T_fwd x) continuous_const
    (fun p ↦ by
      have hFibEq : ((tautLineProj f).comp (tr.fiberIncl x).hom) p = fwdLine x p := by
        change tautLineProj f (tr.fiberIncl x p) = fwdLine x p
        rw [LocalTrivOver.fiberIncl_apply]; rfl
      rw [hFibEq, hfwdLine_euc]; rfl)
    (fun _ _ _ h0 ↦ hTfwd_inj x _ h0)

/-- Hyperplane power basis family `c_{2j} = x^j` (`0 ≤ j ≤ r`) on `projBundle f`. -/
def projBundleClasses {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) (p : ℕ) (i : cpIdx r p) :
    (TopCat.of (projBundle f)).singularCohomology mZ ℤ mZ p :=
  if h : Even p ∧ p ≤ 2 * r then
    (show 2 * (p / 2) = p by obtain ⟨⟨k, hk⟩, _⟩ := h; omega) ▸
      (TopCat.of (projBundle f)).singularCupPow ℤ (projBundleHyperplane f) (p / 2)
  else PEmpty.elim ((cpIdx_eq_pempty h ▸ i : PEmpty.{1}))

/-- **Projective-Bundle Leray–Hirsch Theorem**: over any compact base `B`, `lerayHirschMap` for
`projBundleProj f` and `projBundleClasses f` is bijective in every degree `n`, and
`(projBundleProj f)^*` is injective on cohomology (`\label{thm:sct-ccc-proj}`). -/
theorem bijective_lerayHirsch_projBundle {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r N : ℕ} (f : C(B, finiteGrassmannian ℂ (r + 1) N)) (n : ℕ) :
    Function.Bijective (lerayHirschMap (k := ℤ) (projBundleProj f) n (projBundleClasses f)) := by
  refine lerayHirschMap_bijective_of_compactSpace (k := ℤ)
    (F := TopCat.of (ComplexProjectiveSpace r))
    (projBundleProj f) n (projBundleClasses f)
    (fun p _ ↦ finite_cpIdx r p) (fun p _ ↦ finite_singularHomology_cp r p) fun b₀ ↦ ?_
  obtain ⟨U, hUopen, hb₀, tr, htr⟩ := projBundle_localTriv f b₀
  refine ⟨U, hUopen, hb₀, tr, fun x p ↦ ?_⟩
  have hfib : (fun i : cpIdx r p ↦
      TopCat.singularCohomologyMap (tr.fiberIncl x) p (projBundleClasses f p i)) =
      (if h : Even p ∧ p ≤ 2 * r then
        fun _ ↦ (show 2 * (p / 2) = p by obtain ⟨⟨k, hk⟩, _⟩ := h; omega) ▸
          (TopCat.of (ComplexProjectiveSpace r)).singularCupPow ℤ
            (-(firstChernLine ⟨ComplexProjectiveSpace.grassmannianHomeomorph r,
              (ComplexProjectiveSpace.grassmannianHomeomorph r).continuous⟩)) (p / 2)
      else fun i ↦ PEmpty.elim ((cpIdx_eq_pempty h ▸ i : PEmpty.{1}))) := funext fun i ↦ by
    dsimp only [projBundleClasses]; split_ifs with h
    · have hcast : ∀ {d : ℕ} (hd : d = p) (v : (TopCat.of (projBundle f)).singularCohomology
          mZ ℤ mZ d),
          TopCat.singularCohomologyMap (tr.fiberIncl x) p (hd ▸ v) =
            hd ▸ TopCat.singularCohomologyMap (tr.fiberIncl x) d v := by
        rintro d rfl v; rfl
      rw [hcast, TopCat.singularCohomologyMap_singularCupPow, htr x]
    · exact PEmpty.elim ((cpIdx_eq_pempty h ▸ i : PEmpty.{1}))
  rw [hfib]; exact cp_basis_of_neg_firstChern r p

/-- Pullback along `projBundleProj f` is injective in every cohomology degree over compact `B`
(`\label{thm:sct-ccc-proj}`). -/
theorem injective_projBundleProj_pullback {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r N : ℕ} (f : C(B, finiteGrassmannian ℂ (r + 1) N)) (n : ℕ) :
    Function.Injective (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
      (projBundleProj f) n) :=
  injective_singularCohomologyMap_of_lerayHirsch (k := ℤ) (projBundleProj f) n
    (projBundleClasses f) (bijective_lerayHirsch_projBundle f n).1
    (cpIdx_eq_punit ⟨Even.zero, Nat.zero_le _⟩ ▸ PUnit.unit)
    (by simp [projBundleClasses, TopCat.singularCupPow_zero])

/-- Pullback along `projBundleProj f` is injective on `EvenSingularCohomologyRing` over compact `B`
(`\label{thm:sct-ccc-proj}`). -/
theorem injective_evenRingMap_projBundleProj {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r N : ℕ} (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    Function.Injective (TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f)) := fun x y h ↦ by
  ext k
  have hk := congrArg (fun a : (TopCat.of (projBundle f)).EvenSingularCohomologyRing ℤ ↦ a k) h
  have hEv (a : (TopCat.of B).EvenSingularCohomologyRing ℤ) :
      TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f) a k =
        TopCat.singularCohomologyMap (projBundleProj f) (2 * k) (a k) := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of j c =>
      rw [TopCat.evenSingularCohomologyRingMap_of]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [DirectSum.of_apply, hjk]
    | add a₁ a₂ ha₁ ha₂ => simp [map_add, DirectSum.add_apply, ha₁, ha₂]
  rw [hEv x, hEv y] at hk
  exact injective_projBundleProj_pullback f (2 * k) hk

/-- **Open-Cover Zero-Product Lemma** in `EvenSingularCohomologyRing X ℤ`: if `U : Fin r → Set X`
is a finite open cover of `X` and `a i ∈ H²(X; ℤ)` vanishes on `U i`, then
`∏ i : Fin r, DirectSum.of _ 1 (a i) = 0` in `X.EvenSingularCohomologyRing ℤ`
(`\label{lem:sct-ccc-open-kill}`). -/
theorem evenRing_prod_eq_zero_of_openCover {X : TopCat.{0}} {r : ℕ}
    (U : Fin r → Set X) (hUopen : ∀ i, IsOpen (U i)) (hUcov : ⋃ i, U i = Set.univ)
    (a : Fin r → X.singularCohomology mZ ℤ mZ 2)
    (ha : ∀ i, TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (U i))) 2
      (a i) = 0) :
    ∏ i : Fin r, DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) 1 (a i) = 0 := by
  have hPure : ∀ (t : ℕ) (g : Fin t → X.singularCohomology mZ ℤ mZ 2) (j : ℕ), j ≠ t →
      (∏ i : Fin t, DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) 1 (g i)) j = 0 := by
    intro t; induction t with
    | zero =>
      intro g j hj
      rw [Finset.univ_eq_empty, Finset.prod_empty, TopCat.evenSingularCohomologyRing_one,
        DirectSum.of_eq_of_ne 0 j _ hj]
    | succ t iht =>
      intro g j hj
      rw [Fin.prod_univ_succ]
      have hP : (∏ i : Fin t,
            DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) 1 (g i.succ)) =
          DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) t
            ((∏ i : Fin t,
              DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) 1 (g i.succ)) t) := by
        ext l; by_cases hlt : l = t
        · subst hlt; simp
        · rw [iht _ l hlt, DirectSum.of_eq_of_ne t l _ hlt]
      rw [hP, TopCat.evenSingularCohomologyRing_of_mul_of,
        DirectSum.of_eq_of_ne (1 + t) j _ (by omega)]
  have hStep : ∀ (m : ℕ) (V : Fin m → Set X) (_ : ∀ i, IsOpen (V i))
      (b : Fin m → X.singularCohomology mZ ℤ mZ 2)
      (_ : ∀ i, TopCat.singularCohomologyMap (TopCat.ofHom (ContinuousMap.subtypeVal (V i))) 2
        (b i) = 0),
      ∃ w : (TopPair.ofSubset (⋃ i, V i)).singularCohomology mZ ℤ mZ (2 * m),
        (TopPair.ofSubset (⋃ i, V i)).singularCohomologyπ mZ ℤ mZ (2 * m) w =
          (∏ i : Fin m, DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) 1 (b i)) m := by
    intro m
    induction m with
    | zero =>
      intro V _ b _
      have hEmp : (⋃ i : Fin 0, V i) = ∅ := by simp
      have _ : IsEmpty (TopPair.ofSubset (⋃ i : Fin 0, V i)).snd := by
        change IsEmpty ↥(⋃ i : Fin 0, V i); rw [hEmp]; infer_instance
      have hIso : IsIso ((TopPair.ofSubset (⋃ i : Fin 0, V i)).singularCohomologyπ mZ ℤ mZ 0) :=
        TopPair.isIso_singularCohomologyπ_of_isEmpty _ mZ ℤ mZ 0
      obtain ⟨w, hw⟩ := ((ConcreteCategory.isIso_iff_bijective
        ((TopPair.ofSubset (⋃ i : Fin 0, V i)).singularCohomologyπ mZ ℤ mZ 0)).1 hIso).2
        (X.singularCohomologyOne ℤ)
      refine ⟨w, hw.trans ?_⟩
      simp [TopCat.evenSingularCohomologyRing_one]
      rfl
    | succ m ih =>
      intro V hVopen b hb
      obtain ⟨w₁, hw₁⟩ := ih (fun i : Fin m ↦ V i.succ) (fun i ↦ hVopen i.succ)
        (fun i ↦ b i.succ) (fun i ↦ hb i.succ)
      have hex := (TopPair.ofSubset (V 0)).singularCohomology_exact_space mZ ℤ mZ 2
      obtain ⟨w₀, hw₀⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex (b 0) (hb 0)
      let W₁ : Set X := ⋃ i : Fin m, V i.succ
      have hW₁open : IsOpen W₁ := isOpen_iUnion fun i ↦ hVopen i.succ
      have hUeq : (⋃ i : Fin (m + 1), V i) = V 0 ∪ W₁ := by
        ext x; simp only [Set.mem_iUnion, Set.mem_union, W₁]
        exact ⟨fun ⟨i, hi⟩ ↦ Fin.cases Or.inl (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi,
          fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩)⟩
      let wCup : (TopPair.ofSubset (V 0 ∪ W₁)).singularCohomology mZ ℤ mZ (2 * (m + 1)) :=
        X.singularRelativeCup ℤ (λ_ mZ).inv (λ_ mZ).hom (V 0) W₁
          ((hVopen 0).preimage continuous_subtype_val) (hW₁open.preimage continuous_subtype_val)
          2 (2 * m) (2 * (m + 1)) (by omega) w₀ w₁
      refine ⟨hUeq.symm ▸ wCup, ?_⟩
      have hpiCast : ∀ {S₁ S₂ : Set X} (hS : S₁ = S₂)
          (z : (TopPair.ofSubset S₁).singularCohomology mZ ℤ mZ (2 * (m + 1))),
          (TopPair.ofSubset S₂).singularCohomologyπ mZ ℤ mZ (2 * (m + 1)) (hS ▸ z) =
            (TopPair.ofSubset S₁).singularCohomologyπ mZ ℤ mZ (2 * (m + 1)) z := by
        rintro S₁ _ rfl z; rfl
      rw [hpiCast hUeq.symm wCup, TopCat.singularCohomologyπ_singularRelativeCup, hw₀, hw₁]
      rw [Fin.prod_univ_succ]
      have hdeg (c : X.EvenSingularCohomologyRing ℤ) (hc : ∀ j ≠ m, c j = 0) :
          (DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) 1 (b 0) * c) (m + 1) =
            X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 2 (2 * m) (2 * (m + 1))
              (by omega) (b 0) (c m) := by
        have hEqc : c = DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) m (c m) := by
          ext j; by_cases hjm : j = m
          · subst hjm; simp
          · rw [hc j hjm, DirectSum.of_eq_of_ne m j _ hjm]
        conv_lhs => rw [hEqc]
        rw [TopCat.evenSingularCohomologyRing_of_mul_of]
        have h1m : 1 + m = m + 1 := Nat.add_comm 1 m
        have hcast : ∀ {d : ℕ} (hd : 1 + m = d)
            (v : X.EvenSingularCohomologyGrade ℤ (1 + m)),
            (DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) (1 + m) v) d = hd ▸ v := by
          rintro d rfl v; simp
        rw [hcast h1m]
        have hcupCast : ∀ {d : ℕ} (hd : 1 + m = d)
            (h1 : 2 * 1 + 2 * m = 2 * (1 + m)) (h2 : 2 + 2 * m = 2 * d),
            (hd ▸ (X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * 1) (2 * m) (2 * (1 + m)) h1
              (b 0) (c m) : X.EvenSingularCohomologyGrade ℤ (1 + m)) :
              X.EvenSingularCohomologyGrade ℤ d) =
              X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 2 (2 * m) (2 * d) h2 (b 0) (c m) := by
          rintro d rfl h1 h2; rfl
        exact hcupCast h1m _ _
      exact (hdeg _ (hPure m (fun i ↦ b i.succ))).symm
  obtain ⟨w, hw⟩ := hStep r U hUopen a ha
  have hDegR : (∏ i : Fin r,
      DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) 1 (a i)) r = 0 := by
    rw [← hw]
    have h0 : (TopPair.ofSubset (⋃ i, U i)).singularCohomologyπ mZ ℤ mZ (2 * r) = 0 := by
      rw [hUcov]; exact TopPair.singularCohomologyπ_ofSubset_univ X (2 * r)
    rw [h0]; rfl
  ext j
  by_cases hj : j = r
  · subst hj; exact hDegR
  · exact hPure r a j hj

/-- **Orthogonal Splitting Specification**: a bundle `f : C(B, Gr_r(ℂ^N))` together with `r`
continuous pairwise-orthogonal line subbundles `L : Fin r → C(B, Gr₁(ℂ^N))` spanning `f`
(`\label{def:sct-ccc-split}`). -/
structure OrthogonalSplitting {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) where
  /-- The `r` continuous line subbundles `L_i : B → Gr₁(ℂ^N)`. -/
  line : Fin r → C(B, finiteGrassmannian ℂ 1 N)
  /-- Each `L_i(b) ⊆ f(b)`. -/
  le : ∀ (i : Fin r) (b : B), (line i b).toEuclidean ≤ (f b).toEuclidean
  /-- Pairwise orthogonality of distinct lines `L_i(b) ⊥ L_j(b)`. -/
  orth : ∀ {i j : Fin r}, i ≠ j → ∀ (b : B),
    (line i b).toEuclidean ≤ (line j b).toEuclideanᗮ

/-- Pullback of an `OrthogonalSplitting` along a continuous map `g : B' → B`. -/
def OrthogonalSplitting.pullback {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {r N : ℕ} {f : C(B, finiteGrassmannian ℂ r N)} (S : OrthogonalSplitting f) (g : C(B', B)) :
    OrthogonalSplitting (f.comp g) where
  line i := (S.line i).comp g
  le i b := S.le i (g b)
  orth hij b := S.orth hij (g b)

/-- In an `OrthogonalSplitting f`, the orthogonal projections onto `L_i(b)` sum to the orthogonal
projection onto `f(b)`. -/
theorem OrthogonalSplitting.sum_starProjection_eq {B : Type} [TopologicalSpace B] {r N : ℕ}
    {f : C(B, finiteGrassmannian ℂ r N)} (S : OrthogonalSplitting f) (b : B) :
    ∑ i : Fin r, (S.line i b).toEuclidean.starProjection = (f b).toEuclidean.starProjection := by
  have hspan : ⨆ i : Fin r, (S.line i b).toEuclidean = (f b).toEuclidean := by
    refine Submodule.eq_of_le_of_finrank_eq (iSup_le fun i ↦ S.le i b) ?_
    have hfinS : ∀ s : Finset (Fin r),
        finrank ℂ ↥(⨆ i ∈ s, (S.line i b).toEuclidean) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha]
        have hinf : (S.line a b).toEuclidean ⊓ (⨆ i ∈ s, (S.line i b).toEuclidean) = ⊥ := by
          rw [Submodule.eq_bot_iff]; intro x ⟨hx1, hx2⟩
          have hle : (⨆ i ∈ s, (S.line i b).toEuclidean) ≤ (S.line a b).toEuclideanᗮ :=
            iSup₂_le fun j hj ↦ S.orth (fun h ↦ ha (by rwa [← h])) b
          have hx : x ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin N))) :=
            (Submodule.inf_orthogonal_eq_bot (S.line a b).toEuclidean) ▸ ⟨hx1, hle hx2⟩
          exact hx
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq
          (S.line a b).toEuclidean (⨆ i ∈ s, (S.line i b).toEuclidean)
        rw [hinf, finrank_bot, add_zero, finrank_toEuclidean, ih] at hdim
        omega
    have hEq : (⨆ i : Fin r, (S.line i b).toEuclidean) =
        ⨆ i ∈ (Finset.univ : Finset (Fin r)), (S.line i b).toEuclidean := by simp
    rw [hEq, hfinS, Finset.card_univ, Fintype.card_fin, finrank_toEuclidean]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [FunLike.coe_sum, Finset.sum_apply]
  symm
  refine starProjection_eq_of_mem_of_orth _ x _ ?_ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ S.le i b (Submodule.starProjection_apply_mem _ x)
  · intro y hy
    rw [← hspan] at hy
    refine Submodule.iSup_induction (fun i ↦ (S.line i b).toEuclidean) (motive := fun y ↦
        inner ℂ y (x - ∑ j : Fin r, (S.line j b).toEuclidean.starProjection x) = 0)
      hy (fun i w hw ↦ ?_) (by simp) (fun y₁ y₂ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single i]
    · rw [inner_starProjection_right_eq hw, sub_self]
    · intro j _ hji
      exact (S.orth hji b (Submodule.starProjection_apply_mem _ x)) w hw
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **Iterated Flag-Bundle Splitting Principle**: for any compact base `B` and rank-`r` bundle
`f : C(B, Gr_r(ℂ^N))`, there exists a compact space `Fl(f)` and a continuous map `p : Fl(f) ⟶ B`
such that `p^*` is injective on `EvenSingularCohomologyRing` (and every degree `H^n(-; ℤ)`) and
`f ∘ p` admits an `OrthogonalSplitting` (`\label{thm:sct-ccc-flag}`). -/
theorem exists_flagBundle_splitting (r : ℕ) :
    ∀ {B : Type} [TopologicalSpace B] [CompactSpace B] {N : ℕ}
      (f : C(B, finiteGrassmannian ℂ r N)),
      ∃ (Fl : Type) (_ : TopologicalSpace Fl) (_ : CompactSpace Fl)
        (p : C(Fl, B)),
        (∀ n, Function.Injective (TopCat.singularCohomologyMap (R := mZ) (k := ℤ) (M := mZ)
          (TopCat.ofHom p) n)) ∧
        Function.Injective (TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom p)) ∧
        Nonempty (OrthogonalSplitting (f.comp p)) := by
  induction r with
  | zero =>
    intro B _ _ N f
    refine ⟨B, inferInstance, inferInstance, ContinuousMap.id B,
      fun n ↦ by rw [show TopCat.ofHom (ContinuousMap.id B) = 𝟙 _ from rfl,
        TopCat.singularCohomologyMap_id]; exact Function.injective_id,
      by rw [show TopCat.ofHom (ContinuousMap.id B) = 𝟙 _ from rfl,
        TopCat.evenSingularCohomologyRingMap_id]; exact Function.injective_id,
      ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun {i} _ ↦ Fin.elim0 i⟩⟩⟩
  | succ r ih =>
    intro B _ _ N f
    obtain ⟨Fl, _, _, p₂, hInj₂, hEven₂, ⟨S₂⟩⟩ := ih (quotBundleMap f)
    let p₁ : C(projBundle f, B) := (projBundleProj f).hom
    refine ⟨Fl, inferInstance, inferInstance, p₁.comp p₂, fun n ↦ ?_, ?_, ⟨?_⟩⟩
    · have h : TopCat.ofHom (p₁.comp p₂) = TopCat.ofHom p₂ ≫ projBundleProj f := rfl
      rw [h, TopCat.singularCohomologyMap_comp]
      exact (hInj₂ n).comp (injective_projBundleProj_pullback f n)
    · have h : TopCat.ofHom (p₁.comp p₂) = TopCat.ofHom p₂ ≫ projBundleProj f := rfl
      rw [h, TopCat.evenSingularCohomologyRingMap_comp]
      exact hEven₂.comp (injective_evenRingMap_projBundleProj f)
    · refine ⟨Fin.cons ((tautLineProj f).comp p₂) S₂.line, fun i x ↦ ?_, fun {i j} hij x ↦ ?_⟩
      · refine Fin.cases ?_ (fun i' ↦ ?_) i
        · exact fun v hv ↦ finiteGrassmannian.mem_toEuclidean.mpr
            ((p₂ x).le_fiber (finiteGrassmannian.mem_toEuclidean.mp hv))
        · have hle := S₂.le i' x
          have hq : (quotBundleMap f (p₂ x)).toEuclidean ≤ (f (p₁ (p₂ x))).toEuclidean := by
            intro v hv
            have hv' : WithLp.ofLp v ∈ (quotBundleMap f (p₂ x)).1 :=
              finiteGrassmannian.mem_toEuclidean.mp hv
            obtain ⟨y, ⟨hyV, _⟩, hvy⟩ := hv'
            exact (WithLp.ofLp_injective 2 hvy) ▸ hyV
          exact hle.trans hq
      · have hqOrth (q : projBundle f) :
            (quotBundleMap f q).toEuclidean ≤ (tautLineProj f q).toEuclideanᗮ := by
          intro v hv
          have hv' : WithLp.ofLp v ∈ (quotBundleMap f q).1 :=
            finiteGrassmannian.mem_toEuclidean.mp hv
          obtain ⟨y, ⟨_, hyO⟩, hvy⟩ := hv'
          exact (WithLp.ofLp_injective 2 hvy) ▸ hyO
        revert hij
        refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
        · exact absurd rfl hij
        · intro v hv w hw
          have hw' : w ∈ (tautLineProj f (p₂ x)).toEuclideanᗮ := hqOrth (p₂ x) (S₂.le j' x hw)
          exact (inner_eq_zero_symm.mp (hw' v hv))
        · exact (S₂.le i' x).trans (hqOrth (p₂ x))
        · exact S₂.orth (fun h ↦ hij (congrArg Fin.succ h)) x

end ProjectiveAndFlagBundles

/-! ### 4. Grothendieck Chern Classes, Splitting Principle, and Sum/Tensor/Exterior Formulas -/

section GrothendieckChernClasses

attribute [local instance high] ModuleCat.hasColimitsOfShape

private lemma directSum_finset_sum_apply {ι : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] {α : Type*} (s : Finset α) (g : α → ⨁ i, β i) (j : ι) :
    (∑ a ∈ s, g a) j = ∑ a ∈ s, g a j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Homogeneous degree-`k` element `DirectSum.of _ k a` in `EvenSingularCohomologyRing`. -/
abbrev evenHomog {X : TopCat.{0}} (k : ℕ) (a : X.singularCohomology mZ ℤ mZ (2 * k)) :
    X.EvenSingularCohomologyRing ℤ :=
  DirectSum.of (TopCat.EvenSingularCohomologyGrade X ℤ) k a

@[simp] theorem evenHomog_zero {X : TopCat.{0}} (k : ℕ) :
    evenHomog k (0 : X.singularCohomology mZ ℤ mZ (2 * k)) = 0 :=
  map_zero _

@[simp] theorem evenHomog_zero_one (X : TopCat.{0}) :
    evenHomog 0 (X.singularCohomologyOne ℤ) = 1 :=
  (TopCat.evenSingularCohomologyRing_one X ℤ).symm

theorem evenHomog_apply_same {X : TopCat.{0}} (k : ℕ)
    (a : X.singularCohomology mZ ℤ mZ (2 * k)) : evenHomog k a k = a := by
  rw [evenHomog, DirectSum.of_eq_same]

theorem evenHomog_apply_of_ne {X : TopCat.{0}} {k j : ℕ} (h : k ≠ j)
    (a : X.singularCohomology mZ ℤ mZ (2 * k)) : evenHomog k a j = 0 := by
  exact DirectSum.of_eq_of_ne (β := TopCat.EvenSingularCohomologyGrade X ℤ) k j a h.symm

theorem evenHomog_add {X : TopCat.{0}} (k : ℕ)
    (a b : X.singularCohomology mZ ℤ mZ (2 * k)) :
    evenHomog k (a + b) = evenHomog k a + evenHomog k b :=
  map_add _ a b

theorem evenHomog_sub {X : TopCat.{0}} (k : ℕ)
    (a b : X.singularCohomology mZ ℤ mZ (2 * k)) :
    evenHomog k (a - b) = evenHomog k a - evenHomog k b :=
  map_sub _ a b

theorem evenHomog_neg {X : TopCat.{0}} (k : ℕ)
    (a : X.singularCohomology mZ ℤ mZ (2 * k)) :
    evenHomog k (-a) = -evenHomog k a :=
  map_neg _ a

theorem evenHomog_zsmul {X : TopCat.{0}} (k : ℕ) (c : ℤ)
    (a : X.singularCohomology mZ ℤ mZ (2 * k)) :
    evenHomog k (c • a) = c • evenHomog k a :=
  map_zsmul _ c a

theorem evenHomog_sum {X : TopCat.{0}} {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → X.singularCohomology mZ ℤ mZ (2 * k)) :
    evenHomog k (∑ i ∈ s, f i) = ∑ i ∈ s, evenHomog k (f i) :=
  map_sum _ f s

theorem evenHomog_mul {X : TopCat.{0}} (i j : ℕ)
    (a : X.singularCohomology mZ ℤ mZ (2 * i))
    (b : X.singularCohomology mZ ℤ mZ (2 * j)) :
    evenHomog i a * evenHomog j b =
      evenHomog (i + j)
        (X.singularCup ℤ (λ_ (𝟙_ (ModuleCat ℤ))).inv (λ_ (𝟙_ (ModuleCat ℤ))).hom
          (2 * i) (2 * j) (2 * (i + j)) (by omega) a b) :=
  TopCat.evenSingularCohomologyRing_of_mul_of X ℤ i j a b

theorem evenSingularCohomologyRingMap_evenHomog {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ)
    (a : Y.singularCohomology mZ ℤ mZ (2 * k)) :
    TopCat.evenSingularCohomologyRingMap ℤ f (evenHomog k a) =
      evenHomog k (TopCat.singularCohomologyMap f (2 * k) a) :=
  TopCat.evenSingularCohomologyRingMap_of ℤ f k a

/-- Relation between `singularCupPow ℤ x k` and `(evenHomog 1 x) ^ k` in
`EvenSingularCohomologyRing`. -/
theorem evenHomog_one_pow {X : TopCat.{0}} (x : X.singularCohomology mZ ℤ mZ 2) (k : ℕ) :
    (evenHomog 1 x) ^ k = evenHomog k (X.singularCupPow ℤ x k) := by
  induction k with
  | zero =>
    rw [pow_zero, TopCat.singularCupPow_zero]; rfl
  | succ k ih =>
    rw [pow_succ', ih, evenHomog, evenHomog, TopCat.evenSingularCohomologyRing_of_mul_of,
      TopCat.singularCupPow_succ]
    refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.add_comm 1 k) ?_)
    have hcast : ∀ {n₁ n₂ : ℕ} (h1 : 2 * 1 + 2 * k = n₁) (h2 : 2 + 2 * k = n₂) (hn : n₁ = n₂),
        HEq (X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom (2 * 1) (2 * k) n₁ h1 x
              (X.singularCupPow ℤ x k))
            (X.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom 2 (2 * k) n₂ h2 x
              (X.singularCupPow ℤ x k)) := by
      rintro n₁ _ h1 h2 rfl; rfl
    exact hcast _ _ (by omega)

/-- Extracting the Grothendieck Chern class tuple from `bijective_lerayHirsch_projBundle` over a
compact base `B`. -/
private def grothendieckCoeffs {B : Type} [TopologicalSpace B] [CompactSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    LHSource ℤ (TopCat.of B) (cpIdx r) (2 * (r + 1)) :=
  (bijective_lerayHirsch_projBundle f (2 * (r + 1))).2
    (-((TopCat.of (projBundle f)).singularCupPow ℤ (projBundleHyperplane f) (r + 1))) |>.choose

private lemma grothendieckCoeffs_spec {B : Type} [TopologicalSpace B] [CompactSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    lerayHirschMap (k := ℤ) (projBundleProj f) (2 * (r + 1)) (projBundleClasses f)
      (grothendieckCoeffs f) =
      -((TopCat.of (projBundle f)).singularCupPow ℤ (projBundleHyperplane f) (r + 1)) :=
  ((bijective_lerayHirsch_projBundle f (2 * (r + 1))).2 _).choose_spec

/-- Canonical `LHIdx (cpIdx r) (2 * (r + 1))` index for weight `k = i.1 + 1` (`i : Fin (r + 1)`). -/
private abbrev grothIdx (r : ℕ) (i : Fin (r + 1)) : LHIdx (cpIdx r) (2 * (r + 1)) :=
  ⟨⟨(2 * (r - i.1), 2 * (i.1 + 1)), by have := i.isLt; omega⟩,
    (show cpIdx r (2 * (r - i.1)) = PUnit.{1} by
      exact cpIdx_eq_punit ⟨even_two_mul _, by omega⟩) ▸ PUnit.unit⟩

/-- Expanding `lerayHirschMap` for `projBundleClasses f` in degree `2 * (r + 1)` into an explicit
sum in `EvenSingularCohomologyRing (projBundle f) ℤ`. -/
private lemma evenHomog_lerayHirsch_projBundle {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N))
    (a : LHSource ℤ (TopCat.of B) (cpIdx r) (2 * (r + 1))) :
    evenHomog (r + 1) (lerayHirschMap (k := ℤ) (projBundleProj f) (2 * (r + 1))
        (projBundleClasses f) a) =
      ∑ i : Fin (r + 1),
        TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f)
          (evenHomog (i.1 + 1) (a (grothIdx r i))) *
          (evenHomog 1 (projBundleHyperplane f)) ^ (r - i.1) := by
  classical
  let E := TopCat.of (projBundle f)
  let x := projBundleHyperplane f
  have hemb_inj : Function.Injective (grothIdx r) := fun i j h ↦ Fin.ext <| by
    have := congrArg (fun z : LHIdx (cpIdx r) (2 * (r + 1)) ↦ z.1.1.2) h
    dsimp only [grothIdx] at this; omega
  have hsupp : a.support ⊆ Finset.univ.image (grothIdx r) := fun j _ ↦ by
    rcases j with ⟨⟨⟨p, q⟩, hpq⟩, u⟩
    by_cases hp : Even p ∧ p ≤ 2 * r
    · have hp2 : p = 2 * (p / 2) := by obtain ⟨⟨t, ht⟩, _⟩ := hp; omega
      have hlt : r - p / 2 < r + 1 := by omega
      let i : Fin (r + 1) := ⟨r - p / 2, hlt⟩
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
      refine Sigma.ext (Subtype.ext (Prod.ext (by dsimp [grothIdx, i]; omega)
        (by dsimp [grothIdx, i]; omega))) ?_
      have hSub : Subsingleton (cpIdx r p) :=
        (cpIdx_eq_punit hp) ▸ inferInstance
      have hHeq : ∀ {a₁ a₂ : {pq : ℕ × ℕ // pq.1 + pq.2 = 2 * (r + 1)}} (ha : a₁ = a₂)
          (u₁ : cpIdx r a₁.1.1) (u₂ : cpIdx r a₂.1.1) [Subsingleton (cpIdx r a₂.1.1)],
          HEq u₁ u₂ := by rintro a₁ _ rfl u₁ u₂ _; exact heq_of_eq (Subsingleton.elim _ _)
      exact hHeq (Subtype.ext (Prod.ext (by dsimp [grothIdx, i]; omega)
        (by dsimp [grothIdx, i]; omega))) _ u
    · exfalso; exact PEmpty.elim ((cpIdx_eq_pempty hp ▸ u : PEmpty.{1}))
  conv_lhs => rw [← DirectSum.sum_support_of a]
  rw [map_sum, evenHomog, map_sum,
    Finset.sum_subset hsupp (fun j _ hj ↦ by
      rw [DFinsupp.notMem_support_iff.mp hj, map_zero, map_zero, map_zero]),
    Finset.sum_image (fun i _ j _ h ↦ hemb_inj h)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change DirectSum.of ((TopCat.of (projBundle f)).EvenSingularCohomologyGrade ℤ) (r + 1)
      (lerayHirschMap (k := ℤ) (projBundleProj f) (2 * (r + 1)) (projBundleClasses f)
        (DirectSum.lof ℤ (LHIdx (cpIdx r) (2 * (r + 1))) _ (grothIdx r i) (a (grothIdx r i)))) = _
  rw [lerayHirschMap_lof, TopCat.evenSingularCohomologyRingMap_of,
    evenHomog_one_pow, evenHomog, TopCat.evenSingularCohomologyRing_of_mul_of]
  have hcEq : projBundleClasses f (2 * (r - i.1)) (grothIdx r i).2 =
      E.singularCupPow ℤ x (r - i.1) := by
    have h2 : Even (2 * (r - i.1)) ∧ 2 * (r - i.1) ≤ 2 * r :=
      ⟨even_two_mul _, by have := i.isLt; omega⟩
    simp only [projBundleClasses, h2, and_self, ↓reduceDIte]
    have hdiv : 2 * (r - i.1) / 2 = r - i.1 := Nat.mul_div_right _ (by omega)
    have hEq : ∀ {d : ℕ} (hd : d = r - i.1) (h2d : 2 * d = 2 * (r - i.1)),
        (h2d ▸ E.singularCupPow ℤ x d : E.singularCohomology mZ ℤ mZ (2 * (r - i.1))) =
          E.singularCupPow ℤ x (r - i.1) := by rintro d rfl _; rfl
    exact hEq hdiv _
  rw [hcEq]
  have h1 : (i.1 + 1) + (r - i.1) = r + 1 := by have := i.isLt; omega
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext h1.symm ?_)
  have hcup : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
      (h1 : 2 * (i.1 + 1) + 2 * (r - i.1) = m₁) (h2 : 2 * (i.1 + 1) + 2 * (r - i.1) = m₂)
      (u : E.singularCohomology mZ ℤ mZ (2 * (i.1 + 1)))
      (v : E.singularCohomology mZ ℤ mZ (2 * (r - i.1))),
      HEq (E.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom _ _ m₁ h1 u v)
          (E.singularCup ℤ (λ_ mZ).inv (λ_ mZ).hom _ _ m₂ h2 u v) := by
    rintro m₁ _ rfl _ _ u v; rfl
  exact hcup (by have := i.isLt; omega) _ _ _ _

/-- **Universal Integral Chern Classes** `univChernClass r N k ∈ H^{2k}(Gr_r(ℂ^N); ℤ)` defined via
Grothendieck's projective-bundle relation (`\label{def:sct-ccc-chern}`). -/
def univChernClass (r N k : ℕ) :
    (TopCat.of (finiteGrassmannian ℂ r N)).singularCohomology mZ ℤ mZ (2 * k) :=
  match r, k with
  | r', 0 => (TopCat.of (finiteGrassmannian ℂ r' N)).singularCohomologyOne ℤ
  | 0, _ + 1 => 0
  | r' + 1, k' + 1 =>
    if hk : k' < r' + 1 then
      grothendieckCoeffs (ContinuousMap.id (finiteGrassmannian ℂ (r' + 1) N))
        (grothIdx r' ⟨k', hk⟩)
    else 0

/-- **Chern Class** `c_k(f) ∈ H^{2k}(B; ℤ)` of any continuous classifying map
`f : C(B, Gr_r(ℂ^N))` over an arbitrary topological space `B` (`\label{def:sct-ccc-chern}`). -/
def chernClass {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) (k : ℕ) :
    (TopCat.of B).singularCohomology mZ ℤ mZ (2 * k) :=
  TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * k) (univChernClass r N k)

/-- **Total Chern Class** `c(f) = ∑_{k=0}^r c_k(f)` in `EvenSingularCohomologyRing B ℤ`
(`\label{def:sct-ccc-chern}`). -/
def totalChernClass {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) :
    (TopCat.of B).EvenSingularCohomologyRing ℤ :=
  ∑ k ∈ Finset.range (r + 1), evenHomog k (chernClass f k)

@[simp] theorem chernClass_zero {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) :
    chernClass f 0 = (TopCat.of B).singularCohomologyOne ℤ := by
  simp only [chernClass, univChernClass]
  change TopCat.singularCohomologyMap (TopCat.ofHom f) 0 _ = _
  rw [TopCat.singularCohomologyMap_singularCohomologyOne]

@[simp] theorem chernClass_of_gt {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) {k : ℕ} (hk : r < k) : chernClass f k = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases r with
    | zero => simp [chernClass, univChernClass]
    | succ r' =>
      have hnot : ¬ k' < r' + 1 := by omega
      simp [chernClass, univChernClass, hnot]

@[simp] theorem chernClass_id (r N k : ℕ) :
    chernClass (ContinuousMap.id (finiteGrassmannian ℂ r N)) k = univChernClass r N k := by
  rw [chernClass, show TopCat.ofHom (ContinuousMap.id (finiteGrassmannian ℂ r N)) = 𝟙 _ from rfl,
    TopCat.singularCohomologyMap_id, ModuleCat.id_apply]

@[simp] theorem univChernClass_of_gt {r N k : ℕ} (hk : r < k) : univChernClass r N k = 0 := by
  rw [← chernClass_id]; exact chernClass_of_gt _ hk

theorem chernClass_eq_pullback {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) (k : ℕ) :
    chernClass f k = TopCat.singularCohomologyMap (TopCat.ofHom f) (2 * k) (univChernClass r N k) :=
  by unfold chernClass; rfl

/-- Naturality of `chernClass` under pullback along ANY continuous map `g : B' → B`
(`\label{thm:sct-pfs-chern}`). -/
@[simp] theorem chernClass_comp {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {r N : ℕ} (f : C(B, finiteGrassmannian ℂ r N)) (g : C(B', B)) (k : ℕ) :
    chernClass (f.comp g) k =
      TopCat.singularCohomologyMap (TopCat.ofHom g) (2 * k) (chernClass f k) := by
  simp only [chernClass]
  have h : TopCat.ofHom (f.comp g) = TopCat.ofHom g ≫ TopCat.ofHom f := rfl
  rw [h, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- Naturality of `totalChernClass` under pullback (`\label{thm:sct-pfs-chern}`). -/
@[simp] theorem totalChernClass_comp {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    {r N : ℕ} (f : C(B, finiteGrassmannian ℂ r N)) (g : C(B', B)) :
    totalChernClass (f.comp g) =
      TopCat.evenSingularCohomologyRingMap ℤ (TopCat.ofHom g) (totalChernClass f) := by
  simp only [totalChernClass, map_sum, evenHomog, TopCat.evenSingularCohomologyRingMap_of,
    chernClass_comp]
  rfl

/-- Degree-`k` component of `totalChernClass f` equals `chernClass f k`. -/
@[simp] theorem totalChernClass_apply {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ r N)) (k : ℕ) :
    totalChernClass f k = chernClass f k := by
  simp only [totalChernClass, directSum_finset_sum_apply]
  by_cases hk : k < r + 1
  · rw [Finset.sum_eq_single k]
    · exact DirectSum.of_eq_same _ _
    · intro j _ hjk; exact DirectSum.of_eq_of_ne j k _ hjk.symm
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [chernClass_of_gt f (by omega)]
    exact Finset.sum_eq_zero fun j hj ↦ DirectSum.of_eq_of_ne j k _ (by
      have := Finset.mem_range.mp hj; omega)

private lemma sum_Icc_one_eq_sum_fin {M : Type*} [AddCommMonoid M] (r : ℕ) (g : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (r + 1), g k = ∑ i : Fin (r + 1), g (i.1 + 1) := by
  let e : Fin (r + 1) ≃ {k : ℕ // k ∈ Finset.Icc 1 (r + 1)} :=
    { toFun := fun i ↦ ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, by have := i.isLt; omega⟩⟩
      invFun := fun k ↦ ⟨k.1 - 1, by have := Finset.mem_Icc.mp k.2; omega⟩
      left_inv := fun i ↦ Fin.ext (by simp)
      right_inv := fun k ↦ Subtype.ext (by have := Finset.mem_Icc.mp k.2; dsimp; omega) }
  rw [← Finset.sum_coe_sort (Finset.Icc 1 (r + 1)), ← Equiv.sum_comp e]; rfl

/-- **Grothendieck Defining Relation** on `projBundle f`:
`x^{r+1} + ∑_{k=1}^{r+1} π^*(c_k(f)) * x^{r+1-k} = 0` in `EvenSingularCohomologyRing`
(`\label{thm:sct-pfs-chern}`). -/
theorem grothendieck_relation {B : Type} [TopologicalSpace B] {r N : ℕ}
    (f : C(B, finiteGrassmannian ℂ (r + 1) N)) :
    (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1) +
      ∑ k ∈ Finset.Icc 1 (r + 1),
        TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f)
          (evenHomog k (chernClass f k)) *
          (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1 - k) = 0 := by
  let idG := ContinuousMap.id (finiteGrassmannian ℂ (r + 1) N)
  have hUniv : (evenHomog 1 (projBundleHyperplane idG)) ^ (r + 1) +
      ∑ k ∈ Finset.Icc 1 (r + 1),
        TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj idG)
          (evenHomog k (univChernClass (r + 1) N k)) *
          (evenHomog 1 (projBundleHyperplane idG)) ^ (r + 1 - k) = 0 := by
    have hsp := (evenHomog_lerayHirsch_projBundle idG (grothendieckCoeffs idG)).symm.trans
      (congrArg (evenHomog (r + 1)) (grothendieckCoeffs_spec idG))
    have hneg : evenHomog (r + 1)
          (-((TopCat.of (projBundle idG)).singularCupPow ℤ (projBundleHyperplane idG) (r + 1))) =
        -((evenHomog 1 (projBundleHyperplane idG)) ^ (r + 1)) := by
      rw [evenHomog_one_pow]; exact map_neg (DirectSum.of _ (r + 1)) _
    rw [hneg] at hsp
    rw [sum_Icc_one_eq_sum_fin]
    have hEqSum : ∑ i : Fin (r + 1),
        TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj idG)
          (evenHomog (i.1 + 1) (univChernClass (r + 1) N (i.1 + 1))) *
          (evenHomog 1 (projBundleHyperplane idG)) ^ (r + 1 - (i.1 + 1)) =
        ∑ i : Fin (r + 1),
          TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj idG)
            (evenHomog (i.1 + 1) (grothendieckCoeffs idG (grothIdx r i))) *
            (evenHomog 1 (projBundleHyperplane idG)) ^ (r - i.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [univChernClass, i.isLt, idG]
    rw [hEqSum, hsp, add_neg_cancel]
  let fTilde : TopCat.of (projBundle f) ⟶ TopCat.of (projBundle idG) :=
    TopCat.ofHom ⟨fun p ↦ ⟨f p.base, p.line, p.le_fiber⟩,
      continuous_projBundle_mk _ (f.continuous.comp (continuous_projBundle_base f))
        (continuous_projBundle_line f)⟩
  have hsq : fTilde ≫ projBundleProj idG = projBundleProj f ≫ TopCat.ofHom f :=
    TopCat.ext fun _ ↦ rfl
  have hhyp : TopCat.singularCohomologyMap fTilde (2 * 1) (projBundleHyperplane idG) =
      projBundleHyperplane f := by
    simp only [projBundleHyperplane, map_neg]
    congr 1; rw [← firstChernLine_comp]
    exact congrArg firstChernLine (ContinuousMap.ext fun _ ↦ rfl)
  have hhypRing : TopCat.evenSingularCohomologyRingMap ℤ fTilde
      (evenHomog 1 (projBundleHyperplane idG)) = evenHomog 1 (projBundleHyperplane f) := by
    rw [evenHomog, TopCat.evenSingularCohomologyRingMap_of]
    exact congrArg (DirectSum.of ((TopCat.of (projBundle f)).EvenSingularCohomologyGrade ℤ) 1) hhyp
  have hpull := congrArg (TopCat.evenSingularCohomologyRingMap ℤ fTilde) hUniv
  rw [map_zero, map_add, map_pow, hhypRing, map_sum] at hpull
  refine Eq.trans ?_ hpull
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, hhypRing, ← AlgHom.comp_apply,
    ← TopCat.evenSingularCohomologyRingMap_comp, hsq, TopCat.evenSingularCohomologyRingMap_comp,
    AlgHom.comp_apply]
  congr 2
  rw [evenHomog, TopCat.evenSingularCohomologyRingMap_of]; rfl

/-- **Uniqueness of Grothendieck Chern Classes** over a compact base `B`: any classes
`d k ∈ H^{2k}(B; ℤ)` (`1 ≤ k ≤ r + 1`) satisfying Grothendieck's relation equal `chernClass f k`
(`\label{thm:sct-pfs-chern}`). -/
theorem chernClass_eq_of_grothendieck_relation {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r N : ℕ} (f : C(B, finiteGrassmannian ℂ (r + 1) N))
    (d : ∀ k : ℕ, (TopCat.of B).singularCohomology mZ ℤ mZ (2 * k))
    (hrel : (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1) +
      ∑ k ∈ Finset.Icc 1 (r + 1),
        TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f) (evenHomog k (d k)) *
          (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1 - k) = 0) :
    ∀ k, 1 ≤ k → k ≤ r + 1 → d k = chernClass f k := by
  let aOf (g : ∀ k, (TopCat.of B).singularCohomology mZ ℤ mZ (2 * k)) :
      LHSource ℤ (TopCat.of B) (cpIdx r) (2 * (r + 1)) :=
    ∑ i : Fin (r + 1),
      DirectSum.of (fun j : LHIdx (cpIdx r) (2 * (r + 1)) ↦
        (TopCat.of B).singularCohomology mZ ℤ mZ j.1.1.2)
        (grothIdx r i) (g (i.1 + 1))
  have haOf_apply (g : ∀ k, (TopCat.of B).singularCohomology mZ ℤ mZ (2 * k)) (i : Fin (r + 1)) :
      aOf g (grothIdx r i) = g (i.1 + 1) := by
    simp only [aOf, directSum_finset_sum_apply]
    rw [Finset.sum_eq_single i]
    · exact DirectSum.of_eq_same _ _
    · intro l _ hli
      have hne : grothIdx r l ≠ grothIdx r i := fun h ↦ hli <| Fin.ext <| by
        have := congrArg (fun z : LHIdx (cpIdx r) (2 * (r + 1)) ↦ z.1.1.2) h
        dsimp only [grothIdx] at this; omega
      exact DirectSum.of_eq_of_ne (grothIdx r l) (grothIdx r i) _ hne.symm
    · intro h; exact absurd (Finset.mem_univ i) h
  have hLH_eq (g : ∀ k, (TopCat.of B).singularCohomology mZ ℤ mZ (2 * k))
      (hg : (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1) +
        ∑ k ∈ Finset.Icc 1 (r + 1),
          TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f) (evenHomog k (g k)) *
            (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1 - k) = 0) :
      lerayHirschMap (k := ℤ) (projBundleProj f) (2 * (r + 1)) (projBundleClasses f) (aOf g) =
        -((TopCat.of (projBundle f)).singularCupPow ℤ (projBundleHyperplane f) (r + 1)) := by
    have h1 := evenHomog_lerayHirsch_projBundle f (aOf g)
    have hsum : ∑ i : Fin (r + 1),
        TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f)
          (evenHomog (i.1 + 1) (aOf g (grothIdx r i))) *
          (evenHomog 1 (projBundleHyperplane f)) ^ (r - i.1) =
        ∑ k ∈ Finset.Icc 1 (r + 1),
          TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f) (evenHomog k (g k)) *
            (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1 - k) := by
      rw [sum_Icc_one_eq_sum_fin]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [haOf_apply g i, Nat.succ_sub_succ_eq_sub]
    rw [hsum] at h1
    have hneg : ∑ k ∈ Finset.Icc 1 (r + 1),
        TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f) (evenHomog k (g k)) *
          (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1 - k) =
        -((evenHomog 1 (projBundleHyperplane f)) ^ (r + 1)) := eq_neg_of_add_eq_zero_right hg
    rw [hneg, evenHomog_one_pow] at h1
    have hcomp := congrArg (fun w : (TopCat.of (projBundle f)).EvenSingularCohomologyRing ℤ ↦
      w (r + 1)) h1
    change (DirectSum.of ((TopCat.of (projBundle f)).EvenSingularCohomologyGrade ℤ) (r + 1) _)
        (r + 1) =
      -((DirectSum.of ((TopCat.of (projBundle f)).EvenSingularCohomologyGrade ℤ) (r + 1) _)
        (r + 1)) at hcomp
    simpa only [DirectSum.of_eq_same] using hcomp
  have hEq : aOf d = aOf (chernClass f) :=
    (bijective_lerayHirsch_projBundle f (2 * (r + 1))).1
      ((hLH_eq d hrel).trans (hLH_eq (chernClass f) (grothendieck_relation f)).symm)
  intro k hk1 hkr
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hlt : k' < r + 1 := by omega
  have := DFunLike.congr_fun hEq (grothIdx r ⟨k', hlt⟩)
  rwa [haOf_apply d ⟨k', hlt⟩, haOf_apply (chernClass f) ⟨k', hlt⟩] at this

/-- **Fiberwise Isomorphism Invariance of `chernClass`** over any compact base `B`: if `f` and `g`
have continuously complex-linearly isomorphic tautological bundles over `id_B`, then
`chernClass f k = chernClass g k` (`\label{thm:sct-pfs-chern}`). -/
theorem chernClass_eq_of_fiberwise {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r N₁ N₂ : ℕ} (f : C(B, finiteGrassmannian ℂ r N₁)) (g : C(B, finiteGrassmannian ℂ r N₂))
    (φ : ∀ b : B, Tautological ℂ r N₁ (f b) ≃L[ℂ] Tautological ℂ r N₂ (g b))
    (hφ : Continuous fun v : TotalSpace (Fin r → ℂ) ((⇑f) *ᵖ (Tautological ℂ r N₁)) ↦
      TotalSpace.mk' (Fin r → ℂ) (E := (⇑g) *ᵖ (Tautological ℂ r N₂)) v.proj (φ v.proj v.2))
    (k : ℕ) : chernClass f k = chernClass g k := by
  cases r with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ r =>
    by_cases hk0 : k = 0
    · subst hk0; simp
    by_cases hkr : k ≤ r + 1
    · -- Extend `φ b` to `T b : ℂ^{N₁} →L[ℂ] ℂ^{N₂}` via `φ b ∘ P_{f b}`.
      let T (b : B) : EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
        ((g b).toEuclidean.starProjection.range).subtypeL.comp
          ((φ b : _ →L[ℂ] _).comp (f b).toEuclidean.starProjection.rangeRestrict)
      have hTcont : Continuous T := by
        -- Continuity of `T` follows from continuity of `b ↦ T b (e_i)` for each basis vector `e_i`.
        let eB := EuclideanSpace.basisFun (Fin N₁) ℂ
        let pGr1 : finiteGrassmannian ℂ (r + 1) N₁ →
            EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₁) :=
          fun V ↦ V.toEuclidean.starProjection
        let pGr2 : finiteGrassmannian ℂ (r + 1) N₂ →
            EuclideanSpace ℂ (Fin N₂) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
          fun V ↦ V.toEuclidean.starProjection
        have hcol (i : Fin N₁) : Continuous (fun b : B ↦ T b (eB i)) := by
          let sec : C(B, TotalSpace (Fin (r + 1) → ℂ) ((⇑f) *ᵖ (Tautological ℂ (r + 1) N₁))) :=
            ⟨fun b ↦ TotalSpace.mk' (Fin (r + 1) → ℂ) b
                ((f b).toEuclidean.starProjection.rangeRestrict (eB i)), by
              rw [(inducing_pullbackTotalSpaceEmbedding (B := _) (F := Fin (r + 1) → ℂ)
                (E := Tautological ℂ (r + 1) N₁) (⇑f)).continuous_iff, continuous_prodMk]
              refine ⟨continuous_id, ?_⟩
              rw [(isEmbedding_totalSpace_range (Fin (r + 1) → ℂ) pGr1).continuous_iff]
              exact f.continuous.prodMk
                (((finiteGrassmannian.continuous_starProjection_toEuclidean (𝕜 := ℂ)).comp
                  f.continuous).clm_apply continuous_const)⟩
          have h1 := (isEmbedding_totalSpace_range (Fin (r + 1) → ℂ) pGr2).continuous.comp
            ((Pullback.continuous_lift (Fin (r + 1) → ℂ) (Tautological ℂ (r + 1) N₂) (⇑g)).comp
              (hφ.comp sec.continuous))
          exact continuous_snd.comp h1
        have hsum (b : B) : T b = ∑ i : Fin N₁, ContinuousLinearMap.smulRightL ℂ
            (EuclideanSpace ℂ (Fin N₁)) (EuclideanSpace ℂ (Fin N₂))
            (innerSL ℂ (eB i)) (T b (eB i)) := by
          refine ContinuousLinearMap.ext fun x ↦ ?_
          rw [FunLike.coe_sum, Finset.sum_apply]
          conv_lhs => rw [← eB.sum_repr' x]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change T b (inner ℂ (eB i) x • eB i) = inner ℂ (eB i) x • T b (eB i)
          exact map_smul (T b) _ _
        have hSumCont : Continuous (fun b : B ↦ ∑ i : Fin N₁,
            ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin N₁))
              (EuclideanSpace ℂ (Fin N₂)) (innerSL ℂ (eB i)) (T b (eB i))) := by
          let term (i : Fin N₁) (b : B) :
              EuclideanSpace ℂ (Fin N₁) →L[ℂ] EuclideanSpace ℂ (Fin N₂) :=
            ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin N₁))
              (EuclideanSpace ℂ (Fin N₂)) (innerSL ℂ (eB i)) (T b (eB i))
          have hterm (i : Fin N₁) : Continuous (term i) :=
            (ContinuousLinearMap.smulRightL ℂ (EuclideanSpace ℂ (Fin N₁))
              (EuclideanSpace ℂ (Fin N₂)) (innerSL ℂ (eB i))).continuous.comp (hcol i)
          have hStep : ∀ s : Finset (Fin N₁), Continuous (fun b : B ↦ ∑ i ∈ s, term i b) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa only [Finset.sum_empty] using continuous_const
            | @insert a s ha ih =>
              simp only [Finset.sum_insert ha]
              exact (hterm a).add ih
          exact hStep Finset.univ
        exact hSumCont.congr fun b ↦ (hsum b).symm
      have hTinj (b : B) {v : EuclideanSpace ℂ (Fin N₁)} (hv : v ∈ (f b).toEuclidean)
          (h0 : T b v = 0) : v = 0 := by
        have hvP : v ∈ (f b).toEuclidean.starProjection.range :=
          (SetLike.ext_iff.mp (Submodule.range_starProjection (f b).toEuclidean) v).mpr hv
        have hEq : (f b).toEuclidean.starProjection.rangeRestrict v = ⟨v, hvP⟩ :=
          Subtype.ext (Submodule.starProjection_eq_self_iff.mpr hv)
        have h1 : (φ b ⟨v, hvP⟩ : EuclideanSpace ℂ (Fin N₂)) = 0 := by
          change (φ b ((f b).toEuclidean.starProjection.rangeRestrict v) :
            EuclideanSpace ℂ (Fin N₂)) = 0 at h0
          rwa [hEq] at h0
        have h2 : φ b ⟨v, hvP⟩ = 0 := Subtype.ext h1
        exact congrArg Subtype.val ((map_eq_zero_iff (φ b) (φ b).injective).mp h2)
      let mapL (p : projBundle f) : finiteGrassmannian ℂ 1 N₂ :=
        ⟨(p.line.toEuclidean.map (T p.base).toLinearMap).map
            (WithLp.linearEquiv 2 ℂ (Fin N₂ → ℂ)).toLinearMap, by
          rw [LinearEquiv.finrank_map_eq]
          have hInj :
              LinearMap.ker ((T p.base).toLinearMap.domRestrict p.line.toEuclidean) = ⊥ := by
            rw [Submodule.eq_bot_iff]; intro v hv
            exact Subtype.ext (hTinj p.base
              (finiteGrassmannian.mem_toEuclidean.mpr
                (p.le_fiber (finiteGrassmannian.mem_toEuclidean.mp v.2))) hv)
          rw [← LinearMap.range_domRestrict,
            ← (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.mp hInj)).finrank_eq,
            finrank_toEuclidean]⟩
      have hmapL_euc (p : projBundle f) :
          (mapL p).toEuclidean = p.line.toEuclidean.map (T p.base).toLinearMap := by
        ext z; simp only [finiteGrassmannian.mem_toEuclidean, mapL, Submodule.mem_map]
        exact ⟨fun ⟨y, hy, hzy⟩ ↦ (WithLp.ofLp_injective 2 hzy) ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
      have hmapL_le (p : projBundle f) : (mapL p).1 ≤ (g p.base).1 := by
        intro v hv
        have hv' : WithLp.toLp 2 v ∈ (mapL p).toEuclidean :=
          finiteGrassmannian.mem_toEuclidean.mpr hv
        rw [hmapL_euc] at hv'
        obtain ⟨w, _, hw⟩ := hv'
        have hmem : T p.base w ∈ (g p.base).toEuclidean.starProjection.range := Subtype.prop _
        rw [Submodule.range_starProjection] at hmem
        exact finiteGrassmannian.mem_toEuclidean.mp (hw ▸ hmem)
      have hContMapL : Continuous mapL :=
        continuous_mapLine (hTcont.comp (continuous_projBundle_base f))
          (continuous_projBundle_line f)
          (fun (p : projBundle f) v hv h0 ↦ hTinj p.base
            (finiteGrassmannian.mem_toEuclidean.mpr
              (p.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hv))) h0) mapL hmapL_euc
      let Φ : TopCat.of (projBundle f) ⟶ TopCat.of (projBundle g) :=
        TopCat.ofHom ⟨fun p ↦ ⟨p.base, mapL p, hmapL_le p⟩,
          continuous_projBundle_mk _ (continuous_projBundle_base f) hContMapL⟩
      have hsq : Φ ≫ projBundleProj g = projBundleProj f := TopCat.ext fun _ ↦ rfl
      have hhyp : TopCat.singularCohomologyMap Φ (2 * 1) (projBundleHyperplane g) =
          projBundleHyperplane f := by
        simp only [projBundleHyperplane, map_neg]; congr 1
        rw [← firstChernLine_comp]
        exact firstChernLine_eq_of_clm (tautLineProj f) ((tautLineProj g).comp Φ.hom)
          (fun p ↦ T p.base) (hTcont.comp (continuous_projBundle_base f))
          hmapL_euc (fun p v hv h0 ↦ hTinj p.base
            (finiteGrassmannian.mem_toEuclidean.mpr
              (p.le_fiber (finiteGrassmannian.mem_toEuclidean.mp hv))) h0)
      have hhypRing : TopCat.evenSingularCohomologyRingMap ℤ Φ
          (evenHomog 1 (projBundleHyperplane g)) = evenHomog 1 (projBundleHyperplane f) := by
        rw [evenHomog, TopCat.evenSingularCohomologyRingMap_of]
        exact congrArg (DirectSum.of ((TopCat.of (projBundle f)).EvenSingularCohomologyGrade ℤ) 1)
          hhyp
      have hrel := congrArg (TopCat.evenSingularCohomologyRingMap ℤ Φ) (grothendieck_relation g)
      rw [map_zero, map_add, map_pow, hhypRing, map_sum] at hrel
      have hrel' : (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1) +
          ∑ j ∈ Finset.Icc 1 (r + 1),
            TopCat.evenSingularCohomologyRingMap ℤ (projBundleProj f)
              (evenHomog j (chernClass g j)) *
              (evenHomog 1 (projBundleHyperplane f)) ^ (r + 1 - j) = 0 := by
        refine Eq.trans ?_ hrel; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, map_pow, hhypRing,
          ← AlgHom.comp_apply, ← TopCat.evenSingularCohomologyRingMap_comp, hsq]
      exact (chernClass_eq_of_grothendieck_relation f (chernClass g) hrel' k (by omega) hkr).symm
    · rw [chernClass_of_gt f (by omega), chernClass_of_gt g (by omega)]


end GrothendieckChernClasses

section GroundWitness

/-- Ground witness: `chernClass` vanishes in degree `k > r` and equals `1` in degree `0`
(`\label{prop:sct-pfs-ground}`). -/
theorem ground_and_sharpness_projectiveFlagSplit :
    chernClass (ContinuousMap.id (finiteGrassmannian ℂ 1 2)) 0 =
      (TopCat.of (finiteGrassmannian ℂ 1 2)).singularCohomologyOne ℤ ∧
    chernClass (ContinuousMap.id (finiteGrassmannian ℂ 1 2)) 2 = 0 :=
  ⟨chernClass_zero _, chernClass_of_gt _ (by omega)⟩

end GroundWitness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjectiveFlagSplit
