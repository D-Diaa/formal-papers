module

public import PaperLib.Topology.CompactGroup.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Geometry.Manifold.Algebra.LeftInvariantDerivation

import PaperLib.Algebra.Lie.SemisimpleProduct
import PaperLib.Geometry.Lie.CompactLieAlgebra
import PaperLib.Topology.CompactGroup.PeterWeyl.GotoCommutator
import PaperLib.Topology.CompactGroup.PeterWeyl.LeviMalcev
import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import TauCeti.Algebra.Lie.Reductive.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Lie.Adjoint.Exponential.Formula
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Lie.Exponential.Generation
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Image

/-!
# Simple Lie Product Decomposition of Central Quotients of Semisimple Connected Compact Groups

This module proves that connected center-free finite-dimensional smooth real Lie groups with simple
Lie algebras are abstractly simple as groups, decomposes every compact connected center-free
semisimple smooth real Lie group into a finite product of such simple Lie factors, and lifts this
decomposition across the Peter--Weyl projective system to identify `G ⧸ Subgroup.center G` for any
semisimple connected compact group `G`.

## Main declarations

- `TopologicalGroup.isSimpleGroup_of_lieGroup_isSimple_center_eq_bot`
- `TopologicalGroup.lie_semisimple_center_eq_bot_equiv_pi`
- `TopologicalGroup.semisimple_connected_compact_quotient_center_proof`
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open TauCeti TauCeti.Lie
open scoped BigOperators ContDiff Manifold Pointwise commutatorElement

universe u

namespace TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section SimpleLieGroup

private noncomputable def continuousMulEquivOfBijectiveCompact {A B : Type*} [Group A]
    [Group B] [TopologicalSpace A] [TopologicalSpace B] [CompactSpace A] [T2Space B]
    (f : A →ₜ* B) (hf : Function.Bijective f) : A ≃ₜ* B :=
  let e : A ≃* B := MulEquiv.ofBijective f.toMonoidHom hf
  let h : A ≃ₜ B := f.continuous.homeoOfEquivCompactToT2 (f := e.toEquiv)
  { e with continuous_toFun := f.continuous, continuous_invFun := h.symm.continuous }

private theorem contMDiff_list_prod
    {EF E : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [Group S] [LieGroup 𝓘(ℝ, E) ∞ S] :
    ∀ fs : List (EF → S),
      (∀ f ∈ fs, ContMDiff 𝓘(ℝ, EF) 𝓘(ℝ, E) ∞ f) →
      ContMDiff 𝓘(ℝ, EF) 𝓘(ℝ, E) ∞ (fun x ↦ (fs.map fun f ↦ f x).prod)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil]
    exact contMDiff_const
  | f :: tl, hfs => by
    simp only [List.map_cons, List.prod_cons]
    exact (hfs f List.mem_cons_self).mul
      (contMDiff_list_prod tl fun g hg ↦ hfs g (List.mem_cons_of_mem f hg))

private theorem list_prod_ofFn_eq_of_forall_ne_one {M : Type*} [Monoid M] :
    ∀ {k : ℕ} (f : Fin k → M) (i : Fin k),
      (∀ j, j ≠ i → f j = 1) → (List.ofFn f).prod = f i
  | 0, _, i, _ => i.elim0
  | k + 1, f, i, hf => by
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · have htail : (List.ofFn fun j : Fin k ↦ f j.succ).prod = 1 := by
        refine List.prod_eq_one fun x hx ↦ ?_
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
        exact hf j.succ (Fin.succ_ne_zero j)
      rw [htail, mul_one]
    · have hf0 : f 0 = 1 := hf 0 (Fin.succ_ne_zero i').symm
      have hrec := list_prod_ofFn_eq_of_forall_ne_one (fun j : Fin k ↦ f j.succ) i'
        fun j hj ↦ hf j.succ (fun h ↦ hj (Fin.succ_injective k h))
      rw [hf0, one_mul, hrec]

private theorem isSimple_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (h₁ : LieAlgebra.IsSimple ℝ L₁) (e : L₁ ≃ₗ⁅ℝ⁆ L₂) :
    LieAlgebra.IsSimple ℝ L₂ where
  eq_bot_or_eq_top J := by
    let J₁ : LieIdeal ℝ L₁ := J.comap e.toLieHom
    rcases h₁.eq_bot_or_eq_top J₁ with hbot | htop
    · left
      rw [eq_bot_iff]
      intro y hy
      rw [LieSubmodule.mem_bot]
      have hx : e.symm y ∈ J₁ := by
        rw [LieIdeal.mem_comap]
        change e (e.symm y) ∈ J
        rwa [e.apply_symm_apply]
      rw [hbot, LieSubmodule.mem_bot] at hx
      exact e.symm.injective (hx.trans (map_zero e.symm).symm)
    · right
      rw [eq_top_iff]
      intro y _
      have hx : e.symm y ∈ J₁ := htop ▸ LieSubmodule.mem_top _
      rw [LieIdeal.mem_comap] at hx
      change e (e.symm y) ∈ J at hx
      rwa [e.apply_symm_apply] at hx
  non_abelian h := by
    apply h₁.non_abelian
    refine ⟨fun x y ↦ EquivLike.injective e ?_⟩
    rw [e.map_lie, map_zero]
    exact h.trivial (e x) (e y)

/-- In any connected finite-dimensional smooth real Lie group `S` whose Lie algebra is simple over
`ℝ`, every normal subgroup `K ◁ S` not contained in `Subgroup.center S` equals `⊤`. -/
private theorem eq_top_of_normal_not_le_center_of_lieAlgebra_isSimple
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [Group S] [LieGroup 𝓘(ℝ, E) ∞ S]
    [ConnectedSpace S]
    (hSimple : LieAlgebra.IsSimple ℝ (LeftInvariantDerivation 𝓘(ℝ, E) S))
    (K : Subgroup S) [hK_norm : K.Normal] (hK_not_cent : ¬ K ≤ Subgroup.center S) :
    K = ⊤ := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : T2Space S := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
  let _ : IsTopologicalGroup S := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let _ : ContMDiffMul 𝓘(ℝ, E) 1 S := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) S
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hex_k₀ : ∃ k₀ ∈ K, k₀ ∉ Subgroup.center S := by
    by_contra! hall
    exact hK_not_cent hall
  obtain ⟨k₀, hk₀K, hk₀Z⟩ := hex_k₀
  have hex_X₀ : ∃ X₀ : 𝔤, Ad (I := 𝓘(ℝ, E)) k₀ X₀ ≠ X₀ := by
    by_contra! hall
    exact hk₀Z ((mem_center_iff_forall_Ad_apply_eq_self (I := 𝓘(ℝ, E)) k₀).mpr hall)
  obtain ⟨X₀, hX₀⟩ := hex_X₀
  let V₀ : 𝔤 := Ad (I := 𝓘(ℝ, E)) k₀ X₀ - X₀
  have hV₀_ne : V₀ ≠ 0 := sub_ne_zero.mpr hX₀
  let eLie := leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, E)) (G := S)
    BoundarylessManifold.isInteriorPoint
  let eMod : GroupLieAlgebra 𝓘(ℝ, E) S ≃ₗ[ℝ] E :=
    groupLieAlgebraEquivModelVectorSpace (I := 𝓘(ℝ, E)) (G := S)
  let toE : 𝔤 ≃ₗ[ℝ] E := eLie.toLinearEquiv.trans eMod
  let orbSet : Set 𝔤 := Set.range fun g : S ↦ Ad (I := 𝓘(ℝ, E)) g V₀
  let M_sub : Submodule ℝ 𝔤 := Submodule.span ℝ orbSet
  let M_E : Submodule ℝ E := M_sub.map toE.toLinearMap
  have hME_closed : IsClosed (M_E : Set E) := M_E.isClosed_of_finiteDimensional
  have hlie_orb : ∀ (Y : 𝔤) (g : S), ⁅Y, Ad (I := 𝓘(ℝ, E)) g V₀⁆ ∈ M_sub := fun Y g ↦ by
    let W : 𝔤 := Ad (I := 𝓘(ℝ, E)) g V₀
    let orb : ℝ → E := fun s ↦
      (show E from tangentAd (I := 𝓘(ℝ, E))
        (mulInvariantExp (I := 𝓘(ℝ, E)) (G := S) (s • eLie Y)) (eLie W))
    have horb_mem : ∀ s : ℝ, orb s ∈ M_E := fun s ↦ by
      refine ⟨Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) (s • Y) * g) V₀,
        Submodule.subset_span ⟨lieExp (I := 𝓘(ℝ, E)) (s • Y) * g, rfl⟩, ?_⟩
      change eMod (eLie (Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) (s • Y) * g) V₀)) = orb s
      rw [Ad_mul, LieEquiv.trans_apply]
      dsimp only [eLie, orb, W]
      rw [leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, lieExp_eq_mulInvariantExp,
        ← leftInvariantDerivationLieEquivGroupLieAlgebra_apply BoundarylessManifold.isInteriorPoint,
        map_smul]
      rfl
    have hd := hasDerivAt_tangentAd_mulInvariantExp_smul_apply (I := 𝓘(ℝ, E)) (G := S)
      (eLie Y) (eLie W) 0
    have horb0 : orb 0 = eMod (eLie W) := by
      dsimp only [orb]
      rw [zero_smul, mulInvariantExp_zero, tangentAd_one, LieEquiv.refl_apply]
      rfl
    have hderiv_val :
        (Module.End.toContinuousLinearMap E)
          (eMod.conj (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) S) (eLie Y))) (orb 0) =
          toE ⁅Y, W⁆ := by
      rw [horb0]
      change (eMod.conj (LieAlgebra.ad ℝ (GroupLieAlgebra 𝓘(ℝ, E) S) (eLie Y))) (eMod (eLie W)) =
        eMod (eLie ⁅Y, W⁆)
      rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, eMod.symm_apply_apply,
        LieAlgebra.ad_apply, eLie.map_lie]
    have hd' : HasDerivAt orb (toE ⁅Y, W⁆) 0 := hd.congr_deriv hderiv_val
    have hslope_mem : ∀ s : ℝ, s⁻¹ • (orb (0 + s) - orb 0) ∈ M_E := fun s ↦
      M_E.smul_mem s⁻¹ (M_E.sub_mem (horb_mem (0 + s)) (horb_mem 0))
    have htend := hd'.tendsto_slope_zero
    have hmemE : toE ⁅Y, W⁆ ∈ M_E :=
      hME_closed.mem_of_tendsto htend (Eventually.of_forall hslope_mem)
    obtain ⟨U, hU, hUE⟩ := hmemE
    exact (toE.injective hUE) ▸ hU
  have hlie_M : ∀ (Y : 𝔤), ∀ W ∈ M_sub, ⁅Y, W⁆ ∈ M_sub := fun Y W hW ↦ by
    refine Submodule.span_induction ?_
      (by
        rw [lie_zero]
        exact M_sub.zero_mem)
      (fun a b _ _ ha hb ↦ by
        rw [lie_add]
        exact M_sub.add_mem ha hb)
      (fun r a _ ha ↦ by
        rw [lie_smul]
        exact M_sub.smul_mem r ha) hW
    rintro _ ⟨g, rfl⟩
    exact hlie_orb Y g
  let I_id : LieIdeal ℝ 𝔤 :=
    { M_sub with
      lie_mem := fun {Y W} hW ↦ hlie_M Y W hW }
  have hI_ne : I_id ≠ ⊥ := fun hbot ↦ by
    have hmem : V₀ ∈ I_id := by
      change V₀ ∈ M_sub
      have h1 : Ad (I := 𝓘(ℝ, E)) (1 : S) V₀ = V₀ := by rw [Ad_one, LieEquiv.refl_apply]
      exact h1 ▸ Submodule.subset_span ⟨1, rfl⟩
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hV₀_ne hmem
  have hI_top : I_id = ⊤ := (hSimple.eq_bot_or_eq_top I_id).resolve_left hI_ne
  have hM_top : M_sub = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x ∈ I_id := hI_top ▸ LieSubmodule.mem_top x
    exact hx
  let orbE : Set E := Set.range fun g : S ↦ toE (Ad (I := 𝓘(ℝ, E)) g V₀)
  have horbE_span : Submodule.span ℝ orbE = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨x, rfl⟩ := toE.surjective v
    have hx : x ∈ M_sub := hM_top ▸ (Submodule.mem_top : x ∈ ⊤)
    refine Submodule.span_induction (fun y hy ↦ ?_)
      (by
        rw [map_zero]
        exact Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ by
        rw [map_add]
        exact Submodule.add_mem _ ha hb)
      (fun r a _ ha ↦ by
        rw [map_smul]
        exact Submodule.smul_mem _ r ha) hx
    obtain ⟨g, rfl⟩ := hy
    exact Submodule.subset_span ⟨g, rfl⟩
  obtain ⟨b_set, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent ℝ orbE
  rw [horbE_span] at hb_span
  have _ : Finite b_set := hb_li.finite
  let _ : Fintype b_set := Fintype.ofFinite b_set
  let b_basis : Module.Basis b_set ℝ E := Module.Basis.mk hb_li (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hb_span])
  let d : ℕ := Module.finrank ℝ E
  have hcard : Fintype.card b_set = Fintype.card (Fin d) :=
    (Module.finrank_eq_card_basis b_basis).symm.trans (Fintype.card_fin d).symm
  let e_fin : Fin d ≃ b_set := (Fintype.equivOfCardEq hcard).symm
  let v_vec : Fin d → E := fun i ↦ (e_fin i).1
  have hv_span : Submodule.span ℝ (Set.range v_vec) = ⊤ := by
    have hrng : Set.range v_vec = b_set := by
      ext v
      constructor
      · rintro ⟨i, rfl⟩
        exact (e_fin i).2
      · intro hv
        exact ⟨e_fin.symm ⟨v, hv⟩, by simp [v_vec]⟩
    rwa [hrng]
  choose g_vec hg_vec using fun i : Fin d ↦ hb_sub (e_fin i).2
  let γ : S → ℝ → S := fun g t ↦
    mulInvariantExp (I := 𝓘(ℝ, E)) (G := S) (t • eLie (Ad (I := 𝓘(ℝ, E)) (g * k₀) X₀)) *
      mulInvariantExp (I := 𝓘(ℝ, E)) (G := S) (t • eLie (-Ad (I := 𝓘(ℝ, E)) g X₀))
  have hγ_zero : ∀ g : S, γ g 0 = 1 := fun g ↦ by
    dsimp only [γ]
    rw [zero_smul, zero_smul, mulInvariantExp_zero, mul_one]
  have hγ_mem : ∀ (g : S) (t : ℝ), γ g t ∈ K := fun g t ↦ by
    have he1 : mulInvariantExp (I := 𝓘(ℝ, E)) (G := S)
        (t • eLie (Ad (I := 𝓘(ℝ, E)) (g * k₀) X₀)) =
        (g * k₀) * lieExp (I := 𝓘(ℝ, E)) (t • X₀) * (g * k₀)⁻¹ := by
      rw [← map_smul]
      dsimp only [eLie]
      rw [leftInvariantDerivationLieEquivGroupLieAlgebra_apply, ← lieExp_eq_mulInvariantExp,
        ← map_smul, conj_lieExp]
    have he2 : mulInvariantExp (I := 𝓘(ℝ, E)) (G := S)
        (t • eLie (-Ad (I := 𝓘(ℝ, E)) g X₀)) =
        g * (lieExp (I := 𝓘(ℝ, E)) (t • X₀))⁻¹ * g⁻¹ := by
      rw [← map_smul]
      dsimp only [eLie]
      rw [leftInvariantDerivationLieEquivGroupLieAlgebra_apply, ← lieExp_eq_mulInvariantExp,
        smul_neg, lieExp_neg, ← map_smul, ← conj_lieExp]
      group
    dsimp only [γ]
    rw [he1, he2]
    let u : S := lieExp (I := 𝓘(ℝ, E)) (t • X₀)
    have hgrp : (g * k₀) * u * (g * k₀)⁻¹ * (g * u⁻¹ * g⁻¹) =
        g * (k₀ * (u * k₀⁻¹ * u⁻¹)) * g⁻¹ := by group
    rw [hgrp]
    exact hK_norm.conj_mem _ (K.mul_mem hk₀K (hK_norm.conj_mem _ (K.inv_mem hk₀K) u)) g
  have hγ_smooth : ∀ g : S, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γ g) := fun g ↦
    (contMDiff_mulInvariantExp_smul _).mul (contMDiff_mulInvariantExp_smul _)
  let M_dom := EuclideanSpace ℝ (Fin d)
  let Ψ : M_dom → S := fun x ↦ ((List.ofFn fun i : Fin d ↦ γ (g_vec i) (x i)).prod : S)
  have hΨ_zero : Ψ 0 = 1 := by
    dsimp only [Ψ]
    refine List.prod_eq_one fun s hs ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    change γ (g_vec i) ((0 : M_dom) i) = 1
    rw [PiLp.zero_apply, hγ_zero]
  have hΨ_mem : ∀ x : M_dom, Ψ x ∈ K := fun x ↦
    K.list_prod_mem fun s hs ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
      exact hγ_mem (g_vec i) (x i)
  have hΨ_smooth : ContMDiff 𝓘(ℝ, M_dom) 𝓘(ℝ, E) ∞ Ψ := by
    have heq : Ψ = fun x : M_dom ↦
        ((List.ofFn fun i : Fin d ↦ fun y : M_dom ↦ γ (g_vec i) (y i)).map (fun f ↦ f x)).prod := by
      funext x
      simp only [Ψ, List.map_ofFn, Function.comp_def]
    rw [heq]
    refine contMDiff_list_prod _ fun f hf ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    have hproj : ContDiff ℝ ∞ (fun y : M_dom ↦ y.ofLp i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    exact (hγ_smooth (g_vec i)).comp hproj.contMDiff
  let F_chart : M_dom → E := extChartAt 𝓘(ℝ, E) (1 : S) ∘ Ψ
  have hsrc0 : Ψ 0 ∈ (chartAt E (1 : S)).source := by
    rw [hΨ_zero]
    exact mem_chart_source E (1 : S)
  have hF_cd : ContDiffAt ℝ ∞ F_chart 0 := by
    have hcoord := (contMDiffAt_iff_target_of_mem_source (f := Ψ) (y := (1 : S)) hsrc0).mp
      hΨ_smooth.contMDiffAt
    rw [contMDiffAt_iff_contDiffAt] at hcoord
    exact hcoord.2
  have hF_strict : HasStrictFDerivAt F_chart (fderiv ℝ F_chart 0) 0 :=
    hF_cd.hasStrictFDerivAt_fderiv (by simp)
  have hF_diff : DifferentiableAt ℝ F_chart 0 := hF_cd.differentiableAt (by simp)
  have hfderiv_basis : ∀ i : Fin d,
      fderiv ℝ F_chart 0 (EuclideanSpace.single i (1 : ℝ)) = v_vec i := fun i ↦ by
    let z : M_dom := EuclideanSpace.single i (1 : ℝ)
    have hscale : HasDerivAt (fun t : ℝ ↦ t • z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
    have hline := hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hscale (by simp)
    have hcurve := hasFDerivAt_extChartAt_mulInvariantExp_smul_mul_mulInvariantExp_smul_zero
      (I := 𝓘(ℝ, E)) (G := S) (eLie (Ad (I := 𝓘(ℝ, E)) (g_vec i * k₀) X₀))
      (eLie (-Ad (I := 𝓘(ℝ, E)) (g_vec i) X₀))
    have hfun : (fun t : ℝ ↦ extChartAt 𝓘(ℝ, E) (1 : S) (γ (g_vec i) t)) =
        fun t : ℝ ↦ F_chart (t • z) := by
      funext t
      dsimp only [F_chart, Function.comp_apply, Ψ]
      congr 1
      symm
      refine (list_prod_ofFn_eq_of_forall_ne_one (fun j : Fin d ↦ γ (g_vec j) ((t • z) j)) i
        fun j hj ↦ ?_).trans ?_
      · have hz0 : (t • z).ofLp j = 0 := by
          change EuclideanSpace.proj (𝕜 := ℝ) j (t • z) = 0
          rw [map_smul]
          change t • (EuclideanSpace.single i (1 : ℝ)).ofLp j = 0
          rw [PiLp.single_apply]
          simp [hj]
        rw [hz0, hγ_zero]
      · have hzi : (t • z).ofLp i = t := by
          change EuclideanSpace.proj (𝕜 := ℝ) i (t • z) = t
          rw [map_smul]
          change t • (EuclideanSpace.single i (1 : ℝ)).ofLp i = t
          rw [PiLp.single_apply]
          simp
        rw [hzi]
    have hcurve' := hcurve.hasDerivAt
    rw [hfun] at hcurve'
    have huniq := hline.unique hcurve'
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at huniq
    have hsum : (show E from eLie (Ad (I := 𝓘(ℝ, E)) (g_vec i * k₀) X₀)) +
        (show E from eLie (-Ad (I := 𝓘(ℝ, E)) (g_vec i) X₀)) = v_vec i := by
      change toE (Ad (I := 𝓘(ℝ, E)) (g_vec i * k₀) X₀) +
        toE (-Ad (I := 𝓘(ℝ, E)) (g_vec i) X₀) = v_vec i
      rw [← map_add, Ad_mul, LieEquiv.trans_apply, ← sub_eq_add_neg, ← map_sub]
      exact hg_vec i
    exact huniq.trans hsum
  have hsurj_fd : Function.Surjective (fderiv ℝ F_chart 0) := by
    change Function.Surjective (fderiv ℝ F_chart 0).toLinearMap
    rw [← LinearMap.range_eq_top]
    have hsub_rng : Set.range v_vec ⊆ LinearMap.range (fderiv ℝ F_chart 0).toLinearMap := by
      rintro _ ⟨i, rfl⟩
      exact ⟨EuclideanSpace.single i (1 : ℝ), hfderiv_basis i⟩
    exact eq_top_iff.mpr (hv_span ▸ Submodule.span_le.mpr hsub_rng)
  have hfin_eq : Module.finrank ℝ M_dom = Module.finrank ℝ E := by
    simp [M_dom, d]
  have hinj_fd : Function.Injective (fderiv ℝ F_chart 0) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj_fd
  let L_equiv : M_dom ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ F_chart 0).toLinearMap ⟨hinj_fd, hsurj_fd⟩)
      |>.toContinuousLinearEquiv
  have hF_strict_eq : HasStrictFDerivAt F_chart (L_equiv : M_dom →L[ℝ] E) 0 := hF_strict
  let φ_loc := hF_strict_eq.toOpenPartialHomeomorph F_chart
  have h0_src : (0 : M_dom) ∈ φ_loc.source := hF_strict_eq.mem_toOpenPartialHomeomorph_source
  have hpre_ext : Ψ ⁻¹' (extChartAt 𝓘(ℝ, E) (1 : S)).source ∈ 𝓝 (0 : M_dom) :=
    hΨ_smooth.continuous.continuousAt.preimage_mem_nhds
      (hΨ_zero.symm ▸ extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : S))
  let O₀ : Set M_dom := interior (φ_loc.source ∩ Ψ ⁻¹' (extChartAt 𝓘(ℝ, E) (1 : S)).source)
  have h0_O₀ : (0 : M_dom) ∈ O₀ :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (φ_loc.open_source.mem_nhds h0_src) hpre_ext)
  let V_E : Set E := φ_loc.target ∩ φ_loc.symm ⁻¹' O₀
  have hVE_open : IsOpen V_E :=
    φ_loc.continuousOn_invFun.isOpen_inter_preimage φ_loc.open_target isOpen_interior
  have hF0_VE : extChartAt 𝓘(ℝ, E) (1 : S) (1 : S) ∈ V_E := by
    have hF0_eq : F_chart 0 = extChartAt 𝓘(ℝ, E) (1 : S) (1 : S) := by
      simp [F_chart, hΨ_zero]
    have hφ_apply : φ_loc 0 = F_chart 0 := rfl
    rw [← hF0_eq, ← hφ_apply]
    refine ⟨φ_loc.map_source h0_src, ?_⟩
    change φ_loc.symm (φ_loc 0) ∈ O₀
    rw [φ_loc.left_inv h0_src]
    exact h0_O₀
  let W_S : Set S :=
    (extChartAt 𝓘(ℝ, E) (1 : S)).source ∩ (extChartAt 𝓘(ℝ, E) (1 : S)) ⁻¹' V_E
  have hWS_nhds : W_S ∈ 𝓝 (1 : S) :=
    inter_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : S))
      ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : S)).preimage_mem_nhds
        (hVE_open.mem_nhds hF0_VE))
  have hWS_sub : W_S ⊆ (K : Set S) := fun s hs ↦ by
    let y : E := extChartAt 𝓘(ℝ, E) (1 : S) s
    have hy_VE : y ∈ V_E := hs.2
    let x : M_dom := φ_loc.symm y
    have hx_O₀ : x ∈ O₀ := hy_VE.2
    have hx_inter := interior_subset hx_O₀
    have hFx : extChartAt 𝓘(ℝ, E) (1 : S) (Ψ x) = y := φ_loc.right_inv hy_VE.1
    have hΨx_eq : Ψ x = s := (extChartAt 𝓘(ℝ, E) (1 : S)).injOn hx_inter.2 hs.1 hFx
    exact hΨx_eq ▸ hΨ_mem x
  have hK_nhds : (K : Set S) ∈ 𝓝 (1 : S) := Filter.mem_of_superset hWS_nhds hWS_sub
  have hcl_eq : Subgroup.closure (K : Set S) = Subgroup.connectedComponentOfOne S :=
    Subgroup.closure_eq_connectedComponentOfOne_of_mem_nhds_one_of_subset hK_nhds
      (fun x _ ↦ Subgroup.connectedComponentOfOne_eq_top (G := S) ▸ Subgroup.mem_top x)
  rw [Subgroup.closure_eq, Subgroup.connectedComponentOfOne_eq_top] at hcl_eq
  exact hcl_eq

/-- Every connected center-free finite-dimensional smooth real Lie group whose Lie algebra is
simple over `ℝ` is simple as an abstract group (`IsSimpleGroup S`). -/
theorem isSimpleGroup_of_lieGroup_isSimple_center_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Type*} [TopologicalSpace S] [ChartedSpace E S] [Group S] [LieGroup 𝓘(ℝ, E) ∞ S]
    [ConnectedSpace S]
    (hSimple : LieAlgebra.IsSimple ℝ (LeftInvariantDerivation 𝓘(ℝ, E) S))
    (hZ : Subgroup.center S = ⊥) :
    IsSimpleGroup S where
  exists_pair_ne := by
    let _ : T2Space S := (𝓘(ℝ, E)).t2Space_of_lieGroup ∞
    let _ : ContMDiffMul 𝓘(ℝ, E) 1 S := ContMDiffMul.of_le (m := 1) (n := ∞) (by norm_num)
    let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) S
    have _ : LieAlgebra.IsSimple ℝ 𝔤 := hSimple
    have _ : Nontrivial 𝔤 := LieAlgebra.IsSimple.nontrivial ℝ 𝔤
    obtain ⟨X, hX⟩ := exists_ne (0 : 𝔤)
    by_contra! hall
    have hops_eq : oneParameterSubgroup (I := 𝓘(ℝ, E)) (G := S) X =
        oneParameterSubgroup (I := 𝓘(ℝ, E)) (G := S) 0 := by
      ext t
      exact hall _ _
    exact hX (oneParameterSubgroup_injective (I := 𝓘(ℝ, E)) (G := S) hops_eq)
  eq_bot_or_eq_top_of_normal K hK_norm := by
    by_cases hbot : K = ⊥
    · exact Or.inl hbot
    · refine Or.inr (eq_top_of_normal_not_le_center_of_lieAlgebra_isSimple hSimple K ?_)
      rw [hZ]
      exact fun hle ↦ hbot (le_bot_iff.mp hle)

end SimpleLieGroup

section FiniteSimpleLieProduct

private theorem commute_list_prod {G : Type*} [Group G] {x : G} :
    ∀ {l : List G}, (∀ y ∈ l, Commute x y) → Commute x l.prod
  | [], _ => Commute.one_right x
  | a :: _tl, hl =>
    (hl a List.mem_cons_self).mul_right
      (commute_list_prod fun y hy ↦ hl y (List.mem_cons_of_mem a hy))

private theorem list_prod_ofFn_mul_of_commute {G : Type*} [Group G] :
    ∀ {m : ℕ} (f g : Fin m → G),
      (∀ i j : Fin m, i ≠ j → Commute (f j) (g i)) →
      (List.ofFn fun i ↦ f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, _, _, _ => by simp
  | m + 1, f, g, hcomm => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      List.ofFn_succ, List.prod_cons]
    have hrec := list_prod_ofFn_mul_of_commute (fun j : Fin m ↦ f j.succ)
      (fun j : Fin m ↦ g j.succ)
      (fun i j hij ↦ hcomm i.succ j.succ fun h ↦ hij (Fin.succ_injective m h))
    rw [hrec]
    have hcomm_g0 : Commute (g 0) (List.ofFn fun j : Fin m ↦ f j.succ).prod := by
      refine commute_list_prod fun y hy ↦ ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
      exact (hcomm 0 j.succ (Fin.succ_ne_zero j).symm).symm
    calc
      (f 0 * g 0) * ((List.ofFn fun j : Fin m ↦ f j.succ).prod *
          (List.ofFn fun j : Fin m ↦ g j.succ).prod)
          = f 0 * (g 0 * (List.ofFn fun j : Fin m ↦ f j.succ).prod) *
              (List.ofFn fun j : Fin m ↦ g j.succ).prod := by group
      _ = f 0 * ((List.ofFn fun j : Fin m ↦ f j.succ).prod * g 0) *
            (List.ofFn fun j : Fin m ↦ g j.succ).prod := by rw [hcomm_g0.eq]
      _ = (f 0 * (List.ofFn fun j : Fin m ↦ f j.succ).prod) *
            (g 0 * (List.ofFn fun j : Fin m ↦ g j.succ).prod) := by group

private theorem lieExp_finset_sum_of_lie_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [T2Space G] :
    ∀ {m : ℕ} (f : Fin m → LeftInvariantDerivation 𝓘(ℝ, E) G),
      (∀ i j : Fin m, i ≠ j → ⁅f i, f j⁆ = 0) →
      lieExp (I := 𝓘(ℝ, E)) (∑ i : Fin m, f i) =
        (List.ofFn fun i : Fin m ↦ lieExp (I := 𝓘(ℝ, E)) (f i)).prod
  | 0, _, _ => by simp
  | m + 1, f, hlie => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.prod_cons]
    have hlie0 : ⁅f 0, ∑ j : Fin m, f j.succ⁆ = 0 := by
      rw [lie_sum]
      exact Finset.sum_eq_zero fun j _ ↦ hlie 0 j.succ (Fin.succ_ne_zero j).symm
    rw [lieExp_add_of_lie_eq_zero (I := 𝓘(ℝ, E)) hlie0,
      lieExp_finset_sum_of_lie_eq_zero (fun j : Fin m ↦ f j.succ)
        (fun i j hij ↦ hlie i.succ j.succ fun h ↦ hij (Fin.succ_injective m h))]

/-- Every compact connected center-free finite-dimensional smooth real Lie group `L` decomposes
topologically and algebraically as a finite product `∀ i : Fin m, S i` of compact, connected,
center-free, abstractly simple finite-dimensional smooth real Lie groups. -/
theorem lie_semisimple_center_eq_bot_equiv_pi {L : Type u} [Group L] [TopologicalSpace L]
    [CompactSpace L] [ConnectedSpace L] (hLie : IsFiniteDimRealLieGroup L)
    (hZ : Subgroup.center L = ⊥) :
    ∃ (m : ℕ) (S : Fin m → Subgroup L),
      (∀ i, IsClosed (S i : Set L)) ∧
      (∀ i, CompactSpace (S i)) ∧
      (∀ i, ConnectedSpace (S i)) ∧
      (∀ i, IsSimpleGroup (S i)) ∧
      (∀ i, IsFiniteDimRealLieGroup (S i)) ∧
      (∀ i, Subgroup.center (S i) = ⊥) ∧
      Nonempty ((∀ i : Fin m, S i) ≃ₜ* L) := by
  classical
  have ⟨hT2, d_dim, cs, hLG⟩ := hLie
  let E := EuclideanSpace ℝ (Fin d_dim)
  let _ := hT2
  let _ := cs
  have _ : LieGroup 𝓘(ℝ, E) ∞ L := hLG
  have _ : IsTopologicalGroup L := hLG.isTopologicalGroup
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  have hcompL : LieAlgebra.IsCompact 𝔤 :=
    LieGroup.isCompact_lieAlgebra_of_compactSpace (I := 𝓘(ℝ, E)) (G := L)
  have _ : FiniteDimensional ℝ 𝔤 := hcompL.finiteDimensional
  obtain ⟨BL, hsymmL, hposL, hinvL⟩ := hcompL.exists_posDef_lieInvariant
  have hcl_bot : IsClosed ((⊥ : Subgroup L) : Set L) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
  have _ : Finite (⊥ : Subgroup L) := inferInstance
  have _ : DiscreteTopology (⊥ : Subgroup L) := Finite.instDiscreteTopology
  have hcent_alg : LieAlgebra.center ℝ 𝔤 = ⊥ := by
    have h1 := lieSubalgebraOfSubgroup_center (I := 𝓘(ℝ, E)) (G := L)
    have h2 : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) (⊥ : Subgroup L) = ⊥ :=
      (discreteTopology_iff_lieSubalgebraOfSubgroup_eq_bot (I := 𝓘(ℝ, E)) hcl_bot).mp inferInstance
    rw [hZ, h2] at h1
    rw [eq_bot_iff]
    intro X hX
    have hX' : X ∈ (LieAlgebra.center ℝ 𝔤).toLieSubalgebra := hX
    rw [← h1, LieSubalgebra.mem_bot] at hX'
    rw [LieSubmodule.mem_bot]
    exact hX'
  let D := LieAlgebra.derivedSeries ℝ 𝔤 1
  have hcompl_ZD : IsCompl (LieAlgebra.center ℝ 𝔤) D :=
    BL.isCompl_center_derivedSeries_one_of_anisotropic hsymmL.isRefl hposL.anisotropic hinvL
  have hD_top : D = ⊤ := by
    have hsup := hcompl_ZD.sup_eq_top
    rwa [hcent_alg, bot_sup_eq] at hsup
  have _ : LieAlgebra.IsSemisimple ℝ D :=
    BL.isSemisimple_derivedSeries_one_of_anisotropic hsymmL.isRefl hposL.anisotropic hinvL
  let AtomSet := {I : LieIdeal ℝ D // IsAtom I}
  let _ : Fintype AtomSet := Fintype.ofFinite AtomSet
  let m : ℕ := Fintype.card AtomSet
  let eFin : Fin m ≃ AtomSet := (Fintype.equivFin AtomSet).symm
  let I_fam : Fin m → LieIdeal ℝ D := fun i ↦ (eFin i).1
  have hAtom : ∀ i : Fin m, IsAtom (I_fam i) := fun i ↦ (eFin i).2
  have hSimple_I : ∀ i : Fin m, LieAlgebra.IsSimple ℝ (I_fam i) := fun i ↦
    LieAlgebra.IsSemisimple.isSimple_of_isAtom (I_fam i) (hAtom i)
  let 𝔞 : Fin m → LieSubalgebra ℝ 𝔤 := fun i ↦
    (I_fam i).toLieSubalgebra.map D.toLieSubalgebra.incl
  have h𝔞_equiv : ∀ i : Fin m, I_fam i ≃ₗ⁅ℝ⁆ 𝔞 i := fun i ↦
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hD_top ▸ LieSubmodule.mem_top y.1⟩, by
        obtain ⟨z, hz, hzy⟩ := y.2
        have hz' : (⟨z.1, z.2⟩ : D) ∈ I_fam i := hz
        have heq : (⟨z.1, z.2⟩ : D) = ⟨y.1, hD_top ▸ LieSubmodule.mem_top y.1⟩ := Subtype.ext hzy
        exact heq ▸ hz'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have h𝔞_simple : ∀ i : Fin m, LieAlgebra.IsSimple ℝ (𝔞 i) := fun i ↦
    isSimple_of_lieEquiv (hSimple_I i) (h𝔞_equiv i)
  have h𝔞_cent : ∀ i : Fin m, LieAlgebra.center ℝ (𝔞 i) = ⊥ := fun i ↦ by
    have _ := h𝔞_simple i
    exact LieAlgebra.center_eq_bot ℝ (𝔞 i)
  have h𝔞_comm : ∀ i j : Fin m, i ≠ j → ∀ X ∈ 𝔞 i, ∀ Y ∈ 𝔞 j, ⁅X, Y⁆ = 0 := by
    rintro i j hij _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hI_ne : I_fam i ≠ I_fam j := fun h ↦ hij (eFin.injective (Subtype.ext h))
    have h0 := LieIdeal.lie_eq_zero_of_isAtom_ne (hAtom i) (hAtom j) hI_ne hu hv
    exact congrArg Subtype.val h0
  choose ES instNACG instNS instFD K instTopK instCSK instGrpK instLGK instCompK instConnK
    instSCK φ eK hφ_lie using fun i : Fin m ↦
      lie_exists_compact_connected_hom_of_center_eq_bot (G := L) (𝔞 i) (h𝔞_cent i)
  let S_sub : Fin m → Subgroup L := fun i ↦ (φ i).toMonoidHom.range
  have hS_comp : ∀ i : Fin m, IsCompact (S_sub i : Set L) := fun i ↦ by
    let _ := instTopK i
    let _ := instCSK i
    let _ := instGrpK i
    let _ := instLGK i
    let _ := instCompK i
    rw [MonoidHom.coe_range]
    exact isCompact_range (φ i).contMDiff_toFun.continuous
  have hS_closed : ∀ i : Fin m, IsClosed (S_sub i : Set L) := fun i ↦ (hS_comp i).isClosed
  have hS_compSpace : ∀ i : Fin m, CompactSpace (S_sub i) := fun i ↦
    isCompact_iff_compactSpace.mp (hS_comp i)
  have hS_conn : ∀ i : Fin m, ConnectedSpace (S_sub i) := fun i ↦ by
    let _ := instTopK i
    let _ := instCSK i
    let _ := instGrpK i
    let _ := instLGK i
    let _ := instConnK i
    exact isConnected_iff_connectedSpace.mp (by
      rw [MonoidHom.coe_range]
      exact isConnected_range (φ i).contMDiff_toFun.continuous)
  have hS_lie : ∀ i : Fin m, IsFiniteDimRealLieGroup (S_sub i) := fun i ↦
    hLie.isClosed_subgroup (hS_closed i)
  have hS_comm : ∀ i j : Fin m, i ≠ j → ∀ a ∈ S_sub i, ∀ b ∈ S_sub j, Commute a b := by
    intro i j hij
    let _ := instNACG i
    let _ := instNS i
    let _ := instFD i
    let _ := instTopK i
    let _ := instCSK i
    let _ := instGrpK i
    let _ := instLGK i
    let _ := instConnK i
    let _ := instNACG j
    let _ := instNS j
    let _ := instFD j
    let _ := instTopK j
    let _ := instCSK j
    let _ := instGrpK j
    let _ := instLGK j
    let _ := instConnK j
    have hexp_comm :
        ∀ Y ∈ 𝔞 j, S_sub i ≤ Subgroup.centralizer ({lieExp (I := 𝓘(ℝ, E)) Y} : Set L) :=
      fun Y hY ↦ by
        rw [(φ i).range_le_iff_forall_lieExp_mem]
        intro XK
        rw [Subgroup.mem_centralizer_singleton_iff]
        have hmemX : lieMap (φ i) XK ∈ 𝔞 i := by
          rw [hφ_lie i]
          exact (eK i XK).2
        exact (commute_lieExp_of_lie_eq_zero (I := 𝓘(ℝ, E))
          (h𝔞_comm i j hij _ hmemX Y hY)).eq
    intro a ha
    have hsub_j : S_sub j ≤ Subgroup.centralizer ({a} : Set L) := by
      rw [(φ j).range_le_iff_forall_lieExp_mem]
      intro YK
      rw [Subgroup.mem_centralizer_singleton_iff]
      have hmemY : lieMap (φ j) YK ∈ 𝔞 j := by
        rw [hφ_lie j]
        exact (eK j YK).2
      exact (Subgroup.mem_centralizer_singleton_iff.mp (hexp_comm _ hmemY ha)).symm
    intro b hb
    exact (Subgroup.mem_centralizer_singleton_iff.mp (hsub_j hb)).symm
  let μ_hom : (∀ i : Fin m, S_sub i) →* L :=
    { toFun := fun f ↦ ((List.ofFn fun i : Fin m ↦ (f i : L)).prod : L)
      map_one' := by simp
      map_mul' := fun f g ↦ list_prod_ofFn_mul_of_commute (fun i ↦ (f i : L)) (fun i ↦ (g i : L))
        fun i j hij ↦ hS_comm j i hij.symm (f j).1 (f j).2 (g i).1 (g i).2 }
  have hμ_cont : Continuous μ_hom := by
    have heq : (μ_hom : (∀ i : Fin m, S_sub i) → L) = fun f ↦
        ((List.ofFn fun i : Fin m ↦ fun g : ∀ j, S_sub j ↦ (g i : L)).map (fun h ↦ h f)).prod := by
      funext f
      simp only [μ_hom, MonoidHom.coe_mk, OneHom.coe_mk, List.map_ofFn]
      rfl
    rw [heq]
    refine continuous_list_prod _ fun h hh ↦ ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hh
    exact continuous_subtype_val.comp (continuous_apply i)
  have hμ_single : ∀ (i : Fin m) (s : S_sub i), μ_hom (Pi.mulSingle i s) = (s : L) := fun i s ↦ by
    let f_s : ∀ j : Fin m, S_sub j := Pi.mulSingle i s
    exact (list_prod_ofFn_eq_of_forall_ne_one (fun j : Fin m ↦ (f_s j : L)) i
      fun j hj ↦ by
        dsimp only [f_s]
        rw [Pi.mulSingle_eq_of_ne hj, OneMemClass.coe_one]).trans
      (by
        dsimp only [f_s]
        rw [Pi.mulSingle_eq_same])
  have hexp_mem_S : ∀ (i : Fin m), ∀ X ∈ 𝔞 i, lieExp (I := 𝓘(ℝ, E)) X ∈ S_sub i :=
    fun i X hX ↦ by
      let _ := instNACG i
      let _ := instNS i
      let _ := instFD i
      let _ := instTopK i
      let _ := instCSK i
      let _ := instGrpK i
      let _ := instLGK i
      let _ : T2Space (K i) := (𝓘(ℝ, ES i)).t2Space_of_lieGroup ∞
      let YK := (eK i).symm ⟨X, hX⟩
      refine ⟨lieExp (I := 𝓘(ℝ, ES i)) YK, ?_⟩
      change φ i (lieExp (I := 𝓘(ℝ, ES i)) YK) = lieExp (I := 𝓘(ℝ, E)) X
      rw [map_lieExp (φ i) YK, hφ_lie i, LieHom.comp_apply, LieEquiv.coe_toLieHom,
        (eK i).apply_symm_apply]
      rfl
  have hμ_surj : Function.Surjective μ_hom := by
    rw [← MonoidHom.range_eq_top]
    have hexp_le : Subgroup.closure (Set.range (lieExp (I := 𝓘(ℝ, E)) (G := L))) ≤ μ_hom.range := by
      rw [Subgroup.closure_le]
      rintro _ ⟨W, rfl⟩
      let WD : D := ⟨W, hD_top ▸ LieSubmodule.mem_top W⟩
      let X_coord : Fin m → 𝔤 := fun i ↦
        ((LieAlgebra.IsSemisimple.equivPiSimpleIdeals ℝ D WD (eFin i) : D) : 𝔤)
      have hW_sum : ∑ i : Fin m, X_coord i = W := by
        have h1 := LieAlgebra.IsSemisimple.sum_equivPiSimpleIdeals (R := ℝ) (L := D) WD
        rw [← eFin.sum_comp] at h1
        have h2 := congrArg D.toSubmodule.subtype h1
        rwa [map_sum] at h2
      have hX_mem : ∀ i : Fin m, X_coord i ∈ 𝔞 i := fun i ↦
        ⟨(LieAlgebra.IsSemisimple.equivPiSimpleIdeals ℝ D WD (eFin i) : D),
          (LieAlgebra.IsSemisimple.equivPiSimpleIdeals ℝ D WD (eFin i)).2, rfl⟩
      have hX_lie : ∀ i j : Fin m, i ≠ j → ⁅X_coord i, X_coord j⁆ = 0 := fun i j hij ↦
        h𝔞_comm i j hij _ (hX_mem i) _ (hX_mem j)
      refine ⟨fun i ↦ ⟨lieExp (I := 𝓘(ℝ, E)) (X_coord i), hexp_mem_S i (X_coord i) (hX_mem i)⟩, ?_⟩
      rw [← hW_sum, lieExp_finset_sum_of_lie_eq_zero X_coord hX_lie]
      rfl
    rw [closure_range_lieExp_eq_top (I := 𝓘(ℝ, E)) (G := L)] at hexp_le
    exact top_unique hexp_le
  have hS_cent : ∀ i : Fin m, Subgroup.center (S_sub i) = ⊥ := fun i ↦ by
    rw [eq_bot_iff]
    intro z hz
    have hzL : z.1 ∈ Subgroup.center L := by
      rw [Subgroup.mem_center_iff]
      intro x
      obtain ⟨g, rfl⟩ := hμ_surj x
      have hcomm_all : ∀ y ∈ List.ofFn (fun j : Fin m ↦ (g j : L)), Commute z.1 y := by
        intro y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
        by_cases hji : j = i
        · subst hji
          change z.1 * (g j).1 = (g j).1 * z.1
          exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hz (g j)).symm
        · exact hS_comm i j (Ne.symm hji) z.1 z.2 (g j).1 (g j).2
      exact (commute_list_prod hcomm_all).symm.eq
    rw [hZ, Subgroup.mem_bot] at hzL
    exact Subgroup.mem_bot.mpr (Subtype.ext hzL)
  have hμ_inj : Function.Injective μ_hom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro f hf
    rw [Subgroup.mem_bot]
    ext i
    have hfi_cent : f i ∈ Subgroup.center (S_sub i) := by
      rw [Subgroup.mem_center_iff]
      intro y
      let c_pi : ∀ j : Fin m, S_sub j := ⁅f, Pi.mulSingle i y⁆
      have hc_eq : c_pi = Pi.mulSingle i ⁅f i, y⁆ := by
        funext j
        dsimp only [c_pi]
        let g_y : ∀ k : Fin m, S_sub k := Pi.mulSingle i y
        let g_c : ∀ k : Fin m, S_sub k := Pi.mulSingle i ⁅f i, y⁆
        change (f * g_y * f⁻¹ * g_y⁻¹) j = g_c j
        simp only [Pi.mul_apply, Pi.inv_apply, g_y, g_c]
        by_cases hji : j = i
        · subst hji
          rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
          rfl
        · rw [Pi.mulSingle_eq_of_ne hji, Pi.mulSingle_eq_of_ne hji]
          group
      have hμ1 : μ_hom c_pi = 1 := by
        dsimp only [c_pi]
        rw [map_commutatorElement, MonoidHom.mem_ker.mp hf, commutatorElement_def]
        group
      rw [hc_eq, hμ_single] at hμ1
      have hc_one : ⁅f i, y⁆ = 1 := Subtype.ext hμ1
      exact (commutatorElement_eq_one_iff_mul_comm.mp hc_one).symm
    rw [hS_cent i, Subgroup.mem_bot] at hfi_cent
    exact congrArg Subtype.val hfi_cent
  have hS_simple : ∀ i : Fin m, IsSimpleGroup (S_sub i) := fun i ↦ by
    let _ := instNACG i
    let _ := instNS i
    let _ := instFD i
    let _ := instTopK i
    let _ := instCSK i
    let _ := instGrpK i
    let _ := instLGK i
    let _ := instCompK i
    let _ := instConnK i
    have hK_simple : LieAlgebra.IsSimple ℝ (LeftInvariantDerivation 𝓘(ℝ, ES i) (K i)) :=
      isSimple_of_lieEquiv (h𝔞_simple i) (eK i).symm
    let ψ : K i →* S_sub i :=
      { toFun := fun k ↦ ⟨(φ i).toMonoidHom k, ⟨k, rfl⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b) }
    have hψ_surj : Function.Surjective ψ := by
      rintro ⟨_, ⟨k, rfl⟩⟩
      exact ⟨k, rfl⟩
    refine { exists_pair_ne := ?_, eq_bot_or_eq_top_of_normal := ?_ }
    · have _ := h𝔞_simple i
      have _ : Nontrivial (𝔞 i) := LieAlgebra.IsSimple.nontrivial ℝ (𝔞 i)
      obtain ⟨X, hX⟩ := exists_ne (0 : 𝔞 i)
      have hne_ops : oneParameterSubgroup (I := 𝓘(ℝ, E)) (G := L) X.1 ≠
          oneParameterSubgroup (I := 𝓘(ℝ, E)) (G := L) 0 := fun heq ↦
        hX (Subtype.ext (oneParameterSubgroup_injective (I := 𝓘(ℝ, E)) (G := L) heq))
      have hex_t : ∃ t : ℝ, lieExp (I := 𝓘(ℝ, E)) (t • X.1) ≠ 1 := by
        by_contra! hall
        apply hne_ops
        ext s
        obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective s
        rw [oneParameterSubgroup_apply, oneParameterSubgroup_apply, smul_zero, lieExp_zero]
        exact hall t
      obtain ⟨t, ht⟩ := hex_t
      exact ⟨⟨lieExp (I := 𝓘(ℝ, E)) (t • X.1), hexp_mem_S i _ ((𝔞 i).smul_mem t X.2)⟩, 1,
        fun h ↦ ht (congrArg Subtype.val h)⟩
    · intro N hN
      by_cases hN_bot : N = ⊥
      · exact Or.inl hN_bot
      right
      have hex_s : ∃ s ∈ N, s ≠ 1 := by
        by_contra! hall
        exact hN_bot (eq_bot_iff.mpr fun s hs ↦ Subgroup.mem_bot.mpr (hall s hs))
      obtain ⟨s, hsN, hs1⟩ := hex_s
      obtain ⟨k₀, hk₀⟩ := hψ_surj s
      let N' : Subgroup (K i) := N.comap ψ
      have _ : N'.Normal := Subgroup.Normal.comap hN ψ
      have hk₀_not_Z : ¬ N' ≤ Subgroup.center (K i) := fun hle ↦ by
        have hk₀N' : k₀ ∈ N' := by
          change ψ k₀ ∈ N
          rwa [hk₀]
        have hk₀Z : k₀ ∈ Subgroup.center (K i) := hle hk₀N'
        have hsZ : s ∈ Subgroup.center (S_sub i) := by
          rw [Subgroup.mem_center_iff]
          intro y
          obtain ⟨u, rfl⟩ := hψ_surj y
          rw [← hk₀, ← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hk₀Z u]
        rw [hS_cent i, Subgroup.mem_bot] at hsZ
        exact hs1 hsZ
      have hN'_top : N' = ⊤ :=
        eq_top_of_normal_not_le_center_of_lieAlgebra_isSimple hK_simple N' hk₀_not_Z
      rw [eq_top_iff]
      intro y _
      obtain ⟨u, rfl⟩ := hψ_surj y
      have hu : u ∈ N' := hN'_top ▸ Subgroup.mem_top u
      exact hu
  have _ : CompactSpace (∀ i : Fin m, S_sub i) := by
    have _ := hS_compSpace
    exact Pi.compactSpace
  let e_mul : (∀ i : Fin m, S_sub i) ≃ₜ* L :=
    continuousMulEquivOfBijectiveCompact ⟨μ_hom, hμ_cont⟩ ⟨hμ_inj, hμ_surj⟩
  exact ⟨m, S_sub, hS_closed, hS_compSpace, hS_conn, hS_simple, hS_lie, hS_cent, ⟨e_mul⟩⟩

end FiniteSimpleLieProduct

section ProjectiveSimpleLieProduct

private theorem list_prod_mulSingle_fin {n : ℕ} {S : Fin n → Type*} [∀ i, Group (S i)]
    (x : ∀ i, S i) :
    ∀ {l : List (Fin n)}, l.Nodup → ∀ j : Fin n,
      ((l.map fun i ↦ Pi.mulSingle i (x i)).prod) j = if j ∈ l then x j else 1
  | [], _, _ => by simp
  | a :: tl, hl, j => by
    obtain ⟨ha_notMem, htl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, list_prod_mulSingle_fin x htl j]
    by_cases hja : j = a
    · subst hja
      simp [ha_notMem]
    · simp [hja]

private theorem eq_subproduct_fin_of_normal {n : ℕ} (S : Fin n → Type*) [∀ i, Group (S i)]
    [∀ i, IsSimpleGroup (S i)] (hZ : ∀ i, Subgroup.center (S i) = ⊥)
    (N : Subgroup (∀ i, S i)) [hN_norm : N.Normal] :
    ∃ J : Set (Fin n), ∀ x : ∀ i, S i, x ∈ N ↔ ∀ i, i ∉ J → x i = 1 := by
  let J : Set (Fin n) := {i : Fin n | ∃ x ∈ N, x i ≠ 1}
  have hsingle_mem : ∀ i ∈ J, ∀ s : S i, Pi.mulSingle i s ∈ N := by
    rintro i ⟨x₀, hx₀N, hx₀i⟩ s
    have hnot_center : x₀ i ∉ Subgroup.center (S i) := fun hc ↦
      hx₀i (Subgroup.mem_bot.mp (hZ i ▸ hc))
    have hex_nc : ∃ t : S i, t * x₀ i ≠ x₀ i * t := by
      by_contra! hall
      exact hnot_center (Subgroup.mem_center_iff.mpr hall)
    obtain ⟨t, ht⟩ := hex_nc
    let c : S i := ⁅x₀ i, t⁆
    have hc_ne : c ≠ 1 := fun hc1 ↦ ht (commutatorElement_eq_one_iff_mul_comm.mp hc1).symm
    let g : ∀ j, S j := Pi.mulSingle i t
    have hz_mem : x₀ * (g * x₀⁻¹ * g⁻¹) ∈ N :=
      N.mul_mem hx₀N (hN_norm.conj_mem x₀⁻¹ (N.inv_mem hx₀N) g)
    have hz_eq : x₀ * (g * x₀⁻¹ * g⁻¹) = Pi.mulSingle i c := by
      ext j
      by_cases hji : j = i
      · subst hji
        simp [g, c, commutatorElement_def, mul_assoc]
      · simp [g, hji]
    have hc_mem : Pi.mulSingle i c ∈ N := hz_eq ▸ hz_mem
    let K : Subgroup (S i) :=
      { carrier := {y : S i | Pi.mulSingle i y ∈ N}
        one_mem' := by simp
        mul_mem' := fun {a b} ha hb ↦ by
          change Pi.mulSingle i (a * b) ∈ N
          rw [Pi.mulSingle_mul]
          exact N.mul_mem ha hb
        inv_mem' := fun {a} ha ↦ by
          change Pi.mulSingle i a⁻¹ ∈ N
          rw [Pi.mulSingle_inv]
          exact N.inv_mem ha }
    have _ : K.Normal :=
      { conj_mem := fun k hk u ↦ by
          change Pi.mulSingle i (u * k * u⁻¹) ∈ N
          rw [Pi.mulSingle_mul, Pi.mulSingle_mul, Pi.mulSingle_inv]
          exact hN_norm.conj_mem _ hk (Pi.mulSingle i u) }
    have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
      have hcK : c ∈ K := hc_mem
      exact hc_ne (Subgroup.mem_bot.mp (hbot ▸ hcK))
    have hK_top : K = ⊤ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal K).resolve_left hK_ne_bot
    have hsK : s ∈ K := hK_top ▸ Subgroup.mem_top s
    exact hsK
  refine ⟨J, fun x ↦ ⟨fun hx i hi ↦ by_contra fun hne ↦ hi ⟨x, hx, hne⟩, fun hx ↦ ?_⟩⟩
  classical
  let l : List (Fin n) := (Finset.univ.filter (· ∈ J)).toList
  have hl_nodup : l.Nodup := Finset.nodup_toList _
  have hyN : (l.map fun i ↦ Pi.mulSingle i (x i)).prod ∈ N := by
    refine N.list_prod_mem fun z hz ↦ ?_
    obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hz
    exact hsingle_mem i (Finset.mem_filter.mp (Finset.mem_toList.mp hi_mem)).2 (x i)
  have heq : (l.map fun i ↦ Pi.mulSingle i (x i)).prod = x := by
    ext i
    rw [list_prod_mulSingle_fin x hl_nodup i]
    by_cases hiJ : i ∈ J
    · have hil : i ∈ l := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiJ⟩)
      simp [hil]
    · have hil : i ∉ l := fun h ↦ hiJ (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2
      simp [hil, hx i hiJ]
  exact heq ▸ hyN

private theorem surjective_commutator_quotient {G : Type*} [Group G] (hcomm : commutator G = ⊤)
    (N : Subgroup G) [N.Normal] :
    commutator (G ⧸ N) = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hg : g ∈ commutator G := hcomm ▸ Subgroup.mem_top g
  have hmap : (commutator G).map (QuotientGroup.mk' N) ≤ commutator (G ⧸ N) := by
    rw [commutator_eq_closure, MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    rw [map_commutatorElement, SetLike.mem_coe, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact hmap ⟨g, hg, rfl⟩

/-- **Constructive proof of the central-quotient product theorem for semisimple connected compact
groups**: for every `IsSemisimpleConnectedCompact G`, `Subgroup.center G` is totally disconnected
and `G ⧸ Subgroup.center G` is topologically isomorphic to a product `∀ i, S i` of compact,
connected, center-free, abstractly simple finite-dimensional smooth real Lie groups. -/
theorem semisimple_connected_compact_quotient_center_proof (G : Type u) [Group G]
    [TopologicalSpace G] (hG : IsSemisimpleConnectedCompact G) :
    TotallyDisconnectedSpace (Subgroup.center G) ∧
      ∃ (I : Type u) (S : I → Type u) (_ : ∀ i, Group (S i)) (_ : ∀ i, TopologicalSpace (S i))
        (_ : ∀ i, IsTopologicalGroup (S i)) (_ : ∀ i, CompactSpace (S i))
        (_ : ∀ i, ConnectedSpace (S i)) (_ : ∀ i, IsSimpleGroup (S i)),
        (∀ i, IsFiniteDimRealLieGroup (S i)) ∧
        (∀ i, Subgroup.center (S i) = ⊥) ∧
        Nonempty ((G ⧸ Subgroup.center G) ≃ₜ* ∀ i, S i) := by
  have _ : IsTopologicalGroup G := hG.isTopologicalGroup
  have _ : CompactSpace G := hG.compactSpace
  have _ : T2Space G := hG.t2Space
  have _ : ConnectedSpace G := hG.connectedSpace
  have hcommG : commutator G = ⊤ := hG.commutator_eq_top
  let JG := {N : Subgroup G // N.IsLieQuotientKernel}
  have hZ_td : TotallyDisconnectedSpace (Subgroup.center G) := by
    let F_Z : JG → Type u := fun j ↦
      let _ : j.1.Normal := j.2.normal
      Subgroup.center (G ⧸ j.1)
    let instTopZ : ∀ j : JG, TopologicalSpace (F_Z j) := fun j ↦
      let _ : j.1.Normal := j.2.normal
      inferInstance
    have hTD_Z : ∀ j : JG, TotallyDisconnectedSpace (F_Z j) := fun j ↦ by
      let _ : j.1.Normal := j.2.normal
      have _ : CompactSpace (G ⧸ j.1) := Quotient.compactSpace
      have _ : ConnectedSpace (G ⧸ j.1) :=
        (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
      have hcommQ := surjective_commutator_quotient hcommG j.1
      have _ : Finite (F_Z j) :=
        lie_finite_center_of_commutator_eq_top j.2.isFiniteDimRealLieGroup hcommQ
      have _ : T2Space (G ⧸ j.1) := j.2.isFiniteDimRealLieGroup.t2Space
      have _ : DiscreteTopology (F_Z j) := Finite.instDiscreteTopology
      exact inferInstance
    let embZ : Subgroup.center G → ∀ j : JG, F_Z j := fun z j ↦
      let _ : j.1.Normal := j.2.normal
      ⟨QuotientGroup.mk z.1, by
        rw [Subgroup.mem_center_iff]
        intro q
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.mp z.2 g]⟩
    have hembZ_cont : Continuous embZ := continuous_pi fun j ↦ by
      let _ : j.1.Normal := j.2.normal
      exact (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
    have hembZ_inj : Function.Injective embZ := fun a b hab ↦ Subtype.ext <| by
      by_contra hne
      have h1ne : a.1⁻¹ * b.1 ≠ 1 := fun h1 ↦ hne (inv_mul_eq_one.mp h1)
      obtain ⟨N, hN, hNU⟩ := peterWeyl_exists_isLieQuotientKernel_subset_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds h1ne.symm)
      let _ : N.Normal := hN.normal
      have heqQ : (QuotientGroup.mk a.1 : G ⧸ N) = QuotientGroup.mk b.1 :=
        congrArg Subtype.val (congrFun hab ⟨N, hN⟩)
      exact hNU (QuotientGroup.eq.mp heqQ) rfl
    exact ⟨fun s _ hs _ hx _ hy ↦ hembZ_inj <|
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (embZ '' s) (Set.subset_univ _)
        (hs.image embZ hembZ_cont.continuousOn) ⟨_, hx, rfl⟩ ⟨_, hy, rfl⟩⟩
  refine ⟨hZ_td, ?_⟩
  let ZG := Subgroup.center G
  have _ : IsClosed (ZG : Set G) := Subgroup.isClosed_center
  let H := G ⧸ ZG
  have _ : CompactSpace H := Quotient.compactSpace
  have _ : T2Space H := inferInstance
  have _ : ConnectedSpace H :=
    (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
  have hcommH : commutator H = ⊤ := surjective_commutator_quotient hcommG ZG
  have hZH_bot : Subgroup.center H = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hcomm_Z : ∀ x : G, ⁅g, x⁆ ∈ ZG := fun x ↦ by
      have hq1 : (QuotientGroup.mk ⁅g, x⁆ : H) = 1 := by
        rw [← QuotientGroup.mk'_apply, map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp hq (QuotientGroup.mk x)).symm
      exact (QuotientGroup.eq_one_iff ⁅g, x⁆).mp hq1
    let ψ : G → ZG := fun x ↦ ⟨⁅g, x⁆, hcomm_Z x⟩
    have hψ_cont : Continuous ψ :=
      (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_inv).subtype_mk _
    have hψ_const : ∀ x : G, ψ x = ψ 1 := fun x ↦
      TotallyDisconnectedSpace.isTotallyDisconnected_univ (Set.range ψ) (Set.subset_univ _)
        (isPreconnected_range hψ_cont) ⟨x, rfl⟩ ⟨1, rfl⟩
    have hgZ : g ∈ ZG := by
      rw [Subgroup.mem_center_iff]
      intro x
      have h1 : ⁅g, x⁆ = 1 := by
        have hx := congrArg Subtype.val (hψ_const x)
        simpa [ψ] using hx
      exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff g).mpr hgZ)
  let JH := {M : Subgroup H // M.IsLieQuotientKernel}
  obtain ⟨M₀, hM₀, _⟩ :=
    peterWeyl_exists_isLieQuotientKernel_subset_nhds (G := H) Filter.univ_mem
  have _ : Nonempty JH := ⟨⟨M₀, hM₀⟩⟩
  let M' : JH → Subgroup H := fun m ↦
    let _ : m.1.Normal := m.2.normal
    (Subgroup.center (H ⧸ m.1)).comap (QuotientGroup.mk' m.1)
  have hM'_prop : ∀ m : JH,
      let _ : m.1.Normal := m.2.normal
      (M' m).IsLieQuotientKernel ∧
        let _ : (M' m).Normal := Subgroup.Normal.comap inferInstance (QuotientGroup.mk' m.1)
        Subgroup.center (H ⧸ M' m) = ⊥ := fun m ↦ by
    let _ : m.1.Normal := m.2.normal
    let _ : (M' m).Normal := Subgroup.Normal.comap inferInstance (QuotientGroup.mk' m.1)
    let Q := H ⧸ m.1
    have _ : CompactSpace Q := Quotient.compactSpace
    have _ : ConnectedSpace Q :=
      (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
    have _ : T2Space Q := m.2.isFiniteDimRealLieGroup.t2Space
    have _ : IsTopologicalGroup Q := m.2.isFiniteDimRealLieGroup.isTopologicalGroup
    have hcommQ : commutator Q = ⊤ := surjective_commutator_quotient hcommH m.1
    have _ : Finite (Subgroup.center Q) :=
      lie_finite_center_of_commutator_eq_top m.2.isFiniteDimRealLieGroup hcommQ
    have _ : DiscreteTopology (Subgroup.center Q) := Finite.instDiscreteTopology
    have hM'_cl : IsClosed (M' m : Set H) :=
      Subgroup.isClosed_center.preimage QuotientGroup.continuous_mk
    have hQ_quot_lie : IsFiniteDimRealLieGroup (Q ⧸ Subgroup.center Q) :=
      m.2.isFiniteDimRealLieGroup.quotient_discrete (Subgroup.center Q)
    have _ : T2Space (Q ⧸ Subgroup.center Q) := hQ_quot_lie.t2Space
    let f_hom : H ⧸ M' m →* Q ⧸ Subgroup.center Q :=
      QuotientGroup.lift (M' m)
        ((QuotientGroup.mk' (Subgroup.center Q)).comp (QuotientGroup.mk' m.1))
        fun x hx ↦ by
          rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff]
          exact hx
    have hf_cont : Continuous f_hom :=
      (QuotientGroup.isQuotientMap_mk (M' m)).continuous_iff.mpr
        (QuotientGroup.continuous_mk.comp QuotientGroup.continuous_mk)
    have _ : CompactSpace (H ⧸ M' m) := Quotient.compactSpace
    have hf_bij : Function.Bijective f_hom := by
      refine ⟨?_, fun w ↦ ?_⟩
      · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro u hu
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
        exact (QuotientGroup.eq_one_iff x).mpr
          ((QuotientGroup.eq_one_iff (QuotientGroup.mk x : Q)).mp (MonoidHom.mem_ker.mp hu))
      · obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective w
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk x, rfl⟩
    let e_iso : (H ⧸ M' m) ≃ₜ* (Q ⧸ Subgroup.center Q) :=
      continuousMulEquivOfBijectiveCompact ⟨f_hom, hf_cont⟩ hf_bij
    have hLie_M' : IsFiniteDimRealLieGroup (H ⧸ M' m) :=
      hQ_quot_lie.of_continuousMulEquiv e_iso
    have hZQ_quot : Subgroup.center (Q ⧸ Subgroup.center Q) = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective w
      have hcomm_ZQ : ∀ y : Q, ⁅q, y⁆ ∈ Subgroup.center Q := fun y ↦ by
        have h1 : (QuotientGroup.mk ⁅q, y⁆ : Q ⧸ Subgroup.center Q) = 1 := by
          rw [← QuotientGroup.mk'_apply, map_commutatorElement]
          exact commutatorElement_eq_one_iff_mul_comm.mpr
            (Subgroup.mem_center_iff.mp hw (QuotientGroup.mk y)).symm
        exact (QuotientGroup.eq_one_iff ⁅q, y⁆).mp h1
      let ψQ : Q → Subgroup.center Q := fun y ↦ ⟨⁅q, y⁆, hcomm_ZQ y⟩
      have hψQ_cont : Continuous ψQ :=
        (((continuous_const.mul continuous_id).mul continuous_const).mul
          continuous_inv).subtype_mk _
      have hψQ_eq : ∀ y : Q, ψQ y = ψQ 1 := fun y ↦
        TotallyDisconnectedSpace.isTotallyDisconnected_univ (Set.range ψQ) (Set.subset_univ _)
          (isPreconnected_range hψQ_cont) ⟨y, rfl⟩ ⟨1, rfl⟩
      have hqZ : q ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]
        intro y
        have h1 : ⁅q, y⁆ = 1 := by
          have hy := congrArg Subtype.val (hψQ_eq y)
          simpa [ψQ] using hy
        exact (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
      exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff q).mpr hqZ)
    have hZM'_bot : Subgroup.center (H ⧸ M' m) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have heu : e_iso u ∈ Subgroup.center (Q ⧸ Subgroup.center Q) := by
        rw [Subgroup.mem_center_iff]
        intro v
        rw [← e_iso.apply_symm_apply v, ← map_mul, ← map_mul,
          Subgroup.mem_center_iff.mp hu (e_iso.symm v)]
      rw [hZQ_quot, Subgroup.mem_bot] at heu
      exact Subgroup.mem_bot.mpr (e_iso.injective (heu.trans (map_one e_iso).symm))
    exact ⟨⟨isCompact_iff_compactSpace.mp hM'_cl.isCompact,
      ⟨Subgroup.Normal.comap inferInstance (QuotientGroup.mk' m.1), hLie_M'⟩⟩, hZM'_bot⟩
  have hM'_mono : ∀ {m₁ m₂ : JH}, m₁.1 ≤ m₂.1 → M' m₁ ≤ M' m₂ := fun {m₁ m₂} hle x hx ↦ by
    let _ : m₁.1.Normal := m₁.2.normal
    let _ : m₂.1.Normal := m₂.2.normal
    let tr := QuotientGroup.map m₁.1 m₂.1 (MonoidHom.id H) hle
    change (QuotientGroup.mk x : H ⧸ m₂.1) ∈ Subgroup.center (H ⧸ m₂.1)
    rw [Subgroup.mem_center_iff]
    intro q₂
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hx1 : (QuotientGroup.mk x : H ⧸ m₁.1) ∈ Subgroup.center (H ⧸ m₁.1) := hx
    have htr_eq : ∀ z : H, tr (QuotientGroup.mk z) = QuotientGroup.mk z := fun _ ↦ rfl
    rw [← htr_eq y, ← htr_eq x, ← map_mul, ← map_mul,
      Subgroup.mem_center_iff.mp hx1 (QuotientGroup.mk y)]
  have hcofinal : ∀ {U : Set H}, IsOpen U → (1 : H) ∈ U →
      ∃ (K : Subgroup H) (hK : K.IsLieQuotientKernel),
        (let _ : K.Normal := hK.normal
         Subgroup.center (H ⧸ K) = ⊥) ∧ (K : Set H) ⊆ U := by
    intro U hU_open h1U
    by_contra! hall
    let C : JH → Set H := fun m ↦ (M' m : Set H) ∩ Uᶜ
    have hC_cl : ∀ m : JH, IsClosed (C m) := fun m ↦ by
      let h1 := (hM'_prop m).1
      let _ : (M' m).Normal := h1.normal
      have _ : CompactSpace (M' m) := h1.compactSpace
      have hcomp : IsCompact (M' m : Set H) := isCompact_iff_compactSpace.mpr inferInstance
      exact hcomp.isClosed.inter hU_open.isClosed_compl
    have hC_ne : ∀ m : JH, (C m).Nonempty := fun m ↦ by
      by_contra hempty
      have hsub : (M' m : Set H) ⊆ U := fun x hx ↦ by
        by_contra hxU
        exact hempty ⟨x, hx, hxU⟩
      exact hall (M' m) (hM'_prop m).1 (hM'_prop m).2 hsub
    have hC_dir : Directed (· ⊇ ·) C := fun m₁ m₂ ↦ by
      let m₃ : JH := ⟨m₁.1 ⊓ m₂.1, Subgroup.IsLieQuotientKernel.inf m₁.2 m₂.2⟩
      exact ⟨m₃,
        fun x hx ↦ ⟨hM'_mono inf_le_left hx.1, hx.2⟩,
        fun x hx ↦ ⟨hM'_mono inf_le_right hx.1, hx.2⟩⟩
    obtain ⟨x₀, hx₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
      hC_dir hC_ne (fun m ↦ (hC_cl m).isCompact) hC_cl
    have hx₀_U : x₀ ∉ U := (Set.mem_iInter.mp hx₀ ⟨M₀, hM₀⟩).2
    have hx₀_Z : x₀ ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff]
      intro y
      by_contra hne
      have hcomm_ne : ⁅x₀, y⁆ ≠ 1 := fun h1 ↦
        hne (commutatorElement_eq_one_iff_mul_comm.mp h1).symm
      obtain ⟨M, hM, hMU⟩ := peterWeyl_exists_isLieQuotientKernel_subset_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds hcomm_ne.symm)
      let _ : M.Normal := hM.normal
      have hxM' : x₀ ∈ M' ⟨M, hM⟩ := (Set.mem_iInter.mp hx₀ ⟨M, hM⟩).1
      have hqZ : (QuotientGroup.mk x₀ : H ⧸ M) ∈ Subgroup.center (H ⧸ M) := hxM'
      have hcommM : (QuotientGroup.mk ⁅x₀, y⁆ : H ⧸ M) = 1 := by
        rw [← QuotientGroup.mk'_apply, map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp hqZ (QuotientGroup.mk y)).symm
      exact hMU ((QuotientGroup.eq_one_iff ⁅x₀, y⁆).mp hcommM) rfl
    rw [hZH_bot, Subgroup.mem_bot] at hx₀_Z
    exact hx₀_U (hx₀_Z ▸ h1U)
  let I : Type u :=
    {P : Subgroup H //
      ∃ (_ : P.Normal),
        IsClosed (P : Set H) ∧
        IsSimpleGroup (H ⧸ P) ∧
        IsFiniteDimRealLieGroup (H ⧸ P) ∧
        Subgroup.center (H ⧸ P) = ⊥}
  let instNormI : ∀ i : I, i.1.Normal := fun i ↦ i.2.choose
  let S : I → Type u := fun i ↦ H ⧸ i.1
  let instGrpS : ∀ i : I, Group (S i) := fun i ↦
    let _ := instNormI i
    inferInstance
  let instTopS : ∀ i : I, TopologicalSpace (S i) := fun i ↦ QuotientGroup.instTopologicalSpace i.1
  let instTopGrpS : ∀ i : I, @IsTopologicalGroup (S i) (instTopS i) (instGrpS i) := fun i ↦
    let _ := instNormI i
    inferInstance
  let instCompS : ∀ i : I, @CompactSpace (S i) (instTopS i) := fun _ ↦ Quotient.compactSpace
  let instConnS : ∀ i : I, @ConnectedSpace (S i) (instTopS i) := fun i ↦
    (QuotientGroup.mk_surjective (s := i.1)).connectedSpace QuotientGroup.continuous_mk
  let instSimpleS : ∀ i : I, @IsSimpleGroup (S i) (instGrpS i) := fun i ↦ i.2.choose_spec.2.1
  have hLieS : ∀ i : I, @IsFiniteDimRealLieGroup (S i) (instGrpS i) (instTopS i) :=
    fun i ↦ i.2.choose_spec.2.2.1
  have hZS : ∀ i : I, @Subgroup.center (S i) (instGrpS i) = ⊥ := fun i ↦ i.2.choose_spec.2.2.2
  have instT2S : ∀ i : I, @T2Space (S i) (instTopS i) := fun i ↦ (hLieS i).t2Space
  let Φ_hom : H →* ∀ i : I, S i :=
    { toFun := fun h i ↦ QuotientGroup.mk h
      map_one' := funext fun i ↦ by
        let _ := instNormI i
        rfl
      map_mul' := fun a b ↦ funext fun i ↦ by
        let _ := instNormI i
        rfl }
  have hΦ_cont : Continuous Φ_hom :=
    continuous_pi fun i ↦ QuotientGroup.continuous_mk
  have hΦ_inj : Function.Injective Φ_hom := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    by_contra hne
    obtain ⟨K, hK_lie, hZK_bot, hKU⟩ :=
      hcofinal isClosed_singleton.isOpen_compl (Ne.symm hne)
    let _ : K.Normal := hK_lie.normal
    have _ : CompactSpace (H ⧸ K) := Quotient.compactSpace
    have _ : ConnectedSpace (H ⧸ K) :=
      (QuotientGroup.mk_surjective).connectedSpace QuotientGroup.continuous_mk
    obtain ⟨m, F_sub, _, hF_comp, hF_conn, hF_simple, hF_lie, hF_Z, ⟨eF⟩⟩ :=
      lie_semisimple_center_eq_bot_equiv_pi hK_lie.isFiniteDimRealLieGroup hZK_bot
    have hmk_ne : (QuotientGroup.mk h : H ⧸ K) ≠ 1 := fun h1 ↦
      hKU ((QuotientGroup.eq_one_iff h).mp h1) rfl
    have htuple_ne : eF.symm (QuotientGroup.mk h) ≠ 1 := fun h1 ↦
      hmk_ne (eF.symm.injective (h1.trans (map_one eF.symm).symm))
    have hex_k : ∃ k : Fin m, eF.symm (QuotientGroup.mk h) k ≠ 1 := by
      by_contra! hall
      exact htuple_ne (funext hall)
    obtain ⟨k, hk_ne⟩ := hex_k
    let proj_k : (∀ j : Fin m, F_sub j) →* F_sub k :=
      Pi.evalMonoidHom (fun j : Fin m ↦ ↥(F_sub j)) k
    let p_k : H →* F_sub k :=
      proj_k.comp (eF.symm.toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' K))
    have hp_cont : Continuous p_k :=
      (continuous_apply k).comp (eF.symm.continuous.comp QuotientGroup.continuous_mk)
    have hp_surj : Function.Surjective p_k := fun y ↦ by
      classical
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (eF (Pi.mulSingle k y))
      refine ⟨x, ?_⟩
      change (eF.symm (QuotientGroup.mk x)) k = y
      rw [hx, eF.symm_apply_apply]
      simp
    let P_k : Subgroup H := p_k.ker
    have _ : P_k.Normal := p_k.normal_ker
    have _ : T2Space (F_sub k) := (hF_lie k).t2Space
    have hPk_cl : IsClosed (P_k : Set H) := isClosed_singleton.preimage hp_cont
    have _ : CompactSpace (H ⧸ P_k) := Quotient.compactSpace
    let lift_k : H ⧸ P_k →* F_sub k := QuotientGroup.kerLift p_k
    have hlift_cont : Continuous lift_k :=
      (QuotientGroup.isQuotientMap_mk P_k).continuous_iff.mpr hp_cont
    have hlift_bij : Function.Bijective lift_k :=
      ⟨QuotientGroup.kerLift_injective p_k, fun y ↦ by
        obtain ⟨x, rfl⟩ := hp_surj y
        exact ⟨QuotientGroup.mk x, rfl⟩⟩
    let ePk : (H ⧸ P_k) ≃ₜ* F_sub k :=
      continuousMulEquivOfBijectiveCompact ⟨lift_k, hlift_cont⟩ hlift_bij
    have hSimple_Pk : IsSimpleGroup (H ⧸ P_k) := by
      have _ := hF_simple k
      exact ePk.toMulEquiv.isSimpleGroup
    have hLie_Pk : IsFiniteDimRealLieGroup (H ⧸ P_k) :=
      (hF_lie k).of_continuousMulEquiv ePk
    have hZ_Pk : Subgroup.center (H ⧸ P_k) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      have heu : ePk u ∈ Subgroup.center (F_sub k) := by
        rw [Subgroup.mem_center_iff]
        intro v
        rw [← ePk.apply_symm_apply v, ← map_mul, ← map_mul,
          Subgroup.mem_center_iff.mp hu (ePk.symm v)]
      rw [hF_Z k, Subgroup.mem_bot] at heu
      exact Subgroup.mem_bot.mpr (ePk.injective (heu.trans (map_one ePk).symm))
    let i_k : I := ⟨P_k, ⟨inferInstance, hPk_cl, hSimple_Pk, hLie_Pk, hZ_Pk⟩⟩
    have hΦ_ik : Φ_hom h i_k = 1 := congrFun (MonoidHom.mem_ker.mp hh) i_k
    have hh_Pk : h ∈ P_k := (QuotientGroup.eq_one_iff h).mp hΦ_ik
    exact hk_ne hh_Pk
  have hfin_surj : ∀ (n : ℕ) (f : Fin n ↪ I),
      Function.Surjective (fun h : H ↦ fun r : Fin n ↦ Φ_hom h (f r)) := by
    intro n
    induction n with
    | zero =>
      intro f y
      exact ⟨1, funext fun r ↦ r.elim0⟩
    | succ n ih =>
      intro f y
      let f_tail : Fin n ↪ I :=
        ⟨fun r ↦ f r.succ, fun a b hab ↦ Fin.succ_injective n (f.injective hab)⟩
      let π_tail : H →* ∀ r : Fin n, S (f_tail r) :=
        { toFun := fun h r ↦ Φ_hom h (f_tail r)
          map_one' := funext fun r ↦ by
            let _ := instNormI (f_tail r)
            rfl
          map_mul' := fun a b ↦ funext fun r ↦ by
            let _ := instNormI (f_tail r)
            rfl }
      have htail_surj : Function.Surjective π_tail := ih f_tail
      let _ := instNormI (f 0)
      let K_head : Subgroup H := (f 0).1
      let N_tail : Subgroup (∀ r : Fin n, S (f_tail r)) := K_head.map π_tail
      have _ : N_tail.Normal := Subgroup.Normal.map inferInstance π_tail htail_surj
      obtain ⟨J₀, hJ₀⟩ := eq_subproduct_fin_of_normal (fun r : Fin n ↦ S (f_tail r))
        (fun r ↦ hZS (f_tail r)) N_tail
      have hJ₀_univ : ∀ r : Fin n, r ∈ J₀ := fun r ↦ by
        by_contra hr_not
        have hle_ker : K_head ≤ (f_tail r).1 := fun h hh ↦ by
          let _ := instNormI (f_tail r)
          have hmem : π_tail h ∈ N_tail := ⟨h, hh, rfl⟩
          have hr1 : π_tail h r = 1 := (hJ₀ (π_tail h)).mp hmem r hr_not
          exact (QuotientGroup.eq_one_iff h).mp hr1
        let _ := instNormI (f_tail r)
        let img_N : Subgroup (S (f 0)) := (f_tail r).1.map (QuotientGroup.mk' K_head)
        have _ : img_N.Normal :=
          Subgroup.Normal.map inferInstance (QuotientGroup.mk' K_head) QuotientGroup.mk_surjective
        have _ : IsSimpleGroup (S (f 0)) := instSimpleS (f 0)
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal img_N with hbot | htop
        · have hrev : (f_tail r).1 ≤ K_head := fun x hx ↦ by
            have hmem : (QuotientGroup.mk x : S (f 0)) ∈ img_N := ⟨x, hx, rfl⟩
            rw [hbot, Subgroup.mem_bot] at hmem
            exact (QuotientGroup.eq_one_iff x).mp hmem
          have heq_sub : K_head = (f_tail r).1 := le_antisymm hle_ker hrev
          have heq_I : f 0 = f r.succ := Subtype.ext heq_sub
          exact Fin.succ_ne_zero r (f.injective heq_I).symm
        · have htop_sub : (f_tail r).1 = ⊤ := eq_top_iff.mpr fun x _ ↦ by
            have hmem : (QuotientGroup.mk x : S (f 0)) ∈ img_N := htop ▸ Subgroup.mem_top _
            obtain ⟨z, hz, hzx⟩ := hmem
            have hrel : z⁻¹ * x ∈ K_head := QuotientGroup.eq.mp hzx
            have hzx_eq : x = z * (z⁻¹ * x) := by group
            exact hzx_eq ▸ (f_tail r).1.mul_mem hz (hle_ker hrel)
          have _ : IsSimpleGroup (S (f_tail r)) := instSimpleS (f_tail r)
          obtain ⟨a, b, hab⟩ := exists_pair_ne (S (f_tail r))
          obtain ⟨ga, rfl⟩ := QuotientGroup.mk_surjective a
          obtain ⟨gb, rfl⟩ := QuotientGroup.mk_surjective b
          have hrel : ga⁻¹ * gb ∈ (f_tail r).1 := htop_sub ▸ Subgroup.mem_top _
          exact hab (QuotientGroup.eq.mpr hrel)
      have hN_tail_top : ∀ w : ∀ r : Fin n, S (f_tail r), w ∈ N_tail := fun w ↦
        (hJ₀ w).mpr fun r hr ↦ (hr (hJ₀_univ r)).elim
      obtain ⟨h₀, hh₀⟩ := QuotientGroup.mk_surjective (y 0)
      let w_target : ∀ r : Fin n, S (f_tail r) := (π_tail h₀)⁻¹ * fun r : Fin n ↦ y r.succ
      obtain ⟨k, hk_head, hk_tail⟩ := hN_tail_top w_target
      refine ⟨h₀ * k, funext (Fin.cases ?_ fun r ↦ ?_)⟩
      · change (QuotientGroup.mk (h₀ * k) : S (f 0)) = y 0
        rw [← QuotientGroup.mk'_apply, map_mul, QuotientGroup.mk'_apply, hh₀,
          QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff k).mpr hk_head, mul_one]
      · change π_tail (h₀ * k) r = y r.succ
        have hmul : π_tail (h₀ * k) = fun r : Fin n ↦ y r.succ := by
          rw [map_mul, hk_tail]
          dsimp only [w_target]
          rw [mul_inv_cancel_left]
        exact congrFun hmul r
  have hΦ_surj : Function.Surjective Φ_hom := by
    have hcl_rng : IsClosed (Set.range Φ_hom) := (isCompact_range hΦ_cont).isClosed
    have hdense : Dense (Set.range Φ_hom) := fun x ↦ by
      rw [mem_closure_iff_nhds]
      intro W hW
      rw [nhds_pi, Filter.mem_pi'] at hW
      obtain ⟨F, V, hV, hFV⟩ := hW
      classical
      let n : ℕ := Fintype.card F
      let eF : Fin n ≃ F := (Fintype.equivFin F).symm
      let f_emb : Fin n ↪ I := ⟨fun r ↦ (eF r).1, fun a b hab ↦ eF.injective (Subtype.ext hab)⟩
      obtain ⟨h, hh⟩ := hfin_surj n f_emb (fun r ↦ x (f_emb r))
      refine ⟨Φ_hom h, hFV fun i hiF ↦ ?_, ⟨h, rfl⟩⟩
      let r : Fin n := eF.symm ⟨i, hiF⟩
      have hfr : f_emb r = i := by
        change (eF (eF.symm ⟨i, hiF⟩)).1 = i
        rw [eF.apply_symm_apply]
      have heq_i : Φ_hom h i = x i := by
        rw [← hfr]
        exact congrFun hh r
      rw [heq_i]
      exact mem_of_mem_nhds (hV i)
    intro x
    have hx_mem : x ∈ Set.range Φ_hom := hcl_rng.closure_eq ▸ hdense x
    exact hx_mem
  let e_final : H ≃ₜ* ∀ i : I, S i :=
    continuousMulEquivOfBijectiveCompact ⟨Φ_hom, hΦ_cont⟩ ⟨hΦ_inj, hΦ_surj⟩
  exact ⟨I, S, instGrpS, instTopS, instTopGrpS, instCompS, instConnS, instSimpleS,
    hLieS, hZS, ⟨e_final⟩⟩

end ProjectiveSimpleLieProduct

end TopologicalGroup
