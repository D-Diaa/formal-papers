module

public import PaperLib.RingTheory.FinitisticDimension.FlatDimension
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Flat Finitistic Dimension Bound for Pullbacks along a Field

This module establishes the Wang–Kim–Xiong flat finitistic dimension descent theorem for a
Milnor/Cartesian pullback square `H = T ×_{T/I} F` where `I` is a common ideal of a
commutative ring `T` and a subring `H ≤ T` such that `F = H ⧸ (I ∩ H)` is a field (equivalently,
`I ∩ H` is a maximal ideal of `H`). Notably, `T ⧸ I` is not assumed to be a field.

## Main declarations

* `Module.flat_of_pullback_subring`: flat-module patching criterion for a `1`-step flat
  presentation `0 → K → P → A → 0` over `H` whose base change to `T` stays exact with `T ⊗[H] A`
  flat over `T`.
* `Module.hasFlatDimensionLE_of_pullback_subring`: Wang–Kim–Xiong pullback bound in terms of
  `Module.HasFlatDimensionLE`.
* `Module.flatDimension_le_of_pullback_subring`: `Module.flatDimension` formulation of the same
  pullback bound.
* `Module.hasFlatDimensionLE_of_pullback_field`: variant stated directly for a surjective ring
  homomorphism `π : H →+* F` onto a field `F` with kernel `I.comap H.subtype`.
* `Module.pullbackDiagRatSubring`, `Module.hasFlatDimensionLE_zero_pullbackDiagRatSubring`:
  nontrivial witness with `T = ℚ × ℚ`, `I = ⊥`, and `H = Δ(ℚ) ⊊ T` where `T ⧸ I` is not a field.
-/

@[expose] public section

universe u v w

open TensorProduct LinearMap Submodule

namespace Module

section PullbackHelpers

variable {T : Type u} [CommRing T] {I : Ideal T} {H : Subring T}

/-- The canonical map `α_N : N →ₗ[H] T ⊗[H] N` sending `n ↦ 1 ⊗ₜ n`. -/
private def toBaseChangeMap (N : Type w) [AddCommGroup N] [Module H N] :
    N →ₗ[H] T ⊗[H] N where
  toFun n := (1 : T) ⊗ₜ[H] n
  map_add' _ _ := TensorProduct.tmul_add _ _ _
  map_smul' h n := by
    change (1 : T) ⊗ₜ[H] (h • n) = h • ((1 : T) ⊗ₜ[H] n)
    rw [TensorProduct.tmul_smul]

/-- For a flat `H`-module `P`, the map `P → T ⊗[H] P` (`p ↦ 1 ⊗ₜ p`) is injective since `H ↪ T`. -/
private lemma toBaseChangeMap_injective_of_flat (P : Type w) [AddCommGroup P] [Module H P]
    [Module.Flat H P] : Function.Injective (toBaseChangeMap (T := T) (H := H) P) := by
  have hsub : Function.Injective (Algebra.linearMap H T) := Subtype.val_injective
  have hr : Function.Injective ((Algebra.linearMap H T).rTensor P) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ hsub
  have heq : toBaseChangeMap (T := T) (H := H) P =
      ((Algebra.linearMap H T).rTensor P).comp (TensorProduct.lid H P).symm.toLinearMap := by
    ext p
    simp [toBaseChangeMap]
  rw [heq]
  exact hr.comp (TensorProduct.lid H P).symm.injective

/-- If `x ∈ I ∩ H` and `u ∈ T ⊗[H] K`, then `x • u` lies in the image of `K → T ⊗[H] K`. -/
private lemma smul_mem_range_toBaseChangeMap (hIH : ∀ x ∈ I, x ∈ H)
    {K : Type w} [AddCommGroup K] [Module H K]
    {x : H} (hx : x ∈ I.comap H.subtype) (u : T ⊗[H] K) :
    ∃ k : K, x • u = (1 : T) ⊗ₜ[H] k := by
  refine TensorProduct.inductionOn u (fun t k ↦ ?_) (fun u₁ u₂ ih₁ ih₂ ↦ ?_)
  · have hxt : (x : T) * t ∈ I := I.mul_mem_right t hx
    let y : H := ⟨(x : T) * t, hIH _ hxt⟩
    refine ⟨y • k, ?_⟩
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    change (x : T) * t = (y : T) * (1 : T)
    simp [y]
  · obtain ⟨k₁, hk₁⟩ := ih₁
    obtain ⟨k₂, hk₂⟩ := ih₂
    exact ⟨k₁ + k₂, by rw [smul_add, hk₁, hk₂, TensorProduct.tmul_add]⟩

/-- For every `H`-module `N`, `I ∩ H` annihilates `ker (N → T ⊗[H] N)`. -/
private lemma smul_eq_zero_of_mem_ker_toBaseChangeMap (hIH : ∀ x ∈ I, x ∈ H)
    {N : Type w} [AddCommGroup N] [Module H N]
    {x : H} (hx : x ∈ I.comap H.subtype) {n : N}
    (hn : toBaseChangeMap (T := T) (H := H) N n = 0) : x • n = 0 := by
  let P := N →₀ H
  let g : P →ₗ[H] N := Finsupp.linearCombination H _root_.id
  have hg : Function.Surjective g := Finsupp.linearCombination_surjective H Function.surjective_id
  let f : LinearMap.ker g →ₗ[H] P := (LinearMap.ker g).subtype
  have hfg : Function.Exact f g := LinearMap.exact_subtype_ker_map g
  obtain ⟨p, rfl⟩ := hg n
  have h1 : (g.lTensor T) ((1 : T) ⊗ₜ[H] p) = 0 := by
    simpa [toBaseChangeMap] using hn
  obtain ⟨u, hu⟩ := (_root_.lTensor_exact T hfg hg ((1 : T) ⊗ₜ[H] p)).mp h1
  obtain ⟨k, hk⟩ := smul_mem_range_toBaseChangeMap (T := T) (I := I) (H := H) hIH hx u
  have h2 : toBaseChangeMap (T := T) (H := H) P (x • p) =
      toBaseChangeMap (T := T) (H := H) P (f k) := by
    change (1 : T) ⊗ₜ[H] (x • p) = (1 : T) ⊗ₜ[H] (f k)
    rw [TensorProduct.tmul_smul, ← hu, ← map_smul, hk]
    simp
  have h3 : x • p = f k := toBaseChangeMap_injective_of_flat (T := T) (H := H) P h2
  rw [← map_smul, h3]
  exact k.2

/-- If `K` and `P` are flat over `H`, `0 → K → P → A → 0` is exact, and `f.rTensor (H ⧸ J)` is
injective for every ideal `J` of `H`, then `A` is flat over `H`. -/
private lemma flat_of_exact_of_rTensor_quotient_injective
    {K P A : Type v} [AddCommGroup K] [Module H K] [AddCommGroup P] [Module H P]
    [AddCommGroup A] [Module H A] [Module.Flat H P]
    {f : K →ₗ[H] P} {g : P →ₗ[H] A}
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hQ : ∀ J : Ideal H, Function.Injective (f.rTensor (H ⧸ J))) :
    Module.Flat H A := by
  rw [Module.Flat.iff_lTensor_injective']
  intro J
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective J hg z
  have hgy : (g.rTensor H) ((J.subtype.lTensor P) y) = 0 := by
    have hcomm : (g.rTensor H).comp (J.subtype.lTensor P) =
        (J.subtype.lTensor A).comp (g.rTensor J) := by ext p j; simp
    have hcomm_y := LinearMap.congr_fun hcomm y
    simpa only [LinearMap.comp_apply, hz] using hcomm_y
  obtain ⟨x, hx⟩ := (_root_.rTensor_exact H hfg hg _).mp hgy
  have hfxQ : (f.rTensor (H ⧸ J)) ((J.mkQ.lTensor K) x) = 0 := by
    have hcomm : (f.rTensor (H ⧸ J)).comp (J.mkQ.lTensor K) =
        (J.mkQ.lTensor P).comp (f.rTensor H) := by
      apply TensorProduct.ext'
      intro k h
      simp
    have hcomm_x := LinearMap.congr_fun hcomm x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hx] at hcomm_x
    rw [hcomm_x]
    have hzero : (J.mkQ.lTensor P).comp (J.subtype.lTensor P) = 0 := by
      apply TensorProduct.ext'
      intro p j
      change p ⊗ₜ[H] (J.mkQ (J.subtype j)) = 0
      rw [show J.mkQ (J.subtype j) = 0 from (Submodule.Quotient.mk_eq_zero J).mpr j.2,
        TensorProduct.tmul_zero]
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hzero y
  have hxQ : (J.mkQ.lTensor K) x = 0 :=
    (injective_iff_map_eq_zero _).mp (hQ J) _ hfxQ
  obtain ⟨w, hw⟩ :=
    (_root_.lTensor_exact K (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective x).mp hxQ
  have hpy : (J.subtype.lTensor P) y = (J.subtype.lTensor P) ((f.rTensor J) w) := by
    rw [← hx, ← hw]
    have hcomm : (f.rTensor H).comp (J.subtype.lTensor K) =
        (J.subtype.lTensor P).comp (f.rTensor J) := by ext k j; simp
    exact LinearMap.congr_fun hcomm w
  have hy : y = (f.rTensor J) w :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := P) J.subtype J.injective_subtype hpy
  rw [hy]
  have hgf : (g.rTensor J).comp (f.rTensor J) = 0 := by
    ext k j
    simp [hfg.apply_apply_eq_zero]
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hgf w

/-- Short five lemma for injectivity: given a commutative diagram with exact rows where the left
and right vertical maps are injective, the middle vertical map is injective. -/
private lemma injective_middle_of_exact_of_injective {R : Type*} [CommRing R]
    {A₁ B₁ C₁ A₂ B₂ C₂ : Type*}
    [AddCommGroup A₁] [Module R A₁] [AddCommGroup B₁] [Module R B₁] [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup A₂] [Module R A₂] [AddCommGroup B₂] [Module R B₂] [AddCommGroup C₂] [Module R C₂]
    {i₁ : A₁ →ₗ[R] B₁} {p₁ : B₁ →ₗ[R] C₁} {i₂ : A₂ →ₗ[R] B₂} {p₂ : B₂ →ₗ[R] C₂}
    {α : A₁ →ₗ[R] A₂} {β : B₁ →ₗ[R] B₂} {γ : C₁ →ₗ[R] C₂}
    (hex₁ : Function.Exact i₁ p₁) (hi₂ : Function.Injective i₂)
    (hsq₁ : β.comp i₁ = i₂.comp α) (hsq₂ : p₂.comp β = γ.comp p₁)
    (hα : Function.Injective α) (hγ : Function.Injective γ) :
    Function.Injective β := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hpb : p₁ b = 0 := by
    apply (injective_iff_map_eq_zero _).mp hγ
    have h1 := LinearMap.congr_fun hsq₂ b
    simp only [LinearMap.comp_apply, hb, map_zero] at h1
    exact h1.symm
  obtain ⟨a, rfl⟩ := (hex₁ b).mp hpb
  have ha : α a = 0 := by
    apply (injective_iff_map_eq_zero _).mp hi₂
    have h1 := LinearMap.congr_fun hsq₁ a
    simp only [LinearMap.comp_apply, hb] at h1
    exact h1.symm
  have ha0 : a = 0 := (injective_iff_map_eq_zero _).mp hα a ha
  rw [ha0, map_zero]

/-- If `K ⊗[H] F → P ⊗[H] F` is injective where `F = H ⧸ I_H` is a field, then `K ⊗[H] L → P ⊗[H] L`
is injective for every `H`-module `L` annihilated by `I_H`. -/
private lemma rTensor_injective_of_annihilated (hmax : (I.comap H.subtype).IsMaximal)
    {K P : Type v} [AddCommGroup K] [Module H K] [AddCommGroup P] [Module H P]
    {f : K →ₗ[H] P}
    (hF : Function.Injective (f.rTensor (H ⧸ I.comap H.subtype)))
    {L : Type w} [AddCommGroup L] [Module H L]
    (hL : ∀ x ∈ I.comap H.subtype, ∀ l : L, x • l = 0) :
    Function.Injective (f.rTensor L) := by
  let IH : Ideal H := I.comap H.subtype
  let : Field (H ⧸ IH) := Ideal.Quotient.field IH
  let : Module (H ⧸ IH) L :=
    { smul := fun q l ↦ Quotient.liftOn' q (fun h ↦ h • l) fun h₁ h₂ hrel ↦ by
        have hdiff : h₁ - h₂ ∈ IH := (Submodule.quotientRel_def IH).mp hrel
        have h0 := hL (h₁ - h₂) hdiff l
        rw [sub_smul, sub_eq_zero] at h0
        exact h0
      one_smul := fun l ↦ one_smul H l
      mul_smul := fun q₁ q₂ l ↦ Quotient.inductionOn₂' q₁ q₂ fun h₁ h₂ ↦ mul_smul h₁ h₂ l
      smul_zero := fun q ↦ Quotient.inductionOn' q fun h ↦ smul_zero h
      smul_add := fun q l₁ l₂ ↦ Quotient.inductionOn' q fun h ↦ smul_add h l₁ l₂
      add_smul := fun q₁ q₂ l ↦ Quotient.inductionOn₂' q₁ q₂ fun h₁ h₂ ↦ add_smul h₁ h₂ l
      zero_smul := fun l ↦ zero_smul H l }
  have : IsScalarTower H (H ⧸ IH) L := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Free (H ⧸ IH) L := Module.Free.of_divisionRing (H ⧸ IH) L
  have : Module.Flat (H ⧸ IH) L := inferInstance
  -- Compare `f.rTensor L` with `(f.lTensor (H ⧸ IH)).lTensor L` via `cancelBaseChange`.
  have hFl : Function.Injective (f.lTensor (H ⧸ IH)) := by
    have hcomm : f.lTensor (H ⧸ IH) =
        (TensorProduct.comm H P (H ⧸ IH)).toLinearMap.comp
          ((f.rTensor (H ⧸ IH)).comp (TensorProduct.comm H (H ⧸ IH) K).toLinearMap) := by
      apply TensorProduct.ext'
      intro q k
      simp
    rw [hcomm]
    exact (TensorProduct.comm H P (H ⧸ IH)).injective.comp
      (hF.comp (TensorProduct.comm H (H ⧸ IH) K).injective)
  let fF : (H ⧸ IH) ⊗[H] K →ₗ[H ⧸ IH] (H ⧸ IH) ⊗[H] P :=
    AlgebraTensorModule.lTensor (H ⧸ IH) (H ⧸ IH) f
  have hL_inj : Function.Injective (fF.lTensor L) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) fF hFl
  let eK : L ⊗[H ⧸ IH] ((H ⧸ IH) ⊗[H] K) ≃ₗ[H ⧸ IH] L ⊗[H] K :=
    AlgebraTensorModule.cancelBaseChange H (H ⧸ IH) (H ⧸ IH) L K
  let eP : L ⊗[H ⧸ IH] ((H ⧸ IH) ⊗[H] P) ≃ₗ[H ⧸ IH] L ⊗[H] P :=
    AlgebraTensorModule.cancelBaseChange H (H ⧸ IH) (H ⧸ IH) L P
  have hnat : (AlgebraTensorModule.lTensor (H ⧸ IH) L f).comp eK.toLinearMap =
      eP.toLinearMap.comp (fF.lTensor L) :=
    AlgebraTensorModule.lTensor_comp_cancelBaseChange H (H ⧸ IH) (H ⧸ IH) f
  have hFlL : Function.Injective (f.lTensor L) := by
    have h1 : Function.Injective
        ((AlgebraTensorModule.lTensor (H ⧸ IH) L f).comp eK.toLinearMap) := by
      rw [hnat]
      exact eP.injective.comp hL_inj
    have h2 : (AlgebraTensorModule.lTensor (H ⧸ IH) L f) =
        ((AlgebraTensorModule.lTensor (H ⧸ IH) L f).comp eK.toLinearMap).comp
          eK.symm.toLinearMap := by
      ext x; simp
    change Function.Injective (AlgebraTensorModule.lTensor (H ⧸ IH) L f)
    rw [h2]
    exact h1.comp eK.symm.injective
  have hcommL : f.rTensor L =
      (TensorProduct.comm H L P).toLinearMap.comp
        ((f.lTensor L).comp (TensorProduct.comm H K L).toLinearMap) := by
    apply TensorProduct.ext'
    intro k l
    simp
  rw [hcommL]
  exact (TensorProduct.comm H L P).injective.comp
    (hFlL.comp (TensorProduct.comm H K L).injective)

/-- Given exact `0 → K → P → A → 0` with `T ⊗ K → T ⊗ P` injective and `T ⊗ A` flat over `T`,
the induced map `K ⊗[H] (H ⧸ I_H) → P ⊗[H] (H ⧸ I_H)` is injective. -/
private lemma rTensor_quotient_injective_of_flat_baseChange
    (hmax : (I.comap H.subtype).IsMaximal)
    {K P A : Type v} [AddCommGroup K] [Module H K] [AddCommGroup P] [Module H P]
    [AddCommGroup A] [Module H A]
    {f : K →ₗ[H] P} {g : P →ₗ[H] A}
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hfT : Function.Injective (f.lTensor T))
    [Module.Flat T (T ⊗[H] A)] :
    Function.Injective (f.rTensor (H ⧸ I.comap H.subtype)) := by
  let IH : Ideal H := I.comap H.subtype
  let : Field (H ⧸ IH) := Ideal.Quotient.field IH
  -- First, `0 → T ⊗[H] K → T ⊗[H] P → T ⊗[H] A → 0` is exact over `T`, with `T ⊗[H] A` flat.
  let fT : T ⊗[H] K →ₗ[T] T ⊗[H] P := AlgebraTensorModule.lTensor T T f
  let gT : T ⊗[H] P →ₗ[T] T ⊗[H] A := AlgebraTensorModule.lTensor T T g
  have hfT' : Function.Injective fT := hfT
  have hgT' : Function.Surjective gT := LinearMap.lTensor_surjective T hg
  have hfgT' : Function.Exact fT gT := _root_.lTensor_exact T hfg hg
  -- Tensoring over `T` with `T ⧸ I` keeps `fT` injective because `T ⊗[H] A` is flat over `T`.
  have hfTI : Function.Injective (fT.lTensor (T ⧸ I)) :=
    LinearMap.lTensor_injective_of_exact_of_flat gT hgT' fT hfT' hfgT' (T ⧸ I)
  -- `T ⧸ I` is a nontrivial algebra over the field `F = H ⧸ IH`.
  let φ : H ⧸ IH →+* T ⧸ I :=
    Ideal.Quotient.lift IH ((Ideal.Quotient.mk I).comp H.subtype) fun h hh ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr hh
  let : Algebra (H ⧸ IH) (T ⧸ I) := φ.toAlgebra
  have : IsScalarTower H (H ⧸ IH) (T ⧸ I) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hI_ne_top : I ≠ ⊤ := fun htop ↦
    hmax.ne_top (by ext x; simp [htop])
  have : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
  have hφ_inj : Function.Injective (algebraMap (H ⧸ IH) (T ⧸ I)) := RingHom.injective φ
  -- Since `H ⧸ IH` is a field and `algebraMap` is injective, `H ⧸ IH → T ⧸ I` splits linearly.
  obtain ⟨r, hr⟩ : ∃ r : (T ⧸ I) →ₗ[H ⧸ IH] (H ⧸ IH),
      r.comp (Algebra.linearMap (H ⧸ IH) (T ⧸ I)) = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (H ⧸ IH) (T ⧸ I))
      (LinearMap.ker_eq_bot.mpr hφ_inj)
  -- Compare `(T ⧸ I) ⊗[T] (T ⊗[H] X)` with `(T ⧸ I) ⊗[F] (F ⊗[H] X)` via `cancelBaseChange`.
  let eKT : (T ⧸ I) ⊗[T] (T ⊗[H] K) ≃ₗ[T] (T ⧸ I) ⊗[H] K :=
    AlgebraTensorModule.cancelBaseChange H T T (T ⧸ I) K
  let ePT : (T ⧸ I) ⊗[T] (T ⊗[H] P) ≃ₗ[T] (T ⧸ I) ⊗[H] P :=
    AlgebraTensorModule.cancelBaseChange H T T (T ⧸ I) P
  have hnatT : (AlgebraTensorModule.lTensor T (T ⧸ I) f).comp eKT.toLinearMap =
      ePT.toLinearMap.comp (fT.lTensor (T ⧸ I)) :=
    AlgebraTensorModule.lTensor_comp_cancelBaseChange H T T f
  have hf_TI_H : Function.Injective (f.lTensor (T ⧸ I)) := by
    have h1 : Function.Injective
        ((AlgebraTensorModule.lTensor T (T ⧸ I) f).comp eKT.toLinearMap) := by
      rw [hnatT]; exact ePT.injective.comp hfTI
    have h2 : AlgebraTensorModule.lTensor T (T ⧸ I) f =
        ((AlgebraTensorModule.lTensor T (T ⧸ I) f).comp eKT.toLinearMap).comp
          eKT.symm.toLinearMap := by
      ext x; simp
    change Function.Injective (AlgebraTensorModule.lTensor T (T ⧸ I) f)
    rw [h2]; exact h1.comp eKT.symm.injective
  let eKF : (T ⧸ I) ⊗[H ⧸ IH] ((H ⧸ IH) ⊗[H] K) ≃ₗ[H ⧸ IH] (T ⧸ I) ⊗[H] K :=
    AlgebraTensorModule.cancelBaseChange H (H ⧸ IH) (H ⧸ IH) (T ⧸ I) K
  let ePF : (T ⧸ I) ⊗[H ⧸ IH] ((H ⧸ IH) ⊗[H] P) ≃ₗ[H ⧸ IH] (T ⧸ I) ⊗[H] P :=
    AlgebraTensorModule.cancelBaseChange H (H ⧸ IH) (H ⧸ IH) (T ⧸ I) P
  let fF : (H ⧸ IH) ⊗[H] K →ₗ[H ⧸ IH] (H ⧸ IH) ⊗[H] P :=
    AlgebraTensorModule.lTensor (H ⧸ IH) (H ⧸ IH) f
  have hnatF : (AlgebraTensorModule.lTensor (H ⧸ IH) (T ⧸ I) f).comp eKF.toLinearMap =
      ePF.toLinearMap.comp (fF.lTensor (T ⧸ I)) :=
    AlgebraTensorModule.lTensor_comp_cancelBaseChange H (H ⧸ IH) (H ⧸ IH) f
  have hfF_TI : Function.Injective (fF.lTensor (T ⧸ I)) := by
    have h1 : Function.Injective (ePF.toLinearMap.comp (fF.lTensor (T ⧸ I))) := by
      rw [← hnatF]; exact hf_TI_H.comp eKF.injective
    exact Function.Injective.of_comp (f := ePF.toLinearMap) h1
  -- Retract `(T ⧸ I) ⊗[F] -` back to `F ⊗[F] - ≃ -` using `r`.
  let ιK : (H ⧸ IH) ⊗[H] K →ₗ[H ⧸ IH] (T ⧸ I) ⊗[H ⧸ IH] ((H ⧸ IH) ⊗[H] K) :=
    ((Algebra.linearMap (H ⧸ IH) (T ⧸ I)).rTensor _).comp (TensorProduct.lid _ _).symm.toLinearMap
  let ρK : (T ⧸ I) ⊗[H ⧸ IH] ((H ⧸ IH) ⊗[H] K) →ₗ[H ⧸ IH] (H ⧸ IH) ⊗[H] K :=
    (TensorProduct.lid _ _).toLinearMap.comp (r.rTensor _)
  have hρK : ρK.comp ιK = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have hr1 : r (algebraMap (H ⧸ IH) (T ⧸ I) 1) = 1 := LinearMap.congr_fun hr 1
    change (TensorProduct.lid (H ⧸ IH) ((H ⧸ IH) ⊗[H] K))
      (r (algebraMap (H ⧸ IH) (T ⧸ I) 1) ⊗ₜ[H ⧸ IH] x) = x
    rw [hr1, TensorProduct.lid_tmul, one_smul]
  have hιK_inj : Function.Injective ιK :=
    Function.LeftInverse.injective (g := ρK) fun x ↦ LinearMap.congr_fun hρK x
  let ιP : (H ⧸ IH) ⊗[H] P →ₗ[H ⧸ IH] (T ⧸ I) ⊗[H ⧸ IH] ((H ⧸ IH) ⊗[H] P) :=
    ((Algebra.linearMap (H ⧸ IH) (T ⧸ I)).rTensor _).comp (TensorProduct.lid _ _).symm.toLinearMap
  have hsq : ιP.comp fF = (fF.lTensor (T ⧸ I)).comp ιK := by
    apply LinearMap.ext
    intro x
    rfl
  have hfF_inj : Function.Injective fF := by
    have h1 : Function.Injective (ιP.comp fF) := by
      rw [hsq]; exact hfF_TI.comp hιK_inj
    exact Function.Injective.of_comp (f := ιP) h1
  -- Convert `f.lTensor (H ⧸ IH)` to `f.rTensor (H ⧸ IH)` via `TensorProduct.comm`.
  have hcomm : f.rTensor (H ⧸ IH) =
      (TensorProduct.comm H (H ⧸ IH) P).toLinearMap.comp
        ((f.lTensor (H ⧸ IH)).comp (TensorProduct.comm H K (H ⧸ IH)).toLinearMap) := by
    apply TensorProduct.ext'
    intro k q
    simp
  rw [hcomm]
  exact (TensorProduct.comm H (H ⧸ IH) P).injective.comp
    (hfF_inj.comp (TensorProduct.comm H K (H ⧸ IH)).injective)

/-- Given exact `0 → K → P → A → 0` with `T ⊗ K → T ⊗ P` injective and `T ⊗ A` flat over `T`,
`f.rTensor (T ⊗[H] N)` is injective for every `H`-module `N`. -/
private lemma rTensor_baseChange_injective_of_flat_baseChange
    {K P A : Type v} [AddCommGroup K] [Module H K] [AddCommGroup P] [Module H P]
    [AddCommGroup A] [Module H A]
    {f : K →ₗ[H] P} {g : P →ₗ[H] A}
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hfT : Function.Injective (f.lTensor T))
    [Module.Flat T (T ⊗[H] A)]
    (N : Type w) [AddCommGroup N] [Module H N] :
    Function.Injective (f.rTensor (T ⊗[H] N)) := by
  let fT : T ⊗[H] K →ₗ[T] T ⊗[H] P := AlgebraTensorModule.lTensor T T f
  let gT : T ⊗[H] P →ₗ[T] T ⊗[H] A := AlgebraTensorModule.lTensor T T g
  have hfTN : Function.Injective (fT.lTensor (T ⊗[H] N)) :=
    LinearMap.lTensor_injective_of_exact_of_flat gT (LinearMap.lTensor_surjective T hg)
      fT hfT (_root_.lTensor_exact T hfg hg) (T ⊗[H] N)
  let eK : (T ⊗[H] N) ⊗[T] (T ⊗[H] K) ≃ₗ[T] (T ⊗[H] N) ⊗[H] K :=
    AlgebraTensorModule.cancelBaseChange H T T (T ⊗[H] N) K
  let eP : (T ⊗[H] N) ⊗[T] (T ⊗[H] P) ≃ₗ[T] (T ⊗[H] N) ⊗[H] P :=
    AlgebraTensorModule.cancelBaseChange H T T (T ⊗[H] N) P
  have hnat : (AlgebraTensorModule.lTensor T (T ⊗[H] N) f).comp eK.toLinearMap =
      eP.toLinearMap.comp (fT.lTensor (T ⊗[H] N)) :=
    AlgebraTensorModule.lTensor_comp_cancelBaseChange H T T f
  have hf_l : Function.Injective (f.lTensor (T ⊗[H] N)) := by
    have h1 : Function.Injective
        ((AlgebraTensorModule.lTensor T (T ⊗[H] N) f).comp eK.toLinearMap) := by
      rw [hnat]; exact eP.injective.comp hfTN
    have h2 : AlgebraTensorModule.lTensor T (T ⊗[H] N) f =
        ((AlgebraTensorModule.lTensor T (T ⊗[H] N) f).comp eK.toLinearMap).comp
          eK.symm.toLinearMap := by
      ext x; simp
    change Function.Injective (AlgebraTensorModule.lTensor T (T ⊗[H] N) f)
    rw [h2]; exact h1.comp eK.symm.injective
  have hcomm : f.rTensor (T ⊗[H] N) =
      (TensorProduct.comm H (T ⊗[H] N) P).toLinearMap.comp
        ((f.lTensor (T ⊗[H] N)).comp (TensorProduct.comm H K (T ⊗[H] N)).toLinearMap) := by
    apply TensorProduct.ext'
    intro k tn
    simp
  rw [hcomm]
  exact (TensorProduct.comm H (T ⊗[H] N) P).injective.comp
    (hf_l.comp (TensorProduct.comm H K (T ⊗[H] N)).injective)

end PullbackHelpers

section PullbackMain

variable {T : Type u} [CommRing T] {I : Ideal T} {H : Subring T}

/-- **Flat-module patching for a pullback along a field**:
Let `H ≤ T` be a subring containing an ideal `I` of `T` such that `I ∩ H` is maximal in `H`.
Suppose `0 → K → P → A → 0` is a short exact sequence of `H`-modules with `K` and `P` flat over
`H`. If `T ⊗[H] K → T ⊗[H] P` is injective and `T ⊗[H] A` is flat over `T`, then `A` is flat
over `H`. -/
theorem flat_of_pullback_subring (hIH : ∀ x ∈ I, x ∈ H)
    (hmax : (I.comap H.subtype).IsMaximal)
    {K P A : Type v} [AddCommGroup K] [Module H K] [AddCommGroup P] [Module H P]
    [AddCommGroup A] [Module H A] [Module.Flat H K] [Module.Flat H P]
    {f : K →ₗ[H] P} {g : P →ₗ[H] A}
    (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hfT : Function.Injective (f.lTensor T))
    [Module.Flat T (T ⊗[H] A)] :
    Module.Flat H A := by
  have hF : Function.Injective (f.rTensor (H ⧸ I.comap H.subtype)) :=
    rTensor_quotient_injective_of_flat_baseChange hmax hg hfg hfT
  refine flat_of_exact_of_rTensor_quotient_injective hg hfg fun J ↦ ?_
  let N := H ⧸ J
  let α : N →ₗ[H] T ⊗[H] N := toBaseChangeMap (T := T) (H := H) N
  let L := LinearMap.ker α
  let B := LinearMap.range α
  -- Step 1: `f.rTensor L` is injective since `I ∩ H` annihilates `L = ker α`.
  have hL_ann : ∀ x ∈ I.comap H.subtype, ∀ l : L, x • l = 0 := fun x hx ⟨n, hn⟩ ↦
    Subtype.ext (smul_eq_zero_of_mem_ker_toBaseChangeMap hIH hx hn)
  have hfL : Function.Injective (f.rTensor L) :=
    rTensor_injective_of_annihilated hmax hF hL_ann
  -- Step 2: `f.rTensor B` is injective since `B ↪ T ⊗[H] N`, `K` is flat, and `f.rTensor (T ⊗ N)`
  -- is injective.
  have hfTN : Function.Injective (f.rTensor (T ⊗[H] N)) :=
    rTensor_baseChange_injective_of_flat_baseChange hg hfg hfT N
  have hfB : Function.Injective (f.rTensor B) := by
    have hsq : (B.subtype.lTensor P).comp (f.rTensor B) =
        (f.rTensor (T ⊗[H] N)).comp (B.subtype.lTensor K) := by
      apply TensorProduct.ext'
      intro k b
      simp
    have hcomp : Function.Injective ((B.subtype.lTensor P).comp (f.rTensor B)) := by
      rw [hsq]
      exact hfTN.comp
        (Module.Flat.lTensor_preserves_injective_linearMap (M := K) B.subtype B.injective_subtype)
    exact Function.Injective.of_comp (f := B.subtype.lTensor P) hcomp
  -- Step 3: Short five lemma on `0 → L → N → B → 0` tensored with `K` and `P`.
  let pNB : N →ₗ[H] B := α.rangeRestrict
  have hpNB : Function.Surjective pNB := α.surjective_rangeRestrict
  have hexLNB : Function.Exact L.subtype pNB := fun n ↦ by
    simp only [Set.mem_range, Submodule.coe_subtype, Subtype.exists, LinearMap.mem_ker,
      exists_prop, exists_eq_right, pNB, Subtype.ext_iff, ZeroMemClass.coe_zero, L]
    rfl
  exact injective_middle_of_exact_of_injective
    (p₂ := pNB.lTensor P)
    (_root_.lTensor_exact K hexLNB hpNB)
    (Module.Flat.lTensor_preserves_injective_linearMap (M := P) L.subtype L.injective_subtype)
    (by apply TensorProduct.ext'; intro k l; simp)
    (by apply TensorProduct.ext'; intro k n; simp)
    hfL hfB

/-- Helper: if `HasFlatDimensionLE H M (n + 1)` and `Tor_1^H(T, X) = 0` for all `X` with
`HasFlatDimensionLE H X (n + 1)`, then `T ⊗[H] M` has flat dimension at most `n + 1` over `T`. -/
private theorem baseChange_step_hasFlatDimensionLE
    (n : ℕ)
    (hTor : ∀ (X : Type v) [AddCommGroup X] [Module H X]
      (P : Type v) [AddCommGroup P] [Module H P] [Module.Flat H P]
      (g : P →ₗ[H] X), Function.Surjective g →
      HasFlatDimensionLE H X (n + 1) →
      Function.Injective ((LinearMap.ker g).subtype.lTensor T)) :
    ∀ (k : ℕ), k ≤ n + 1 →
      ∀ (M : Type v) [AddCommGroup M] [Module H M],
        HasFlatDimensionLE H M k → HasFlatDimensionLE T (T ⊗[H] M) k := by
  intro k
  induction k with
  | zero =>
    intro _ M _ _ hM
    have : Module.Flat H M := hM
    exact Module.Flat.baseChange H T M
  | succ k ih =>
    intro hk M _ _ hM
    obtain ⟨F, hAG, hMod, g, hF, hg, hker⟩ := hM
    have hM_le : HasFlatDimensionLE H M (n + 1) :=
      hasFlatDimensionLE_of_le hk ⟨F, hAG, hMod, g, hF, hg, hker⟩
    have hinj : Function.Injective ((LinearMap.ker g).subtype.lTensor T) :=
      hTor M F g hg hM_le
    let gT : T ⊗[H] F →ₗ[T] T ⊗[H] M := AlgebraTensorModule.lTensor T T g
    have hgT : Function.Surjective gT := LinearMap.lTensor_surjective T hg
    have hFT : Module.Flat T (T ⊗[H] F) := Module.Flat.baseChange H T F
    let iT : T ⊗[H] LinearMap.ker g →ₗ[T] T ⊗[H] F :=
      AlgebraTensorModule.lTensor T T (LinearMap.ker g).subtype
    have hexT : Function.Exact iT gT :=
      _root_.lTensor_exact T (LinearMap.exact_subtype_ker_map g) hg
    let eKer : T ⊗[H] LinearMap.ker g ≃ₗ[T] LinearMap.ker gT :=
      (LinearEquiv.ofInjective iT hinj).trans
        (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hexT).symm)
    have hkerT : HasFlatDimensionLE T (T ⊗[H] LinearMap.ker g) k :=
      ih (by omega) (LinearMap.ker g) hker
    exact ⟨T ⊗[H] F, inferInstance, inferInstance, gT, hFT, hgT,
      (hasFlatDimensionLE_congr eKer k).mp hkerT⟩

/-- Helper: descending from `HasFlatDimensionLE H M (k + 1)` and `HasFlatDimensionLE T (T ⊗ M) k`
down to `HasFlatDimensionLE H M k` (for `k ≤ n`). -/
private theorem pullback_descend_step (hIH : ∀ x ∈ I, x ∈ H)
    (hmax : (I.comap H.subtype).IsMaximal)
    (n : ℕ)
    (hTor : ∀ (X : Type v) [AddCommGroup X] [Module H X]
      (P : Type v) [AddCommGroup P] [Module H P] [Module.Flat H P]
      (g : P →ₗ[H] X), Function.Surjective g →
      HasFlatDimensionLE H X (n + 1) →
      Function.Injective ((LinearMap.ker g).subtype.lTensor T)) :
    ∀ (k : ℕ), k ≤ n →
      ∀ (M : Type v) [AddCommGroup M] [Module H M],
        HasFlatDimensionLE H M (k + 1) →
        HasFlatDimensionLE T (T ⊗[H] M) k →
        HasFlatDimensionLE H M k := by
  intro k
  induction k with
  | zero =>
    intro _ M _ _ hM hMT
    obtain ⟨F, hAG, hMod, g, hF, hg, hker⟩ := hM
    have : Module.Flat H (LinearMap.ker g) := hker
    have : Module.Flat T (T ⊗[H] M) := hMT
    have hM_le : HasFlatDimensionLE H M (n + 1) :=
      hasFlatDimensionLE_of_le (Nat.succ_le_succ (Nat.zero_le n)) ⟨F, hAG, hMod, g, hF, hg, hker⟩
    exact flat_of_pullback_subring hIH hmax hg (LinearMap.exact_subtype_ker_map g)
      (hTor M F g hg hM_le)
  | succ k ih =>
    intro hk M _ _ hM hMT
    obtain ⟨F, hAG, hMod, g, hF, hg, hker⟩ := hM
    have hM_le : HasFlatDimensionLE H M (n + 1) :=
      hasFlatDimensionLE_of_le (Nat.succ_le_succ hk) ⟨F, hAG, hMod, g, hF, hg, hker⟩
    have hinj : Function.Injective ((LinearMap.ker g).subtype.lTensor T) :=
      hTor M F g hg hM_le
    let gT : T ⊗[H] F →ₗ[T] T ⊗[H] M := AlgebraTensorModule.lTensor T T g
    have hgT : Function.Surjective gT := LinearMap.lTensor_surjective T hg
    have hFT : Module.Flat T (T ⊗[H] F) := Module.Flat.baseChange H T F
    let iT : T ⊗[H] LinearMap.ker g →ₗ[T] T ⊗[H] F :=
      AlgebraTensorModule.lTensor T T (LinearMap.ker g).subtype
    have hexT : Function.Exact iT gT :=
      _root_.lTensor_exact T (LinearMap.exact_subtype_ker_map g) hg
    let eKer : T ⊗[H] LinearMap.ker g ≃ₗ[T] LinearMap.ker gT :=
      (LinearEquiv.ofInjective iT hinj).trans
        (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp hexT).symm)
    have hSmallT : Small.{max u v} T := small_max T
    have hkerT : HasFlatDimensionLE T (T ⊗[H] LinearMap.ker g) k :=
      (hasFlatDimensionLE_congr eKer k).mpr
        ((hasFlatDimensionLE_succ_iff_ker gT hgT k).mp hMT)
    exact ⟨F, hAG, hMod, g, hF, hg, ih (by omega) (LinearMap.ker g) hker hkerT⟩

private lemma small_tensorProduct [Small.{v} T] (M : Type v) [AddCommGroup M] [Module H M] :
    Small.{v} (T ⊗[H] M) := by
  have : Small.{v} (T × M) := inferInstance
  have : Small.{v} ((T × M) →₀ ℤ) := inferInstance
  let φ : ((T × M) →₀ ℤ) →ₗ[ℤ] T ⊗[H] M :=
    Finsupp.linearCombination ℤ (fun p : T × M ↦ p.1 ⊗ₜ[H] p.2)
  have hsurj : Function.Surjective φ := by
    intro x
    refine TensorProduct.inductionOn x (fun t m ↦ ?_) (fun x₁ x₂ ih₁ ih₂ ↦ ?_)
    · refine ⟨Finsupp.single (t, m) (1 : ℤ), ?_⟩
      simp [φ]
    · obtain ⟨a, rfl⟩ := ih₁
      obtain ⟨b, rfl⟩ := ih₂
      exact ⟨a + b, map_add φ a b⟩
  exact small_of_surjective hsurj

/-- **Wang–Kim–Xiong pullback bound for flat finitistic dimension**:
Let `T` be a commutative ring, `I` an ideal of `T`, and `H ≤ T` a subring containing `I` such that
`I ∩ H` is a maximal ideal of `H` (so `H = T ×_{T/I} F` for the field `F = H ⧸ (I ∩ H)`).
Assume:
1. every `T`-module of finite flat dimension has flat dimension at most `n`, and
2. for every `H`-module `X` with `HasFlatDimensionLE H X (n + 1)` and every surjection `g : P → X`
   from a flat `H`-module `P`, the map `T ⊗[H] ker g → T ⊗[H] P` is injective (`Tor₁^H(T, X) = 0`).

Then every `H`-module `M` of finite flat dimension satisfies `HasFlatDimensionLE H M n`. -/
theorem hasFlatDimensionLE_of_pullback_subring (hIH : ∀ x ∈ I, x ∈ H)
    (hmax : (I.comap H.subtype).IsMaximal) [Small.{v} T] {n : ℕ}
    (hT : ∀ (N : Type v) [AddCommGroup N] [Module T N],
      (∃ k : ℕ, HasFlatDimensionLE T N k) → HasFlatDimensionLE T N n)
    (hTor : ∀ (X : Type v) [AddCommGroup X] [Module H X]
      (P : Type v) [AddCommGroup P] [Module H P] [Module.Flat H P]
      (g : P →ₗ[H] X), Function.Surjective g →
      HasFlatDimensionLE H X (n + 1) →
      Function.Injective ((LinearMap.ker g).subtype.lTensor T))
    {M : Type v} [AddCommGroup M] [Module H M]
    (hfin : ∃ m : ℕ, HasFlatDimensionLE H M m) :
    HasFlatDimensionLE H M n := by
  have hstep : ∀ (X : Type v) [AddCommGroup X] [Module H X],
      HasFlatDimensionLE H X (n + 1) → HasFlatDimensionLE H X n := by
    intro X _ _ hX
    have hXT : HasFlatDimensionLE T (T ⊗[H] X) (n + 1) :=
      baseChange_step_hasFlatDimensionLE n hTor (n + 1) le_rfl X hX
    have : Small.{v} (T ⊗[H] X) := small_tensorProduct (T := T) (H := H) X
    have : Small.{max u v} T := small_max T
    let eShrink : Shrink.{v} (T ⊗[H] X) ≃ₗ[T] T ⊗[H] X := Shrink.linearEquiv T (T ⊗[H] X)
    have hXT_shrink : HasFlatDimensionLE T (Shrink.{v} (T ⊗[H] X)) (n + 1) :=
      (hasFlatDimensionLE_of_linearEquiv eShrink (n + 1)).mpr hXT
    have hXT_n : HasFlatDimensionLE T (T ⊗[H] X) n :=
      (hasFlatDimensionLE_of_linearEquiv eShrink n).mp (hT _ ⟨n + 1, hXT_shrink⟩)
    exact pullback_descend_step hIH hmax n hTor n le_rfl X hX hXT_n
  obtain ⟨m, hm⟩ := hfin
  induction m generalizing M with
  | zero => exact hasFlatDimensionLE_of_le (Nat.zero_le n) hm
  | succ m ih =>
    by_cases hmn : m + 1 ≤ n
    · exact hasFlatDimensionLE_of_le hmn hm
    · by_cases heq : m = n
      · subst heq; exact hstep M hm
      · obtain ⟨F, hAG, hMod, g, hF, hg, hker⟩ := hm
        have hker' : HasFlatDimensionLE H (LinearMap.ker g) n := ih hker
        have hM' : HasFlatDimensionLE H M (n + 1) := ⟨F, hAG, hMod, g, hF, hg, hker'⟩
        exact hstep M hM'

/-- `Module.flatDimension` formulation of the Wang–Kim–Xiong pullback bound. -/
theorem flatDimension_le_of_pullback_subring (hIH : ∀ x ∈ I, x ∈ H)
    (hmax : (I.comap H.subtype).IsMaximal) [Small.{v} T] {n : ℕ}
    (hT : ∀ (N : Type v) [AddCommGroup N] [Module T N],
      flatDimension T N ≠ ⊤ → flatDimension T N ≤ n)
    (hTor : ∀ (X : Type v) [AddCommGroup X] [Module H X]
      (P : Type v) [AddCommGroup P] [Module H P] [Module.Flat H P]
      (g : P →ₗ[H] X), Function.Surjective g →
      flatDimension H X ≤ (n + 1 : ℕ) →
      Function.Injective ((LinearMap.ker g).subtype.lTensor T))
    {M : Type v} [AddCommGroup M] [Module H M]
    (hfin : flatDimension H M ≠ ⊤) :
    flatDimension H M ≤ n := by
  rw [flatDimension_le_iff]
  exact hasFlatDimensionLE_of_pullback_subring hIH hmax
    (fun N _ _ ⟨k, hk⟩ ↦ (flatDimension_le_iff n).mp
      (hT N (flatDimension_ne_top_iff.mpr ⟨k, hk⟩)))
    (fun X _ _ P _ _ _ g hg hX ↦ hTor X P g hg ((flatDimension_le_iff (n + 1)).mpr hX))
    (flatDimension_ne_top_iff.mp hfin)

/-- Variant of `hasFlatDimensionLE_of_pullback_subring` phrased with a surjective ring homomorphism
`π : H →+* F` onto a field `F` whose kernel equals `I ∩ H`. -/
theorem hasFlatDimensionLE_of_pullback_field {F : Type*} [Field F]
    (hIH : ∀ x ∈ I, x ∈ H) (π : H →+* F) (hπ : Function.Surjective π)
    (hker : RingHom.ker π = I.comap H.subtype) [Small.{v} T] {n : ℕ}
    (hT : ∀ (N : Type v) [AddCommGroup N] [Module T N],
      (∃ k : ℕ, HasFlatDimensionLE T N k) → HasFlatDimensionLE T N n)
    (hTor : ∀ (X : Type v) [AddCommGroup X] [Module H X]
      (P : Type v) [AddCommGroup P] [Module H P] [Module.Flat H P]
      (g : P →ₗ[H] X), Function.Surjective g →
      HasFlatDimensionLE H X (n + 1) →
      Function.Injective ((LinearMap.ker g).subtype.lTensor T))
    {M : Type v} [AddCommGroup M] [Module H M]
    (hfin : ∃ m : ℕ, HasFlatDimensionLE H M m) :
    HasFlatDimensionLE H M n := by
  have hmax : (I.comap H.subtype).IsMaximal := by
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective π hπ
  exact hasFlatDimensionLE_of_pullback_subring hIH hmax hT hTor hfin

end PullbackMain

/-! ### Non-vacuity witness -/

section PullbackWitness

/-- The diagonal subring `{(q, q) | q ∈ ℚ} ≤ ℚ × ℚ`, forming a genuine pullback
`Δ(ℚ) = (ℚ × ℚ) ×_{ℚ × ℚ} ℚ` along the zero ideal where `T ⧸ I ≃ ℚ × ℚ` is not a field. -/
def pullbackDiagRatSubring : Subring (ℚ × ℚ) :=
  (RingHom.prod (RingHom.id ℚ) (RingHom.id ℚ)).range

/-- Membership characterization for `pullbackDiagRatSubring`. -/
@[simp, grind =]
theorem mem_pullbackDiagRatSubring_iff (x : ℚ × ℚ) :
    x ∈ pullbackDiagRatSubring ↔ x.1 = x.2 := by
  constructor
  · rintro ⟨q, rfl⟩; rfl
  · intro h; exact ⟨x.1, Prod.ext rfl h⟩

/-- The diagonal subring `pullbackDiagRatSubring` is strictly smaller than `ℚ × ℚ`. -/
theorem pullbackDiagRatSubring_ne_top : pullbackDiagRatSubring ≠ ⊤ := by
  intro h
  have hmem : ((1 : ℚ), (0 : ℚ)) ∈ pullbackDiagRatSubring := by rw [h]; trivial
  have h10 : (1 : ℚ) = 0 := (mem_pullbackDiagRatSubring_iff _).mp hmem
  exact one_ne_zero h10

/-- The ring `ℚ × ℚ` is not a field (so `T ⧸ ⊥` is not a field in this pullback witness). -/
theorem not_isField_rat_prod_rat : ¬ IsField (ℚ × ℚ) := by
  intro hf
  obtain ⟨⟨a, b⟩, hab⟩ := hf.mul_inv_cancel (show ((1 : ℚ), (0 : ℚ)) ≠ 0 by simp)
  have h2 : (0 : ℚ) * b = 1 := congrArg Prod.snd hab
  simp at h2

/-- Active witness for `hasFlatDimensionLE_of_pullback_subring` with `T = ℚ × ℚ`, `I = ⊥`,
`H = Δ(ℚ)`, and `n = 0`: every `H`-module of finite flat dimension is flat. -/
theorem hasFlatDimensionLE_zero_pullbackDiagRatSubring
    (M : Type) [AddCommGroup M] [Module pullbackDiagRatSubring M]
    (hfin : ∃ m : ℕ, HasFlatDimensionLE pullbackDiagRatSubring M m) :
    HasFlatDimensionLE pullbackDiagRatSubring M 0 := by
  let π : pullbackDiagRatSubring →+* ℚ := (RingHom.fst ℚ ℚ).comp pullbackDiagRatSubring.subtype
  have hπ : Function.Surjective π := fun q ↦
    ⟨⟨(q, q), (mem_pullbackDiagRatSubring_iff _).mpr rfl⟩, rfl⟩
  have hker : RingHom.ker π = (⊥ : Ideal (ℚ × ℚ)).comap pullbackDiagRatSubring.subtype := by
    ext ⟨⟨a, b⟩, hab⟩
    have heq : a = b := (mem_pullbackDiagRatSubring_iff _).mp hab
    simp [π, heq]
  -- `ℚ × ℚ` is free of rank 2 over `pullbackDiagRatSubring`, hence flat.
  let eProd : (pullbackDiagRatSubring × pullbackDiagRatSubring) ≃ₗ[pullbackDiagRatSubring]
      (ℚ × ℚ) :=
    { toFun := fun p ↦ (p.1.1.1, p.2.1.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun h p ↦ by
        have h12 : h.1.1 = h.1.2 := (mem_pullbackDiagRatSubring_iff _).mp h.2
        change (h.1.1 * p.1.1.1, h.1.2 * p.2.1.2) = (h.1.1 * p.1.1.1, h.1.2 * p.2.1.2)
        rfl
      invFun := fun q ↦ (⟨(q.1, q.1), (mem_pullbackDiagRatSubring_iff _).mpr rfl⟩,
        ⟨(q.2, q.2), (mem_pullbackDiagRatSubring_iff _).mpr rfl⟩)
      left_inv := fun ⟨⟨⟨a₁, b₁⟩, h₁⟩, ⟨⟨a₂, b₂⟩, h₂⟩⟩ ↦ by
        have e1 : a₁ = b₁ := (mem_pullbackDiagRatSubring_iff _).mp h₁
        have e2 : a₂ = b₂ := (mem_pullbackDiagRatSubring_iff _).mp h₂
        ext <;> simp [e1, e2]
      right_inv := fun _ ↦ rfl }
  have hflatT : Module.Flat pullbackDiagRatSubring (ℚ × ℚ) :=
    Module.Flat.of_linearEquiv eProd.symm
  exact hasFlatDimensionLE_of_pullback_field (T := ℚ × ℚ) (I := ⊥)
    (H := pullbackDiagRatSubring) (F := ℚ)
    (fun x hx ↦ by rw [Ideal.mem_bot.mp hx]; exact zero_mem _)
    π hπ hker
    (fun N _ _ _ ↦
      (Module.hasFlatDimensionLE_prodRing_iff (R := ℚ) (S := ℚ) (M := N) 0).mpr
        ⟨(Module.hasFlatDimensionLE_zero_iff (R := ℚ)).mpr inferInstance,
          (Module.hasFlatDimensionLE_zero_iff (R := ℚ)).mpr inferInstance⟩)
    (fun X _ _ P _ _ _ g _ _ ↦
      Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ × ℚ)
        (LinearMap.ker g).subtype (LinearMap.ker g).injective_subtype)
    hfin

end PullbackWitness

end Module
