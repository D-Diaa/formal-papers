module

public import PaperLib.Topology.CompactGroup.Defs
public import PaperLib.Topology.LocallyCompactGroupLie.Basic

import PaperLib.Algebra.Lie.Compact
import PaperLib.Geometry.Lie.CompactLieAlgebra
import PaperLib.Topology.CompactGroup.PeterWeyl.KillingCartan
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.Killing.BaseChange
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Presentation.Serre.Killing
import TauCeti.Algebra.Lie.Weights.Automorphism
import TauCeti.Algebra.Lie.Weights.Diagonalizable
import TauCeti.Algebra.Lie.Weights.Killing
import TauCeti.Geometry.Lie.Subgroup.Center
import TauCeti.Geometry.Lie.Subgroup.Torus.Centralizer
import TauCeti.Geometry.Lie.Subgroup.Torus.Exhaustion
import TauCeti.Geometry.Lie.Subgroup.Weyl.Finite
import TauCeti.LinearAlgebra.RootSystem.Chamber
import TauCeti.LinearAlgebra.RootSystem.Positive

/-!
# Pinned Outer Automorphism Splitting for Center-Free Compact Lie Groups

This module proves that for every compact, connected, center-free finite-dimensional smooth real Lie
group `L`, the Birkhoff topological automorphism group `BirkhoffAut L` contains a finite (hence
closed) subgroup `Γ` complementing the inner automorphism subgroup `(BirkhoffAut.conjHom).range`.

## Main declarations

- `TopologicalGroup.lie_center_eq_bot_birkhoffAut_split`
-/

@[expose] public section

noncomputable section

open Complex Filter Function LieAlgebra LieModule Set Topology
open TauCeti TauCeti.Lie
open scoped BigOperators ContDiff Manifold Pointwise TensorProduct

universe u

namespace TopologicalGroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section PinnedSplitting

private def IsPinnedAut
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] {T : Subgroup L} (hT_cl : IsClosed (T : Set L))
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)
    (φ : BirkhoffAut L) : Prop :=
  ∃ hT_φ : T.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom = T,
    let 𝔥_ℂ := complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)
    let h𝔥_φ := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) φ)
      (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl φ hT_φ)
    ∀ i : b.support, ∃ j : b.support,
      TauCeti.weightPerm ((bAutLieEquiv (E := E) φ).baseChange ℂ) h𝔥_φ (i.1 : 𝔥_ℂ.root).1 =
        (j.1 : 𝔥_ℂ.root).1 ∧
      ((bAutLieEquiv (E := E) φ).baseChange ℂ) (e_pin i) = e_pin j

private def pinnedAutSubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] {T : Subgroup L} (hT_cl : IsClosed (T : Set L))
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L) :
    Subgroup (BirkhoffAut L) where
  carrier := {φ | IsPinnedAut hT_cl b e_pin φ}
  one_mem' := by
    let 𝔥_ℂ := complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)
    refine ⟨Subgroup.map_id T, fun i ↦ ⟨i, ?_, ?_⟩⟩
    · ext y
      rw [TauCeti.weightPerm_apply_apply]
      congr 1
      refine Subtype.ext ?_
      rw [LieEquiv.ofSubalgebras_symm_apply, bAutLieEquiv_one, LieEquiv.baseChange_refl]
      rfl
    · rw [bAutLieEquiv_one, LieEquiv.baseChange_refl]
      rfl
  mul_mem' {φ₁ φ₂} := by
    rintro ⟨hT₁, hpin₁⟩ ⟨hT₂, hpin₂⟩
    let 𝔥_ℂ := complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)
    have hT₁₂ : T.map (φ₁ * φ₂).toContinuousMulEquiv.toMulEquiv.toMonoidHom = T := by
      have hcomp : (φ₁ * φ₂).toContinuousMulEquiv.toMulEquiv.toMonoidHom =
          φ₁.toContinuousMulEquiv.toMulEquiv.toMonoidHom.comp
            φ₂.toContinuousMulEquiv.toMulEquiv.toMonoidHom := rfl
      rw [hcomp, ← Subgroup.map_map, hT₂, hT₁]
    refine ⟨hT₁₂, fun i ↦ ?_⟩
    obtain ⟨j, hj_wt, hj_e⟩ := hpin₂ i
    obtain ⟨k, hk_wt, hk_e⟩ := hpin₁ j
    have heq_equiv : (bAutLieEquiv (E := E) (φ₁ * φ₂)).baseChange ℂ =
        ((bAutLieEquiv (E := E) φ₂).baseChange ℂ).trans
          ((bAutLieEquiv (E := E) φ₁).baseChange ℂ) := by
      rw [← LieEquiv.baseChange_trans]
      congr 1
      exact LieEquiv.ext fun X ↦ bAutLieEquiv_mul φ₁ φ₂ X
    refine ⟨k, ?_, ?_⟩
    · ext y
      rw [TauCeti.weightPerm_apply_apply]
      let h𝔥₁₂ := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) (φ₁ * φ₂))
        (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl (φ₁ * φ₂) hT₁₂)
      have hsymm_eq : ((((bAutLieEquiv (E := E) (φ₁ * φ₂)).baseChange ℂ).ofSubalgebras
          𝔥_ℂ 𝔥_ℂ h𝔥₁₂).symm y : ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L) =
          ((bAutLieEquiv (E := E) φ₂).baseChange ℂ).symm
            (((bAutLieEquiv (E := E) φ₁).baseChange ℂ).symm y.1) := by
        rw [LieEquiv.ofSubalgebras_symm_apply, heq_equiv]
        rfl
      let h𝔥₁ := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) φ₁)
        (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl φ₁ hT₁)
      have hwt2 := DFunLike.congr_fun hj_wt
        ((((bAutLieEquiv (E := E) φ₁).baseChange ℂ).ofSubalgebras 𝔥_ℂ 𝔥_ℂ h𝔥₁).symm y)
      have hwt1 := DFunLike.congr_fun hk_wt y
      rw [TauCeti.weightPerm_apply_apply] at hwt1 hwt2
      refine (congrArg ((i.1 : 𝔥_ℂ.root).1 : 𝔥_ℂ → ℂ) (Subtype.ext ?_)).trans (hwt2.trans hwt1)
      rw [hsymm_eq, LieEquiv.ofSubalgebras_symm_apply, LieEquiv.ofSubalgebras_symm_apply]
    · rw [heq_equiv, LieEquiv.trans_apply, hj_e, hk_e]
  inv_mem' {φ} := by
    rintro ⟨hT_φ, hpin_φ⟩
    let 𝔥_ℂ := complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)
    have hT_inv : T.map φ⁻¹.toContinuousMulEquiv.toMulEquiv.toMonoidHom = T := by
      ext x
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hφz⟩ := hT_φ.ge hy
        have hinv : φ⁻¹ y = z := by
          rw [← hφz]
          exact φ.inv_apply_self z
        exact hinv ▸ hz
      · intro hx
        exact ⟨φ x, hT_φ.le ⟨x, hx, rfl⟩, φ.inv_apply_self x⟩
    refine ⟨hT_inv, fun k ↦ ?_⟩
    let f_idx : b.support → b.support := fun i ↦ (hpin_φ i).choose
    have hf_inj : Function.Injective f_idx := fun i₁ i₂ heq ↦ by
      have h1 := (hpin_φ i₁).choose_spec.1
      have h2 := (hpin_φ i₂).choose_spec.1
      change _ = ((f_idx i₁).1 : 𝔥_ℂ.root).1 at h1
      change _ = ((f_idx i₂).1 : 𝔥_ℂ.root).1 at h2
      rw [heq] at h1
      have hperm := (TauCeti.weightPerm _ _).injective (h1.trans h2.symm)
      exact Subtype.ext (Subtype.ext hperm)
    obtain ⟨i, hi_eq⟩ := Finite.surjective_of_injective hf_inj k
    have hi_wt := (hpin_φ i).choose_spec.1
    have hi_e := (hpin_φ i).choose_spec.2
    change _ = ((f_idx i).1 : 𝔥_ℂ.root).1 at hi_wt
    change _ = e_pin (f_idx i) at hi_e
    rw [hi_eq] at hi_wt hi_e
    refine ⟨i, ?_, ?_⟩
    · ext y
      rw [TauCeti.weightPerm_apply_apply]
      let h𝔥_inv := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) φ⁻¹)
        (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl φ⁻¹ hT_inv)
      have hsymm_inv : ((((bAutLieEquiv (E := E) φ⁻¹).baseChange ℂ).ofSubalgebras
          𝔥_ℂ 𝔥_ℂ h𝔥_inv).symm y : ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L) =
          ((bAutLieEquiv (E := E) φ).baseChange ℂ) y.1 := by
        rw [LieEquiv.ofSubalgebras_symm_apply, bAutLieEquiv_inv_symm,
          LieEquiv.baseChange_symm]
        rfl
      rw [← hi_wt, TauCeti.weightPerm_apply_apply]
      congr 1
      refine Subtype.ext ?_
      rw [LieEquiv.ofSubalgebras_symm_apply, hsymm_inv, LieEquiv.symm_apply_apply]
    · rw [bAutLieEquiv_inv_symm, ← LieEquiv.baseChange_symm, ← hi_e,
        LieEquiv.symm_apply_apply]

private theorem mem_pinnedAutSubgroup_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] {T : Subgroup L} (hT_cl : IsClosed (T : Set L))
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)
    (φ : BirkhoffAut L) :
    φ ∈ pinnedAutSubgroup hT_cl b e_pin ↔ IsPinnedAut hT_cl b e_pin φ :=
  Iff.rfl

private theorem finite_pinnedAutSubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [ConnectedSpace L] {T : Subgroup L} (hT_cl : IsClosed (T : Set L))
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (haut_BK : ∀ (σ : LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L)
      (x y : LeftInvariantDerivation 𝓘(ℝ, E) L), BK (σ x) (σ y) = BK x y)
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)
    (he_mem : ∀ i : b.support,
      e_pin i ∈ LieAlgebra.rootSpace
        (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
        (i.1 : (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).root).1)
    (he_ne : ∀ i : b.support, e_pin i ≠ 0) :
    Finite (pinnedAutSubgroup hT_cl b e_pin) := by
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  let Γ := pinnedAutSubgroup hT_cl b e_pin
  have hpin_mem : ∀ φ : Γ, IsPinnedAut hT_cl b e_pin φ.1 :=
    fun φ ↦ (mem_pinnedAutSubgroup_iff hT_cl b e_pin φ.1).mp φ.2
  let idxMap : Γ → (b.support → b.support) := fun φ i ↦ ((hpin_mem φ).choose_spec i).choose
  refine Finite.of_injective idxMap fun φ₁ φ₂ hidx ↦ ?_
  let η : Γ := φ₁⁻¹ * φ₂
  have hη_fix : ∀ i : b.support,
      (((bAutLieEquiv (E := E) η.1).baseChange ℂ) (e_pin i) = e_pin i) := fun i ↦ by
    let j : b.support := idxMap φ₂ i
    have hj1 : idxMap φ₁ i = j := congrFun hidx i
    have he2 : ((bAutLieEquiv (E := E) φ₂.1).baseChange ℂ) (e_pin i) = e_pin j :=
      ((hpin_mem φ₂).choose_spec i).choose_spec.2
    have he1 : ((bAutLieEquiv (E := E) φ₁.1).baseChange ℂ) (e_pin i) = e_pin j := by
      have h := ((hpin_mem φ₁).choose_spec i).choose_spec.2
      change _ = e_pin (idxMap φ₁ i) at h
      rwa [hj1] at h
    have heq_equiv : (bAutLieEquiv (E := E) (φ₁.1⁻¹ * φ₂.1)).baseChange ℂ =
        ((bAutLieEquiv (E := E) φ₂.1).baseChange ℂ).trans
          ((bAutLieEquiv (E := E) φ₁.1⁻¹).baseChange ℂ) := by
      rw [← LieEquiv.baseChange_trans]
      congr 1
      exact LieEquiv.ext fun X ↦ bAutLieEquiv_mul φ₁.1⁻¹ φ₂.1 X
    change ((bAutLieEquiv (E := E) (φ₁.1⁻¹ * φ₂.1)).baseChange ℂ) (e_pin i) = e_pin i
    rw [heq_equiv, LieEquiv.trans_apply, bAutLieEquiv_inv_symm, ← LieEquiv.baseChange_symm,
      he2, ← he1, LieEquiv.symm_apply_apply]
  let σ_η : ℂ ⊗[ℝ] 𝔤 ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] 𝔤 := (bAutLieEquiv (E := E) η.1).baseChange ℂ
  let τ := TauCeti.tmulConj 𝔤
  have hbc_apply : ∀ u : ℂ ⊗[ℝ] 𝔤, σ_η u =
      LinearMap.baseChange ℂ ((bAutLieEquiv (E := E) η.1 : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : 𝔤 →ₗ[ℝ] 𝔤) u :=
    fun u ↦ by
      change (bAutLieEquiv (E := E) η.1).baseChange ℂ u = _
      rw [← LieEquiv.coe_toLieHom, LieEquiv.toLieHom_baseChange]
      exact DFunLike.congr_fun
        (LieHom.coe_baseChange ℂ (bAutLieEquiv (E := E) η.1 : 𝔤 →ₗ⁅ℝ⁆ 𝔤)) u
  have hη_τ : ∀ i : b.support, σ_η (τ (e_pin i)) = τ (e_pin i) := fun i ↦ by
    have hcomm := (TauCeti.tmulConj_baseChange
      ((bAutLieEquiv (E := E) η.1 : 𝔤 →ₗ⁅ℝ⁆ 𝔤) : 𝔤 →ₗ[ℝ] 𝔤) (e_pin i)).symm
    dsimp only [τ]
    rw [hbc_apply, hcomm, ← hbc_apply, hη_fix i]
  have nonZero : ∀ i : b.support,
      ((i.1 : 𝔥_ℂ.root).1 : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)).IsNonZero :=
    fun i ↦ 𝔥_ℂ.isNonZero_coe_root i.1
  choose h₀ e₀ f₀ hsl2 he₀ hf₀ using fun i ↦
    IsKilling.exists_isSl2Triple_of_weight_isNonZero (nonZero i)
  have hh₀ : ∀ i : b.support,
      h₀ i = (((IsKilling.rootSystem 𝔥_ℂ).coroot i.1 : 𝔥_ℂ) : ℂ ⊗[ℝ] 𝔤) := fun i ↦ by
    rw [IsKilling.rootSystem_coroot_apply]
    exact (hsl2 i).h_eq_coroot (nonZero i) (he₀ i) (hf₀ i)
  have hsl2' : ∀ i : b.support,
      IsSl2Triple (((IsKilling.rootSystem 𝔥_ℂ).coroot i.1 : 𝔥_ℂ) : ℂ ⊗[ℝ] 𝔤) (e₀ i) (f₀ i) :=
    fun i ↦ hh₀ i ▸ hsl2 i
  have hspan_top : LieSubalgebra.lieSpan ℂ (ℂ ⊗[ℝ] 𝔤) (Set.range e₀ ∪ Set.range f₀) = ⊤ :=
    LieAlgebra.lieSpan_range_union_eq_top_of_mem_rootSpace b e₀ f₀ hsl2' he₀ hf₀
  let FixSub : LieSubalgebra ℂ (ℂ ⊗[ℝ] 𝔤) :=
    { carrier := {w : ℂ ⊗[ℝ] 𝔤 | σ_η w = w}
      zero_mem' := map_zero σ_η
      add_mem' := fun {a c} ha hc ↦ by
        change σ_η (a + c) = a + c
        rw [map_add, ha, hc]
      smul_mem' := fun c {a} ha ↦ by
        change σ_η (c • a) = c • a
        rw [map_smul, ha]
      lie_mem' := fun {a c} ha hc ↦ by
        change σ_η ⁅a, c⁆ = ⁅a, c⁆
        rw [σ_η.map_lie, ha, hc] }
  have hgen_sub : Set.range e₀ ∪ Set.range f₀ ⊆ (FixSub : Set (ℂ ⊗[ℝ] 𝔤)) := by
    rintro w (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · have hspan1 := IsKilling.toSubmodule_rootSpace_eq_span
        ((i.1 : 𝔥_ℂ.root).1) (nonZero i) (e_pin i) (he_ne i) (he_mem i)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan1.le (he₀ i))
      rw [← hc]
      change σ_η (c • e_pin i) = c • e_pin i
      rw [map_smul, hη_fix i]
    · have hα_nz : (-(i.1 : 𝔥_ℂ.root).1 : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)).IsNonZero :=
        LieModule.Weight.isNonZero_neg.mpr (nonZero i)
      have hτ_ne : τ (e_pin i) ≠ 0 := fun h0 ↦ he_ne i (by
        rw [← TauCeti.tmulConj_involutive 𝔤 (e_pin i), h0, map_zero])
      have hτ_mem := tmulConj_mem_rootSpace_neg BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱
        (i.1 : 𝔥_ℂ.root).1 (he_mem i)
      have hspan1 := IsKilling.toSubmodule_rootSpace_eq_span
        (-(i.1 : 𝔥_ℂ.root).1) hα_nz (τ (e_pin i)) hτ_ne hτ_mem
      rw [LieModule.Weight.coe_neg] at hspan1
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan1.le (hf₀ i))
      rw [← hc]
      change σ_η (c • τ (e_pin i)) = c • τ (e_pin i)
      rw [map_smul, hη_τ i]
  have hFix_top : FixSub = ⊤ := top_unique (hspan_top ▸ LieSubalgebra.lieSpan_le.mpr hgen_sub)
  have hη_real : ∀ X : 𝔤, bAutLieEquiv (E := E) η.1 X = X := fun X ↦ by
    have hmem : (1 : ℂ) ⊗ₜ[ℝ] X ∈ FixSub := hFix_top ▸ LieSubalgebra.mem_top _
    have heq : σ_η ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] X := hmem
    dsimp only [σ_η] at heq
    rw [LieEquiv.baseChange_tmul] at heq
    simpa using congrArg (TauCeti.realPart 𝔤) heq
  exact inv_mul_eq_one.mp (Subtype.ext (eq_one_of_bAutLieEquiv_eq_refl hη_real))

private theorem exists_torus_forall_torusWeightIm_eq
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (b : (IsKilling.rootSystem (complexifiedTorusSubalgebra 𝔱)).Base)
    (c : b.support → ℝ) :
    ∃ X : 𝔱, ∀ i : b.support,
      torusWeightIm 𝔱 (i.1 : (complexifiedTorusSubalgebra 𝔱).root).1 X = c i := by
  classical
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  let P := IsKilling.rootSystem 𝔥_ℂ
  obtain ⟨h, hh⟩ := b.exists_forall_root'_eq
    (fun β ↦ if hβ : β ∈ b.support then (c ⟨β, hβ⟩ : ℂ) * Complex.I else 0)
  let X : 𝔱 := ⟨TauCeti.realPart 𝔤 h.1, ((mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2).1⟩
  refine ⟨X, fun i ↦ ?_⟩
  have h1 := hh i.1 i.2
  simp only [i.2, ↓reduceDIte] at h1
  have h2 : P.root' i.1 h = (i.1.1 : 𝔥_ℂ → ℂ) h := by
    simp [P, RootPairing.root', IsKilling.rootSystem_root_apply]
  rw [h2, torusWeight_apply_full BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 i.1.1 h] at h1
  simpa using congrArg Complex.im h1

private theorem isPos_iff_torusWeightIm_pos
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (b : (IsKilling.rootSystem (complexifiedTorusSubalgebra 𝔱)).Base)
    {H_test : 𝔱}
    (hpos_supp : ∀ i : b.support,
      0 < torusWeightIm 𝔱 (i.1 : (complexifiedTorusSubalgebra 𝔱).root).1 H_test)
    (β : (complexifiedTorusSubalgebra 𝔱).root) :
    (b.IsPos β → 0 < torusWeightIm 𝔱 β.1 H_test) ∧
      (¬ b.IsPos β → torusWeightIm 𝔱 β.1 H_test < 0) := by
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  let P := IsKilling.rootSystem 𝔥_ℂ
  have hpos_dir : ∀ γ : 𝔥_ℂ.root, b.IsPos γ → 0 < torusWeightIm 𝔱 γ.1 H_test := fun γ hγ ↦ by
    obtain ⟨f, -, hf⟩ :=
      TauCeti.exists_root_eq_sum_nat_of_mem_posRoots P b ((TauCeti.mem_posRoots P b γ).mpr hγ)
    have hex_k : ∃ k ∈ b.support, f k ≠ 0 := by
      by_contra! hall
      exact P.ne_zero γ (hf.trans (Finset.sum_eq_zero fun k hk ↦ by simp [hall k hk]))
    obtain ⟨k, hk, hfk⟩ := hex_k
    let h_el : 𝔥_ℂ := ⟨(1 : ℂ) ⊗ₜ[ℝ] H_test.1, one_tmul_mem_complexifiedTorusSubalgebra H_test.2⟩
    have heval := LinearMap.congr_fun hf h_el
    dsimp only [P] at heval
    simp only [IsKilling.rootSystem_root_apply, LinearMap.sum_apply, LinearMap.smul_apply] at heval
    have him := congrArg Complex.im heval
    simp only [LieModule.Weight.toLinear_apply] at him
    have hlhs_im : (γ.1 h_el).im = torusWeightIm 𝔱 γ.1 H_test := rfl
    rw [hlhs_im, Complex.im_sum] at him
    have hrhs_im : (∑ j ∈ b.support, (f j • j.1 h_el).im) =
        ∑ j ∈ b.support, (f j : ℝ) * torusWeightIm 𝔱 j.1 H_test := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [torusWeight_apply_one_tmul BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 j.1 H_test,
        nsmul_eq_mul, ← mul_assoc, Complex.mul_I_im, Complex.re_mul_ofReal, Complex.natCast_re]
    rw [him, hrhs_im]
    exact Finset.sum_pos' (fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (hpos_supp ⟨j, hj⟩).le)
      ⟨k, hk, mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hfk)) (hpos_supp ⟨k, hk⟩)⟩
  refine ⟨hpos_dir β, fun hnot ↦ ?_⟩
  let _ := P.indexNeg
  have hneg_pos : b.IsPos (-β) := (RootPairing.Base.IsPos.neg_iff_not b β).mpr hnot
  have hpos_neg := hpos_dir (-β) hneg_pos
  have hroot_neg : P.root (-β) = -P.root β := P.root_neg_index β
  have heval := LinearMap.congr_fun hroot_neg
    ⟨(1 : ℂ) ⊗ₜ[ℝ] H_test.1, one_tmul_mem_complexifiedTorusSubalgebra H_test.2⟩
  have him := congrArg Complex.im heval
  change torusWeightIm 𝔱 (-β : 𝔥_ℂ.root).1 H_test = -torusWeightIm 𝔱 β.1 H_test at him
  linarith

private theorem exists_support_perm_of_torus_aut
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (b : (IsKilling.rootSystem (complexifiedTorusSubalgebra 𝔱)).Base)
    (σ₂ : ℂ ⊗[ℝ] 𝔤 ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] 𝔤)
    (h𝔥_ψ₂ : (complexifiedTorusSubalgebra 𝔱).map σ₂.toLieHom = complexifiedTorusSubalgebra 𝔱)
    (hfwd : ∀ γ : (complexifiedTorusSubalgebra 𝔱).root, b.IsPos γ →
      b.IsPos ⟨TauCeti.weightPerm σ₂ h𝔥_ψ₂ γ.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          TauCeti.weightPerm_isNonZero σ₂ h𝔥_ψ₂
            ((complexifiedTorusSubalgebra 𝔱).isNonZero_coe_root γ)⟩⟩) :
    ∃ j_equiv : Equiv.Perm b.support, ∀ i : b.support,
      TauCeti.weightPerm σ₂ h𝔥_ψ₂ (i.1 : (complexifiedTorusSubalgebra 𝔱).root).1 =
        ((j_equiv i).1 : (complexifiedTorusSubalgebra 𝔱).root).1 := by
  classical
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  let π₂ : Equiv.Perm 𝔥_ℂ.root :=
    { toFun := fun α ↦ ⟨TauCeti.weightPerm σ₂ h𝔥_ψ₂ α.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          TauCeti.weightPerm_isNonZero σ₂ h𝔥_ψ₂ (𝔥_ℂ.isNonZero_coe_root α)⟩⟩
      invFun := fun α ↦ ⟨(TauCeti.weightPerm σ₂ h𝔥_ψ₂).symm α.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          TauCeti.weightPerm_symm_isNonZero σ₂ h𝔥_ψ₂ (𝔥_ℂ.isNonZero_coe_root α)⟩⟩
      left_inv := fun α ↦ Subtype.ext ((TauCeti.weightPerm σ₂ h𝔥_ψ₂).symm_apply_apply α.1)
      right_inv := fun α ↦ Subtype.ext ((TauCeti.weightPerm σ₂ h𝔥_ψ₂).apply_symm_apply α.1) }
  have hpos_pres : ∀ α : 𝔥_ℂ.root, b.IsPos α ↔ b.IsPos (π₂ α) := by
    intro α
    refine ⟨hfwd α, fun hpos_πα ↦ ?_⟩
    by_contra hnot_α
    let _ := (IsKilling.rootSystem 𝔥_ℂ).indexNeg
    have hneg_α : b.IsPos (-α) := (RootPairing.Base.IsPos.neg_iff_not b α).mpr hnot_α
    have hpos_π_neg : b.IsPos (π₂ (-α)) := hfwd (-α) hneg_α
    have hπ_neg : π₂ (-α) = -(π₂ α) := by
      refine Subtype.ext ?_
      have hcoe : ((-α : 𝔥_ℂ.root) : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)) = -α.1 := by
        ext y
        exact LinearMap.congr_fun ((IsKilling.rootSystem 𝔥_ℂ).root_neg_index α) y
      have hcoe2 : ((-(π₂ α) : 𝔥_ℂ.root) : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)) = -(π₂ α).1 := by
        ext y
        exact LinearMap.congr_fun ((IsKilling.rootSystem 𝔥_ℂ).root_neg_index (π₂ α)) y
      rw [hcoe2]
      dsimp only [π₂, Equiv.coe_fn_mk]
      rw [hcoe, TauCeti.weightPerm_neg]
    rw [hπ_neg] at hpos_π_neg
    exact ((RootPairing.Base.IsPos.neg_iff_not b (π₂ α)).mp hpos_π_neg) hpos_πα
  have hroot_eq : ∀ (r : 𝔥_ℂ.root) (z : 𝔥_ℂ),
      (IsKilling.rootSystem 𝔥_ℂ).root r z = r.1 z := fun r z ↦ by
    rw [IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply]
  have hsupp_pres : ∀ i : b.support, π₂ i.1 ∈ b.support := fun i ↦ by
    rw [TauCeti.mem_support_iff_isPos_and_forall_ne_add]
    refine ⟨(hpos_pres i.1).mp (RootPairing.Base.isPos_of_mem_support i.2),
      fun j k hj hk hsum ↦ ?_⟩
    have hj' : b.IsPos (π₂.symm j) := (hpos_pres (π₂.symm j)).mpr (by simpa using hj)
    have hk' : b.IsPos (π₂.symm k) := (hpos_pres (π₂.symm k)).mpr (by simpa using hk)
    have hsum' : (IsKilling.rootSystem 𝔥_ℂ).root i.1 =
        (IsKilling.rootSystem 𝔥_ℂ).root (π₂.symm j) +
          (IsKilling.rootSystem 𝔥_ℂ).root (π₂.symm k) := by
      refine LinearMap.ext fun y ↦ ?_
      let y' : 𝔥_ℂ := σ₂.ofSubalgebras 𝔥_ℂ 𝔥_ℂ h𝔥_ψ₂ y
      have hy : (IsKilling.rootSystem 𝔥_ℂ).root (π₂ i.1) y' =
          (IsKilling.rootSystem 𝔥_ℂ).root j y' + (IsKilling.rootSystem 𝔥_ℂ).root k y' :=
        LinearMap.congr_fun hsum y'
      have hl : (IsKilling.rootSystem 𝔥_ℂ).root (π₂ i.1) y' =
          (IsKilling.rootSystem 𝔥_ℂ).root i.1 y := by
        refine (hroot_eq (π₂ i.1) y').trans (Eq.trans ?_ (hroot_eq i.1 y).symm)
        dsimp only [π₂, Equiv.coe_fn_mk, y']
        rw [TauCeti.weightPerm_apply_apply, LieEquiv.symm_apply_apply]
      have hr1 : (IsKilling.rootSystem 𝔥_ℂ).root j y' =
          (IsKilling.rootSystem 𝔥_ℂ).root (π₂.symm j) y := by
        refine (hroot_eq j y').trans (Eq.trans ?_ (hroot_eq (π₂.symm j) y).symm)
        dsimp only [π₂, Equiv.coe_fn_symm_mk, y']
        exact (TauCeti.weightPerm_symm_apply_apply σ₂ h𝔥_ψ₂ j.1 y).symm
      have hr2 : (IsKilling.rootSystem 𝔥_ℂ).root k y' =
          (IsKilling.rootSystem 𝔥_ℂ).root (π₂.symm k) y := by
        refine (hroot_eq k y').trans (Eq.trans ?_ (hroot_eq (π₂.symm k) y).symm)
        dsimp only [π₂, Equiv.coe_fn_symm_mk, y']
        exact (TauCeti.weightPerm_symm_apply_apply σ₂ h𝔥_ψ₂ k.1 y).symm
      rw [LinearMap.add_apply]
      exact (hl.symm.trans hy).trans (congrArg₂ (· + ·) hr1 hr2)
    exact (TauCeti.mem_support_iff_isPos_and_forall_ne_add.mp i.2).2 _ _ hj' hk' hsum'
  let j_map : b.support → b.support := fun i ↦ ⟨π₂ i.1, hsupp_pres i⟩
  have hj_inj : Function.Injective j_map := fun i₁ i₂ h ↦
    Subtype.ext (π₂.injective (congrArg Subtype.val h))
  exact ⟨Equiv.ofBijective j_map ⟨hj_inj, Finite.surjective_of_injective hj_inj⟩, fun _ ↦ rfl⟩

private def weylEnd
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] (T : Subgroup L) [IsMulCommutative T] :
    T.normalizerQuotient →*
      Module.End ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T).toSubmodule :=
  QuotientGroup.lift (T.subgroupOf (Subgroup.normalizer (T : Set L)))
    { toFun := fun n ↦
        { toFun := fun X ↦ ⟨Ad (I := 𝓘(ℝ, E)) n.1 X.1, Ad_mem_lieSubalgebraOfSubgroup n.2 X.2⟩
          map_add' := fun X Y ↦ Subtype.ext (map_add (Ad (I := 𝓘(ℝ, E)) n.1) X.1 Y.1)
          map_smul' := fun r X ↦ Subtype.ext (map_smul (Ad (I := 𝓘(ℝ, E)) n.1) r X.1) }
      map_one' := LinearMap.ext fun X ↦ Subtype.ext (by simp)
      map_mul' := fun a b ↦ LinearMap.ext fun X ↦ Subtype.ext (by
        change Ad (I := 𝓘(ℝ, E)) (a.1 * b.1) X.1 =
          Ad (I := 𝓘(ℝ, E)) a.1 (Ad (I := 𝓘(ℝ, E)) b.1 X.1)
        rw [Ad_mul, LieEquiv.trans_apply]) }
    fun n hn ↦ LinearMap.ext fun X ↦ Subtype.ext (by
      rw [one_apply_eq_self]
      exact Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (K := T) hn X.2)

private theorem coe_weylEnd_mk_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] (T : Subgroup L) [IsMulCommutative T]
    (n : Subgroup.normalizer (T : Set L))
    (X : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T).toSubmodule) :
    (weylEnd T (QuotientGroup.mk n) X : LeftInvariantDerivation 𝓘(ℝ, E) L) =
      Ad (I := 𝓘(ℝ, E)) n.1 X.1 :=
  rfl

private theorem exists_conj_mul_preserves_torus_and_base
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [CompactSpace L] [IsTopologicalGroup L]
    {T : Subgroup L} (hT : IsMaximalTorus T) (hT_cl : IsClosed (T : Set L))
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (haut_BK : ∀ (σ : LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L)
      (x y : LeftInvariantDerivation 𝓘(ℝ, E) L), BK (σ x) (σ y) = BK x y)
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (φ : BirkhoffAut L) :
    ∃ (g₂ : L) (hT_ψ₂ :
        T.map (BirkhoffAut.conj g₂ * φ).toContinuousMulEquiv.toMulEquiv.toMonoidHom = T)
      (j_equiv : Equiv.Perm b.support),
      let 𝔥_ℂ := complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)
      let ψ₂ := BirkhoffAut.conj g₂ * φ
      let h𝔥_ψ₂ := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) ψ₂)
        (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl ψ₂ hT_ψ₂)
      ∀ i : b.support,
        TauCeti.weightPerm ((bAutLieEquiv (E := E) ψ₂).baseChange ℂ) h𝔥_ψ₂ (i.1 : 𝔥_ℂ.root).1 =
          ((j_equiv i).1 : 𝔥_ℂ.root).1 := by
  classical
  by_contra h_goal
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  have _ : IsMulCommutative T := hT.isTorus.isMulCommutative
  obtain ⟨H₀, hH₀⟩ :=
    exists_torus_forall_torusWeightIm_eq BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b (fun _ ↦ 1)
  have hH₀_pos : ∀ i : b.support, 0 < torusWeightIm 𝔱 (i.1 : 𝔥_ℂ.root).1 H₀ := fun i ↦ by
    rw [hH₀ i]
    exact zero_lt_one
  have hT_φ_max : IsMaximalTorus (T.map φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom) :=
    hT.map_mulEquiv φ.toContinuousMulEquiv.toMulEquiv
      φ.toContinuousMulEquiv.continuous φ.toContinuousMulEquiv.symm.continuous
  obtain ⟨g₁, hg₁⟩ := hT_φ_max.exists_map_conj_eq 𝓘(ℝ, E) hT
  let ψ₁ : BirkhoffAut L := BirkhoffAut.conj g₁ * φ
  have hT_ψ₁ : T.map ψ₁.toContinuousMulEquiv.toMulEquiv.toMonoidHom = T := by
    have hcomp : ψ₁.toContinuousMulEquiv.toMulEquiv.toMonoidHom =
        (MulAut.conj g₁).toMonoidHom.comp φ.toContinuousMulEquiv.toMulEquiv.toMonoidHom := by
      ext x
      simp [ψ₁]
    rw [hcomp, ← Subgroup.map_map, hg₁]
  have h𝔱_ψ₁ := map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl ψ₁ hT_ψ₁
  let V₁ : 𝔱 := ⟨bAutLieEquiv (E := E) ψ₁ H₀.1, h𝔱_ψ₁.le ⟨H₀.1, H₀.2, rfl⟩⟩
  have _ : Finite T.normalizerQuotient := hT.finite_normalizerQuotient 𝓘(ℝ, E)
  obtain ⟨w, hw⟩ := Finite.exists_max fun w : T.normalizerQuotient ↦
    BK (weylEnd T w V₁).1 H₀.1
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  let g₂ : L := n.1 * g₁
  let ψ₂ : BirkhoffAut L := BirkhoffAut.conj g₂ * φ
  have hψ₂_eq : ψ₂ = BirkhoffAut.conj n.1 * ψ₁ := by
    dsimp only [ψ₂, ψ₁, g₂]
    rw [map_mul, mul_assoc]
  have hn_map : T.map (MulAut.conj n.1).toMonoidHom = T := by
    ext x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (Subgroup.mem_normalizer_iff.mp n.2 t).mp ht
    · intro hx
      refine ⟨n.1⁻¹ * x * n.1, ?_, by
        simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
        simp [mul_assoc]⟩
      have hn_inv : n.1⁻¹ ∈ Subgroup.normalizer (T : Set L) :=
        (Subgroup.normalizer (T : Set L)).inv_mem n.2
      simpa [inv_inv] using (Subgroup.mem_normalizer_iff.mp hn_inv x).mp hx
  have hT_ψ₂ : T.map ψ₂.toContinuousMulEquiv.toMulEquiv.toMonoidHom = T := by
    have hcomp : ψ₂.toContinuousMulEquiv.toMulEquiv.toMonoidHom =
        (MulAut.conj n.1).toMonoidHom.comp ψ₁.toContinuousMulEquiv.toMulEquiv.toMonoidHom := by
      ext x
      rw [hψ₂_eq]
      simp
    rw [hcomp, ← Subgroup.map_map, hT_ψ₁, hn_map]
  have h𝔱_ψ₂ := map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl ψ₂ hT_ψ₂
  have h𝔥_ψ₂ := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) ψ₂) h𝔱_ψ₂
  let V₂ : 𝔱 := ⟨bAutLieEquiv (E := E) ψ₂ H₀.1, h𝔱_ψ₂.le ⟨H₀.1, H₀.2, rfl⟩⟩
  have hV₂_eq : V₂.1 = Ad (I := 𝓘(ℝ, E)) n.1 V₁.1 := by
    change bAutLieEquiv (E := E) ψ₂ H₀.1 = _
    rw [hψ₂_eq, bAutLieEquiv_mul, bAutLieEquiv_conj]
  let σ₂ := (bAutLieEquiv (E := E) ψ₂).baseChange ℂ
  let π₂ : Equiv.Perm 𝔥_ℂ.root :=
    { toFun := fun α ↦ ⟨TauCeti.weightPerm σ₂ h𝔥_ψ₂ α.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          TauCeti.weightPerm_isNonZero σ₂ h𝔥_ψ₂ (𝔥_ℂ.isNonZero_coe_root α)⟩⟩
      invFun := fun α ↦ ⟨(TauCeti.weightPerm σ₂ h𝔥_ψ₂).symm α.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          TauCeti.weightPerm_symm_isNonZero σ₂ h𝔥_ψ₂ (𝔥_ℂ.isNonZero_coe_root α)⟩⟩
      left_inv := fun α ↦ Subtype.ext ((TauCeti.weightPerm σ₂ h𝔥_ψ₂).symm_apply_apply α.1)
      right_inv := fun α ↦ Subtype.ext ((TauCeti.weightPerm σ₂ h𝔥_ψ₂).apply_symm_apply α.1) }
  have him_V₂ : ∀ β : 𝔥_ℂ.root, torusWeightIm 𝔱 β.1 V₂ = torusWeightIm 𝔱 (π₂.symm β).1 H₀ :=
    fun β ↦ by
      have h1 : (π₂.symm β).1 ⟨(1 : ℂ) ⊗ₜ[ℝ] H₀.1, one_tmul_mem_complexifiedTorusSubalgebra H₀.2⟩ =
          β.1 ⟨(1 : ℂ) ⊗ₜ[ℝ] V₂.1, one_tmul_mem_complexifiedTorusSubalgebra V₂.2⟩ := by
        dsimp only [π₂, Equiv.coe_fn_symm_mk]
        rw [TauCeti.weightPerm_symm_apply_apply]
        congr 1
        refine Subtype.ext ?_
        change σ₂ ((1 : ℂ) ⊗ₜ[ℝ] H₀.1) = (1 : ℂ) ⊗ₜ[ℝ] V₂.1
        dsimp only [σ₂, V₂]
        rw [LieEquiv.baseChange_tmul]
      exact (congrArg Complex.im h1).symm
  have hfwd : ∀ γ : 𝔥_ℂ.root, b.IsPos γ → b.IsPos (π₂ γ) := fun γ hγ ↦ by
    by_contra hnot
    let β := π₂ γ
    have hβ_H₀ : torusWeightIm 𝔱 β.1 H₀ < 0 :=
      (isPos_iff_torusWeightIm_pos BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b hH₀_pos β).2 hnot
    have hβ_V₂ : 0 < torusWeightIm 𝔱 β.1 V₂ := by
      rw [him_V₂ β, show π₂.symm β = γ from π₂.symm_apply_apply γ]
      exact (isPos_iff_torusWeightIm_pos BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b hH₀_pos γ).1 hγ
    obtain ⟨H_β, r_β, n_β, hHβ_ne, hrβ_pos, hnβ_norm, hBK_Hβ, hAd_nβ⟩ :=
      exists_weyl_reflection_of_root hT BK hsymm_BK hpos_BK hinv_BK haut_BK β
    have hBHβ_pos : 0 < BK H_β.1 H_β.1 := hpos_BK H_β.1 hHβ_ne
    let n' : Subgroup.normalizer (T : Set L) := ⟨n_β, hnβ_norm⟩ * n
    have hle := hw (QuotientGroup.mk n')
    rw [coe_weylEnd_mk_apply, coe_weylEnd_mk_apply] at hle
    have hn'_act : Ad (I := 𝓘(ℝ, E)) (n' : L) V₁.1 = Ad (I := 𝓘(ℝ, E)) n_β V₂.1 := by
      change Ad (I := 𝓘(ℝ, E)) (n_β * n.1) V₁.1 = _
      rw [Ad_mul, LieEquiv.trans_apply, hV₂_eq]
    rw [← hV₂_eq, hn'_act, hAd_nβ V₂] at hle
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hle
    have hnum1 : BK V₂.1 H_β.1 = -(torusWeightIm 𝔱 β.1 V₂ * r_β) :=
      (hsymm_BK.eq V₂.1 H_β.1).trans (hBK_Hβ V₂)
    have hnum2 : BK H_β.1 H₀.1 = -(torusWeightIm 𝔱 β.1 H₀ * r_β) := hBK_Hβ H₀
    have hprod_neg : BK V₂.1 H_β.1 * BK H_β.1 H₀.1 < 0 := by
      rw [hnum1, hnum2]
      have hp1 : 0 < torusWeightIm 𝔱 β.1 V₂ * r_β := mul_pos hβ_V₂ hrβ_pos
      have hn2 : torusWeightIm 𝔱 β.1 H₀ * r_β < 0 := mul_neg_of_neg_of_pos hβ_H₀ hrβ_pos
      nlinarith
    have hquot_neg : (2 * BK V₂.1 H_β.1 / BK H_β.1 H_β.1) * BK H_β.1 H₀.1 < 0 := by
      have hrw : (2 * BK V₂.1 H_β.1 / BK H_β.1 H_β.1) * BK H_β.1 H₀.1 =
          2 * (BK V₂.1 H_β.1 * BK H_β.1 H₀.1) / BK H_β.1 H_β.1 := by ring
      rw [hrw]
      exact div_neg_of_neg_of_pos (by linarith) hBHβ_pos
    linarith
  obtain ⟨j_equiv, hj_wt⟩ := exists_support_perm_of_torus_aut 𝔱 b σ₂ h𝔥_ψ₂ hfwd
  exact h_goal ⟨g₂, hT_ψ₂, j_equiv, hj_wt⟩

private theorem exists_torus_phase_killer
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (b : (IsKilling.rootSystem (complexifiedTorusSubalgebra 𝔱)).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] 𝔤)
    (he_mem : ∀ i : b.support,
      e_pin i ∈ LieAlgebra.rootSpace (complexifiedTorusSubalgebra 𝔱)
        (i.1 : (complexifiedTorusSubalgebra 𝔱).root).1)
    (he_norm : ∀ i : b.support, complexBilinNormSq BK (e_pin i) = 1)
    (he_ne : ∀ i : b.support, e_pin i ≠ 0)
    (σ_real : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤)
    (h𝔥_ψ₂ : (complexifiedTorusSubalgebra 𝔱).map (σ_real.baseChange ℂ).toLieHom =
      complexifiedTorusSubalgebra 𝔱)
    (j_equiv : Equiv.Perm b.support)
    (hj_wt : ∀ i : b.support,
      TauCeti.weightPerm (σ_real.baseChange ℂ) h𝔥_ψ₂
          (i.1 : (complexifiedTorusSubalgebra 𝔱).root).1 =
        ((j_equiv i).1 : (complexifiedTorusSubalgebra 𝔱).root).1) :
    ∃ X_t : 𝔱, ∀ i : b.support,
      (σ_real.baseChange ℂ) (e_pin i) =
        (Complex.exp ((torusWeightIm 𝔱 (j_equiv i).1.1 X_t : ℂ) * Complex.I))⁻¹ •
          e_pin (j_equiv i) := by
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  let σ₂ := σ_real.baseChange ℂ
  obtain ⟨_, _, hsmul_C, haut_C⟩ := complexBilinNormSq_props BK hsymm_BK hpos_BK haut_BK
  have hscale_i : ∀ i : b.support, ∃ θ : ℝ,
      σ₂ (e_pin i) = Complex.exp ((θ : ℂ) * Complex.I) • e_pin (j_equiv i) := fun i ↦ by
    have hmem_img : σ₂ (e_pin i) ∈ LieAlgebra.rootSpace 𝔥_ℂ (j_equiv i).1.1 := by
      rw [← hj_wt i]
      exact TauCeti.map_mem_rootSpace_weightPerm σ₂ h𝔥_ψ₂ (he_mem i)
    have hspan1 := IsKilling.toSubmodule_rootSpace_eq_span
      (j_equiv i).1.1 (𝔥_ℂ.isNonZero_coe_root _) (e_pin (j_equiv i))
      (he_ne (j_equiv i)) (he_mem (j_equiv i))
    obtain ⟨u_c, hu_c⟩ := Submodule.mem_span_singleton.mp (hspan1.le hmem_img)
    have hnorm_u : ‖u_c‖ = 1 := by
      have h1 : complexBilinNormSq BK (σ₂ (e_pin i)) = 1 :=
        (haut_C σ_real (e_pin i)).trans (he_norm i)
      rw [← hu_c, hsmul_C, he_norm (j_equiv i), mul_one] at h1
      exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg u_c])
    refine ⟨Complex.arg u_c, ?_⟩
    have hexp_arg : Complex.exp ((Complex.arg u_c : ℂ) * Complex.I) = u_c := by
      have h := Complex.norm_mul_exp_arg_mul_I u_c
      rwa [hnorm_u, Complex.ofReal_one, one_mul] at h
    rw [hexp_arg, hu_c]
  obtain ⟨θ_fn, hθ_fn⟩ := Classical.axiomOfChoice hscale_i
  obtain ⟨X_t, hX_t⟩ := exists_torus_forall_torusWeightIm_eq BK hsymm_BK hpos_BK hinv_BK haut_BK
    𝔱 b (fun k ↦ -θ_fn (j_equiv.symm k))
  refine ⟨X_t, fun i ↦ ?_⟩
  rw [hθ_fn i, hX_t (j_equiv i), j_equiv.symm_apply_apply]
  congr 1
  have hneg : ((-(θ_fn i) : ℝ) : ℂ) * Complex.I = -((θ_fn i : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hneg, Complex.exp_neg, inv_inv]

private theorem conjRange_sup_pinnedAutSubgroup_eq_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [CompactSpace L] [IsTopologicalGroup L]
    {T : Subgroup L} (hT : IsMaximalTorus T) (hT_cl : IsClosed (T : Set L))
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (haut_BK : ∀ (σ : LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L)
      (x y : LeftInvariantDerivation 𝓘(ℝ, E) L), BK (σ x) (σ y) = BK x y)
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)
    (he_mem : ∀ i : b.support,
      e_pin i ∈ LieAlgebra.rootSpace
        (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
        (i.1 : (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).root).1)
    (he_norm : ∀ i : b.support, complexBilinNormSq BK (e_pin i) = 1)
    (he_ne : ∀ i : b.support, e_pin i ≠ 0) :
    (BirkhoffAut.conjHom (G := L)).toMonoidHom.range ⊔ pinnedAutSubgroup hT_cl b e_pin = ⊤ := by
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  have _ : IsMulCommutative T := hT.isTorus.isMulCommutative
  rw [eq_top_iff]
  intro φ _
  by_contra h_goal
  obtain ⟨g₂, hT_ψ₂, j_equiv, hj_wt⟩ :=
    exists_conj_mul_preserves_torus_and_base hT hT_cl BK hsymm_BK hpos_BK hinv_BK haut_BK b φ
  let ψ₂ : BirkhoffAut L := BirkhoffAut.conj g₂ * φ
  have h𝔱_ψ₂ := map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl ψ₂ hT_ψ₂
  have h𝔥_ψ₂ := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) ψ₂) h𝔱_ψ₂
  let σ₂ := (bAutLieEquiv (E := E) ψ₂).baseChange ℂ
  obtain ⟨X_t, hX_t⟩ := exists_torus_phase_killer BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b e_pin
    he_mem he_norm he_ne (bAutLieEquiv (E := E) ψ₂) h𝔥_ψ₂ j_equiv hj_wt
  let t_el : L := lieExp (I := 𝓘(ℝ, E)) X_t.1
  have ht_mem : t_el ∈ T := lieExp_mem_of_mem_lieSubalgebraOfSubgroup hT_cl X_t.2
  let ψ₃ : BirkhoffAut L := BirkhoffAut.conj t_el * ψ₂
  have ht_map : T.map (MulAut.conj t_el).toMonoidHom = T := by
    ext x
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact T.mul_mem (T.mul_mem ht_mem hy) (T.inv_mem ht_mem)
    · intro hx
      refine ⟨t_el⁻¹ * x * t_el, T.mul_mem (T.mul_mem (T.inv_mem ht_mem) hx) ht_mem, ?_⟩
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
      simp [mul_assoc]
  have hT_ψ₃ : T.map ψ₃.toContinuousMulEquiv.toMulEquiv.toMonoidHom = T := by
    have hcomp : ψ₃.toContinuousMulEquiv.toMulEquiv.toMonoidHom =
        (MulAut.conj t_el).toMonoidHom.comp ψ₂.toContinuousMulEquiv.toMulEquiv.toMonoidHom := by
      ext x
      simp [ψ₃]
    rw [hcomp, ← Subgroup.map_map, hT_ψ₂, ht_map]
  have heq_equiv₃ : (bAutLieEquiv (E := E) ψ₃).baseChange ℂ =
      σ₂.trans ((Ad (I := 𝓘(ℝ, E)) t_el).baseChange ℂ) := by
    rw [← LieEquiv.baseChange_trans]
    congr 1
    refine LieEquiv.ext fun X ↦ ?_
    change bAutLieEquiv (E := E) (BirkhoffAut.conj t_el * ψ₂) X = _
    rw [bAutLieEquiv_mul, bAutLieEquiv_conj]
    rfl
  have hψ₃_mem : ψ₃ ∈ pinnedAutSubgroup hT_cl b e_pin := by
    rw [mem_pinnedAutSubgroup_iff]
    refine ⟨hT_ψ₃, fun i ↦ ⟨j_equiv i, ?_, ?_⟩⟩
    · ext y
      rw [TauCeti.weightPerm_apply_apply]
      let h𝔥_ψ₃ := map_complexifiedTorusSubalgebra_baseChange (bAutLieEquiv (E := E) ψ₃)
        (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl ψ₃ hT_ψ₃)
      have had_fix : ∀ h : 𝔥_ℂ, ((Ad (I := 𝓘(ℝ, E)) t_el).baseChange ℂ).symm h.1 = h.1 :=
        fun h ↦ by
          have h_real : ∀ A ∈ 𝔱, (Ad (I := 𝓘(ℝ, E)) t_el).symm A = A := fun A hA ↦ by
            rw [← Ad_inv]
            exact Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (T.inv_mem ht_mem) hA
          obtain ⟨hr, hi⟩ := (mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2
          conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 h.1]
          rw [LieEquiv.baseChange_symm, map_add, LieEquiv.baseChange_tmul,
            LieEquiv.baseChange_tmul, h_real _ hr, h_real _ hi,
            TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 h.1]
      have hsymm_y :
          ((((bAutLieEquiv (E := E) ψ₃).baseChange ℂ).ofSubalgebras 𝔥_ℂ 𝔥_ℂ h𝔥_ψ₃).symm y :
            ℂ ⊗[ℝ] 𝔤) = ((σ₂.ofSubalgebras 𝔥_ℂ 𝔥_ℂ h𝔥_ψ₂).symm y : ℂ ⊗[ℝ] 𝔤) := by
        rw [LieEquiv.ofSubalgebras_symm_apply, LieEquiv.ofSubalgebras_symm_apply, heq_equiv₃]
        change σ₂.symm (((Ad (I := 𝓘(ℝ, E)) t_el).baseChange ℂ).symm y.1) = σ₂.symm y.1
        rw [had_fix y]
      have hwt2 := DFunLike.congr_fun (hj_wt i) y
      have hwt2' : (i.1 : 𝔥_ℂ.root).1 ((σ₂.ofSubalgebras 𝔥_ℂ 𝔥_ℂ h𝔥_ψ₂).symm y) =
          ((j_equiv i).1 : 𝔥_ℂ.root).1 y :=
        (TauCeti.weightPerm_apply_apply σ₂ h𝔥_ψ₂ (i.1 : 𝔥_ℂ.root).1 y).symm.trans hwt2
      exact (congrArg (i.1.1 : 𝔥_ℂ → ℂ) (Subtype.ext hsymm_y)).trans hwt2'
    · have happ3 : ((bAutLieEquiv (E := E) ψ₃).baseChange ℂ) (e_pin i) =
          ((Ad (I := 𝓘(ℝ, E)) t_el).baseChange ℂ) (σ₂ (e_pin i)) :=
        DFunLike.congr_fun heq_equiv₃ (e_pin i)
      have had_exp := Ad_lieExp_baseChange_of_mem_rootSpace BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱
        _ (he_mem (j_equiv i)) X_t
      let c_exp : ℂ :=
        Complex.exp ((torusWeightIm 𝔱 (j_equiv i).1.1 X_t : ℂ) * Complex.I)
      have hc_ne : c_exp ≠ 0 := Complex.exp_ne_zero _
      have happ4 : ((Ad (I := 𝓘(ℝ, E)) t_el).baseChange ℂ) (σ₂ (e_pin i)) =
          c_exp⁻¹ • (((Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) X_t.1)).baseChange ℂ)
            (e_pin (j_equiv i))) :=
        (congrArg ((Ad (I := 𝓘(ℝ, E)) t_el).baseChange ℂ) (hX_t i)).trans
          (map_smul ((Ad (I := 𝓘(ℝ, E)) (lieExp (I := 𝓘(ℝ, E)) X_t.1)).baseChange ℂ) _ _)
      exact (happ3.trans happ4).trans
        ((congrArg (c_exp⁻¹ • ·) had_exp).trans
          ((smul_smul c_exp⁻¹ c_exp (e_pin (j_equiv i))).trans
            ((congrArg (· • e_pin (j_equiv i)) (inv_mul_cancel₀ hc_ne)).trans
              (one_smul ℂ _))))
  have hφ_prod : φ = (BirkhoffAut.conj (t_el * g₂))⁻¹ * ψ₃ := by
    dsimp only [ψ₃, ψ₂]
    rw [map_mul, mul_inv_rev]
    simp [mul_assoc]
  have hconj_mem : (BirkhoffAut.conj (t_el * g₂))⁻¹ ∈
      (BirkhoffAut.conjHom (G := L)).toMonoidHom.range :=
    Subgroup.inv_mem _ ⟨t_el * g₂, by simp⟩
  exact h_goal (hφ_prod ▸ Subgroup.mul_mem_sup hconj_mem hψ₃_mem)

private theorem mem_torusSubalgebra_of_lie_eq_zero_of_pos_supp
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
    (BK : LinearMap.BilinForm ℝ 𝔤) (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : 𝔤, x ≠ 0 → 0 < BK x x) (hinv_BK : BK.lieInvariant 𝔤)
    (haut_BK : ∀ (σ : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (x y : 𝔤), BK (σ x) (σ y) = BK x y)
    (𝔱 : LieSubalgebra ℝ 𝔤)
    [IsKilling ℂ (ℂ ⊗[ℝ] 𝔤)] [FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤)]
    [(complexifiedTorusSubalgebra 𝔱).IsCartanSubalgebra]
    [IsTriangularizable ℂ (complexifiedTorusSubalgebra 𝔱) (ℂ ⊗[ℝ] 𝔤)]
    (b : (IsKilling.rootSystem (complexifiedTorusSubalgebra 𝔱)).Base)
    {H_reg : 𝔱}
    (hHreg_pos : ∀ i : b.support,
      0 < torusWeightIm 𝔱 (i.1 : (complexifiedTorusSubalgebra 𝔱).root).1 H_reg)
    (X : 𝔤) (hX0 : ⁅H_reg.1, X⁆ = 0) :
    X ∈ 𝔱 := by
  classical
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  let h_r : 𝔥_ℂ := ⟨(1 : ℂ) ⊗ₜ[ℝ] H_reg.1, one_tmul_mem_complexifiedTorusSubalgebra H_reg.2⟩
  let f_lin : ℂ ⊗[ℝ] 𝔤 →ₗ[ℂ] ℂ ⊗[ℝ] 𝔤 := LieModule.toEnd ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤) h_r
  have hsup_le : (⨆ χ : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤),
      (LieModule.genWeightSpace (ℂ ⊗[ℝ] 𝔤) χ).toSubmodule) ≤
      𝔥_ℂ.toSubmodule ⊔ LinearMap.range f_lin := by
    refine iSup_le fun χ w hw ↦ ?_
    by_cases hχ : χ.IsNonZero
    · let β : 𝔥_ℂ.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
      have him_ne : torusWeightIm 𝔱 β.1 H_reg ≠ 0 := by
        by_cases hbpos : b.IsPos β
        · exact ((isPos_iff_torusWeightIm_pos BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b
            hHreg_pos β).1 hbpos).ne'
        · exact ((isPos_iff_torusWeightIm_pos BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b
            hHreg_pos β).2 hbpos).ne
      have hc_ne : χ h_r ≠ 0 := by
        rw [torusWeight_apply_one_tmul BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 H_reg]
        exact mul_ne_zero (Complex.ofReal_ne_zero.mpr him_ne) Complex.I_ne_zero
      have hw_eig : f_lin w = χ h_r • w :=
        (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hw) h_r
      exact Submodule.mem_sup_right ⟨(χ h_r)⁻¹ • w, by
        rw [map_smul, hw_eig, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]⟩
    · have hχ0 : (χ : 𝔥_ℂ → ℂ) = 0 := not_not.mp hχ
      have hw0 : w ∈ LieAlgebra.rootSpace 𝔥_ℂ 0 := hχ0 ▸ hw
      rw [LieAlgebra.rootSpace_zero_eq ℂ (ℂ ⊗[ℝ] 𝔤) 𝔥_ℂ] at hw0
      exact Submodule.mem_sup_left hw0
  have htop_wt : (⨆ χ : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤),
      (LieModule.genWeightSpace (ℂ ⊗[ℝ] 𝔤) χ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)]
    rfl
  rw [htop_wt] at hsup_le
  obtain ⟨y, hy, _, ⟨u, rfl⟩, hyu⟩ := Submodule.mem_sup.mp (hsup_le Submodule.mem_top :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ 𝔥_ℂ.toSubmodule ⊔ LinearMap.range f_lin)
  let A : 𝔤 := TauCeti.realPart 𝔤 y
  have hA_mem : A ∈ 𝔱 := ((mem_complexifiedTorusSubalgebra_iff 𝔱 y).mp hy).1
  let Z : 𝔤 := TauCeti.realPart 𝔤 u
  have hfu_re : TauCeti.realPart 𝔤 (f_lin u) = ⁅H_reg.1, Z⁆ := by
    change TauCeti.realPart 𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] H_reg.1, u⁆ = ⁅H_reg.1, Z⁆
    conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 u]
    rw [lie_add, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul]
    simp [Z]
  have hX_decomp : A + ⁅H_reg.1, Z⁆ = X := by
    have hre := congrArg (TauCeti.realPart 𝔤) hyu
    rw [map_add, hfu_re] at hre
    simpa [A] using hre
  have hHA0 : ⁅H_reg.1, A⁆ = 0 := by
    let a_el : 𝔥_ℂ := ⟨(1 : ℂ) ⊗ₜ[ℝ] A, one_tmul_mem_complexifiedTorusSubalgebra hA_mem⟩
    have h0 : ⁅h_r, a_el⁆ = 0 := trivial_lie_zero 𝔥_ℂ 𝔥_ℂ h_r a_el
    have hval : ⁅(1 : ℂ) ⊗ₜ[ℝ] H_reg.1, (1 : ℂ) ⊗ₜ[ℝ] A⁆ = (0 : ℂ ⊗[ℝ] 𝔤) :=
      congrArg Subtype.val h0
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at hval
    simpa using congrArg (TauCeti.realPart 𝔤) hval
  have hHHZ0 : ⁅H_reg.1, ⁅H_reg.1, Z⁆⁆ = 0 := by
    have h1 : ⁅H_reg.1, A + ⁅H_reg.1, Z⁆⁆ = 0 := hX_decomp.symm ▸ hX0
    rwa [lie_add, hHA0, zero_add] at h1
  have hBK0 : BK ⁅H_reg.1, Z⁆ ⁅H_reg.1, Z⁆ = 0 := by
    have hi := hinv_BK H_reg.1 ⁅H_reg.1, Z⁆ Z
    rw [hHHZ0, map_zero, LinearMap.zero_apply] at hi
    linarith
  have hHZ0 : ⁅H_reg.1, Z⁆ = 0 := by
    by_contra hne
    exact (hpos_BK _ hne).ne' hBK0
  rw [← hX_decomp, hHZ0, add_zero]
  exact hA_mem

private theorem mem_normalizer_of_map_conj_eq
    {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {T : Subgroup L} {g : L}
    (hT_g : T.map (BirkhoffAut.conj g).toContinuousMulEquiv.toMulEquiv.toMonoidHom = T) :
    g ∈ Subgroup.normalizer (T : Set L) := by
  rw [Subgroup.mem_normalizer_iff]
  intro t
  constructor
  · intro ht
    exact hT_g.le ⟨t, ht, BirkhoffAut.conj_apply g t⟩
  · intro hgt
    obtain ⟨s, hs, hgs⟩ := hT_g.ge hgt
    have hgs' : g * s * g⁻¹ = g * t * g⁻¹ := (BirkhoffAut.conj_apply g s).symm.trans hgs
    have h2 := congrArg (fun x ↦ g⁻¹ * x * g) hgs'
    have hl : g⁻¹ * (g * s * g⁻¹) * g = s := by simp [mul_assoc]
    have hr : g⁻¹ * (g * t * g⁻¹) * g = t := by simp [mul_assoc]
    rw [hl, hr] at h2
    exact h2 ▸ hs

private theorem forall_zpowers_exists_bij
    {W S V : Type*} [Group W] [AddCommGroup V] [Module ℝ V]
    (ρ : W →* Module.End ℝ V) (wFn : S → V → ℝ) (w : W)
    (j : S → S) (hj : Function.Bijective j)
    (hstep : ∀ (Z : V) (k : S), wFn (j k) (ρ w Z) = wFn k Z)
    (u : Subgroup.zpowers w) :
    ∃ f : S → S, Function.Bijective f ∧ ∀ (Z : V) (i : S), wFn i (ρ u.1 Z) = wFn (f i) Z := by
  let Stab : Subgroup W :=
    { carrier := {x | ∃ f : S → S, Function.Bijective f ∧
        ∀ (Z : V) (i : S), wFn i (ρ x Z) = wFn (f i) Z}
      one_mem' := ⟨id, Function.bijective_id, fun Z i ↦ by
        rw [map_one, one_apply_eq_self]
        rfl⟩
      mul_mem' := fun {x₁ x₂} ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩ ↦
        ⟨f₂ ∘ f₁, hf₂.comp hf₁, fun Z i ↦ by
          rw [map_mul, mul_apply_eq_comp, h₁, h₂]
          rfl⟩
      inv_mem' := fun {x} ⟨f, hf, h⟩ ↦ by
        let ef := Equiv.ofBijective f hf
        refine ⟨ef.symm, ef.symm.bijective, fun Z k ↦ ?_⟩
        have hk := h (ρ x⁻¹ Z) (ef.symm k)
        have hcan : ρ x (ρ x⁻¹ Z) = Z := by
          have hmul : (ρ x * ρ x⁻¹) Z = ρ x (ρ x⁻¹ Z) := by rw [mul_apply_eq_comp]
          rw [← hmul, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        have hef : f (ef.symm k) = k := ef.apply_symm_apply k
        rw [hcan, hef] at hk
        exact hk.symm }
  let ej := Equiv.ofBijective j hj
  have hw_mem : w ∈ Stab := ⟨ej.symm, ej.symm.bijective, fun Z i ↦ by
    have hk := hstep Z (ej.symm i)
    have hej : j (ej.symm i) = i := ej.apply_symm_apply i
    rwa [hej] at hk⟩
  exact Subgroup.zpowers_le.mpr hw_mem u.2

private theorem exists_regular_fixed_torus_of_conj_pinned
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [CompactSpace L] [IsTopologicalGroup L]
    {T : Subgroup L} (hT : IsMaximalTorus T) (hT_cl : IsClosed (T : Set L))
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (haut_BK : ∀ (σ : LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L)
      (x y : LeftInvariantDerivation 𝓘(ℝ, E) L), BK (σ x) (σ y) = BK x y)
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)
    (g : L) (hpin : IsPinnedAut hT_cl b e_pin (BirkhoffAut.conj g)) :
    ∃ H_reg : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T,
      Ad (I := 𝓘(ℝ, E)) g H_reg.1 = H_reg.1 ∧
      ∀ X : LeftInvariantDerivation 𝓘(ℝ, E) L, ⁅H_reg.1, X⁆ = 0 →
        X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T := by
  classical
  by_contra h_goal
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  have _ : IsMulCommutative T := hT.isTorus.isMulCommutative
  obtain ⟨H₀, hH₀⟩ :=
    exists_torus_forall_torusWeightIm_eq BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b (fun _ ↦ 1)
  obtain ⟨hT_g, hpin_g⟩ := hpin
  have _ : LocallyCompactSpace L := WeaklyLocallyCompactSpace.locallyCompactSpace
  have hg_norm : g ∈ Subgroup.normalizer (T : Set L) := mem_normalizer_of_map_conj_eq hT_g
  let σ_g := (bAutLieEquiv (E := E) (BirkhoffAut.conj g)).baseChange ℂ
  have h𝔥_g := map_complexifiedTorusSubalgebra_baseChange
    (bAutLieEquiv (E := E) (BirkhoffAut.conj g))
    (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl (BirkhoffAut.conj g) hT_g)
  let j_g : b.support → b.support := fun i ↦ (hpin_g i).choose
  have hjg_inj : Function.Injective j_g := fun i₁ i₂ heq ↦ by
    have h1 := (hpin_g i₁).choose_spec.1
    have h2 := (hpin_g i₂).choose_spec.1
    change _ = ((j_g i₁).1 : 𝔥_ℂ.root).1 at h1
    change _ = ((j_g i₂).1 : 𝔥_ℂ.root).1 at h2
    rw [heq] at h1
    exact Subtype.ext (Subtype.ext ((TauCeti.weightPerm σ_g h𝔥_g).injective (h1.trans h2.symm)))
  have hjg_bij : Function.Bijective j_g := ⟨hjg_inj, Finite.surjective_of_injective hjg_inj⟩
  have _ : Finite T.normalizerQuotient := hT.finite_normalizerQuotient 𝓘(ℝ, E)
  let w_g : T.normalizerQuotient := QuotientGroup.mk ⟨g, hg_norm⟩
  let Z_w : Subgroup T.normalizerQuotient := Subgroup.zpowers w_g
  let _ : Fintype Z_w := Fintype.ofFinite Z_w
  let ρ := weylEnd (E := E) T
  let H_reg : 𝔱.toSubmodule := ∑ u : Z_w, ρ u.1 H₀
  have hAd_g_w : ∀ X : 𝔱.toSubmodule, Ad (I := 𝓘(ℝ, E)) g X.1 = (ρ w_g X).1 := fun X ↦
    (coe_weylEnd_mk_apply T ⟨g, hg_norm⟩ X).symm
  have hAd_Hreg : Ad (I := 𝓘(ℝ, E)) g H_reg.1 = H_reg.1 := by
    have h1 : (⟨Ad (I := 𝓘(ℝ, E)) g H_reg.1,
        Ad_mem_lieSubalgebraOfSubgroup hg_norm H_reg.2⟩ : 𝔱.toSubmodule) = ρ w_g H_reg :=
      Subtype.ext (hAd_g_w H_reg)
    have h2 : ρ w_g H_reg = H_reg := by
      dsimp only [H_reg]
      rw [map_sum]
      let mulW : Equiv.Perm Z_w :=
        { toFun := fun u ↦ ⟨w_g, Subgroup.mem_zpowers w_g⟩ * u
          invFun := fun u ↦ ⟨w_g, Subgroup.mem_zpowers w_g⟩⁻¹ * u
          left_inv := fun u ↦ inv_mul_cancel_left _ u
          right_inv := fun u ↦ mul_inv_cancel_left _ u }
      refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans
        (Equiv.sum_comp mulW fun u : Z_w ↦ ρ u.1 H₀)
      have hmul_u : (mulW u).1 = w_g * u.1 := rfl
      rw [hmul_u, map_mul, mul_apply_eq_comp]
    exact congrArg Subtype.val (h1.trans h2)
  have hstep : ∀ (Z : 𝔱.toSubmodule) (k : b.support),
      torusWeightIm 𝔱 ((j_g k).1 : 𝔥_ℂ.root).1 (ρ w_g Z) =
        torusWeightIm 𝔱 (k.1 : 𝔥_ℂ.root).1 Z := fun Z k ↦ by
    have hk := (hpin_g k).choose_spec.1
    change TauCeti.weightPerm σ_g h𝔥_g k.1.1 = (j_g k).1.1 at hk
    let Z_w_el := ρ w_g Z
    have heval := DFunLike.congr_fun hk
      ⟨(1 : ℂ) ⊗ₜ[ℝ] Z_w_el.1, one_tmul_mem_complexifiedTorusSubalgebra Z_w_el.2⟩
    rw [TauCeti.weightPerm_apply_apply] at heval
    have hsub : ((σ_g.ofSubalgebras 𝔥_ℂ 𝔥_ℂ h𝔥_g).symm
        ⟨(1 : ℂ) ⊗ₜ[ℝ] Z_w_el.1, one_tmul_mem_complexifiedTorusSubalgebra Z_w_el.2⟩ : 𝔥_ℂ) =
        ⟨(1 : ℂ) ⊗ₜ[ℝ] Z.1, one_tmul_mem_complexifiedTorusSubalgebra Z.2⟩ := by
      refine Subtype.ext ?_
      rw [LieEquiv.ofSubalgebras_symm_apply]
      dsimp only [σ_g, Z_w_el]
      rw [bAutLieEquiv_conj, ← hAd_g_w Z, LieEquiv.baseChange_symm,
        LieEquiv.baseChange_tmul, LieEquiv.symm_apply_apply]
    rw [hsub] at heval
    exact (congrArg Complex.im heval).symm
  have hHreg_pos : ∀ i : b.support, 0 < torusWeightIm 𝔱 (i.1 : 𝔥_ℂ.root).1 H_reg := fun i ↦ by
    dsimp only [H_reg]
    rw [map_sum]
    have hterms : ∀ u : Z_w,
        torusWeightIm 𝔱 (i.1 : 𝔥_ℂ.root).1 (ρ u.1 H₀) = 1 := fun u ↦ by
      obtain ⟨f_u, _, hf_u⟩ := forall_zpowers_exists_bij ρ
        (fun s Z ↦ torusWeightIm 𝔱 (s.1 : 𝔥_ℂ.root).1 Z) w_g j_g hjg_bij hstep u
      rw [hf_u H₀ i, hH₀ (f_u i)]
    simp only [hterms, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact Nat.cast_pos.mpr Fintype.card_pos
  exact h_goal ⟨H_reg, hAd_Hreg, fun X hX0 ↦
    mem_torusSubalgebra_of_lie_eq_zero_of_pos_supp BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 b
      hHreg_pos X hX0⟩

private theorem mem_torus_of_ad_fix_regular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [CompactSpace L] [ConnectedSpace L] [IsTopologicalGroup L]
    {T : Subgroup L} (hT_cl : IsClosed (T : Set L)) (g : L)
    (H_reg : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)
    (hAd_Hreg : Ad (I := 𝓘(ℝ, E)) g H_reg.1 = H_reg.1)
    (hker_Hreg : ∀ X : LeftInvariantDerivation 𝓘(ℝ, E) L, ⁅H_reg.1, X⁆ = 0 →
      X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T) :
    g ∈ T := by
  let C_g : Subgroup L := Subgroup.centralizer ({g} : Set L)
  have hCg_cl : IsClosed (C_g : Set L) := Set.isClosed_centralizer _
  let ops := oneParameterSubgroup (I := 𝓘(ℝ, E)) (G := L) H_reg.1
  let S_reg : Subgroup L := ops.toMonoidHom.range.topologicalClosure
  have _ : ConnectedSpace (Multiplicative ℝ) := inferInstanceAs (ConnectedSpace ℝ)
  have _ : IsMulCommutative ops.toMonoidHom.range := by
    rw [MonoidHom.range_eq_map]
    infer_instance
  have hS_torus : IsTorus S_reg :=
    { isCompact := ops.toMonoidHom.range.isClosed_topologicalClosure.isCompact
      isConnected := by
        rw [Subgroup.topologicalClosure_coe, MonoidHom.coe_range]
        exact (isConnected_range ops.continuous).closure
      isMulCommutative := Subgroup.isMulCommutative_topologicalClosure _ }
  have hS_le_Cg : S_reg ≤ C_g := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hCg_cl
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := Multiplicative.ofAdd.surjective s
    dsimp only [C_g]
    rw [Subgroup.mem_centralizer_iff]
    rintro m hm
    rw [Set.mem_singleton_iff.mp hm]
    change g * ops (Multiplicative.ofAdd t) = ops (Multiplicative.ofAdd t) * g
    rw [oneParameterSubgroup_apply]
    have hconj_t : g * lieExp (I := 𝓘(ℝ, E)) (t • H_reg.1) * g⁻¹ =
        lieExp (I := 𝓘(ℝ, E)) (t • H_reg.1) := by
      rw [conj_lieExp, map_smul, hAd_Hreg]
    calc
      g * lieExp (I := 𝓘(ℝ, E)) (t • H_reg.1)
          = (g * lieExp (I := 𝓘(ℝ, E)) (t • H_reg.1) * g⁻¹) * g := by simp [mul_assoc]
      _ = lieExp (I := 𝓘(ℝ, E)) (t • H_reg.1) * g := by rw [hconj_t]
  obtain ⟨T₂, hT₂, hg_T₂⟩ := exists_isMaximalTorus_mem 𝓘(ℝ, E) g
  have _ : IsMulCommutative T₂ := hT₂.isTorus.isMulCommutative
  have hT₂_le_Cg : T₂ ≤ C_g := fun x hx ↦
    Subgroup.mem_centralizer_singleton_iff.mpr
      (Subgroup.mem_centralizer_iff.mp
        (Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance hg_T₂) x hx)
  let L_Cg := (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) C_g).toSubmodule
  obtain ⟨d_Cg⟩ := nonempty_embeddedLieSubgroupData_lieSubalgebraOfSubgroup_of_isClosed
    (I := 𝓘(ℝ, E)) (K := C_g) hCg_cl
  let _ : ChartedSpace L_Cg C_g := d_Cg.chartedSpace
  have _ : LieGroup 𝓘(ℝ, L_Cg) ∞ C_g := d_Cg.lieGroup
  have _ : CompactSpace C_g := isCompact_iff_compactSpace.mp hCg_cl.isCompact
  obtain ⟨T₁', hT₁'_max, hS_le_T₁'⟩ :=
    (hS_torus.subgroupOf hS_le_Cg).exists_isMaximalTorus_le 𝓘(ℝ, L_Cg)
  obtain ⟨c_el, hc_el⟩ :=
    (hT₂.subgroupOf hT₂_le_Cg).exists_map_conj_eq 𝓘(ℝ, L_Cg) hT₁'_max
  let g_Cg : C_g := ⟨g, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  have hg_conj_mem : MulAut.conj c_el g_Cg ∈ T₁' := by
    rw [← hc_el]
    exact ⟨g_Cg, hg_T₂, rfl⟩
  have hc_comm : (c_el : L) * g = g * (c_el : L) :=
    Subgroup.mem_centralizer_singleton_iff.mp c_el.2
  have hconj_eq : ((MulAut.conj c_el g_Cg : C_g) : L) = g := by
    simp only [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_inv, g_Cg, hc_comm,
      mul_inv_cancel_right]
  let T₁ : Subgroup L := T₁'.map C_g.subtype
  have hT₁_torus : IsTorus T₁ := hT₁'_max.isTorus.map C_g.subtype continuous_subtype_val
  have hg_T₁ : g ∈ T₁ := ⟨MulAut.conj c_el g_Cg, hg_conj_mem, hconj_eq⟩
  have hHreg_mem_T₁ : H_reg.1 ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T₁ := by
    rw [mem_lieSubalgebraOfSubgroup hT₁_torus.isClosed]
    intro t
    have hmem_S : lieExp (I := 𝓘(ℝ, E)) (t • H_reg.1) ∈ S_reg :=
      Subgroup.le_topologicalClosure _ ⟨Multiplicative.ofAdd t, oneParameterSubgroup_apply _ _⟩
    exact ⟨⟨_, hS_le_Cg hmem_S⟩, hS_le_T₁' hmem_S, rfl⟩
  have _ : IsMulCommutative T₁ := hT₁_torus.isMulCommutative
  have hLie_T₁_le : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T₁ ≤
      lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T := fun X hX ↦
    hker_Hreg X (lie_eq_zero_of_mem_lieSubalgebraOfSubgroup hHreg_mem_T₁ hX)
  exact le_of_lieSubalgebraOfSubgroup_le hT₁_torus.isClosed hT₁_torus.isConnected.isPreconnected
    hT_cl hLie_T₁_le hg_T₁

private theorem conjRange_inf_pinnedAutSubgroup_eq_bot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Type*} [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [T2Space L] [CompactSpace L] [ConnectedSpace L] [IsTopologicalGroup L]
    {T : Subgroup L} (hT : IsMaximalTorus T) (hT_cl : IsClosed (T : Set L))
    (BK : LinearMap.BilinForm ℝ (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (hsymm_BK : BK.IsSymm)
    (hpos_BK : ∀ x : LeftInvariantDerivation 𝓘(ℝ, E) L, x ≠ 0 → 0 < BK x x)
    (hinv_BK : BK.lieInvariant (LeftInvariantDerivation 𝓘(ℝ, E) L))
    (haut_BK : ∀ (σ : LeftInvariantDerivation 𝓘(ℝ, E) L ≃ₗ⁅ℝ⁆ LeftInvariantDerivation 𝓘(ℝ, E) L)
      (x y : LeftInvariantDerivation 𝓘(ℝ, E) L), BK (σ x) (σ y) = BK x y)
    [IsKilling ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [FiniteDimensional ℂ (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    [(complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).IsCartanSubalgebra]
    [IsTriangularizable ℂ
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
      (ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)]
    (b : (IsKilling.rootSystem
      (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))).Base)
    (e_pin : b.support → ℂ ⊗[ℝ] LeftInvariantDerivation 𝓘(ℝ, E) L)
    (he_mem : ∀ i : b.support,
      e_pin i ∈ LieAlgebra.rootSpace
        (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T))
        (i.1 : (complexifiedTorusSubalgebra (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T)).root).1)
    (he_ne : ∀ i : b.support, e_pin i ≠ 0) :
    (BirkhoffAut.conjHom (G := L)).toMonoidHom.range ⊓ pinnedAutSubgroup hT_cl b e_pin = ⊥ := by
  classical
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  have _ : IsMulCommutative T := hT.isTorus.isMulCommutative
  rw [eq_bot_iff]
  rintro φ ⟨⟨g, hg_eq⟩, hφ_pin⟩
  have hg_eq' : BirkhoffAut.conj g = φ := by simpa using hg_eq
  subst hg_eq'
  have hpin := (mem_pinnedAutSubgroup_iff hT_cl b e_pin (BirkhoffAut.conj g)).mp hφ_pin
  obtain ⟨H_reg, hAd_Hreg, hker_Hreg⟩ := exists_regular_fixed_torus_of_conj_pinned
    hT hT_cl BK hsymm_BK hpos_BK hinv_BK haut_BK b e_pin g hpin
  have hg_mem_T : g ∈ T := mem_torus_of_ad_fix_regular hT_cl g H_reg hAd_Hreg hker_Hreg
  obtain ⟨hT_g, hpin_g⟩ := hpin
  let σ_g := (bAutLieEquiv (E := E) (BirkhoffAut.conj g)).baseChange ℂ
  have h𝔥_g := map_complexifiedTorusSubalgebra_baseChange
    (bAutLieEquiv (E := E) (BirkhoffAut.conj g))
    (map_lieSubalgebraOfSubgroup_bAutLieEquiv (E := E) hT_cl (BirkhoffAut.conj g) hT_g)
  have hg_img : g ∈ lieExp (I := 𝓘(ℝ, E)) '' (𝔱 : Set 𝔤) := by
    rw [hT.isTorus.image_lieExp_lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E))]
    exact hg_mem_T
  obtain ⟨X_g, hXg_mem, hXg_exp⟩ := hg_img
  have hAd_g_fix_𝔱 : ∀ A ∈ 𝔱, Ad (I := 𝓘(ℝ, E)) g A = A := fun A hA ↦
    Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup hg_mem_T hA
  have hσg_fix_𝔥 : ∀ h : 𝔥_ℂ, σ_g h.1 = h.1 := fun h ↦ by
    obtain ⟨hr, hi⟩ := (mem_complexifiedTorusSubalgebra_iff 𝔱 h.1).mp h.2
    conv_lhs => rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 h.1]
    dsimp only [σ_g]
    rw [bAutLieEquiv_conj, map_add, LieEquiv.baseChange_tmul, LieEquiv.baseChange_tmul,
      hAd_g_fix_𝔱 _ hr, hAd_g_fix_𝔱 _ hi,
      TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart 𝔤 h.1]
  have hwt_perm_id : ∀ α : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤),
      TauCeti.weightPerm σ_g h𝔥_g α = α := fun α ↦ by
    ext y
    rw [TauCeti.weightPerm_apply_apply]
    congr 1
    refine Subtype.ext ?_
    rw [LieEquiv.ofSubalgebras_symm_apply]
    have h1 := congrArg σ_g.symm (hσg_fix_𝔥 y)
    rw [σ_g.symm_apply_apply] at h1
    exact h1.symm
  have hexp_one_supp : ∀ i : b.support,
      Complex.exp ((IsKilling.rootSystem 𝔥_ℂ).root i.1 ⟨(1 : ℂ) ⊗ₜ[ℝ] X_g,
        one_tmul_mem_complexifiedTorusSubalgebra hXg_mem⟩) = 1 := fun i ↦ by
    obtain ⟨j, hj_wt, hj_e⟩ := hpin_g i
    rw [hwt_perm_id] at hj_wt
    have hji : j = i := Subtype.ext (Subtype.ext hj_wt.symm)
    rw [hji] at hj_e
    rw [bAutLieEquiv_conj, ← hXg_exp,
      Ad_lieExp_baseChange_of_mem_rootSpace BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 _
        (he_mem i) ⟨X_g, hXg_mem⟩] at hj_e
    have hsub : (Complex.exp ((torusWeightIm 𝔱 (i.1 : 𝔥_ℂ.root).1 ⟨X_g, hXg_mem⟩ : ℂ) *
        Complex.I) - 1) • e_pin i = 0 := by
      rw [sub_smul, one_smul, hj_e, sub_self]
    have hc1 : Complex.exp ((torusWeightIm 𝔱 (i.1 : 𝔥_ℂ.root).1 ⟨X_g, hXg_mem⟩ : ℂ) *
        Complex.I) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (he_ne i))
    rw [IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply]
    rwa [torusWeight_apply_one_tmul BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱
      (i.1 : 𝔥_ℂ.root).1 ⟨X_g, hXg_mem⟩]
  let M_ker : Submodule ℤ (Module.Dual ℂ 𝔥_ℂ) :=
    { carrier := {μ | Complex.exp (μ ⟨(1 : ℂ) ⊗ₜ[ℝ] X_g,
        one_tmul_mem_complexifiedTorusSubalgebra hXg_mem⟩) = 1}
      zero_mem' := by simp
      add_mem' := fun {μ₁ μ₂} h₁ h₂ ↦ by
        change Complex.exp ((μ₁ + μ₂) _) = 1
        rw [LinearMap.add_apply, Complex.exp_add, h₁, h₂, mul_one]
      smul_mem' := fun k {μ} hμ ↦ by
        change Complex.exp ((k • μ) _) = 1
        rw [LinearMap.smul_apply, zsmul_eq_mul, Complex.exp_int_mul, hμ, one_zpow] }
  have hspan_ker : Submodule.span ℤ ((IsKilling.rootSystem 𝔥_ℂ).root '' b.support) ≤ M_ker := by
    rw [Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    exact hexp_one_supp ⟨k, hk⟩
  have hexp_all : ∀ β : 𝔥_ℂ.root,
      Complex.exp ((torusWeightIm 𝔱 β.1 ⟨X_g, hXg_mem⟩ : ℂ) * Complex.I) = 1 := fun β ↦ by
    have hmem : (IsKilling.rootSystem 𝔥_ℂ).root β ∈ M_ker := hspan_ker (b.root_mem_span_int β)
    change Complex.exp ((IsKilling.rootSystem 𝔥_ℂ).root β ⟨(1 : ℂ) ⊗ₜ[ℝ] X_g,
      one_tmul_mem_complexifiedTorusSubalgebra hXg_mem⟩) = 1 at hmem
    rw [IsKilling.rootSystem_root_apply, LieModule.Weight.toLinear_apply] at hmem
    have hrw := torusWeight_apply_one_tmul BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱
      β.1 ⟨X_g, hXg_mem⟩
    exact hrw ▸ hmem
  have hσg_id_wt : ∀ (χ : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)),
      ∀ w ∈ LieModule.genWeightSpace (ℂ ⊗[ℝ] 𝔤) χ, σ_g w = w := fun χ w hw ↦ by
    by_cases hχ : χ.IsNonZero
    · let β : 𝔥_ℂ.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
      dsimp only [σ_g]
      rw [bAutLieEquiv_conj, ← hXg_exp,
        Ad_lieExp_baseChange_of_mem_rootSpace BK hsymm_BK hpos_BK hinv_BK haut_BK 𝔱 β.1 hw
          ⟨X_g, hXg_mem⟩,
        hexp_all β, one_smul]
    · have hχ0 : (χ : 𝔥_ℂ → ℂ) = 0 := not_not.mp hχ
      have hw0 : w ∈ LieModule.genWeightSpace (ℂ ⊗[ℝ] 𝔤) (0 : 𝔥_ℂ → ℂ) := hχ0 ▸ hw
      change w ∈ LieAlgebra.rootSpace 𝔥_ℂ 0 at hw0
      rw [LieAlgebra.rootSpace_zero_eq ℂ (ℂ ⊗[ℝ] 𝔤) 𝔥_ℂ] at hw0
      exact hσg_fix_𝔥 ⟨w, hw0⟩
  have hFix_sub : (⨆ χ : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤),
      (LieModule.genWeightSpace (ℂ ⊗[ℝ] 𝔤) χ).toSubmodule) ≤
      LinearMap.ker (σ_g.toLinearEquiv.toLinearMap - LinearMap.id) := by
    refine iSup_le fun χ w hw ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply]
    exact sub_eq_zero.mpr (hσg_id_wt χ w hw)
  have htop_wt : (⨆ χ : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤),
      (LieModule.genWeightSpace (ℂ ⊗[ℝ] 𝔤) χ).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)]
    rfl
  rw [htop_wt] at hFix_sub
  have hAd_g_id : ∀ X : 𝔤, bAutLieEquiv (E := E) (BirkhoffAut.conj g) X = X := fun X ↦ by
    have hmem : (1 : ℂ) ⊗ₜ[ℝ] X ∈
        LinearMap.ker (σ_g.toLinearEquiv.toLinearMap - LinearMap.id) :=
      hFix_sub Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hmem
    change σ_g ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] X at hmem
    dsimp only [σ_g] at hmem
    rw [LieEquiv.baseChange_tmul] at hmem
    simpa using congrArg (TauCeti.realPart 𝔤) hmem
  exact Subgroup.mem_bot.mpr (eq_one_of_bAutLieEquiv_eq_refl hAd_g_id)

/-- **Pinned splitting of `BirkhoffAut L`** for any compact, connected, center-free
finite-dimensional smooth real Lie group `L`: there exists a closed subgroup `Γ ≤ BirkhoffAut L`
such that `(BirkhoffAut.conjHom).range ⊔ Γ = ⊤` and `(BirkhoffAut.conjHom).range ⊓ Γ = ⊥`. -/
theorem lie_center_eq_bot_birkhoffAut_split {L : Type u} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [CompactSpace L] [ConnectedSpace L] (hLie : IsFiniteDimRealLieGroup L)
    (hZ : Subgroup.center L = ⊥) :
    ∃ Γ : Subgroup (BirkhoffAut L),
      IsClosed (Γ : Set (BirkhoffAut L)) ∧
      (BirkhoffAut.conjHom (G := L)).toMonoidHom.range ⊔ Γ = ⊤ ∧
      (BirkhoffAut.conjHom (G := L)).toMonoidHom.range ⊓ Γ = ⊥ := by
  classical
  have ⟨hT2, d_dim, cs, hLG⟩ := hLie
  let E := EuclideanSpace ℝ (Fin d_dim)
  let _ := hT2
  let _ := cs
  have _ : LieGroup 𝓘(ℝ, E) ∞ L := hLG
  let 𝔤 := LeftInvariantDerivation 𝓘(ℝ, E) L
  have hcompL : LieAlgebra.IsCompact 𝔤 :=
    LieGroup.isCompact_lieAlgebra_of_compactSpace (I := 𝓘(ℝ, E)) (G := L)
  let _ : FiniteDimensional ℝ 𝔤 := hcompL.finiteDimensional
  have hcl_bot : IsClosed ((⊥ : Subgroup L) : Set L) := by
    rw [Subgroup.coe_bot]
    exact isClosed_singleton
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
    exact hX'.symm ▸ zero_mem _
  obtain ⟨hKill_R, hsymm_BK, hpos_BK, hinv_BK, haut_BK⟩ :=
    killingForm_neg_posDef_and_aut_invariant (𝔤 := 𝔤) hcent_alg
  let BK : LinearMap.BilinForm ℝ 𝔤 := -killingForm ℝ 𝔤
  let _ : LieAlgebra.IsKilling ℝ 𝔤 := hKill_R
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := 𝓘(ℝ, E)) (G := L)
  have hT_cl : IsClosed (T : Set L) := hT.isTorus.isClosed
  let 𝔱 := lieSubalgebraOfSubgroup (I := 𝓘(ℝ, E)) T
  have _ : LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] 𝔤) := (TauCeti.isKilling_baseChange_iff ℝ ℂ 𝔤).mpr hKill_R
  let _ : Module.Finite ℂ (ℂ ⊗[ℝ] 𝔤) := TauCeti.finite_of_isKilling
  let _ : FiniteDimensional ℂ (ℂ ⊗[ℝ] 𝔤) := inferInstance
  let 𝔥_ℂ := complexifiedTorusSubalgebra 𝔱
  have _ : 𝔥_ℂ.IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedTorusSubalgebra hT BK hsymm_BK hpos_BK hinv_BK
  let _ : LieModule.IsTriangularizable ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤) := inferInstance
  obtain ⟨b⟩ := RootPairing.nonempty_base (IsKilling.rootSystem 𝔥_ℂ)
  obtain ⟨hnn_C, hzero_C, hsmul_C, _⟩ := complexBilinNormSq_props BK hsymm_BK hpos_BK haut_BK
  choose z_raw hz_raw_mem hz_raw_ne using fun i : b.support ↦
    ((i.1 : 𝔥_ℂ.root).1 : LieModule.Weight ℂ 𝔥_ℂ (ℂ ⊗[ℝ] 𝔤)).exists_ne_zero
  let e_pin : b.support → ℂ ⊗[ℝ] 𝔤 := fun i ↦
    (((Real.sqrt (complexBilinNormSq BK (z_raw i)))⁻¹ : ℝ) : ℂ) • z_raw i
  have he_mem : ∀ i : b.support, e_pin i ∈ LieAlgebra.rootSpace 𝔥_ℂ (i.1 : 𝔥_ℂ.root).1 :=
    fun i ↦ Submodule.smul_mem _ _ (hz_raw_mem i)
  have he_norm : ∀ i : b.support, complexBilinNormSq BK (e_pin i) = 1 := fun i ↦ by
    have hpos_z : 0 < complexBilinNormSq BK (z_raw i) :=
      lt_of_le_of_ne (hnn_C _) fun h0 ↦ hz_raw_ne i ((hzero_C _).mp h0.symm)
    dsimp only [e_pin]
    rw [hsmul_C, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hpos_z.le, inv_mul_cancel₀ hpos_z.ne']
  have he_ne : ∀ i : b.support, e_pin i ≠ 0 := fun i h0 ↦ by
    have h1 := he_norm i
    rw [h0, (hzero_C 0).mpr rfl] at h1
    norm_num at h1
  let Γ := pinnedAutSubgroup hT_cl b e_pin
  let _ : Finite Γ :=
    finite_pinnedAutSubgroup hT_cl BK hsymm_BK hpos_BK hinv_BK haut_BK b e_pin he_mem he_ne
  have hΓ_fin : (Γ : Set (BirkhoffAut L)).Finite := Set.toFinite (Γ : Set (BirkhoffAut L))
  have hΓ_closed : IsClosed (Γ : Set (BirkhoffAut L)) := hΓ_fin.isClosed
  exact ⟨Γ, hΓ_closed,
    conjRange_sup_pinnedAutSubgroup_eq_top hT hT_cl BK hsymm_BK hpos_BK hinv_BK haut_BK b e_pin
      he_mem he_norm he_ne,
    conjRange_inf_pinnedAutSubgroup_eq_bot hT hT_cl BK hsymm_BK hpos_BK hinv_BK haut_BK b e_pin
      he_mem he_ne⟩

end PinnedSplitting

end TopologicalGroup
