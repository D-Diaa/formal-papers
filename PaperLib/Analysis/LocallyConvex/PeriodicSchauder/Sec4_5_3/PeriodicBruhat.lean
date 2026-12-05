/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.BruhatSpace
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_3.TorusPeriodization
public import TauCeti.Analysis.LocallyConvex.FinalTopology

/-!
# Periodic Bruhat Space and Monogenic Periodization on Modulated LCA Groups

This module constructs the smooth periodic Bruhat space $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ on
the compact monogenic quotient of an $\mathbb{R}_{>0}$-modulated locally compact abelian group
$G \simeq_t G_1 \times \mathbb{R}$ (with $|\gamma|_G > 1$), together with the monogenic
periodization operator, continuous linear right inverse, and exact kernel-range theorem:

1. **Smooth periodic Bruhat space (`ModulatedPeriodicSmooth M γ`)**:
   Functions on `G ⧸ Subgroup.zpowers γ` pulling back from finite-dimensional twisted periodic
   stages `TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)`, endowed with the
   canonical locally convex inductive-limit topology `TauCeti.finalLocallyConvexTopology`. It is
   Hausdorff (`T2Space`), locally convex over $\mathbb{R}$, and carries continuous group
   translation `ModulatedPeriodicSmooth.translateCLM`.
2. **Monogenic periodization (`ModulatedExpSchwartz.periodizeCLM`)**:
   $$(\Phi_\gamma \phi)(\llbracket g \rrbracket) = \sum_{k \in \mathbb{Z}} \phi(g \cdot \gamma^k)$$
   as a continuous linear map $\mathcal{S}_I(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ for any
   $I \subseteq \mathbb{R}$ with $0 \in I$, compatible with inclusions and translations and
   vanishing on the range of $P_\gamma$.
3. **Continuous window right inverse (`ModulatedExpSchwartz.mulWindowCLM`, `exists_sectionCLM`)**:
   Multiplying by a smooth compactly supported periodic partition-of-unity window
   $\chi(\log |g|_G)$ produces a continuous linear right inverse
   $s_\gamma : \mathcal{S}(G/\gamma^{\mathbb{Z}}) \to \mathcal{S}_E(G)$ to $\Phi_\gamma$,
   implying that $\Phi_\gamma : \mathcal{S}_I(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ is both
   surjective (`surjective_periodizeCLM`) and open (`isOpenMap_periodizeCLM`).
4. **Unified exact kernel-range theorem (`exists_diffOp_eq_of_periodize_eq_zero`)**:
   For every $I \subseteq \mathbb{R}$ with $0 \in I$ (covering open intervals $I \ni 0$,
   $I = \mathbb{R}$, and $I = \{0\}$ uniformly), every $\phi \in \ker(\Phi_\gamma)$ satisfies
   $\phi = P_\gamma(\psi)$ for some $\psi \in \mathcal{S}_I(G)$.

## Main declarations

* `ModulatedPeriodicSmooth`, `ModulatedPeriodicSmooth.stageCLM`,
  `ModulatedPeriodicSmooth.liftCLM`, `ModulatedPeriodicSmooth.evalCLM`,
  `ModulatedPeriodicSmooth.instT2Space`, `ModulatedPeriodicSmooth.translateCLM`
* `ModulatedExpSchwartz.summable_mul_zpow`, `ModulatedExpSchwartz.periodizeCLM`,
  `ModulatedExpSchwartz.periodizeCLM_comp_inclCLM`, `ModulatedExpSchwartz.periodizeCLM_diffOpCLM`,
  `ModulatedExpSchwartz.periodizeCLM_translateCLM`
* `ModulatedExpSchwartz.mulWindowCLM`, `ModulatedExpSchwartz.periodizeCLM_mulWindowCLM`,
  `ModulatedExpSchwartz.exists_sectionCLM`, `ModulatedExpSchwartz.surjective_periodizeCLM`,
  `ModulatedExpSchwartz.isOpenMap_periodizeCLM`
* `ModulatedExpSchwartz.exists_diffOp_eq_of_periodize_eq_zero`

## Source correspondence

* Section 4.5.1, Appendix D.1.7, and Corollary 4.5.3.1: smooth periodic Bruhat space
  $\mathcal{S}(G/\gamma^{\mathbb{Z}})$, monogenic periodization $\Phi_\gamma$, openness and
  surjectivity, and exactness $\ker(\Phi_\gamma) = P_\gamma \mathcal{S}_I(G)$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ContDiff NNReal Real

namespace PeriodicSchauder

open PaperLib.PeriodicSchauder

/-! ### 1. Smooth periodic Bruhat space $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ -/

section ModulatedPeriodicSmooth

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- The space $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ of smooth Bruhat functions on the compact
monogenic quotient $G/\gamma^{\mathbb{Z}}$ ($|\gamma|_G > 1$): functions on
`G ⧸ Subgroup.zpowers γ` that pull back from a finite-dimensional twisted periodic stage
`TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)`. -/
structure ModulatedPeriodicSmooth (M : ModulatedLCA G) (γ : G) where
  /-- Underlying complex-valued function on $G / \gamma^{\mathbb{Z}}$. -/
  toFun : (G ⧸ Subgroup.zpowers γ) → ℂ
  /-- Existence of a finite character-tuple stage factorization. -/
  exists_stage' : ∃ (ρ : CharTuple M)
      (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)),
    ∀ g : G, toFun (QuotientGroup.mk g) = H (M.charCoords ρ.2 g)

namespace ModulatedPeriodicSmooth

variable {M : ModulatedLCA G} {γ : G}

instance : FunLike (ModulatedPeriodicSmooth M γ) (G ⧸ Subgroup.zpowers γ) ℂ where
  coe ψ := ψ.toFun
  coe_injective ψ₁ ψ₂ h := by cases ψ₁; cases ψ₂; cases h; rfl

@[ext]
theorem ext {ψ₁ ψ₂ : ModulatedPeriodicSmooth M γ}
    (h : ∀ g : G, ψ₁ (QuotientGroup.mk g) = ψ₂ (QuotientGroup.mk g)) : ψ₁ = ψ₂ :=
  DFunLike.ext ψ₁ ψ₂ fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact h g

/-- Helper unfolding `exists_stage'` with `DFunLike` coercion. -/
theorem exists_stage (ψ : ModulatedPeriodicSmooth M γ) :
    ∃ (ρ : CharTuple M)
      (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)),
      ∀ g : G, ψ (QuotientGroup.mk g) = H (M.charCoords ρ.2 g) :=
  ψ.exists_stage'

/-- Pullback of a twisted periodic stage function to $G/\gamma^{\mathbb{Z}}$. -/
def ofStage (ρ : CharTuple M)
    (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)) :
    ModulatedPeriodicSmooth M γ where
  toFun := Quotient.lift (fun g : G ↦ H (M.charCoords ρ.2 g)) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ Subgroup.zpowers γ :=
      (QuotientGroup.leftRel_apply (s := Subgroup.zpowers γ)).mp hrel
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hg₂ : g₂ = g₁ * γ ^ k := by
      have hmul : g₁ * (g₁⁻¹ * g₂) = g₁ * γ ^ k := by rw [hk]
      simpa [mul_assoc] using hmul
    rw [hg₂, M.pullback_mul_zpow_of_torusPeriodic ρ.2 H.torusPeriodic g₁ γ k]
    exact (H.shiftPeriodic_zsmul _ _ k).symm
  exists_stage' := ⟨ρ, H, fun _ ↦ rfl⟩

@[simp]
theorem ofStage_mk (ρ : CharTuple M)
    (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)) (g : G) :
    ofStage (M := M) (γ := γ) ρ H (QuotientGroup.mk g) = H (M.charCoords ρ.2 g) := rfl

theorem continuous (ψ : ModulatedPeriodicSmooth M γ) :
    Continuous (ψ : (G ⧸ Subgroup.zpowers γ) → ℂ) := by
  obtain ⟨ρ, H, hH⟩ := ψ.exists_stage
  have hcont_comp : Continuous (fun g : G ↦ ψ (QuotientGroup.mk g)) := by
    have heq : (fun g : G ↦ ψ (QuotientGroup.mk g)) = fun g : G ↦ H (M.charCoords ρ.2 g) :=
      funext hH
    rw [heq]
    exact M.continuous_pullback_of_torusPeriodic ρ.2 H.continuous H.torusPeriodic
  exact (QuotientGroup.isQuotientMap_mk (Subgroup.zpowers γ)).continuous_iff.mpr hcont_comp

instance : Zero (ModulatedPeriodicSmooth M γ) where
  zero :=
    { toFun := 0
      exists_stage' := ⟨⟨0, Fin.elim0⟩, 0, fun _ ↦ rfl⟩ }

@[simp] theorem coe_zero :
    ((0 : ModulatedPeriodicSmooth M γ) : (G ⧸ Subgroup.zpowers γ) → ℂ) = 0 := rfl

@[simp] theorem zero_apply (q : G ⧸ Subgroup.zpowers γ) :
    (0 : ModulatedPeriodicSmooth M γ) q = 0 := rfl

instance : Add (ModulatedPeriodicSmooth M γ) where
  add ψ₁ ψ₂ :=
    { toFun := fun q ↦ ψ₁ q + ψ₂ q
      exists_stage' := by
        obtain ⟨⟨d₁, ρ₁⟩, H₁, hH₁⟩ := ψ₁.exists_stage
        obtain ⟨⟨d₂, ρ₂⟩, H₂, hH₂⟩ := ψ₂.exists_stage
        let ρ : Fin (d₁ + d₂) → PontryaginDual M.normOne := Fin.append ρ₁ ρ₂
        let H₁' : TorusPeriodicSmooth (d₁ + d₂) (M.charTwist ρ γ) (M.logPeriod γ) :=
          { toFun := fun p ↦ H₁ (fun i ↦ p.1 (Fin.castAdd d₂ i), p.2)
            smooth' := H₁.contDiff.comp <|
              (ContinuousLinearMap.prod
                (ContinuousLinearMap.pi fun i ↦
                  (ContinuousLinearMap.proj (Fin.castAdd d₂ i)).comp
                    (ContinuousLinearMap.fst ℝ (Fin (d₁ + d₂) → ℝ) ℝ))
                (ContinuousLinearMap.snd ℝ (Fin (d₁ + d₂) → ℝ) ℝ)).contDiff
            torusPeriodic' := fun x m t ↦
              H₁.torusPeriodic (fun i ↦ x (Fin.castAdd d₂ i)) (fun i ↦ m (Fin.castAdd d₂ i)) t
            shiftPeriodic' := fun x t ↦ by
              have hθ : (fun i ↦ (x + M.charTwist ρ γ) (Fin.castAdd d₂ i)) =
                  (fun i ↦ x (Fin.castAdd d₂ i)) + M.charTwist ρ₁ γ := by
                ext i; simp [ρ, Fin.append_left]
              change H₁ (fun i ↦ (x + M.charTwist ρ γ) (Fin.castAdd d₂ i), t + M.logPeriod γ) =
                H₁ (fun i ↦ x (Fin.castAdd d₂ i), t)
              rw [hθ]
              exact H₁.shiftPeriodic _ t }
        let H₂' : TorusPeriodicSmooth (d₁ + d₂) (M.charTwist ρ γ) (M.logPeriod γ) :=
          { toFun := fun p ↦ H₂ (fun i ↦ p.1 (Fin.natAdd d₁ i), p.2)
            smooth' := H₂.contDiff.comp <|
              (ContinuousLinearMap.prod
                (ContinuousLinearMap.pi fun i ↦
                  (ContinuousLinearMap.proj (Fin.natAdd d₁ i)).comp
                    (ContinuousLinearMap.fst ℝ (Fin (d₁ + d₂) → ℝ) ℝ))
                (ContinuousLinearMap.snd ℝ (Fin (d₁ + d₂) → ℝ) ℝ)).contDiff
            torusPeriodic' := fun x m t ↦
              H₂.torusPeriodic (fun i ↦ x (Fin.natAdd d₁ i)) (fun i ↦ m (Fin.natAdd d₁ i)) t
            shiftPeriodic' := fun x t ↦ by
              have hθ : (fun i ↦ (x + M.charTwist ρ γ) (Fin.natAdd d₁ i)) =
                  (fun i ↦ x (Fin.natAdd d₁ i)) + M.charTwist ρ₂ γ := by
                ext i; simp [ρ, Fin.append_right]
              change H₂ (fun i ↦ (x + M.charTwist ρ γ) (Fin.natAdd d₁ i), t + M.logPeriod γ) =
                H₂ (fun i ↦ x (Fin.natAdd d₁ i), t)
              rw [hθ]
              exact H₂.shiftPeriodic _ t }
        refine ⟨⟨d₁ + d₂, ρ⟩, H₁' + H₂', fun g ↦ ?_⟩
        rw [hH₁ g, hH₂ g]
        have h1 : (fun i ↦ (M.charCoords ρ g).1 (Fin.castAdd d₂ i)) = (M.charCoords ρ₁ g).1 := by
          ext i; simp [ρ, Fin.append_left]
        have h2 : (fun i ↦ (M.charCoords ρ g).1 (Fin.natAdd d₁ i)) = (M.charCoords ρ₂ g).1 := by
          ext i; simp [ρ, Fin.append_right]
        change H₁ (M.charCoords ρ₁ g) + H₂ (M.charCoords ρ₂ g) =
          H₁ (fun i ↦ (M.charCoords ρ g).1 (Fin.castAdd d₂ i), (M.charCoords ρ g).2) +
          H₂ (fun i ↦ (M.charCoords ρ g).1 (Fin.natAdd d₁ i), (M.charCoords ρ g).2)
        rw [h1, h2]; rfl }

@[simp] theorem add_apply (ψ₁ ψ₂ : ModulatedPeriodicSmooth M γ) (q : G ⧸ Subgroup.zpowers γ) :
    (ψ₁ + ψ₂) q = ψ₁ q + ψ₂ q := rfl

instance : Neg (ModulatedPeriodicSmooth M γ) where
  neg ψ :=
    { toFun := fun q ↦ -ψ q
      exists_stage' := by
        obtain ⟨ρ, H, hH⟩ := ψ.exists_stage
        exact ⟨ρ, -H, fun g ↦ by simp [hH g]⟩ }

@[simp] theorem neg_apply (ψ : ModulatedPeriodicSmooth M γ) (q : G ⧸ Subgroup.zpowers γ) :
    (-ψ) q = -ψ q := rfl

instance : Sub (ModulatedPeriodicSmooth M γ) where
  sub ψ₁ ψ₂ :=
    { toFun := fun q ↦ ψ₁ q - ψ₂ q
      exists_stage' := by
        obtain ⟨ρ, H, hH⟩ := (ψ₁ + -ψ₂).exists_stage
        refine ⟨ρ, H, fun g ↦ ?_⟩
        simpa [sub_eq_add_neg] using hH g }

@[simp] theorem sub_apply (ψ₁ ψ₂ : ModulatedPeriodicSmooth M γ) (q : G ⧸ Subgroup.zpowers γ) :
    (ψ₁ - ψ₂) q = ψ₁ q - ψ₂ q := rfl

instance : SMul ℂ (ModulatedPeriodicSmooth M γ) where
  smul c ψ :=
    { toFun := fun q ↦ c * ψ q
      exists_stage' := by
        obtain ⟨ρ, H, hH⟩ := ψ.exists_stage
        exact ⟨ρ, c • H, fun g ↦ by simp [hH g]⟩ }

@[simp] theorem smul_apply (c : ℂ) (ψ : ModulatedPeriodicSmooth M γ)
    (q : G ⧸ Subgroup.zpowers γ) :
    (c • ψ) q = c * ψ q := rfl

instance : SMul ℝ (ModulatedPeriodicSmooth M γ) where
  smul r ψ := (r : ℂ) • ψ

@[simp] theorem real_smul_apply (r : ℝ) (ψ : ModulatedPeriodicSmooth M γ)
    (q : G ⧸ Subgroup.zpowers γ) :
    (r • ψ) q = (r : ℂ) * ψ q := rfl

instance : AddCommGroup (ModulatedPeriodicSmooth M γ) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (ModulatedPeriodicSmooth M γ) where
  one_smul _ := ext fun _ ↦ one_mul _
  mul_smul _ _ _ := ext fun _ ↦ mul_assoc _ _ _
  smul_zero _ := ext fun _ ↦ mul_zero _
  smul_add _ _ _ := ext fun _ ↦ mul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_mul _ _ _
  zero_smul _ := ext fun _ ↦ zero_mul _

instance : Module ℝ (ModulatedPeriodicSmooth M γ) where
  one_smul _ := ext fun _ ↦ by simp
  mul_smul _ _ _ := ext fun _ ↦ by simp [mul_assoc]
  smul_zero _ := ext fun _ ↦ by simp
  smul_add _ _ _ := ext fun _ ↦ by simp
  add_smul _ _ _ := ext fun _ ↦ by simp [add_mul]
  zero_smul _ := ext fun _ ↦ by simp

instance : IsScalarTower ℝ ℂ (ModulatedPeriodicSmooth M γ) where
  smul_assoc _ _ _ := ext fun _ ↦ by simp [mul_assoc]

/-- The $\mathbb{C}$-linear stage map into `ModulatedPeriodicSmooth M γ`. -/
def stageLinearMap (M : ModulatedLCA G) (γ : G) (ρ : CharTuple M) :
    TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ) →ₗ[ℂ]
      ModulatedPeriodicSmooth M γ where
  toFun := ofStage ρ
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp]
theorem stageLinearMap_mk (ρ : CharTuple M)
    (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)) (g : G) :
    stageLinearMap M γ ρ H (QuotientGroup.mk g) = H (M.charCoords ρ.2 g) := rfl

section WithPosPeriod

variable [Fact (0 < M.logPeriod γ)]

/-- Locally convex inductive-limit topology on `ModulatedPeriodicSmooth M γ` when
`0 < M.logPeriod γ` (i.e. $|\gamma|_G > 1$). -/
instance instTopologicalSpace : TopologicalSpace (ModulatedPeriodicSmooth M γ) :=
  TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
    (stageLinearMap M γ ρ).restrictScalars ℝ

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ModulatedPeriodicSmooth M γ) :=
  inferInstanceAs (@IsTopologicalAddGroup (ModulatedPeriodicSmooth M γ)
    (TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
      (stageLinearMap M γ ρ).restrictScalars ℝ) _)

instance instContinuousSMulReal : ContinuousSMul ℝ (ModulatedPeriodicSmooth M γ) :=
  inferInstanceAs (@ContinuousSMul ℝ (ModulatedPeriodicSmooth M γ) _ _
    (TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
      (stageLinearMap M γ ρ).restrictScalars ℝ))

instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (ModulatedPeriodicSmooth M γ) :=
  inferInstanceAs (@LocallyConvexSpace ℝ (ModulatedPeriodicSmooth M γ) _ _ _ _
    (TauCeti.finalLocallyConvexTopology fun ρ : CharTuple M ↦
      (stageLinearMap M γ ρ).restrictScalars ℝ))

instance instContinuousSMulComplex : ContinuousSMul ℂ (ModulatedPeriodicSmooth M γ) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (stageLinearMap M γ)

end WithPosPeriod

/-- Continuous stage map into `ModulatedPeriodicSmooth M γ`. -/
def stageCLM (M : ModulatedLCA G) (γ : G) [Fact (0 < M.logPeriod γ)] (ρ : CharTuple M) :
    TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ) →L[ℂ]
      ModulatedPeriodicSmooth M γ where
  toLinearMap := stageLinearMap M γ ρ
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun ρ' : CharTuple M ↦ (stageLinearMap M γ ρ').restrictScalars ℝ) ρ

section WithPosPeriodOps

variable [Fact (0 < M.logPeriod γ)]

@[simp]
theorem stageCLM_mk (ρ : CharTuple M)
    (H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ)) (g : G) :
    stageCLM M γ ρ H (QuotientGroup.mk g) = H (M.charCoords ρ.2 g) := rfl

/-- Universal property of the final locally convex topology on `ModulatedPeriodicSmooth M γ`. -/
def liftCLM {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (L : ModulatedPeriodicSmooth M γ →ₗ[ℂ] E)
    (hL : ∀ ρ : CharTuple M, Continuous (L ∘ stageLinearMap M γ ρ)) :
    ModulatedPeriodicSmooth M γ →L[ℂ] E where
  toLinearMap := L
  cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun ρ : CharTuple M ↦ (stageLinearMap M γ ρ).restrictScalars ℝ) L).2 hL

@[simp]
theorem liftCLM_apply {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (L : ModulatedPeriodicSmooth M γ →ₗ[ℂ] E)
    (hL : ∀ ρ : CharTuple M, Continuous (L ∘ stageLinearMap M γ ρ))
    (ψ : ModulatedPeriodicSmooth M γ) :
    liftCLM L hL ψ = L ψ := rfl

/-- Point evaluation on `ModulatedPeriodicSmooth M γ` is continuous. -/
def evalCLM (q : G ⧸ Subgroup.zpowers γ) : ModulatedPeriodicSmooth M γ →L[ℂ] ℂ :=
  liftCLM
    { toFun := fun ψ ↦ ψ q
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun ρ ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let Lstage : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ) →ₗ[ℂ] ℂ :=
        { toFun := fun H ↦ H (M.charCoords ρ.2 g)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hcont : Continuous Lstage := by
        refine WithSeminorms.continuous_of_isBounded
          (TorusPeriodicSmooth.withSeminorms ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ))
          (norm_withSeminorms ℂ ℂ) Lstage fun _ ↦ ⟨{0}, 1, ?_⟩
        rw [Finset.sup_singleton, one_smul]
        intro H
        change ‖H (M.charCoords ρ.2 g)‖ ≤ TorusPeriodicSmooth.seminormVal 0 H
        have hle := TorusPeriodicSmooth.le_seminormVal (Fact.out : 0 < M.logPeriod γ) 0 H
          (M.charCoords ρ.2 g)
        simpa [norm_iteratedFDeriv_zero] using hle
      exact hcont

@[simp]
theorem evalCLM_apply (q : G ⧸ Subgroup.zpowers γ) (ψ : ModulatedPeriodicSmooth M γ) :
    evalCLM (M := M) (γ := γ) q ψ = ψ q := rfl

/-- `ModulatedPeriodicSmooth M γ` is Hausdorff (`T2Space`) whenever `0 < M.logPeriod γ`. -/
instance instT2Space : T2Space (ModulatedPeriodicSmooth M γ) := by
  refine T2Space.of_injective_continuous
    (f := fun (ψ : ModulatedPeriodicSmooth M γ) (q : G ⧸ Subgroup.zpowers γ) ↦ ψ q)
    (fun ψ₁ ψ₂ h ↦ DFunLike.ext ψ₁ ψ₂ fun q ↦ congrFun h q) ?_
  exact continuous_pi fun q ↦ (evalCLM (M := M) (γ := γ) q).continuous

/-- Stage-level translation on `TorusPeriodicSmooth d θ a`. -/
private def stageTranslateCLM {d : ℕ} {θ : Fin d → ℝ} {a : ℝ} [Fact (0 < a)]
    (v : (Fin d → ℝ) × ℝ) :
    TorusPeriodicSmooth d θ a →L[ℂ] TorusPeriodicSmooth d θ a :=
  let L : TorusPeriodicSmooth d θ a →ₗ[ℂ] TorusPeriodicSmooth d θ a :=
    { toFun := fun H ↦
        { toFun := fun p ↦ H (p + v)
          smooth' := H.contDiff.comp (contDiff_id.add contDiff_const)
          torusPeriodic' := fun x m t ↦ by
            have hadd : (x + (fun i ↦ (m i : ℝ)), t) + v = (x + v.1 + (fun i ↦ (m i : ℝ)),
                t + v.2) := by
              refine Prod.ext (funext fun i ↦ ?_) rfl
              change x i + (m i : ℝ) + v.1 i = x i + v.1 i + (m i : ℝ)
              ring
            change H ((x + fun i ↦ (m i : ℝ), t) + v) = H ((x, t) + v)
            rw [hadd]
            exact H.torusPeriodic (x + v.1) m (t + v.2)
          shiftPeriodic' := fun x t ↦ by
            have hadd : (x + θ, t + a) + v = ((x + v.1) + θ, (t + v.2) + a) := by
              refine Prod.ext (funext fun i ↦ ?_) (by change t + a + v.2 = t + v.2 + a; ring)
              change x i + θ i + v.1 i = x i + v.1 i + θ i
              ring
            change H ((x + θ, t + a) + v) = H ((x, t) + v)
            rw [hadd]
            exact H.shiftPeriodic (x + v.1) (t + v.2) }
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  { toLinearMap := L
    cont := by
      refine WithSeminorms.continuous_of_isBounded (TorusPeriodicSmooth.withSeminorms d θ a)
        (TorusPeriodicSmooth.withSeminorms d θ a) L fun n ↦ ⟨{n}, 1, ?_⟩
      rw [Finset.sup_singleton, one_smul]
      intro H
      refine TorusPeriodicSmooth.seminormVal_le_bound n (L H) fun p ↦ ?_
      change ‖iteratedFDeriv ℝ n (fun q ↦ H (q + v)) p‖ ≤ TorusPeriodicSmooth.seminormVal n H
      rw [iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := (H : (Fin d → ℝ) × ℝ → ℂ)) n v p]
      exact TorusPeriodicSmooth.le_seminormVal Fact.out n H (p + v) }

/-- Group translation $(T_h \psi)(\llbracket g \rrbracket) = \psi(\llbracket g \cdot h \rrbracket)$
as a continuous linear operator on $\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
def translateCLM (h : G) :
    ModulatedPeriodicSmooth M γ →L[ℂ] ModulatedPeriodicSmooth M γ :=
  let toFunTr (ψ : ModulatedPeriodicSmooth M γ) : ModulatedPeriodicSmooth M γ :=
    { toFun := Quotient.lift (fun g : G ↦ ψ (QuotientGroup.mk (g * h))) fun g₁ g₂ hrel ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ Subgroup.zpowers γ :=
          (QuotientGroup.leftRel_apply (s := Subgroup.zpowers γ)).mp hrel
        congr 1
        rw [QuotientGroup.eq]
        have heq : (g₁ * h)⁻¹ * (g₂ * h) = g₁⁻¹ * g₂ := by
          rw [mul_inv_rev, mul_assoc, mul_comm g₁⁻¹ (g₂ * h), mul_assoc, mul_left_comm g₂ h g₁⁻¹,
            ← mul_assoc h⁻¹, inv_mul_cancel, one_mul, mul_comm]
        rw [heq]
        exact hmem
      exists_stage' := by
        obtain ⟨ρ, H, hH⟩ := ψ.exists_stage
        refine ⟨ρ, stageTranslateCLM (M.charTwist ρ.2 h, M.logNorm h) H, fun g ↦ ?_⟩
        change ψ (QuotientGroup.mk (g * h)) =
          H (M.charCoords ρ.2 g + (M.charTwist ρ.2 h, M.logNorm h))
        rw [hH (g * h)]
        exact M.pullback_mul_of_torusPeriodic ρ.2 H.torusPeriodic g h }
  liftCLM
    { toFun := toFunTr
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    fun ρ ↦ by
      have hcomp : toFunTr ∘ stageLinearMap M γ ρ =
          stageCLM M γ ρ ∘ stageTranslateCLM (M.charTwist ρ.2 h, M.logNorm h) := by
        ext H g
        change H (M.charCoords ρ.2 (g * h)) =
          H (M.charCoords ρ.2 g + (M.charTwist ρ.2 h, M.logNorm h))
        exact M.pullback_mul_of_torusPeriodic ρ.2 H.torusPeriodic g h
      change Continuous (toFunTr ∘ stageLinearMap M γ ρ)
      rw [hcomp]
      exact (stageCLM M γ ρ).continuous.comp (stageTranslateCLM _).continuous

@[simp]
theorem translateCLM_mk (h : G) (ψ : ModulatedPeriodicSmooth M γ) (g : G) :
    translateCLM (M := M) (γ := γ) h ψ (QuotientGroup.mk g) =
      ψ (QuotientGroup.mk (g * h)) := rfl

end WithPosPeriodOps

end ModulatedPeriodicSmooth

end ModulatedPeriodicSmooth

/-! ### 2. Monogenic periodization $\Phi_\gamma$, right inverse $s_\gamma$, and exact kernel -/

section MonogenicPeriodization

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]
  {M : ModulatedLCA G} {I : Set ℝ} {γ : G}

namespace ModulatedExpSchwartz

/-- Pointwise summability of $k \mapsto \phi(g \cdot \gamma^k)$ for any
$\phi \in \mathcal{S}_I(G)$ when $0 \in I$ and $|\gamma|_G > 1$. -/
theorem summable_mul_zpow [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) (g : G) :
    Summable (fun k : ℤ ↦ φ (g * γ ^ k)) := by
  have ha : 0 < M.logPeriod γ := Fact.out
  obtain ⟨ρ, F, hF⟩ := φ.exists_stage
  have hEq : (fun k : ℤ ↦ φ (g * γ ^ k)) = fun k : ℤ ↦
      F ((M.charCoords ρ.2 g).1 + (k : ℝ) • M.charTwist ρ.2 γ,
        (M.charCoords ρ.2 g).2 + (k : ℝ) * M.logPeriod γ) := by
    ext k
    rw [hF (g * γ ^ k)]
    exact M.pullback_mul_zpow_of_torusPeriodic ρ.2 F.torusPeriodic g γ k
  rw [hEq]
  exact TorusExpSchwartz.summable_shift h0 ha F (M.charCoords ρ.2 g)

/-- The monogenic periodization operator
$$(\Phi_\gamma \phi)(\llbracket g \rrbracket) = \sum_{k \in \mathbb{Z}} \phi(g \cdot \gamma^k)$$
as a continuous linear map $\mathcal{S}_I(G) \to \mathcal{S}(G/\gamma^{\mathbb{Z}})$ whenever
$0 \in I$ and `0 < M.logPeriod γ` (i.e. $|\gamma|_G > 1$). -/
def periodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    ModulatedExpSchwartz M I →L[ℂ] ModulatedPeriodicSmooth M γ :=
  let toFunPer (φ : ModulatedExpSchwartz M I) : ModulatedPeriodicSmooth M γ :=
    { toFun := Quotient.lift (fun g : G ↦ ∑' k : ℤ, φ (g * γ ^ k)) fun g₁ g₂ hrel ↦ by
        have hmem : g₁⁻¹ * g₂ ∈ Subgroup.zpowers γ :=
          (QuotientGroup.leftRel_apply (s := Subgroup.zpowers γ)).mp hrel
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
        have hg₂ : g₂ = g₁ * γ ^ n := by
          have hmul : g₁ * (g₁⁻¹ * g₂) = g₁ * γ ^ n := by rw [hn]
          simpa [mul_assoc] using hmul
        rw [hg₂]
        symm
        rw [← (Equiv.addRight n).tsum_eq fun k : ℤ ↦ φ (g₁ * γ ^ k)]
        congr 1 with k
        change φ (g₁ * γ ^ n * γ ^ k) = φ (g₁ * γ ^ (k + n))
        rw [mul_assoc, ← zpow_add, add_comm n k]
      exists_stage' := by
        obtain ⟨ρ, F, hF⟩ := φ.exists_stage
        refine ⟨ρ, TorusExpSchwartz.periodizeCLM h0 F, fun g ↦ ?_⟩
        change (∑' k : ℤ, φ (g * γ ^ k)) =
          ∑' k : ℤ, F ((M.charCoords ρ.2 g).1 + (k : ℝ) • M.charTwist ρ.2 γ,
            (M.charCoords ρ.2 g).2 + (k : ℝ) * M.logPeriod γ)
        congr 1 with k
        rw [hF (g * γ ^ k)]
        exact M.pullback_mul_zpow_of_torusPeriodic ρ.2 F.torusPeriodic g γ k }
  liftCLM
    { toFun := toFunPer
      map_add' := fun φ₁ φ₂ ↦ ModulatedPeriodicSmooth.ext fun g ↦ by
        change (∑' k : ℤ, (φ₁ (g * γ ^ k) + φ₂ (g * γ ^ k))) =
          (∑' k : ℤ, φ₁ (g * γ ^ k)) + (∑' k : ℤ, φ₂ (g * γ ^ k))
        exact (summable_mul_zpow h0 φ₁ g).tsum_add (summable_mul_zpow h0 φ₂ g)
      map_smul' := fun c φ ↦ ModulatedPeriodicSmooth.ext fun g ↦ by
        change (∑' k : ℤ, c * φ (g * γ ^ k)) = c * (∑' k : ℤ, φ (g * γ ^ k))
        exact tsum_mul_left }
    fun ρ ↦ by
      have hcomp : (toFunPer ∘ stageLinearMap M I ρ) =
          ModulatedPeriodicSmooth.stageCLM M γ ρ ∘
            TorusExpSchwartz.periodizeCLM (θ := M.charTwist ρ.2 γ) (a := M.logPeriod γ) h0 := by
        ext F g
        change (∑' k : ℤ, F (M.charCoords ρ.2 (g * γ ^ k))) =
          ∑' k : ℤ, F ((M.charCoords ρ.2 g).1 + (k : ℝ) • M.charTwist ρ.2 γ,
            (M.charCoords ρ.2 g).2 + (k : ℝ) * M.logPeriod γ)
        congr 1 with k
        exact M.pullback_mul_zpow_of_torusPeriodic ρ.2 F.torusPeriodic g γ k
      change Continuous (toFunPer ∘ stageLinearMap M I ρ)
      rw [hcomp]
      exact (ModulatedPeriodicSmooth.stageCLM M γ ρ).continuous.comp
        (TorusExpSchwartz.periodizeCLM h0).continuous

@[simp]
theorem periodizeCLM_mk [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) (g : G) :
    periodizeCLM (M := M) (γ := γ) h0 φ (QuotientGroup.mk g) =
      ∑' k : ℤ, φ (g * γ ^ k) := rfl

/-- Monogenic periodization commutes with stage pullbacks `stageCLM`. -/
theorem periodizeCLM_stageCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (ρ : CharTuple M) (F : TorusExpSchwartz ρ.1 I) :
    periodizeCLM (M := M) (γ := γ) h0 (stageCLM M I ρ F) =
      ModulatedPeriodicSmooth.stageCLM M γ ρ
        (TorusExpSchwartz.periodizeCLM (θ := M.charTwist ρ.2 γ) (a := M.logPeriod γ) h0 F) := by
  ext g
  simp only [periodizeCLM_mk, stageCLM_apply, ModulatedPeriodicSmooth.stageCLM_mk,
    TorusExpSchwartz.periodizeCLM_apply]
  congr 1 with k
  exact M.pullback_mul_zpow_of_torusPeriodic ρ.2 F.torusPeriodic g γ k

/-- Monogenic periodization is compatible with monotonicity inclusions `inclCLM`. -/
theorem periodizeCLM_comp_inclCLM [Fact (0 < M.logPeriod γ)] {I J : Set ℝ}
    (hIJ : I ⊆ J) (h0 : (0 : ℝ) ∈ I) :
    (periodizeCLM (M := M) (γ := γ) h0).comp (inclCLM hIJ) =
      periodizeCLM (M := M) (γ := γ) (hIJ h0) := by
  ext φ g; rfl

/-- Monogenic periodization $\Phi_\gamma$ is equivariant for all translations $T_h$ ($h \in G$). -/
theorem periodizeCLM_translateCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) (h : G)
    (φ : ModulatedExpSchwartz M I) :
    periodizeCLM (M := M) (γ := γ) h0 (translateCLM h φ) =
      ModulatedPeriodicSmooth.translateCLM h (periodizeCLM (M := M) (γ := γ) h0 φ) := by
  ext g
  simp only [periodizeCLM_mk, translateCLM_apply, ModulatedPeriodicSmooth.translateCLM_mk]
  congr 1 with k
  rw [mul_assoc, mul_comm (γ ^ k) h, ← mul_assoc]

/-- Monogenic periodization $\Phi_\gamma$ vanishes on the image of $P_\gamma$. -/
theorem periodizeCLM_diffOpCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    (φ : ModulatedExpSchwartz M I) :
    periodizeCLM (M := M) (γ := γ) h0 (diffOpCLM γ φ) = 0 := by
  obtain ⟨ρ, F, hF⟩ := φ.exists_stage
  have hφ : φ = stageCLM M I ρ F := ext hF
  rw [hφ, diffOpCLM_stageCLM, periodizeCLM_stageCLM, TorusExpSchwartz.periodizeCLM_diffOpCLM,
    map_zero]

/-- Multiplication by a smooth compactly supported real window $\chi : \mathbb{R} \to \mathbb{R}$
maps $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ continuously into $\mathcal{S}_I(G)$ for any
$I \subseteq \mathbb{R}$ (in particular for $I = \mathbb{R}$, i.e., $\mathcal{S}_E(G)$). -/
def mulWindowCLM [Fact (0 < M.logPeriod γ)] {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ) :
    ModulatedPeriodicSmooth M γ →L[ℂ] ModulatedExpSchwartz M I :=
  let toFunW (ψ : ModulatedPeriodicSmooth M γ) : ModulatedExpSchwartz M I :=
    { toFun := fun g ↦ (χ (M.logNorm g) : ℂ) * ψ (QuotientGroup.mk g)
      exists_stage' := by
        obtain ⟨ρ, H, hH⟩ := ψ.exists_stage
        refine ⟨ρ, TorusExpSchwartz.mulWindowCLM hχ_smooth hχ_supp H, fun g ↦ ?_⟩
        simp [hH g] }
  ModulatedPeriodicSmooth.liftCLM
    { toFun := toFunW
      map_add' := fun ψ₁ ψ₂ ↦ ext fun g ↦ by
        change (χ (M.logNorm g) : ℂ) * (ψ₁ (QuotientGroup.mk g) + ψ₂ (QuotientGroup.mk g)) =
          (χ (M.logNorm g) : ℂ) * ψ₁ (QuotientGroup.mk g) +
          (χ (M.logNorm g) : ℂ) * ψ₂ (QuotientGroup.mk g)
        ring
      map_smul' := fun c ψ ↦ ext fun g ↦ by
        change (χ (M.logNorm g) : ℂ) * (c * ψ (QuotientGroup.mk g)) =
          c * ((χ (M.logNorm g) : ℂ) * ψ (QuotientGroup.mk g))
        ring }
    fun ρ ↦ by
      have hcomp : (toFunW ∘ ModulatedPeriodicSmooth.stageLinearMap M γ ρ) =
          stageCLM M I ρ ∘ TorusExpSchwartz.mulWindowCLM hχ_smooth hχ_supp := by
        ext H g
        rfl
      change Continuous (toFunW ∘ ModulatedPeriodicSmooth.stageLinearMap M γ ρ)
      rw [hcomp]
      exact (stageCLM M I ρ).continuous.comp
        (TorusExpSchwartz.mulWindowCLM hχ_smooth hχ_supp).continuous

@[simp]
theorem mulWindowCLM_apply [Fact (0 < M.logPeriod γ)] {χ : ℝ → ℝ}
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (ψ : ModulatedPeriodicSmooth M γ) (g : G) :
    mulWindowCLM (M := M) (I := I) (γ := γ) hχ_smooth hχ_supp ψ g =
      (χ (M.logNorm g) : ℂ) * ψ (QuotientGroup.mk g) := rfl

/-- Window multiplication followed by monogenic periodization is the identity whenever the window
forms a periodic partition of unity. -/
theorem periodizeCLM_mulWindowCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I)
    {χ : ℝ → ℝ} (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_supp : HasCompactSupport χ)
    (hχ_sum : ∀ t : ℝ, Summable (fun k : ℤ ↦ χ (t + k * M.logPeriod γ)) ∧
      ∑' k : ℤ, χ (t + k * M.logPeriod γ) = 1)
    (ψ : ModulatedPeriodicSmooth M γ) :
    periodizeCLM (M := M) (γ := γ) h0 (mulWindowCLM hχ_smooth hχ_supp ψ) = ψ := by
  obtain ⟨ρ, H, hH⟩ := ψ.exists_stage
  have hψ : ψ = ModulatedPeriodicSmooth.stageCLM M γ ρ H := ModulatedPeriodicSmooth.ext hH
  rw [hψ]
  have hmul : mulWindowCLM (M := M) (I := I) hχ_smooth hχ_supp
      (ModulatedPeriodicSmooth.stageCLM M γ ρ H) =
      stageCLM M I ρ (TorusExpSchwartz.mulWindowCLM hχ_smooth hχ_supp H) :=
    ext fun g ↦ rfl
  rw [hmul, periodizeCLM_stageCLM,
    TorusExpSchwartz.periodizeCLM_mulWindowCLM_eq_id h0 hχ_smooth hχ_supp hχ_sum H]

/-- Existence of a continuous linear right inverse
$s_\gamma : \mathcal{S}(G/\gamma^{\mathbb{Z}}) \to \mathcal{S}_E(G)$ to monogenic periodization. -/
theorem exists_sectionCLM [Fact (0 < M.logPeriod γ)] :
    ∃ s : ModulatedPeriodicSmooth M γ →L[ℂ] ModulatedEntireSchwartz M,
      ∀ (I : Set ℝ) (h0 : (0 : ℝ) ∈ I) (ψ : ModulatedPeriodicSmooth M γ),
        periodizeCLM h0 (ofEntireCLM I (s ψ)) = ψ := by
  obtain ⟨χ, hχ_smooth, hχ_supp, _, hχ_sum⟩ :=
    exists_smooth_periodic_partition_of_unity (Fact.out : 0 < M.logPeriod γ)
  refine ⟨mulWindowCLM hχ_smooth hχ_supp, fun I h0 ψ ↦ ?_⟩
  have heq : ofEntireCLM I (mulWindowCLM (I := Set.univ) hχ_smooth hχ_supp ψ) =
      mulWindowCLM (I := I) hχ_smooth hχ_supp ψ := ext fun g ↦ rfl
  rw [heq]
  exact periodizeCLM_mulWindowCLM h0 hχ_smooth hχ_supp hχ_sum ψ

/-- Surjectivity of monogenic periodization $\Phi_\gamma : \mathcal{S}_I(G) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$ for every $I \ni 0$. -/
theorem surjective_periodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    Function.Surjective (periodizeCLM (M := M) (I := I) (γ := γ) h0) := by
  obtain ⟨s, hs⟩ := exists_sectionCLM (M := M) (γ := γ)
  exact fun ψ ↦ ⟨ofEntireCLM I (s ψ), hs I h0 ψ⟩

/-- Openness of monogenic periodization $\Phi_\gamma : \mathcal{S}_I(G) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$ for every $I \ni 0$: any continuous linear map with a
continuous linear right inverse is an open map. -/
theorem isOpenMap_periodizeCLM [Fact (0 < M.logPeriod γ)] (h0 : (0 : ℝ) ∈ I) :
    IsOpenMap (periodizeCLM (M := M) (I := I) (γ := γ) h0) := by
  obtain ⟨s, hs⟩ := exists_sectionCLM (M := M) (γ := γ)
  let sI : ModulatedPeriodicSmooth M γ →L[ℂ] ModulatedExpSchwartz M I :=
    (ofEntireCLM I).comp s
  have hri : ∀ ψ : ModulatedPeriodicSmooth M γ,
      periodizeCLM (M := M) (I := I) (γ := γ) h0 (sI ψ) = ψ :=
    hs I h0
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hxU, rfl⟩ := hy
  let shift : ModulatedPeriodicSmooth M γ → ModulatedExpSchwartz M I :=
    fun z ↦ x + sI (z - periodizeCLM h0 x)
  have hshift_cont : Continuous shift :=
    continuous_const.add (sI.continuous.comp (continuous_id.sub continuous_const))
  have hshift_at : shift (periodizeCLM h0 x) = x := by
    simp [shift]
  have hmem : shift ⁻¹' U ∈ 𝓝 (periodizeCLM h0 x) :=
    hshift_cont.continuousAt.preimage_mem_nhds (by rw [hshift_at]; exact hU.mem_nhds hxU)
  refine Filter.mem_of_superset hmem fun z hz ↦ ?_
  refine ⟨shift z, hz, ?_⟩
  simp only [shift, map_add, map_sub, hri]
  abel

/-- Exact kernel-range theorem on $\mathcal{S}_I(G)$ for any subset $I \subseteq \mathbb{R}$
containing $0$ (in particular, any open interval $I \ni 0$, $I = \mathbb{R}$, or $I = \{0\}$):
every $\phi \in \ker(\Phi_\gamma)$ is of the form $\phi = P_\gamma(\psi)$ for some
$\psi \in \mathcal{S}_I(G)$.

The proof adjusts any stage lift $F$ of $\phi$ by subtracting $\chi \cdot \Phi_{\theta,a}(F)$ so
that the periodization vanishes identically on the entire ambient torus $\mathbb{R}^d \times
\mathbb{R}$ (not merely on the image of $G_1$), while leaving the pullback to $G$ unchanged, and
then invokes `TorusExpSchwartz.exists_diffOp_eq_of_periodize_eq_zero`. -/
theorem exists_diffOp_eq_of_periodize_eq_zero [Fact (0 < M.logPeriod γ)]
    (h0 : (0 : ℝ) ∈ I) {φ : ModulatedExpSchwartz M I}
    (hφ : periodizeCLM (M := M) (γ := γ) h0 φ = 0) :
    ∃ ψ : ModulatedExpSchwartz M I, diffOpCLM γ ψ = φ := by
  obtain ⟨χ, hχ_smooth, hχ_supp, _, hχ_sum⟩ :=
    exists_smooth_periodic_partition_of_unity (Fact.out : 0 < M.logPeriod γ)
  obtain ⟨ρ, F, hF⟩ := φ.exists_stage
  let H : TorusPeriodicSmooth ρ.1 (M.charTwist ρ.2 γ) (M.logPeriod γ) :=
    TorusExpSchwartz.periodizeCLM h0 F
  let F₀ : TorusExpSchwartz ρ.1 I :=
    F - TorusExpSchwartz.mulWindowCLM hχ_smooth hχ_supp H
  have hF₀_per : TorusExpSchwartz.periodizeCLM (θ := M.charTwist ρ.2 γ) (a := M.logPeriod γ)
      h0 F₀ = 0 := by
    simp only [F₀, map_sub]
    rw [TorusExpSchwartz.periodizeCLM_mulWindowCLM_eq_id h0 hχ_smooth hχ_supp hχ_sum H]
    exact sub_self H
  have hF₀_stage : stageCLM M I ρ F₀ = φ := by
    ext g
    have hH_zero : H (M.charCoords ρ.2 g) = 0 := by
      have h1 := congrArg (fun u : ModulatedPeriodicSmooth M γ ↦ u (QuotientGroup.mk g))
        (periodizeCLM_stageCLM (M := M) (γ := γ) h0 ρ F)
      have hstage_eq : stageCLM M I ρ F = φ := ext fun x ↦ (hF x).symm
      rw [hstage_eq, hφ] at h1
      simpa [H] using h1.symm
    simp only [stageCLM_apply, F₀, TorusExpSchwartz.sub_apply, TorusExpSchwartz.mulWindowCLM_apply,
      hH_zero, mul_zero, sub_zero]
    exact (hF g).symm
  obtain ⟨G₀, hG₀⟩ := TorusExpSchwartz.exists_diffOp_eq_of_periodize_eq_zero h0 hF₀_per
  refine ⟨stageCLM M I ρ G₀, ?_⟩
  rw [diffOpCLM_stageCLM, hG₀, hF₀_stage]

end ModulatedExpSchwartz

end MonogenicPeriodization

end PeriodicSchauder
