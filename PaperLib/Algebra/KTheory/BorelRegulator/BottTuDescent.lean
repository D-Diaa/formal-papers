/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Bott–Tu Čech–de Rham Descent and Polynomial-Growth Invariant Primitives

Assembles under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), from the
recursive Bott–Tu forms in `BottTuForms` and the Čech–de Rham complex in `VoronoiCechComplex` /
`VoronoiCuspForms`, the Bott–Tu primitive `btPrimitive` and the injectivity-direction
polynomial-growth primitive criterion on `ArchPosCone F₀ N`:

1. **Bott–Tu Primitive (`btPrimitive`)**: defines the telescoping linear combination of wedge
   layers `btLayerAmb` and proves `C^1` regularity (`isSmoothForm_btPrimitive`) and
   `congElem F₀ N`-invariance (`mpullback_btPrimitive`).
2. **Exact Homotopy Identity (`mextDeriv_btPrimitive`)**: proves
   `mextDeriv (btPrimitive hN φ) = (invSmoothForm φ).1 - cechForm hN (cechPullback (toHomog ...))`.
3. **Polynomial-Growth Primitives (`btPrimitive_frame_bound`,
   `exists_l2_primitive_of_borel_zero`)**: proves that whenever
   `cochainOfRoughFormCong (invSmoothForm φ).1` is a coboundary on `congElem F₀ N`,
   `invSmoothForm φ` admits a `C^1` `congElem F₀ N`-invariant primitive `θ` on `ArchPosCone F₀ N`
   satisfying `‖frameEvalRough θ q‖ ≤ M * (1 + archEnv q) ^ (2 * m + 1)` on `C.fundDom`.
-/

public noncomputable section

open AffineMap Bundle CategoryTheory Filter Function Matrix MeasureTheory Metric Module
open NumberField Opposite Set Simplicial Submodule TopologicalSpace Topology
open PaperLib.NumberTheory.Iwasawa.VoronoiCellTorsion.PerfectFormCone
open PaperLib.NumberTheory.Iwasawa.SouleVoronoiNerve.ArchimedeanTraceCone
open PaperLib.Algebra.KTheory.BorelRegulator.BorelStableCohomology
open PaperLib.Algebra.KTheory.BorelRegulator.BottTuForms
open PaperLib.Algebra.KTheory.BorelRegulator.CartanPoincareGrowth
open PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open PaperLib.Algebra.KTheory.BorelRegulator.SiegelVoronoiFinite
open PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiConvexCover
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCuspForms
open PaperLib.Algebra.KTheory.BorelRegulator.VoronoiPartitionUnity
open PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceSiegelDomain
open PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace
open PaperLib.Algebra.KTheory.VoronoiTorsion.VoronoiStarNerve
open TauCeti
open scoped BigOperators Manifold Matrix MatrixGroups Matrix.Norms.L2Operator NumberField Pointwise
open scoped PaperLib.Algebra.KTheory.BorelRegulator.CongruenceVoronoiBridge
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.VoronoiTorsion.RyshkovConeSpace

attribute [local instance] Matrix.l2OpNormedAlgebraReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent

section BottTuPrimitive

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Single Bott–Tu primitive layer `Θ_p` (`p + d = m`) (`\label{def:br-btd-prim}`). -/
private def btLayerAmb (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (p d : ℕ) (h : p + d = m) (x : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ :=
  ∑' S : Fin (p + 1) → VoronoiFace F₀ N,
    voronoiPoUCone F₀ hN (S 0) x •
      altDomCongr (finCongr h)
        ((wedgeOneAlt p fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
          (btForm (invSmoothFormAmb φ) p d h S x))

/-- Ambient Bott–Tu primitive `Θ = ∑_{p=0}^m btSign p • Θ_p` (`\label{def:br-btd-prim}`). -/
private def btPrimitiveAmb (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (x : ArchHermSpace F₀ N) : ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ :=
  ∑ p : Fin (m + 1), btSign p.1 • btLayerAmb hN φ p.1 (m - p.1) (by omega) x

/-- Manifold Bott–Tu primitive `Θ` on `ArchPosCone F₀ N` (`\label{def:br-btd-prim}`). -/
def btPrimitive (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1)) :
    RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ m :=
  fun P ↦ btPrimitiveAmb hN φ P.1

private theorem btLayerAmb_eq_finset_sum (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (p d : ℕ) (h : p + d = m) {x : ArchHermSpace F₀ N} {F : Finset (VoronoiFace F₀ N)}
    (hvan : ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S x = 0 ∧ poUDerivAmb hN S x = 0) :
    btLayerAmb hN φ p d h x =
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (p + 1) ↦ F),
        voronoiPoUCone F₀ hN (S 0) x •
          altDomCongr (finCongr h)
            ((wedgeOneAlt p fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
              (btForm (invSmoothFormAmb φ) p d h S x)) := by
  refine tsum_eq_sum fun S hS ↦ ?_
  rw [Fintype.mem_piFinset] at hS; push Not at hS
  obtain ⟨j, hj⟩ := hS
  refine Fin.cases ?_ (fun i ↦ ?_) j hj
  · intro h0; rw [(hvan (S 0) h0).1, zero_smul]
  · intro hi
    have h0 : wedgeOneAlt p (fun k ↦ poUDerivAmb hN (S k.succ) x) = 0 := by
      have h1 := sum_wedgeOneAlt_eq_zero (s := ({()} : Finset Unit)) i
        (fun _ k ↦ poUDerivAmb hN (S k.succ) x) (fun _ _ _ _ ↦ rfl)
        (by simp [(hvan (S i.succ) hi).2])
      simpa using h1
    have hz : altDomCongr (finCongr h)
        (0 : ArchHermSpace F₀ N [⋀^Fin (p + d)]→L[ℝ] ℝ) = 0 := by ext v; rfl
    rw [h0, ContinuousAlternatingMap.wedge_zero_left, hz, smul_zero]

private theorem contDiffOn_flatWedge_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {r d : ℕ} {α : Fin r → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {f : E → E [⋀^Fin d]→L[ℝ] ℝ} (hα : ∀ i, ContDiffOn ℝ 1 (α i) U)
    (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (fun x ↦ flatWedgeCLM r d (wedgeOneAlt r fun i ↦ α i x) (f x)) U := by
  have hL : ContDiffOn ℝ 1 (fun x ↦ flatWedgeCLM (E := E) r d (wedgeOneAlt r fun i ↦ α i x)) U :=
    ((flatWedgeCLM (E := E) r d).contDiff (n := 1)).comp_contDiffOn (contDiffOn_wedgeOneAlt hα)
  exact hL.clm_apply hf

private theorem contDiffOn_smul_flatWedge_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {r d : ℕ} {g : E → ℝ} {α : Fin r → E → E [⋀^Fin 1]→L[ℝ] ℝ}
    {f : E → E [⋀^Fin d]→L[ℝ] ℝ} (hg : ContDiffOn ℝ 1 g U)
    (hα : ∀ i, ContDiffOn ℝ 1 (α i) U) (hf : ContDiffOn ℝ 1 f U) :
    ContDiffOn ℝ 1 (fun x ↦ g x • flatWedgeCLM r d (wedgeOneAlt r fun i ↦ α i x) (f x)) U :=
  hg.smul (contDiffOn_flatWedge_gen hα hf)

private theorem contDiffOn_btTermAmb (hN : 1 ≤ N) {m r d : ℕ} (hrd : r + d = m)
    (φ : InvCartanForm F₀ N (m + 1)) (S : Fin (r + 1) → VoronoiFace F₀ N)
    (hcd : ContDiffOn ℝ 1 (btForm (invSmoothFormAmb φ) r d hrd S)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) :
    ContDiffOn ℝ 1 (fun x ↦ voronoiPoUCone F₀ hN (S 0) x •
        flatWedgeCLM r d (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
          (btForm (invSmoothFormAmb φ) r d hrd S x))
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
  contDiffOn_smul_flatWedge_gen ((voronoiPoUCone_contDiffOn hN (S 0)).of_le (by norm_num))
    (fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)) hcd

private theorem contDiffOn_btLayerAmb (hN : 1 ≤ N) {m r d : ℕ} (hrd : r + d = m)
    (φ : InvCartanForm F₀ N (m + 1)) :
    ContDiffOn ℝ 1 (btLayerAmb hN φ r d hrd)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  intro P₀ hP₀
  obtain ⟨V, F, hV_open, hP₀V, _, hvan, _, _⟩ := voronoiCover_locallyFinite_cone hN ⟨P₀, hP₀⟩
  obtain ⟨hcd, _, _, _⟩ := btForm_spec hN φ r d hrd
  let domL : (ArchHermSpace F₀ N [⋀^Fin (r + d)]→L[ℝ] ℝ) →L[ℝ]
      (ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ) :=
    (altDomCongrLIE (E := ArchHermSpace F₀ N) (F := ℝ)
      (finCongr hrd)).toContinuousLinearEquiv.toContinuousLinearMap
  let fLoc : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ :=
    fun x ↦ ∑ S ∈ (Fintype.piFinset fun _ : Fin (r + 1) ↦ F),
      domL (voronoiPoUCone F₀ hN (S 0) x •
        flatWedgeCLM r d (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
          (btForm (invSmoothFormAmb φ) r d hrd S x))
  have hfLoc : ContDiffOn ℝ 1 fLoc (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
    ContDiffOn.sum fun S _ ↦
      domL.contDiff.comp_contDiffOn (contDiffOn_btTermAmb hN hrd φ S (hcd S))
  have hev : btLayerAmb hN φ r d hrd =ᶠ[𝓝 P₀] fLoc :=
    Filter.eventually_of_mem (hV_open.mem_nhds hP₀V) fun x hx ↦ by
      rw [btLayerAmb_eq_finset_sum hN φ r d hrd
        fun S hS ↦ ⟨(hvan x hx S hS).1, (hvan x hx S hS).2.1⟩]
      refine Finset.sum_congr rfl fun S _ ↦ (map_smul domL _ _).symm
  exact ((hfLoc.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds hP₀)).congr_of_eventuallyEq
    hev).contDiffWithinAt

/-- `btPrimitive` is a `C^1` `m`-form on `ArchPosCone F₀ N` (`\label{prop:br-btd-smooth}`). -/
theorem isSmoothForm_btPrimitive (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1)) :
    IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (btPrimitive hN φ) := by
  refine (isSmoothForm_opens_iff (ω₀ := btPrimitiveAmb hN φ) (fun _ ↦ rfl)).mpr ?_
  exact ContDiffOn.sum fun p _ ↦
    (contDiffOn_btLayerAmb hN (show p.1 + (m - p.1) = m by omega) φ).const_smul (btSign p.1)

/-- Exact `congElem F₀ N`-invariance of `btPrimitive hN φ` (`\label{prop:br-btd-inv}`). -/
theorem mpullback_btPrimitive (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (γ : congElem F₀ N) :
    TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) (btPrimitive hN φ) =
      btPrimitive hN φ := by
  classical
  let g := archEmbed F₀ N γ.1.1
  classical
  have hmf : ∀ (P : ArchPosCone F₀ N) (v : ArchHermSpace F₀ N),
      mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) (archConeAct g) P v =
        archHermAct g v := fun P v ↦ by
    let v' : TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v
    change (mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) (archConeAct g) P v' :
      ArchHermSpace F₀ N) = archHermAct g v'
    rw [← Manifold.mfderiv_subtype_val_comp_apply (I := 𝓘(ℝ, ArchHermSpace F₀ N))
        (J := 𝓘(ℝ, ArchHermSpace F₀ N)),
      show (Subtype.val : ArchPosCone F₀ N → ArchHermSpace F₀ N) ∘ archConeAct g =
        (archHermAct g : ArchHermSpace F₀ N → ArchHermSpace F₀ N) ∘ Subtype.val from
          funext fun Q ↦ coe_archConeAct g Q,
      Manifold.mfderiv_comp_subtype_val_apply (I := 𝓘(ℝ, ArchHermSpace F₀ N))
        (J := 𝓘(ℝ, ArchHermSpace F₀ N)),
      mfderiv_eq_fderiv, (archHermAct g).hasFDerivAt.fderiv]; rfl
  have hpull_dψ : ∀ (S : VoronoiFace F₀ N) (P : ArchPosCone F₀ N),
      (poUDerivAmb hN (congProdIncl F₀ N γ • S) (archConeAct g P).1).compContinuousLinearMap
          (archHermAct g) =
        poUDerivAmb hN S P.1 := fun S P ↦ by
    ext v
    let v' : Fin 1 → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v
    have h1 := congrArg (fun η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1 ↦
      η P v') (mpullback_poUDeriv hN γ S)
    rw [TauCeti.mpullback_apply, poUDeriv_eq_amb, poUDeriv_eq_amb] at h1
    have harg : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct g) P (v' i)) = fun i ↦ archHermAct g (v i) := funext fun i ↦ hmf P (v i)
    change (poUDerivAmb hN (congProdIncl F₀ N γ • S) (archConeAct g P).1)
        (fun i ↦ archHermAct g (v i)) = poUDerivAmb hN S P.1 v
    rwa [← harg]
  ext P v
  rw [TauCeti.mpullback_apply]
  have harg : (fun i : Fin m ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
      (archConeAct g) P (v i)) = fun i ↦ archHermAct g (v i) := funext fun i ↦ hmf P (v i)
  change btPrimitiveAmb hN φ (archConeAct g P).1
      (fun i ↦ mfderiv 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) (archConeAct g) P (v i)) =
    btPrimitiveAmb hN φ P.1 v
  rw [harg]
  suffices hcomp : (btPrimitiveAmb hN φ (archConeAct g P).1).compContinuousLinearMap
      (archHermAct g) = btPrimitiveAmb hN φ P.1 by
    exact congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ ↦ α v) hcomp
  unfold btPrimitiveAmb
  rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]; congr 1
  obtain ⟨V, F, _, hPV, _, hvan, _, _⟩ := voronoiCover_locallyFinite_cone hN P
  obtain ⟨V', F', _, hPV', _, hvan', _, _⟩ := voronoiCover_locallyFinite_cone hN (archConeAct g P)
  obtain ⟨_, _, heq_p, _⟩ := btForm_spec hN φ p.1 (m - p.1) (by omega)
  let Ftot : Finset (VoronoiFace F₀ N) :=
    F ∪ F'.image (fun S ↦ (congProdIncl F₀ N γ)⁻¹ • S)
  let e : (Fin (p.1 + 1) → VoronoiFace F₀ N) ≃ (Fin (p.1 + 1) → VoronoiFace F₀ N) :=
    Equiv.piCongrRight fun _ ↦ MulAction.toPerm (congProdIncl F₀ N γ)
  have hR := btLayerAmb_eq_finset_sum hN φ p.1 (m - p.1) (by omega) (x := P.1) (F := Ftot)
    fun S hS ↦ by
      have hnotF : S ∉ F := fun h ↦ hS (Finset.mem_union_left _ h)
      exact ⟨(hvan _ hPV S hnotF).1, (hvan _ hPV S hnotF).2.1⟩
  have hL := btLayerAmb_eq_finset_sum hN φ p.1 (m - p.1) (by omega) (x := (archConeAct g P).1)
    (F := Ftot.image (congProdIncl F₀ N γ • ·)) fun S hS ↦ by
      have hnotF' : S ∉ F' := fun h ↦ hS <| Finset.mem_image.mpr
        ⟨(congProdIncl F₀ N γ)⁻¹ • S,
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), smul_inv_smul _ S⟩
      exact ⟨(hvan' _ hPV' S hnotF').1, (hvan' _ hPV' S hnotF').2.1⟩
  rw [hL, hR, ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  refine Finset.sum_bij (fun S _ ↦ e.symm S)
    (fun S hS ↦ by
      rw [Fintype.mem_piFinset] at hS ⊢; intro i
      obtain ⟨T, hT, hTS⟩ := Finset.mem_image.mp (hS i); simpa [e, ← hTS] using hT)
    (fun S₁ _ S₂ _ h ↦ e.symm.injective h)
    (fun T hT ↦ ⟨e T, by
      rw [Fintype.mem_piFinset] at hT ⊢; intro i
      exact Finset.mem_image_of_mem _ (hT i), e.symm_apply_apply T⟩)
    fun S _ ↦ ?_
  let T := e.symm S
  have hST : S = fun i ↦ congProdIncl F₀ N γ • T i := (e.apply_symm_apply S).symm
  rw [hST, map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
  dsimp only
  have hψ0 : voronoiPoUCone F₀ hN (congProdIncl F₀ N γ • T 0) (archConeAct g P).1 =
      voronoiPoUCone F₀ hN (T 0) P.1 := by
    rw [coe_archConeAct]; exact voronoiPoUCone_archEmbed hN γ (T 0) P.1
  rw [hψ0]
  have hcomp_t : (altDomCongr (finCongr (show p.1 + (m - p.1) = m by omega))
        ((wedgeOneAlt p.1 fun i ↦ poUDerivAmb hN (congProdIncl F₀ N γ • T i.succ)
          (archConeAct g P).1).wedge
        (btForm (invSmoothFormAmb φ) p.1 (m - p.1) (by omega)
          (fun i ↦ congProdIncl F₀ N γ • T i) (archConeAct g P).1))).compContinuousLinearMap
        (archHermAct g) =
      altDomCongr (finCongr (show p.1 + (m - p.1) = m by omega))
        ((wedgeOneAlt p.1 fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
        (btForm (invSmoothFormAmb φ) p.1 (m - p.1) (by omega) T P.1)) := by
    have hcomm : (altDomCongr (finCongr (show p.1 + (m - p.1) = m by omega))
          ((wedgeOneAlt p.1 fun i ↦ poUDerivAmb hN (congProdIncl F₀ N γ • T i.succ)
            (archConeAct g P).1).wedge
          (btForm (invSmoothFormAmb φ) p.1 (m - p.1) (by omega)
            (fun i ↦ congProdIncl F₀ N γ • T i) (archConeAct g P).1))).compContinuousLinearMap
          (archHermAct g) =
        altDomCongr (finCongr (show p.1 + (m - p.1) = m by omega))
          (((wedgeOneAlt p.1 fun i ↦ poUDerivAmb hN (congProdIncl F₀ N γ • T i.succ)
            (archConeAct g P).1).wedge
          (btForm (invSmoothFormAmb φ) p.1 (m - p.1) (by omega)
            (fun i ↦ congProdIncl F₀ N γ • T i) (archConeAct g P).1)).compContinuousLinearMap
            (archHermAct g)) := by ext u; rfl
    rw [hcomm, ← ContinuousAlternatingMap.wedge_compContinuousLinearMap, wedgeOneAlt_compCLM]
    simp_rw [hpull_dψ _ P]
    rw [coe_archConeAct, heq_p γ T P.1 P.2]
  have heT : e.symm (fun i ↦ congProdIncl F₀ N γ • T i) = T := e.symm_apply_apply T
  rw [hcomp_t, heT]

private def finInsertEquiv {α : Type*} {n : ℕ} (j : Fin (n + 1)) :
    (Fin (n + 1) → α) ≃ (Fin n → α) × α where
  toFun T := (T ∘ j.succAbove, T j)
  invFun p := j.insertNth (α := fun _ ↦ α) p.2 p.1
  left_inv T := funext fun i ↦ Fin.succAboveCases j (by simp) (fun k ↦ by simp) i
  right_inv p := Prod.ext
    (funext fun i ↦ Fin.insertNth_apply_succAbove (α := fun _ ↦ α) j p.2 p.1 i)
    (Fin.insertNth_apply_same (α := fun _ ↦ α) j p.2 p.1)

private def btAform (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (F : Finset (VoronoiFace F₀ N)) (P : ArchPosCone F₀ N)
    (k : ℕ) (hk : k ≤ m + 1) : ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ :=
  match k with
  | 0 => invSmoothFormAmb φ P.1
  | p + 1 =>
      ∑ S ∈ (Fintype.piFinset fun _ : Fin (p + 1) ↦ F),
        altDomCongr (finCongr (by omega))
          ((wedgeOneAlt (p + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
            (btForm (invSmoothFormAmb φ) p (m - p) (by omega) S P.1))

private theorem btAform_top_eq_cechForm (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1))
    (F : Finset (VoronoiFace F₀ N)) (P : ArchPosCone F₀ N)
    (hvan : ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S P.1 = 0 ∧ poUDerivAmb hN S P.1 = 0)
    (hsum1 : ∑ S ∈ F, voronoiPoUCone F₀ hN S P.1 = 1)
    (hsum0 : ∑ S ∈ F, poUDerivAmb hN S P.1 = 0)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    btAform hN φ F P (m + 1) le_rfl v = cechFormAmb hN (btConst φ) P.1 v := by
  let finM : Finset (Fin (m + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let finM1 : Finset (Fin (m + 2) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  rw [cechFormAmb_eq_finset_sum hN (btConst φ) hvan, ContinuousAlternatingMap.sum_apply]
  have hconst_val : ∀ T : Fin (m + 2) → VoronoiFace F₀ N,
      btConst φ T = ∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) *
        btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) (T ∘ j.succAbove) P.1 0 := fun T ↦ by
    have h := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 0]→L[ℝ] ℝ ↦ α 0)
      (cechDiffForm_btForm_top_const hN φ T P)
    change (∑ j : Fin (m + 2), (-1 : ℝ) ^ (j : ℕ) •
      btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) (T ∘ j.succAbove) P.1) 0 = _ at h
    simpa [ContinuousAlternatingMap.constOfIsEmpty_apply] using h.symm
  simp_rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, hconst_val, Finset.sum_mul]
  rw [Finset.sum_comm, Fin.sum_univ_succ]
  have htail_zero : ∀ j : Fin (m + 1),
      ∑ T ∈ finM1, (-1 : ℝ) ^ (j.succ : ℕ) *
        btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) (T ∘ j.succ.succAbove) P.1 0 *
        voronoiPoUCone F₀ hN (T 0) P.1 *
        wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v = 0 := fun j ↦ by
    let eJ := finInsertEquiv (α := VoronoiFace F₀ N) j.succ
    have hbij : ∑ T ∈ finM1, (-1 : ℝ) ^ (j.succ : ℕ) *
          btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) (T ∘ j.succ.succAbove) P.1 0 *
          voronoiPoUCone F₀ hN (T 0) P.1 *
          wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v =
        ∑ S ∈ finM, ∑ X ∈ F, (-1 : ℝ) ^ (j.succ : ℕ) *
          btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) S P.1 0 *
          voronoiPoUCone F₀ hN (S 0) P.1 *
          wedgeOneAlt (m + 1)
            (fun i ↦ poUDerivAmb hN ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S)
              i.succ) P.1) v := by
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun T _ ↦ eJ T)
        (fun T hT ↦ by
          rw [Fintype.mem_piFinset] at hT
          exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT j.succ⟩)
        (fun T₁ _ T₂ _ h ↦ eJ.injective h)
        (fun p hp ↦ ⟨eJ.symm p, by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
          rw [Fintype.mem_piFinset] at h1 ⊢
          intro i
          refine Fin.succAboveCases j.succ ?_ (fun k ↦ ?_) i
          · rw [show eJ.symm p j.succ = p.2 from
              Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1]
            exact h2
          · rw [show eJ.symm p (j.succ.succAbove k) = p.1 k from
              Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1 k]
            exact h1 k, eJ.apply_symm_apply p⟩)
        fun T _ ↦ by
          have h0 : (eJ T).1 0 = T 0 :=
            congrArg T (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j))
          have hins : j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) (eJ T).2 (eJ T).1 = T :=
            eJ.left_inv T
          rw [h0, hins]; rfl
    rw [hbij]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rw [← Finset.mul_sum]
    have hsw : ∑ X ∈ F, wedgeOneAlt (m + 1)
        (fun i ↦ poUDerivAmb hN ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S)
          i.succ) P.1) = 0 := by
      refine sum_wedgeOneAlt_eq_zero F j
        (fun X i ↦ poUDerivAmb hN ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S)
          i.succ) P.1) ?_ ?_
      · intro i hi X Y
        have hne : i.succ ≠ j.succ := fun h ↦ hi (Fin.succ_injective _ h)
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
        rw [← hk, Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N),
          Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N)]
      · simp_rw [Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N)]; exact hsum0
    have hv0 := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ ↦ α v) hsw
    rw [ContinuousAlternatingMap.sum_apply] at hv0
    change (∑ X ∈ F, wedgeOneAlt (m + 1) _ v) = 0 at hv0
    rw [hv0, mul_zero]
  rw [Finset.sum_eq_zero (fun j _ ↦ htail_zero j), add_zero]
  let e0 : (Fin (m + 2) → VoronoiFace F₀ N) ≃
      (Fin (m + 1) → VoronoiFace F₀ N) × VoronoiFace F₀ N :=
    { toFun := fun T ↦ (fun i ↦ T i.succ, T 0)
      invFun := fun p ↦ Fin.cons p.2 p.1
      left_inv := fun T ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ Prod.ext (funext fun _ ↦ rfl) rfl }
  have hbij0 : ∑ T ∈ finM1, (-1 : ℝ) ^ ((0 : Fin (m + 2)) : ℕ) *
        btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) (T ∘ (0 : Fin (m + 2)).succAbove) P.1 0 *
        voronoiPoUCone F₀ hN (T 0) P.1 *
        wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (T i.succ) P.1) v =
      ∑ S ∈ finM, (∑ X ∈ F, voronoiPoUCone F₀ hN X P.1) *
        (btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) S P.1 0 *
          wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (S i) P.1) v) := by
    simp_rw [Finset.sum_mul]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun T _ ↦ e0 T)
      (fun T hT ↦ by
        rw [Fintype.mem_piFinset] at hT
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT 0⟩)
      (fun T₁ _ T₂ _ h ↦ e0.injective h)
      (fun p hp ↦ ⟨e0.symm p, by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at h1 ⊢
        intro i; exact Fin.cases h2 (fun k ↦ h1 k) i, e0.apply_symm_apply p⟩)
      fun T _ ↦ by
        have hcomp : T ∘ (0 : Fin (m + 2)).succAbove = fun i ↦ T i.succ :=
          funext fun i ↦ by simp [Fin.succAbove_zero]
        simp only [e0, Fin.val_zero, pow_zero, one_mul, Equiv.coe_fn_mk, hcomp]; ring
  rw [hbij0]
  change (∑ S ∈ finM, altDomCongr (finCongr (by omega))
      ((wedgeOneAlt (m + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
        (btForm (invSmoothFormAmb φ) m (m - m) (by omega) S P.1))) v = _
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hsum1, one_mul, altDomCongr_apply, ContinuousAlternatingMap.wedge_def]
  have hzero_r : ∀ (k : ℕ) (hk : k = 0) (hm : m + k = m) (h2 : m + 1 + k = m + 1),
      (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (wedgeOneAlt (m + 1) fun i ↦ poUDerivAmb hN (S i) P.1)
        (btForm (invSmoothFormAmb φ) m k hm S P.1))
        (v ∘ finCongr h2) =
      (wedgeOneAlt (m + 1) fun i ↦ poUDerivAmb hN (S i) P.1) v *
        btForm (invSmoothFormAmb φ) m 0 (Nat.add_zero m) S P.1 0 := by
    rintro _ rfl _ _
    rw [ContinuousAlternatingMap.pairedWedge_apply_zero_right]
    simp only [ContinuousLinearMap.mul_apply']
    congr 1
  rw [hzero_r (m - m) (Nat.sub_self m) (by omega) (by omega), mul_comm]

private theorem wedge_poUDeriv_assoc {m r d : ℕ} (hrd : r + d = m)
    (α₀ : ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ)
    (α : Fin r → ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ)
    (β : ArchHermSpace F₀ N [⋀^Fin d]→L[ℝ] ℝ)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    (α₀.wedge ((wedgeOneAlt r α).wedge β))
        (v ∘ Fin.cast (show 1 + (r + d) = m + 1 by omega)) =
      altDomCongr (finCongr (show r + 1 + d = m + 1 by omega))
        ((wedgeOneAlt (r + 1) (Fin.cons α₀ α)).wedge β) v := by
  have hassoc := ContinuousAlternatingMap.pairedWedge_assoc
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (ContinuousLinearMap.mul ℝ ℝ).continuous₂ (ContinuousLinearMap.mul ℝ ℝ).continuous₂
    (fun a b c : ℝ ↦ mul_assoc a b c)
    α₀ (wedgeOneAlt r α) β (v ∘ Fin.cast (show 1 + r + d = m + 1 by omega))
  have hL : (α₀.wedge ((wedgeOneAlt r α).wedge β))
        (v ∘ Fin.cast (show 1 + (r + d) = m + 1 by omega)) =
      ((α₀.wedge (wedgeOneAlt r α)).wedge β)
        (v ∘ Fin.cast (show 1 + r + d = m + 1 by omega)) := by
    have hv1 : v ∘ Fin.cast (show 1 + (r + d) = m + 1 by omega) =
        (v ∘ Fin.cast (show 1 + r + d = m + 1 by omega)) ∘
          Fin.cast (show 1 + (r + d) = 1 + r + d by omega) :=
      funext fun i ↦ by simp [Function.comp_apply]
    rw [hv1]; simpa [ContinuousAlternatingMap.wedge_def] using hassoc.symm
  rw [hL]
  have hw_left : α₀.wedge (wedgeOneAlt r α) =
      altDomCongr (finCongr (show r + 1 = 1 + r by omega))
        (wedgeOneAlt (r + 1) (Fin.cons α₀ α)) := by
    ext u
    have h := wedge_left_wedgeOneAlt α₀ α (u ∘ finCongr (show r + 1 = 1 + r by omega))
    have hu : (u ∘ finCongr (show r + 1 = 1 + r by omega)) ∘
        Fin.cast (show 1 + r = r + 1 by omega) = u := funext fun i ↦ by simp
    rw [hu] at h; simpa [altDomCongr_apply] using h
  rw [altDomCongr_apply, ContinuousAlternatingMap.wedge_def (α₀.wedge (wedgeOneAlt r α)) β,
    ContinuousAlternatingMap.wedge_def (wedgeOneAlt (r + 1) (Fin.cons α₀ α)) β,
    ContinuousAlternatingMap.pairedWedge_apply, ContinuousAlternatingMap.pairedWedge_apply]
  have hfac : ((1 + r).factorial : ℝ) = ((r + 1).factorial : ℝ) := by
    congr 1; congr 1; omega
  rw [hfac]; congr 1
  let e : Equiv.Perm (Fin (1 + r + d)) ≃ Equiv.Perm (Fin (r + 1 + d)) :=
    Equiv.permCongr (finCongr (show 1 + r + d = r + 1 + d by omega))
  refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
  rw [Equiv.Perm.sign_permCongr]; congr 1
  have h1 : (α₀.wedge (wedgeOneAlt r α))
      (fun i ↦ (v ∘ Fin.cast (show 1 + r + d = m + 1 by omega)) (σ (Fin.castAdd d i))) =
      wedgeOneAlt (r + 1) (Fin.cons α₀ α)
        (fun i ↦ (v ∘ finCongr (show r + 1 + d = m + 1 by omega)) ((e σ) (Fin.castAdd d i))) := by
    rw [hw_left, altDomCongr_apply]
    refine congrArg (wedgeOneAlt (r + 1) (Fin.cons α₀ α)) (funext fun i ↦ ?_)
    simp only [e, Function.comp_apply, Equiv.permCongr_apply, finCongr_apply]
    refine congrArg v (Fin.ext ?_)
    simp only [Fin.val_cast]
    exact congrArg Fin.val (congrArg σ (Fin.ext (by simp)))
  have h2 : β (fun j ↦ (v ∘ Fin.cast (show 1 + r + d = m + 1 by omega))
        (σ (Fin.natAdd (1 + r) j))) =
      β (fun j ↦ (v ∘ finCongr (show r + 1 + d = m + 1 by omega))
        ((e σ) (Fin.natAdd (r + 1) j))) := by
    congr 1; funext j
    simp only [e, Function.comp_apply, Equiv.permCongr_apply, finCongr_apply]
    exact congrArg v (Fin.ext (by simp))
  rw [h1, h2]

private theorem roughForm_wedge_eq_alt_wedge {k l : ℕ}
    (φ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ k)
    (ψ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ l)
    (P : ArchPosCone F₀ N)
    (φ₀ : ArchHermSpace F₀ N [⋀^Fin k]→L[ℝ] ℝ) (ψ₀ : ArchHermSpace F₀ N [⋀^Fin l]→L[ℝ] ℝ)
    (hφ : ∀ v : Fin k → ArchHermSpace F₀ N, (φ P v : ℝ) = φ₀ v)
    (hψ : ∀ v : Fin l → ArchHermSpace F₀ N, (ψ P v : ℝ) = ψ₀ v) :
    (φ.wedge ψ P : ArchHermSpace F₀ N [⋀^Fin (k + l)]→L[ℝ] ℝ) = φ₀.wedge ψ₀ := by
  ext (u : Fin (k + l) → ArchHermSpace F₀ N)
  let uT : Fin (k + l) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := u
  change (φ.wedge ψ P uT : ℝ) = (φ₀.wedge ψ₀) u
  rw [RoughForm.wedge_apply, ContinuousAlternatingMap.wedge_def,
    ContinuousAlternatingMap.pairedWedge_apply (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ₀ ψ₀ u]
  congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [ContinuousLinearMap.mul_apply']
  simp only [uT, hφ, hψ]

private theorem mextDeriv_btTerm (hN : 1 ≤ N) {m r d : ℕ} (hrd : r + d = m)
    (φ : InvCartanForm F₀ N (m + 1)) (P : ArchPosCone F₀ N)
    (hcd_r : ∀ S : Fin (r + 1) → VoronoiFace F₀ N,
      ContDiffOn ℝ 1 (btForm (invSmoothFormAmb φ) r d hrd S)
        (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)))
    (S : Fin (r + 1) → VoronoiFace F₀ N) (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    let v' : Fin (r + d + 1) → ArchHermSpace F₀ N :=
      v ∘ Fin.cast (show r + d + 1 = m + 1 by omega)
    let termR : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + d) :=
      fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 •
        (wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q).wedge
          (btForm (invSmoothFormAmb φ) r d hrd S Q.1)
    mextDeriv termR P v' =
      altDomCongr (finCongr (show r + 1 + d = m + 1 by omega))
        ((wedgeOneAlt (r + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btForm (invSmoothFormAmb φ) r d hrd S P.1)) v +
      (-1 : ℝ) ^ r * voronoiPoUCone F₀ hN (S 0) P.1 *
        ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (extDeriv (btForm (invSmoothFormAmb φ) r d hrd S) P.1))
            (v' ∘ Fin.cast (show r + (d + 1) = r + d + 1 by omega)) := by
  intro v' termR
  have hf_md : MDifferentiableAt 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ℝ)
      (fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1) P :=
    (((voronoiPoUCone_contDiffOn hN (S 0)).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
        (by norm_num)).mdifferentiableAt.comp P
          ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
  let Wform : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ r :=
    wedgeOneForms r fun i ↦ poUDeriv hN (S i.succ)
  let Bform : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d :=
    fun Q ↦ btForm (invSmoothFormAmb φ) r d hrd S Q.1
  have hW_eval : ∀ (Q : ArchPosCone F₀ N) (w : Fin r → ArchHermSpace F₀ N),
      (Wform Q w : ℝ) = (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1) w := fun Q w ↦ by
    let wT : Fin r → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) Q := w
    change (wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q wT : ℝ) = _
    rw [wedgeOneForms_apply]
    simp_rw [poUDeriv_eq_amb]; rfl
  have hW_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 Wform :=
    (isSmoothForm_opens_iff (ω₀ := fun x ↦ wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
      (fun Q ↦ by ext u; exact hW_eval Q u)).mpr
      (contDiffOn_wedgeOneAlt fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ))
  have hB_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 Bform :=
    (isSmoothForm_opens_iff (fun _ ↦ rfl)).mpr (hcd_r S)
  have hWB_eq : ∀ Q : ArchPosCone F₀ N,
      (Wform.wedge Bform Q : ArchHermSpace F₀ N [⋀^Fin (r + d)]→L[ℝ] ℝ) =
        (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1).wedge
          (btForm (invSmoothFormAmb φ) r d hrd S Q.1) := fun Q ↦
    roughForm_wedge_eq_alt_wedge Wform Bform Q _ _ (hW_eval Q) (fun _ ↦ rfl)
  have hWB_sm : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (Wform.wedge Bform) :=
    (isSmoothForm_opens_iff
      (ω₀ := fun x ↦ flatWedgeCLM r d (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
        (btForm (invSmoothFormAmb φ) r d hrd S x))
      (fun Q ↦ hWB_eq Q)).mpr
      (contDiffOn_flatWedge_gen (fun i ↦ contDiffOn_poUDerivAmb hN (S i.succ)) (hcd_r S))
  have hterm_eq : termR = fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 • (Wform.wedge Bform) Q :=
    funext fun Q ↦ by
      have hWQ : (Wform Q : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ) =
          wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1 := by ext u; exact hW_eval Q u
      have h1 : (Wform.wedge Bform Q : ArchHermSpace F₀ N [⋀^Fin (r + d)]→L[ℝ] ℝ) =
          (Wform Q : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ).wedge
            (btForm (invSmoothFormAmb φ) r d hrd S Q.1) := by
        rw [hWB_eq Q, hWQ]
      ext (u : Fin (r + d) → ArchHermSpace F₀ N)
      change voronoiPoUCone F₀ hN (S 0) Q.1 *
          ((Wform Q : ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ).wedge
            (btForm (invSmoothFormAmb φ) r d hrd S Q.1)) u =
        voronoiPoUCone F₀ hN (S 0) Q.1 *
          (Wform.wedge Bform Q : ArchHermSpace F₀ N [⋀^Fin (r + d)]→L[ℝ] ℝ) u
      rw [h1]; rfl
  let vT : Fin (r + d + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v'
  change mextDeriv termR P vT = _
  rw [hterm_eq, mextDeriv_fun_smul hf_md (hWB_sm.contMDiff P |>.mdifferentiableAt one_ne_zero)]
  congr 1
  · have hleft := roughForm_wedge_eq_alt_wedge
      (mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
        fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1))
      (Wform.wedge Bform) P
      (poUDerivAmb hN (S 0) P.1)
      ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
        (btForm (invSmoothFormAmb φ) r d hrd S P.1))
      (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ ↦ α u)
        (poUDeriv_eq_amb hN (S 0) P))
      (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (r + d)]→L[ℝ] ℝ ↦ α u) (hWB_eq P))
    let vT1 : Fin (1 + (r + d)) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P :=
      vT ∘ Fin.cast (show 1 + (r + d) = r + d + 1 by omega)
    have hval : ((mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
        fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1)).wedge
          (Wform.wedge Bform) P) vT1 =
        ((poUDerivAmb hN (S 0) P.1).wedge
          ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (btForm (invSmoothFormAmb φ) r d hrd S P.1)))
          (v' ∘ Fin.cast (show 1 + (r + d) = r + d + 1 by omega)) :=
      congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (1 + (r + d))]→L[ℝ] ℝ ↦
        α (v' ∘ Fin.cast (show 1 + (r + d) = r + d + 1 by omega))) hleft
    change ((mextDeriv (RoughForm.ofFunction 𝓘(ℝ, ArchHermSpace F₀ N)
        fun Q : ArchPosCone F₀ N ↦ voronoiPoUCone F₀ hN (S 0) Q.1)).wedge
          (Wform.wedge Bform) P) vT1 = _
    rw [hval]
    have hcons : Fin.cons (poUDerivAmb hN (S 0) P.1)
        (fun i : Fin r ↦ poUDerivAmb hN (S i.succ) P.1) =
        fun i : Fin (r + 1) ↦ poUDerivAmb hN (S i) P.1 :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    have hv' : v' ∘ Fin.cast (show 1 + (r + d) = r + d + 1 by omega) =
        v ∘ Fin.cast (show 1 + (r + d) = m + 1 by omega) :=
      funext fun i ↦ by simp [v', Function.comp_apply]
    rw [hv', wedge_poUDeriv_assoc hrd, hcons]
  · have hW_cl : mextDeriv Wform = 0 :=
      mextDeriv_wedgeOneForms_eq_zero (fun i ↦ isSmoothForm_poUDeriv hN (S i.succ))
        (fun i ↦ mextDeriv_poUDeriv hN (S i.succ))
    rw [mextDeriv_wedge (hW_sm.contMDiff P |>.mdifferentiableAt one_ne_zero)
      (hB_sm.contMDiff P |>.mdifferentiableAt one_ne_zero), hW_cl]
    let vT2 : Fin (r + 1 + d) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P :=
      vT ∘ Fin.cast (show r + 1 + d = r + d + 1 by omega)
    let vT3 : Fin (r + (d + 1)) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P :=
      vT ∘ Fin.cast (show r + (d + 1) = r + d + 1 by omega)
    have h0 : RoughForm.wedge
        (0 : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1))
        Bform P vT2 = 0 := by
      rw [RoughForm.wedge_apply]; simp
    change voronoiPoUCone F₀ hN (S 0) P.1 *
        (RoughForm.wedge
          (0 : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + 1))
          Bform P vT2 +
          (-1 : ℝ) ^ r * (Wform.wedge (mextDeriv Bform) P) vT3) = _
    rw [h0, zero_add]
    have hdB : mextDeriv Bform P = extDeriv (btForm (invSmoothFormAmb φ) r d hrd S) P.1 :=
      mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) P
    have hright := roughForm_wedge_eq_alt_wedge Wform (mextDeriv Bform) P
      (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1)
      (extDeriv (btForm (invSmoothFormAmb φ) r d hrd S) P.1)
      (hW_eval P)
      (fun u ↦ congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (d + 1)]→L[ℝ] ℝ ↦ α u) hdB)
    have hval : (Wform.wedge (mextDeriv Bform) P) vT3 =
        ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (extDeriv (btForm (invSmoothFormAmb φ) r d hrd S) P.1))
          (v' ∘ Fin.cast (show r + (d + 1) = r + d + 1 by omega)) :=
      congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (r + (d + 1))]→L[ℝ] ℝ ↦
        α (v' ∘ Fin.cast (show r + (d + 1) = r + d + 1 by omega))) hright
    rw [hval]; ring

private theorem btLayer_succ_tail_zero (hN : 1 ≤ N) {m r' : ℕ} (hrd : (r' + 1) + (m - (r' + 1)) = m)
    (φ : InvCartanForm F₀ N (m + 1)) {F : Finset (VoronoiFace F₀ N)} (P : ArchPosCone F₀ N)
    (hsum0 : ∑ S ∈ F, poUDerivAmb hN S P.1 = 0)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) (j : Fin (r' + 1)) :
    let finR : Finset (Fin (r' + 2) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
    let v' : Fin (r' + 1 + (m - (r' + 1)) + 1) → ArchHermSpace F₀ N :=
      v ∘ Fin.cast (show r' + 1 + (m - (r' + 1)) + 1 = m + 1 by omega)
    ∑ T ∈ finR, (-1 : ℝ) ^ (j.succ : ℕ) * voronoiPoUCone F₀ hN (T 0) P.1 *
      ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
        (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
          (T ∘ j.succ.succAbove) P.1))
          (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
            r' + 1 + (m - (r' + 1)) + 1 by omega)) = 0 := by
  intro finR v'
  let finR' : Finset (Fin (r' + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let eJ := finInsertEquiv (α := VoronoiFace F₀ N) j.succ
  have hbij : ∑ T ∈ finR, (-1 : ℝ) ^ (j.succ : ℕ) * voronoiPoUCone F₀ hN (T 0) P.1 *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
          (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
            (T ∘ j.succ.succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) =
      ∑ S ∈ finR', ∑ X ∈ F, (-1 : ℝ) ^ (j.succ : ℕ) * voronoiPoUCone F₀ hN (S 0) P.1 *
        ((wedgeOneAlt (r' + 1)
          fun i ↦ poUDerivAmb hN
            ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1).wedge
          (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega) S P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun T _ ↦ eJ T)
      (fun T hT ↦ by
        rw [Fintype.mem_piFinset] at hT
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT j.succ⟩)
      (fun T₁ _ T₂ _ h ↦ eJ.injective h)
      (fun p hp ↦ ⟨eJ.symm p, by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at h1 ⊢
        intro i
        refine Fin.succAboveCases j.succ ?_ (fun k ↦ ?_) i
        · rw [show eJ.symm p j.succ = p.2 from
            Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1]
          exact h2
        · rw [show eJ.symm p (j.succ.succAbove k) = p.1 k from
            Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N) j.succ p.2 p.1 k]
          exact h1 k, eJ.apply_symm_apply p⟩)
      fun T _ ↦ by
        have h0 : (eJ T).1 0 = T 0 :=
          congrArg T (Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j))
        have hins : j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) (eJ T).2 (eJ T).1 =
            T := eJ.left_inv T
        rw [h0, hins]; rfl
  rw [hbij]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  rw [← Finset.mul_sum]
  have hsw : ∑ X ∈ F, wedgeOneAlt (r' + 1)
      (fun i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1) = 0 := by
    refine sum_wedgeOneAlt_eq_zero F j
      (fun X i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1) ?_ ?_
    · intro i hi X Y
      have hne : i.succ ≠ j.succ := fun h ↦ hi (Fin.succ_injective _ h)
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      rw [← hk, Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ VoronoiFace F₀ N)]
    · simp_rw [Fin.insertNth_apply_same (α := fun _ ↦ VoronoiFace F₀ N)]; exact hsum0
  have hws : ∑ X ∈ F, ((wedgeOneAlt (r' + 1)
      fun i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1).wedge
        (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega) S P.1)) = 0 := by
    let L := (flatWedgeCLM (E := ArchHermSpace F₀ N) (r' + 1) ((m - (r' + 1)) + 1)).flip
      (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega) S P.1)
    change ∑ X ∈ F, L (wedgeOneAlt (r' + 1)
      fun i ↦ poUDerivAmb hN
        ((j.succ.insertNth (α := fun _ ↦ VoronoiFace F₀ N) X S) i.succ) P.1) = 0
    rw [← map_sum L _ F, hsw, map_zero]
  have hv0 := congrArg (fun α :
      ArchHermSpace F₀ N [⋀^Fin (r' + 1 + ((m - (r' + 1)) + 1))]→L[ℝ] ℝ ↦
      α (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
        r' + 1 + (m - (r' + 1)) + 1 by omega))) hws
  rw [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply] at hv0
  rw [hv0, mul_zero]

private theorem btLayer_succ_head_eq (hN : 1 ≤ N) {m r' : ℕ} (hrd : (r' + 1) + (m - (r' + 1)) = m)
    (φ : InvCartanForm F₀ N (m + 1)) {F : Finset (VoronoiFace F₀ N)} (P : ArchPosCone F₀ N)
    (hsum1 : ∑ S ∈ F, voronoiPoUCone F₀ hN S P.1 = 1)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    let finR : Finset (Fin (r' + 2) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
    let v' : Fin (r' + 1 + (m - (r' + 1)) + 1) → ArchHermSpace F₀ N :=
      v ∘ Fin.cast (show r' + 1 + (m - (r' + 1)) + 1 = m + 1 by omega)
    ∑ T ∈ finR,
        (-1 : ℝ) ^ ((0 : Fin (r' + 2)) : ℕ) * voronoiPoUCone F₀ hN (T 0) P.1 *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
          (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
            (T ∘ (0 : Fin (r' + 2)).succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) =
      btAform hN φ F P (r' + 1) (by omega) v := by
  intro finR v'
  let finR' : Finset (Fin (r' + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let e0 : (Fin (r' + 2) → VoronoiFace F₀ N) ≃
      (Fin (r' + 1) → VoronoiFace F₀ N) × VoronoiFace F₀ N :=
    { toFun := fun T ↦ (fun i ↦ T i.succ, T 0)
      invFun := fun p ↦ Fin.cons p.2 p.1
      left_inv := fun T ↦ by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ Prod.ext (funext fun _ ↦ rfl) rfl }
  have hbij0 : ∑ T ∈ finR,
        (-1 : ℝ) ^ ((0 : Fin (r' + 2)) : ℕ) * voronoiPoUCone F₀ hN (T 0) P.1 *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (T i.succ) P.1).wedge
          (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
            (T ∘ (0 : Fin (r' + 2)).succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) =
      ∑ S ∈ finR', (∑ X ∈ F, voronoiPoUCone F₀ hN X P.1) *
        ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega) S P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) := by
    simp_rw [Finset.sum_mul]; rw [← Finset.sum_product']
    refine Finset.sum_bij (fun T _ ↦ e0 T)
      (fun T hT ↦ by
        rw [Fintype.mem_piFinset] at hT
        exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ hT _, hT 0⟩)
      (fun T₁ _ T₂ _ h ↦ e0.injective h)
      (fun p hp ↦ ⟨e0.symm p, by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        rw [Fintype.mem_piFinset] at h1 ⊢
        intro i; exact Fin.cases h2 (fun k ↦ h1 k) i, e0.apply_symm_apply p⟩)
      fun T _ ↦ by
        have hcomp : T ∘ (0 : Fin (r' + 2)).succAbove = fun i ↦ T i.succ :=
          funext fun i ↦ by simp [Fin.succAbove_zero]
        simp only [e0, Fin.val_zero, pow_zero, one_mul, Equiv.coe_fn_mk, hcomp]
  rw [hbij0]
  change ∑ S ∈ finR', _ =
    (∑ S ∈ finR', altDomCongr (finCongr (by omega))
      ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
        (btForm (invSmoothFormAmb φ) r' (m - r') (by omega) S P.1))) v
  rw [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hsum1, one_mul, altDomCongr_apply]
  have hcast_eq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : r' + k₁ = m) (h2 : r' + k₂ = m)
      (he1 : r' + 1 + k₁ = r' + 1 + (m - (r' + 1)) + 1)
      (he2 : r' + 1 + k₂ = m + 1),
      ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
        (btForm (invSmoothFormAmb φ) r' k₁ h1 S P.1)) (v' ∘ Fin.cast he1) =
      ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
        (btForm (invSmoothFormAmb φ) r' k₂ h2 S P.1)) (v ∘ finCongr he2) := by
    rintro k₁ _ rfl _ _ _ _
    refine congrArg _ (funext fun i ↦ congrArg v (Fin.ext (by simp)))
  exact hcast_eq ((m - (r' + 1)) + 1) (m - r') (by omega) (by omega) (by omega) _ _

private theorem extDeriv_btLayerAmb_eq (hN : 1 ≤ N) {m r d : ℕ} (hrd : r + d = m)
    (φ : InvCartanForm F₀ N (m + 1))
    {V : Set (ArchHermSpace F₀ N)} {F : Finset (VoronoiFace F₀ N)} (P : ArchPosCone F₀ N)
    (hV_open : IsOpen V) (hPV : P.1 ∈ V)
    (hvan : ∀ x ∈ V, ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S x = 0 ∧ poUDerivAmb hN S x = 0)
    (hsum1 : ∑ S ∈ F, voronoiPoUCone F₀ hN S P.1 = 1)
    (hsum0 : ∑ S ∈ F, poUDerivAmb hN S P.1 = 0)
    (v : Fin (m + 1) → ArchHermSpace F₀ N) :
    extDeriv (btLayerAmb hN φ r d hrd) P.1 v =
      btAform hN φ F P (r + 1) (by omega) v +
        (-1 : ℝ) ^ r * btAform hN φ F P r (by omega) v := by
  obtain rfl : d = m - r := by omega
  obtain ⟨hcd_r, hd_r, _, _⟩ := btForm_spec hN φ r (m - r) hrd
  let finR : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
  let termR (S : Fin (r + 1) → VoronoiFace F₀ N) :
      RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (r + (m - r)) :=
    fun Q ↦ voronoiPoUCone F₀ hN (S 0) Q.1 •
      (wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q).wedge
        (btForm (invSmoothFormAmb φ) r (m - r) hrd S Q.1)
  have hterm_sm : ∀ S ∈ finR, IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 (termR S) := fun S _ ↦
    (isSmoothForm_opens_iff
      (ω₀ := fun x ↦ voronoiPoUCone F₀ hN (S 0) x •
        flatWedgeCLM r (m - r) (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x)
          (btForm (invSmoothFormAmb φ) r (m - r) hrd S x))
      (fun Q ↦ by
        change termR S Q = voronoiPoUCone F₀ hN (S 0) Q.1 •
          (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1).wedge
            (btForm (invSmoothFormAmb φ) r (m - r) hrd S Q.1)
        ext u; simp [termR, wedgeOneForms_apply, poUDeriv_eq_amb])).mpr
      (contDiffOn_btTermAmb hN hrd φ S (hcd_r S))
  let v' : Fin (r + (m - r) + 1) → ArchHermSpace F₀ N :=
    v ∘ Fin.cast (show r + (m - r) + 1 = m + 1 by omega)
  let vT : Fin (r + (m - r) + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P := v'
  have hdom_d : extDeriv (btLayerAmb hN φ r (m - r) hrd) P.1 v =
      mextDeriv (∑ S ∈ finR, termR S) P vT := by
    let domL : (ArchHermSpace F₀ N [⋀^Fin (r + (m - r))]→L[ℝ] ℝ) →L[ℝ]
        (ArchHermSpace F₀ N [⋀^Fin m]→L[ℝ] ℝ) :=
      (altDomCongrLIE (E := ArchHermSpace F₀ N) (F := ℝ)
        (finCongr hrd)).toContinuousLinearEquiv.toContinuousLinearMap
    let sumF : ArchHermSpace F₀ N → ArchHermSpace F₀ N [⋀^Fin (r + (m - r))]→L[ℝ] ℝ :=
      fun x ↦ ∑ S ∈ finR, voronoiPoUCone F₀ hN (S 0) x •
        (wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) x).wedge
          (btForm (invSmoothFormAmb φ) r (m - r) hrd S x)
    have hev : btLayerAmb hN φ r (m - r) hrd =ᶠ[𝓝 P.1] (domL ∘ sumF) := by
      filter_upwards [hV_open.mem_nhds hPV] with x hx
      rw [btLayerAmb_eq_finset_sum hN φ r (m - r) hrd (hvan x hx)]
      dsimp only [Function.comp_apply, sumF]
      rw [map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ (map_smul domL _ _).symm
    rw [hev.extDeriv_eq]
    have hdiff_sum : DifferentiableAt ℝ sumF P.1 := by
      have hcd_s : ContDiffOn ℝ 1 sumF (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
        ContDiffOn.sum fun S _ ↦ contDiffOn_btTermAmb hN hrd φ S (hcd_r S)
      exact (hcd_s.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt
        one_ne_zero
    have hfd_comp := (domL.hasFDerivAt.comp P.1 hdiff_sum.hasFDerivAt).fderiv
    rw [extDeriv, hfd_comp,
      mextDeriv_opens_eq_extDeriv (ω := ∑ S ∈ finR, termR S) (ω₀ := sumF)
        (fun Q ↦ by
          change (∑ S ∈ finR, termR S) Q = sumF Q.1
          rw [Finset.sum_apply]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          have hW : (wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q :
              ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ) =
              wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) Q.1 := by
            ext w; rw [wedgeOneForms_apply]; simp_rw [poUDeriv_eq_amb]
          change voronoiPoUCone F₀ hN (S 0) Q.1 •
              (wedgeOneForms r (fun i ↦ poUDeriv hN (S i.succ)) Q :
                ArchHermSpace F₀ N [⋀^Fin r]→L[ℝ] ℝ).wedge
                (btForm (invSmoothFormAmb φ) r (m - r) hrd S Q.1) = _
          rw [hW]) P,
      extDeriv]
    change ContinuousAlternatingMap.alternatizeUncurryFin (domL.comp (fderiv ℝ sumF P.1)) v =
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ sumF P.1) v'
    simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.comp_apply]
    refine Finset.sum_bij (fun i _ ↦ i.cast (show m + 1 = r + (m - r) + 1 by omega))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨j.cast (show r + (m - r) + 1 = m + 1 by omega), Finset.mem_univ _,
        Fin.ext (by simp)⟩)
      fun i _ ↦ ?_
    simp only [Fin.val_cast]
    congr 1
    change domL (fderiv ℝ sumF P.1 (v i)) (i.removeNth v) =
      fderiv ℝ sumF P.1 (v' (Fin.cast _ i)) ((Fin.cast _ i).removeNth v')
    have hi_eq : v' (Fin.cast (show m + 1 = r + (m - r) + 1 by omega) i) = v i := by
      dsimp only [v', Function.comp_apply]; congr 1
    rw [hi_eq]
    change (fderiv ℝ sumF P.1 (v i)) ((i.removeNth v) ∘ finCongr hrd) = _
    congr 1; funext j
    simp only [v', Function.comp_apply, finCongr_apply, Fin.removeNth]
    refine congrArg v (Fin.ext ?_)
    simp only [Fin.val_cast, Fin.succAbove]
    by_cases hji : (j : ℕ) < (i : ℕ)
    · have h1 : (Fin.cast (show r + (m - r) = m by omega) j).castSucc < i := hji
      have h2 : j.castSucc < Fin.cast (show m + 1 = r + (m - r) + 1 by omega) i := hji
      simp [h1, h2]
    · have h1 : ¬ (Fin.cast (show r + (m - r) = m by omega) j).castSucc < i := hji
      have h2 : ¬ j.castSucc < Fin.cast (show m + 1 = r + (m - r) + 1 by omega) i := hji
      simp [h1, h2]
  rw [hdom_d, mextDeriv_sum termR finR hterm_sm, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  have hterm_eq : ∀ S ∈ finR, mextDeriv (termR S) P vT =
      altDomCongr (finCongr (show r + 1 + (m - r) = m + 1 by omega))
        ((wedgeOneAlt (r + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btForm (invSmoothFormAmb φ) r (m - r) hrd S P.1)) v +
      (-1 : ℝ) ^ r * voronoiPoUCone F₀ hN (S 0) P.1 *
        ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
          (extDeriv (btForm (invSmoothFormAmb φ) r (m - r) hrd S) P.1))
            (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) := fun S _ ↦
    mextDeriv_btTerm hN hrd φ P hcd_r S v
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
  congr 1
  · change ∑ S ∈ finR, altDomCongr (finCongr _)
        ((wedgeOneAlt (r + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btForm (invSmoothFormAmb φ) r (m - r) hrd S P.1)) v =
      (∑ S ∈ finR, altDomCongr (finCongr _)
        ((wedgeOneAlt (r + 1) fun i ↦ poUDerivAmb hN (S i) P.1).wedge
          (btForm (invSmoothFormAmb φ) r (m - r) hrd S P.1))) v
    rw [ContinuousAlternatingMap.sum_apply]
  · have hfac : ∑ S ∈ finR, (-1 : ℝ) ^ r * voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (extDeriv (btForm (invSmoothFormAmb φ) r (m - r) hrd S) P.1))
              (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) =
        (-1 : ℝ) ^ r * ∑ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt r fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (extDeriv (btForm (invSmoothFormAmb φ) r (m - r) hrd S) P.1))
              (v' ∘ Fin.cast (show r + ((m - r) + 1) = r + (m - r) + 1 by omega)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]; congr 1
    clear hdom_d hterm_eq hfac hterm_sm termR
    rcases r with _ | r'
    · have hterm0 : ∀ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt 0 fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (extDeriv (btForm (invSmoothFormAmb φ) 0 (m - 0) hrd S) P.1))
              (v' ∘ Fin.cast (show 0 + ((m - 0) + 1) = 0 + (m - 0) + 1 by omega)) =
          voronoiPoUCone F₀ hN (S 0) P.1 * invSmoothFormAmb φ P.1 v := fun S _ ↦ by
        congr 1
        have hw0 : wedgeOneAlt 0 (fun i ↦ poUDerivAmb hN (S i.succ) P.1) =
            ContinuousAlternatingMap.constOfIsEmpty ℝ (ArchHermSpace F₀ N) (Fin 0) (1 : ℝ) := rfl
        rw [hd_r S P.1 P.2, ContinuousAlternatingMap.wedge_def,
          ContinuousAlternatingMap.pairedWedge_apply_zero_left]
        simp only [hw0, ContinuousAlternatingMap.constOfIsEmpty_apply,
          ContinuousLinearMap.mul_apply', one_mul, altDomCongr_apply]
        congr 1
      rw [Finset.sum_congr rfl hterm0, ← Finset.sum_mul]
      have hbij : ∑ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 =
          ∑ X ∈ F, voronoiPoUCone F₀ hN X P.1 := by
        refine Finset.sum_bij (fun S _ ↦ S 0)
          (fun S hS ↦ Fintype.mem_piFinset.mp hS 0)
          (fun S₁ _ S₂ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
          (fun X hX ↦ ⟨fun _ ↦ X, Fintype.mem_piFinset.mpr fun _ ↦ hX, rfl⟩)
          fun _ _ ↦ rfl
      rw [hbij, hsum1, one_mul]; rfl
    · let finR' : Finset (Fin (r' + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ F
      have hrew : ∀ S ∈ finR, voronoiPoUCone F₀ hN (S 0) P.1 *
          ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (extDeriv (btForm (invSmoothFormAmb φ) (r' + 1) (m - (r' + 1)) hrd S) P.1))
              (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
                r' + 1 + (m - (r' + 1)) + 1 by omega)) =
          ∑ j : Fin (r' + 2), (-1 : ℝ) ^ (j : ℕ) * voronoiPoUCone F₀ hN (S 0) P.1 *
            ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
              (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
                (S ∘ j.succAbove) P.1))
                (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
                  r' + 1 + (m - (r' + 1)) + 1 by omega)) :=
              fun S _ ↦ by
        rw [hd_r S P.1 P.2]
        have hlin := map_sum (flatWedgeCLM (r' + 1) ((m - (r' + 1)) + 1)
          (wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1))
          (fun j : Fin (r' + 2) ↦ (-1 : ℝ) ^ (j : ℕ) •
            btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
              (S ∘ j.succAbove) P.1) Finset.univ
        change voronoiPoUCone F₀ hN (S 0) P.1 *
          (flatWedgeCLM (r' + 1) ((m - (r' + 1)) + 1)
            (wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1)
            (∑ j : Fin (r' + 2), (-1 : ℝ) ^ (j : ℕ) •
              btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
                (S ∘ j.succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega)) = _
        rw [hlin, ContinuousAlternatingMap.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
        change voronoiPoUCone F₀ hN (S 0) P.1 * ((-1 : ℝ) ^ (j : ℕ) *
          ((wedgeOneAlt (r' + 1) fun i ↦ poUDerivAmb hN (S i.succ) P.1).wedge
            (btForm (invSmoothFormAmb φ) r' ((m - (r' + 1)) + 1) (by omega)
              (S ∘ j.succAbove) P.1))
            (v' ∘ Fin.cast (show r' + 1 + ((m - (r' + 1)) + 1) =
              r' + 1 + (m - (r' + 1)) + 1 by omega))) = _
        ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Fin.sum_univ_succ]
      rw [Finset.sum_eq_zero (fun j _ ↦ btLayer_succ_tail_zero hN hrd φ P hsum0 v j), add_zero]
      exact btLayer_succ_head_eq hN hrd φ P hsum1 v

private theorem sum_btSign_telescope (a : ℕ → ℝ) :
    ∀ k : ℕ, ∑ p ∈ Finset.range (k + 1), btSign p * (a (p + 1) + (-1 : ℝ) ^ p * a p) =
      a 0 + btSign k * a (k + 1) := by
  intro k
  induction k with
  | zero =>
      have h0 : btSign 0 = 1 := rfl
      simp [h0]; ring
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hc := btSign_cancel k
      have hstep : btSign k * a (k + 1) + btSign (k + 1) * ((-1 : ℝ) ^ (k + 1) * a (k + 1)) =
          (btSign k + (-1 : ℝ) ^ (k + 1) * btSign (k + 1)) * a (k + 1) := by ring
      rw [hc, zero_mul] at hstep
      linarith

private theorem extDeriv_sum_gen {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    (s : Finset ι) (f : ι → E → E [⋀^Fin d]→L[ℝ] ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    extDeriv (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, extDeriv (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      ext v
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | insert a s ha ih =>
      have hfa : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have hfs : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x :=
        DifferentiableAt.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y ↦ ∑ i ∈ insert a s, f i y) = fun y ↦ f a y + ∑ i ∈ s, f i y :=
        funext fun y ↦ Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, extDeriv_fun_add hfa hfs,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem mextDeriv_btPrimitive_eq_sum (hN : 1 ≤ N) {m : ℕ}
    (φ : InvCartanForm F₀ N (m + 1)) (P : ArchPosCone F₀ N)
    (v : Fin (m + 1) → TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) P) :
    let v₀ : Fin (m + 1) → ArchHermSpace F₀ N := v
    (mextDeriv (btPrimitive hN φ) P v : ℝ) =
      ∑ p : Fin (m + 1),
        btSign p.1 * extDeriv (btLayerAmb hN φ p.1 (m - p.1) (by omega)) P.1 v₀ := by
  intro v₀
  rw [mextDeriv_opens_eq_extDeriv (ω := btPrimitive hN φ) (ω₀ := btPrimitiveAmb hN φ)
    (fun _ ↦ rfl) P]
  have hdiff_l : ∀ p : Fin (m + 1),
      DifferentiableAt ℝ (fun x ↦ btSign p.1 • btLayerAmb hN φ p.1 (m - p.1) (by omega) x) P.1 :=
    fun p ↦ DifferentiableAt.const_smul
      (((contDiffOn_btLayerAmb hN (show p.1 + (m - p.1) = m by omega) φ).contDiffAt
        ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero)
      (btSign p.1)
  have hsum := extDeriv_sum_gen Finset.univ
    (fun (p : Fin (m + 1)) x ↦ btSign p.1 • btLayerAmb hN φ p.1 (m - p.1) (by omega) x)
    P.1 (fun p _ ↦ hdiff_l p)
  have hval := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ ↦ α v₀) hsum
  rw [ContinuousAlternatingMap.sum_apply] at hval
  change extDeriv (fun x ↦ ∑ p : Fin (m + 1),
      btSign p.1 • btLayerAmb hN φ p.1 (m - p.1) (by omega) x) P.1 v₀ = _
  rw [hval]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change extDeriv (btSign p.1 • btLayerAmb hN φ p.1 (m - p.1) (by omega)) P.1 v₀ = _
  rw [extDeriv_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]

private theorem sum_extDeriv_btLayerAmb_eq (hN : 1 ≤ N) {m : ℕ}
    (φ : InvCartanForm F₀ N (m + 1)) (P : ArchPosCone F₀ N)
    (v₀ : Fin (m + 1) → ArchHermSpace F₀ N) :
    let c : (Fin (m + 2) → VoronoiFace F₀ N) → ℝ :=
      cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1))
    ∑ p : Fin (m + 1),
        btSign p.1 * extDeriv (btLayerAmb hN φ p.1 (m - p.1) (by omega)) P.1 v₀ =
      invSmoothFormAmb φ P.1 v₀ - cechFormAmb hN c P.1 v₀ := by
  intro c
  obtain ⟨V, F, hV_open, hPV, _, hvan, hsum1, hsum0⟩ := voronoiCover_locallyFinite_cone hN P
  have hvanP : ∀ x ∈ V, ∀ S : VoronoiFace F₀ N, S ∉ F →
      voronoiPoUCone F₀ hN S x = 0 ∧ poUDerivAmb hN S x = 0 :=
    fun x hx S hS ↦ ⟨(hvan x hx S hS).1, (hvan x hx S hS).2.1⟩
  rw [Finset.sum_congr rfl fun p _ ↦ by
    rw [extDeriv_btLayerAmb_eq hN (show p.1 + (m - p.1) = m by omega) φ P hV_open hPV hvanP
      (hsum1 P.1 hPV) (hsum0 P.1 hPV) v₀]]
  let aVal : ℕ → ℝ := fun k ↦ if hk : k ≤ m + 1 then btAform hN φ F P k hk v₀ else 0
  have haVal : ∀ k (hk : k ≤ m + 1), aVal k = btAform hN φ F P k hk v₀ := fun k hk ↦ by
    dsimp only [aVal]; split_ifs; rfl
  have hfin_eq : ∑ p : Fin (m + 1),
        btSign p.1 * (btAform hN φ F P (p.1 + 1) (by omega) v₀ +
          (-1 : ℝ) ^ p.1 * btAform hN φ F P p.1 (by omega) v₀) =
      ∑ p ∈ Finset.range (m + 1),
        btSign p * (aVal (p + 1) + (-1 : ℝ) ^ p * aVal p) := by
    refine Finset.sum_bij (fun p _ ↦ p.1)
      (fun p _ ↦ Finset.mem_range.mpr p.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun n hn ↦ ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
      fun p _ ↦ by rw [haVal (p.1 + 1) (by omega), haVal p.1 (by omega)]
  rw [hfin_eq, sum_btSign_telescope aVal m, haVal 0 (Nat.zero_le _), haVal (m + 1) le_rfl,
    btAform_top_eq_cechForm hN φ F P (hvanP P.1 hPV) (hsum1 P.1 hPV) (hsum0 P.1 hPV) v₀]
  have hcech_scale : btSign m * cechFormAmb hN (btConst φ) P.1 v₀ =
      - cechFormAmb hN c P.1 v₀ := by
    rw [cechFormAmb_eq_finset_sum hN (btConst φ) (hvanP P.1 hPV),
      cechFormAmb_eq_finset_sum hN c (hvanP P.1 hPV),
      ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.sum_apply,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [btConst_eq_signed_cochain hN φ S]
    have hsign := btSign_mul_triSign m
    calc btSign m * ((-1 : ℝ) ^ ((m + 1) * (m + 2) / 2) *
            c S *
            voronoiPoUCone F₀ hN (S 0) P.1 *
            wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (S i.succ) P.1) v₀)
        = (btSign m * (-1 : ℝ) ^ ((m + 1) * (m + 2) / 2)) *
            (c S *
            voronoiPoUCone F₀ hN (S 0) P.1 *
            wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (S i.succ) P.1) v₀) := by ring
      _ = -(c S *
            voronoiPoUCone F₀ hN (S 0) P.1 *
            wedgeOneAlt (m + 1) (fun i ↦ poUDerivAmb hN (S i.succ) P.1) v₀) := by rw [hsign]; ring
  rw [hcech_scale]
  change invSmoothFormAmb φ P.1 v₀ + -cechFormAmb hN c P.1 v₀ = _
  rw [sub_eq_add_neg]

/-- **Bott–Tu Homotopy Formula**:
`mextDeriv (btPrimitive hN φ) = (invSmoothForm φ).1 -
  cechForm hN (cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1)))`
(`\label{thm:br-btd-homotopy}`). -/
theorem mextDeriv_btPrimitive (hN : 1 ≤ N) {m : ℕ} (φ : InvCartanForm F₀ N (m + 1)) :
    mextDeriv (btPrimitive hN φ) =
      (invSmoothForm φ).1 -
        cechForm hN (cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1))) := by
  let c : (Fin (m + 2) → VoronoiFace F₀ N) → ℝ :=
    cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1))
  funext P; ext v
  let v₀ : Fin (m + 1) → ArchHermSpace F₀ N := v
  have h1 := mextDeriv_btPrimitive_eq_sum hN φ P v
  have h2 := sum_extDeriv_btLayerAmb_eq hN φ P v₀
  have hinv_eq : invSmoothFormAmb φ P.1 v₀ = ((invSmoothForm φ).1 P v : ℝ) :=
    (congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (m + 1)]→L[ℝ] ℝ ↦ α v₀)
      (invSmoothFormAmb_eq φ P)).symm
  rw [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  exact h1.trans (h2.trans (by rw [hinv_eq]; rfl))

/-- **Polynomial Frame Bound for `btPrimitive` on `C.fundDom` (`2 ≤ N`)**:
`‖frameEvalRough (btPrimitive hN1 φ) q‖ ≤ M * (1 + archEnv q) ^ (2 * m + 1)` on `C.fundDom`
(`\label{thm:br-btd-bound}`). -/
theorem btPrimitive_frame_bound (hN : 2 ≤ N) (C : CongCover F₀ N) {m : ℕ}
    (φ : InvCartanForm F₀ N (m + 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ q ∈ C.fundDom,
      ‖frameEvalRough (btPrimitive (by omega : 1 ≤ N) φ) q‖ ≤
        M * (1 + archEnv q) ^ (2 * m + 1) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let 𝒮 : Finset (VoronoiFace F₀ N) := (finite_voronoiFaces_fundDom hN C).toFinset
  obtain ⟨C₁, _, hC₁_pos, _, hfb⟩ := voronoiPoUCone_frame_bounds hN C
  -- Bound each layer `p : Fin (m + 1)` uniformly on `C.fundDom`
  have hlayer_bd : ∀ p : Fin (m + 1), ∃ Mp : ℝ, 0 < Mp ∧ ∀ q ∈ C.fundDom,
      ‖frameEvalRough (fun Q : ArchPosCone F₀ N ↦
        btLayerAmb hN1 φ p.1 (m - p.1) (by omega) Q.1) q‖ ≤ Mp * (1 + archEnv q) ^ (2 * m + 1) := by
    intro p
    let r := p.1
    let d := m - r
    have hrd : r + d = m := by omega
    let finS : Finset (Fin (r + 1) → VoronoiFace F₀ N) := Fintype.piFinset fun _ ↦ 𝒮
    obtain ⟨_, _, _, hbd_r⟩ := btForm_spec hN1 φ r d hrd
    choose CS hCS_pos hCS using hbd_r
    obtain ⟨Cg, hCg_pos, hCg⟩ := cartanGauge_archConeAct_pow_le (F₀ := F₀) hN1 (r + 1)
    let Csum : ℝ := 1 + ∑ S ∈ finS, CS S
    have hCsum_pos : 0 < Csum := by
      have : 0 ≤ ∑ S ∈ finS, CS S := Finset.sum_nonneg fun S _ ↦ (hCS_pos S).le
      linarith
    let Mp : ℝ := ((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Csum * Cg + 1
    have hMp_pos : 0 < Mp := by positivity
    refine ⟨Mp, hMp_pos, fun q hq ↦ ?_⟩
    let P := archConeAct q (archConeBasepoint F₀ N)
    have hnotS : ∀ S : VoronoiFace F₀ N, S ∉ 𝒮 →
        voronoiPoUCone F₀ hN1 S P.1 = 0 ∧ poUDerivAmb hN1 S P.1 = 0 := fun S hS ↦ by
      have hnotC : archHermToRyshkov F₀ N P.1 ∉ voronoiConvCover F₀ hN1 S := fun hc ↦
        hS ((Set.Finite.mem_toFinset _).mpr ⟨q, hq, voronoiConvCover_subset_star hN1 S hc⟩)
      obtain ⟨h0, h1, _⟩ := voronoiPoUCone_vanish_jet hN1 S P.2 hnotC
      exact ⟨h0, by
        change ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N)
          (F := ℝ) (ι := Fin 1) 0 (fderiv ℝ (voronoiPoUCone F₀ hN1 S) P.1) = 0
        rw [h1, map_zero]⟩
    have hdψ_norm : ∀ S : VoronoiFace F₀ N,
        ‖(poUDerivAmb hN1 S P.1).compContinuousLinearMap (archHermAct q)‖ ≤
          C₁ * (1 + archEnv q) ^ 2 := fun S ↦ by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Fin.prod_univ_one]
      change |fderiv ℝ (voronoiPoUCone F₀ hN1 S) P.1 (archHermAct q (v 0))| ≤ _
      exact (hfb q hq S (v 0) 0).1
    change ‖(btLayerAmb hN1 φ r d hrd P.1).compContinuousLinearMap (archHermAct q)‖ ≤ _
    rw [btLayerAmb_eq_finset_sum hN1 φ r d hrd hnotS,
      ← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ S ∈ finS,
        ‖(ContinuousAlternatingMap.compContinuousLinearMapCLM (archHermAct q))
          (voronoiPoUCone F₀ hN1 (S 0) P.1 •
            altDomCongr (finCongr hrd)
              ((wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).wedge
                (btForm (invSmoothFormAmb φ) r d hrd S P.1)))‖ ≤
          CS S * (((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Cg) *
            (1 + archEnv q) ^ (2 * r + 1) := fun S _ ↦ by
      rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, norm_smul,
        Real.norm_eq_abs]
      change |voronoiPoU F₀ hN1 (S 0) (archHermToRyshkov F₀ N P.1)| * _ ≤ _
      rw [abs_of_nonneg (voronoiPoU_nonneg hN1 (S 0) _)]
      have hdom_norm : ‖(altDomCongr (finCongr hrd)
            ((wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).wedge
              (btForm (invSmoothFormAmb φ) r d hrd S P.1))).compContinuousLinearMap
                (archHermAct q)‖ =
          ‖((wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
              (archHermAct q)).wedge
            ((btForm (invSmoothFormAmb φ) r d hrd S P.1).compContinuousLinearMap
              (archHermAct q))‖ := by
        have hcomm : (altDomCongr (finCongr hrd)
              ((wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).wedge
                (btForm (invSmoothFormAmb φ) r d hrd S P.1))).compContinuousLinearMap
              (archHermAct q) =
            altDomCongr (finCongr hrd)
              (((wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).wedge
                (btForm (invSmoothFormAmb φ) r d hrd S P.1)).compContinuousLinearMap
                (archHermAct q)) := by ext u; rfl
        rw [hcomm]
        change ‖altDomCongrLIE (E := ArchHermSpace F₀ N) (F := ℝ) (finCongr hrd)
            (((wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).wedge
              (btForm (invSmoothFormAmb φ) r d hrd S P.1)).compContinuousLinearMap
              (archHermAct q))‖ = _
        rw [LinearIsometryEquiv.norm_map, ContinuousAlternatingMap.wedge_compContinuousLinearMap]
      rw [hdom_norm]
      have hW_le : ‖(wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
            (archHermAct q)‖ ≤ (r.factorial : ℝ) * (C₁ * (1 + archEnv q) ^ 2) ^ r := by
        rw [wedgeOneAlt_compCLM]
        refine (norm_wedgeOneAlt_le _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        calc ∏ i : Fin r, ‖(poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap (archHermAct q)‖
            ≤ ∏ _i : Fin r, (C₁ * (1 + archEnv q) ^ 2) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hdψ_norm (S i.succ)
          _ = (C₁ * (1 + archEnv q) ^ 2) ^ r := by simp
      have hB_le : ‖(btForm (invSmoothFormAmb φ) r d hrd S P.1).compContinuousLinearMap
            (archHermAct q)‖ ≤ CS S * Cg * (1 + archEnv q) := by
        have h1 : ‖(btForm (invSmoothFormAmb φ) r d hrd S P.1).compContinuousLinearMap
              (archHermAct q)‖ ≤ cartanFormNorm (btForm (invSmoothFormAmb φ) r d hrd S) P :=
          norm_frameEvalRough_le_cartanFormNorm (btForm (invSmoothFormAmb φ) r d hrd S) q
        calc _ ≤ CS S * (cartanGauge P) ^ (r + 1) := h1.trans (hCS S P)
          _ ≤ CS S * (Cg * (1 + archEnv q)) :=
              mul_le_mul_of_nonneg_left (hCg q) (hCS_pos S).le
          _ = CS S * Cg * (1 + archEnv q) := by ring
      have hw_le := ContinuousAlternatingMap.norm_wedge_le
        ((wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
          (archHermAct q))
        ((btForm (invSmoothFormAmb φ) r d hrd S P.1).compContinuousLinearMap (archHermAct q))
      have hprod_le : ‖((wedgeOneAlt r fun i ↦
            poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
            (archHermAct q)).wedge
          ((btForm (invSmoothFormAmb φ) r d hrd S P.1).compContinuousLinearMap
            (archHermAct q))‖ ≤
          CS S * (((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Cg) *
            (1 + archEnv q) ^ (2 * r + 1) := by
        refine hw_le.trans ?_
        calc ((r + d).choose r : ℝ) *
              ‖(wedgeOneAlt r fun i ↦ poUDerivAmb hN1 (S i.succ) P.1).compContinuousLinearMap
                (archHermAct q)‖ *
              ‖(btForm (invSmoothFormAmb φ) r d hrd S P.1).compContinuousLinearMap
                (archHermAct q)‖
            ≤ ((r + d).choose r : ℝ) * ((r.factorial : ℝ) * (C₁ * (1 + archEnv q) ^ 2) ^ r) *
                (CS S * Cg * (1 + archEnv q)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW_le (Nat.cast_nonneg _)) hB_le
                (norm_nonneg _) (by positivity)
          _ = CS S * (((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Cg) *
                (1 + archEnv q) ^ (2 * r + 1) := by
              rw [mul_pow, ← pow_mul, pow_succ]; ring
      exact (mul_le_of_le_one_left (norm_nonneg _) (voronoiPoU_le_one hN1 (S 0) _)).trans hprod_le
    have hpow_mono : (1 + archEnv q) ^ (2 * r + 1) ≤ (1 + archEnv q) ^ (2 * m + 1) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (archEnv_nonneg q)) (by omega)
    calc ∑ S ∈ finS, _
        ≤ ∑ S ∈ finS, CS S * (((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Cg) *
            (1 + archEnv q) ^ (2 * r + 1) := Finset.sum_le_sum hterm_le
      _ = (∑ S ∈ finS, CS S) * (((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Cg) *
            (1 + archEnv q) ^ (2 * r + 1) := by simp only [← Finset.sum_mul]
      _ ≤ Mp * (1 + archEnv q) ^ (2 * m + 1) := by
          have hcoef : (∑ S ∈ finS, CS S) *
              (((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Cg) ≤
              Mp := by
            have hfac : 0 ≤ ((r + d).choose r : ℝ) * (r.factorial : ℝ) * C₁ ^ r * Cg := by
              positivity
            have hstep := mul_le_mul_of_nonneg_right
              (show ∑ S ∈ finS, CS S ≤ Csum by dsimp only [Csum]; linarith) hfac
            dsimp only [Mp]; linarith
          exact mul_le_mul hcoef hpow_mono
            (pow_nonneg (add_nonneg zero_le_one (archEnv_nonneg q)) _) hMp_pos.le
  choose Mp hMp_pos hMp using hlayer_bd
  refine ⟨∑ p : Fin (m + 1), |btSign p.1| * Mp p + 1, by
    have : 0 ≤ ∑ p : Fin (m + 1), |btSign p.1| * Mp p :=
      Finset.sum_nonneg fun p _ ↦ mul_nonneg (abs_nonneg _) (hMp_pos p).le
    linarith, fun q hq ↦ ?_⟩
  change ‖(btPrimitiveAmb hN1 φ (archConeAct q (archConeBasepoint F₀ N)).1).compContinuousLinearMap
      (archHermAct q)‖ ≤ _
  unfold btPrimitiveAmb
  rw [← ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p : Fin (m + 1),
          ‖(ContinuousAlternatingMap.compContinuousLinearMapCLM (archHermAct q))
            (btSign p.1 • btLayerAmb hN1 φ p.1 (m - p.1) (by omega)
              (archConeAct q (archConeBasepoint F₀ N)).1)‖
      ≤ ∑ p : Fin (m + 1), |btSign p.1| * (Mp p * (1 + archEnv q) ^ (2 * m + 1)) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply, norm_smul,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMp p q hq) (abs_nonneg _)
    _ = (∑ p : Fin (m + 1), |btSign p.1| * Mp p) * (1 + archEnv q) ^ (2 * m + 1) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (∑ p : Fin (m + 1), |btSign p.1| * Mp p + 1) * (1 + archEnv q) ^ (2 * m + 1) :=
        mul_le_mul_of_nonneg_right (by linarith)
          (pow_nonneg (add_nonneg zero_le_one (archEnv_nonneg q)) _)

private theorem mextDeriv_add_opens {k : ℕ}
    (ω₁ ω₂ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ k)
    (h₁ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 ω₁)
    (h₂ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 ω₂) :
    mextDeriv (ω₁ + ω₂) = mextDeriv ω₁ + mextDeriv ω₂ := by
  obtain ⟨f₁, hf₁_cd, hf₁_eq⟩ := h₁.exists_contDiffOn_opens
  obtain ⟨f₂, hf₂_cd, hf₂_eq⟩ := h₂.exists_contDiffOn_opens
  funext P; ext v
  let v₀ : Fin (k + 1) → ArchHermSpace F₀ N := v
  have h1 := mextDeriv_opens_eq_extDeriv (ω := ω₁) (ω₀ := f₁) hf₁_eq P
  have h2 := mextDeriv_opens_eq_extDeriv (ω := ω₂) (ω₀ := f₂) hf₂_eq P
  have h12 := mextDeriv_opens_eq_extDeriv (ω := ω₁ + ω₂) (ω₀ := f₁ + f₂)
    (fun Q ↦ by
      ext u
      let u₀ : Fin k → ArchHermSpace F₀ N := u
      have haddL : (ω₁ + ω₂) Q u = ω₁ Q u + ω₂ Q u := by
        rw [Pi.add_apply, ContinuousAlternatingMap.add_apply]
      have haddR : (f₁ + f₂) Q.1 u₀ = f₁ Q.1 u₀ + f₂ Q.1 u₀ := by
        rw [Pi.add_apply, ContinuousAlternatingMap.add_apply]
      change ((ω₁ + ω₂) Q u : ℝ) = (f₁ + f₂) Q.1 u₀
      rw [haddL, haddR, hf₁_eq Q, hf₂_eq Q]; rfl) P
  have hd₁ : DifferentiableAt ℝ f₁ P.1 :=
    (hf₁_cd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero
  have hd₂ : DifferentiableAt ℝ f₂ P.1 :=
    (hf₂_cd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds P.2)).differentiableAt one_ne_zero
  have h1v : (mextDeriv ω₁ P v : ℝ) = extDeriv f₁ P.1 v₀ :=
    congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (k + 1)]→L[ℝ] ℝ ↦ α v₀) h1
  have h2v : (mextDeriv ω₂ P v : ℝ) = extDeriv f₂ P.1 v₀ :=
    congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (k + 1)]→L[ℝ] ℝ ↦ α v₀) h2
  have h12v : (mextDeriv (ω₁ + ω₂) P v : ℝ) = extDeriv (f₁ + f₂) P.1 v₀ :=
    congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (k + 1)]→L[ℝ] ℝ ↦ α v₀) h12
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  change (mextDeriv (ω₁ + ω₂) P v : ℝ) = (mextDeriv ω₁ P v : ℝ) + (mextDeriv ω₂ P v : ℝ)
  rw [h12v, h1v, h2v, extDeriv_add hd₁ hd₂, ContinuousAlternatingMap.add_apply]

private theorem mextDeriv_add_cancel {k : ℕ}
    {ω₁ ω₂ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ k}
    {α β : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (k + 1)}
    (h₁ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 ω₁)
    (h₂ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 ω₂)
    (hd₁ : mextDeriv ω₁ = α - β) (hd₂ : mextDeriv ω₂ = β) :
    mextDeriv (ω₁ + ω₂) = α := by
  have hadd := mextDeriv_add_opens ω₁ ω₂ h₁ h₂
  funext P; ext v
  have h1 := congrArg (fun η : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ (k + 1) ↦
    η P v) (hadd.trans (congrArg₂ (· + ·) hd₁ hd₂))
  exact h1.trans (by
    rw [Pi.add_apply, Pi.sub_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.sub_apply, sub_add_cancel])

/-- **Polynomial-Growth Invariant Primitive Criterion (Injectivity Direction)**:
for `2 ≤ N`, `C : CongCover F₀ N`, and `φ : InvCartanForm F₀ N (m + 1)`, if
`cochainOfRoughFormCong (invSmoothForm φ).1 = inhomogeneousCochains.d _ m b`, then
`invSmoothForm φ` admits a `C^1` `congElem F₀ N`-invariant primitive `θ` on `ArchPosCone F₀ N`
satisfying `‖frameEvalRough θ q‖ ≤ M * (1 + archEnv q) ^ (2 * m + 1)` on `C.fundDom`
(`\label{thm:br-btd-main}`). -/
theorem exists_l2_primitive_of_borel_zero (hN : 2 ≤ N) (C : CongCover F₀ N) {m : ℕ}
    (φ : InvCartanForm F₀ N (m + 1)) (b : (Fin m → congElem F₀ N) → ℝ)
    (hb : cochainOfRoughFormCong (invSmoothForm φ).1 =
      inhomogeneousCochains.d (Rep.trivial ℝ (congElem F₀ N) ℝ) m b) :
    ∃ θ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ m,
      IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 θ ∧
      (∀ γ : congElem F₀ N,
        TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
          (archConeAct (archEmbed F₀ N γ.1.1)) θ = θ) ∧
      mextDeriv θ = (invSmoothForm φ).1 ∧
      ∃ M : ℝ, 0 < M ∧ ∀ q ∈ C.fundDom,
        ‖frameEvalRough θ q‖ ≤ M * (1 + archEnv q) ^ (2 * m + 1) := by
  have hN1 : 1 ≤ N := by omega
  let a : (Fin (m + 1) → VoronoiFace F₀ N) → ℝ := cechPullback (toHomog b)
  let θ₁ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ m := btPrimitive hN1 φ
  let θ₂ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ m := cechForm hN1 a
  let θ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ m := θ₁ + θ₂
  have hsm₁ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 θ₁ := isSmoothForm_btPrimitive hN1 φ
  have hsm₂ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 θ₂ := isSmoothForm_cechForm hN1 a
  have hinv₁ : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) θ₁ = θ₁ := mpullback_btPrimitive hN1 φ
  have hinv₂ : ∀ γ : congElem F₀ N,
      TauCeti.mpullback 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N)
        (archConeAct (archEmbed F₀ N γ.1.1)) θ₂ = θ₂ :=
    mpullback_cechForm hN1 fun γ S ↦ by
      change toHomog b (fun i ↦ faceOrbitProj (congProdIncl F₀ N γ • S i)) =
        toHomog b (fun i ↦ faceOrbitProj (S i))
      simp_rw [faceOrbitProj_smul hN1]
      exact toHomog_inv b γ _
  have hd_eq : mextDeriv θ = (invSmoothForm φ).1 := by
    have hco : cechDiff a =
        cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1)) := by
      dsimp only [a]; rw [cechDiff_cechPullback, ← toHomog_d, ← hb]
    exact mextDeriv_add_cancel hsm₁ hsm₂ (mextDeriv_btPrimitive hN1 φ)
      ((mextDeriv_cechForm hN1 a).trans (congrArg (cechForm hN1) hco))
  obtain ⟨M₁, hM₁_pos, hbd₁⟩ := btPrimitive_frame_bound hN C φ
  obtain ⟨M₂, _, hM₂_pos, _, hbd₂⟩ := cechForm_frame_bounds hN C a
  refine ⟨θ, hsm₁.add hsm₂, fun γ ↦ ?_, hd_eq, M₁ + M₂, add_pos hM₁_pos hM₂_pos, fun q hq ↦ ?_⟩
  · ext P v; simp only [θ, Pi.add_apply, TauCeti.mpullback_add, hinv₁ γ, hinv₂ γ]
  · have hadd : frameEvalRough θ q = frameEvalRough θ₁ q + frameEvalRough θ₂ q := by
      ext v; rfl
    rw [hadd]
    have hpow : (1 + archEnv q) ^ (2 * m) ≤ (1 + archEnv q) ^ (2 * m + 1) :=
      pow_le_pow_right₀ (le_add_of_nonneg_right (archEnv_nonneg q)) (by omega)
    calc ‖frameEvalRough θ₁ q + frameEvalRough θ₂ q‖
        ≤ ‖frameEvalRough θ₁ q‖ + ‖frameEvalRough θ₂ q‖ := norm_add_le _ _
      _ ≤ M₁ * (1 + archEnv q) ^ (2 * m + 1) + M₂ * (1 + archEnv q) ^ (2 * m) :=
          add_le_add (hbd₁ q hq) (hbd₂ q hq).1
      _ ≤ M₁ * (1 + archEnv q) ^ (2 * m + 1) + M₂ * (1 + archEnv q) ^ (2 * m + 1) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow hM₂_pos.le)
      _ = (M₁ + M₂) * (1 + archEnv q) ^ (2 * m + 1) := by ring

end BottTuPrimitive

/-! ### 4. Ground Realization over `ℚ` at Rank `12` -/

/-- Ground witness over `ℚ` at rank `12` exercising `btPrimitive`, `isSmoothForm_btPrimitive`,
`mextDeriv_btPrimitive`, and `btPrimitive_frame_bound` (`\label{prop:br-btd-ground}`). -/
theorem ground_bott_tu_descent (φ : InvCartanForm ℚ 12 2) :
    let hN : (1 : ℕ) ≤ 12 := by omega
    IsSmoothForm 𝓘(ℝ, ArchHermSpace ℚ 12) 1 (btPrimitive hN φ) ∧
      mextDeriv (btPrimitive hN φ) =
        (invSmoothForm φ).1 -
          cechForm hN (cechPullback (toHomog (cochainOfRoughFormCong (invSmoothForm φ).1))) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ q ∈ (congCover ℚ (by omega)).fundDom,
        ‖frameEvalRough (btPrimitive hN φ) q‖ ≤ M * (1 + archEnv q) ^ 3 := by
  intro hN
  exact ⟨isSmoothForm_btPrimitive hN φ, mextDeriv_btPrimitive hN φ,
    btPrimitive_frame_bound (by omega) (congCover ℚ (by omega)) φ⟩

end PaperLib.Algebra.KTheory.BorelRegulator.BottTuDescent

end
