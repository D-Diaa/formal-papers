/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFiberCohom
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBsuBetti
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
public import TauCeti.Topology.Homotopy.SerreFibration.Exact

import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
import all PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBsuBetti
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.Topology.Homotopy.HomotopyGroup.Product
import TauCeti.Topology.Homotopy.MappingPath.Exact
import TauCeti.Topology.Homotopy.MappingPath.PathFibration

/-!
# True Adams Homotopy Equalizer `E(q, r)`, Strict Commuting `ψ^q`, and Betti Bounds

Constructs the true homotopy equalizer
`adamsEqSpace q hq r := {(x, γ) : complexBU × C(I, complexBU) // γ 0 = (ψ^q)^r x ∧ γ 1 = x}`
(`q ≥ 2`, `r ≥ 1`, ZERO generalized Eilenberg–MacLane substitution), together with its universal
cover `adamsEqCover q hq r := (adamsEqSpace q hq r)⟨1⟩`:

1. **General Homotopy Equalizer Fibration (`HomotopyEqualizer φ`)**:
   - Proves `(ev_0, ev_1) : C(I, X) → X × X` is a Hurewicz fibration via an explicit three-piece
     path lifting function (`evBothLiftingFunction`), hence `homotopyEqualizerProj φ` is a
     Hurewicz/Serre fibration with fiber homeomorphic to `Ω X x₀`.
   - Proves the exact difference boundary formula
     `∂_{hoeq(φ)}(a) = ∂_P(φ_*(a) · a⁻¹)` on `π_{n+2}(X, x₀) → π_{n+1}(Ω X, refl x₀)`.
2. **True `adamsEqSpace q hq r` and Strict Commuting `adamsEqPsi q hq r`**:
   - Defines `adamsEqPsi q hq r : (x, γ) ↦ (adamsPsi q hq x, (adamsPsi q hq) ∘ γ)`.
   - Computes exact homotopy groups: `π_{2m}(adamsEqSpace) = 0`,
     `π_{2m-1}(adamsEqSpace) ≃* Multiplicative (ZMod ((q^r)^m - 1))` (finite, order `(q^r)^m - 1`),
     and proves `(adamsEqPsi q hq r)_*(g) = g ^ (q ^ m)` on `π_{2m-1}` for all `m ≥ 1`.
3. **Universal Cover `adamsEqCover q hq r`, Torsion, Mod-`p` Acyclicity, and Betti Bounds**:
   - Lifts `adamsEqPsi` to `adamsEqCoverPsi` with `(adamsEqCoverPsi)_*(g) = g ^ (q ^ m)` (`m ≥ 2`).
   - Proves positive-degree integral homology torsion, mod-`p` (`p ∣ q`) acyclicity, and sharp
     Serre Betti upper bounds `dim_K H_n(adamsEqSpace; K) ≤ adamsFiberBetti n` and
     `dim_K H_n(adamsEqCover; K) ≤ adamsFiberCoverBetti n`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set Topology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsFiberCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPsiMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsPureMap
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBsuBetti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.LoopBuBetti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SerreTorsionTower
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
open scoped BigOperators Topology Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqualizerSpace

/-! ### 1. General Homotopy Equalizer Fibration and Boundary Difference Formula -/

section GeneralEqualizer

variable {X : TopCat.{0}}

/-- Two-endpoint evaluation map `(ev_0, ev_1) : C(I, X) → X × X` (`\label{def:sct-aes-evboth}`). -/
def evBoth (X : TopCat.{0}) : C(C(I, X), X × X) :=
  ⟨fun γ ↦ (γ 0, γ 1), (continuous_eval_const 0).prodMk (continuous_eval_const 1)⟩

private def threePiecePath (δ₁ γ δ₂ : C(I, X)) (s u : I) : X :=
  if (1 + 2 * (s : ℝ)) * u ≤ s then
    IccExtend zero_le_one δ₁ (s - (1 + 2 * (s : ℝ)) * u)
  else if (1 + 2 * (s : ℝ)) * u ≤ s + 1 then
    IccExtend zero_le_one γ ((1 + 2 * (s : ℝ)) * u - s)
  else
    IccExtend zero_le_one δ₂ ((1 + 2 * (s : ℝ)) * u - s - 1)

private lemma continuous_threePiecePath {Y : Type*} [TopologicalSpace Y]
    {δ₁ γ δ₂ : Y → C(I, X)} (hδ₁ : Continuous δ₁) (hγ : Continuous γ) (hδ₂ : Continuous δ₂)
    (h0 : ∀ y, δ₁ y 0 = γ y 0) (h1 : ∀ y, γ y 1 = δ₂ y 0) {s u : Y → I}
    (hs : Continuous s) (hu : Continuous u) :
    Continuous fun y ↦ threePiecePath (δ₁ y) (γ y) (δ₂ y) (s y) (u y) := by
  have hδ₁' : Continuous fun q : Y × I ↦ δ₁ q.1 q.2 := by fun_prop
  have hγ' : Continuous fun q : Y × I ↦ γ q.1 q.2 := by fun_prop
  have hδ₂' : Continuous fun q : Y × I ↦ δ₂ q.1 q.2 := by fun_prop
  refine Continuous.if_le (Continuous.IccExtend hδ₁' (by fun_prop)) ?_
    (by fun_prop) (by fun_prop) fun y hy ↦ ?_
  · refine Continuous.if_le (Continuous.IccExtend hγ' (by fun_prop))
      (Continuous.IccExtend hδ₂' (by fun_prop)) (by fun_prop) (by fun_prop) fun y hy ↦ ?_
    have hEq1 : (1 + 2 * (s y : ℝ)) * (u y : ℝ) - (s y : ℝ) = 1 := by linarith
    rw [hEq1, sub_self, IccExtend_right, IccExtend_left]
    exact h1 y
  · have hle : (1 + 2 * (s y : ℝ)) * (u y : ℝ) ≤ (s y : ℝ) + 1 := by linarith
    rw [ite_eq_left hle, hy, sub_self, IccExtend_left, IccExtend_left]
    exact h0 y

private lemma threePiecePath_zero_left {δ₁ γ δ₂ : C(I, X)} (h0 : δ₁ 0 = γ 0) (u : I) :
    threePiecePath δ₁ γ δ₂ 0 u = γ u := by
  dsimp only [threePiecePath]
  simp only [Set.Icc.coe_zero, mul_zero, add_zero, one_mul, sub_zero, zero_add]
  by_cases hu : (u : ℝ) ≤ 0
  · have hu0 : u = 0 := Subtype.ext (le_antisymm hu u.2.1)
    rw [ite_eq_left hu, hu0]
    simp only [Set.Icc.coe_zero, sub_self, IccExtend_left]
    exact h0
  · rw [ite_eq_right hu, ite_eq_left u.2.2, IccExtend_of_mem zero_le_one γ u.2]

private lemma threePiecePath_zero_right (δ₁ γ δ₂ : C(I, X)) (s : I) :
    threePiecePath δ₁ γ δ₂ s 0 = δ₁ s := by
  dsimp only [threePiecePath]
  simp only [Set.Icc.coe_zero, mul_zero, sub_zero]
  rw [ite_eq_left s.2.1, IccExtend_of_mem zero_le_one δ₁ s.2]

private lemma threePiecePath_one_right {δ₁ γ δ₂ : C(I, X)} (h1 : γ 1 = δ₂ 0) (s : I) :
    threePiecePath δ₁ γ δ₂ s 1 = δ₂ s := by
  dsimp only [threePiecePath]
  simp only [Set.Icc.coe_one, mul_one]
  have hnot1 : ¬ (1 + 2 * (s : ℝ) ≤ (s : ℝ)) := by linarith [s.2.1]
  rw [ite_eq_right hnot1]
  by_cases hs : (s : ℝ) = 0
  · have hs0 : s = 0 := Subtype.ext hs
    subst hs0
    simp only [Set.Icc.coe_zero, mul_zero, add_zero, zero_add, le_refl, ↓reduceIte, sub_zero,
      IccExtend_right]
    exact h1
  · have hnot2 : ¬ (1 + 2 * (s : ℝ) ≤ (s : ℝ) + 1) := by
      have := s.2.1; exact not_le.mpr (by linarith [lt_of_le_of_ne this (Ne.symm hs)])
    rw [ite_eq_right hnot2]
    have hEq : 1 + 2 * (s : ℝ) - (s : ℝ) - 1 = (s : ℝ) := by ring
    rw [hEq, IccExtend_of_mem zero_le_one δ₂ s.2]

/-- Explicit Hurewicz lifting function for `(ev_0, ev_1) : C(I, X) → X × X`
(`\label{thm:sct-aes-evboth-fib}`). -/
def evBothLiftingFunction (X : TopCat.{0}) : LiftingFunction (evBoth X) where
  toContinuousMap := ContinuousMap.curry
    { toFun := fun q ↦
        ⟨threePiecePath (ContinuousMap.fst.comp q.1.val.2) q.1.val.1
            (ContinuousMap.snd.comp q.1.val.2) q.2,
          continuous_threePiecePath continuous_const continuous_const continuous_const
            (fun _ ↦ congrArg Prod.fst q.1.property)
            (fun _ ↦ (congrArg Prod.snd q.1.property).symm)
            continuous_const continuous_id⟩
      continuous_toFun := by
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_threePiecePath
          ((ContinuousMap.continuous_postcomp ContinuousMap.fst).comp
            (continuous_subtype_val.snd.comp (continuous_fst.comp continuous_fst)))
          (continuous_subtype_val.fst.comp (continuous_fst.comp continuous_fst))
          ((ContinuousMap.continuous_postcomp ContinuousMap.snd).comp
            (continuous_subtype_val.snd.comp (continuous_fst.comp continuous_fst)))
          (fun q : (MappingPathSpace (evBoth X) × I) × I ↦ congrArg Prod.fst q.1.1.property)
          (fun q : (MappingPathSpace (evBoth X) × I) × I ↦ (congrArg Prod.snd q.1.1.property).symm)
          (continuous_snd.comp continuous_fst) continuous_snd }
  apply_zero' x := ContinuousMap.ext fun u ↦
    threePiecePath_zero_left (congrArg Prod.fst x.property) u
  comp_apply' x := ContinuousMap.ext fun s ↦ Prod.ext
    (threePiecePath_zero_right _ _ _ s)
    (threePiecePath_one_right (congrArg Prod.snd x.property).symm s)

/-- `(ev_0, ev_1) : C(I, X) → X × X` is a Hurewicz fibration (`\label{thm:sct-aes-evboth-fib}`). -/
theorem isHurewiczFibration_evBoth (X : TopCat.{0}) : IsHurewiczFibration.{0} (evBoth X) :=
  (evBothLiftingFunction X).isHurewiczFibration

/-- General homotopy equalizer `hoeq(φ, id) = {(x, γ) ∈ X × C(I, X) | γ 0 = φ x ∧ γ 1 = x}`
(`\label{def:sct-aes-hoeq}`). -/
@[ext]
structure HomotopyEqualizer (φ : X ⟶ X) : Type where
  /-- Base point `x ∈ X`. -/
  pt : X
  /-- Path `γ ∈ C(I, X)` connecting `φ pt` to `pt`. -/
  path : C(I, X)
  /-- Source endpoint condition `γ 0 = φ pt`. -/
  source : path 0 = φ pt
  /-- Target endpoint condition `γ 1 = pt`. -/
  target : path 1 = pt

/-- Subspace topology on `HomotopyEqualizer φ` induced from `X × C(I, X)`. -/
instance instTopologicalSpaceHomotopyEqualizer (φ : X ⟶ X) :
    TopologicalSpace (HomotopyEqualizer φ) :=
  TopologicalSpace.induced (fun p ↦ (p.pt, p.path)) inferInstance

/-- `HomotopyEqualizer φ` is Hausdorff whenever `X` is Hausdorff. -/
instance instT2SpaceHomotopyEqualizer [T2Space X] (φ : X ⟶ X) :
    T2Space (HomotopyEqualizer φ) :=
  T2Space.of_injective_continuous
    (f := fun p : HomotopyEqualizer φ ↦ (p.pt, p.path))
    (fun _ _ h ↦ HomotopyEqualizer.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    (continuous_induced_dom (f := fun p : HomotopyEqualizer φ ↦ (p.pt, p.path)))

/-- Continuity of the basepoint projection `HomotopyEqualizer φ → X`. -/
@[fun_prop] theorem continuous_homotopyEqualizer_pt (φ : X ⟶ X) :
    Continuous (fun p : HomotopyEqualizer φ ↦ p.pt) :=
  continuous_fst.comp (continuous_induced_dom (f := fun p : HomotopyEqualizer φ ↦ (p.pt, p.path)))

/-- Continuity of the path projection `HomotopyEqualizer φ → C(I, X)`. -/
@[fun_prop] theorem continuous_homotopyEqualizer_path (φ : X ⟶ X) :
    Continuous (fun p : HomotopyEqualizer φ ↦ p.path) :=
  continuous_snd.comp (continuous_induced_dom (f := fun p : HomotopyEqualizer φ ↦ (p.pt, p.path)))

/-- Continuity criterion for maps into `HomotopyEqualizer φ`. -/
theorem continuous_homotopyEqualizer_mk {Y : Type*} [TopologicalSpace Y] {φ : X ⟶ X}
    {pt : Y → X} {path : Y → C(I, X)}
    (hs : ∀ y, path y 0 = φ (pt y)) (ht : ∀ y, path y 1 = pt y)
    (hpt : Continuous pt) (hpath : Continuous path) :
    Continuous (fun y ↦ (⟨pt y, path y, hs y, ht y⟩ : HomotopyEqualizer φ)) :=
  (continuous_induced_rng (f := fun p : HomotopyEqualizer φ ↦ (p.pt, p.path))).2
    (hpt.prodMk hpath)

/-- Projection `HomotopyEqualizer φ ⟶ X` (`(x, γ) ↦ x`) (`\label{def:sct-aes-hoeq}`). -/
@[expose] def homotopyEqualizerProj (φ : X ⟶ X) : TopCat.of (HomotopyEqualizer φ) ⟶ X :=
  TopCat.ofHom ⟨fun p ↦ p.pt, continuous_homotopyEqualizer_pt φ⟩

/-- `homotopyEqualizerProj φ` is a Hurewicz fibration (`\label{thm:sct-aes-hoeq-fib}`). -/
theorem isHurewiczFibration_homotopyEqualizerProj (φ : X ⟶ X) :
    IsHurewiczFibration.{0} (homotopyEqualizerProj φ) := by
  let g : C(X, X × X) := ⟨fun x ↦ (φ x, x), φ.hom.continuous.prodMk continuous_id⟩
  let pb := { q : X × C(I, X) // g q.1 = evBoth X q.2 }
  let e : HomotopyEqualizer φ ≃ₜ pb :=
    { toFun := fun p ↦ ⟨(p.pt, p.path), Prod.ext p.source.symm p.target.symm⟩
      invFun := fun q ↦ ⟨q.val.1, q.val.2, (congrArg Prod.fst q.property).symm,
        (congrArg Prod.snd q.property).symm⟩
      left_inv := fun _ ↦ HomotopyEqualizer.ext rfl rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        ((continuous_homotopyEqualizer_pt φ).prodMk
          (continuous_homotopyEqualizer_path φ)).subtype_mk _
      continuous_invFun := continuous_homotopyEqualizer_mk _ _
        continuous_subtype_val.fst continuous_subtype_val.snd }
  have hpb : IsHurewiczFibration.{0} (fun q : pb ↦ q.val.1) :=
    (isHurewiczFibration_evBoth X).pullback g
  exact hpb.comp_homeomorph e

/-- `homotopyEqualizerProj φ` is a Serre fibration (`\label{thm:sct-aes-hoeq-fib}`). -/
theorem serreFibrations_homotopyEqualizerProj (φ : X ⟶ X) :
    TauCeti.TopCat.serreFibrations (homotopyEqualizerProj φ) :=
  (isHurewiczFibration_homotopyEqualizerProj φ).mem_serreFibrations

/-- Canonical basepoint `(x₀, const x₀)` of `HomotopyEqualizer φ` when `φ x₀ = x₀`
(`\label{def:sct-aes-hoeq}`). -/
@[expose] def homotopyEqualizerBasepoint (φ : X ⟶ X) {x₀ : X} (hφ : φ x₀ = x₀) :
    (homotopyEqualizerProj φ).fiber x₀ :=
  ⟨⟨x₀, ContinuousMap.const I x₀, hφ.symm, rfl⟩, rfl⟩

/-- The fiber of `homotopyEqualizerProj φ` over `x₀` is homeomorphic to `Ω X x₀`
(`\label{thm:sct-aes-hoeq-fib}`). -/
def homotopyEqualizerFiberHomeomorph (φ : X ⟶ X) {x₀ : X} (hφ : φ x₀ = x₀) :
    (homotopyEqualizerProj φ).fiber x₀ ≃ₜ Ω X x₀ where
  toFun p := ⟨p.1.path, p.1.source.trans ((congrArg φ p.2).trans hφ),
    p.1.target.trans p.2⟩
  invFun γ := ⟨⟨x₀, γ.toContinuousMap, γ.source.trans hφ.symm, γ.target⟩, rfl⟩
  left_inv p := Subtype.ext <| HomotopyEqualizer.ext p.2.symm (ContinuousMap.ext fun _ ↦ rfl)
  right_inv _ := Path.ext rfl
  continuous_toFun :=
    continuous_induced_rng.2 ((continuous_homotopyEqualizer_path φ).comp continuous_subtype_val)
  continuous_invFun :=
    (continuous_homotopyEqualizer_mk _ _ continuous_const continuous_induced_dom).subtype_mk _

/-- Induced strict map `HomotopyEqualizer φ₁ ⟶ HomotopyEqualizer φ₂` from a strictly commuting
square `ψ ∘ φ₁ = φ₂ ∘ ψ` (`\label{def:sct-aes-hoeq-map}`). -/
@[expose] def homotopyEqualizerMap {X₁ X₂ : TopCat.{0}} {φ₁ : X₁ ⟶ X₁} {φ₂ : X₂ ⟶ X₂}
    (ψ : X₁ ⟶ X₂) (hcomm : φ₁ ≫ ψ = ψ ≫ φ₂) :
    TopCat.of (HomotopyEqualizer φ₁) ⟶ TopCat.of (HomotopyEqualizer φ₂) :=
  TopCat.ofHom ⟨fun p ↦ ⟨ψ p.pt, ψ.hom.comp p.path,
      (congrArg ψ p.source).trans (ConcreteCategory.congr_hom hcomm p.pt),
      congrArg ψ p.target⟩,
    continuous_homotopyEqualizer_mk _ _
      (ψ.hom.continuous.comp (continuous_homotopyEqualizer_pt φ₁))
      ((ContinuousMap.continuous_postcomp ψ.hom).comp (continuous_homotopyEqualizer_path φ₁))⟩

/-- **Exact Boundary Difference Formula** for `HomotopyEqualizer φ`: for any finite nonempty `N`
(so `π_{n+2}` with `n ≥ 0`), there is a multiplicative isomorphism
`e : HomotopyGroup (Option N) X x₀ ≃* HomotopyGroup N ((homotopyEqualizerProj φ).fiber x₀) e₀`
such that `fibrationBoundary (serreFibrations_homotopyEqualizerProj φ) e₀ a = e (φ_*(a) * a⁻¹)`
(`\label{thm:sct-aes-boundary-diff}`). -/
theorem exists_fibrationBoundary_homotopyEqualizer (φ : X ⟶ X) {x₀ : X} (hφ : φ x₀ = x₀)
    (N : Type*) [Finite N] [DecidableEq N] [Nonempty N] :
    ∃ e : HomotopyGroup (Option N) X x₀ ≃*
        HomotopyGroup N ((homotopyEqualizerProj φ).fiber x₀)
          (homotopyEqualizerBasepoint φ hφ),
      ∀ a : HomotopyGroup (Option N) X x₀,
        TauCeti.TopCat.fibrationBoundary (serreFibrations_homotopyEqualizerProj φ)
            (homotopyEqualizerBasepoint φ hφ) a =
          e (HomotopyGroup.map (N := Option N) φ.hom hφ a * a⁻¹) := by
  let pE := homotopyEqualizerProj φ
  let hpE := serreFibrations_homotopyEqualizerProj φ
  let e₀ := homotopyEqualizerBasepoint φ hφ
  let pEv : TopCat.of C(I, X) ⟶ TopCat.of (X × X) := TopCat.ofHom (evBoth X)
  have hpEv : TauCeti.TopCat.serreFibrations pEv :=
    (isHurewiczFibration_evBoth X).mem_serreFibrations
  let eEv : pEv.fiber (x₀, x₀) := ⟨ContinuousMap.const I x₀, rfl⟩
  let pP : TopCat.of (MappingPathFiber (ContinuousMap.id X) x₀) ⟶ X :=
    TopCat.Hom.homotopyFiberProj (𝟙 X) x₀
  have hpP : TauCeti.TopCat.serreFibrations pP :=
    TopCat.Hom.serreFibrations_homotopyFiberProj (𝟙 X) x₀
  let eP : pP.fiber x₀ := TopCat.Hom.homotopyFiberBasepoint (𝟙 X) x₀
  -- Square 1: `HomotopyEqualizer φ → C(I, X)` over `(φ, id) : X → X × X`.
  let toEv : TopCat.of (HomotopyEqualizer φ) ⟶ TopCat.of C(I, X) :=
    TopCat.ofHom ⟨fun p ↦ p.path, continuous_homotopyEqualizer_path φ⟩
  let gDiag : X ⟶ TopCat.of (X × X) :=
    TopCat.ofHom ⟨fun x ↦ (φ x, x), φ.hom.continuous.prodMk continuous_id⟩
  have hSq1 : CommSq toEv pE pEv gDiag :=
    ⟨TopCat.hom_ext <| ContinuousMap.ext fun p ↦ Prod.ext p.source p.target⟩
  -- Square 2: `MappingPathFiber id x₀ → C(I, X)` over `x ↦ (x, x₀)`.
  let fromP : TopCat.of (MappingPathFiber (ContinuousMap.id X) x₀) ⟶ TopCat.of C(I, X) :=
    TopCat.ofHom ⟨fun p ↦ p.val.2, continuous_subtype_val.snd⟩
  let ι₁ : X ⟶ TopCat.of (X × X) :=
    TopCat.ofHom ⟨fun x ↦ (x, x₀), continuous_id.prodMk continuous_const⟩
  have hSq2 : CommSq fromP pP pEv ι₁ :=
    ⟨TopCat.hom_ext <| ContinuousMap.ext fun p ↦ Prod.ext
      (p.property.1.trans (TopCat.Hom.homotopyFiberProj_apply (𝟙 X) x₀ p).symm) p.property.2⟩
  -- Homeomorphisms on fibers to `pEv.fiber (x₀, x₀)`.
  let fibE : pE.fiber x₀ ≃ₜ pEv.fiber (x₀, x₀) :=
    { toFun := fun p ↦ ⟨p.1.path, Prod.ext (p.1.source.trans ((congrArg φ p.2).trans hφ))
        (p.1.target.trans p.2)⟩
      invFun := fun γ ↦ ⟨⟨x₀, γ.1, (congrArg Prod.fst γ.2).trans hφ.symm,
        congrArg Prod.snd γ.2⟩, rfl⟩
      left_inv := fun p ↦ Subtype.ext <| HomotopyEqualizer.ext p.2.symm rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun :=
        ((continuous_homotopyEqualizer_path φ).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (continuous_homotopyEqualizer_mk _ _ continuous_const continuous_subtype_val).subtype_mk _ }
  let fibP : pP.fiber x₀ ≃ₜ pEv.fiber (x₀, x₀) :=
    { toFun := fun p ↦ ⟨p.1.val.2, Prod.ext
        (p.1.property.1.trans ((TopCat.Hom.homotopyFiberProj_apply (𝟙 X) x₀ p.1).symm.trans p.2))
        p.1.property.2⟩
      invFun := fun γ ↦ ⟨⟨(x₀, γ.1), congrArg Prod.fst γ.2, congrArg Prod.snd γ.2⟩,
        TopCat.Hom.homotopyFiberProj_apply (𝟙 X) x₀ _⟩
      left_inv := fun p ↦ Subtype.ext <| Subtype.ext <| Prod.ext
        ((TopCat.Hom.homotopyFiberProj_apply (𝟙 X) x₀ p.1).symm.trans p.2).symm rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := (continuous_subtype_val.snd.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _ }
  have hfibE0 : fibE e₀ = eEv := Subtype.ext rfl
  have hfibP0 : fibP eP = eEv := Subtype.ext <|
    congrArg Prod.snd (TopCat.Hom.homotopyFiberBasepoint_val (𝟙 X) x₀)
  let μE := HomotopyGroup.homeomorphMulEquivOfEq (N := N) fibE hfibE0
  let μP := HomotopyGroup.homeomorphMulEquivOfEq (N := N) fibP hfibP0
  -- Boundary map `∂_P` of the contractible fixed-end path space is a `MulEquiv`.
  obtain ⟨heP⟩ := ContractibleSpace.hequiv_unit (MappingPathFiber (ContinuousMap.id X) x₀)
  have hSubP_N : Subsingleton
      (HomotopyGroup N (TopCat.of (MappingPathFiber (ContinuousMap.id X) x₀)) eP.1) :=
    (HomotopyGroup.equivOfHomotopyEquiv (N := N) heP eP.1).subsingleton
  have hSubP_ON : Subsingleton (HomotopyGroup (Option N)
      (TopCat.of (MappingPathFiber (ContinuousMap.id X) x₀)) eP.1) :=
    (HomotopyGroup.equivOfHomotopyEquiv (N := Option N) heP eP.1).subsingleton
  have hBijP : Function.Bijective (TauCeti.TopCat.fibrationBoundaryHom hpP (N := N) eP) := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro a ha
      rw [TauCeti.TopCat.coe_fibrationBoundaryHom, ← HomotopyGroup.mk_const_eq_one] at ha
      rw [← HomotopyGroup.mk_const_eq_one]
      exact (TauCeti.TopCat.fibrationBoundary_eq_const_iff_of_subsingleton hpP (e := eP)).mp ha
    · intro b
      obtain ⟨a, ha⟩ :=
        TauCeti.TopCat.surjective_fibrationBoundary_of_subsingleton hpP (N := N) (e := eP) b
      exact ⟨a, (congrFun (TauCeti.TopCat.coe_fibrationBoundaryHom hpP eP) a).trans ha⟩
  let eP_mul : HomotopyGroup (Option N) X x₀ ≃* HomotopyGroup N (pP.fiber x₀) eP :=
    MulEquiv.ofBijective (TauCeti.TopCat.fibrationBoundaryHom hpP (N := N) eP) hBijP
  let eFinal : HomotopyGroup (Option N) X x₀ ≃* HomotopyGroup N (pE.fiber x₀) e₀ :=
    (eP_mul.trans μP).trans μE.symm
  refine ⟨eFinal, fun a ↦ ?_⟩
  -- Compare `∂_{pE}(a)` and `∂_{pP}(φ_*(a) * a⁻¹)` inside `π_N(pEv.fiber (x₀, x₀))`.
  apply μE.injective
  have hgDiag0 : gDiag x₀ = (x₀, x₀) := Prod.ext hφ rfl
  have hι₁0 : ι₁ x₀ = (x₀, x₀) := rfl
  -- Naturality on Square 1: `μE (∂_{pE} a) = ∂_{pEv} (gDiag_* a)`.
  have hNat1 : μE (TauCeti.TopCat.fibrationBoundary hpE e₀ a) =
      TauCeti.TopCat.fibrationBoundary hpEv eEv
        (HomotopyGroup.map (N := Option N) gDiag.hom hgDiag0 a) := by
    have hGen : ∀ (y : TopCat.of (X × X)) (hy : gDiag x₀ = y) (ey : pEv.fiber y)
        (fm : pE.fiber x₀ ⟶ pEv.fiber y) (_ : ∀ p : pE.fiber x₀, (fm p).1 = toEv p.1)
        (hfmb : fm e₀ = ey),
        HomotopyGroup.map (N := N) fm.hom hfmb (TauCeti.TopCat.fibrationBoundary hpE e₀ a) =
          TauCeti.TopCat.fibrationBoundary hpEv ey
            (HomotopyGroup.map (N := Option N) gDiag.hom hy a) := by
      rintro _ rfl ey fm hfm hfmb
      have hEq : fm = hSq1.fiberMap x₀ := TopCat.hom_ext <| ContinuousMap.ext fun p ↦ Subtype.ext
        ((hfm p).trans (CommSq.fiberMap_apply_coe hSq1 x₀ p).symm)
      subst hEq; subst hfmb
      exact (TauCeti.TopCat.fibrationBoundary_map hSq1 hpE hpEv a).symm
    exact hGen (x₀, x₀) hgDiag0 eEv (TopCat.ofHom ⟨fibE, fibE.continuous⟩) (fun _ ↦ rfl) hfibE0
  -- Naturality on Square 2: `μP (∂_{pP} c) = ∂_{pEv} (ι₁_* c)`.
  have hNat2 (c : HomotopyGroup (Option N) X x₀) :
      μP (TauCeti.TopCat.fibrationBoundary hpP eP c) =
        TauCeti.TopCat.fibrationBoundary hpEv eEv
          (HomotopyGroup.map (N := Option N) ι₁.hom hι₁0 c) := by
    have hGen : ∀ (y : TopCat.of (X × X)) (hy : ι₁ x₀ = y) (ey : pEv.fiber y)
        (fm : pP.fiber x₀ ⟶ pEv.fiber y) (_ : ∀ p : pP.fiber x₀, (fm p).1 = fromP p.1)
        (hfmb : fm eP = ey),
        HomotopyGroup.map (N := N) fm.hom hfmb (TauCeti.TopCat.fibrationBoundary hpP eP c) =
          TauCeti.TopCat.fibrationBoundary hpEv ey
            (HomotopyGroup.map (N := Option N) ι₁.hom hy c) := by
      rintro _ rfl ey fm hfm hfmb
      have hEq : fm = hSq2.fiberMap x₀ := TopCat.hom_ext <| ContinuousMap.ext fun p ↦ Subtype.ext
        ((hfm p).trans (CommSq.fiberMap_apply_coe hSq2 x₀ p).symm)
      subst hEq; subst hfmb
      exact (TauCeti.TopCat.fibrationBoundary_map hSq2 hpP hpEv c).symm
    exact hGen (x₀, x₀) hι₁0 eEv (TopCat.ofHom ⟨fibP, fibP.continuous⟩) (fun _ ↦ rfl) hfibP0
  -- Diagonal `Δ : X → X × X` lifts through `const : X → C(I, X)`, so `∂_{pEv} (Δ_* a) = 1`.
  let constP : X ⟶ TopCat.of C(I, X) :=
    TopCat.ofHom ⟨fun x ↦ ContinuousMap.const I x, ContinuousMap.continuous_const'⟩
  let Δ : X ⟶ TopCat.of (X × X) :=
    TopCat.ofHom ⟨fun x ↦ (x, x), continuous_id.prodMk continuous_id⟩
  have hDiagLift : constP ≫ pEv = Δ := TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl
  have hKillDiag : TauCeti.TopCat.fibrationBoundaryHom hpEv (N := N) eEv
      (HomotopyGroup.map (N := Option N) Δ.hom rfl a) = 1 := by
    rw [TauCeti.TopCat.coe_fibrationBoundaryHom, ← HomotopyGroup.mk_const_eq_one]
    refine (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hpEv
      (e := eEv)).mp ?_
    refine ⟨HomotopyGroup.map (N := Option N) constP.hom rfl a, ?_⟩
    rw [HomotopyGroup.map_comp_apply]
    exact HomotopyGroup.map_congr (congrArg TopCat.Hom.hom hDiagLift) _ _ a
  -- Split `gDiag_* a = ι₁_* (φ_* a * a⁻¹) * Δ_* a` inside `π_{Option N}(X × X) ≃ π(X) × π(X)`.
  let prodEq := HomotopyGroup.prodMulEquiv (N := Option N) (X := X) (Y := X) (x := x₀) (y := x₀)
  have hProdSplit : HomotopyGroup.map (N := Option N) gDiag.hom hgDiag0 a =
      HomotopyGroup.map (N := Option N) ι₁.hom hι₁0
          (HomotopyGroup.map (N := Option N) φ.hom hφ a * a⁻¹) *
        HomotopyGroup.map (N := Option N) Δ.hom rfl a := by
    apply prodEq.injective
    rw [map_mul]
    have hFst : ∀ {f : C(X, X × X)} (hf : f x₀ = (x₀, x₀)) (b : HomotopyGroup (Option N) X x₀),
        (prodEq (HomotopyGroup.map (N := Option N) f hf b)).1 =
          HomotopyGroup.map (N := Option N) (ContinuousMap.fst.comp f)
            (by simp [hf] : (ContinuousMap.fst.comp f) x₀ = x₀) b := by
      intro f hf b
      rw [HomotopyGroup.prodMulEquiv_apply, HomotopyGroup.prodEquiv_apply]
      exact HomotopyGroup.map_comp_apply ContinuousMap.fst rfl f hf b
    have hSnd : ∀ {f : C(X, X × X)} (hf : f x₀ = (x₀, x₀)) (b : HomotopyGroup (Option N) X x₀),
        (prodEq (HomotopyGroup.map (N := Option N) f hf b)).2 =
          HomotopyGroup.map (N := Option N) (ContinuousMap.snd.comp f)
            (by simp [hf] : (ContinuousMap.snd.comp f) x₀ = x₀) b := by
      intro f hf b
      rw [HomotopyGroup.prodMulEquiv_apply, HomotopyGroup.prodEquiv_apply]
      exact HomotopyGroup.map_comp_apply ContinuousMap.snd rfl f hf b
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_mul, hFst, hFst, hFst]
      have h1 : ∀ h0, HomotopyGroup.map (N := Option N) (ContinuousMap.fst.comp gDiag.hom) h0 a =
          HomotopyGroup.map (N := Option N) φ.hom hφ a := fun h0 ↦
        HomotopyGroup.map_congr (f₁ := ContinuousMap.fst.comp gDiag.hom) (f₂ := φ.hom) rfl h0 hφ a
      have h2 : ∀ h0, HomotopyGroup.map (N := Option N) (ContinuousMap.fst.comp ι₁.hom) h0
            (HomotopyGroup.map (N := Option N) φ.hom hφ a * a⁻¹) =
          HomotopyGroup.map (N := Option N) φ.hom hφ a * a⁻¹ := fun h0 ↦
        (HomotopyGroup.map_congr (f₁ := ContinuousMap.fst.comp ι₁.hom)
          (f₂ := ContinuousMap.id X) rfl h0 rfl _).trans (HomotopyGroup.map_id_apply _)
      have h3 : ∀ h0, HomotopyGroup.map (N := Option N) (ContinuousMap.fst.comp Δ.hom) h0 a = a :=
        fun h0 ↦
        (HomotopyGroup.map_congr (f₁ := ContinuousMap.fst.comp Δ.hom)
          (f₂ := ContinuousMap.id X) rfl h0 rfl a).trans (HomotopyGroup.map_id_apply a)
      rw [h1, h2, h3, inv_mul_cancel_right]
    · rw [Prod.snd_mul, hSnd, hSnd, hSnd]
      have h1 : ∀ h0, HomotopyGroup.map (N := Option N) (ContinuousMap.snd.comp gDiag.hom) h0 a =
          a := fun h0 ↦
        (HomotopyGroup.map_congr (f₁ := ContinuousMap.snd.comp gDiag.hom)
          (f₂ := ContinuousMap.id X) rfl h0 rfl a).trans (HomotopyGroup.map_id_apply a)
      have h2 : ∀ (h0 : (ContinuousMap.snd.comp ι₁.hom) x₀ = x₀),
          HomotopyGroup.map (N := Option N) (ContinuousMap.snd.comp ι₁.hom) h0
            (HomotopyGroup.map (N := Option N) φ.hom hφ a * a⁻¹) = 1 := fun h0 ↦
        ((HomotopyGroup.map_congr (f₁ := ContinuousMap.snd.comp ι₁.hom)
          (f₂ := ContinuousMap.const X x₀) rfl h0 rfl _).trans
          (HomotopyGroup.map_continuousMap_const_apply x₀ rfl _)).trans
          HomotopyGroup.mk_const_eq_one
      have h3 : ∀ h0, HomotopyGroup.map (N := Option N) (ContinuousMap.snd.comp Δ.hom) h0 a = a :=
        fun h0 ↦
        (HomotopyGroup.map_congr (f₁ := ContinuousMap.snd.comp Δ.hom)
          (f₂ := ContinuousMap.id X) rfl h0 rfl a).trans (HomotopyGroup.map_id_apply a)
      rw [h1, h2, h3, one_mul]
  rw [hNat1, hProdSplit, ← TauCeti.TopCat.coe_fibrationBoundaryHom hpEv (N := N) eEv, map_mul,
    hKillDiag, mul_one, TauCeti.TopCat.coe_fibrationBoundaryHom, ← hNat2]
  simp only [eFinal, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, eP_mul,
    MulEquiv.ofBijective_apply]
  exact congrArg μP (congrFun (TauCeti.TopCat.coe_fibrationBoundaryHom hpP eP) _).symm

end GeneralEqualizer

/-! ### 2. True Adams Equalizer `adamsEqSpace q hq r` and Strict Commuting `adamsEqPsi` -/

section AdamsEqualizer

/-- **True Adams Homotopy Equalizer** `E(q, r) := hoeq((ψ^q)^r, id : complexBU → complexBU)`
(`q ≥ 2`, `r ≥ 1`, ZERO generalized Eilenberg–MacLane substitution)
(`\label{def:sct-aes-space}`). -/
@[expose] def adamsEqSpace (q : ℕ) (hq : 2 ≤ q) (r : ℕ) : TopCat.{0} :=
  TopCat.of (HomotopyEqualizer (adamsPsiIter q (by omega) r))

/-- Canonical basepoint `(complexBUBase, const complexBUBase)` of `adamsEqSpace q hq r`
(`\label{def:sct-aes-space}`). -/
@[expose] def adamsEqBase (q : ℕ) (hq : 2 ≤ q) (r : ℕ) : adamsEqSpace q hq r :=
  (homotopyEqualizerBasepoint (adamsPsiIter q (by omega) r) (adamsPsiIter_base q (by omega) r)).1

/-- Hurewicz/Serre fibration projection `adamsEqSpace q hq r ⟶ complexBU`
(`\label{def:sct-aes-space}`). -/
@[expose] def adamsEqProj (q : ℕ) (hq : 2 ≤ q) (r : ℕ) : adamsEqSpace q hq r ⟶ complexBU :=
  homotopyEqualizerProj (adamsPsiIter q (by omega) r)

/-- Basepoint compatibility of `adamsEqProj` (`\label{def:sct-aes-space}`). -/
@[simp] theorem adamsEqProj_base (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqProj q hq r (adamsEqBase q hq r) = complexBUBase := by rfl

/-- `adamsEqProj q hq r` is a Hurewicz fibration (`\label{thm:sct-aes-fib}`). -/
theorem isHurewiczFibration_adamsEqProj (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    IsHurewiczFibration.{0} (adamsEqProj q hq r) :=
  isHurewiczFibration_homotopyEqualizerProj _

/-- `adamsEqProj q hq r` is a Serre fibration (`\label{thm:sct-aes-fib}`). -/
theorem serreFibrations_adamsEqProj (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    TauCeti.TopCat.serreFibrations (adamsEqProj q hq r) :=
  serreFibrations_homotopyEqualizerProj _

/-- Fiber of `adamsEqProj q hq r` over `complexBUBase` is homeomorphic to `Ω complexBU`
(`\label{thm:sct-aes-fib}`). -/
def adamsEqFiberHomeomorph (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    (adamsEqProj q hq r).fiber complexBUBase ≃ₜ Ω complexBU complexBUBase :=
  homotopyEqualizerFiberHomeomorph (adamsPsiIter q (by omega) r) (adamsPsiIter_base q (by omega) r)

/-- Strict commuting Frobenius/Adams endomorphism `adamsEqPsi q hq r : (x, γ) ↦ (ψ^q x, ψ^q ∘ γ)`
on `adamsEqSpace q hq r` (`\label{def:sct-aes-psi}`). -/
@[expose] def adamsEqPsi (q : ℕ) (hq : 2 ≤ q) (r : ℕ) : adamsEqSpace q hq r ⟶ adamsEqSpace q hq r :=
  homotopyEqualizerMap (adamsPsi q (by omega)) (adamsPsiIter_comm q (by omega) r).symm

/-- `adamsEqPsi q hq r` strictly preserves `adamsEqBase q hq r` (`\label{thm:sct-aes-psi}`). -/
@[simp] theorem adamsEqPsi_base (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqPsi q hq r (adamsEqBase q hq r) = adamsEqBase q hq r :=
  HomotopyEqualizer.ext (adamsPsi_base q (by omega)) <|
    ContinuousMap.ext fun _ ↦ adamsPsi_base q (by omega)

/-- `adamsEqPsi` commutes strictly with `adamsEqProj` over `adamsPsi`
(`\label{thm:sct-aes-psi}`). -/
theorem adamsEqPsi_comp_proj (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqPsi q hq r ≫ adamsEqProj q hq r = adamsEqProj q hq r ≫ adamsPsi q (by omega) :=
  TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl

/-- `adamsEqSpace q hq r` is Hausdorff (`\label{thm:sct-aes-fib}`). -/
instance instT2SpaceAdamsEqSpace (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    T2Space (adamsEqSpace q hq r) := by
  have _ : T2Space C(I, complexBU) := ⟨fun f g hfg ↦ by
    obtain ⟨t, ht⟩ : ∃ t : I, f t ≠ g t := by
      by_contra hall; push Not at hall; exact hfg (ContinuousMap.ext hall)
    obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation ht
    exact ⟨(fun h : C(I, complexBU) ↦ h t) ⁻¹' U, (fun h : C(I, complexBU) ↦ h t) ⁻¹' V,
      hUo.preimage (continuous_eval_const t),
      hVo.preimage (continuous_eval_const t), hfU, hgV, hUV.preimage _⟩⟩
  change T2Space (HomotopyEqualizer (adamsPsiIter q (by omega) r))
  infer_instance

/-- `adamsEqSpace q hq r` is path-connected (`\label{thm:sct-aes-fib}`). -/
instance instPathConnectedSpaceAdamsEqSpace (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    PathConnectedSpace (adamsEqSpace q hq r) := by
  have _ : SimplyConnectedSpace complexBU := simplyConnectedSpace_complexBU
  have _ : PathConnectedSpace (Ω complexBU complexBUBase) :=
    pathConnectedSpace_loopSpace_of_simplyConnected complexBUBase
  have _ : PathConnectedSpace ((adamsEqProj q hq r).fiber complexBUBase) :=
    (adamsEqFiberHomeomorph q hq r).symm.surjective.pathConnectedSpace
      (adamsEqFiberHomeomorph q hq r).symm.continuous
  exact pathConnectedSpace_total_of_serreFibrations (serreFibrations_adamsEqProj q hq r)
    complexBUBase

/-- **Unconditional Exact Homotopy Groups and `adamsEqPsi` Power Action on `adamsEqSpace q hq r`**:
for all `q ≥ 2`, `r ≥ 1`, and `k : ℕ` (setting `m := k + 1`):
1. `π_{2k+2}(adamsEqSpace q hq r) = 0`;
2. `π_{2k+1}(adamsEqSpace q hq r) ≃* Multiplicative (ZMod ((q ^ r) ^ (k + 1) - 1))`, finite of
   exact order `(q ^ r) ^ (k + 1) - 1`;
3. `(adamsEqPsi q hq r)_* g = g ^ (q ^ (k + 1))` for every `g ∈ π_{2k+1}(adamsEqSpace q hq r)`
(`\label{thm:sct-aes-pi}`). -/
theorem adamsEqSpace_homotopyGroups (q : ℕ) (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Subsingleton (π_ (2 * k + 2) (adamsEqSpace q hq r) (adamsEqBase q hq r)) ∧
      Nonempty (π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r) ≃*
        Multiplicative (ZMod ((q ^ r) ^ (k + 1) - 1))) ∧
      Finite (π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r)) ∧
      Nat.card (π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r)) =
        (q ^ r) ^ (k + 1) - 1 ∧
      ∀ g : π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r),
        HomotopyGroup.map (N := Fin (2 * k + 1)) (adamsEqPsi q hq r).hom
            (adamsEqPsi_base q hq r) g = g ^ (q ^ (k + 1)) := by
  have hQ : 2 ≤ q ^ r := le_trans hq (Nat.le_self_pow (by omega) q)
  have hQpow : 2 ≤ (q ^ r) ^ (k + 1) := le_trans hQ (Nat.le_self_pow (by omega) (q ^ r))
  let p := adamsEqProj q hq r
  let hp := serreFibrations_adamsEqProj q hq r
  let e₀ : p.fiber complexBUBase :=
    homotopyEqualizerBasepoint (adamsPsiIter q (by omega) r) (adamsPsiIter_base q (by omega) r)
  -- Part 1: `π_{2k+2}(E) = 0`.
  have hEven : Subsingleton (π_ (2 * k + 2) (adamsEqSpace q hq r) (adamsEqBase q hq r)) := by
    have hEvenFib : Subsingleton (π_ (2 * k + 2) (p.fiber complexBUBase) e₀) := by
      let eF := HomotopyGroup.homeomorphEquivOfEq (N := Fin (2 * k + 2))
        (x := e₀) (y := Path.refl complexBUBase)
        (adamsEqFiberHomeomorph q hq r) (Path.ext rfl)
      let eL := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBU) (x := complexBUBase)
        (2 * k + 1)
      have _ : Subsingleton (π_ (2 * k + 3) complexBU complexBUBase) :=
        subsingleton_homotopyGroup_odd_complexBU (k + 1)
      have _ : Subsingleton (π_ (2 * k + 2) (Ω complexBU complexBUBase)
          (Path.refl complexBUBase)) := eL.toEquiv.subsingleton
      exact eF.subsingleton
    -- Injectivity of `p_*` on `π_{2k+2}`, plus injectivity of `∂` on `π_{2k+2}(BU)`.
    have hProjInj : Function.Injective
        (HomotopyGroup.map (N := Fin (2 * k + 2)) p.hom rfl) :=
      TauCeti.TopCat.injective_homotopyGroupMap_of_subsingleton hp (e := e₀)
    have _ : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨eB, heB⟩ := exists_fibrationBoundary_homotopyEqualizer
      (adamsPsiIter q (by omega) r) (adamsPsiIter_base q (by omega) r) (Fin (2 * k + 1))
    have hB_inj : Function.Injective (TauCeti.TopCat.fibrationBoundary hp (N := Fin (2 * k + 1))
        e₀) := by
      intro a b hab
      change TauCeti.TopCat.fibrationBoundary (serreFibrations_homotopyEqualizerProj _)
          (homotopyEqualizerBasepoint _ _) a =
        TauCeti.TopCat.fibrationBoundary (serreFibrations_homotopyEqualizerProj _)
          (homotopyEqualizerBasepoint _ _) b at hab
      rw [heB a, heB b] at hab
      have hEq := eB.injective hab
      let eIdx := HomotopyGroup.congrMulEquiv (finSuccEquiv (2 * k + 1)).symm
        (X := complexBU) (x := complexBUBase)
      have hAct (x : HomotopyGroup (Option (Fin (2 * k + 1))) complexBU complexBUBase) :
          complexBUPiEquiv k (eIdx (HomotopyGroup.map (N := Option (Fin (2 * k + 1)))
              (adamsPsiIter q (by omega) r).hom (adamsPsiIter_base q (by omega) r) x)) =
            Multiplicative.ofAdd ((((q ^ r : ℕ) : ℤ) ^ (k + 1)) *
              Multiplicative.toAdd (complexBUPiEquiv k (eIdx x))) := by
        have hcomm : eIdx (HomotopyGroup.map (N := Option (Fin (2 * k + 1)))
            (adamsPsiIter q (by omega) r).hom (adamsPsiIter_base q (by omega) r) x) =
          HomotopyGroup.map (N := Fin (2 * k + 2)) (adamsPsiIter q (by omega) r).hom
            (adamsPsiIter_base q (by omega) r) (eIdx x) := by
          rw [HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.congrMulEquiv_apply]
          exact (HomotopyGroup.map_congrEquiv _ _ _ _).symm
        rw [hcomm]
        exact complexBUPiEquiv_adamsPsiIter (by omega) r k (eIdx x)
      apply eIdx.injective
      apply (complexBUPiEquiv k).injective
      apply Multiplicative.toAdd.injective
      have hM := congrArg (fun z ↦ Multiplicative.toAdd (complexBUPiEquiv k (eIdx z))) hEq
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv, hAct, toAdd_ofAdd] at hM
      have hne : (((q ^ r : ℕ) : ℤ) ^ (k + 1) - 1) ≠ 0 := by
        have h2 : (2 : ℤ) ≤ ((q ^ r : ℕ) : ℤ) ^ (k + 1) := by exact_mod_cast hQpow
        omega
      have hsub : (((q ^ r : ℕ) : ℤ) ^ (k + 1) - 1) *
          (Multiplicative.toAdd (complexBUPiEquiv k (eIdx a)) -
            Multiplicative.toAdd (complexBUPiEquiv k (eIdx b))) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hne)
    refine ⟨fun x y ↦ hProjInj ?_⟩
    let eIdx := HomotopyGroup.congrEquiv (finSuccEquiv (2 * k + 1))
      (X := complexBU) (x := complexBUBase)
    have hx : TauCeti.TopCat.fibrationBoundary hp (N := Fin (2 * k + 1)) e₀
        (eIdx (HomotopyGroup.map (N := Fin (2 * k + 2)) p.hom rfl x)) = ⟦GenLoop.const⟧ := by
      refine (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp
        (e := e₀)).mp ⟨HomotopyGroup.congrEquiv (finSuccEquiv (2 * k + 1)) x, ?_⟩
      exact HomotopyGroup.map_congrEquiv _ _ _ _
    have hy : TauCeti.TopCat.fibrationBoundary hp (N := Fin (2 * k + 1)) e₀
        (eIdx (HomotopyGroup.map (N := Fin (2 * k + 2)) p.hom rfl y)) = ⟦GenLoop.const⟧ := by
      refine (TauCeti.TopCat.mem_range_homotopyGroupMap_iff_fibrationBoundary_eq hp
        (e := e₀)).mp ⟨HomotopyGroup.congrEquiv (finSuccEquiv (2 * k + 1)) y, ?_⟩
      exact HomotopyGroup.map_congrEquiv _ _ _ _
    exact eIdx.injective (hB_inj (hx.trans hy.symm))
  -- Part 2 & 3: `π_{2k+1}(E)` via `π_{2k+2}(BU) --∂--> π_{2k+1}(F) --ι_*--> π_{2k+1}(E) → 0`.
  have _ : Nonempty (Fin (2 * k + 1)) := ⟨⟨0, by omega⟩⟩
  have hOddBU : Subsingleton (π_ (2 * k + 1) complexBU complexBUBase) :=
    subsingleton_homotopyGroup_odd_complexBU k
  have hIota0 : (p.fiberι complexBUBase) e₀ = adamsEqBase q hq r :=
    TopCat.Hom.fiberι_apply p complexBUBase e₀
  let ιHom : π_ (2 * k + 1) (p.fiber complexBUBase) e₀ →*
      π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r) :=
    HomotopyGroup.mapHom (N := Fin (2 * k + 1)) (p.fiberι complexBUBase).hom hIota0
  have hιSurj : Function.Surjective ιHom := fun g ↦
    (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hp (e := e₀)).mpr (hOddBU.elim _ _)
  obtain ⟨eB, heB⟩ := exists_fibrationBoundary_homotopyEqualizer
    (adamsPsiIter q (by omega) r) (adamsPsiIter_base q (by omega) r) (Fin (2 * k + 1))
  let eIdx : HomotopyGroup (Option (Fin (2 * k + 1))) complexBU complexBUBase ≃*
      π_ (2 * k + 2) complexBU complexBUBase :=
    HomotopyGroup.congrMulEquiv (finSuccEquiv (2 * k + 1)).symm
      (X := complexBU) (x := complexBUBase)
  let eZ : π_ (2 * k + 1) (p.fiber complexBUBase) e₀ ≃* Multiplicative ℤ :=
    (eB.symm.trans eIdx).trans (complexBUPiEquiv k)
  let N_ord : ℕ := (q ^ r) ^ (k + 1) - 1
  have hN_cast : (N_ord : ℤ) = ((q ^ r : ℕ) : ℤ) ^ (k + 1) - 1 := by
    have h1 : 1 ≤ (q ^ r) ^ (k + 1) := by omega
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  let quotHom : Multiplicative ℤ →* Multiplicative (ZMod N_ord) :=
    AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod N_ord))
  have hQuotSurj : Function.Surjective quotHom := fun z ↦ by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    exact ⟨Multiplicative.ofAdd n, by
      apply Multiplicative.toAdd.injective; simpa [quotHom] using hn⟩
  have hKerEq : ιHom.ker = (quotHom.comp eZ.toMonoidHom).ker := by
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    have hIff : ιHom x = 1 ↔ x ∈ Set.range (TauCeti.TopCat.fibrationBoundary hp (e := e₀)) := by
      have h1 : ιHom x = 1 ↔
          HomotopyGroup.map (N := Fin (2 * k + 1)) (p.fiberι complexBUBase).hom
            (TopCat.Hom.fiberι_apply p complexBUBase e₀) x =
          (⟦GenLoop.const⟧ : HomotopyGroup (Fin (2 * k + 1)) (adamsEqSpace q hq r) e₀.1) := by
        rw [HomotopyGroup.mk_const_eq_one]; rfl
      exact h1.trans (TauCeti.TopCat.mem_range_fibrationBoundary_iff hp (e := e₀)).symm
    have hBdry (a : HomotopyGroup (Option (Fin (2 * k + 1))) complexBU complexBUBase) :
        TauCeti.TopCat.fibrationBoundary hp e₀ a =
          eB (HomotopyGroup.map (N := Option (Fin (2 * k + 1)))
            (adamsPsiIter q (by omega) r).hom (adamsPsiIter_base q (by omega) r) a * a⁻¹) :=
      heB a
    have hcomm (a : HomotopyGroup (Option (Fin (2 * k + 1))) complexBU complexBUBase) :
        eIdx (HomotopyGroup.map (N := Option (Fin (2 * k + 1)))
          (adamsPsiIter q (by omega) r).hom (adamsPsiIter_base q (by omega) r) a) =
        HomotopyGroup.map (N := Fin (2 * k + 2)) (adamsPsiIter q (by omega) r).hom
          (adamsPsiIter_base q (by omega) r) (eIdx a) := by
      rw [HomotopyGroup.congrMulEquiv_apply, HomotopyGroup.congrMulEquiv_apply]
      exact (HomotopyGroup.map_congrEquiv _ _ _ _).symm
    have heZ_eB (z : HomotopyGroup (Option (Fin (2 * k + 1))) complexBU complexBUBase) :
        eZ (eB z) = complexBUPiEquiv k (eIdx z) :=
      congrArg (fun w ↦ complexBUPiEquiv k (eIdx w)) (eB.symm_apply_apply z)
    rw [hIff]
    constructor
    · rintro ⟨a, rfl⟩
      rw [hBdry a]
      have heZ : Multiplicative.toAdd (eZ (eB (HomotopyGroup.map (N := Option (Fin (2 * k + 1)))
          (adamsPsiIter q (by omega) r).hom (adamsPsiIter_base q (by omega) r) a * a⁻¹))) =
        (N_ord : ℤ) * Multiplicative.toAdd (complexBUPiEquiv k (eIdx a)) := by
        rw [heZ_eB, map_mul, map_inv, hcomm, map_mul, map_inv, toAdd_mul, toAdd_inv,
          complexBUPiEquiv_adamsPsiIter (by omega) r k, toAdd_ofAdd, hN_cast]
        ring
      apply Multiplicative.toAdd.injective
      change ((Multiplicative.toAdd (eZ _) : ℤ) : ZMod N_ord) = 0
      rw [heZ, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    · intro h0
      have hz : ((Multiplicative.toAdd (eZ x) : ℤ) : ZMod N_ord) = 0 := by
        simpa [quotHom] using congrArg Multiplicative.toAdd h0
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N_ord).mp hz
      let a : HomotopyGroup (Option (Fin (2 * k + 1))) complexBU complexBUBase :=
        eIdx.symm ((complexBUPiEquiv k).symm (Multiplicative.ofAdd c))
      refine ⟨a, ?_⟩
      apply eZ.injective
      apply Multiplicative.toAdd.injective
      rw [hBdry a, heZ_eB, map_mul, map_inv, hcomm, map_mul, map_inv, toAdd_mul, toAdd_inv,
        complexBUPiEquiv_adamsPsiIter (by omega) r k, toAdd_ofAdd]
      have ha : complexBUPiEquiv k (eIdx a) = Multiplicative.ofAdd c := by
        simp only [a, MulEquiv.apply_symm_apply]
      rw [ha, toAdd_ofAdd, hc, hN_cast]
      ring
  let eQuot1 : (π_ (2 * k + 1) (p.fiber complexBUBase) e₀ ⧸ ιHom.ker) ≃*
      π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r) :=
    QuotientGroup.quotientKerEquivOfSurjective ιHom hιSurj
  let eQuot2 : (π_ (2 * k + 1) (p.fiber complexBUBase) e₀ ⧸ (quotHom.comp eZ.toMonoidHom).ker) ≃*
      Multiplicative (ZMod N_ord) :=
    QuotientGroup.quotientKerEquivOfSurjective (quotHom.comp eZ.toMonoidHom)
      (hQuotSurj.comp eZ.surjective)
  let eMul : π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r) ≃*
      Multiplicative (ZMod N_ord) :=
    eQuot1.symm.trans ((QuotientGroup.quotientMulEquivOfEq hKerEq).trans eQuot2)
  have _ : NeZero N_ord := ⟨by omega⟩
  have hFin : Finite (π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r)) :=
    Finite.of_equiv _ eMul.symm.toEquiv
  have hCard : Nat.card (π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r)) = N_ord := by
    rw [Nat.card_congr eMul.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  -- Part 4: `adamsEqPsi` acts as `g ↦ g ^ (q ^ (k + 1))` on `π_{2k+1}(adamsEqSpace)`.
  have hPsiAct : ∀ g : π_ (2 * k + 1) (adamsEqSpace q hq r) (adamsEqBase q hq r),
      HomotopyGroup.map (N := Fin (2 * k + 1)) (adamsEqPsi q hq r).hom
          (adamsEqPsi_base q hq r) g = g ^ (q ^ (k + 1)) := by
    -- Compute the induced map of `adamsEqPsi` on the fiber `p.fiber complexBUBase ≃ₜ Ω complexBU`.
    have hfFibMem (x : p.fiber complexBUBase) :
        adamsEqPsi q hq r x.1 ∈ p ⁻¹' {complexBUBase} := by
      change adamsEqProj q hq r (adamsEqPsi q hq r x.1) = complexBUBase
      rw [← ConcreteCategory.comp_apply, adamsEqPsi_comp_proj]
      exact (congrArg (adamsPsi q (by omega)) x.2).trans (adamsPsi_base q (by omega))
    let fFib : p.fiber complexBUBase ⟶ p.fiber complexBUBase :=
      TopCat.ofHom ⟨fun x ↦ ⟨adamsEqPsi q hq r x.1, hfFibMem x⟩,
        ((adamsEqPsi q hq r).hom.continuous.comp continuous_subtype_val).subtype_mk hfFibMem⟩
    have hfFib0 : fFib e₀ = e₀ := Subtype.ext (adamsEqPsi_base q hq r)
    have hCommIota : (adamsEqPsi q hq r).hom.comp (p.fiberι complexBUBase).hom =
        (p.fiberι complexBUBase).hom.comp fFib.hom :=
      ContinuousMap.ext fun x ↦ by
        change adamsEqPsi q hq r ((p.fiberι complexBUBase) x) = (p.fiberι complexBUBase) (fFib x)
        rw [TopCat.Hom.fiberι_apply, TopCat.Hom.fiberι_apply]; rfl
    -- On `Ω complexBU`, `fFib` conjugates under `adamsEqFiberHomeomorph` to `loopMap (adamsPsi q)`.
    let hFib := adamsEqFiberHomeomorph q hq r
    have hFib0 : hFib e₀ = Path.refl complexBUBase := Path.ext rfl
    have hLoopEq : (⟨hFib, hFib.continuous⟩ : C(_, _)).comp fFib.hom =
        ((adamsPsi q (by omega)).hom.loopMap (adamsPsi_base q (by omega))).comp
          ⟨hFib, hFib.continuous⟩ :=
      ContinuousMap.ext fun x ↦ Path.ext <| funext fun t ↦
        (ContinuousMap.loopMap_apply (adamsPsi q (by omega)).hom (adamsPsi_base q (by omega))
          (hFib x) t).symm
    let eF := HomotopyGroup.homeomorphMulEquivOfEq (N := Fin (2 * k + 1)) hFib hFib0
    let eL := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBU) (x := complexBUBase) (2 * k)
    have hFibPow (a : π_ (2 * k + 1) (p.fiber complexBUBase) e₀) :
        HomotopyGroup.map (N := Fin (2 * k + 1)) fFib.hom hfFib0 a = a ^ (q ^ (k + 1)) := by
      apply eF.injective; apply eL.injective; apply (complexBUPiEquiv k).injective
      apply Multiplicative.toAdd.injective
      have h1 : eF (HomotopyGroup.map (N := Fin (2 * k + 1)) fFib.hom hfFib0 a) =
          HomotopyGroup.map (N := Fin (2 * k + 1))
            ((adamsPsi q (by omega)).hom.loopMap (adamsPsi_base q (by omega)))
            ((adamsPsi q (by omega)).hom.loopMap_refl (adamsPsi_base q (by omega))) (eF a) := by
        change HomotopyGroup.map (N := Fin (2 * k + 1)) ⟨hFib, hFib.continuous⟩ hFib0
            (HomotopyGroup.map fFib.hom hfFib0 a) = _
        have hRHS0 : (((adamsPsi q (by omega)).hom.loopMap (adamsPsi_base q (by omega))).comp
            ⟨hFib, hFib.continuous⟩) e₀ = Path.refl complexBUBase := by
          change ((adamsPsi q (by omega)).hom.loopMap (adamsPsi_base q (by omega))) (hFib e₀) = _
          rw [hFib0, (adamsPsi q (by omega)).hom.loopMap_refl (adamsPsi_base q (by omega))]
        rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_congr hLoopEq _ hRHS0 a,
          ← HomotopyGroup.map_comp_apply]
        rfl
      rw [h1, (adamsPsi q (by omega)).hom.pathLoopSpaceMulEquiv_map (adamsPsi_base q (by omega))
        ((adamsPsi q (by omega)).hom.loopMap (adamsPsi_base q (by omega)))
        ((adamsPsi q (by omega)).hom.loopMap_apply (adamsPsi_base q (by omega))) (2 * k) (eF a),
        complexBUPiEquiv_adamsPsi (by omega) k (eL (eF a)), toAdd_ofAdd, map_pow, map_pow,
        map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
    intro g
    obtain ⟨a, rfl⟩ := hιSurj g
    change HomotopyGroup.map (N := Fin (2 * k + 1)) (adamsEqPsi q hq r).hom
        (adamsEqPsi_base q hq r)
        (HomotopyGroup.map (N := Fin (2 * k + 1)) (p.fiberι complexBUBase).hom hIota0 a) =
      (ιHom a) ^ (q ^ (k + 1))
    have hRHS0 : ((p.fiberι complexBUBase).hom.comp fFib.hom) e₀ = adamsEqBase q hq r := by
      change (p.fiberι complexBUBase) (fFib e₀) = adamsEqBase q hq r
      rw [hfFib0, hIota0]
    rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_congr hCommIota _ hRHS0 a,
      ← HomotopyGroup.map_comp_apply (g := (p.fiberι complexBUBase).hom) (hg := hIota0)
        (f := fFib.hom) (hf := hfFib0), hFibPow a, ← map_pow]
    rfl
  exact ⟨hEven, ⟨eMul⟩, hFin, hCard, hPsiAct⟩

/-- **Homology Rank Bound for `adamsEqSpace q hq r`**: for every `q ≥ 2`, `r : ℕ`, field `K`, and
degree `n`, `dim_K H_n(adamsEqSpace q hq r; K) ≤ adamsFiberBetti n`
(`\label{thm:sct-aes-betti}`). -/
theorem finite_and_finrank_singularHomology_adamsEqSpace (q : ℕ) (hq : 2 ≤ q) (r : ℕ)
    (K : Type) [Field K] (n : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj (adamsEqSpace q hq r)) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
          (ModuleCat.of K K)).obj (adamsEqSpace q hq r)) ≤ adamsFiberBetti n := by
  have _ : SimplyConnectedSpace complexBU := simplyConnectedSpace_complexBU
  have hp := serreFibrations_adamsEqProj q hq r
  let eFib := adamsEqFiberHomeomorph q hq r
  have hB_fin (a : ℕ) : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).obj complexBU) :=
    (TopCat.finite_singularCohomology_iff complexBU a).1
      (finite_singularCohomology_complexBU K (ModuleCat.of K K) a)
  have hB_rank (a : ℕ) : Module.finrank K
      (((singularHomologyFunctor (ModuleCat.{0} K) a).obj (ModuleCat.of K K)).obj complexBU) =
      pEven a := by
    rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ha
    · rw [← two_mul, pEven_two_mul]; exact finrank_singularHomology_complexBU K j
    · rw [pEven_of_odd ha]
      have _ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} K) a).obj
          (ModuleCat.of K K)).obj complexBU) :=
        ModuleCat.isZero_iff_subsingleton.1 (isZero_singularHomology_complexBU_of_odd K ha)
      exact Module.finrank_zero_of_subsingleton
  have hF_bound (b : ℕ) : Module.Finite K
      (((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).obj
        ((adamsEqProj q hq r).fiber complexBUBase)) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).obj
        ((adamsEqProj q hq r).fiber complexBUBase)) ≤ qOdd b := by
    obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_loopComplexBU K b
    let eH := ((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).mapIso
      (TopCat.isoOfHomeo (X := (adamsEqProj q hq r).fiber complexBUBase)
        (Y := TopCat.of (Ω complexBU complexBUBase)) eFib)
    exact ⟨Module.Finite.equiv eH.symm.toLinearEquiv, (eH.toLinearEquiv.finrank_eq).symm ▸ hle⟩
  obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_total_le_sum hp complexBUBase K n
    (fun a _ ↦ hB_fin a) (fun b _ ↦ (hF_bound b).1)
  refine ⟨hfin, hle.trans <| Finset.sum_le_sum fun a _ ↦ ?_⟩
  rw [hB_rank a]
  exact Nat.mul_le_mul_left _ (hF_bound (n - a)).2

end AdamsEqualizer

/-! ### 3. Universal Cover `adamsEqCover q hq r`, Torsion, Mod-`p` Acyclicity, and Betti Bounds -/

section AdamsEqCover

/-- **Universal (`1`-Connected) Cover of `adamsEqSpace q hq r`** (`\label{def:sct-aes-cover}`). -/
@[expose] def adamsEqCover (q : ℕ) (hq : 2 ≤ q) (r : ℕ) : TopCat.{0} :=
  TauCeti.nConnectedCover 1 (adamsEqSpace q hq r) (adamsEqBase q hq r)

/-- Canonical basepoint of `adamsEqCover q hq r` (`\label{def:sct-aes-cover}`). -/
@[expose] def adamsEqCoverBase (q : ℕ) (hq : 2 ≤ q) (r : ℕ) : adamsEqCover q hq r :=
  TauCeti.nConnectedCoverBasepoint 1 (adamsEqSpace q hq r) (adamsEqBase q hq r)

/-- Universal-cover projection `adamsEqCover q hq r ⟶ adamsEqSpace q hq r`
(`\label{def:sct-aes-cover}`). -/
@[expose] def adamsEqCoverProj (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqCover q hq r ⟶ adamsEqSpace q hq r :=
  TauCeti.nConnectedCoverProj 1 (adamsEqSpace q hq r) (adamsEqBase q hq r)

/-- Basepoint compatibility of `adamsEqCoverProj` (`\label{def:sct-aes-cover}`). -/
theorem adamsEqCoverProj_base (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqCoverProj q hq r (adamsEqCoverBase q hq r) = adamsEqBase q hq r :=
  TauCeti.nConnectedCoverProj_nConnectedCoverBasepoint 1
    (adamsEqSpace q hq r) (adamsEqBase q hq r)

/-- `adamsEqCover q hq r` is simply connected (`\label{thm:sct-aes-cover}`). -/
instance instSimplyConnectedSpaceAdamsEqCover (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    SimplyConnectedSpace (adamsEqCover q hq r) := by
  have _ : PathConnectedSpace (adamsEqCover q hq r) :=
    TauCeti.pathConnectedSpace_nConnectedCover 1 (adamsEqSpace q hq r) (adamsEqBase q hq r)
  have _ : Subsingleton (π_ 1 (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) :=
    TauCeti.subsingleton_homotopyGroup_nConnectedCover 1 (adamsEqSpace q hq r) (adamsEqBase q hq r)
      one_ne_zero le_rfl
  have _ : Subsingleton (FundamentalGroup (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) :=
    (HomotopyGroup.pi1EquivFundamentalGroup (X := adamsEqCover q hq r)
      (x := adamsEqCoverBase q hq r)).symm.subsingleton
  exact TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup (adamsEqCoverBase q hq r)

/-- Lifted Adams/Frobenius endomorphism on `adamsEqCover q hq r` (`\label{def:sct-aes-cover}`). -/
@[expose] def adamsEqCoverPsi (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqCover q hq r ⟶ adamsEqCover q hq r :=
  (exists_nConnectedCoverMap 1 (adamsEqBase q hq r) (adamsEqBase q hq r)
    (adamsEqPsi q hq r) (adamsEqPsi_base q hq r)).choose

theorem adamsEqCoverPsi_comp_proj (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqCoverPsi q hq r ≫ adamsEqCoverProj q hq r =
      adamsEqCoverProj q hq r ≫ adamsEqPsi q hq r :=
  (exists_nConnectedCoverMap 1 (adamsEqBase q hq r) (adamsEqBase q hq r)
    (adamsEqPsi q hq r) (adamsEqPsi_base q hq r)).choose_spec.1

@[simp] theorem adamsEqCoverPsi_base (q : ℕ) (hq : 2 ≤ q) (r : ℕ) :
    adamsEqCoverPsi q hq r (adamsEqCoverBase q hq r) = adamsEqCoverBase q hq r :=
  (exists_nConnectedCoverMap 1 (adamsEqBase q hq r) (adamsEqBase q hq r)
    (adamsEqPsi q hq r) (adamsEqPsi_base q hq r)).choose_spec.2.1

/-- **Homotopy Groups and `adamsEqCoverPsi` Power Action on `adamsEqCover q hq r`**
(`\label{thm:sct-aes-cover-pi}`). -/
theorem adamsEqCover_homotopyGroups (q : ℕ) (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r) :
    (∀ k : ℕ,
      Subsingleton (π_ (2 * k + 2) (adamsEqCover q hq r) (adamsEqCoverBase q hq r))) ∧
    (∀ k : ℕ,
      Nonempty (π_ (2 * k + 3) (adamsEqCover q hq r) (adamsEqCoverBase q hq r) ≃*
        Multiplicative (ZMod ((q ^ r) ^ (k + 2) - 1))) ∧
        Finite (π_ (2 * k + 3) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) ∧
        Nat.card (π_ (2 * k + 3) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) =
          (q ^ r) ^ (k + 2) - 1 ∧
        ∀ g : π_ (2 * k + 3) (adamsEqCover q hq r) (adamsEqCoverBase q hq r),
          HomotopyGroup.map (N := Fin (2 * k + 3)) (adamsEqCoverPsi q hq r).hom
              (adamsEqCoverPsi_base q hq r) g = g ^ (q ^ (k + 2))) := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · have _ := (adamsEqSpace_homotopyGroups q hq hr k).1
    exact (TauCeti.nConnectedCoverHomotopyGroupMulEquiv 1 (adamsEqSpace q hq r)
      (adamsEqBase q hq r) (2 * k + 2) (by omega)).toEquiv.subsingleton
  · have hE := adamsEqSpace_homotopyGroups q hq hr (k + 1)
    let e : π_ (2 * k + 3) (adamsEqCover q hq r) (adamsEqCoverBase q hq r) ≃*
        π_ (2 * k + 3) (adamsEqSpace q hq r) (adamsEqBase q hq r) :=
      TauCeti.nConnectedCoverHomotopyGroupMulEquiv 1 (adamsEqSpace q hq r)
        (adamsEqBase q hq r) (2 * k + 3) (by omega)
    have _ : Finite (π_ (2 * k + 3) (adamsEqSpace q hq r) (adamsEqBase q hq r)) := hE.2.2.1
    obtain ⟨eZ⟩ := hE.2.1
    refine ⟨⟨e.trans eZ⟩, Finite.of_equiv _ e.symm.toEquiv,
      (Nat.card_congr e.toEquiv).trans hE.2.2.2.1, fun g ↦ ?_⟩
    apply e.injective
    rw [map_pow]
    have hProj0 : adamsEqCoverProj q hq r (adamsEqCoverBase q hq r) = adamsEqBase q hq r :=
      nConnectedCoverProj_nConnectedCoverBasepoint 1 (adamsEqSpace q hq r) (adamsEqBase q hq r)
    have hComm : (adamsEqCoverProj q hq r).hom.comp (adamsEqCoverPsi q hq r).hom =
        (adamsEqPsi q hq r).hom.comp (adamsEqCoverProj q hq r).hom :=
      congrArg TopCat.Hom.hom (adamsEqCoverPsi_comp_proj q hq r)
    have heApp (c : π_ (2 * k + 3) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) :
        e c = HomotopyGroup.map (N := Fin (2 * k + 3)) (adamsEqCoverProj q hq r).hom hProj0 c :=
      nConnectedCoverHomotopyGroupMulEquiv_apply 1 (adamsEqSpace q hq r) (adamsEqBase q hq r)
        (2 * k + 3) (by omega) c
    have hRHS0 : ((adamsEqPsi q hq r).hom.comp (adamsEqCoverProj q hq r).hom)
        (adamsEqCoverBase q hq r) = adamsEqBase q hq r := by
      change adamsEqPsi q hq r (adamsEqCoverProj q hq r (adamsEqCoverBase q hq r)) = _
      rw [hProj0, adamsEqPsi_base]
    rw [heApp, HomotopyGroup.map_comp_apply, HomotopyGroup.map_congr hComm _ hRHS0 g,
      ← HomotopyGroup.map_comp_apply (g := (adamsEqPsi q hq r).hom)
        (hg := adamsEqPsi_base q hq r) (f := (adamsEqCoverProj q hq r).hom) (hf := hProj0),
      ← heApp g]
    exact hE.2.2.2.2 (e g)

/-- **Arbitrary-Basepoint Homotopy Groups of `adamsEqCover q hq r`**: for every basepoint
`z : adamsEqCover q hq r`, `π_{2i}(adamsEqCover, z) = 0` (`i ≥ 1`) and
`π_{2i+1}(adamsEqCover, z) ≃* Multiplicative (ZMod ((q ^ r) ^ (i + 1) - 1))` (`i ≥ 1`),
finite of order `(q ^ r) ^ (i + 1) - 1` (`\label{thm:sct-aes-cover-pi}`). -/
theorem adamsEqCover_homotopyGroups_at (q : ℕ) (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (z : adamsEqCover q hq r) :
    (∀ i : ℕ, 1 ≤ i → Subsingleton (π_ (2 * i) (adamsEqCover q hq r) z)) ∧
    (∀ i : ℕ, 1 ≤ i →
      Nonempty (π_ (2 * i + 1) (adamsEqCover q hq r) z ≃*
        Multiplicative (ZMod ((q ^ r) ^ (i + 1) - 1))) ∧
      Finite (π_ (2 * i + 1) (adamsEqCover q hq r) z) ∧
      Nat.card (π_ (2 * i + 1) (adamsEqCover q hq r) z) = (q ^ r) ^ (i + 1) - 1) := by
  let γ := PathConnectedSpace.somePath z (adamsEqCoverBase q hq r)
  have hBase := adamsEqCover_homotopyGroups q hq hr
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hS : Subsingleton (π_ (2 * i) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) := by
      simpa only [show 2 * (i - 1) + 2 = 2 * i by omega] using hBase.1 (i - 1)
    exact (TauCeti.homotopyGroupEquivOfPath (N := Fin (2 * i)) γ).subsingleton
  · have hO := hBase.2 (i - 1)
    have hCast : ∀ {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂], n₁ = n₂ →
        π_ n₁ (adamsEqCover q hq r) (adamsEqCoverBase q hq r) ≃*
          π_ n₂ (adamsEqCover q hq r) (adamsEqCoverBase q hq r) := by
      rintro _ _ _ _ rfl; exact MulEquiv.refl _
    obtain ⟨eZ⟩ := hO.1
    have hExp : (q ^ r) ^ (i - 1 + 2) - 1 = (q ^ r) ^ (i + 1) - 1 := by
      rw [show i - 1 + 2 = i + 1 by omega]
    have _ : Finite (π_ (2 * (i - 1) + 3) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) :=
      hO.2.1
    let ePath := (TauCeti.homotopyGroupMulEquivOfPath (N := Fin (2 * i + 1)) γ).trans
      (hCast (show 2 * i + 1 = 2 * (i - 1) + 3 by omega))
    exact ⟨⟨ePath.trans (hExp ▸ eZ)⟩, Finite.of_equiv _ ePath.symm.toEquiv,
      (Nat.card_congr ePath.toEquiv).trans (hO.2.2.1.trans hExp)⟩

/-- **Universal-Cover Lift for Simply Connected CW-Type Domains**: every continuous map
`g : X ⟶ adamsEqSpace q hq r` from a simply connected space `X` of CW type lifts strictly
through `adamsEqCoverProj q hq r : adamsEqCover q hq r ⟶ adamsEqSpace q hq r`
(`\label{thm:sct-aes-cover-lift}`). -/
theorem exists_adamsEqCover_lift_of_simplyConnected {X : TopCat.{0}}
    [SimplyConnectedSpace X] [TauCeti.CWType X]
    (q : ℕ) (hq : 2 ≤ q) (r : ℕ) (g : X ⟶ adamsEqSpace q hq r) :
    ∃ gCover : X ⟶ adamsEqCover q hq r, gCover ≫ adamsEqCoverProj q hq r = g := by
  let E := adamsEqSpace q hq r; let e₀ := adamsEqBase q hq r
  let jE := TauCeti.killHomotopyGroupsIncl 2 E e₀; let PE := TauCeti.killHomotopyGroups 2 E e₀
  have _ : PathConnectedSpace PE :=
    (TauCeti.isEilenbergMacLaneSpaceOne_killHomotopyGroups E e₀).isAspherical.pathConnectedSpace
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := ‹TauCeti.CWType X›.exists_homotopyEquiv
  have _ : PathConnectedSpace C := e.pathConnectedSpace
  let x₀ : X := Nonempty.some inferInstance; let c₀ : C := e.toFun x₀
  let jC := TauCeti.killHomotopyGroupsIncl 2 (TopCat.of C) c₀
  let PC := TauCeti.killHomotopyGroups 2 (TopCat.of C) c₀
  obtain ⟨F, hF⟩ := (TopCat.ofHom e.invFun ≫ g ≫ jE).exists_killHomotopyGroupsIncl_comp_eq
    fun k hk ↦ subsingleton_homotopyGroup_of_pathConnectedSpace
      (TauCeti.subsingleton_homotopyGroup_killHomotopyGroups 2 E e₀ hk)
  have hEM_C := TauCeti.isEilenbergMacLaneSpaceOne_killHomotopyGroups (TopCat.of C) c₀
  have _ : PathConnectedSpace PC := hEM_C.isAspherical.pathConnectedSpace
  have hSubFG_C : Subsingleton (FundamentalGroup (TopCat.of C) c₀) := by
    obtain ⟨eFG⟩ := e.nonempty_fundamentalGroupMulEquiv x₀ c₀; exact eFG.symm.toEquiv.subsingleton
  have hSubFG_PC : Subsingleton (FundamentalGroup PC (jC c₀)) := by
    obtain ⟨eFG⟩ := hEM_C.nonempty_fundamentalGroupMulEquiv; exact eFG.toEquiv.subsingleton
  let ptPC : C(Unit, PC) := ContinuousMap.const Unit (jC c₀)
  have hptPC : ptPC.IsWeakHomotopyEquivalence := by
    refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective ()).2 fun n ↦ ?_
    have _ : Subsingleton (π_ n Unit ()) :=
      ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦
        congrArg Quotient.mk'' (Subtype.ext (ContinuousMap.ext fun _ ↦ rfl))⟩
    have _ : Subsingleton (π_ n PC (ptPC ())) := by
      rcases n with _ | _ | n
      · exact HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
      · exact @Equiv.subsingleton _ _ HomotopyGroup.pi1EquivFundamentalGroup hSubFG_PC
      · exact hEM_C.isAspherical.subsingleton_homotopyGroup n
    exact Function.bijective_of_subsingleton' _
  obtain ⟨u, hu⟩ := hptPC.exists_comp_homotopic jC.hom
  have hFJ : (F.hom.comp jC.hom).comp e.toFun = ((g ≫ jE).hom.comp e.invFun).comp e.toFun :=
    congrArg (fun m : C(C, PE) ↦ m.comp e.toFun) (congrArg TopCat.Hom.hom hF)
  have hNull1 : (g ≫ jE).hom.Homotopic (ContinuousMap.const X (F (jC c₀))) := by
    have hLeft := ((ContinuousMap.Homotopic.refl (g ≫ jE).hom).comp e.left_inv).symm
    rw [ContinuousMap.comp_id, ← ContinuousMap.comp_assoc, ← hFJ] at hLeft
    exact hLeft.trans (((ContinuousMap.Homotopic.refl F.hom).comp hu.symm).comp
      (ContinuousMap.Homotopic.refl e.toFun))
  let γP := PathConnectedSpace.somePath (F (jC c₀)) (jE e₀)
  obtain ⟨H⟩ := hNull1.trans (⟨{
    toFun := fun p ↦ γP p.1, continuous_toFun := γP.continuous.comp continuous_fst
    map_zero_left := fun _ ↦ γP.source, map_one_left := fun _ ↦ γP.target }⟩ :
      (ContinuousMap.const X (F (jC c₀))).Homotopic (ContinuousMap.const X (jE e₀)))
  let pathOf : X → C(I, PE) := fun x ↦
    ⟨fun t ↦ H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨TopCat.ofHom ⟨fun x ↦ ⟨(g x, pathOf x), H.apply_zero x, H.apply_one x⟩,
    (g.hom.continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry pathOf
      (H.continuous.comp (continuous_snd.prodMk continuous_fst)))).subtype_mk _⟩,
    TopCat.ext fun _ ↦ TopCat.Hom.homotopyFiberProj_apply jE e₀ _⟩

/-- Positive-degree integral homology of `adamsEqCover q hq r` is torsion
(`\label{thm:sct-aes-torsion}`). -/
theorem isAddTorsion_adamsEqCover_singularHomology (q : ℕ) (hq : 2 ≤ q) {r : ℕ} (hr : 1 ≤ r)
    (k : ℕ) :
    IsAddTorsion (((singularChains ℤ).obj (adamsEqCover q hq r)).homology (k + 1)) := by
  refine isAddTorsion_singularHomology_of_simplyConnected_torsion_homotopy
    (adamsEqCoverBase q hq r) (fun n ↦ ?_) k
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hsub : Subsingleton (π_ (j + j + 2) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) := by
      simpa only [show 2 * j + 2 = j + j + 2 by omega] using
        (adamsEqCover_homotopyGroups q hq hr).1 j
    have _ : Finite (Additive (π_ (j + j + 2) (adamsEqCover q hq r) (adamsEqCoverBase q hq r))) :=
      Finite.of_equiv _ Additive.ofMul
    exact isAddTorsion_of_finite
  · have hfin : Finite (π_ (2 * j + 1 + 2) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) :=
      ((adamsEqCover_homotopyGroups q hq hr).2 j).2.1
    have _ : Finite (Additive (π_ (2 * j + 1 + 2) (adamsEqCover q hq r)
        (adamsEqCoverBase q hq r))) := Finite.of_equiv _ Additive.ofMul
    exact isAddTorsion_of_finite

private lemma bijective_zsmul_of_coprime_natCard {A : Type*} [AddCommGroup A]
    {p : ℕ} (hcop : Nat.Coprime p (Nat.card A)) :
    Function.Bijective fun a : A ↦ (p : ℤ) • a := by
  let d := Nat.card A
  have hkill : ∀ a : A, (d : ℤ) • a = 0 := fun a ↦ by
    obtain ⟨c, hc⟩ := addOrderOf_dvd_natCard a
    rw [natCast_zsmul]; change Nat.card A • a = 0
    rw [hc, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  have hbez : (Nat.gcdA p d : ℤ) * (p : ℤ) + (Nat.gcdB p d : ℤ) * (d : ℤ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab p d
    rw [hcop.gcd_eq_one] at hg; push_cast at hg ⊢; linarith
  let inv : A → A := fun a ↦ (Nat.gcdA p d : ℤ) • a
  have hL : Function.LeftInverse inv (fun a : A ↦ (p : ℤ) • a) := fun a ↦ by
    change (Nat.gcdA p d : ℤ) • ((p : ℤ) • a) = a
    have hkill' : ((Nat.gcdB p d : ℤ) * (d : ℤ)) • a = 0 := by
      rw [mul_zsmul, hkill a, smul_zero]
    calc (Nat.gcdA p d : ℤ) • ((p : ℤ) • a)
        = ((Nat.gcdA p d : ℤ) * (p : ℤ)) • a := (mul_zsmul _ _ _).symm
      _ = ((Nat.gcdA p d : ℤ) * (p : ℤ) + (Nat.gcdB p d : ℤ) * (d : ℤ)) • a := by
          rw [add_zsmul, hkill', add_zero]
      _ = a := by rw [hbez, one_zsmul]
  exact ⟨hL.injective, fun a ↦ ⟨inv a, by
    change (p : ℤ) • ((Nat.gcdA p d : ℤ) • a) = a
    rw [← mul_zsmul, mul_comm, mul_zsmul]; exact hL a⟩⟩

/-- **Mod-`p` Acyclicity of `adamsEqCover q hq r`**: for every prime `p ∣ q`,
`H_{j+1}(adamsEqCover q hq r; ZMod p) = 0` (`\label{thm:sct-aes-modp}`). -/
theorem subsingleton_adamsEqCover_singularHomology_zmod_of_dvd {q r p : ℕ} (hq : 2 ≤ q)
    (hr : 1 ≤ r) [Fact p.Prime] (hp : p ∣ q) (j : ℕ) :
    Subsingleton (((singularChains (ZMod p)).obj (adamsEqCover q hq r)).homology (j + 1)) := by
  refine subsingleton_singularHomology_of_simplyConnected_bijective_zsmul (ZMod p)
    (m := (p : ℤ)) (by simp) (adamsEqCoverBase q hq r) (fun n ↦ ?_) j
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hsub : Subsingleton (π_ (k + k + 2) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) := by
      simpa only [show 2 * k + 2 = k + k + 2 by omega] using
        (adamsEqCover_homotopyGroups q hq hr).1 k
    have _ : Subsingleton (Additive (π_ (k + k + 2) (adamsEqCover q hq r)
        (adamsEqCoverBase q hq r))) := Additive.ofMul.subsingleton
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun b ↦ ⟨b, Subsingleton.elim _ _⟩⟩
  · have h2 := (adamsEqCover_homotopyGroups q hq hr).2 k
    have hfin : Finite (π_ (2 * k + 1 + 2) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) :=
      h2.2.1
    have hcard : Nat.card (π_ (2 * k + 1 + 2) (adamsEqCover q hq r) (adamsEqCoverBase q hq r)) =
        (q ^ r) ^ (k + 2) - 1 := h2.2.2.1
    have _ : Finite (Additive (π_ (2 * k + 1 + 2) (adamsEqCover q hq r)
        (adamsEqCoverBase q hq r))) := Finite.of_equiv _ Additive.ofMul
    have hcardA : Nat.card (Additive (π_ (2 * k + 1 + 2) (adamsEqCover q hq r)
        (adamsEqCoverBase q hq r))) = (q ^ r) ^ (k + 2) - 1 :=
      (Nat.card_congr Additive.toMul).trans hcard
    have hcop : Nat.Coprime p ((q ^ r) ^ (k + 2) - 1) := by
      have hpq : p ∣ (q ^ r) ^ (k + 2) := dvd_pow (dvd_pow hp (by omega)) (by omega)
      have h1 : 1 ≤ (q ^ r) ^ (k + 2) := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
      refine (Nat.Prime.coprime_iff_not_dvd Fact.out).2 fun hdiv ↦ ?_
      have hsub := Nat.dvd_sub hpq hdiv
      rw [Nat.sub_sub_self h1] at hsub
      exact (Nat.Prime.not_dvd_one Fact.out) hsub
    exact bijective_zsmul_of_coprime_natCard (hcardA.symm ▸ hcop)

/-- **Homology Rank Bound for `adamsEqCover q hq r`**: for every `q ≥ 2`, `r ≥ 1`, field `K`,
and degree `n`, `dim_K H_n(adamsEqCover q hq r; K) ≤ adamsFiberCoverBetti n`
(`\label{thm:sct-aes-cover-betti}`). -/
theorem finite_and_finrank_singularHomology_adamsEqCover (q : ℕ) (hq : 2 ≤ q) {r : ℕ}
    (hr : 1 ≤ r) (K : Type) [Field K] (n : ℕ) :
    Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj (adamsEqCover q hq r)) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
          (ModuleCat.of K K)).obj (adamsEqCover q hq r)) ≤ adamsFiberCoverBetti n := by
  have _ : PathConnectedSpace complexBU := pathConnectedSpace_complexBU
  obtain ⟨φSU', hcommSU, hbaseSU', -, -⟩ :=
    exists_nConnectedCoverMap 2 complexBUBase complexBUBase
      (adamsPsiIter q (by omega) r) (adamsPsiIter_base q (by omega) r)
  let φSU : complexBSU ⟶ complexBSU := φSU'
  have hbaseSU : φSU complexBSUBase = complexBSUBase := hbaseSU'
  let E_SU : TopCat.{0} := TopCat.of (HomotopyEqualizer φSU)
  let eSU₀ : E_SU := (homotopyEqualizerBasepoint φSU hbaseSU).1
  let pSU : E_SU ⟶ complexBSU := homotopyEqualizerProj φSU
  have hpSU : TauCeti.TopCat.serreFibrations pSU := serreFibrations_homotopyEqualizerProj φSU
  let eFibSU : pSU.fiber complexBSUBase ≃ₜ Ω complexBSU complexBSUBase :=
    homotopyEqualizerFiberHomeomorph φSU hbaseSU
  have hESU_bound : Module.Finite K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
        (ModuleCat.of K K)).obj E_SU) ∧
      Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) n).obj
          (ModuleCat.of K K)).obj E_SU) ≤ adamsFiberCoverBetti n := by
    have hFib (b : ℕ) : Module.Finite K
        (((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).obj
          (pSU.fiber complexBSUBase)) ∧
        Module.finrank K (((singularHomologyFunctor (ModuleCat.{0} K) b).obj
          (ModuleCat.of K K)).obj (pSU.fiber complexBSUBase)) ≤ qOddGe3 b := by
      obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_loopComplexBSU K b
      let eH := ((singularHomologyFunctor (ModuleCat.{0} K) b).obj (ModuleCat.of K K)).mapIso
        (TopCat.isoOfHomeo (X := pSU.fiber complexBSUBase)
          (Y := TopCat.of (Ω complexBSU complexBSUBase)) eFibSU)
      exact ⟨Module.Finite.equiv eH.symm.toLinearEquiv, (eH.toLinearEquiv.finrank_eq).symm ▸ hle⟩
    obtain ⟨hfin, hle⟩ := finite_and_finrank_singularHomology_total_le_sum hpSU complexBSUBase K n
      (fun a _ ↦ (finite_and_finrank_singularHomology_complexBSU K a).1)
      (fun b _ ↦ (hFib b).1)
    refine ⟨hfin, hle.trans <| Finset.sum_le_sum fun a _ ↦ ?_⟩
    rw [(finite_and_finrank_singularHomology_complexBSU K a).2]
    exact Nat.mul_le_mul_left _ (hFib (n - a)).2
  have _ : T2Space E_SU := by
    have _ : T2Space C(I, complexBSU) := ⟨fun f g hfg ↦ by
      obtain ⟨t, ht⟩ : ∃ t : I, f t ≠ g t := by
        by_contra hall; push Not at hall; exact hfg (ContinuousMap.ext hall)
      obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation ht
      exact ⟨(fun h : C(I, complexBSU) ↦ h t) ⁻¹' U, (fun h : C(I, complexBSU) ↦ h t) ⁻¹' V,
        hUo.preimage (continuous_eval_const t),
        hVo.preimage (continuous_eval_const t), hfU, hgV, hUV.preimage _⟩⟩
    change T2Space (HomotopyEqualizer φSU); infer_instance
  have _ : PathConnectedSpace (Ω complexBSU complexBSUBase) :=
    pathConnectedSpace_loopSpace_of_simplyConnected complexBSUBase
  have _ : PathConnectedSpace (pSU.fiber complexBSUBase) :=
    eFibSU.symm.surjective.pathConnectedSpace eFibSU.symm.continuous
  have _ : PathConnectedSpace E_SU :=
    pathConnectedSpace_total_of_serreFibrations hpSU complexBSUBase
  have hSubBSU2 : Subsingleton (π_ 2 complexBSU complexBSUBase) :=
    subsingleton_homotopyGroup_nConnectedCover 2 complexBU complexBUBase (by omega) le_rfl
  have hSubESU1 : Subsingleton (π_ 1 E_SU eSU₀) := by
    have hSubBSU1 : Subsingleton (π_ 1 complexBSU complexBSUBase) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    have hSubFib1 : Subsingleton (π_ 1 (pSU.fiber complexBSUBase)
        (homotopyEqualizerBasepoint φSU hbaseSU)) := by
      let eF := HomotopyGroup.homeomorphEquivOfEq (N := Fin 1)
        (x := homotopyEqualizerBasepoint φSU hbaseSU) (y := Path.refl complexBSUBase)
        eFibSU (Path.ext rfl)
      let eL := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBSU) (x := complexBSUBase) 0
      have _ : Subsingleton (π_ 1 (Ω complexBSU complexBSUBase) (Path.refl complexBSUBase)) :=
        eL.toEquiv.subsingleton
      exact eF.subsingleton
    refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ Set.range (HomotopyGroup.map (N := Fin 1) (pSU.fiberι complexBSUBase).hom
        (TopCat.Hom.fiberι_apply pSU complexBSUBase (homotopyEqualizerBasepoint φSU hbaseSU))) :=
      (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hpSU
        (e := homotopyEqualizerBasepoint φSU hbaseSU)).mpr (hSubBSU1.elim _ _)
    have hb : b ∈ Set.range (HomotopyGroup.map (N := Fin 1) (pSU.fiberι complexBSUBase).hom
        (TopCat.Hom.fiberι_apply pSU complexBSUBase (homotopyEqualizerBasepoint φSU hbaseSU))) :=
      (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hpSU
        (e := homotopyEqualizerBasepoint φSU hbaseSU)).mpr (hSubBSU1.elim _ _)
    obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    exact congrArg _ (hSubFib1.elim x y)
  have hProjBase : complexBSUProj complexBSUBase = complexBUBase :=
    nConnectedCoverProj_nConnectedCoverBasepoint 2 complexBU complexBUBase
  let ψ : E_SU ⟶ adamsEqSpace q hq r := homotopyEqualizerMap complexBSUProj hcommSU
  have hψBase : ψ eSU₀ = adamsEqBase q hq r :=
    HomotopyEqualizer.ext hProjBase (ContinuousMap.ext fun _ ↦ hProjBase)
  have hCommSq : CommSq ψ pSU (adamsEqProj q hq r) complexBSUProj :=
    ⟨TopCat.hom_ext <| ContinuousMap.ext fun _ ↦ rfl⟩
  have hψBij : ∀ k : ℕ, 1 < k →
      Function.Bijective (HomotopyGroup.map (N := Fin k) ψ.hom hψBase) := by
    intro k hk
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hSubT : Subsingleton (π_ (m + m) (adamsEqSpace q hq r) (adamsEqBase q hq r)) := by
        simpa only [show 2 * (m - 1) + 2 = m + m by omega] using
          (adamsEqSpace_homotopyGroups q hq hr (m - 1)).1
      have hSubOddBU : Subsingleton (π_ (m + m + 1) complexBU complexBUBase) := by
        simpa only [show 2 * m + 1 = m + m + 1 by omega] using
          subsingleton_homotopyGroup_odd_complexBU m
      have hSubOddBSU : Subsingleton (π_ (m + m + 1) complexBSU complexBSUBase) :=
        (bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase complexBSUBase
          hProjBase (k := m + m + 1) (by omega)).1.subsingleton
      have hSubFibEven : Subsingleton (π_ (m + m) (pSU.fiber complexBSUBase)
          (homotopyEqualizerBasepoint φSU hbaseSU)) := by
        let eF := HomotopyGroup.homeomorphEquivOfEq (N := Fin (m + m))
          (x := homotopyEqualizerBasepoint φSU hbaseSU) (y := Path.refl complexBSUBase)
          eFibSU (Path.ext rfl)
        let eL := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBSU) (x := complexBSUBase)
          (m + m - 1)
        have hEqIdx : m + m = m + m - 1 + 1 := by omega
        have _ : Subsingleton (π_ (m + m - 1 + 2) complexBSU complexBSUBase) := by
          simpa only [show m + m - 1 + 2 = m + m + 1 by omega] using hSubOddBSU
        have _ : Subsingleton (π_ (m + m - 1 + 1) (Ω complexBSU complexBSUBase)
            (Path.refl complexBSUBase)) := eL.toEquiv.subsingleton
        have _ : Subsingleton (π_ (m + m) (Ω complexBSU complexBSUBase)
            (Path.refl complexBSUBase)) :=
          (HomotopyGroup.congrEquiv (finCongr hEqIdx)).subsingleton
        exact eF.subsingleton
      have _ : Nonempty (Fin (m + m)) := ⟨⟨0, by omega⟩⟩
      have hpSU0 : pSU eSU₀ = complexBSUBase := rfl
      have hProjInj : Function.Injective
          (HomotopyGroup.map (N := Fin (m + m)) pSU.hom hpSU0) :=
        TauCeti.TopCat.injective_homotopyGroupMap_of_subsingleton hpSU
          (e := homotopyEqualizerBasepoint φSU hbaseSU)
      have hSubS : Subsingleton (π_ (m + m) E_SU eSU₀) := by
        refine ⟨fun c₁ c₂ ↦ hProjInj ?_⟩
        rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
        · exact hSubBSU2.elim _ _
        · have hBijProj : Function.Bijective
              (HomotopyGroup.map (N := Fin (m + m)) complexBSUProj.hom hProjBase) :=
            bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase
              complexBSUBase hProjBase (k := m + m) (by omega)
          apply hBijProj.1
          have hsq : complexBSUProj.hom.comp pSU.hom = (adamsEqProj q hq r).hom.comp ψ.hom :=
            (congrArg TopCat.Hom.hom hCommSq.w).symm
          have hApp (c : π_ (m + m) E_SU eSU₀) :
              HomotopyGroup.map (N := Fin (m + m)) complexBSUProj.hom hProjBase
                (HomotopyGroup.map (N := Fin (m + m)) pSU.hom hpSU0 c) =
              HomotopyGroup.map (N := Fin (m + m)) (adamsEqProj q hq r).hom
                  (adamsEqProj_base q hq r)
                (HomotopyGroup.map (N := Fin (m + m)) ψ.hom hψBase c) := by
            have hBaseR : ((adamsEqProj q hq r).hom.comp ψ.hom) eSU₀ = complexBUBase := by
              change adamsEqProj q hq r (ψ eSU₀) = complexBUBase
              rw [hψBase, adamsEqProj_base]
            rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_congr hsq _ hBaseR c,
              ← HomotopyGroup.map_comp_apply (g := (adamsEqProj q hq r).hom)
                (hg := adamsEqProj_base q hq r) (f := ψ.hom) (hf := hψBase)]
          rw [hApp c₁, hApp c₂, hSubT.elim (HomotopyGroup.map ψ.hom hψBase c₁)
            (HomotopyGroup.map ψ.hom hψBase c₂)]
      exact ⟨Function.injective_of_subsingleton _, fun z ↦ ⟨⟦GenLoop.const⟧, hSubT.elim _ _⟩⟩
    · have hOddBU : Subsingleton (π_ (2 * m + 1) complexBU complexBUBase) :=
        subsingleton_homotopyGroup_odd_complexBU m
      have hOddBSU : Subsingleton (π_ (2 * m + 1) complexBSU complexBSUBase) :=
        (bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase complexBSUBase
          hProjBase (k := 2 * m + 1) (by omega)).1.subsingleton
      have hpAD := serreFibrations_adamsEqProj q hq r
      let e₀SU : pSU.fiber complexBSUBase := homotopyEqualizerBasepoint φSU hbaseSU
      let e₀AD : (adamsEqProj q hq r).fiber complexBUBase :=
        homotopyEqualizerBasepoint (adamsPsiIter q (by omega) r)
          (adamsPsiIter_base q (by omega) r)
      let fibMap : pSU.fiber complexBSUBase ⟶ (adamsEqProj q hq r).fiber complexBUBase :=
        TopCat.ofHom ⟨fun x ↦ ⟨ψ x.1, Set.mem_singleton_iff.2 <|
          (congrArg complexBSUProj (Set.mem_singleton_iff.1 x.2)).trans hProjBase⟩,
          (ψ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hfibBase : fibMap e₀SU = e₀AD := Subtype.ext hψBase
      let eFibAD := adamsEqFiberHomeomorph q hq r
      have hEqLoop : (⟨eFibAD, eFibAD.continuous⟩ : C(_, _)).comp fibMap.hom =
          (complexBSUProj.hom.loopMap hProjBase).comp ⟨eFibSU, eFibSU.continuous⟩ :=
        ContinuousMap.ext fun x ↦ Path.ext <| funext fun t ↦ by
          change complexBSUProj (x.1.path t) =
            ((complexBSUProj.hom.loopMap hProjBase) (eFibSU x)) t
          exact (ContinuousMap.loopMap_apply complexBSUProj.hom hProjBase (eFibSU x) t).symm
      have hLoopBij : Function.Bijective (HomotopyGroup.map (N := Fin (2 * m + 1))
          (complexBSUProj.hom.loopMap hProjBase)
          (complexBSUProj.hom.loopMap_refl hProjBase)) := by
        let eS := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBSU) (x := complexBSUBase)
          (2 * m)
        let eT := HomotopyGroup.pathLoopSpaceMulEquiv (X := complexBU) (x := complexBUBase)
          (2 * m)
        have hbij := bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase
          complexBSUBase hProjBase (k := 2 * m + 2) (by omega)
        have hcomm : eT ∘ HomotopyGroup.map (N := Fin (2 * m + 1))
              (complexBSUProj.hom.loopMap hProjBase)
              (complexBSUProj.hom.loopMap_refl hProjBase) =
            HomotopyGroup.map (N := Fin (2 * m + 2)) complexBSUProj.hom hProjBase ∘ eS :=
          funext fun a ↦ complexBSUProj.hom.pathLoopSpaceMulEquiv_map hProjBase
            (complexBSUProj.hom.loopMap hProjBase) (complexBSUProj.hom.loopMap_apply hProjBase)
            (2 * m) a
        exact (Function.Bijective.of_comp_iff' eT.bijective _).1
          (hcomm.symm ▸ hbij.comp eS.bijective)
      have hfibBij : Function.Bijective
          (HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase) := by
        have hE1 := (HomotopyGroup.homeomorphEquivOfEq (N := Fin (2 * m + 1)) (x := e₀AD)
          (y := Path.refl complexBUBase) eFibAD (Path.ext rfl)).bijective
        have hE2 := (HomotopyGroup.homeomorphEquivOfEq (N := Fin (2 * m + 1)) (x := e₀SU)
          (y := Path.refl complexBSUBase) eFibSU (Path.ext rfl)).bijective
        have hEqMap : HomotopyGroup.map (N := Fin (2 * m + 1)) ⟨eFibAD, eFibAD.continuous⟩
              (Path.ext rfl) ∘ HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase =
            HomotopyGroup.map (N := Fin (2 * m + 1)) (complexBSUProj.hom.loopMap hProjBase)
                (complexBSUProj.hom.loopMap_refl hProjBase) ∘
              HomotopyGroup.map (N := Fin (2 * m + 1)) ⟨eFibSU, eFibSU.continuous⟩
                (Path.ext rfl) := by
          rw [HomotopyGroup.map_comp_map, HomotopyGroup.map_comp_map]
          exact funext fun a ↦ HomotopyGroup.map_congr hEqLoop _ _ a
        exact (Function.Bijective.of_comp_iff' hE1 _).1 (hEqMap.symm ▸ hLoopBij.comp hE2)
      have hIotaSU0 : (pSU.fiberι complexBSUBase) e₀SU = eSU₀ :=
        TopCat.Hom.fiberι_apply pSU complexBSUBase e₀SU
      have hIotaAD0 : ((adamsEqProj q hq r).fiberι complexBUBase) e₀AD = adamsEqBase q hq r :=
        TopCat.Hom.fiberι_apply (adamsEqProj q hq r) complexBUBase e₀AD
      have hSurjIotaSU : Function.Surjective (HomotopyGroup.map (N := Fin (2 * m + 1))
          (pSU.fiberι complexBSUBase).hom hIotaSU0) :=
        fun c ↦ (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hpSU (e := e₀SU)).2
          (hOddBSU.elim _ _)
      have hSurjIotaAD : Function.Surjective (HomotopyGroup.map (N := Fin (2 * m + 1))
          ((adamsEqProj q hq r).fiberι complexBUBase).hom hIotaAD0) :=
        fun c ↦ (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff hpAD (e := e₀AD)).2
          (hOddBU.elim _ _)
      have hCommIota : ψ.hom.comp (pSU.fiberι complexBSUBase).hom =
          ((adamsEqProj q hq r).fiberι complexBUBase).hom.comp fibMap.hom :=
        ContinuousMap.ext fun x ↦ by
          change ψ ((pSU.fiberι complexBSUBase) x) =
            ((adamsEqProj q hq r).fiberι complexBUBase) (fibMap x)
          rw [TopCat.Hom.fiberι_apply, TopCat.Hom.fiberι_apply]; rfl
      have hIotaApp (d : π_ (2 * m + 1) (pSU.fiber complexBSUBase) e₀SU) :
          HomotopyGroup.map (N := Fin (2 * m + 1)) ψ.hom hψBase
            (HomotopyGroup.map (N := Fin (2 * m + 1)) (pSU.fiberι complexBSUBase).hom hIotaSU0 d) =
          HomotopyGroup.map (N := Fin (2 * m + 1))
            ((adamsEqProj q hq r).fiberι complexBUBase).hom hIotaAD0
            (HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase d) := by
        rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
        exact HomotopyGroup.map_congr hCommIota _ _ d
      refine ⟨?_, fun z ↦ ?_⟩
      · have _ : NeZero (2 * m + 1) := ⟨by omega⟩
        change Function.Injective (HomotopyGroup.mapHom (N := Fin (2 * m + 1)) ψ.hom hψBase)
        rw [injective_iff_map_eq_one]
        intro c hc
        rw [HomotopyGroup.mapHom_apply, ← HomotopyGroup.mk_const_eq_one] at hc
        rw [← HomotopyGroup.mk_const_eq_one]
        obtain ⟨d, rfl⟩ := hSurjIotaSU c
        rw [hIotaApp d] at hc
        obtain ⟨a, ha⟩ := (TauCeti.TopCat.mem_range_fibrationBoundary_iff hpAD (e := e₀AD)).2 hc
        have hProjOptSurj : Function.Surjective
            (HomotopyGroup.map (N := Option (Fin (2 * m + 1))) complexBSUProj.hom hProjBase) := by
          have hbij := bijective_homotopyGroupMap_nConnectedCoverProj 2 complexBU complexBUBase
            complexBSUBase hProjBase (k := 2 * m + 2) (by omega)
          rw [HomotopyGroup.map_eq_congrEquiv_symm_comp complexBSUProj.hom hProjBase
            (finSuccEquiv (2 * m + 1)).symm]
          exact (Equiv.bijective _).2.comp (hbij.2.comp (Equiv.bijective _).2)
        obtain ⟨a', rfl⟩ := hProjOptSurj a
        have hFibEq : HomotopyGroup.map (N := Fin (2 * m + 1)) fibMap.hom hfibBase
            (TauCeti.TopCat.fibrationBoundary hpSU e₀SU a') =
          TauCeti.TopCat.fibrationBoundary hpAD e₀AD
            (HomotopyGroup.map (N := Option (Fin (2 * m + 1))) complexBSUProj.hom
              hProjBase a') := by
          have hGen : ∀ (y : complexBU) (hy : complexBSUProj complexBSUBase = y)
              (eAD : (adamsEqProj q hq r).fiber y)
              (fm : pSU.fiber complexBSUBase ⟶ (adamsEqProj q hq r).fiber y)
              (_ : ∀ x : pSU.fiber complexBSUBase, (fm x).1 = ψ x.1) (hfmb : fm e₀SU = eAD),
              HomotopyGroup.map (N := Fin (2 * m + 1)) fm.hom hfmb
                (TauCeti.TopCat.fibrationBoundary hpSU e₀SU a') =
              TauCeti.TopCat.fibrationBoundary hpAD eAD
                (HomotopyGroup.map (N := Option (Fin (2 * m + 1))) complexBSUProj.hom hy a') := by
            rintro _ rfl eAD fm hfm hfmb
            have hfmEq : fm = hCommSq.fiberMap complexBSUBase :=
              TopCat.hom_ext <| ContinuousMap.ext fun x ↦ Subtype.ext
                ((hfm x).trans (CommSq.fiberMap_apply_coe hCommSq complexBSUBase x).symm)
            subst hfmEq; subst hfmb
            exact (TauCeti.TopCat.fibrationBoundary_map hCommSq hpSU hpAD a').symm
          exact hGen complexBUBase hProjBase e₀AD fibMap (fun _ ↦ rfl) hfibBase
        have hd : d = TauCeti.TopCat.fibrationBoundary hpSU e₀SU a' :=
          hfibBij.1 (ha.symm.trans hFibEq.symm)
        rw [hd]
        exact (TauCeti.TopCat.mem_range_fibrationBoundary_iff hpSU (e := e₀SU)).1 ⟨a', rfl⟩
      · obtain ⟨y, rfl⟩ := hSurjIotaAD z
        obtain ⟨d, rfl⟩ := hfibBij.2 y
        exact ⟨HomotopyGroup.map (N := Fin (2 * m + 1)) (pSU.fiberι complexBSUBase).hom hIotaSU0 d,
          hIotaApp d⟩
  obtain ⟨gCover, -, -, -, hgCover_whe⟩ :=
    exists_nConnectedCoverMap 1 eSU₀ (adamsEqBase q hq r) ψ hψBase
  have hgCover : gCover.hom.IsWeakHomotopyEquivalence := hgCover_whe hψBij
  have hESU_whe : (nConnectedCoverProj 1 E_SU eSU₀).hom.IsWeakHomotopyEquivalence :=
    isWeakHomotopyEquivalence_nConnectedCoverProj_of_subsingleton 1 eSU₀ fun k hk ↦ by
      rcases k with _ | _ | k
      · exact (pathConnectedSpace_iff_subsingleton_homotopyGroup_zero eSU₀).1 inferInstance
      · exact hSubESU1
      · omega
  have hIso1 := hESU_whe.isIso_singularHomologyMap (ModuleCat.of K K) n
  have hIso2 := hgCover.isIso_singularHomologyMap (ModuleCat.of K K) n
  let e1 := @asIso _ _ _ _ _ hIso1
  let e2 := @asIso _ _ _ _ _ hIso2
  let eAll := e1.symm ≪≫ e2
  have _ := hESU_bound.1
  exact ⟨Module.Finite.equiv eAll.toLinearEquiv,
    (eAll.toLinearEquiv.finrank_eq).symm ▸ hESU_bound.2⟩

end AdamsEqCover

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `AdamsEqualizerSpace`:
1. `adamsEqSpace 2 _ 1` has `|π_1| = 1`, `π_2 = 0`, `|π_3| = 3`, and `adamsEqPsi` acts as `g^4` on
   `π_3`;
2. `adamsEqSpace 2 _ 2` has `|π_1| = 3`, `|π_3| = 15`, and `adamsEqPsi` acts as `g^4` on `π_3`;
3. `adamsEqCover 2 _ 2` is simply connected, mod-`2` acyclic, and has `|π_3| = 15`;
4. Sharpness: `π_1(adamsEqSpace 2 _ 2)` is nontrivial (`|π_1| = 3 ≠ 1`) whereas
   `π_1(adamsEqCover 2 _ 2) = 0` (`\label{prop:sct-aes-ground}`). -/
theorem ground_and_sharpness_adamsEqualizerSpace :
    Nat.card (π_ 1 (adamsEqSpace 2 (by omega) 1) (adamsEqBase 2 (by omega) 1)) = 1 ∧
      Subsingleton (π_ 2 (adamsEqSpace 2 (by omega) 1) (adamsEqBase 2 (by omega) 1)) ∧
      Nat.card (π_ 3 (adamsEqSpace 2 (by omega) 2) (adamsEqBase 2 (by omega) 2)) = 15 ∧
      (∀ g : π_ 3 (adamsEqSpace 2 (by omega) 2) (adamsEqBase 2 (by omega) 2),
        HomotopyGroup.map (N := Fin 3) (adamsEqPsi 2 (by omega) 2).hom
            (adamsEqPsi_base 2 (by omega) 2) g = g ^ 4) ∧
      Subsingleton (((singularChains (ZMod 2)).obj (adamsEqCover 2 (by omega) 2)).homology 3) ∧
      ¬ Subsingleton (π_ 1 (adamsEqSpace 2 (by omega) 2) (adamsEqBase 2 (by omega) 2)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := adamsEqSpace_homotopyGroups 2 (by omega) (r := 1) le_rfl 0
  have h2_1 := adamsEqSpace_homotopyGroups 2 (by omega) (r := 2) (by omega) 0
  have h2_2 := adamsEqSpace_homotopyGroups 2 (by omega) (r := 2) (by omega) 1
  refine ⟨by simpa using h1.2.2.2.1, by simpa using h1.1, by simpa using h2_2.2.2.2.1,
    by simpa using h2_2.2.2.2.2,
    subsingleton_adamsEqCover_singularHomology_zmod_of_dvd (q := 2) (r := 2) (p := 2)
      (by omega) (by omega) dvd_rfl 2, fun hSub ↦ ?_⟩
  have hcard1 : Nat.card (π_ 1 (adamsEqSpace 2 (by omega) 2) (adamsEqBase 2 (by omega) 2)) = 1 :=
    Nat.card_unique
  have hcard3 : Nat.card (π_ 1 (adamsEqSpace 2 (by omega) 2) (adamsEqBase 2 (by omega) 2)) = 3 := by
    simpa using h2_1.2.2.2.1
  omega

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.AdamsEqualizerSpace
