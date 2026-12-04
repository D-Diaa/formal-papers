/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Homotopy.DoldFibration.Defs
public import TauCeti.Topology.Homotopy.MappingPath.Basic

import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Homotopy.Sigma

/-!
# Unique Path Lifting, Weak Homotopy Lifting, and Homotopically Lifting Functions

This module develops the path-lifting properties of Dold / h-fibrations: unique path lifting
(`PaperLib.Topology.HasUniquePathLifting`), weak unique path homotopy lifting
(`PaperLib.Topology.HasWeakUniquePathHomotopyLifting`), the homotopically path lifting property
(`PaperLib.Topology.HasHomotopicallyPathLiftingProperty`), and homotopically lifting functions
(`PaperLib.Topology.IsHomotopicallyLiftingFunction`). All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Topology.HasUniquePathLifting`: unique path lifting (`UPL`), where continuous paths in
  the total space with equal projections and initial points coincide.
* `PaperLib.Topology.HasWeakUniquePathHomotopyLifting`: weak unique path homotopy lifting (`WUPHL`),
  where base path homotopies lift to endpoint-relative path homotopies.
* `PaperLib.Topology.HasHomotopicallyPathLiftingProperty`: homotopically path lifting (`HPL`),
  where every base path lifts to a total-space path whose projection is homotopic relative to
  `{0, 1}`.
* `PaperLib.Topology.IsHomotopicallyLiftingFunction`: continuous homotopically lifting functions on
  `TauCeti.MappingPathSpace`.

## Main results

* `PaperLib.Topology.HasUniquePathLifting.eq_of_fiberHomotopic`,
  `PaperLib.Topology.IsHurewiczFibration.of_isHFibration_of_hasUniquePathLifting`, and
  `PaperLib.Topology.IsHFibration.hasUniquePathLifting_iff_fiber_const`: fiber-homotopy
  rigidity, upgrade of an h-fibration with `UPL` to a Hurewicz fibration, and the
  constant-fiber-path characterization.
* `PaperLib.Topology.IsHFibration.hasWeakUniquePathHomotopyLifting_iff_fiber_loops`,
  `PaperLib.Topology.HasWeakUniquePathHomotopyLifting.fiberHomotopyEquiv_iff`, permanence under
  composition, products, and disjoint unions (`comp`, `prodMap`, `sigmaMap`, `sigma`, `sigmaMk`),
  and simply-connected criteria (`hasWeakUniquePathHomotopyLifting_of_simplyConnectedSpace`,
  `hasWeakUniquePathHomotopyLifting_fst_of_simplyConnectedSpace`).
* `PaperLib.Topology.IsHFibration.hasHomotopicallyPathLiftingProperty`,
  `PaperLib.Topology.IsHFibration.exists_path_homotopic_lift`, and
  `PaperLib.Topology.IsHFibration.exists_homotopicallyLiftingFunction`: `HPL` and existence of a
  homotopically lifting function for h-fibrations.

## References

* Albrecht Dold, *Partitions of Unity in the Theory of Fibrations*, Annals of Mathematics **78**
  (1963), 223–255, `doi:10.2307/1970341`.
* Albrecht Dold, *Lectures on Algebraic Topology*, Springer-Verlag, Berlin, 1995,
  `doi:10.1007/978-3-642-67821-9`.
* Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, `ISBN 0-521-79540-0`.
* Tammo tom Dieck, *Algebraic Topology*, European Mathematical Society, Zürich, 2008,
  `doi:10.4171/048`.

## Tags

Dold fibration, h-fibration, unique path lifting, homotopy lifting, lifting function
-/

public section

open TauCeti unitInterval

universe w u u' v v'

namespace PaperLib

namespace Topology

open _root_.Topology

/-! ### Unique path lifting -/

section UniquePathLifting

variable {E : Type u} {B : Type v} [TopologicalSpace E]

/-- A map `p : E → B` has the **unique path lifting property** (`UPL`) if any two continuous
paths in `E` with the same composition under `p` and the same starting point are equal. -/
@[expose] def HasUniquePathLifting (p : E → B) : Prop :=
  ∀ α α' : C(I, E), p ∘ α = p ∘ α' → α 0 = α' 0 → α = α'

/-- Definitional unfolding of `PaperLib.Topology.HasUniquePathLifting`. -/
theorem hasUniquePathLifting_def (p : E → B) :
    HasUniquePathLifting p =
      (∀ α α' : C(I, E), p ∘ α = p ∘ α' → α 0 = α' 0 → α = α') :=
  rfl

/-- Characterization of `PaperLib.Topology.HasUniquePathLifting` in terms of `Path`s sharing
their initial endpoint. -/
theorem hasUniquePathLifting_iff_path (p : E → B) :
    HasUniquePathLifting p ↔
      ∀ {e₀ e₁ e₂ : E} (α : Path e₀ e₁) (α' : Path e₀ e₂),
        (∀ t, p (α t) = p (α' t)) → ∀ t, α t = α' t := by
  constructor
  · intro hp e₀ e₁ e₂ α α' h t
    exact DFunLike.congr_fun
      (hp α.toContinuousMap α'.toContinuousMap (funext h) (α.source.trans α'.source.symm)) t
  · intro hp α α' hcomp h0
    exact ContinuousMap.ext fun t ↦
      hp ⟨α, rfl, rfl⟩ ⟨α', h0.symm, rfl⟩ (fun s ↦ congrFun hcomp s) t

/-- Every injective map has the unique path lifting property. -/
theorem HasUniquePathLifting.of_injective {p : E → B} (hp : Function.Injective p) :
    HasUniquePathLifting p :=
  fun _ _ hcomp _ ↦ ContinuousMap.ext fun t ↦ hp (congrFun hcomp t)

end UniquePathLifting

end Topology

namespace Homeomorph

/-- A homeomorphism has the unique path lifting property. -/
theorem hasUniquePathLifting {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    (e : E ≃ₜ B) : Topology.HasUniquePathLifting e :=
  Topology.HasUniquePathLifting.of_injective e.injective

end Homeomorph

namespace Topology

open _root_.Topology

section UniquePathLiftingOps

variable {E : Type u} {B : Type v} [TopologicalSpace E]

/-- The unique path lifting property is closed under composition when the first map is continuous.
-/
theorem HasUniquePathLifting.comp [TopologicalSpace B] {C : Type*} {p : E → B} {q : B → C}
    (hq : HasUniquePathLifting q) (hp : HasUniquePathLifting p) (hpc : Continuous p) :
    HasUniquePathLifting (q ∘ p) := by
  intro α α' hcomp h0
  apply hp α α' _ h0
  let pC : C(E, B) := ⟨p, hpc⟩
  have hqcomp : q ∘ (pC.comp α) = q ∘ (pC.comp α') := by
    simpa [pC, Function.comp_assoc] using hcomp
  exact congrArg ContinuousMap.toFun (hq (pC.comp α) (pC.comp α') hqcomp (congrArg p h0))

/-- The Cartesian product of two maps with the unique path lifting property has it as well. -/
theorem HasUniquePathLifting.prodMap {E' : Type u'} {B' : Type v'} [TopologicalSpace E']
    {p : E → B} {q : E' → B'} (hp : HasUniquePathLifting p) (hq : HasUniquePathLifting q) :
    HasUniquePathLifting (Prod.map p q) := by
  intro α α' hcomp h0
  have hfst : ContinuousMap.fst.comp α = ContinuousMap.fst.comp α' :=
    hp _ _ (funext fun t ↦ congrArg Prod.fst (congrFun hcomp t)) (congrArg Prod.fst h0)
  have hsnd : ContinuousMap.snd.comp α = ContinuousMap.snd.comp α' :=
    hq _ _ (funext fun t ↦ congrArg Prod.snd (congrFun hcomp t)) (congrArg Prod.snd h0)
  exact ContinuousMap.ext fun t ↦
    Prod.ext (DFunLike.congr_fun hfst t) (DFunLike.congr_fun hsnd t)

section WithBaseTopology

variable [TopologicalSpace B]

/-- If `p` has the unique path lifting property, then any two maps fiber homotopic with respect
to `p` are equal. -/
theorem HasUniquePathLifting.eq_of_fiberHomotopic {X : Type*} [TopologicalSpace X]
    {p : C(E, B)} (hp : HasUniquePathLifting p) {f₀ f₁ : C(X, E)}
    (h : p.FiberHomotopic f₀ f₁) : f₀ = f₁ := by
  obtain ⟨F, hF⟩ := ContinuousMap.fiberHomotopic_iff_exists_homotopy.1 h
  ext x
  have hpath : (⟨fun t ↦ F (t, x), by fun_prop⟩ : C(I, E)) = ContinuousMap.const I (f₀ x) :=
    hp _ _ (funext fun t ↦ (hF x t).1) (F.apply_zero x)
  simpa using (DFunLike.congr_fun hpath 1).symm

/-- Every h-fibration with the unique path lifting property is a Hurewicz fibration. -/
theorem IsHurewiczFibration.of_isHFibration_of_hasUniquePathLifting {p : E → B}
    (hp : IsHFibration.{w} p) (hupl : HasUniquePathLifting p) :
    TauCeti.IsHurewiczFibration.{w} p := by
  refine isHurewiczFibration_iff.2 ⟨hp.continuous, fun A _ f H hH ↦ ?_⟩
  let pC : C(E, B) := ⟨p, hp.continuous⟩
  obtain ⟨G, hG, hfib⟩ :=
    (hasWeakCoveringHomotopyProperty_iff_fiberHomotopic pC).1
      (hp.hasWeakCoveringHomotopyProperty A) f H hH
  exact ⟨G, hG, fun a ↦ DFunLike.congr_fun (hupl.eq_of_fiberHomotopic hfib) a⟩

/-- An h-fibration has the unique path lifting property if and only if every continuous path in any
fiber is constant. -/
theorem IsHFibration.hasUniquePathLifting_iff_fiber_const {p : E → B} (hp : IsHFibration.{0} p) :
    HasUniquePathLifting p ↔
      ∀ {b : B} {e₀ e₁ : E} (γ : Path e₀ e₁), (∀ t, p (γ t) = b) → ∀ t, γ t = e₀ := by
  constructor
  · intro hupl b e₀ e₁ γ hγ t
    exact (hasUniquePathLifting_iff_path p).1 hupl γ (Path.refl e₀)
      (fun s ↦ (hγ s).trans (hγ 0).symm |>.trans (congrArg p γ.source)) t
  · intro hconst α β hpab h0
    ext t
    have fiber_eq : ∀ {a₀ a₁ : E} (η : C(I, E)),
        η 0 = a₀ → η 1 = a₁ → (∀ s, p (η s) = p (α t)) → a₀ = a₁ := by
      intro a₀ a₁ η hη0 hη1 hη
      have hc := hconst ⟨η, hη0, hη1⟩ hη 1
      simpa [hη1] using hc.symm
    let αt : Path (α t) (α 0) :=
      ⟨⟨fun s ↦ α (σ s * t), by fun_prop⟩, by simp, by simp⟩
    let βt : Path (α 0) (β t) :=
      ⟨⟨fun s ↦ β (s * t), by fun_prop⟩, by simpa using h0.symm, by simp⟩
    let γt : Path (α t) (β t) := αt.trans βt
    have ht : p (α t) = p (β t) := congrFun hpab t
    let δ : Path (p (α 0)) (p (α t)) := (βt.map hp.continuous).cast rfl ht
    have hγmap : ∀ s, p (γt s) = (δ.symm.trans δ) s := by
      intro s
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs
      · simpa [αt, βt, δ] using congrFun hpab _
      · rfl
    obtain ⟨F⟩ := Path.Homotopic.symm_trans δ
    obtain ⟨G, K, hG, hK⟩ := hp.hasWeakCoveringHomotopyProperty I γt.toContinuousMap
      F.toContinuousMap fun s ↦ by simpa using (hγmap s).symm
    have hpG : ∀ z, p (G z) = F z := fun z ↦ congrFun hG z
    have hk0 : α t = G (0, 0) := by
      refine (fiber_eq ⟨fun s ↦ K (s, 0), by fun_prop⟩ (by simp) (by simp [γt])
        fun s ↦ ?_).symm
      simpa using (hK 0 s).2
    have hg0 : G (0, 0) = G (1, 0) := by
      refine fiber_eq ⟨fun s ↦ G (s, 0), by fun_prop⟩ rfl rfl fun s ↦ ?_
      simp [hpG]
    have hg1 : G (1, 0) = G (1, 1) := by
      refine fiber_eq ⟨fun s ↦ G (1, s), by fun_prop⟩ rfl rfl fun s ↦ ?_
      simp [hpG]
    have hgtop : G (1, 1) = G (0, 1) := by
      refine (fiber_eq ⟨fun s ↦ G (s, 1), by fun_prop⟩ rfl rfl fun s ↦ ?_).symm
      simp [hpG]
    have hk1 : G (0, 1) = β t := by
      refine fiber_eq ⟨fun s ↦ K (s, 1), by fun_prop⟩ (by simp) (by simp [γt])
        fun s ↦ ?_
      simpa [ht] using (hK 1 s).2
    exact hk0.trans (hg0.trans (hg1.trans (hgtop.trans hk1)))

end WithBaseTopology

end UniquePathLiftingOps

/-! ### Weak unique path homotopy lifting -/

section WeakUniquePathHomotopyLifting

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- A map `p : E → B` has the **weak unique path homotopy lifting property** (`WUPHL`) if it is
continuous and whenever two paths in `E` with common endpoints have homotopic images in `B`, they
are homotopic in `E` relative to their endpoints. -/
@[expose] def HasWeakUniquePathHomotopyLifting (p : E → B) : Prop :=
  ∃ hp : Continuous p, ∀ {e₀ e₁ : E} (α β : Path e₀ e₁),
    (α.map hp).Homotopic (β.map hp) → α.Homotopic β

/-- Definitional unfolding of `PaperLib.Topology.HasWeakUniquePathHomotopyLifting`. -/
theorem hasWeakUniquePathHomotopyLifting_def (p : E → B) :
    HasWeakUniquePathHomotopyLifting p =
      (∃ hp : Continuous p, ∀ {e₀ e₁ : E} (α β : Path e₀ e₁),
        (α.map hp).Homotopic (β.map hp) → α.Homotopic β) :=
  rfl

/-- Characterization of `PaperLib.Topology.HasWeakUniquePathHomotopyLifting`. -/
@[grind =]
theorem hasWeakUniquePathHomotopyLifting_iff {p : E → B} :
    HasWeakUniquePathHomotopyLifting p ↔
      ∃ hp : Continuous p, ∀ {e₀ e₁ : E} (α β : Path e₀ e₁),
        (α.map hp).Homotopic (β.map hp) → α.Homotopic β :=
  Iff.rfl

namespace HasWeakUniquePathHomotopyLifting

/-- A map with the weak unique path homotopy lifting property is continuous. -/
@[fun_prop]
theorem continuous (h : HasWeakUniquePathHomotopyLifting p) : Continuous p :=
  h.1

/-- Path homotopies in the base between images of paths with common endpoints lift to path
homotopies in the total space. -/
theorem homotopic (h : HasWeakUniquePathHomotopyLifting p) {e₀ e₁ : E} {α β : Path e₀ e₁}
    (hαβ : (α.map h.continuous).Homotopic (β.map h.continuous)) : α.Homotopic β :=
  h.2 α β hαβ

/-- An h-fibration with the unique path lifting property has the weak unique path homotopy lifting
property. -/
theorem of_hasUniquePathLifting (hp : HasUniquePathLifting p) (hfib : IsHFibration.{0} p) :
    HasWeakUniquePathHomotopyLifting p := by
  refine ⟨hfib.continuous, fun {e₀ e₁} α β hαβ ↦ ?_⟩
  have hlp := (IsHurewiczFibration.of_isHFibration_of_hasUniquePathLifting hfib hp)
    |>.hasHomotopyLiftingProperty I
  obtain ⟨F⟩ := hαβ
  obtain ⟨G, hG, hG0⟩ := hlp α.toContinuousMap F.toContinuousMap fun s ↦ F.apply_zero s
  have hpG : ∀ z, p (G z) = F z := fun z ↦ congrFun hG z
  have hleft : ∀ t, G (t, 0) = e₀ := fun t ↦ by
    have hconst := hp ⟨fun u ↦ G (u, 0), by fun_prop⟩ (ContinuousMap.const I e₀)
      (funext fun u ↦ by simp [hpG (u, 0), F.eq_fst u (.inl rfl)])
      (by simp [hG0 0])
    exact DFunLike.congr_fun hconst t
  have hright : ∀ t, G (t, 1) = e₁ := fun t ↦ by
    have hconst := hp ⟨fun u ↦ G (u, 1), by fun_prop⟩ (ContinuousMap.const I e₁)
      (funext fun u ↦ by simp [hpG (u, 1), F.eq_fst u (.inr rfl)])
      (by simp [hG0 1])
    exact DFunLike.congr_fun hconst t
  have htop : ∀ s, G (1, s) = β s := fun s ↦ by
    have hpath := hp ⟨fun u ↦ G (1, u), by fun_prop⟩ β.toContinuousMap
      (funext fun u ↦ by simp [hpG (1, u), F.apply_one u])
      ((hleft 1).trans β.source.symm)
    exact DFunLike.congr_fun hpath s
  exact Path.homotopic_of_continuous_square G G.continuous hG0 htop hleft hright

end HasWeakUniquePathHomotopyLifting

private theorem path_homotopic_unitSquare {a b : I × I} (p q : Path a b) : p.Homotopic q :=
  Path.homotopic_of_continuous_square
    (fun x ↦ (Set.Icc.convexComb (p x.2).1 (q x.2).1 x.1,
      Set.Icc.convexComb (p x.2).2 (q x.2).2 x.1))
    (by fun_prop) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)

private def squareLeftEdge {X : Type*} [TopologicalSpace X] (S : C(I × I, X)) :
    Path (S (0, 0)) (S (0, 1)) :=
  ⟨⟨fun s ↦ S (0, s), by fun_prop⟩, rfl, rfl⟩

private def squareBotEdge {X : Type*} [TopologicalSpace X] (S : C(I × I, X)) :
    Path (S (0, 0)) (S (1, 0)) :=
  ⟨⟨fun t ↦ S (t, 0), by fun_prop⟩, rfl, rfl⟩

private def squareRightEdge {X : Type*} [TopologicalSpace X] (S : C(I × I, X)) :
    Path (S (1, 0)) (S (1, 1)) :=
  ⟨⟨fun s ↦ S (1, s), by fun_prop⟩, rfl, rfl⟩

private def squareTopEdge {X : Type*} [TopologicalSpace X] (S : C(I × I, X)) :
    Path (S (0, 1)) (S (1, 1)) :=
  ⟨⟨fun t ↦ S (t, 1), by fun_prop⟩, rfl, rfl⟩

private theorem squareLeftEdge_homotopic {X : Type*} [TopologicalSpace X] (S : C(I × I, X)) :
    (squareLeftEdge S).Homotopic
      (((squareBotEdge S).trans (squareRightEdge S)).trans (squareTopEdge S).symm) := by
  let pL : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun s ↦ (0, s), by fun_prop⟩, rfl, rfl⟩
  let pB : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t ↦ (t, 0), by fun_prop⟩, rfl, rfl⟩
  let pR : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun s ↦ (1, s), by fun_prop⟩, rfl, rfl⟩
  let pT : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t ↦ (t, 1), by fun_prop⟩, rfl, rfl⟩
  have hmap := (path_homotopic_unitSquare pL ((pB.trans pR).trans pT.symm)).map S
  have hl : pL.map S.continuous = squareLeftEdge S := rfl
  have hb : pB.map S.continuous = squareBotEdge S := rfl
  have hri : pR.map S.continuous = squareRightEdge S := rfl
  have ht : pT.symm.map S.continuous = (squareTopEdge S).symm := rfl
  simpa only [Path.map_trans, hl, hb, hri, ht] using hmap

/-- An h-fibration has the weak unique path homotopy lifting property if and only if every loop
in `E` whose image lies in a single fiber of `p` is nullhomotopic in `E`. -/
theorem IsHFibration.hasWeakUniquePathHomotopyLifting_iff_fiber_loops (hp : IsHFibration.{0} p) :
    HasWeakUniquePathHomotopyLifting p ↔
      ∀ {b : B} {e : E} (γ : Path e e), (∀ t, p (γ t) = b) → γ.Homotopic (Path.refl e) := by
  constructor
  · intro hwuphl b e γ hγ
    refine hwuphl.homotopic ?_
    have hmap : γ.map hwuphl.continuous = (Path.refl e).map hwuphl.continuous := by
      ext t
      simpa using (hγ t).trans (hγ 0).symm
    rw [hmap]
  · intro hloops
    refine ⟨hp.continuous, fun {e₀ e₁} α β hαβ ↦ Path.Homotopic.of_trans_symm ?_⟩
    let γ : Path e₀ e₀ := α.trans β.symm
    have hγnull : (γ.map hp.continuous).Homotopic (Path.refl (p e₀)) := by
      have h1 : (γ.map hp.continuous).Homotopic
          ((β.map hp.continuous).trans (β.map hp.continuous).symm) := by
        simpa [γ] using hαβ.hcomp (.refl (β.map hp.continuous).symm)
      exact h1.trans (Path.Homotopic.trans_symm (β.map hp.continuous))
    obtain ⟨F⟩ := hγnull
    obtain ⟨G, K, hG, hK⟩ := hp.hasWeakCoveringHomotopyProperty I γ.toContinuousMap
      F.toContinuousMap fun s ↦ by simp
    let Krev : C(I × I, E) := K.toContinuousMap.comp ⟨fun q ↦ (σ q.1, q.2), by fun_prop⟩
    have hK0 : e₀ = Krev (0, 0) := by simp [Krev]
    have hK1 : e₀ = Krev (0, 1) := by simp [Krev]
    let eBotK : Path e₀ (G (0, 0)) := (squareBotEdge Krev).cast hK0 (by simp [Krev])
    let eTopK : Path (G (0, 1)) e₀ := (squareTopEdge Krev).symm.cast (by simp [Krev]) hK1
    let gEdge : Path (G (0, 0)) (G (0, 1)) :=
      ((squareBotEdge G).trans (squareRightEdge G)).trans (squareTopEdge G).symm
    have hKsq : γ.Homotopic ((eBotK.trans (squareLeftEdge G)).trans eTopK) := by
      have hKraw := (squareLeftEdge_homotopic Krev).pathCast hK0 hK1
      have hlhs : (squareLeftEdge Krev).cast hK0 hK1 = γ := by
        ext s; simp [squareLeftEdge, Krev]
      have hrhs : ((((squareBotEdge Krev).trans (squareRightEdge Krev)).trans
          (squareTopEdge Krev).symm).cast hK0 hK1) =
          (eBotK.trans (squareLeftEdge G)).trans eTopK := by
        ext s
        simp only [Path.cast_coe, Path.trans_apply, eBotK, eTopK,
          squareBotEdge, squareRightEdge, squareLeftEdge, squareTopEdge, Krev]
        split_ifs <;> simp
      rwa [hlhs, hrhs] at hKraw
    have hGsq : (squareLeftEdge G).Homotopic gEdge := squareLeftEdge_homotopic G
    let δ : Path e₀ e₀ := (eBotK.trans gEdge).trans eTopK
    have hγδ : γ.Homotopic δ :=
      hKsq.trans (((Path.Homotopic.refl eBotK).hcomp hGsq).hcomp (.refl eTopK))
    have hpG : ∀ z, p (G z) = F z := fun z ↦ congrFun hG z
    have hδfiber : ∀ t, p (δ t) = p e₀ := by
      intro t
      simp only [δ, gEdge, Path.trans_apply]
      split_ifs
      · simpa [eBotK, squareBotEdge, Krev] using (hK 0 _).2
      · simp [squareBotEdge, hpG]
      · simp [squareRightEdge, hpG]
      · simp [squareTopEdge, hpG]
      · simpa [eTopK, squareTopEdge, Krev] using (hK 1 _).2
    exact hγδ.trans (hloops δ hδfiber)

end WeakUniquePathHomotopyLifting

section FiberHomotopyEquivWUPHL

variable {E₁ : Type u} {E₂ : Type u'} {B : Type v}
  [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace B]

/-- The weak unique path homotopy lifting property is invariant under fiber homotopy equivalence.
-/
theorem HasWeakUniquePathHomotopyLifting.of_fiberHomotopyEquiv
    {p₁ : C(E₁, B)} {p₂ : C(E₂, B)}
    (hp₂ : HasWeakUniquePathHomotopyLifting p₂) (Φ : FiberHomotopyEquiv p₁ p₂) :
    HasWeakUniquePathHomotopyLifting p₁ := by
  refine ⟨p₁.continuous, fun {e₀ e₁} α β hαβ ↦ ?_⟩
  have hf_eq : ∀ {a₀ a₁ : E₁} (δ : Path a₀ a₁),
      ((δ.map Φ.toFun.continuous).map hp₂.continuous).cast
        (DFunLike.congr_fun Φ.comp_toFun a₀).symm (DFunLike.congr_fun Φ.comp_toFun a₁).symm =
        δ.map p₁.continuous := by
    intro a₀ a₁ δ
    ext t
    exact DFunLike.congr_fun Φ.comp_toFun (δ t)
  have hf_hom : (α.map Φ.toFun.continuous).Homotopic (β.map Φ.toFun.continuous) := by
    refine hp₂.homotopic ?_
    rwa [← hf_eq α, ← hf_eq β] at hαβ
  have hgf : (α.map (Φ.invFun.comp Φ.toFun).continuous).Homotopic
      (β.map (Φ.invFun.comp Φ.toFun).continuous) := by
    simpa [Path.map_map] using hf_hom.map Φ.invFun
  obtain ⟨H⟩ := Φ.left_inv
  have hαnat :
      ((α.map (Φ.invFun.comp Φ.toFun).continuous).trans (H.toHomotopy.evalAt e₁)).Homotopic
        ((H.toHomotopy.evalAt e₀).trans α) := by
    simpa [Path.map_id] using Path.Homotopic.map_trans_evalAt H.toHomotopy α
  have hβnat :
      ((β.map (Φ.invFun.comp Φ.toFun).continuous).trans (H.toHomotopy.evalAt e₁)).Homotopic
        ((H.toHomotopy.evalAt e₀).trans β) := by
    simpa [Path.map_id] using Path.Homotopic.map_trans_evalAt H.toHomotopy β
  exact Path.Homotopic.trans_left_cancel
    (hαnat.symm.trans ((hgf.hcomp (.refl (H.toHomotopy.evalAt e₁))).trans hβnat))

/-- Fiber homotopy equivalent maps simultaneously satisfy or fail to satisfy the weak unique path
homotopy lifting property. -/
theorem HasWeakUniquePathHomotopyLifting.fiberHomotopyEquiv_iff
    {p₁ : C(E₁, B)} {p₂ : C(E₂, B)} (Φ : FiberHomotopyEquiv p₁ p₂) :
    HasWeakUniquePathHomotopyLifting p₁ ↔ HasWeakUniquePathHomotopyLifting p₂ :=
  ⟨fun h ↦ h.of_fiberHomotopyEquiv Φ.symm, fun h ↦ h.of_fiberHomotopyEquiv Φ⟩

end FiberHomotopyEquivWUPHL

section WeakUniquePathHomotopyLiftingOps

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

namespace HasWeakUniquePathHomotopyLifting

private theorem pathHomotopic_prod {E' : Type u'} [TopologicalSpace E']
    {e₀ e₁ : E} {e₀' e₁' : E'} {α₁ β₁ : Path e₀ e₁} {α₂ β₂ : Path e₀' e₁'}
    (h₁ : α₁.Homotopic β₁) (h₂ : α₂.Homotopic β₂) :
    (α₁.prod α₂).Homotopic (β₁.prod β₂) :=
  Quotient.exact (congrArg₂ Path.Homotopic.prod (Quotient.sound h₁) (Quotient.sound h₂))

/-- The weak unique path homotopy lifting property is closed under composition. -/
theorem comp {C : Type*} [TopologicalSpace C] {q : B → C}
    (hq : HasWeakUniquePathHomotopyLifting q) (hp : HasWeakUniquePathHomotopyLifting p) :
    HasWeakUniquePathHomotopyLifting (q ∘ p) := by
  refine ⟨hq.continuous.comp hp.continuous, fun {e₀ e₁} α β hαβ ↦ ?_⟩
  refine hp.homotopic (hq.homotopic ?_)
  simpa [Path.map_map] using hαβ

/-- The weak unique path homotopy lifting property is closed under Cartesian products. -/
theorem prodMap {E' : Type u'} {B' : Type v'} [TopologicalSpace E'] [TopologicalSpace B']
    {q : E' → B'} (hp : HasWeakUniquePathHomotopyLifting p)
    (hq : HasWeakUniquePathHomotopyLifting q) :
    HasWeakUniquePathHomotopyLifting (Prod.map p q) := by
  refine ⟨hp.continuous.prodMap hq.continuous, fun {x₀ x₁} α β hαβ ↦ ?_⟩
  rcases x₀ with ⟨e₀, e₀'⟩
  rcases x₁ with ⟨e₁, e₁'⟩
  have hα₁ : (α.map continuous_fst).map hp.continuous =
      (α.map (hp.continuous.prodMap hq.continuous)).map continuous_fst := by
    ext t; rfl
  have hβ₁ : (β.map continuous_fst).map hp.continuous =
      (β.map (hp.continuous.prodMap hq.continuous)).map continuous_fst := by
    ext t; rfl
  have hα₂ : (α.map continuous_snd).map hq.continuous =
      (α.map (hp.continuous.prodMap hq.continuous)).map continuous_snd := by
    ext t; rfl
  have hβ₂ : (β.map continuous_snd).map hq.continuous =
      (β.map (hp.continuous.prodMap hq.continuous)).map continuous_snd := by
    ext t; rfl
  have h₁ : ((α.map continuous_fst).map hp.continuous).Homotopic
      ((β.map continuous_fst).map hp.continuous) := by
    rw [hα₁, hβ₁]
    exact hαβ.map ContinuousMap.fst
  have h₂ : ((α.map continuous_snd).map hq.continuous).Homotopic
      ((β.map continuous_snd).map hq.continuous) := by
    rw [hα₂, hβ₂]
    exact hαβ.map ContinuousMap.snd
  have hprod := pathHomotopic_prod (hp.homotopic h₁) (hq.homotopic h₂)
  have hαp : (α.map continuous_fst).prod (α.map continuous_snd) = α := by ext t <;> rfl
  have hβp : (β.map continuous_fst).prod (β.map continuous_snd) = β := by ext t <;> rfl
  rwa [hαp, hβp] at hprod

end HasWeakUniquePathHomotopyLifting

/-- Every continuous map out of a simply connected space has the weak unique path homotopy lifting
property. -/
theorem hasWeakUniquePathHomotopyLifting_of_simplyConnectedSpace [SimplyConnectedSpace E]
    (hp : Continuous p) : HasWeakUniquePathHomotopyLifting p :=
  ⟨hp, fun α β _ ↦ SimplyConnectedSpace.paths_homotopic α β⟩

/-- A product projection `B × F → B` with simply connected fiber `F` has the weak unique path
homotopy lifting property. -/
theorem hasWeakUniquePathHomotopyLifting_fst_of_simplyConnectedSpace
    (F : Type u') [TopologicalSpace F] [SimplyConnectedSpace F] :
    HasWeakUniquePathHomotopyLifting (Prod.fst : B × F → B) := by
  refine ⟨continuous_fst, fun {x₀ x₁} α β hαβ ↦ ?_⟩
  rcases x₀ with ⟨b₀, f₀⟩
  rcases x₁ with ⟨b₁, f₁⟩
  have h₁ : (α.map continuous_fst).Homotopic (β.map continuous_fst) := hαβ
  have h₂ : (α.map continuous_snd).Homotopic (β.map continuous_snd) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hprod := HasWeakUniquePathHomotopyLifting.pathHomotopic_prod h₁ h₂
  have hαp : (α.map continuous_fst).prod (α.map continuous_snd) = α := by ext t <;> rfl
  have hβp : (β.map continuous_fst).prod (β.map continuous_snd) = β := by ext t <;> rfl
  rwa [hαp, hβp] at hprod

end WeakUniquePathHomotopyLiftingOps

section WeakUniquePathHomotopyLiftingSigma

namespace HasWeakUniquePathHomotopyLifting

/-- Every summand inclusion `E i → Σ j, E j` has the weak unique path homotopy lifting property.
-/
theorem sigmaMk {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)] (i : ι) :
    HasWeakUniquePathHomotopyLifting (Sigma.mk i : E i → Σ j, E j) := by
  refine ⟨continuous_sigmaMk, fun {e₀ e₁} α β hαβ ↦ ?_⟩
  obtain ⟨F⟩ := hαβ
  obtain ⟨k, g, hg⟩ := ContinuousMap.exists_lift_sigma F.toContinuousMap
  have hk0 : F (0, 0) = ⟨k, g (0, 0)⟩ := DFunLike.congr_fun hg (0, 0)
  have hfst : k = i := by
    have h0 : F (0, 0) = ⟨i, e₀⟩ := by simp
    exact congrArg Sigma.fst (hk0.symm.trans h0)
  let g' : C(I × I, E i) := ⟨fun z ↦ hfst ▸ g z, by cases hfst; exact g.continuous⟩
  have hF : ∀ z, F z = ⟨i, g' z⟩ := fun z ↦
    (DFunLike.congr_fun hg z).trans (by cases hfst; rfl)
  refine Path.homotopic_of_continuous_square g' g'.continuous
    (fun s ↦ sigma_mk_injective ((hF (0, s)).symm.trans (F.apply_zero s)))
    (fun s ↦ sigma_mk_injective ((hF (1, s)).symm.trans (F.apply_one s)))
    (fun t ↦ sigma_mk_injective ((hF (t, 0)).symm.trans (F.source t)))
    (fun t ↦ sigma_mk_injective ((hF (t, 1)).symm.trans (F.target t)))

/-- The fold map `Σ i, E i → B` of a family of maps with the weak unique path homotopy lifting
property has it as well. -/
theorem sigma {ι : Type*} {E : ι → Type*} [∀ i, TopologicalSpace (E i)]
    {B : Type v} [TopologicalSpace B]
    {p : ∀ i, E i → B} (hp : ∀ i, HasWeakUniquePathHomotopyLifting (p i)) :
    HasWeakUniquePathHomotopyLifting (fun x : Σ i, E i ↦ p x.1 x.2) := by
  let pSigma : (Σ i, E i) → B := fun x ↦ p x.1 x.2
  have hpCont : Continuous pSigma := continuous_sigma fun i ↦ (hp i).continuous
  refine ⟨hpCont, fun {x₀ x₁} α β hαβ ↦ ?_⟩
  rcases x₀ with ⟨i, e₀⟩
  rcases x₁ with ⟨j, e₁⟩
  obtain rfl : i = j := α.sigma_fst_eq
  obtain ⟨α', hα'⟩ := α.exists_map_sigmaMk_eq
  obtain ⟨β', hβ'⟩ := β.exists_map_sigmaMk_eq
  have hmap : (α'.map (hp i).continuous).Homotopic (β'.map (hp i).continuous) := by
    have hαmap : α'.map (hp i).continuous = α.map hpCont := by
      ext t; rw [← hα']; rfl
    have hβmap : β'.map (hp i).continuous = β.map hpCont := by
      ext t; rw [← hβ']; rfl
    rwa [hαmap, hβmap]
  have h' := ((hp i).homotopic hmap).map ⟨Sigma.mk i, continuous_sigmaMk⟩
  simpa [hα', hβ'] using h'

/-- The disjoint union `Sigma.map id p : (Σ i, E i) → (Σ i, B i)` of maps with the weak unique
path homotopy lifting property has it as well. -/
theorem sigmaMap {ι : Type*} {E B : ι → Type*} [∀ i, TopologicalSpace (E i)]
    [∀ i, TopologicalSpace (B i)] {p : ∀ i, E i → B i}
    (hp : ∀ i, HasWeakUniquePathHomotopyLifting (p i)) :
    HasWeakUniquePathHomotopyLifting (Sigma.map id p) := by
  have h : Sigma.map id p = fun x : Σ i, E i ↦ Sigma.mk x.1 (p x.1 x.2) :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [h]
  exact HasWeakUniquePathHomotopyLifting.sigma (p := fun i e ↦ (⟨i, p i e⟩ : Σ j, B j))
    fun i ↦ (HasWeakUniquePathHomotopyLifting.sigmaMk i).comp (hp i)

end HasWeakUniquePathHomotopyLifting

end WeakUniquePathHomotopyLiftingSigma

/-! ### Homotopically path lifting and homotopically lifting functions -/

section HomotopicallyPathLifting

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}

/-- A map `p : E → B` has the **homotopically path lifting property** (`HPL`) if it is continuous
and every path `α` in `B` starting at `p e` lifts to a continuous path `αtilde` in `E` starting at
`e` whose image under `p` is homotopic to `α` relative to `{0, 1}`. -/
@[expose] def HasHomotopicallyPathLiftingProperty (p : E → B) : Prop :=
  ∃ hp : Continuous p, ∀ (b : B) (e : E), p e = b → ∀ {b' : B} (α : Path b b'),
    ∃ αtilde : C(I, E), αtilde 0 = e ∧
      ((ContinuousMap.mk p hp).comp αtilde).HomotopicRel α.toContinuousMap {0, 1}

/-- Definitional unfolding of `PaperLib.Topology.HasHomotopicallyPathLiftingProperty`. -/
theorem hasHomotopicallyPathLiftingProperty_def (p : E → B) :
    HasHomotopicallyPathLiftingProperty p =
      (∃ hp : Continuous p, ∀ (b : B) (e : E), p e = b → ∀ {b' : B} (α : Path b b'),
        ∃ αtilde : C(I, E), αtilde 0 = e ∧
          ((ContinuousMap.mk p hp).comp αtilde).HomotopicRel α.toContinuousMap {0, 1}) :=
  rfl

/-- A map with the homotopically path lifting property is continuous. -/
@[fun_prop]
theorem HasHomotopicallyPathLiftingProperty.continuous
    (h : HasHomotopicallyPathLiftingProperty p) : Continuous p :=
  h.1

/-- From the homotopically path lifting property, every path `α : Path (p e) b'` lifts to a path
`γ : Path e e'` with `p e' = b'` whose image under `p` is path homotopic to `α`. -/
theorem HasHomotopicallyPathLiftingProperty.exists_path_homotopic_lift
    (h : HasHomotopicallyPathLiftingProperty p) {e : E} {b' : B} (α : Path (p e) b') :
    ∃ (e' : E) (he' : p e' = b') (γ : Path e e'),
      ((γ.map h.continuous).cast rfl he'.symm).Homotopic α := by
  obtain ⟨αtilde, h0, hhom⟩ := h.2 (p e) e rfl α
  have h1 : p (αtilde 1) = b' := (hhom.fst_eq_snd (.inr rfl)).trans α.target
  refine ⟨αtilde 1, h1, ⟨αtilde, h0, rfl⟩, ?_⟩
  obtain ⟨F⟩ := hhom
  exact ⟨F⟩

private theorem homotopicRel_trans_refl_lift {p : C(E, B)} {e g0 g1 : E} {ω : C(I, B)}
    (hω : ω 0 = p e) (γ : Path e g0) (g : Path g0 g1)
    (hγ : ∀ s, p (γ s) = p e) (hg : ∀ s, p (g s) = ω s) :
    (p.comp (γ.trans g).toContinuousMap).HomotopicRel ω {0, 1} := by
  let ωp : Path (p e) (ω 1) := ⟨ω, hω, rfl⟩
  have h1 : p.comp (γ.trans g).toContinuousMap = ((Path.refl (p e)).trans ωp).toContinuousMap := by
    ext s
    simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, Path.trans_apply]
    split_ifs
    · simpa using hγ _
    · simpa [ωp] using hg _
  have hhom : (((Path.refl (p e)).trans ωp).toContinuousMap).HomotopicRel ω {0, 1} :=
    Path.Homotopic.refl_trans ωp
  rwa [← h1] at hhom

/-- Every h-fibration has the homotopically path lifting property. -/
theorem IsHFibration.hasHomotopicallyPathLiftingProperty (hp : IsHFibration.{0} p) :
    HasHomotopicallyPathLiftingProperty p := by
  refine ⟨hp.continuous, fun b e he b' α ↦ ?_⟩
  let pC : C(E, B) := ⟨p, hp.continuous⟩
  obtain ⟨G, K, hG, hK⟩ := hp.hasWeakCoveringHomotopyProperty PUnit
    (ContinuousMap.const PUnit e) ⟨fun z ↦ α z.1, by fun_prop⟩
    fun _ ↦ α.source.trans he.symm
  let γ : Path e (G (0, PUnit.unit)) :=
    ⟨⟨fun s ↦ K (σ s, PUnit.unit), by fun_prop⟩, by simp, by simp⟩
  let g : Path (G (0, PUnit.unit)) (G (1, PUnit.unit)) :=
    ⟨⟨fun s ↦ G (s, PUnit.unit), by fun_prop⟩, rfl, rfl⟩
  refine ⟨(γ.trans g).toContinuousMap, Path.source _, ?_⟩
  exact homotopicRel_trans_refl_lift (p := pC) (α.source.trans he.symm) γ g
    (fun s ↦ (hK PUnit.unit (σ s)).2) (fun s ↦ congrFun hG (s, PUnit.unit))

/-- An h-fibration lifts any path `α : Path (p e) b'` to a path `γ : Path e e'` with `p e' = b'`
whose image under `p` is path homotopic to `α`. -/
theorem IsHFibration.exists_path_homotopic_lift (hp : IsHFibration.{0} p) {e : E} {b' : B}
    (α : Path (p e) b') :
    ∃ (e' : E) (he' : p e' = b') (γ : Path e e'),
      ((γ.map hp.continuous).cast rfl he'.symm).Homotopic α :=
  (IsHFibration.hasHomotopicallyPathLiftingProperty hp).exists_path_homotopic_lift α

end HomotopicallyPathLifting

section HomotopicallyLiftingFunction

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A continuous map `l : MappingPathSpace p → C(I, E)` is a **homotopically lifting function**
for `p : C(E, B)` if for every `(e, ω) ∈ MappingPathSpace p`, `l (e, ω)` starts at `e` and
`p ∘ l (e, ω)` is homotopic to `ω` relative to `{0, 1}`. -/
@[expose] def IsHomotopicallyLiftingFunction (p : C(E, B))
    (l : C(MappingPathSpace p, C(I, E))) : Prop :=
  ∀ x : MappingPathSpace p, l x 0 = x.val.1 ∧ (p.comp (l x)).HomotopicRel x.val.2 {0, 1}

/-- Definitional unfolding of `PaperLib.Topology.IsHomotopicallyLiftingFunction`. -/
theorem isHomotopicallyLiftingFunction_def (p : C(E, B))
    (l : C(MappingPathSpace p, C(I, E))) :
    IsHomotopicallyLiftingFunction p l =
      (∀ x : MappingPathSpace p, l x 0 = x.val.1 ∧
        (p.comp (l x)).HomotopicRel x.val.2 {0, 1}) :=
  rfl

/-- Characterization of `PaperLib.Topology.IsHomotopicallyLiftingFunction`. -/
@[grind =]
theorem isHomotopicallyLiftingFunction_iff (p : C(E, B))
    (l : C(MappingPathSpace p, C(I, E))) :
    IsHomotopicallyLiftingFunction p l ↔
      ∀ x : MappingPathSpace p, l x 0 = x.val.1 ∧
        (p.comp (l x)).HomotopicRel x.val.2 {0, 1} :=
  Iff.rfl

namespace IsHomotopicallyLiftingFunction

/-- The lifted path produced by a homotopically lifting function starts at the supplied point. -/
theorem apply_zero {p : C(E, B)} {l : C(MappingPathSpace p, C(I, E))}
    (hl : IsHomotopicallyLiftingFunction p l) (x : MappingPathSpace p) : l x 0 = x.val.1 :=
  (hl x).1

/-- The projection of a lifted path produced by a homotopically lifting function is homotopic to
the base path relative to `{0, 1}`. -/
theorem homotopicRel {p : C(E, B)} {l : C(MappingPathSpace p, C(I, E))}
    (hl : IsHomotopicallyLiftingFunction p l) (x : MappingPathSpace p) :
    (p.comp (l x)).HomotopicRel x.val.2 {0, 1} :=
  (hl x).2

end IsHomotopicallyLiftingFunction

/-- Every h-fibration for test spaces in `Type (max u v)` admits a homotopically lifting function.
-/
theorem IsHFibration.exists_homotopicallyLiftingFunction {p : C(E, B)}
    (hp : IsHFibration.{max u v} p) :
    ∃ l : C(MappingPathSpace p, C(I, E)), IsHomotopicallyLiftingFunction p l := by
  let H : C(I × MappingPathSpace p, B) := ⟨fun z ↦ z.2.val.2 z.1, by fun_prop⟩
  obtain ⟨G, K, hG, hK⟩ := hp.hasWeakCoveringHomotopyProperty (MappingPathSpace p)
    (MappingPathSpace.proj p) H fun x ↦ by simp [H, x.property]
  let γ : ∀ x : MappingPathSpace p, Path x.val.1 (G (0, x)) := fun x ↦
    ⟨⟨fun s ↦ K (σ s, x), by fun_prop⟩, by simp, by simp⟩
  let g : ∀ x : MappingPathSpace p, Path (G (0, x)) (G (1, x)) := fun x ↦
    ⟨⟨fun s ↦ G (s, x), by fun_prop⟩, rfl, rfl⟩
  have hγcont : Continuous ↿γ := by
    change Continuous fun z : MappingPathSpace p × I ↦ K (σ z.2, z.1)
    fun_prop
  have hgcont : Continuous ↿g := by
    change Continuous fun z : MappingPathSpace p × I ↦ G (z.2, z.1)
    fun_prop
  let l : C(MappingPathSpace p, C(I, E)) :=
    ⟨fun x ↦ ((γ x).trans (g x)).toContinuousMap,
      ContinuousMap.continuous_of_continuous_uncurry _
        (Path.trans_continuous_family γ hγcont g hgcont)⟩
  refine ⟨l, fun x ↦ ⟨Path.source _, ?_⟩⟩
  exact homotopicRel_trans_refl_lift x.property (γ x) (g x)
    (fun s ↦ by simpa [γ] using (hK x (σ s)).2) (fun s ↦ congrFun hG (s, x))

end HomotopicallyLiftingFunction

end Topology

end PaperLib
