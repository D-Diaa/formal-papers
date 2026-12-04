/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ArithmeticGroupHomology
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarDeloopingHomology
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FiniteTypeCW
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Homology
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Homotopy.NConnectedCover

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Finiteness
import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
import TauCeti.AlgebraicTopology.ClassifyingSpace.Prod
import TauCeti.AlgebraicTopology.ClassifyingSpace.Torus
import TauCeti.AlgebraicTopology.EilenbergMacLane.Existence
import TauCeti.AlgebraicTopology.EilenbergMacLane.Uniqueness
import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Singular.Kunneth.Sequence
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Homotopy.HomotopyGroup.PathComponent

/-!
# Serre's Finitely Generated Homotopy Theorem (`C_FG`) and Quillen's Finite Generation Theorem

Proves Serre's Finitely Generated Homotopy Theorem for the Serre class `C_FG` of finitely
generated abelian groups and applies it to arithmetic special and general linear groups over rings
of integers of number fields:

1. **The Serre Class `C_FG`** (re-exported from `SerreClassFG`): `isFinitelyGenerated` on
   `AddCommGrpCat.{u}` and `isFinitelyGeneratedMod` on `ModuleCat.{u} ℤ`, closed under subobjects,
   quotients, extensions, finite coproducts, tensor products, and `Tor_1`.
2. **Homology of Eilenberg--Mac Lane Spaces (`addGroupFG_singularHomology_eilenbergMacLane`)**:
   for every finitely generated abelian group `A`, every integer `m ≥ 1`, every Eilenberg--Mac Lane
   space `Y` of type `K(Multiplicative A, m)`, and every degree `q : ℕ`, the integral singular
   homology `H_q(Y; ℤ)` is finitely generated. Proved for `m = 1` from the structure theorem for
   finitely generated abelian groups together with the integral Künneth exact sequence, and for
   `m → m + 1` via the simplicial bar delooping spectral sequence (`BarDeloopingHomology`) and weak
   homotopy uniqueness of `K(A, m + 1)`.
3. **Serre's Finitely Generated Homotopy Theorem (`addGroupFG_homotopyGroup_of_fg_homology`,
   `groupFG_homotopyGroup_of_fg_homology`)**: if `X : TopCat.{0}` is simply connected and
   `H_q(X; ℤ)` is finitely generated for all `q ≤ n` (in particular for all `q ≤ n + 1`), then
   `π_q(X, x₀)` is finitely generated for all `q ≤ n`, proved by induction along the Whitehead
   tower `nConnectedCover k X x₀` using the absolute Hurewicz theorem and finite-type CW
   approximation (`FiniteTypeCW`).
4. **Quillen's Finite Generation Theorem (`addGroupFG_homotopyGroup_of_sl_homology`,
   `addGroupFG_homotopyGroup_of_arithHomology`)**: for every number field `F₀`, rank `1 ≤ N`, and
   simply connected space `Y : TopCat.{0}` whose integral homology agrees with
   `H_q(SL_N(𝓞 F₀); ℤ)` (or `ArithHomology F₀ N q` for `GL_N(𝓞 F₀)`), every homotopy group
   `π_q(Y, y₀)` is finitely generated (applicable in particular to Quillen's plus construction
   `B(SL_N(𝓞 F₀))^+`).
5. **Ground Witnesses and Sharpness Counterexamples**: establishes finite generation of every
   homotopy group `π_q(S²)` of the two-sphere, every homology group `H_q(K(ℤ, 2); ℤ)`, and every
   `H_q(SL_2(𝓞 ℚ); ℤ)`, and proves sharpness via `K(ℚ, 2)` and `⨁_{ℕ} ZMod 2`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits MonoidalCategory NumberField Opposite
open PaperLib.Algebra.KTheory.HomologyFinGen
open PaperLib.Algebra.KTheory.KaroubiVillamayor.DeltaSimplicialGroup
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ArithmeticGroupHomology
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarDeloopingHomology
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.FiniteTypeCW
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreClassFG
open scoped DirectSum NumberField Simplicial Topology Topology.Homotopy

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreHomotopyFG

private abbrev Hℤ (q : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)

/-! ### 1. Integral Künneth Finiteness and Homology of Eilenberg--Mac Lane Spaces -/

/-- **Integral Künneth Finite Generation for Positive Degrees** (`\label{prop:ph-sfgh-kunneth}`):
if `X` and `Y` have finitely generated integral singular homology in all degrees, then so does
`X ⊗ Y` in every positive degree `m + 1`. -/
theorem isFinitelyGeneratedMod_singularHomology_prod_succ (X Y : TopCat.{0})
    (hX : ∀ p : ℕ, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (ModuleCat.of ℤ ℤ)).obj X))
    (hY : ∀ q : ℕ, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Y))
    (m : ℕ) :
    isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (m + 1)).obj (ModuleCat.of ℤ ℤ)).obj
        (X ⊗ Y)) := by
  let S := TopCat.singularHomologyKunnethUnitShortComplex ℤ X Y m
  have hSE : S.ShortExact := TopCat.singularHomologyKunnethUnitShortComplex_shortExact ℤ X Y m
  have hfin1 : Finite ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m + 1}) :=
    (((Set.finite_Iic (m + 1)).prod (Set.finite_Iic (m + 1))).subset fun x hx ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      exact ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (by omega)⟩).to_subtype
  have hfin3 : Finite ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {m}) :=
    (((Set.finite_Iic m).prod (Set.finite_Iic m)).subset fun x hx ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      exact ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (by omega)⟩).to_subtype
  have hX₁ : isFinitelyGeneratedMod S.X₁ :=
    @isFinitelyGeneratedMod_sigma _ hfin1 _ fun i ↦
      isFinitelyGeneratedMod_tensorObj (hX i.1.1) (hY i.1.2)
  have hX₃ : isFinitelyGeneratedMod S.X₃ :=
    @isFinitelyGeneratedMod_sigma _ hfin3 _ fun i ↦
      isFinitelyGeneratedMod_tor_one (hX i.1.1) (hY i.1.2)
  exact isFinitelyGeneratedMod.prop_X₂_of_shortExact hSE hX₁ hX₃

/-- **Group Homology Finite Generation for Finitely Generated Abelian Groups**
(`\label{prop:ph-sfgh-k1}`): for every finitely generated abelian group `A` and every degree
`q : ℕ`, the integral group homology `H_q(Multiplicative A; ℤ)` is finitely generated. -/
theorem isFinitelyGeneratedMod_groupHomology_of_fg (A : Type) [AddCommGroup A]
    (hA : AddGroup.FG A) (q : ℕ) :
    isFinitelyGeneratedMod (groupHomology (Rep.trivial ℤ (Multiplicative A) ℤ) q) := by
  classical
  cases q with
  | zero =>
    exact (prop_isFinitelyGeneratedMod_iff _).2
      (isHomologyFinGenAt_zero (Multiplicative A)).isTrivialHomologyFinGenAt
  | succ k =>
    obtain ⟨r, ι, _, p, hp, e, ⟨φ⟩⟩ := @AddCommGroup.equiv_free_prod_directSum_zmod A _ hA
    have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    let T := ⨁ i : ι, ZMod (p i ^ e i)
    have : Finite T :=
      Finite.of_equiv (∀ i : ι, ZMod (p i ^ e i))
        (DirectSum.linearEquivFunOnFintype ℤ ι _).symm.toEquiv
    let G₁ := Fin r → Multiplicative ℤ
    let G₂ := Multiplicative T
    let eFin : (Fin r →₀ ℤ) ≃+ (Fin r → ℤ) :=
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv
    let eMul : Multiplicative A ≃* G₁ × G₂ :=
      { toFun := fun x ↦
          (fun i ↦ Multiplicative.ofAdd (eFin (φ (Multiplicative.toAdd x)).1 i),
           Multiplicative.ofAdd (φ (Multiplicative.toAdd x)).2)
        invFun := fun y ↦
          Multiplicative.ofAdd (φ.symm (eFin.symm (fun i ↦ Multiplicative.toAdd (y.1 i)),
            Multiplicative.toAdd y.2))
        left_inv := fun x ↦ by
          apply Multiplicative.toAdd.injective
          change φ.symm (eFin.symm (fun i ↦ eFin (φ (Multiplicative.toAdd x)).1 i),
            (φ (Multiplicative.toAdd x)).2) = Multiplicative.toAdd x
          simp
        right_inv := fun ⟨f, t⟩ ↦ by
          refine Prod.ext (funext fun i ↦ ?_) ?_
          · simp
          · simp
        map_mul' := fun x y ↦ by
          refine Prod.ext (funext fun i ↦ ?_) ?_
          · change Multiplicative.ofAdd
              (eFin (φ (Multiplicative.toAdd x + Multiplicative.toAdd y)).1 i) =
              Multiplicative.ofAdd (eFin (φ (Multiplicative.toAdd x)).1 i) *
              Multiplicative.ofAdd (eFin (φ (Multiplicative.toAdd y)).1 i)
            simp [map_add]
          · change Multiplicative.ofAdd
              (φ (Multiplicative.toAdd x + Multiplicative.toAdd y)).2 =
              Multiplicative.ofAdd (φ (Multiplicative.toAdd x)).2 *
              Multiplicative.ofAdd (φ (Multiplicative.toAdd y)).2
            simp [map_add] }
    have hBG₁ : ∀ d : ℕ, isFinitelyGeneratedMod
        ((Hℤ d).obj (TopCat.of (TauCeti.classifyingSpace G₁))) := fun d ↦
      isFinitelyGeneratedMod.prop_of_iso
        (TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology ℤ G₁ d).symm
        ((prop_isFinitelyGeneratedMod_iff _).2
          (TauCeti.finite_groupHomology_pi_multiplicative_int ℤ (Fin r) d))
    have hBG₂ : ∀ d : ℕ, isFinitelyGeneratedMod
        ((Hℤ d).obj (TopCat.of (TauCeti.classifyingSpace G₂))) := fun d ↦
      isFinitelyGeneratedMod.prop_of_iso
        (TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology ℤ G₂ d).symm
        ((prop_isFinitelyGeneratedMod_iff _).2
          ((isHomologyFinGen_of_finite G₂).isTrivialHomologyFinGen d))
    have hProd : isFinitelyGeneratedMod
        ((Hℤ (k + 1)).obj (TopCat.of (TauCeti.classifyingSpace G₁) ⊗
          TopCat.of (TauCeti.classifyingSpace G₂))) :=
      isFinitelyGeneratedMod_singularHomology_prod_succ _ _ hBG₁ hBG₂ k
    have hIsoProd : (Hℤ (k + 1)).obj (TopCat.of (TauCeti.classifyingSpace (G₁ × G₂))) ≅
        (Hℤ (k + 1)).obj (TopCat.of (TauCeti.classifyingSpace G₁) ⊗
          TopCat.of (TauCeti.classifyingSpace G₂)) :=
      @asIso _ _ _ _ _ (TauCeti.isIso_singularHomologyMap_classifyingSpaceProdMap G₁ G₂ ℤ (k + 1))
    have hG12 : isFinitelyGeneratedMod (groupHomology (Rep.trivial ℤ (G₁ × G₂) ℤ) (k + 1)) :=
      isFinitelyGeneratedMod.prop_of_iso
        (TauCeti.classifyingSpaceSingularHomologyIsoGroupHomology ℤ (G₁ × G₂) (k + 1))
        (isFinitelyGeneratedMod.prop_of_iso hIsoProd.symm hProd)
    have hIsoA : groupHomology (Rep.trivial ℤ (Multiplicative A) ℤ) (k + 1) ≅
        groupHomology (Rep.trivial ℤ (G₁ × G₂) ℤ) (k + 1) :=
      groupHomology.mapIso eMul (LinearEquiv.refl ℤ ℤ) (fun _ ↦ rfl) (k + 1)
    exact isFinitelyGeneratedMod.prop_of_iso hIsoA.symm hG12

/-- Inductive core: every `K(Multiplicative A, d + 1)` space for finitely generated `A` has
finitely generated integral singular homology in every degree. -/
private theorem isFinitelyGeneratedMod_singularHomology_eilenbergMacLane_succ (d : ℕ) :
    ∀ (A : Type) [AddCommGroup A], AddGroup.FG A →
      ∀ (Y : TopCat.{0}) (y : Y),
        TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (d + 1) Y y →
        ∀ q : ℕ, isFinitelyGeneratedMod ((Hℤ q).obj Y) := by
  induction d with
  | zero =>
    intro A _ hA Y y hY q
    have hY1 : TauCeti.IsEilenbergMacLaneSpaceOne (Multiplicative A) Y y :=
      TauCeti.isEilenbergMacLaneSpace_one_iff.1 hY
    obtain ⟨iso⟩ := hY1.nonempty_singularHomologyIsoGroupHomology ℤ q
    exact isFinitelyGeneratedMod.prop_of_iso iso.symm
      (isFinitelyGeneratedMod_groupHomology_of_fg A hA q)
  | succ d ih =>
    intro A _ hA Y y hY q
    have : NeZero (d + 1) := ⟨Nat.succ_ne_zero d⟩
    let G : SimplicialObject (ModuleCat.{0} ℤ) :=
      Idempotents.DoldKan.Γ.obj
        (AlgebraicTopology.EilenbergMacLane.doldKanChain (Multiplicative A) (d + 1))
    let D : SimplicialObject (ModuleCat.{0} ℤ) :=
      (SimplicialObject.diag (ModuleCat.{0} ℤ)).obj (barBisimp G)
    let M : TopCat.{0} := SSet.toTop.obj (D ⋙ forget (ModuleCat.{0} ℤ))
    let m₀ : M := SSet.toTopPoint (0 : D.obj (op ⦋0⦌))
    have hM_eml : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) (d + 2) M m₀ :=
      isEilenbergMacLaneSpace_barBisimp_diag A (d + 1)
    have hM_fg : isFinitelyGeneratedMod ((Hℤ q).obj M) :=
      isFinitelyGeneratedMod_singularHomology_barBisimp_diag A hA (d + 1) ih q
    -- Transfer along weak homotopy equivalences from the common model of `K(A, d + 2)`.
    obtain ⟨ψ, hψ⟩ := TauCeti.EilenbergMacLane.exists_surjective_singularHomology_wedge A d
    obtain ⟨eM⟩ := hM_eml.nonempty_homotopyGroupMulEquiv
    obtain ⟨eY⟩ := hY.nonempty_homotopyGroupMulEquiv
    obtain ⟨FM, _, _, hFM_w⟩ := hM_eml.exists_isWeakHomotopyEquivalence_killHomotopyGroups eM hψ
    obtain ⟨FY, _, _, hFY_w⟩ := hY.exists_isWeakHomotopyEquivalence_killHomotopyGroups eY hψ
    have : IsIso ((Hℤ q).map FM) := hFM_w.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) q
    have : IsIso ((Hℤ q).map FY) := hFY_w.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) q
    exact isFinitelyGeneratedMod.prop_of_iso
      ((asIso ((Hℤ q).map FM)).symm ≪≫ asIso ((Hℤ q).map FY)) hM_fg

/-- **Eilenberg--Mac Lane Homology Finite Generation (Module Form)** (`\label{thm:ph-sfgh-eml}`):
for every finitely generated abelian group `A`, every integer `m ≥ 1`, every Eilenberg--Mac Lane
space `Y : TopCat.{0}` of type `K(Multiplicative A, m)`, and every degree `q : ℕ`, the integral
singular homology `H_q(Y; ℤ)` is finitely generated over `ℤ`. -/
theorem isFinitelyGeneratedMod_singularHomology_eilenbergMacLane
    (A : Type) [AddCommGroup A] (hA : AddGroup.FG A) {m : ℕ} [NeZero m]
    (Y : TopCat.{0}) (y : Y) (hY : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) m Y y)
    (q : ℕ) :
    isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact isFinitelyGeneratedMod_singularHomology_eilenbergMacLane_succ d A hA Y y hY q

/-- **Eilenberg--Mac Lane Homology Finite Generation (`AddGroup.FG` Form)**
(`\label{thm:ph-sfgh-eml}`): for every finitely generated abelian group `A`, `m ≥ 1`, any
`K(Multiplicative A, m)` space `Y`, and every `q : ℕ`, `H_q(Y; ℤ)` is finitely generated as an
abelian group. -/
theorem addGroupFG_singularHomology_eilenbergMacLane
    (A : Type) [AddCommGroup A] (hA : AddGroup.FG A) {m : ℕ} [NeZero m]
    (Y : TopCat.{0}) (y : Y) (hY : TauCeti.IsEilenbergMacLaneSpace (Multiplicative A) m Y y)
    (q : ℕ) :
    AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Y) :=
  (prop_isFinitelyGeneratedMod_iff_addGroupFG _).1
    (isFinitelyGeneratedMod_singularHomology_eilenbergMacLane A hA Y y hY q)

/-! ### 2. Serre's Finitely Generated Homotopy Theorem (`C_FG`) -/

/-- Absolute Hurewicz step: the first non-vanishing homotopy group `π_{m+2}(Z, z)` of an
`(m + 1)`-connected space with finitely generated `H_{m+2}(Z; ℤ)` is finitely generated. -/
private theorem addGroupFG_homotopyGroup_of_connected
    {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z) (m : ℕ)
    (hZ : ∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k Z z))
    (hZH : isFinitelyGeneratedMod ((Hℤ (m + 2)).obj (TopCat.of Z))) :
    AddGroup.FG (Additive (π_ (m + 2) Z z)) := by
  have hZ' : ∀ k < m + 2, Subsingleton (π_ k Z z) := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · exact (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z).1 inferInstance
    · exact hZ k hk0 hk
  have hH_fg : AddGroup.FG ((Hℤ (m + 2)).obj (TopCat.of Z)) :=
    (prop_isFinitelyGeneratedMod_iff_addGroupFG _).1 hZH
  exact AddGroup.fg_of_surjective (f := (HomotopyGroup.hurewiczAddEquiv hZ').symm.toAddMonoidHom)
    (HomotopyGroup.hurewiczAddEquiv hZ').symm.surjective

/-- **Whitehead Tower Step for `C_FG`** (`\label{prop:ph-sfgh-cover}`): if `X` is a simply
connected Hausdorff space whose homotopy groups vanish below `m + 2` and whose integral homology
`H_q(X; ℤ)` is finitely generated for all `q ≤ M` (`m + 2 ≤ M`), then its `(m + 2)`-connected
cover `nConnectedCover (m + 2) X x` also has finitely generated `H_q` for all `q ≤ M`. -/
theorem isFinitelyGeneratedMod_singularHomology_nConnectedCover
    (X : TopCat.{0}) [T2Space X] [SimplyConnectedSpace X] (x : X) (m M : ℕ) (hmM : m + 2 ≤ M)
    (hX : ∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k X x))
    (hXH : ∀ q ≤ M, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    ∀ q ≤ M, isFinitelyGeneratedMod
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TauCeti.nConnectedCover (m + 2) X x)) := by
  have hπ : AddGroup.FG (Additive (π_ (m + 2) X x)) :=
    addGroupFG_homotopyGroup_of_connected x m hX (hXH (m + 2) hmM)
  refine isFinitelyGeneratedMod_singularHomology_of_serreFibration
    (TauCeti.serreFibrations_nConnectedCoverProj (m + 2) X x) M hXH fun b q _ ↦ ?_
  obtain ⟨e, he⟩ := TauCeti.isEilenbergMacLaneSpace_fiber_nConnectedCoverProj X x m hX b
  exact isFinitelyGeneratedMod_singularHomology_eilenbergMacLane
    (Additive (π_ (m + 2) X x)) hπ (TopCat.of _) e
    (he.of_mulEquiv (MulEquiv.multiplicativeAdditive _).symm) q

/-- Transport `AddGroup.FG (Additive (π_ a Z z))` across an equality of positive degrees. -/
private theorem addGroupFG_homotopyGroup_congr {Z : Type} [TopologicalSpace Z] {z : Z}
    {a b : ℕ} [h1 : NeZero a] [h2 : NeZero b] (hab : a = b) :
    AddGroup.FG (Additive (π_ a Z z)) → AddGroup.FG (Additive (π_ b Z z)) := by
  subst hab
  have : h1 = h2 := Subsingleton.elim _ _
  subst this
  exact id

/-- Induction along the Whitehead tower for `N = m + d` with `m + d + 2 ≤ M`. -/
private theorem addGroupFG_homotopyGroup_of_add (d : ℕ) :
    ∀ (m M : ℕ) {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] (z : Z),
      m + d + 2 ≤ M →
      (∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k Z z)) →
      (∀ q ≤ M, isFinitelyGeneratedMod ((Hℤ q).obj (TopCat.of Z))) →
      AddGroup.FG (Additive (π_ (m + d + 2) Z z)) := by
  induction d with
  | zero =>
    intro m M Z _ _ z hmM hZ hZH
    exact addGroupFG_homotopyGroup_of_connected z m hZ (hZH (m + 2) hmM)
  | succ d ih =>
    intro m M Z _ _ z hmM hZ hZH
    -- Replace `Z` by its CW approximation `X` (Hausdorff, same homotopy and homology).
    let X : TopCat.{0} := TauCeti.cwApproximation (TopCat.of Z) z
    let f := (TauCeti.cwApproximationMap (TopCat.of Z) z).hom
    let x₀ : X := TauCeti.cwApproximationBasepoint (TopCat.of Z) z
    have hf : f.IsWeakHomotopyEquivalence :=
      TauCeti.isWeakHomotopyEquivalence_cwApproximationMap (TopCat.of Z) z
    have : SimplyConnectedSpace X := (hf.isNConnected 2).simplyConnectedSpace_iff le_rfl |>.2
      inferInstance
    let e (k : ℕ) [NeZero k] : π_ k X x₀ ≃* π_ k Z z :=
      MulEquiv.ofBijective
        (HomotopyGroup.mapHom f
          (TauCeti.cwApproximationMap_cwApproximationBasepoint (TopCat.of Z) z))
        ((HomotopyGroup.bijective_map_congr rfl rfl _).1 (hf.bijective k x₀))
    have hX : ∀ k, k ≠ 0 → k < m + 2 → Subsingleton (π_ k X x₀) := fun k hk0 hk ↦ by
      have : NeZero k := ⟨hk0⟩
      have := hZ k hk0 hk
      exact (e k).toEquiv.subsingleton
    have hXH : ∀ q ≤ M, isFinitelyGeneratedMod ((Hℤ q).obj X) := fun q hq ↦ by
      have : IsIso ((Hℤ q).map (TauCeti.cwApproximationMap (TopCat.of Z) z)) :=
        hf.isIso_singularHomologyMap (ModuleCat.of ℤ ℤ) q
      exact isFinitelyGeneratedMod.prop_of_iso
        (asIso ((Hℤ q).map (TauCeti.cwApproximationMap (TopCat.of Z) z))).symm (hZH q hq)
    -- Descend to the `(m + 2)`-connected cover `C` of `X`.
    let C : TopCat.{0} := TauCeti.nConnectedCover (m + 2) X x₀
    let c₀ : C := TauCeti.nConnectedCoverBasepoint (m + 2) X x₀
    have hC : ∀ k, k ≠ 0 → k < m + 1 + 2 → Subsingleton (π_ k C c₀) := fun k _ hk ↦
      TauCeti.subsingleton_homotopyGroup_nConnectedCover_of_pathConnectedSpace (m + 2) X x₀ c₀
        (by omega)
    have : Subsingleton (FundamentalGroup C c₀) :=
      HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1 (hC 1 (by omega) (by omega))
    have : SimplyConnectedSpace C :=
      TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup c₀
    have hCH : ∀ q ≤ M, isFinitelyGeneratedMod ((Hℤ q).obj C) :=
      isFinitelyGeneratedMod_singularHomology_nConnectedCover X x₀ m M (by omega) hX hXH
    have hC_fg : AddGroup.FG (Additive (π_ (m + 1 + d + 2) C c₀)) :=
      ih (m + 1) M c₀ (by omega) hC hCH
    have hZ_fg : AddGroup.FG (Additive (π_ (m + 1 + d + 2) Z z)) := by
      let eTotal : Additive (π_ (m + 1 + d + 2) C c₀) ≃+ Additive (π_ (m + 1 + d + 2) Z z) :=
        ((TauCeti.nConnectedCoverHomotopyGroupMulEquiv (m + 2) X x₀ (m + 1 + d + 2)
          (by omega)).trans (e (m + 1 + d + 2))).toAdditive
      exact AddGroup.fg_of_surjective (f := eTotal.toAddMonoidHom) eTotal.surjective
    exact addGroupFG_homotopyGroup_congr (by omega) hZ_fg

/-- **Serre's Finitely Generated Homotopy Theorem (Sharp Cutoff Form)**
(`\label{thm:ph-sfgh-serre}`): if `X : TopCat.{0}` is simply connected and `H_q(X; ℤ)` is finitely
generated for all `q ≤ n`, then `π_q(X, x₀)` is finitely generated (`AddGroup.FG` on
`Additive (π_ q X x₀)`) for all `1 ≤ q ≤ n`. -/
theorem addGroupFG_homotopyGroup_of_fg_homology_le
    (X : TopCat.{0}) [SimplyConnectedSpace X] (x₀ : X) (n : ℕ)
    (hX : ∀ q ≤ n, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    ∀ (q : ℕ) [NeZero q], q ≤ n → AddGroup.FG (Additive (π_ q X x₀)) := by
  intro q _ hqn
  rcases q with _ | _ | d
  · exact absurd rfl (NeZero.ne 0)
  · have : Subsingleton (π_ 1 X x₀) :=
      HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    have : Finite (Additive (π_ 1 X x₀)) := Finite.of_subsingleton
    exact inferInstance
  · have h₁ : ∀ k, k ≠ 0 → k < 2 → Subsingleton (π_ k X x₀) := fun k hk0 hk ↦ by
      obtain rfl : k = 1 := by omega
      exact HomotopyGroup.pi1MulEquivFundamentalGroup.toEquiv.subsingleton
    have hXMod : ∀ j ≤ n, isFinitelyGeneratedMod ((Hℤ j).obj X) := fun j hj ↦
      (prop_isFinitelyGeneratedMod_iff_addGroupFG _).2 (hX j hj)
    exact addGroupFG_homotopyGroup_congr (by omega)
      (addGroupFG_homotopyGroup_of_add d 0 n x₀ (by omega) h₁ hXMod)

/-- **Serre's Finitely Generated Homotopy Theorem (`AddGroup.FG` Form)**
(`\label{thm:ph-sfgh-serre}`): if `X : TopCat.{0}` is simply connected and `H_q(X; ℤ)` is finitely
generated for all `q ≤ n + 1`, then `π_q(X, x₀)` is finitely generated for all `1 ≤ q ≤ n`. -/
theorem addGroupFG_homotopyGroup_of_fg_homology
    (X : TopCat.{0}) [SimplyConnectedSpace X] (x₀ : X) (n : ℕ)
    (hX : ∀ q ≤ n + 1, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    ∀ (q : ℕ) [NeZero q], q ≤ n → AddGroup.FG (Additive (π_ q X x₀)) :=
  addGroupFG_homotopyGroup_of_fg_homology_le X x₀ n fun q hq ↦ hX q (Nat.le_succ_of_le hq)

/-- **Serre's Finitely Generated Homotopy Theorem (`Group.FG` Form)**
(`\label{thm:ph-sfgh-serre}`): if `X : TopCat.{0}` is simply connected and `H_q(X; ℤ)` is finitely
generated for all `q ≤ n + 1`, then `π_q(X, x₀)` is a finitely generated group for all
`1 ≤ q ≤ n`. -/
theorem groupFG_homotopyGroup_of_fg_homology
    (X : TopCat.{0}) [SimplyConnectedSpace X] (x₀ : X) (n : ℕ)
    (hX : ∀ q ≤ n + 1, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj X)) :
    ∀ (q : ℕ) [NeZero q], q ≤ n → Group.FG (π_ q X x₀) := fun q _ hq ↦
  GroupFG.iff_add_fg.2 (addGroupFG_homotopyGroup_of_fg_homology X x₀ n hX q hq)

/-! ### 3. Quillen's Finite Generation Theorem for `B(SL_N(𝓞 F₀))^+` and `B(GL_N(𝓞 F₀))^+` -/

/-- **Quillen's Finite Generation Theorem for `SL_N(𝓞 F₀)` (`AddGroup.FG` Form)**
(`\label{thm:ph-sfgh-quillen}`): for every number field `F₀`, rank `1 ≤ N`, and simply connected
space `Y : TopCat.{0}` whose integral homology is isomorphic in every degree to
`H_q(SL_N(𝓞 F₀); ℤ)` (such as Quillen's plus construction `B(SL_N(𝓞 F₀))^+`), every homotopy group
`π_q(Y, y₀)` (`q ≥ 1`) is finitely generated. -/
theorem addGroupFG_homotopyGroup_of_sl_homology
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (Y : TopCat.{0}) [SimplyConnectedSpace Y] (y₀ : Y)
    (hY : ∀ q : ℕ, Nonempty
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Y) ≃+
        groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) q))
    (q : ℕ) [NeZero q] :
    AddGroup.FG (Additive (π_ q Y y₀)) := by
  refine addGroupFG_homotopyGroup_of_fg_homology_le Y y₀ q (fun j _ ↦ ?_) q le_rfl
  obtain ⟨e⟩ := hY j
  have : AddGroup.FG
      (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) j) :=
    addGroupFG_groupHomology_sl F₀ hN j
  exact AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective

/-- **Quillen's Finite Generation Theorem for `SL_N(𝓞 F₀)` (`Group.FG` Form)**
(`\label{thm:ph-sfgh-quillen}`): under the hypotheses of
`addGroupFG_homotopyGroup_of_sl_homology`, every homotopy group `π_q(Y, y₀)` (`q ≥ 1`) satisfies
`Group.FG (π_ q Y y₀)`. -/
theorem groupFG_homotopyGroup_of_sl_homology
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (Y : TopCat.{0}) [SimplyConnectedSpace Y] (y₀ : Y)
    (hY : ∀ q : ℕ, Nonempty
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Y) ≃+
        groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin N) (𝓞 F₀)) ℤ) q))
    (q : ℕ) [NeZero q] :
    Group.FG (π_ q Y y₀) :=
  GroupFG.iff_add_fg.2 (addGroupFG_homotopyGroup_of_sl_homology F₀ hN Y y₀ hY q)

/-- **Quillen's Finite Generation Theorem for `ArithHomology` (`GL_N(𝓞 F₀)`)**
(`\label{thm:ph-sfgh-quillen}`): for every number field `F₀`, rank `1 ≤ N`, and simply connected
space `Y : TopCat.{0}` whose integral homology agrees in every degree with `ArithHomology F₀ N q`,
every homotopy group `π_q(Y, y₀)` (`q ≥ 1`) is finitely generated (`AddGroup.FG` and
`Group.FG`). -/
theorem addGroupFG_homotopyGroup_of_arithHomology
    (F₀ : Type) [Field F₀] [NumberField F₀] {N : ℕ} (hN : 1 ≤ N)
    (Y : TopCat.{0}) [SimplyConnectedSpace Y] (y₀ : Y)
    (hY : ∀ q : ℕ, Nonempty
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj Y) ≃+
        ArithHomology F₀ N q))
    (q : ℕ) [NeZero q] :
    AddGroup.FG (Additive (π_ q Y y₀)) ∧ Group.FG (π_ q Y y₀) := by
  have hfg : AddGroup.FG (Additive (π_ q Y y₀)) := by
    refine addGroupFG_homotopyGroup_of_fg_homology_le Y y₀ q (fun j _ ↦ ?_) q le_rfl
    obtain ⟨e⟩ := hY j
    have : AddGroup.FG (ArithHomology F₀ N j) := addGroupFG_arithHomology_all F₀ hN j
    exact AddGroup.fg_of_surjective (f := e.symm.toAddMonoidHom) e.symm.surjective
  exact ⟨hfg, GroupFG.iff_add_fg.2 hfg⟩

/-! ### 4. Ground Witnesses and Sharpness Counterexamples -/

/-- **Ground Witness 1 (Two-Sphere `S²`)** (`\label{prop:ph-sfgh-ground}`): every homotopy group
`π_q(S², x₀)` (`q ≥ 1`) of the two-sphere is finitely generated. -/
theorem addGroupFG_homotopyGroup_sphere_two (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (q : ℕ) [NeZero q] :
    AddGroup.FG (Additive (π_ q (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀)) ∧
      Group.FG (π_ q (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) x₀) := by
  let S2 : TopCat.{0} := TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hS2_hom : ∀ j : ℕ, AddGroup.FG ((Hℤ j).obj S2) := fun j ↦ by
    let eHomeo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ TopCat.sphere.{0} 2 :=
      (TauCeti.sphereHomeomorphOfFinrankEq
        (by simp :
          Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) =
            Module.finrank ℝ (EuclideanSpace ℝ (ULift.{0} (Fin 3))))).trans
        (TauCeti.diskBoundaryHomeomorph 3).symm
    have hfg_sph : isFinitelyGeneratedMod ((Hℤ j).obj (TopCat.sphere.{0} 2)) :=
      (prop_isFinitelyGeneratedMod_iff _).2
        (ModuleCat.finite_singularHomology_sphere (ModuleCat.of ℤ ℤ) 2 j)
    exact (prop_isFinitelyGeneratedMod_iff_addGroupFG _).1 <|
      isFinitelyGeneratedMod.prop_of_iso ((Hℤ j).mapIso (TopCat.isoOfHomeo eHomeo)).symm hfg_sph
  have hfg := addGroupFG_homotopyGroup_of_fg_homology_le S2 x₀ q (fun j _ ↦ hS2_hom j) q le_rfl
  exact ⟨hfg, GroupFG.iff_add_fg.2 hfg⟩

/-- **Ground Witness 2 (`K(ℤ, 2)` and `SL_2(𝓞 ℚ)`)** (`\label{prop:ph-sfgh-ground}`): for every
degree `q : ℕ`, both `H_q(K(ℤ, 2); ℤ)` (for the Dold--Kan model) and `H_q(SL_2(𝓞 ℚ); ℤ)` are
finitely generated abelian groups. -/
theorem addGroupFG_kInt_two_and_sl_two_rat (q : ℕ) :
    AddGroup.FG (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative ℤ) 2))) ∧
    AddGroup.FG
      (groupHomology (Rep.trivial ℤ (Matrix.SpecialLinearGroup (Fin 2) (𝓞 ℚ)) ℤ) q) :=
  ⟨addGroupFG_singularHomology_eilenbergMacLane ℤ
      (Module.Finite.iff_addGroup_fg.1 (inferInstanceAs (Module.Finite ℤ ℤ)))
      (TopCat.of (AlgebraicTopology.EilenbergMacLane.doldKanSpace (Multiplicative ℤ) 2))
      (AlgebraicTopology.EilenbergMacLane.doldKanBasepoint (Multiplicative ℤ) 2)
      (AlgebraicTopology.EilenbergMacLane.isEilenbergMacLaneSpace_doldKanSpace
        (Multiplicative ℤ) 2) q,
   addGroupFG_groupHomology_sl ℚ (by omega : 1 ≤ 2) q⟩

/-- **Sharpness Counterexample 1 (`K(ℚ, 2)`)** (`\label{prop:ph-sfgh-sharpness}`): there exists a
simply connected space `Y : TopCat.{0}` with basepoint `y₀ : Y` (a `K(ℚ, 2)` space) such that
neither `π_2(Y, y₀)` nor `H_2(Y; ℤ)` is finitely generated, showing the finite-generation
hypothesis on homology in Serre's theorem is essential. -/
theorem exists_simplyConnected_not_addGroupFG_pi2_and_H2 :
    ∃ (Y : TopCat.{0}) (_ : SimplyConnectedSpace Y) (y₀ : Y),
      ¬ AddGroup.FG (Additive (π_ 2 Y y₀)) ∧
        ¬ AddGroup.FG
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj Y) := by
  obtain ⟨Y₀, instT, y₀, _, hEML⟩ := TauCeti.exists_isEilenbergMacLaneSpace ℚ 0
  let Y : TopCat.{0} := TopCat.of Y₀
  have : PathConnectedSpace Y := hEML.pathConnectedSpace
  have : Subsingleton (FundamentalGroup Y y₀) :=
    HomotopyGroup.pi1EquivFundamentalGroup.subsingleton_congr.1
      (hEML.subsingleton_homotopyGroup (k := 1) (by omega))
  have : SimplyConnectedSpace Y :=
    TauCeti.simplyConnectedSpace_of_subsingleton_fundamentalGroup y₀
  obtain ⟨e⟩ := hEML.nonempty_homotopyGroupMulEquiv
  have hnotPi : ¬ AddGroup.FG (Additive (π_ 2 Y y₀)) := by
    intro hfg
    have hRat : AddGroup.FG ℚ :=
      AddGroup.fg_of_surjective
        (f := (e.toAdditive.trans (AddEquiv.additiveMultiplicative ℚ)).toAddMonoidHom)
        (e.toAdditive.trans (AddEquiv.additiveMultiplicative ℚ)).surjective
    exact not_isFinitelyGenerated_rat ((prop_isFinitelyGenerated_iff _).2 hRat)
  have hnotH2 : ¬ AddGroup.FG ((Hℤ 2).obj Y) := by
    intro hH2
    have hPi : AddGroup.FG (Additive (π_ 2 Y y₀)) :=
      addGroupFG_homotopyGroup_of_connected y₀ 0
        (fun k _ hk ↦ hEML.subsingleton_homotopyGroup (by omega))
        ((prop_isFinitelyGeneratedMod_iff_addGroupFG _).2 hH2)
    exact hnotPi hPi
  exact ⟨Y, inferInstance, y₀, hnotPi, hnotH2⟩

/-- **Sharpness Counterexample 2 (`⨁_{ℕ} ZMod 2`)** (`\label{prop:ph-sfgh-sharpness}`): the
infinite direct sum `⨁ _ : ℕ, ZMod 2` is a `2`-torsion abelian group that does not belong to
`isFinitelyGenerated`, separating `C_FG` from Serre's torsion class. -/
theorem not_isFinitelyGenerated_directSum_zmod_two :
    ¬ isFinitelyGenerated (AddCommGrpCat.of (⨁ _ : ℕ, ZMod 2)) := by
  classical
  intro hfg
  have hfg' : AddGroup.FG (⨁ _ : ℕ, ZMod 2) := (prop_isFinitelyGenerated_iff _).1 hfg
  obtain ⟨S, hS⟩ := hfg'.out
  let N : ℕ := (S.biUnion fun x ↦ x.support).sup id + 1
  have hmem : ∀ x ∈ AddSubsemigroup.closure (S : Set (⨁ _ : ℕ, ZMod 2)), x N = 0 := by
    intro x hx
    refine AddSubsemigroup.closure_induction (fun s hs ↦ ?_)
      (fun a b _ _ ha hb ↦ by rw [DirectSum.add_apply, ha, hb, add_zero]) hx
    by_contra hne
    have hN_in : N ∈ S.biUnion fun y ↦ y.support :=
      Finset.mem_biUnion.2 ⟨s, Finset.mem_coe.1 hs, (DFinsupp.mem_support_toFun s N).2 hne⟩
    have hle : N ≤ (S.biUnion fun y ↦ y.support).sup id := Finset.le_sup (f := id) hN_in
    omega
  have h1 : DirectSum.of (fun _ : ℕ ↦ ZMod 2) N 1 ∈
      AddSubsemigroup.closure (S : Set (⨁ _ : ℕ, ZMod 2)) := by
    rw [hS]
    trivial
  have h0 := hmem _ h1
  rw [DirectSum.of_eq_same] at h0
  exact one_ne_zero h0

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SerreHomotopyFG

end
