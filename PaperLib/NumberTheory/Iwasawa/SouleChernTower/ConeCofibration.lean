/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SingularHomology.PuppeSequence
public import PaperLib.AlgebraicTopology.SingularHomology.Suspension
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreConeSmash
public import TauCeti.Topology.Homotopy.Extension.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.AlgebraicTopology.SingularHomology.WedgeSum
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.Topology.Homotopy.Extension.Collapse
import TauCeti.Topology.Homotopy.Extension.Prod
import TauCeti.Topology.Homotopy.Extension.Sphere

/-!
# Closed Cofibrations, Collapse Homotopy Equivalences, and Suspension Additivity

Following A. Hatcher (*Algebraic Topology*, §§0, 2.1, 2.2), A. Strøm (*Math. Scand.* **22**,
1968), and J. A. Neisendorfer (*Algebraic Methods in Unstable Homotopy Theory*, Ch. 1–2), this
module proves under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0`
megatheorems, `0` `import all`):

1. **Basepoint Cofibrations & Collapse Homotopy Equivalences**:
   `hasHomotopyExtensionProperty_reducedMappingCone_basepoint`,
   `hasHomotopyExtensionProperty_mooreCone_basepoint`,
   `hasHomotopyExtensionProperty_reducedSuspension_basepoint`,
   `hasHomotopyExtensionProperty_smashProduct_basepoint`,
   `mappingConeToReducedHomotopyEquiv`, and `topSuspToRedSuspHomotopyEquiv`.
2. **Reduced-Suspension Wedge-Multiplication Additivity**:
   for every compact Hausdorff `(A, a₀)` with HEP `{a₀}`, the reduced-suspension pinch-sum
   `ReducedSuspension.wedgeMul Φ₁ Φ₂` acts as `H_{n+1}(Φ₁; M) + H_{n+1}(Φ₂; M)` on singular
   homology (`reducedSusp_wedgeMul_homology`).
3. **Uniform Moore Higher Vanishing & Cofiber Pinch Isomorphisms**:
   proves `H_q(MooreCone k d; M) = 0` for `q ≥ k + 3`, proves the general cofiber pinch
   isomorphism `isIso_singularHomology_pinch_of_map_zero` (and nullhomotopic specialization), and
   deduces both the uniform Moore pinch isomorphism `isIso_singularHomology_moorePinchSphereMapGen`
   for all `k : ℕ` (including `k = 0`) and the right-factor pinch isomorphism
   `isIso_singularHomology_pinchRight_mooreConeSmash` on `MC k d ∧ MC 0 d` for odd `d`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits Function Metric Set Topology
  Topology.Homotopy TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreConeSmash
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreExponent
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open scoped Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.ConeCofibration

/-- Euclidean `n`-sphere carrier `S^n ⊆ ℝ^{n+1}` used uniformly across Moore-space constructions
(`\label{def:sct-cc-moore-pinch}`). -/
abbrev MooreSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Reduced mapping-cone model `C_*(sphereDegreeMap k d) = P^{k+2}(d)` of the Moore space
(`\label{def:sct-cc-moore-pinch}`). -/
abbrev MooreCone (k d : ℕ) : Type :=
  ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

/-- Canonical basepoint of `MooreCone k d` (`\label{def:sct-cc-moore-pinch}`). -/
abbrev mooreConeBase (k d : ℕ) : MooreCone k d :=
  ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev singH {R : Type} [CommRing R] (M : ModuleCat.{0} R) (n : ℕ) :
    TopCat.{0} ⥤ ModuleCat.{0} R :=
  (singularHomologyFunctor (ModuleCat.{0} R) n).obj M

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

/-! ### 1. Basepoint Cofibrations and Collapse Homotopy Equivalences -/

section BasepointCofibrations

/-- **Basepoint Cofibration for Reduced Mapping Cones** (`\label{thm:sct-cc-hep}`):
if `{x₀} ⊆ X` and `{y₀} ⊆ Y` are closed cofibrations, then `{ReducedMappingCone.basepoint f hf}`
has the homotopy extension property in `ReducedMappingCone f hf`. -/
theorem hasHomotopyExtensionProperty_reducedMappingCone_basepoint
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀)
    (hX : HasHomotopyExtensionProperty ({x₀} : Set X)) (hXc : IsClosed ({x₀} : Set X))
    (hY : HasHomotopyExtensionProperty ({y₀} : Set Y)) (hYc : IsClosed ({y₀} : Set Y)) :
    HasHomotopyExtensionProperty ({ReducedMappingCone.basepoint f hf} :
      Set (ReducedMappingCone f hf)) := by
  rw [hasHomotopyExtensionProperty_iff]
  intro Z _ g H hH
  let bp := ReducedMappingCone.basepoint f hf
  let γ : C(I, Z) := ⟨fun s ↦ H (s, ⟨bp, rfl⟩),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hγ0 : γ 0 = g bp := hH ⟨bp, rfl⟩
  obtain ⟨GY, hGY0, hGYy⟩ := hY.exists_extension_of_isClosed hYc
    (g.comp (ReducedMappingCone.mkBase f hf))
    ⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩
    (fun ⟨y, hy⟩ ↦ by
      have hy' : y = y₀ := mem_singleton_iff.1 hy
      change γ 0 = g (ReducedMappingCone.mkBase f hf y)
      rw [hy', ReducedMappingCone.mkBase_basepoint, hγ0])
  let A : Set (I × X) := ({0, 1} : Set I) ×ˢ (univ : Set X) ∪ (univ : Set I) ×ˢ {x₀}
  have hA : HasHomotopyExtensionProperty A := hX.zero_one_prod_univ_union_univ_prod hXc
  have hAc : IsClosed A :=
    ((isClosed_singleton.union isClosed_singleton).prod isClosed_univ).union
      (isClosed_univ.prod hXc)
  let B₁ : Set (I × A) := {q | q.2.1.1 = 1}
  let B₂ : Set (I × A) := {q | q.2.1.1 = 0 ∨ q.2.1.2 = x₀}
  have hB₁ : IsClosed B₁ :=
    isClosed_singleton.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  have hB₂ : IsClosed B₂ :=
    (isClosed_singleton.preimage
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).union
      (hXc.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  have hB12 : B₁ ∪ B₂ = univ := by
    ext ⟨s, ⟨⟨t, x⟩, ha⟩⟩
    simp only [mem_union, mem_univ, iff_true, B₁, B₂]
    rcases ha with ⟨ht, -⟩ | ⟨-, hx⟩
    · rcases ht with h0 | h1
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h1
    · exact Or.inr (Or.inr hx)
  let h1 : C(I × A, Z) :=
    ⟨fun q ↦ GY (q.1, f q.2.1.2), GY.continuous.comp
      (continuous_fst.prodMk (f.continuous.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))⟩
  let h2 : C(I × A, Z) := ⟨fun q ↦ γ q.1, γ.continuous.comp continuous_fst⟩
  let rawA : I × A → Z := fun q ↦ by classical exact if q.2.1.1 = 1 then h1 q else h2 q
  have hrawA_cont : Continuous rawA := by
    classical
    rw [← continuousOn_univ, ← hB12]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB₁ hB₂
    · exact h1.continuous.continuousOn.congr fun q hq ↦ by
        have hq' : q.2.1.1 = 1 := hq
        simp only [rawA, hq', ↓reduceIte]
    · refine h2.continuous.continuousOn.congr fun q hq ↦ ?_
      by_cases h1q : q.2.1.1 = 1
      · simp only [rawA, h1q, ↓reduceIte]
        rcases hq with h0q | hxq
        · exact absurd (h0q.symm.trans h1q) zero_ne_one
        · change GY (q.1, f q.2.1.2) = γ q.1
          rw [hxq, hf]
          exact hGYy q.1 ⟨y₀, rfl⟩
      · simp only [rawA, h1q, ↓reduceIte]
  obtain ⟨GC, hGC0, hGCA⟩ := hA.exists_extension_of_isClosed hAc
    (g.comp (ReducedMappingCone.mkCyl f hf)) ⟨rawA, hrawA_cont⟩
    (fun ⟨⟨t, x⟩, ha⟩ ↦ by
      classical
      change (if t = 1 then GY (0, f x) else γ 0) = g (ReducedMappingCone.mkCyl f hf (t, x))
      by_cases ht1 : t = 1
      · simp only [ht1, ↓reduceIte]
        rw [hGY0 (f x), ContinuousMap.comp_apply, ReducedMappingCone.mkCyl_one]
      · simp only [ht1, ↓reduceIte, hγ0]
        rcases ha with ⟨ht, -⟩ | ⟨-, hx⟩
        · rcases ht with h0 | h1
          · change t = 0 at h0
            rw [h0, ReducedMappingCone.mkCyl_zero]
          · exact absurd h1 ht1
        · have hx' : x = x₀ := mem_singleton_iff.1 hx
          rw [hx', ReducedMappingCone.mkCyl_basepoint])
  let G : C(I × ReducedMappingCone f hf, Z) :=
    ReducedMappingCone.liftProd (hf := hf) GC GY
      (fun s x ↦ by
        have hm : ((0 : I), x) ∈ A := Or.inl ⟨Or.inl rfl, trivial⟩
        have h := hGCA s ⟨(0, x), hm⟩
        classical
        change GC (s, (0, x)) = GY (s, y₀)
        rw [h, hGYy s ⟨y₀, rfl⟩]
        change (if (0 : I) = 1 then _ else γ s) = γ s
        simp)
      (fun s x ↦ by
        have hm : ((1 : I), x) ∈ A := Or.inl ⟨Or.inr rfl, trivial⟩
        have h := hGCA s ⟨(1, x), hm⟩
        classical
        change GC (s, (1, x)) = GY (s, f x)
        rw [h]
        change (if (1 : I) = 1 then GY (s, f x) else _) = GY (s, f x)
        simp)
      (fun s t ↦ by
        have hm : (t, x₀) ∈ A := Or.inr ⟨trivial, rfl⟩
        have h := hGCA s ⟨(t, x₀), hm⟩
        classical
        change GC (s, (t, x₀)) = GY (s, y₀)
        rw [h, hGYy s ⟨y₀, rfl⟩]
        change (if t = 1 then GY (s, f x₀) else γ s) = γ s
        split_ifs
        · rw [hf]
          exact hGYy s ⟨y₀, rfl⟩
        · rfl)
  refine ⟨G, fun c ↦ ?_, fun s ⟨c, hc⟩ ↦ ?_⟩
  · induction c with
    | cyl p =>
      rw [ReducedMappingCone.liftProd_mkCyl, hGC0 p, ContinuousMap.comp_apply]
    | base y =>
      rw [ReducedMappingCone.liftProd_mkBase, hGY0 y, ContinuousMap.comp_apply]
  · have hc' : c = bp := mem_singleton_iff.1 hc
    subst hc'
    change G (s, ReducedMappingCone.basepoint f hf) = γ s
    rw [ReducedMappingCone.liftProd_basepoint]
    exact hGYy s ⟨y₀, rfl⟩

/-- Every Moore cone basepoint `{mooreConeBase k d} ⊆ MooreCone k d` is a closed cofibration
(`\label{thm:sct-cc-hep}`). -/
theorem hasHomotopyExtensionProperty_mooreCone_basepoint (k d : ℕ) :
    HasHomotopyExtensionProperty ({mooreConeBase k d} : Set (MooreCone k d)) :=
  hasHomotopyExtensionProperty_reducedMappingCone_basepoint (sphereDegreeMap k d)
    (sphereDegreeMap_northPole k d)
    (hasHomotopyExtensionProperty_singleton_sphere (k + 1) (sphereNorthPole (k + 1)))
    isClosed_singleton
    (hasHomotopyExtensionProperty_singleton_sphere (k + 1) (sphereNorthPole (k + 1)))
    isClosed_singleton

/-- Basepoint cofibration for reduced suspensions (`\label{thm:sct-cc-hep}`). -/
theorem hasHomotopyExtensionProperty_reducedSuspension_basepoint {A : Type*} [TopologicalSpace A]
    {a₀ : A} (hA : HasHomotopyExtensionProperty ({a₀} : Set A)) (hAc : IsClosed ({a₀} : Set A)) :
    HasHomotopyExtensionProperty ({ReducedSuspension.basepoint a₀} :
      Set (ReducedSuspension A a₀)) := by
  let S : Set (I × A) := ({0, 1} : Set I) ×ˢ (univ : Set A) ∪ (univ : Set I) ×ˢ {a₀}
  have hS : HasHomotopyExtensionProperty S := hA.zero_one_prod_univ_union_univ_prod hAc
  have hSc : IsClosed S :=
    ((isClosed_singleton.union isClosed_singleton).prod isClosed_univ).union
      (isClosed_univ.prod hAc)
  have hfib : ∀ p q : I × A,
      ReducedSuspension.mk a₀ p = ReducedSuspension.mk a₀ q → p = q ∨ p ∈ S ∧ q ∈ S := by
    intro p q h
    rcases ReducedSuspension.mk_eq_mk_iff.1 h with ⟨h1, h2⟩ | ⟨hp, hq⟩
    · exact Or.inl (Prod.ext h1 h2)
    · refine Or.inr ⟨?_, ?_⟩
      · rcases hp with h0 | h1 | ha
        · exact Or.inl ⟨Or.inl h0, trivial⟩
        · exact Or.inl ⟨Or.inr h1, trivial⟩
        · exact Or.inr ⟨trivial, ha⟩
      · rcases hq with h0 | h1 | ha
        · exact Or.inl ⟨Or.inl h0, trivial⟩
        · exact Or.inl ⟨Or.inr h1, trivial⟩
        · exact Or.inr ⟨trivial, ha⟩
  have himg : ReducedSuspension.mk a₀ '' S = {ReducedSuspension.basepoint a₀} := by
    ext u
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, a⟩, hp, rfl⟩
      rcases hp with ⟨h0 | h1, -⟩ | ⟨-, ha⟩
      · change t = 0 at h0
        rw [h0, ReducedSuspension.mk_zero]
      · change t = 1 at h1
        rw [h1, ReducedSuspension.mk_one]
      · have ha' : a = a₀ := mem_singleton_iff.1 ha
        rw [ha', ReducedSuspension.mk_basepoint]
    · rintro rfl
      exact ⟨(0, a₀), Or.inl ⟨Or.inl rfl, trivial⟩, ReducedSuspension.mk_zero a₀ a₀⟩
  rw [← himg]
  exact hS.image_of_isQuotientMap hSc (ReducedSuspension.isQuotientMap_mk a₀) hfib

/-- Basepoint cofibration for smash products (`\label{thm:sct-cc-hep}`). -/
theorem hasHomotopyExtensionProperty_smashProduct_basepoint {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (hX : HasHomotopyExtensionProperty ({x₀} : Set X)) (hXc : IsClosed ({x₀} : Set X))
    (hY : HasHomotopyExtensionProperty ({y₀} : Set Y)) (hYc : IsClosed ({y₀} : Set Y)) :
    HasHomotopyExtensionProperty ({SmashProduct.basepoint x₀ y₀} :
      Set (SmashProduct X x₀ Y y₀)) := by
  let S : Set (X × Y) := ({x₀} : Set X) ×ˢ (univ : Set Y) ∪ (univ : Set X) ×ˢ {y₀}
  have hS : HasHomotopyExtensionProperty S := hX.prod_univ_union_univ_prod hXc hY hYc
  have hSc : IsClosed S := (hXc.prod isClosed_univ).union (isClosed_univ.prod hYc)
  have hfib : ∀ p q : X × Y,
      SmashProduct.mk x₀ y₀ p = SmashProduct.mk x₀ y₀ q → p = q ∨ p ∈ S ∧ q ∈ S := by
    intro p q h
    rcases SmashProduct.mk_eq_mk_iff.1 h with rfl | ⟨hp, hq⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hp.elim (fun hx ↦ Or.inl ⟨hx, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩),
        hq.elim (fun hx ↦ Or.inl ⟨hx, trivial⟩) (fun hy ↦ Or.inr ⟨trivial, hy⟩)⟩
  have himg : SmashProduct.mk x₀ y₀ '' S = {SmashProduct.basepoint x₀ y₀} := by
    ext u
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      rcases hxy with ⟨hx, -⟩ | ⟨-, hy⟩
      · have hx' : x = x₀ := mem_singleton_iff.1 hx
        rw [hx', SmashProduct.mk_basepoint_left]
      · have hy' : y = y₀ := mem_singleton_iff.1 hy
        rw [hy', SmashProduct.mk_basepoint_right]
    · rintro rfl
      exact ⟨(x₀, y₀), Or.inl ⟨rfl, trivial⟩, SmashProduct.mk_basepoint_left x₀ y₀ y₀⟩
  rw [← himg]
  exact hS.image_of_isQuotientMap hSc (SmashProduct.isQuotientMap_mk x₀ y₀) hfib

/-- Quotient map `MappingCone f → ReducedMappingCone f hf` collapsing the basepoint meridian
(`\label{thm:sct-cc-collapse}`). -/
def mappingConeToReducedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    C(MappingCone f, ReducedMappingCone f hf) :=
  MappingCone.lift (ReducedMappingCone.basepoint f hf) (ReducedMappingCone.mkCyl f hf)
    (ReducedMappingCone.mkBase f hf)
    (ReducedMappingCone.mkCyl_zero f hf) (ReducedMappingCone.mkCyl_one f hf)

@[simp]
theorem mappingConeToReducedMap_apex {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    mappingConeToReducedMap f hf (MappingCone.apex f) = ReducedMappingCone.basepoint f hf :=
  MappingCone.lift_apex _ _

@[simp]
theorem mappingConeToReducedMap_mkCyl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (p : I × X) :
    mappingConeToReducedMap f hf (MappingCone.mkCyl f p) = ReducedMappingCone.mkCyl f hf p :=
  MappingCone.lift_mkCyl _ _ p

@[simp]
theorem mappingConeToReducedMap_mkBase {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) (y : Y) :
    mappingConeToReducedMap f hf (MappingCone.mkBase f y) = ReducedMappingCone.mkBase f hf y :=
  MappingCone.lift_mkBase _ _ y

private lemma isQuotientMap_mappingConeToReducedMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    IsQuotientMap (mappingConeToReducedMap f hf) := by
  have hcomp : (mappingConeToReducedMap f hf) ∘
      (Sum.elim (fun _ : Unit ↦ MappingCone.apex f)
        (Sum.elim (⇑(MappingCone.mkCyl f)) (⇑(MappingCone.mkBase f)))) =
      Sum.elim (fun _ : Unit ↦ ReducedMappingCone.basepoint f hf)
        (Sum.elim (⇑(ReducedMappingCone.mkCyl f hf)) (⇑(ReducedMappingCone.mkBase f hf))) := by
    funext a
    rcases a with ⟨⟩ | (p | y) <;> simp
  have hqR : IsQuotientMap (Sum.elim (fun _ : Unit ↦ ReducedMappingCone.basepoint f hf)
      (Sum.elim (⇑(ReducedMappingCone.mkCyl f hf)) (⇑(ReducedMappingCone.mkBase f hf)))) := by
    have hq0 := ReducedMappingCone.isQuotientMap_sumElim_mkCyl_mkBase f hf
    rw [isQuotientMap_iff_isClosed] at hq0 ⊢
    refine ⟨fun c ↦ ?_, fun s ↦ ?_⟩
    · obtain ⟨a, ha⟩ := hq0.1 c
      exact ⟨Sum.inr a, ha⟩
    rw [hq0.2 s, ← isOpen_compl_iff, ← isOpen_compl_iff, ← preimage_compl, ← preimage_compl]
    exact ⟨fun h ↦ isOpen_sum_iff.2 ⟨isOpen_discrete _, h⟩, fun h ↦ (isOpen_sum_iff.1 h).2⟩
  rw [← hcomp] at hqR
  exact hqR.of_comp (MappingCone.isQuotientMap_sumElim (f := f)).continuous
    (mappingConeToReducedMap f hf).continuous

/-- **Collapse Homotopy Equivalence `MappingCone f ≃ₕ ReducedMappingCone f hf`**
(`\label{thm:sct-cc-collapse}`): when `(X, x₀)` and `(Y, y₀)` are Hausdorff and `{x₀}`,
`{y₀}` have HEP, `mappingConeToReducedMap f hf` is a homotopy equivalence. -/
def mappingConeToReducedHomotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀)
    (hX : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hY : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    ContinuousMap.HomotopyEquiv (MappingCone f) (ReducedMappingCone f hf) := by
  let M : Set (MappingCone f) := range (fun t : I ↦ MappingCone.mkCyl f (t, x₀))
  have hM_apex : MappingCone.apex f ∈ M := ⟨0, MappingCone.mkCyl_zero x₀⟩
  have hM_base : MappingCone.mkBase f y₀ ∈ M :=
    ⟨1, by
      change MappingCone.mkCyl f (1, x₀) = _
      rw [MappingCone.mkCyl_one, hf]⟩
  have hM_contr : ContractibleSpace M := by
    let α : C(I, M) := ⟨fun t ↦ ⟨MappingCone.mkCyl f (t, x₀), ⟨t, rfl⟩⟩,
      ((MappingCone.mkCyl f).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
    have hα_bij : Function.Bijective α := by
      refine ⟨fun t₁ t₂ h ↦ ?_, fun ⟨u, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩
      have h1 : MappingCone.mkCyl f (t₁, x₀) = MappingCone.mkCyl f (t₂, x₀) :=
        congrArg Subtype.val h
      rcases MappingCone.mkCyl_eq_mkCyl_iff.1 h1 with ⟨ht, -⟩ | ⟨h1, h2⟩ | ⟨h1, h2, -⟩
      · exact ht
      · exact h1.trans h2.symm
      · exact h1.trans h2.symm
    have hT2M : T2Space M := by
      let pr1 : C(I × X, I) := ⟨Prod.fst, continuous_fst⟩
      let c1 : C(Y, I) := ⟨fun _ ↦ 1, continuous_const⟩
      let qC : C(MappingCone f, I) := MappingCone.lift (0 : I) pr1 c1 (fun _ ↦ rfl) (fun _ ↦ rfl)
      rw [t2Space_iff]
      intro a b hab
      obtain ⟨t₁, ha⟩ := a.2
      obtain ⟨t₂, hb⟩ := b.2
      have hne : t₁ ≠ t₂ := fun h ↦ hab (Subtype.ext (ha.symm.trans ((congrArg (fun t ↦
        MappingCone.mkCyl f (t, x₀)) h).trans hb)))
      obtain ⟨U₀, V₀, hU₀, hV₀, ht₁, ht₂, hUV⟩ := t2_separation hne
      refine ⟨(qC.comp (ContinuousMap.subtypeVal M)) ⁻¹' U₀,
        (qC.comp (ContinuousMap.subtypeVal M)) ⁻¹' V₀,
        hU₀.preimage (qC.continuous.comp continuous_subtype_val),
        hV₀.preimage (qC.continuous.comp continuous_subtype_val), ?_, ?_, hUV.preimage _⟩
      · change qC a.1 ∈ U₀
        rw [← ha]
        dsimp only [qC]
        rw [MappingCone.lift_mkCyl]
        exact ht₁
      · change qC b.1 ∈ V₀
        rw [← hb]
        dsimp only [qC]
        rw [MappingCone.lift_mkCyl]
        exact ht₂
    have : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
    exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective α hα_bij)
      α.continuous).symm.contractibleSpace
  have hM_hep : HasHomotopyExtensionProperty M := by
    rw [hasHomotopyExtensionProperty_iff]
    intro Z _ g H hH
    obtain ⟨GY, hGY0, hGYy⟩ := hY.exists_extension_of_isClosed isClosed_singleton
      (g.comp (MappingCone.mkBase f))
      ⟨fun p ↦ H (p.1, ⟨MappingCone.mkBase f y₀, hM_base⟩),
        H.continuous.comp (continuous_fst.prodMk continuous_const)⟩
      (fun ⟨y, hy⟩ ↦ by
        have hy' : y = y₀ := mem_singleton_iff.1 hy
        change H (0, ⟨MappingCone.mkBase f y₀, hM_base⟩) = g (MappingCone.mkBase f y)
        rw [hy']
        exact hH ⟨MappingCone.mkBase f y₀, hM_base⟩)
    let A : Set (I × X) := ({0, 1} : Set I) ×ˢ (univ : Set X) ∪ (univ : Set I) ×ˢ {x₀}
    have hA : HasHomotopyExtensionProperty A :=
      hX.zero_one_prod_univ_union_univ_prod isClosed_singleton
    have hAc : IsClosed A :=
      ((isClosed_singleton.union isClosed_singleton).prod isClosed_univ).union
        (isClosed_univ.prod isClosed_singleton)
    let B₀ : Set (I × A) := {q | q.2.1.1 = 0}
    let B₁ : Set (I × A) := {q | q.2.1.1 = 1}
    let B₂ : Set (I × A) := {q | q.2.1.2 = x₀}
    have hB₀ : IsClosed B₀ :=
      isClosed_singleton.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hB₁ : IsClosed B₁ :=
      isClosed_singleton.preimage (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    have hB₂ : IsClosed B₂ :=
      isClosed_singleton.preimage (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
    have hBcover : (B₀ ∪ B₁) ∪ B₂ = univ := by
      ext ⟨s, ⟨⟨t, x⟩, ha⟩⟩
      simp only [mem_union, mem_univ, iff_true, B₀, B₁, B₂]
      rcases ha with ⟨h0 | h1, -⟩ | ⟨-, hx⟩
      · exact Or.inl (Or.inl h0)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr hx
    let f0 : C(I × A, Z) := ⟨fun q ↦ H (q.1, ⟨MappingCone.apex f, hM_apex⟩),
      H.continuous.comp (continuous_fst.prodMk continuous_const)⟩
    let f1 : C(I × A, Z) := ⟨fun q ↦ GY (q.1, f q.2.1.2), GY.continuous.comp
      (continuous_fst.prodMk (f.continuous.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))⟩
    let f2 : C(I × A, Z) := ⟨fun q ↦ H (q.1, ⟨MappingCone.mkCyl f (q.2.1.1, x₀), ⟨q.2.1.1, rfl⟩⟩),
      H.continuous.comp (continuous_fst.prodMk (((MappingCone.mkCyl f).continuous.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          continuous_const)).subtype_mk _))⟩
    let rawA : I × A → Z := fun q ↦ by
      classical exact if q.2.1.1 = 0 then f0 q else if q.2.1.1 = 1 then f1 q else f2 q
    have hrawA_cont : Continuous rawA := by
      classical
      rw [← continuousOn_univ, ← hBcover]
      refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hB₀ hB₁) ?_
        (hB₀.union hB₁) hB₂
      · exact f0.continuous.continuousOn.congr fun q hq ↦ by
          have hq' : q.2.1.1 = 0 := hq
          simp only [rawA, hq', ↓reduceIte]
      · exact f1.continuous.continuousOn.congr fun q hq ↦ by
          have hq' : q.2.1.1 = 1 := hq
          simp only [rawA, hq', one_ne_zero, ↓reduceIte]
      · refine f2.continuous.continuousOn.congr fun q hq ↦ ?_
        have hxq : q.2.1.2 = x₀ := hq
        by_cases h0 : q.2.1.1 = 0
        · simp only [rawA, h0, ↓reduceIte]
          change H (q.1, ⟨MappingCone.apex f, hM_apex⟩) =
            H (q.1, ⟨MappingCone.mkCyl f (q.2.1.1, x₀), ⟨q.2.1.1, rfl⟩⟩)
          have hsub : (⟨MappingCone.apex f, hM_apex⟩ : M) =
              ⟨MappingCone.mkCyl f (q.2.1.1, x₀), ⟨q.2.1.1, rfl⟩⟩ :=
            Subtype.ext (by
              change MappingCone.apex f = MappingCone.mkCyl f (q.2.1.1, x₀)
              rw [h0, MappingCone.mkCyl_zero])
          rw [hsub]
        · by_cases h1 : q.2.1.1 = 1
          · simp only [rawA, h1, one_ne_zero, ↓reduceIte]
            change GY (q.1, f q.2.1.2) =
              H (q.1, ⟨MappingCone.mkCyl f (q.2.1.1, x₀), ⟨q.2.1.1, rfl⟩⟩)
            rw [hxq, hf, hGYy q.1 ⟨y₀, rfl⟩]
            have hsub : (⟨MappingCone.mkBase f y₀, hM_base⟩ : M) =
                ⟨MappingCone.mkCyl f (q.2.1.1, x₀), ⟨q.2.1.1, rfl⟩⟩ :=
              Subtype.ext (by
                change MappingCone.mkBase f y₀ = MappingCone.mkCyl f (q.2.1.1, x₀)
                rw [h1, MappingCone.mkCyl_one, hf])
            rw [hsub]
            rfl
          · simp only [rawA, h0, h1, ↓reduceIte]
    obtain ⟨GC, hGC0, hGCA⟩ := hA.exists_extension_of_isClosed hAc
      (g.comp (MappingCone.mkCyl f)) ⟨rawA, hrawA_cont⟩
      (fun ⟨⟨t, x⟩, ha⟩ ↦ by
        classical
        change (if t = 0 then H (0, ⟨MappingCone.apex f, hM_apex⟩)
          else if t = 1 then GY (0, f x)
          else H (0, ⟨MappingCone.mkCyl f (t, x₀), ⟨t, rfl⟩⟩)) = g (MappingCone.mkCyl f (t, x))
        by_cases h0 : t = 0
        · simp only [h0, ↓reduceIte, hH, MappingCone.mkCyl_zero]
        · by_cases h1 : t = 1
          · simp only [h1, one_ne_zero, ↓reduceIte, hGY0, ContinuousMap.comp_apply,
              MappingCone.mkCyl_one]
          · simp only [h0, h1, ↓reduceIte, hH]
            rcases ha with ⟨h0' | h1', -⟩ | ⟨-, hx⟩
            · exact absurd h0' h0
            · exact absurd h1' h1
            · have hx' : x = x₀ := mem_singleton_iff.1 hx
              rw [hx'])
    let Gfun : I × MappingCone f → Z := fun q ↦
      MappingCone.lift (H (q.1, ⟨MappingCone.apex f, hM_apex⟩))
        ⟨fun p ↦ GC (q.1, p), GC.continuous.comp (continuous_const.prodMk continuous_id)⟩
        ⟨fun y ↦ GY (q.1, y), GY.continuous.comp (continuous_const.prodMk continuous_id)⟩
        (fun x ↦ by
          have h := hGCA q.1 ⟨(0, x), Or.inl ⟨Or.inl rfl, trivial⟩⟩
          classical
          change GC (q.1, (0, x)) = H (q.1, ⟨MappingCone.apex f, hM_apex⟩)
          rw [h]
          change (if (0 : I) = 0 then f0 (q.1, ⟨(0, x), _⟩) else _) = _
          simp only [↓reduceIte, f0, ContinuousMap.coe_mk])
        (fun x ↦ by
          have h := hGCA q.1 ⟨(1, x), Or.inl ⟨Or.inr rfl, trivial⟩⟩
          classical
          change GC (q.1, (1, x)) = GY (q.1, f x)
          rw [h]
          change (if (1 : I) = 0 then _ else if (1 : I) = 1 then f1 (q.1, ⟨(1, x), _⟩) else _) = _
          simp only [one_ne_zero, ↓reduceIte, f1, ContinuousMap.coe_mk]) q.2
    have hGfun_apex (s : I) : Gfun (s, MappingCone.apex f) =
        H (s, ⟨MappingCone.apex f, hM_apex⟩) :=
      MappingCone.lift_apex _ _
    have hGfun_cyl (s : I) (p : I × X) : Gfun (s, MappingCone.mkCyl f p) = GC (s, p) :=
      MappingCone.lift_mkCyl _ _ p
    have hGfun_base (s : I) (y : Y) : Gfun (s, MappingCone.mkBase f y) = GY (s, y) :=
      MappingCone.lift_mkBase _ _ y
    have hGcont : Continuous Gfun := by
      rw [MappingCone.continuous_prod_iff]
      refine ⟨?_, ?_, ?_⟩
      · have heq : (fun z : I ↦ Gfun (z, MappingCone.apex f)) =
            fun z ↦ H (z, ⟨MappingCone.apex f, hM_apex⟩) := funext hGfun_apex
        rw [heq]
        exact H.continuous.comp (continuous_id.prodMk continuous_const)
      · have heq : (fun q : I × (I × X) ↦ Gfun (q.1, MappingCone.mkCyl f q.2)) = GC :=
          funext fun q ↦ hGfun_cyl q.1 q.2
        rw [heq]
        exact GC.continuous
      · have heq : (fun q : I × Y ↦ Gfun (q.1, MappingCone.mkBase f q.2)) = GY :=
          funext fun q ↦ hGfun_base q.1 q.2
        rw [heq]
        exact GY.continuous
    refine ⟨⟨Gfun, hGcont⟩, fun c ↦ ?_, fun s ⟨u, hu⟩ ↦ ?_⟩
    · induction c using MappingCone.ind with
      | hapex => exact (hGfun_apex 0).trans (hH ⟨MappingCone.apex f, hM_apex⟩)
      | hcyl p => exact (hGfun_cyl 0 p).trans (hGC0 p)
      | hbase y => exact (hGfun_base 0 y).trans (hGY0 y)
    · obtain ⟨t, rfl⟩ := hu
      change Gfun (s, MappingCone.mkCyl f (t, x₀)) =
        H (s, ⟨MappingCone.mkCyl f (t, x₀), ⟨t, rfl⟩⟩)
      rw [hGfun_cyl]
      have h := hGCA s ⟨(t, x₀), Or.inr ⟨trivial, rfl⟩⟩
      classical
      rw [h]
      change (if t = 0 then H (s, ⟨MappingCone.apex f, hM_apex⟩)
        else if t = 1 then GY (s, f x₀)
        else H (s, ⟨MappingCone.mkCyl f (t, x₀), ⟨t, rfl⟩⟩)) = _
      by_cases h0 : t = 0
      · simp only [h0, ↓reduceIte]
        have hsub : (⟨MappingCone.apex f, hM_apex⟩ : M) =
            ⟨MappingCone.mkCyl f (0, x₀), ⟨0, rfl⟩⟩ :=
          Subtype.ext (MappingCone.mkCyl_zero x₀).symm
        rw [hsub]
      · by_cases h1 : t = 1
        · simp only [h1, one_ne_zero, ↓reduceIte, hf, hGYy s ⟨y₀, rfl⟩]
          have hsub : (⟨MappingCone.mkBase f y₀, hM_base⟩ : M) =
              ⟨MappingCone.mkCyl f (1, x₀), ⟨1, rfl⟩⟩ :=
            Subtype.ext (by
              change MappingCone.mkBase f y₀ = MappingCone.mkCyl f (1, x₀)
              rw [MappingCone.mkCyl_one, hf])
          rw [hsub]
          rfl
        · simp only [h0, h1, ↓reduceIte]
  have hfib : ∀ u v : MappingCone f,
      mappingConeToReducedMap f hf u = mappingConeToReducedMap f hf v ↔
        u = v ∨ u ∈ M ∧ v ∈ M := by
    have hmem_bp (u : MappingCone f) :
        mappingConeToReducedMap f hf u = ReducedMappingCone.basepoint f hf ↔ u ∈ M := by
      induction u using MappingCone.ind with
      | hapex => simp [hM_apex]
      | hcyl p =>
        rcases p with ⟨t, x⟩
        rw [mappingConeToReducedMap_mkCyl, ← ReducedMappingCone.mkBase_basepoint f hf,
          ReducedMappingCone.mkCyl_eq_mkBase_iff]
        constructor
        · rintro (⟨rfl | rfl, -⟩ | ⟨rfl, hfx⟩)
          · exact ⟨0, by simp⟩
          · exact ⟨t, rfl⟩
          · exact ⟨1, by
              change MappingCone.mkCyl f (1, x₀) = _
              rw [MappingCone.mkCyl_one, MappingCone.mkCyl_one, hfx, hf]⟩
        · rintro ⟨s, hs⟩
          rcases MappingCone.mkCyl_eq_mkCyl_iff.1 hs with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl, hfx⟩
          · exact Or.inl ⟨Or.inr rfl, rfl⟩
          · exact Or.inl ⟨Or.inl rfl, rfl⟩
          · exact Or.inr ⟨rfl, hfx.symm.trans hf⟩
      | hbase y =>
        rw [mappingConeToReducedMap_mkBase, ← ReducedMappingCone.mkBase_basepoint f hf,
          ReducedMappingCone.mkBase_inj]
        constructor
        · rintro rfl
          exact hM_base
        · rintro ⟨s, hs⟩
          obtain ⟨rfl, hfx⟩ := MappingCone.mkCyl_eq_mkBase_iff.1 hs
          exact (hf.symm.trans hfx).symm
    intro u v
    constructor
    · intro huv
      by_cases hu : u ∈ M
      · exact Or.inr ⟨hu, (hmem_bp v).1 (huv.symm.trans ((hmem_bp u).2 hu))⟩
      · left
        have hbp_u : mappingConeToReducedMap f hf u ≠ ReducedMappingCone.basepoint f hf :=
          fun h ↦ hu ((hmem_bp u).1 h)
        induction u using MappingCone.ind with
        | hapex => exact absurd (mappingConeToReducedMap_apex f hf) hbp_u
        | hcyl p =>
          rcases p with ⟨t₁, x₁⟩
          rw [mappingConeToReducedMap_mkCyl] at hbp_u
          induction v using MappingCone.ind with
          | hapex =>
            rw [mappingConeToReducedMap_mkCyl, mappingConeToReducedMap_apex] at huv
            exact absurd huv hbp_u
          | hcyl q =>
            rcases q with ⟨t₂, x₂⟩
            rw [mappingConeToReducedMap_mkCyl, mappingConeToReducedMap_mkCyl] at huv
            have hpinch : ReducedSuspension.mk x₀ (t₁, x₁) = ReducedSuspension.mk x₀ (t₂, x₂) := by
              have := congrArg (ReducedMappingCone.pinch f hf) huv
              simpa using this
            rcases ReducedSuspension.mk_eq_mk_iff.1 hpinch with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
            · rfl
            · rcases h1 with rfl | rfl | rfl
              · exact absurd (ReducedMappingCone.mkCyl_zero f hf x₁) hbp_u
              · rcases h2 with rfl | rfl | rfl
                · rw [ReducedMappingCone.mkCyl_zero] at huv
                  exact absurd huv hbp_u
                · rw [ReducedMappingCone.mkCyl_one, ReducedMappingCone.mkCyl_one,
                    ReducedMappingCone.mkBase_inj] at huv
                  rw [MappingCone.mkCyl_one, MappingCone.mkCyl_one, huv]
                · rw [ReducedMappingCone.mkCyl_basepoint] at huv
                  exact absurd huv hbp_u
              · exact absurd (ReducedMappingCone.mkCyl_basepoint f hf t₁) hbp_u
          | hbase y =>
            rw [mappingConeToReducedMap_mkCyl, mappingConeToReducedMap_mkBase] at huv
            rcases ReducedMappingCone.mkCyl_eq_mkBase_iff.1 huv with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (ReducedMappingCone.mkCyl_zero f hf x₁) hbp_u
            · exact absurd (ReducedMappingCone.mkCyl_basepoint f hf t₁) hbp_u
            · exact MappingCone.mkCyl_one x₁
        | hbase y =>
          rw [mappingConeToReducedMap_mkBase] at hbp_u
          induction v using MappingCone.ind with
          | hapex =>
            rw [mappingConeToReducedMap_mkBase, mappingConeToReducedMap_apex] at huv
            exact absurd huv hbp_u
          | hcyl q =>
            rcases q with ⟨t₂, x₂⟩
            rw [mappingConeToReducedMap_mkBase, mappingConeToReducedMap_mkCyl] at huv
            rcases ReducedMappingCone.mkCyl_eq_mkBase_iff.1 huv.symm with
                ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd (ReducedMappingCone.mkBase_basepoint f hf) hbp_u
            · exact absurd (ReducedMappingCone.mkBase_basepoint f hf) hbp_u
            · exact (MappingCone.mkCyl_one x₂).symm
          | hbase y' =>
            rw [mappingConeToReducedMap_mkBase, mappingConeToReducedMap_mkBase,
              ReducedMappingCone.mkBase_inj] at huv
            rw [huv]
    · rintro (rfl | ⟨hu, hv⟩)
      · rfl
      · exact ((hmem_bp u).2 hu).trans ((hmem_bp v).2 hv).symm
  let e := hM_hep.collapseHomotopyEquiv (isQuotientMap_mappingConeToReducedMap f hf) hfib
  have hto : e.toFun = mappingConeToReducedMap f hf :=
    ContinuousMap.ext (HasHomotopyExtensionProperty.collapseHomotopyEquiv_apply _ _ _)
  exact
    { toFun := mappingConeToReducedMap f hf
      invFun := e.invFun
      left_inv := hto ▸ e.left_inv
      right_inv := hto ▸ e.right_inv }

@[simp]
theorem mappingConeToReducedHomotopyEquiv_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (hX : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hY : HasHomotopyExtensionProperty ({y₀} : Set Y)) (u : MappingCone f) :
    mappingConeToReducedHomotopyEquiv f hf hX hY u = mappingConeToReducedMap f hf u := by
  simp [mappingConeToReducedHomotopyEquiv]

theorem mappingConeToReducedHomotopyEquiv_toFun {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (hX : HasHomotopyExtensionProperty ({x₀} : Set X))
    (hY : HasHomotopyExtensionProperty ({y₀} : Set Y)) :
    (mappingConeToReducedHomotopyEquiv f hf hX hY).toFun = mappingConeToReducedMap f hf :=
  ContinuousMap.ext (mappingConeToReducedHomotopyEquiv_apply f hf hX hY)

/-- Canonical quotient map `TopologicalSuspension A → ReducedSuspension A a₀` collapsing the
basepoint meridian (`\label{thm:sct-cc-collapse}`). -/
@[expose] def topSuspToRedSusp {A : Type*} [TopologicalSpace A] (a₀ : A) :
    C(TopologicalSuspension A, ReducedSuspension A a₀) :=
  TopologicalSuspension.lift (ReducedSuspension.basepoint a₀) (ReducedSuspension.basepoint a₀)
    (ReducedSuspension.mk a₀) (ReducedSuspension.mk_zero a₀) (ReducedSuspension.mk_one a₀)

@[simp]
theorem topSuspToRedSusp_north {A : Type*} [TopologicalSpace A] (a₀ : A) :
    topSuspToRedSusp a₀ (TopologicalSuspension.north A) = ReducedSuspension.basepoint a₀ :=
  TopologicalSuspension.lift_north _ _

@[simp]
theorem topSuspToRedSusp_south {A : Type*} [TopologicalSpace A] (a₀ : A) :
    topSuspToRedSusp a₀ (TopologicalSuspension.south A) = ReducedSuspension.basepoint a₀ :=
  TopologicalSuspension.lift_south _ _

@[simp]
theorem topSuspToRedSusp_mkSusp {A : Type*} [TopologicalSpace A] (a₀ : A) (p : I × A) :
    topSuspToRedSusp a₀ (TopologicalSuspension.mkSusp A p) = ReducedSuspension.mk a₀ p :=
  TopologicalSuspension.lift_mkSusp _ _ p

private def mappingConeConstHomeoTopSusp (A : Type*) [TopologicalSpace A] :
    MappingCone (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1})) ≃ₜ TopologicalSuspension A :=
  let toF : C(MappingCone (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1})),
      TopologicalSuspension A) :=
    MappingCone.lift (TopologicalSuspension.north A) (TopologicalSuspension.mkSusp A)
      ⟨fun _ : PUnit.{1} ↦ TopologicalSuspension.south A, continuous_const⟩
      TopologicalSuspension.mkSusp_zero TopologicalSuspension.mkSusp_one
  let invF : C(TopologicalSuspension A,
      MappingCone (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1}))) :=
    TopologicalSuspension.lift (MappingCone.apex _) (MappingCone.mkBase _ PUnit.unit)
      (MappingCone.mkCyl _) MappingCone.mkCyl_zero
      (fun a ↦ (MappingCone.mkCyl_one a).trans
        (congrArg (MappingCone.mkBase _) (ContinuousMap.const_apply PUnit.unit a)))
  { toFun := toF
    invFun := invF
    left_inv := fun z ↦ by
      induction z using MappingCone.ind with
      | hapex =>
        dsimp only [toF, invF]
        rw [MappingCone.lift_apex, TopologicalSuspension.lift_north]
      | hcyl p =>
        change invF (toF (MappingCone.mkCyl _ p)) = _
        dsimp only [toF, invF]
        rw [MappingCone.lift_mkCyl, TopologicalSuspension.lift_mkSusp]
      | hbase u =>
        cases u
        change invF (toF (MappingCone.mkBase _ PUnit.unit)) = _
        dsimp only [toF, invF]
        rw [MappingCone.lift_mkBase]
        exact TopologicalSuspension.lift_south _ _
    right_inv := fun z ↦ by
      induction z using TopologicalSuspension.ind with
      | hnorth =>
        dsimp only [toF, invF]
        rw [TopologicalSuspension.lift_north, MappingCone.lift_apex]
      | hsouth =>
        dsimp only [toF, invF]
        rw [TopologicalSuspension.lift_south, MappingCone.lift_mkBase, ContinuousMap.coe_mk]
      | hmerid p =>
        dsimp only [toF, invF]
        rw [TopologicalSuspension.lift_mkSusp, MappingCone.lift_mkCyl]
    continuous_toFun := toF.continuous
    continuous_invFun := invF.continuous }

/-- Canonical homeomorphism `ReducedMappingCone (const A PUnit) ≃ₜ ReducedSuspension A a₀`
(`\label{thm:sct-cc-collapse}`). -/
@[expose] def reducedMappingConeConstHomeoRedSusp {A : Type*} [TopologicalSpace A] (a₀ : A) :
    ReducedMappingCone (x₀ := a₀) (y₀ := PUnit.unit)
        (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1}))
        (ContinuousMap.const_apply PUnit.unit a₀) ≃ₜ
      ReducedSuspension A a₀ :=
  let hf : (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1})) a₀ = PUnit.unit :=
    ContinuousMap.const_apply PUnit.unit a₀
  let toF : C(ReducedMappingCone (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1})) hf,
      ReducedSuspension A a₀) :=
    ReducedMappingCone.lift (hf := hf) (ReducedSuspension.mk a₀)
      ⟨fun _ : PUnit.{1} ↦ ReducedSuspension.basepoint a₀, continuous_const⟩
      (ReducedSuspension.mk_zero a₀) (ReducedSuspension.mk_one a₀)
      (ReducedSuspension.mk_basepoint a₀)
  let invF : C(ReducedSuspension A a₀,
      ReducedMappingCone (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1})) hf) :=
    ReducedSuspension.lift (ReducedMappingCone.mkCyl _ hf) (ReducedMappingCone.basepoint _ hf)
      (ReducedMappingCone.mkCyl_zero _ hf)
      (fun a ↦ (ReducedMappingCone.mkCyl_one _ hf a).trans
        ((congrArg (ReducedMappingCone.mkBase _ hf) (ContinuousMap.const_apply PUnit.unit a)).trans
          (ReducedMappingCone.mkBase_basepoint _ hf)))
      (ReducedMappingCone.mkCyl_basepoint _ hf)
  { toFun := toF
    invFun := invF
    left_inv := fun z ↦ by
      induction z with
      | cyl p =>
        change invF (toF (ReducedMappingCone.mkCyl _ hf p)) = _
        dsimp only [toF, invF]
        rw [ReducedMappingCone.lift_mkCyl, ReducedSuspension.lift_mk]
      | base u =>
        cases u
        change invF (toF (ReducedMappingCone.mkBase _ hf PUnit.unit)) = _
        dsimp only [toF, invF]
        rw [ReducedMappingCone.lift_mkBase]
        exact (ReducedSuspension.lift_basepoint _ _ _ _ _).trans
          (ReducedMappingCone.mkBase_basepoint _ hf).symm
    right_inv := fun z ↦ by
      induction z with | hmk p =>
      dsimp only [toF, invF]
      rw [ReducedSuspension.lift_mk, ReducedMappingCone.lift_mkCyl]
    continuous_toFun := toF.continuous
    continuous_invFun := invF.continuous }

/-- **Collapse Homotopy Equivalence `TopologicalSuspension A ≃ₕ ReducedSuspension A a₀`**
(`\label{thm:sct-cc-collapse}`): when `(A, a₀)` is Hausdorff with HEP `{a₀}`,
`topSuspToRedSusp a₀` is a homotopy equivalence. -/
def topSuspToRedSuspHomotopyEquiv {A : Type} [TopologicalSpace A] [T2Space A]
    (a₀ : A) (hA : HasHomotopyExtensionProperty ({a₀} : Set A)) :
    ContinuousMap.HomotopyEquiv (TopologicalSuspension A) (ReducedSuspension A a₀) := by
  let hf : (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1})) a₀ = PUnit.unit :=
    ContinuousMap.const_apply PUnit.unit a₀
  let e1 := (mappingConeConstHomeoTopSusp A).symm.toHomotopyEquiv
  let e2 := mappingConeToReducedHomotopyEquiv
    (ContinuousMap.const A PUnit.unit : C(A, PUnit.{1})) hf hA
    (isClopen_discrete ({PUnit.unit} : Set PUnit.{1})).hasHomotopyExtensionProperty
  let e3 := (reducedMappingConeConstHomeoRedSusp a₀).toHomotopyEquiv
  let e := (e1.trans e2).trans e3
  have hto : e.toFun = topSuspToRedSusp a₀ :=
    TopologicalSuspension.hom_ext
      (by
        change reducedMappingConeConstHomeoRedSusp a₀
          (e2 ((mappingConeConstHomeoTopSusp A).symm (TopologicalSuspension.north A))) = _
        rw [mappingConeToReducedHomotopyEquiv_apply]
        have h1 : (mappingConeConstHomeoTopSusp A).symm (TopologicalSuspension.north A) =
            MappingCone.apex _ := TopologicalSuspension.lift_north _ _
        rw [h1, mappingConeToReducedMap_apex, topSuspToRedSusp_north]
        exact ReducedMappingCone.lift_basepoint _ _ _ _ _)
      (by
        change reducedMappingConeConstHomeoRedSusp a₀
          (e2 ((mappingConeConstHomeoTopSusp A).symm (TopologicalSuspension.south A))) = _
        rw [mappingConeToReducedHomotopyEquiv_apply]
        have h1 : (mappingConeConstHomeoTopSusp A).symm (TopologicalSuspension.south A) =
            MappingCone.mkBase _ PUnit.unit := TopologicalSuspension.lift_south _ _
        rw [h1, mappingConeToReducedMap_mkBase, topSuspToRedSusp_south]
        exact ReducedMappingCone.lift_mkBase _ _ _ _ _ PUnit.unit)
      (fun p ↦ by
        change reducedMappingConeConstHomeoRedSusp a₀
          (e2 ((mappingConeConstHomeoTopSusp A).symm (TopologicalSuspension.mkSusp A p))) = _
        rw [mappingConeToReducedHomotopyEquiv_apply]
        have h1 : (mappingConeConstHomeoTopSusp A).symm (TopologicalSuspension.mkSusp A p) =
            MappingCone.mkCyl _ p := TopologicalSuspension.lift_mkSusp _ _ p
        rw [h1, mappingConeToReducedMap_mkCyl, topSuspToRedSusp_mkSusp]
        exact ReducedMappingCone.lift_mkCyl _ _ _ _ _ p)
  exact
    { toFun := topSuspToRedSusp a₀
      invFun := e.invFun
      left_inv := hto ▸ e.left_inv
      right_inv := hto ▸ e.right_inv }

@[simp]
theorem topSuspToRedSuspHomotopyEquiv_apply {A : Type} [TopologicalSpace A] [T2Space A]
    (a₀ : A) (hA : HasHomotopyExtensionProperty ({a₀} : Set A))
    (u : TopologicalSuspension A) :
    topSuspToRedSuspHomotopyEquiv a₀ hA u = topSuspToRedSusp a₀ u := by
  simp [topSuspToRedSuspHomotopyEquiv]

theorem topSuspToRedSuspHomotopyEquiv_toFun {A : Type} [TopologicalSpace A] [T2Space A]
    (a₀ : A) (hA : HasHomotopyExtensionProperty ({a₀} : Set A)) :
    (topSuspToRedSuspHomotopyEquiv a₀ hA).toFun = topSuspToRedSusp a₀ :=
  ContinuousMap.ext (topSuspToRedSuspHomotopyEquiv_apply a₀ hA)

/-- `topSuspToRedSusp (mooreConeBase k d)` induces an isomorphism on singular homology in every
degree and for every coefficient module (`\label{thm:sct-cc-collapse}`). -/
theorem isIso_singularHomology_topSuspToRedSusp_mooreCone {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (k d q : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} R) q).obj M).map
      (TopCat.ofHom (topSuspToRedSusp (mooreConeBase k d)))) := by
  let e := topSuspToRedSuspHomotopyEquiv (mooreConeBase k d)
    (hasHomotopyExtensionProperty_mooreCone_basepoint k d)
  rw [← topSuspToRedSuspHomotopyEquiv_toFun (mooreConeBase k d)
    (hasHomotopyExtensionProperty_mooreCone_basepoint k d)]
  simpa only [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] using
    (e.singularHomologyIso M q).isIso_hom

end BasepointCofibrations

/-! ### 2. Reduced-Suspension Wedge-Multiplication Additivity on Homology -/

section ReducedSuspensionAdditivity

private abbrev unredSuspWedgePt (A : Type) : Bool → TopologicalSuspension A :=
  fun b ↦ Bool.rec (TopologicalSuspension.south A) (TopologicalSuspension.north A) b

private def halfScaleFirst : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩

private def halfScaleSecond : C(I, I) :=
  ⟨fun t ↦ Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), by fun_prop⟩

private def unredSuspComul (A : Type) [TopologicalSpace A] :
    C(TopologicalSuspension A, WedgeSum (unredSuspWedgePt A)) := by
  classical
  let wp := unredSuspWedgePt A
  let fL : C(I × A, WedgeSum wp) := (WedgeSum.incl wp false).comp
    ((TopologicalSuspension.mkSusp A).comp (halfScaleFirst.prodMap (.id A)))
  let fH : C(I × A, WedgeSum wp) := (WedgeSum.incl wp true).comp
    ((TopologicalSuspension.mkSusp A).comp (halfScaleSecond.prodMap (.id A)))
  refine TopologicalSuspension.lift
    (WedgeSum.incl wp false (TopologicalSuspension.north A))
    (WedgeSum.incl wp true (TopologicalSuspension.south A))
    ⟨fun p ↦ if (p.1 : ℝ) ≤ 1 / 2 then fL p else fH p,
      Continuous.if_le fL.continuous fH.continuous
        (continuous_subtype_val.comp continuous_fst) continuous_const fun ⟨t, a⟩ hp ↦ by
          change WedgeSum.incl wp false
              (TopologicalSuspension.mkSusp A (halfScaleFirst t, a)) =
            WedgeSum.incl wp true
              (TopologicalSuspension.mkSusp A (halfScaleSecond t, a))
          rw [show halfScaleFirst t = 1 from Subtype.ext (by
                change (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) : ℝ) = 1
                rw [hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
                simp),
            show halfScaleSecond t = 0 from Subtype.ext (by
                change (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) : ℝ) = 0
                rw [hp, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
                simp),
            TopologicalSuspension.mkSusp_one, TopologicalSuspension.mkSusp_zero]
          exact (WedgeSum.incl_apply_self (x := wp) false).trans
            (WedgeSum.incl_apply_self (x := wp) true).symm⟩
    (fun a ↦ by
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then fL (0, a) else fH (0, a)) = _
      rw [ite_eq_left (by norm_num)]
      change WedgeSum.incl wp false
        (TopologicalSuspension.mkSusp A (halfScaleFirst 0, a)) = _
      rw [show halfScaleFirst 0 = 0 from Subtype.ext (by simp [halfScaleFirst]),
        TopologicalSuspension.mkSusp_zero])
    (fun a ↦ by
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then fL (1, a) else fH (1, a)) = _
      rw [ite_eq_right (by norm_num)]
      change WedgeSum.incl wp true
        (TopologicalSuspension.mkSusp A (halfScaleSecond 1, a)) = _
      rw [show halfScaleSecond 1 = 1 from Subtype.ext (by
            change (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 : ℝ) - 1) : ℝ) = 1
            rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]
            simp),
        TopologicalSuspension.mkSusp_one])

private lemma unredSuspComul_mkSusp (A : Type) [TopologicalSpace A] (t : I) (a : A) :
    unredSuspComul A (TopologicalSuspension.mkSusp A (t, a)) =
      if (t : ℝ) ≤ 1 / 2 then
        WedgeSum.incl (unredSuspWedgePt A) false
          (TopologicalSuspension.mkSusp A (halfScaleFirst t, a))
      else
        WedgeSum.incl (unredSuspWedgePt A) true
          (TopologicalSuspension.mkSusp A (halfScaleSecond t, a)) := by
  dsimp only [unredSuspComul]
  rw [TopologicalSuspension.lift_mkSusp]
  rfl

private def capHalfCyl (A : Type) : Set (I × A) := {p | p.1 ≠ 1}

private def capQuotMap (A : Type) [TopologicalSpace A] :
    Unit ⊕ capHalfCyl A → TopologicalSuspension.upperCap A :=
  Sum.elim (fun _ ↦ ⟨TopologicalSuspension.north A, TopologicalSuspension.north_mem_upperCap A⟩)
    (fun p ↦ ⟨TopologicalSuspension.mkSusp A p.1,
      (TopologicalSuspension.mkSusp_mem_upperCap_iff A).2 p.2⟩)

private lemma isQuotientMap_capQuotMap (A : Type) [TopologicalSpace A] :
    IsQuotientMap (capQuotMap A) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun S ↦ ⟨?_, fun hS ↦ ?_⟩⟩
  · rintro ⟨z, hz⟩
    induction z using TopologicalSuspension.ind with
    | hnorth => exact ⟨.inl (), rfl⟩
    | hsouth => exact (TopologicalSuspension.south_notMem_upperCap A hz).elim
    | hmerid q =>
      exact ⟨.inr ⟨q, (TopologicalSuspension.mkSusp_mem_upperCap_iff A).1 hz⟩, rfl⟩
  · exact fun hS ↦ hS.preimage (continuous_sum_dom.2 ⟨continuous_const,
      ((TopologicalSuspension.mkSusp A).continuous.comp continuous_subtype_val).subtype_mk _⟩)
  · rw [← isOpen_compl_iff] at hS ⊢
    have hS' : IsOpen (capQuotMap A ⁻¹' Sᶜ) := hS
    rw [isOpen_sum_iff] at hS'
    obtain ⟨-, hScyl⟩ := hS'
    let U : Set (TopologicalSuspension A) := Subtype.val '' Sᶜ
    suffices IsOpen U by
      have heq : Subtype.val ⁻¹' U = Sᶜ := preimage_image_eq Sᶜ Subtype.val_injective
      exact heq ▸ this.preimage continuous_subtype_val
    rw [TopologicalSuspension.isOpen_iff_preimage]
    have hsub : TopologicalSuspension.mkSusp A ⁻¹' U ⊆ capHalfCyl A := by
      rintro ⟨t, x⟩ ⟨⟨z, hz⟩, -, hzp⟩
      change z = TopologicalSuspension.mkSusp A (t, x) at hzp
      rw [hzp] at hz
      exact (TopologicalSuspension.mkSusp_mem_upperCap_iff A).1 hz
    have hpre : (Subtype.val : capHalfCyl A → I × A) ⁻¹' (TopologicalSuspension.mkSusp A ⁻¹' U) =
        Sum.inr ⁻¹' (capQuotMap A ⁻¹' Sᶜ) := by
      ext p
      simp only [mem_preimage, capQuotMap, Sum.elim_inr, U]
      refine ⟨fun ⟨s, hs, hsp⟩ ↦ ?_, fun hp ↦ ⟨_, hp, rfl⟩⟩
      have heq : s = ⟨TopologicalSuspension.mkSusp A p.1,
          (TopologicalSuspension.mkSusp_mem_upperCap_iff A).2 p.2⟩ := Subtype.ext hsp
      exact heq ▸ hs
    have himg : (Subtype.val : capHalfCyl A → I × A) ''
        ((Subtype.val : capHalfCyl A → I × A) ⁻¹' (TopologicalSuspension.mkSusp A ⁻¹' U)) =
        TopologicalSuspension.mkSusp A ⁻¹' U := by
      ext p
      refine ⟨?_, fun hp ↦ ⟨⟨p, hsub hp⟩, hp, rfl⟩⟩
      rintro ⟨q, hq, rfl⟩
      exact hq
    rw [← himg]
    have hopen : IsOpen (capHalfCyl A) :=
      (isClosed_singleton.preimage continuous_fst).isOpen_compl
    exact hopen.isOpenMap_subtype_val _ (hpre ▸ hScyl)

private lemma convexComb_zero_ne_one_aux {t s : I} (ht : t ≠ 1) :
    Icc.convexComb t 0 s ≠ 1 := by
  intro h1
  have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (Subtype.coe_ne_coe.2 ht)
  have hval : (Icc.convexComb t 0 s : ℝ) = 1 := congrArg Subtype.val h1
  rw [Icc.coe_convexComb, Icc.coe_zero, mul_zero, add_zero] at hval
  nlinarith [s.2.1, s.2.2, t.2.1]

private def capScaleRaw (A : Type) [TopologicalSpace A] (s : I) :
    Unit ⊕ capHalfCyl A → TopologicalSuspension.upperCap A
  | .inl _ => ⟨TopologicalSuspension.north A, TopologicalSuspension.north_mem_upperCap A⟩
  | .inr p =>
    ⟨TopologicalSuspension.mkSusp A (Icc.convexComb p.1.1 0 s, p.1.2),
      (TopologicalSuspension.mkSusp_mem_upperCap_iff A).2 (convexComb_zero_ne_one_aux p.2)⟩

private lemma capScaleRaw_congr (A : Type) [TopologicalSpace A] (s : I)
    {a b : Unit ⊕ capHalfCyl A} (hab : capQuotMap A a = capQuotMap A b) :
    capScaleRaw A s a = capScaleRaw A s b := by
  have hval := congrArg Subtype.val hab
  rcases a with ⟨⟩ | ⟨⟨t₁, x₁⟩, ht₁⟩ <;> rcases b with ⟨⟩ | ⟨⟨t₂, x₂⟩, ht₂⟩
  · rfl
  · simp only [capQuotMap, Sum.elim_inl, Sum.elim_inr,
      TopologicalSuspension.north_eq_mkSusp_iff] at hval
    subst hval
    simp [capScaleRaw]
  · simp only [capQuotMap, Sum.elim_inl, Sum.elim_inr,
      TopologicalSuspension.mkSusp_eq_north_iff] at hval
    subst hval
    simp [capScaleRaw]
  · simp only [capQuotMap, Sum.elim_inr, TopologicalSuspension.mkSusp_eq_mkSusp_iff] at hval
    rcases hval with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, -⟩
    · rfl
    · simp [capScaleRaw]
    · exact absurd h1 ht₁

private lemma nonempty_homotopyRel_poleNbhd (A : Type) [TopologicalSpace A] (b : Bool) :
    let U : Bool → Set (TopologicalSuspension A) :=
      fun b ↦ Bool.rec (TopologicalSuspension.lowerCap A) (TopologicalSuspension.upperCap A) b
    have hxU : unredSuspWedgePt A b ∈ U b :=
      Bool.rec (TopologicalSuspension.south_mem_lowerCap A)
        (TopologicalSuspension.north_mem_upperCap A) b
    Nonempty ((ContinuousMap.id ↥(U b)).HomotopyRel
      (ContinuousMap.const ↥(U b) ⟨unredSuspWedgePt A b, hxU⟩)
      {⟨unredSuspWedgePt A b, hxU⟩}) := by
  intro U hxU
  let nPt : ↥(TopologicalSuspension.upperCap A) :=
    ⟨TopologicalSuspension.north A, TopologicalSuspension.north_mem_upperCap A⟩
  let hfun : I × TopologicalSuspension.upperCap A → TopologicalSuspension.upperCap A :=
    fun q ↦ capScaleRaw A q.1 (Function.surjInv (isQuotientMap_capQuotMap A).surjective q.2)
  have hfun_quot (s : I) (a : Unit ⊕ capHalfCyl A) :
      hfun (s, capQuotMap A a) = capScaleRaw A s a :=
    capScaleRaw_congr A s (Function.surjInv_eq (isQuotientMap_capQuotMap A).surjective _)
  have hfun_cont : Continuous hfun := by
    refine (isQuotientMap_capQuotMap A).continuous_lift_prod_right ?_
    have hcongr : (fun q : I × (Unit ⊕ capHalfCyl A) ↦ hfun (q.1, capQuotMap A q.2)) =
        fun q ↦ capScaleRaw A q.1 q.2 :=
      funext fun q ↦ hfun_quot q.1 q.2
    rw [hcongr, ← Homeomorph.prodSumDistrib.symm.comp_continuous_iff', continuous_sum_dom]
    refine ⟨continuous_const, ?_⟩
    exact (((TopologicalSuspension.mkSusp A).continuous.comp
      ((Icc.continuous_convexComb_prod.comp
        (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
          (continuous_const.prodMk continuous_fst))).prodMk
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd)))).subtype_mk _
  have hN : Nonempty ((ContinuousMap.id _).HomotopyRel (ContinuousMap.const _ nPt) {nPt}) := ⟨{
    toFun := hfun
    continuous_toFun := hfun_cont
    map_zero_left := fun u ↦ by
      obtain ⟨a, rfl⟩ := (isQuotientMap_capQuotMap A).surjective u
      rw [hfun_quot]
      rcases a with ⟨⟩ | p <;> simp [capScaleRaw, capQuotMap]
    map_one_left := fun u ↦ by
      obtain ⟨a, rfl⟩ := (isQuotientMap_capQuotMap A).surjective u
      rw [hfun_quot]
      rcases a with ⟨⟩ | p <;> simp [capScaleRaw, nPt]
    prop' := fun s u hu ↦ by
      rw [mem_singleton_iff.1 hu]
      exact hfun_quot s (.inl ()) }⟩
  cases b
  · obtain ⟨H⟩ := hN
    let sym := TopologicalSuspension.symmHomeomorph A
    have hsym_inv (z : TopologicalSuspension A) : sym (sym z) = z := by
      have hsym : sym.symm = sym := TopologicalSuspension.symmHomeomorph_symm A
      simpa only [hsym] using sym.apply_symm_apply z
    have hmemL (u : TopologicalSuspension.upperCap A) :
        sym u.1 ∈ TopologicalSuspension.lowerCap A := by
      rw [TopologicalSuspension.lowerCap_def]
      intro h
      have hu : u.1 ≠ TopologicalSuspension.south A := by
        simpa only [TopologicalSuspension.upperCap_def, Set.mem_compl_iff,
          Set.mem_singleton_iff] using u.2
      exact hu (by
        have h1 := congrArg sym h
        rw [hsym_inv] at h1
        exact h1.trans (TopologicalSuspension.symmHomeomorph_north A))
    have hmemU (v : TopologicalSuspension.lowerCap A) :
        sym v.1 ∈ TopologicalSuspension.upperCap A := by
      rw [TopologicalSuspension.upperCap_def]
      intro h
      have hv : v.1 ≠ TopologicalSuspension.north A := by
        simpa only [TopologicalSuspension.lowerCap_def, Set.mem_compl_iff,
          Set.mem_singleton_iff] using v.2
      exact hv (by
        have h1 := congrArg sym h
        rw [hsym_inv] at h1
        exact h1.trans (TopologicalSuspension.symmHomeomorph_south A))
    let e : TopologicalSuspension.upperCap A ≃ₜ TopologicalSuspension.lowerCap A :=
      { toFun := fun u ↦ ⟨sym u.1, hmemL u⟩
        invFun := fun v ↦ ⟨sym v.1, hmemU v⟩
        left_inv := fun u ↦ Subtype.ext (hsym_inv u.1)
        right_inv := fun v ↦ Subtype.ext (hsym_inv v.1)
        continuous_toFun := (sym.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (sym.continuous.comp continuous_subtype_val).subtype_mk _ }
    exact ⟨{
      toFun := fun p ↦ e (H (p.1, e.symm p.2))
      continuous_toFun := e.continuous.comp
        (H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
      map_zero_left := fun v ↦ by simp [H.apply_zero]
      map_one_left := fun v ↦ Subtype.ext (by
        change sym (H (1, e.symm v)).1 = TopologicalSuspension.south A
        rw [H.apply_one]
        exact TopologicalSuspension.symmHomeomorph_north A)
      prop' := fun s v hv ↦ by
        rw [mem_singleton_iff.1 hv]
        change e (H (s, e.symm ⟨TopologicalSuspension.south A, hxU⟩)) = _
        have hHs : H (s, nPt) = nPt := H.prop' s nPt (mem_singleton _)
        have hinv : e.symm ⟨TopologicalSuspension.south A, hxU⟩ = nPt :=
          Subtype.ext (TopologicalSuspension.symmHomeomorph_south A)
        rw [hinv, hHs]
        exact Subtype.ext (TopologicalSuspension.symmHomeomorph_north A) }⟩
  · exact hN

private lemma proj_comp_unredSuspComul_homotopic (A : Type) [TopologicalSpace A] (b : Bool) :
    ((WedgeSum.proj (unredSuspWedgePt A) b).comp (unredSuspComul A)).Homotopic
      (ContinuousMap.id (TopologicalSuspension A)) := by
  let sc : I × I → I := fun p ↦ Set.projIcc 0 1 zero_le_one
    (cond b ((1 + (p.1 : ℝ)) * (p.2 : ℝ) - (p.1 : ℝ)) ((1 + (p.1 : ℝ)) * (p.2 : ℝ)))
  have hsc : Continuous sc := by cases b <;> dsimp [sc, cond] <;> fun_prop
  have h0 (s : I) : sc (s, 0) = 0 := Subtype.ext <| by
    cases b <;> simp only [sc, cond, Set.Icc.coe_zero, mul_zero]
    · simp
    · exact congrArg Subtype.val (Set.projIcc_of_le_left zero_le_one (by linarith [s.2.1]))
  have h1 (s : I) : sc (s, 1) = 1 := Subtype.ext <| by
    cases b <;> simp only [sc, cond, Set.Icc.coe_one, mul_one] <;>
      exact congrArg Subtype.val (Set.projIcc_of_right_le zero_le_one (by linarith [s.2.1]))
  let slice (s : I) : C(TopologicalSuspension A, TopologicalSuspension A) :=
    TopologicalSuspension.lift (TopologicalSuspension.north A) (TopologicalSuspension.south A)
      ⟨fun p ↦ TopologicalSuspension.mkSusp A (sc (s, p.1), p.2),
        (TopologicalSuspension.mkSusp A).continuous.comp
          ((hsc.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)⟩
      (fun _ ↦ by simp [h0 s]) (fun _ ↦ by simp [h1 s])
  have hslice_n (s : I) : slice s (TopologicalSuspension.north A) = TopologicalSuspension.north A :=
    TopologicalSuspension.lift_north _ _
  have hslice_s (s : I) : slice s (TopologicalSuspension.south A) = TopologicalSuspension.south A :=
    TopologicalSuspension.lift_south _ _
  have hslice_m (s : I) (p : I × A) :
      slice s (TopologicalSuspension.mkSusp A p) =
        TopologicalSuspension.mkSusp A (sc (s, p.1), p.2) :=
    TopologicalSuspension.lift_mkSusp _ _ p
  refine ContinuousMap.Homotopic.symm ⟨{
    toFun := fun p ↦ slice p.1 p.2
    continuous_toFun := by
      rw [TopologicalSuspension.continuous_prod_iff]
      refine ⟨?_, ?_, ?_⟩
      · have heq : (fun z : I ↦ slice z (TopologicalSuspension.north A)) =
            fun _ ↦ TopologicalSuspension.north A := funext hslice_n
        rw [heq]
        exact continuous_const
      · have heq : (fun z : I ↦ slice z (TopologicalSuspension.south A)) =
            fun _ ↦ TopologicalSuspension.south A := funext hslice_s
        rw [heq]
        exact continuous_const
      · have heq : (fun q : I × (I × A) ↦ slice q.1 (TopologicalSuspension.mkSusp A q.2)) =
            fun q ↦ TopologicalSuspension.mkSusp A (sc (q.1, q.2.1), q.2.2) :=
          funext fun q ↦ hslice_m q.1 q.2
        rw [heq]
        exact (TopologicalSuspension.mkSusp A).continuous.comp
          ((hsc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd))
    map_zero_left := fun x ↦ by
      induction x using TopologicalSuspension.ind with
      | hnorth => exact hslice_n 0
      | hsouth => exact hslice_s 0
      | hmerid p =>
        rw [hslice_m]
        exact congrArg (fun u ↦ TopologicalSuspension.mkSusp A (u, p.2))
          (Subtype.ext <| by cases b <;> simp [sc, cond])
    map_one_left := fun x ↦ by
      induction x using TopologicalSuspension.ind with
      | hnorth =>
        rw [hslice_n]
        cases b <;> simp [unredSuspComul, WedgeSum.proj_incl_self, WedgeSum.proj_incl_of_ne]
      | hsouth =>
        rw [hslice_s]
        cases b <;> simp [unredSuspComul, WedgeSum.proj_incl_self, WedgeSum.proj_incl_of_ne]
      | hmerid p =>
        rcases p with ⟨t, a⟩
        let wp := unredSuspWedgePt A
        rw [hslice_m]
        change TopologicalSuspension.mkSusp A (sc (1, t), a) =
          WedgeSum.proj wp b (unredSuspComul A (TopologicalSuspension.mkSusp A (t, a)))
        rw [unredSuspComul_mkSusp]
        by_cases hp : (t : ℝ) ≤ 1 / 2
        · rw [ite_eq_left hp]
          cases b
          · rw [WedgeSum.proj_incl_self]
            refine congrArg (fun u ↦ TopologicalSuspension.mkSusp A (u, a)) (Subtype.ext ?_)
            simp only [sc, cond, Icc.coe_one, halfScaleFirst, ContinuousMap.coe_mk]
            ring_nf
          · rw [WedgeSum.proj_incl_of_ne (x := wp) (by decide : false ≠ true),
              show sc (1, t) = 0 from Subtype.ext (by
                simpa [sc, cond] using Set.projIcc_of_le_left zero_le_one
                  (by linarith : (1 + (1 : ℝ)) * (t : ℝ) - 1 ≤ 0)),
              TopologicalSuspension.mkSusp_zero]
        · rw [ite_eq_right hp]
          cases b
          · rw [WedgeSum.proj_incl_of_ne (x := wp) (by decide : true ≠ false),
              show sc (1, t) = 1 from Subtype.ext (by
                simpa [sc, cond] using Set.projIcc_of_right_le zero_le_one
                  (by linarith [not_le.1 hp] : (1 : ℝ) ≤ (1 + (1 : ℝ)) * (t : ℝ))),
              TopologicalSuspension.mkSusp_one]
          · rw [WedgeSum.proj_incl_self]
            refine congrArg (fun u ↦ TopologicalSuspension.mkSusp A (u, a)) (Subtype.ext ?_)
            simp only [sc, cond, Icc.coe_one, halfScaleSecond, ContinuousMap.coe_mk]
            ring_nf }⟩

private lemma reducedSingularHomologyFunctor_map_const {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) :
    (reducedSingularHomologyFunctor M n).map (TopCat.ofHom (ContinuousMap.const X y₀)) = 0 := by
  have h0 : (reducedSingularHomologyFunctor M n).map (TopCat.ofHom (.const X PUnit.unit)) = 0 :=
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace M (TopCat.of PUnit) n).eq_of_tgt _ 0
  rw [show TopCat.ofHom (.const X y₀) = TopCat.ofHom (.const X PUnit.unit) ≫
      TopCat.ofHom (.const PUnit y₀) from rfl, Functor.map_comp, h0, Limits.zero_comp]

/-- **Reduced-Suspension Wedge-Multiplication Additivity on Homology**
(`\label{thm:sct-cc-susp-add}`): when `(A, a₀)` is Hausdorff with HEP `{a₀}`, the
co-H-space pinch sum `ReducedSuspension.wedgeMul Φ₁ Φ₂` acts as `H_{n+1}(Φ₁; M) + H_{n+1}(Φ₂; M)`
on singular homology for every degree `n` and every coefficient module `M`. -/
theorem reducedSusp_wedgeMul_homology {A X : Type} [TopologicalSpace A]
    [T2Space A] [TopologicalSpace X] {a₀ : A} {x₀ : X}
    (hA : HasHomotopyExtensionProperty ({a₀} : Set A)) {R : Type} [CommRing R]
    (M : ModuleCat.{0} R) (n : ℕ)
    (Φ₁ Φ₂ : BasedMap (ReducedSuspension A a₀) X (ReducedSuspension.basepoint a₀) x₀) :
    ((singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj M).map
        (TopCat.ofHom (ReducedSuspension.wedgeMul Φ₁ Φ₂).1) =
      ((singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj M).map (TopCat.ofHom Φ₁.1) +
      ((singularHomologyFunctor (ModuleCat.{0} R) (n + 1)).obj M).map (TopCat.ofHom Φ₂.1) := by
  let _ : AB4OfSize.{0} (ModuleCat.{0} R) := inferInstance
  let wp := unredSuspWedgePt A
  let S_u := TopCat.of (TopologicalSuspension A)
  let eW := WedgeSum.reducedSingularHomologyIso wp M
    (Bool.rec TopologicalSuspension.isClosed_singleton_south
      TopologicalSuspension.isClosed_singleton_north)
    (Bool.rec (TopologicalSuspension.lowerCap A) (TopologicalSuspension.upperCap A))
    (Bool.rec (TopologicalSuspension.isOpen_lowerCap A) (TopologicalSuspension.isOpen_upperCap A))
    (Bool.rec (TopologicalSuspension.south_mem_lowerCap A)
      (TopologicalSuspension.north_mem_upperCap A))
    (nonempty_homotopyRel_poleNbhd A) (n + 1)
  let i₀ := TopCat.ofHom (WedgeSum.incl wp false)
  let i₁ := TopCat.ofHom (WedgeSum.incl wp true)
  let c := TopCat.ofHom (unredSuspComul A)
  let F := WedgeSum.lift (x := wp)
    (Bool.rec (Φ₁.1.comp (topSuspToRedSusp a₀)) (Φ₂.1.comp (topSuspToRedSusp a₀))) x₀
    (fun b ↦ by
      cases b
      · change Φ₁.1 (topSuspToRedSusp a₀ (TopologicalSuspension.south A)) = x₀
        rw [topSuspToRedSusp_south]
        exact Φ₁.2
      · change Φ₂.1 (topSuspToRedSusp a₀ (TopologicalSuspension.north A)) = x₀
        rw [topSuspToRedSusp_north]
        exact Φ₂.2)
  have hF_comp : F.comp (unredSuspComul A) =
      (ReducedSuspension.wedgeMul Φ₁ Φ₂).1.comp (topSuspToRedSusp a₀) :=
    TopologicalSuspension.hom_ext
      (by simp [F, wp, unredSuspComul, topSuspToRedSusp, ReducedSuspension.wedgeMul_def, Φ₁.2])
      (by simp [F, wp, unredSuspComul, topSuspToRedSusp, ReducedSuspension.wedgeMul_def, Φ₂.2])
      (fun ⟨t, a⟩ ↦ by
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, unredSuspComul_mkSusp,
          topSuspToRedSusp_mkSusp, ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [ite_eq_left ht, ReducedSuspension.comul_mk_of_le ht]
          simp [F, wp, halfScaleFirst]
        · rw [ite_eq_right ht, ReducedSuspension.comul_mk_of_not_le ht]
          simp [F, wp, halfScaleSecond])
  let Hmap := singH M (n + 1)
  let Red := reducedSingularHomologyFunctor M (n + 1)
  have hcomul_red : Red.map c = Red.map i₀ + Red.map i₁ := by
    let P_bool : Bool → ModuleCat.{0} R := fun _ ↦ Red.obj S_u
    have hproj_eq (b : Bool) : Red.map (TopCat.ofHom (WedgeSum.proj wp b)) =
        eW.hom ≫ Sigma.desc (fun b' : Bool ↦ if b' = b then 𝟙 (P_bool b') else 0) := by
      rw [← Iso.inv_comp_eq]
      refine Limits.Sigma.hom_ext _ _ fun b' ↦ ?_
      rw [WedgeSum.ι_reducedSingularHomologyIso_inv_assoc, ← Functor.map_comp, ← TopCat.ofHom_comp,
        colimit.ι_desc, Cofan.mk_ι_app]
      by_cases hbb : b' = b
      · subst hbb
        rw [ite_eq_left rfl, WedgeSum.proj_comp_incl]
        exact CategoryTheory.Functor.map_id _ _
      · rw [ite_eq_right hbb,
          show (WedgeSum.proj wp b).comp (WedgeSum.incl wp b') = ContinuousMap.const _ (wp b) from
            ContinuousMap.ext fun z ↦ WedgeSum.proj_incl_of_ne (x := wp) hbb z]
        exact reducedSingularHomologyFunctor_map_const M (n + 1) _
    have hpc (b : Bool) : Red.map c ≫ Red.map (TopCat.ofHom (WedgeSum.proj wp b)) = 𝟙 _ := by
      rw [← Functor.map_comp, ← TopCat.ofHom_comp]
      obtain ⟨Ht⟩ := proj_comp_unredSuspComul_homotopic A b
      exact (reducedSingularHomologyFunctor_map_eq_of_homotopy M
        { toFun := Ht, continuous_toFun := Ht.continuous, map_zero_left := Ht.apply_zero,
          map_one_left := Ht.apply_one } (n + 1)).trans (CategoryTheory.Functor.map_id Red S_u)
    let d0 := Sigma.desc (fun b' : Bool ↦ if b' = false then 𝟙 (P_bool b') else 0)
    let d1 := Sigma.desc (fun b' : Bool ↦ if b' = true then 𝟙 (P_bool b') else 0)
    have hid_sum : 𝟙 (∐ P_bool) = d0 ≫ Sigma.ι P_bool false + d1 ≫ Sigma.ι P_bool true :=
      Limits.Sigma.hom_ext _ _ fun b' ↦ by
        rw [Category.comp_id, Preadditive.comp_add]
        dsimp only [d0, d1]
        rw [colimit.ι_desc_assoc, colimit.ι_desc_assoc]
        cases b' <;> simp
    calc Red.map c = Red.map c ≫ eW.hom ≫ 𝟙 (∐ P_bool) ≫ eW.inv := by
          rw [Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      _ = (Red.map c ≫ (eW.hom ≫ d0)) ≫ (Sigma.ι P_bool false ≫ eW.inv) +
          (Red.map c ≫ (eW.hom ≫ d1)) ≫ (Sigma.ι P_bool true ≫ eW.inv) := by
          rw [hid_sum, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add]
          simp only [Category.assoc]
      _ = Red.map i₀ + Red.map i₁ := by
          rw [← hproj_eq false, ← hproj_eq true, hpc false, hpc true,
            WedgeSum.ι_reducedSingularHomologyIso_inv, WedgeSum.ι_reducedSingularHomologyIso_inv,
            Category.id_comp, Category.id_comp]
  have hcomul : Hmap.map c = Hmap.map i₀ + Hmap.map i₁ := by
    let e := reducedSingularHomologySuccIso M n
    have hnat (g : S_u ⟶ TopCat.of (WedgeSum wp)) :
        (e.app S_u).hom ≫ Hmap.map g = Red.map g ≫ (e.app _).hom := (e.hom.naturality g).symm
    rw [← cancel_epi (e.app S_u).hom, Preadditive.comp_add, hnat c, hnat i₀, hnat i₁,
      ← Preadditive.add_comp, hcomul_red]
  have hIsoQ : IsIso (Hmap.map (TopCat.ofHom (topSuspToRedSusp a₀))) := by
    let e := topSuspToRedSuspHomotopyEquiv a₀ hA
    rw [← topSuspToRedSuspHomotopyEquiv_toFun a₀ hA]
    simpa only [ContinuousMap.HomotopyEquiv.singularHomologyIso_hom] using
      (e.singularHomologyIso M (n + 1)).isIso_hom
  rw [← cancel_epi (Hmap.map (TopCat.ofHom (topSuspToRedSusp a₀))), Preadditive.comp_add]
  calc Hmap.map (TopCat.ofHom (topSuspToRedSusp a₀)) ≫
        Hmap.map (TopCat.ofHom (ReducedSuspension.wedgeMul Φ₁ Φ₂).1)
      = Hmap.map (TopCat.ofHom (F.comp (unredSuspComul A))) := by
          rw [← Functor.map_comp, ← TopCat.ofHom_comp, hF_comp]
    _ = (Hmap.map i₀ + Hmap.map i₁) ≫ Hmap.map (TopCat.ofHom F) := by
          rw [TopCat.ofHom_comp, Functor.map_comp, hcomul]
    _ = Hmap.map (TopCat.ofHom (F.comp (WedgeSum.incl wp false))) +
          Hmap.map (TopCat.ofHom (F.comp (WedgeSum.incl wp true))) := by
          rw [Preadditive.add_comp, ← Functor.map_comp, ← Functor.map_comp]
          rfl
    _ = Hmap.map (TopCat.ofHom (topSuspToRedSusp a₀)) ≫ Hmap.map (TopCat.ofHom Φ₁.1) +
          Hmap.map (TopCat.ofHom (topSuspToRedSusp a₀)) ≫ Hmap.map (TopCat.ofHom Φ₂.1) := by
          rw [show F.comp (WedgeSum.incl wp false) = Φ₁.1.comp (topSuspToRedSusp a₀) from
              ContinuousMap.ext fun _ ↦ by simp [F],
            show F.comp (WedgeSum.incl wp true) = Φ₂.1.comp (topSuspToRedSusp a₀) from
              ContinuousMap.ext fun _ ↦ by simp [F],
            TopCat.ofHom_comp, TopCat.ofHom_comp, Functor.map_comp, Functor.map_comp]

end ReducedSuspensionAdditivity

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.ConeCofibration
