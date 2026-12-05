/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.SmashProduct
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreExponent

/-!
# Moore-Cone Smash Homeomorphisms, Compact-Hausdorff Quotients, and Odd-Degree Comultiplications

Following J. A. Neisendorfer (*Algebraic Methods in Unstable Homotopy Theory*, Cambridge Univ.
Press, 2010, Ch. 1–2) and W. Browder (*Algebraic K-Theory with Coefficients $\mathbb{Z}/p$*, LNM
**657**, Springer, 1978, §1), this module builds the geometric smash-product infrastructure for
odd-degree Moore spaces `P^n(d)` under standard Lean axioms (`[propext, Classical.choice,
Quot.sound]`, `0` megatheorems, `0` `import all`):

1. **Circle & Smash-Suspension Homeomorphisms**: `circleHomeoSuspBool : Σ S⁰ ≃ₜ S¹` and
   `sphereOneSmashHomeo : Y ∧ S¹ ≃ₜ Σ Y` for locally compact `Y`.
2. **Compact Hausdorff Reduced Mapping Cones**: proves `CompactSpace`, `T2Space`, and
   `LocallyCompactSpace` for `ReducedMappingCone f hf` over compact Hausdorff `X, Y`, and
   constructs `mooreConeSmashSphereOneHomeo : MC k d ∧ S¹ ≃ₜ MC (k + 1) d`,
   `sphereTwoSmashMooreCone0Homeo : S² ∧ MC 0 d ≃ₜ MC 2 d`, and the general cofiber-smash
   homeomorphism `smashReducedMappingConeHomeo : A ∧ C_*(f) ≃ₜ C_*(id_A ∧ f)` intertwining pinch
   maps strictly.
3. **Nullhomotopic Cofiber Sections & Odd-Degree Moore Smash Comultiplication**: constructs
   `sectionOfNullhomotopy : Σ W → C_*(g)` with `pinch g ∘ sectionOfNullhomotopy ≃_* id_{Σ W}`,
   deduces from `MooreExponent.pow_mooreSuspId_eq_one` that `id_{MC k d} ∧ sphereDegreeMap 0 d`
   is pointed-nullhomotopic for every odd `d` and every `k : ℕ`, and constructs the Browder–
   Neisendorfer Moore smash comultiplications `mooreSmashComulRight`, `mooreSmashComul22`, and
   `mooreSmashComul` with explicit pinch laws.
-/

public noncomputable section

open Metric Set Topology Topology.Homotopy TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreExponent
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.SphereDegreeMap
open scoped Topology.Homotopy unitInterval

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreConeSmash

private abbrev S1 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private abbrev MC (k d : ℕ) : Type :=
  ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev mcBase (k d : ℕ) : MC k d :=
  ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)

private abbrev SMC (k d : ℕ) : Type := ReducedSuspension (MC k d) (mcBase k d)

private abbrev smcBase (k d : ℕ) : SMC k d := ReducedSuspension.basepoint (mcBase k d)

private abbrev toCMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    C(A, B) := ⟨e, e.continuous⟩

private lemma homeo_refl_apply {A : Type*} [TopologicalSpace A] (a : A) :
    Homeomorph.refl A a = a := rfl

/-! ### 1. Circle–Suspension Homeomorphism `Σ Bool ≃ₜ S¹` and `Y ∧ S¹ ≃ₜ Σ Y` -/

section CircleSmash

private def circleSuspRaw : C(I × Bool, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨fun p ↦ if p.2 then cubeToSphere 1 (fun _ ↦ p.1) else sphereNorthPole 1, by
    refine continuous_prod_of_discrete_right.2 fun b ↦ ?_
    cases b
    · exact continuous_const
    · exact (cubeToSphere 1).continuous.comp (continuous_pi fun _ ↦ continuous_id)⟩

private def circleSuspToFun :
    C(ReducedSuspension Bool false, Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ReducedSuspension.lift circleSuspRaw (sphereNorthPole 1)
    (fun b ↦ by
      cases b
      · change sphereNorthPole 1 = sphereNorthPole 1
        rfl
      · change cubeToSphere 1 (fun _ ↦ 0) = sphereNorthPole 1
        exact cubeToSphere_eq_sphereNorthPole_iff.2 ⟨0, Or.inl rfl⟩)
    (fun b ↦ by
      cases b
      · change sphereNorthPole 1 = sphereNorthPole 1
        rfl
      · change cubeToSphere 1 (fun _ ↦ 1) = sphereNorthPole 1
        exact cubeToSphere_eq_sphereNorthPole_iff.2 ⟨0, Or.inr rfl⟩)
    (fun _ ↦ by
      change sphereNorthPole 1 = sphereNorthPole 1
      rfl)

private lemma bijective_circleSuspToFun : Function.Bijective circleSuspToFun := by
  refine ⟨?_, ?_⟩
  · intro u v huv
    induction u with | hmk p =>
    induction v with | hmk q =>
    rcases p with ⟨t₁, b₁⟩
    rcases q with ⟨t₂, b₂⟩
    have h1 : circleSuspRaw (t₁, b₁) = circleSuspRaw (t₂, b₂) := by
      simpa only [circleSuspToFun, ReducedSuspension.lift_mk] using huv
    rw [ReducedSuspension.mk_eq_mk_iff]
    cases b₁ <;> cases b₂
    · exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩
    · change sphereNorthPole 1 = cubeToSphere 1 (fun _ ↦ t₂) at h1
      obtain ⟨_, ht₂⟩ := cubeToSphere_eq_sphereNorthPole_iff.1 h1.symm
      exact Or.inr ⟨Or.inr (Or.inr rfl), ht₂.elim Or.inl (Or.inr ∘ Or.inl)⟩
    · change cubeToSphere 1 (fun _ ↦ t₁) = sphereNorthPole 1 at h1
      obtain ⟨_, ht₁⟩ := cubeToSphere_eq_sphereNorthPole_iff.1 h1
      exact Or.inr ⟨ht₁.elim Or.inl (Or.inr ∘ Or.inl), Or.inr (Or.inr rfl)⟩
    · change cubeToSphere 1 (fun _ ↦ t₁) = cubeToSphere 1 (fun _ ↦ t₂) at h1
      rcases cubeToSphere_eq_cubeToSphere_iff.1 h1 with heq | ⟨⟨_, ht₁⟩, ⟨_, ht₂⟩⟩
      · exact Or.inl ⟨congrFun heq 0, rfl⟩
      · exact Or.inr ⟨ht₁.elim Or.inl (Or.inr ∘ Or.inl), ht₂.elim Or.inl (Or.inr ∘ Or.inl)⟩
  · intro s
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective 1 s
    refine ⟨ReducedSuspension.mk false (z 0, true), ?_⟩
    rw [circleSuspToFun, ReducedSuspension.lift_mk]
    change cubeToSphere 1 (fun _ ↦ z 0) = cubeToSphere 1 z
    congr 1
    funext i
    exact congrArg z (Subsingleton.elim 0 i)

/-- Canonical pointed homeomorphism `Σ(Bool, false) ≃ₜ S¹` sending `[t, true]` to
`cubeToSphere 1 (fun _ ↦ t)` (`\label{def:sct-mcs-circle-smash}`). -/
def circleHomeoSuspBool :
    ReducedSuspension Bool false ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective circleSuspToFun bijective_circleSuspToFun)
    circleSuspToFun.continuous

@[simp]
theorem circleHomeoSuspBool_basepoint :
    circleHomeoSuspBool (ReducedSuspension.basepoint false) = sphereNorthPole 1 := by
  change circleSuspToFun _ = _
  rw [circleSuspToFun, ReducedSuspension.lift_basepoint]

@[simp]
theorem circleHomeoSuspBool_mk_true (t : I) :
    circleHomeoSuspBool (ReducedSuspension.mk false (t, true)) =
      cubeToSphere 1 (fun _ ↦ t) := by
  change circleSuspToFun _ = _
  rw [circleSuspToFun, ReducedSuspension.lift_mk]
  rfl

@[simp]
theorem circleHomeoSuspBool_symm_northPole :
    circleHomeoSuspBool.symm (sphereNorthPole 1) = ReducedSuspension.basepoint false :=
  circleHomeoSuspBool.symm_apply_eq.2 circleHomeoSuspBool_basepoint.symm

@[simp]
theorem circleHomeoSuspBool_symm_cubeToSphere (t : I) :
    circleHomeoSuspBool.symm (cubeToSphere 1 (fun _ ↦ t)) =
      ReducedSuspension.mk false (t, true) :=
  circleHomeoSuspBool.symm_apply_eq.2 (circleHomeoSuspBool_mk_true t).symm

/-- Canonical pointed homeomorphism `Y ∧ S¹ ≃ₜ Σ Y` for any locally compact pointed space `(Y, y₀)`
(`\label{def:sct-mcs-circle-smash}`). -/
def sphereOneSmashHomeo {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] (y₀ : Y) :
    SmashProduct Y y₀ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (sphereNorthPole 1) ≃ₜ
      ReducedSuspension Y y₀ :=
  ((SmashProduct.congrHomeomorph (Homeomorph.refl Y) (homeo_refl_apply y₀)
      circleHomeoSuspBool.symm circleHomeoSuspBool_symm_northPole).trans
    (SmashProduct.reducedSuspensionRightHomeomorph y₀ false)).trans
    (ReducedSuspension.congrHomeomorph (SmashProduct.boolRightHomeomorph y₀)
      (SmashProduct.boolRightHomeomorph_basepoint y₀))

@[simp]
theorem sphereOneSmashHomeo_basepoint {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (y₀ : Y) :
    sphereOneSmashHomeo y₀ (SmashProduct.basepoint y₀ (sphereNorthPole 1)) =
      ReducedSuspension.basepoint y₀ := by
  simp [sphereOneSmashHomeo, Homeomorph.trans_apply]

@[simp]
theorem sphereOneSmashHomeo_mk_cubeToSphere {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] (y₀ y : Y) (t : I) :
    sphereOneSmashHomeo y₀
        (SmashProduct.mk y₀ (sphereNorthPole 1) (y, cubeToSphere 1 (fun _ ↦ t))) =
      ReducedSuspension.mk y₀ (t, y) := by
  simp [sphereOneSmashHomeo, Homeomorph.trans_apply]

@[simp]
theorem sphereOneSmashHomeo_symm_mk {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (y₀ y : Y) (t : I) :
    (sphereOneSmashHomeo y₀).symm (ReducedSuspension.mk y₀ (t, y)) =
      SmashProduct.mk y₀ (sphereNorthPole 1) (y, cubeToSphere 1 (fun _ ↦ t)) :=
  (sphereOneSmashHomeo y₀).symm_apply_eq.2 (sphereOneSmashHomeo_mk_cubeToSphere y₀ y t).symm

@[simp]
theorem sphereOneSmashHomeo_symm_basepoint {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] (y₀ : Y) :
    (sphereOneSmashHomeo y₀).symm (ReducedSuspension.basepoint y₀) =
      SmashProduct.basepoint y₀ (sphereNorthPole 1) :=
  (sphereOneSmashHomeo y₀).symm_apply_eq.2 (sphereOneSmashHomeo_basepoint y₀).symm

end CircleSmash

/-! ### 2. Compact Hausdorff Reduced Mapping Cones and Cofiber–Smash Homeomorphism -/

section ConeTopology

private lemma t2Space_of_isQuotientMap_isClosed_ker {K Z : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] [TopologicalSpace Z] {q : K → Z} (hq : IsQuotientMap q)
    (hR : IsClosed {p : K × K | q p.1 = q p.2}) : T2Space Z := by
  have hclosed : IsClosedMap q := fun F hF ↦ by
    rw [← hq.isClosed_preimage]
    have hsat : q ⁻¹' (q '' F) = Prod.snd '' ({p : K × K | q p.1 = q p.2} ∩ (F ×ˢ univ)) := by
      ext k
      constructor
      · rintro ⟨a, ha, hak⟩
        exact ⟨(a, k), ⟨hak, ha, trivial⟩, rfl⟩
      · rintro ⟨⟨a, _⟩, ⟨hak, ha, -⟩, rfl⟩
        exact ⟨a, ha, hak⟩
    rw [hsat]
    exact ((hR.inter (hF.prod isClosed_univ)).isCompact.image continuous_snd).isClosed
  rw [t2Space_iff]
  intro z₁ z₂ hne
  obtain ⟨a, rfl⟩ := hq.surjective z₁
  obtain ⟨b, rfl⟩ := hq.surjective z₂
  have hFa : IsClosed (q ⁻¹' {q a}) := by
    have h1 : q ⁻¹' {q a} = (fun k : K ↦ (a, k)) ⁻¹' {p : K × K | q p.1 = q p.2} := by
      ext k
      simp [eq_comm]
    rw [h1]
    exact hR.preimage (continuous_const.prodMk continuous_id)
  have hFb : IsClosed (q ⁻¹' {q b}) := by
    have h1 : q ⁻¹' {q b} = (fun k : K ↦ (b, k)) ⁻¹' {p : K × K | q p.1 = q p.2} := by
      ext k
      simp [eq_comm]
    rw [h1]
    exact hR.preimage (continuous_const.prodMk continuous_id)
  have hdisj : Disjoint (q ⁻¹' {q a}) (q ⁻¹' {q b}) :=
    Set.disjoint_left.2 fun k hka hkb ↦ hne ((mem_singleton_iff.1 hka).symm.trans hkb)
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := normal_separation hFa hFb hdisj
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨k, hk, hka⟩
    exact hk (haU hka)
  · rintro ⟨k, hk, hkb⟩
    exact hk (hbV hkb)
  · refine Set.disjoint_left.2 fun z hzU hzV ↦ ?_
    obtain ⟨k, rfl⟩ := hq.surjective z
    have hkU : k ∈ U := by
      by_contra hk
      exact hzU ⟨k, hk, rfl⟩
    have hkV : k ∈ V := by
      by_contra hk
      exact hzV ⟨k, hk, rfl⟩
    exact Set.disjoint_left.1 hUV hkU hkV

/-- A reduced mapping cone of compact spaces is compact (`\label{prop:sct-mcs-cone-t2}`). -/
instance instCompactSpaceReducedMappingCone {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) :
    CompactSpace (ReducedMappingCone f hf) :=
  ⟨by
    have hq := ReducedMappingCone.isQuotientMap_sumElim_mkCyl_mkBase f hf
    rw [← hq.surjective.range_eq]
    exact isCompact_range hq.continuous⟩

private lemma mkCyl_eq_mkCyl_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {f : C(X, Y)} {hf : f x₀ = y₀} {t₁ t₂ : I} {x₁ x₂ : X} :
    ReducedMappingCone.mkCyl f hf (t₁, x₁) = ReducedMappingCone.mkCyl f hf (t₂, x₂) ↔
      (t₁, x₁) = (t₂, x₂) ∨
      ((t₁ = 0 ∨ x₁ = x₀ ∨ (t₁ = 1 ∧ f x₁ = y₀)) ∧ (t₂ = 0 ∨ x₂ = x₀ ∨ (t₂ = 1 ∧ f x₂ = y₀))) ∨
      (t₁ = 1 ∧ t₂ = 1 ∧ f x₁ = f x₂) := by
  constructor
  · intro h
    have hp : ReducedSuspension.mk x₀ (t₁, x₁) = ReducedSuspension.mk x₀ (t₂, x₂) := by
      have := congrArg (ReducedMappingCone.pinch f hf) h
      simpa using this
    rcases ReducedSuspension.mk_eq_mk_iff.1 hp with heq | ⟨h1, h2⟩
    · exact Or.inl (Prod.ext heq.1 heq.2)
    · have hc (t : I) (x : X) (ht : t = 0 ∨ t = 1 ∨ x = x₀) :
          ((t = 0 ∨ x = x₀) ∧
            ReducedMappingCone.mkCyl f hf (t, x) = ReducedMappingCone.basepoint f hf) ∨
          (t = 1 ∧
            ReducedMappingCone.mkCyl f hf (t, x) = ReducedMappingCone.mkBase f hf (f x)) := by
        rcases ht with rfl | rfl | rfl
        · exact Or.inl ⟨Or.inl rfl, ReducedMappingCone.mkCyl_zero f hf x⟩
        · exact Or.inr ⟨rfl, ReducedMappingCone.mkCyl_one f hf x⟩
        · exact Or.inl ⟨Or.inr rfl, ReducedMappingCone.mkCyl_basepoint f hf t⟩
      rcases hc t₁ x₁ h1 with ⟨ha1, hb1⟩ | ⟨rfl, hb1⟩ <;>
      rcases hc t₂ x₂ h2 with ⟨ha2, hb2⟩ | ⟨rfl, hb2⟩
      · exact Or.inr (Or.inl ⟨ha1.imp id Or.inl, ha2.imp id Or.inl⟩)
      · rw [hb1, hb2, ← ReducedMappingCone.mkBase_basepoint f hf,
          ReducedMappingCone.mkBase_inj] at h
        exact Or.inr (Or.inl ⟨ha1.imp id Or.inl, Or.inr (Or.inr ⟨rfl, h.symm⟩)⟩)
      · rw [hb1, hb2, ← ReducedMappingCone.mkBase_basepoint f hf,
          ReducedMappingCone.mkBase_inj] at h
        exact Or.inr (Or.inl ⟨Or.inr (Or.inr ⟨rfl, h⟩), ha2.imp id Or.inl⟩)
      · rw [hb1, hb2, ReducedMappingCone.mkBase_inj] at h
        exact Or.inr (Or.inr ⟨rfl, rfl, h⟩)
  · rintro (heq | ⟨h1, h2⟩ | ⟨rfl, rfl, hfx⟩)
    · exact congrArg (ReducedMappingCone.mkCyl f hf) heq
    · have hb (t : I) (x : X) (ht : t = 0 ∨ x = x₀ ∨ (t = 1 ∧ f x = y₀)) :
          ReducedMappingCone.mkCyl f hf (t, x) = ReducedMappingCone.basepoint f hf := by
        rcases ht with rfl | rfl | ⟨rfl, hfx⟩
        · exact ReducedMappingCone.mkCyl_zero f hf x
        · exact ReducedMappingCone.mkCyl_basepoint f hf t
        · rw [ReducedMappingCone.mkCyl_one, hfx, ReducedMappingCone.mkBase_basepoint]
      exact (hb t₁ x₁ h1).trans (hb t₂ x₂ h2).symm
    · rw [ReducedMappingCone.mkCyl_one, ReducedMappingCone.mkCyl_one, hfx]

/-- A reduced mapping cone of compact Hausdorff spaces is Hausdorff
(`\label{prop:sct-mcs-cone-t2}`). -/
instance instT2SpaceReducedMappingCone {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) : T2Space (ReducedMappingCone f hf) := by
  let q : (I × X) ⊕ Y → ReducedMappingCone f hf :=
    Sum.elim (ReducedMappingCone.mkCyl f hf) (ReducedMappingCone.mkBase f hf)
  refine t2Space_of_isQuotientMap_isClosed_ker
    (ReducedMappingCone.isQuotientMap_sumElim_mkCyl_mkBase f hf) ?_
  let K := (I × X) ⊕ Y
  let A : Set K := {a | q a = ReducedMappingCone.basepoint f hf}
  have hA : IsClosed A := by
    rw [isClosed_sum_iff]
    constructor
    · have h1 : Sum.inl ⁻¹' A =
          ({0} ×ˢ (univ : Set X)) ∪ ((univ : Set I) ×ˢ {x₀}) ∪
            ({1} ×ˢ (f ⁻¹' {y₀})) := by
        ext ⟨t, x⟩
        change ReducedMappingCone.mkCyl f hf (t, x) = ReducedMappingCone.basepoint f hf ↔ _
        rw [← ReducedMappingCone.mkBase_basepoint f hf, ReducedMappingCone.mkCyl_eq_mkBase_iff]
        simp only [mem_union, mem_prod, mem_singleton_iff, mem_univ, mem_preimage,
          and_true, true_and]
      rw [h1]
      exact ((isClosed_singleton.prod isClosed_univ).union
        (isClosed_univ.prod isClosed_singleton)).union
        (isClosed_singleton.prod (isClosed_singleton.preimage f.continuous))
    · have h2 : Sum.inr ⁻¹' A = {y₀} := by
        ext y
        change ReducedMappingCone.mkBase f hf y = ReducedMappingCone.basepoint f hf ↔ y = y₀
        rw [← ReducedMappingCone.mkBase_basepoint f hf, ReducedMappingCone.mkBase_inj]
      rw [h2]
      exact isClosed_singleton
  let G : Set (K × K) :=
    (fun p : X × X ↦ ((Sum.inl ((1 : I), p.1) : K), (Sum.inl ((1 : I), p.2) : K))) ''
      {p : X × X | f p.1 = f p.2} ∪
    (fun x : X ↦ ((Sum.inl ((1 : I), x) : K), (Sum.inr (f x) : K))) '' univ ∪
    (fun x : X ↦ ((Sum.inr (f x) : K), (Sum.inl ((1 : I), x) : K))) '' univ
  have hG : IsClosed G := by
    have hdiag : IsClosed {p : X × X | f p.1 = f p.2} :=
      isClosed_eq (f.continuous.comp continuous_fst) (f.continuous.comp continuous_snd)
    have hc1 : Continuous (fun p : X × X ↦
        ((Sum.inl ((1 : I), p.1) : K), (Sum.inl ((1 : I), p.2) : K))) :=
      (continuous_inl.comp (continuous_const.prodMk continuous_fst)).prodMk
        (continuous_inl.comp (continuous_const.prodMk continuous_snd))
    have hc2 : Continuous (fun x : X ↦ ((Sum.inl ((1 : I), x) : K), (Sum.inr (f x) : K))) :=
      (continuous_inl.comp (continuous_const.prodMk continuous_id)).prodMk
        (continuous_inr.comp f.continuous)
    have hc3 : Continuous (fun x : X ↦ ((Sum.inr (f x) : K), (Sum.inl ((1 : I), x) : K))) :=
      (continuous_inr.comp f.continuous).prodMk
        (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have h1 : IsClosed ((fun p : X × X ↦
        ((Sum.inl ((1 : I), p.1) : K), (Sum.inl ((1 : I), p.2) : K))) ''
        {p : X × X | f p.1 = f p.2}) :=
      (hdiag.isCompact.image hc1).isClosed
    have h2 : IsClosed ((fun x : X ↦
        ((Sum.inl ((1 : I), x) : K), (Sum.inr (f x) : K))) '' univ) :=
      (isCompact_univ.image hc2).isClosed
    have h3 : IsClosed ((fun x : X ↦
        ((Sum.inr (f x) : K), (Sum.inl ((1 : I), x) : K))) '' univ) :=
      (isCompact_univ.image hc3).isClosed
    exact (h1.union h2).union h3
  have hker : {p : K × K | q p.1 = q p.2} = diagonal K ∪ (A ×ˢ A) ∪ G := by
    ext ⟨a, b⟩
    simp only [mem_ofPred_eq, mem_union, mem_diagonal_iff, mem_prod, A, G, mem_image, mem_univ,
      true_and]
    constructor
    · intro hab
      cases a with
      | inl p =>
        rcases p with ⟨t₁, x₁⟩
        cases b with
        | inl r =>
          rcases r with ⟨t₂, x₂⟩
          rcases mkCyl_eq_mkCyl_iff.1 hab with heq | ⟨h1, h2⟩ | ⟨rfl, rfl, hfx⟩
          · exact Or.inl (Or.inl (congrArg Sum.inl heq))
          · refine Or.inl (Or.inr ⟨?_, ?_⟩)
            · rcases h1 with rfl | rfl | ⟨rfl, hfx⟩
              · exact ReducedMappingCone.mkCyl_zero f hf x₁
              · exact ReducedMappingCone.mkCyl_basepoint f hf t₁
              · change ReducedMappingCone.mkCyl f hf (1, x₁) = ReducedMappingCone.basepoint f hf
                rw [ReducedMappingCone.mkCyl_one, hfx, ReducedMappingCone.mkBase_basepoint]
            · rcases h2 with rfl | rfl | ⟨rfl, hfx⟩
              · exact ReducedMappingCone.mkCyl_zero f hf x₂
              · exact ReducedMappingCone.mkCyl_basepoint f hf t₂
              · change ReducedMappingCone.mkCyl f hf (1, x₂) = ReducedMappingCone.basepoint f hf
                rw [ReducedMappingCone.mkCyl_one, hfx, ReducedMappingCone.mkBase_basepoint]
          · exact Or.inr (Or.inl (Or.inl ⟨(x₁, x₂), hfx, rfl⟩))
        | inr y =>
          rcases ReducedMappingCone.mkCyl_eq_mkBase_iff.1 hab with ⟨h1, rfl⟩ | ⟨rfl, rfl⟩
          · refine Or.inl (Or.inr ⟨?_, ReducedMappingCone.mkBase_basepoint f hf⟩)
            rcases h1 with rfl | rfl
            · exact ReducedMappingCone.mkCyl_zero f hf x₁
            · exact ReducedMappingCone.mkCyl_basepoint f hf t₁
          · exact Or.inr (Or.inl (Or.inr ⟨x₁, rfl⟩))
      | inr y =>
        cases b with
        | inl r =>
          rcases r with ⟨t₂, x₂⟩
          rcases ReducedMappingCone.mkCyl_eq_mkBase_iff.1 hab.symm with ⟨h2, rfl⟩ | ⟨rfl, rfl⟩
          · refine Or.inl (Or.inr ⟨ReducedMappingCone.mkBase_basepoint f hf, ?_⟩)
            rcases h2 with rfl | rfl
            · exact ReducedMappingCone.mkCyl_zero f hf x₂
            · exact ReducedMappingCone.mkCyl_basepoint f hf t₂
          · exact Or.inr (Or.inr ⟨x₂, rfl⟩)
        | inr y' =>
          exact Or.inl (Or.inl (congrArg Sum.inr (ReducedMappingCone.mkBase_inj.1 hab)))
    · rintro ((rfl | ⟨ha, hb⟩) | ((⟨⟨x₁, x₂⟩, hfx, h⟩ | ⟨x, h⟩) | ⟨x, h⟩))
      · rfl
      · exact ha.trans hb.symm
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [q, hfx]
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [q]
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        simp [q]
  rw [hker]
  exact ((isClosed_diagonal).union (hA.prod hA)).union hG

/-- Every Moore cone `C_*(sphereDegreeMap k d)` is locally compact
(`\label{prop:sct-mcs-cone-t2}`). -/
instance instLocallyCompactSpaceMooreCone (k d : ℕ) :
    LocallyCompactSpace
      (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)) :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- Canonical pointed homeomorphism `MC k d ∧ S¹ ≃ₜ MC (k + 1) d`
(`\label{def:sct-mcs-moore-smash}`). -/
def mooreConeSmashSphereOneHomeo (k d : ℕ) :
    SmashProduct
      (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
      (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (sphereNorthPole 1) ≃ₜ
      ReducedMappingCone (sphereDegreeMap (k + 1) d) (sphereDegreeMap_northPole (k + 1) d) :=
  (sphereOneSmashHomeo (mcBase k d)).trans (reducedSuspensionMooreConeHomeo k d)

@[simp]
theorem mooreConeSmashSphereOneHomeo_basepoint (k d : ℕ) :
    mooreConeSmashSphereOneHomeo k d
        (SmashProduct.basepoint
          (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
          (sphereNorthPole 1)) =
      ReducedMappingCone.basepoint (sphereDegreeMap (k + 1) d)
        (sphereDegreeMap_northPole (k + 1) d) := by
  simp [mooreConeSmashSphereOneHomeo, Homeomorph.trans_apply]

@[simp]
theorem mooreConeSmashSphereOneHomeo_mk_cubeToSphere (k d : ℕ)
    (c : ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)) (t : I) :
    mooreConeSmashSphereOneHomeo k d
        (SmashProduct.mk
          (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
          (sphereNorthPole 1) (c, cubeToSphere 1 (fun _ ↦ t))) =
      reducedSuspensionMooreConeHomeo k d
        (ReducedSuspension.mk
          (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
          (t, c)) := by
  simp [mooreConeSmashSphereOneHomeo, Homeomorph.trans_apply]

/-- Canonical pointed homeomorphism `S² ∧ MC 0 d ≃ₜ MC 2 d` (`S² ∧ P²(d) ≃ₜ P⁴(d)`)
(`\label{def:sct-mcs-moore-smash}`). -/
def sphereTwoSmashMooreCone0Homeo (d : ℕ) :
    SmashProduct (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (sphereNorthPole 2)
      (ReducedMappingCone (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
      (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)) ≃ₜ
      ReducedMappingCone (sphereDegreeMap 2 d) (sphereDegreeMap_northPole 2 d) :=
  ((((SmashProduct.congrHomeomorph (sphereSuspHomeo 0).symm
        ((sphereSuspHomeo 0).symm_apply_eq.2 (sphereSuspHomeo_basepoint 0).symm)
        (Homeomorph.refl (MC 0 d)) (homeo_refl_apply (mcBase 0 d))).trans
      (SmashProduct.reducedSuspensionLeftHomeomorph (sphereNorthPole 1) (mcBase 0 d))).trans
    (ReducedSuspension.congrHomeomorph (SmashProduct.commHomeomorph _ _)
      (SmashProduct.commHomeomorph_basepoint _ _))).trans
    (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo 0 d)
      (mooreConeSmashSphereOneHomeo_basepoint 0 d))).trans
    (reducedSuspensionMooreConeHomeo 1 d)

@[simp]
theorem sphereTwoSmashMooreCone0Homeo_basepoint (d : ℕ) :
    sphereTwoSmashMooreCone0Homeo d
        (SmashProduct.basepoint (sphereNorthPole 2)
          (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))) =
      ReducedMappingCone.basepoint (sphereDegreeMap 2 d) (sphereDegreeMap_northPole 2 d) := by
  simp [sphereTwoSmashMooreCone0Homeo, Homeomorph.trans_apply]

/-- Canonical pointed homeomorphism `A ∧ C_*(f) ≃ₜ C_*(id_A ∧ f)` for any locally compact pointed
space `(A, a₀)` and any based map `f : C(X, Y)` (`\label{thm:sct-mcs-smash-cone}`). -/
def smashReducedMappingConeHomeo {A X Y : Type*} [TopologicalSpace A] [LocallyCompactSpace A]
    [TopologicalSpace X] [TopologicalSpace Y] (a₀ : A) {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    SmashProduct A a₀ (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) ≃ₜ
      ReducedMappingCone
        (SmashProduct.map (ContinuousMap.id A) (ContinuousMap.id_apply a₀) f hf)
        (SmashProduct.map_basepoint _ _ _ _) := by
  let g := SmashProduct.map (ContinuousMap.id A) (ContinuousMap.id_apply a₀) f hf
  let hg := SmashProduct.map_basepoint (ContinuousMap.id A) (ContinuousMap.id_apply a₀) f hf
  have hc1 : Continuous fun p : A × (I × X) ↦
      ReducedMappingCone.mkCyl g hg (p.2.1, SmashProduct.mk a₀ x₀ (p.1, p.2.2)) :=
    (ReducedMappingCone.mkCyl g hg).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((SmashProduct.mk a₀ x₀).continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  have hc2 : Continuous fun p : A × Y ↦
      ReducedMappingCone.mkBase g hg (SmashProduct.mk a₀ y₀ (p.1, p.2)) :=
    (ReducedMappingCone.mkBase g hg).continuous.comp (SmashProduct.mk a₀ y₀).continuous
  let toRaw : C(A × ReducedMappingCone f hf, ReducedMappingCone g hg) :=
    ReducedMappingCone.liftProd (hf := hf)
      ⟨fun p ↦ ReducedMappingCone.mkCyl g hg (p.2.1, SmashProduct.mk a₀ x₀ (p.1, p.2.2)), hc1⟩
      ⟨fun p ↦ ReducedMappingCone.mkBase g hg (SmashProduct.mk a₀ y₀ (p.1, p.2)), hc2⟩
      (fun a x ↦ by simp)
      (fun a x ↦ by
        simp only [ContinuousMap.coe_mk, ReducedMappingCone.mkCyl_one]
        congr 1
        dsimp only [g]
        rw [SmashProduct.map_mk, ContinuousMap.id_apply])
      (fun a t ↦ by simp)
  let toFun : C(SmashProduct A a₀ (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf),
      ReducedMappingCone g hg) :=
    SmashProduct.lift toRaw (ReducedMappingCone.basepoint g hg)
      (fun c ↦ by
        induction c with
        | cyl p =>
          rw [ReducedMappingCone.liftProd_mkCyl]
          simp
        | base y =>
          rw [ReducedMappingCone.liftProd_mkBase]
          simp)
      (fun a ↦ by
        rw [ReducedMappingCone.liftProd_basepoint]
        simp)
  have hc3 : Continuous fun p : I × (A × X) ↦
      SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (p.2.1, ReducedMappingCone.mkCyl f hf (p.1, p.2.2)) :=
    (SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((ReducedMappingCone.mkCyl f hf).continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
  let invCyl : C(I × SmashProduct A a₀ X x₀,
      SmashProduct A a₀ (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf)) :=
    SmashProduct.liftProd (x₀ := a₀) (y₀ := x₀)
      ⟨fun p ↦ SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (p.2.1, ReducedMappingCone.mkCyl f hf (p.1, p.2.2)), hc3⟩
      (ContinuousMap.const I (SmashProduct.basepoint a₀ (ReducedMappingCone.basepoint f hf)))
      (fun _ _ ↦ by
        rw [ContinuousMap.const_apply]
        simp)
      (fun _ _ ↦ by
        rw [ContinuousMap.const_apply]
        simp)
  have hc4 : Continuous fun p : A × Y ↦
      SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (p.1, ReducedMappingCone.mkBase f hf p.2) :=
    (SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)).continuous.comp
      (continuous_fst.prodMk ((ReducedMappingCone.mkBase f hf).continuous.comp continuous_snd))
  let invBase : C(SmashProduct A a₀ Y y₀,
      SmashProduct A a₀ (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf)) :=
    SmashProduct.lift (x₀ := a₀) (y₀ := y₀)
      ⟨fun p ↦ SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (p.1, ReducedMappingCone.mkBase f hf p.2), hc4⟩
      (SmashProduct.basepoint a₀ (ReducedMappingCone.basepoint f hf))
      (fun _ ↦ by simp)
      (fun _ ↦ by simp)
  have htoCyl (a : A) (t : I) (x : X) :
      toFun (SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (a, ReducedMappingCone.mkCyl f hf (t, x))) =
      ReducedMappingCone.mkCyl g hg (t, SmashProduct.mk a₀ x₀ (a, x)) := by
    dsimp only [toFun, toRaw]
    rw [SmashProduct.lift_mk, ReducedMappingCone.liftProd_mkCyl]
    rfl
  have htoBase (a : A) (y : Y) :
      toFun (SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (a, ReducedMappingCone.mkBase f hf y)) =
      ReducedMappingCone.mkBase g hg (SmashProduct.mk a₀ y₀ (a, y)) := by
    dsimp only [toFun, toRaw]
    rw [SmashProduct.lift_mk, ReducedMappingCone.liftProd_mkBase]
    rfl
  have hinvCyl_mk (t : I) (a : A) (x : X) :
      invCyl (t, SmashProduct.mk a₀ x₀ (a, x)) =
      SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (a, ReducedMappingCone.mkCyl f hf (t, x)) := by
    dsimp only [invCyl]
    rw [SmashProduct.liftProd_mk]
    rfl
  have hinvCyl_bp (t : I) :
      invCyl (t, SmashProduct.basepoint a₀ x₀) =
      SmashProduct.basepoint a₀ (ReducedMappingCone.basepoint f hf) := by
    dsimp only [invCyl]
    rw [SmashProduct.liftProd_basepoint]
    rfl
  have hinvBase_mk (a : A) (y : Y) :
      invBase (SmashProduct.mk a₀ y₀ (a, y)) =
      SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (a, ReducedMappingCone.mkBase f hf y) := by
    dsimp only [invBase]
    rw [SmashProduct.lift_mk]
    rfl
  have hinvBase_bp :
      invBase (SmashProduct.basepoint a₀ y₀) =
      SmashProduct.basepoint a₀ (ReducedMappingCone.basepoint f hf) := by
    dsimp only [invBase]
    rw [SmashProduct.lift_basepoint]
  let invFun : C(ReducedMappingCone g hg,
      SmashProduct A a₀ (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf)) :=
    ReducedMappingCone.lift (hf := hg) invCyl invBase
      (fun u ↦ by
        induction u with | hmk p =>
        rcases p with ⟨a, x⟩
        rw [hinvCyl_mk, ReducedMappingCone.mkCyl_zero, SmashProduct.mk_basepoint_right,
          hinvBase_bp])
      (fun u ↦ by
        induction u with | hmk p =>
        rcases p with ⟨a, x⟩
        rw [hinvCyl_mk, SmashProduct.map_mk, ContinuousMap.id_apply, hinvBase_mk,
          ReducedMappingCone.mkCyl_one])
      (fun t ↦ by
        rw [hinvCyl_bp, hinvBase_bp])
  have hinvFun_cyl (t : I) (a : A) (x : X) :
      invFun (ReducedMappingCone.mkCyl g hg (t, SmashProduct.mk a₀ x₀ (a, x))) =
      SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (a, ReducedMappingCone.mkCyl f hf (t, x)) := by
    dsimp only [invFun]
    rw [ReducedMappingCone.lift_mkCyl, hinvCyl_mk]
  have hinvFun_base (a : A) (y : Y) :
      invFun (ReducedMappingCone.mkBase g hg (SmashProduct.mk a₀ y₀ (a, y))) =
      SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
        (a, ReducedMappingCone.mkBase f hf y) := by
    dsimp only [invFun]
    rw [ReducedMappingCone.lift_mkBase, hinvBase_mk]
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun s ↦ by
        induction s with | hmk p =>
        rcases p with ⟨a, c⟩
        induction c with
        | cyl q =>
          rcases q with ⟨t, x⟩
          exact (congrArg invFun (htoCyl a t x)).trans (hinvFun_cyl t a x)
        | base y =>
          exact (congrArg invFun (htoBase a y)).trans (hinvFun_base a y)
      right_inv := fun c ↦ by
        induction c with
        | cyl p =>
          rcases p with ⟨t, u⟩
          induction u with | hmk q =>
          rcases q with ⟨a, x⟩
          exact (congrArg toFun (hinvFun_cyl t a x)).trans (htoCyl a t x)
        | base u =>
          induction u with | hmk q =>
          rcases q with ⟨a, y⟩
          exact (congrArg toFun (hinvFun_base a y)).trans (htoBase a y)
      continuous_toFun := toFun.continuous
      continuous_invFun := invFun.continuous }

@[simp]
theorem smashReducedMappingConeHomeo_basepoint {A X Y : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y] (a₀ : A) {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    smashReducedMappingConeHomeo a₀ f hf
        (SmashProduct.basepoint a₀ (ReducedMappingCone.basepoint f hf)) =
      ReducedMappingCone.basepoint
        (SmashProduct.map (ContinuousMap.id A) (ContinuousMap.id_apply a₀) f hf)
        (SmashProduct.map_basepoint _ _ _ _) := by
  change SmashProduct.lift _ _ _ _ _ = _
  rw [SmashProduct.lift_basepoint]

@[simp]
theorem smashReducedMappingConeHomeo_mk_mkCyl {A X Y : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y] (a₀ : A) {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (a : A) (t : I) (x : X) :
    smashReducedMappingConeHomeo a₀ f hf
        (SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
          (a, ReducedMappingCone.mkCyl f hf (t, x))) =
      ReducedMappingCone.mkCyl
        (SmashProduct.map (ContinuousMap.id A) (ContinuousMap.id_apply a₀) f hf)
        (SmashProduct.map_basepoint _ _ _ _) (t, SmashProduct.mk a₀ x₀ (a, x)) := by
  change SmashProduct.lift _ _ _ _ (SmashProduct.mk _ _ _) = _
  rw [SmashProduct.lift_mk, ReducedMappingCone.liftProd_mkCyl]
  rfl

@[simp]
theorem smashReducedMappingConeHomeo_mk_mkBase {A X Y : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y] (a₀ : A) {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) (a : A) (y : Y) :
    smashReducedMappingConeHomeo a₀ f hf
        (SmashProduct.mk a₀ (ReducedMappingCone.basepoint f hf)
          (a, ReducedMappingCone.mkBase f hf y)) =
      ReducedMappingCone.mkBase
        (SmashProduct.map (ContinuousMap.id A) (ContinuousMap.id_apply a₀) f hf)
        (SmashProduct.map_basepoint _ _ _ _) (SmashProduct.mk a₀ y₀ (a, y)) := by
  change SmashProduct.lift _ _ _ _ (SmashProduct.mk _ _ _) = _
  rw [SmashProduct.lift_mk, ReducedMappingCone.liftProd_mkBase]
  rfl

/-- Strict pinch-map compatibility for `smashReducedMappingConeHomeo`
(`\label{thm:sct-mcs-smash-cone}`): `pinch (id_A ∧ f) ∘ smashReducedMappingConeHomeo` equals
`reducedSuspensionRightHomeomorph ∘ (id_A ∧ pinch f)`. -/
theorem pinch_comp_smashReducedMappingConeHomeo {A X Y : Type*} [TopologicalSpace A]
    [LocallyCompactSpace A] [TopologicalSpace X] [TopologicalSpace Y] (a₀ : A) {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    (ReducedMappingCone.pinch
        (SmashProduct.map (ContinuousMap.id A) (ContinuousMap.id_apply a₀) f hf)
        (SmashProduct.map_basepoint _ _ _ _)).comp
        ⟨smashReducedMappingConeHomeo a₀ f hf, (smashReducedMappingConeHomeo a₀ f hf).continuous⟩ =
      (⟨SmashProduct.reducedSuspensionRightHomeomorph a₀ x₀,
          (SmashProduct.reducedSuspensionRightHomeomorph a₀ x₀).continuous⟩ : C(_, _)).comp
        (SmashProduct.map (ContinuousMap.id A) (ContinuousMap.id_apply a₀)
          (ReducedMappingCone.pinch f hf) (ReducedMappingCone.pinch_basepoint f hf)) := by
  refine SmashProduct.hom_ext fun ⟨a, c⟩ ↦ ?_
  induction c with
  | cyl p =>
    rcases p with ⟨t, x⟩
    simp
  | base y =>
    simp

end ConeTopology

/-! ### 3. Cofiber Sections from Pointed Nullhomotopies -/

section NullhomotopySection

/-- Section `Σ W → C_*(g)` associated to a pointed nullhomotopy `H : g ≃_* const`
(`\label{def:sct-mcs-section}`). -/
def sectionOfNullhomotopy {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {w₀ : W} {z₀ : Z} (g : C(W, Z)) (hg : g w₀ = z₀)
    (H : g.HomotopyRel (ContinuousMap.const W z₀) {w₀}) :
    C(ReducedSuspension W w₀, ReducedMappingCone g hg) := by
  let f1 : C(I × W, ReducedMappingCone g hg) :=
    ⟨fun p ↦ ReducedMappingCone.mkCyl g hg (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2),
      by fun_prop⟩
  let f2 : C(I × W, ReducedMappingCone g hg) :=
    ⟨fun p ↦ ReducedMappingCone.mkBase g hg
      (H (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2)), by fun_prop⟩
  let A : Set (I × W) := {p | (p.1 : ℝ) ≤ 1 / 2}
  let B : Set (I × W) := {p | 1 / 2 ≤ (p.1 : ℝ)}
  have hA : IsClosed A := isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
  have hB : IsClosed B := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
  have hAB : A ∪ B = univ := by
    ext p
    simp [A, B, le_total]
  let rawFun : I × W → ReducedMappingCone g hg := fun p ↦ if (p.1 : ℝ) ≤ 1 / 2 then f1 p else f2 p
  have hraw_cont : Continuous rawFun := by
    rw [← continuousOn_univ, ← hAB]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hA hB
    · exact f1.continuous.continuousOn.congr fun p hp ↦ by
        have hp' : (p.1 : ℝ) ≤ 1 / 2 := hp
        simp only [rawFun, hp', ↓reduceIte]
    · refine f2.continuous.continuousOn.congr fun p hp ↦ ?_
      by_cases hle : (p.1 : ℝ) ≤ 1 / 2
      · simp only [rawFun, hle, ↓reduceIte]
        have heq : (p.1 : ℝ) = 1 / 2 := le_antisymm hle hp
        have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ)) = 1 := by
          ext
          rw [heq, Set.coe_projIcc]
          norm_num
        have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (p.1 : ℝ) - 1) = 0 := by
          ext
          rw [heq, Set.coe_projIcc]
          norm_num
        change ReducedMappingCone.mkCyl g hg (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2) =
          ReducedMappingCone.mkBase g hg (H (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2))
        rw [h1, h0, ReducedMappingCone.mkCyl_one, H.apply_zero]
      · simp only [rawFun, hle, ↓reduceIte]
  exact ReducedSuspension.lift ⟨rawFun, hraw_cont⟩ (ReducedMappingCone.basepoint g hg)
    (fun w ↦ by
      have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then f1 (0, w) else f2 (0, w)) = _
      simp only [h0, ↓reduceIte]
      have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by
        ext
        rw [Set.coe_projIcc]
        norm_num
      change ReducedMappingCone.mkCyl g hg _ = _
      rw [hp0, ReducedMappingCone.mkCyl_zero])
    (fun w ↦ by
      have h1 : ¬ (((1 : I) : ℝ) ≤ 1 / 2) := by norm_num
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then f1 (1, w) else f2 (1, w)) = _
      simp only [h1, ↓reduceIte]
      have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((1 : I) : ℝ) - 1) = 1 := by
        ext
        rw [Set.coe_projIcc]
        norm_num
      change ReducedMappingCone.mkBase g hg _ = _
      rw [hp1, H.apply_one, ContinuousMap.const_apply, ReducedMappingCone.mkBase_basepoint])
    (fun t ↦ by
      change (if (t : ℝ) ≤ 1 / 2 then f1 (t, w₀) else f2 (t, w₀)) = _
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · simp only [ht, ↓reduceIte]
        exact ReducedMappingCone.mkCyl_basepoint g hg _
      · simp only [ht, ↓reduceIte]
        change ReducedMappingCone.mkBase g hg (H (_, w₀)) = _
        rw [H.eq_fst _ (mem_singleton w₀), hg, ReducedMappingCone.mkBase_basepoint])

@[simp]
theorem sectionOfNullhomotopy_basepoint {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    {w₀ : W} {z₀ : Z} (g : C(W, Z)) (hg : g w₀ = z₀)
    (H : g.HomotopyRel (ContinuousMap.const W z₀) {w₀}) :
    sectionOfNullhomotopy g hg H (ReducedSuspension.basepoint w₀) =
      ReducedMappingCone.basepoint g hg := by
  change ReducedSuspension.lift _ _ _ _ _ _ = _
  rw [ReducedSuspension.lift_basepoint]

/-- `pinch g ∘ sectionOfNullhomotopy g H ≃_* id_{Σ W}` relative to `ReducedSuspension.basepoint w₀`
(`\label{thm:sct-mcs-section}`). -/
theorem pinch_comp_sectionOfNullhomotopy_homotopicRel {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] {w₀ : W} {z₀ : Z} (g : C(W, Z)) (hg : g w₀ = z₀)
    (H : g.HomotopyRel (ContinuousMap.const W z₀) {w₀}) :
    ((ReducedMappingCone.pinch g hg).comp (sectionOfNullhomotopy g hg H)).HomotopicRel
      (ContinuousMap.id (ReducedSuspension W w₀)) {ReducedSuspension.basepoint w₀} := by
  have hbp : ((ReducedMappingCone.pinch g hg).comp (sectionOfNullhomotopy g hg H))
      (ReducedSuspension.basepoint w₀) = ReducedSuspension.basepoint w₀ := by
    rw [ContinuousMap.comp_apply, sectionOfNullhomotopy_basepoint,
      ReducedMappingCone.pinch_basepoint]
  let lhs : BasedMap (ReducedSuspension W w₀) (ReducedSuspension W w₀)
      (ReducedSuspension.basepoint w₀) (ReducedSuspension.basepoint w₀) :=
    ⟨(ReducedMappingCone.pinch g hg).comp (sectionOfNullhomotopy g hg H), hbp⟩
  let idS : BasedMap (ReducedSuspension W w₀) (ReducedSuspension W w₀)
      (ReducedSuspension.basepoint w₀) (ReducedSuspension.basepoint w₀) :=
    ⟨ContinuousMap.id (ReducedSuspension W w₀), rfl⟩
  have hmul : PointedHomotopySet.mk lhs = PointedHomotopySet.mk idS * 1 := by
    rw [PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def,
      PointedHomotopySet.mk_mul_mk_reducedSuspension]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
      ReducedSuspension.hom_ext fun ⟨t, w⟩ ↦ ?_
    rw [ContinuousMap.comp_apply, ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply]
    change ReducedMappingCone.pinch g hg (ReducedSuspension.lift _ _ _ _ _
      (ReducedSuspension.mk w₀ (t, w))) = _
    rw [ReducedSuspension.lift_mk]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [ReducedSuspension.comul_mk_of_le ht, WedgeSum.lift_incl]
      change ReducedMappingCone.pinch g hg (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
      simp only [ht, ↓reduceIte]
      exact ReducedMappingCone.pinch_mkCyl g hg _
    · rw [ReducedSuspension.comul_mk_of_not_le ht, WedgeSum.lift_incl]
      change ReducedMappingCone.pinch g hg (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
      simp only [ht, ↓reduceIte]
      exact ReducedMappingCone.pinch_mkBase g hg _
  exact PointedHomotopySet.mk_eq_mk_iff.1 (hmul.trans (mul_one _))

end NullhomotopySection

/-! ### 4. Odd-Degree Nullhomotopy of `id ∧ f_{0, d}` and Moore Smash Comultiplications -/

section OddComultiplication

private def suspBoolSmashEquiv {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] (y₀ : Y) :
    SmashProduct Y y₀ (ReducedSuspension Bool false) (ReducedSuspension.basepoint false) ≃ₜ
      ReducedSuspension Y y₀ :=
  (SmashProduct.reducedSuspensionRightHomeomorph y₀ false).trans
    (ReducedSuspension.congrHomeomorph (SmashProduct.boolRightHomeomorph y₀)
      (SmashProduct.boolRightHomeomorph_basepoint y₀))

@[simp]
private lemma suspBoolSmashEquiv_basepoint {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (y₀ : Y) :
    suspBoolSmashEquiv y₀ (SmashProduct.basepoint y₀ (ReducedSuspension.basepoint false)) =
      ReducedSuspension.basepoint y₀ := by
  simp [suspBoolSmashEquiv]

@[simp]
private lemma suspBoolSmashEquiv_mk_true {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (y₀ y : Y) (t : I) :
    suspBoolSmashEquiv y₀
        (SmashProduct.mk y₀ (ReducedSuspension.basepoint false)
          (y, ReducedSuspension.mk false (t, true))) =
      ReducedSuspension.mk y₀ (t, y) := by
  simp [suspBoolSmashEquiv]

@[simp]
private lemma suspBoolSmashEquiv_symm_mk {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (y₀ y : Y) (t : I) :
    (suspBoolSmashEquiv y₀).symm (ReducedSuspension.mk y₀ (t, y)) =
      SmashProduct.mk y₀ (ReducedSuspension.basepoint false)
        (y, ReducedSuspension.mk false (t, true)) :=
  (suspBoolSmashEquiv y₀).symm_apply_eq.2 (suspBoolSmashEquiv_mk_true y₀ y t).symm

@[simp]
private lemma suspBoolSmashEquiv_symm_basepoint {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] (y₀ : Y) :
    (suspBoolSmashEquiv y₀).symm (ReducedSuspension.basepoint y₀) =
      SmashProduct.basepoint y₀ (ReducedSuspension.basepoint false) :=
  (suspBoolSmashEquiv y₀).symm_apply_eq.2 (suspBoolSmashEquiv_basepoint y₀).symm

private def smashLeftSuspBoolMap {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] (y₀ : Y)
    (u : BasedMap (ReducedSuspension Bool false) (ReducedSuspension Bool false)
      (ReducedSuspension.basepoint false) (ReducedSuspension.basepoint false)) :
    BasedMap (ReducedSuspension Y y₀) (ReducedSuspension Y y₀)
      (ReducedSuspension.basepoint y₀) (ReducedSuspension.basepoint y₀) :=
  ⟨((toCMap (suspBoolSmashEquiv y₀)).comp
      (SmashProduct.map (ContinuousMap.id Y) (ContinuousMap.id_apply y₀) u.1 u.2)).comp
      (toCMap (suspBoolSmashEquiv y₀).symm), by
    change suspBoolSmashEquiv y₀ (SmashProduct.map _ _ u.1 u.2
      ((suspBoolSmashEquiv y₀).symm (ReducedSuspension.basepoint y₀))) = _
    simp⟩

private lemma homotopicRel_conj {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {a₀ : A} {b₀ : B}
    {f g : C(B, C)} (h : f.HomotopicRel g {b₀})
    (l : C(C, D)) (r : C(A, B)) (hr : r a₀ = b₀) :
    ((l.comp f).comp r).HomotopicRel ((l.comp g).comp r) {a₀} := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toContinuousMap := l.comp (H.toContinuousMap.comp (ContinuousMap.prodMap (.id I) r))
    map_zero_left a := by simp
    map_one_left a := by simp
    prop' t a ha := by
      rw [mem_singleton_iff.1 ha]
      change l (H (t, r a₀)) = l (f (r a₀))
      rw [hr, H.eq_fst t (mem_singleton b₀)] }⟩

private def smashLeftSuspBoolHom {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (y₀ : Y) :
    PointedHomotopySet (ReducedSuspension Bool false) (ReducedSuspension.basepoint false)
      (ReducedSuspension Bool false) (ReducedSuspension.basepoint false) →*
    PointedHomotopySet (ReducedSuspension Y y₀) (ReducedSuspension.basepoint y₀)
      (ReducedSuspension Y y₀) (ReducedSuspension.basepoint y₀) where
  toFun := Quotient.lift
    (fun u ↦ PointedHomotopySet.mk (smashLeftSuspBoolMap y₀ u))
    fun u v h ↦ PointedHomotopySet.mk_eq_mk_iff.2 <| by
      have hsm := SmashProduct.map_homotopicRel (x₀ := y₀) (x₀' := y₀)
        (y₀ := ReducedSuspension.basepoint false) (y₀' := ReducedSuspension.basepoint false)
        (ContinuousMap.id_apply y₀) (ContinuousMap.id_apply y₀)
        (ContinuousMap.HomotopicRel.refl _) u.2 v.2 (pointedHomotopySetoid_iff.1 h)
      exact homotopicRel_conj hsm (toCMap (suspBoolSmashEquiv y₀))
        (toCMap (suspBoolSmashEquiv y₀).symm) (suspBoolSmashEquiv_symm_basepoint y₀)
  map_one' := by
    rw [PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def,
      PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def]
    rw [PointedHomotopySet.mk_def, Quotient.lift_mk]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
      ReducedSuspension.hom_ext fun ⟨t, y⟩ ↦ ?_
    change suspBoolSmashEquiv y₀ (SmashProduct.map _ _ _ _ ((suspBoolSmashEquiv y₀).symm _)) = _
    simp
  map_mul' a b := by
    induction a with | hmk u =>
    induction b with | hmk v =>
    rw [PointedHomotopySet.mk_mul_mk_reducedSuspension,
      PointedHomotopySet.mk_def, PointedHomotopySet.mk_def, PointedHomotopySet.mk_def,
      Quotient.lift_mk, Quotient.lift_mk, Quotient.lift_mk,
      PointedHomotopySet.mk_mul_mk_reducedSuspension]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
      ReducedSuspension.hom_ext fun ⟨t, y⟩ ↦ ?_
    change suspBoolSmashEquiv y₀ (SmashProduct.map _ _ _ _ ((suspBoolSmashEquiv y₀).symm _)) =
      (ReducedSuspension.wedgeMul (smashLeftSuspBoolMap y₀ u) (smashLeftSuspBoolMap y₀ v)).1 _
    rw [suspBoolSmashEquiv_symm_mk, SmashProduct.map_mk, ContinuousMap.id_apply,
      ReducedSuspension.wedgeMul_def, ReducedSuspension.wedgeMul_def,
      ContinuousMap.comp_apply, ContinuousMap.comp_apply]
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [ReducedSuspension.comul_mk_of_le ht, ReducedSuspension.comul_mk_of_le ht,
        WedgeSum.lift_incl, WedgeSum.lift_incl]
      change suspBoolSmashEquiv y₀ (SmashProduct.mk y₀ _ (y, u.1 _)) =
        suspBoolSmashEquiv y₀ (SmashProduct.map _ _ u.1 u.2 ((suspBoolSmashEquiv y₀).symm _))
      rw [suspBoolSmashEquiv_symm_mk, SmashProduct.map_mk, ContinuousMap.id_apply]
    · rw [ReducedSuspension.comul_mk_of_not_le ht, ReducedSuspension.comul_mk_of_not_le ht,
        WedgeSum.lift_incl, WedgeSum.lift_incl]
      change suspBoolSmashEquiv y₀ (SmashProduct.mk y₀ _ (y, v.1 _)) =
        suspBoolSmashEquiv y₀ (SmashProduct.map _ _ v.1 v.2 ((suspBoolSmashEquiv y₀).symm _))
      rw [suspBoolSmashEquiv_symm_mk, SmashProduct.map_mk, ContinuousMap.id_apply]

private lemma smashLeftSuspBoolHom_mk {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
    (y₀ : Y) (u : BasedMap (ReducedSuspension Bool false) (ReducedSuspension Bool false)
      (ReducedSuspension.basepoint false) (ReducedSuspension.basepoint false)) :
    smashLeftSuspBoolHom y₀ (PointedHomotopySet.mk u) =
      PointedHomotopySet.mk (smashLeftSuspBoolMap y₀ u) := by
  change Quotient.lift _ _ (PointedHomotopySet.mk u) = _
  rw [PointedHomotopySet.mk_def, Quotient.lift_mk]

private def suspBoolDegree (d : ℕ) :
    BasedMap (ReducedSuspension Bool false) (ReducedSuspension Bool false)
      (ReducedSuspension.basepoint false) (ReducedSuspension.basepoint false) :=
  ⟨((toCMap circleHomeoSuspBool.symm).comp (sphereDegreeMap 0 d)).comp
      (toCMap circleHomeoSuspBool), by
    change circleHomeoSuspBool.symm (sphereDegreeMap 0 d (circleHomeoSuspBool _)) = _
    simp⟩

private def idSuspBool :
    BasedMap (ReducedSuspension Bool false) (ReducedSuspension Bool false)
      (ReducedSuspension.basepoint false) (ReducedSuspension.basepoint false) :=
  ⟨ContinuousMap.id (ReducedSuspension Bool false), rfl⟩

private lemma mk_suspBoolDegree_eq_pow (d : ℕ) :
    PointedHomotopySet.mk (suspBoolDegree d) = (PointedHomotopySet.mk idSuspBool) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def]
    refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
      ReducedSuspension.hom_ext fun ⟨t, b⟩ ↦ ?_
    change circleHomeoSuspBool.symm (sphereDegreeMap 0 0 (circleHomeoSuspBool _)) = _
    simp
  | succ d ih =>
    rw [pow_succ, ← ih, PointedHomotopySet.mk_mul_mk_reducedSuspension]
    have hloop : (sphereDegreeMap 0 (d + 1)).HomotopicRel
        (GenLoop.toSphere (GenLoop.transAt (0 : Fin 1) (wrapLoop 0 d) (sphereGenLoop 1)))
        {sphereNorthPole 1} := by
      have hq : (⟦wrapLoop 0 (d + 1)⟧ : π_ 1 S1 (sphereNorthPole 1)) =
          ⟦GenLoop.transAt (0 : Fin 1) (wrapLoop 0 d) (sphereGenLoop 1)⟧ :=
        Quotient.sound (homotopic_wrapLoop_succ 0 d)
      have hs := congrArg (HomotopyGroup.sphereEquiv 1 S1 (sphereNorthPole 1)) hq
      rw [HomotopyGroup.sphereEquiv_mk, HomotopyGroup.sphereEquiv_mk] at hs
      have hrel := pointedHomotopySetoid_iff.1 (Quotient.exact hs)
      have hdeg : sphereDegreeMap 0 (d + 1) = GenLoop.toSphere (wrapLoop 0 (d + 1)) := by
        refine ContinuousMap.ext fun s ↦ ?_
        obtain ⟨z, rfl⟩ := cubeToSphere_surjective 1 s
        rw [sphereDegreeMap_cubeToSphere, GenLoop.toSphere_cubeToSphere]
      rw [hdeg]
      simpa only [GenLoop.coe_sphereEquiv_apply] using hrel
    refine PointedHomotopySet.mk_eq_mk_iff.2 ?_
    have hconj : (suspBoolDegree (d + 1)).1.HomotopicRel
        (((toCMap circleHomeoSuspBool.symm).comp
            (GenLoop.toSphere (GenLoop.transAt (0 : Fin 1) (wrapLoop 0 d) (sphereGenLoop 1)))).comp
          (toCMap circleHomeoSuspBool))
        {ReducedSuspension.basepoint false} :=
      homotopicRel_conj hloop (toCMap circleHomeoSuspBool.symm) (toCMap circleHomeoSuspBool)
        circleHomeoSuspBool_basepoint
    have hstrict : (((toCMap circleHomeoSuspBool.symm).comp
          (GenLoop.toSphere (GenLoop.transAt (0 : Fin 1) (wrapLoop 0 d) (sphereGenLoop 1)))).comp
        (toCMap circleHomeoSuspBool)) =
        (ReducedSuspension.wedgeMul (suspBoolDegree d) idSuspBool).1 := by
      refine ReducedSuspension.hom_ext fun ⟨t, b⟩ ↦ ?_
      cases b
      · rw [ReducedSuspension.mk_basepoint, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
          (ReducedSuspension.wedgeMul (suspBoolDegree d) idSuspBool).2]
        change circleHomeoSuspBool.symm (GenLoop.toSphere _ (circleHomeoSuspBool _)) = _
        rw [circleHomeoSuspBool_basepoint, GenLoop.toSphere_sphereNorthPole,
          circleHomeoSuspBool_symm_northPole]
      · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ReducedSuspension.wedgeMul_def,
          ContinuousMap.comp_apply]
        change circleHomeoSuspBool.symm
          (GenLoop.toSphere (GenLoop.transAt (0 : Fin 1) (wrapLoop 0 d) (sphereGenLoop 1))
            (circleHomeoSuspBool (ReducedSuspension.mk false (t, true)))) = _
        rw [circleHomeoSuspBool_mk_true, GenLoop.toSphere_cubeToSphere]
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · rw [ReducedSuspension.comul_mk_of_le ht, WedgeSum.lift_incl]
          let a : I := ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
          have ha : a = Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) := by
            ext
            rw [Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith [t.2.1])]
          rw [GenLoop.transAt_apply_of_le (0 : Fin 1) (wrapLoop 0 d) (sphereGenLoop 1)
            (t := fun _ ↦ t) ht (a := a) rfl]
          have hupd : Function.update (fun _ : Fin 1 ↦ t) 0 a = fun _ : Fin 1 ↦ a :=
            funext fun i ↦ by rw [Subsingleton.elim i 0, Function.update_self]
          rw [hupd, ← sphereDegreeMap_cubeToSphere 0 d, ← circleHomeoSuspBool_mk_true a, ha]
          rfl
        · have ht' : 1 / 2 < (t : ℝ) := not_le.1 ht
          rw [ReducedSuspension.comul_mk_of_not_le ht, WedgeSum.lift_incl]
          let a : I := ⟨2 * (t : ℝ) - 1, by linarith, by linarith [t.2.2]⟩
          have ha : a = Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) := by
            ext
            rw [Set.coe_projIcc, min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith)]
          rw [GenLoop.transAt_apply_of_lt (0 : Fin 1) (wrapLoop 0 d) (sphereGenLoop 1)
            (t := fun _ ↦ t) ht' (a := a) rfl]
          have hupd : Function.update (fun _ : Fin 1 ↦ t) 0 a = fun _ : Fin 1 ↦ a :=
            funext fun i ↦ by rw [Subsingleton.elim i 0, Function.update_self]
          rw [hupd, sphereGenLoop_apply, circleHomeoSuspBool_symm_cubeToSphere, ha]
          rfl
    exact hstrict ▸ hconj

/-- **Odd-Degree Nullhomotopy of `id_{MC k d} ∧ sphereDegreeMap 0 d`**
(`\label{thm:sct-mcs-smash-null}`): for every odd `d` and every `k : ℕ`, the smash map
`id_{MC k d} ∧ f_{0, d} : MC k d ∧ S¹ → MC k d ∧ S¹` is pointed-nullhomotopic. -/
theorem mooreConeSmashDegreeMap_nullhomotopic_of_odd {k d : ℕ} (hd : Odd d) :
    (SmashProduct.map
        (ContinuousMap.id
          (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
        (ContinuousMap.id_apply
          (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
        (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)).HomotopicRel
      (ContinuousMap.const _
        (SmashProduct.basepoint
          (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
          (sphereNorthPole 1)))
      {SmashProduct.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (sphereNorthPole 1)} := by
  let idSMC : BasedMap (SMC k d) (SMC k d) (smcBase k d) (smcBase k d) :=
    ⟨ContinuousMap.id (SMC k d), rfl⟩
  have hid_pow : (PointedHomotopySet.mk idSMC) ^ d = 1 :=
    pow_pointedHomotopySet_mooreSusp_eq_one hd (PointedHomotopySet.mk idSMC)
  have hconj :
      PointedHomotopySet.mk (smashLeftSuspBoolMap (mcBase k d) (suspBoolDegree d)) = 1 := by
    rw [← smashLeftSuspBoolHom_mk]
    have h1 : smashLeftSuspBoolHom (mcBase k d) (PointedHomotopySet.mk (suspBoolDegree d)) =
        (PointedHomotopySet.mk idSMC) ^ d := by
      rw [mk_suspBoolDegree_eq_pow, map_pow]
      congr 1
      rw [smashLeftSuspBoolHom_mk]
      refine congrArg PointedHomotopySet.mk <| Subtype.ext <|
        ReducedSuspension.hom_ext fun ⟨t, c⟩ ↦ ?_
      change suspBoolSmashEquiv (mcBase k d)
        (SmashProduct.map _ _ idSuspBool.1 _ ((suspBoolSmashEquiv (mcBase k d)).symm _)) = _
      simp [idSuspBool, idSMC]
    exact h1.trans hid_pow
  rw [PointedHomotopySet.one_reducedSuspension_def, PointedHomotopySet.const_def,
    PointedHomotopySet.mk_eq_mk_iff] at hconj
  let e := sphereOneSmashHomeo (mcBase k d)
  have hback : ((toCMap e.symm).comp (smashLeftSuspBoolMap (mcBase k d) (suspBoolDegree d)).1).comp
      (toCMap e) =
      SmashProduct.map (ContinuousMap.id (MC k d)) (ContinuousMap.id_apply (mcBase k d))
        (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d) := by
    refine SmashProduct.hom_ext fun ⟨c, s⟩ ↦ ?_
    obtain ⟨z, rfl⟩ := cubeToSphere_surjective 1 s
    have hz : z = fun _ ↦ z 0 := funext fun i ↦ congrArg z (Subsingleton.elim i 0)
    rw [hz]
    change e.symm (suspBoolSmashEquiv (mcBase k d)
      (SmashProduct.map _ _ (suspBoolDegree d).1 _
        ((suspBoolSmashEquiv (mcBase k d)).symm (e (SmashProduct.mk _ _ (c, _)))))) = _
    rw [sphereOneSmashHomeo_mk_cubeToSphere, suspBoolSmashEquiv_symm_mk, SmashProduct.map_mk,
      ContinuousMap.id_apply, SmashProduct.map_mk, ContinuousMap.id_apply]
    change e.symm (suspBoolSmashEquiv (mcBase k d)
      (SmashProduct.mk (mcBase k d) _ (c, circleHomeoSuspBool.symm
        (sphereDegreeMap 0 d (circleHomeoSuspBool (ReducedSuspension.mk false (z 0, true))))))) = _
    obtain ⟨w, hw⟩ := cubeToSphere_surjective 1
      (sphereDegreeMap 0 d (circleHomeoSuspBool (ReducedSuspension.mk false (z 0, true))))
    have hw' : w = fun _ ↦ w 0 := funext fun i ↦ congrArg w (Subsingleton.elim i 0)
    rw [hw'] at hw
    rw [← hw, circleHomeoSuspBool_symm_cubeToSphere, suspBoolSmashEquiv_mk_true,
      sphereOneSmashHomeo_symm_mk, hw, circleHomeoSuspBool_mk_true]
  have hconst :
      ((toCMap e.symm).comp (ContinuousMap.const (SMC k d) (smcBase k d))).comp (toCMap e) =
      ContinuousMap.const _ (SmashProduct.basepoint (mcBase k d) (sphereNorthPole 1)) :=
    ContinuousMap.ext fun _ ↦ by
      change e.symm (smcBase k d) = _
      exact sphereOneSmashHomeo_symm_basepoint (mcBase k d)
  have h1 := homotopicRel_conj hconj (toCMap e.symm) (toCMap e)
    (sphereOneSmashHomeo_basepoint (mcBase k d))
  rw [hback, hconst] at h1
  exact h1

/-- Right-factor Moore smash comultiplication `MC (k + 2) d → MC k d ∧ MC 0 d` (`P^{k+4}(d) →
P^{k+2}(d) ∧ P²(d)`) for every odd `d` and every `k : ℕ` (`\label{def:sct-mcs-comul}`). -/
def mooreSmashComulRight (k : ℕ) {d : ℕ} (hd : Odd d) :
    C(ReducedMappingCone (sphereDegreeMap (k + 2) d) (sphereDegreeMap_northPole (k + 2) d),
      SmashProduct
        (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (ReducedMappingCone (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))) :=
  let H := Classical.choice (mooreConeSmashDegreeMap_nullhomotopic_of_odd (k := k) hd)
  let s := sectionOfNullhomotopy
    (SmashProduct.map (ContinuousMap.id (MC k d)) (ContinuousMap.id_apply (mcBase k d))
      (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
    (SmashProduct.map_basepoint _ _ _ _) H
  let eCone := (smashReducedMappingConeHomeo (mcBase k d) (sphereDegreeMap 0 d)
    (sphereDegreeMap_northPole 0 d)).symm
  let eDom := ((reducedSuspensionMooreConeHomeo (k + 1) d).symm).trans
    (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d).symm
      ((mooreConeSmashSphereOneHomeo k d).symm_apply_eq.2
        (mooreConeSmashSphereOneHomeo_basepoint k d).symm))
  ((toCMap eCone).comp s).comp (toCMap eDom)

@[simp]
theorem mooreSmashComulRight_basepoint (k : ℕ) {d : ℕ} (hd : Odd d) :
    mooreSmashComulRight k hd
        (ReducedMappingCone.basepoint (sphereDegreeMap (k + 2) d)
          (sphereDegreeMap_northPole (k + 2) d)) =
      SmashProduct.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)) := by
  unfold mooreSmashComulRight
  simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk, Homeomorph.trans_apply]
  rw [(reducedSuspensionMooreConeHomeo (k + 1) d).symm_apply_eq.2
      (reducedSuspensionMooreConeHomeo_basepoint (k + 1) d).symm,
    ReducedSuspension.congrHomeomorph_basepoint, sectionOfNullhomotopy_basepoint]
  exact (smashReducedMappingConeHomeo (mcBase k d) (sphereDegreeMap 0 d)
    (sphereDegreeMap_northPole 0 d)).symm_apply_eq.2
    (smashReducedMappingConeHomeo_basepoint _ _ _).symm

/-- Canonical pinch-right identification `MC k d ∧ Σ S¹ ≃ₜ MC (k + 2) d`
(`\label{thm:sct-mcs-comul-pinch}`). -/
def mooreConeSmashSuspS1Homeo (k d : ℕ) :
    SmashProduct
        (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
        (ReducedSuspension (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (sphereNorthPole 1))
        (ReducedSuspension.basepoint (sphereNorthPole 1)) ≃ₜ
      ReducedMappingCone (sphereDegreeMap (k + 2) d) (sphereDegreeMap_northPole (k + 2) d) :=
  ((SmashProduct.reducedSuspensionRightHomeomorph (mcBase k d) (sphereNorthPole 1)).trans
    (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d)
      (mooreConeSmashSphereOneHomeo_basepoint k d))).trans
    (reducedSuspensionMooreConeHomeo (k + 1) d)

@[simp]
theorem mooreConeSmashSuspS1Homeo_basepoint (k d : ℕ) :
    mooreConeSmashSuspS1Homeo k d
        (SmashProduct.basepoint
          (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
          (ReducedSuspension.basepoint (sphereNorthPole 1))) =
      ReducedMappingCone.basepoint (sphereDegreeMap (k + 2) d)
        (sphereDegreeMap_northPole (k + 2) d) := by
  simp [mooreConeSmashSuspS1Homeo, Homeomorph.trans_apply]

theorem mooreConeSmashSuspS1Homeo_apply (k d : ℕ)
    (u : SmashProduct
      (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
      (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
      (ReducedSuspension (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (sphereNorthPole 1))
      (ReducedSuspension.basepoint (sphereNorthPole 1))) :
    mooreConeSmashSuspS1Homeo k d u =
      reducedSuspensionMooreConeHomeo (k + 1) d
        (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d)
          (mooreConeSmashSphereOneHomeo_basepoint k d)
          (SmashProduct.reducedSuspensionRightHomeomorph
            (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d))
            (sphereNorthPole 1) u)) := by
  simp [mooreConeSmashSuspS1Homeo, Homeomorph.trans_apply]

/-- **Pinch-Right Section Law for `mooreSmashComulRight`** (`\label{thm:sct-mcs-comul-pinch}`):
pinching the right `MC 0 d` factor of `mooreSmashComulRight k hd` recovers `id_{MC (k + 2) d}` up
to pointed homotopy via `mooreConeSmashSuspS1Homeo k d`. -/
theorem pinchRight_comp_mooreSmashComulRight_homotopicRel (k : ℕ) {d : ℕ} (hd : Odd d) :
    (((⟨mooreConeSmashSuspS1Homeo k d, (mooreConeSmashSuspS1Homeo k d).continuous⟩ : C(_, _)).comp
        (SmashProduct.map
          (ContinuousMap.id
            (ReducedMappingCone (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
          (ContinuousMap.id_apply
            (ReducedMappingCone.basepoint (sphereDegreeMap k d) (sphereDegreeMap_northPole k d)))
          (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
          (ReducedMappingCone.pinch_basepoint _ _))).comp
        (mooreSmashComulRight k hd)).HomotopicRel
      (ContinuousMap.id
        (ReducedMappingCone (sphereDegreeMap (k + 2) d) (sphereDegreeMap_northPole (k + 2) d)))
      {ReducedMappingCone.basepoint (sphereDegreeMap (k + 2) d)
        (sphereDegreeMap_northPole (k + 2) d)} := by
  let H := Classical.choice (mooreConeSmashDegreeMap_nullhomotopic_of_odd (k := k) hd)
  let g := SmashProduct.map (ContinuousMap.id (MC k d)) (ContinuousMap.id_apply (mcBase k d))
    (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)
  let hg := SmashProduct.map_basepoint (ContinuousMap.id (MC k d))
    (ContinuousMap.id_apply (mcBase k d)) (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)
  let s := sectionOfNullhomotopy g hg H
  let eCone := smashReducedMappingConeHomeo (mcBase k d) (sphereDegreeMap 0 d)
    (sphereDegreeMap_northPole 0 d)
  let eOut := (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d)
    (mooreConeSmashSphereOneHomeo_basepoint k d)).trans (reducedSuspensionMooreConeHomeo (k + 1) d)
  have hcomp : (((⟨mooreConeSmashSuspS1Homeo k d,
          (mooreConeSmashSuspS1Homeo k d).continuous⟩ : C(_, _)).comp
        (SmashProduct.map (ContinuousMap.id (MC k d)) (ContinuousMap.id_apply (mcBase k d))
          (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
          (ReducedMappingCone.pinch_basepoint _ _))).comp (mooreSmashComulRight k hd)) =
      ((toCMap eOut).comp ((ReducedMappingCone.pinch g hg).comp s)).comp (toCMap eOut.symm) := by
    refine ContinuousMap.ext fun c ↦ ?_
    have hpinch := DFunLike.congr_fun
      (pinch_comp_smashReducedMappingConeHomeo (mcBase k d) (sphereDegreeMap 0 d)
        (sphereDegreeMap_northPole 0 d)) (eCone.symm (s (eOut.symm c)))
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at hpinch
    have hpinch' : ReducedMappingCone.pinch g hg (s (eOut.symm c)) =
        SmashProduct.reducedSuspensionRightHomeomorph (mcBase k d) (sphereNorthPole 1)
          (SmashProduct.map (ContinuousMap.id (MC k d)) (ContinuousMap.id_apply (mcBase k d))
            (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
            (ReducedMappingCone.pinch_basepoint _ _) (eCone.symm (s (eOut.symm c)))) := by
      simpa only [eCone, g, hg, Homeomorph.apply_symm_apply] using hpinch
    unfold mooreSmashComulRight mooreConeSmashSuspS1Homeo
    simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk, Homeomorph.trans_apply]
    have hdom :
        (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d).symm
          ((mooreConeSmashSphereOneHomeo k d).symm_apply_eq.2
            (mooreConeSmashSphereOneHomeo_basepoint k d).symm))
          ((reducedSuspensionMooreConeHomeo (k + 1) d).symm c) = eOut.symm c := by
      apply eOut.injective
      rw [eOut.apply_symm_apply]
      dsimp only [eOut]
      rw [Homeomorph.trans_apply]
      set u := (reducedSuspensionMooreConeHomeo (k + 1) d).symm c
      have hu :
          ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d)
              (mooreConeSmashSphereOneHomeo_basepoint k d)
            (ReducedSuspension.congrHomeomorph (mooreConeSmashSphereOneHomeo k d).symm
              ((mooreConeSmashSphereOneHomeo k d).symm_apply_eq.2
                (mooreConeSmashSphereOneHomeo_basepoint k d).symm) u) = u := by
        induction u with | hmk p =>
        rcases p with ⟨t, x⟩
        simp
      rw [hu, Homeomorph.apply_symm_apply]
    rw [hdom]
    change eOut (SmashProduct.reducedSuspensionRightHomeomorph (mcBase k d) (sphereNorthPole 1)
      (SmashProduct.map (ContinuousMap.id (MC k d)) (ContinuousMap.id_apply (mcBase k d))
        (ReducedMappingCone.pinch (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.pinch_basepoint _ _) (eCone.symm (s (eOut.symm c))))) =
      eOut (ReducedMappingCone.pinch g hg (s (eOut.symm c)))
    exact congrArg eOut hpinch'.symm
  have hid : ((toCMap eOut).comp (ContinuousMap.id _)).comp (toCMap eOut.symm) =
      ContinuousMap.id (MC (k + 2) d) :=
    ContinuousMap.ext fun c ↦ eOut.apply_symm_apply c
  rw [hcomp, ← hid]
  have hsec := pinch_comp_sectionOfNullhomotopy_homotopicRel g hg H
  have heOut_symm : eOut.symm (mcBase (k + 2) d) =
      ReducedSuspension.basepoint (SmashProduct.basepoint (mcBase k d) (sphereNorthPole 1)) :=
    eOut.symm_apply_eq.2 (by simp [eOut, Homeomorph.trans_apply])
  exact homotopicRel_conj hsec (toCMap eOut) (toCMap eOut.symm) heOut_symm

/-- Weight `(2, 2)` Moore smash comultiplication `MC 2 d → MC 0 d ∧ MC 0 d`
(`P⁴(d) → P²(d) ∧ P²(d)`) for every odd `d` (`\label{def:sct-mcs-comul}`). -/
def mooreSmashComul22 {d : ℕ} (hd : Odd d) :
    C(ReducedMappingCone (sphereDegreeMap 2 d) (sphereDegreeMap_northPole 2 d),
      SmashProduct
        (ReducedMappingCone (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))) :=
  mooreSmashComulRight 0 hd

@[simp]
theorem mooreSmashComul22_basepoint {d : ℕ} (hd : Odd d) :
    mooreSmashComul22 hd
        (ReducedMappingCone.basepoint (sphereDegreeMap 2 d) (sphereDegreeMap_northPole 2 d)) =
      SmashProduct.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d))
        (ReducedMappingCone.basepoint (sphereDegreeMap 0 d) (sphereDegreeMap_northPole 0 d)) :=
  mooreSmashComulRight_basepoint 0 hd

/-- Auxiliary right-suspension step sending a based map `MC n d → MC (a + 1) d ∧ MC m d` to a based
map `MC (n + 1) d → MC (a + 1) d ∧ MC (m + 1) d`. -/
def suspendMooreSmashRight {a n m d : ℕ}
    (φ : C(ReducedMappingCone (sphereDegreeMap n d) (sphereDegreeMap_northPole n d),
      SmashProduct
        (ReducedMappingCone (sphereDegreeMap (a + 1) d) (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone (sphereDegreeMap m d) (sphereDegreeMap_northPole m d))
        (ReducedMappingCone.basepoint (sphereDegreeMap m d) (sphereDegreeMap_northPole m d))))
    (hφ : φ (ReducedMappingCone.basepoint (sphereDegreeMap n d) (sphereDegreeMap_northPole n d)) =
      SmashProduct.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap m d) (sphereDegreeMap_northPole m d))) :
    C(ReducedMappingCone (sphereDegreeMap (n + 1) d) (sphereDegreeMap_northPole (n + 1) d),
      SmashProduct
        (ReducedMappingCone (sphereDegreeMap (a + 1) d) (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone (sphereDegreeMap (m + 1) d) (sphereDegreeMap_northPole (m + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (m + 1) d)
          (sphereDegreeMap_northPole (m + 1) d))) :=
  let eR :=
    ((SmashProduct.reducedSuspensionRightHomeomorph (mcBase (a + 1) d) (mcBase m d)).symm).trans
    (SmashProduct.congrHomeomorph (Homeomorph.refl (MC (a + 1) d))
      (homeo_refl_apply (mcBase (a + 1) d))
      (reducedSuspensionMooreConeHomeo m d) (reducedSuspensionMooreConeHomeo_basepoint m d))
  ((toCMap eR).comp (ReducedSuspension.map φ hφ)).comp
    (toCMap (reducedSuspensionMooreConeHomeo n d).symm)

@[simp]
theorem suspendMooreSmashRight_basepoint {a n m d : ℕ}
    (φ : C(ReducedMappingCone (sphereDegreeMap n d) (sphereDegreeMap_northPole n d),
      SmashProduct
        (ReducedMappingCone (sphereDegreeMap (a + 1) d) (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone (sphereDegreeMap m d) (sphereDegreeMap_northPole m d))
        (ReducedMappingCone.basepoint (sphereDegreeMap m d) (sphereDegreeMap_northPole m d))))
    (hφ : φ (ReducedMappingCone.basepoint (sphereDegreeMap n d) (sphereDegreeMap_northPole n d)) =
      SmashProduct.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap m d) (sphereDegreeMap_northPole m d))) :
    suspendMooreSmashRight φ hφ
        (ReducedMappingCone.basepoint (sphereDegreeMap (n + 1) d)
          (sphereDegreeMap_northPole (n + 1) d)) =
      SmashProduct.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (m + 1) d)
          (sphereDegreeMap_northPole (m + 1) d)) := by
  unfold suspendMooreSmashRight
  simp only [ContinuousMap.comp_apply, toCMap, ContinuousMap.coe_mk, Homeomorph.trans_apply]
  rw [(reducedSuspensionMooreConeHomeo n d).symm_apply_eq.2
      (reducedSuspensionMooreConeHomeo_basepoint n d).symm,
    ReducedSuspension.map_basepoint,
    (SmashProduct.reducedSuspensionRightHomeomorph (mcBase (a + 1) d) (mcBase m d)).symm_apply_eq.2
      (SmashProduct.reducedSuspensionRightHomeomorph_basepoint _ _).symm,
    SmashProduct.congrHomeomorph_basepoint]

private def mooreSmashComulPair (a : ℕ) {d : ℕ} (hd : Odd d) :
    ∀ b : ℕ,
      { φ : C(MC (a + b + 4) d,
          SmashProduct (MC (a + 1) d) (mcBase (a + 1) d) (MC (b + 1) d) (mcBase (b + 1) d)) //
        φ (mcBase (a + b + 4) d) = SmashProduct.basepoint (mcBase (a + 1) d) (mcBase (b + 1) d) }
  | 0 =>
    ⟨suspendMooreSmashRight (mooreSmashComulRight (a + 1) hd)
        (mooreSmashComulRight_basepoint (a + 1) hd),
      suspendMooreSmashRight_basepoint _ _⟩
  | b + 1 =>
    let prev := mooreSmashComulPair a hd b
    ⟨suspendMooreSmashRight prev.1 prev.2, suspendMooreSmashRight_basepoint _ _⟩

/-- General odd-degree Moore smash comultiplication
`mooreSmashComul a b hd : MC (a + b + 4) d → MC (a + 1) d ∧ MC (b + 1) d`
(`P^{a+b+6}(d) → P^{a+3}(d) ∧ P^{b+3}(d)`) (`\label{def:sct-mcs-comul}`). -/
def mooreSmashComul (a b : ℕ) {d : ℕ} (hd : Odd d) :
    C(ReducedMappingCone (sphereDegreeMap (a + b + 4) d) (sphereDegreeMap_northPole (a + b + 4) d),
      SmashProduct
        (ReducedMappingCone (sphereDegreeMap (a + 1) d) (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone (sphereDegreeMap (b + 1) d) (sphereDegreeMap_northPole (b + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (b + 1) d)
          (sphereDegreeMap_northPole (b + 1) d))) :=
  (mooreSmashComulPair a hd b).1

@[simp]
theorem mooreSmashComul_basepoint (a b : ℕ) {d : ℕ} (hd : Odd d) :
    mooreSmashComul a b hd
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + b + 4) d)
          (sphereDegreeMap_northPole (a + b + 4) d)) =
      SmashProduct.basepoint
        (ReducedMappingCone.basepoint (sphereDegreeMap (a + 1) d)
          (sphereDegreeMap_northPole (a + 1) d))
        (ReducedMappingCone.basepoint (sphereDegreeMap (b + 1) d)
          (sphereDegreeMap_northPole (b + 1) d)) :=
  (mooreSmashComulPair a hd b).2

end OddComultiplication

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.MooreConeSmash
