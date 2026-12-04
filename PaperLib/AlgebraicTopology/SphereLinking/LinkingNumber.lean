module

public import PaperLib.AlgebraicTopology.SphereLinking.RadialCone
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex
import TauCeti.Topology.Maps.Proper.Metric

/-!
# Mod-2 Euclidean Linking Number of Disjoint Spheres

This module defines the topological mod-`2` linking number
`AlgebraicTopology.zmod2LinkingNumber p q A B : ZMod 2` for disjoint embedded `p`- and `q`-spheres
`A, B ⊆ EuclideanSpace ℝ (Fin m)` in complementary Euclidean codimension `p + q + 1 = m`, via the
proper homological mapping degree (`TauCeti.HomologicalOrientation.degree`) of
`AlgebraicTopology.linkingConeMap` reduced modulo `2`, and establishes its invariance, symmetry,
disk-bounding and convex-separation vanishing, transversal intersection parity, and concrete
positive (`lk₂ = 1`) and negative (`lk₂ = 0`) Euclidean sphere witnesses.

## Main declarations

- `AlgebraicTopology.zmod2LinkingNumber`, `AlgebraicTopology.zmod2LinkingNumber_def`,
  `AlgebraicTopology.zmod2LinkingNumber_of_add_ne`,
  `AlgebraicTopology.zmod2LinkingNumber_of_not_disjoint`:
  mod-`2` linking number of disjoint Euclidean spheres and out-of-domain vanishing.
- `AlgebraicTopology.zmod2LinkingNumber_eq_degree_linkingConeMap`,
  `AlgebraicTopology.zmod2LinkingNumber_comm`,
  `AlgebraicTopology.zmod2LinkingNumber_eq_of_linkHomotopy`,
  `AlgebraicTopology.zmod2LinkingNumber_eq_of_homotopy`,
  `AlgebraicTopology.zmod2LinkingNumber_eq_zero_of_disk_disjoint`,
  `AlgebraicTopology.zmod2LinkingNumber_eq_zero_of_disjoint_convexHull`:
  independence of orientation, parameterization, and interior disk extension, symmetry, Milnor
  link-homotopy and ambient-isotopy invariance, and disk-bounding / convex-separation vanishing.
- `AlgebraicTopology.zmod2LinkingNumber_eq_ncard_of_isLocalHomeomorph`,
  `AlgebraicTopology.zmod2LinkingNumber_eq_ncard_of_affine_transverse`:
  mod-`2` cardinality formula at local-homeomorphism and affine-transverse `(0, 0)`-fibers.
- `AlgebraicTopology.standardLinkedSphereA`, `AlgebraicTopology.standardLinkedSphereB`,
  `AlgebraicTopology.zmod2LinkingNumber_standardLinkedSphere`,
  `AlgebraicTopology.unlinkedSphereB`, `AlgebraicTopology.zmod2LinkingNumber_unlinkedSphere`:
  canonical linked (`lk₂ = 1`) and separated (`lk₂ = 0`) sphere pairs in `ℝ^{p+q+1}` for all
  `p, q : ℕ`.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped unitInterval

namespace AlgebraicTopology

/-! ### 1. Mod-`2` linking number, invariance, symmetry, and disk vanishing -/

section ZMod2LinkingNumber

private lemma zmod2_neg_eq_self (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

private lemma intCast_zmod2_eq_one_of_eq_one_or_neg_one {d : ℤ} (h : d = 1 ∨ d = -1) :
    (d : ZMod 2) = 1 := by
  rcases h with rfl | rfl
  · rfl
  · rw [Int.cast_neg, Int.cast_one, zmod2_neg_eq_self]

private lemma finrank_linkingSource {p q m : ℕ} (hm : p + q + 1 = m) :
    Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) = m + 1 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega

private lemma finrank_linkingTarget (m : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) = m + 1 := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]

private lemma degree_zmod2_congr_orientation
    {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    {n : ℕ} (o₁ o₁' : TauCeti.HomologicalOrientation M M n)
    (o₂ o₂' : TauCeti.HomologicalOrientation N N n)
    (hM : Module.finrank ℝ M = n) (hN : Module.finrank ℝ N = n) (f : C(M, N)) :
    (o₁.degree o₂ hM f : ZMod 2) = (o₁'.degree o₂' hM f : ZMod 2) := by
  rcases TauCeti.HomologicalOrientation.eq_or_eq_neg hM o₁ o₁' with h1 | h1 <;>
    rcases TauCeti.HomologicalOrientation.eq_or_eq_neg hN o₂ o₂' with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2, TauCeti.HomologicalOrientation.degree_neg_right o₁ o₂ hM hN f, Int.cast_neg,
      zmod2_neg_eq_self]
  · rw [h1, h2, TauCeti.HomologicalOrientation.degree_neg_left o₁ o₂ hM hN f, Int.cast_neg,
      zmod2_neg_eq_self]
  · rw [h1, h2, TauCeti.HomologicalOrientation.degree_neg_left o₁ (-o₂) hM hN f,
      TauCeti.HomologicalOrientation.degree_neg_right o₁ o₂ hM hN f, neg_neg]

private lemma degree_homeomorph_zmod2
    {M N : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    {n : ℕ} (o₁ : TauCeti.HomologicalOrientation M M n)
    (o₂ : TauCeti.HomologicalOrientation N N n)
    (hM : Module.finrank ℝ M = n) (hN : Module.finrank ℝ N = n) (e : M ≃ₜ N) :
    (o₁.degree o₂ hM ⟨e, e.continuous⟩ : ZMod 2) = 1 := by
  have hcomp : (⟨e.symm, e.symm.continuous⟩ : C(N, M)).comp ⟨e, e.continuous⟩ =
      ContinuousMap.id M := by ext x; exact e.symm_apply_apply x
  have hmul := o₁.degree_comp o₂ o₁ hM hN hM
    (g := (⟨e.symm, e.symm.continuous⟩ : C(N, M))) (f := (⟨e, e.continuous⟩ : C(M, N)))
    e.symm.isProperMap e.isProperMap
  rw [hcomp, TauCeti.HomologicalOrientation.degree_id] at hmul
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul.symm with ⟨_, h⟩ | ⟨_, h⟩
  · exact intCast_zmod2_eq_one_of_eq_one_or_neg_one (Or.inl h)
  · exact intCast_zmod2_eq_one_of_eq_one_or_neg_one (Or.inr h)

private lemma degree_comp_homeomorph_right_zmod2
    {M N P : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (o₁ : TauCeti.HomologicalOrientation M M n)
    (o₂ : TauCeti.HomologicalOrientation N N n)
    (o₃ : TauCeti.HomologicalOrientation P P n)
    (hM : Module.finrank ℝ M = n) (hN : Module.finrank ℝ N = n) (hP : Module.finrank ℝ P = n)
    {f : C(N, P)} (hf : IsProperMap f) (e : M ≃ₜ N) :
    (o₁.degree o₃ hM (f.comp ⟨e, e.continuous⟩) : ZMod 2) = (o₂.degree o₃ hN f : ZMod 2) := by
  rw [o₁.degree_comp o₂ o₃ hM hN hP hf e.isProperMap, Int.cast_mul,
    degree_homeomorph_zmod2 o₁ o₂ hM hN e, mul_one]

private lemma degree_comp_homeomorph_left_zmod2
    {M N P : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {n : ℕ} (o₁ : TauCeti.HomologicalOrientation M M n)
    (o₂ : TauCeti.HomologicalOrientation N N n)
    (o₃ : TauCeti.HomologicalOrientation P P n)
    (hM : Module.finrank ℝ M = n) (hN : Module.finrank ℝ N = n) (hP : Module.finrank ℝ P = n)
    {f : C(M, N)} (hf : IsProperMap f) (e : N ≃ₜ P) :
    (o₁.degree o₃ hM ((⟨e, e.continuous⟩ : C(N, P)).comp f) : ZMod 2) =
      (o₁.degree o₂ hM f : ZMod 2) := by
  rw [o₁.degree_comp o₂ o₃ hM hN hP e.isProperMap hf, Int.cast_mul,
    degree_homeomorph_zmod2 o₂ o₃ hN hP e, one_mul]

private def canonicalSourceOrientation {p q m : ℕ} (hm : p + q + 1 = m) :
    TauCeti.HomologicalOrientation
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) (m + 1) :=
  Classical.choice (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))
    (finrank_linkingSource hm))

private def canonicalTargetOrientation (m : ℕ) :
    TauCeti.HomologicalOrientation
      (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin m) × ℝ) (m + 1) :=
  Classical.choice (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := EuclideanSpace ℝ (Fin m) × ℝ) (finrank_linkingTarget m))

private def zmod2LinkingDeg {p q m : ℕ} (hm : p + q + 1 = m)
    {A B : Set (EuclideanSpace ℝ (Fin m))}
    (eA : A ≃ₜ SphereModel p) (eB : B ≃ₜ SphereModel q) : ZMod 2 :=
  let α : SphereModel p → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ eA.symm
  let β : SphereModel q → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ eB.symm
  ((canonicalSourceOrientation hm).degree (canonicalTargetOrientation m)
    (finrank_linkingSource hm) (linkingConeMap (radialCone α) β
      (continuous_radialCone (continuous_subtype_val.comp eA.symm.continuous))
      (continuous_subtype_val.comp eB.symm.continuous)) : ZMod 2)

/-- The mod-`2` Euclidean linking number `lk₂(A, B) ∈ ZMod 2` of disjoint `p`- and `q`-sphere
subspaces `A, B ⊆ ℝ^m` in complementary codimension `p + q + 1 = m`, defined as the proper mapping
degree modulo `2` of `linkingConeMap (radialCone α) β` for parameterizations `α, β` of `A, B`
(and `0` outside the valid link domain). -/
def zmod2LinkingNumber (p q : ℕ) {m : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin m))) : ZMod 2 :=
  @dite (ZMod 2) (p + q + 1 = m ∧ Disjoint A B ∧ IsSphereSubspace p A ∧ IsSphereSubspace q B)
    (Classical.propDecidable _)
    (fun h ↦
      zmod2LinkingDeg h.1
        (Classical.choice (isSphereSubspace_iff.mp h.2.2.1))
        (Classical.choice (isSphereSubspace_iff.mp h.2.2.2)))
    (fun _ ↦ 0)

/-- Definitional unfolding of `AlgebraicTopology.zmod2LinkingNumber`. -/
theorem zmod2LinkingNumber_def (p q : ℕ) {m : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin m))) :
    zmod2LinkingNumber p q A B =
      @dite (ZMod 2) (p + q + 1 = m ∧ Disjoint A B ∧ IsSphereSubspace p A ∧ IsSphereSubspace q B)
        (Classical.propDecidable _)
        (fun h ↦
          let eA : A ≃ₜ SphereModel p := Classical.choice (isSphereSubspace_iff.mp h.2.2.1)
          let eB : B ≃ₜ SphereModel q := Classical.choice (isSphereSubspace_iff.mp h.2.2.2)
          let α : SphereModel p → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ eA.symm
          let β : SphereModel q → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ eB.symm
          let hdim₁ : Module.finrank ℝ
              (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) = m + 1 := by
            rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega
          let hdim₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) = m + 1 := by
            rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
          let o₁ := Classical.choice
            (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
              (M := EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) hdim₁)
          let o₂ := Classical.choice
            (TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
              (M := EuclideanSpace ℝ (Fin m) × ℝ) hdim₂)
          (o₁.degree o₂ hdim₁ (linkingConeMap (radialCone α) β
            (continuous_radialCone (continuous_subtype_val.comp eA.symm.continuous))
            (continuous_subtype_val.comp eB.symm.continuous)) : ZMod 2))
        (fun _ ↦ 0) := by
  unfold zmod2LinkingNumber zmod2LinkingDeg canonicalSourceOrientation canonicalTargetOrientation
  rfl

/-- Outside complementary codimension `p + q + 1 = m`, `zmod2LinkingNumber` vanishes. -/
theorem zmod2LinkingNumber_of_add_ne {p q m : ℕ} (hm : p + q + 1 ≠ m)
    (A B : Set (EuclideanSpace ℝ (Fin m))) :
    zmod2LinkingNumber p q A B = 0 := by
  rw [zmod2LinkingNumber_def, dite_eq_right (fun h ↦ hm h.1)]

/-- When `A` and `B` are not disjoint, `zmod2LinkingNumber` vanishes. -/
theorem zmod2LinkingNumber_of_not_disjoint {p q m : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin m))} (h : ¬Disjoint A B) :
    zmod2LinkingNumber p q A B = 0 := by
  rw [zmod2LinkingNumber_def, dite_eq_right (fun h' ↦ h h'.2.1)]

@[simp, grind =]
theorem zmod2LinkingNumber_empty_left (p q : ℕ) {m : ℕ}
    (B : Set (EuclideanSpace ℝ (Fin m))) :
    zmod2LinkingNumber p q ∅ B = 0 := by
  rw [zmod2LinkingNumber_def, dite_eq_right fun h ↦ by
    obtain ⟨x, hx⟩ := h.2.2.1.nonempty; exact Set.notMem_empty x hx]

@[simp, grind =]
theorem zmod2LinkingNumber_empty_right (p q : ℕ) {m : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin m))) :
    zmod2LinkingNumber p q A ∅ = 0 := by
  rw [zmod2LinkingNumber_def, dite_eq_right fun h ↦ by
    obtain ⟨x, hx⟩ := h.2.2.2.nonempty; exact Set.notMem_empty x hx]

@[simp, grind =]
theorem zmod2LinkingNumber_self (p q : ℕ) {m : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin m))) :
    zmod2LinkingNumber p q A A = 0 := by
  by_cases hne : A.Nonempty
  · exact zmod2LinkingNumber_of_not_disjoint (Set.not_disjoint_iff_nonempty_inter.mpr
      (by simpa using hne))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, zmod2LinkingNumber_empty_left]

private lemma range_subtypeVal_comp_homeomorph {E : Type*} [TopologicalSpace E]
    {X : Type*} [TopologicalSpace X] {S : Set E} (e : X ≃ₜ S) :
    Set.range (Subtype.val ∘ e) = S := by
  ext y
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e x).2, fun hy ↦ ⟨e.symm ⟨y, hy⟩, by simp⟩⟩

/-- **Orientation, parameterization, and interior-extension independence of
`zmod2LinkingNumber`**. -/
theorem zmod2LinkingNumber_eq_degree_linkingConeMap {p q m n : ℕ} (hm : p + q + 1 = m)
    {A B : Set (EuclideanSpace ℝ (Fin m))} (hdisj : Disjoint A B)
    (α : SphereModel p ≃ₜ A) (β : SphereModel q ≃ₜ B)
    (o₁ : TauCeti.HomologicalOrientation
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) n)
    (o₂ : TauCeti.HomologicalOrientation
      (EuclideanSpace ℝ (Fin m) × ℝ) (EuclideanSpace ℝ (Fin m) × ℝ) n)
    (hdim : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) = n)
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ)
    (hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone (Subtype.val ∘ α) u) :
    zmod2LinkingNumber p q A B =
      (o₁.degree o₂ hdim (linkingConeMap Φ (Subtype.val ∘ β) hΦ
        (continuous_subtype_val.comp β.continuous)) : ZMod 2) := by
  have hn : n = m + 1 := hdim.symm.trans (finrank_linkingSource hm)
  subst hn
  have hcond : p + q + 1 = m ∧ Disjoint A B ∧ IsSphereSubspace p A ∧ IsSphereSubspace q B :=
    ⟨hm, hdisj, isSphereSubspace_iff.mpr ⟨α.symm⟩, isSphereSubspace_iff.mpr ⟨β.symm⟩⟩
  rw [zmod2LinkingNumber_def, dite_eq_left hcond]
  dsimp only
  set eA : A ≃ₜ SphereModel p := Classical.choice (isSphereSubspace_iff.mp hcond.2.2.1)
  set eB : B ≃ₜ SphereModel q := Classical.choice (isSphereSubspace_iff.mp hcond.2.2.2)
  set α₀ : SphereModel p → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ eA.symm
  set β₀ : SphereModel q → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ eB.symm
  have hα₀_cont : Continuous α₀ := continuous_subtype_val.comp eA.symm.continuous
  have hβ₀_cont : Continuous β₀ := continuous_subtype_val.comp eB.symm.continuous
  set α' : SphereModel p → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ α
  set β' : SphereModel q → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ β
  have hα'_cont : Continuous α' := continuous_subtype_val.comp α.continuous
  have hβ'_cont : Continuous β' := continuous_subtype_val.comp β.continuous
  have hdim₂ : Module.finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) = m + 1 := finrank_linkingTarget m
  rw [degree_zmod2_congr_orientation _ o₁ _ o₂ hdim hdim₂]
  let h₁ : SphereModel p ≃ₜ SphereModel p := α.trans eA
  let h₂ : SphereModel q ≃ₜ SphereModel q := β.trans eB
  let R_homeo : (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) ≃ₜ
      (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) :=
    (radialHomeomorph h₁).prodCongr (radialHomeomorph h₂)
  have hα_comp : α₀ ∘ h₁ = α' := by ext x; simp [α₀, α', h₁]
  have hβ_comp : β₀ ∘ h₂ = β' := by ext y; simp [β₀, β', h₂]
  have hmap_comp : linkingConeMap (radialCone α') β' (continuous_radialCone hα'_cont) hβ'_cont =
      (linkingConeMap (radialCone α₀) β₀ (continuous_radialCone hα₀_cont) hβ₀_cont).comp
        ⟨R_homeo, R_homeo.continuous⟩ := by
    apply ContinuousMap.ext
    rintro ⟨u, v⟩
    ext1
    · simp [linkingConeMap_apply, R_homeo, radialCone_radialHomeomorph, hα_comp, hβ_comp]
    · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, linkingConeMap_apply]
      change ‖v‖ - max 1 ‖u‖ = ‖radialHomeomorph h₂ v‖ - max 1 ‖radialHomeomorph h₁ u‖
      rw [norm_radialHomeomorph, norm_radialHomeomorph]
  have hdisj₀ : Disjoint (Set.range α₀) (Set.range β₀) := by
    rwa [range_subtypeVal_comp_homeomorph eA.symm, range_subtypeVal_comp_homeomorph eB.symm]
  have hprop₀ : IsProperMap
      (linkingConeMap (radialCone α₀) β₀ (continuous_radialCone hα₀_cont) hβ₀_cont) :=
    isProperMap_linkingConeMap hα₀_cont hβ₀_cont (continuous_radialCone hα₀_cont)
      hdisj₀ fun _ _ ↦ rfl
  have hstep2 : (o₁.degree o₂ hdim
      (linkingConeMap (radialCone α₀) β₀ (continuous_radialCone hα₀_cont) hβ₀_cont) : ZMod 2) =
      (o₁.degree o₂ hdim
        (linkingConeMap (radialCone α') β' (continuous_radialCone hα'_cont) hβ'_cont) :
          ZMod 2) := by
    rw [hmap_comp]
    exact (degree_comp_homeomorph_right_zmod2 o₁ o₁ o₂ hdim hdim hdim₂ hprop₀ R_homeo).symm
  rw [hstep2]
  let f_start := linkingConeMap (radialCone α') β' (continuous_radialCone hα'_cont) hβ'_cont
  let f_end := linkingConeMap Φ β' hΦ hβ'_cont
  let H : f_start.Homotopy f_end :=
    { toFun := fun q_pt ↦
        ((1 - (q_pt.1 : ℝ)) • radialCone α' q_pt.2.1 + (q_pt.1 : ℝ) • Φ q_pt.2.1 -
          radialCone β' q_pt.2.2,
          ‖q_pt.2.2‖ - max 1 ‖q_pt.2.1‖)
      continuous_toFun := by
        have ht : Continuous (fun q_pt : I × (EuclideanSpace ℝ (Fin (p + 1)) ×
            EuclideanSpace ℝ (Fin (q + 1))) ↦ (q_pt.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact Continuous.prodMk
          ((((continuous_const.sub ht).smul
              ((continuous_radialCone hα'_cont).comp (continuous_fst.comp continuous_snd))).add
            (ht.smul (hΦ.comp (continuous_fst.comp continuous_snd)))).sub
            ((continuous_radialCone hβ'_cont).comp (continuous_snd.comp continuous_snd)))
          ((continuous_norm.comp (continuous_snd.comp continuous_snd)).sub
            (continuous_const.max (continuous_norm.comp (continuous_fst.comp continuous_snd))))
      map_zero_left := fun z ↦ by simp [f_start, linkingConeMap_apply]
      map_one_left := fun z ↦ by simp [f_end, linkingConeMap_apply] }
  have hdisj' : Disjoint (Set.range α') (Set.range β') := by
    rwa [range_subtypeVal_comp_homeomorph α, range_subtypeVal_comp_homeomorph β]
  have hf₀_prop := (isProperMap_radialCone_sub hα'_cont hβ'_cont hdisj').comp
    (isProperMap_snd_of_compactSpace (X := I))
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1).image
    (hΦ.sub (continuous_radialCone hα'_cont))).isBounded.exists_pos_norm_le
  have hH_prop : IsProperMap H := by
    refine hf₀_prop.of_dist_le H.continuous (C := max C₁ 1) fun ⟨t, u, v⟩ ↦ ?_
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · change ‖(radialCone α' u - radialCone β' v) -
        ((1 - (t : ℝ)) • radialCone α' u + (t : ℝ) • Φ u - radialCone β' v)‖ ≤ max C₁ 1
      rw [show (radialCone α' u - radialCone β' v) -
        ((1 - (t : ℝ)) • radialCone α' u + (t : ℝ) • Φ u - radialCone β' v) =
        -((t : ℝ) • (Φ u - radialCone α' u)) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg t.2.1]
      by_cases hu : ‖u‖ ≤ 1
      · calc (t : ℝ) * ‖Φ u - radialCone α' u‖
            ≤ 1 * C₁ := mul_le_mul t.2.2 (hC₁ _ ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩)
              (norm_nonneg _) zero_le_one
          _ ≤ max C₁ 1 := by rw [one_mul]; exact le_max_left _ _
      · push Not at hu
        rw [hΦ_ext u hu.le, sub_self, norm_zero, mul_zero]
        exact hC₁_pos.le.trans (le_max_left _ _)
    · change |(‖v‖ - ‖u‖) - (‖v‖ - max 1 ‖u‖)| ≤ max C₁ 1
      rw [show (‖v‖ - ‖u‖) - (‖v‖ - max 1 ‖u‖) = max 1 ‖u‖ - ‖u‖ by ring]
      exact (abs_max_one_sub_self_le_one (norm_nonneg u)).trans (le_max_right _ _)
  rw [o₁.degree_eq_of_homotopy o₂ hdim hdim₂ H hH_prop]

/-- **Symmetry of the mod-`2` linking number**: swapping `(p, A)` and `(q, B)` preserves
`zmod2LinkingNumber`. -/
theorem zmod2LinkingNumber_comm (p q : ℕ) {m : ℕ}
    (A B : Set (EuclideanSpace ℝ (Fin m))) :
    zmod2LinkingNumber q p B A = zmod2LinkingNumber p q A B := by
  by_cases h : p + q + 1 = m ∧ Disjoint A B ∧ IsSphereSubspace p A ∧ IsSphereSubspace q B
  · rcases h with ⟨hm, hdisj, hA, hB⟩
    obtain ⟨eA⟩ := isSphereSubspace_iff.mp hA
    obtain ⟨eB⟩ := isSphereSubspace_iff.mp hB
    have hm' : q + p + 1 = m := by omega
    let α := eA.symm; let β := eB.symm
    set α' : SphereModel p → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ α
    set β' : SphereModel q → EuclideanSpace ℝ (Fin m) := Subtype.val ∘ β
    have hα' : Continuous α' := continuous_subtype_val.comp α.continuous
    have hβ' : Continuous β' := continuous_subtype_val.comp β.continuous
    have hdimAB := finrank_linkingSource hm
    have hdimBA := finrank_linkingSource hm'
    have hdimT := finrank_linkingTarget m
    let oAB := canonicalSourceOrientation hm
    let oBA := canonicalSourceOrientation hm'
    let oT := canonicalTargetOrientation m
    rw [zmod2LinkingNumber_eq_degree_linkingConeMap hm' hdisj.symm β α oBA oT hdimBA
        (continuous_radialCone hβ') (fun _ _ ↦ rfl),
      zmod2LinkingNumber_eq_degree_linkingConeMap hm hdisj α β oAB oT hdimAB
        (continuous_radialCone hα') (fun _ _ ↦ rfl)]
    let gAB := linkingConeMap (radialCone α') β' (continuous_radialCone hα') hβ'
    let gBA := linkingConeMap (radialCone β') α' (continuous_radialCone hβ') hα'
    let swapHomeo : (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) ≃ₜ
        (EuclideanSpace ℝ (Fin (q + 1)) × EuclideanSpace ℝ (Fin (p + 1))) := Homeomorph.prodComm _ _
    let negHomeo : (EuclideanSpace ℝ (Fin m) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin m) × ℝ) :=
      Homeomorph.neg _
    let gAB' : C(EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)),
        EuclideanSpace ℝ (Fin m) × ℝ) :=
      (⟨negHomeo, negHomeo.continuous⟩ : C(_, _)).comp
        (gBA.comp ⟨swapHomeo, swapHomeo.continuous⟩)
    have hdisjBA : Disjoint (Set.range β') (Set.range α') := by
      rw [range_subtypeVal_comp_homeomorph β, range_subtypeVal_comp_homeomorph α]; exact hdisj.symm
    have hgBA_prop : IsProperMap gBA :=
      isProperMap_linkingConeMap hβ' hα' (continuous_radialCone hβ') hdisjBA fun _ _ ↦ rfl
    have hdeg_gAB' :
        (oBA.degree oT hdimBA gBA : ZMod 2) = (oAB.degree oT hdimAB gAB' : ZMod 2) :=
      ((degree_comp_homeomorph_left_zmod2 oAB oT oT hdimAB hdimT hdimT
          (hgBA_prop.comp swapHomeo.isProperMap) negHomeo).trans
        (degree_comp_homeomorph_right_zmod2 oAB oBA oT hdimAB hdimBA hdimT
          hgBA_prop swapHomeo)).symm
    rw [hdeg_gAB']
    let H : gAB'.Homotopy gAB :=
      { toFun := fun q_pt ↦
          (radialCone α' q_pt.2.1 - radialCone β' q_pt.2.2,
            (1 - (q_pt.1 : ℝ)) * (max 1 ‖q_pt.2.2‖ - ‖q_pt.2.1‖) +
              (q_pt.1 : ℝ) * (‖q_pt.2.2‖ - max 1 ‖q_pt.2.1‖))
        continuous_toFun := by
          have ht : Continuous (fun q_pt : I × (EuclideanSpace ℝ (Fin (p + 1)) ×
              EuclideanSpace ℝ (Fin (q + 1))) ↦ (q_pt.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hnu : Continuous (fun q_pt : I × (EuclideanSpace ℝ (Fin (p + 1)) ×
              EuclideanSpace ℝ (Fin (q + 1))) ↦ ‖q_pt.2.1‖) :=
            continuous_norm.comp (continuous_fst.comp continuous_snd)
          have hnv : Continuous (fun q_pt : I × (EuclideanSpace ℝ (Fin (p + 1)) ×
              EuclideanSpace ℝ (Fin (q + 1))) ↦ ‖q_pt.2.2‖) :=
            continuous_norm.comp (continuous_snd.comp continuous_snd)
          exact Continuous.prodMk
            (((continuous_radialCone hα').comp (continuous_fst.comp continuous_snd)).sub
              ((continuous_radialCone hβ').comp (continuous_snd.comp continuous_snd)))
            (((continuous_const.sub ht).mul ((continuous_const.max hnv).sub hnu)).add
              (ht.mul (hnv.sub (continuous_const.max hnu))))
        map_zero_left := fun ⟨u, v⟩ ↦ by
          ext <;> simp [gAB', gBA, negHomeo, swapHomeo, linkingConeMap_apply, neg_sub]
        map_one_left := fun ⟨u, v⟩ ↦ by simp [gAB, linkingConeMap_apply] }
    have hdisjAB : Disjoint (Set.range α') (Set.range β') := by
      rwa [range_subtypeVal_comp_homeomorph α, range_subtypeVal_comp_homeomorph β]
    have hf₀_prop := (isProperMap_radialCone_sub hα' hβ' hdisjAB).comp
      (isProperMap_snd_of_compactSpace (X := I))
    have hH_prop : IsProperMap H := by
      refine hf₀_prop.of_dist_le H.continuous (C := 1) fun ⟨t, u, v⟩ ↦ ?_
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · change dist (radialCone α' u - radialCone β' v) (radialCone α' u - radialCone β' v) ≤ 1
        rw [dist_self]; exact zero_le_one
      · change |(‖v‖ - ‖u‖) - ((1 - (t : ℝ)) * (max 1 ‖v‖ - ‖u‖) +
          (t : ℝ) * (‖v‖ - max 1 ‖u‖))| ≤ 1
        rw [show (‖v‖ - ‖u‖) - ((1 - (t : ℝ)) * (max 1 ‖v‖ - ‖u‖) +
          (t : ℝ) * (‖v‖ - max 1 ‖u‖)) =
          -(1 - (t : ℝ)) * (max 1 ‖v‖ - ‖v‖) + (t : ℝ) * (max 1 ‖u‖ - ‖u‖) by ring]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        calc |-(1 - (t : ℝ)) * (max 1 ‖v‖ - ‖v‖) + (t : ℝ) * (max 1 ‖u‖ - ‖u‖)|
            ≤ |-(1 - (t : ℝ)) * (max 1 ‖v‖ - ‖v‖)| + |(t : ℝ) * (max 1 ‖u‖ - ‖u‖)| :=
              abs_add_le _ _
          _ = (1 - (t : ℝ)) * |max 1 ‖v‖ - ‖v‖| + (t : ℝ) * |max 1 ‖u‖ - ‖u‖| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht1, abs_of_nonneg ht0]
          _ ≤ (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (abs_max_one_sub_self_le_one (norm_nonneg v))
                ht1) (mul_le_mul_of_nonneg_left (abs_max_one_sub_self_le_one (norm_nonneg u)) ht0)
          _ = 1 := by ring
    rw [oAB.degree_eq_of_homotopy oT hdimAB hdimT H hH_prop]
  · have h' : ¬(q + p + 1 = m ∧ Disjoint B A ∧ IsSphereSubspace q B ∧ IsSphereSubspace p A) :=
      fun ⟨hm', hdisj', hB, hA⟩ ↦ h ⟨by omega, hdisj'.symm, hA, hB⟩
    rw [zmod2LinkingNumber_def, dite_eq_right h', zmod2LinkingNumber_def, dite_eq_right h]

/-- **Milnor link-homotopy invariance of `zmod2LinkingNumber`**: if `HA` and `HB` have mutually
disjoint images at every `t ∈ [0, 1]` and are embeddings at `t = 0` and `t = 1`, then
`zmod2LinkingNumber` agrees at `t = 0` and `t = 1`. -/
theorem zmod2LinkingNumber_eq_of_linkHomotopy {p q m : ℕ}
    (HA : C(I × SphereModel p, EuclideanSpace ℝ (Fin m)))
    (HB : C(I × SphereModel q, EuclideanSpace ℝ (Fin m)))
    (hA0 : Topology.IsEmbedding fun x ↦ HA (0, x))
    (hB0 : Topology.IsEmbedding fun y ↦ HB (0, y))
    (hA1 : Topology.IsEmbedding fun x ↦ HA (1, x))
    (hB1 : Topology.IsEmbedding fun y ↦ HB (1, y))
    (hdisj : ∀ t : I, Disjoint (Set.range fun x ↦ HA (t, x)) (Set.range fun y ↦ HB (t, y))) :
    zmod2LinkingNumber p q (Set.range fun x ↦ HA (0, x)) (Set.range fun y ↦ HB (0, y)) =
      zmod2LinkingNumber p q (Set.range fun x ↦ HA (1, x)) (Set.range fun y ↦ HB (1, y)) := by
  by_cases hm : p + q + 1 = m
  · have hdim₁ := finrank_linkingSource hm
    have hdim₂ := finrank_linkingTarget m
    let o₁ := canonicalSourceOrientation hm
    let o₂ := canonicalTargetOrientation m
    have hα0_cont : Continuous (fun x ↦ HA (0, x)) :=
      HA.continuous.comp ((continuous_const (y := (0 : I))).prodMk continuous_id)
    have hα1_cont : Continuous (fun x ↦ HA (1, x)) :=
      HA.continuous.comp ((continuous_const (y := (1 : I))).prodMk continuous_id)
    rw [zmod2LinkingNumber_eq_degree_linkingConeMap hm (hdisj 0) hA0.toHomeomorph hB0.toHomeomorph
        o₁ o₂ hdim₁ (continuous_radialCone hα0_cont) (fun _ _ ↦ rfl),
      zmod2LinkingNumber_eq_degree_linkingConeMap hm (hdisj 1) hA1.toHomeomorph hB1.toHomeomorph
        o₁ o₂ hdim₁ (continuous_radialCone hα1_cont) (fun _ _ ↦ rfl)]
    let f₀ := linkingConeMap (radialCone (Subtype.val ∘ hA0.toHomeomorph))
      (Subtype.val ∘ hB0.toHomeomorph)
      (continuous_radialCone (continuous_subtype_val.comp hA0.toHomeomorph.continuous))
      (continuous_subtype_val.comp hB0.toHomeomorph.continuous)
    let f₁ := linkingConeMap (radialCone (Subtype.val ∘ hA1.toHomeomorph))
      (Subtype.val ∘ hB1.toHomeomorph)
      (continuous_radialCone (continuous_subtype_val.comp hA1.toHomeomorph.continuous))
      (continuous_subtype_val.comp hB1.toHomeomorph.continuous)
    let H : f₀.Homotopy f₁ :=
      { toFun := fun q_pt ↦
          (radialCone (fun x ↦ HA (q_pt.1, x)) q_pt.2.1 -
            radialCone (fun y ↦ HB (q_pt.1, y)) q_pt.2.2,
            ‖q_pt.2.2‖ - max 1 ‖q_pt.2.1‖)
        continuous_toFun := Continuous.prodMk
          (((continuous_radialCone_uncurry HA.continuous).comp
              (Continuous.prodMk continuous_fst (continuous_fst.comp continuous_snd))).sub
            ((continuous_radialCone_uncurry HB.continuous).comp
              (Continuous.prodMk continuous_fst (continuous_snd.comp continuous_snd))))
          ((continuous_norm.comp (continuous_snd.comp continuous_snd)).sub
            (continuous_const.max (continuous_norm.comp (continuous_fst.comp continuous_snd))))
        map_zero_left := fun z ↦ by
          ext1 <;> simp [f₀, linkingConeMap_apply]
          congr 1
        map_one_left := fun z ↦ by
          ext1 <;> simp [f₁, linkingConeMap_apply]
          congr 1 }
    have hF₀_prop := isProperMap_radialCone_sub_homotopy HA.continuous HB.continuous
      fun t x y hEq ↦ Set.disjoint_left.mp (hdisj t) ⟨x, rfl⟩ ⟨y, hEq.symm⟩
    have hH_prop : IsProperMap H := by
      refine hF₀_prop.of_dist_le H.continuous (C := 1) fun ⟨t, u, v⟩ ↦ ?_
      rw [Prod.dist_eq]
      refine max_le ?_ ?_
      · change dist
          (radialCone (fun x ↦ HA (t, x)) u - radialCone (fun y ↦ HB (t, y)) v)
          (radialCone (fun x ↦ HA (t, x)) u - radialCone (fun y ↦ HB (t, y)) v) ≤ 1
        rw [dist_self]; exact zero_le_one
      · change |(‖v‖ - ‖u‖) - (‖v‖ - max 1 ‖u‖)| ≤ 1
        rw [show (‖v‖ - ‖u‖) - (‖v‖ - max 1 ‖u‖) = max 1 ‖u‖ - ‖u‖ by ring]
        exact abs_max_one_sub_self_le_one (norm_nonneg u)
    change (o₁.degree o₂ hdim₁ f₀ : ZMod 2) = (o₁.degree o₂ hdim₁ f₁ : ZMod 2)
    rw [o₁.degree_eq_of_homotopy o₂ hdim₁ hdim₂ H hH_prop]
  · rw [zmod2LinkingNumber_of_add_ne hm, zmod2LinkingNumber_of_add_ne hm]

/-- **Isotopy / homotopy invariance of `zmod2LinkingNumber`** across families of disjoint sphere
embeddings. -/
theorem zmod2LinkingNumber_eq_of_homotopy {p q m : ℕ}
    (HA : C(I × SphereModel p, EuclideanSpace ℝ (Fin m)))
    (HB : C(I × SphereModel q, EuclideanSpace ℝ (Fin m)))
    (hA : ∀ t : I, Topology.IsEmbedding fun x ↦ HA (t, x))
    (hB : ∀ t : I, Topology.IsEmbedding fun y ↦ HB (t, y))
    (hdisj : ∀ t : I, Disjoint (Set.range fun x ↦ HA (t, x)) (Set.range fun y ↦ HB (t, y))) :
    zmod2LinkingNumber p q (Set.range fun x ↦ HA (0, x)) (Set.range fun y ↦ HB (0, y)) =
      zmod2LinkingNumber p q (Set.range fun x ↦ HA (1, x)) (Set.range fun y ↦ HB (1, y)) :=
  zmod2LinkingNumber_eq_of_linkHomotopy HA HB (hA 0) (hB 0) (hA 1) (hB 1) hdisj

/-- **Disk-bounding vanishing**: if `α : SphereModel p ≃ₜ A` extends continuously to a map
`g : C(closedBall 0 1, ℝ^m)` whose image is disjoint from `B`, then
`zmod2LinkingNumber p q A B = 0`. -/
theorem zmod2LinkingNumber_eq_zero_of_disk_disjoint {p q m : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin m))}
    (α : SphereModel p ≃ₜ A)
    (g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1, EuclideanSpace ℝ (Fin m)))
    (hgα : ∀ x : SphereModel p, g ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = (α x).1)
    (hdisj : Disjoint (Set.range g) B) :
    zmod2LinkingNumber p q A B = 0 := by
  have hA_sub : A ⊆ Set.range g := fun a ha ↦
    ⟨⟨(α.symm ⟨a, ha⟩).1, Metric.sphere_subset_closedBall (α.symm ⟨a, ha⟩).2⟩, by
      rw [hgα (α.symm ⟨a, ha⟩), α.apply_symm_apply]⟩
  have hdisjAB : Disjoint A B := hdisj.mono_left hA_sub
  by_cases hcond : p + q + 1 = m ∧ IsSphereSubspace q B
  · rcases hcond with ⟨hm, hB⟩
    obtain ⟨eB⟩ := isSphereSubspace_iff.mp hB
    let β := eB.symm
    let Φ := radialDiskExtension g
    have hΦ_cont : Continuous Φ := continuous_radialDiskExtension g.continuous
    have hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone (Subtype.val ∘ α) u :=
      fun u hu ↦ radialDiskExtension_of_one_le_norm g hgα hu
    have hdim₁ := finrank_linkingSource hm
    have hdim₂ := finrank_linkingTarget m
    let o₁ := canonicalSourceOrientation hm
    let o₂ := canonicalTargetOrientation m
    rw [zmod2LinkingNumber_eq_degree_linkingConeMap hm hdisjAB α β o₁ o₂ hdim₁ hΦ_cont hΦ_ext]
    let F := linkingConeMap Φ (Subtype.val ∘ β) hΦ_cont (continuous_subtype_val.comp β.continuous)
    have hdisj_rng : Disjoint (Set.range (Subtype.val ∘ α)) (Set.range (Subtype.val ∘ β)) := by
      rwa [range_subtypeVal_comp_homeomorph α, range_subtypeVal_comp_homeomorph β]
    have hF_prop := isProperMap_linkingConeMap (continuous_subtype_val.comp α.continuous)
      (continuous_subtype_val.comp β.continuous) hΦ_cont hdisj_rng hΦ_ext
    have h0_notMem : ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∉ Set.range F := by
      rintro ⟨⟨u, v⟩, hEq⟩
      simp only [F, linkingConeMap_apply, Prod.mk.injEq] at hEq
      have hΦ_eq : Φ u = radialCone (Subtype.val ∘ β) v := sub_eq_zero.mp hEq.1
      have hv_eq : ‖v‖ = max 1 ‖u‖ := sub_eq_zero.mp hEq.2
      by_cases hu : ‖u‖ ≤ 1
      · have hv1 : ‖v‖ = 1 := by rw [hv_eq, max_eq_left hu]
        change radialDiskExtension g u = radialCone (Subtype.val ∘ β) v at hΦ_eq
        rw [radialDiskExtension_of_norm_le_one g hu,
          radialCone_apply_sphere (Subtype.val ∘ β) hv1] at hΦ_eq
        have hmemB : g ⟨u, mem_closedBall_zero_iff.mpr hu⟩ ∈ B := by
          rw [hΦ_eq]
          exact (β ⟨v, mem_sphere_zero_iff_norm.mpr hv1⟩).2
        exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ hmemB
      · push Not at hu
        have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
        have hv_norm : ‖v‖ = ‖u‖ := by rw [hv_eq, max_eq_right hu.le]
        have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm.symm ▸ norm_ne_zero_iff.mpr hu0)
        have heq_cone : ‖u‖ • (α ⟨‖u‖⁻¹ • u, norm_inv_smul_mem_sphereModel hu0⟩).1 =
            ‖u‖ • (β ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphereModel hv0⟩).1 := by
          have h0 := hΦ_eq
          rw [hΦ_ext u hu.le, radialCone_of_ne_zero _ hu0, radialCone_of_ne_zero _ hv0] at h0
          exact h0.trans (congrArg (· • (β ⟨‖v‖⁻¹ • v, norm_inv_smul_mem_sphereModel hv0⟩).1)
            hv_norm)
        have hpt := smul_right_injective (EuclideanSpace ℝ (Fin m)) (norm_ne_zero_iff.mpr hu0)
          heq_cone
        exact Set.disjoint_left.mp hdisjAB (hpt ▸ (α _).2) (β _).2
    change (o₁.degree o₂ hdim₁ F : ZMod 2) = 0
    rw [← o₁.localDegree_eq_degree o₂ hdim₁ hdim₂ hF_prop (0, 0),
      o₁.localDegree_eq_zero_of_notMem_range o₂ hdim₁ hdim₂ F h0_notMem, Int.cast_zero]
  · rw [zmod2LinkingNumber_def, dite_eq_right (fun h ↦ hcond ⟨h.1, h.2.2.2⟩)]

/-- **Convex-separation vanishing**: if `convexHull ℝ A` is disjoint from `B`, then
`zmod2LinkingNumber p q A B = 0`. -/
theorem zmod2LinkingNumber_eq_zero_of_disjoint_convexHull {p q m : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin m))}
    (hdisj : Disjoint (convexHull ℝ A) B) :
    zmod2LinkingNumber p q A B = 0 := by
  by_cases hA : IsSphereSubspace p A
  · obtain ⟨eA⟩ := isSphereSubspace_iff.mp hA
    let α := eA.symm
    obtain ⟨a₀, ha₀A⟩ := hA.nonempty
    have ha₀C : a₀ ∈ convexHull ℝ A := subset_convexHull ℝ A ha₀A
    let g : C(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (p + 1))) 1,
        EuclideanSpace ℝ (Fin m)) :=
      { toFun := fun u ↦ a₀ + radialCone (fun x ↦ (α x).1 - a₀) u.1
        continuous_toFun := continuous_const.add
          ((continuous_radialCone
            ((continuous_subtype_val.comp α.continuous).sub continuous_const)).comp
            continuous_subtype_val) }
    have hgα : ∀ x : SphereModel p, g ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = (α x).1 := by
      intro x; change a₀ + radialCone (fun y ↦ (α y).1 - a₀) x.1 = (α x).1
      rw [radialCone_coe_sphere, add_sub_cancel]
    have hrange_sub : Set.range g ⊆ convexHull ℝ A := by
      rintro _ ⟨u, rfl⟩
      change a₀ + radialCone (fun x ↦ (α x).1 - a₀) u.1 ∈ convexHull ℝ A
      by_cases hu0 : u.1 = 0
      · simp [hu0, ha₀C]
      · rw [radialCone_of_ne_zero _ hu0,
          show a₀ + ‖u.1‖ • ((α ⟨‖u.1‖⁻¹ • u.1, norm_inv_smul_mem_sphereModel hu0⟩).1 - a₀) =
            (1 - ‖u.1‖) • a₀ +
              ‖u.1‖ • (α ⟨‖u.1‖⁻¹ • u.1, norm_inv_smul_mem_sphereModel hu0⟩).1 by module]
        exact (convex_convexHull ℝ A) ha₀C (subset_convexHull ℝ A (α _).2)
          (sub_nonneg.mpr (mem_closedBall_zero_iff.mp u.2)) (norm_nonneg u.1) (by ring)
    exact zmod2LinkingNumber_eq_zero_of_disk_disjoint α g hgα (hdisj.mono_left hrange_sub)
  · rw [zmod2LinkingNumber_def, dite_eq_right (fun h ↦ hA h.2.2.1)]

end ZMod2LinkingNumber

/-! ### 2. Transversal disk-sphere intersection parity -/

section TransversalParity

/-- **Transversal disk-sphere intersection parity**: if `linkingConeMap Φ (Subtype.val ∘ β)` is a
local homeomorphism at every point of its `(0, 0)`-fiber `S₀`, then `S₀` is finite and
`zmod2LinkingNumber p q A B = (S₀.ncard : ZMod 2)`. -/
theorem zmod2LinkingNumber_eq_ncard_of_isLocalHomeomorph {p q m : ℕ} (hm : p + q + 1 = m)
    {A B : Set (EuclideanSpace ℝ (Fin m))} (hdisj : Disjoint A B)
    (α : SphereModel p ≃ₜ A) (β : SphereModel q ≃ₜ B)
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ)
    (hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone (Subtype.val ∘ α) u)
    (hloc : IsLocalHomeomorphOn
      (linkingConeMap Φ (Subtype.val ∘ β) hΦ (continuous_subtype_val.comp β.continuous))
      (linkingConeMap Φ (Subtype.val ∘ β) hΦ (continuous_subtype_val.comp β.continuous) ⁻¹'
        {(0, 0)})) :
    zmod2LinkingNumber p q A B =
      ((linkingConeMap Φ (Subtype.val ∘ β) hΦ (continuous_subtype_val.comp β.continuous) ⁻¹'
        {(0, 0)}).ncard : ZMod 2) := by
  let F := linkingConeMap Φ (Subtype.val ∘ β) hΦ (continuous_subtype_val.comp β.continuous)
  set S₀ := F ⁻¹' {(0, 0)}
  have hdisj_rng : Disjoint (Set.range (Subtype.val ∘ α)) (Set.range (Subtype.val ∘ β)) := by
    rwa [range_subtypeVal_comp_homeomorph α, range_subtypeVal_comp_homeomorph β]
  have hF_prop := isProperMap_linkingConeMap (continuous_subtype_val.comp α.continuous)
    (continuous_subtype_val.comp β.continuous) hΦ hdisj_rng hΦ_ext
  have himg_fin : (F '' S₀).Finite :=
    (Set.finite_singleton ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ))).subset
      (Set.image_preimage_subset F {(0, 0)})
  have hS₀_fin : S₀.Finite :=
    (hF_prop.isCompact_preimage isCompact_singleton).finite
      (hloc.isDiscrete_of_image himg_fin.isDiscrete)
  have hdim₁ := finrank_linkingSource hm
  have hdim₂ := finrank_linkingTarget m
  let o₁ := canonicalSourceOrientation hm
  let o₂ := canonicalTargetOrientation m
  rw [zmod2LinkingNumber_eq_degree_linkingConeMap hm hdisj α β o₁ o₂ hdim₁ hΦ hΦ_ext]
  change (o₁.degree o₂ hdim₁ F : ZMod 2) = (S₀.ncard : ZMod 2)
  rw [o₁.degree_eq_sum_localIndex o₂ hdim₁ hdim₂ hF_prop hS₀_fin, Int.cast_sum]
  have hterm : ∀ z ∈ hS₀_fin.toFinset, (o₁.localIndex o₂ F z : ZMod 2) = 1 := fun z hz ↦
    intCast_zmod2_eq_one_of_eq_one_or_neg_one
      (o₁.localIndex_eq_one_or_eq_neg_one_of_isLocalHomeomorphOn o₂ hdim₂ hloc
        (hS₀_fin.mem_toFinset.mp hz))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card S₀ hS₀_fin]

/-- **Affine-transverse intersection parity**: if every interior intersection point `(u₀, v₀)` in
the `(0, 0)`-fiber of `linkingConeMap Φ (Subtype.val ∘ β)` admits local affine charts `A_aff` and
`(χ, B_aff)` whose linear parts span `ℝ^m`, then `zmod2LinkingNumber p q A B` equals the mod-`2`
cardinality of the `(0, 0)`-fiber. -/
theorem zmod2LinkingNumber_eq_ncard_of_affine_transverse {p q m : ℕ} (hm : p + q + 1 = m)
    {A B : Set (EuclideanSpace ℝ (Fin m))} (hdisj : Disjoint A B)
    (α : SphereModel p ≃ₜ A) (β : SphereModel q ≃ₜ B)
    {Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin m)}
    (hΦ : Continuous Φ)
    (hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone (Subtype.val ∘ α) u)
    (haff : ∀ u₀ : EuclideanSpace ℝ (Fin (p + 1)), ∀ v₀ : SphereModel q,
      ‖u₀‖ < 1 → Φ u₀ = (β v₀).1 →
      ∃ (A_aff : EuclideanSpace ℝ (Fin (p + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
        (U_chart : Set (EuclideanSpace ℝ (Fin q))) (V_sphere : Set (SphereModel q))
        (χ : U_chart ≃ₜ V_sphere)
        (B_aff : EuclideanSpace ℝ (Fin q) →ᵃ[ℝ] EuclideanSpace ℝ (Fin m)),
        Φ =ᶠ[𝓝 u₀] A_aff ∧ IsOpen U_chart ∧ IsOpen V_sphere ∧ v₀ ∈ V_sphere ∧
        (∀ w : U_chart, (β (χ w).1).1 = B_aff w.1) ∧
        LinearMap.range A_aff.linear ⊔ LinearMap.range B_aff.linear = ⊤) :
    zmod2LinkingNumber p q A B =
      ((linkingConeMap Φ (Subtype.val ∘ β) hΦ (continuous_subtype_val.comp β.continuous) ⁻¹'
        {(0, 0)}).ncard : ZMod 2) := by
  refine zmod2LinkingNumber_eq_ncard_of_isLocalHomeomorph hm hdisj α β hΦ hΦ_ext ?_
  intro ⟨u₀, v₀⟩ hz
  have hdisj_rng : Disjoint (Set.range (Subtype.val ∘ α)) (Set.range (Subtype.val ∘ β)) := by
    rwa [range_subtypeVal_comp_homeomorph α, range_subtypeVal_comp_homeomorph β]
  rcases (Set.ext_iff.mp
    (linkingConeMap_preimage_zero hΦ (continuous_subtype_val.comp β.continuous) hdisj_rng hΦ_ext)
    (u₀, v₀)).mp hz with ⟨hv₀, hu₀, hEq⟩
  obtain ⟨A_aff, U_chart, V_sphere, χ, B_aff, hΦ_aff, hU, hV, hx₀, hβ_aff, htrans⟩ :=
    haff u₀ ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀⟩ hu₀ hEq
  exact isLocalHomeomorphOn_linkingConeMap_of_affine hm hΦ
    (continuous_subtype_val.comp β.continuous) hu₀ hv₀ A_aff hΦ_aff hU hV hx₀ χ B_aff
    hβ_aff htrans (u₀, v₀) rfl

end TransversalParity

/-! ### 3. Concrete linked (`lk₂ = 1`) and separated (`lk₂ = 0`) sphere pairs in `ℝ^{p+q+1}` -/

section ConcreteWitnesses

private def embedFirst (p q : ℕ) :
    EuclideanSpace ℝ (Fin (p + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (p + q + 1)) where
  toLinearMap :=
    { toFun := fun u ↦ WithLp.toLp 2 fun k : Fin (p + q + 1) ↦
        if hk : (k : ℕ) < p + 1 then u.ofLp ⟨k, hk⟩ else 0
      map_add' := fun u₁ u₂ ↦ by
        ext k; change (if hk : (k : ℕ) < p + 1 then (u₁ + u₂).ofLp ⟨k, hk⟩ else 0) =
          (if hk : (k : ℕ) < p + 1 then u₁.ofLp ⟨k, hk⟩ else 0) +
          (if hk : (k : ℕ) < p + 1 then u₂.ofLp ⟨k, hk⟩ else 0)
        by_cases hk : (k : ℕ) < p + 1 <;> simp [hk]
      map_smul' := fun c u ↦ by
        ext k; change (if hk : (k : ℕ) < p + 1 then (c • u).ofLp ⟨k, hk⟩ else 0) =
          c * (if hk : (k : ℕ) < p + 1 then u.ofLp ⟨k, hk⟩ else 0)
        by_cases hk : (k : ℕ) < p + 1 <;> simp [hk] }
  norm_map' u := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    let emb : Fin (p + 1) ↪ Fin (p + q + 1) :=
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    have heq : (Finset.univ : Finset (Fin (p + q + 1))) =
        Finset.map emb Finset.univ ∪
        Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬(k : ℕ) < p + 1) := by
      ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, emb,
        Function.Embedding.coeFn_mk, Finset.mem_filter, true_and, true_iff]
      exact if hk : (k : ℕ) < p + 1 then Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩ else Or.inr hk
    have hdisj : Disjoint (Finset.map emb Finset.univ)
        (Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬(k : ℕ) < p + 1)) := by
      rw [Finset.disjoint_left]; rintro k hk1 hk2
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hk1
      exact (Finset.mem_filter.mp hk2).2 i.isLt
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (p + q + 1) ↦ ¬(k : ℕ) < p + 1),
        ‖(if hk : (k : ℕ) < p + 1 then u.ofLp ⟨k, hk⟩ else 0 : ℝ)‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    change ∑ k : Fin (p + q + 1),
        ‖(if hk : (k : ℕ) < p + 1 then u.ofLp ⟨k, hk⟩ else 0 : ℝ)‖ ^ 2 =
      ∑ i : Fin (p + 1), ‖u.ofLp i‖ ^ 2
    rw [heq, Finset.sum_union hdisj, Finset.sum_map, hzero, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [emb, i.isLt]

private lemma supNorm_ofLp_pos {q : ℕ} (y : SphereModel q) : 0 < ‖y.1.ofLp‖ :=
  norm_pos_iff.mpr fun h0 ↦ (zero_ne_one' ℝ) <| by
    have hy0 : y.1 = 0 := by ext j; exact congr_fun h0 j
    simpa [hy0] using mem_sphere_zero_iff_norm.mp y.2

private def linkedSphereMapB (p q : ℕ) (y : SphereModel q) :
    EuclideanSpace ℝ (Fin (p + q + 1)) :=
  let c : Fin (q + 1) → ℝ := ‖y.1.ofLp‖⁻¹ • y.1.ofLp
  WithLp.toLp 2 fun k : Fin (p + q + 1) ↦
    if (k : ℕ) = 0 then 1 - c (Fin.last q)
    else if hkq : p + 1 ≤ (k : ℕ) then c ⟨(k : ℕ) - (p + 1), by omega⟩ else 0

private lemma isEmbedding_linkedSphereMapB (p q : ℕ) :
    Topology.IsEmbedding (linkedSphereMapB p q) := by
  have hof : Continuous (fun y : SphereModel q ↦ y.1.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hc : Continuous (fun y : SphereModel q ↦ (‖y.1.ofLp‖⁻¹ • y.1.ofLp : Fin (q + 1) → ℝ)) :=
    (Continuous.inv₀ (continuous_norm.comp hof) fun y ↦ (supNorm_ofLp_pos y).ne').smul hof
  have hcont : Continuous (linkedSphereMapB p q) :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦ by
      dsimp only [linkedSphereMapB]
      split_ifs with hk0 hkq
      · exact continuous_const.sub ((continuous_apply (Fin.last q)).comp hc)
      · exact (continuous_apply ⟨(k : ℕ) - (p + 1), by omega⟩).comp hc
      · exact continuous_const
  have hinj : Function.Injective (linkedSphereMapB p q) := fun y₁ y₂ hEq ↦ by
    have hc_eq : (‖y₁.1.ofLp‖⁻¹ • y₁.1.ofLp : Fin (q + 1) → ℝ) = ‖y₂.1.ofLp‖⁻¹ • y₂.1.ofLp := by
      ext j
      by_cases hj : (j : ℕ) < q
      · let k : Fin (p + q + 1) := ⟨p + 1 + j, by omega⟩
        have hk := congr_fun (congrArg WithLp.ofLp hEq) k
        have hk0 : (k : ℕ) ≠ 0 := by dsimp [k]; omega
        have hkq : p + 1 ≤ (k : ℕ) := by dsimp [k]; omega
        simp only [linkedSphereMapB, WithLp.ofLp_toLp, hk0, hkq, ↓reduceIte, ↓reduceDIte] at hk
        have hidx : (⟨(k : ℕ) - (p + 1), by omega⟩ : Fin (q + 1)) = j := by
          apply Fin.ext; dsimp [k]; omega
        rwa [hidx] at hk
      · rw [show j = Fin.last q by apply Fin.ext; simp [Fin.last]; omega]
        have h0 := congr_fun (congrArg WithLp.ofLp hEq) (⟨0, by omega⟩ : Fin (p + q + 1))
        simp only [linkedSphereMapB, WithLp.ofLp_toLp, ↓reduceIte] at h0; linarith
    have hsmul : ‖y₁.1.ofLp‖⁻¹ • y₁.1 = ‖y₂.1.ofLp‖⁻¹ • y₂.1 := congrArg (WithLp.toLp 2) hc_eq
    have hnorm := congrArg norm hsmul
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      mem_sphere_zero_iff_norm.mp y₁.2, mem_sphere_zero_iff_norm.mp y₂.2, mul_one, mul_one] at hnorm
    exact Subtype.ext <|
      (smul_inv_smul₀ (supNorm_ofLp_pos y₁).ne' y₁.1).symm.trans
        (by rw [hsmul, inv_injective hnorm, smul_inv_smul₀ (supNorm_ofLp_pos y₂).ne'])
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- Standard linked `p`-sphere `A = embedFirst p q '' SphereModel p` in `ℝ^{p+q+1}`. -/
def standardLinkedSphereA (p q : ℕ) : Set (EuclideanSpace ℝ (Fin (p + q + 1))) :=
  Set.range (fun x : SphereModel p ↦ embedFirst p q x.1)

/-- Standard linked `q`-sphere `B = Set.range (linkedSphereMapB p q)` in `ℝ^{p+q+1}`. -/
def standardLinkedSphereB (p q : ℕ) : Set (EuclideanSpace ℝ (Fin (p + q + 1))) :=
  Set.range (linkedSphereMapB p q)

/-- `standardLinkedSphereA p q` is a `p`-sphere subspace of `ℝ^{p+q+1}`. -/
theorem isSphereSubspace_standardLinkedSphereA (p q : ℕ) :
    IsSphereSubspace p (standardLinkedSphereA p q) := by
  rw [show standardLinkedSphereA p q = embedFirst p q '' SphereModel p by
    ext z; simp [standardLinkedSphereA]]
  exact (embedFirst p q).isometry.isEmbedding.isSphereSubspace_image
    (isSphereSubspace_sphereModel p)

/-- `standardLinkedSphereB p q` is a `q`-sphere subspace of `ℝ^{p+q+1}`. -/
theorem isSphereSubspace_standardLinkedSphereB (p q : ℕ) :
    IsSphereSubspace q (standardLinkedSphereB p q) :=
  isSphereSubspace_iff.mpr ⟨(isEmbedding_linkedSphereMapB p q).toHomeomorph.symm⟩

private lemma linkedSphereMapB_inter_embedFirst (p q : ℕ)
    {u : EuclideanSpace ℝ (Fin (p + 1))} {y : SphereModel q}
    (hEq : embedFirst p q u = linkedSphereMapB p q y) :
    (u = 0 ∧ y.1 = WithLp.toLp 2 fun j : Fin (q + 1) ↦ if j = Fin.last q then 1 else 0) ∨
      u.ofLp ⟨0, by omega⟩ = 2 := by
  have hpos := supNorm_ofLp_pos y
  have htail : ∀ j : Fin q, y.1.ofLp j.castSucc = 0 := fun j ↦ by
    let k : Fin (p + q + 1) := ⟨p + 1 + j, by omega⟩
    have hk := congr_fun (congrArg WithLp.ofLp hEq) k
    have hk_lt : ¬((k : ℕ) < p + 1) := by dsimp [k]; omega
    have hk0 : (k : ℕ) ≠ 0 := by dsimp [k]; omega
    have hkq : p + 1 ≤ (k : ℕ) := by dsimp [k]; omega
    simp only [embedFirst, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      linkedSphereMapB, WithLp.ofLp_toLp, hk_lt, hk0, hkq, ↓reduceIte, ↓reduceDIte,
      Pi.smul_apply, smul_eq_mul] at hk
    have hidx : (⟨(k : ℕ) - (p + 1), by omega⟩ : Fin (q + 1)) = j.castSucc := by
      apply Fin.ext; dsimp [k]; omega
    rw [hidx] at hk
    exact (mul_eq_zero.mp hk.symm).resolve_left (inv_ne_zero hpos.ne')
  have hy_sq : ‖y.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun i _ ↦ by simp [htail i], zero_add, Real.norm_eq_abs, sq_abs] at hy_sq
  have hsup : ‖y.1.ofLp‖ = 1 := le_antisymm
    (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun j ↦ by
      by_cases hj : j = Fin.last q
      · rw [hj, Real.norm_eq_abs]; rcases sq_eq_one_iff.mp hy_sq with h1 | h1 <;> simp [h1]
      · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hj; simp [htail i])
    (by
      have hle := norm_le_pi_norm y.1.ofLp (Fin.last q)
      rcases sq_eq_one_iff.mp hy_sq with h1 | h1 <;> simpa [h1] using hle)
  have h0 := congr_fun (congrArg WithLp.ofLp hEq) (⟨0, by omega⟩ : Fin (p + q + 1))
  have h0_lt : ((⟨0, by omega⟩ : Fin (p + q + 1)) : ℕ) < p + 1 := by simp
  simp only [embedFirst, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    linkedSphereMapB, WithLp.ofLp_toLp, h0_lt, ↓reduceIte, ↓reduceDIte, Pi.smul_apply, hsup,
    inv_one, one_smul] at h0
  rcases sq_eq_one_iff.mp hy_sq with hy1 | hy_neg1
  · refine Or.inl ⟨?_, ?_⟩
    · ext i
      by_cases hi0 : (i : ℕ) = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, h0, hy1, sub_self]; rfl
      · let k : Fin (p + q + 1) := ⟨i, by omega⟩
        have hk := congr_fun (congrArg WithLp.ofLp hEq) k
        have hk_lt : (k : ℕ) < p + 1 := i.isLt
        have hk_ge : ¬(p + 1 ≤ (k : ℕ)) := by dsimp [k]; omega
        simp only [embedFirst, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          linkedSphereMapB, WithLp.ofLp_toLp, hk_lt, show (k : ℕ) ≠ 0 from hi0, hk_ge,
          ↓reduceIte, ↓reduceDIte] at hk
        exact hk
    · ext j
      by_cases hj : j = Fin.last q
      · subst hj; simp [hy1]
      · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
        simp [Fin.castSucc_ne_last, htail i]
  · right; linarith

/-- `standardLinkedSphereA p q` and `standardLinkedSphereB p q` are disjoint. -/
theorem disjoint_standardLinkedSphere (p q : ℕ) :
    Disjoint (standardLinkedSphereA p q) (standardLinkedSphereB p q) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨y, hEq⟩
  rcases linkedSphereMapB_inter_embedFirst p q hEq.symm with ⟨hu0, -⟩ | hu2
  · have := mem_sphere_zero_iff_norm.mp u.2; rw [hu0, norm_zero] at this; exact zero_ne_one this
  · have hle : |u.1.ofLp ⟨0, by omega⟩| ≤ ‖u.1‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le u.1 ⟨0, by omega⟩
    rw [mem_sphere_zero_iff_norm.mp u.2, hu2] at hle; norm_num at hle

/-- **Positive witness (`lk₂ = 1`)**: for every `p, q : ℕ`, the standard linked `p`- and
`q`-spheres in `ℝ^{p+q+1}` have mod-`2` linking number `1`. -/
@[simp, grind =]
theorem zmod2LinkingNumber_standardLinkedSphere (p q : ℕ) :
    zmod2LinkingNumber p q (standardLinkedSphereA p q) (standardLinkedSphereB p q) = 1 := by
  have hgA_emb : Topology.IsEmbedding (fun x : SphereModel p ↦ embedFirst p q x.1) :=
    (embedFirst p q).isometry.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  let α : SphereModel p ≃ₜ standardLinkedSphereA p q := hgA_emb.toHomeomorph
  let β : SphereModel q ≃ₜ standardLinkedSphereB p q :=
    (isEmbedding_linkedSphereMapB p q).toHomeomorph
  let Φ : EuclideanSpace ℝ (Fin (p + 1)) → EuclideanSpace ℝ (Fin (p + q + 1)) := embedFirst p q
  have hΦ_cont : Continuous Φ := (embedFirst p q).continuous
  have hΦ_ext : ∀ u, 1 ≤ ‖u‖ → Φ u = radialCone (Subtype.val ∘ α) u := fun u hu ↦ by
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; linarith
    rw [radialCone_of_ne_zero _ hu0]
    change embedFirst p q u = ‖u‖ • embedFirst p q (‖u‖⁻¹ • u)
    rw [map_smul, smul_inv_smul₀ (norm_ne_zero_iff.mpr hu0)]
  let v_north : EuclideanSpace ℝ (Fin (q + 1)) :=
    WithLp.toLp 2 fun j : Fin (q + 1) ↦ if j = Fin.last q then 1 else 0
  have hv_north_norm : ‖v_north‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (Fin.last q)]
      · simp [v_north]
      · intro j _ hj; simp [v_north, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hdisj_rng : Disjoint (Set.range (Subtype.val ∘ α)) (Set.range (Subtype.val ∘ β)) := by
    rw [range_subtypeVal_comp_homeomorph α, range_subtypeVal_comp_homeomorph β]
    exact disjoint_standardLinkedSphere p q
  have hfiber : linkingConeMap Φ (Subtype.val ∘ β) hΦ_cont
      (continuous_subtype_val.comp β.continuous) ⁻¹' {(0, 0)} = {(0, v_north)} := by
    rw [linkingConeMap_preimage_zero hΦ_cont (continuous_subtype_val.comp β.continuous)
      hdisj_rng hΦ_ext]
    ext ⟨u, v⟩; simp only [mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun ⟨hv1, hu_lt, hEq⟩ ↦ ?_, ?_⟩
    · rcases linkedSphereMapB_inter_embedFirst p q (y := ⟨v, mem_sphere_zero_iff_norm.mpr hv1⟩)
        hEq with ⟨rfl, hv_eq⟩ | hu2
      · exact ⟨rfl, hv_eq⟩
      · exfalso
        have hle : |u.ofLp ⟨0, by omega⟩| ≤ ‖u‖ := by
          rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le u ⟨0, by omega⟩
        have hlt := lt_of_le_of_lt hle hu_lt
        rw [hu2] at hlt; norm_num at hlt
    · rintro ⟨rfl, rfl⟩
      have hsup : ‖v_north.ofLp‖ = 1 := le_antisymm
        (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun j ↦ by
          dsimp [v_north]; split_ifs <;> norm_num)
        (by simpa [v_north] using norm_le_pi_norm v_north.ofLp (Fin.last q))
      refine ⟨hv_north_norm, by simp, ?_⟩
      change embedFirst p q 0 =
        linkedSphereMapB p q ⟨v_north, mem_sphere_zero_iff_norm.mpr hv_north_norm⟩
      rw [map_zero]; ext k
      simp only [PiLp.zero_apply, linkedSphereMapB, WithLp.ofLp_toLp, Pi.smul_apply, hsup,
        inv_one, one_smul, v_north]
      split_ifs with hk0 hkq hlast
      · ring
      · exfalso; have := congrArg Fin.val hlast; simp [Fin.last] at this; omega
      · rfl
      · rfl
  let U_chart : Set (EuclideanSpace ℝ (Fin q)) := {w | ‖w.ofLp‖ < 1}
  have hU_open : IsOpen U_chart :=
    isOpen_lt (continuous_norm.comp (PiLp.continuous_ofLp 2 _)) continuous_const
  let V_sphere : Set (SphereModel q) :=
    {y | 0 < y.1.ofLp (Fin.last q) ∧ ∀ i : Fin q, |y.1.ofLp i.castSucc| < y.1.ofLp (Fin.last q)}
  have hV_open : IsOpen V_sphere := by
    have hy_of : Continuous (fun y : SphereModel q ↦ y.1.ofLp) :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
    have hopen1 : IsOpen {y : SphereModel q | 0 < y.1.ofLp (Fin.last q)} :=
      isOpen_lt (continuous_const (y := (0 : ℝ))) ((continuous_apply (Fin.last q)).comp hy_of)
    have hopen2 : IsOpen
        {y : SphereModel q | ∀ i : Fin q, |y.1.ofLp i.castSucc| < y.1.ofLp (Fin.last q)} := by
      rw [show {y : SphereModel q | ∀ i : Fin q, |y.1.ofLp i.castSucc| < y.1.ofLp (Fin.last q)} =
        ⋂ i : Fin q, {y : SphereModel q | |y.1.ofLp i.castSucc| < y.1.ofLp (Fin.last q)} by
        ext y; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt
        (continuous_abs.comp ((continuous_apply i.castSucc).comp hy_of))
        ((continuous_apply (Fin.last q)).comp hy_of)
    exact hopen1.inter hopen2
  let liftVec (w : EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin (q + 1)) :=
    WithLp.toLp 2 fun j : Fin (q + 1) ↦ if hj : (j : ℕ) < q then w.ofLp ⟨j, hj⟩ else 1
  have hlift_ne : ∀ w, liftVec w ≠ 0 := fun w h0 ↦ by
    have := congr_fun (congrArg WithLp.ofLp h0) (Fin.last q); simp [liftVec] at this
  have hlift_cont : Continuous liftVec :=
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦ by
      dsimp only; split_ifs with hj
      · exact (continuous_apply (⟨j, hj⟩ : Fin q)).comp (PiLp.continuous_ofLp 2 _)
      · exact continuous_const (y := (1 : ℝ))
  let χ : U_chart ≃ₜ V_sphere :=
    { toFun := fun w ↦
        ⟨(⟨‖liftVec w.1‖⁻¹ • liftVec w.1, norm_inv_smul_mem_sphereModel (hlift_ne w.1)⟩ :
          SphereModel q), by
          have hv_pos : 0 < ‖liftVec w.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hlift_ne w.1))
          refine ⟨by simp [liftVec, hv_pos], fun i ↦ ?_⟩
          have h1 : (‖liftVec w.1‖⁻¹ • liftVec w.1).ofLp i.castSucc =
              ‖liftVec w.1‖⁻¹ * w.1.ofLp i := by simp [liftVec]
          have h2 : (‖liftVec w.1‖⁻¹ • liftVec w.1).ofLp (Fin.last q) = ‖liftVec w.1‖⁻¹ := by
            simp [liftVec]
          rw [h1, h2, abs_mul, abs_of_pos hv_pos]
          exact (mul_lt_iff_lt_one_right hv_pos).mpr
            (lt_of_le_of_lt (norm_le_pi_norm w.1.ofLp i) w.2)⟩
      invFun := fun y ↦
        ⟨WithLp.toLp 2 fun i : Fin q ↦ (y.1.1.ofLp (Fin.last q))⁻¹ * y.1.1.ofLp i.castSucc, by
          change ‖(fun i : Fin q ↦ (y.1.1.ofLp (Fin.last q))⁻¹ * y.1.1.ofLp i.castSucc)‖ < 1
          rw [pi_norm_lt_iff zero_lt_one]
          intro i
          rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos y.2.1, inv_mul_lt_iff₀ y.2.1, mul_one]
          exact y.2.2 i⟩
      left_inv := fun w ↦ by
        have hne : ‖liftVec w.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hlift_ne w.1)
        apply Subtype.ext; ext i
        have hl : (‖liftVec w.1‖⁻¹ • liftVec w.1).ofLp (Fin.last q) = ‖liftVec w.1‖⁻¹ := by
          simp [liftVec]
        have hc : (‖liftVec w.1‖⁻¹ • liftVec w.1).ofLp i.castSucc =
            ‖liftVec w.1‖⁻¹ * w.1.ofLp i := by simp [liftVec]
        dsimp only [WithLp.ofLp_toLp]
        rw [hl, hc, inv_inv, mul_inv_cancel_left₀ hne]
      right_inv := fun y ↦ by
        have hlast_pos : 0 < y.1.1.ofLp (Fin.last q) := y.2.1
        set u_proj : EuclideanSpace ℝ (Fin q) :=
          WithLp.toLp 2 fun i : Fin q ↦ (y.1.1.ofLp (Fin.last q))⁻¹ * y.1.1.ofLp i.castSucc
        have hlift_eq : liftVec u_proj = (y.1.1.ofLp (Fin.last q))⁻¹ • y.1.1 := by
          ext j
          by_cases hj : (j : ℕ) < q
          · simp [liftVec, u_proj, hj]
          · have hj_last : j = Fin.last q := by apply Fin.ext; simp [Fin.last]; omega
            rw [hj_last]; simp [liftVec, inv_mul_cancel₀ hlast_pos.ne']
        apply Subtype.ext; apply Subtype.ext; dsimp only
        rw [hlift_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlast_pos.le),
          mem_sphere_zero_iff_norm.mp y.1.2, mul_one, inv_inv, smul_inv_smul₀ hlast_pos.ne']
      continuous_toFun := by
        have hcont_l : Continuous (fun w : U_chart ↦ liftVec w.1) :=
          hlift_cont.comp continuous_subtype_val
        exact Continuous.subtype_mk (Continuous.subtype_mk
          ((Continuous.inv₀ (continuous_norm.comp hcont_l)
            fun w ↦ norm_ne_zero_iff.mpr (hlift_ne w.1)).smul hcont_l) _) _
      continuous_invFun := by
        have hy_of : Continuous (fun y : V_sphere ↦ y.1.1.ofLp) :=
          (PiLp.continuous_ofLp 2 _).comp (continuous_subtype_val.comp continuous_subtype_val)
        refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
        exact continuous_pi fun (i : Fin q) ↦
          (Continuous.inv₀ ((continuous_apply (Fin.last q)).comp hy_of)
            fun y ↦ y.2.1.ne').mul ((continuous_apply i.castSucc).comp hy_of) }
  let B_lin : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin (p + q + 1)) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun k : Fin (p + q + 1) ↦
        if hkq : p + 1 ≤ (k : ℕ) then w.ofLp ⟨(k : ℕ) - (p + 1), by omega⟩ else 0
      map_add' := fun w₁ w₂ ↦ by
        ext k; simp only [PiLp.add_apply]
        by_cases hkq : p + 1 ≤ (k : ℕ) <;> simp [hkq]
      map_smul' := fun c w ↦ by
        ext k; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        by_cases hkq : p + 1 ≤ (k : ℕ) <;> simp [hkq] }
  have hβ_aff : ∀ w : U_chart, (β (χ w).1).1 = B_lin.toAffineMap w.1 := fun w ↦ by
    change linkedSphereMapB p q (χ w).1 = B_lin w.1
    have hne_l : ‖liftVec w.1‖ ≠ 0 := norm_ne_zero_iff.mpr (hlift_ne w.1)
    have hpos : 0 < ‖liftVec w.1‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hlift_ne w.1))
    have hχ_coe : (χ w).1.1 = ‖liftVec w.1‖⁻¹ • liftVec w.1 := rfl
    have hsup : ‖(χ w).1.1.ofLp‖ = ‖liftVec w.1‖⁻¹ := le_antisymm
      (pi_norm_le_iff_of_nonneg hpos.le |>.mpr fun j ↦ by
        rw [hχ_coe]
        by_cases hj : (j : ℕ) < q
        · have hj_val : (‖liftVec w.1‖⁻¹ • liftVec w.1).ofLp j =
              ‖liftVec w.1‖⁻¹ * w.1.ofLp ⟨j, hj⟩ := by simp [liftVec, hj]
          rw [hj_val, Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
          exact mul_le_of_le_one_right hpos.le
            (le_of_lt (lt_of_le_of_lt (norm_le_pi_norm w.1.ofLp ⟨j, hj⟩) w.2))
        · have hj_last : j = Fin.last q := by apply Fin.ext; simp [Fin.last]; omega
          rw [hj_last]; simp [liftVec])
      (by
        have hle := norm_le_pi_norm (χ w).1.1.ofLp (Fin.last q)
        rw [Real.norm_eq_abs] at hle
        have hlast_eq : |(χ w).1.1.ofLp (Fin.last q)| = ‖liftVec w.1‖⁻¹ := by
          rw [hχ_coe]; simp [liftVec, abs_of_pos hpos]
        rwa [hlast_eq] at hle)
    ext k
    change (linkedSphereMapB p q (χ w).1).ofLp k = (B_lin w.1).ofLp k
    dsimp only [linkedSphereMapB, B_lin, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    rw [hsup, inv_inv]
    by_cases hk0 : (k : ℕ) = 0
    · simp only [hk0, show ¬(p + 1 ≤ 0) by omega, ↓reduceIte, ↓reduceDIte, Pi.smul_apply,
        hχ_coe, PiLp.smul_apply, smul_eq_mul]
      have hlast1 : (liftVec w.1).ofLp (Fin.last q) = 1 := by simp [liftVec]
      rw [hlast1, mul_one, mul_inv_cancel₀ hne_l, sub_self]
    · simp only [hk0, ↓reduceIte]
      split_ifs with hkq
      · simp only [Pi.smul_apply, hχ_coe, PiLp.smul_apply, smul_eq_mul]
        have hlt : (k : ℕ) - (p + 1) < q := by omega
        have hj_eq : (liftVec w.1).ofLp ⟨(k : ℕ) - (p + 1), by omega⟩ =
            w.1.ofLp ⟨(k : ℕ) - (p + 1), hlt⟩ := by simp [liftVec, hlt]
        rw [hj_eq, mul_inv_cancel_left₀ hne_l]
      · rfl
  have htrans : LinearMap.range (embedFirst p q).toLinearMap.toAffineMap.linear ⊔
      LinearMap.range B_lin.toAffineMap.linear = ⊤ := by
    rw [eq_top_iff]; intro z _
    let u_part : EuclideanSpace ℝ (Fin (p + 1)) :=
      WithLp.toLp 2 fun i : Fin (p + 1) ↦ z.ofLp ⟨i, by omega⟩
    let w_part : EuclideanSpace ℝ (Fin q) :=
      WithLp.toLp 2 fun j : Fin q ↦ z.ofLp ⟨p + 1 + j, by omega⟩
    have hz_eq : z = (embedFirst p q).toLinearMap u_part + B_lin w_part := by
      ext k
      change z.ofLp k = (embedFirst p q u_part).ofLp k + (B_lin w_part).ofLp k
      dsimp only [embedFirst, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, B_lin,
        WithLp.ofLp_toLp, u_part, w_part]
      by_cases hk : (k : ℕ) < p + 1
      · have hn : ¬(p + 1 ≤ (k : ℕ)) := by omega
        simp only [hk, hn, ↓reduceDIte, add_zero]
      · have hge : p + 1 ≤ (k : ℕ) := by omega
        have hidx : (⟨p + 1 + ((k : ℕ) - (p + 1)), by omega⟩ : Fin (p + q + 1)) = k := by
          apply Fin.ext; dsimp only; omega
        simp only [hk, hge, ↓reduceDIte, zero_add, hidx]
    rw [hz_eq]
    exact Submodule.add_mem_sup ⟨u_part, rfl⟩ ⟨w_part, rfl⟩
  have hparity := zmod2LinkingNumber_eq_ncard_of_affine_transverse (m := p + q + 1) rfl
    (disjoint_standardLinkedSphere p q) α β hΦ_cont hΦ_ext fun u₀ v₀ hu₀ hEq ↦ by
      have hmem : (u₀, v₀.1) ∈ linkingConeMap Φ (Subtype.val ∘ β) hΦ_cont
          (continuous_subtype_val.comp β.continuous) ⁻¹' {(0, 0)} := by
        rw [linkingConeMap_preimage_zero hΦ_cont (continuous_subtype_val.comp β.continuous)
          hdisj_rng hΦ_ext]
        exact ⟨mem_sphere_zero_iff_norm.mp v₀.2, hu₀, hEq⟩
      rw [hfiber, mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, hv_eq⟩
      refine ⟨(embedFirst p q).toLinearMap.toAffineMap, U_chart, V_sphere, χ, B_lin.toAffineMap,
        Filter.EventuallyEq.rfl, hU_open, hV_open, ⟨?_, fun i ↦ ?_⟩, hβ_aff, htrans⟩
      · rw [hv_eq]; simp [v_north]
      · rw [hv_eq]; simp [v_north, Fin.castSucc_ne_last]
  rw [hparity, hfiber, Set.ncard_singleton, Nat.cast_one]

/-- Separated `q`-sphere in `ℝ^{p+q+1}`, obtained by embedding `SphereModel q` into the last `q + 1`
coordinates and translating the `0`-th coordinate by `3`. -/
def unlinkedSphereB (p q : ℕ) : Set (EuclideanSpace ℝ (Fin (p + q + 1))) :=
  Set.range fun y : SphereModel q ↦
    WithLp.toLp 2 fun k : Fin (p + q + 1) ↦
      (if (k : ℕ) = 0 then (3 : ℝ) else 0) +
        (if hkq : p ≤ (k : ℕ) then y.1.ofLp ⟨(k : ℕ) - p, by omega⟩ else 0)

/-- `unlinkedSphereB p q` is a `q`-sphere subspace of `ℝ^{p+q+1}`. -/
theorem isSphereSubspace_unlinkedSphereB (p q : ℕ) :
    IsSphereSubspace q (unlinkedSphereB p q) := by
  let g : SphereModel q → EuclideanSpace ℝ (Fin (p + q + 1)) := fun y ↦
    WithLp.toLp 2 fun k : Fin (p + q + 1) ↦
      (if (k : ℕ) = 0 then (3 : ℝ) else 0) +
        (if hkq : p ≤ (k : ℕ) then y.1.ofLp ⟨(k : ℕ) - p, by omega⟩ else 0)
  have hy_of : Continuous (fun y : SphereModel q ↦ y.1.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  have hg_cont : Continuous g := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun k ↦
    continuous_const.add <| by
      split_ifs with hkq
      · exact (continuous_apply ⟨(k : ℕ) - p, by omega⟩).comp hy_of
      · exact continuous_const (y := (0 : ℝ))
  have hg_inj : Function.Injective g := fun y₁ y₂ hEq ↦ Subtype.ext <| by
    ext j
    let k : Fin (p + q + 1) := ⟨p + j, by omega⟩
    have hk := congr_fun (congrArg WithLp.ofLp hEq) k
    have hkq : p ≤ (k : ℕ) := by dsimp [k]; omega
    simp only [g, hkq, ↓reduceDIte, add_right_inj] at hk
    have hidx : (⟨(k : ℕ) - p, by omega⟩ : Fin (q + 1)) = j := by
      apply Fin.ext; dsimp [k]; omega
    rwa [hidx] at hk
  exact isSphereSubspace_iff.mpr ⟨(hg_cont.isClosedEmbedding hg_inj).isEmbedding.toHomeomorph.symm⟩

/-- **Negative witness (`lk₂ = 0`)**: `standardLinkedSphereA p q` and `unlinkedSphereB p q` are
separated by the half-space `{z | z_0 ≤ 1}`, hence have mod-`2` linking number `0`. -/
@[simp, grind =]
theorem zmod2LinkingNumber_unlinkedSphere (p q : ℕ) :
    zmod2LinkingNumber p q (standardLinkedSphereA p q) (unlinkedSphereB p q) = 0 := by
  refine zmod2LinkingNumber_eq_zero_of_disjoint_convexHull ?_
  let H : Set (EuclideanSpace ℝ (Fin (p + q + 1))) := {z | z.ofLp ⟨0, by omega⟩ ≤ 1}
  have hH_conv : Convex ℝ H := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    change (a • z₁ + b • z₂).ofLp ⟨0, by omega⟩ ≤ 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h1 : z₁.ofLp ⟨0, by omega⟩ ≤ 1 := hz₁
    have h2 : z₂.ofLp ⟨0, by omega⟩ ≤ 1 := hz₂
    nlinarith
  have hA_sub : standardLinkedSphereA p q ⊆ H := by
    rintro _ ⟨u, rfl⟩
    change (embedFirst p q u.1).ofLp ⟨0, by omega⟩ ≤ 1
    have hlt : ((⟨0, by omega⟩ : Fin (p + q + 1)) : ℕ) < p + 1 := by simp
    simp only [embedFirst, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, hlt, ↓reduceDIte]
    have hle : |u.1.ofLp ⟨0, by omega⟩| ≤ ‖u.1‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le u.1 ⟨0, by omega⟩
    rw [mem_sphere_zero_iff_norm.mp u.2] at hle
    exact (le_abs_self _).trans hle
  rw [Set.disjoint_left]
  intro z hz_hull hz_B
  have hz_le : z.ofLp ⟨0, by omega⟩ ≤ 1 := convexHull_min hA_sub hH_conv hz_hull
  rcases hz_B with ⟨y, rfl⟩
  change (3 : ℝ) + (if hkq : p ≤ 0 then y.1.ofLp ⟨0 - p, by omega⟩ else 0) ≤ 1 at hz_le
  by_cases hp0 : p ≤ 0
  · simp only [hp0, ↓reduceDIte] at hz_le
    have hle : |y.1.ofLp ⟨0 - p, by omega⟩| ≤ ‖y.1‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y.1 ⟨0 - p, by omega⟩
    rw [mem_sphere_zero_iff_norm.mp y.2] at hle
    have := (abs_le.mp hle).1; linarith
  · simp only [hp0, ↓reduceDIte, add_zero] at hz_le; linarith

end ConcreteWitnesses

end AlgebraicTopology
