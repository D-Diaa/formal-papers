/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.KollarDolbeault
public import PaperLib.AlgebraicGeometry.Cohomology.KollarGagaBase
public import PaperLib.AlgebraicGeometry.Cohomology.KollarLineBridge
public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal

import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Analytification of Line Bundles, Global Sections, and Twisted Dolbeault Comparison

This module builds on `KollarLineBridge` to construct the analytification of algebraic invertible
sheaves and their global sections, verify naturality of algebraic/analytic section multiplication,
and identify algebraic cohomology with twisted Dolbeault cohomology via `gagaComparison`.

## Main declarations

* `analytifyLineBundle`, `compatibleTrivialization`, `compatibleTrivializationNpow`,
  `compatibleTrivializationTensor`: canonical analytification and compatible trivializations.
* `analytifyGlobalSection`, `analytifyGlobalSectionNpow`,
  `exists_basepointFree_analytifyGlobalSectionNpow_of_compactSpace`: global-section analytification
  and basepoint-freeness transfer on compact manifolds.
* `mulSectionAlgHom`, `mulNpowSectionAlgHom`, `matchesHom_mulSectionAlgHom`,
  `matchesHom_mulNpowSectionAlgHom`, `matchesHom_tensorIdLeft`: compatibility of algebraic and
  holomorphic section multiplication morphisms.
* `CompatibleTrivialization.pullbackDolbeaultCohomologyIso`,
  `CompatibleTrivialization.cohomologyToDolbeault`,
  `CompatibleTrivialization.bijective_cohomologyToDolbeault_of_gaga`,
  `CompatibleTrivialization.injective_cohomologyMap_of_dolbeault`: Dolbeault cohomology comparison
  and injectivity transfer.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite TopologicalSpace Topology
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff Manifold TensorProduct TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

/-! ### Section 1: Analytification of algebraic line bundles and global sections -/

section AnalytifyLineBundle

variable {X : Scheme.{0}} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

private lemma modMap_comp_apply {ℱ : X.Modules} {A B C : X.Opens} (h1 : C ≤ B) (h2 : B ≤ A)
    (s : Γ(ℱ, A)) :
    ℱ.presheaf.map (homOfLE h1).op (ℱ.presheaf.map (homOfLE h2).op s) =
      ℱ.presheaf.map (homOfLE (h1.trans h2)).op s := by
  rw [← ConcreteCategory.comp_apply, ← ℱ.presheaf.map_comp]; rfl

section Atlas

variable (ℱ : X.Modules) (t : TauCeti.SheafOfModules.LocalTrivializations.{0, 0, 0} ℱ)

private def atlasCocycle (i j : t.I) : Γ(X, t.X i ⊓ t.X j) :=
  Scheme.Modules.trivializationCoordinate ℱ (t.iso i) (homOfLE inf_le_left)
    (ℱ.presheaf.map (homOfLE inf_le_right).op (Scheme.Modules.trivializationGenerator ℱ (t.iso j)))

private lemma atlasCocycle_rel (i j : t.I) {W : X.Opens} (hWi : W ≤ t.X i) (hWj : W ≤ t.X j) :
    ℱ.presheaf.map (homOfLE hWj).op (Scheme.Modules.trivializationGenerator ℱ (t.iso j)) =
      X.presheaf.map (homOfLE (le_inf hWi hWj : W ≤ t.X i ⊓ t.X j)).op (atlasCocycle ℱ t i j) •
      ℱ.presheaf.map (homOfLE hWi).op (Scheme.Modules.trivializationGenerator ℱ (t.iso i)) := by
  have h0 := (congrArg (ℱ.presheaf.map (homOfLE (le_inf hWi hWj)).op)
    (Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator ℱ (t.iso i)
      (homOfLE inf_le_left) (ℱ.presheaf.map (homOfLE inf_le_right).op
        (Scheme.Modules.trivializationGenerator ℱ (t.iso j))))).trans
    (ℱ.map_smul (homOfLE (le_inf hWi hWj)) _ _)
  exact (modMap_comp_apply (le_inf hWi hWj) inf_le_right _).symm.trans
    (h0.trans (congrArg (_ • ·) (modMap_comp_apply (le_inf hWi hWj) inf_le_left _)))

private lemma atlasCocycle_mul (i j k : t.I) (W : X.Opens)
    (hWi : W ≤ t.X i) (hWj : W ≤ t.X j) (hWk : W ≤ t.X k) :
    X.presheaf.map (homOfLE (le_inf hWi hWj : W ≤ t.X i ⊓ t.X j)).op (atlasCocycle ℱ t i j) *
      X.presheaf.map (homOfLE (le_inf hWj hWk : W ≤ t.X j ⊓ t.X k)).op (atlasCocycle ℱ t j k) =
    X.presheaf.map (homOfLE (le_inf hWi hWk : W ≤ t.X i ⊓ t.X k)).op (atlasCocycle ℱ t i k) := by
  have hRHS : X.presheaf.map (homOfLE (le_inf hWi hWk)).op (atlasCocycle ℱ t i k) =
      Scheme.Modules.trivializationCoordinate ℱ (t.iso i) (homOfLE hWi)
        (ℱ.presheaf.map (homOfLE hWk).op (Scheme.Modules.trivializationGenerator ℱ (t.iso k))) :=
    (Scheme.Modules.trivializationCoordinate_map ℱ (t.iso i) (homOfLE inf_le_left)
      (homOfLE (le_inf hWi hWk)) _).symm.trans (congrArg _ (modMap_comp_apply _ inf_le_right _))
  have hprod : ℱ.presheaf.map (homOfLE hWk).op
        (Scheme.Modules.trivializationGenerator ℱ (t.iso k)) =
      (X.presheaf.map (homOfLE (le_inf hWi hWj)).op (atlasCocycle ℱ t i j) *
        X.presheaf.map (homOfLE (le_inf hWj hWk)).op (atlasCocycle ℱ t j k)) •
        ℱ.presheaf.map (homOfLE hWi).op (Scheme.Modules.trivializationGenerator ℱ (t.iso i)) := by
    rw [atlasCocycle_rel ℱ t j k hWj hWk, atlasCocycle_rel ℱ t i j hWi hWj, smul_smul, mul_comm]
  have h1 := (Scheme.Modules.trivializationCoordinate ℱ (t.iso i) (homOfLE hWi)).map_smul
    (X.presheaf.map (homOfLE (le_inf hWi hWj)).op (atlasCocycle ℱ t i j) *
      X.presheaf.map (homOfLE (le_inf hWj hWk)).op (atlasCocycle ℱ t j k))
    (ℱ.presheaf.map (homOfLE hWi).op (Scheme.Modules.trivializationGenerator ℱ (t.iso i)))
  exact ((hRHS.trans (congrArg _ hprod)).trans h1).trans (by
    rw [Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one]) |>.symm

end Atlas

private lemma npowSection_smul (L : InvertibleSheaf X) (m : ℕ) (U : X.Opens)
    (r : Γ(X, U)) (s : Γ(L.obj, U)) :
    L.npowSection m U (r • s) = r ^ m • L.npowSection m U s := by
  induction m with
  | zero => rw [L.npowSection_zero, L.npowSection_zero, pow_zero]; exact (one_smul _ _).symm
  | succ m ih =>
    rw [L.npowSection_succ, L.npowSection_succ, ih, InvertibleSheaf.tmulSection_smul_left,
      InvertibleSheaf.tmulSection_smul_right, smul_smul, pow_succ, mul_comm]; rfl

section WithMap

variable (ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace)

section AtlasMap

variable (ℱ : X.Modules) (t : TauCeti.SheafOfModules.LocalTrivializations.{0, 0, 0} ℱ)

private lemma atlasCocycle_mul_pt (i j k : t.I) (x : M)
    (hi : x ∈ (Opens.map ι.base).obj (t.X i)) (hj : x ∈ (Opens.map ι.base).obj (t.X j))
    (hk : x ∈ (Opens.map ι.base).obj (t.X k)) :
    (ι.c.app (op (t.X i ⊓ t.X j)) (atlasCocycle ℱ t i j)).1 ⟨x, hi, hj⟩ *
      (ι.c.app (op (t.X j ⊓ t.X k)) (atlasCocycle ℱ t j k)).1 ⟨x, hj, hk⟩ =
    (ι.c.app (op (t.X i ⊓ t.X k)) (atlasCocycle ℱ t i k)).1 ⟨x, hi, hk⟩ := by
  let W : X.Opens := t.X i ⊓ t.X j ⊓ t.X k
  have hWi : W ≤ t.X i := fun _ h ↦ h.1.1
  have hWj : W ≤ t.X j := fun _ h ↦ h.1.2
  have hxW : x ∈ (Opens.map ι.base).obj W := ⟨⟨hi, hj⟩, hk⟩
  have h1 := congrArg (fun r : Γ(X, W) ↦ (ι.c.app (op W) r).1 ⟨x, hxW⟩)
    (atlasCocycle_mul ℱ t i j k W hWi hWj inf_le_right)
  have hmul : (ι.c.app (op W)
      (X.presheaf.map (homOfLE (le_inf hWi hWj)).op (atlasCocycle ℱ t i j) *
        X.presheaf.map (homOfLE (le_inf hWj inf_le_right)).op (atlasCocycle ℱ t j k))).1
        ⟨x, hxW⟩ =
      (ι.c.app (op W) (X.presheaf.map (homOfLE (le_inf hWi hWj)).op (atlasCocycle ℱ t i j))).1
        ⟨x, hxW⟩ * (ι.c.app (op W) (X.presheaf.map (homOfLE (le_inf hWj inf_le_right)).op
        (atlasCocycle ℱ t j k))).1 ⟨x, hxW⟩ := by rw [map_mul]; rfl
  exact (congrArg₂ (· * ·) (c_app_map_apply (ι := ι) (le_inf hWi hWj) _ ⟨x, hxW⟩).symm
    (c_app_map_apply (ι := ι) (le_inf hWj inf_le_right) _ ⟨x, hxW⟩).symm).trans
    (hmul.symm.trans (h1.trans (c_app_map_apply (ι := ι) (le_inf hWi inf_le_right) _ ⟨x, hxW⟩)))

private def analytifyLineBundleOfAtlas : HolomorphicLineBundle E M where
  ι := t.I
  cover i := (Opens.map ι.base).obj (t.X i)
  iSup_cover := by
    have ht : ⨆ i, t.X i = ⊤ := by
      simpa only [IsOpenCover] using (Opens.coversTop_iff (X : Type 0) t.X).mp t.coversTop
    ext x; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (ht ▸ Opens.mem_top (ι.base x) : ι.base x ∈ ⨆ i, t.X i)
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  cocycle i j x := by
    classical
    exact if hx : x ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X j) then
      (ι.c.app (op (t.X i ⊓ t.X j)) (atlasCocycle ℱ t i j)).1 ⟨x, hx⟩ else 0
  holomorphic_cocycle i j := by
    classical
    let f : C^∞⟮𝓘(ℂ, E), ((Opens.map ι.base).obj (t.X i ⊓ t.X j) : Opens M); 𝓘(ℂ), ℂ⟯ :=
      ι.c.app (op (t.X i ⊓ t.X j)) (atlasCocycle ℱ t i j)
    have hfun : (fun x : ((Opens.map ι.base).obj (t.X i) ⊓ (Opens.map ι.base).obj (t.X j) :
          Opens M) ↦ if hx : x.1 ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X j) then
            (ι.c.app (op (t.X i ⊓ t.X j)) (atlasCocycle ℱ t i j)).1 ⟨x.1, hx⟩ else 0) =
        f ∘ Opens.inclusion (fun _ hx ↦ hx) := funext fun x ↦ by
      have hx : x.1 ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X j) := x.2; split_ifs; rfl
    rw [hfun]; exact f.contMDiff.comp (contMDiff_inclusion (fun _ hx ↦ hx))
  cocycle_ne_zero i j x hi hj := by
    classical
    have h1 := atlasCocycle_mul_pt ι ℱ t i j i x hi hj hi
    rw [show atlasCocycle ℱ t i i = 1 from
      Scheme.Modules.trivializationCoordinate_map_trivializationGenerator ℱ (t.iso i) _,
      map_one] at h1
    have hij : x ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X j) := ⟨hi, hj⟩
    split_ifs; intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  cocycle_self i x hi := by
    classical
    have hii : x ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X i) := ⟨hi, hi⟩
    split_ifs
    rw [show atlasCocycle ℱ t i i = 1 from
      Scheme.Modules.trivializationCoordinate_map_trivializationGenerator ℱ (t.iso i) _,
      map_one]; rfl
  cocycle_mul i j k x hi hj hk := by
    classical
    have hij : x ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X j) := ⟨hi, hj⟩
    have hjk : x ∈ (Opens.map ι.base).obj (t.X j ⊓ t.X k) := ⟨hj, hk⟩
    have hik : x ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X k) := ⟨hi, hk⟩
    split_ifs; exact atlasCocycle_mul_pt ι ℱ t i j k x hi hj hk

private def compatibleTrivializationOfAtlas :
    CompatibleTrivialization ι ℱ (analytifyLineBundleOfAtlas ι ℱ t) where
  openX := t.X
  cover_eq _ := rfl
  gen i := Scheme.Modules.trivializationGenerator ℱ (t.iso i)
  coord i {_} h := (Scheme.Modules.trivializationCoordinate ℱ (t.iso i) (homOfLE h)).toLinearMap
  eq_coord_smul i {_} h s :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator ℱ (t.iso i)
      (homOfLE h) s
  coord_map i {_ _} h' h s :=
    Scheme.Modules.trivializationCoordinate_map ℱ (t.iso i) (homOfLE h) (homOfLE h') s
  coord_gen_self i := Scheme.Modules.trivializationCoordinate_trivializationGenerator ℱ (t.iso i)
  cocycle_eq i j x hi hj := by
    classical
    have hij : x ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X j) := ⟨hi, hj⟩
    change (if hx : x ∈ (Opens.map ι.base).obj (t.X i ⊓ t.X j) then
        (ι.c.app (op (t.X i ⊓ t.X j)) (atlasCocycle ℱ t i j)).1 ⟨x, hx⟩ else 0) = _
    split_ifs; rfl

end AtlasMap

/-- **Analytification of an algebraic line bundle**: pulls back a local trivialization atlas of
`L : InvertibleSheaf X` along `ι` to produce a `HolomorphicLineBundle E M`. -/
def analytifyLineBundle (L : InvertibleSheaf X) : HolomorphicLineBundle E M :=
  analytifyLineBundleOfAtlas ι L.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (R := X.ringCatSheaf) L.obj)

/-- Canonical compatible trivialization relating `L.obj` and `analytifyLineBundle ι L`. -/
def compatibleTrivialization (L : InvertibleSheaf X) :
    CompatibleTrivialization ι L.obj (analytifyLineBundle ι L) :=
  compatibleTrivializationOfAtlas ι L.obj
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (R := X.ringCatSheaf) L.obj)

/-- Canonical compatible trivialization relating `(L.npow m).obj` and
`(analytifyLineBundle ι L).npow m`. -/
def compatibleTrivializationNpow (L : InvertibleSheaf X) (m : ℕ) :
    CompatibleTrivialization ι (L.npow m).obj ((analytifyLineBundle ι L).npow m) :=
  let T := compatibleTrivialization ι L
  CompatibleTrivialization.ofNowhereVanishing (H := (analytifyLineBundle ι L).npow m)
    T.openX (fun i ↦ T.cover_eq i) (fun i ↦ L.npowSection m (T.openX i) (T.gen i))
    (fun i ↦ by
      rcases m.eq_zero_or_pos with rfl | hm
      · exact L.nonvanishingLocus_npowSection_zero (T.openX i) (T.gen i)
      · rw [L.nonvanishingLocus_npowSection_of_pos hm, T.nonvanishingLocus_gen i])
    (fun i j ↦ T.algCocycle i j ^ m)
    (fun i j ↦ by
      rw [L.map_npowSection m, L.map_npowSection m,
        T.eq_coord_smul i inf_le_left (L.obj.presheaf.map (homOfLE inf_le_right).op (T.gen j)),
        npowSection_smul]; rfl)
    (fun i j x hi hj ↦ by
      change (analytifyLineBundle ι L).cocycle i j x ^ m = _
      rw [T.cocycle_eq i j x hi hj, map_pow]
      let f := ι.c.app (op (T.openX i ⊓ T.openX j)) (T.algCocycle i j)
      let y : (Opens.map ι.base).obj (T.openX i ⊓ T.openX j) :=
        ⟨x, T.mem_openX i hi, T.mem_openX j hj⟩
      have hpow : ∀ n : ℕ, (f y) ^ n = (f ^ n) y := fun n ↦ by
        induction n with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ, pow_succ]
          change (f y) ^ k * f y = (f ^ k) y * f y
          rw [ih]
      exact hpow m)

/-- Canonical compatible trivialization relating `L.obj ⊗ K.obj` and
`(analytifyLineBundle ι L).tensor (analytifyLineBundle ι K)`. -/
def compatibleTrivializationTensor (L K : InvertibleSheaf X) :
    CompatibleTrivialization ι (L.obj ⊗ K.obj)
      ((analytifyLineBundle ι L).tensor (analytifyLineBundle ι K)) :=
  (compatibleTrivialization ι L).tensor (compatibleTrivialization ι K)

/-- Analytification of global sections `Γ(L.obj, ⊤) →+ HolomorphicSection H`. -/
def analytifyGlobalSection (L : InvertibleSheaf X) :
    Γ(L.obj, ⊤) →+ HolomorphicSection (analytifyLineBundle ι L) :=
  (compatibleTrivialization ι L).globalSection

/-- Analytification of global sections of `L.npow m`. -/
def analytifyGlobalSectionNpow (L : InvertibleSheaf X) (m : ℕ) :
    Γ((L.npow m).obj, ⊤) →+ HolomorphicSection ((analytifyLineBundle ι L).npow m) :=
  (compatibleTrivializationNpow ι L m).globalSection

/-- Nonvanishing equivalence for `analytifyGlobalSection`. -/
@[simp]
theorem analytifyGlobalSection_sec_ne_zero_iff (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (i : (analytifyLineBundle ι L).ι) (x : (analytifyLineBundle ι L).cover i) :
    (analytifyGlobalSection ι L s).sec i x ≠ 0 ↔ ι.base x.1 ∈ L.obj.nonvanishingLocus s :=
  (compatibleTrivialization ι L).globalSection_sec_ne_zero_iff s i x

/-- Nonvanishing equivalence for `analytifyGlobalSectionNpow`. -/
@[simp]
theorem analytifyGlobalSectionNpow_sec_ne_zero_iff (L : InvertibleSheaf X) (m : ℕ)
    (s : Γ((L.npow m).obj, ⊤)) (i : ((analytifyLineBundle ι L).npow m).ι)
    (x : ((analytifyLineBundle ι L).npow m).cover i) :
    (analytifyGlobalSectionNpow ι L m s).sec i x ≠ 0 ↔
      ι.base x.1 ∈ (L.npow m).obj.nonvanishingLocus s :=
  (compatibleTrivializationNpow ι L m).globalSection_sec_ne_zero_iff s i x

/-- **Basepoint-freeness transfer**: if `L^{⊗ r}` is globally generated on `X` and `M` is compact,
there exist finitely many global holomorphic sections of `(analytifyLineBundle ι L).npow r` with
no common zero on `M`. -/
theorem exists_basepointFree_analytifyGlobalSectionNpow_of_compactSpace [CompactSpace M]
    (L : InvertibleSheaf X) (r : ℕ) (hgen : (L.npow r).IsGloballyGenerated) :
    ∃ (N : ℕ) (f : Fin N → HolomorphicSection ((analytifyLineBundle ι L).npow r)),
      ∀ x : M, ∃ (i : ((analytifyLineBundle ι L).npow r).ι)
        (hi : x ∈ ((analytifyLineBundle ι L).npow r).cover i) (k : Fin N),
        (f k).sec i ⟨x, hi⟩ ≠ 0 := by
  obtain ⟨t, ht⟩ := (isCompact_univ (X := M)).elim_finite_subcover
    (fun s : Γ((L.npow r).obj, ⊤) ↦ ι.base ⁻¹' ((L.npow r).obj.nonvanishingLocus s : Set X))
    (fun s ↦ ((L.npow r).obj.nonvanishingLocus s).isOpen.preimage ι.base.hom.continuous)
    (fun x _ ↦ let ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen (ι.base x)
      Set.mem_iUnion.mpr ⟨s, hs⟩)
  let e : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  refine ⟨t.card, fun k ↦ analytifyGlobalSectionNpow ι L r (e k).1, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := ((analytifyLineBundle ι L).npow r).exists_mem_cover x
  obtain ⟨s, hst, hxs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  refine ⟨i, hi, e.symm ⟨s, hst⟩, ?_⟩
  dsimp only; rw [Equiv.apply_symm_apply, analytifyGlobalSectionNpow_sec_ne_zero_iff]; exact hxs

/-- Isomorphism `(modulePullback ι).obj L.obj ≅ Ω^0(analytifyLineBundle ι L)`. -/
def modulePullbackIsoHolomorphicBundleFormSheafZero [FiniteDimensional ℂ E]
    [IsManifold 𝓘(ℂ, E) ∞ M] (L : InvertibleSheaf X) :
    (modulePullback ι).obj L.obj ≅
      holomorphicBundleFormSheafZeroModule (analytifyLineBundle ι L) :=
  (compatibleTrivialization ι L).pullbackIso

end WithMap

end AnalytifyLineBundle

/-! ### Section 2: Section multiplication morphisms and naturality -/

section SectionMultiplication

variable {X : Scheme.{0}} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Algebraic multiplication by a global section `s ∈ Γ(ℱ₂, ⊤)`, as `ℱ₁ ⟶ ℱ₁ ⊗ ℱ₂`. -/
def mulSectionAlgHom (ℱ₁ ℱ₂ : X.Modules) (s : Γ(ℱ₂, ⊤)) : ℱ₁ ⟶ ℱ₁ ⊗ ℱ₂ :=
  (ρ_ ℱ₁).inv ≫ (𝟙 ℱ₁ ⊗ₘ (ℱ₂.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ ℱ₂))

/-- Action of `mulSectionAlgHom` on sections over `W : X.Opens`. -/
theorem mulSectionAlgHom_app (ℱ₁ ℱ₂ : X.Modules) (s : Γ(ℱ₂, ⊤)) (W : X.Opens) (x : Γ(ℱ₁, W)) :
    (mulSectionAlgHom ℱ₁ ℱ₂ s).app W x =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) ℱ₁ ℱ₂
        (x ⊗ₜ ℱ₂.presheaf.map W.leTop.op s) := by
  let F := Scheme.Modules.sectionsFunctor W
  have h1 : (ρ_ (F.obj ℱ₁)).hom ≫ F.map (ρ_ ℱ₁).inv =
      (F.obj ℱ₁ ◁ Functor.LaxMonoidal.ε F) ≫ Functor.LaxMonoidal.μ F ℱ₁ (𝟙_ X.Modules) := by
    rw [Functor.LaxMonoidal.right_unitality, Category.assoc, Category.assoc,
      ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  have hinv : F.map (ρ_ ℱ₁).inv x = Functor.LaxMonoidal.μ F ℱ₁ (𝟙_ X.Modules)
      (x ⊗ₜ[Γ(X, W)] Functor.LaxMonoidal.ε F (1 : Γ(X, W))) :=
    (congrArg (F.map (ρ_ ℱ₁).inv) (one_smul (Γ(X, W)) x).symm).trans
      (ConcreteCategory.congr_hom h1 (x ⊗ₜ[Γ(X, W)] (1 : Γ(X, W))))
  change F.map (𝟙 ℱ₁ ⊗ₘ (ℱ₂.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ ℱ₂))
    (F.map (ρ_ ℱ₁).inv x) = _
  rw [hinv]
  refine (ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F (𝟙 ℱ₁)
    (ℱ₂.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ ℱ₂)) _).symm.trans <|
    congrArg (Functor.LaxMonoidal.μ F ℱ₁ ℱ₂) ?_
  have hε : Functor.LaxMonoidal.ε F (1 : Γ(X, W)) = (1 : Γ(X, W)) := by
    rw [Scheme.Modules.sectionsFunctor_ε]; rfl
  have hs : F.map (ℱ₂.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ ℱ₂) (1 : Γ(X, W)) =
      ℱ₂.presheaf.map W.leTop.op s :=
    (Scheme.Modules.unitHomEquivTop_symm_val_app ℱ₂ s W 1).trans
      (one_smul (X.ringCatSheaf.obj.obj (op W)) _)
  change F.map (𝟙 ℱ₁) x ⊗ₜ F.map (ℱ₂.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ ℱ₂)
      (Functor.LaxMonoidal.ε F (1 : Γ(X, W))) = _
  rw [F.map_id, hε]; exact congrArg (x ⊗ₜ[Γ(X, W)] ·) hs

/-- Algebraic multiplication by `s ∈ Γ((L.npow m).obj, ⊤)`, as `L.obj ⟶ (L.npow (m + 1)).obj`. -/
def mulNpowSectionAlgHom (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤)) :
    L.obj ⟶ (L.npow (m + 1)).obj :=
  (λ_ L.obj).inv ≫
    (((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj) ⊗ₘ 𝟙 L.obj) ≫
    (InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv

/-- Action of `mulNpowSectionAlgHom` on sections over `W : X.Opens`. -/
theorem mulNpowSectionAlgHom_app (L : InvertibleSheaf X) (m : ℕ) (s : Γ((L.npow m).obj, ⊤))
    (W : X.Opens) (x : Γ(L.obj, W)) :
    (mulNpowSectionAlgHom L m s).app W x =
      InvertibleSheaf.tmulSection (L.npow m) L W ((L.npow m).obj.presheaf.map W.leTop.op s) x := by
  let F := Scheme.Modules.sectionsFunctor W
  have h1 : (λ_ (F.obj L.obj)).hom ≫ F.map (λ_ L.obj).inv =
      (Functor.LaxMonoidal.ε F ▷ F.obj L.obj) ≫ Functor.LaxMonoidal.μ F (𝟙_ X.Modules) L.obj := by
    rw [Functor.LaxMonoidal.left_unitality, Category.assoc, Category.assoc,
      ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]
  have hinv : F.map (λ_ L.obj).inv x = Functor.LaxMonoidal.μ F (𝟙_ X.Modules) L.obj
      (Functor.LaxMonoidal.ε F (1 : Γ(X, W)) ⊗ₜ[Γ(X, W)] x) :=
    (congrArg (F.map (λ_ L.obj).inv) (one_smul (Γ(X, W)) x).symm).trans
      (ConcreteCategory.congr_hom h1 ((1 : Γ(X, W)) ⊗ₜ[Γ(X, W)] x))
  change (InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv.app W
    (F.map (((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj) ⊗ₘ 𝟙 L.obj)
      (F.map (λ_ L.obj).inv x)) = _
  rw [hinv, InvertibleSheaf.tmulSection_def]
  refine congrArg ((InvertibleSheaf.tensorProductObjIso (L.npow m) L).inv.app W) <|
    (ConcreteCategory.congr_hom (Functor.LaxMonoidal.μ_natural F
      ((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj) (𝟙 L.obj))
      _).symm.trans <| congrArg (Functor.LaxMonoidal.μ F (L.npow m).obj L.obj) ?_
  have hε : Functor.LaxMonoidal.ε F (1 : Γ(X, W)) = (1 : Γ(X, W)) := by
    rw [Scheme.Modules.sectionsFunctor_ε]; rfl
  have hs : F.map ((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj)
      (1 : Γ(X, W)) = (L.npow m).obj.presheaf.map W.leTop.op s :=
    (Scheme.Modules.unitHomEquivTop_symm_val_app (L.npow m).obj s W 1).trans
      (one_smul (X.ringCatSheaf.obj.obj (op W)) _)
  change F.map ((L.npow m).obj.unitHomEquivTop.symm s : 𝟙_ X.Modules ⟶ (L.npow m).obj)
      (Functor.LaxMonoidal.ε F (1 : Γ(X, W))) ⊗ₜ F.map (𝟙 L.obj) x = _
  rw [F.map_id, hε]; exact congrArg (· ⊗ₜ[Γ(X, W)] x) hs

section Compatibility

variable (ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace)

private lemma tensor_gen_res {ℱ₁ ℱ₂ : X.Modules} {H₁ H₂ : HolomorphicLineBundle E M}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₁]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₂]
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (p1 : H₁.ι) (p2 : H₂.ι) {W : X.Opens} (hW : W ≤ T₁.openX p1 ⊓ T₂.openX p2) :
    (ℱ₁ ⊗ ℱ₂).presheaf.map (homOfLE (show W ≤ (T₁.tensor T₂).openX (p1, p2) from hW)).op
        ((T₁.tensor T₂).gen (p1, p2)) =
      Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) ℱ₁ ℱ₂
        (ℱ₁.presheaf.map (homOfLE (hW.trans inf_le_left)).op (T₁.gen p1) ⊗ₜ
          ℱ₂.presheaf.map (homOfLE (hW.trans inf_le_right)).op (T₂.gen p2)) :=
  (Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul ℱ₁ ℱ₂ (homOfLE hW) _ _).trans <|
    congrArg (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) ℱ₁ ℱ₂)
      (congrArg₂ (· ⊗ₜ[Γ(X, W)] ·) (modMap_comp_apply hW inf_le_left (T₁.gen p1))
        (modMap_comp_apply hW inf_le_right (T₂.gen p2)))

/-- `mulSectionAlgHom ℱ₁ ℱ₂ s` matches `HolomorphicLineBundleHom.mulSectionHom`. -/
theorem matchesHom_mulSectionAlgHom {ℱ₁ ℱ₂ : X.Modules} {H₁ H₂ : HolomorphicLineBundle E M}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₁]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₂]
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (s : Γ(ℱ₂, ⊤)) :
    T₁.MatchesHom (T₁.tensor T₂) (mulSectionAlgHom ℱ₁ ℱ₂ s)
      (HolomorphicLineBundleHom.mulSectionHom H₁ H₂ (T₂.globalSection s)) := by
  rintro ⟨p1, p2⟩ i x hp hi
  let T12 := T₁.tensor T₂
  let W : X.Opens := T12.openX (p1, p2) ⊓ T₁.openX i
  have hW1 : W ≤ T₁.openX p1 ⊓ T₁.openX i := fun _ hy ↦ ⟨hy.1.1, hy.2⟩
  have hW2 : W ≤ T₂.openX p2 := fun _ hy ↦ hy.1.2
  have hxW : x ∈ (Opens.map ι.base).obj W := ⟨T12.mem_openX (p1, p2) hp, T₁.mem_openX i hi⟩
  let r1 : Γ(X, W) := X.presheaf.map (homOfLE hW1).op (T₁.algCocycle p1 i)
  let r2 : Γ(X, W) := T₂.coord p2 hW2 (ℱ₂.presheaf.map W.leTop.op s)
  have hval : (mulSectionAlgHom ℱ₁ ℱ₂ s).app W
        (ℱ₁.presheaf.map (homOfLE inf_le_right : W ⟶ T₁.openX i).op (T₁.gen i)) =
      (r1 * r2) • (ℱ₁ ⊗ ℱ₂).presheaf.map
        (homOfLE inf_le_left : W ⟶ T12.openX (p1, p2)).op (T12.gen (p1, p2)) := by
    rw [mulSectionAlgHom_app, CompatibleTrivialization.res_gen_eq_algCocycle_smul T₁ p1 i hW1,
      T₂.eq_coord_smul p2 hW2 (ℱ₂.presheaf.map W.leTop.op s)]
    exact (CompatibleTrivialization.sectionsFunctor_μ_smul_tmul W r1 r2 _ _).trans <|
      congrArg ((r1 * r2) • ·) (tensor_gen_res ι T₁ T₂ p1 p2 inf_le_left).symm
  change (ι.c.app (op W) (T12.coord (p1, p2) inf_le_left
    ((mulSectionAlgHom ℱ₁ ℱ₂ s).app W (ℱ₁.presheaf.map (homOfLE inf_le_right).op (T₁.gen i)))))
    ⟨x, hxW⟩ = _
  rw [hval, T12.coord_smul_map_gen (p1, p2) inf_le_left, map_mul,
    HolomorphicLineBundleHom.mulSectionHom_map, (T₂.globalSection s).eval_of_mem p2 hp.2,
    T₂.globalSection_sec, T₁.cocycle_eq p1 i x hp.1 hi]
  change (ι.c.app (op W) r1) ⟨x, hxW⟩ * (ι.c.app (op W) r2) ⟨x, hxW⟩ = _
  rw [c_app_map_apply hW1 _ ⟨x, hxW⟩]
  exact congrArg (_ * ·) ((T₂.c_app_coord_map p2 hW2 le_rfl
    (ℱ₂.presheaf.map (T₂.openX p2).leTop.op s) ⟨x, hxW⟩).trans
    (congrArg (fun m ↦ (ι.c.app (op W) (T₂.coord p2 hW2 m)) ⟨x, hxW⟩)
      (modMap_comp_apply hW2 le_top s))).symm

/-- `mulNpowSectionAlgHom L m s` matches `HolomorphicLineBundleHom.mulNpowSectionHom`. -/
theorem matchesHom_mulNpowSectionAlgHom (L : InvertibleSheaf X) (m : ℕ)
    (s : Γ((L.npow m).obj, ⊤)) :
    (compatibleTrivialization ι L).MatchesHom (compatibleTrivializationNpow ι L (m + 1))
      (mulNpowSectionAlgHom L m s)
      (HolomorphicLineBundleHom.mulNpowSectionHom (analytifyLineBundle ι L) m
        (analytifyGlobalSectionNpow ι L m s)) := by
  intro j i x hj hi
  let T := compatibleTrivialization ι L
  let Tm := compatibleTrivializationNpow ι L m
  let Tm1 := compatibleTrivializationNpow ι L (m + 1)
  let j0 : (analytifyLineBundle ι L).ι := j
  let W : X.Opens := Tm1.openX j ⊓ T.openX i
  have hWj : W ≤ T.openX j0 := inf_le_left
  have hxW : x ∈ (Opens.map ι.base).obj W := ⟨Tm1.mem_openX j hj, T.mem_openX i hi⟩
  let r1 : Γ(X, W) := T.algCocycle j0 i
  let r2 : Γ(X, W) := Tm.coord j0 hWj ((L.npow m).obj.presheaf.map W.leTop.op s)
  have hval : (mulNpowSectionAlgHom L m s).app W
        (L.obj.presheaf.map (homOfLE inf_le_right : W ⟶ T.openX i).op (T.gen i)) =
      (r1 * r2) • (L.npow (m + 1)).obj.presheaf.map
        (homOfLE inf_le_left : W ⟶ Tm1.openX j).op (Tm1.gen j) := by
    rw [mulNpowSectionAlgHom_app,
      T.eq_coord_smul j0 hWj (L.obj.presheaf.map (homOfLE inf_le_right).op (T.gen i)),
      Tm.eq_coord_smul j0 hWj ((L.npow m).obj.presheaf.map W.leTop.op s),
      InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
      smul_smul, mul_comm]
    exact congrArg ((r1 * r2) • ·) <|
      (congrArg₂ (InvertibleSheaf.tmulSection (L.npow m) L W)
        (L.map_npowSection m (homOfLE hWj) (T.gen j0)) rfl).trans
        ((L.npowSection_succ m W _).symm.trans
          (L.map_npowSection (m + 1) (homOfLE hWj) (T.gen j0)).symm)
  have hLHS : (ι.c.app (op W) (Tm1.coord j inf_le_left
        ((mulNpowSectionAlgHom L m s).app W
          (L.obj.presheaf.map (homOfLE inf_le_right).op (T.gen i))))) ⟨x, hxW⟩ =
      (ι.c.app (op W) r1) ⟨x, hxW⟩ * (ι.c.app (op W) r2) ⟨x, hxW⟩ := by
    rw [hval, Tm1.coord_smul_map_gen j inf_le_left, map_mul]
    rfl
  have hsec : (analytifyGlobalSectionNpow ι L m s).sec j0 ⟨x, hj⟩ =
      (ι.c.app (op (Tm.openX j0))
        (Tm.coord j0 le_rfl ((L.npow m).obj.presheaf.map (Tm.openX j0).leTop.op s)))
        ⟨x, Tm.mem_openX j0 hj⟩ := Tm.globalSection_sec s j0 ⟨x, hj⟩
  have hRHS : (HolomorphicLineBundleHom.mulNpowSectionHom (analytifyLineBundle ι L) m
        (analytifyGlobalSectionNpow ι L m s)).map j i x =
      (ι.c.app (op W) r1) ⟨x, hxW⟩ *
        (ι.c.app (op (Tm.openX j0))
          (Tm.coord j0 le_rfl ((L.npow m).obj.presheaf.map (Tm.openX j0).leTop.op s)))
          ⟨x, Tm.mem_openX j0 hj⟩ := by
    change (HolomorphicLineBundleHom.mulNpowSectionHom (analytifyLineBundle ι L) m
      (analytifyGlobalSectionNpow ι L m s)).map j0 i x = _
    rw [HolomorphicLineBundleHom.mulNpowSectionHom_map,
      (analytifyGlobalSectionNpow ι L m s).eval_of_mem j0 hj, T.cocycle_eq j0 i x hj hi, hsec]
    rfl
  refine hLHS.trans ((congrArg (_ * ·) ?_).trans hRHS.symm)
  exact ((Tm.c_app_coord_map j0 hWj le_rfl
    ((L.npow m).obj.presheaf.map (Tm.openX j0).leTop.op s) ⟨x, hxW⟩).trans
    (congrArg (fun u ↦ (ι.c.app (op W) (Tm.coord j0 hWj u)) ⟨x, hxW⟩)
      (modMap_comp_apply hWj le_top s))).symm

/-- `𝟙 K ⊗ₘ α` matches `HolomorphicLineBundleHom.tensorIdLeft H_K φ`. -/
theorem matchesHom_tensorIdLeft {K ℱ₁ ℱ₂ : X.Modules} {H_K H₁ H₂ : HolomorphicLineBundle E M}
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X K]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₁]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X ℱ₂]
    (T_K : CompatibleTrivialization ι K H_K) (T₁ : CompatibleTrivialization ι ℱ₁ H₁)
    (T₂ : CompatibleTrivialization ι ℱ₂ H₂) (α : ℱ₁ ⟶ ℱ₂) (φ : HolomorphicLineBundleHom H₁ H₂)
    (hα : T₁.MatchesHom T₂ α φ) :
    (T_K.tensor T₁).MatchesHom (T_K.tensor T₂) (𝟙 K ⊗ₘ α)
      (HolomorphicLineBundleHom.tensorIdLeft H_K φ) := by
  rintro ⟨p1, p2⟩ ⟨q1, q2⟩ x hp hq
  let TK1 := T_K.tensor T₁
  let TK2 := T_K.tensor T₂
  let W : X.Opens := TK2.openX (p1, p2) ⊓ TK1.openX (q1, q2)
  have hWK : W ≤ T_K.openX p1 ⊓ T_K.openX q1 := fun _ hy ↦ ⟨hy.1.1, hy.2.1⟩
  have hW21 : W ≤ T₂.openX p2 ⊓ T₁.openX q2 := fun _ hy ↦ ⟨hy.1.2, hy.2.2⟩
  have hxW : x ∈ (Opens.map ι.base).obj W := ⟨TK2.mem_openX (p1, p2) hp, TK1.mem_openX (q1, q2) hq⟩
  let r1 : Γ(X, W) := X.presheaf.map (homOfLE hWK).op (T_K.algCocycle p1 q1)
  let r2 : Γ(X, W) := T₂.coord p2 (hW21.trans inf_le_left)
    (α.app W (ℱ₁.presheaf.map (homOfLE (hW21.trans inf_le_right)).op (T₁.gen q2)))
  have hval : (𝟙 K ⊗ₘ α).app W
        ((K ⊗ ℱ₁).presheaf.map (homOfLE inf_le_right : W ⟶ TK1.openX (q1, q2)).op
          (TK1.gen (q1, q2))) =
      (r1 * r2) • (K ⊗ ℱ₂).presheaf.map
        (homOfLE inf_le_left : W ⟶ TK2.openX (p1, p2)).op (TK2.gen (p1, p2)) := by
    have hq_res := tensor_gen_res ι T_K T₁ q1 q2 (show W ≤ T_K.openX q1 ⊓ T₁.openX q2 from
      inf_le_right)
    refine (congrArg ((𝟙 K ⊗ₘ α).app W) hq_res).trans ?_
    refine (ConcreteCategory.congr_hom
      (Functor.LaxMonoidal.μ_natural (Scheme.Modules.sectionsFunctor W) (𝟙 K) α) _).symm.trans ?_
    change Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor W) K ℱ₂
      ((Scheme.Modules.sectionsFunctor W).map (𝟙 K) _ ⊗ₜ α.app W _) = _
    rw [(Scheme.Modules.sectionsFunctor W).map_id,
      CompatibleTrivialization.res_gen_eq_algCocycle_smul T_K p1 q1 hWK,
      T₂.eq_coord_smul p2 (hW21.trans inf_le_left)
        (α.app W (ℱ₁.presheaf.map (homOfLE (hW21.trans inf_le_right)).op (T₁.gen q2)))]
    exact (CompatibleTrivialization.sectionsFunctor_μ_smul_tmul W r1 r2 _ _).trans <|
      congrArg ((r1 * r2) • ·) (tensor_gen_res ι T_K T₂ p1 p2 inf_le_left).symm
  change (ι.c.app (op W) (TK2.coord (p1, p2) inf_le_left
    ((𝟙 K ⊗ₘ α).app W ((K ⊗ ℱ₁).presheaf.map (homOfLE inf_le_right).op (TK1.gen (q1, q2))))))
    ⟨x, hxW⟩ = _
  rw [hval, TK2.coord_smul_map_gen (p1, p2) inf_le_left, map_mul,
    HolomorphicLineBundleHom.tensorIdLeft_map, T_K.cocycle_eq p1 q1 x hp.1 hq.1,
    ← hα p2 q2 x hp.2 hq.2]
  change (ι.c.app (op W) r1) ⟨x, hxW⟩ * (ι.c.app (op W) r2) ⟨x, hxW⟩ = _
  rw [c_app_map_apply hWK _ ⟨x, hxW⟩]
  have hnatα : ℱ₂.presheaf.map (homOfLE hW21).op (α.app (T₂.openX p2 ⊓ T₁.openX q2)
        (ℱ₁.presheaf.map (homOfLE inf_le_right).op (T₁.gen q2))) =
      α.app W (ℱ₁.presheaf.map (homOfLE (hW21.trans inf_le_right)).op (T₁.gen q2)) :=
    (ConcreteCategory.congr_hom (α.val.naturality (homOfLE hW21).op) _).symm.trans
      (congrArg (α.app W) (modMap_comp_apply hW21 inf_le_right (T₁.gen q2)))
  exact congrArg (_ * ·) ((T₂.c_app_coord_map p2 hW21 inf_le_left _ ⟨x, hxW⟩).trans <|
    congrArg (fun m ↦ (ι.c.app (op W) (T₂.coord p2 (hW21.trans inf_le_left) m)) ⟨x, hxW⟩)
      hnatα).symm

end Compatibility

end SectionMultiplication

/-! ### Section 3: Dolbeault cohomology comparison and injectivity transfer -/

section DolbeaultComparison

variable {X : Scheme.{0}} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  [(Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ)).Additive]
  {ι : holomorphicLocallyRingedSpace E M ⟶ X.toLocallyRingedSpace}

namespace CompatibleTrivialization

/-- Isomorphism identifying the sheaf cohomology `H^q(M, ι^* ℱ)` with the Dolbeault cohomology
`H^{0, q}(M, H)`. -/
def pullbackDolbeaultCohomologyIso {ℱ : X.Modules} {H : HolomorphicLineBundle E M}
    (T : CompatibleTrivialization ι ℱ H) (q : ℕ) :
    (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of M)) q).obj
        ((SheafOfModules.toSheaf
          (holomorphicLocallyRingedSpace E M).toSheafedSpace.ringCatSheaf).obj
            ((modulePullback ι).obj ℱ)) ≅
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).obj ((dolbeaultBundleComplex H 0).homology q) :=
  (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of M)) q).mapIso
      T.pullbackToSheafIso ≪≫
    ((TauCeti.Topology.moduleCohomologyForgetComparison (TopCat.of M) ℂ q).app
      (holomorphicBundleFormSheaf H 0)).symm ≪≫
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).mapIso
      (dolbeaultCohomologyIsoRightDerivedΓ H 0 q)

/-- Naturality of `pullbackDolbeaultCohomologyIso` under compatible morphisms `α` and `φ`. -/
theorem pullbackDolbeaultCohomologyIso_naturality {ℱ₁ ℱ₂ : X.Modules}
    {H₁ H₂ : HolomorphicLineBundle E M}
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (α : ℱ₁ ⟶ ℱ₂) (φ : HolomorphicLineBundleHom H₁ H₂) (hgen : T₁.MatchesHom T₂ α φ) (q : ℕ) :
    (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of M)) q).map
          ((SheafOfModules.toSheaf _).map ((modulePullback ι).map α)) ≫
        (T₂.pullbackDolbeaultCohomologyIso q).hom =
      (T₁.pullbackDolbeaultCohomologyIso q).hom ≫
        (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
          ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
            (dolbeaultBundleComplexMap φ 0)) := by
  simp only [pullbackDolbeaultCohomologyIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, pullbackToSheafIso_naturality T₁ T₂ α φ hgen,
    CategoryTheory.Functor.map_comp_assoc]
  have h2 : (CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology (TopCat.of M)) q).map
        ((sheafCompose (Opens.grothendieckTopology (TopCat.of M))
          (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})).map (holomorphicBundleFormSheafMap φ 0)) ≫
      ((TauCeti.Topology.moduleCohomologyForgetComparison (TopCat.of M) ℂ q).app
        (holomorphicBundleFormSheaf H₂ 0)).inv =
      ((TauCeti.Topology.moduleCohomologyForgetComparison (TopCat.of M) ℂ q).app
        (holomorphicBundleFormSheaf H₁ 0)).inv ≫
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        (((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat.{0} ℂ)).rightDerived q).map (holomorphicBundleFormSheafMap φ 0)) :=
    (TauCeti.Topology.moduleCohomologyForgetComparison (TopCat.of M) ℂ q).inv.naturality
      (holomorphicBundleFormSheafMap φ 0)
  have h3 : (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        (((Sheaf.Γ (Opens.grothendieckTopology (TopCat.of M))
          (ModuleCat.{0} ℂ)).rightDerived q).map (holomorphicBundleFormSheafMap φ 0)) ≫
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        (dolbeaultCohomologyIsoRightDerivedΓ H₂ 0 q).hom =
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        (dolbeaultCohomologyIsoRightDerivedΓ H₁ 0 q).hom ≫
      (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
          (dolbeaultBundleComplexMap φ 0)) := by
    rw [← CategoryTheory.Functor.map_comp, dolbeaultCohomologyIsoRightDerivedΓ_naturality φ 0 q]
    exact CategoryTheory.Functor.map_comp _ _ _
  congr 1; rw [← Category.assoc, h2, Category.assoc, h3]

/-- Comparison homomorphism `H^q(X, ℱ) →+ H^{0, q}(M, H)` from algebraic sheaf cohomology to
Dolbeault cohomology via `gagaComparison`. -/
def cohomologyToDolbeault {ℱ : X.Modules} {H : HolomorphicLineBundle E M}
    (T : CompatibleTrivialization ι ℱ H) (q : ℕ) :
    Scheme.Modules.Cohomology ℱ q →+ dolbeaultBundleCohomology H 0 q :=
  (T.pullbackDolbeaultCohomologyIso q).hom.hom.comp (gagaComparison ι ℱ q)

/-- Bijectivity of `cohomologyToDolbeault` whenever `gagaComparison ι ℱ q` is bijective. -/
theorem bijective_cohomologyToDolbeault_of_gaga {ℱ : X.Modules} {H : HolomorphicLineBundle E M}
    (T : CompatibleTrivialization ι ℱ H) (q : ℕ)
    (hbij : Function.Bijective (gagaComparison ι ℱ q)) :
    Function.Bijective (T.cohomologyToDolbeault q) :=
  (ConcreteCategory.bijective_of_isIso (T.pullbackDolbeaultCohomologyIso q).hom).comp hbij

/-- Naturality of `cohomologyToDolbeault` under compatible morphisms `α` and `φ`. -/
theorem cohomologyToDolbeault_naturality {ℱ₁ ℱ₂ : X.Modules}
    {H₁ H₂ : HolomorphicLineBundle E M}
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (α : ℱ₁ ⟶ ℱ₂) (φ : HolomorphicLineBundleHom H₁ H₂) (hgen : T₁.MatchesHom T₂ α φ)
    (q : ℕ) (c : Scheme.Modules.Cohomology ℱ₁ q) :
    T₂.cohomologyToDolbeault q (Scheme.Modules.cohomologyMap α q c) =
      dolbeaultBundleCohomologyMap φ 0 q (T₁.cohomologyToDolbeault q c) := by
  have h1 : T₂.cohomologyToDolbeault q (Scheme.Modules.cohomologyMap α q c) =
      (T₂.pullbackDolbeaultCohomologyIso q).hom
        (gagaComparison ι ℱ₂ q (Scheme.Modules.cohomologyMap α q c)) := rfl
  have h2 : dolbeaultBundleCohomologyMap φ 0 q (T₁.cohomologyToDolbeault q c) =
      ((forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
        ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
          (dolbeaultBundleComplexMap φ 0)))
        ((T₁.pullbackDolbeaultCohomologyIso q).hom (gagaComparison ι ℱ₁ q c)) := rfl
  rw [h1, h2, gagaComparison_naturality ι α q c]
  have hnat := ConcreteCategory.congr_hom
    (T₁.pullbackDolbeaultCohomologyIso_naturality T₂ α φ hgen q) (gagaComparison ι ℱ₁ q c)
  change (T₂.pullbackDolbeaultCohomologyIso q).hom
      (Sheaf.H.map ((SheafOfModules.toSheaf _).map ((modulePullback ι).map α)) q
        (gagaComparison ι ℱ₁ q c)) =
    ((forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}).map
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) _ q).map
        (dolbeaultBundleComplexMap φ 0)))
      ((T₁.pullbackDolbeaultCohomologyIso q).hom (gagaComparison ι ℱ₁ q c)) at hnat
  exact hnat

/-- **Injectivity transfer**: if `T₁.cohomologyToDolbeault q` and the analytic Dolbeault map
`dolbeaultBundleCohomologyMap φ 0 q` are injective, then `Scheme.Modules.cohomologyMap α q`
is injective. -/
theorem injective_cohomologyMap_of_dolbeault {ℱ₁ ℱ₂ : X.Modules}
    {H₁ H₂ : HolomorphicLineBundle E M}
    (T₁ : CompatibleTrivialization ι ℱ₁ H₁) (T₂ : CompatibleTrivialization ι ℱ₂ H₂)
    (α : ℱ₁ ⟶ ℱ₂) (φ : HolomorphicLineBundleHom H₁ H₂) (hgen : T₁.MatchesHom T₂ α φ) (q : ℕ)
    (hcomp : Function.Injective (T₁.cohomologyToDolbeault q))
    (hdol : Function.Injective (dolbeaultBundleCohomologyMap φ 0 q)) :
    Function.Injective (Scheme.Modules.cohomologyMap α q) := fun c₁ c₂ hc ↦ hcomp <| hdol <| by
  rw [← T₁.cohomologyToDolbeault_naturality T₂ α φ hgen q c₁,
    ← T₁.cohomologyToDolbeault_naturality T₂ α φ hgen q c₂, hc]

end CompatibleTrivialization

end DolbeaultComparison

end AlgebraicGeometry.Kollar

end
