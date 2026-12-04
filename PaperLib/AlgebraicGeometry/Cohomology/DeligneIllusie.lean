module

public import PaperLib.AlgebraicGeometry.Cohomology.AffineDifferentials
public import PaperLib.AlgebraicGeometry.Cohomology.DeligneBicomplex
public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveDuality
public import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveVanishing
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear

/-!
# Geometric Deligne–Illusie Frobenius Descent and Characteristic-`p` Vanishing

This module bridges the simplicial algebraic Deligne–Illusie Frobenius descent theorem
(`DeligneBicomplex.subsingleton_homology_K_row_of_L_rows`) to sheaf cohomology on schemes equipped
with a smooth separated `W₂(κ)`-lift:

1. **Simplicial `W₂`-cover construction**: given a smooth separated `W₂(κ)`-lift `XW` of a smooth
   quasi-compact `κ`-scheme `X` of relative dimension `d` and an invertible sheaf `N` on `X`,
   lifting a trivializing basic-open cover of `X` produces a `W2Cover κ p d m` whose Čech rows
   compute `H^a(X, Ω^b_{X/κ} ⊗ N)` (for `K C`) and `H^a(X, Ω^b_{X/κ} ⊗ N^{⊗ p})` (for `L C`).
2. **Geometric Frobenius descent (`frob_descent_cohomology_of_w2Lift`)**: if `d < p` and
   `H^a(X, Ω^b_{X/κ} ⊗ N^{⊗ p}) = 0` for all `a + b = n`, then `H^a(X, Ω^b_{X/κ} ⊗ N) = 0` for
   all `a + b = n`.
3. **Characteristic-`p` Kodaira–Akizuki–Nakano vanishing (`kodaira_akizuki_nakano_of_w2Lift`)**:
   iterating Frobenius descent and applying positive Serre vanishing (`ProjectiveVanishing`) and
   negative-twist Serre vanishing (`ProjectiveDuality`) proves full Kodaira–Akizuki–Nakano
   vanishing for any smooth projective `κ`-scheme of relative dimension `d < p` lifting to `W₂(κ)`.

## Main declarations

* `frob_descent_cohomology_of_w2Lift`
* `kodaira_akizuki_nakano_of_w2Lift`
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry KaehlerDifferential
open AlgebraicGeometry.Cohomology.AffineDifferentials
open AlgebraicGeometry.Cohomology.CartierMap
open AlgebraicGeometry.Cohomology.WittLift
open AlgebraicGeometry.Cohomology.DeligneBicomplex
open AlgebraicGeometry.Cohomology.ProjectiveVanishing
open AlgebraicGeometry.Cohomology.ProjectiveDuality

universe u

namespace AlgebraicGeometry.Cohomology.DeligneIllusie

/-! ### 1. Constructing Simplicial `W₂`-Cover Data from a Smooth Separated `W₂`-Lift -/

section W2LiftCover

private lemma isAffineHom_diagonal_terminal_of_isSeparated_over_spec
    (R : Type u) [CommRing R] {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    [IsSeparated (Y ↘ Spec (.of R))] :
    IsAffineHom (pullback.diagonal (terminal.from Y)) := by
  have hsep : IsSeparated (terminal.from Y) := by
    have hcomp : (Y ↘ Spec (.of R)) ≫ terminal.from (Spec (.of R)) = terminal.from Y :=
      Subsingleton.elim _ _
    rw [← hcomp]
    infer_instance
  infer_instance

private lemma isW2Lift_of_isAffineOpen_w2Lift
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (VW : XW.Opens) (hVW : IsAffineOpen VW) :
    let _ : Algebra (W2 κ p) Γ(XW, VW) :=
      ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op VW)).hom.toAlgebra
    let _ : Algebra κ Γ(X, ι ⁻¹ᵁ VW) :=
      ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ VW))).hom.toAlgebra
    let _ : Algebra Γ(XW, VW) Γ(X, ι ⁻¹ᵁ VW) := (ι.app VW).hom.toAlgebra
    IsW2Lift κ p Γ(XW, VW) Γ(X, ι ⁻¹ᵁ VW) := by
  let _ : Algebra (W2 κ p) Γ(XW, VW) :=
    ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op VW)).hom.toAlgebra
  let _ : Algebra κ Γ(X, ι ⁻¹ᵁ VW) :=
    ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ VW))).hom.toAlgebra
  let _ : Algebra Γ(XW, VW) Γ(X, ι ⁻¹ᵁ VW) := (ι.app VW).hom.toAlgebra
  let _ : Algebra (W2 κ p) κ := w2AlgebraField κ p
  let _ : Algebra (W2 κ p) Γ(X, ι ⁻¹ᵁ VW) :=
    ((algebraMap κ Γ(X, ι ⁻¹ᵁ VW)).comp (w2ToRing p κ)).toAlgebra
  have _ : IsScalarTower (W2 κ p) κ Γ(X, ι ⁻¹ᵁ VW) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsAffineHom ι := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hV : IsAffineOpen (ι ⁻¹ᵁ VW) := hVW.preimage ι
  have _ : IsAffine VW.toScheme := hVW
  have _ : IsAffine (ι ⁻¹ᵁ VW).toScheme := hV
  have hpbV : IsPullback (ι ∣_ VW) ((ι ⁻¹ᵁ VW).ι ≫ (X ↘ Spec (.of κ)))
      (VW.ι ≫ (XW ↘ Spec (.of (W2 κ p))))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))) :=
    (isPullback_morphismRestrict ι VW).paste_vert hpb
  have hpushTop := isPushout_appTop_of_isPullback hpbV
  have hcomm_spec :
      (Scheme.ΓSpecIso (.of (W2 κ p))).inv ≫
          (Spec.map (CommRingCat.ofHom (w2ToRing p κ))).appTop ≫
          (Scheme.ΓSpecIso (.of κ)).hom =
        CommRingCat.ofHom (w2ToRing p κ) := by
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have htop : ∀ {Y : Scheme.{u}} (U : Y.Opens),
      U.ι.appLE U ⊤ U.ι_preimage_self.ge ≫ U.topIso.hom = 𝟙 Γ(Y, U) := fun {Y} U ↦ by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_hom]
    exact (Y.presheaf.map_comp _ _).symm.trans (Y.presheaf.map_id _)
  have htop_inv : ∀ {Y : Scheme.{u}} (U : Y.Opens),
      U.topIso.inv = U.ι.appLE U ⊤ U.ι_preimage_self.ge := fun U ↦ by
    rw [← Category.id_comp U.topIso.inv, ← htop U, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomm_W :
      (Scheme.ΓSpecIso (.of (W2 κ p))).inv ≫
          (VW.ι ≫ (XW ↘ Spec (.of (W2 κ p)))).appTop ≫ VW.topIso.hom =
        (XW.baseRingToStructurePresheaf (W2 κ p)).app (op VW) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    congr 1
    have h1 : (VW.ι ≫ (XW ↘ Spec (.of (W2 κ p)))).appTop =
        (VW.ι ≫ (XW ↘ Spec (.of (W2 κ p)))).appLE ⊤ ⊤ (by simp) :=
      Scheme.Hom.app_eq_appLE _
    rw [h1, ← Scheme.Hom.appLE_comp_appLE VW.ι (XW ↘ Spec (.of (W2 κ p))) ⊤ VW ⊤
      (by simp) VW.ι_preimage_self.ge, Category.assoc, htop VW, Category.comp_id]
  have hcomm_X :
      (Scheme.ΓSpecIso (.of κ)).inv ≫
          ((ι ⁻¹ᵁ VW).ι ≫ (X ↘ Spec (.of κ))).appTop ≫ (ι ⁻¹ᵁ VW).topIso.hom =
        (X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ VW)) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    congr 1
    have h1 : ((ι ⁻¹ᵁ VW).ι ≫ (X ↘ Spec (.of κ))).appTop =
        ((ι ⁻¹ᵁ VW).ι ≫ (X ↘ Spec (.of κ))).appLE ⊤ ⊤ (by simp) :=
      Scheme.Hom.app_eq_appLE _
    rw [h1, ← Scheme.Hom.appLE_comp_appLE (ι ⁻¹ᵁ VW).ι (X ↘ Spec (.of κ)) ⊤ (ι ⁻¹ᵁ VW) ⊤
      (by simp) (ι ⁻¹ᵁ VW).ι_preimage_self.ge, Category.assoc, htop (ι ⁻¹ᵁ VW), Category.comp_id]
  have hcomm_ι :
      VW.topIso.inv ≫ (ι ∣_ VW).appTop ≫ (ι ⁻¹ᵁ VW).topIso.hom = ι.app VW := by
    have hcongr : ∀ {f g : (ι ⁻¹ᵁ VW).toScheme ⟶ XW} (e : f = g) (h1 h2),
        f.appLE VW ⊤ h1 = g.appLE VW ⊤ h2 := by
      rintro _ _ rfl _ _; rfl
    rw [htop_inv VW, ← Category.assoc]
    have h1 : (ι ∣_ VW).appTop = (ι ∣_ VW).appLE ⊤ ⊤ (by simp) := Scheme.Hom.app_eq_appLE _
    rw [h1, Scheme.Hom.appLE_comp_appLE (ι ∣_ VW) VW.ι VW ⊤ ⊤ VW.ι_preimage_self.ge (by simp),
      hcongr (morphismRestrict_ι ι VW) _
        (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]),
      ← Scheme.Hom.appLE_comp_appLE (ι ⁻¹ᵁ VW).ι ι VW (ι ⁻¹ᵁ VW) ⊤ le_rfl
        (ι ⁻¹ᵁ VW).ι_preimage_self.ge, Category.assoc, htop (ι ⁻¹ᵁ VW), Category.comp_id,
      Scheme.Hom.appLE_eq_app]
  have hpushRing :
      IsPushout ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op VW))
        (CommRingCat.ofHom (w2ToRing p κ))
        (ι.app VW) ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ VW))) := by
    refine hpushTop.of_iso (Scheme.ΓSpecIso (.of (W2 κ p))) VW.topIso (Scheme.ΓSpecIso (.of κ))
      (ι ⁻¹ᵁ VW).topIso ?_ ?_ ?_ ?_
    · rw [← Iso.inv_comp_eq]; exact hcomm_W
    · rw [← Iso.inv_comp_eq]; exact hcomm_spec
    · rw [← Iso.inv_comp_eq]; exact hcomm_ι
    · rw [← Iso.inv_comp_eq]; exact hcomm_X
  have hsq : ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op VW)) ≫ ι.app VW =
      CommRingCat.ofHom (w2ToRing p κ) ≫
        ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ VW))) := hpushRing.w
  have htower : IsScalarTower (W2 κ p) Γ(XW, VW) Γ(X, ι ⁻¹ᵁ VW) :=
    IsScalarTower.of_algebraMap_eq fun w ↦ by
      have h := congrArg (fun f ↦ f.hom w) hsq
      exact h.symm
  refine ⟨htower, (CommRingCat.isPushout_iff_isPushout
    (R := W2 κ p) (S := Γ(XW, VW)) (R' := κ) (S' := Γ(X, ι ⁻¹ᵁ VW))).mp hpushRing.flip⟩

private lemma smooth_sections_of_isAffineOpen_over_spec
    {R : Type u} [CommRing R] {Y : Scheme.{u}} [Y.Over (Spec (.of R))]
    [Smooth (Y ↘ Spec (.of R))] (U : Y.Opens) (hU : IsAffineOpen U) :
    let _ : Algebra R Γ(Y, U) :=
      ((Y.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    Algebra.Smooth R Γ(Y, U) := by
  let _ : Algebra R Γ(Y, U) :=
    ((Y.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have hsm : ((Y ↘ Spec (.of R)).appLE ⊤ U (by simp)).hom.Smooth :=
    (Y ↘ Spec (.of R)).smooth_appLE (isAffineOpen_top (Spec (.of R))) hU (by simp)
  rw [← RingHom.smooth_algebraMap]
  change ((Y.baseRingToStructurePresheaf R).app (op U)).hom.Smooth
  rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
  exact RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.symm.bijective)
    hsm

private lemma etale_presheaf_map_of_isAffineOpen {Y : Scheme.{u}} {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) :
    (Y.presheaf.map (homOfLE hVU).op).hom.Etale := by
  have het : (Scheme.Hom.appLE (𝟙 Y) U V hVU).hom.Etale :=
    Scheme.Hom.etale_appLE (𝟙 Y) hU hV hVU
  have heq : Scheme.Hom.appLE (𝟙 Y) U V hVU = Y.presheaf.map (homOfLE hVU).op := by
    dsimp only [Scheme.Hom.appLE]
    exact Category.id_comp (Y.presheaf.map (homOfLE hVU).op)
  rwa [heq] at het

/-- Finite affine open cover of `XW` whose preimages on `X` cover `X` and trivialize `N`. -/
private structure TrivializingW2Cover
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW) (N : InvertibleSheaf X) where
  m : ℕ
  UW : Fin m → XW.Opens
  hUW_aff : ∀ i, IsAffineOpen (UW i)
  V : Fin m → X.Opens
  triv : ∀ i, SheafOfModules.free (R := X.ringCatSheaf.over (V i)) PUnit ≅ N.obj.over (V i)
  hle : ∀ i, ι ⁻¹ᵁ UW i ≤ V i
  hcover : ⨆ i, ι ⁻¹ᵁ UW i = ⊤

private lemma exists_trivializingW2Cover
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    [CompactSpace X] (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (N : InvertibleSheaf X) :
    Nonempty (TrivializingW2Cover κ p ι N) := by
  classical
  have _ : IsAffineHom ι := MorphismProperty.of_isPullback hpb.flip inferInstance
  have hpt : ∀ x : X, ∃ (W : XW.Opens) (V : X.Opens),
      IsAffineOpen W ∧
      Nonempty (SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ N.obj.over V) ∧
      ι ⁻¹ᵁ W ≤ V ∧ x ∈ ι ⁻¹ᵁ W := by
    intro x
    obtain ⟨V, tV, hxV⟩ := Scheme.Modules.exists_mem_trivialization N.obj x
    obtain ⟨_, ⟨AW, hAW, rfl⟩, hxAW, -⟩ :=
      XW.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ι.base x)) isOpen_univ
    have hA : IsAffineOpen (ι ⁻¹ᵁ AW) := hAW.preimage ι
    obtain ⟨f, hfV, hxf⟩ := hA.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hxAW
    let _ : Algebra (W2 κ p) Γ(XW, AW) :=
      ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op AW)).hom.toAlgebra
    let _ : Algebra κ Γ(X, ι ⁻¹ᵁ AW) :=
      ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ AW))).hom.toAlgebra
    let _ : Algebra Γ(XW, AW) Γ(X, ι ⁻¹ᵁ AW) := (ι.app AW).hom.toAlgebra
    have hpush := isW2Lift_of_isAffineOpen_w2Lift κ p ι hpb AW hAW
    have hsurj : Function.Surjective (ι.app AW) :=
      algebraMap_surjective_of_isPushout κ p hpush
    obtain ⟨fW, hfW⟩ := hsurj f
    have hpre : ι ⁻¹ᵁ XW.basicOpen fW = X.basicOpen f := by
      rw [← hfW, Scheme.preimage_basicOpen]
    refine ⟨XW.basicOpen fW, V, hAW.basicOpen fW, ⟨tV⟩, hpre ▸ hfV, hpre.symm ▸ hxf⟩
  choose Wx Vx hWx_aff htrivx hlex hxx using hpt
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, ((ι ⁻¹ᵁ Wx x : X.Opens) : Set X) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxx x⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ ((ι ⁻¹ᵁ Wx x : X.Opens) : Set X))
    (fun x ↦ (ι ⁻¹ᵁ Wx x).isOpen) hcov
  let e := s.equivFin
  refine ⟨⟨s.card, fun i ↦ Wx (e.symm i).1, fun i ↦ hWx_aff _,
    fun i ↦ Vx (e.symm i).1, fun i ↦ (htrivx _).some, fun i ↦ hlex _, ?_⟩⟩
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have hx := hs (Set.mem_univ x)
  rw [Set.mem_iUnion₂] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine Opens.mem_iSup.mpr ⟨e ⟨y, hy⟩, ?_⟩
  change x ∈ ((ι ⁻¹ᵁ Wx (e.symm (e ⟨y, hy⟩)).1 : X.Opens) : Set X)
  simpa only [Equiv.symm_apply_apply] using hxy

/-- Simplex intersection open `∏ᶜ j, UW (σ j)` on `XW`. -/
private noncomputable abbrev simplexOpenW {XW : Scheme.{u}} {m : ℕ} (UW : Fin m → XW.Opens)
    {a : ℕ} (σ : Fin (a + 1) → Fin m) : XW.Opens :=
  ∏ᶜ fun j : Fin (a + 1) ↦ UW (σ j)

/-- Simplex intersection open `∏ᶜ j, U (σ j)` on `X`. -/
private noncomputable abbrev simplexOpen {X : Scheme.{u}} {m : ℕ} (U : Fin m → X.Opens)
    {a : ℕ} (σ : Fin (a + 1) → Fin m) : X.Opens :=
  ∏ᶜ fun j : Fin (a + 1) ↦ U (σ j)

private lemma simplexOpen_le_vertex {X : Scheme.{u}} {m : ℕ} (U : Fin m → X.Opens)
    {a : ℕ} (σ : Fin (a + 1) → Fin m) (r : Fin (a + 1)) :
    simplexOpen U σ ≤ U (σ r) :=
  leOfHom (Pi.π (fun j : Fin (a + 1) ↦ U (σ j)) r)

private lemma simplexOpen_le_of_range_subset {X : Scheme.{u}} {m : ℕ} (U : Fin m → X.Opens)
    {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin m) (σ₂ : Fin (a₂ + 1) → Fin m)
    (h : Set.range σ₁ ⊆ Set.range σ₂) :
    simplexOpen U σ₂ ≤ simplexOpen U σ₁ := by
  have hle : ∀ j : Fin (a₁ + 1), simplexOpen U σ₂ ≤ U (σ₁ j) := fun j ↦ by
    obtain ⟨k, hk⟩ := h ⟨j, rfl⟩
    rw [← hk]
    exact simplexOpen_le_vertex U σ₂ k
  exact leOfHom (Pi.lift fun j ↦ homOfLE (hle j))

private lemma preimage_simplexOpenW {X XW : Scheme.{u}} (ι : X ⟶ XW) {m : ℕ}
    (UW : Fin m → XW.Opens) {a : ℕ} (σ : Fin (a + 1) → Fin m) :
    ι ⁻¹ᵁ simplexOpenW UW σ = simplexOpen (fun i ↦ ι ⁻¹ᵁ UW i) σ :=
  ι.preimage_finite_product (fun j ↦ UW (σ j))

private lemma isAffineOpen_simplexOpenW {XW : Scheme.{u}}
    [IsAffineHom (pullback.diagonal (terminal.from XW))]
    {m : ℕ} (UW : Fin m → XW.Opens) (hUW : ∀ i, IsAffineOpen (UW i))
    {a : ℕ} (σ : Fin (a + 1) → Fin m) :
    IsAffineOpen (simplexOpenW UW σ) := by
  have heq : simplexOpenW UW σ = Finset.univ.inf (fun j : Fin (a + 1) ↦ UW (σ j)) := by
    dsimp only [simplexOpenW]
    simpa [Finset.image_id] using
      CompleteLattice.finite_product_eq_finset_image_inf (fun j : Fin (a + 1) ↦ UW (σ j)) id
  rw [heq]
  exact IsAffineOpen.finset_inf Finset.univ Finset.univ_nonempty (fun j _ ↦ hUW (σ j))

private lemma isW2Lift_of_opens_eq
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW) {VW : XW.Opens} {V : X.Opens} (heq : ι ⁻¹ᵁ VW = V)
    (h0 : let _ : Algebra (W2 κ p) Γ(XW, VW) :=
        ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op VW)).hom.toAlgebra
      let _ : Algebra κ Γ(X, ι ⁻¹ᵁ VW) :=
        ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ VW))).hom.toAlgebra
      let _ : Algebra Γ(XW, VW) Γ(X, ι ⁻¹ᵁ VW) := (ι.app VW).hom.toAlgebra
      IsW2Lift κ p Γ(XW, VW) Γ(X, ι ⁻¹ᵁ VW)) :
    let _ : Algebra (W2 κ p) Γ(XW, VW) :=
      ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op VW)).hom.toAlgebra
    let _ : Algebra κ Γ(X, V) :=
      ((X.baseRingToStructurePresheaf κ).app (op V)).hom.toAlgebra
    let _ : Algebra Γ(XW, VW) Γ(X, V) :=
      (ι.app VW ≫ X.presheaf.map (eqToHom heq.symm).op).hom.toAlgebra
    IsW2Lift κ p Γ(XW, VW) Γ(X, V) := by
  subst heq
  have hid : ι.app VW ≫ X.presheaf.map (eqToHom (Eq.refl (ι ⁻¹ᵁ VW))).op = ι.app VW := by
    rw [eqToHom_refl, op_id, X.presheaf.map_id, Category.comp_id]
  dsimp only
  rw [hid]
  exact h0

private lemma restrictFrobLift_comp_eq
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {BW0 B0 BW1 B1 BW2 B2 : Type u}
    [CommRing BW0] [CommRing B0] [Algebra (W2 κ p) BW0] [Algebra κ B0] [Algebra BW0 B0]
    [CommRing BW1] [CommRing B1] [Algebra (W2 κ p) BW1] [Algebra κ B1] [Algebra BW1 B1]
    [CommRing BW2] [CommRing B2] [Algebra (W2 κ p) BW2] [Algebra κ B2] [Algebra BW2 B2]
    [Algebra.Smooth (W2 κ p) BW1] [Algebra.Smooth (W2 κ p) BW2]
    (hpush1 : IsW2Lift κ p BW1 B1) (hpush2 : IsW2Lift κ p BW2 B2)
    (r1W : BW0 →ₐ[W2 κ p] BW1) (hr1W : r1W.toRingHom.Etale)
    (r1 : B0 →ₐ[κ] B1) (hcomm1 : ∀ x, algebraMap BW1 B1 (r1W x) = r1 (algebraMap BW0 B0 x))
    (r2W : BW0 →ₐ[W2 κ p] BW2) (hr2W : r2W.toRingHom.Etale)
    (r2 : B0 →ₐ[κ] B2) (hcomm2 : ∀ x, algebraMap BW2 B2 (r2W x) = r2 (algebraMap BW0 B0 x))
    (r12W : BW1 →ₐ[W2 κ p] BW2) (hr12W : r12W.toRingHom.Etale)
    (r12 : B1 →ₐ[κ] B2) (hcomm12 : ∀ x, algebraMap BW2 B2 (r12W x) = r12 (algebraMap BW1 B1 x))
    (hcompW : ∀ x, r12W (r1W x) = r2W x)
    (FW0 : FrobLift κ p BW0 B0) :
    restrictFrobLift κ p hpush2 r12W hr12W r12 hcomm12
        (restrictFrobLift κ p hpush1 r1W hr1W r1 hcomm1 FW0) =
      restrictFrobLift κ p hpush2 r2W hr2W r2 hcomm2 FW0 := by
  refine restrictFrobLift_unique κ p hpush2 r2W hr2W r2 hcomm2 FW0 _ fun y ↦ ?_
  have hmap : W2FrobTwist.map r2W y = W2FrobTwist.map r12W (W2FrobTwist.map r1W y) :=
    W2FrobTwist.ext (hcompW y.val).symm
  rw [hmap, restrictFrobLift_spec, restrictFrobLift_spec]
  exact hcompW (FW0.toAlgHom y)

private lemma restrictFrobLift_eq_of_eq
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW) {m : ℕ} (UW : Fin m → XW.Opens) (hUW_aff : ∀ i, IsAffineOpen (UW i))
    (FW0 : ∀ i : Fin m,
      let _ : Algebra (W2 κ p) Γ(XW, UW i) :=
        ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op (UW i))).hom.toAlgebra
      let _ : Algebra κ Γ(X, ι ⁻¹ᵁ UW i) :=
        ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ UW i))).hom.toAlgebra
      let _ : Algebra Γ(XW, UW i) Γ(X, ι ⁻¹ᵁ UW i) := (ι.app (UW i)).hom.toAlgebra
      FrobLift κ p Γ(XW, UW i) Γ(X, ι ⁻¹ᵁ UW i))
    {OW1 OW2 : XW.Opens} {V1 V2 : X.Opens}
    (haff1 : IsAffineOpen OW1) (haff2 : IsAffineOpen OW2)
    (h12W : OW2 ≤ OW1) (h12 : V2 ≤ V1)
    (heq1 : ι ⁻¹ᵁ OW1 = V1) (heq2 : ι ⁻¹ᵁ OW2 = V2)
    {i1 i2 : Fin m} (hi : i1 = i2)
    (hleW1 : OW1 ≤ UW i1) (hleW2 : OW2 ≤ UW i2)
    (hle1 : V1 ≤ ι ⁻¹ᵁ UW i1) (hle2 : V2 ≤ ι ⁻¹ᵁ UW i2)
    (hpush1 : let _ : Algebra (W2 κ p) Γ(XW, OW1) :=
        ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op OW1)).hom.toAlgebra
      let _ : Algebra κ Γ(X, V1) :=
        ((X.baseRingToStructurePresheaf κ).app (op V1)).hom.toAlgebra
      let _ : Algebra Γ(XW, OW1) Γ(X, V1) :=
        (ι.app OW1 ≫ X.presheaf.map (eqToHom heq1.symm).op).hom.toAlgebra
      IsW2Lift κ p Γ(XW, OW1) Γ(X, V1))
    (hpush2 : let _ : Algebra (W2 κ p) Γ(XW, OW2) :=
        ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op OW2)).hom.toAlgebra
      let _ : Algebra κ Γ(X, V2) :=
        ((X.baseRingToStructurePresheaf κ).app (op V2)).hom.toAlgebra
      let _ : Algebra Γ(XW, OW2) Γ(X, V2) :=
        (ι.app OW2 ≫ X.presheaf.map (eqToHom heq2.symm).op).hom.toAlgebra
      IsW2Lift κ p Γ(XW, OW2) Γ(X, V2))
    (hcomm1 : ∀ x : Γ(XW, UW i1),
      (ι.app OW1 ≫ X.presheaf.map (eqToHom heq1.symm).op)
        ((XW.presheaf.map (homOfLE hleW1).op).hom x) =
      (X.presheaf.map (homOfLE hle1).op).hom (ι.app (UW i1) x))
    (hcomm2 : ∀ x : Γ(XW, UW i2),
      (ι.app OW2 ≫ X.presheaf.map (eqToHom heq2.symm).op)
        ((XW.presheaf.map (homOfLE hleW2).op).hom x) =
      (X.presheaf.map (homOfLE hle2).op).hom (ι.app (UW i2) x))
    (hcomm12 : ∀ x : Γ(XW, OW1),
      (ι.app OW2 ≫ X.presheaf.map (eqToHom heq2.symm).op)
        ((XW.presheaf.map (homOfLE h12W).op).hom x) =
      (X.presheaf.map (homOfLE h12).op).hom
        ((ι.app OW1 ≫ X.presheaf.map (eqToHom heq1.symm).op) x)) :
    let _ : Algebra (W2 κ p) Γ(XW, UW i1) :=
      ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op (UW i1))).hom.toAlgebra
    let _ : Algebra κ Γ(X, ι ⁻¹ᵁ UW i1) :=
      ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ UW i1))).hom.toAlgebra
    let _ : Algebra Γ(XW, UW i1) Γ(X, ι ⁻¹ᵁ UW i1) := (ι.app (UW i1)).hom.toAlgebra
    let _ : Algebra (W2 κ p) Γ(XW, UW i2) :=
      ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op (UW i2))).hom.toAlgebra
    let _ : Algebra κ Γ(X, ι ⁻¹ᵁ UW i2) :=
      ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ UW i2))).hom.toAlgebra
    let _ : Algebra Γ(XW, UW i2) Γ(X, ι ⁻¹ᵁ UW i2) := (ι.app (UW i2)).hom.toAlgebra
    let _ : Algebra (W2 κ p) Γ(XW, OW1) :=
      ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op OW1)).hom.toAlgebra
    let _ : Algebra κ Γ(X, V1) :=
      ((X.baseRingToStructurePresheaf κ).app (op V1)).hom.toAlgebra
    let _ : Algebra Γ(XW, OW1) Γ(X, V1) :=
      (ι.app OW1 ≫ X.presheaf.map (eqToHom heq1.symm).op).hom.toAlgebra
    let _ : Algebra (W2 κ p) Γ(XW, OW2) :=
      ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op OW2)).hom.toAlgebra
    let _ : Algebra κ Γ(X, V2) :=
      ((X.baseRingToStructurePresheaf κ).app (op V2)).hom.toAlgebra
    let _ : Algebra Γ(XW, OW2) Γ(X, V2) :=
      (ι.app OW2 ≫ X.presheaf.map (eqToHom heq2.symm).op).hom.toAlgebra
    have _ : Algebra.Smooth (W2 κ p) Γ(XW, OW1) :=
      smooth_sections_of_isAffineOpen_over_spec OW1 haff1
    have _ : Algebra.Smooth (W2 κ p) Γ(XW, OW2) :=
      smooth_sections_of_isAffineOpen_over_spec OW2 haff2
    restrictFrobLift κ p hpush2 (resAlgHom (W2 κ p) XW OW1 OW2 h12W)
        (etale_presheaf_map_of_isAffineOpen haff1 haff2 h12W)
        (resAlgHom κ X V1 V2 h12) hcomm12
        (restrictFrobLift κ p hpush1 (resAlgHom (W2 κ p) XW (UW i1) OW1 hleW1)
          (etale_presheaf_map_of_isAffineOpen (hUW_aff i1) haff1 hleW1)
          (resAlgHom κ X (ι ⁻¹ᵁ UW i1) V1 hle1) hcomm1 (FW0 i1)) =
      restrictFrobLift κ p hpush2 (resAlgHom (W2 κ p) XW (UW i2) OW2 hleW2)
        (etale_presheaf_map_of_isAffineOpen (hUW_aff i2) haff2 hleW2)
        (resAlgHom κ X (ι ⁻¹ᵁ UW i2) V2 hle2) hcomm2 (FW0 i2) := by
  subst hi
  let _ : Algebra (W2 κ p) Γ(XW, UW i1) :=
    ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op (UW i1))).hom.toAlgebra
  let _ : Algebra κ Γ(X, ι ⁻¹ᵁ UW i1) :=
    ((X.baseRingToStructurePresheaf κ).app (op (ι ⁻¹ᵁ UW i1))).hom.toAlgebra
  let _ : Algebra Γ(XW, UW i1) Γ(X, ι ⁻¹ᵁ UW i1) := (ι.app (UW i1)).hom.toAlgebra
  let _ : Algebra (W2 κ p) Γ(XW, OW1) :=
    ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op OW1)).hom.toAlgebra
  let _ : Algebra κ Γ(X, V1) :=
    ((X.baseRingToStructurePresheaf κ).app (op V1)).hom.toAlgebra
  let _ : Algebra Γ(XW, OW1) Γ(X, V1) :=
    (ι.app OW1 ≫ X.presheaf.map (eqToHom heq1.symm).op).hom.toAlgebra
  let _ : Algebra (W2 κ p) Γ(XW, OW2) :=
    ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op OW2)).hom.toAlgebra
  let _ : Algebra κ Γ(X, V2) :=
    ((X.baseRingToStructurePresheaf κ).app (op V2)).hom.toAlgebra
  let _ : Algebra Γ(XW, OW2) Γ(X, V2) :=
    (ι.app OW2 ≫ X.presheaf.map (eqToHom heq2.symm).op).hom.toAlgebra
  have _ : Algebra.Smooth (W2 κ p) Γ(XW, OW1) :=
    smooth_sections_of_isAffineOpen_over_spec OW1 haff1
  have _ : Algebra.Smooth (W2 κ p) Γ(XW, OW2) :=
    smooth_sections_of_isAffineOpen_over_spec OW2 haff2
  exact restrictFrobLift_comp_eq κ p hpush1 hpush2
    (resAlgHom (W2 κ p) XW (UW i1) OW1 hleW1)
    (etale_presheaf_map_of_isAffineOpen (hUW_aff i1) haff1 hleW1)
    (resAlgHom κ X (ι ⁻¹ᵁ UW i1) V1 hle1) hcomm1
    (resAlgHom (W2 κ p) XW (UW i1) OW2 hleW2)
    (etale_presheaf_map_of_isAffineOpen (hUW_aff i1) haff2 hleW2)
    (resAlgHom κ X (ι ⁻¹ᵁ UW i1) V2 hle2) hcomm2
    (resAlgHom (W2 κ p) XW OW1 OW2 h12W)
    (etale_presheaf_map_of_isAffineOpen haff1 haff2 h12W)
    (resAlgHom κ X V1 V2 h12) hcomm12
    (fun z ↦ by
      change (XW.presheaf.map _ ≫ XW.presheaf.map _).hom z = (XW.presheaf.map _).hom z
      rw [← XW.presheaf.map_comp]; rfl)
    (FW0 i1)

private lemma trivializationGenerator_map_eq_of_eq
    {X : Scheme.{u}} (N : InvertibleSheaf X) {m : ℕ}
    (V : Fin m → X.Opens)
    (triv : ∀ i, SheafOfModules.free (R := X.ringCatSheaf.over (V i)) PUnit ≅ N.obj.over (V i))
    {W₁ W₂ : X.Opens} (hW : W₂ ≤ W₁) {i₁ i₂ : Fin m} (hi : i₁ = i₂)
    (h₁ : W₁ ≤ V i₁) (h₂ : W₂ ≤ V i₂) :
    N.obj.presheaf.map (homOfLE hW).op
        (N.obj.presheaf.map (homOfLE h₁).op
          (Scheme.Modules.trivializationGenerator N.obj (triv i₁))) =
      N.obj.presheaf.map (homOfLE h₂).op
        (Scheme.Modules.trivializationGenerator N.obj (triv i₂)) := by
  subst hi
  rw [← ConcreteCategory.comp_apply, ← N.obj.presheaf.map_comp, ← op_comp]
  rfl

/-- Assemble a `W2Cover κ p d T.m` from a smooth separated `W₂`-lift `XW` of `X` and a finite
trivializing affine cover `T`. -/
private noncomputable def mkW2Cover
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of κ))]
    [IsSeparated (XW ↘ Spec (.of (W2 κ p)))] [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (N : InvertibleSheaf X) (T : TrivializingW2Cover κ p ι N) :
    W2Cover κ p d T.m :=
  have _ : IsAffineHom (pullback.diagonal (terminal.from XW)) :=
    isAffineHom_diagonal_terminal_of_isSeparated_over_spec (W2 κ p)
  have _ : IsAffineHom ι := MorphismProperty.of_isPullback hpb.flip inferInstance
  let U : Fin T.m → X.Opens := fun i ↦ ι ⁻¹ᵁ T.UW i
  have haffW : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m), IsAffineOpen (simplexOpenW T.UW σ) :=
    fun σ ↦ isAffineOpen_simplexOpenW T.UW T.hUW_aff σ
  have haffX : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m), IsAffineOpen (simplexOpen U σ) :=
    fun σ ↦ preimage_simplexOpenW ι T.UW σ ▸ (haffW σ).preimage ι
  let algW2 : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m), Algebra (W2 κ p) Γ(XW, simplexOpenW T.UW σ) :=
    fun σ ↦ ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op (simplexOpenW T.UW σ))).hom.toAlgebra
  let algK : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m), Algebra κ Γ(X, simplexOpen U σ) :=
    fun σ ↦ ((X.baseRingToStructurePresheaf κ).app (op (simplexOpen U σ))).hom.toAlgebra
  let toB : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m),
      Γ(XW, simplexOpenW T.UW σ) ⟶ Γ(X, simplexOpen U σ) :=
    fun σ ↦ ι.app (simplexOpenW T.UW σ) ≫
      X.presheaf.map (eqToHom (preimage_simplexOpenW ι T.UW σ).symm).op
  let algBWB : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m),
      Algebra Γ(XW, simplexOpenW T.UW σ) Γ(X, simplexOpen U σ) :=
    fun σ ↦ (toB σ).hom.toAlgebra
  have hpush_σ : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m),
      let _ := algW2 σ; let _ := algK σ; let _ := algBWB σ
      IsW2Lift κ p Γ(XW, simplexOpenW T.UW σ) Γ(X, simplexOpen U σ) :=
    fun σ ↦ isW2Lift_of_opens_eq κ p ι (preimage_simplexOpenW ι T.UW σ)
      (isW2Lift_of_isAffineOpen_w2Lift κ p ι hpb (simplexOpenW T.UW σ) (haffW σ))
  have hsmoothW : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m),
      let _ := algW2 σ; Algebra.Smooth (W2 κ p) Γ(XW, simplexOpenW T.UW σ) :=
    fun σ ↦ smooth_sections_of_isAffineOpen_over_spec (simplexOpenW T.UW σ) (haffW σ)
  let resW : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin T.m) (σ₂ : Fin (a₂ + 1) → Fin T.m),
      Set.range σ₁ ⊆ Set.range σ₂ →
      let _ := algW2 σ₁; let _ := algW2 σ₂
      Γ(XW, simplexOpenW T.UW σ₁) →ₐ[W2 κ p] Γ(XW, simplexOpenW T.UW σ₂) :=
    fun σ₁ σ₂ h ↦ resAlgHom (W2 κ p) XW (simplexOpenW T.UW σ₁) (simplexOpenW T.UW σ₂)
      (simplexOpen_le_of_range_subset T.UW σ₁ σ₂ h)
  let res : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin T.m) (σ₂ : Fin (a₂ + 1) → Fin T.m),
      Set.range σ₁ ⊆ Set.range σ₂ →
      let _ := algK σ₁; let _ := algK σ₂
      Γ(X, simplexOpen U σ₁) →ₐ[κ] Γ(X, simplexOpen U σ₂) :=
    fun σ₁ σ₂ h ↦ resAlgHom κ X (simplexOpen U σ₁) (simplexOpen U σ₂)
      (simplexOpen_le_of_range_subset U σ₁ σ₂ h)
  have hres_comm : ∀ {a₁ a₂ : ℕ} (σ₁ : Fin (a₁ + 1) → Fin T.m) (σ₂ : Fin (a₂ + 1) → Fin T.m)
      (h : Set.range σ₁ ⊆ Set.range σ₂) (x : Γ(XW, simplexOpenW T.UW σ₁)),
      toB σ₂ (resW σ₁ σ₂ h x) = res σ₁ σ₂ h (toB σ₁ x) := fun σ₁ σ₂ h x ↦ by
    change (XW.presheaf.map (homOfLE _).op ≫ ι.app _ ≫ X.presheaf.map _).hom x =
      (ι.app _ ≫ X.presheaf.map _ ≫ X.presheaf.map _).hom x
    rw [← Category.assoc, ι.naturality, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    congr 3
  let algW0 (i : Fin T.m) : Algebra (W2 κ p) Γ(XW, T.UW i) :=
    ((XW.baseRingToStructurePresheaf (W2 κ p)).app (op (T.UW i))).hom.toAlgebra
  let algK0 (i : Fin T.m) : Algebra κ Γ(X, U i) :=
    ((X.baseRingToStructurePresheaf κ).app (op (U i))).hom.toAlgebra
  let algBW0 (i : Fin T.m) : Algebra Γ(XW, T.UW i) Γ(X, U i) := (ι.app (T.UW i)).hom.toAlgebra
  let FW0 (i : Fin T.m) :
      let _ := algW0 i; let _ := algK0 i; let _ := algBW0 i
      FrobLift κ p Γ(XW, T.UW i) Γ(X, U i) :=
    let _ := algW0 i; let _ := algK0 i; let _ := algBW0 i
    have _ : Algebra.Smooth (W2 κ p) Γ(XW, T.UW i) :=
      smooth_sections_of_isAffineOpen_over_spec (T.UW i) (T.hUW_aff i)
    (nonempty_frobLift κ p (isW2Lift_of_isAffineOpen_w2Lift κ p ι hpb (T.UW i) (T.hUW_aff i))).some
  let resFromChartW : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m) (r : Fin (a + 1)),
      let _ := algW0 (σ r); let _ := algW2 σ
      Γ(XW, T.UW (σ r)) →ₐ[W2 κ p] Γ(XW, simplexOpenW T.UW σ) :=
    fun σ r ↦ resAlgHom (W2 κ p) XW (T.UW (σ r)) (simplexOpenW T.UW σ)
      (simplexOpen_le_vertex T.UW σ r)
  let resFromChart : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m) (r : Fin (a + 1)),
      let _ := algK0 (σ r); let _ := algK σ
      Γ(X, U (σ r)) →ₐ[κ] Γ(X, simplexOpen U σ) :=
    fun σ r ↦ resAlgHom κ X (U (σ r)) (simplexOpen U σ) (simplexOpen_le_vertex U σ r)
  have hcommChart : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m) (r : Fin (a + 1))
      (x : Γ(XW, T.UW (σ r))),
      toB σ (resFromChartW σ r x) = resFromChart σ r (ι.app (T.UW (σ r)) x) := fun σ r x ↦ by
    change (XW.presheaf.map (homOfLE _).op ≫ ι.app _ ≫ X.presheaf.map _).hom x =
      (ι.app _ ≫ X.presheaf.map _).hom x
    rw [← Category.assoc, ι.naturality, Category.assoc, ← Functor.map_comp]
    congr 3
  let FW : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m) (r : Fin (a + 1)),
      let _ := algW2 σ; let _ := algK σ; let _ := algBWB σ
      FrobLift κ p Γ(XW, simplexOpenW T.UW σ) Γ(X, simplexOpen U σ) :=
    fun σ r ↦
      let _ := algW0 (σ r); let _ := algK0 (σ r); let _ := algBW0 (σ r)
      let _ := algW2 σ; let _ := algK σ; let _ := algBWB σ
      have _ := hsmoothW σ
      restrictFrobLift κ p (hpush_σ σ) (resFromChartW σ r)
        (etale_presheaf_map_of_isAffineOpen (T.hUW_aff (σ r)) (haffW σ)
          (simplexOpen_le_vertex T.UW σ r))
        (resFromChart σ r) (hcommChart σ r) (FW0 (σ r))
  have hcoc_ex : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m) (r s : Fin (a + 1)),
      ∃! u : Γ(X, simplexOpen U σ)ˣ,
        N.obj.presheaf.map
            (homOfLE ((simplexOpen_le_vertex U σ r).trans (T.hle (σ r)))).op
            (Scheme.Modules.trivializationGenerator N.obj (T.triv (σ r))) =
          (u : Γ(X, simplexOpen U σ)) •
            N.obj.presheaf.map
              (homOfLE ((simplexOpen_le_vertex U σ s).trans (T.hle (σ s)))).op
              (Scheme.Modules.trivializationGenerator N.obj (T.triv (σ s))) :=
    fun σ r s ↦ Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
      (T.triv (σ r)) (T.triv (σ s))
      (homOfLE ((simplexOpen_le_vertex U σ r).trans (T.hle (σ r))))
      (homOfLE ((simplexOpen_le_vertex U σ s).trans (T.hle (σ s))))
  let coc : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m),
      Fin (a + 1) → Fin (a + 1) → Γ(X, simplexOpen U σ)ˣ :=
    fun σ r s ↦ (hcoc_ex σ r s).choose
  have hcoc_spec : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m) (r s : Fin (a + 1)),
      N.obj.presheaf.map
          (homOfLE ((simplexOpen_le_vertex U σ r).trans (T.hle (σ r)))).op
          (Scheme.Modules.trivializationGenerator N.obj (T.triv (σ r))) =
        (coc σ r s : Γ(X, simplexOpen U σ)) •
          N.obj.presheaf.map
            (homOfLE ((simplexOpen_le_vertex U σ s).trans (T.hle (σ s)))).op
            (Scheme.Modules.trivializationGenerator N.obj (T.triv (σ s))) :=
    fun σ r s ↦ (hcoc_ex σ r s).choose_spec.1
  have hcoc_uniq : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin T.m) (r s : Fin (a + 1))
      (u : Γ(X, simplexOpen U σ)ˣ),
      N.obj.presheaf.map
          (homOfLE ((simplexOpen_le_vertex U σ r).trans (T.hle (σ r)))).op
          (Scheme.Modules.trivializationGenerator N.obj (T.triv (σ r))) =
        (u : Γ(X, simplexOpen U σ)) •
          N.obj.presheaf.map
            (homOfLE ((simplexOpen_le_vertex U σ s).trans (T.hle (σ s)))).op
            (Scheme.Modules.trivializationGenerator N.obj (T.triv (σ s))) →
      u = coc σ r s :=
    fun σ r s u hu ↦ (hcoc_ex σ r s).choose_spec.2 u hu
  { BW := fun σ ↦ Γ(XW, simplexOpenW T.UW σ)
    B := fun σ ↦ Γ(X, simplexOpen U σ)
    commRingBW := fun _ ↦ inferInstance
    commRingB := fun _ ↦ inferInstance
    algW2 := fun σ ↦ algW2 σ
    algK := fun σ ↦ algK σ
    algBWB := fun σ ↦ algBWB σ
    smoothBW := fun σ ↦ hsmoothW σ
    hpush := fun σ ↦ hpush_σ σ
    hvanish := fun σ b hdb ↦ by
      let _ := algK σ
      have hz : IsZero (extDiff κ X b) := isZero_extDiff_of_lt κ X hdb
      have hsub : Subsingleton Γ(extDiff κ X b, simplexOpen U σ) :=
        ModuleCat.subsingleton_of_isZero
          ((SheafOfModules.evaluation X.ringCatSheaf (.op (simplexOpen U σ))).map_isZero hz)
      exact (exteriorDifferentialsSectionsEquiv κ X b ⟨simplexOpen U σ, haffX σ⟩)
        |>.toEquiv.subsingleton
    resW := fun σ₁ σ₂ h ↦ resW σ₁ σ₂ h
    res := fun σ₁ σ₂ h ↦ res σ₁ σ₂ h
    res_comm := fun σ₁ σ₂ h x ↦ hres_comm σ₁ σ₂ h x
    res_id := fun σ x ↦ by
      change (X.presheaf.map (𝟙 (simplexOpen U σ)).op).hom x = x
      rw [op_id, X.presheaf.map_id]; rfl
    res_comp := fun σ₁ σ₂ σ₃ h₁₂ h₂₃ x ↦ by
      change (X.presheaf.map _ ≫ X.presheaf.map _).hom x = (X.presheaf.map _).hom x
      rw [← X.presheaf.map_comp]; rfl
    FW := fun σ r ↦ FW σ r
    FW_nat := fun σ₁ σ₂ h r₁ r₂ hr x ↦ by
      let _ := algW2 σ₁; let _ := algK σ₁; let _ := algBWB σ₁
      let _ := algW2 σ₂; let _ := algK σ₂; let _ := algBWB σ₂
      have _ := hsmoothW σ₂
      have hFW_eq := restrictFrobLift_eq_of_eq κ p ι T.UW T.hUW_aff FW0
        (haffW σ₁) (haffW σ₂)
        (simplexOpen_le_of_range_subset T.UW σ₁ σ₂ h)
        (simplexOpen_le_of_range_subset U σ₁ σ₂ h)
        (preimage_simplexOpenW ι T.UW σ₁) (preimage_simplexOpenW ι T.UW σ₂)
        hr
        (simplexOpen_le_vertex T.UW σ₁ r₁) (simplexOpen_le_vertex T.UW σ₂ r₂)
        (simplexOpen_le_vertex U σ₁ r₁) (simplexOpen_le_vertex U σ₂ r₂)
        (hpush_σ σ₁) (hpush_σ σ₂)
        (hcommChart σ₁ r₁) (hcommChart σ₂ r₂) (hres_comm σ₁ σ₂ h)
      have hFW_eq' : restrictFrobLift κ p (hpush_σ σ₂) (resW σ₁ σ₂ h)
          (etale_presheaf_map_of_isAffineOpen (haffW σ₁) (haffW σ₂)
            (simplexOpen_le_of_range_subset T.UW σ₁ σ₂ h))
          (res σ₁ σ₂ h) (hres_comm σ₁ σ₂ h) (FW σ₁ r₁) = FW σ₂ r₂ := hFW_eq
      rw [← hFW_eq']
      exact restrictFrobLift_spec κ p (hpush_σ σ₂) (resW σ₁ σ₂ h)
        (etale_presheaf_map_of_isAffineOpen (haffW σ₁) (haffW σ₂)
          (simplexOpen_le_of_range_subset T.UW σ₁ σ₂ h))
        (res σ₁ σ₂ h) (hres_comm σ₁ σ₂ h) (FW σ₁ r₁) x
    cocycle := coc
    cocycle_self := fun σ r ↦ (hcoc_uniq σ r r 1 (by simp)).symm
    cocycle_mul := fun σ r s t ↦ hcoc_uniq σ r t (coc σ r s * coc σ s t) (by
      rw [Units.val_mul, mul_smul, ← hcoc_spec σ s t, ← hcoc_spec σ r s])
    cocycle_nat := fun σ₁ σ₂ h r₁ s₁ r₂ s₂ hr hs ↦ by
      let _ := algK σ₁; let _ := algK σ₂
      let u : Γ(X, simplexOpen U σ₂)ˣ :=
        Units.map (res σ₁ σ₂ h).toRingHom.toMonoidHom (coc σ₁ r₁ s₁)
      change (u : Γ(X, simplexOpen U σ₂)) = (coc σ₂ r₂ s₂ : Γ(X, simplexOpen U σ₂))
      refine congrArg Units.val (hcoc_uniq σ₂ r₂ s₂ u ?_)
      have hmap := congrArg
        (N.obj.presheaf.map (homOfLE (simplexOpen_le_of_range_subset U σ₁ σ₂ h)).op)
        (hcoc_spec σ₁ r₁ s₁)
      rw [N.obj.map_smul] at hmap
      have h1 := trivializationGenerator_map_eq_of_eq N T.V T.triv
        (simplexOpen_le_of_range_subset U σ₁ σ₂ h) hr
        ((simplexOpen_le_vertex U σ₁ r₁).trans (T.hle (σ₁ r₁)))
        ((simplexOpen_le_vertex U σ₂ r₂).trans (T.hle (σ₂ r₂)))
      have h2 := trivializationGenerator_map_eq_of_eq N T.V T.triv
        (simplexOpen_le_of_range_subset U σ₁ σ₂ h) hs
        ((simplexOpen_le_vertex U σ₁ s₁).trans (T.hle (σ₁ s₁)))
        ((simplexOpen_le_vertex U σ₂ s₂).trans (T.hle (σ₂ s₂)))
      rw [h1, h2] at hmap
      exact hmap }

end W2LiftCover

/-! ### 2. Identifying Bicomplex Rows with Čech Cohomology and Frobenius Descent -/

section GeometricFrobeniusDescent

private lemma zsmul_neg_one_pow_eq_smul {R : Type u} [CommRing R] {M : Type u}
    [AddCommGroup M] [Module R M] (r : ℕ) (x : M) :
    ((-1 : ℤ) ^ r) • x = ((-1 : R) ^ r) • x := by
  rw [← Int.cast_smul_eq_zsmul R ((-1 : ℤ) ^ r) x]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]

private lemma moduleCat_sum_zsmul_comp_apply {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
    {ι : Type*} [Fintype ι] (c : ι → ℤ) (f : ι → (M ⟶ N)) (z : M) :
    (∑ i : ι, c i • f i).hom z = ∑ i : ι, c i • (f i).hom z := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ModuleCat.hom_zsmul, LinearMap.smul_apply]

private lemma row_d_eq {R : Type u} [CommRing R]
    (B : BicomplexHomology.CochainBicomplex R) (b k : ℕ) :
    (B.row b).d k (k + 1) = B.dh k b := by
  change (CochainComplex.of (fun a ↦ B.X a b) (fun a ↦ B.dh a b)
    (fun a ↦ B.dh_comp_dh a b)).d k (k + 1) = B.dh k b
  exact CochainComplex.of_d (V := ModuleCat.{u} R) (fun a ↦ B.X a b) (fun a ↦ B.dh a b) k

private lemma tensorSectionsEquivOfNonvanishing_naturality {X : Scheme.{u}}
    (F : X.Modules) [F.IsQuasicoherent] (M : InvertibleSheaf X)
    {U₁ U₂ : X.Opens} (h21 : U₂ ≤ U₁)
    (g₁ : Γ(M.obj, U₁)) (hg₁ : M.obj.nonvanishingLocus g₁ = U₁)
    (g₂ : Γ(M.obj, U₂)) (hg₂ : M.obj.nonvanishingLocus g₂ = U₂)
    (c : Γ(X, U₂)) (hgc : M.obj.presheaf.map (homOfLE h21).op g₁ = c • g₂)
    (s₁ : Γ(F, U₁)) :
    tensorSectionsEquivOfNonvanishing F M.obj g₂ hg₂ (c • F.presheaf.map (homOfLE h21).op s₁) =
      (F ⊗ M.obj).presheaf.map (homOfLE h21).op
        (tensorSectionsEquivOfNonvanishing F M.obj g₁ hg₁ s₁) := by
  rw [tensorSectionsEquivOfNonvanishing_apply, tensorSectionsEquivOfNonvanishing_apply,
    Scheme.Modules.presheaf_map_sectionsFunctor_μ_tmul F M.obj (homOfLE h21) s₁ g₁, hgc]
  let t₁ : Γ(F, U₂) := F.presheaf.map (homOfLE h21).op s₁
  have ht : (c • t₁) ⊗ₜ[Γ(X, U₂)] g₂ = t₁ ⊗ₜ[Γ(X, U₂)] (c • g₂) := by
    have h1 := TensorProduct.smul_tmul_smul (R := Γ(X, U₂)) c (1 : Γ(X, U₂)) t₁ g₂
    have h2 := TensorProduct.smul_tmul_smul (R := Γ(X, U₂)) (1 : Γ(X, U₂)) c t₁ g₂
    rw [one_smul, mul_one] at h1
    rw [one_smul, one_mul] at h2
    exact h1.trans h2.symm
  exact congrArg (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor U₂) F M.obj) ht

private lemma twisted_cech_term_eq
    (κ : Type u) [Field κ] {X : Scheme.{u}} [X.Over (Spec (.of κ))]
    (b : ℕ) [(extDiff κ X b).IsQuasicoherent] (M : InvertibleSheaf X)
    (U₁ U₂ : X.affineOpens) (h21 : U₂.1 ≤ U₁.1)
    (g₁ : Γ(M.obj, U₁.1)) (hg₁ : M.obj.nonvanishingLocus g₁ = U₁.1)
    (g₂ : Γ(M.obj, U₂.1)) (hg₂ : M.obj.nonvanishingLocus g₂ = U₂.1)
    (c : Γ(X, U₂.1)) (hgc : M.obj.presheaf.map (homOfLE h21).op g₁ = c • g₂)
    (ω : let _ : Algebra κ Γ(X, U₁.1) :=
        ((X.baseRingToStructurePresheaf κ).app (op U₁.1)).hom.toAlgebra
      ↥(⋀[Γ(X, U₁.1)]^b Ω[Γ(X, U₁.1)⁄κ])) :
    let _ : Algebra κ Γ(X, U₁.1) :=
      ((X.baseRingToStructurePresheaf κ).app (op U₁.1)).hom.toAlgebra
    let _ : Algebra κ Γ(X, U₂.1) :=
      ((X.baseRingToStructurePresheaf κ).app (op U₂.1)).hom.toAlgebra
    tensorSectionsEquivOfNonvanishing (extDiff κ X b) M.obj g₂ hg₂
        (exteriorDifferentialsSectionsEquiv κ X b U₂
          (c • mapExteriorGraded (resAlgHom κ X U₁.1 U₂.1 h21) b ω)) =
      (extDiff κ X b ⊗ M.obj).presheaf.map (homOfLE h21).op
        (tensorSectionsEquivOfNonvanishing (extDiff κ X b) M.obj g₁ hg₁
          (exteriorDifferentialsSectionsEquiv κ X b U₁ ω)) := by
  let _ : Algebra κ Γ(X, U₁.1) := ((X.baseRingToStructurePresheaf κ).app (op U₁.1)).hom.toAlgebra
  let _ : Algebra κ Γ(X, U₂.1) := ((X.baseRingToStructurePresheaf κ).app (op U₂.1)).hom.toAlgebra
  have h1 :
      exteriorDifferentialsSectionsEquiv κ X b U₂
          (c • mapExteriorGraded (resAlgHom κ X U₁.1 U₂.1 h21) b ω) =
        c • (extDiff κ X b).presheaf.map (homOfLE h21).op
          (exteriorDifferentialsSectionsEquiv κ X b U₁ ω) :=
    (map_smul (exteriorDifferentialsSectionsEquiv κ X b U₂) c _).trans
      (congrArg (c • ·) (exteriorDifferentialsSectionsEquiv_naturality κ X b U₁ U₂ h21 ω).symm)
  exact (congrArg (tensorSectionsEquivOfNonvanishing (extDiff κ X b) M.obj g₂ hg₂) h1).trans
    (tensorSectionsEquivOfNonvanishing_naturality (extDiff κ X b) M h21 g₁ hg₁ g₂ hg₂ c hgc
      (exteriorDifferentialsSectionsEquiv κ X b U₁ ω))

private noncomputable def cechPiEquiv (κ : Type u) [Field κ] {X : Scheme.{u}} {m : ℕ}
    (U : Fin m → X.Opens) (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} κ) (k : ℕ) :
    ((cechComplexFunctor (fun i : ULift.{u} (Fin m) ↦ U i.down)).obj P).X k ≃ₗ[κ]
      (∀ τ : Fin (k + 1) → ULift.{u} (Fin m),
        P.obj (op (∏ᶜ fun j : Fin (k + 1) ↦ U (τ j).down))) :=
  (ModuleCat.piIsoPi (fun τ : Fin (k + 1) → ULift.{u} (Fin m) ↦
    P.obj (op (∏ᶜ fun j : Fin (k + 1) ↦ U (τ j).down)))).toLinearEquiv

private noncomputable def cechDegEquiv (κ : Type u) [Field κ] {X : Scheme.{u}} {m : ℕ}
    (U : Fin m → X.Opens) (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} κ)
    {k : ℕ} {A : Type u} [AddCommGroup A] {F : (Fin (k + 1) → Fin m) → Type u}
    [∀ σ, AddCommGroup (F σ)]
    (eD : A ≃+ (∀ σ : Fin (k + 1) → Fin m, F σ))
    (loc : ∀ σ : Fin (k + 1) → Fin m, F σ ≃+ P.obj (op (simplexOpen U σ))) :
    A ≃+ ((cechComplexFunctor (fun i : ULift.{u} (Fin m) ↦ U i.down)).obj P).X k :=
  let ePi := cechPiEquiv κ U P k
  eD.trans
    { toFun := fun f ↦ ePi.symm (fun τ ↦ loc (ULift.down ∘ τ) (f (ULift.down ∘ τ)))
      invFun := fun z σ ↦ (loc σ).symm (ePi z (ULift.up ∘ σ))
      left_inv := fun f ↦ by
        funext σ
        have h1 := LinearEquiv.apply_symm_apply ePi
          (fun τ ↦ loc (ULift.down ∘ τ) (f (ULift.down ∘ τ)))
        exact (congrArg (loc σ).symm (congrFun h1 (ULift.up ∘ σ))).trans
          ((loc σ).symm_apply_apply (f σ))
      right_inv := fun z ↦ by
        apply ePi.injective
        have h1 := LinearEquiv.apply_symm_apply ePi
          (fun τ ↦ loc (ULift.down ∘ τ) ((loc (ULift.down ∘ τ)).symm (ePi z τ)))
        refine h1.trans ?_
        funext τ
        exact (loc (ULift.down ∘ τ)).apply_symm_apply (ePi z τ)
      map_add' := fun f₁ f₂ ↦ by
        apply ePi.injective
        rw [map_add]
        have h12 := LinearEquiv.apply_symm_apply ePi
          (fun τ ↦ loc (ULift.down ∘ τ) ((f₁ + f₂) (ULift.down ∘ τ)))
        have h1 := LinearEquiv.apply_symm_apply ePi
          (fun τ ↦ loc (ULift.down ∘ τ) (f₁ (ULift.down ∘ τ)))
        have h2 := LinearEquiv.apply_symm_apply ePi
          (fun τ ↦ loc (ULift.down ∘ τ) (f₂ (ULift.down ∘ τ)))
        refine h12.trans ((?_ : _ = _).trans (congrArg₂ (· + ·) h1.symm h2.symm))
        funext τ
        exact map_add (loc (ULift.down ∘ τ)) (f₁ (ULift.down ∘ τ)) (f₂ (ULift.down ∘ τ)) }

private lemma cechPiEquiv_cech_d_apply (κ : Type u) [Field κ] {X : Scheme.{u}} {m : ℕ}
    (U : Fin m → X.Opens) (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} κ) (k : ℕ)
    (z : ((cechComplexFunctor (fun i : ULift.{u} (Fin m) ↦ U i.down)).obj P).X k)
    (τu : Fin (k + 2) → ULift.{u} (Fin m)) :
    let τ : Fin (k + 2) → Fin m := ULift.down ∘ τu
    cechPiEquiv κ U P (k + 1)
        ((((cechComplexFunctor (fun i : ULift.{u} (Fin m) ↦ U i.down)).obj P).d k (k + 1)).hom z)
        τu =
      ∑ r : Fin (k + 2), ((-1 : ℤ) ^ (r : ℕ)) •
        (P.map (homOfLE (simplexOpen_le_of_range_subset U (simplexFace τ r) τ
          (range_simplexFace_subset τ r))).op).hom
          (cechPiEquiv κ U P k z (τu ∘ r.succAbove)) := by
  let Uu : ULift.{u} (Fin m) → X.Opens := fun i ↦ U i.down
  let τ : Fin (k + 2) → Fin m := ULift.down ∘ τu
  have hπ : ∀ (n : ℕ)
      (w : ((cechComplexFunctor Uu).obj P).X n)
      (σu : Fin (n + 1) → ULift.{u} (Fin m)),
      (Pi.π (fun a : Fin (n + 1) → ULift.{u} (Fin m) ↦
        P.obj (op (∏ᶜ fun j : Fin (n + 1) ↦ Uu (a j)))) σu).hom w =
      cechPiEquiv κ U P n w σu := by
    intro n w σu
    have hp := congrArg (fun f ↦ f.hom w)
      (ModuleCat.piIsoPi_hom_ker_subtype (fun a : Fin (n + 1) → ULift.{u} (Fin m) ↦
        P.obj (op (∏ᶜ fun j : Fin (n + 1) ↦ Uu (a j)))) σu)
    exact hp.symm
  rw [← hπ (k + 1) _ τu]
  have hd := congrArg (fun f ↦ f.hom z)
    (TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_π Uu P k τu)
  change ((((cechComplexFunctor Uu).obj P).d k (k + 1)) ≫ Pi.π _ τu).hom z = _
  refine hd.trans ?_
  let Mprod : ModuleCat.{u} κ :=
    ∏ᶜ fun a : Fin (k + 1) → ULift.{u} (Fin m) ↦
      P.obj (op (∏ᶜ fun j : Fin (k + 1) ↦ Uu (a j)))
  let z0 : Mprod := z
  have hsum := moduleCat_sum_zsmul_comp_apply
    (c := fun r : Fin (k + 2) ↦ (-1 : ℤ) ^ (r : ℕ))
    (f := fun r : Fin (k + 2) ↦
      Pi.π (fun a : Fin (k + 1) → ULift.{u} (Fin m) ↦
        P.obj (op (∏ᶜ fun j : Fin (k + 1) ↦ Uu (a j)))) (τu ∘ r.succAbove) ≫
      P.map (Pi.lift fun j ↦ Pi.π (fun i ↦ Uu (τu i)) (r.succAbove j)).op) z0
  refine hsum.trans (Finset.sum_congr rfl fun r _ ↦ congrArg (((-1 : ℤ) ^ (r : ℕ)) • ·) ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hπ k z (τu ∘ r.succAbove)]
  have hmor :
      (Pi.lift fun j : Fin (k + 1) ↦ Pi.π (fun i : Fin (k + 2) ↦ Uu (τu i)) (r.succAbove j)) =
      homOfLE (simplexOpen_le_of_range_subset U (simplexFace τ r) τ
        (range_simplexFace_subset τ r)) :=
    Subsingleton.elim _ _
  exact congrArg (fun f ↦ (P.map f.op).hom (cechPiEquiv κ U P k z (τu ∘ r.succAbove))) hmor

/-- Generic comparison between the Čech complex of `Ω^b_{X/κ} ⊗ M` on a cover `U : Fin m → X.Opens`
and an explicit `CochainComplex (ModuleCat.{u} κ) ℕ` whose `a`-th term is
`∀ σ : Fin (a + 1) → Fin m, ⋀[Γ(X, U_σ)]^b Ω[Γ(X, U_σ)⁄κ]` with twisted horizontal differential. -/
private lemma subsingleton_cohomology_iff_twisted_cech
    (κ : Type u) [Field κ] {X : Scheme.{u}} [X.Over (Spec (.of κ))]
    {m : ℕ} (U : Fin m → X.Opens)
    (hU_aff : ∀ s : Finset (Fin m), s.Nonempty → IsAffineOpen (s.inf U))
    (hcov : ⨆ i, U i = ⊤) (b : ℕ) [(extDiff κ X b).IsQuasicoherent]
    (M : InvertibleSheaf X)
    (g : ∀ i : Fin m, Γ(M.obj, U i))
    (hg : ∀ i : Fin m, M.obj.nonvanishingLocus (g i) = U i)
    (c : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m), Fin (a + 1) → Fin (a + 1) → Γ(X, simplexOpen U σ))
    (hc : ∀ {a : ℕ} (σ : Fin (a + 1) → Fin m) (r s : Fin (a + 1)),
      M.obj.presheaf.map (homOfLE (simplexOpen_le_vertex U σ r)).op (g (σ r)) =
        c σ r s • M.obj.presheaf.map (homOfLE (simplexOpen_le_vertex U σ s)).op (g (σ s)))
    (D : CochainComplex (ModuleCat.{u} κ) ℕ)
    (eD : ∀ a : ℕ,
      D.X a ≃+ (∀ σ : Fin (a + 1) → Fin m,
        let _ : Algebra κ Γ(X, simplexOpen U σ) :=
          ((X.baseRingToStructurePresheaf κ).app (op (simplexOpen U σ))).hom.toAlgebra
        ↥(⋀[Γ(X, simplexOpen U σ)]^b Ω[Γ(X, simplexOpen U σ)⁄κ])))
    (hdD : ∀ (a : ℕ) (x : D.X a) (τ : Fin (a + 2) → Fin m),
      let _ : Algebra κ Γ(X, simplexOpen U τ) :=
        ((X.baseRingToStructurePresheaf κ).app (op (simplexOpen U τ))).hom.toAlgebra
      eD (a + 1) ((D.d a (a + 1)).hom x) τ =
        ∑ r : Fin (a + 2),
          let _ : Algebra κ Γ(X, simplexOpen U (simplexFace τ r)) :=
            ((X.baseRingToStructurePresheaf κ).app
              (op (simplexOpen U (simplexFace τ r)))).hom.toAlgebra
          ((-1 : ℤ) ^ (r : ℕ)) •
            (c τ (r.succAbove 0) 0 •
              mapExteriorGraded
                (resAlgHom κ X (simplexOpen U (simplexFace τ r)) (simplexOpen U τ)
                  (simplexOpen_le_of_range_subset U (simplexFace τ r) τ
                    (range_simplexFace_subset τ r)))
                b (eD a x (simplexFace τ r))))
    (a : ℕ) :
    Subsingleton (D.homology a) ↔
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ M.obj) a) := by
  have _ : (extDiff κ X b ⊗ M.obj).IsQuasicoherent := inferInstance
  let Uu : ULift.{u} (Fin m) → X.Opens := fun i ↦ U i.down
  have hUu_aff : ∀ s : Finset (ULift.{u} (Fin m)), s.Nonempty → IsAffineOpen (s.inf Uu) := by
    classical
    intro s hs
    have hinf : s.inf Uu = (s.image ULift.down).inf U := by
      rw [Finset.inf_image]
      rfl
    rw [hinf]
    exact hU_aff (s.image ULift.down) (hs.image ULift.down)
  have hUu_cov : ⨆ i : ULift.{u} (Fin m), Uu i = ⊤ := by
    refine le_antisymm le_top (hcov.symm.le.trans ?_)
    exact iSup_le fun i ↦ le_iSup Uu (ULift.up i)
  let P := (Scheme.Modules.sectionsBasePresheafFunctor κ).obj (extDiff κ X b ⊗ M.obj)
  let C := (cechComplexFunctor Uu).obj P
  have hC_coh : Subsingleton (C.homology a) ↔
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ M.obj) a) :=
    (Scheme.Modules.homologyCechComplexLinearEquiv Uu hUu_aff hUu_cov
      (extDiff κ X b ⊗ M.obj) a).toEquiv.subsingleton_congr
  rw [← hC_coh]
  have haffσ : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin m), IsAffineOpen (simplexOpen U σ) := by
    classical
    intro k σ
    have heq : simplexOpen U σ = (Finset.univ.image σ).inf U := by
      dsimp only [simplexOpen]
      simpa using CompleteLattice.finite_product_eq_finset_image_inf U σ
    rw [heq]
    exact hU_aff (Finset.univ.image σ) (Finset.univ_nonempty.image σ)
  let affσ : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin m), X.affineOpens :=
    fun σ ↦ ⟨simplexOpen U σ, haffσ σ⟩
  let gσ : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin m), Γ(M.obj, simplexOpen U σ) := fun σ ↦
    M.obj.presheaf.map (homOfLE (simplexOpen_le_vertex U σ 0)).op (g (σ 0))
  have hgσ : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin m),
      M.obj.nonvanishingLocus (gσ σ) = simplexOpen U σ :=
    fun σ ↦ by
      rw [Scheme.Modules.nonvanishingLocus_map, hg (σ 0),
        inf_eq_left.mpr (simplexOpen_le_vertex U σ 0)]
  let locEquiv : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin m),
      (let _ : Algebra κ Γ(X, simplexOpen U σ) :=
        ((X.baseRingToStructurePresheaf κ).app (op (simplexOpen U σ))).hom.toAlgebra
      ↥(⋀[Γ(X, simplexOpen U σ)]^b Ω[Γ(X, simplexOpen U σ)⁄κ])) ≃+
        P.obj (op (simplexOpen U σ)) := fun σ ↦
    let _ : Algebra κ Γ(X, simplexOpen U σ) :=
      ((X.baseRingToStructurePresheaf κ).app (op (simplexOpen U σ))).hom.toAlgebra
    ((exteriorDifferentialsSectionsEquiv κ X b (affσ σ)).trans
      (tensorSectionsEquivOfNonvanishing (extDiff κ X b) M.obj (gσ σ) (hgσ σ))).toAddEquiv
  let eDeg (k : ℕ) : D.X k ≃+ C.X k := cechDegEquiv κ U P (eD k) (fun σ ↦ locEquiv σ)
  refine subsingleton_homology_iff_of_addEquiv D C eDeg (fun k x ↦ ?_) a
  apply (cechPiEquiv κ U P (k + 1)).injective
  funext τu
  let τ : Fin (k + 2) → Fin m := ULift.down ∘ τu
  have hLHS : cechPiEquiv κ U P (k + 1) (eDeg (k + 1) ((D.d k (k + 1)).hom x)) τu =
      locEquiv τ (eD (k + 1) ((D.d k (k + 1)).hom x) τ) :=
    congrFun (LinearEquiv.apply_symm_apply (cechPiEquiv κ U P (k + 1)) _) τu
  have hRHS := cechPiEquiv_cech_d_apply κ U P k (eDeg k x) τu
  rw [hLHS, hRHS, hdD k x τ, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_zsmul]
  congr 1
  have hev : cechPiEquiv κ U P k (eDeg k x) (τu ∘ r.succAbove) =
      locEquiv (simplexFace τ r) (eD k x (simplexFace τ r)) :=
    congrFun (LinearEquiv.apply_symm_apply (cechPiEquiv κ U P k) _) (τu ∘ r.succAbove)
  rw [hev]
  refine twisted_cech_term_eq κ b M (affσ (simplexFace τ r)) (affσ τ)
    (simplexOpen_le_of_range_subset U (simplexFace τ r) τ (range_simplexFace_subset τ r))
    (gσ (simplexFace τ r)) (hgσ (simplexFace τ r)) (gσ τ) (hgσ τ) (c τ (r.succAbove 0) 0) ?_
    (eD k x (simplexFace τ r))
  dsimp only [gσ]
  rw [← ConcreteCategory.comp_apply, ← M.obj.presheaf.map_comp, ← op_comp]
  exact hc τ (r.succAbove 0) 0

private noncomputable def w2CoverCocycleVal
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of κ))]
    [IsSeparated (XW ↘ Spec (.of (W2 κ p)))] [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (N : InvertibleSheaf X) (T : TrivializingW2Cover κ p ι N)
    {k : ℕ} (σ : Fin (k + 1) → Fin T.m) (r s : Fin (k + 1)) :
    Γ(X, simplexOpen (fun i ↦ ι ⁻¹ᵁ T.UW i) σ) :=
  ((mkW2Cover κ p d ι hpb N T).cocycle σ r s).val

private lemma frob_descent_L_row_iff
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of κ))]
    [IsSeparated (XW ↘ Spec (.of (W2 κ p)))] [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (N : InvertibleSheaf X) (T : TrivializingW2Cover κ p ι N)
    (hU_aff : ∀ s : Finset (Fin T.m), s.Nonempty → IsAffineOpen (s.inf (fun i ↦ ι ⁻¹ᵁ T.UW i)))
    (g : ∀ i : Fin T.m, Γ(N.obj, ι ⁻¹ᵁ T.UW i))
    (hg : ∀ i : Fin T.m, N.obj.nonvanishingLocus (g i) = ι ⁻¹ᵁ T.UW i)
    (hcN : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin T.m) (r s : Fin (k + 1)),
      N.obj.presheaf.map (homOfLE (simplexOpen_le_vertex (fun i ↦ ι ⁻¹ᵁ T.UW i) σ r)).op
          (g (σ r)) =
        w2CoverCocycleVal κ p d ι hpb N T σ r s •
          N.obj.presheaf.map (homOfLE (simplexOpen_le_vertex (fun i ↦ ι ⁻¹ᵁ T.UW i) σ s)).op
            (g (σ s)))
    (b a : ℕ) :
    Subsingleton (((L (mkW2Cover κ p d ι hpb N T)).row b).homology a) ↔
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ (N.npow p).obj) a) := by
  have _ : Smooth (X ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of κ))
  let C := mkW2Cover κ p d ι hpb N T
  let U : Fin T.m → X.Opens := fun i ↦ ι ⁻¹ᵁ T.UW i
  have _ : (extDiff κ X b).IsQuasicoherent := isQuasicoherent_extDiff κ X b
  let gp (i : Fin T.m) : Γ((N.npow p).obj, U i) := N.npowSection p (U i) (g i)
  have hgp (i : Fin T.m) : (N.npow p).obj.nonvanishingLocus (gp i) = U i := by
    rw [InvertibleSheaf.nonvanishingLocus_npowSection_of_pos N (Fact.out : p.Prime).pos, hg i]
  have hcNp : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin T.m) (r s : Fin (k + 1)),
      (N.npow p).obj.presheaf.map (homOfLE (simplexOpen_le_vertex U σ r)).op (gp (σ r)) =
        (w2CoverCocycleVal κ p d ι hpb N T σ r s ^ p) •
          (N.npow p).obj.presheaf.map (homOfLE (simplexOpen_le_vertex U σ s)).op (gp (σ s)) := by
    intro k σ r s
    simp only [gp, InvertibleSheaf.map_npowSection]
    rw [hcN σ r s, npowSection_smul]
  refine subsingleton_cohomology_iff_twisted_cech κ U hU_aff T.hcover b (N.npow p) gp hgp
    (fun σ r s ↦ w2CoverCocycleVal κ p d ι hpb N T σ r s ^ p) hcNp
    ((L C).row b) (fun _ ↦ AddEquiv.refl _) (fun k x τ ↦ ?_) a
  rw [row_d_eq]
  change ∑ r : Fin (k + 2), (-1 : κ) ^ (r : ℕ) •
      ((⟨(C.cocycle τ (r.succAbove 0) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
        mapExteriorGraded (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r)) b
          (x (simplexFace τ r))) = _
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← zsmul_neg_one_pow_eq_smul]
  rfl

private lemma dhK_eK_apply
    {κ : Type u} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {d m : ℕ} (C : W2Cover κ p d m) (b k : ℕ)
    (x : ((K C).row b).X k) (τ : Fin (k + 2) → Fin m) :
    exteriorPowerFrobTwistEquiv κ p (C.B τ) b (((K C).row b).d k (k + 1) x τ) =
      ∑ r : Fin (k + 2), ((-1 : ℤ) ^ (r : ℕ)) •
        ((C.cocycle τ (r.succAbove 0) 0 : C.B τ) •
          mapExteriorGraded (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r)) b
            (exteriorPowerFrobTwistEquiv κ p (C.B (simplexFace τ r)) b (x (simplexFace τ r)))) := by
  rw [row_d_eq]
  change exteriorPowerFrobTwistEquiv κ p (C.B τ) b
      (∑ r : Fin (k + 2), (-1 : κ) ^ (r : ℕ) •
        ((⟨(C.cocycle τ (r.succAbove 0) 0 : C.B τ)⟩ : FrobTwist κ p (C.B τ)) •
          mapExteriorGraded
            (frobTwistMap κ p (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r))) b
            (x (simplexFace τ r)))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← zsmul_neg_one_pow_eq_smul, map_zsmul]
  congr 1
  rw [map_smulₛₗ]
  change (C.cocycle τ (r.succAbove 0) 0 : C.B τ) •
    exteriorPowerFrobTwistEquiv κ p (C.B τ) b
      (mapExteriorGraded
        (frobTwistMap κ p (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r))) b
        (x (simplexFace τ r))) = _
  rw [exteriorPowerFrobTwistEquiv_naturality κ p
    (C.res (simplexFace τ r) τ (range_simplexFace_subset τ r)) b (x (simplexFace τ r))]

private lemma frob_descent_K_row_iff
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    {X XW : Scheme.{u}} [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (d : ℕ) [SmoothOfRelativeDimension d (X ↘ Spec (.of κ))]
    [IsSeparated (XW ↘ Spec (.of (W2 κ p)))] [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (N : InvertibleSheaf X) (T : TrivializingW2Cover κ p ι N)
    (hU_aff : ∀ s : Finset (Fin T.m), s.Nonempty → IsAffineOpen (s.inf (fun i ↦ ι ⁻¹ᵁ T.UW i)))
    (g : ∀ i : Fin T.m, Γ(N.obj, ι ⁻¹ᵁ T.UW i))
    (hg : ∀ i : Fin T.m, N.obj.nonvanishingLocus (g i) = ι ⁻¹ᵁ T.UW i)
    (hcN : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin T.m) (r s : Fin (k + 1)),
      N.obj.presheaf.map (homOfLE (simplexOpen_le_vertex (fun i ↦ ι ⁻¹ᵁ T.UW i) σ r)).op
          (g (σ r)) =
        w2CoverCocycleVal κ p d ι hpb N T σ r s •
          N.obj.presheaf.map (homOfLE (simplexOpen_le_vertex (fun i ↦ ι ⁻¹ᵁ T.UW i) σ s)).op
            (g (σ s)))
    (b a : ℕ) :
    Subsingleton (((K (mkW2Cover κ p d ι hpb N T)).row b).homology a) ↔
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ N.obj) a) := by
  have _ : Smooth (X ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of κ))
  let C := mkW2Cover κ p d ι hpb N T
  let U : Fin T.m → X.Opens := fun i ↦ ι ⁻¹ᵁ T.UW i
  have _ : (extDiff κ X b).IsQuasicoherent := isQuasicoherent_extDiff κ X b
  let eK (k : ℕ) :
      ((K C).row b).X k ≃+
        (∀ σ : Fin (k + 1) → Fin T.m,
          let _ : Algebra κ Γ(X, simplexOpen U σ) :=
            ((X.baseRingToStructurePresheaf κ).app (op (simplexOpen U σ))).hom.toAlgebra
          ↥(⋀[Γ(X, simplexOpen U σ)]^b Ω[Γ(X, simplexOpen U σ)⁄κ])) :=
    { toFun := fun f σ ↦ exteriorPowerFrobTwistEquiv κ p (C.B σ) b (f σ)
      invFun := fun f σ ↦ (exteriorPowerFrobTwistEquiv κ p (C.B σ) b).symm (f σ)
      left_inv := fun f ↦ funext fun σ ↦
        (exteriorPowerFrobTwistEquiv κ p (C.B σ) b).symm_apply_apply (f σ)
      right_inv := fun f ↦ funext fun σ ↦
        (exteriorPowerFrobTwistEquiv κ p (C.B σ) b).apply_symm_apply (f σ)
      map_add' := fun f₁ f₂ ↦ funext fun σ ↦ map_add _ (f₁ σ) (f₂ σ) }
  exact subsingleton_cohomology_iff_twisted_cech κ U hU_aff T.hcover b N g hg
    (fun σ r s ↦ w2CoverCocycleVal κ p d ι hpb N T σ r s) hcN
    ((K C).row b) eK (fun k x τ ↦ dhK_eK_apply C b k x τ) a

/-- **Geometric Deligne–Illusie Frobenius Descent**: if `X` is a smooth quasi-compact `κ`-scheme of
relative dimension `d < p` admitting a smooth separated `W₂(κ)`-lift `XW`, and `N` is an invertible
sheaf on `X` such that `H^a(X, Ω^b_{X/κ} ⊗ N^{⊗ p}) = 0` for all `a + b = n`, then
`H^a(X, Ω^b_{X/κ} ⊗ N) = 0` for all `a + b = n`. -/
theorem frob_descent_cohomology_of_w2Lift
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (X XW : Scheme.{u}) [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (d : ℕ) (hd : d < p)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of κ))] [CompactSpace X]
    [IsSeparated (XW ↘ Spec (.of (W2 κ p)))] [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (N : InvertibleSheaf X) (n : ℕ)
    (hNp : ∀ a b : ℕ, a + b = n →
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ (N.npow p).obj) a)) :
    ∀ a b : ℕ, a + b = n →
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ N.obj) a) := by
  have _ : Smooth (X ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of κ))
  have _ : IsAffineHom (pullback.diagonal (terminal.from XW)) :=
    isAffineHom_diagonal_terminal_of_isSeparated_over_spec (W2 κ p)
  have _ : IsAffineHom ι := MorphismProperty.of_isPullback hpb.flip inferInstance
  obtain ⟨T⟩ := exists_trivializingW2Cover κ p ι hpb N
  let U : Fin T.m → X.Opens := fun i ↦ ι ⁻¹ᵁ T.UW i
  have hU_aff : ∀ s : Finset (Fin T.m), s.Nonempty → IsAffineOpen (s.inf U) :=
    fun s hs ↦ ι.isAffineOpen_finset_inf_preimage
      (fun t ht ↦ IsAffineOpen.finset_inf t ht fun i _ ↦ T.hUW_aff i) s hs
  let g (i : Fin T.m) : Γ(N.obj, U i) :=
    N.obj.presheaf.map (homOfLE (T.hle i)).op
      (Scheme.Modules.trivializationGenerator N.obj (T.triv i))
  have hg (i : Fin T.m) : N.obj.nonvanishingLocus (g i) = U i := by
    rw [Scheme.Modules.nonvanishingLocus_map,
      Scheme.Modules.nonvanishingLocus_trivializationGenerator, inf_eq_left.mpr (T.hle i)]
  have hcN : ∀ {k : ℕ} (σ : Fin (k + 1) → Fin T.m) (r s : Fin (k + 1)),
      N.obj.presheaf.map (homOfLE (simplexOpen_le_vertex U σ r)).op (g (σ r)) =
        w2CoverCocycleVal κ p d ι hpb N T σ r s •
          N.obj.presheaf.map (homOfLE (simplexOpen_le_vertex U σ s)).op (g (σ s)) := by
    intro k σ r s
    have hsp := (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
      (T.triv (σ r)) (T.triv (σ s))
      (homOfLE ((simplexOpen_le_vertex U σ r).trans (T.hle (σ r))))
      (homOfLE ((simplexOpen_le_vertex U σ s).trans (T.hle (σ s))))).choose_spec.1
    change N.obj.presheaf.map _ (N.obj.presheaf.map _ _) =
      _ • N.obj.presheaf.map _ (N.obj.presheaf.map _ _)
    rw [← ConcreteCategory.comp_apply, ← N.obj.presheaf.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← N.obj.presheaf.map_comp, ← op_comp]
    exact hsp
  have hL : ∀ a b : ℕ, a + b = n →
      Subsingleton (((L (mkW2Cover κ p d ι hpb N T)).row b).homology a) :=
    fun a b hab ↦ (frob_descent_L_row_iff κ p d ι hpb N T hU_aff g hg hcN b a).mpr (hNp a b hab)
  have hK := subsingleton_homology_K_row_of_L_rows (mkW2Cover κ p d ι hpb N T) hd n hL
  intro a b hab
  exact (frob_descent_K_row_iff κ p d ι hpb N T hU_aff g hg hcN b a).mp (hK a b hab)

end GeometricFrobeniusDescent

/-! ### 3. Iterated Frobenius Descent and Characteristic-`p` Kodaira–Akizuki–Nakano Vanishing -/

section CharacteristicPKodairaAkizukiNakano

private lemma npow_npow_iso {X : Scheme.{u}} (N : InvertibleSheaf X) (m k : ℕ) :
    Nonempty (((N.npow m).npow k).obj ≅ (N.npow (m * k)).obj) := by
  rw [← LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.mk_npow, InvertibleSheaf.mk_npow,
    InvertibleSheaf.mk_npow, pow_mul]

private lemma frob_descent_iter_of_w2Lift
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (X XW : Scheme.{u}) [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (d : ℕ) (hd : d < p)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of κ))] [CompactSpace X]
    [IsSeparated (XW ↘ Spec (.of (W2 κ p)))] [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (N : InvertibleSheaf X) (n k : ℕ)
    (hNk : ∀ a b : ℕ, a + b = n →
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ (N.npow (p ^ k)).obj) a)) :
    ∀ a b : ℕ, a + b = n →
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ N.obj) a) := by
  induction k generalizing N with
  | zero =>
    intro a b hab
    have h1 : N.obj ≅ (N.npow (p ^ 0)).obj := by
      have hm : LineBundleClass.mk N = LineBundleClass.mk (N.npow (p ^ 0)) := by
        rw [pow_zero, InvertibleSheaf.mk_npow, pow_one]
      exact (LineBundleClass.mk_eq_mk_iff.mp hm).some
    exact (subsingleton_cohomology_congr (whiskerLeftIso (extDiff κ X b) h1) a).mpr (hNk a b hab)
  | succ k ih =>
    have hstep : ∀ a b : ℕ, a + b = n →
        Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ (N.npow p).obj) a) := by
      refine ih (N.npow p) fun a b hab ↦ ?_
      obtain ⟨e⟩ := npow_npow_iso N p (p ^ k)
      have hpow : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
      let e' : ((N.npow p).npow (p ^ k)).obj ≅ (N.npow (p ^ (k + 1))).obj :=
        e ≪≫ eqToIso (by rw [hpow])
      exact (subsingleton_cohomology_congr (whiskerLeftIso (extDiff κ X b) e') a).mpr (hNk a b hab)
    exact frob_descent_cohomology_of_w2Lift κ p X XW d hd ι hpb N n hstep

/-- **Characteristic-`p` Kodaira–Akizuki–Nakano Vanishing for `W₂(κ)`-Liftable Schemes**
(Deligne–Illusie 1987, Corollaire 2.8): if `X` is a smooth projective scheme of relative dimension
`d < p` over a perfect field `κ` of characteristic `p` admitting a smooth separated `W₂(κ)`-lift
`XW`, and `L` is an ample invertible sheaf on `X`, then:
- `H^a(X, Ω^b_{X/κ} ⊗ L) = 0` for all `b + a > d`, and
- `H^a(X, Ω^b_{X/κ} ⊗ L^∨) = 0` for all `b + a < d`. -/
theorem kodaira_akizuki_nakano_of_w2Lift
    (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [PerfectRing κ p]
    (X XW : Scheme.{u}) [X.Over (Spec (.of κ))] [XW.Over (Spec (.of (W2 κ p)))]
    (d : ℕ) (hd : d < p)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of κ))] [X.IsProjectiveOver κ]
    [IsSeparated (XW ↘ Spec (.of (W2 κ p)))] [Smooth (XW ↘ Spec (.of (W2 κ p)))]
    (ι : X ⟶ XW)
    (hpb : IsPullback ι (X ↘ Spec (.of κ)) (XW ↘ Spec (.of (W2 κ p)))
      (Spec.map (CommRingCat.ofHom (w2ToRing p κ))))
    (L : InvertibleSheaf X) (hL : L.IsAmple) :
    (∀ b a : ℕ, d < b + a →
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ L.obj) a)) ∧
    (∀ b a : ℕ, b + a < d →
      Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b ⊗ L.dual.obj) a)) := by
  have _ : Smooth (X ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of κ))
  have _ : IsProper (X ↘ Spec (.of κ)) := inferInstance
  have _ : QuasiCompact (X ↘ Spec (.of κ)) := inferInstance
  have _ : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of κ))
  have _ : LocallyOfFiniteType (X ↘ Spec (.of κ)) := inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of κ))
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  constructor
  · intro b a hba
    have hpos_m : ∀ b' : Fin (d + 1), ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
        Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b'.1 ⊗ (L.npow m).obj) q) := by
      intro b'
      let E : FiniteLocallyFreeSheaf X :=
        (FiniteLocallyFreeSheaf.exteriorPower X b'.1).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials κ X)
      have hEobj : E.obj = extDiff κ X b'.1 := by
        rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
          FiniteLocallyFreeSheaf.relativeDifferentials_obj]
      have _ : (extDiff κ X b'.1).IsCoherent := hEobj ▸ inferInstance
      exact exists_subsingleton_cohomology_tensor_npow_of_isAmple κ (extDiff κ X b'.1) L hL
    choose m0 hm0 using hpos_m
    let M : ℕ := Finset.univ.sup m0
    have hMle : M ≤ p ^ M :=
      (Nat.lt_two_pow_self (n := M)).le.trans (Nat.pow_le_pow_left hp2 M)
    refine frob_descent_iter_of_w2Lift κ p X XW d hd ι hpb L (a + b) M
      (fun a' b' hab' ↦ ?_) a b rfl
    by_cases hbd : d < b'
    · exact subsingleton_cohomology_of_isZero
        (isZero_tensor_of_isZero_left (isZero_extDiff_of_lt κ X hbd)) a'
    · have hb'lt : b' < d + 1 := by omega
      have ha'pos : 0 < a' := by omega
      exact hm0 ⟨b', hb'lt⟩ (p ^ M)
        ((Finset.le_sup (f := m0) (Finset.mem_univ (⟨b', hb'lt⟩ : Fin (d + 1)))).trans hMle)
        a' ha'pos
  · intro b a hba
    have hneg_m : ∀ b' : Fin (d + 1), ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ q : ℕ, q < d →
        Subsingleton (Scheme.Modules.Cohomology (extDiff κ X b'.1 ⊗ (L.dual.npow m).obj) q) := by
      intro b'
      let E : FiniteLocallyFreeSheaf X :=
        (FiniteLocallyFreeSheaf.exteriorPower X b'.1).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials κ X)
      have hEobj : E.obj = extDiff κ X b'.1 := by
        rw [FiniteLocallyFreeSheaf.exteriorPower_obj_obj,
          FiniteLocallyFreeSheaf.relativeDifferentials_obj]
      simpa only [hEobj] using
        exists_subsingleton_cohomology_tensor_dual_npow_of_smoothProjective κ d E L hL
    choose m0 hm0 using hneg_m
    let M : ℕ := Finset.univ.sup m0
    have hMle : M ≤ p ^ M :=
      (Nat.lt_two_pow_self (n := M)).le.trans (Nat.pow_le_pow_left hp2 M)
    refine frob_descent_iter_of_w2Lift κ p X XW d hd ι hpb L.dual (a + b) M
      (fun a' b' hab' ↦ ?_) a b rfl
    have hb'lt : b' < d + 1 := by omega
    have ha'lt : a' < d := by omega
    exact hm0 ⟨b', hb'lt⟩ (p ^ M)
      ((Finset.le_sup (f := m0) (Finset.mem_univ (⟨b', hb'lt⟩ : Fin (d + 1)))).trans hMle)
      a' ha'lt

end CharacteristicPKodairaAkizukiNakano

end AlgebraicGeometry.Cohomology.DeligneIllusie

end
