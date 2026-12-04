/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BridgelandStability.BoundedHeart
public import PaperLib.AlgebraicGeometry.BridgelandStability.Tilting
public import PaperLib.CategoryTheory.Triangulated.DerivedCategory.GrothendieckSmall
public import PaperLib.CategoryTheory.Triangulated.Level

/-!
# Cohomological Generation and Equivalence of `t`-Structures

For a `t`-structure `t` on a triangulated category `D`, this module establishes objectwise graded
truncation isomorphisms, finite cohomological generation by the heart, and Neeman's equivalence
relation on `t`-structures:

1. **Graded truncation isomorphisms and quantitative cohomological generation**: objectwise
   isomorphisms `((t.truncGE m).obj ((t.truncLE m).obj X))⟦m⟧ ≅ t.heart.ι.obj
   ((t.heartCohomology m).obj X)` and `(t.truncGE m).obj ((t.truncLE m).obj X) ≅
   (t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧` for every `X : D` and `m : ℤ`, together
   with finite Postnikov induction placing any `X` with `t.IsGE X a` and `t.IsLE X b` in the
   `(b + 1 - a).toNat`-th thickening of
   `{(t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧ | m ∈ [a, b]}` (and hence in
   `t.heart.triangEnvelope`).
2. **Neeman's equivalence relation `TStructure.AreEquivalent`**: mutual aisle inclusion up to a
   uniform shift `N : ℕ`, its dual coaisle characterization, its `Setoid` structure, invariance of
   `minus`, `plus`, `bounded`, `IsBounded`, and `IsNonDegenerate`, equivalence under integer shifts
   `t.shift k` and Happel–Reiten–Smalø tilts `t.hrsTilt hTF`, and concrete separation and
   non-equivalence witnesses on `DerivedCategory (ModuleCat.{0} ℚ)`.

## Main definitions

* `CategoryTheory.Triangulated.TStructure.truncGELEShiftIsoHeartCohomology`,
  `CategoryTheory.Triangulated.TStructure.truncGELEIsoHeartCohomologyShift`: objectwise graded
  truncation isomorphisms identifying `(t.truncGE m).obj ((t.truncLE m).obj X)` with
  `(t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧`.
* `CategoryTheory.Triangulated.TStructure.AreEquivalent`,
  `CategoryTheory.Triangulated.TStructure.areEquivalentSetoid`: Neeman's equivalence relation on
  `t`-structures and its induced `Setoid`.

## Main results

* `CategoryTheory.Triangulated.TStructure.mem_thickening_heartCohomology_Icc`,
  `CategoryTheory.Triangulated.TStructure.mem_triangEnvelope_heartCohomology_of_bounded`,
  `CategoryTheory.Triangulated.TStructure.mem_triangEnvelope_heart_of_bounded`,
  `CategoryTheory.Triangulated.TStructure.triangEnvelope_heart_eq_top`: quantitative thickening
  bound and triangulated envelope generation of bounded objects by the heart.
* `CategoryTheory.Triangulated.TStructure.AreEquivalent.refl`,
  `CategoryTheory.Triangulated.TStructure.AreEquivalent.symm`,
  `CategoryTheory.Triangulated.TStructure.AreEquivalent.trans`,
  `CategoryTheory.Triangulated.TStructure.areEquivalent_iff_ge`: equivalence-relation properties
  and dual coaisle characterization.
* `CategoryTheory.Triangulated.TStructure.AreEquivalent.minus_eq`,
  `CategoryTheory.Triangulated.TStructure.AreEquivalent.plus_eq`,
  `CategoryTheory.Triangulated.TStructure.AreEquivalent.bounded_eq`,
  `CategoryTheory.Triangulated.TStructure.AreEquivalent.isBounded_iff`,
  `CategoryTheory.Triangulated.TStructure.AreEquivalent.isNonDegenerate_iff`: invariance of
  bounded subcategories, boundedness, and non-degeneracy under equivalence.
* `CategoryTheory.Triangulated.TStructure.areEquivalent_shift`,
  `CategoryTheory.Triangulated.TStructure.areEquivalent_hrsTilt`: equivalence of shifted and
  Happel–Reiten–Smalø tilted `t`-structures.
* `CategoryTheory.Triangulated.TStructure.exists_areEquivalent_ne_derivedCategory_rat`,
  `CategoryTheory.Triangulated.TStructure.exists_not_areEquivalent_derivedCategory_rat`: strictness
  of equivalence vs. equality and non-equivalence witnesses on `DerivedCategory (ModuleCat.{0} ℚ)`.

## References

* A. A. Beilinson, J. Bernstein, P. Deligne, and O. Gabber, *Analyse et topologie sur les espaces
  singuliers. I : Faisceaux pervers*, Astérisque **100** (1982; 2nd ed. 2018).
* D. Happel, I. Reiten, and S. O. Smalø, *Tilting in abelian categories and quasitilted algebras*,
  Mem. Amer. Math. Soc. **120** (1996), no. 575, `doi:10.1090/memo/0575`.
* A. Neeman, *Triangulated Categories*, Annals of Mathematics Studies **148**, Princeton
  University Press (2001), `doi:10.1515/9781400837212`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften **332**, Springer (2005), `doi:10.1007/3-540-27950-4`.
* A. Beligiannis and I. Reiten, *Homological and homotopical aspects of torsion theories*,
  Mem. Amer. Math. Soc. **188** (2007), no. 883, `doi:10.1090/memo/0883`.

## Tags

triangulated category, t-structure, heart, thickening, cohomological generation,
Neeman equivalence, HRS tilt
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Category Limits Pretriangulated Triangulated ZeroObject

universe v u

/-! ### 1. Graded truncation isomorphisms and finite cohomological generation -/

section CohomologicalGeneration

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  (t : TStructure D)

private noncomputable def truncLEShiftIsoTruncLEZero (X : D) (m : ℤ) :
    ((t.truncLE m).obj X)⟦m⟧ ≅ (t.truncLE 0).obj (X⟦m⟧) :=
  let Tsh := (Triangle.shiftFunctor D m).obj ((t.triangleLEGE m (m + 1) (by lia)).obj X)
  have hTsh : Tsh ∈ distTriang D :=
    Triangle.shift_distinguished _ (t.triangleLEGE_distinguished m (m + 1) (by lia) X) m
  have hLE : t.IsLE Tsh.obj₁ 0 := t.isLE_shift ((t.truncLE m).obj X) m m 0 (by lia)
  have hGE : t.IsGE Tsh.obj₃ 1 := t.isGE_shift ((t.truncGE (m + 1)).obj X) (m + 1) m 1 (by lia)
  Triangle.π₁.mapIso
    (t.triangle_iso_exists hTsh (t.triangleLEGE_distinguished 0 1 (by lia) (X⟦m⟧))
      (Iso.refl (X⟦m⟧)) 0 1 hLE hGE
      (by rw [triangleLEGE_obj_obj₁]; infer_instance)
      (by rw [triangleLEGE_obj_obj₃]; infer_instance)
      (by lia)).choose

private noncomputable def truncGEShiftIsoTruncGEZero (W : D) (m : ℤ) :
    ((t.truncGE m).obj W)⟦m⟧ ≅ (t.truncGE 0).obj (W⟦m⟧) :=
  let Tsh := (Triangle.shiftFunctor D m).obj ((t.triangleLEGE (m - 1) m (by lia)).obj W)
  have hTsh : Tsh ∈ distTriang D :=
    Triangle.shift_distinguished _ (t.triangleLEGE_distinguished (m - 1) m (by lia) W) m
  have hLE : t.IsLE Tsh.obj₁ (-1) :=
    t.isLE_shift ((t.truncLE (m - 1)).obj W) (m - 1) m (-1) (by lia)
  have hGE : t.IsGE Tsh.obj₃ 0 := t.isGE_shift ((t.truncGE m).obj W) m m 0 (by lia)
  Triangle.π₃.mapIso
    (t.triangle_iso_exists hTsh (t.triangleLTGE_distinguished 0 (W⟦m⟧))
      (Iso.refl (W⟦m⟧)) (-1) 0 hLE hGE
      (t.isLE_truncLT_obj (W⟦m⟧) 0 (-1) (by lia)) inferInstance (by lia)).choose

/-- Objectwise isomorphism identifying `((t.truncGE m).obj ((t.truncLE m).obj X))⟦m⟧` with
`t.heart.ι.obj ((t.heartCohomology m).obj X)` for every `X : D` and `m : ℤ`, constructed
non-functorially via `t.triangle_iso_exists`. -/
noncomputable def truncGELEShiftIsoHeartCohomology (X : D) (m : ℤ) :
    ((t.truncGE m).obj ((t.truncLE m).obj X))⟦m⟧ ≅
      t.heart.ι.obj ((t.heartCohomology m).obj X) :=
  truncGEShiftIsoTruncGEZero t ((t.truncLE m).obj X) m ≪≫
    (t.truncGE 0).mapIso (truncLEShiftIsoTruncLEZero t X m)

/-- Objectwise isomorphism identifying `(t.truncGE m).obj ((t.truncLE m).obj X)` with the shifted
cohomology object `(t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧`, constructed
non-functorially from `t.truncGELEShiftIsoHeartCohomology`. -/
noncomputable def truncGELEIsoHeartCohomologyShift (X : D) (m : ℤ) :
    (t.truncGE m).obj ((t.truncLE m).obj X) ≅
      (t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧ :=
  (shiftEquiv D m).unitIso.app _ ≪≫
    (shiftFunctor D (-m)).mapIso (t.truncGELEShiftIsoHeartCohomology X m)

private noncomputable def truncLECompTruncLEIso (X : D) (m : ℤ) :
    (t.truncLE (m - 1)).obj ((t.truncLE m).obj X) ≅ (t.truncLE (m - 1)).obj X :=
  (t.truncLEIsoTruncLT (m - 1) m (by lia)).app ((t.truncLE m).obj X) ≪≫
    (t.truncLT m).mapIso ((t.truncLEIsoTruncLT m (m + 1) rfl).app X) ≪≫
    (t.eTruncLTLTIsoLT ((m + 1 : ℤ) : EInt) ((m : ℤ) : EInt)
      (WithBotTop.coe_le_coe.2 (by lia))).app X ≪≫
    (t.truncLEIsoTruncLT (m - 1) m (by lia)).symm.app X

/-- Every object `X : D` with `t.IsGE X a` and `t.IsLE X b` belongs to the `(b + 1 - a).toNat`-th
thickening of `{(t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧ | m ∈ Finset.Icc a b}`. -/
theorem mem_thickening_heartCohomology_Icc (X : D) (a b : ℤ)
    [t.IsGE X a] [t.IsLE X b] :
    (ObjectProperty.ofObj (fun m : Finset.Icc a b ↦
      (t.heart.ι.obj ((t.heartCohomology m.1).obj X))⟦-m.1⟧)).thickening
      (b + 1 - a).toNat X := by
  let P : ObjectProperty D := ObjectProperty.ofObj (fun m : Finset.Icc a b ↦
    (t.heart.ι.obj ((t.heartCohomology m.1).obj X))⟦-m.1⟧)
  -- Step 1: When `b < a`, `X` is zero and lies in the `0`-th thickening.
  by_cases hba : b < a
  · have hk0 : (b + 1 - a).toNat = 0 := by lia
    rw [hk0, P.thickening_zero]
    exact t.isZero X b a hba
  -- Step 2: Build the Postnikov filtration inductively on `(t.truncLE (a - 1 + k)).obj X`.
  · have hstep : ∀ k : ℕ, a - 1 + k ≤ b →
        P.thickening k ((t.truncLE (a - 1 + k)).obj X) := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [P.thickening_zero]
        simpa only [Nat.cast_zero, add_zero] using
          t.isZero_truncLE_obj_of_isGE (a - 1) a (by lia) X
      | succ k ih =>
        intro hkb
        let m : ℤ := a - 1 + (k + 1 : ℕ)
        have hm_mem : m ∈ Finset.Icc a b := Finset.mem_Icc.2 ⟨by lia, hkb⟩
        have hprev : P.thickening k ((t.truncLE (m - 1)).obj X) := by
          have heq : m - 1 = a - 1 + k := by lia
          rw [heq]
          exact ih (by lia)
        have h1 : P.thickening k ((t.truncLE (m - 1)).obj ((t.truncLE m).obj X)) :=
          (P.thickening k).prop_of_iso (truncLECompTruncLEIso t X m).symm hprev
        have h3_base : P ((t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧) :=
          ObjectProperty.ofObj_apply _ (⟨m, hm_mem⟩ : Finset.Icc a b)
        have h3 : P.thickening 1 ((t.truncGE m).obj ((t.truncLE m).obj X)) :=
          (P.thickening 1).prop_of_iso (t.truncGELEIsoHeartCohomologyShift X m).symm
            (P.le_thickening_of_pos Nat.one_pos _ h3_base)
        cases k with
        | zero =>
          have hzero1 : IsZero ((t.truncLE (m - 1)).obj ((t.truncLE m).obj X)) := by
            rwa [P.thickening_zero] at h1
          have hiso23 : IsIso (((t.triangleLEGE (m - 1) m (by lia)).obj
              ((t.truncLE m).obj X)).mor₂) :=
            (Triangle.isZero₁_iff_isIso₂ _
              (t.triangleLEGE_distinguished (m - 1) m (by lia) ((t.truncLE m).obj X))).1 hzero1
          exact (P.thickening 1).prop_of_iso
            (@asIso _ _ _ _ _ hiso23).symm h3
        | succ k' =>
          change P.thickening (k' + 2) ((t.truncLE m).obj X)
          rw [P.thickening_succ_succ']
          exact ObjectProperty.le_retractClosure _ _
            ⟨_, _, _, _, _,
              t.triangleLEGE_distinguished (m - 1) m (by lia) ((t.truncLE m).obj X), h1, h3⟩
    -- Step 3: Evaluate at `k = (b + 1 - a).toNat` and transport along `(t.truncLEι b).app X`.
    have hb_eq : a - 1 + ((b + 1 - a).toNat : ℤ) = b := by lia
    have htrunc : P.thickening (b + 1 - a).toNat ((t.truncLE b).obj X) := by
      have hstep_b := hstep (b + 1 - a).toNat (by lia)
      rwa [hb_eq] at hstep_b
    exact (P.thickening (b + 1 - a).toNat).prop_of_iso (asIso ((t.truncLEι b).app X)) htrunc

/-- Every `t`-bounded object `X` lies in the triangulated envelope of its shifted `t`-cohomology
objects `{(t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧ | m : ℤ}`. -/
theorem mem_triangEnvelope_heartCohomology_of_bounded {X : D} (hX : t.bounded X) :
    (ObjectProperty.ofObj (fun m : ℤ ↦
      (t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧)).triangEnvelope X := by
  rcases hX with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  let b' : ℤ := max a b
  have hb' : t.IsLE X b' := t.isLE_of_le X b b' (le_max_right a b)
  have hpos : 0 < (b' + 1 - a).toNat := by lia
  have hmem := t.mem_thickening_heartCohomology_Icc X a b'
  have hsub : ObjectProperty.ofObj (fun m : Finset.Icc a b' ↦
      (t.heart.ι.obj ((t.heartCohomology m.1).obj X))⟦-m.1⟧) ≤
    ObjectProperty.ofObj (fun m : ℤ ↦
      (t.heart.ι.obj ((t.heartCohomology m).obj X))⟦-m⟧) := by
    rintro _ ⟨m⟩
    exact ObjectProperty.ofObj_apply _ m.1
  exact ObjectProperty.thickening_le_triangEnvelope_of_pos _ hpos X
    (ObjectProperty.monotone_thickening hsub _ X hmem)

/-- Every `t`-bounded object `X` lies in the triangulated envelope of `t.heart`. -/
theorem mem_triangEnvelope_heart_of_bounded {X : D} (hX : t.bounded X) :
    t.heart.triangEnvelope X := by
  have hne : t.heart.Nonempty := ⟨0, t.heart_zero⟩
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_ X
    (t.mem_triangEnvelope_heartCohomology_of_bounded hX)
  rintro _ ⟨m⟩
  exact (t.heart.triangEnvelope.prop_shift_iff_of_isStableUnderShift _ (-m)).2
    (t.heart.le_triangEnvelope _ ((t.heartCohomology m).obj X).property)

/-- When `t` is a bounded `t`-structure (`[t.IsBounded]`), the triangulated envelope of `t.heart` is
all of `D`. -/
theorem triangEnvelope_heart_eq_top [t.IsBounded] :
    t.heart.triangEnvelope = ⊤ := by
  ext X
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  obtain ⟨a, b, ha, hb⟩ := t.exists_isGE_and_isLE X
  exact t.mem_triangEnvelope_heart_of_bounded ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

end CohomologicalGeneration

/-! ### 2. Neeman equivalence of `t`-structures -/

section Equivalence

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Two `t`-structures `t₁, t₂` on `D` *are equivalent* if there exists `N : ℕ` such that
`t₁.IsLE X 0 → t₂.IsLE X N` and `t₂.IsLE X 0 → t₁.IsLE X N` for every `X : D`. -/
@[expose] def AreEquivalent (t₁ t₂ : TStructure D) : Prop :=
  ∃ N : ℕ, ∀ X : D, (t₁.IsLE X 0 → t₂.IsLE X N) ∧ (t₂.IsLE X 0 → t₁.IsLE X N)

/-- Definitional equation for `TStructure.AreEquivalent`. -/
lemma areEquivalent_def (t₁ t₂ : TStructure D) :
    AreEquivalent t₁ t₂ =
      ∃ N : ℕ, ∀ X : D, (t₁.IsLE X 0 → t₂.IsLE X N) ∧ (t₂.IsLE X 0 → t₁.IsLE X N) :=
  rfl

/-- Unfolding characterization of `TStructure.AreEquivalent`. -/
theorem areEquivalent_iff {t₁ t₂ : TStructure D} :
    AreEquivalent t₁ t₂ ↔
      ∃ N : ℕ, ∀ X : D, (t₁.IsLE X 0 → t₂.IsLE X N) ∧ (t₂.IsLE X 0 → t₁.IsLE X N) :=
  Iff.rfl

/-- Equivalence of `t`-structures is reflexive (`N = 0`). -/
@[simp, refl]
theorem AreEquivalent.refl (t : TStructure D) : AreEquivalent t t :=
  ⟨0, fun _ ↦ ⟨id, id⟩⟩

/-- Equivalence of `t`-structures is symmetric. -/
@[symm]
theorem AreEquivalent.symm {t₁ t₂ : TStructure D} (h : AreEquivalent t₁ t₂) :
    AreEquivalent t₂ t₁ := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N, fun X ↦ (hN X).symm⟩

private lemma isLE_add_of_zero_bound {t₁ t₂ : TStructure D} {N : ℕ}
    (h : ∀ X : D, t₁.IsLE X 0 → t₂.IsLE X N) {X : D} {n : ℤ} (hX : t₁.IsLE X n) :
    t₂.IsLE X (n + N) := by
  have hsh : t₁.IsLE (X⟦n⟧) 0 := t₁.isLE_shift X n n 0 (by lia)
  have hsh₂ : t₂.IsLE (X⟦n⟧) N := h (X⟦n⟧) hsh
  exact t₂.isLE_of_shift X (n + N) n N (by lia)

private lemma isGE_sub_of_zero_bound {t₁ t₂ : TStructure D} {N : ℕ}
    (h : ∀ Y : D, t₁.IsGE Y 0 → t₂.IsGE Y (-(N : ℤ))) {Y : D} {n : ℤ} (hY : t₁.IsGE Y n) :
    t₂.IsGE Y (n - N) := by
  have hsh : t₁.IsGE (Y⟦n⟧) 0 := t₁.isGE_shift Y n n 0 (by lia)
  have hsh₂ : t₂.IsGE (Y⟦n⟧) (-(N : ℤ)) := h (Y⟦n⟧) hsh
  exact t₂.isGE_of_shift Y (n - N) n (-(N : ℤ)) (by lia)

/-- Equivalence of `t`-structures is transitive (`N = N₁ + N₂`). -/
@[trans]
theorem AreEquivalent.trans {t₁ t₂ t₃ : TStructure D}
    (h₁₂ : AreEquivalent t₁ t₂) (h₂₃ : AreEquivalent t₂ t₃) :
    AreEquivalent t₁ t₃ := by
  obtain ⟨N₁, h₁⟩ := h₁₂
  obtain ⟨N₂, h₂⟩ := h₂₃
  refine ⟨N₁ + N₂, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩⟩
  · have hmid : t₂.IsLE X N₁ := (h₁ X).1 hX
    simpa only [Nat.cast_add] using isLE_add_of_zero_bound (fun Y ↦ (h₂ Y).1) hmid
  · have hmid : t₂.IsLE X N₂ := (h₂ X).2 hX
    have hout := isLE_add_of_zero_bound (fun Y ↦ (h₁ Y).2) hmid
    exact t₁.isLE_of_le X (N₂ + N₁) (↑(N₁ + N₂)) (by lia)

/-- The equivalence relation `Setoid (TStructure D)` induced by `TStructure.AreEquivalent`. -/
def areEquivalentSetoid : Setoid (TStructure D) where
  r := AreEquivalent
  iseqv := ⟨AreEquivalent.refl, AreEquivalent.symm, AreEquivalent.trans⟩

/-- Projection of `areEquivalentSetoid` onto `TStructure.AreEquivalent`. -/
@[simp]
theorem areEquivalentSetoid_r {t₁ t₂ : TStructure D} :
    (areEquivalentSetoid (D := D)).r t₁ t₂ ↔ AreEquivalent t₁ t₂ :=
  Iff.rfl

private lemma isGE_neg_of_forall_isLE {t₁ t₂ : TStructure D} {N : ℕ}
    (h : ∀ Z : D, t₂.IsLE Z 0 → t₁.IsLE Z N) {Y : D} (hY : t₁.IsGE Y 0) :
    t₂.IsGE Y (-(N : ℤ)) := by
  rw [t₂.isGE_iff_orthogonal (-(N : ℤ) - 1) (-(N : ℤ)) (by lia)]
  intro Z f hZ
  have hZN : t₁.IsLE Z (-(N : ℤ) - 1 + N) := isLE_add_of_zero_bound h hZ
  have hZ₁ : t₁.IsLE Z (-1) := t₁.isLE_of_le Z (-(N : ℤ) - 1 + N) (-1) (by lia)
  exact t₁.zero f (-1) 0 (by lia)

private lemma isLE_of_forall_isGE_neg {t₁ t₂ : TStructure D} {N : ℕ}
    (h : ∀ Z : D, t₂.IsGE Z 0 → t₁.IsGE Z (-(N : ℤ))) {X : D} (hX : t₁.IsLE X 0) :
    t₂.IsLE X N := by
  rw [t₂.isLE_iff_orthogonal N ((N : ℤ) + 1) rfl]
  intro Z f hZ
  have hZ₁ : t₁.IsGE Z 1 := by
    have hZsh : t₁.IsGE Z ((N : ℤ) + 1 - N) := isGE_sub_of_zero_bound h hZ
    exact t₁.isGE_of_ge Z 1 ((N : ℤ) + 1 - N) (by lia)
  exact t₁.zero f 0 1 (by lia)

/-- Dual coaisle characterization of `TStructure.AreEquivalent`: two `t`-structures are equivalent
if and only if their coaisles `ge 0` contain one another up to a uniform shift `-N`. -/
theorem areEquivalent_iff_ge {t₁ t₂ : TStructure D} :
    AreEquivalent t₁ t₂ ↔
      ∃ N : ℕ, ∀ Y : D, (t₁.IsGE Y 0 → t₂.IsGE Y (-(N : ℤ))) ∧
        (t₂.IsGE Y 0 → t₁.IsGE Y (-(N : ℤ))) :=
  ⟨fun ⟨N, hN⟩ ↦ ⟨N, fun _ ↦
    ⟨fun hY ↦ isGE_neg_of_forall_isLE (fun W ↦ (hN W).2) hY,
     fun hY ↦ isGE_neg_of_forall_isLE (fun W ↦ (hN W).1) hY⟩⟩,
   fun ⟨N, hN⟩ ↦ ⟨N, fun _ ↦
    ⟨fun hX ↦ isLE_of_forall_isGE_neg (fun W ↦ (hN W).2) hX,
     fun hX ↦ isLE_of_forall_isGE_neg (fun W ↦ (hN W).1) hX⟩⟩⟩

/-- Equivalent `t`-structures have identical bounded-above subcategories `minus`. -/
theorem AreEquivalent.minus_eq {t₁ t₂ : TStructure D} (h : AreEquivalent t₁ t₂) :
    t₁.minus = t₂.minus := by
  obtain ⟨N, hN⟩ := h
  ext X
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n + N, isLE_add_of_zero_bound (fun Y ↦ (hN Y).1) hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n + N, isLE_add_of_zero_bound (fun Y ↦ (hN Y).2) hn⟩⟩

/-- Equivalent `t`-structures have identical bounded-below subcategories `plus`. -/
theorem AreEquivalent.plus_eq {t₁ t₂ : TStructure D} (h : AreEquivalent t₁ t₂) :
    t₁.plus = t₂.plus := by
  obtain ⟨N, hN⟩ := areEquivalent_iff_ge.1 h
  ext X
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n - N, isGE_sub_of_zero_bound (fun Y ↦ (hN Y).1) hn⟩,
    fun ⟨n, hn⟩ ↦ ⟨n - N, isGE_sub_of_zero_bound (fun Y ↦ (hN Y).2) hn⟩⟩

/-- Equivalent `t`-structures have identical bounded subcategories `bounded`. -/
theorem AreEquivalent.bounded_eq {t₁ t₂ : TStructure D} (h : AreEquivalent t₁ t₂) :
    t₁.bounded = t₂.bounded := by
  simp only [TStructure.bounded, h.plus_eq, h.minus_eq]

/-- Equivalent `t`-structures are simultaneously bounded or unbounded. -/
theorem AreEquivalent.isBounded_iff {t₁ t₂ : TStructure D} (h : AreEquivalent t₁ t₂) :
    t₁.IsBounded ↔ t₂.IsBounded := by
  constructor <;> intro hb <;> refine ⟨?_⟩
  · rw [← h.bounded_eq]
    exact hb.bounded_eq_top
  · rw [h.bounded_eq]
    exact hb.bounded_eq_top

/-- Equivalent `t`-structures are simultaneously non-degenerate or degenerate. -/
theorem AreEquivalent.isNonDegenerate_iff {t₁ t₂ : TStructure D} (h : AreEquivalent t₁ t₂) :
    t₁.IsNonDegenerate ↔ t₂.IsNonDegenerate := by
  obtain ⟨M, hGE⟩ := areEquivalent_iff_ge.1 h
  obtain ⟨N, hLE⟩ := h
  have haux : ∀ {a b : TStructure D},
      (∀ Y : D, b.IsLE Y 0 → a.IsLE Y N) →
      (∀ Y : D, b.IsGE Y 0 → a.IsGE Y (-(M : ℤ))) →
      a.IsNonDegenerate → b.IsNonDegenerate := by
    intro a b hbLE hbGE ha
    refine ⟨fun X hX ↦ ha.isZero_of_forall_isLE fun n ↦ ?_,
      fun X hX ↦ ha.isZero_of_forall_isGE fun n ↦ ?_⟩
    · have hX_sub : b.IsLE X (n - N) := hX (n - N)
      have ha_sub : a.IsLE X (n - N + N) := isLE_add_of_zero_bound hbLE hX_sub
      exact a.isLE_of_le X (n - N + N) n (by lia)
    · have hX_add : b.IsGE X (n + M) := hX (n + M)
      have ha_add : a.IsGE X (n + M - M) := isGE_sub_of_zero_bound hbGE hX_add
      exact a.isGE_of_ge X n (n + M - M) (by lia)
  exact ⟨haux (fun Y ↦ (hLE Y).2) (fun Y ↦ (hGE Y).2),
    haux (fun Y ↦ (hLE Y).1) (fun Y ↦ (hGE Y).1)⟩

/-- Every shifted `t`-structure `t.shift k` (`k : ℤ`) is equivalent to `t` (with bound
`k.natAbs`). -/
theorem areEquivalent_shift (t : TStructure D) (k : ℤ) :
    AreEquivalent t (t.shift k) := by
  refine ⟨k.natAbs, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩⟩
  · rw [← TStructure.le_iff_isLE, shift_le_apply, TStructure.le_iff_isLE]
    exact t.isLE_of_le X 0 ((k.natAbs : ℤ) - k) (by lia)
  · rw [← TStructure.le_iff_isLE, shift_le_apply, TStructure.le_iff_isLE] at hX
    exact t.isLE_of_le X (0 - k) (k.natAbs : ℤ) (by lia)

/-- Every Happel–Reiten–Smalø tilted `t`-structure `t.hrsTilt hTF` is equivalent to `t` (with
bound `N = 1`). -/
theorem areEquivalent_hrsTilt [IsTriangulated D] (t : TStructure D)
    {T F : ObjectProperty t.heart.FullSubcategory}
    (hTF : Abelian.TorsionTheory T F) [Abelian.HasTorsionDecomposition T F] :
    AreEquivalent t (t.hrsTilt hTF) := by
  refine ⟨1, fun X ↦ ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩⟩
  · rw [← TStructure.le_iff_isLE] at hX ⊢
    exact t.le_pred_le_hrsTilt_le hTF (1 : ℤ) X (by simpa using hX)
  · rw [← TStructure.le_iff_isLE] at hX ⊢
    exact t.le_monotone (by lia : (0 : ℤ) ≤ (1 : ℤ)) X (t.hrsTilt_le_le hTF 0 X hX)

end Equivalence

/-! ### 3. Concrete separation witnesses on `DerivedCategory (ModuleCat ℚ)` -/

section Witnesses

/-- On `DerivedCategory (ModuleCat.{0} ℚ)`, the shifted standard `t`-structure `t.shift 1` is
equivalent to `t` yet strictly distinct from `t`. -/
theorem exists_areEquivalent_ne_derivedCategory_rat :
    let _ : HasDerivedCategory.{0} (ModuleCat.{0} ℚ) :=
      PaperLib.ModuleCat.hasDerivedCategory ℚ
    let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
    AreEquivalent t (t.shift 1) ∧ t.shift 1 ≠ t := by
  let _ : HasDerivedCategory.{0} (ModuleCat.{0} ℚ) := PaperLib.ModuleCat.hasDerivedCategory ℚ
  let t : TStructure (DerivedCategory (ModuleCat.{0} ℚ)) := DerivedCategory.TStructure.t
  refine ⟨areEquivalent_shift t 1, fun heq ↦ ?_⟩
  let Q0 := (DerivedCategory.singleFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)
  have hH : t.heart Q0 := derivedCategory_singleFunctor_zero_self_mem_heart ℚ
  obtain ⟨hLE0, hGE0⟩ := (t.mem_heart_iff Q0).1 hH
  have hLE_shift : (t.shift 1).IsLE Q0 0 := heq.symm ▸ hLE0
  rw [← TStructure.le_iff_isLE, shift_le_apply, zero_sub, TStructure.le_iff_isLE] at hLE_shift
  exact derivedCategory_singleFunctor_zero_self_not_isZero ℚ (t.isZero Q0 (-1) 0 (by lia))

/-- On `DerivedCategory (ModuleCat.{0} ℚ)`, there exists a `t`-structure that is not equivalent to
the standard `t`-structure. -/
theorem exists_not_areEquivalent_derivedCategory_rat :
    let _ : HasDerivedCategory.{0} (ModuleCat.{0} ℚ) :=
      PaperLib.ModuleCat.hasDerivedCategory ℚ
    ∃ t' : TStructure (DerivedCategory (ModuleCat.{0} ℚ)),
      ¬ AreEquivalent DerivedCategory.TStructure.t t' := by
  let _ : HasDerivedCategory.{0} (ModuleCat.{0} ℚ) := PaperLib.ModuleCat.hasDerivedCategory ℚ
  obtain ⟨t', ht'⟩ := exists_not_isNonDegenerate
    (C := DerivedCategory (ModuleCat.{0} ℚ))
    ⟨_, derivedCategory_singleFunctor_zero_self_not_isZero ℚ⟩
  exact ⟨t', fun heq ↦ ht' (heq.isNonDegenerate_iff.1 derivedCategory_isNonDegenerate)⟩

end Witnesses

end CategoryTheory.Triangulated.TStructure
