/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.BridgelandStability.BoundedHeart

/-!
# Bridgeland's Heart–Slicing Correspondence and Bounded Derived Reconstruction

Equivalence between Bridgeland pre-stability conditions `σ = (Z, P)` on essentially small
triangulated categories and pairs `(t, Z₀)` consisting of a bounded `t`-structure `t` and an
abelian stability function `Z₀` on `t.heart` satisfying the Harder–Narasimhan property, together
with equivalence transport of abelian stability functions and reconstruction of Bridgeland
pre-stability conditions on `DerivedCategory.Bounded A` via the canonical heart equivalence
(all proved under standard Lean axioms).

## Main definitions

- `PaperLib.CategoryTheory.Triangulated.BridgelandPreStability`:
  `heartStabilityFunction`, `ofHeartStability`, `ofAbelianStability`.
- `PaperLib.CategoryTheory.Triangulated.TStructure`:
  `heartStabilitySlice`, `slicingOfHeartStability`.
- `PaperLib.CategoryTheory.AbelianStabilityFunction`: `ofEquiv`.
- `PaperLib.CategoryTheory.Triangulated`: `boundedDerivedHeartEquiv`.

## Main results

- `PaperLib.CategoryTheory.Triangulated.BridgelandPreStability`:
  `heartStabilityFunction_charge_of`, `slice_iff_isZSemistable_of_mem_heart`,
  `hasHarderNarasimhan_heartStabilityFunction`, `ofHeartStability_charge_apply`,
  `ofHeartStability_slicing`, `ofHeartStability_slicing_tStructure_zero`,
  `ofHeartStability_heartStabilityFunction`, `ofHeartStability_heartStabilityFunction_eq`,
  `ofAbelianStability_slicing_tStructure_zero`, `ofAbelianStability_slice_single`.
- `PaperLib.CategoryTheory.Triangulated.TStructure`:
  `heartStabilitySlice_def`, `heartStabilitySlice_of_mem_heart`,
  `instIsClosedUnderIsomorphismsHeartStabilitySlice`, `instContainsZeroHeartStabilitySlice`,
  `slicingOfHeartStability_slice`, `slicingOfHeartStability_tStructure_zero`.
- `PaperLib.CategoryTheory.AbelianStabilityFunction`:
  `ofEquiv_charge_of`, `isZSemistable_ofEquiv_iff`, `hasHarderNarasimhan_ofEquiv`.
- `PaperLib.CategoryTheory.Triangulated`: `boundedDerivedHeartEquiv_functor_obj_obj`.

## References

- Tom Bridgeland, *Stability conditions on triangulated categories*, Ann. of Math. (2) **166**
  (2007), 317–345, DOI: `10.4007/annals.2007.166.317`.
- Emanuele Macrì and Benjamin Schmidt, *Lectures on Bridgeland Stability*, in *Moduli of Curves*,
  Lecture Notes of the Unione Matematica Italiana **21**, Springer, 2017,
  DOI: `10.1007/978-3-319-59486-6_5`.
-/

public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Preadditive
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated ZeroObject

namespace PaperLib.CategoryTheory
universe w w' w'' v u v' u'

/-! ### Bridgeland's heart–slicing correspondence and reconstruction -/

namespace Triangulated
section HeartSlicingCorrespondence
variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]

namespace HarderNarasimhanTower
private noncomputable def shiftBy {slice : ℝ → ObjectProperty D}
    (hshift : ∀ (n : ℤ) (φ : ℝ) (X : D), slice (φ + n) (X⟦n⟧) ↔ slice φ X)
    {E : D} (T : HarderNarasimhanTower slice E) (n : ℤ) : HarderNarasimhanTower slice (E⟦n⟧) :=
  { length := T.length, obj := fun i ↦ (T.obj i)⟦n⟧, grade := fun i ↦ (T.grade i)⟦n⟧,
    phase := fun i ↦ T.phase i + n, isZero_zero := (shiftFunctor D n).map_isZero T.isZero_zero,
    isoLast := (shiftFunctor D n).mapIso T.isoLast,
    phase_strictAnti := fun _ _ hij ↦ by dsimp; linarith [T.phase_strictAnti hij],
    grade_mem := fun i ↦ (hshift n (T.phase i) (T.grade i)).mpr (T.grade_mem i),
    not_isZero_grade := fun i hZ ↦ T.not_isZero_grade i
      (((shiftFunctor D (-n)).map_isZero hZ).of_iso ((shiftEquiv D n).unitIso.app (T.grade i))),
    mor₁ := fun i ↦ n.negOnePow • (T.mor₁ i)⟦n⟧', mor₂ := fun i ↦ n.negOnePow • (T.mor₂ i)⟦n⟧',
    mor₃ := fun i ↦
      n.negOnePow • (T.mor₃ i)⟦n⟧' ≫ (shiftFunctorComm D 1 n).hom.app (T.obj i.castSucc),
    distinguished := fun i ↦ Triangle.shift_distinguished _ (T.distinguished i) n }

private noncomputable def snoc' {slice : ℝ → ObjectProperty D} {E E' A : D}
    (T : HarderNarasimhanTower slice E) {ψ : ℝ} (hψ : ∀ i : Fin T.length, ψ < T.phase i)
    (hA : slice ψ A) (hA0 : ¬ IsZero A) {u : E ⟶ E'} {v : E' ⟶ A} {w : A ⟶ E⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk u v w ∈ distTriang D) :
    HarderNarasimhanTower slice E' :=
  let objFn (i : Fin (T.length + 1 + 1)) : D :=
    if hi : i.1 ≤ T.length then T.obj ⟨i.1, Nat.lt_succ_of_le hi⟩ else E'
  let gradeFn (i : Fin (T.length + 1)) : D :=
    if hi : i.1 < T.length then T.grade ⟨i.1, hi⟩ else A
  have hc_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.castSucc = T.obj (⟨i.1, hi⟩ : Fin T.length).castSucc := dite_eq_left hi.le
  have hs_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) :
      objFn i.succ = T.obj (⟨i.1, hi⟩ : Fin T.length).succ := dite_eq_left (Nat.succ_le_of_lt hi)
  have hc_ge {i : Fin (T.length + 1)} (_ : ¬ i.1 < T.length) :
      objFn i.castSucc = T.obj (Fin.last T.length) :=
    (dite_eq_left (Nat.le_of_lt_succ i.2)).trans
      (congr_arg T.obj (Fin.ext (by dsimp; omega)))
  have hs_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : objFn i.succ = E' :=
    dite_eq_right (by dsimp; omega)
  have hg_lt {i : Fin (T.length + 1)} (hi : i.1 < T.length) : gradeFn i = T.grade ⟨i.1, hi⟩ :=
    dite_eq_left hi
  have hg_ge {i : Fin (T.length + 1)} (hi : ¬ i.1 < T.length) : gradeFn i = A := dite_eq_right hi
  { length := T.length + 1, obj := objFn, grade := gradeFn,
    phase := fun i ↦ if hi : i.1 < T.length then T.phase ⟨i.1, hi⟩ else ψ,
    isZero_zero := by simpa [objFn] using T.isZero_zero,
    isoLast := eqToIso (dite_eq_right (Nat.not_le_of_gt (Nat.lt_succ_self T.length))),
    phase_strictAnti := fun i j hij ↦ by
      by_cases hj : j.1 < T.length
      · have hi := Nat.lt_trans hij hj
        simpa [hi, hj] using T.phase_strictAnti (Fin.mk_lt_mk.mpr hij)
      · have hi := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)
        simpa [hi, hj] using hψ ⟨i.1, hi⟩,
    grade_mem := fun i ↦ by
      dsimp [gradeFn]; split_ifs with hi; exacts [T.grade_mem ⟨i.1, hi⟩, hA],
    not_isZero_grade := fun i ↦ by
      dsimp [gradeFn]; split_ifs with hi; exacts [T.not_isZero_grade ⟨i.1, hi⟩, hA0],
    mor₁ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hc_lt hi) ≫ T.mor₁ ⟨i.1, hi⟩ ≫ eqToHom (hs_lt hi).symm
      else eqToHom (hc_ge hi) ≫ T.isoLast.hom ≫ u ≫ eqToHom (hs_ge hi).symm,
    mor₂ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hs_lt hi) ≫ T.mor₂ ⟨i.1, hi⟩ ≫ eqToHom (hg_lt hi).symm
      else eqToHom (hs_ge hi) ≫ v ≫ eqToHom (hg_ge hi).symm,
    mor₃ := fun i ↦ if hi : i.1 < T.length then
        eqToHom (hg_lt hi) ≫ T.mor₃ ⟨i.1, hi⟩ ≫ (eqToHom (hc_lt hi).symm)⟦(1 : ℤ)⟧'
      else eqToHom (hg_ge hi) ≫ w ≫
        (T.isoLast.inv ≫ eqToHom (hc_ge hi).symm)⟦(1 : ℤ)⟧',
    distinguished := fun i ↦ by
      by_cases hi : i.1 < T.length <;> simp only [hi, ↓reduceDIte]
      · exact isomorphic_distinguished _ (T.distinguished ⟨i.1, hi⟩) _
          (Triangle.isoMk _ _ (eqToIso (hc_lt hi)) (eqToIso (hs_lt hi))
            (eqToIso (hg_lt hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp))
      · exact isomorphic_distinguished _ hΔ _
          (Triangle.isoMk _ _ (eqToIso (hc_ge hi) ≪≫ T.isoLast) (eqToIso (hs_ge hi))
            (eqToIso (hg_ge hi)) (by simp) (by simp)
            (by dsimp; rw [assoc, assoc, ← Functor.map_comp]; simp)) }

private lemma exists_concat_tower {slice : ℝ → ObjectProperty D}
    [∀ φ, (slice φ).IsClosedUnderIsomorphisms] :
    ∀ (m : ℕ) {X Y Z : D} {u : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧},
      Triangle.mk u v w ∈ distTriang D → (TX : HarderNarasimhanTower slice X) →
      (TZ : HarderNarasimhanTower slice Z) → TZ.length = m →
      (∀ (j : Fin TZ.length) (i : Fin TX.length), TZ.phase j < TX.phase i) →
      ∃ TY : HarderNarasimhanTower slice Y, ∀ r : Fin TY.length,
        (∃ i : Fin TX.length, TY.phase r = TX.phase i) ∨
        (∃ j : Fin TZ.length, TY.phase r = TZ.phase j) := by
  intro m; induction m with
  | zero =>
    intro X Y Z u v w hΔ TX TZ hlen _
    have hZ0 : IsZero Z :=
      ((Fin.ext hlen : Fin.last TZ.length = 0) ▸ TZ.isZero_zero).of_iso TZ.isoLast.symm
    have : IsIso u := (Triangle.isZero₃_iff_isIso₁ _ hΔ).mp hZ0
    exact ⟨{ TX with isoLast := TX.isoLast ≪≫ asIso u }, fun r ↦ Or.inl ⟨r, rfl⟩⟩
  | succ m ih =>
    intro X Y Z u v w hΔ TX TZ hlen hsep; have hm : 0 < TZ.length := by omega
    have : IsIso (TZ.mor₂ ⟨0, hm⟩) :=
      (Triangle.isZero₁_iff_isIso₂ _ (TZ.distinguished ⟨0, hm⟩)).mp TZ.isZero_zero
    let e₀ : TZ.obj ⟨1, Nat.succ_lt_succ hm⟩ ≅ TZ.grade ⟨0, hm⟩ := asIso (TZ.mor₂ ⟨0, hm⟩)
    obtain ⟨Q, fQ, gQ, hQ, TQ, hlenQ, hΔQ, hphQ⟩ := TZ.exists_split_triangle 1 hm
    obtain ⟨M, fM, kM, hTM⟩ := distinguished_cocone_triangle₁ (v ≫ gQ)
    let o := someOctahedron' rfl hΔ hΔQ hTM
    let TM := snoc' TX (fun i ↦ hsep ⟨0, hm⟩ i)
      ((slice (TZ.phase ⟨0, hm⟩)).prop_of_iso e₀.symm (TZ.grade_mem ⟨0, hm⟩))
      (fun hZ ↦ TZ.not_isZero_grade ⟨0, hm⟩ (hZ.of_iso e₀.symm)) o.mem
    have hTM_lt {r : Fin TM.length} (hr : r.1 < TX.length) : TM.phase r = TX.phase ⟨r.1, hr⟩ :=
      dite_eq_left hr
    have hTM_ge {r : Fin TM.length} (hr : ¬ r.1 < TX.length) : TM.phase r = TZ.phase ⟨0, hm⟩ :=
      dite_eq_right hr
    have hsepQ : ∀ (j : Fin TQ.length) (r : Fin TM.length), TQ.phase j < TM.phase r :=
      fun j r ↦ by
        rw [hphQ j]; by_cases hr : r.1 < TX.length
        · rw [hTM_lt hr]; exact hsep ⟨1 + j.1, by omega⟩ ⟨r.1, hr⟩
        · rw [hTM_ge hr]; exact TZ.phase_strictAnti (Fin.mk_lt_mk.mpr (by omega))
    obtain ⟨TY, hTY⟩ := ih hTM TM TQ (by omega) hsepQ
    refine ⟨TY, fun r ↦ (hTY r).elim (fun ⟨rM, hrM⟩ ↦ ?_)
      fun ⟨jQ, hjQ⟩ ↦ Or.inr ⟨⟨1 + jQ.1, by omega⟩, hjQ.trans (hphQ jQ)⟩⟩
    by_cases hr : rM.1 < TX.length
    · exact Or.inl ⟨⟨rM.1, hr⟩, hrM.trans (hTM_lt hr)⟩
    · exact Or.inr ⟨⟨0, hm⟩, hrM.trans (hTM_ge hr)⟩
end HarderNarasimhanTower

variable [EssentiallySmall.{w} D]

namespace BridgelandPreStability
private lemma mem_tStructure_zero_heart_iff (σ : BridgelandPreStability D) (X : D) :
    (σ.slicing.tStructure 0).heart X ↔ σ.slicing.sliceIoc 0 1 X := by
  have h := congr_fun (σ.slicing.tStructure_heart 0) X; rw [zero_add] at h; exact h.to_iff

/-- Restrict `σ : BridgelandPreStability D` to `Z ∘ ι_*` on `(σ.slicing.tStructure 0).heart`. -/
noncomputable def heartStabilityFunction (σ : BridgelandPreStability D) :
    AbelianStabilityFunction (σ.slicing.tStructure 0).heart.FullSubcategory where
  charge := σ.charge.comp (σ.slicing.tStructure 0).heartToTriangulatedK0
  charge_mem_upperHalfPlane E hE := by
    change (σ.charge ((σ.slicing.tStructure 0).heartToTriangulatedK0
      (TauCeti.AbelianK0.of E))).MemSemiClosedUpperHalfPlane
    rw [(σ.slicing.tStructure 0).heartToTriangulatedK0_of]
    exact σ.charge_mem_upperHalfPlane_of_sliceIoc
      ((mem_tStructure_zero_heart_iff σ E.obj).mp E.2)
      fun hZ ↦ hE (IsZero.of_full_of_faithful_of_isZero (σ.slicing.tStructure 0).heart.ι E hZ)

/-- Evaluating `(heartStabilityFunction σ).charge` on `[E]` recovers `σ.charge [E.obj]`. -/
@[simp, grind =] theorem heartStabilityFunction_charge_of (σ : BridgelandPreStability D)
    (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    (heartStabilityFunction σ).charge (TauCeti.AbelianK0.of E) =
      σ.charge (TauCeti.TriangulatedK0.of E.obj) := by
  change σ.charge ((σ.slicing.tStructure 0).heartToTriangulatedK0 (TauCeti.AbelianK0.of E)) = _
  rw [(σ.slicing.tStructure 0).heartToTriangulatedK0_of]

/-- On `(σ.slicing.tStructure 0).heart` and `φ ∈ (0, 1]`, `E.obj ∈ P(φ)` iff `IsZero E` or `E` is
`Z_σ`-semistable of phase `φ`. -/
theorem slice_iff_isZSemistable_of_mem_heart (σ : BridgelandPreStability D) {φ : ℝ}
    (hφ : φ ∈ Set.Ioc 0 1) (E : (σ.slicing.tStructure 0).heart.FullSubcategory) :
    σ.slicing.slice φ E.obj ↔
      IsZero E ∨ (IsZSemistable (heartStabilityFunction σ) E ∧
        ((heartStabilityFunction σ).charge (TauCeti.AbelianK0.of E)).bridgelandPhase = φ) := by
  let t₀ := σ.slicing.tStructure 0
  rw [σ.slice_iff_of_sliceIoc hφ ((mem_tStructure_zero_heart_iff σ E.obj).mp E.2)]
  have hZero : IsZero E.obj ↔ IsZero E :=
    ⟨IsZero.of_full_of_faithful_of_isZero t₀.heart.ι E, t₀.heart.ι.map_isZero⟩
  rw [hZero]; refine or_congr_right ⟨fun ⟨hph, htri⟩ ↦ ?_, fun ⟨hss, hph⟩ ↦ ?_⟩
  · by_cases hE0 : IsZero E
    · have h0 : σ.charge (TauCeti.TriangulatedK0.of E.obj) = 0 := by
        rw [TauCeti.TriangulatedK0.of_eq_zero_of_isZero (hZero.mpr hE0), map_zero]
      rw [h0, Complex.bridgelandPhase_def, Complex.arg_zero, zero_div] at hph
      exact (hφ.1.ne hph).elim
    · refine ⟨isZSemistable_iff.mpr ⟨hE0, fun F i _ hF ↦ ?_⟩, ?_⟩
      · have hSES : (ShortComplex.mk i (cokernel.π i) (cokernel.condition i)).ShortExact :=
          ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
        obtain ⟨δ, hΔ⟩ := (t₀.heart_shortExact_iff_exists_distTriang _).mp hSES
        rw [heartStabilityFunction_charge_of, heartStabilityFunction_charge_of]
        exact htri F.obj (cokernel i).obj i.hom (cokernel.π i).hom δ hΔ
          ((mem_tStructure_zero_heart_iff σ F.obj).mp F.2)
          ((mem_tStructure_zero_heart_iff σ (cokernel i).obj).mp (cokernel i).2)
          fun hZ ↦ hF (IsZero.of_full_of_faithful_of_isZero t₀.heart.ι F hZ)
      · rwa [heartStabilityFunction_charge_of]
  · rw [heartStabilityFunction_charge_of] at hph
    refine ⟨hph, fun F G f g h hΔ hFIoc hGIoc hF0 ↦ ?_⟩
    let F' : t₀.heart.FullSubcategory := ⟨F, (mem_tStructure_zero_heart_iff σ F).mpr hFIoc⟩
    let G' : t₀.heart.FullSubcategory := ⟨G, (mem_tStructure_zero_heart_iff σ G).mpr hGIoc⟩
    let f' : F' ⟶ E := ObjectProperty.homMk f; let g' : E ⟶ G' := ObjectProperty.homMk g
    have hSES : (ShortComplex.mk f' g'
        (ObjectProperty.hom_ext _ (comp_distTriang_mor_zero₁₂ _ hΔ))).ShortExact :=
      (t₀.heart_shortExact_iff_exists_distTriang _).mpr ⟨h, hΔ⟩
    have : Mono f' := hSES.mono_f
    simpa only [heartStabilityFunction_charge_of] using
      (isZSemistable_iff.mp hss).2 f' fun hZ ↦ hF0 (t₀.heart.ι.map_isZero hZ)

/-- `heartStabilityFunction σ` satisfies `HasHarderNarasimhan`. -/
theorem hasHarderNarasimhan_heartStabilityFunction (σ : BridgelandPreStability D) :
    (heartStabilityFunction σ).HasHarderNarasimhan := by
  let t₀ := σ.slicing.tStructure 0
  rw [AbelianStabilityFunction.hasHarderNarasimhan_iff]; intro E
  by_cases hE0 : IsZero E; · exact ⟨AbelianHarderNarasimhanChain.ofIsZero _ hE0⟩
  have hEobj0 : ¬ IsZero E.obj := fun hZ ↦
    hE0 (IsZero.of_full_of_faithful_of_isZero t₀.heart.ι E hZ)
  rcases (mem_tStructure_zero_heart_iff σ E.obj).mp E.2 with ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
  have hm₂ : 0 < T₂.length := (σ.slicing.tower_length_pos_iff T₂).mpr hEobj0
  have htop := σ.slicing.topPhase_eq T₁ T₂ hEobj0
  have hphIoc : ∀ i : Fin T₁.length, T₁.phase i ∈ Set.Ioc 0 1 := fun i ↦
    ⟨hT₁ i, (T₁.phase_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))).trans
      (htop.le.trans (hT₂ ⟨0, hm₂⟩))⟩
  have hgradeH : ∀ i : Fin T₁.length, t₀.heart (T₁.grade i) := fun i ↦
    (mem_tStructure_zero_heart_iff σ _).mpr
      ⟨σ.slicing.slice_le_sliceIoi (hphIoc i).1 _ (T₁.grade_mem i),
       σ.slicing.slice_le_sliceIic (hphIoc i).2 _ (T₁.grade_mem i)⟩
  have hobjH : ∀ k : Fin (T₁.length + 1), t₀.heart (T₁.obj k) := by
    intro ⟨k, hk⟩; induction k with
    | zero => exact t₀.heart.prop_of_isZero T₁.isZero_zero
    | succ k ih =>
      have hklt : k < T₁.length := Nat.lt_of_succ_lt_succ hk
      exact t₀.heart.ext_of_isTriangulatedClosed₂ _
        (T₁.distinguished ⟨k, hklt⟩) (ih (Nat.lt_succ_of_le hklt.le)) (hgradeH ⟨k, hklt⟩)
  let gradeFn (i : Fin T₁.length) : t₀.heart.FullSubcategory := ⟨T₁.grade i, hgradeH i⟩
  have hss : ∀ i : Fin T₁.length, IsZSemistable (heartStabilityFunction σ) (gradeFn i) ∧
      ((heartStabilityFunction σ).charge (TauCeti.AbelianK0.of (gradeFn i))).bridgelandPhase =
        T₁.phase i :=
    fun i ↦ ((slice_iff_isZSemistable_of_mem_heart σ (hphIoc i) (gradeFn i)).mp
      (T₁.grade_mem i)).resolve_left fun hZ ↦ T₁.not_isZero_grade i (t₀.heart.ι.map_isZero hZ)
  exact ⟨{
    length := T₁.length, obj := fun k ↦ ⟨T₁.obj k, hobjH k⟩, grade := gradeFn,
    isZero_zero := IsZero.of_full_of_faithful_of_isZero t₀.heart.ι _ T₁.isZero_zero,
    isoLast := t₀.heart.isoMk T₁.isoLast, mor₁ := fun i ↦ ObjectProperty.homMk (T₁.mor₁ i),
    mor₂ := fun i ↦ ObjectProperty.homMk (T₁.mor₂ i),
    zero_comp_step := fun i ↦ ObjectProperty.hom_ext _
      (comp_distTriang_mor_zero₁₂ _ (T₁.distinguished i)),
    shortExact := fun i ↦ (t₀.heart_shortExact_iff_exists_distTriang _).mpr
      ⟨T₁.mor₃ i, T₁.distinguished i⟩,
    grade_semistable := fun i ↦ (hss i).1,
    phase_strictAnti := fun i j hij ↦ by
      dsimp only; rw [(hss i).2, (hss j).2]; exact T₁.phase_strictAnti hij }⟩
end BridgelandPreStability

namespace TStructure
/-- Semistable slice property attached to `(t, Z₀)` at phase `φ : ℝ`. -/
def heartStabilitySlice (t : TStructure D) (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory)
    (φ : ℝ) : ObjectProperty D :=
  fun X ↦ IsZero X ∨ ∃ (n : ℤ) (hX : t.heart (X⟦n⟧)), φ + n ∈ Set.Ioc 0 1 ∧
    IsZSemistable Z₀ ⟨X⟦n⟧, hX⟩ ∧
      (Z₀.charge (TauCeti.AbelianK0.of ⟨X⟦n⟧, hX⟩)).bridgelandPhase = φ + n

/-- Definitional unfolding of `heartStabilitySlice t Z₀ φ X`. -/
theorem heartStabilitySlice_def (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (φ : ℝ) (X : D) :
    heartStabilitySlice t Z₀ φ X = (IsZero X ∨ ∃ (n : ℤ) (hX : t.heart (X⟦n⟧)),
      φ + n ∈ Set.Ioc 0 1 ∧ IsZSemistable Z₀ ⟨X⟦n⟧, hX⟩ ∧
        (Z₀.charge (TauCeti.AbelianK0.of ⟨X⟦n⟧, hX⟩)).bridgelandPhase = φ + n) := (rfl)

/-- Every `Z₀`-semistable object `A` in `t.heart.FullSubcategory` with Bridgeland phase `φ`
satisfies `heartStabilitySlice t Z₀ φ A.obj`. -/
theorem heartStabilitySlice_of_mem_heart (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) {A : t.heart.FullSubcategory}
    (hss : IsZSemistable Z₀ A) {φ : ℝ}
    (hph : (Z₀.charge (TauCeti.AbelianK0.of A)).bridgelandPhase = φ) :
    heartStabilitySlice t Z₀ φ A.obj := by
  let e0 : (A.obj)⟦(0 : ℤ)⟧ ≅ A.obj := (shiftFunctorZero D ℤ).app A.obj
  have hH0 : t.heart ((A.obj)⟦(0 : ℤ)⟧) := t.heart.prop_of_iso e0.symm A.2
  let eH : A ≅ ⟨(A.obj)⟦(0 : ℤ)⟧, hH0⟩ := t.heart.isoMk e0.symm
  have hIoc := hph ▸ Complex.memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc.mp
    (Z₀.charge_mem_upperHalfPlane (isZSemistable_iff.mp hss).1)
  refine Or.inr ⟨0, hH0, by simpa using hIoc, hss.of_iso eH, ?_⟩
  rw [← TauCeti.AbelianK0.of_congr eH, hph, Int.cast_zero, add_zero]

/-- `heartStabilitySlice t Z₀ φ` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsHeartStabilitySlice (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (φ : ℝ) :
    (heartStabilitySlice t Z₀ φ).IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX := hX.elim (fun h0 ↦ Or.inl (h0.of_iso e.symm))
    fun ⟨n, hXn, hIoc, hss, hph⟩ ↦
      let hYn : t.heart (Y⟦n⟧) := t.heart.prop_of_iso ((shiftFunctor D n).mapIso e) hXn
      let eH : (⟨X⟦n⟧, hXn⟩ : t.heart.FullSubcategory) ≅ ⟨Y⟦n⟧, hYn⟩ :=
        t.heart.isoMk ((shiftFunctor D n).mapIso e)
      Or.inr ⟨n, hYn, hIoc, hss.of_iso eH, by rwa [← TauCeti.AbelianK0.of_congr eH]⟩

/-- `heartStabilitySlice t Z₀ φ` contains zero objects. -/
instance instContainsZeroHeartStabilitySlice (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (φ : ℝ) :
    (heartStabilitySlice t Z₀ φ).ContainsZero :=
  ⟨⟨0, Limits.isZero_zero D, Or.inl (Limits.isZero_zero D)⟩⟩

private lemma heartStabilitySlice_shift (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (m : ℤ) (φ : ℝ) (X : D) :
    heartStabilitySlice t Z₀ (φ + m) (X⟦m⟧) ↔ heartStabilitySlice t Z₀ φ X := by
  constructor
  · rintro (h0 | ⟨n, hXmn, hIoc, hss, hph⟩)
    · exact Or.inl (((shiftFunctor D (-m)).map_isZero h0).of_iso ((shiftEquiv D m).unitIso.app X))
    · let e : X⟦m⟧⟦n⟧ ≅ X⟦m + n⟧ := (shiftFunctorAdd' D m n (m + n) rfl).symm.app X
      have hX : t.heart (X⟦m + n⟧) := t.heart.prop_of_iso e hXmn
      let eH : (⟨X⟦m⟧⟦n⟧, hXmn⟩ : t.heart.FullSubcategory) ≅ ⟨X⟦m + n⟧, hX⟩ := t.heart.isoMk e
      have hadd : φ + (m : ℝ) + (n : ℝ) = φ + ((m + n : ℤ) : ℝ) := by push_cast; ring
      exact Or.inr ⟨m + n, hX, hadd ▸ hIoc, hss.of_iso eH, by
        rw [← TauCeti.AbelianK0.of_congr eH, hph, hadd]⟩
  · rintro (h0 | ⟨k, hXk, hIoc, hss, hph⟩)
    · exact Or.inl ((shiftFunctor D m).map_isZero h0)
    · let e : X⟦k⟧ ≅ X⟦m⟧⟦k - m⟧ := (shiftFunctorAdd' D m (k - m) k (by omega)).app X
      have hXm : t.heart (X⟦m⟧⟦k - m⟧) := t.heart.prop_of_iso e hXk
      let eH : (⟨X⟦k⟧, hXk⟩ : t.heart.FullSubcategory) ≅ ⟨X⟦m⟧⟦k - m⟧, hXm⟩ := t.heart.isoMk e
      have hadd : φ + (m : ℝ) + ((k - m : ℤ) : ℝ) = φ + (k : ℝ) := by push_cast; ring
      exact Or.inr ⟨k - m, hXm, hadd.symm ▸ hIoc, hss.of_iso eH, by
        rw [← TauCeti.AbelianK0.of_congr eH, hph, hadd]⟩

private lemma heartStabilitySlice_hom_eq_zero (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) ⦃φ₁ φ₂ : ℝ⦄ (hφ : φ₂ < φ₁)
    ⦃X Y : D⦄ (hX : heartStabilitySlice t Z₀ φ₁ X) (hY : heartStabilitySlice t Z₀ φ₂ Y)
    (f : X ⟶ Y) : f = 0 := by
  rcases hX with hX0 | ⟨n₁, hXn₁, hIoc₁, hss₁, hph₁⟩; · exact hX0.eq_of_src f 0
  rcases hY with hY0 | ⟨n₂, hYn₂, hIoc₂, hss₂, hph₂⟩; · exact hY0.eq_of_tgt f 0
  have hnle : n₁ ≤ n₂ := by
    by_contra hlt; push Not at hlt
    have : (1 : ℝ) ≤ (n₁ : ℝ) - (n₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ n₁ - n₂)
    linarith [hIoc₁.2, hIoc₂.1, hφ]
  rcases lt_or_eq_of_le hnle with hnlt | rfl
  · have : t.IsLE (X⟦n₁⟧) 0 := ((t.mem_heart_iff _).mp hXn₁).1
    have : t.IsGE (Y⟦n₂⟧) 0 := ((t.mem_heart_iff _).mp hYn₂).2
    exact t.zero_of_isLE_of_isGE f n₁ n₂ hnlt
      (t.isLE_of_shift X n₁ n₁ 0 (add_zero n₁)) (t.isGE_of_shift Y n₂ n₂ 0 (add_zero n₂))
  · let fH : (⟨X⟦n₁⟧, hXn₁⟩ : t.heart.FullSubcategory) ⟶ ⟨Y⟦n₁⟧, hYn₂⟩ :=
      ObjectProperty.homMk (f⟦n₁⟧')
    have hfH : fH = 0 := hss₁.hom_eq_zero hss₂ (by rw [hph₁, hph₂]; linarith) fH
    exact (shiftFunctor D n₁).map_injective
      (by rw [Functor.map_zero]; exact congr_arg (·.hom) hfH)

private noncomputable def towerOfAbelianChain (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) {A : t.heart.FullSubcategory}
    (C : AbelianHarderNarasimhanChain Z₀ A) :
    HarderNarasimhanTower (heartStabilitySlice t Z₀) (t.heart.ι.obj A) :=
  let stepTri (i : Fin C.length) :=
    ((t.heart_shortExact_iff_exists_distTriang _).mp (C.shortExact i))
  { length := C.length, obj := fun k ↦ t.heart.ι.obj (C.obj k),
    grade := fun i ↦ t.heart.ι.obj (C.grade i),
    phase := fun i ↦ (Z₀.charge (TauCeti.AbelianK0.of (C.grade i))).bridgelandPhase,
    isZero_zero := t.heart.ι.map_isZero C.isZero_zero,
    isoLast := t.heart.ι.mapIso C.isoLast, phase_strictAnti := C.phase_strictAnti,
    grade_mem := fun i ↦ heartStabilitySlice_of_mem_heart t Z₀ (C.grade_semistable i) rfl,
    not_isZero_grade := fun i hZ ↦
      C.not_isZero_grade i (IsZero.of_full_of_faithful_of_isZero t.heart.ι (C.grade i) hZ),
    mor₁ := fun i ↦ t.heart.ι.map (C.mor₁ i), mor₂ := fun i ↦ t.heart.ι.map (C.mor₂ i),
    mor₃ := fun i ↦ (stepTri i).choose, distinguished := fun i ↦ (stepTri i).choose_spec }

private lemma exists_tower_heartStabilitySlice (t : TStructure D)
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan) :
    ∀ (k : ℕ) (X : D) (a b : ℤ) (_ : t.IsGE X a) (_ : t.IsLE X b), (b + 1 - a).toNat ≤ k →
      ∃ T : HarderNarasimhanTower (heartStabilitySlice t Z₀) X,
        ∀ i : Fin T.length, T.phase i ∈ Set.Ioc (-(b : ℝ)) (1 - (a : ℝ)) := by
  let emptyTower {Y : D} (hY : IsZero Y) :
      HarderNarasimhanTower (heartStabilitySlice t Z₀) Y :=
    { length := 0, obj := fun _ ↦ 0, grade := Fin.elim0, phase := Fin.elim0,
      isZero_zero := Limits.isZero_zero D, isoLast := (Limits.isZero_zero D).iso hY,
      phase_strictAnti := fun i ↦ Fin.elim0 i, grade_mem := fun i ↦ Fin.elim0 i,
      not_isZero_grade := fun i ↦ Fin.elim0 i, mor₁ := fun i ↦ Fin.elim0 i,
      mor₂ := fun i ↦ Fin.elim0 i, mor₃ := fun i ↦ Fin.elim0 i,
      distinguished := fun i ↦ Fin.elim0 i }
  intro k; induction k with
  | zero =>
    intro X a b _ _ hk; exact ⟨emptyTower (t.isZero X b a (by omega)), fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro X a b _ _ hk; by_cases hba : b < a
    · exact ⟨emptyTower (t.isZero X b a hba), fun i ↦ Fin.elim0 i⟩
    · have hab : a ≤ b := not_lt.mp hba
      obtain ⟨T₁, hT₁⟩ := ih ((t.truncLT b).obj X) a (b - 1) inferInstance
        (t.isLE_truncLT_obj X b (b - 1) (by lia)) (by omega)
      let C_Ab := (AbelianStabilityFunction.hasHarderNarasimhan_iff.mp hHN
        ((t.heartCohomology b).obj ((t.truncGE b).obj X))).some
      let T₂s := HarderNarasimhanTower.shiftBy (heartStabilitySlice_shift t Z₀)
        (towerOfAbelianChain t Z₀ C_Ab) (-b)
      let T₂ := { T₂s with
        isoLast := T₂s.isoLast ≪≫
          (CategoryTheory.Triangulated.TStructure.truncGEIsoHeartShift t X b).symm }
      have hT₂ : ∀ j : Fin T₂.length, T₂.phase j ∈ Set.Ioc (-(b : ℝ)) (1 - (b : ℝ)) :=
        fun j ↦ by
          have hIoc := Complex.memSemiClosedUpperHalfPlane_iff_bridgelandPhase_mem_Ioc.mp
            (Z₀.charge_mem_upperHalfPlane (C_Ab.not_isZero_grade j))
          change (Z₀.charge (TauCeti.AbelianK0.of (C_Ab.grade j))).bridgelandPhase + (-b : ℤ) ∈ _
          push_cast; exact ⟨by linarith [hIoc.1], by linarith [hIoc.2]⟩
      obtain ⟨TX, hTX⟩ := HarderNarasimhanTower.exists_concat_tower T₂.length
        (t.triangleLTGE_distinguished b X) T₁ T₂ rfl fun j i ↦ by
          have hi := (hT₁ i).1; have hj := (hT₂ j).2; push_cast at hi; linarith
      refine ⟨TX, fun r ↦ (hTX r).elim (fun ⟨i, hi⟩ ↦ ?_) fun ⟨j, hj⟩ ↦ ?_⟩
      · rw [hi]; have h1 := hT₁ i; push_cast at h1; exact ⟨by linarith [h1.1], h1.2⟩
      · rw [hj]; have h2 := hT₂ j; have habR : (a : ℝ) ≤ (b : ℝ) := mod_cast hab
        exact ⟨h2.1, by linarith [h2.2]⟩

/-- Construct a Bridgeland slicing on `D` from `(t, Z₀)` with `[t.IsBounded]`. -/
noncomputable def slicingOfHeartStability (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan) :
    Slicing D where
  slice := heartStabilitySlice t Z₀; slice_shift := heartStabilitySlice_shift t Z₀
  hom_eq_zero := heartStabilitySlice_hom_eq_zero t Z₀
  exists_harderNarasimhan E := let ⟨a, b, ha, hb⟩ := t.exists_isGE_and_isLE E
    ⟨(exists_tower_heartStabilitySlice t Z₀ hHN (b + 1 - a).toNat E a b ha hb le_rfl).choose⟩

/-- The phase-`φ` slice of `slicingOfHeartStability t Z₀ hHN` is `heartStabilitySlice t Z₀ φ`. -/
@[simp, grind =] theorem slicingOfHeartStability_slice (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan)
    (φ : ℝ) : (slicingOfHeartStability t Z₀ hHN).slice φ = heartStabilitySlice t Z₀ φ := (rfl)

/-- The `t`-structure induced at `0` by `slicingOfHeartStability t Z₀ hHN` equals `t`. -/
@[simp, grind =] theorem slicingOfHeartStability_tStructure_zero (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan) :
    (slicingOfHeartStability t Z₀ hHN).tStructure 0 = t := by
  let P := slicingOfHeartStability t Z₀ hHN
  have hle_eq : ∀ n : ℤ, (P.tStructure 0).le n = t.le n := fun n ↦ by
    ext X; rw [Slicing.tStructure_le, zero_sub, P.mem_sliceIoi_iff, t.le_iff_isLE]
    refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun hle ↦ ?_⟩
    · suffices ∀ k : Fin (T.length + 1), t.IsLE (T.obj k) n by
        have := this (Fin.last T.length); exact t.isLE_of_iso T.isoLast n
      intro ⟨k, hk⟩; induction k with
      | zero => exact t.isLE_of_isZero T.isZero_zero n
      | succ k ih =>
        let idx : Fin T.length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        refine t.isLE₂ _ (T.distinguished idx) n (ih (Nat.lt_succ_of_le idx.2.le)) ?_
        rcases T.grade_mem idx with h0 | ⟨m, hGm, hIoc, _, _⟩; · exact t.isLE_of_isZero h0 n
        have hm_le : m ≤ n := by
          by_contra hlt; push Not at hlt
          have : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
          linarith [hT idx, hIoc.2]
        have : t.IsLE ((T.grade idx)⟦m⟧) 0 := ((t.mem_heart_iff _).mp hGm).1
        have : t.IsLE (T.grade idx) m := t.isLE_of_shift (T.grade idx) m m 0 (add_zero m)
        exact t.isLE_of_le (T.grade idx) m n hm_le
    · obtain ⟨a, _, ha, _⟩ := t.exists_isGE_and_isLE X
      obtain ⟨T, hT⟩ := exists_tower_heartStabilitySlice t Z₀ hHN
        (n + 1 - a).toNat X a n ha hle le_rfl; exact ⟨T, fun i ↦ (hT i).1⟩
  have hge_eq : ∀ n : ℤ, (P.tStructure 0).ge n = t.ge n := fun n ↦ by
    ext X; rw [Slicing.tStructure_ge, zero_add, P.mem_sliceIic_iff, t.ge_iff_isGE]
    refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun hge ↦ ?_⟩
    · suffices ∀ k : Fin (T.length + 1), t.IsGE (T.obj k) n by
        have := this (Fin.last T.length); exact t.isGE_of_iso T.isoLast n
      intro ⟨k, hk⟩; induction k with
      | zero => exact t.isGE_of_isZero T.isZero_zero n
      | succ k ih =>
        let idx : Fin T.length := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        refine t.isGE₂ _ (T.distinguished idx) n (ih (Nat.lt_succ_of_le idx.2.le)) ?_
        rcases T.grade_mem idx with h0 | ⟨m, hGm, hIoc, _, _⟩; · exact t.isGE_of_isZero h0 n
        have hn_le : n ≤ m := by
          by_contra hlt; push Not at hlt
          have : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
          linarith [hT idx, hIoc.1]
        have : t.IsGE ((T.grade idx)⟦m⟧) 0 := ((t.mem_heart_iff _).mp hGm).2
        have : t.IsGE (T.grade idx) m := t.isGE_of_shift (T.grade idx) m m 0 (add_zero m)
        exact t.isGE_of_ge (T.grade idx) n m hn_le
    · obtain ⟨_, b, _, hb⟩ := t.exists_isGE_and_isLE X
      obtain ⟨T, hT⟩ := exists_tower_heartStabilitySlice t Z₀ hHN
        (b + 1 - n).toNat X n b hge hb le_rfl; exact ⟨T, fun i ↦ (hT i).2⟩
  cases t with
  | mk le ge _ _ _ _ _ _ _ _ =>
    change TStructure.mk (P.tStructure 0).le (P.tStructure 0).ge _ _ _ _ _ _ _ _ = _
    congr 1; exacts [funext hle_eq, funext hge_eq]
end TStructure

namespace BridgelandPreStability
/-- **Bridgeland Reconstruction**: construct `BridgelandPreStability D` from `(t, Z₀)`. -/
noncomputable def ofHeartStability (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan) :
    BridgelandPreStability D where
  charge := Z₀.charge.comp t.triangulatedToHeartK0
  slicing := TStructure.slicingOfHeartStability t Z₀ hHN
  exists_pos_charge_eq φ E hslice hE := by
    rw [TStructure.slicingOfHeartStability_slice, TStructure.heartStabilitySlice_def] at hslice
    rcases hslice with h0 | ⟨n, hEn, _, hss, hph⟩; · exact (hE h0).elim
    let A : t.heart.FullSubcategory := ⟨E⟦n⟧, hEn⟩
    let z := Z₀.charge (TauCeti.AbelianK0.of A)
    refine ⟨‖z‖, (Z₀.charge_mem_upperHalfPlane (isZSemistable_iff.mp hss).1).norm_pos, ?_⟩
    have hclass : (TauCeti.TriangulatedK0.of E : TauCeti.TriangulatedK0 D) =
        (n.negOnePow : ℤ) • TauCeti.TriangulatedK0.of A.obj := by
      symm; rw [show A.obj = E⟦n⟧ from rfl, TauCeti.TriangulatedK0.of_shift, smul_smul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    change Z₀.charge (t.triangulatedToHeartK0 (TauCeti.TriangulatedK0.of E)) = _
    rw [hclass, map_zsmul, t.triangulatedToHeartK0_of_ι, map_zsmul, zsmul_eq_mul]
    have hpolar := Complex.norm_mul_exp_bridgelandPhase_mul_pi_mul_I z
    have harg : ((((φ + (n : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I : ℂ) =
        Real.pi * (φ : ℂ) * Complex.I + n * (Real.pi * Complex.I) := by push_cast; ring
    have hsq : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_zpow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_zpow]
    have hexp : ((n.negOnePow : ℤ) : ℂ) *
        Complex.exp (((z.bridgelandPhase * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp (Real.pi * (φ : ℂ) * Complex.I) := by
      rw [Int.cast_negOnePow, hph, harg, Complex.exp_add, Complex.exp_int_mul,
        Complex.exp_pi_mul_I, ← mul_assoc, mul_comm ((-1 : ℂ) ^ n), mul_assoc, hsq, mul_one]
    calc ((n.negOnePow : ℤ) : ℂ) * z
        = (‖z‖ : ℂ) * (((n.negOnePow : ℤ) : ℂ) *
            Complex.exp (((z.bridgelandPhase * Real.pi : ℝ) : ℂ) * Complex.I)) := by
          nth_rw 1 [← hpolar]; ring
      _ = (‖z‖ : ℂ) * Complex.exp (Real.pi * (φ : ℂ) * Complex.I) := by rw [hexp]

/-- Central charge evaluation for `ofHeartStability t Z₀ hHN` via `t.triangulatedToHeartK0`. -/
@[simp, grind =] theorem ofHeartStability_charge_apply (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan)
    (x : TauCeti.TriangulatedK0 D) :
    (ofHeartStability t Z₀ hHN).charge x = Z₀.charge (t.triangulatedToHeartK0 x) := (rfl)

/-- The slicing of `ofHeartStability t Z₀ hHN` is `TStructure.slicingOfHeartStability t Z₀ hHN`. -/
@[simp, grind =] theorem ofHeartStability_slicing (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan) :
    (ofHeartStability t Z₀ hHN).slicing = TStructure.slicingOfHeartStability t Z₀ hHN := (rfl)

/-- The `t`-structure induced at `0` by `ofHeartStability t Z₀ hHN` equals `t`. -/
theorem ofHeartStability_slicing_tStructure_zero (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan) :
    (ofHeartStability t Z₀ hHN).slicing.tStructure 0 = t := by
  rw [ofHeartStability_slicing, TStructure.slicingOfHeartStability_tStructure_zero]

/-- Compatibility of `heartStabilityFunction` with `ofHeartStability` on objects of the heart. -/
theorem ofHeartStability_heartStabilityFunction (t : TStructure D) [t.IsBounded]
    (Z₀ : AbelianStabilityFunction t.heart.FullSubcategory) (hHN : Z₀.HasHarderNarasimhan)
    (E : ((ofHeartStability t Z₀ hHN).slicing.tStructure 0).heart.FullSubcategory) :
    (heartStabilityFunction (ofHeartStability t Z₀ hHN)).charge (TauCeti.AbelianK0.of E) =
      Z₀.charge (TauCeti.AbelianK0.of ⟨E.obj, (congr_arg (fun t' ↦ t'.heart E.obj)
        (ofHeartStability_slicing_tStructure_zero t Z₀ hHN)).mp E.2⟩) := by
  rw [heartStabilityFunction_charge_of, ofHeartStability_charge_apply]
  let E' : t.heart.FullSubcategory := ⟨E.obj, (congr_arg (fun t' ↦ t'.heart E.obj)
    (ofHeartStability_slicing_tStructure_zero t Z₀ hHN)).mp E.2⟩
  change Z₀.charge (t.triangulatedToHeartK0 (TauCeti.TriangulatedK0.of E'.obj)) = _
  rw [t.triangulatedToHeartK0_of_ι]

/-- **Mutual Inverse Theorem**: `ofHeartStability` on `(t_σ, Z_σ)` recovers `σ` identically. -/
@[simp, grind =] theorem ofHeartStability_heartStabilityFunction_eq
    (σ : BridgelandPreStability D) :
    ofHeartStability (σ.slicing.tStructure 0) (heartStabilityFunction σ)
      (hasHarderNarasimhan_heartStabilityFunction σ) = σ := by
  let t₀ := σ.slicing.tStructure 0
  refine BridgelandPreStability.ext (TauCeti.TriangulatedK0.hom_ext fun X ↦ ?_)
    (Slicing.ext (funext fun φ ↦ funext fun X ↦ propext ?_))
  · rw [ofHeartStability_charge_apply]
    change σ.charge (t₀.heartToTriangulatedK0
      (t₀.triangulatedToHeartK0 (TauCeti.TriangulatedK0.of X))) = _
    rw [← t₀.heartK0Equiv_toAddMonoidHom, ← t₀.heartK0Equiv_symm_toAddMonoidHom]
    exact congrArg σ.charge (t₀.heartK0Equiv.apply_symm_apply (TauCeti.TriangulatedK0.of X))
  · rw [ofHeartStability_slicing, TStructure.slicingOfHeartStability_slice,
      TStructure.heartStabilitySlice_def]; refine ⟨?_, fun hslice ↦ ?_⟩
    · rintro (h0 | ⟨n, hXn, hIoc, hss, hph⟩); · exact (σ.slicing.slice φ).prop_of_isZero h0
      exact (σ.slicing.slice_shift n φ X).mp
        ((slice_iff_isZSemistable_of_mem_heart σ hIoc ⟨X⟦n⟧, hXn⟩).mpr (Or.inr ⟨hss, hph⟩))
    · by_cases h0 : IsZero X; · exact Or.inl h0
      let m : ℤ := 1 - ⌈φ⌉
      have hIoc : φ + (m : ℝ) ∈ Set.Ioc 0 1 := by
        dsimp [m]; push_cast
        exact ⟨by linarith [Int.ceil_lt_add_one φ], by linarith [Int.le_ceil φ]⟩
      have hXm_slice := (σ.slicing.slice_shift m φ X).mpr hslice
      have hXm_heart := (mem_tStructure_zero_heart_iff σ (X⟦m⟧)).mpr
        ⟨σ.slicing.slice_le_sliceIoi hIoc.1 _ hXm_slice,
         σ.slicing.slice_le_sliceIic hIoc.2 _ hXm_slice⟩
      rcases (slice_iff_isZSemistable_of_mem_heart σ hIoc ⟨X⟦m⟧, hXm_heart⟩).mp hXm_slice with
        hZ | ⟨hss, hph⟩
      · exact Or.inl (((shiftFunctor D (-m)).map_isZero
          (t₀.heart.ι.map_isZero hZ)).of_iso ((shiftEquiv D m).unitIso.app X))
      · exact Or.inr ⟨m, hXm_heart, hIoc, hss, hph⟩
end BridgelandPreStability
end HeartSlicingCorrespondence
end Triangulated

/-! ### Equivalence transport and bounded derived stability reconstruction -/

namespace AbelianStabilityFunction
section EquivalenceTransport
variable {A : Type u} [Category.{v} A] [Abelian A] [EssentiallySmall.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [EssentiallySmall.{w'} B]

/-- Pull back an abelian stability function `Z` on `A` along an additive equivalence
`e : B ≌ A`. -/
noncomputable def ofEquiv (Z : AbelianStabilityFunction A) (e : B ≌ A) [e.functor.Additive] :
    AbelianStabilityFunction B where
  charge := Z.charge.comp (TauCeti.AbelianK0.mapEquiv e).toAddMonoidHom
  charge_mem_upperHalfPlane E hE := by
    change (Z.charge (TauCeti.AbelianK0.mapEquiv e
      (TauCeti.AbelianK0.of E))).MemSemiClosedUpperHalfPlane
    rw [TauCeti.AbelianK0.mapEquiv_of]
    exact Z.charge_mem_upperHalfPlane fun hZ ↦
      hE ((e.inverse.map_isZero hZ).of_iso (e.unitIso.app E))

/-- Evaluating `(ofEquiv Z e).charge` on `[E]` equals `Z.charge [e.functor.obj E]`. -/
@[simp, grind =] theorem ofEquiv_charge_of (Z : AbelianStabilityFunction A) (e : B ≌ A)
    [e.functor.Additive] (E : B) :
    (ofEquiv Z e).charge (TauCeti.AbelianK0.of E) =
      Z.charge (TauCeti.AbelianK0.of (e.functor.obj E)) := by
  change Z.charge (TauCeti.AbelianK0.mapEquiv e (TauCeti.AbelianK0.of E)) = _
  rw [TauCeti.AbelianK0.mapEquiv_of]

/-- An object `E : B` is `(ofEquiv Z e)`-semistable iff `e.functor.obj E` is `Z`-semistable. -/
theorem isZSemistable_ofEquiv_iff (Z : AbelianStabilityFunction A) (e : B ≌ A)
    [e.functor.Additive] (E : B) :
    IsZSemistable (ofEquiv Z e) E ↔ IsZSemistable Z (e.functor.obj E) := by
  rw [isZSemistable_iff, isZSemistable_iff]
  refine and_congr (not_congr ⟨e.functor.map_isZero,
    fun h ↦ (e.inverse.map_isZero h).of_iso (e.unitIso.app E)⟩)
    ⟨fun hsub F i _ hF ↦ ?_, fun hsub F i _ hF ↦ ?_⟩
  · let iB : e.inverse.obj F ⟶ E := e.inverse.map i ≫ e.unitIso.inv.app E
    have : Mono iB := mono_comp _ _
    have hle := hsub iB fun hZ ↦ hF ((e.functor.map_isZero hZ).of_iso (e.counitIso.symm.app F))
    rw [ofEquiv_charge_of, ofEquiv_charge_of,
      show (TauCeti.AbelianK0.of (e.functor.obj (e.inverse.obj F)) : TauCeti.AbelianK0 A) =
        TauCeti.AbelianK0.of F from TauCeti.AbelianK0.of_congr (e.counitIso.app F)] at hle
    exact hle
  · simpa only [ofEquiv_charge_of] using
      hsub (e.functor.map i) fun hZ ↦ hF ((e.inverse.map_isZero hZ).of_iso (e.unitIso.app F))

/-- Equivalence transport preserves the Harder–Narasimhan property. -/
theorem hasHarderNarasimhan_ofEquiv {Z : AbelianStabilityFunction A}
    (hHN : Z.HasHarderNarasimhan) (e : B ≌ A) [e.functor.Additive] :
    (ofEquiv Z e).HasHarderNarasimhan := by
  have : e.inverse.Additive := e.inverse_additive
  refine AbelianStabilityFunction.hasHarderNarasimhan_iff.mpr fun E ↦ ?_
  let C := (AbelianStabilityFunction.hasHarderNarasimhan_iff.mp hHN (e.functor.obj E)).some
  exact ⟨{
    length := C.length, obj := fun k ↦ e.inverse.obj (C.obj k),
    grade := fun i ↦ e.inverse.obj (C.grade i),
    isZero_zero := e.inverse.map_isZero C.isZero_zero,
    isoLast := e.inverse.mapIso C.isoLast ≪≫ e.unitIso.symm.app E,
    mor₁ := fun i ↦ e.inverse.map (C.mor₁ i), mor₂ := fun i ↦ e.inverse.map (C.mor₂ i),
    zero_comp_step := fun i ↦ by
      rw [← e.inverse.map_comp, C.zero_comp_step i, e.inverse.map_zero],
    shortExact := fun i ↦ (C.shortExact i).map_of_exact e.inverse,
    grade_semistable := fun i ↦ (isZSemistable_ofEquiv_iff Z e _).mpr
      ((C.grade_semistable i).of_iso (e.counitIso.symm.app (C.grade i))),
    phase_strictAnti := fun i j hij ↦ by
      dsimp only
      rw [ofEquiv_charge_of, ofEquiv_charge_of,
        show (TauCeti.AbelianK0.of (e.functor.obj (e.inverse.obj (C.grade i))) :
            TauCeti.AbelianK0 A) =
          TauCeti.AbelianK0.of (C.grade i) from
            TauCeti.AbelianK0.of_congr (e.counitIso.app (C.grade i)),
        show (TauCeti.AbelianK0.of (e.functor.obj (e.inverse.obj (C.grade j))) :
            TauCeti.AbelianK0 A) =
          TauCeti.AbelianK0.of (C.grade j) from
            TauCeti.AbelianK0.of_congr (e.counitIso.app (C.grade j))]
      exact C.phase_strictAnti hij }⟩
end EquivalenceTransport
end AbelianStabilityFunction

namespace Triangulated
section BoundedDerivedReconstruction
private noncomputable def boundedDerivedToHeart {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] :
    A ⥤ (DerivedCategory.TStructure.t (C := A)).onBounded.heart.FullSubcategory :=
  let tA := DerivedCategory.TStructure.t (C := A)
  tA.onBounded.heart.lift (TauCeti.DerivedCategory.Bounded.singleFunctor A 0) fun X ↦
    (tA.onBounded.mem_heart_iff _).mpr
      ⟨(tA.bounded.tStructure_isLE_iff _ _ 0).mpr
        (inferInstance : DerivedCategory.IsLE ((DerivedCategory.singleFunctor A 0).obj X) 0),
       (tA.bounded.tStructure_isGE_iff _ _ 0).mpr
        (inferInstance : DerivedCategory.IsGE ((DerivedCategory.singleFunctor A 0).obj X) 0)⟩

private instance instAdditiveBoundedDerivedToHeart {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] : (boundedDerivedToHeart (A := A)).Additive where
  map_add {_ _ _ _} := ObjectProperty.hom_ext _
    ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).map_add)

private instance instFaithfulBoundedDerivedToHeart {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] : (boundedDerivedToHeart (A := A)).Faithful where
  map_injective h := (DerivedCategory.singleFunctor A 0).map_injective (congr_arg (·.hom.hom) h)

private instance instFullBoundedDerivedToHeart {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] : (boundedDerivedToHeart (A := A)).Full where
  map_surjective f := ⟨(DerivedCategory.singleFunctor A 0).preimage f.hom.hom,
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      ((DerivedCategory.singleFunctor A 0).map_preimage f.hom.hom))⟩

private instance instEssSurjBoundedDerivedToHeart {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] : (boundedDerivedToHeart (A := A)).EssSurj where
  mem_essImage Y := by
    let tA := DerivedCategory.TStructure.t (C := A)
    obtain ⟨hle, hge⟩ := (tA.onBounded.mem_heart_iff Y.obj).mp Y.property
    have : DerivedCategory.IsLE Y.obj.obj 0 := (tA.bounded.tStructure_isLE_iff _ Y.obj 0).mp hle
    have : DerivedCategory.IsGE Y.obj.obj 0 := (tA.bounded.tStructure_isGE_iff _ Y.obj 0).mp hge
    obtain ⟨X, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y.obj.obj 0
    exact ⟨X, ⟨tA.onBounded.heart.isoMk (tA.bounded.isoMk e.symm)⟩⟩

private noncomputable instance instIsEquivalenceBoundedDerivedToHeart {A : Type u}
    [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A] :
    (boundedDerivedToHeart (A := A)).IsEquivalence where

/-- Canonical equivalence between an abelian category `A` and the heart of the standard bounded
`t`-structure on `DerivedCategory.Bounded A`. -/
noncomputable def boundedDerivedHeartEquiv (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] :
    A ≌ (DerivedCategory.TStructure.t (C := A)).onBounded.heart.FullSubcategory :=
  (boundedDerivedToHeart (A := A)).asEquivalence

/-- On objects, `(boundedDerivedHeartEquiv A).functor` acts via
`TauCeti.DerivedCategory.Bounded.singleFunctor A 0`. -/
theorem boundedDerivedHeartEquiv_functor_obj_obj (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] (X : A) :
    ((boundedDerivedHeartEquiv A).functor.obj X).obj =
      (TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X := by
  dsimp [boundedDerivedHeartEquiv, boundedDerivedToHeart]; rfl

/-- Additivity of the forward functor of `boundedDerivedHeartEquiv A`. -/
scoped instance instAdditiveBoundedDerivedHeartEquivFunctor {A : Type u} [Category.{v} A]
    [Abelian A] [HasDerivedCategory.{w} A] :
    (boundedDerivedHeartEquiv A).functor.Additive :=
  inferInstanceAs (boundedDerivedToHeart (A := A)).Additive

/-- Additivity of the forward functor of `(boundedDerivedHeartEquiv A).symm`. -/
scoped instance instAdditiveBoundedDerivedHeartEquivSymmFunctor {A : Type u} [Category.{v} A]
    [Abelian A] [HasDerivedCategory.{w} A] :
    (boundedDerivedHeartEquiv A).symm.functor.Additive :=
  have : (boundedDerivedHeartEquiv A).functor.Additive :=
    inferInstanceAs (boundedDerivedToHeart (A := A)).Additive
  (boundedDerivedHeartEquiv A).inverse_additive

/-- Additivity of the inverse functor of `(boundedDerivedHeartEquiv A).symm`. -/
scoped instance instAdditiveBoundedDerivedHeartEquivSymmInverse {A : Type u} [Category.{v} A]
    [Abelian A] [HasDerivedCategory.{w} A] :
    (boundedDerivedHeartEquiv A).symm.inverse.Additive :=
  inferInstanceAs (boundedDerivedToHeart (A := A)).Additive

namespace BridgelandPreStability
/-- Construct a Bridgeland pre-stability condition on `DerivedCategory.Bounded A` from an
abelian stability function `Z` on `A` satisfying `Z.HasHarderNarasimhan`. -/
noncomputable def ofAbelianStability {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] [EssentiallySmall.{w'} A]
    [instES : EssentiallySmall.{w''} (DerivedCategory.Bounded A)]
    (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan) :
    BridgelandPreStability (DerivedCategory.Bounded A) :=
  let tB : TStructure (DerivedCategory.Bounded A) :=
    (DerivedCategory.TStructure.t (C := A)).onBounded
  have : ObjectProperty.EssentiallySmall.{w''} tB.heart :=
    @instObjectPropertyEssentiallySmallOfEssentiallySmall (DerivedCategory.Bounded A) _ instES
      tB.heart
  ofHeartStability tB
    (AbelianStabilityFunction.ofEquiv.{w', w'', v, u, w, max u v}
      Z (boundedDerivedHeartEquiv A).symm)
    (AbelianStabilityFunction.hasHarderNarasimhan_ofEquiv.{w', w'', v, u, w, max u v}
      hHN (boundedDerivedHeartEquiv A).symm)

/-- The `t`-structure induced at `0` by `ofAbelianStability Z hHN` equals the standard bounded
`t`-structure on `DerivedCategory.Bounded A`. -/
theorem ofAbelianStability_slicing_tStructure_zero {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] [EssentiallySmall.{w'} A]
    [EssentiallySmall.{w''} (DerivedCategory.Bounded A)]
    (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan) :
    (ofAbelianStability Z hHN).slicing.tStructure 0 =
      (DerivedCategory.TStructure.t (C := A)).onBounded := by
  rw [ofAbelianStability]; apply ofHeartStability_slicing_tStructure_zero

/-- Every `Z`-semistable object `X : A` of Bridgeland phase `φ` embeds in degree `0` into the
phase-`φ` slice of `ofAbelianStability Z hHN`. -/
theorem ofAbelianStability_slice_single {A : Type u} [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] [EssentiallySmall.{w'} A]
    [instES : EssentiallySmall.{w''} (DerivedCategory.Bounded A)]
    (Z : AbelianStabilityFunction A) (hHN : Z.HasHarderNarasimhan) {X : A} {φ : ℝ}
    (hss : IsZSemistable Z X)
    (hph : (Z.charge (TauCeti.AbelianK0.of X)).bridgelandPhase = φ) :
    (ofAbelianStability Z hHN).slicing.slice φ
      ((TauCeti.DerivedCategory.Bounded.singleFunctor A 0).obj X) := by
  let tB : TStructure (DerivedCategory.Bounded A) :=
    (DerivedCategory.TStructure.t (C := A)).onBounded
  have : ObjectProperty.EssentiallySmall.{w''} tB.heart :=
    @instObjectPropertyEssentiallySmallOfEssentiallySmall (DerivedCategory.Bounded A) _ instES
      tB.heart
  let e := boundedDerivedHeartEquiv A
  let XH : tB.heart.FullSubcategory := e.functor.obj X
  have hss_XH : IsZSemistable
      (AbelianStabilityFunction.ofEquiv.{w', w'', v, u, w, max u v} Z e.symm) XH :=
    (AbelianStabilityFunction.isZSemistable_ofEquiv_iff.{w', w'', v, u, w, max u v}
      Z e.symm XH).mpr (hss.of_iso (e.unitIso.app X))
  have hc : (TauCeti.AbelianK0.of (e.symm.functor.obj XH) : TauCeti.AbelianK0 A) =
      TauCeti.AbelianK0.of X :=
    TauCeti.AbelianK0.of_congr (e.unitIso.symm.app X)
  have hmem : TStructure.heartStabilitySlice tB
      (AbelianStabilityFunction.ofEquiv.{w', w'', v, u, w, max u v} Z e.symm) φ
      ((e.functor.obj X).obj) :=
    TStructure.heartStabilitySlice_of_mem_heart tB _ hss_XH (by
      rw [AbelianStabilityFunction.ofEquiv_charge_of, hc, hph])
  rw [boundedDerivedHeartEquiv_functor_obj_obj A X] at hmem
  rw [ofAbelianStability, ofHeartStability_slicing, TStructure.slicingOfHeartStability_slice]
  exact hmem
end BridgelandPreStability
end BoundedDerivedReconstruction
end Triangulated
end PaperLib.CategoryTheory
