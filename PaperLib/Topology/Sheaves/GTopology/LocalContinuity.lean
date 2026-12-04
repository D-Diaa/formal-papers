module

public import TauCeti.Topology.GTopology.Paste
public import TauCeti.Topology.GTopology.Restrict

import TauCeti.Topology.GTopology.Gluing

/-!
# Local Continuity and Map Gluing on Pasted G-Topologies

This module develops functorial restriction of continuous maps of G-topologies to admissible opens,
the universal mapping and unique gluing property of `GTopology.paste` without overlap-admissibility
assumptions (`PasteCompatible`), and source-and-target local continuity criteria.

## Main declarations

* `PaperLib.GTopology.ContinuousMap.restrict` and
  `PaperLib.GTopology.ContinuousMap.existsUnique_restrict`: functorial restriction of
  `f : G.ContinuousMap G'` to admissible opens `U ≤ f.comap V` and its uniqueness.
* `PaperLib.GTopology.ContinuousMap.restrictPreimage`: specialization restricting `f` from
  `f.comap V` to `V`.
* `PaperLib.GTopology.ContinuousMap.exists_iff_paste`: continuity out of `paste G hP hG` is
  equivalent to continuity on each piece `P i` (requiring no `PasteCompatible` hypothesis).
* `PaperLib.GTopology.ContinuousMap.existsUnique_paste_glue` and
  `PaperLib.GTopology.ContinuousMap.pasteGlue`: compatible continuous maps out of the pieces `P i`
  glue uniquely to a continuous map on `paste G hP hG`.
* `PaperLib.GTopology.ContinuousMap.exists_iff_target_cover` and
  `PaperLib.GTopology.ContinuousMap.exists_iff_preimage_restrict`: local-on-source-and-target
  characterizations of continuity from a saturated G-topology into an arbitrary G-topology.
* `PaperLib.GTopology.ContinuousMap.exists_pasteGlue_int_ne`: non-vacuity witness on `ℤ` gluing
  `n ↦ -n` on `{n | n ≤ 0}` and `n ↦ n` on `{n | 0 ≤ n}` into a non-constant continuous map.
-/

public section

namespace PaperLib.GTopology

open TauCeti TauCeti.GTopology

universe u v u' v' u'' v'' w

namespace ContinuousMap

open TauCeti.GTopology.ContinuousMap

section Restrict

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {Y : Type u'} {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set Y}
  {Z : Type u''} {B'' : Type v''} [SemilatticeInf B''] [OrderTop B''] {ι'' : B'' ↪o Set Z}
  {G : GTopology ι} {G' : GTopology ι'} {G'' : GTopology ι''}

/-- If `U ≤ f.comap V`, then `f` maps `ι U` into `ι' V`. -/
theorem map_mem_of_le_comap (f : G.ContinuousMap G') {U : B} {V : B'} (h : U ≤ f.comap V)
    {x : X} (hx : x ∈ ι U) : f x ∈ ι' V := by
  have hx' : x ∈ ι (f.comap V) := ι.monotone h hx
  rwa [coe_comap, Set.mem_preimage] at hx'

/-- Restriction of a continuous map of G-topologies to admissible opens `U` and `V` satisfying
`U ≤ f.comap V`. -/
def restrict (f : G.ContinuousMap G') {U : B} {V : B'} (h : U ≤ f.comap V) :
    (G.restrict U).ContinuousMap (G'.restrict V) :=
  (f.comp (G.restrictInclusion U)).codRestrict fun x ↦ by
    simpa only [coe_comp, Function.comp_apply, coe_restrictInclusion] using
      map_mem_of_le_comap f h x.2

/-- Definitional characterization of `ContinuousMap.restrict` via `codRestrict` and
`restrictInclusion`. -/
theorem restrict_def (f : G.ContinuousMap G') {U : B} {V : B'} (h : U ≤ f.comap V) :
    restrict f h =
      (f.comp (G.restrictInclusion U)).codRestrict fun x ↦ by
        simpa only [coe_comp, Function.comp_apply, coe_restrictInclusion] using
          map_mem_of_le_comap f h x.2 :=
  (rfl)

/-- Pointwise evaluation of `ContinuousMap.restrict` in the ambient target space. -/
@[simp, grind =]
theorem coe_restrict_apply (f : G.ContinuousMap G') {U : B} {V : B'} (h : U ≤ f.comap V)
    (x : ι U) : ((restrict f h x : ι' V) : Y) = f x := by
  simp only [restrict_def, coe_codRestrict_apply, coe_comp, Function.comp_apply,
    coe_restrictInclusion]

/-- Preimage of an admissible sub-open `W ≤ V` under `ContinuousMap.restrict`. -/
@[simp, grind =]
theorem coe_restrict_comap (f : G.ContinuousMap G') {U : B} {V : B'} (h : U ≤ f.comap V)
    (W : Set.Iic V) : ((restrict f h).comap W : B) = f.comap W.1 ⊓ U := by
  rw [restrict_def, codRestrict_comap, comap_comp, Function.comp_apply,
    coe_restrictInclusion_comap]

/-- Commutativity of `ContinuousMap.restrict` with the open inclusions `restrictInclusion`. -/
@[simp]
theorem restrictInclusion_comp_restrict (f : G.ContinuousMap G') {U : B} {V : B'}
    (h : U ≤ f.comap V) :
    (G'.restrictInclusion V).comp (restrict f h) = f.comp (G.restrictInclusion U) := by
  rw [restrict_def, restrictInclusion_comp_codRestrict]

/-- Uniqueness of `ContinuousMap.restrict`: any continuous map `g` between the restricted
G-topologies satisfying `(G'.restrictInclusion V).comp g = f.comp (G.restrictInclusion U)`
coincides with `restrict f h`. -/
theorem eq_restrict {f : G.ContinuousMap G'} {U : B} {V : B'} (h : U ≤ f.comap V)
    {g : (G.restrict U).ContinuousMap (G'.restrict V)}
    (hg : (G'.restrictInclusion V).comp g = f.comp (G.restrictInclusion U)) :
    g = restrict f h := by
  ext x
  have hx := DFunLike.congr_fun hg x
  simpa only [coe_comp, Function.comp_apply, coe_restrictInclusion, coe_restrict_apply] using hx

/-- Existence and uniqueness of the restricted continuous map between induced G-topologies
compatible with subtype inclusions when `U ≤ f.comap V`. -/
theorem existsUnique_restrict (f : G.ContinuousMap G') {U : B} {V : B'} (h : U ≤ f.comap V) :
    ∃! g : (G.restrict U).ContinuousMap (G'.restrict V),
      (G'.restrictInclusion V).comp g = f.comp (G.restrictInclusion U) :=
  ⟨restrict f h, restrictInclusion_comp_restrict f h, fun _ hg ↦ eq_restrict h hg⟩

/-- Every admissible open is contained in its preimage under the identity continuous map. -/
theorem le_comap_id (U : B) : U ≤ (TauCeti.GTopology.ContinuousMap.id G).comap U := by
  rw [comap_id, id_eq]

/-- Restricting the identity continuous map to an admissible open `U` yields the identity on
`G.restrict U`. -/
@[simp]
theorem restrict_id (U : B) {h : U ≤ (TauCeti.GTopology.ContinuousMap.id G).comap U} :
    restrict (TauCeti.GTopology.ContinuousMap.id G) h =
      TauCeti.GTopology.ContinuousMap.id (G.restrict U) := by
  ext x
  simp only [coe_restrict_apply, coe_id, id_eq]

/-- Compatibility of admissible-open preimage bounds under composition of continuous maps. -/
theorem le_comap_comp {g : G'.ContinuousMap G''} {f : G.ContinuousMap G'}
    {U : B} {V : B'} {W : B''} (h₂ : V ≤ g.comap W) (h₁ : U ≤ f.comap V) :
    U ≤ (g.comp f).comap W := by
  rw [comap_comp, Function.comp_apply]
  exact h₁.trans (f.monotone_comap h₂)

/-- Functoriality of `ContinuousMap.restrict` with respect to map composition. -/
theorem restrict_comp (g : G'.ContinuousMap G'') (f : G.ContinuousMap G')
    {U : B} {V : B'} {W : B''} (h₂ : V ≤ g.comap W) (h₁ : U ≤ f.comap V) :
    (restrict g h₂).comp (restrict f h₁) = restrict (g.comp f) (le_comap_comp h₂ h₁) := by
  ext x
  simp only [coe_comp, Function.comp_apply, coe_restrict_apply]

/-- Restriction of a continuous map `f` from `f.comap V` to `V`. -/
def restrictPreimage (f : G.ContinuousMap G') (V : B') :
    (G.restrict (f.comap V)).ContinuousMap (G'.restrict V) :=
  restrict f le_rfl

/-- Definitional unfolding of `ContinuousMap.restrictPreimage` in terms of `restrict`. -/
theorem restrictPreimage_def (f : G.ContinuousMap G') (V : B') :
    restrictPreimage f V = restrict f le_rfl :=
  (rfl)

/-- Pointwise evaluation of `ContinuousMap.restrictPreimage` in the ambient target space. -/
@[simp, grind =]
theorem coe_restrictPreimage_apply (f : G.ContinuousMap G') (V : B') (x : ι (f.comap V)) :
    ((restrictPreimage f V x : ι' V) : Y) = f x := by
  rw [restrictPreimage_def, coe_restrict_apply]

/-- Preimage of an admissible sub-open `W ≤ V` under `ContinuousMap.restrictPreimage`. -/
@[simp, grind =]
theorem coe_restrictPreimage_comap (f : G.ContinuousMap G') (V : B') (W : Set.Iic V) :
    ((restrictPreimage f V).comap W : B) = f.comap W.1 := by
  rw [restrictPreimage_def, coe_restrict_comap, inf_eq_left]
  exact f.monotone_comap W.2

/-- Commutativity of `ContinuousMap.restrictPreimage` with `restrictInclusion`. -/
@[simp]
theorem restrictInclusion_comp_restrictPreimage (f : G.ContinuousMap G') (V : B') :
    (G'.restrictInclusion V).comp (restrictPreimage f V) =
      f.comp (G.restrictInclusion (f.comap V)) := by
  rw [restrictPreimage_def, restrictInclusion_comp_restrict]

end Restrict

section PasteUniversal

variable {X : Type u} {I : Type w} {P : I → Set X} {B : I → Type v}
  [∀ i, SemilatticeInf (B i)] [∀ i, OrderTop (B i)] {ι : ∀ i, B i ↪o Set (P i)}
  {G : ∀ i, GTopology (ι i)}
  {Y : Type u'} {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set Y}
  {G' : GTopology ι'}

/-- Universal mapping characterization of `GTopology.paste`: a function `f : X → Y` out of a
pasted G-topology is continuous if and only if its restriction to every covering piece `P i` is
continuous, without requiring `PasteCompatible`. -/
theorem exists_iff_paste (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated) (f : X → Y) :
    (∃ g : (paste G hP hG).ContinuousMap G', ∀ x, g x = f x) ↔
      ∀ i, ∃ g_i : (G i).ContinuousMap G', ∀ x : P i, g_i x = f x := by
  constructor
  · rintro ⟨g, hg⟩ i
    refine ⟨g.comp (pasteInclusion G hP hG i), fun x ↦ ?_⟩
    rw [coe_comp, Function.comp_apply, coe_pasteInclusion, hg]
  · intro hlocal
    choose g hg using hlocal
    have hpre (V : B') (i : I) :
        ι i ((g i).comap V) = ((↑) : P i → X) ⁻¹' (f ⁻¹' ι' V) := by
      rw [coe_comap]
      ext x
      simp only [Set.mem_preimage, hg i x]
    let φ (V : B') : PastedOpens G := ⟨f ⁻¹' ι' V, fun i ↦ ⟨(g i).comap V, hpre V i⟩⟩
    have hφ (i : I) (V : B') : PastedOpens.toPiece i (φ V) = (g i).comap V :=
      PastedOpens.toPiece_eq_iff.mpr (hpre V i)
    refine ⟨⟨f, φ, fun V ↦ (pastedOpensEmbedding_apply G (φ V)).trans (PastedOpens.coe_mk _ _),
      fun {V S} hS ↦ ?_⟩, fun _ ↦ rfl⟩
    rw [paste_covers_iff]
    intro i
    rw [hφ i V, Set.image_image]
    have himg : (fun W ↦ PastedOpens.toPiece i (φ W)) '' S = (g i).comap '' S :=
      Set.image_congr fun W _ ↦ hφ i W
    rw [himg]
    exact (g i).covers_comap hS

/-- Unique gluing of continuous maps on a pasted G-topology: pairwise-compatible continuous maps
`f i : (G i).ContinuousMap G'` on pieces `P i` covering `X` glue to a unique continuous map on
`paste G hP hG`. -/
theorem existsUnique_paste_glue (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated)
    (f : ∀ i, (G i).ContinuousMap G')
    (hf : ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    ∃! g : (paste G hP hG).ContinuousMap G',
      ∀ i, g.comp (pasteInclusion G hP hG i) = f i := by
  let F : X → Y := Set.liftCover P (fun i ↦ ⇑(f i)) hf hP
  have hF (i : I) (x : P i) : F x = f i x :=
    Set.liftCover_coe (S := P) (f := fun i ↦ ⇑(f i)) (hf := hf) (hS := hP) x
  obtain ⟨g, hg⟩ := (exists_iff_paste hP hG F).mpr fun i ↦
    ⟨f i, fun x ↦ (hF i x).symm⟩
  refine ⟨g, fun i ↦ ?_, fun g' hg' ↦ ?_⟩
  · ext x
    rw [coe_comp, Function.comp_apply, coe_pasteInclusion, hg x, hF i x]
  · ext x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hP ▸ Set.mem_univ x)
    have hx := DFunLike.congr_fun (hg' i) ⟨x, hi⟩
    rw [coe_comp, Function.comp_apply, coe_pasteInclusion] at hx
    exact hx.trans ((hF i ⟨x, hi⟩).symm.trans (hg x).symm)

/-- The continuous map out of `paste G hP hG` obtained by gluing pairwise-compatible continuous
maps `f i` on the covering pieces `P i`. -/
noncomputable def pasteGlue (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated)
    (f : ∀ i, (G i).ContinuousMap G')
    (hf : ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    (paste G hP hG).ContinuousMap G' :=
  (existsUnique_paste_glue hP hG f hf).choose

/-- Definitional characterization of `pasteGlue` as the unique witness of
`existsUnique_paste_glue`. -/
theorem pasteGlue_def (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated)
    (f : ∀ i, (G i).ContinuousMap G')
    (hf : ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩) :
    pasteGlue hP hG f hf = (existsUnique_paste_glue hP hG f hf).choose :=
  (rfl)

/-- Restricting `pasteGlue` along `pasteInclusion` recovers the local map `f i` on piece `P i`. -/
@[simp, grind =]
theorem pasteGlue_comp_pasteInclusion (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated)
    (f : ∀ i, (G i).ContinuousMap G')
    (hf : ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩)
    (i : I) :
    (pasteGlue hP hG f hf).comp (pasteInclusion G hP hG i) = f i :=
  (existsUnique_paste_glue hP hG f hf).choose_spec.1 i

/-- Pointwise evaluation of `pasteGlue` at any element of piece `P i`. -/
@[simp, grind =]
theorem pasteGlue_apply (hP : ⋃ i, P i = Set.univ) (hG : ∀ i, (G i).Saturated)
    (f : ∀ i, (G i).ContinuousMap G')
    (hf : ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩)
    (i : I) (x : P i) :
    pasteGlue hP hG f hf x = f i x := by
  have h := DFunLike.congr_fun (pasteGlue_comp_pasteInclusion hP hG f hf i) x
  simpa only [coe_comp, Function.comp_apply, coe_pasteInclusion] using h

/-- Uniqueness of `pasteGlue`: any continuous map on `paste G hP hG` whose restriction to each
piece `P i` equals `f i` coincides with `pasteGlue hP hG f hf`. -/
theorem eq_pasteGlue {hP : ⋃ i, P i = Set.univ} {hG : ∀ i, (G i).Saturated}
    {f : ∀ i, (G i).ContinuousMap G'}
    {hf : ∀ (i j : I) (x : X) (hi : x ∈ P i) (hj : x ∈ P j), f i ⟨x, hi⟩ = f j ⟨x, hj⟩}
    {g : (paste G hP hG).ContinuousMap G'}
    (hg : ∀ i, g.comp (pasteInclusion G hP hG i) = f i) :
    g = pasteGlue hP hG f hf :=
  (existsUnique_paste_glue hP hG f hf).choose_spec.2 g hg

end PasteUniversal

section TargetLocal

variable {X : Type u} {B : Type v} [SemilatticeInf B] [OrderTop B] {ι : B ↪o Set X}
  {G : GTopology ι}
  {Y : Type u'} {B' : Type v'} [SemilatticeInf B'] [OrderTop B'] {ι' : B' ↪o Set Y}
  {G' : GTopology ι'}

/-- Local-on-source-and-target continuity criterion: given a saturated source G-topology `G` and
an admissible cover `C` of the target G-topology `G'` (which need not be saturated), a function
`f : X → Y` is continuous if and only if there exists an admissible cover `D` of `G` on each
member of which `f` factors continuously through some member of `C`. -/
theorem exists_iff_target_cover (hG : G.Saturated) {C : Set B'} (hC : G'.Covers ⊤ C)
    (f : X → Y) :
    (∃ g : G.ContinuousMap G', ∀ x, g x = f x) ↔
      ∃ D : Set B, G.Covers ⊤ D ∧
        ∀ U ∈ D, ∃ V ∈ C, ∃ g_U : (G.restrict U).ContinuousMap (G'.restrict V),
          ∀ x : ι U, ((g_U x : ι' V) : Y) = f x := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.comap '' C, ?_, ?_⟩
    · simpa only [comap_top] using g.covers_comap hC
    · rintro U ⟨V, hVC, rfl⟩
      refine ⟨V, hVC, restrictPreimage g V, fun x ↦ ?_⟩
      rw [coe_restrictPreimage_apply, hg]
  · rintro ⟨D, hD, hlocal⟩
    refine (exists_iff_restrict hG hD f).mpr fun U ↦ ?_
    obtain ⟨V, -, g_U, hg_U⟩ := hlocal U.1 U.2
    refine ⟨(G'.restrictInclusion V).comp g_U, fun x ↦ ?_⟩
    rw [coe_comp, Function.comp_apply, coe_restrictInclusion, hg_U]

/-- Preimage-cover characterization of continuity from a saturated G-topology `G` into a
G-topology `G'` equipped with an admissible cover `C`: `f : X → Y` is continuous if and only if
the preimages `f ⁻¹' ι' V` for `V ∈ C` form an admissible cover of `G` on each member of which `f`
restricts to a continuous map into `G'.restrict V`. -/
theorem exists_iff_preimage_restrict (hG : G.Saturated) {C : Set B'} (hC : G'.Covers ⊤ C)
    (f : X → Y) :
    (∃ g : G.ContinuousMap G', ∀ x, g x = f x) ↔
      ∃ U : C → B, (∀ V : C, ι (U V) = f ⁻¹' ι' V.1) ∧ G.Covers ⊤ (Set.range U) ∧
        ∀ V : C, ∃ g_V : (G.restrict (U V)).ContinuousMap (G'.restrict V.1),
          ∀ x : ι (U V), ((g_V x : ι' V.1) : Y) = f x := by
  constructor
  · rintro ⟨g, hg⟩
    let U : C → B := fun V ↦ g.comap V.1
    refine ⟨U, fun V ↦ ?_, ?_, fun V ↦ ?_⟩
    · rw [coe_comap]
      ext x
      simp only [Set.mem_preimage, hg x]
    · have hrange : Set.range U = g.comap '' C := by
        ext W
        simp only [U, Set.mem_range, Subtype.exists, exists_prop, Set.mem_image]
      rw [hrange]
      simpa only [comap_top] using g.covers_comap hC
    · refine ⟨restrictPreimage g V.1, fun x ↦ ?_⟩
      rw [coe_restrictPreimage_apply, hg]
  · rintro ⟨U, -, hUcov, hlocal⟩
    refine (exists_iff_target_cover hG hC f).mpr ⟨Set.range U, hUcov, ?_⟩
    rintro W ⟨V, rfl⟩
    obtain ⟨g_V, hg_V⟩ := hlocal V
    exact ⟨V.1, V.2, g_V, hg_V⟩

end TargetLocal

section Witness

/-- Non-vacuity witness on `ℤ` equipped with its discrete topology: gluing `n ↦ -n` on
`P false = {n | n ≤ 0}` and `n ↦ n` on `P true = {n | 0 ≤ n}` via `pasteGlue` yields a continuous
map on the pasted G-topology sending `-1 ↦ 1`, `0 ↦ 0`, and `2 ↦ 2`, hence taking distinct
values. -/
theorem exists_pasteGlue_int_ne :
    let P : Bool → Set ℤ := fun b ↦ if b then {n : ℤ | 0 ≤ n} else {n : ℤ | n ≤ 0}
    ∃ (hP : ⋃ b, P b = Set.univ),
      let G : ∀ b, GTopology (opensEmbedding (P b)) := fun b ↦ topological (P b)
      let hG : ∀ b, (G b).Saturated := fun b ↦ saturated_topological (P b)
      ∃ (f : ∀ b, (G b).ContinuousMap (topological ℤ))
        (hf : ∀ (i j : Bool) (n : ℤ) (hi : n ∈ P i) (hj : n ∈ P j),
          f i ⟨n, hi⟩ = f j ⟨n, hj⟩),
        pasteGlue hP hG f hf (-1) = 1 ∧
        pasteGlue hP hG f hf 0 = 0 ∧
        pasteGlue hP hG f hf 2 = 2 ∧
        ∃ x y : ℤ, pasteGlue hP hG f hf x ≠ pasteGlue hP hG f hf y := by
  intro P
  have hP : ⋃ b, P b = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases le_total 0 n with hn | hn
    · exact ⟨true, hn⟩
    · exact ⟨false, hn⟩
  refine ⟨hP, ?_⟩
  intro G hG
  let c : ∀ b, _root_.ContinuousMap (P b) ℤ := fun b ↦
    ⟨fun x ↦ if b then (x : ℤ) else -(x : ℤ), continuous_of_discreteTopology⟩
  let f : ∀ b, (G b).ContinuousMap (topological ℤ) := fun b ↦ ofContinuousMap (c b)
  have hf_eval (b : Bool) (x : P b) :
      f b x = if b then (x : ℤ) else -(x : ℤ) :=
    congrFun (coe_ofContinuousMap (c b)) x
  have hf (i j : Bool) (n : ℤ) (hi : n ∈ P i) (hj : n ∈ P j) :
      f i ⟨n, hi⟩ = f j ⟨n, hj⟩ := by
    rw [hf_eval, hf_eval]
    cases i <;> cases j
    · rfl
    · have hn0 : n = 0 := le_antisymm hi hj
      simp only [Bool.false_eq_true, ↓reduceIte, hn0, neg_zero]
    · have hn0 : n = 0 := le_antisymm hj hi
      simp only [Bool.false_eq_true, ↓reduceIte, hn0, neg_zero]
    · rfl
  have hm1 : (-1 : ℤ) ∈ P false := show (-1 : ℤ) ≤ 0 by decide
  have h0 : (0 : ℤ) ∈ P true := show (0 : ℤ) ≤ 0 from le_rfl
  have h2 : (2 : ℤ) ∈ P true := show (0 : ℤ) ≤ 2 by decide
  have hval_m1 : pasteGlue hP hG f hf (-1) = 1 :=
    (pasteGlue_apply hP hG f hf false ⟨-1, hm1⟩).trans (hf_eval false ⟨-1, hm1⟩)
  have hval_0 : pasteGlue hP hG f hf 0 = 0 :=
    (pasteGlue_apply hP hG f hf true ⟨0, h0⟩).trans (hf_eval true ⟨0, h0⟩)
  have hval_2 : pasteGlue hP hG f hf 2 = 2 :=
    (pasteGlue_apply hP hG f hf true ⟨2, h2⟩).trans (hf_eval true ⟨2, h2⟩)
  refine ⟨f, hf, hval_m1, hval_0, hval_2, 0, 2, ?_⟩
  rw [hval_0, hval_2]
  decide

end Witness

end ContinuousMap

end PaperLib.GTopology

end
