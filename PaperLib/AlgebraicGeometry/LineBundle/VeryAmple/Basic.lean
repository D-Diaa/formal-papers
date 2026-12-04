module

public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjSym
public import PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Picard.Ample

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Very Ample Line Bundles: Definition, Coordinate Criterion, Positivity, and Pullback

Over a commutative ring $R$ and an $R$-scheme $p : X \to \mathrm{Spec}\,R$, an invertible
$\mathcal{O}_X$-module $\mathcal{L}$ (or Picard class $a \in \mathrm{Pic}(X)$) is **very ample over
$R$** if $X$ admits an $R$-scheme immersion $i : X \hookrightarrow \mathbb{P}^n_R$ into a
finite-dimensional projective space pulling the tautological twisting sheaf
$\mathcal{O}_{\mathbb{P}^n_R}(1)$ back to $\mathcal{L}$ (or $a$).

Building on `PaperLib.AlgebraicGeometry.LineBundle.ProjectiveMorphism` and
`PaperLib.AlgebraicGeometry.Picard.Ample`, this module establishes the core theory of very ample
invertible sheaves and Picard classes (`def:lb-very-ample` and parts (a)–(c)):

1. **Affine-chart immersion criteria and properness upgrade**: every proper immersion is a closed
   immersion (`AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper`), so when
   $X \to \mathrm{Spec}\,R$ is proper any $R$-scheme immersion $X \hookrightarrow \mathbb{P}^n_R$
   is automatically closed (`AlgebraicGeometry.isClosedImmersion_of_isImmersion_projectiveSpace`);
   fiber-product immersion criteria and Zariski-local chart gluing
   (`AlgebraicGeometry.isImmersion_of_iSup_preimage_eq_top`).
2. **Very ample invertible sheaves and Picard classes (`def:lb-very-ample`)**:
   `InvertibleSheaf.IsVeryAmple`, `LineBundleClass.IsVeryAmple`, isomorphism invariance, the
   equivalence `(LineBundleClass.mk L).IsVeryAmple R ↔ L.IsVeryAmple R`, and very ampleness of
   $\mathcal{O}_{\mathbb{P}^n_R}(1)$.
3. **Coordinate characterization and positivity (`prop:lb-very-ample-permanence`(a)–(b))**:
   equivalence with existence of a generating finite tuple $(s_0, \dots, s_n)$ for which
   $\Phi_{\mathcal{L}; s_0, \dots, s_n} : X \to \mathbb{P}^n_R$ is an immersion (closed when $p$ is
   proper), unconditional global generation, and ampleness on quasi-compact schemes.
4. **Immersion pullback (`prop:lb-very-ample-permanence`(c))**: very ampleness is preserved under
   pullback along any $R$-scheme immersion $j : Y \hookrightarrow X$.

## Main declarations

* In `AlgebraicGeometry`:
  `AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper`,
  `AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper_comp`,
  `AlgebraicGeometry.isClosedImmersion_of_isImmersion_projectiveSpace`,
  `AlgebraicGeometry.isImmersion_pullback_lift_left`,
  `AlgebraicGeometry.isImmersion_pullback_lift_right`,
  `AlgebraicGeometry.isClosedImmersion_morphismRestrict_of_resLE`,
  `AlgebraicGeometry.isImmersion_of_iSup_preimage_eq_top`, and
  `AlgebraicGeometry.isAffineOpen_projectiveSpaceBasicOpen`.
* In `TauCeti.AlgebraicGeometry`:
  - `InvertibleSheaf.IsVeryAmple`, `InvertibleSheaf.isVeryAmple_iff_of_iso`,
    `InvertibleSheaf.isClosedImmersion_resLE_toProjectiveSpace_of_surjective`,
    `LineBundleClass.IsVeryAmple`, `LineBundleClass.isVeryAmple_mk_iff`,
    `isVeryAmple_projectiveSpaceTwistingOne`, and `isVeryAmple_mk_projectiveSpaceTwistingOne`.
  - `InvertibleSheaf.isVeryAmple_iff_exists_isImmersion_toProjectiveSpace`,
    `InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion`,
    `InvertibleSheaf.isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace`,
    `LineBundleClass.isVeryAmple_iff_exists_isClosedImmersion`,
    `InvertibleSheaf.IsVeryAmple.isGloballyGenerated`,
    `isAmple_projectiveSpaceTwistingOne`,
    `LineBundleClass.IsVeryAmple.isAmple`, and
    `InvertibleSheaf.IsVeryAmple.isAmple`.
  - `LineBundleClass.IsVeryAmple.pullback_of_isImmersion` and
    `InvertibleSheaf.IsVeryAmple.pullback_of_isImmersion`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry

universe u

/-! ### Immersion, properness, and Zariski-local chart criteria -/

namespace AlgebraicGeometry

section ImmersionHelpers

variable {X Y Z S : Scheme.{u}}

/-- Every proper immersion of schemes is a closed immersion: its underlying map is a preimmersion
whose image `f '' univ` is closed by universal closedness. -/
theorem isClosedImmersion_of_isImmersion_of_isProper (f : X ⟶ Y) [IsImmersion f] [IsProper f] :
    IsClosedImmersion f := by
  refine IsClosedImmersion.of_isPreimmersion f ?_
  rw [← Set.image_univ]
  exact f.isClosedMap _ isClosed_univ

/-- If `f : X ⟶ Y` is an immersion, `g : Y ⟶ S` is separated, and `f ≫ g` is proper, then `f` is
proper and therefore a closed immersion. -/
theorem isClosedImmersion_of_isImmersion_of_isProper_comp (f : X ⟶ Y) (g : Y ⟶ S)
    [IsImmersion f] [IsProper (f ≫ g)] [IsSeparated g] : IsClosedImmersion f :=
  have : IsProper f := IsProper.of_comp f g
  isClosedImmersion_of_isImmersion_of_isProper f

/-- Over a commutative ring `R`, if `X` is proper over `Spec R`, then any `Spec R`-immersion
`i : X ⟶ projectiveSpace R n` is automatically a closed immersion. -/
theorem isClosedImmersion_of_isImmersion_projectiveSpace (R : Type u) [CommRing R] {n : ℕ}
    [Scheme.Over X (Spec (.of R))] [IsProper (X ↘ Spec (.of R))] (i : X ⟶ projectiveSpace R n)
    [IsImmersion i] [Scheme.Hom.IsOver i (Spec (.of R))] : IsClosedImmersion i := by
  have : IsProper (i ≫ (projectiveSpace R n ↘ Spec (.of R))) := by
    rw [comp_over i (Spec (.of R))]; infer_instance
  exact isClosedImmersion_of_isImmersion_of_isProper_comp i (projectiveSpace R n ↘ Spec (.of R))

/-- A fiber-product lift `pullback.lift f₁ f₂ w` is an immersion whenever its first component `f₁`
is an immersion. -/
theorem isImmersion_pullback_lift_left {p₁ : Y ⟶ S} {p₂ : Z ⟶ S} (f₁ : X ⟶ Y) (f₂ : X ⟶ Z)
    (w : f₁ ≫ p₁ = f₂ ≫ p₂) [IsImmersion f₁] : IsImmersion (pullback.lift f₁ f₂ w) := by
  have : IsImmersion (pullback.lift f₁ f₂ w ≫ pullback.fst p₁ p₂) := by
    rw [pullback.lift_fst]; infer_instance
  exact IsImmersion.of_comp (pullback.lift f₁ f₂ w) (pullback.fst p₁ p₂)

/-- A fiber-product lift `pullback.lift f₁ f₂ w` is an immersion whenever its second component `f₂`
is an immersion. -/
theorem isImmersion_pullback_lift_right {p₁ : Y ⟶ S} {p₂ : Z ⟶ S} (f₁ : X ⟶ Y) (f₂ : X ⟶ Z)
    (w : f₁ ≫ p₁ = f₂ ≫ p₂) [IsImmersion f₂] : IsImmersion (pullback.lift f₁ f₂ w) := by
  have : IsImmersion (pullback.lift f₁ f₂ w ≫ pullback.snd p₁ p₂) := by
    rw [pullback.lift_snd]; infer_instance
  exact IsImmersion.of_comp (pullback.lift f₁ f₂ w) (pullback.snd p₁ p₂)

private lemma eqToIso_opens_hom_ι {U₁ U₂ : X.Opens} (h : U₁ = U₂) :
    (eqToIso (congrArg Scheme.Opens.toScheme h)).hom ≫ U₂.ι = U₁.ι := by
  cases h; simp

private lemma isIso_opens_toSpecΓ {U : X.Opens} (hU : IsAffineOpen U) : IsIso U.toSpecΓ := by
  rw [← hU.isoSpec_hom]; infer_instance

/-- Transfer `IsClosedImmersion` from `f.resLE V U` along an open equality `f ⁻¹ᵁ V = U` to
`f ∣_ V`. -/
theorem isClosedImmersion_morphismRestrict_of_resLE (f : X ⟶ Y) (V : Y.Opens) (U : X.Opens)
    (hU : f ⁻¹ᵁ V = U) (hres : IsClosedImmersion (f.resLE V U hU.symm.le)) :
    IsClosedImmersion (f ∣_ V) := by
  have heq :
      f ∣_ V = (eqToIso (congrArg Scheme.Opens.toScheme hU)).hom ≫ f.resLE V U hU.symm.le := by
    rw [← cancel_mono V.ι, morphismRestrict_ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, eqToIso_opens_hom_ι hU]
  rw [heq]; infer_instance

/-- If `f : X ⟶ Y` restricts to a closed immersion over a family of opens `(V k)` whose preimages
`f ⁻¹ᵁ V k` cover `X`, then `f` factors as a closed immersion into the open union `⨆ k, V k`
followed by its open inclusion, and hence `f` is an immersion. -/
theorem isImmersion_of_iSup_preimage_eq_top (f : X ⟶ Y) {ι : Type*} (V : ι → Y.Opens)
    (hcov : ⨆ k, f ⁻¹ᵁ V k = ⊤) (hcl : ∀ k, IsClosedImmersion (f ∣_ V k)) : IsImmersion f := by
  let W : Y.Opens := ⨆ k, V k
  have hrange : Set.range f ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ f ⁻¹ᵁ W := by
      rw [Scheme.Hom.preimage_iSup, hcov]; exact Opens.mem_top x
    exact hx
  let g : X ⟶ W.toScheme := IsOpenImmersion.lift W.ι f hrange
  have hg_fac : g ≫ W.ι = f := IsOpenImmersion.lift_fac W.ι f hrange
  have hg_cl : IsClosedImmersion g := by
    rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion)
      (fun k ↦ W.ι ⁻¹ᵁ V k) (by
        rw [← Scheme.Hom.preimage_iSup]
        ext ⟨y, hy⟩; exact ⟨fun _ ↦ trivial, fun _ ↦ hy⟩)]
    intro k
    have hrk : Set.range ((W.ι ⁻¹ᵁ V k).ι ≫ W.ι) = Set.range (V k).ι := by
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
        Scheme.Opens.range_ι]
      ext y; refine ⟨?_, fun hy ↦ ⟨⟨y, le_iSup V k hy⟩, hy, rfl⟩⟩
      rintro ⟨_, hy, rfl⟩; exact hy
    let eV := IsOpenImmersion.isoOfRangeEq ((W.ι ⁻¹ᵁ V k).ι ≫ W.ι) (V k).ι hrk
    have heV : eV.hom ≫ (V k).ι = (W.ι ⁻¹ᵁ V k).ι ≫ W.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrk
    have hpre : g ⁻¹ᵁ (W.ι ⁻¹ᵁ V k) = f ⁻¹ᵁ V k := by
      rw [← Scheme.Hom.comp_preimage, hg_fac]
    have hcomm : g ∣_ (W.ι ⁻¹ᵁ V k) =
        (eqToIso (congrArg Scheme.Opens.toScheme hpre)).hom ≫ (f ∣_ V k) ≫ eV.inv := by
      rw [← cancel_mono eV.hom, Category.assoc, Category.assoc, eV.inv_hom_id, Category.comp_id,
        ← cancel_mono (V k).ι, Category.assoc, heV, ← Category.assoc, morphismRestrict_ι,
        Category.assoc, hg_fac, Category.assoc, morphismRestrict_ι, ← Category.assoc,
        eqToIso_opens_hom_ι hpre]
    have : IsClosedImmersion (f ∣_ V k) := hcl k
    rw [hcomm]; infer_instance
  rw [← hg_fac]; infer_instance

/-- Every standard affine chart `projectiveSpaceBasicOpen K n i` (`D₊(Zᵢ)`) of `projectiveSpace K n`
is an affine open subscheme. -/
theorem isAffineOpen_projectiveSpaceBasicOpen (K : Type u) [CommRing K] (n : ℕ)
    (i : Fin (n + 1)) : IsAffineOpen (projectiveSpaceBasicOpen K n i) :=
  IsAffine.of_isIso (projectiveSpaceChartIsoSpec K n i).hom

end ImmersionHelpers

end AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-! ### Very ample invertible sheaves and Picard classes (`def:lb-very-ample`) -/

namespace InvertibleSheaf

section Defs

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- An invertible $\mathcal{O}_X$-module $\mathcal{L}$ on an $R$-scheme $X$ is **very ample over
$R$** if there exist $n \ge 0$ and an $R$-scheme immersion $i : X \hookrightarrow \mathbb{P}^n_R$
such that $\mathcal{L} \cong i^* \mathcal{O}_{\mathbb{P}^n_R}(1)$ as $\mathcal{O}_X$-modules
(`def:lb-very-ample`(a)). -/
def IsVeryAmple (L : InvertibleSheaf X) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
    IsImmersion i ∧ i.IsOver (Spec (.of R)) ∧
      Nonempty (L.obj ≅ ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).obj)

/-- Definitional unfolding of `InvertibleSheaf.IsVeryAmple` over a commutative ring `R`. -/
theorem isVeryAmple_def (L : InvertibleSheaf X) :
    L.IsVeryAmple R =
      (∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsImmersion i ∧ i.IsOver (Spec (.of R)) ∧
          Nonempty (L.obj ≅
            ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).obj)) := rfl

variable {R}

/-- Logical equivalence unfolding `InvertibleSheaf.IsVeryAmple` over a commutative ring `R`. -/
@[grind =]
theorem isVeryAmple_iff {L : InvertibleSheaf X} :
    L.IsVeryAmple R ↔
      ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsImmersion i ∧ i.IsOver (Spec (.of R)) ∧
          Nonempty (L.obj ≅
            ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).obj) := Iff.rfl

/-- Characterization of `InvertibleSheaf.IsVeryAmple` via bundled `InvertibleSheaf` isomorphisms. -/
theorem isVeryAmple_iff_exists_iso {L : InvertibleSheaf X} :
    L.IsVeryAmple R ↔
      ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsImmersion i ∧ i.IsOver (Spec (.of R)) ∧
          Nonempty (L ≅ (InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)) := by
  rw [isVeryAmple_iff]
  refine exists_congr fun n ↦ exists_congr fun i ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨e⟩ ↦ ⟨ObjectProperty.isoMk _ e⟩,
      fun ⟨e⟩ ↦ ⟨(SheafOfModules.isInvertible X).ι.mapIso e⟩⟩

/-- Characterization of `InvertibleSheaf.IsVeryAmple` writing the `Spec R`-structure compatibility
explicitly as `i ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R)`. -/
theorem isVeryAmple_iff_exists_comp_over {L : InvertibleSheaf X} :
    L.IsVeryAmple R ↔
      ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsImmersion i ∧ i ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R) ∧
          Nonempty (L.obj ≅
            ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).obj) := by
  simp only [isVeryAmple_iff, Scheme.Hom.isOver_iff]

/-- Very ampleness over $R$ is invariant under isomorphism of underlying $\mathcal{O}_X$-modules. -/
theorem isVeryAmple_iff_of_iso {L K : InvertibleSheaf X} (e : L.obj ≅ K.obj) :
    L.IsVeryAmple R ↔ K.IsVeryAmple R := by
  simp only [isVeryAmple_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ⟨fun ⟨f⟩ ↦ ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ ↦ ⟨e ≪≫ f⟩⟩

/-- Very ampleness over $R$ is invariant under isomorphism in `InvertibleSheaf X`. -/
theorem isVeryAmple_iff_of_iso_sheaf {L K : InvertibleSheaf X} (e : L ≅ K) :
    L.IsVeryAmple R ↔ K.IsVeryAmple R :=
  isVeryAmple_iff_of_iso ((SheafOfModules.isInvertible X).ι.mapIso e)

/-- If `L` is isomorphic on `X` to the pullback of `projectiveSpaceTwistingOne R n` along an
`R`-scheme immersion `i : X ⟶ projectiveSpace R n`, then `L` is very ample over `R`. -/
theorem IsVeryAmple.of_isImmersion {n : ℕ} (i : X ⟶ projectiveSpace R n) [IsImmersion i]
    [Scheme.Hom.IsOver i (Spec (.of R))] {L : InvertibleSheaf X}
    (e : L.obj ≅ ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).obj) :
    L.IsVeryAmple R :=
  ⟨n, i, inferInstance, inferInstance, ⟨e⟩⟩

/-- On an affine chart $X_{s_k}$, if $X_{s_k}$ is affine and `projectiveSpaceChartHom R L s k` is
surjective, then restricting `L.toProjectiveSpace R s hs` to $D_+(Z_k)$ gives a closed immersion. -/
theorem isClosedImmersion_resLE_toProjectiveSpace_of_surjective {n : ℕ} (L : InvertibleSheaf X)
    (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s) (k : Fin (n + 1))
    (haff : IsAffineOpen (L.obj.nonvanishingLocus (s k)))
    (hsurj : Function.Surjective (L.projectiveSpaceChartHom R s k)) :
    IsClosedImmersion ((L.toProjectiveSpace R s hs).resLE (projectiveSpaceBasicOpen R n k)
      (L.obj.nonvanishingLocus (s k)) (L.toProjectiveSpace_preimage_basicOpen s hs k).ge) := by
  have : IsIso (L.obj.nonvanishingLocus (s k)).toSpecΓ := isIso_opens_toSpecΓ haff
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom R s k))) :=
    IsClosedImmersion.spec_of_surjective _ hsurj
  have heq : (L.toProjectiveSpace R s hs).resLE (projectiveSpaceBasicOpen R n k)
        (L.obj.nonvanishingLocus (s k)) (L.toProjectiveSpace_preimage_basicOpen s hs k).ge =
      ((L.obj.nonvanishingLocus (s k)).toSpecΓ ≫
        Spec.map (CommRingCat.ofHom (L.projectiveSpaceChartHom R s k))) ≫
        (projectiveSpaceChartIsoSpec R n k).inv := by
    rw [← cancel_mono (projectiveSpaceChartIsoSpec R n k).hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, L.resLE_toProjectiveSpace_comp_chartIsoSpec]
  rw [heq]; infer_instance

end Defs

end InvertibleSheaf

namespace LineBundleClass

section Defs

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

/-- A Picard class $a \in \mathrm{Pic}(X)$ on an $R$-scheme $X$ is **very ample over $R$** if there
exist $n \ge 0$ and an $R$-scheme immersion $i : X \hookrightarrow \mathbb{P}^n_R$ such that
$a = i^* [\mathcal{O}_{\mathbb{P}^n_R}(1)]$ in $\mathrm{Pic}(X)$ (`def:lb-very-ample`(b)). -/
def IsVeryAmple (a : LineBundleClass X) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
    IsImmersion i ∧ i.IsOver (Spec (.of R)) ∧
      a = LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne R n))

/-- Definitional unfolding of `LineBundleClass.IsVeryAmple` over a commutative ring `R`. -/
theorem isVeryAmple_def (a : LineBundleClass X) :
    a.IsVeryAmple R =
      (∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsImmersion i ∧ i.IsOver (Spec (.of R)) ∧
          a = LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne R n))) :=
  rfl

variable {R}

/-- Logical equivalence unfolding `LineBundleClass.IsVeryAmple` over a commutative ring `R`. -/
@[grind =]
theorem isVeryAmple_iff {a : LineBundleClass X} :
    a.IsVeryAmple R ↔
      ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsImmersion i ∧ i.IsOver (Spec (.of R)) ∧
          a = LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne R n)) :=
  Iff.rfl

/-- Characterization of `LineBundleClass.IsVeryAmple` writing the `Spec R`-compatibility explicitly
as `i ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R)`. -/
theorem isVeryAmple_iff_exists_comp_over {a : LineBundleClass X} :
    a.IsVeryAmple R ↔
      ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsImmersion i ∧ i ≫ (projectiveSpace R n ↘ Spec (.of R)) = X ↘ Spec (.of R) ∧
          a = LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne R n)) := by
  simp only [isVeryAmple_iff, Scheme.Hom.isOver_iff]

/-- The Picard class `[L]` of an invertible sheaf `L` is very ample over `R` if and only if `L` is
very ample over `R` (`def:lb-very-ample`(b)). -/
@[simp, grind =]
theorem isVeryAmple_mk_iff {L : InvertibleSheaf X} :
    (LineBundleClass.mk L).IsVeryAmple R ↔ L.IsVeryAmple R := by
  simp only [isVeryAmple_iff, InvertibleSheaf.isVeryAmple_iff, pullback_mk, mk_eq_mk_iff]

/-- A Picard class `a ∈ Pic(X)` is very ample over `R` if and only if every invertible sheaf
representing `a` is very ample over `R` (`def:lb-very-ample`(b)). -/
theorem isVeryAmple_iff_forall_mk_eq {a : LineBundleClass X} :
    a.IsVeryAmple R ↔ ∀ L : InvertibleSheaf X, LineBundleClass.mk L = a → L.IsVeryAmple R := by
  refine ⟨fun ha L hL ↦ isVeryAmple_mk_iff.mp (hL ▸ ha), fun h ↦ ?_⟩
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact isVeryAmple_mk_iff.mpr (h L rfl)

/-- Pulling `[\mathcal{O}_{\mathbb{P}^n_R}(1)]` back along any `R`-scheme immersion
`i : X ⟶ projectiveSpace R n` produces a very ample Picard class on `X`. -/
theorem IsVeryAmple.of_isImmersion {n : ℕ} (i : X ⟶ projectiveSpace R n) [IsImmersion i]
    [Scheme.Hom.IsOver i (Spec (.of R))] :
    (LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne R n))).IsVeryAmple
      R :=
  ⟨n, i, inferInstance, inferInstance, rfl⟩

end Defs

end LineBundleClass

section TautologicalVeryAmple

variable (R : Type u) [CommRing R] (n : ℕ)

/-- On `projectiveSpace R n`, the tautological twisting sheaf $\mathcal{O}_{\mathbb{P}^n_R}(1)$ is
very ample over $R$ via the identity immersion. -/
theorem isVeryAmple_projectiveSpaceTwistingOne :
    (projectiveSpaceTwistingOne R n).IsVeryAmple R :=
  ⟨n, 𝟙 (projectiveSpace R n), inferInstance, inferInstance,
    ⟨(SheafOfModules.isInvertible _).ι.mapIso
      ((InvertibleSheaf.pullbackId (projectiveSpace R n)).app
        (projectiveSpaceTwistingOne R n)).symm⟩⟩

/-- On `projectiveSpace R n`, the tautological Picard class $[\mathcal{O}_{\mathbb{P}^n_R}(1)]$ is
very ample over $R$. -/
theorem isVeryAmple_mk_projectiveSpaceTwistingOne :
    (LineBundleClass.mk (projectiveSpaceTwistingOne R n)).IsVeryAmple R :=
  LineBundleClass.isVeryAmple_mk_iff.mpr (isVeryAmple_projectiveSpaceTwistingOne R n)

end TautologicalVeryAmple

/-! ### Coordinate characterization and positivity (`prop:lb-very-ample-permanence`(a)–(b)) -/

section CoordinateAndPositivity

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [Scheme.Over X (Spec (.of R))]

namespace InvertibleSheaf

/-- **Coordinate characterization of very ample invertible sheaves**
(`prop:lb-very-ample-permanence`(a)): $\mathcal{L}$ is very ample over $R$ if and only if there
exist $n \ge 0$ and a generating $(n + 1)$-tuple of global sections
$s_0, \dots, s_n \in \Gamma(X, \mathcal{L})$ such that the induced $R$-morphism
$\Phi_{\mathcal{L}; s_0, \dots, s_n} : X \to \mathbb{P}^n_R$ is an immersion. -/
theorem isVeryAmple_iff_exists_isImmersion_toProjectiveSpace {L : InvertibleSheaf X} :
    L.IsVeryAmple R ↔
      ∃ (n : ℕ) (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s),
        IsImmersion (L.toProjectiveSpace R s hs) := by
  constructor
  · rw [isVeryAmple_iff_exists_iso]
    rintro ⟨n, i, hi, hio, ⟨e⟩⟩
    let Sf := (projectiveSpaceUniversalFamily R n).pullback i
    let φ : Sf.lineBundle ≅ L := e.symm
    let s : Fin (n + 1) → Γ(L.obj, ⊤) := fun k ↦ φ.hom.hom.app ⊤ (Sf.sections k)
    have hs : L.IsGeneratingSectionFamily s := by
      rw [isGeneratingSectionFamily_iff]
      have hloc (k : Fin (n + 1)) :
          L.obj.nonvanishingLocus (s k) = Sf.lineBundle.obj.nonvanishingLocus (Sf.sections k) :=
        nonvanishingLocus_iso_hom_app φ (Sf.sections k)
      simp only [hloc]
      exact isGeneratingSectionFamily_iff.mp Sf.isGeneratingSectionFamily
    have heq : L.toProjectiveSpace R s hs = i :=
      (toProjectiveSpace_eq_of_iso Sf.isGeneratingSectionFamily hs φ fun _ ↦ rfl).symm.trans
        (toProjectiveSpace_pullback_universalFamily i)
    exact ⟨n, s, hs, heq.symm ▸ hi⟩
  · rintro ⟨n, s, hs, hi⟩
    exact isVeryAmple_iff_exists_iso.mpr ⟨n, L.toProjectiveSpace R s hs, hi, inferInstance,
      ⟨(L.pullbackTwistingIsoOfToProjectiveSpace R s hs).symm⟩⟩

/-- When $X$ is proper over $\mathrm{Spec}\,R$, an invertible sheaf $\mathcal{L}$ is very ample over
$R$ if and only if it is the pullback of $\mathcal{O}_{\mathbb{P}^n_R}(1)$ along a **closed**
$R$-scheme immersion $i : X \hookrightarrow \mathbb{P}^n_R$
(`prop:lb-very-ample-permanence`(a)). -/
theorem isVeryAmple_iff_exists_isClosedImmersion [IsProper (X ↘ Spec (.of R))]
    {L : InvertibleSheaf X} :
    L.IsVeryAmple R ↔
      ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) ∧
          Nonempty (L.obj ≅
            ((InvertibleSheaf.pullback i).obj (projectiveSpaceTwistingOne R n)).obj) := by
  rw [isVeryAmple_iff]
  exact exists_congr fun n ↦ exists_congr fun i ↦
    ⟨fun ⟨_, hio, he⟩ ↦ ⟨isClosedImmersion_of_isImmersion_projectiveSpace R i, hio, he⟩,
      fun ⟨_, hio, he⟩ ↦ ⟨inferInstance, hio, he⟩⟩

/-- Proper coordinate characterization of very ampleness (`prop:lb-very-ample-permanence`(a)): when
$X$ is proper over $\mathrm{Spec}\,R$, $\mathcal{L}$ is very ample over $R$ if and only if some
generating section tuple induces a closed immersion $X \hookrightarrow \mathbb{P}^n_R$. -/
theorem isVeryAmple_iff_exists_isClosedImmersion_toProjectiveSpace [IsProper (X ↘ Spec (.of R))]
    {L : InvertibleSheaf X} :
    L.IsVeryAmple R ↔
      ∃ (n : ℕ) (s : Fin (n + 1) → Γ(L.obj, ⊤)) (hs : L.IsGeneratingSectionFamily s),
        IsClosedImmersion (L.toProjectiveSpace R s hs) := by
  rw [isVeryAmple_iff_exists_isImmersion_toProjectiveSpace]
  exact exists_congr fun n ↦ exists_congr fun s ↦ exists_congr fun hs ↦
    ⟨fun _ ↦ isClosedImmersion_of_isImmersion_projectiveSpace R (L.toProjectiveSpace R s hs),
      fun _ ↦ inferInstance⟩

variable {R} in
/-- Every invertible sheaf very ample over $R$ is globally generated
(`prop:lb-very-ample-permanence`(b)), with no compactness or finiteness assumption on $X$ or $R$. -/
theorem IsVeryAmple.isGloballyGenerated {L : InvertibleSheaf X} (hL : L.IsVeryAmple R) :
    L.IsGloballyGenerated := by
  obtain ⟨_, _, hs, _⟩ := (isVeryAmple_iff_exists_isImmersion_toProjectiveSpace R).mp hL
  exact hs.isGloballyGenerated

end InvertibleSheaf

namespace LineBundleClass

/-- When $X$ is proper over $\mathrm{Spec}\,R$, a Picard class $a \in \mathrm{Pic}(X)$ is very ample
over $R$ if and only if $a = i^* [\mathcal{O}_{\mathbb{P}^n_R}(1)]$ for some **closed** $R$-scheme
immersion $i : X \hookrightarrow \mathbb{P}^n_R$ (`prop:lb-very-ample-permanence`(a)). -/
theorem isVeryAmple_iff_exists_isClosedImmersion [IsProper (X ↘ Spec (.of R))]
    {a : LineBundleClass X} :
    a.IsVeryAmple R ↔
      ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
        IsClosedImmersion i ∧ i.IsOver (Spec (.of R)) ∧
          a = LineBundleClass.pullback i (LineBundleClass.mk (projectiveSpaceTwistingOne R n)) := by
  rw [isVeryAmple_iff]
  exact exists_congr fun n ↦ exists_congr fun i ↦
    ⟨fun ⟨_, hio, ha⟩ ↦ ⟨isClosedImmersion_of_isImmersion_projectiveSpace R i, hio, ha⟩,
      fun ⟨_, hio, ha⟩ ↦ ⟨inferInstance, hio, ha⟩⟩

end LineBundleClass

/-- Over any commutative ring $R$ and any $n \ge 0$, the tautological twisting class
$[\mathcal{O}_{\mathbb{P}^n_R}(1)]$ on `projectiveSpace R n` is ample. -/
theorem isAmple_projectiveSpaceTwistingOne (n : ℕ) :
    (LineBundleClass.mk (projectiveSpaceTwistingOne R n)).IsAmple := by
  rw [projectiveSpaceTwistingOne_def, ← LineBundleClass.pullback_mk]
  have hsym : (LineBundleClass.mk (symTwistingOne R (Fin (n + 1) → R))).IsAmple := by
    have h1 := TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R (Fin (n + 1) → R) Nat.one_pos
    have heq : LineBundleClass.mk (symTwistingOne R (Fin (n + 1) → R)) =
        LineBundleClass.mk ⟨Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R)) (1 : ℕ),
          inferInstance⟩ :=
      LineBundleClass.mk_eq_mk_iff.mpr ⟨Iso.refl _⟩
    exact heq ▸ h1
  exact hsym.pullback_of_isClosedImmersion
    (projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))).inv

/-- Sheaf form of `isAmple_projectiveSpaceTwistingOne`: `projectiveSpaceTwistingOne R n` is an ample
invertible sheaf on `projectiveSpace R n`. -/
theorem isAmple_sheaf_projectiveSpaceTwistingOne (n : ℕ) :
    (projectiveSpaceTwistingOne R n).IsAmple :=
  InvertibleSheaf.isAmple_iff.mpr (isAmple_projectiveSpaceTwistingOne R n)

namespace LineBundleClass

variable {R}

/-- On a quasi-compact $R$-scheme $X$, every Picard class $a \in \mathrm{Pic}(X)$ very ample over
$R$ is ample (`prop:lb-very-ample-permanence`(b)). -/
theorem IsVeryAmple.isAmple [CompactSpace X] {a : LineBundleClass X} (ha : a.IsVeryAmple R) :
    a.IsAmple := by
  obtain ⟨n, i, _, _, rfl⟩ := ha
  exact (isAmple_projectiveSpaceTwistingOne R n).pullback_of_isImmersion i

end LineBundleClass

namespace InvertibleSheaf

variable {R}

/-- On a quasi-compact $R$-scheme $X$, every invertible sheaf $\mathcal{L}$ very ample over $R$ is
ample (`prop:lb-very-ample-permanence`(b)). -/
theorem IsVeryAmple.isAmple [CompactSpace X] {L : InvertibleSheaf X} (hL : L.IsVeryAmple R) :
    L.IsAmple :=
  isAmple_iff.mpr (LineBundleClass.isVeryAmple_mk_iff.mpr hL).isAmple

end InvertibleSheaf

end CoordinateAndPositivity

/-! ### Immersion pullback (`prop:lb-very-ample-permanence`(c)) -/

section ImmersionPullback

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
variable [Scheme.Over X (Spec (.of R))] [Scheme.Over Y (Spec (.of R))]

/-- Very ampleness of Picard classes over $R$ is preserved under pullback along any $R$-scheme
immersion $j : Y \hookrightarrow X$ (`prop:lb-very-ample-permanence`(c)). -/
theorem LineBundleClass.IsVeryAmple.pullback_of_isImmersion (j : Y ⟶ X) [IsImmersion j]
    [Scheme.Hom.IsOver j (Spec (.of R))] {a : LineBundleClass X} (ha : a.IsVeryAmple R) :
    (LineBundleClass.pullback j a).IsVeryAmple R := by
  obtain ⟨n, i, _, _, rfl⟩ := ha
  refine ⟨n, j ≫ i, inferInstance, inferInstance, ?_⟩
  rw [LineBundleClass.pullback_comp]

/-- Very ampleness of invertible sheaves over $R$ is preserved under pullback along any $R$-scheme
immersion $j : Y \hookrightarrow X$ (`prop:lb-very-ample-permanence`(c)). -/
theorem InvertibleSheaf.IsVeryAmple.pullback_of_isImmersion (j : Y ⟶ X) [IsImmersion j]
    [Scheme.Hom.IsOver j (Spec (.of R))] {L : InvertibleSheaf X} (hL : L.IsVeryAmple R) :
    ((InvertibleSheaf.pullback j).obj L).IsVeryAmple R := by
  rw [← LineBundleClass.isVeryAmple_mk_iff, ← LineBundleClass.pullback_mk]
  exact (LineBundleClass.isVeryAmple_mk_iff.mpr hL).pullback_of_isImmersion j

end ImmersionPullback

end TauCeti.AlgebraicGeometry

end
