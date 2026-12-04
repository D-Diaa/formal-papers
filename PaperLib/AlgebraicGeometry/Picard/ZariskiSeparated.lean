module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import TauCeti.AlgebraicGeometry.PicardFunctor.Relative

import PaperLib.AlgebraicGeometry.AffineSpace.HomotopyInvariance.CechPullback
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Zariski Separatedness of the Relative Picard Presheaf

When a morphism of schemes `f : X ⟶ S` admits a section `x₀ : S ⟶ X` (`x₀ ≫ f = 𝟙 S`), the
relative Picard presheaf `TauCeti.AlgebraicGeometry.relativePicardPresheaf f` identifies naturally
with the rigidified Picard functor along `x₀`. If an `S`-scheme `T` satisfies
`(pullback.fst T.hom f).app V` being an isomorphism on regular functions for every open subset
`V ⊆ T` (that is, `p_{T,*} 𝒪_{X_T} = 𝒪_T`), cover-level Čech `1`-cocycle classification and
descent of unit `1`-cocycles along `p_T : X_T ⟶ T` force `relativePicardPresheaf f` to be
separated on arbitrary Zariski open covers of `T`: any relative Picard class on `T` restricting
trivially to every member of an open cover of `T` is trivial.

Specializations establish Zariski separatedness over every flat `S`-scheme `T` when `f` is
quasi-compact and quasi-separated with `f_* 𝒪_X = 𝒪_S` on affine opens, and over every `K`-scheme
`T` when `X` is an integral, universally closed, quasi-separated scheme over `Spec K` admitting a
`K`-rational point, verified in an explicit example on `ℙ¹_ℚ`. All results are proved under
standard Lean axioms.

## Main results

All public declarations live in `namespace PaperLib.AlgebraicGeometry`:

* `relativePicardPresheaf_zariski_restriction_injective`: injectivity of joint restriction of
  `relativePicardPresheaf f` along any Zariski open cover of `T` when `f` has a section and
  `(pullback.fst T.hom f).app V` is an isomorphism for every open `V ⊆ T`.
* `relativePicardPresheaf_zariski_restriction_injective_of_flat`: specialization to flat
  `S`-schemes `T` when `f` is quasi-compact and quasi-separated with `f_* 𝒪_X = 𝒪_S` on affine
  opens of `S`.
* `relativePicardPresheaf_zariski_restriction_injective_of_universallyClosed`: specialization to
  arbitrary `K`-schemes `T` when `X` is integral, universally closed, and quasi-separated over
  `Spec K` with a `K`-rational point.

## References

* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52, Ch. II,
  §6–7; Ch. III, §§4, 9, ISBN 0-387-90244-9, MR463157.
* [U. Görtz and T. Wedhorn, *Algebraic geometry II: cohomology of schemes*][goertz-wedhorn-2]
  (2023), Springer Studium Mathematik -- Master, Ch. 21, 25, doi:10.1007/978-3-658-43031-3, ISBN
  978-3-658-43031-3.
* S. Bosch, W. Lütkebohmert, and M. Raynaud, *Néron Models*, Springer-Verlag (1990), Section 8.1.
* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Amer. Math. Soc. (2005), Section 9.2.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry

universe u

noncomputable section

section ZariskiSeparated

private lemma app_resUnits_eq {Y T : Scheme.{u}} (p : Y ⟶ T)
    {V₁ V₂ : T.Opens} (hV : V₁ ≤ V₂) (u : Γ(T, V₂)ˣ) :
    Units.map (p.app V₁).hom.toMonoidHom (Scheme.resUnits hV u) =
      Scheme.resUnits (p.preimage_mono hV) (Units.map (p.app V₂).hom.toMonoidHom u) := by
  ext
  simp only [Units.coe_map, Scheme.resUnits_coe]
  exact ConcreteCategory.congr_hom (p.naturality (homOfLE hV).op) (u : Γ(T, V₂))

private def descendUnitOneCocycle {Y T : Scheme.{u}} (p : Y ⟶ T)
    (hp : ∀ V : T.Opens, IsIso (p.app V))
    {ι : Type*} (U : ι → T.Opens) (g : UnitOneCocycle (fun i ↦ p ⁻¹ᵁ U i)) :
    { h : UnitOneCocycle U // UnitOneCocycle.preimageHom p U h = g } := by
  let e (V : T.Opens) : Γ(T, V)ˣ ≃* Γ(Y, p ⁻¹ᵁ V)ˣ :=
    have := hp V
    Units.mapEquiv
      (RingEquiv.ofBijective (p.app V).hom
        (ConcreteCategory.bijective_of_isIso (p.app V))).toMulEquiv
  have he_apply (V : T.Opens) (u : Γ(T, V)ˣ) :
      e V u = Units.map (p.app V).hom.toMonoidHom u := rfl
  let h_raw (i j : ι) : Γ(T, U i ⊓ U j)ˣ := (e (U i ⊓ U j)).symm (g.1 i j)
  have hh_apply (i j : ι) :
      Units.map (p.app (U i ⊓ U j)).hom.toMonoidHom (h_raw i j) = g.1 i j :=
    (e (U i ⊓ U j)).apply_symm_apply (g.1 i j)
  have hh_coc : h_raw ∈ unitOneCocycleSubgroup U := by
    rw [mem_unitOneCocycleSubgroup_iff]
    intro i j k
    apply (e ((U i ⊓ U j) ⊓ U k)).injective
    rw [map_mul, he_apply, he_apply, he_apply,
      app_resUnits_eq p (inf_le_inf_right (U k) inf_le_left),
      app_resUnits_eq p inf_le_left,
      app_resUnits_eq p (inf_le_inf_right (U k) inf_le_right),
      hh_apply, hh_apply, hh_apply]
    exact (mem_unitOneCocycleSubgroup_iff _).mp g.2 i j k
  refine ⟨⟨h_raw, hh_coc⟩, Subtype.ext <| funext₂ fun i j ↦ ?_⟩
  rw [UnitOneCocycle.preimageHom_apply]
  exact hh_apply i j

private lemma pullback_toLineBundleClass_eq_one_of_map_eq_one
    {S X : Scheme.{u}} (f : X ⟶ S) {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
    {T T' : Over S} (φ : T' ⟶ T) (c : (relativePicardPresheaf f).obj (op T))
    (hφ : (relativePicardPresheaf f).map φ.op c = 1) :
    LineBundleClass.pullback ((Over.pullback f).map φ).left
      ((rigidifiedPicardFunctorIso f x₀ hx₀).inv.app (op T) c).toLineBundleClass = 1 := by
  let r : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T) :=
    (rigidifiedPicardFunctorIso f x₀ hx₀).inv.app (op T) c
  have hnat := ConcreteCategory.congr_hom
    ((rigidifiedPicardFunctorIso f x₀ hx₀).inv.naturality φ.op) c
  have hr' :
      ((rigidifiedPicardFunctor f x₀ hx₀).map φ.op r :
        RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T')) = 1 := by
    change (ConcreteCategory.hom ((rigidifiedPicardFunctorIso f x₀ hx₀).inv.app (op T) ≫
      (rigidifiedPicardFunctor f x₀ hx₀).map φ.op)) c = 1
    rw [← hnat, CommGrpCat.comp_apply, hφ, map_one]
  have hmap :
      ((rigidifiedPicardFunctor f x₀ hx₀).map φ.op r :
        RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T')) =
      RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullback_map f x₀ hx₀ φ) r :=
    rigidifiedPicardFunctor_map_apply f x₀ hx₀ φ.op r
  have hto := RigidifiedLineBundleClass.toLineBundleClass_pullback
    (baseChangeSection_comp_pullback_map f x₀ hx₀ φ) r
  rw [← hmap, hr'] at hto
  have h1 :
      (RigidifiedLineBundleClass.toLineBundleClass
        (1 : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T'))) = 1 := by
    rw [← RigidifiedLineBundleClass.toLineBundleClassHom_apply, map_one]
  exact hto.symm.trans h1

/-- **Zariski locality of the relative Picard presheaf.** Let `f : X ⟶ S` admit a section
`x₀ : S ⟶ X` (`x₀ ≫ f = 𝟙 S`), and let `T : Over S` be an `S`-scheme such that
`(pullback.fst T.hom f).app V` is an isomorphism on regular functions for every open `V ⊆ T`. Then
for every open cover `U : ι → T.left.Opens`, the joint restriction map sending a section
`c ∈ Pic_{X/S}(T)` to its family of restrictions `(j_i^* c)_{i : ι}` is injective. -/
theorem relativePicardPresheaf_zariski_restriction_injective
    {S X : Scheme.{u}} (f : X ⟶ S) {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
    (T : Over S) (hp : ∀ V : T.left.Opens, IsIso ((pullback.fst T.hom f).app V))
    {ι : Type*} (U : ι → T.left.Opens) (hU : IsOpenCover U) :
    let j : ∀ i : ι, Over.mk ((U i).ι ≫ T.hom) ⟶ T := fun i ↦ Over.homMk (U i).ι rfl
    Function.Injective
      (fun (c : (relativePicardPresheaf f).obj (op T)) (i : ι) ↦
        (relativePicardPresheaf f).map (j i).op c) := by
  intro j
  -- Step 1: reduce injectivity of the joint restriction group homomorphism to triviality of its
  -- kernel.
  let Φ : ((relativePicardPresheaf f).obj (op T) : Type (u + 1)) →*
      ∀ i : ι,
        ((relativePicardPresheaf f).obj (op (Over.mk ((U i).ι ≫ T.hom))) : Type (u + 1)) :=
    MonoidHom.pi fun i ↦ ((relativePicardPresheaf f).map (j i).op).hom
  suffices hker : ∀ c : (relativePicardPresheaf f).obj (op T), Φ c = 1 → c = 1 by
    exact (injective_iff_map_eq_one Φ).mpr hker
  intro c hc
  have hc_i (i : ι) : (relativePicardPresheaf f).map (j i).op c = 1 := congrFun hc i
  -- Step 2: lift `c` via the rigidification isomorphism to a class `a ∈ Pic(X_T)` trivialized
  -- on every base change `X_{U_i}`.
  let r : RigidifiedLineBundleClass (baseChangeSection f x₀ hx₀ T) :=
    (rigidifiedPicardFunctorIso f x₀ hx₀).inv.app (op T) c
  let a : LineBundleClass (pullback T.hom f) := r.toLineBundleClass
  have hc_mk : c = (QuotientGroup.mk a :
      LineBundleClass (pullback T.hom f) ⧸
        (LineBundleClass.pullbackHom (pullback.fst T.hom f)).range) := by
    have h1 := ConcreteCategory.congr_hom
      ((rigidifiedPicardFunctorIso f x₀ hx₀).inv_hom_id_app (op T)) c
    rw [CommGrpCat.comp_apply, CommGrpCat.id_apply] at h1
    exact h1.symm.trans (rigidifiedPicardFunctorIso_hom_app_apply f x₀ hx₀ (op T) r)
  have ha_pull_j (i : ι) : LineBundleClass.pullback ((Over.pullback f).map (j i)).left a = 1 :=
    pullback_toLineBundleClass_eq_one_of_map_eq_one f hx₀ (j i) c (hc_i i)
  -- Step 3: re-index `U` over `T.left : Type u`, pull back to a cover `W` of `X_T`, realize `a`
  -- by a Čech `1`-cocycle `g` on `W`, and descend `g` along `p = pullback.fst T.hom f`.
  let p : pullback T.hom f ⟶ T.left := pullback.fst T.hom f
  let idx : T.left → ι := fun t ↦ (hU.exists_mem t).choose
  have hidx (t : T.left) : t ∈ U (idx t) := (hU.exists_mem t).choose_spec
  let U' : T.left → T.left.Opens := fun t ↦ U (idx t)
  have hU' : IsOpenCover U' :=
    IsOpenCover.mk (top_unique fun t _ ↦ Opens.mem_iSup.mpr ⟨t, hidx t⟩)
  let W : T.left → (pullback T.hom f).Opens := fun t ↦ p ⁻¹ᵁ U' t
  have hW : IsOpenCover W := hU'.preimage p
  have ha_W (t : T.left) : LineBundleClass.pullback (W t).ι a = 1 := by
    let jt := j (idx t)
    have hpb := Over.isPullback_pullback_map_left f jt
    let φ_W : (W t : Scheme.{u}) ⟶ pullback (Over.mk ((U' t).ι ≫ T.hom)).hom f :=
      hpb.lift (W t).ι (p ∣_ U' t) (morphismRestrict_ι p (U' t)).symm
    have hcomp : φ_W ≫ ((Over.pullback f).map jt).left = (W t).ι := hpb.lift_fst _ _ _
    rw [← hcomp, ← LineBundleClass.pullback_comp, ha_pull_j (idx t),
      LineBundleClass.pullback_one]
  obtain ⟨c_cech, hc_cech⟩ := (mem_range_coverUnitCechH1ToPic_iff W hW).mpr ha_W
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c_cech
  obtain ⟨h, hh_eq⟩ := descendUnitOneCocycle p hp U' g
  -- Step 4: pull back the Čech class of `h` on `T` to show `a` lies in `p^* Pic(T)`, hence
  -- `c = 1`.
  have ha_desc :
      LineBundleClass.pullback p (coverUnitCechH1ToPic U' hU' (QuotientGroup.mk h)) = a := by
    rw [pullback_coverUnitCechH1ToPic p U' hU' hW (QuotientGroup.mk h),
      CoverUnitCechH1.preimageHom_apply, hh_eq, hc_cech]
  rw [hc_mk]
  change (QuotientGroup.mk a :
    LineBundleClass (pullback T.hom f) ⧸ (LineBundleClass.pullbackHom p).range) = 1
  rw [← ha_desc, QuotientGroup.eq_one_iff]
  exact ⟨coverUnitCechH1ToPic U' hU' (QuotientGroup.mk h), LineBundleClass.pullbackHom_apply p _⟩

/-- **Zariski locality of the relative Picard presheaf on flat `S`-schemes.** If `f : X ⟶ S` is
quasi-compact and quasi-separated, satisfies `f_* 𝒪_X = 𝒪_S` on affine opens of `S`, and admits a
section `x₀`, then for every flat `S`-scheme `T` and every open cover `U` of `T`, joint restriction
of `relativePicardPresheaf f` to the members of `U` is injective. -/
theorem relativePicardPresheaf_zariski_restriction_injective_of_flat
    {S X : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (hf : ∀ V : S.affineOpens, IsIso (f.app V)) {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)
    (T : Over S) [Flat T.hom] {ι : Type*} (U : ι → T.left.Opens) (hU : IsOpenCover U) :
    let j : ∀ i : ι, Over.mk ((U i).ι ≫ T.hom) ⟶ T := fun i ↦ Over.homMk (U i).ι rfl
    Function.Injective
      (fun (c : (relativePicardPresheaf f).obj (op T)) (i : ι) ↦
        (relativePicardPresheaf f).map (j i).op c) :=
  relativePicardPresheaf_zariski_restriction_injective f hx₀ T
    (isIso_app_pullback_fst_of_flat f T.hom hf) U hU

/-- **Zariski locality of the relative Picard presheaf over a field.** If `X` is an integral,
universally closed, quasi-separated scheme over `Spec K` with a `K`-rational point `x₀`, then for
every `K`-scheme `T` and every open cover `U` of `T`, joint restriction of
`relativePicardPresheaf f` to the members of `U` is injective. -/
theorem relativePicardPresheaf_zariski_restriction_injective_of_universallyClosed
    {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    [IsIntegral X] [UniversallyClosed f] [QuasiSeparated f]
    {x₀ : Spec (.of K) ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 (Spec (.of K)))
    (T : Over (Spec (.of K))) {ι : Type*} (U : ι → T.left.Opens) (hU : IsOpenCover U) :
    let j : ∀ i : ι, Over.mk ((U i).ι ≫ T.hom) ⟶ T := fun i ↦ Over.homMk (U i).ι rfl
    Function.Injective
      (fun (c : (relativePicardPresheaf f).obj (op T)) (i : ι) ↦
        (relativePicardPresheaf f).map (j i).op c) :=
  relativePicardPresheaf_zariski_restriction_injective f hx₀ T
    (isIso_app_pullback_fst_of_section f hx₀ T.hom) U hU

end ZariskiSeparated

-- Non-vacuity check on `ℙ¹_ℚ`: over `S = Spec ℚ` with the `ℚ`-rational section at infinity, both
-- `Pic_{ℙ¹_ℚ/ℚ}(Spec ℚ)` and `Pic_{ℙ¹_ℚ/ℚ}(ℙ¹_ℚ)` are nontrivial, and
-- `relativePicardPresheaf_zariski_restriction_injective_of_universallyClosed` applies actively to
-- the proper two-chart affine open cover `D₊(X₀), D₊(X₁)`.
example :
    ∃ (X : Scheme.{0}) (f : X ⟶ Spec (.of ℚ)) (x₀ : Spec (.of ℚ) ⟶ X),
      IsIntegral X ∧ UniversallyClosed f ∧ QuasiSeparated f ∧
      x₀ ≫ f = 𝟙 (Spec (.of ℚ)) ∧
      Nontrivial ((relativePicardPresheaf f).obj (op (Over.mk (𝟙 (Spec (.of ℚ)))))) ∧
      ∃ (T : Over (Spec (.of ℚ))) (ι : Type) (U : ι → T.left.Opens),
        Nontrivial T.left ∧ IsOpenCover U ∧ (∃ i : ι, U i ≠ ⊤) ∧
        Nontrivial ((relativePicardPresheaf f).obj (op T)) ∧
        Function.Injective
          (fun (c : (relativePicardPresheaf f).obj (op T)) (i : ι) ↦
            (relativePicardPresheaf f).map
              (Over.homMk (U i).ι rfl : Over.mk ((U i).ι ≫ T.hom) ⟶ T).op c) := by
  let S : Scheme.{0} := Spec (.of ℚ)
  let X : Scheme.{0} := projectiveLine ℚ
  let f : X ⟶ S := X ↘ S
  let x₀ : S ⟶ X := projectiveLine.infinitySection ℚ
  have hx₀ : x₀ ≫ f = 𝟙 S := projectiveLine.infinitySection_over ℚ
  let T₀ : Over S := Over.mk (𝟙 S)
  let a₁ : LineBundleClass X := Additive.toMul ((projectiveLine.picardDegreeEquiv ℚ).symm 1)
  have ha₁ : a₁ ≠ 1 := fun h ↦ by
    have hdeg := congrArg (projectiveLine.picardDegreeEquiv ℚ ∘ Additive.ofMul) h
    simp [a₁] at hdeg
  let c₀ : (relativePicardPresheaf f).obj (op T₀) :=
    QuotientGroup.mk (LineBundleClass.pullback (pullback.snd T₀.hom f) a₁)
  have hc₀_ne : c₀ ≠ 1 := fun hc₀ ↦ by
    change (QuotientGroup.mk (LineBundleClass.pullback (pullback.snd T₀.hom f) a₁) :
      LineBundleClass (pullback T₀.hom f) ⧸
        (LineBundleClass.pullbackHom (pullback.fst T₀.hom f)).range) = 1 at hc₀
    rw [QuotientGroup.eq_one_iff] at hc₀
    obtain ⟨d, hd⟩ := hc₀
    have hd1 : d = 1 := (LineBundleClass.subsingleton_spec_of_isLocalRing ℚ).elim d 1
    rw [hd1, map_one] at hd
    let q : X ⟶ pullback T₀.hom f :=
      pullback.lift f (𝟙 X) ((Category.comp_id f).trans (Category.id_comp f).symm)
    have hq := congrArg (LineBundleClass.pullback q) hd.symm
    rw [LineBundleClass.pullback_comp, pullback.lift_snd, LineBundleClass.pullback_id,
      LineBundleClass.pullback_one] at hq
    exact ha₁ hq
  have hT₀_nontriv : Nontrivial ((relativePicardPresheaf f).obj (op T₀)) := ⟨⟨c₀, 1, hc₀_ne⟩⟩
  let T : Over S := Over.mk f
  let φ : T₀ ⟶ T := Over.homMk x₀ hx₀
  let ψ : T ⟶ T₀ := Over.homMk f (Category.comp_id f)
  have hφψ : φ ≫ ψ = 𝟙 T₀ := Over.OverMorphism.ext hx₀
  let c₁ : (relativePicardPresheaf f).obj (op T) := (relativePicardPresheaf f).map ψ.op c₀
  have hc₁_ne : c₁ ≠ 1 := fun hc₁ ↦ hc₀_ne <| by
    have hmap := congrArg ((relativePicardPresheaf f).map φ.op) hc₁
    rw [map_one] at hmap
    have hcomp : (relativePicardPresheaf f).map φ.op c₁ = c₀ := by
      change ((relativePicardPresheaf f).map ψ.op ≫ (relativePicardPresheaf f).map φ.op) c₀ = c₀
      rw [← Functor.map_comp, ← op_comp, hφψ, op_id, CategoryTheory.Functor.map_id,
        CommGrpCat.id_apply]
    exact hcomp.symm.trans hmap
  let q₀ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℚ))) default
  have hX_nontriv : Nontrivial X := ⟨⟨projectiveLine.polynomialChartι ℚ 0 q₀,
    projectiveLine.infinity ℚ, fun h ↦
      projectiveLine.infinity_notMem_range_polynomialChartι ℚ ⟨q₀, h⟩⟩⟩
  let U : Fin 2 → X.Opens := fun i ↦ (projectiveLine.polynomialChartι ℚ i).opensRange
  have hU : IsOpenCover U := IsOpenCover.mk <| by
    simpa only [U, projectiveLine.opensRange_polynomialChartι] using
      projectiveLine.iSup_basicOpen_coord_eq_top ℚ
  have hU0_ne_top : U 0 ≠ ⊤ := fun htop ↦
    projectiveLine.infinity_notMem_range_polynomialChartι ℚ <| by
      rw [← Scheme.Hom.coe_opensRange]
      change projectiveLine.infinity ℚ ∈ (U 0 : Set X)
      rw [htop]
      trivial
  refine ⟨X, f, x₀, inferInstance, inferInstance, inferInstance, hx₀, hT₀_nontriv,
    T, Fin 2, U, hX_nontriv, hU, ⟨0, hU0_ne_top⟩, ⟨⟨c₁, 1, hc₁_ne⟩⟩,
    relativePicardPresheaf_zariski_restriction_injective_of_universallyClosed f hx₀ T U hU⟩

end

end PaperLib.AlgebraicGeometry
