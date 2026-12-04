module

public import PaperLib.AlgebraicGeometry.AbelianVariety.IsogenyCategory
public import PaperLib.AlgebraicGeometry.Curves.ArithmeticCurve.GoodReduction
public import PaperLib.NumberTheory.FaltingsMordell.CurveFiniteness
public import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime

import PaperLib.NumberTheory.FaltingsMordell.FermatCurve
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.VariableChange.Basic

/-!
# Good Reduction of Abelian Varieties and Base/Sharpness Cases for Shafarevich Finiteness

This module develops good reduction for abelian varieties over discrete valuation rings and base
rings, establishes closure under isomorphism, trivial abelian varieties, finite products, and
iterated powers, proves elliptic-curve Weierstrass bridges to abelian-variety isomorphism and good
reduction, and proves under standard Lean axioms unconditional base cases (`dim = 0`, `g = 0` with
a rational point, `ℙ¹_K`, and `y² = x³ - x` away from `2`) together with hypothesis-sharpness
counterexamples (necessity of finiteness of `S`, fixed dimension `g`, and fixed genus `g`) for
Shafarevich finiteness.

## Main definitions

* `PaperLib.AlgebraicGeometry.AbelianVariety.HasGoodReduction`: good reduction of an abelian
  variety `A` over `K` relative to `R → K`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.pow`: iterated `d`-fold product power `Aᵈ`.

## Main results

* `PaperLib.AlgebraicGeometry.AbelianVariety.hasGoodReduction_def`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.hasGoodReduction_iff`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.HasGoodReduction.of_iso`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.hasGoodReduction_iff_of_iso`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.hasGoodReduction_trivial`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.HasGoodReduction.prod`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.pow_zero`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.pow_succ`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.dim_pow`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.HasGoodReduction.pow`:
  invariance and closure properties of good reduction and powers.
* `PaperLib.WeierstrassCurve.toAbelianVariety_iso_iff_exists_variableChange`,
  `PaperLib.WeierstrassCurve.j_eq_of_toAbelianVariety_iso`,
  `PaperLib.WeierstrassCurve.HasGoodReduction.hasGoodReduction_toAbelianVariety`:
  bridges between elliptic Weierstrass curves and `1`-dimensional abelian varieties.
* `PaperLib.AlgebraicGeometry.AbelianVariety.shafarevich_abelianVariety_dim_zero`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.exists_rat_elliptic_goodReduction_away_from_two`,
  `not_shafarevich_abelianVariety_without_finite_bad_places`, and
  `not_shafarevich_abelianVariety_without_dim_bound`
  (in `PaperLib.AlgebraicGeometry.AbelianVariety`):
  abelian-variety base cases and sharpness counterexamples under standard Lean axioms.
* `PaperLib.AlgebraicGeometry.iso_projectiveLine_of_genus_zero_of_rationalPoint`,
  `PaperLib.AlgebraicGeometry.shafarevich_curve_genus_zero_of_rationalPoint`,
  `PaperLib.AlgebraicGeometry.hasGoodReduction_projectiveLine_everywhere`,
  `PaperLib.AlgebraicGeometry.not_shafarevich_curve_without_genus_bound`:
  curve base cases (`g = 0`, `ℙ¹_K`) and genus-unboundedness sharpness via Fermat curves.

## References

* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*,
  Invent. Math. 73 (1983), 349–366, doi:10.1007/BF01388432.
* G. Faltings, *Finiteness Theorems for Abelian Varieties over Number Fields*, in
  *Arithmetic Geometry*, Springer, 1986, doi:10.1007/978-1-4613-8655-1_2.
* G. Faltings and G. Wüstholz, *Rational Points*, Vieweg+Teubner, 1984,
  doi:10.1007/978-3-322-83918-3.
* M. Hindry and J. H. Silverman, *Diophantine Geometry*, Springer, 2000,
  doi:10.1007/978-1-4612-1210-2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, Springer, 2009,
  doi:10.1007/978-0-387-09494-6.
* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, doi:10.1007/978-3-662-03983-0.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open scoped CategoryTheory.Obj

universe u

private local instance instMonoidalOverPullbackShaf {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Over.pullback f).Monoidal :=
  Over.instBraidedPullback.toMonoidal

/-! ### 1. Good reduction of abelian varieties over base rings (under standard Lean axioms) -/

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety

section GoodReduction

/-- An abelian variety `A` over a field `K` equipped with an `R`-algebra structure (in particular,
the fraction field of a discrete valuation ring `R`) has **good reduction over `R`** if it extends
to a proper, smooth, geometrically integral group scheme `𝒢` over `Spec R` whose generic fiber
`(Over.pullback (Spec (R → K))).mapGrp.obj 𝒢` is isomorphic as a group scheme over `Spec K`
to `A`. -/
def HasGoodReduction (R K : Type u) [CommRing R] [Field K] [Algebra R K]
    (A : AbelianVariety K) : Prop :=
  ∃ (𝒢 : Grp (Over (Spec (.of R)))),
    IsProper 𝒢.X.hom ∧ Smooth 𝒢.X.hom ∧ GeometricallyIntegral 𝒢.X.hom ∧
      Nonempty ((Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝒢 ≅
        Grp.mk A.toOver)

variable (R K : Type u) [CommRing R] [Field K] [Algebra R K]

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.AbelianVariety.HasGoodReduction`. -/
theorem hasGoodReduction_def (A : AbelianVariety K) :
    HasGoodReduction R K A =
      ∃ (𝒢 : Grp (Over (Spec (.of R)))),
        IsProper 𝒢.X.hom ∧ Smooth 𝒢.X.hom ∧ GeometricallyIntegral 𝒢.X.hom ∧
          Nonempty ((Over.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝒢 ≅ Grp.mk A.toOver) :=
  (rfl)

/-- Logical characterization of `PaperLib.AlgebraicGeometry.AbelianVariety.HasGoodReduction`. -/
@[grind =]
theorem hasGoodReduction_iff (A : AbelianVariety K) :
    HasGoodReduction R K A ↔
      ∃ (𝒢 : Grp (Over (Spec (.of R)))),
        IsProper 𝒢.X.hom ∧ Smooth 𝒢.X.hom ∧ GeometricallyIntegral 𝒢.X.hom ∧
          Nonempty ((Over.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap R K)))).mapGrp.obj 𝒢 ≅ Grp.mk A.toOver) :=
  Iff.rfl

variable {R K}

/-- Good reduction of abelian varieties is preserved under `K`-isomorphism. -/
theorem HasGoodReduction.of_iso {A B : AbelianVariety K} (h : HasGoodReduction R K A)
    (e : A ≅ B) : HasGoodReduction R K B := by
  obtain ⟨𝒢, hP, hS, hG, ⟨e𝒢⟩⟩ := h
  exact ⟨𝒢, hP, hS, hG, ⟨e𝒢 ≪≫ Grp.mkIso (isoToOver e) (by simp) (by simp)⟩⟩

/-- Isomorphic abelian varieties over `K` have good reduction over `R` simultaneously. -/
theorem hasGoodReduction_iff_of_iso {A B : AbelianVariety K} (e : A ≅ B) :
    HasGoodReduction R K A ↔ HasGoodReduction R K B :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

variable (R K) in
/-- The trivial `0`-dimensional abelian variety `Spec K` has good reduction over every commutative
ring `R` equipped with an algebra map `R → K`, witnessed by the trivial group scheme `Spec R`. -/
theorem hasGoodReduction_trivial :
    HasGoodReduction R K (AbelianVariety.trivial K) := by
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let 𝒢 : Grp (Over (Spec (.of R))) := Grp.trivial (Over (Spec (.of R)))
  have hP : IsProper 𝒢.X.hom :=
    @IsProper.instOfIsFinite _ _ (𝟙 _) (@IsFinite.instOfIsClosedImmersion _ _ (𝟙 _)
      (@IsClosedImmersion.instOfIsIsoScheme _ _ (𝟙 _) inferInstance))
  have hS : Smooth 𝒢.X.hom :=
    @instSmoothOfIsOpenImmersion _ _ (𝟙 _) (@IsOpenImmersion.of_isIso _ _ (𝟙 _) inferInstance)
  have hG : GeometricallyIntegral 𝒢.X.hom := geometricallyIntegral_of_isIso (𝟙 _)
  let e : F.obj 𝒢.X ≅ (AbelianVariety.trivial K).toOver :=
    (isTerminalTensorUnit.isTerminalObj F).uniqueUpToIso (isTerminalTrivialToOver K)
  refine ⟨𝒢, hP, hS, hG,
    ⟨Grp.mkIso (G := F.mapGrp.obj 𝒢) (H := Grp.mk (AbelianVariety.trivial K).toOver) e
      ((isTerminalTrivialToOver K).hom_ext _ _) ((isTerminalTrivialToOver K).hom_ext _ _)⟩⟩

private theorem geometricallyIntegral_overTensor {S : Scheme.{u}} {X Y : Over S}
    [Smooth X.hom] [Smooth Y.hom]
    [GeometricallyIntegral X.hom] [GeometricallyIntegral Y.hom] :
    GeometricallyIntegral (X ⊗ Y).hom := by
  rw [geometricallyIntegral_iff]
  intro L _ x Z fst snd h
  rw [Over.tensorObj_hom] at h
  have : IsIntegral (pullback X.hom x) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback X.hom x)
  let e := ((h.isoIsPullback _ _ (.of_hasPullback _ _)) ≪≫
    (pullbackRightPullbackFstIso X.hom x (pullback.fst X.hom Y.hom)).symm).symm
  exact IsIntegral.of_isIso e.hom

/-- Good reduction is closed under binary products of abelian varieties: if `A` and `B` admit
smooth proper geometrically integral group-scheme models `𝒢₁, 𝒢₂` over `Spec R`, then
`𝒢₁ ×_{Spec R} 𝒢₂` models `A ×_K B`. -/
theorem HasGoodReduction.prod {A B : AbelianVariety K}
    (hA : HasGoodReduction R K A) (hB : HasGoodReduction R K B) :
    HasGoodReduction R K (A.prod B) := by
  obtain ⟨𝒢₁, hP₁, hS₁, hG₁, ⟨e₁⟩⟩ := hA
  obtain ⟨𝒢₂, hP₂, hS₂, hG₂, ⟨e₂⟩⟩ := hB
  let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let 𝒢 : Grp (Over (Spec (.of R))) := Grp.mk (𝒢₁.X ⊗ 𝒢₂.X)
  have hP : IsProper 𝒢.X.hom := by
    change IsProper (𝒢₁.X ⊗ 𝒢₂.X).hom; rw [Over.tensorObj_hom]
    exact MorphismProperty.comp_mem @IsProper _ _
      (inferInstanceAs (IsProper (pullback.fst 𝒢₁.X.hom 𝒢₂.X.hom))) hP₁
  have hS : Smooth 𝒢.X.hom := by
    change Smooth (𝒢₁.X ⊗ 𝒢₂.X).hom; rw [Over.tensorObj_hom]
    exact MorphismProperty.comp_mem @Smooth _ _
      (inferInstanceAs (Smooth (pullback.fst 𝒢₁.X.hom 𝒢₂.X.hom))) hS₁
  have hG : GeometricallyIntegral 𝒢.X.hom := geometricallyIntegral_overTensor
  have hPF : IsProper (F.obj 𝒢.X).hom := inferInstanceAs (IsProper (pullback.snd 𝒢.X.hom _))
  have hGF : GeometricallyIntegral (F.obj 𝒢.X).hom :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd 𝒢.X.hom _))
  let e₁Over : F.obj 𝒢₁.X ≅ A.toOver := (Grp.forget _).mapIso e₁
  let e₂Over : F.obj 𝒢₂.X ≅ B.toOver := (Grp.forget _).mapIso e₂
  let μIso := Functor.Monoidal.μIso F 𝒢₁.X 𝒢₂.X
  let eOver : F.obj (𝒢₁.X ⊗ 𝒢₂.X) ≅ (A.prod B).toOver :=
    μIso.symm ≪≫ (e₁Over ⊗ᵢ e₂Over) ≪≫ eqToIso (A.prod_toOver B).symm
  have hμ_one : η[F.obj (𝒢₁.X ⊗ 𝒢₂.X)] ≫ μIso.inv = η[F.obj 𝒢₁.X ⊗ F.obj 𝒢₂.X] := by
    apply CartesianMonoidalCategory.hom_ext
    · have h1 : μIso.inv ≫ fst (F.obj 𝒢₁.X) (F.obj 𝒢₂.X) = F.map (fst 𝒢₁.X 𝒢₂.X) := by
        rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst F 𝒢₁.X 𝒢₂.X).symm
      rw [Category.assoc, h1]
      change Functor.LaxMonoidal.ε F ≫ F.map η[𝒢₁.X ⊗ 𝒢₂.X] ≫ F.map (fst 𝒢₁.X 𝒢₂.X) = _
      rw [← F.map_comp, IsMonHom.one_hom]; simp [Functor.obj.η_def]
    · have h2 : μIso.inv ≫ snd (F.obj 𝒢₁.X) (F.obj 𝒢₂.X) = F.map (snd 𝒢₁.X 𝒢₂.X) := by
        rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd F 𝒢₁.X 𝒢₂.X).symm
      rw [Category.assoc, h2]
      change Functor.LaxMonoidal.ε F ≫ F.map η[𝒢₁.X ⊗ 𝒢₂.X] ≫ F.map (snd 𝒢₁.X 𝒢₂.X) = _
      rw [← F.map_comp, IsMonHom.one_hom]; simp [Functor.obj.η_def]
  have he_one : η[F.obj (𝒢₁.X ⊗ 𝒢₂.X)] ≫ eOver.hom = η[(A.prod B).toOver] := by
    simp only [eOver, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, eqToIso.hom, ← Category.assoc]
    rw [hμ_one]
    have he₁ : η[F.obj 𝒢₁.X] ≫ e₁Over.hom = η[A.toOver] := IsMonHom.one_hom e₁.hom.hom.hom
    have he₂ : η[F.obj 𝒢₂.X] ≫ e₂Over.hom = η[B.toOver] := IsMonHom.one_hom e₂.hom.hom.hom
    have htens : η[F.obj 𝒢₁.X ⊗ F.obj 𝒢₂.X] ≫ (e₁Over.hom ⊗ₘ e₂Over.hom) =
        η[A.toOver ⊗ B.toOver] := by
      apply CartesianMonoidalCategory.hom_ext
      · simpa [Functor.obj.η_def] using he₁
      · simpa [Functor.obj.η_def] using he₂
    rw [htens, ← cancel_mono (eqToHom (A.prod_toOver B)), Category.assoc, eqToHom_trans,
      eqToHom_refl, Category.comp_id, prod_one]
  have : IsMonHom eOver.hom := isMonHom_of_one_hom eOver.hom he_one
  exact ⟨𝒢, hP, hS, hG,
    ⟨Grp.mkIso' (G := F.obj (𝒢₁.X ⊗ 𝒢₂.X)) (H := (A.prod B).toOver) eOver⟩⟩

end GoodReduction

section Powers

variable {K : Type u} [Field K]

/-- Iterated product power `Aᵈ` of an abelian variety `A` over `K`, defined recursively by
`A⁰ = trivial K` and `Aᵈ⁺¹ = Aᵈ × A`. -/
def pow (A : AbelianVariety K) : ℕ → AbelianVariety K
  | 0 => AbelianVariety.trivial K
  | d + 1 => AbelianVariety.prod (pow A d) A

/-- The `0`-th product power `A⁰` is `trivial K`. -/
@[simp, grind =]
theorem pow_zero (A : AbelianVariety K) : pow A 0 = AbelianVariety.trivial K := (rfl)

/-- The `(d + 1)`-st product power `Aᵈ⁺¹` is `Aᵈ × A`. -/
@[simp, grind =]
theorem pow_succ (A : AbelianVariety K) (d : ℕ) :
    pow A (d + 1) = AbelianVariety.prod (pow A d) A := (rfl)

/-- The dimension of the `d`-fold power `Aᵈ` equals `d • A.dim`. -/
@[simp]
theorem dim_pow (A : AbelianVariety K) (d : ℕ) : (pow A d).dim = d • A.dim := by
  induction d with
  | zero => simp [pow_zero]
  | succ d ih => rw [pow_succ, dim_prod, ih, succ_nsmul]

/-- Every finite power `Aᵈ` of an abelian variety with good reduction over `R` also has good
reduction over `R`. -/
theorem HasGoodReduction.pow {R : Type u} [CommRing R] [Algebra R K] {A : AbelianVariety K}
    (hA : HasGoodReduction R K A) (d : ℕ) : HasGoodReduction R K (pow A d) := by
  induction d with
  | zero => exact hasGoodReduction_trivial R K
  | succ d ih => exact ih.prod hA

end Powers

end PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### 1b. Elliptic-curve bridges to abelian varieties (under standard Lean axioms) -/

namespace PaperLib.WeierstrassCurve

open _root_.WeierstrassCurve
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.AbelianVariety

/-- Two elliptic Weierstrass curves `W₁, W₂` over a field `K` have isomorphic abelian varieties
`W₁.toAbelianVariety ≅ W₂.toAbelianVariety` if and only if they are related by an admissible
change of variables `C • W₂ = W₁`. -/
theorem toAbelianVariety_iso_iff_exists_variableChange {K : Type u} [Field K]
    (W₁ W₂ : WeierstrassCurve K) [W₁.IsElliptic] [W₂.IsElliptic] :
    Nonempty (W₁.toAbelianVariety ≅ W₂.toAbelianVariety) ↔
      ∃ C : VariableChange K, C • W₂ = W₁ := by
  constructor
  · rintro ⟨e⟩
    let eOver : Over.mk W₁.projModelOver ≅ Over.mk W₂.projModelOver :=
      eqToIso W₁.toAbelianVariety_toOver.symm ≪≫
        AbelianVariety.isoToOver e ≪≫ eqToIso W₂.toAbelianVariety_toOver
    let eSch : W₁.projModel ≅ W₂.projModel := (Over.forget (Spec (.of K))).mapIso eOver
    have he : eSch.hom ≫ W₂.projModelOver = W₁.projModelOver := eOver.hom.w
    have h1 : η[Over.mk W₁.projModelOver] ≫ eOver.hom = η[Over.mk W₂.projModelOver] := by
      simp only [eOver, Iso.trans_hom, eqToIso.hom, AbelianVariety.isoToOver_hom]
      have hA : η[Over.mk W₁.projModelOver] ≫ eqToHom W₁.toAbelianVariety_toOver.symm =
          η[W₁.toAbelianVariety.toOver] := IsMonHom.one_hom _
      have hB : η[W₁.toAbelianVariety.toOver] ≫ AbelianVariety.Hom.toOverHom e.hom =
          η[W₂.toAbelianVariety.toOver] := AbelianVariety.Hom.one_hom e.hom
      have hC : η[W₂.toAbelianVariety.toOver] ≫ eqToHom W₂.toAbelianVariety_toOver =
          η[Over.mk W₂.projModelOver] := IsMonHom.one_hom _
      rw [← Category.assoc, ← Category.assoc, hA, hB, hC]
    obtain ⟨C, ⟨hC, -⟩, -⟩ :=
      W₁.existsUnique_eq_eqToHom_comp_projModelVariableChangeIso_hom eSch he
        (congrArg Over.Hom.left h1)
    exact ⟨C, hC⟩
  · rintro ⟨C, hC⟩
    subst hC
    let fOver : Over.mk (C • W₂).projModelOver ≅ Over.mk W₂.projModelOver :=
      Over.isoMk (W₂.projModelVariableChangeIso C) (by simp)
    let eOver : (C • W₂).toAbelianVariety.toOver ≅ W₂.toAbelianVariety.toOver :=
      eqToIso (C • W₂).toAbelianVariety_toOver ≪≫ fOver ≪≫
        eqToIso W₂.toAbelianVariety_toOver.symm
    have hf_one :
        η[Over.mk (C • W₂).projModelOver] ≫ fOver.hom = η[Over.mk W₂.projModelOver] := by
      ext1; exact projModelZero_projModelVariableChangeIso_hom W₂ C
    have he_one : η[(C • W₂).toAbelianVariety.toOver] ≫ eOver.hom =
        η[W₂.toAbelianVariety.toOver] := by
      simp only [eOver, Iso.trans_hom, eqToIso.hom]
      rw [← Category.assoc, ← Category.assoc, IsMonHom.one_hom, hf_one, IsMonHom.one_hom]
    have he_inv_one : η[W₂.toAbelianVariety.toOver] ≫ eOver.inv =
        η[(C • W₂).toAbelianVariety.toOver] := by
      rw [← he_one, Category.assoc, eOver.hom_inv_id, Category.comp_id]
    let fwd := (AbelianVariety.Hom.equivPointed _ _).symm ⟨eOver.hom, he_one⟩
    let bwd := (AbelianVariety.Hom.equivPointed _ _).symm ⟨eOver.inv, he_inv_one⟩
    refine ⟨⟨fwd, bwd, ?_, ?_⟩⟩
    · apply AbelianVariety.Hom.toOverHom_injective
      rw [AbelianVariety.Hom.toOverHom_comp, AbelianVariety.Hom.toOverHom_id]
      simp only [fwd, bwd, AbelianVariety.Hom.toOverHom_equivPointed_symm_apply]
      exact eOver.hom_inv_id
    · apply AbelianVariety.Hom.toOverHom_injective
      rw [AbelianVariety.Hom.toOverHom_comp, AbelianVariety.Hom.toOverHom_id]
      simp only [fwd, bwd, AbelianVariety.Hom.toOverHom_equivPointed_symm_apply]
      exact eOver.inv_hom_id

/-- Isomorphic elliptic curves have equal `j`-invariants. -/
theorem j_eq_of_toAbelianVariety_iso {K : Type u} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic]
    (h : Nonempty (W₁.toAbelianVariety ≅ W₂.toAbelianVariety)) : W₁.j = W₂.j := by
  obtain ⟨C, rfl⟩ := (toAbelianVariety_iso_iff_exists_variableChange W₁ W₂).mp h
  exact variableChange_j W₂ C

private theorem grpMk_toAbelianVariety_eq {K : Type u} [Field K]
    {W₁ W₂ : WeierstrassCurve K} [W₁.IsElliptic] [W₂.IsElliptic] (h : W₁ = W₂) :
    Grp.mk W₁.toAbelianVariety.toOver = Grp.mk W₂.toAbelianVariety.toOver := by
  subst h; rfl

/-- If the minimal Weierstrass equation of an elliptic curve `W` over `K` has good reduction over a
DVR `R`, then `W.toAbelianVariety` has good reduction over `R` in the abelian-variety sense. -/
theorem HasGoodReduction.hasGoodReduction_toAbelianVariety {R K : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} [W.IsElliptic]
    (h : (W.minimal R).HasGoodReduction R) :
    HasGoodReduction R K W.toAbelianVariety := by
  let Wmin := W.minimal R
  have : Wmin.IsElliptic := h.isElliptic
  let W₀ := Wmin.integralModel R
  have hΔ : IsUnit W₀.Δ := (hasGoodReduction_iff_isUnit_integralModel_Δ R Wmin).mp h
  have : W₀.IsElliptic := ⟨hΔ⟩
  have hbc : W₀.map (algebraMap R K) = Wmin := baseChange_integralModel_eq R Wmin
  have hmin_good : HasGoodReduction R K Wmin.toAbelianVariety := by
    let F := Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap R K)))
    let 𝒢 : Grp (Over (Spec (.of R))) := Grp.mk (Over.mk W₀.projModelOver)
    have hP : IsProper 𝒢.X.hom := W₀.isProper_projModelOver
    have hS : Smooth 𝒢.X.hom := SmoothOfRelativeDimension.smooth 1 W₀.projModelOver
    have hG : GeometricallyIntegral 𝒢.X.hom := W₀.geometricallyIntegral_projModelOver
    have : IsMonHom (W₀.projModelOverBaseChangeIso (algebraMap R K)).hom :=
      W₀.isMonHom_projModelOverBaseChangeIso_hom (algebraMap R K)
    let e₁ : F.mapGrp.obj 𝒢 ≅ Grp.mk (Over.mk (W₀.map (algebraMap R K)).projModelOver) :=
      (Grp.mkIso' (W₀.projModelOverBaseChangeIso (algebraMap R K))).symm
    let e₂ : Grp.mk (Over.mk (W₀.map (algebraMap R K)).projModelOver) ≅
        Grp.mk (W₀.map (algebraMap R K)).toAbelianVariety.toOver :=
      Grp.mkIso (eqToIso (W₀.map (algebraMap R K)).toAbelianVariety_toOver.symm)
        (IsMonHom.one_hom (eqToHom (W₀.map (algebraMap R K)).toAbelianVariety_toOver.symm))
        (IsMonHom.mul_hom (eqToHom (W₀.map (algebraMap R K)).toAbelianVariety_toOver.symm))
    exact ⟨𝒢, hP, hS, hG,
      ⟨e₁ ≪≫ e₂ ≪≫ eqToIso (grpMk_toAbelianVariety_eq hbc)⟩⟩
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  have hiso : Nonempty (Wmin.toAbelianVariety ≅ W.toAbelianVariety) :=
    (toAbelianVariety_iso_iff_exists_variableChange Wmin W).mpr ⟨C, hC⟩
  exact hmin_good.of_iso hiso.some

end PaperLib.WeierstrassCurve

/-! ### 2. Base cases and hypothesis sharpness for Shafarevich finiteness of abelian varieties
(under standard Lean axioms) -/

namespace PaperLib.AlgebraicGeometry.AbelianVariety

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.AbelianVariety

/-- **Base case (under standard Lean axioms) (`g = 0`)**: over any field `K`, every `0`-dimensional
abelian variety is
isomorphic to `AbelianVariety.trivial K`, so Shafarevich finiteness holds unconditionally with
`n = 1`. -/
theorem shafarevich_abelianVariety_dim_zero (K : Type u) [Field K] :
    ∃ (n : ℕ) (B : Fin n → AbelianVariety K),
      ∀ A : AbelianVariety K, A.dim = (0 : WithBot ℕ∞) →
        ∃ i : Fin n, Nonempty (A ≅ B i) :=
  ⟨1, fun _ ↦ AbelianVariety.trivial K, fun A hA ↦
    ⟨0, ⟨((isZero_iff_dim_eq_zero A).mpr hA).iso (isZeroTrivial K)⟩⟩⟩

private theorem finite_heightOneSpectrum_mem {O : Type*} [CommRing O] [IsDedekindDomain O]
    {a : O} (ha : a ≠ 0) :
    {v : IsDedekindDomain.HeightOneSpectrum O | a ∈ v.asIdeal}.Finite := by
  have hI : Ideal.span {a} ≠ ⊥ := fun h ↦ ha (Ideal.span_singleton_eq_bot.mp h)
  refine Set.Finite.of_finite_image
    ((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).toFinset.finite_toSet.subset
      ?_) (fun v₁ _ v₂ _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)
  rintro _ ⟨v, hv, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hI]
  exact ⟨v.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr hv⟩

private theorem isUnit_two_localizationAtPrime_rat
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ))
    (hv : (2 : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal) :
    IsUnit (2 : Localization.AtPrime v.asIdeal) := by
  have hmem : (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal.primeCompl := hv
  simpa only [map_ofNat] using
    IsLocalization.map_units (Localization.AtPrime v.asIdeal) ⟨2, hmem⟩

/-- **Under standard Lean axioms, nontrivial positive witness (`g = 1` over `ℚ`)**: the curve `y²
= x³ - x` (`Δ = 64`)
over `ℚ` defines a nontrivial `1`-dimensional abelian variety with good reduction at every finite
place of `ℚ` not dividing `2`. -/
theorem exists_rat_elliptic_goodReduction_away_from_two :
    ∃ A : AbelianVariety ℚ, A.dim = (1 : WithBot ℕ∞) ∧ Nontrivial A.toScheme ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ),
        (2 : NumberField.RingOfIntegers ℚ) ∉ v.asIdeal →
        HasGoodReduction (Localization.AtPrime v.asIdeal) ℚ A := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hΔ : W.Δ = 64 := by
    simp [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    norm_num
  have : W.IsElliptic := by rw [WeierstrassCurve.isElliptic_iff, hΔ]; norm_num
  have hnt : Nontrivial W.toAbelianVariety.toScheme := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : W.toAbelianVariety.dim = 0 := by
      rw [dim_def, TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton]; exact hsub
    rw [WeierstrassCurve.dim_toAbelianVariety] at h0
    exact one_ne_zero h0
  refine ⟨W.toAbelianVariety, WeierstrassCurve.dim_toAbelianVariety W, hnt, fun v hv ↦ ?_⟩
  let R := Localization.AtPrime v.asIdeal
  let W₀ : WeierstrassCurve R := ⟨0, 0, 0, -1, 0⟩
  have hWbc : W = W₀.baseChange ℚ := by ext <;> simp [W, W₀, WeierstrassCurve.baseChange]
  have : W.IsIntegral R := ⟨⟨W₀, hWbc⟩⟩
  have hΔR : (W.integralModel R).Δ = (2 : R) ^ 6 := by
    apply IsFractionRing.injective R ℚ
    rw [WeierstrassCurve.integralModel_Δ_eq R W, hΔ, map_pow, map_ofNat]
    norm_num
  have hgoodW : W.HasGoodReduction R := by
    rw [WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ R W, hΔR]
    exact (isUnit_two_localizationAtPrime_rat v hv).pow 6
  exact PaperLib.WeierstrassCurve.HasGoodReduction.hasGoodReduction_toAbelianVariety
    (hgoodW.hasGoodReduction_minimal R)

/-- **Sharpness (under standard Lean axioms) (dropping `S.Finite`)**: without restricting the set of
bad-reduction
places, there are infinitely many pairwise non-isomorphic `1`-dimensional abelian varieties over
`ℚ`, witnessed by the family `W_k : y² = x³ + k x + 1` (`j(W_k) = 6912 k³ / (4 k³ + 27)`). -/
theorem not_shafarevich_abelianVariety_without_finite_bad_places :
    ¬ ∃ (n : ℕ) (B : Fin n → AbelianVariety ℚ),
      ∀ A : AbelianVariety ℚ, A.dim = (1 : WithBot ℕ∞) →
        ∃ i : Fin n, Nonempty (A ≅ B i) := by
  rintro ⟨n, B, hB⟩
  let W : ℕ → WeierstrassCurve ℚ := fun k ↦ ⟨0, 0, 0, (k : ℚ), 1⟩
  have hΔ : ∀ k : ℕ, (W k).Δ = -16 * (4 * (k : ℚ) ^ 3 + 27) := fun k ↦ by
    simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hpos : ∀ k : ℕ, (0 : ℚ) < 4 * (k : ℚ) ^ 3 + 27 := fun k ↦ by positivity
  have hEll : ∀ k : ℕ, (W k).IsElliptic := fun k ↦ by
    rw [WeierstrassCurve.isElliptic_iff, hΔ k]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (hpos k).ne')
  have hj : ∀ k : ℕ, @WeierstrassCurve.j ℚ _ (W k) (hEll k) =
      6912 * (k : ℚ) ^ 3 / (4 * (k : ℚ) ^ 3 + 27) := by
    intro k
    have : (W k).IsElliptic := hEll k
    have hc4 : (W k).c₄ = -48 * (k : ℚ) := by
      simp only [W, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; ring
    have hden : 4 * (k : ℚ) ^ 3 + 27 ≠ 0 := (hpos k).ne'
    have hΔinv : (↑((W k).Δ'⁻¹) : ℚ) = ((W k).Δ)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    rw [WeierstrassCurve.j, hΔinv, hc4, hΔ k]
    field_simp [hden]
    ring
  have hpick : ∀ k : ℕ, ∃ i : Fin n,
      Nonempty ((@WeierstrassCurve.toAbelianVariety ℚ _ (W k) (hEll k)) ≅ B i) := fun k ↦ by
    have : (W k).IsElliptic := hEll k
    exact hB (W k).toAbelianVariety (WeierstrassCurve.dim_toAbelianVariety (W k))
  choose f hf using hpick
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have : (W k₁).IsElliptic := hEll k₁
  have : (W k₂).IsElliptic := hEll k₂
  have hiso : Nonempty ((W k₁).toAbelianVariety ≅ (W k₂).toAbelianVariety) :=
    ⟨(hf k₁).some ≪≫ eqToIso (congrArg B hfeq) ≪≫ (hf k₂).some.symm⟩
  have hjeq := PaperLib.WeierstrassCurve.j_eq_of_toAbelianVariety_iso hiso
  rw [hj k₁, hj k₂, div_eq_div_iff (hpos k₁).ne' (hpos k₂).ne'] at hjeq
  have hcube : (k₁ : ℚ) ^ 3 = (k₂ : ℚ) ^ 3 := by linarith
  have hnat : k₁ ^ 3 = k₂ ^ 3 := by exact_mod_cast hcube
  exact hne (Nat.pow_left_injective (by decide : 3 ≠ 0) hnat)

/-- **Sharpness (under standard Lean axioms) (dropping fixed dimension `g`)**: even for the finite
set `S₂` of places
of `ℚ` dividing `2`, there are infinitely many pairwise non-isomorphic abelian varieties over
`ℚ` with good reduction outside `S₂`, witnessed by the powers `Eᵈ` (`d : ℕ`) of `y² = x³ - x`. -/
theorem not_shafarevich_abelianVariety_without_dim_bound :
    let S₂ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :=
      {v | (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal}
    S₂.Finite ∧
    ¬ ∃ (n : ℕ) (B : Fin n → AbelianVariety ℚ),
      ∀ A : AbelianVariety ℚ,
        (∀ v ∉ S₂, HasGoodReduction (Localization.AtPrime v.asIdeal) ℚ A) →
        ∃ i : Fin n, Nonempty (A ≅ B i) := by
  intro S₂
  have h2ne : (2 : NumberField.RingOfIntegers ℚ) ≠ 0 := by norm_num
  refine ⟨finite_heightOneSpectrum_mem h2ne, ?_⟩
  rintro ⟨n, B, hB⟩
  obtain ⟨E, hEdim, -, hEgood⟩ := exists_rat_elliptic_goodReduction_away_from_two
  have hpick : ∀ d : ℕ, ∃ i : Fin n, Nonempty (pow E d ≅ B i) :=
    fun d ↦ hB (pow E d) fun v hv ↦ (hEgood v hv).pow d
  choose f hf using hpick
  obtain ⟨d₁, d₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hiso : pow E d₁ ≅ pow E d₂ :=
    (hf d₁).some ≪≫ eqToIso (congrArg B hfeq) ≪≫ (hf d₂).some.symm
  have hdim := dim_eq_of_iso hiso
  rw [dim_pow, dim_pow, hEdim, nsmul_eq_mul, nsmul_eq_mul, _root_.mul_one, _root_.mul_one] at hdim
  exact hne (by exact_mod_cast hdim)

end PaperLib.AlgebraicGeometry.AbelianVariety

/-! ### 3. Base cases and genus-unbounded sharpness for Shafarevich finiteness of curves
(under standard Lean axioms) -/

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry

/-- **Base case (under standard Lean axioms) (`g = 0` with a rational point)**: over any field `K`,
every regular proper
curve `X` of genus `0` admitting a `K`-rational point is `K`-isomorphic to `ℙ¹_K`. -/
theorem iso_projectiveLine_of_genus_zero_of_rationalPoint (K : Type u) [Field K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K]
    [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
      IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    (hg : X.genus K = 0) (hs : Nonempty ((X ↘ Spec (.of K)).RationalPoint K)) :
    Nonempty (Over.mk (X ↘ Spec (.of K)) ≅
      Over.mk (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))) := by
  obtain ⟨s⟩ := hs
  have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) := by
    have hring : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    rw [hring, Spec.map_id]
  obtain ⟨e, he⟩ := X.exists_iso_projectiveLine_of_genus_eq_zero_of_section (k := K)
    (by rwa [← X.genus_def K]) (s.comp_eq.trans hid)
  exact ⟨Over.isoMk e he.comp_over⟩

/-- **Shafarevich finiteness form of the `g = 0` base case**: over any field `K`, there is a single
`K`-isomorphism class (represented by `ℙ¹_K`) of regular proper curves of genus `0` admitting a
`K`-rational point. -/
theorem shafarevich_curve_genus_zero_of_rationalPoint (K : Type u) [Field K] :
    ∃ (n : ℕ) (Y : Fin n → Scheme.{u}) (toK : ∀ i, Y i ⟶ Spec (.of K)),
      ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsCurveOver K]
        [∀ y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X,
          IsDiscreteValuationRing (X.presheaf.stalk (y : X))],
        X.genus K = 0 →
        Nonempty ((X ↘ Spec (.of K)).RationalPoint K) →
        ∃ i : Fin n, Nonempty (Over.mk (X ↘ Spec (.of K)) ≅ Over.mk (toK i)) :=
  ⟨1, fun _ ↦ TauCeti.AlgebraicGeometry.projectiveLine K,
    fun _ ↦ TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K),
    fun X _ _ _ hg hs ↦ ⟨0, iso_projectiveLine_of_genus_zero_of_rationalPoint K X hg hs⟩⟩

/-- **Under standard Lean axioms, everywhere-good witness (`ℙ¹_K`)**: over any algebraic number
field `K`, the
projective line `ℙ¹_K` has good reduction at every finite place `v` of `K`. -/
theorem hasGoodReduction_projectiveLine_everywhere (K : Type u) [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    PaperLib.AlgebraicGeometry.HasGoodReduction (Localization.AtPrime v.asIdeal) K
      (TauCeti.AlgebraicGeometry.projectiveLine K)
      (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K)) :=
  PaperLib.AlgebraicGeometry.HasGoodReduction.projectiveLine (Localization.AtPrime v.asIdeal) K

section FermatGoodReduction

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem flat_quotient_dehomogenize_fermatPoly (R : Type u) [CommRing R]
    {n : ℕ} (hn : 1 ≤ n) (i : Fin 3) :
    Module.Flat R (MvPolynomial (Fin 2) R ⧸
      Ideal.span {TauCeti.dehomogenize i (TauCeti.fermatPoly R n)}) := by
  let A := MvPolynomial (Fin 1) R
  let e : MvPolynomial (Fin 2) R ≃ₐ[R] Polynomial A := MvPolynomial.finSuccEquiv R 1
  let f : MvPolynomial (Fin 2) R := TauCeti.dehomogenize i (TauCeti.fermatPoly R n)
  let p : Polynomial A := e f
  have hX0 : e (X (0 : Fin 2)) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have hX1 : e (X (1 : Fin 2)) = Polynomial.C (X (0 : Fin 1)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  have hp_monic : p.Monic := by
    have hpos : n ≠ 0 := by omega
    fin_cases i
    · have hp : p = Polynomial.X ^ n + Polynomial.C (1 - X (0 : Fin 1) ^ n) := by
        change e (TauCeti.dehomogenize 0 (TauCeti.fermatPoly R n)) = _
        rw [TauCeti.dehomogenize_zero_fermatPoly, map_sub, map_add, map_one, map_pow, map_pow,
          hX0, hX1, map_sub, map_one, map_pow, add_comm (1 : Polynomial A), add_sub_assoc]
      rw [hp]
      exact Polynomial.monic_X_pow_add_C _ hpos
    · have hp : p = Polynomial.X ^ n + Polynomial.C (1 - X (0 : Fin 1) ^ n) := by
        change e (TauCeti.dehomogenize 1 (TauCeti.fermatPoly R n)) = _
        rw [TauCeti.dehomogenize_one_fermatPoly, map_sub, map_add, map_one, map_pow, map_pow,
          hX0, hX1, map_sub, map_one, map_pow, add_sub_assoc]
      rw [hp]
      exact Polynomial.monic_X_pow_add_C _ hpos
    · have hp : p = Polynomial.X ^ n + Polynomial.C (X (0 : Fin 1) ^ n - 1) := by
        change e (TauCeti.dehomogenize 2 (TauCeti.fermatPoly R n)) = _
        rw [TauCeti.dehomogenize_two_fermatPoly, map_sub, map_add, map_one, map_pow, map_pow,
          hX0, hX1, map_sub, map_one, map_pow, add_sub_assoc]
      rw [hp]
      exact Polynomial.monic_X_pow_add_C _ hpos
  let pb := AdjoinRoot.powerBasis' hp_monic
  have : Module.Free A (AdjoinRoot p) := Module.Free.of_basis pb.basis
  have : Module.Flat A (AdjoinRoot p) := inferInstance
  have : Module.Flat R A := inferInstance
  have : Module.Flat R (AdjoinRoot p) := Module.Flat.trans R A (AdjoinRoot p)
  have hmap : Ideal.map e.toRingHom (Ideal.span {f}) = Ideal.span {p} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let eqv : (MvPolynomial (Fin 2) R ⧸ Ideal.span {f}) ≃ₐ[R] AdjoinRoot p :=
    (Ideal.quotientEquivAlg (Ideal.span {f}) (Ideal.span {p}) e hmap.symm).trans
      (AlgEquiv.refl : (Polynomial A ⧸ Ideal.span {p}) ≃ₐ[R] AdjoinRoot p)
  exact Module.Flat.of_linearEquiv eqv.toLinearEquiv

private theorem flat_and_lfp_fermatCurve_over (R : Type u) [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    Flat (TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R)) ∧
      LocallyOfFinitePresentation (TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R)) := by
  let hG := TauCeti.isHomogeneous_fermatPoly R n
  let I := TauCeti.AlgebraicGeometry.projectivePlaneCurve.ideal hG
  let 𝒰 := (Proj.affineOpenCoverOfIrrelevantLESpan I.quotientGrading
    (fun i : Fin 3 ↦ Ideal.Quotient.mk I.toIdeal (X i))
    I.mk_X_mem_quotientGrading (fun _ ↦ one_pos) I.irrelevant_le_span_range_mk_X).openCover
  have hchart (i : 𝒰.I₀) :
      Flat (𝒰.f i ≫ (TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R))) ∧
      LocallyOfFinitePresentation
        (𝒰.f i ≫ (TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R))) := by
    let j : Fin 3 := i
    have hcomp : 𝒰.f i ≫ (TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R)) =
        Spec.map (CommRingCat.ofHom (algebraMap R
          (HomogeneousLocalization.Away I.quotientGrading
            (Ideal.Quotient.mk I.toIdeal (X j))))) := by
      change Proj.awayι _ _ (I.mk_X_mem_quotientGrading j) one_pos ≫
        (TauCeti.AlgebraicGeometry.projectivePlaneCurve hG ↘ Spec (.of R)) = _
      rw [HomogeneousIdeal.over_proj_quotientGrading, Proj.awayι_toSpecCoeff]
    let eqv : HomogeneousLocalization.Away I.quotientGrading
        (Ideal.Quotient.mk I.toIdeal (X j)) ≃ₐ[R]
        (MvPolynomial (Fin 2) R ⧸
          Ideal.span {TauCeti.dehomogenize j (TauCeti.fermatPoly R n)}) :=
      (I.awayEquivDehomogenize j).trans
        (Ideal.quotientEquivAlgOfEq R
          (TauCeti.AlgebraicGeometry.projectivePlaneCurve.map_dehomogenize_ideal hG j))
    have hFlatQ : Module.Flat R (MvPolynomial (Fin 2) R ⧸
        Ideal.span {TauCeti.dehomogenize j (TauCeti.fermatPoly R n)}) :=
      flat_quotient_dehomogenize_fermatPoly R hn j
    have hFPQ : Algebra.FinitePresentation R (MvPolynomial (Fin 2) R ⧸
        Ideal.span {TauCeti.dehomogenize j (TauCeti.fermatPoly R n)}) :=
      Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
    have hFlatAway : Flat (Spec.map (CommRingCat.ofHom (algebraMap R
        (HomogeneousLocalization.Away I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (X j)))))) := by
      rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
      exact Module.Flat.of_linearEquiv eqv.toLinearEquiv
    have hLFPAway : LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap R
        (HomogeneousLocalization.Away I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (X j)))))) := by
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation),
        CommRingCat.hom_ofHom, RingHom.finitePresentation_algebraMap]
      exact Algebra.FinitePresentation.equiv eqv.symm
    exact ⟨hcomp.symm ▸ hFlatAway, hcomp.symm ▸ hLFPAway⟩
  have : IsZariskiLocalAtSource @Flat :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Flat)
  have : IsZariskiLocalAtSource @LocallyOfFinitePresentation :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FinitePresentation)
  exact ⟨IsZariskiLocalAtSource.of_openCover (P := @Flat) 𝒰 fun i ↦ (hchart i).1,
    IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFinitePresentation) 𝒰
      fun i ↦ (hchart i).2⟩

private theorem projectivePlaneCurve_over_eq {L : Type u} [Field L]
    {G₁ G₂ : MvPolynomial (Fin 3) L} {d : ℕ} (h : G₁ = G₂)
    (hG₁ : G₁.IsHomogeneous d) (hG₂ : G₂.IsHomogeneous d) :
    Over.mk (TauCeti.AlgebraicGeometry.projectivePlaneCurve hG₁ ↘ Spec (.of L)) =
      Over.mk (TauCeti.AlgebraicGeometry.projectivePlaneCurve hG₂ ↘ Spec (.of L)) := by
  subst h; rfl

private theorem hasGoodReduction_fermatCurve {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {n : ℕ} (hn : 1 ≤ n) (hu : IsUnit (n : R)) :
    PaperLib.AlgebraicGeometry.HasGoodReduction R K (TauCeti.AlgebraicGeometry.fermatCurve K n)
      (TauCeti.AlgebraicGeometry.fermatCurve K n ↘ Spec (.of K)) := by
  have ⟨hFlat, hLFP⟩ := flat_and_lfp_fermatCurve_over R hn
  have hProper : IsProper (TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R)) :=
    TauCeti.AlgebraicGeometry.isProper_fermatCurve_over R n
  have hpb_over (L : Type u) [Field L] [Algebra R L] :
      Nonempty (TauCeti.genericFiber R L
          (TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R)) ≅
        Over.mk (TauCeti.AlgebraicGeometry.fermatCurve L n ↘ Spec (.of L))) := by
    let hG := TauCeti.isHomogeneous_fermatPoly R n
    have hpb := TauCeti.AlgebraicGeometry.projectivePlaneCurve.isPullback_baseChangeMap L hG
    let e₁ : TauCeti.genericFiber R L
        (TauCeti.AlgebraicGeometry.projectivePlaneCurve hG ↘ Spec (.of R)) ≅
        Over.mk (TauCeti.AlgebraicGeometry.projectivePlaneCurve
          (hG.map (algebraMap R L)) ↘ Spec (.of L)) :=
      Over.isoMk hpb.isoPullback.symm (by simp)
    exact ⟨e₁ ≪≫ eqToIso (projectivePlaneCurve_over_eq
      (TauCeti.map_fermatPoly (algebraMap R L) n)
      (hG.map (algebraMap R L)) (TauCeti.isHomogeneous_fermatPoly L n))⟩
  let M : TauCeti.Model R K (TauCeti.AlgebraicGeometry.fermatCurve K n)
      (TauCeti.AlgebraicGeometry.fermatCurve K n ↘ Spec (.of K)) :=
    { total := TauCeti.AlgebraicGeometry.fermatCurve R n
      toBase := TauCeti.AlgebraicGeometry.fermatCurve R n ↘ Spec (.of R)
      flat := hFlat
      locallyOfFinitePresentation := hLFP
      quasiCompact := inferInstance
      quasiSeparated := inferInstance
      genericFiberIso := (hpb_over K).some }
  have hnK : (n : K) ≠ 0 := (by simpa using hu.map (algebraMap R K) : IsUnit (n : K)).ne_zero
  have hnRes : (n : IsLocalRing.ResidueField R) ≠ 0 :=
    (by simpa using hu.map (algebraMap R (IsLocalRing.ResidueField R)) :
      IsUnit (n : IsLocalRing.ResidueField R)).ne_zero
  have hsmK : SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.fermatCurve K n ↘ Spec (.of K)) :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_fermatCurve hnK
  have hsmRes : SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.fermatCurve (IsLocalRing.ResidueField R) n ↘
        Spec (.of (IsLocalRing.ResidueField R))) :=
    TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_fermatCurve hnRes
  have hsmSpec : SmoothOfRelativeDimension 1 (TauCeti.specialFiber R M.toBase).hom := by
    have : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 1) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact (MorphismProperty.over_iso_iff (@SmoothOfRelativeDimension 1)
      (hpb_over (IsLocalRing.ResidueField R)).some).mpr hsmRes
  exact PaperLib.AlgebraicGeometry.HasGoodReduction.of_specialFiber M hProper hsmK hsmSpec

end FermatGoodReduction

/-- **Sharpness (under standard Lean axioms) (dropping fixed genus `g`)**: even for the finite set
`S₂` of places of
`ℚ` dividing `2`, there are infinitely many pairwise non-isomorphic smooth proper geometrically
integral curves over `ℚ` of genus `≥ 2` having good reduction outside `S₂`, witnessed by the
Fermat curves `X₀ᵈ + X₁ᵈ - X₂ᵈ = 0` with `d = 2^(k + 2)` (`k : ℕ`). -/
theorem not_shafarevich_curve_without_genus_bound :
    let S₂ : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ)) :=
      {v | (2 : NumberField.RingOfIntegers ℚ) ∈ v.asIdeal}
    S₂.Finite ∧
    ¬ ∃ (n : ℕ) (Y : Fin n → Scheme.{0}) (toK : ∀ i, Y i ⟶ Spec (.of ℚ)),
      ∀ (X : Scheme.{0}) [X.Over (Spec (.of ℚ))] [IsProper (X ↘ Spec (.of ℚ))]
        [SmoothOfRelativeDimension 1 (X ↘ Spec (.of ℚ))]
        [GeometricallyIntegral (X ↘ Spec (.of ℚ))],
        2 ≤ X.genus ℚ →
        (∀ v ∉ S₂, PaperLib.AlgebraicGeometry.HasGoodReduction
          (Localization.AtPrime v.asIdeal) ℚ X (X ↘ Spec (.of ℚ))) →
        ∃ i : Fin n, Nonempty (Over.mk (X ↘ Spec (.of ℚ)) ≅ Over.mk (toK i)) := by
  intro S₂
  have h2ne : (2 : NumberField.RingOfIntegers ℚ) ≠ 0 := by norm_num
  refine ⟨PaperLib.AlgebraicGeometry.AbelianVariety.finite_heightOneSpectrum_mem h2ne, ?_⟩
  rintro ⟨n, Y, toK, hY⟩
  let d : ℕ → ℕ := fun k ↦ 2 ^ (k + 2)
  have hd4 : ∀ k : ℕ, 4 ≤ d k := fun k ↦ by
    simpa [d, pow_add] using Nat.mul_le_mul_right 4 (Nat.one_le_pow k 2 (by decide))
  have hdQ : ∀ k : ℕ, (d k : ℚ) ≠ 0 := fun k ↦ by
    exact_mod_cast (by have := hd4 k; omega : d k ≠ 0)
  have hneZ : ∀ k, NeZero (d k) := fun k ↦ ⟨by have := hd4 k; omega⟩
  have hneQ : ∀ k, NeZero (d k : ℚ) := fun k ↦ ⟨hdQ k⟩
  have hsm : ∀ k, SmoothOfRelativeDimension 1
      (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k) ↘ Spec (.of ℚ)) :=
    fun k ↦ TauCeti.AlgebraicGeometry.smoothOfRelativeDimension_one_fermatCurve (hdQ k)
  have hgi : ∀ k, GeometricallyIntegral
      (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k) ↘ Spec (.of ℚ)) :=
    fun k ↦ TauCeti.AlgebraicGeometry.geometricallyIntegral_fermatCurve (hdQ k)
  have hpick : ∀ k : ℕ, ∃ i : Fin n,
      Nonempty (Over.mk (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k) ↘ Spec (.of ℚ)) ≅
        Over.mk (toK i)) := by
    intro k
    have := hneZ k; have := hneQ k; have := hsm k; have := hgi k
    have hgen : 2 ≤ (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k)).genus ℚ := by
      rw [TauCeti.AlgebraicGeometry.genus_fermatCurve_of_neZero ℚ (d k)]
      have h4 := hd4 k
      have hmul : 6 ≤ (d k - 1) * (d k - 2) :=
        Nat.mul_le_mul (by omega : 3 ≤ d k - 1) (by omega : 2 ≤ d k - 2)
      exact le_trans (by decide : 2 ≤ 6 / 2) (Nat.div_le_div_right hmul)
    refine hY (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k)) hgen fun v hv ↦ ?_
    have h2u := PaperLib.AlgebraicGeometry.AbelianVariety.isUnit_two_localizationAtPrime_rat v hv
    exact hasGoodReduction_fermatCurve (by have := hd4 k; omega)
      (by simpa [d] using h2u.pow (k + 2))
  choose f hf using hpick
  obtain ⟨k₁, k₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have := hneZ k₁; have := hneQ k₁; have := hsm k₁; have := hgi k₁
  have := hneZ k₂; have := hneQ k₂; have := hsm k₂; have := hgi k₂
  have hiso : Over.mk (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₁) ↘ Spec (.of ℚ)) ≅
      Over.mk (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₂) ↘ Spec (.of ℚ)) :=
    (hf k₁).some ≪≫ eqToIso (by rw [hfeq]) ≪≫ (hf k₂).some.symm
  have hgen_eq : (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₁)).genus ℚ =
      (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₂)).genus ℚ := by
    have hid : Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ)) = 𝟙 (Spec (.of ℚ)) := by
      have hring : CommRingCat.ofHom (algebraMap ℚ ℚ) = 𝟙 (CommRingCat.of ℚ) := rfl
      rw [hring, Spec.map_id]
    let g : TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₁) ⟶
        TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₂) := hiso.hom.left
    have : IsIso g := (Over.forget (Spec (.of ℚ))).map_isIso hiso.hom
    have hpb : IsPullback g
        (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₁) ↘ Spec (.of ℚ))
        (TauCeti.AlgebraicGeometry.fermatCurve ℚ (d k₂) ↘ Spec (.of ℚ))
        (Spec.map (CommRingCat.ofHom (algebraMap ℚ ℚ))) := by
      rw [hid]; exact IsPullback.of_horiz_isIso ⟨by simpa [g] using hiso.hom.w⟩
    exact genus_eq_of_isPullback_specMap hpb
  rw [TauCeti.AlgebraicGeometry.genus_fermatCurve_of_neZero ℚ (d k₁),
    TauCeti.AlgebraicGeometry.genus_fermatCurve_of_neZero ℚ (d k₂)] at hgen_eq
  have hmono : ∀ a b : ℕ, 4 ≤ a → a < b →
      (a - 1) * (a - 2) / 2 < (b - 1) * (b - 2) / 2 := fun a b ha hab ↦ by
    have hstep : (a - 1) * (a - 2) + 2 ≤ (b - 1) * (b - 2) := by
      have hmul : a * (a - 1) ≤ (b - 1) * (b - 2) := Nat.mul_le_mul (by omega) (by omega)
      have hdiff : (a - 1) * (a - 2) + 2 * (a - 1) = a * (a - 1) := by
        zify [show 1 ≤ a by omega, show 2 ≤ a by omega]; ring
      omega
    omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd hgen_eq
      (hmono (d k₁) (d k₂) (hd4 k₁) (Nat.pow_lt_pow_right (by decide) (by omega))).ne
  · exact absurd hgen_eq.symm
      (hmono (d k₂) (d k₁) (hd4 k₂) (Nat.pow_lt_pow_right (by decide) (by omega))).ne

end PaperLib.AlgebraicGeometry
