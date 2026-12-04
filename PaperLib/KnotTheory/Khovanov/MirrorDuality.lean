module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Homology.Embedding.Regrade
public import TauCeti.Algebra.Homology.PrincipalIdealRing
public import TauCeti.Algebra.Homology.UniversalCoefficient.Basic
public import TauCeti.KnotTheory.Khovanov.Homology
public import TauCeti.KnotTheory.Khovanov.Mirror

import TauCeti.KnotTheory.Khovanov.Unlink
import TauCeti.LinearAlgebra.Dimension.Localization

/-!
# Khovanov Mirror Duality, Universal Coefficient Exact Sequence, and Extreme-Degree Freeness

For a planar oriented diagram `D` with mirror diagram `D.mirror`, reflecting strands exchanges
positive and negative crossings and identifies `C^{*, j}(D.mirror; R)` with
`Hom_R(C^{*, -j}(D; R), R[0])` (`TauCeti.OrientedPDCode.khovanovComplexMirrorIso`). Comparing
Mathlib's signed `Hom`-complex differential `(-1)^{i + 1} (φ ∘ d)` with the unsigned Yoneda
differential on `K_{-•}` and applying the universal coefficient theorem yields:
(1) sign-twisted `Hom`/Yoneda and regraded homology comparisons (`H_m(K_{-•}) ≅ H^{-m}(K^•)`);
(2) an `R`-split short exact sequence
`0 ⟶ Ext¹_R(Kh^{-i + 1, -j}(D; R), R) ⟶ Kh^{i, j}(D.mirror; R) ⟶ Hom_R(Kh^{-i, -j}(D; R), R) ⟶ 0`
over any PID `R`; and
(3) field/projective Kronecker duality and `finrank` symmetry, canonical bottom-vs-top duality over
*every* commutative ring `R`, and bottom-degree freeness over any PID `R`.

## Main declarations

- `CochainComplex.linearHomComplexSingleZeroIsoLinearYonedaObj`,
  `CochainComplex.regradeInverseHomologyIso`, `CochainComplex.regradeZeroInverseHomologyIso`.
- `TauCeti.OrientedPDCode.khovanovMirrorExtToHomology`, `khovanovMirrorKronecker`,
  `khovanovMirrorKroneckerSection`, `khovanovMirrorUctShortComplex`,
  `khovanovMirrorUctShortComplex_shortExact`, `khovanovMirrorUctSplitting`,
  `khovanovMirrorUctBiprodIso`, `khovanovMirrorUctEquiv`.
- `TauCeti.OrientedPDCode.khovanovMirrorDualEquivOfProjective`, `khovanovMirrorDualEquivField`,
  `finrank_khovanovHomology_mirror_field`, `finrank_khovanovHomology_mirror_pid`,
  `khovanovMirrorBottomDualTopEquiv`, `free_khovanovHomology_neg_negativeCrossingCount`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian HomologicalComplex

universe u v

namespace CochainComplex

section RegradeInverseHomology

open ComplexShape

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (n : ℤ)

/-- `HasHomology` instance for restriction along `k ↦ n - k` from cochain to chain complexes. -/
instance instHasHomologyRestrictionEmbeddingDownIntUpIntSub (K : CochainComplex C ℤ) (m : ℤ)
    [HasHomology K (n - m)] :
    HasHomology (K.restriction (embeddingDownIntUpIntSub n)) m :=
  restriction.hasHomology K (embeddingDownIntUpIntSub n) (m + 1) m (m - 1) (by simp) (by simp)
    (i' := n - (m + 1)) (j' := n - m) (k' := n - (m - 1)) (by simp) (by simp) (by simp)
    (by simp; omega) (by simp; omega)

/-- The `m`-th homology of `K.restriction (embeddingDownIntUpIntSub n)` is canonically isomorphic
to `H^{n - m}(K)`. -/
def regradeInverseHomologyIso (K : CochainComplex C ℤ) (m : ℤ) [HasHomology K (n - m)] :
    (K.restriction (embeddingDownIntUpIntSub n)).homology m ≅ K.homology (n - m) :=
  K.restrictionHomologyIso (embeddingDownIntUpIntSub n) (m + 1) m (m - 1) (by simp) (by simp)
    (i' := n - (m + 1)) (j' := n - m) (k' := n - (m - 1)) (by simp) (by simp) (by simp)
    (by simp; omega) (by simp; omega)

/-- Compatibility of `regradeInverseHomologyIso` with the canonical projection `homologyπ`. -/
@[reassoc (attr := simp)]
theorem homologyπ_regradeInverseHomologyIso_hom (K : CochainComplex C ℤ) (m : ℤ)
    [HasHomology K (n - m)] :
    (K.restriction (embeddingDownIntUpIntSub n)).homologyπ m ≫
        (regradeInverseHomologyIso n K m).hom =
      (K.restrictionCyclesIso (embeddingDownIntUpIntSub n) m (m - 1) (by simp) (by simp) (by simp)
        (k' := n - (m - 1)) (by simp; omega)).hom ≫ K.homologyπ (n - m) :=
  K.homologyπ_restrictionHomologyIso_hom _ _ _ _ _ _ _ _ _ _ _

/-- Compatibility of `regradeInverseHomologyIso` with the canonical inclusion `homologyι`. -/
@[reassoc (attr := simp)]
theorem regradeInverseHomologyIso_hom_homologyι (K : CochainComplex C ℤ) (m : ℤ)
    [HasHomology K (n - m)] :
    (regradeInverseHomologyIso n K m).hom ≫ K.homologyι (n - m) =
      (K.restriction (embeddingDownIntUpIntSub n)).homologyι m ≫
        (K.restrictionOpcyclesIso (embeddingDownIntUpIntSub n) (m + 1) m (by simp)
          (i' := n - (m + 1)) (by simp) (by simp) (by simp; omega)).hom :=
  K.restrictionHomologyIso_hom_homologyι _ _ _ _ _ _ _ _ _ _ _

/-- Naturality of `CochainComplex.regradeInverseHomologyIso` with respect to cochain maps. -/
@[reassoc]
theorem regradeInverseHomologyIso_hom_naturality {K L : CochainComplex C ℤ} (φ : K ⟶ L) (m : ℤ)
    [HasHomology K (n - m)] [HasHomology L (n - m)] :
    homologyMap (restrictionMap φ (embeddingDownIntUpIntSub n)) m ≫
        (regradeInverseHomologyIso n L m).hom =
      (regradeInverseHomologyIso n K m).hom ≫ homologyMap φ (n - m) := by
  rw [← cancel_mono (L.homologyι (n - m))]
  simp only [Category.assoc, regradeInverseHomologyIso_hom_homologyι, homologyι_naturality,
    homologyι_naturality_assoc, regradeInverseHomologyIso_hom_homologyι_assoc]
  congr 1
  rw [← cancel_epi ((K.restriction (embeddingDownIntUpIntSub n)).pOpcycles m), p_opcyclesMap_assoc,
    restrictionMap_f' φ _ (by simp : (embeddingDownIntUpIntSub n).f m = n - m)]
  simp

end RegradeInverseHomology

section AbelianZeroShift

open ComplexShape

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- For a cochain complex `K` in an abelian category indexed by `ℤ`, the `m`-th homology of the
negated chain complex `K_{-•} = ((ChainComplex.regradeEquivalence C 0).inverse).obj K` is
canonically isomorphic to `H^{-m}(K)` (`\label{lem:khovanov-hom-regrade-comparison}`(ii)), bridged
through `ChainComplex.regradeHomologyIso` at `n = 0` and the counit of
`ChainComplex.regradeEquivalence`. -/
def regradeZeroInverseHomologyIso (K : CochainComplex C ℤ) (m : ℤ) :
    (((ChainComplex.regradeEquivalence C 0).inverse).obj K).homology m ≅ K.homology (-m) :=
  (ChainComplex.regradeHomologyIso 0
      (((ChainComplex.regradeEquivalence C 0).inverse).obj K) (-m) ≪≫
    eqToIso (by congr 1; omega)).symm ≪≫
  (homologyFunctor C (up ℤ) (-m)).mapIso (((ChainComplex.regradeEquivalence C 0).counitIso).app K)

/-- `CochainComplex.regradeZeroInverseHomologyIso` is the inverse of
`ChainComplex.regradeHomologyIso` at `n = 0` composed with the counit on cohomology. -/
theorem regradeZeroInverseHomologyIso_def (K : CochainComplex C ℤ) (m : ℤ) :
    regradeZeroInverseHomologyIso K m =
      (ChainComplex.regradeHomologyIso 0
          (((ChainComplex.regradeEquivalence C 0).inverse).obj K) (-m) ≪≫
        eqToIso (by congr 1; omega)).symm ≪≫
      (homologyFunctor C (up ℤ) (-m)).mapIso
        (((ChainComplex.regradeEquivalence C 0).counitIso).app K) :=
  (rfl)

end AbelianZeroShift

section SignTwistedHomComparison

variable (R : Type u) [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ) (Y : ModuleCat.{u} R)

private def toSingleTermEquiv (i : ℤ) :
    HomComplex.Cochain K ((singleFunctor (ModuleCat.{u} R) 0).obj Y) i ≃ₗ[R] (K.X (-i) ⟶ Y) where
  __ := HomComplex.Cochain.toSingleEquiv (K := K) (X := Y) (neg_add_cancel i)
  map_smul' r φ := HomComplex.Cochain.toSingleEquiv_smul r (neg_add_cancel i) φ

private abbrev negTermIso (i : ℤ) :
    (((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj K).X i ≅ K.X (-i) :=
  K.XIsoOfEq (show (0 - i : ℤ) = -i from zero_sub i)

private def negTermHomEquiv (i : ℤ) :
    (K.X (-i) ⟶ Y) ≃ₗ[R]
      ((((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj K).X i ⟶ Y) where
  toFun f := (negTermIso R K i).hom ≫ f
  invFun g := (negTermIso R K i).inv ≫ g
  left_inv f := Iso.inv_hom_id_assoc (negTermIso R K i) f
  right_inv g := Iso.hom_inv_id_assoc (negTermIso R K i) g
  map_add' f₁ f₂ := Preadditive.comp_add _ _ _ _ f₁ f₂
  map_smul' r f := Linear.comp_smul _ _ _ _ r f

private def signLinearEquiv (M : Type u) [AddCommGroup M] [Module R M] (u : ℤˣ) : M ≃ₗ[R] M where
  toFun x := (u : ℤ) • x
  invFun x := (u : ℤ) • x
  left_inv x := by
    change (u : ℤ) • ((u : ℤ) • x) = x
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  right_inv x := by
    change (u : ℤ) • ((u : ℤ) • x) = x
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  map_add' x y := smul_add (u : ℤ) x y
  map_smul' r x := by
    change (u : ℤ) • (r • x) = r • ((u : ℤ) • x)
    exact smul_comm (u : ℤ) r x

private def singleZeroYonedaLinearEquiv (i : ℤ) :
    (linearHomComplex R K ((singleFunctor (ModuleCat.{u} R) 0).obj Y)).X i ≃ₗ[R]
      ((((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj K).linearYonedaObj
        R Y).X i :=
  toSingleTermEquiv R K Y i ≪≫ₗ negTermHomEquiv R K Y i ≪≫ₗ
    signLinearEquiv R _ (((i * (i + 1)) / 2).negOnePow)

private lemma singleZeroYonedaLinearEquiv_apply (i : ℤ)
    (φ : HomComplex.Cochain K ((singleFunctor (ModuleCat.{u} R) 0).obj Y) i) :
    singleZeroYonedaLinearEquiv R K Y i φ =
      (((i * (i + 1)) / 2).negOnePow : ℤ) •
        ((negTermIso R K i).hom ≫ HomComplex.Cochain.toSingleEquiv (neg_add_cancel i) φ) :=
  rfl

private lemma singleZeroYonedaLinearEquiv_toSingleMk (i : ℤ) (f : K.X (-i) ⟶ Y) :
    singleZeroYonedaLinearEquiv R K Y i
        (HomComplex.Cochain.toSingleMk f (neg_add_cancel i)) =
      (((i * (i + 1)) / 2).negOnePow : ℤ) • ((negTermIso R K i).hom ≫ f) := by
  rw [singleZeroYonedaLinearEquiv_apply, HomComplex.Cochain.toSingleEquiv_toSingleMk]

private lemma singleZeroYonedaLinearEquiv_comm (i : ℤ) :
    (singleZeroYonedaLinearEquiv R K Y i).toModuleIso.hom ≫
        ((((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj K).linearYonedaObj
          R Y).d i (i + 1) =
      (linearHomComplex R K ((singleFunctor (ModuleCat.{u} R) 0).obj Y)).d i (i + 1) ≫
        (singleZeroYonedaLinearEquiv R K Y (i + 1)).toModuleIso.hom := by
  refine ModuleCat.hom_ext (LinearMap.ext fun φ ↦ ?_)
  obtain ⟨f, rfl⟩ := HomComplex.Cochain.toSingleMk_surjective φ (-i) (neg_add_cancel i)
  let X := ((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj K
  have hd_apply (g : (X.linearYonedaObj R Y).X i) :
      ((X.linearYonedaObj R Y).d i (i + 1)).hom g = X.d (i + 1) i ≫ g := by
    rw [ChainComplex.linearYonedaObj_d]; rfl
  change ((X.linearYonedaObj R Y).d i (i + 1)).hom
      (singleZeroYonedaLinearEquiv R K Y i
        (HomComplex.Cochain.toSingleMk f (neg_add_cancel i))) =
    singleZeroYonedaLinearEquiv R K Y (i + 1)
      (((linearHomComplex R K ((singleFunctor (ModuleCat.{u} R) 0).obj Y)).d i (i + 1)).hom
        (HomComplex.Cochain.toSingleMk f (neg_add_cancel i)))
  rw [hd_apply, singleZeroYonedaLinearEquiv_toSingleMk, Preadditive.comp_zsmul,
    linearHomComplex_d_hom_apply,
    HomComplex.Cochain.δ_toSingleMk f (neg_add_cancel i) (i + 1) (-(i + 1))
      (neg_add_cancel (i + 1)),
    Units.smul_def, map_zsmul, singleZeroYonedaLinearEquiv_toSingleMk]
  have hd : X.d (i + 1) i ≫ (negTermIso R K i).hom =
      (negTermIso R K (i + 1)).hom ≫ K.d (-(i + 1)) (-i) := by
    change (K.restriction (ComplexShape.embeddingDownIntUpIntSub 0)).d (i + 1) i ≫
        (K.XIsoOfEq (zero_sub i)).hom =
      (K.XIsoOfEq (zero_sub (i + 1))).hom ≫ K.d (-(i + 1)) (-i)
    rw [HomologicalComplex.restriction_d]
    change K.d (0 - (i + 1)) (0 - i) ≫ (K.XIsoOfEq (zero_sub i)).hom =
      (K.XIsoOfEq (zero_sub (i + 1))).hom ≫ K.d (-(i + 1)) (-i)
    rw [K.d_comp_XIsoOfEq_hom (zero_sub i), K.XIsoOfEq_hom_comp_d (zero_sub (i + 1))]
  change (((i * (i + 1)) / 2).negOnePow : ℤ) • (X.d (i + 1) i ≫ (negTermIso R K i).hom ≫ f) =
    ((i + 1).negOnePow : ℤ) • ((((i + 1) * (i + 1 + 1)) / 2).negOnePow : ℤ) •
      ((negTermIso R K (i + 1)).hom ≫ K.d (-(i + 1)) (-i) ≫ f)
  rw [reassoc_of% hd, smul_smul, ← Units.val_mul]
  congr 1
  apply congrArg Units.val
  have hdiv : ((i + 1) * (i + 1 + 1)) / 2 = (i * (i + 1)) / 2 + (i + 1) := by
    have hsum : (i + 1) * (i + 1 + 1) = i * (i + 1) + (i + 1) * 2 := by ring
    rw [hsum, Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
  rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]
  exact ⟨-(i + 1), by rw [hdiv]; ring⟩

/-- **Sign-twisted comparison between cochain `Hom`-complexes and negated chain Yoneda complexes**
(`\label{lem:khovanov-hom-regrade-comparison}`(i)): scaling degree `i : ℤ` by `(-1)^{i(i + 1)/2}`
defines a cochain-complex isomorphism
`linearHomComplex R K ((singleFunctor (ModuleCat.{u} R) 0).obj Y) ≅ K_neg.linearYonedaObj R Y`,
intertwining `δ(φ) = (-1)^{i + 1} (φ ∘ d^K)` with the unsigned Yoneda differential on `K_neg`. -/
def linearHomComplexSingleZeroIsoLinearYonedaObj :
    linearHomComplex R K ((singleFunctor (ModuleCat.{u} R) 0).obj Y) ≅
      (((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj K).linearYonedaObj
        R Y :=
  Hom.isoOfComponents (fun i ↦ (singleZeroYonedaLinearEquiv R K Y i).toModuleIso) (by
    rintro i _ rfl
    exact singleZeroYonedaLinearEquiv_comm R K Y i)

/-- In degree `i`, `CochainComplex.linearHomComplexSingleZeroIsoLinearYonedaObj` sends `φ` to
`(-1)^{i(i + 1)/2}` times its single component `K^{-i} ⟶ Y` transported to `(K_{-•})_i`. -/
@[simp↓]
theorem linearHomComplexSingleZeroIsoLinearYonedaObj_hom_f_apply (i : ℤ)
    (φ : HomComplex.Cochain K ((singleFunctor (ModuleCat.{u} R) 0).obj Y) i) :
    ((linearHomComplexSingleZeroIsoLinearYonedaObj R K Y).hom.f i).hom φ =
      ((i * (i + 1)) / 2).negOnePow •
        ((K.XIsoOfEq (zero_sub i)).hom ≫
          HomComplex.Cochain.toSingleEquiv (neg_add_cancel i) φ) := by
  change singleZeroYonedaLinearEquiv R K Y i φ = _
  rw [singleZeroYonedaLinearEquiv_apply, Units.smul_def]
  rfl

/-- In degree `i`, the inverse of `CochainComplex.linearHomComplexSingleZeroIsoLinearYonedaObj`
sends `g : (K_{-•})_i ⟶ Y` to `(-1)^{i(i + 1)/2}` times the single cochain associated to `g`. -/
@[simp↓]
theorem linearHomComplexSingleZeroIsoLinearYonedaObj_inv_f_apply (i : ℤ)
    (g : (((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj K).X i ⟶ Y) :
    ((linearHomComplexSingleZeroIsoLinearYonedaObj R K Y).inv.f i).hom g =
      ((i * (i + 1)) / 2).negOnePow •
        HomComplex.Cochain.toSingleMk ((K.XIsoOfEq (zero_sub i).symm).hom ≫ g)
          (neg_add_cancel i) := by
  change (toSingleTermEquiv R K Y i).symm
    ((negTermHomEquiv R K Y i).symm ((((i * (i + 1)) / 2).negOnePow : ℤ) • g)) = _
  rw [map_zsmul, map_zsmul, Units.smul_def]
  rfl

end SignTwistedHomComparison

end CochainComplex

namespace TauCeti

private theorem rank_ext_one_eq_zero_of_domain {R : Type u} [CommRing R] [IsDomain R]
    (N Y : ModuleCat.{u} R) [Module.Finite R N] :
    Module.rank R (Ext.{u} N Y 1) = 0 := by
  obtain ⟨m, v, c, hv, hc, hcN, _⟩ :=
    TauCeti.exists_linearIndependent_smul_mem_span (A := R) (M := N)
  rw [rank_eq_zero_iff]
  intro ξ
  refine ⟨c, hc, ?_⟩
  let F : Submodule R N := Submodule.span R (Set.range v)
  let P : ModuleCat.{u} R := ModuleCat.of R F
  have _ : Projective P := ModuleCat.projective_of_free (Module.Basis.span hv)
  let γ : N ⟶ P := ModuleCat.ofHom
    { toFun x := ⟨c • x, hcN x⟩
      map_add' x y := Subtype.ext (smul_add c x y)
      map_smul' r x := Subtype.ext (smul_comm c r x) }
  let ι : P ⟶ N := ModuleCat.ofHom F.subtype
  have hγι : γ ≫ ι = c • 𝟙 N := by ext x; rfl
  have hcomp : (Ext.mk₀ γ).comp ((Ext.mk₀ ι).comp ξ (zero_add 1)) (zero_add 1) = c • ξ := by
    rw [← Ext.comp_assoc _ _ _ (zero_add 0) (zero_add 1) (zero_add 1), Ext.mk₀_comp_mk₀, hγι,
      Ext.mk₀_smul, Ext.smul_comp, Ext.mk₀_id_comp]
  rw [← hcomp, Ext.eq_zero_of_projective ((Ext.mk₀ ι).comp ξ (zero_add 1)), Ext.comp_zero]

private theorem finrank_dual_eq_of_domain (R : Type u) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Module.finrank R (M →ₗ[R] R) = Module.finrank R M := by
  obtain ⟨m, v, c, hv, hc, hcM, hfinrank⟩ :=
    TauCeti.exists_linearIndependent_smul_mem_span (A := R) (M := M)
  let F : Submodule R M := Submodule.span R (Set.range v)
  let b : Module.Basis (Fin m) R F := Module.Basis.span hv
  have _ : Module.Free R F := Module.Free.of_basis b
  have _ : Module.Finite R F := Module.Finite.of_basis b
  have hdualF : Module.finrank R (F →ₗ[R] R) = m := by
    have hd := TauCeti.Module.dual_finrank_eq R F
    rwa [Module.finrank_eq_card_basis b, Fintype.card_fin] at hd
  let mulC : M →ₗ[R] F :=
    { toFun x := ⟨c • x, hcM x⟩
      map_add' x y := Subtype.ext (smul_add c x y)
      map_smul' r x := Subtype.ext (smul_comm c r x) }
  let res : (M →ₗ[R] R) →ₗ[R] (F →ₗ[R] R) := LinearMap.domRestrict' F
  have hres_inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ; ext x
    have hx : φ (c • x) = 0 := LinearMap.congr_fun hφ ⟨c • x, hcM x⟩
    rw [map_smul, smul_eq_mul, mul_eq_zero] at hx
    exact hx.resolve_left hc
  let push : (F →ₗ[R] R) →ₗ[R] (M →ₗ[R] R) := mulC.lcomp R R
  have hpush_inj : Function.Injective push := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ; ext ⟨x, hx⟩
    have hx' : ψ ⟨c • x, hcM x⟩ = 0 := LinearMap.congr_fun hψ x
    have heq : (⟨c • x, hcM x⟩ : F) = c • ⟨x, hx⟩ := rfl
    rw [heq, map_smul, smul_eq_mul, mul_eq_zero] at hx'
    exact hx'.resolve_left hc
  have _ : Module.Finite R (F →ₗ[R] R) := Module.Finite.equiv (b.constr R (M' := R))
  have _ : IsNoetherian R (F →ₗ[R] R) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have _ : Module.Finite R (M →ₗ[R] R) := Module.Finite.of_injective res hres_inj
  have hle1 : Module.finrank R (M →ₗ[R] R) ≤ Module.finrank R (F →ₗ[R] R) :=
    LinearMap.finrank_le_finrank_of_injective hres_inj
  have hle2 : Module.finrank R (F →ₗ[R] R) ≤ Module.finrank R (M →ₗ[R] R) :=
    LinearMap.finrank_le_finrank_of_injective hpush_inj
  omega

namespace OrientedPDCode

section CommRing

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  (hDm : D.mirror.toPDCode.IsPlanar) (R : Type u) [CommRing R]

/-- The negated Khovanov chain complex `K_{-•}` of `D` in quantum degree `-j`. -/
abbrev khovanovNegChainComplex (j : ℤ) : ChainComplex (ModuleCat.{u} R) ℤ :=
  ((ChainComplex.regradeEquivalence (ModuleCat.{u} R) 0).inverse).obj
    (D.khovanovComplex hD R (-j))

/-- Every term of `khovanovNegChainComplex` is a free `R`-module. -/
instance instFreeKhovanovNegChainComplexX (j m : ℤ) :
    Module.Free R ((D.khovanovNegChainComplex hD R j).X m) :=
  inferInstanceAs (Module.Free R ((D.khovanovComplex hD R (-j)).X (0 - m)))

/-- Every term of `khovanovNegChainComplex` is projective in `ModuleCat.{u} R`. -/
instance instProjectiveKhovanovNegChainComplexX (j m : ℤ) :
    Projective ((D.khovanovNegChainComplex hD R j).X m) :=
  ModuleCat.projective_of_free (Module.Free.chooseBasis R _)

/-- Cochain isomorphism between `D.mirror.khovanovComplex hDm R j` and `Hom_R(K_{-•}, R)`. -/
def khovanovMirrorYonedaIso (j : ℤ) :
    D.mirror.khovanovComplex hDm R j ≅
      (D.khovanovNegChainComplex hD R j).linearYonedaObj R (ModuleCat.of R R) :=
  D.khovanovComplexMirrorIso hD R j hDm ≪≫
    CochainComplex.linearHomComplexSingleZeroIsoLinearYonedaObj R
      (D.khovanovComplex hD R (-j)) (ModuleCat.of R R)

/-- Cohomology isomorphism identifying `Kh^{i, j}(D.mirror; R)` with `H^i(Hom_R(K_{-•}, R))`. -/
def khovanovMirrorCohomologyIso (i j : ℤ) :
    D.mirror.khovanovHomology hDm R i j ≅
      ((D.khovanovNegChainComplex hD R j).linearYonedaObj R (ModuleCat.of R R)).homology i :=
  (homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) i).mapIso
    (D.khovanovMirrorYonedaIso hD hDm R j)

/-- Homology comparison identifying `H_m(K_{-•})` with `Kh^{-m, -j}(D; R)`. -/
def khovanovNegChainHomologyIso (m j : ℤ) :
    (D.khovanovNegChainComplex hD R j).homology m ≅ D.khovanovHomology hD R (-m) (-j) :=
  CochainComplex.regradeZeroInverseHomologyIso (D.khovanovComplex hD R (-j)) m

private def homToSelfLinearEquiv (M : ModuleCat.{u} R) :
    (M ⟶ ModuleCat.of R R) ≃ₗ[R] (M →ₗ[R] R) where
  toFun f := f.hom
  invFun f := ModuleCat.ofHom f
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def homCongrLeftLinearEquiv {A B Y : ModuleCat.{u} R} (e : A ≅ B) :
    (A ⟶ Y) ≃ₗ[R] (B ⟶ Y) where
  toFun f := e.inv ≫ f
  invFun g := e.hom ≫ g
  left_inv f := by simp
  right_inv g := by simp
  map_add' g₁ g₂ := Preadditive.comp_add _ _ _ _ g₁ g₂
  map_smul' r g := Linear.comp_smul _ _ _ _ r g

/-- **The Kronecker evaluation map in Khovanov mirror duality** (`Kh^{i, j}(D.mirror; R) →ₗ[R]
(Kh^{-i, -j}(D; R) →ₗ[R] R)`), defined over *every* commutative ring `R` via
`TauCeti.ChainComplex.kronecker`. -/
def khovanovMirrorKronecker (i j : ℤ) :
    D.mirror.khovanovHomology hDm R i j →ₗ[R] (D.khovanovHomology hD R (-i) (-j) →ₗ[R] R) :=
  (homToSelfLinearEquiv R (D.khovanovHomology hD R (-i) (-j))).toLinearMap ∘ₗ
    (homCongrLeftLinearEquiv R (D.khovanovNegChainHomologyIso hD R i j)).toLinearMap ∘ₗ
    TauCeti.ChainComplex.kronecker R (D.khovanovNegChainComplex hD R j) (ModuleCat.of R R) i ∘ₗ
    (D.khovanovMirrorCohomologyIso hD hDm R i j).toLinearEquiv.toLinearMap

/-- Explicit evaluation formula for `khovanovMirrorKronecker` via `TauCeti.ChainComplex.kronecker`.
-/
theorem khovanovMirrorKronecker_apply (i j : ℤ)
    (x : D.mirror.khovanovHomology hDm R i j) :
    D.khovanovMirrorKronecker hD hDm R i j x =
      ((D.khovanovNegChainHomologyIso hD R i j).inv ≫
        TauCeti.ChainComplex.kronecker R (D.khovanovNegChainComplex hD R j) (ModuleCat.of R R) i
          ((D.khovanovMirrorCohomologyIso hD hDm R i j).hom x)).hom :=
  (rfl)

/-- Over *every* commutative ring `R` and every `j : ℤ`, `khovanovMirrorKronecker` is bijective at
the bottom cochain degree `i = -n_-(D.mirror) = -n_+(D)`. -/
theorem khovanovMirrorKronecker_bijective_neg_negativeCrossingCount (j : ℤ) :
    Function.Bijective
      (D.khovanovMirrorKronecker hD hDm R (-(D.mirror.negativeCrossingCount : ℤ)) j) := by
  let i : ℤ := -(D.mirror.negativeCrossingCount : ℤ)
  have hdeg : (D.positiveCrossingCount : ℤ) < 0 - (i - 1) := by
    simp only [i, negativeCrossingCount_mirror]; omega
  have hzero : IsZero ((D.khovanovNegChainComplex hD R j).X (i - 1)) :=
    CochainComplex.isZero_of_isStrictlyLE (D.khovanovComplex hD R (-j))
      (D.positiveCrossingCount : ℤ) (0 - (i - 1)) hdeg
  have _ : IsIso ((D.khovanovNegChainComplex hD R j).iCycles i) :=
    (D.khovanovNegChainComplex hD R j).isIso_iCycles i (i - 1) (by simp) (hzero.eq_of_tgt _ _)
  have hbij : Function.Bijective
      (TauCeti.ChainComplex.kronecker R (D.khovanovNegChainComplex hD R j)
        (ModuleCat.of R R) i) :=
    TauCeti.ChainComplex.kronecker_bijective_of_isIso i
  change Function.Bijective
    (((homCongrLeftLinearEquiv R (D.khovanovNegChainHomologyIso hD R i j) ≪≫ₗ
        homToSelfLinearEquiv R (D.khovanovHomology hD R (-i) (-j))).toLinearMap) ∘ₗ
      TauCeti.ChainComplex.kronecker R (D.khovanovNegChainComplex hD R j)
        (ModuleCat.of R R) i ∘ₗ
      (D.khovanovMirrorCohomologyIso hD hDm R i j).toLinearEquiv.toLinearMap)
  exact ((homCongrLeftLinearEquiv R (D.khovanovNegChainHomologyIso hD R i j) ≪≫ₗ
    homToSelfLinearEquiv R _).bijective.comp hbij).comp
      (D.khovanovMirrorCohomologyIso hD hDm R i j).toLinearEquiv.bijective

/-- Degree identification `Kh^{-(-n_-(D.mirror)), -j}(D; R) ≅ Kh^{n_+(D), -j}(D; R)`. -/
def khovanovMirrorBottomNegIso (j : ℤ) :
    D.khovanovHomology hD R (- -(D.mirror.negativeCrossingCount : ℤ)) (-j) ≅
      D.khovanovHomology hD R (D.positiveCrossingCount : ℤ) (-j) :=
  eqToIso (by congr 2; simp [negativeCrossingCount_mirror])

/-- **Extreme-degree mirror duality over arbitrary commutative rings**
(`\label{cor:khovanov-mirror-field-and-extreme}`(ii)): over *every* commutative ring `R` (with no
domain, Noetherian, or hereditary hypothesis) and every `j : ℤ`, bottom-degree cohomology of
`D.mirror` at `-n_-(D.mirror) = -n_+(D)` is canonically the `R`-linear dual of top-degree
cohomology of `D`:
`Kh^{-n_-(D^m), j}(D^m; R) ≃ₗ[R] (Kh^{n_+(D), -j}(D; R) →ₗ[R] R)`. -/
def khovanovMirrorBottomDualTopEquiv (j : ℤ) :
    D.mirror.khovanovHomology hDm R (-(D.mirror.negativeCrossingCount : ℤ)) j ≃ₗ[R]
      (D.khovanovHomology hD R (D.positiveCrossingCount : ℤ) (-j) →ₗ[R] R) :=
  LinearEquiv.ofBijective
    (D.khovanovMirrorKronecker hD hDm R (-(D.mirror.negativeCrossingCount : ℤ)) j)
    (D.khovanovMirrorKronecker_bijective_neg_negativeCrossingCount hD hDm R j) ≪≫ₗ
  (homToSelfLinearEquiv R _).symm ≪≫ₗ
  homCongrLeftLinearEquiv R (D.khovanovMirrorBottomNegIso hD R j) ≪≫ₗ
  homToSelfLinearEquiv R _

/-- Evaluation formula for `khovanovMirrorBottomDualTopEquiv` via `khovanovMirrorKronecker`. -/
@[simp]
theorem khovanovMirrorBottomDualTopEquiv_apply (j : ℤ)
    (x : D.mirror.khovanovHomology hDm R (-(D.mirror.negativeCrossingCount : ℤ)) j)
    (y : D.khovanovHomology hD R (D.positiveCrossingCount : ℤ) (-j)) :
    D.khovanovMirrorBottomDualTopEquiv hD hDm R j x y =
      D.khovanovMirrorKronecker hD hDm R (-(D.mirror.negativeCrossingCount : ℤ)) j x
        ((D.khovanovMirrorBottomNegIso hD R j).inv y) :=
  (rfl)

end CommRing

section PID

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  (hDm : D.mirror.toPDCode.IsPlanar) (R : Type u) [CommRing R] [IsDomain R]
  [IsPrincipalIdealRing R]

/-- Degree identification `Kh^{-(i - 1), -j}(D; R) ≅ Kh^{-i + 1, -j}(D; R)`. -/
def khovanovNegSubOneHomologyIso (i j : ℤ) :
    D.khovanovHomology hD R (-(i - 1)) (-j) ≅ D.khovanovHomology hD R (-i + 1) (-j) :=
  eqToIso (by congr 2; omega)

/-- **The `Ext¹` map in the Khovanov mirror universal coefficient sequence**
(`\label{thm:khovanov-mirror-universal-coefficient}`): over any PID `R`, an `R`-linear injection
`Ext¹_R(Kh^{-i + 1, -j}(D; R), R) →ₗ[R] Kh^{i, j}(D.mirror; R)`. -/
def khovanovMirrorExtToHomology (i j : ℤ) :
    Ext.{u} (D.khovanovHomology hD R (-i + 1) (-j)) (ModuleCat.of R R) 1 →ₗ[R]
      D.mirror.khovanovHomology hDm R i j :=
  (D.khovanovMirrorCohomologyIso hD hDm R i j).symm.toLinearEquiv.toLinearMap ∘ₗ
    TauCeti.ChainComplex.extToHomology R (D.khovanovNegChainComplex hD R j)
      (ModuleCat.of R R) i (i - 1) ∘ₗ
    (TauCeti.extLinearEquivOfIso R
      (D.khovanovNegChainHomologyIso hD R (i - 1) j ≪≫
        D.khovanovNegSubOneHomologyIso hD R i j).symm
      (Iso.refl _) 1).toLinearMap

/-- Defining formula for `khovanovMirrorExtToHomology`. -/
theorem khovanovMirrorExtToHomology_def (i j : ℤ) :
    D.khovanovMirrorExtToHomology hD hDm R i j =
      (D.khovanovMirrorCohomologyIso hD hDm R i j).symm.toLinearEquiv.toLinearMap ∘ₗ
        TauCeti.ChainComplex.extToHomology R (D.khovanovNegChainComplex hD R j)
          (ModuleCat.of R R) i (i - 1) ∘ₗ
        (TauCeti.extLinearEquivOfIso R
          (D.khovanovNegChainHomologyIso hD R (i - 1) j ≪≫
            D.khovanovNegSubOneHomologyIso hD R i j).symm
          (Iso.refl _) 1).toLinearMap :=
  (rfl)

/-- Over any PID `R`, `khovanovMirrorExtToHomology` is injective. -/
theorem khovanovMirrorExtToHomology_injective (i j : ℤ) :
    Function.Injective (D.khovanovMirrorExtToHomology hD hDm R i j) := by
  rw [khovanovMirrorExtToHomology_def]
  have hinj : Function.Injective
      (TauCeti.ChainComplex.extToHomology R (D.khovanovNegChainComplex hD R j)
        (ModuleCat.of R R) i (i - 1)) :=
    TauCeti.ChainComplex.extToHomology_injective (sub_add_cancel i 1)
  exact ((D.khovanovMirrorCohomologyIso hD hDm R i j).symm.toLinearEquiv.injective.comp
    hinj).comp (TauCeti.extLinearEquivOfIso R _ (Iso.refl _) 1).injective

/-- Exactness at the middle term `Kh^{i, j}(D.mirror; R)` of the mirror universal coefficient
sequence: the kernel of `khovanovMirrorKronecker` is the image of `khovanovMirrorExtToHomology`. -/
theorem exact_khovanovMirrorExtToHomology_khovanovMirrorKronecker (i j : ℤ) :
    Function.Exact (D.khovanovMirrorExtToHomology hD hDm R i j)
      (D.khovanovMirrorKronecker hD hDm R i j) := by
  let eExt := TauCeti.extLinearEquivOfIso R
    (D.khovanovNegChainHomologyIso hD R (i - 1) j ≪≫ D.khovanovNegSubOneHomologyIso hD R i j).symm
    (Iso.refl (ModuleCat.of R R)) 1
  let eMid := (D.khovanovMirrorCohomologyIso hD hDm R i j).toLinearEquiv
  let eHom := homCongrLeftLinearEquiv R (D.khovanovNegChainHomologyIso hD R i j) ≪≫ₗ
    homToSelfLinearEquiv R (D.khovanovHomology hD R (-i) (-j))
  have hex : Function.Exact
      (TauCeti.ChainComplex.extToHomology R (D.khovanovNegChainComplex hD R j)
        (ModuleCat.of R R) i (i - 1))
      (TauCeti.ChainComplex.kronecker R (D.khovanovNegChainComplex hD R j)
        (ModuleCat.of R R) i) :=
    TauCeti.ChainComplex.exact_extToHomology_kronecker (sub_add_cancel i 1)
  intro x
  constructor
  · intro hx
    obtain ⟨ξ, hξ⟩ := (hex (eMid x)).mp (eHom.map_eq_zero_iff.mp hx)
    refine ⟨eExt.symm ξ, ?_⟩
    change eMid.symm (TauCeti.ChainComplex.extToHomology R (D.khovanovNegChainComplex hD R j)
      (ModuleCat.of R R) i (i - 1) (eExt (eExt.symm ξ))) = x
    rw [eExt.apply_symm_apply, hξ, eMid.symm_apply_apply]
  · rintro ⟨η, rfl⟩
    change eHom (TauCeti.ChainComplex.kronecker R (D.khovanovNegChainComplex hD R j)
      (ModuleCat.of R R) i (eMid (eMid.symm (TauCeti.ChainComplex.extToHomology R
        (D.khovanovNegChainComplex hD R j) (ModuleCat.of R R) i (i - 1) (eExt η))))) = 0
    rw [eMid.apply_symm_apply, (hex _).mpr ⟨eExt η, rfl⟩, map_zero]

/-- **Non-canonical `R`-linear section of `khovanovMirrorKronecker` over a PID**
(`\label{thm:khovanov-mirror-universal-coefficient}`), induced by a chosen cycle retraction. -/
def khovanovMirrorKroneckerSection (i j : ℤ) :
    (D.khovanovHomology hD R (-i) (-j) →ₗ[R] R) →ₗ[R] D.mirror.khovanovHomology hDm R i j :=
  (D.khovanovMirrorCohomologyIso hD hDm R i j).symm.toLinearEquiv.toLinearMap ∘ₗ
    TauCeti.ChainComplex.kroneckerSection R (D.khovanovNegChainComplex hD R j)
      (ModuleCat.of R R) i ∘ₗ
    (homCongrLeftLinearEquiv R (D.khovanovNegChainHomologyIso hD R i j) ≪≫ₗ
      homToSelfLinearEquiv R (D.khovanovHomology hD R (-i) (-j))).symm.toLinearMap

/-- `khovanovMirrorKroneckerSection` is a right inverse to `khovanovMirrorKronecker`. -/
@[simp]
theorem khovanovMirrorKronecker_khovanovMirrorKroneckerSection (i j : ℤ)
    (g : D.khovanovHomology hD R (-i) (-j) →ₗ[R] R) :
    D.khovanovMirrorKronecker hD hDm R i j
        (D.khovanovMirrorKroneckerSection hD hDm R i j g) = g := by
  let eHom := homCongrLeftLinearEquiv R (D.khovanovNegChainHomologyIso hD R i j) ≪≫ₗ
    homToSelfLinearEquiv R (D.khovanovHomology hD R (-i) (-j))
  let eMid := (D.khovanovMirrorCohomologyIso hD hDm R i j).toLinearEquiv
  change eHom (TauCeti.ChainComplex.kronecker R (D.khovanovNegChainComplex hD R j)
    (ModuleCat.of R R) i (eMid (eMid.symm (TauCeti.ChainComplex.kroneckerSection R
      (D.khovanovNegChainComplex hD R j) (ModuleCat.of R R) i (eHom.symm g))))) = g
  rw [eMid.apply_symm_apply, TauCeti.ChainComplex.kronecker_kroneckerSection,
    eHom.apply_symm_apply]

/-- Over any PID `R`, `khovanovMirrorKronecker` is surjective in every bidegree `(i, j)`. -/
theorem khovanovMirrorKronecker_surjective (i j : ℤ) :
    Function.Surjective (D.khovanovMirrorKronecker hD hDm R i j) :=
  fun g ↦ ⟨D.khovanovMirrorKroneckerSection hD hDm R i j g,
    D.khovanovMirrorKronecker_khovanovMirrorKroneckerSection hD hDm R i j g⟩

/-- **Bundled mirror universal coefficient short complex** in `ShortComplex (ModuleCat.{u} R)`
(`\label{thm:khovanov-mirror-universal-coefficient}`):
`Ext¹_R(Kh^{-i + 1, -j}(D; R), R) ⟶ Kh^{i, j}(D.mirror; R) ⟶ Hom_R(Kh^{-i, -j}(D; R), R)`. -/
@[expose, simps X₁ X₂ X₃ f g]
def khovanovMirrorUctShortComplex (i j : ℤ) : ShortComplex (ModuleCat.{u} R) where
  X₁ := ModuleCat.of R (Ext.{u} (D.khovanovHomology hD R (-i + 1) (-j)) (ModuleCat.of R R) 1)
  X₂ := D.mirror.khovanovHomology hDm R i j
  X₃ := ModuleCat.of R (D.khovanovHomology hD R (-i) (-j) →ₗ[R] R)
  f := ModuleCat.ofHom (D.khovanovMirrorExtToHomology hD hDm R i j)
  g := ModuleCat.ofHom (D.khovanovMirrorKronecker hD hDm R i j)
  zero := ModuleCat.hom_ext (LinearMap.ext fun ξ ↦
    (D.exact_khovanovMirrorExtToHomology_khovanovMirrorKronecker hD hDm R i j _).mpr ⟨ξ, rfl⟩)

/-- **Khovanov mirror universal coefficient short exact sequence**
(`\label{thm:khovanov-mirror-universal-coefficient}`): over any PID `R`,
`khovanovMirrorUctShortComplex` is short exact in `ModuleCat.{u} R`. -/
theorem khovanovMirrorUctShortComplex_shortExact (i j : ℤ) :
    (D.khovanovMirrorUctShortComplex hD hDm R i j).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (D.exact_khovanovMirrorExtToHomology_khovanovMirrorKronecker hD hDm R i j)
    (D.khovanovMirrorExtToHomology_injective hD hDm R i j)
    (D.khovanovMirrorKronecker_surjective hD hDm R i j)

/-- **Explicit splitting of the mirror universal coefficient short exact sequence**
(`\label{thm:khovanov-mirror-universal-coefficient}`), induced by
`khovanovMirrorKroneckerSection`. -/
def khovanovMirrorUctSplitting (i j : ℤ) :
    (D.khovanovMirrorUctShortComplex hD hDm R i j).Splitting :=
  have hse := D.khovanovMirrorUctShortComplex_shortExact hD hDm R i j
  ShortComplex.Splitting.ofExactOfSection
    (D.khovanovMirrorUctShortComplex hD hDm R i j) hse.exact
    (ModuleCat.ofHom (D.khovanovMirrorKroneckerSection hD hDm R i j))
    (ModuleCat.hom_ext (LinearMap.ext
      (D.khovanovMirrorKronecker_khovanovMirrorKroneckerSection hD hDm R i j)))
    hse.mono_f

/-- The section morphism of `khovanovMirrorUctSplitting` is `khovanovMirrorKroneckerSection`. -/
@[simp]
theorem khovanovMirrorUctSplitting_s (i j : ℤ) :
    (D.khovanovMirrorUctSplitting hD hDm R i j).s =
      ModuleCat.ofHom (D.khovanovMirrorKroneckerSection hD hDm R i j) :=
  (rfl)

/-- Categorical binary-biproduct decomposition of `Kh^{i, j}(D.mirror; R)` induced by
`khovanovMirrorUctSplitting`. -/
def khovanovMirrorUctBiprodIso (i j : ℤ) :
    D.mirror.khovanovHomology hDm R i j ≅
      ModuleCat.of R (Ext.{u} (D.khovanovHomology hD R (-i + 1) (-j)) (ModuleCat.of R R) 1) ⊞
        ModuleCat.of R (D.khovanovHomology hD R (-i) (-j) →ₗ[R] R) :=
  (D.khovanovMirrorUctSplitting hD hDm R i j).isoBinaryBiproduct

/-- Defining formula for `khovanovMirrorUctBiprodIso`. -/
theorem khovanovMirrorUctBiprodIso_def (i j : ℤ) :
    D.khovanovMirrorUctBiprodIso hD hDm R i j =
      (D.khovanovMirrorUctSplitting hD hDm R i j).isoBinaryBiproduct :=
  (rfl)

/-- **Product `R`-linear decomposition of mirror Khovanov cohomology over a PID**
(`\label{thm:khovanov-mirror-universal-coefficient}`):
`Kh^{i, j}(D.mirror; R) ≃ₗ[R] Ext¹_R(Kh^{-i + 1, -j}(D; R), R) × (Kh^{-i, -j}(D; R) →ₗ[R] R)`. -/
def khovanovMirrorUctEquiv (i j : ℤ) :
    D.mirror.khovanovHomology hDm R i j ≃ₗ[R]
      Ext.{u} (D.khovanovHomology hD R (-i + 1) (-j)) (ModuleCat.of R R) 1 ×
        (D.khovanovHomology hD R (-i) (-j) →ₗ[R] R) :=
  ((D.exact_khovanovMirrorExtToHomology_khovanovMirrorKronecker hD hDm R i j).splitSurjectiveEquiv
    (D.khovanovMirrorExtToHomology_injective hD hDm R i j)
    ⟨D.khovanovMirrorKroneckerSection hD hDm R i j,
      LinearMap.ext (D.khovanovMirrorKronecker_khovanovMirrorKroneckerSection hD hDm R i j)⟩).1

/-- The inverse of `khovanovMirrorUctEquiv` restricts on the `Ext¹` summand to
`khovanovMirrorExtToHomology`. -/
@[simp]
theorem khovanovMirrorUctEquiv_symm_inl (i j : ℤ)
    (e : Ext.{u} (D.khovanovHomology hD R (-i + 1) (-j)) (ModuleCat.of R R) 1) :
    (D.khovanovMirrorUctEquiv hD hDm R i j).symm (e, 0) =
      D.khovanovMirrorExtToHomology hD hDm R i j e :=
  (LinearMap.congr_fun
    ((D.exact_khovanovMirrorExtToHomology_khovanovMirrorKronecker
      hD hDm R i j).splitSurjectiveEquiv
      (D.khovanovMirrorExtToHomology_injective hD hDm R i j) _).property.left e).symm

/-- The second coordinate of `khovanovMirrorUctEquiv` is `khovanovMirrorKronecker`. -/
@[simp]
theorem khovanovMirrorUctEquiv_apply_snd (i j : ℤ)
    (x : D.mirror.khovanovHomology hDm R i j) :
    (D.khovanovMirrorUctEquiv hD hDm R i j x).2 =
      D.khovanovMirrorKronecker hD hDm R i j x :=
  (LinearMap.congr_fun
    ((D.exact_khovanovMirrorExtToHomology_khovanovMirrorKronecker
      hD hDm R i j).splitSurjectiveEquiv
      (D.khovanovMirrorExtToHomology_injective hD hDm R i j) _).property.right x).symm

/-- **Mirror duality isomorphism when `Kh^{-i + 1, -j}(D; R)` is projective**
(`\label{cor:khovanov-mirror-field-and-extreme}`(i)): over any PID `R`, projective
`Kh^{-i + 1, -j}(D; R)` makes `khovanovMirrorKronecker` an `R`-linear equivalence. -/
def khovanovMirrorDualEquivOfProjective (i j : ℤ)
    [Projective (D.khovanovHomology hD R (-i + 1) (-j))] :
    D.mirror.khovanovHomology hDm R i j ≃ₗ[R] (D.khovanovHomology hD R (-i) (-j) →ₗ[R] R) :=
  LinearEquiv.ofBijective (D.khovanovMirrorKronecker hD hDm R i j)
    ⟨by
      rw [← LinearMap.ker_eq_bot,
        (D.exact_khovanovMirrorExtToHomology_khovanovMirrorKronecker
          hD hDm R i j).linearMap_ker_eq,
        LinearMap.range_eq_bot]
      ext ξ
      rw [Ext.eq_zero_of_projective ξ, map_zero, LinearMap.zero_apply],
      D.khovanovMirrorKronecker_surjective hD hDm R i j⟩

/-- Evaluation of `khovanovMirrorDualEquivOfProjective` agrees with `khovanovMirrorKronecker`. -/
@[simp]
theorem khovanovMirrorDualEquivOfProjective_apply (i j : ℤ)
    [Projective (D.khovanovHomology hD R (-i + 1) (-j))]
    (x : D.mirror.khovanovHomology hDm R i j) :
    D.khovanovMirrorDualEquivOfProjective hD hDm R i j x =
      D.khovanovMirrorKronecker hD hDm R i j x :=
  (rfl)

/-- **Mirror rank equality over any principal ideal domain**
(`\label{cor:khovanov-mirror-field-and-extreme}`(i)):
`finrank R Kh^{i, j}(D.mirror; R) = finrank R Kh^{-i, -j}(D; R)`. -/
theorem finrank_khovanovHomology_mirror_pid (i j : ℤ) :
    Module.finrank R (D.mirror.khovanovHomology hDm R i j) =
      Module.finrank R (D.khovanovHomology hD R (-i) (-j)) := by
  let E := Ext.{u} (D.khovanovHomology hD R (-i + 1) (-j)) (ModuleCat.of R R) 1
  let DualH := D.khovanovHomology hD R (-i) (-j) →ₗ[R] R
  have _ : Module.Finite R (D.mirror.khovanovHomology hDm R i j) := inferInstance
  have _ : Module.Finite R (E × DualH) :=
    Module.Finite.equiv (D.khovanovMirrorUctEquiv hD hDm R i j)
  have hrankE : Module.rank R E = 0 :=
    TauCeti.rank_ext_one_eq_zero_of_domain (D.khovanovHomology hD R (-i + 1) (-j))
      (ModuleCat.of R R)
  let inlSub : Submodule R (E × DualH) := LinearMap.range (LinearMap.inl R E DualH)
  have hrankInl : Module.rank R inlSub = 0 := by
    rw [rank_range_of_injective _ (LinearMap.inl_injective (R := R) (M := E) (M₂ := DualH)),
      hrankE]
  have hquotEquiv : ((E × DualH) ⧸ inlSub) ≃ₗ[R] DualH :=
    (Submodule.quotEquivOfEq inlSub _ (LinearMap.ker_snd R E DualH).symm) ≪≫ₗ
      LinearMap.quotKerEquivOfSurjective (LinearMap.snd R E DualH)
        (Prod.snd_surjective (α := E) (β := DualH))
  have hrankProd : Module.rank R (E × DualH) = Module.rank R DualH := by
    have hadd := rank_quotient_add_rank_of_isDomain inlSub
    rw [hrankInl, add_zero, hquotEquiv.rank_eq] at hadd
    exact hadd.symm
  have hEq := (D.khovanovMirrorUctEquiv hD hDm R i j).finrank_eq
  rw [hEq, Module.finrank, hrankProd, ← Module.finrank,
    TauCeti.finrank_dual_eq_of_domain R (D.khovanovHomology hD R (-i) (-j))]

/-- **Bottom-degree Khovanov cohomology is free over any principal ideal domain**
(`\label{cor:khovanov-mirror-field-and-extreme}`(iii)): since `C^{-n_-(D) - 1, j}(D; R) = 0`,
`Kh^{-n_-(D), j}(D; R)` is isomorphic to the cocycle submodule `Z^{-n_-(D)}`, which is free. -/
theorem free_khovanovHomology_neg_negativeCrossingCount (j : ℤ) :
    Module.Free R (D.khovanovHomology hD R (-(D.negativeCrossingCount : ℤ)) j) := by
  let K := D.khovanovComplex hD R j
  let i : ℤ := -(D.negativeCrossingCount : ℤ)
  have hzero : IsZero (K.X (i - 1)) :=
    CochainComplex.isZero_of_isStrictlyGE K (-(D.negativeCrossingCount : ℤ)) (i - 1)
      (by simp only [i]; omega)
  exact Module.Free.of_equiv
    (K.isoHomologyπ (i - 1) i (by simp) (hzero.eq_of_src _ _)).toLinearEquiv

end PID

section Field

variable {n : ℕ} (D : OrientedPDCode n) (hD : D.toPDCode.IsPlanar)
  (hDm : D.mirror.toPDCode.IsPlanar) (K : Type u) [Field K]

/-- **Field mirror duality** (`\label{cor:khovanov-mirror-field-and-extreme}`(i)): over any field
`K` and for all `(i, j) : ℤ × ℤ`, the Kronecker evaluation map is a `K`-linear isomorphism
`Kh^{i, j}(D.mirror; K) ≃ₗ[K] (Kh^{-i, -j}(D; K) →ₗ[K] K)`. -/
def khovanovMirrorDualEquivField (i j : ℤ) :
    D.mirror.khovanovHomology hDm K i j ≃ₗ[K] (D.khovanovHomology hD K (-i) (-j) →ₗ[K] K) :=
  have : Projective (D.khovanovHomology hD K (-i + 1) (-j)) :=
    ModuleCat.projective_of_free (Module.Free.chooseBasis K _)
  D.khovanovMirrorDualEquivOfProjective hD hDm K i j

/-- Evaluation of `khovanovMirrorDualEquivField` agrees with `khovanovMirrorKronecker`. -/
@[simp]
theorem khovanovMirrorDualEquivField_apply (i j : ℤ)
    (x : D.mirror.khovanovHomology hDm K i j) :
    D.khovanovMirrorDualEquivField hD hDm K i j x =
      D.khovanovMirrorKronecker hD hDm K i j x :=
  (rfl)

/-- **Mirror dimension symmetry over any field**
(`\label{cor:khovanov-mirror-field-and-extreme}`(i)):
`dim_K Kh^{i, j}(D.mirror; K) = dim_K Kh^{-i, -j}(D; K)` for all `(i, j) : ℤ × ℤ`. -/
theorem finrank_khovanovHomology_mirror_field (i j : ℤ) :
    Module.finrank K (D.mirror.khovanovHomology hDm K i j) =
      Module.finrank K (D.khovanovHomology hD K (-i) (-j)) :=
  D.finrank_khovanovHomology_mirror_pid hD hDm K i j

end Field

section UnknotWitnesses

private def unknotMirrorHomologyIso (R : Type) [CommRing R]
    (hD : (unknot false).toPDCode.IsPlanar)
    (hDm : (unknot false).mirror.toPDCode.IsPlanar) (i j : ℤ) :
    (unknot false).mirror.khovanovHomology hDm R i j ≅
      (unknot false).khovanovHomology hD R i j :=
  eqToIso (by
    have aux : ∀ (E : OrientedPDCode 0) (hE : E.toPDCode.IsPlanar),
        E = unknot false →
          E.khovanovHomology hE R i j = (unknot false).khovanovHomology hD R i j := by
      rintro E hE rfl; rfl
    exact aux (unknot false).mirror hDm (mirror_eq_self_of_zero_crossings (unknot false)))

/-- Positive non-vacuity witness over `ℤ`: for `unknot false` in bidegree `(0, 1)`, both mirror
cohomology and its Kronecker dual have rank `1`, and `khovanovMirrorUctShortComplex` is exact. -/
theorem nontrivial_khovanovMirror_unknot_int :
    let D := unknot false
    let hD : D.toPDCode.IsPlanar := PDCode.isPlanar_of_zero _
    let hDm : D.mirror.toPDCode.IsPlanar := PDCode.isPlanar_of_zero _
    Nontrivial (D.mirror.khovanovHomology hDm ℤ 0 1) ∧
      Nontrivial (D.khovanovHomology hD ℤ 0 (-1) →ₗ[ℤ] ℤ) ∧
      (D.khovanovMirrorUctShortComplex hD hDm ℤ 0 1).ShortExact ∧
      Module.finrank ℤ (D.mirror.khovanovHomology hDm ℤ 0 1) = 1 ∧
      Module.finrank ℤ (D.khovanovHomology hD ℤ 0 (-1)) = 1 := by
  intro D hD hDm
  have hIsoMirror : D.mirror.khovanovHomology hDm ℤ 0 1 ≅ ModuleCat.of ℤ ℤ :=
    unknotMirrorHomologyIso ℤ hD hDm 0 1 ≪≫
      khovanovComplexHomologyUnknotIso ℤ false hD (Or.inl rfl)
  have hIsoOrig : D.khovanovHomology hD ℤ 0 (-1) ≅ ModuleCat.of ℤ ℤ :=
    khovanovComplexHomologyUnknotIso ℤ false hD (Or.inr rfl)
  have hNontrivMirror : Nontrivial (D.mirror.khovanovHomology hDm ℤ 0 1) :=
    hIsoMirror.toLinearEquiv.toEquiv.nontrivial
  have hDualEquiv : (D.khovanovHomology hD ℤ 0 (-1) →ₗ[ℤ] ℤ) ≃ₗ[ℤ] (ℤ →ₗ[ℤ] ℤ) :=
    (homToSelfLinearEquiv ℤ _).symm ≪≫ₗ homCongrLeftLinearEquiv ℤ hIsoOrig ≪≫ₗ
      homToSelfLinearEquiv ℤ (ModuleCat.of ℤ ℤ)
  have hNontrivDual : Nontrivial (D.khovanovHomology hD ℤ 0 (-1) →ₗ[ℤ] ℤ) :=
    (hDualEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf ℤ ℤ ℤ).toEquiv.nontrivial
  have hRankOrig : Module.finrank ℤ (D.khovanovHomology hD ℤ 0 (-1)) = 1 := by
    rw [hIsoOrig.toLinearEquiv.finrank_eq]; exact Module.finrank_self ℤ
  have hRankMirror : Module.finrank ℤ (D.mirror.khovanovHomology hDm ℤ 0 1) = 1 := by
    have hr := D.finrank_khovanovHomology_mirror_pid hD hDm ℤ 0 1
    simpa only [neg_zero] using hr.trans hRankOrig
  exact ⟨hNontrivMirror, hNontrivDual,
    D.khovanovMirrorUctShortComplex_shortExact hD hDm ℤ 0 1, hRankMirror, hRankOrig⟩

/-- Complementary vanishing witness over `ℚ` paired with nontrivial field duality: for
`unknot false`, `Kh^{0, 1}(D.mirror; ℚ)` has dimension `1`, whereas `Kh^{1, 1}(D.mirror; ℚ)` is
zero (`finrank = 0`), confirming non-tautological grading support. -/
theorem finrank_khovanovMirror_unknot_rat_dichotomy :
    let D := unknot false
    let hDm : D.mirror.toPDCode.IsPlanar := PDCode.isPlanar_of_zero _
    Nontrivial (D.mirror.khovanovHomology hDm ℚ 0 1) ∧
      Module.finrank ℚ (D.mirror.khovanovHomology hDm ℚ 0 1) = 1 ∧
      IsZero (D.mirror.khovanovHomology hDm ℚ 1 1) ∧
      Module.finrank ℚ (D.mirror.khovanovHomology hDm ℚ 1 1) = 0 := by
  intro D hDm
  let hD : D.toPDCode.IsPlanar := PDCode.isPlanar_of_zero _
  have hIso : D.mirror.khovanovHomology hDm ℚ 0 1 ≅ ModuleCat.of ℚ ℚ :=
    unknotMirrorHomologyIso ℚ hD hDm 0 1 ≪≫
      khovanovComplexHomologyUnknotIso ℚ false hD (Or.inl rfl)
  have hNontriv : Nontrivial (D.mirror.khovanovHomology hDm ℚ 0 1) :=
    hIso.toLinearEquiv.toEquiv.nontrivial
  have hRank1 : Module.finrank ℚ (D.mirror.khovanovHomology hDm ℚ 0 1) = 1 := by
    rw [hIso.toLinearEquiv.finrank_eq]; exact Module.finrank_self ℚ
  have hZeroOrig : IsZero (D.khovanovHomology hD ℚ 1 1) :=
    isZero_homology_khovanovComplex_unknot ℚ false hD (Or.inl one_ne_zero)
  have hZero : IsZero (D.mirror.khovanovHomology hDm ℚ 1 1) :=
    hZeroOrig.of_iso (unknotMirrorHomologyIso ℚ hD hDm 1 1)
  have _ : Subsingleton (D.mirror.khovanovHomology hDm ℚ 1 1) :=
    ModuleCat.isZero_iff_subsingleton.mp hZero
  exact ⟨hNontriv, hRank1, hZero, Module.finrank_zero_of_subsingleton⟩

end UnknotWitnesses

end OrientedPDCode

end TauCeti
