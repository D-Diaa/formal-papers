module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.CotangentLie
public import Mathlib.Algebra.CharP.Basic
import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.HopfFlatness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Exact

/-!
# Formal Cotangent Space and Formal Lie Algebra of Barsotti-Tate Groups

This module develops right exactness of the cotangent functor on short exact sequences, level-wise
cotangent transition quotients `ω_{G_{n+m}} / p^n ω_{G_{n+m}} ≃ ω_{G_n}`, the inverse-limit formal
cotangent space `ω_G` and formal Lie algebra `Lie(G)`, characteristic-`p` level-one stabilization,
and the canonical identification `Lie(G^0) ≃ Lie(G)` over Henselian local rings.

## Main definitions

- `PaperLib.BarsottiTate.formalCotangent`: the formal cotangent space `ω_G = lim_n ω_{G_n}` of a
  Barsotti-Tate group `G` as an `R`-module of compatible sequences along `G.incl n`.
- `PaperLib.BarsottiTate.formalLieAlgebra`: the formal Lie algebra `Lie(G) = Hom_R(ω_G, R)`.
- `PaperLib.BarsottiTate.formalCotangentMap`, `PaperLib.BarsottiTate.formalLieAlgebraMap`,
  `PaperLib.BarsottiTate.formalCotangentIso`, `PaperLib.BarsottiTate.formalLieAlgebraIso`, and
  `PaperLib.BarsottiTate.formalCotangentProdEquiv`: functoriality, isomorphisms, and binary product
  decompositions for formal cotangent spaces and formal Lie algebras.
- `PaperLib.BarsottiTate.formalCotangentConnected` and
  `PaperLib.BarsottiTate.formalLieAlgebraConnected`: inverse-limit cotangent space and formal Lie
  algebra of the connected component tower `(G_n^0)` over a Henselian local ring `R`.

## Main results

- `PaperLib.BarsottiTate.cotangentSpaceMap_exact_of_isShortExact`: right exactness
  `ω_Q → ω_G → ω_K → 0` for any short exact sequence `0 → K → G → Q → 0` of finite locally free
  commutative group schemes.
- `PaperLib.BarsottiTate.cotangentSpaceLevelQuotEquiv`: canonical isomorphism
  `ω_{G_{n+m}} / (p^n · ω_{G_{n+m}}) ≃ₗ[R] ω_{G_n}` for every Barsotti-Tate group `G`.
- `PaperLib.BarsottiTate.formalCotangentEquivLevelOne` and
  `PaperLib.BarsottiTate.formalLieAlgebraEquivLevelOne`: over any commutative ring `R` of
  characteristic `p`, `ω_G ≃ₗ[R] ω_{G_1}` and `Lie(G) ≃ₗ[R] Lie(G_1)`.
- `PaperLib.BarsottiTate.formalCotangentConnectedEquiv` and
  `PaperLib.BarsottiTate.formalLieAlgebraConnectedEquiv`: over any Henselian local ring `R`,
  `ω_G ≃ₗ[R] ω_{G^0}` and `Lie(G^0) ≃ₗ[R] Lie(G)`.

## References

- J. Tate (1967), *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, LNM 302, Springer.
- W. Messing (1972), *The Crystals Associated to Barsotti-Tate Groups*, LNM 264, Springer, Ch. II.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

public section

namespace PaperLib.BarsottiTate

private noncomputable abbrev hopfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

private noncomputable def ofCoordHopfMap {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R}
    (φ : coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G) : G ⟶ H :=
  ((hopfEquiv R).rightOp.inverse.preimage φ).unop

private lemma coordHopfMap_ofCoordHopfMap {R : Type u} [CommRing R]
    {G H : FiniteGroupScheme R}
    (φ : coordinateHopfAlgebra R H ⟶ coordinateHopfAlgebra R G) :
    coordHopfMap (ofCoordHopfMap φ) = φ := by
  rw [coordHopfMap_def, ofCoordHopfMap, Quiver.Hom.op_unop]
  exact (hopfEquiv R).rightOp.inverse.map_preimage φ

private lemma coordHopfMap_zeroHom {R : Type u} [CommRing R] {G H : FiniteGroupScheme R} :
    coordHopfMap (zeroHom G H) =
      ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R (coordinateHopfAlgebra R G)).comp
          (Bialgebra.counitBialgHom R (coordinateHopfAlgebra R H)))) := by
  let triv : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.of R R
  let T := (hopfEquiv R).functor.obj (op triv)
  let eT : coordinateHopfAlgebra R T ≅ triv := ((hopfEquiv R).unitIso.app (op triv)).unop
  let uH : coordinateHopfAlgebra R H ⟶ triv :=
    ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R _))
  let vG : triv ⟶ coordinateHopfAlgebra R G :=
    ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R _))
  have htriv_zero : IsZero T := by
    refine ⟨fun X ↦ ⟨{
        default := ofCoordHopfMap (ObjectProperty.homMk
          (_root_.CommHopfAlgCat.ofHom (Bialgebra.counitBialgHom R _)) ≫ eT.inv)
        uniq := fun g ↦ by
          apply coordHopfMap_injective; apply (cancel_mono eT.hom).mp
          rw [coordHopfMap_ofCoordHopfMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro x
          exact LinearMap.congr_fun (CoalgHom.counit_comp
            (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
              (coordHopfMap g ≫ eT.hom)).toCoalgHom) x }⟩,
      fun X ↦ ⟨{
        default := ofCoordHopfMap (eT.hom ≫ ObjectProperty.homMk
          (_root_.CommHopfAlgCat.ofHom (Bialgebra.unitBialgHom R _)))
        uniq := fun g ↦ by
          apply coordHopfMap_injective; apply (cancel_epi eT.inv).mp
          rw [coordHopfMap_ofCoordHopfMap, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro r
          have hr : r = algebraMap R _ r :=
            (RingHom.congr_fun (Algebra.algebraMap_self (R := R)) r).symm
          rw [hr]; exact (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
            (eT.inv ≫ coordHopfMap g)).toAlgHom.commutes r }⟩⟩
  let g1 : G ⟶ T := ofCoordHopfMap (eT.hom ≫ vG)
  let g2 : T ⟶ H := ofCoordHopfMap (uH ≫ eT.inv)
  have h0 : g1 ≫ g2 = zeroHom G H := by
    rw [htriv_zero.eq_of_tgt g1 (zeroHom G T), zeroHom_comp]
  rw [← h0, coordHopfMap_comp, coordHopfMap_ofCoordHopfMap, coordHopfMap_ofCoordHopfMap,
    Category.assoc, ← Category.assoc eT.inv, Iso.inv_hom_id, Category.id_comp]
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro x; rfl

section CotangentRightExactness

variable {R : Type u} [CommRing R]

private lemma ker_coordHopfMap_of_isShortExact {K G Q : FiniteGroupScheme R}
    {i : K ⟶ G} {π : G ⟶ Q} (h : IsShortExact i π) :
    RingHom.ker (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
        (coordHopfMap i)).toAlgHom.toRingHom =
      (CommHopfAlgCat.kernelHopfIdeal (coordHopfMap π).hom).toIdeal := by
  classical
  let A := coordinateHopfAlgebra R G
  let B := coordinateHopfAlgebra R K
  let C := coordinateHopfAlgebra R Q
  let f : C ⟶ A := coordHopfMap π
  let g : A ⟶ B := coordHopfMap i
  have hsurj : Function.Surjective (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom g) :=
    (isClosedImmersion_iff_surjective_coordHopfMap i).mp h.isClosedImmersion_left
  have hflat : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f).toAlgHom.toRingHom.Flat :=
    (flat_iff_flat_coordHopfMap π).mp h.flat_right
  have hcomap : Function.Surjective (PrimeSpectrum.comap
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f).toAlgHom.toRingHom) :=
    (surjective_iff_surjective_comap_coordHopfMap π).mp h.surjective_right
  have hff : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      f).toAlgHom.toRingHom.FaithfullyFlat := by
    let : Algebra C A :=
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom f).toAlgHom.toRingHom.toAlgebra
    have : Module.Flat C A := hflat
    exact Module.FaithfullyFlat.of_comap_surjective (A := C) (B := A) hcomap
  let J := CommHopfAlgCat.kernelHopfIdeal f.hom
  have hcomp0 : f.hom ≫ g.hom = _root_.CommHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom R B.obj).comp (Bialgebra.counitBialgHom R C.obj)) := by
    have hfg : f ≫ g = coordHopfMap (zeroHom K Q) := by
      rw [← coordHopfMap_comp, h.comp_eq_zero]
    rw [coordHopfMap_zeroHom] at hfg
    exact congrArg (fun m ↦ m.hom) hfg
  have hJ_le : J.toIdeal ≤ RingHom.ker
      (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom g).toAlgHom.toRingHom :=
    (CommHopfAlgCat.comp_eq_unit_comp_counit_iff f.hom g.hom).mp hcomp0
  let W_alg : _root_.CommHopfAlgCat.{u} R := CommHopfAlgCat.quotient A.obj J
  have hW_fin : Module.Finite R W_alg :=
    Module.Finite.of_surjective
      (CommHopfAlgCat.mkQuotient A.obj J).hom.toLinearMap
      (CommHopfAlgCat.mkQuotient_surjective A.obj J)
  have hW_cocomm : Coalgebra.IsCocomm R W_alg := isCocomm_quotient J
  have hW_ff : Module.FaithfullyFlat R W_alg :=
    CommHopfAlgCat.moduleFaithfullyFlat_quotient_kernelHopfIdeal (f := f.hom) hff
  have hW_flat : Module.Flat R W_alg := hW_ff.toFlat
  have hW_proj : Module.Projective R W_alg := by
    have hfpA : Module.FinitePresentation R A := Module.finitePresentation_of_projective R A
    have hC_fin : Module.Finite R C := inferInstance
    have hIC_fg : (HopfIdeal.augmentation R C.obj).toIdeal.FG := by
      rw [HopfIdeal.augmentation_toIdeal R C.obj]
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := C)
      refine ⟨s.image (fun c ↦ c - algebraMap R C (Coalgebra.counit (R := R) c)), ?_⟩
      apply le_antisymm
      · rw [Ideal.span_le]
        intro x hx
        rw [Finset.coe_image] at hx
        obtain ⟨c, -, rfl⟩ := hx
        change Coalgebra.counit (R := R) (c - algebraMap R C (Coalgebra.counit (R := R) c)) = 0
        simp
      · intro x hx
        have hmem : x ∈ Submodule.span R (s : Set C) := by rw [hs]; trivial
        have hsub : x = x - algebraMap R C (Coalgebra.counit (R := R) x) := by
          have hx0 : Coalgebra.counit (R := R) x = 0 := hx
          rw [hx0, map_zero, sub_zero]
        rw [hsub]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
        · intro c hc
          exact Ideal.subset_span (Finset.mem_image_of_mem _ hc)
        · simp
        · intro a b _ _ ha hb
          have : a + b - algebraMap R C (Coalgebra.counit (R := R) (a + b)) =
              (a - algebraMap R C (Coalgebra.counit (R := R) a)) +
              (b - algebraMap R C (Coalgebra.counit (R := R) b)) := by
            rw [map_add, map_add]; ring
          rw [this]; exact Ideal.add_mem _ ha hb
        · intro r a _ ha
          have : r • a - algebraMap R C (Coalgebra.counit (R := R) (r • a)) =
              algebraMap R C r * (a - algebraMap R C (Coalgebra.counit (R := R) a)) := by
            rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def]; ring
          rw [this]; exact Ideal.mul_mem_left _ _ ha
    have hJ_fg : J.toIdeal.FG := by
      rw [CommHopfAlgCat.kernelHopfIdeal_toIdeal]
      exact hIC_fg.map _
    have hfpW : Module.FinitePresentation R W_alg := by
      have hsub_fg : (J.toIdeal.restrictScalars R).FG := by
        obtain ⟨t, ht⟩ := hJ_fg
        obtain ⟨u, hu⟩ := Module.Finite.fg_top (R := R) (M := A)
        refine ⟨(u ×ˢ t).image (fun p ↦ p.1 * p.2), ?_⟩
        apply le_antisymm
        · rw [Submodule.span_le]
          intro x hx
          rw [Finset.coe_image] at hx
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx
          exact J.toIdeal.mul_mem_left a (ht ▸ Ideal.subset_span (Finset.mem_product.mp hab).2)
        · intro x hx
          have hx' : x ∈ Ideal.span (t : Set A) := ht.symm ▸ hx
          rw [Submodule.mem_span_finset] at hx'
          obtain ⟨c, -, rfl⟩ := hx'
          refine Submodule.sum_mem _ fun b hb ↦ ?_
          rw [smul_eq_mul]
          have hcm : c b ∈ Submodule.span R (u : Set A) := by rw [hu]; trivial
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hcm
          · intro a ha
            have ha' : a ∈ u := Finset.mem_coe.mp ha
            have hp : (a, b) ∈ u ×ˢ t := Finset.mem_product.mpr ⟨ha', hb⟩
            have hi : a * b ∈ (u ×ˢ t).image (fun p : A × A ↦ p.1 * p.2) :=
              Finset.mem_image_of_mem (fun p : A × A ↦ p.1 * p.2) hp
            exact Submodule.subset_span (Finset.mem_coe.mpr hi)
          · simp
          · intro a₁ a₂ _ _ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
          · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
      exact Module.finitePresentation_of_surjective
        (Ideal.Quotient.mkₐ R J.toIdeal).toLinearMap Ideal.Quotient.mk_surjective
        (by
          have hker : LinearMap.ker (Ideal.Quotient.mkₐ R J.toIdeal).toLinearMap =
              J.toIdeal.restrictScalars R := by
            ext x; simp [Ideal.Quotient.eq_zero_iff_mem]
          rw [hker]; exact hsub_fg)
    exact Module.Flat.projective_of_finitePresentation
  let W_hopf : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R :=
    ⟨W_alg, (TauCeti.finiteLocallyFreeBicommutativeHopfAlgProperty_iff R W_alg).mpr
      ⟨hW_fin, hW_proj, hW_cocomm⟩⟩
  let q_hopf : A ⟶ W_hopf := ObjectProperty.homMk (CommHopfAlgCat.mkQuotient A.obj J)
  let W : FiniteGroupScheme R := (hopfEquiv R).functor.obj (op W_hopf)
  let eW : coordinateHopfAlgebra R W ≅ W_hopf := ((hopfEquiv R).unitIso.app (op W_hopf)).unop
  let u_grp : W ⟶ G := ofCoordHopfMap (q_hopf ≫ eW.inv)
  have hu_comp : u_grp ≫ π = zeroHom W Q := by
    apply coordHopfMap_injective
    rw [coordHopfMap_comp, coordHopfMap_ofCoordHopfMap, coordHopfMap_zeroHom]
    change f ≫ q_hopf ≫ eW.inv = _
    rw [← Category.assoc]
    have hfq : f ≫ q_hopf = ObjectProperty.homMk (_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R W_alg).comp (Bialgebra.counitBialgHom R C.obj))) :=
      ObjectProperty.hom_ext _ (CommHopfAlgCat.comp_mkQuotient_kernelHopfIdeal f.hom)
    rw [hfq]
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext; apply BialgHom.ext; intro c
    change (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eW.inv)
      (algebraMap R W_alg (Coalgebra.counit (R := R) c)) =
      algebraMap R (coordinateHopfAlgebra R W) (Coalgebra.counit (R := R) c)
    exact (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom eW.inv).toAlgHom.commutes _
  obtain ⟨l_grp, hl_grp, _⟩ := h.isKernel u_grp hu_comp
  have hgl : g ≫ coordHopfMap l_grp = q_hopf ≫ eW.inv := by
    rw [← coordHopfMap_comp, hl_grp, coordHopfMap_ofCoordHopfMap]
  refine le_antisymm (fun a ha ↦ ?_) hJ_le
  have hga : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom g a = 0 := ha
  have hqa : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (q_hopf ≫ eW.inv)) a = 0 := by
    rw [← hgl, FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply,
      hga, map_zero]
  rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply] at hqa
  have hq0 : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom q_hopf a = 0 :=
    (ConcreteCategory.bijective_of_isIso eW.inv).1 (hqa.trans (map_zero _).symm)
  exact (Ideal.Quotient.eq_zero_iff_mem).mp hq0

/-- For any short exact sequence `0 → K →[i] G →[π] Q → 0` of finite locally free commutative group
schemes over `R`, the induced sequence of cotangent spaces `ω_Q → ω_G → ω_K → 0` is right exact:
`cotangentSpaceMap i` is surjective and its kernel equals the range of `cotangentSpaceMap π`. -/
theorem cotangentSpaceMap_exact_of_isShortExact {K G Q : FiniteGroupScheme R}
    {i : K ⟶ G} {π : G ⟶ Q} (h : IsShortExact i π) :
    Function.Surjective (cotangentSpaceMap i) ∧
      LinearMap.ker (cotangentSpaceMap i) = LinearMap.range (cotangentSpaceMap π) := by
  let A := coordinateHopfAlgebra R G
  let B := coordinateHopfAlgebra R K
  let C := coordinateHopfAlgebra R Q
  let f : C →ₐc[R] A := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap π)
  let g : A →ₐc[R] B := FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom (coordHopfMap i)
  have hsurj_g : Function.Surjective g :=
    (isClosedImmersion_iff_surjective_coordHopfMap i).mp h.isClosedImmersion_left
  have hsurj_cot : Function.Surjective (cotangentSpaceMap i) := fun y ↦ by
    obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective R B y
    obtain ⟨a, rfl⟩ := hsurj_g b
    exact ⟨TauCeti.Bialgebra.cotangentMap R A a, cotangentSpaceMap_cotangentMap i a⟩
  refine ⟨hsurj_cot, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨⟨a, ha⟩, rfl⟩ := (TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent_surjective x
    have hga_mem : g a ∈ TauCeti.Bialgebra.AugmentationIdeal R B := by
      have hc := LinearMap.congr_fun (CoalgHom.counit_comp g.toCoalgHom) a
      exact hc.trans ha
    rw [LinearMap.mem_ker, ← TauCeti.Bialgebra.cotangentMap_augmentation R A ⟨a, ha⟩,
      cotangentSpaceMap_cotangentMap i a,
      TauCeti.Bialgebra.cotangentMap_augmentation R B ⟨g a, hga_mem⟩,
      Ideal.toCotangent_eq_zero] at hx
    have hIB_le : TauCeti.Bialgebra.AugmentationIdeal R B ≤
        Ideal.map g.toAlgHom.toRingHom (TauCeti.Bialgebra.AugmentationIdeal R A) := by
      intro b hb
      obtain ⟨u, rfl⟩ := hsurj_g b
      have hu : u - algebraMap R A (Coalgebra.counit (R := R) u) ∈
          TauCeti.Bialgebra.AugmentationIdeal R A := by
        change Coalgebra.counit (R := R) (u - algebraMap R A (Coalgebra.counit (R := R) u)) = 0
        simp
      have hgu : g (u - algebraMap R A (Coalgebra.counit (R := R) u)) = g u := by
        rw [map_sub, AlgHomClass.commutes]
        have hc : Coalgebra.counit (R := R) (g u) = Coalgebra.counit (R := R) u :=
          LinearMap.congr_fun (CoalgHom.counit_comp g.toCoalgHom) u
        have h0 : Coalgebra.counit (R := R) (g u) = 0 := hb
        rw [← hc, h0, map_zero, sub_zero]
      rw [← hgu]; exact Ideal.mem_map_of_mem _ hu
    have hga_in : g a ∈ Ideal.map g.toAlgHom.toRingHom
        (TauCeti.Bialgebra.AugmentationIdeal R A ^ 2) := by
      rw [Ideal.map_pow]
      exact pow_le_pow_left' hIB_le 2 hx
    have hmem_sup : a ∈ TauCeti.Bialgebra.AugmentationIdeal R A ^ 2 ⊔
        RingHom.ker g.toAlgHom.toRingHom := by
      rw [Ideal.mem_map_iff_of_surjective g.toAlgHom.toRingHom hsurj_g] at hga_in
      obtain ⟨y, hy, hgy⟩ := hga_in
      have hker : a - y ∈ RingHom.ker g.toAlgHom.toRingHom := by
        rw [RingHom.mem_ker, map_sub]
        exact sub_eq_zero.mpr hgy.symm
      rw [show a = y + (a - y) by abel]
      exact Submodule.add_mem_sup hy hker
    rw [Submodule.mem_sup] at hmem_sup
    obtain ⟨y, hy, z, hz, rfl⟩ := hmem_sup
    have hz_in_map : z ∈ Ideal.map f.toAlgHom.toRingHom
        (TauCeti.Bialgebra.AugmentationIdeal R C) := by
      rw [ker_coordHopfMap_of_isShortExact h, CommHopfAlgCat.kernelHopfIdeal_toIdeal,
        HopfIdeal.augmentation_toIdeal] at hz
      exact hz
    have hy_mem : y ∈ TauCeti.Bialgebra.AugmentationIdeal R A :=
      Ideal.pow_le_self (by norm_num) hy
    have hz_mem : z ∈ TauCeti.Bialgebra.AugmentationIdeal R A := by
      have : z = y + z - y := by abel
      rw [this]; exact Ideal.sub_mem _ ha hy_mem
    have hsplit : (TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent ⟨y + z, ha⟩ =
        (TauCeti.Bialgebra.AugmentationIdeal R A).toCotangent ⟨z, hz_mem⟩ := by
      have hsub : (⟨y + z, ha⟩ : TauCeti.Bialgebra.AugmentationIdeal R A) =
          ⟨y, hy_mem⟩ + ⟨z, hz_mem⟩ := rfl
      rw [hsub, map_add, (Ideal.toCotangent_eq_zero _ ⟨y, hy_mem⟩).mpr hy, zero_add]
    rw [hsplit, ← TauCeti.Bialgebra.cotangentMap_augmentation R A ⟨z, hz_mem⟩]
    change TauCeti.Bialgebra.cotangentMap R A z ∈ LinearMap.range (cotangentSpaceMap π)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz_in_map
    · rintro _ ⟨c, hc, rfl⟩
      exact ⟨TauCeti.Bialgebra.cotangentMap R C c, cotangentSpaceMap_cotangentMap π c⟩
    · simp
    · intro u v _ _ hu hv
      rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro a₁ u hu_span hu
      rw [smul_eq_mul, TauCeti.Bialgebra.cotangentMap_mul]
      have hu_mem : u ∈ TauCeti.Bialgebra.AugmentationIdeal R A := by
        have hle : Ideal.map f.toAlgHom.toRingHom (TauCeti.Bialgebra.AugmentationIdeal R C) ≤
            TauCeti.Bialgebra.AugmentationIdeal R A := by
          rw [Ideal.map_le_iff_le_comap]
          intro c hc
          change Coalgebra.counit (R := R) (f c) = 0
          have hc' := LinearMap.congr_fun (CoalgHom.counit_comp f.toCoalgHom) c
          exact hc'.trans hc
        exact hle hu_span
      have hcu : Coalgebra.counit (R := R) u = 0 := hu_mem
      rw [hcu, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ hu
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, h.comp_eq_zero,
      cotangentSpaceMap_zeroHom, LinearMap.zero_apply]

end CotangentRightExactness

section BTLevelCotangent

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h : ℕ}

/-- For any Barsotti-Tate group `G` and any `n, m : ℕ`, the inclusion
`G.inclAdd n m : G_n ↪ G_{n+m}` induces a surjective linear map `ω_{G_{n+m}} ↠ ω_{G_n}`. -/
theorem cotangentSpaceMap_inclAdd_surjective (G : BarsottiTateGroup R p h) (n m : ℕ) :
    Function.Surjective (cotangentSpaceMap (G.inclAdd n m)) :=
  (cotangentSpaceMap_exact_of_isShortExact (G.exact_seq n m)).1

/-- The kernel of `cotangentSpaceMap (G.inclAdd n m) : ω_{G_{n+m}} ↠ ω_{G_n}` equals
`p^n · ω_{G_{n+m}}`. -/
theorem ker_cotangentSpaceMap_inclAdd (G : BarsottiTateGroup R p h) (n m : ℕ) :
    LinearMap.ker (cotangentSpaceMap (G.inclAdd n m)) =
      Ideal.span {((p ^ n : ℕ) : R)} •
        (⊤ : Submodule R (cotangentSpace (G.level (n + m)))) := by
  rw [(cotangentSpaceMap_exact_of_isShortExact (G.exact_seq n m)).2]
  have hcomp := G.proj_comp_inclAdd n m
  have hcot : cotangentSpaceMap (G.proj n m) ∘ₗ
      cotangentSpaceMap (G.inclAdd m n ≫ eqToHom (congrArg G.level (Nat.add_comm m n))) =
      (p ^ n) • LinearMap.id := by
    rw [← cotangentSpaceMap_comp, hcomp, cotangentSpaceMap_mulBy]
  have hsurj_mn : Function.Surjective
      (cotangentSpaceMap (G.inclAdd m n ≫ eqToHom (congrArg G.level (Nat.add_comm m n)))) := by
    rw [cotangentSpaceMap_comp]
    refine (cotangentSpaceMap_inclAdd_surjective G m n).comp ?_
    have : IsIso (eqToHom (congrArg G.level (Nat.add_comm m n))) := inferInstance
    intro y
    obtain ⟨z, hz⟩ := (cotangentSpaceIso
      (asIso (eqToHom (congrArg G.level (Nat.add_comm m n))))).surjective y
    exact ⟨z, (cotangentSpaceIso_apply _ z).symm.trans hz⟩
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hsurj_mn y
    have hval := LinearMap.congr_fun hcot z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hval
    rw [hval, ← Nat.cast_smul_eq_nsmul R]
    exact Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  · rw [Submodule.smul_le]
    intro r hr z _
    rw [Ideal.mem_span_singleton] at hr
    obtain ⟨a, rfl⟩ := hr
    have hval := LinearMap.congr_fun hcot z
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at hval
    refine ⟨a • cotangentSpaceMap (G.inclAdd m n ≫
        eqToHom (congrArg G.level (Nat.add_comm m n))) z, ?_⟩
    rw [map_smul, hval, ← Nat.cast_smul_eq_nsmul R, mul_comm, mul_smul]

/-- Canonical isomorphism `ω_{G_{n+m}} / (p^n · ω_{G_{n+m}}) ≃ₗ[R] ω_{G_n}` for every
Barsotti-Tate group `G` over any commutative ring `R`. -/
noncomputable def cotangentSpaceLevelQuotEquiv (G : BarsottiTateGroup R p h) (n m : ℕ) :
    (cotangentSpace (G.level (n + m)) ⧸
      (Ideal.span {((p ^ n : ℕ) : R)} •
        (⊤ : Submodule R (cotangentSpace (G.level (n + m))))))
      ≃ₗ[R] cotangentSpace (G.level n) :=
  (Submodule.quotEquivOfEq _ _ (ker_cotangentSpaceMap_inclAdd G n m).symm).trans
    ((cotangentSpaceMap (G.inclAdd n m)).quotKerEquivOfSurjective
      (cotangentSpaceMap_inclAdd_surjective G n m))

@[simp] theorem cotangentSpaceLevelQuotEquiv_mk (G : BarsottiTateGroup R p h) (n m : ℕ)
    (x : cotangentSpace (G.level (n + m))) :
    cotangentSpaceLevelQuotEquiv G n m (Submodule.Quotient.mk x) =
      cotangentSpaceMap (G.inclAdd n m) x := by
  simp only [cotangentSpaceLevelQuotEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

/-- Over any commutative ring `R` of characteristic `p`, the transition map
`ω_{G_{n+m}} → ω_{G_n}` induced by `G.inclAdd n m` is bijective for all `n ≥ 1`. -/
theorem bijective_cotangentSpaceMap_inclAdd_of_charP [CharP R p]
    (G : BarsottiTateGroup R p h) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Function.Bijective (cotangentSpaceMap (G.inclAdd n m)) := by
  refine ⟨?_, cotangentSpaceMap_inclAdd_surjective G n m⟩
  rw [← LinearMap.ker_eq_bot, ker_cotangentSpaceMap_inclAdd G n m]
  have hp0 : ((p ^ n : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow (by omega)]
  simp [hp0]

/-- Over any commutative ring `R` of characteristic `p`, `G.incl n : G_n ↪ G_{n+1}` induces a
linear isomorphism `ω_{G_{n+1}} ≃ₗ[R] ω_{G_n}` for every `n ≥ 1`. -/
theorem bijective_cotangentSpaceMap_incl_of_charP [CharP R p]
    (G : BarsottiTateGroup R p h) {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (cotangentSpaceMap (G.incl n)) := by
  rw [← inclAdd_one G.incl n]
  exact bijective_cotangentSpaceMap_inclAdd_of_charP G hn 1

end BTLevelCotangent

section FormalCotangentAndLie

variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {h h₁ h₂ h₃ : ℕ}

/-- The formal cotangent space `ω_G = lim_n ω_{G_n}` of a Barsotti-Tate group `G` over `R`,
modeled as the `R`-submodule of sequences `x : ∀ n, ω_{G_n}` compatible with the restriction maps
`cotangentSpaceMap (G.incl n) : ω_{G_{n+1}} → ω_{G_n}`. -/
def formalCotangentSubmodule (G : BarsottiTateGroup R p h) :
    Submodule R (∀ n : ℕ, cotangentSpace (G.level n)) where
  carrier := {x | ∀ n : ℕ, cotangentSpaceMap (G.incl n) (x (n + 1)) = x n}
  add_mem' hx hy n := by rw [Pi.add_apply, map_add, hx n, hy n, Pi.add_apply]
  zero_mem' n := by simp
  smul_mem' r x hx n := by rw [Pi.smul_apply, map_smul, hx n, Pi.smul_apply]

/-- The formal cotangent space `ω_G = lim_n ω_{G_n}` of a Barsotti-Tate group `G`. -/
abbrev formalCotangent (G : BarsottiTateGroup R p h) : Type u :=
  formalCotangentSubmodule G

/-- The formal Lie algebra `Lie(G) = Hom_R(ω_G, R)` of a Barsotti-Tate group `G`. -/
abbrev formalLieAlgebra (G : BarsottiTateGroup R p h) : Type u :=
  Module.Dual R (formalCotangent G)

@[ext] theorem formalCotangent_ext {G : BarsottiTateGroup R p h}
    {x y : formalCotangent G} (hxy : ∀ n : ℕ, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext hxy)

/-- Compatibility of a formal cotangent vector with the step transition `G.incl n`. -/
theorem formalCotangent_compat {G : BarsottiTateGroup R p h} (x : formalCotangent G) (n : ℕ) :
    cotangentSpaceMap (G.incl n) (x.1 (n + 1)) = x.1 n :=
  x.2 n

/-- Compatibility of a formal cotangent vector with the iterated transition `G.inclAdd n m`. -/
theorem formalCotangent_compat_inclAdd {G : BarsottiTateGroup R p h} (x : formalCotangent G)
    (n m : ℕ) :
    cotangentSpaceMap (G.inclAdd n m) (x.1 (n + m)) = x.1 n := by
  induction m with
  | zero =>
    change cotangentSpaceMap (inclAdd G.incl n 0) (x.1 n) = x.1 n
    rw [inclAdd_zero, cotangentSpaceMap_id, LinearMap.id_apply]
  | succ m ih =>
    change cotangentSpaceMap (inclAdd G.incl n (m + 1)) (x.1 (n + m + 1)) = x.1 n
    rw [inclAdd_succ, cotangentSpaceMap_comp, LinearMap.comp_apply, x.2 (n + m)]
    exact ih

/-- The canonical projection `ω_G →ₗ[R] ω_{G_n}` onto level `n`. -/
noncomputable def formalCotangentProj (G : BarsottiTateGroup R p h) (n : ℕ) :
    formalCotangent G →ₗ[R] cotangentSpace (G.level n) where
  toFun x := x.1 n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem formalCotangentProj_apply (G : BarsottiTateGroup R p h) (n : ℕ)
    (x : formalCotangent G) : formalCotangentProj G n x = x.1 n := by
  simp [formalCotangentProj]

private lemma cotangentSpaceMap_incl_surjective (G : BarsottiTateGroup R p h) (k : ℕ) :
    Function.Surjective (cotangentSpaceMap (G.incl k)) := by
  have hsurj := cotangentSpaceMap_inclAdd_surjective G k 1
  change Function.Surjective (cotangentSpaceMap (inclAdd G.incl k 1)) at hsurj
  rwa [inclAdd_one] at hsurj

private def shiftDown {M : ℕ → Type u} (t : ∀ k, M (k + 1) → M k) (n : ℕ) (y : M n) :
    ∀ k, k ≤ n → M k :=
  fun k hk ↦
    if h : k = n then h ▸ y
    else t k (shiftDown t n y (k + 1) (by omega))
termination_by k _ => n - k

private lemma shiftDown_self {M : ℕ → Type u} (t : ∀ k, M (k + 1) → M k) (n : ℕ) (y : M n) :
    shiftDown t n y n (le_refl n) = y := by
  rw [shiftDown]; simp

private lemma shiftDown_step {M : ℕ → Type u} (t : ∀ k, M (k + 1) → M k) (n : ℕ) (y : M n)
    (k : ℕ) (hk : k + 1 ≤ n) :
    t k (shiftDown t n y (k + 1) hk) = shiftDown t n y k (by omega) := by
  conv_rhs => rw [shiftDown]
  split_ifs with h
  · omega
  · rfl

private noncomputable def shiftUp {M : ℕ → Type u} (t : ∀ k, M (k + 1) → M k)
    (ht : ∀ k, Function.Surjective (t k)) (n : ℕ) (y : M n) :
    ∀ m : ℕ, M (n + m) :=
  Nat.rec y (fun m prev ↦ (ht (n + m) prev).choose)

private lemma shiftUp_succ {M : ℕ → Type u} (t : ∀ k, M (k + 1) → M k)
    (ht : ∀ k, Function.Surjective (t k)) (n : ℕ) (y : M n) (m : ℕ) :
    t (n + m) (shiftUp t ht n y (m + 1)) = shiftUp t ht n y m :=
  (ht (n + m) (shiftUp t ht n y m)).choose_spec

private lemma shiftUp_cast_eq {M : ℕ → Type u} (t : ∀ k, M (k + 1) → M k)
    (ht : ∀ k, Function.Surjective (t k)) (n : ℕ) (y : M n) (d : ℕ) (h : n + (n + d - n) = n + d) :
    h ▸ shiftUp t ht n y (n + d - n) = shiftUp t ht n y d := by
  have hsub : n + d - n = d := Nat.add_sub_cancel_left n d
  have hgen : ∀ (a : ℕ) (ha : a = d) (heq : n + a = n + d),
      heq ▸ shiftUp t ht n y a = shiftUp t ht n y d := by
    rintro _ rfl heq; rfl
  exact hgen (n + d - n) hsub h

private noncomputable def cotangentSpaceShift {M : ℕ → Type u}
    (t : ∀ k, M (k + 1) → M k) (ht : ∀ k, Function.Surjective (t k))
    (n : ℕ) (y : M n) :
    {x : ∀ k, M k // x n = y ∧ ∀ k, t k (x (k + 1)) = x k} := by
  let x : ∀ k, M k := fun k ↦
    if hk : k ≤ n then shiftDown t n y k hk
    else (show n + (k - n) = k by omega) ▸ shiftUp t ht n y (k - n)
  have hxn : x n = y := by
    simp only [x, Nat.le_refl, ↓reduceDIte]
    exact shiftDown_self t n y
  have hcompat : ∀ k, t k (x (k + 1)) = x k := by
    intro k
    by_cases hk1 : k + 1 ≤ n
    · have hk : k ≤ n := by omega
      simp only [x, hk1, hk, ↓reduceDIte]
      exact shiftDown_step t n y k hk1
    · by_cases hk : k ≤ n
      · have hkn : k = n := by omega
        subst hkn
        simp only [x, Nat.le_refl, ↓reduceDIte, show ¬ (k + 1 ≤ k) by omega]
        rw [shiftDown_self]
        have h1 : (show k + (k + 1 - k) = k + 1 by omega) ▸ shiftUp t ht k y (k + 1 - k) =
            shiftUp t ht k y 1 := shiftUp_cast_eq t ht k y 1 _
        rw [h1]
        exact shiftUp_succ t ht k y 0
      · simp only [x, hk, hk1, ↓reduceDIte]
        have hle : n ≤ k := by omega
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
        have h1 : (show n + (n + d + 1 - n) = n + d + 1 by omega) ▸
            shiftUp t ht n y (n + d + 1 - n) = shiftUp t ht n y (d + 1) :=
          shiftUp_cast_eq t ht n y (d + 1) _
        have h2 : (show n + (n + d - n) = n + d by omega) ▸
            shiftUp t ht n y (n + d - n) = shiftUp t ht n y d :=
          shiftUp_cast_eq t ht n y d _
        rw [h1, h2]
        exact shiftUp_succ t ht n y d
  exact ⟨x, hxn, hcompat⟩

/-- The projection `ω_G ↠ ω_{G_n}` is surjective for every `n : ℕ`, since every transition map
`ω_{G_{k+1}} ↠ ω_{G_k}` is surjective. -/
theorem formalCotangentProj_surjective (G : BarsottiTateGroup R p h) (n : ℕ) :
    Function.Surjective (formalCotangentProj G n) := fun y ↦ by
  obtain ⟨x, hxn, hcompat⟩ := cotangentSpaceShift (M := fun k ↦ cotangentSpace (G.level k))
    (fun k ↦ cotangentSpaceMap (G.incl k))
    (fun k ↦ cotangentSpaceMap_incl_surjective G k) n y
  exact ⟨⟨x, hcompat⟩, hxn⟩

/-- Contravariant functorial action of a Barsotti-Tate morphism `f : G → H` on formal cotangent
spaces `ω_H →ₗ[R] ω_G`. -/
noncomputable def formalCotangentMap {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) :
    formalCotangent H →ₗ[R] formalCotangent G where
  toFun x := ⟨fun n ↦ cotangentSpaceMap (f.app n) (x.1 n), fun n ↦ by
    rw [← LinearMap.comp_apply, ← cotangentSpaceMap_comp, ← f.comm_incl n,
      cotangentSpaceMap_comp, LinearMap.comp_apply, x.2 n]⟩
  map_add' x y := by ext n; exact map_add _ _ _
  map_smul' r x := by ext n; exact map_smul (cotangentSpaceMap (f.app n)) r (x.1 n)

@[simp] theorem formalCotangentMap_apply {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) (x : formalCotangent H) (n : ℕ) :
    (formalCotangentMap f x).1 n = cotangentSpaceMap (f.app n) (x.1 n) := by
  simp [formalCotangentMap]

@[simp] theorem formalCotangentMap_id (G : BarsottiTateGroup R p h) :
    formalCotangentMap (BarsottiTateHom.id G) = LinearMap.id := by
  ext x n; simp [BarsottiTateHom.id_app]

/-- Contravariant functoriality of `formalCotangentMap` on compositions. -/
theorem formalCotangentMap_comp {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} {K : BarsottiTateGroup R p h₃}
    (f : BarsottiTateHom G H) (g : BarsottiTateHom H K) :
    formalCotangentMap (f.comp g) = formalCotangentMap f ∘ₗ formalCotangentMap g := by
  ext x n; simp [BarsottiTateHom.comp_app, cotangentSpaceMap_comp]

/-- Covariant functorial action of a Barsotti-Tate morphism `f : G → H` on formal Lie algebras
`Lie(G) →ₗ[R] Lie(H)`. -/
noncomputable def formalLieAlgebraMap {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) :
    formalLieAlgebra G →ₗ[R] formalLieAlgebra H :=
  (formalCotangentMap f).dualMap

@[simp] theorem formalLieAlgebraMap_apply {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (f : BarsottiTateHom G H) (D : formalLieAlgebra G)
    (x : formalCotangent H) :
    formalLieAlgebraMap f D x = D (formalCotangentMap f x) := by
  simp [formalLieAlgebraMap]

@[simp] theorem formalLieAlgebraMap_id (G : BarsottiTateGroup R p h) :
    formalLieAlgebraMap (BarsottiTateHom.id G) = LinearMap.id := by
  ext D x; simp

/-- Covariant functoriality of `formalLieAlgebraMap` on compositions. -/
theorem formalLieAlgebraMap_comp {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} {K : BarsottiTateGroup R p h₃}
    (f : BarsottiTateHom G H) (g : BarsottiTateHom H K) :
    formalLieAlgebraMap (f.comp g) = formalLieAlgebraMap g ∘ₗ formalLieAlgebraMap f := by
  ext D x; simp [formalCotangentMap_comp]

/-- Isomorphism of formal cotangent spaces induced by an isomorphism of Barsotti-Tate groups. -/
noncomputable def formalCotangentIso {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H) :
    formalCotangent H ≃ₗ[R] formalCotangent G :=
  LinearEquiv.ofLinearMap (formalCotangentMap e.hom) (formalCotangentMap e.inv)
    (by rw [← formalCotangentMap_comp, e.hom_inv_id, formalCotangentMap_id])
    (by rw [← formalCotangentMap_comp, e.inv_hom_id, formalCotangentMap_id])

/-- Isomorphism of formal Lie algebras induced by an isomorphism of Barsotti-Tate groups. -/
noncomputable def formalLieAlgebraIso {G : BarsottiTateGroup R p h₁}
    {H : BarsottiTateGroup R p h₂} (e : BarsottiTateIso G H) :
    formalLieAlgebra G ≃ₗ[R] formalLieAlgebra H :=
  (formalCotangentIso e).dualMap

/-- Formal cotangent space of a binary product of Barsotti-Tate groups:
`ω_{G × H} ≃ₗ[R] ω_G × ω_H`. -/
noncomputable def formalCotangentProdEquiv (G : BarsottiTateGroup R p h₁)
    (H : BarsottiTateGroup R p h₂) :
    formalCotangent (G.prod H) ≃ₗ[R] formalCotangent G × formalCotangent H := by
  let toFun : formalCotangent (G.prod H) →ₗ[R] formalCotangent G × formalCotangent H :=
    { toFun := fun z ↦
        (⟨fun n ↦ (cotangentSpaceProdEquiv (G.level n) (H.level n) (z.1 n)).1, fun n ↦ by
            dsimp only
            have h1 := cotangentSpaceProdEquiv_apply (G.level (n + 1)) (H.level (n + 1))
              (z.1 (n + 1))
            have h2 := cotangentSpaceProdEquiv_apply (G.level n) (H.level n) (z.1 n)
            rw [congrArg Prod.fst h1, congrArg Prod.fst h2]
            have hcomm : prodLift (𝟙 (G.level n)) (zeroHom (G.level n) (H.level n)) ≫
                prodMap (G.incl n) (H.incl n) =
                G.incl n ≫ prodLift (𝟙 (G.level (n + 1))) (zeroHom _ _) := by
              apply prod_hom_ext
              · rw [Category.assoc, prodMap_fst, ← Category.assoc, prodLift_fst, Category.id_comp,
                  Category.assoc, prodLift_fst, Category.comp_id]
              · rw [Category.assoc, prodMap_snd, ← Category.assoc, prodLift_snd, zeroHom_comp,
                  Category.assoc, prodLift_snd, comp_zeroHom]
            let z1 : cotangentSpace (prodFiniteGroupScheme (G.level (n + 1)) (H.level (n + 1))) :=
              z.1 (n + 1)
            let z0 : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := z.1 n
            have hz : cotangentSpaceMap (prodMap (G.incl n) (H.incl n)) z1 = z0 := z.2 n
            change cotangentSpaceMap (G.incl n)
                (cotangentSpaceMap (prodLift (𝟙 (G.level (n + 1))) (zeroHom _ _)) z1) =
              cotangentSpaceMap (prodLift (𝟙 (G.level n)) (zeroHom _ _)) z0
            rw [← LinearMap.comp_apply, ← cotangentSpaceMap_comp, ← hcomm,
              cotangentSpaceMap_comp, LinearMap.comp_apply, hz]⟩,
         ⟨fun n ↦ (cotangentSpaceProdEquiv (G.level n) (H.level n) (z.1 n)).2, fun n ↦ by
            dsimp only
            have h1 := cotangentSpaceProdEquiv_apply (G.level (n + 1)) (H.level (n + 1))
              (z.1 (n + 1))
            have h2 := cotangentSpaceProdEquiv_apply (G.level n) (H.level n) (z.1 n)
            rw [congrArg Prod.snd h1, congrArg Prod.snd h2]
            have hcomm : prodLift (zeroHom (H.level n) (G.level n)) (𝟙 (H.level n)) ≫
                prodMap (G.incl n) (H.incl n) =
                H.incl n ≫ prodLift (zeroHom _ _) (𝟙 (H.level (n + 1))) := by
              apply prod_hom_ext
              · rw [Category.assoc, prodMap_fst, ← Category.assoc, prodLift_fst, zeroHom_comp,
                  Category.assoc, prodLift_fst, comp_zeroHom]
              · rw [Category.assoc, prodMap_snd, ← Category.assoc, prodLift_snd, Category.id_comp,
                  Category.assoc, prodLift_snd, Category.comp_id]
            let z1 : cotangentSpace (prodFiniteGroupScheme (G.level (n + 1)) (H.level (n + 1))) :=
              z.1 (n + 1)
            let z0 : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := z.1 n
            have hz : cotangentSpaceMap (prodMap (G.incl n) (H.incl n)) z1 = z0 := z.2 n
            change cotangentSpaceMap (H.incl n)
                (cotangentSpaceMap (prodLift (zeroHom _ _) (𝟙 (H.level (n + 1)))) z1) =
              cotangentSpaceMap (prodLift (zeroHom _ _) (𝟙 (H.level n))) z0
            rw [← LinearMap.comp_apply, ← cotangentSpaceMap_comp, ← hcomm,
              cotangentSpaceMap_comp, LinearMap.comp_apply, hz]⟩)
      map_add' := fun x y ↦ Prod.ext
        (Subtype.ext (funext fun n ↦ by
          let xn : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := x.1 n
          let yn : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := y.1 n
          exact congrArg Prod.fst
            (map_add (cotangentSpaceProdEquiv (G.level n) (H.level n)) xn yn)))
        (Subtype.ext (funext fun n ↦ by
          let xn : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := x.1 n
          let yn : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := y.1 n
          exact congrArg Prod.snd
            (map_add (cotangentSpaceProdEquiv (G.level n) (H.level n)) xn yn)))
      map_smul' := fun r x ↦ Prod.ext
        (Subtype.ext (funext fun n ↦ by
          let xn : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := x.1 n
          exact congrArg Prod.fst
            (map_smul (cotangentSpaceProdEquiv (G.level n) (H.level n)) r xn)))
        (Subtype.ext (funext fun n ↦ by
          let xn : cotangentSpace (prodFiniteGroupScheme (G.level n) (H.level n)) := x.1 n
          exact congrArg Prod.snd
            (map_smul (cotangentSpaceProdEquiv (G.level n) (H.level n)) r xn))) }
  let invFun : formalCotangent G × formalCotangent H →ₗ[R] formalCotangent (G.prod H) :=
    { toFun := fun p ↦
        ⟨fun n ↦ (cotangentSpaceProdEquiv (G.level n) (H.level n)).symm (p.1.1 n, p.2.1 n),
          fun n ↦ by
            dsimp only
            have h1 := cotangentSpaceProdEquiv_symm_apply (G.level (n + 1)) (H.level (n + 1))
              (p.1.1 (n + 1), p.2.1 (n + 1))
            have h2 := cotangentSpaceProdEquiv_symm_apply (G.level n) (H.level n)
              (p.1.1 n, p.2.1 n)
            rw [h1, h2]
            change cotangentSpaceMap (prodMap (G.incl n) (H.incl n)) _ = _
            rw [map_add, ← LinearMap.comp_apply, ← cotangentSpaceMap_comp,
              ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, prodMap_fst, prodMap_snd,
              cotangentSpaceMap_comp, cotangentSpaceMap_comp, LinearMap.comp_apply,
              LinearMap.comp_apply, p.1.2 n, p.2.2 n]⟩
      map_add' := fun p q ↦ Subtype.ext (funext fun n ↦ by
        change (cotangentSpaceProdEquiv (G.level n) (H.level n)).symm
          ((p.1.1 n, p.2.1 n) + (q.1.1 n, q.2.1 n)) = _
        rw [map_add]; rfl)
      map_smul' := fun r p ↦ Subtype.ext (funext fun n ↦ by
        change (cotangentSpaceProdEquiv (G.level n) (H.level n)).symm
          (r • (p.1.1 n, p.2.1 n)) = _
        rw [map_smul]; rfl) }
  exact LinearEquiv.ofLinearMap toFun invFun
    (by
      apply LinearMap.ext; rintro ⟨x₁, x₂⟩
      apply Prod.ext <;> ext n
      · exact congrArg Prod.fst
          ((cotangentSpaceProdEquiv (G.level n) (H.level n)).apply_symm_apply (x₁.1 n, x₂.1 n))
      · exact congrArg Prod.snd
          ((cotangentSpaceProdEquiv (G.level n) (H.level n)).apply_symm_apply (x₁.1 n, x₂.1 n)))
    (by
      apply LinearMap.ext; intro z; ext n
      exact (cotangentSpaceProdEquiv (G.level n) (H.level n)).symm_apply_apply (z.1 n))

private lemma formalCotangentProj_one_injective_of_charP [CharP R p]
    (G : BarsottiTateGroup R p h) :
    Function.Injective (formalCotangentProj G 1) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hx1 : x.1 1 = 0 := hx
  have hsucc : ∀ k : ℕ, x.1 (k + 1) = 0 := by
    intro k
    induction k with
    | zero => exact hx1
    | succ k ih =>
      have hbij := bijective_cotangentSpaceMap_incl_of_charP G (n := k + 1) (by omega)
      exact hbij.1 ((x.2 (k + 1)).trans (ih.trans (map_zero _).symm))
  ext n
  cases n with
  | zero =>
    have : Subsingleton (cotangentSpace (G.level 0)) :=
      subsingleton_cotangentSpace_of_isZero G.isZero_level_zero
    exact Subsingleton.elim _ _
  | succ k => exact hsucc k

/-- Over any commutative ring `R` of characteristic `p`, the formal cotangent space `ω_G` is
canonically isomorphic to the level-1 cotangent space `ω_{G_1}`. -/
noncomputable def formalCotangentEquivLevelOne [CharP R p] (G : BarsottiTateGroup R p h) :
    formalCotangent G ≃ₗ[R] cotangentSpace (G.level 1) :=
  LinearEquiv.ofBijective (formalCotangentProj G 1)
    ⟨formalCotangentProj_one_injective_of_charP G, formalCotangentProj_surjective G 1⟩

@[simp] theorem formalCotangentEquivLevelOne_apply [CharP R p] (G : BarsottiTateGroup R p h)
    (x : formalCotangent G) : formalCotangentEquivLevelOne G x = x.1 1 := by
  change formalCotangentProj G 1 x = x.1 1
  exact formalCotangentProj_apply G 1 x

/-- Over any commutative ring `R` of characteristic `p`, the formal Lie algebra `Lie(G)` is
canonically isomorphic to the level-1 Lie algebra `Lie(G_1)`. -/
noncomputable def formalLieAlgebraEquivLevelOne [CharP R p] (G : BarsottiTateGroup R p h) :
    formalLieAlgebra G ≃ₗ[R] lieAlgebra (G.level 1) :=
  (formalCotangentEquivLevelOne G).symm.dualMap.trans
    (lieAlgebraEquivDualCotangent (G.level 1)).symm

section HenselianConnectedFormal

variable [HenselianLocalRing R]

/-- The inverse-limit cotangent space `ω_{G^0} = lim_n ω_{G_n^0}` of the connected component tower
`(G_n^0)` of a Barsotti-Tate group `G` over a Henselian local ring `R`. -/
def formalCotangentConnectedSubmodule (G : BarsottiTateGroup R p h) :
    Submodule R (∀ n : ℕ, cotangentSpace (connectedComponent (G.level n))) where
  carrier := {x | ∀ n : ℕ, cotangentSpaceMap (connectedMap (G.incl n)) (x (n + 1)) = x n}
  add_mem' hx hy n := by rw [Pi.add_apply, map_add, hx n, hy n, Pi.add_apply]
  zero_mem' n := by simp
  smul_mem' r x hx n := by rw [Pi.smul_apply, map_smul, hx n, Pi.smul_apply]

/-- The formal cotangent space `ω_{G^0}` of the connected component of `G`. -/
abbrev formalCotangentConnected (G : BarsottiTateGroup R p h) : Type u :=
  formalCotangentConnectedSubmodule G

/-- The formal Lie algebra `Lie(G^0) = Hom_R(ω_{G^0}, R)` of the connected component of `G`. -/
abbrev formalLieAlgebraConnected (G : BarsottiTateGroup R p h) : Type u :=
  Module.Dual R (formalCotangentConnected G)

private noncomputable def formalCotangentConnectedToFun (G : BarsottiTateGroup R p h) :
    formalCotangent G →ₗ[R] formalCotangentConnected G where
  toFun x := ⟨fun n ↦ cotangentSpaceConnectedEquiv (G.level n) (x.1 n), fun n ↦ by
    dsimp only
    rw [cotangentSpaceConnectedEquiv_apply, cotangentSpaceConnectedEquiv_apply,
      ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, connectedMap_comp_incl,
      cotangentSpaceMap_comp, LinearMap.comp_apply, x.2 n]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' r x := Subtype.ext (funext fun n ↦
    map_smul (cotangentSpaceConnectedEquiv (G.level n)) r (x.1 n))

private noncomputable def formalCotangentConnectedInvFun (G : BarsottiTateGroup R p h) :
    formalCotangentConnected G →ₗ[R] formalCotangent G where
  toFun y := ⟨fun n ↦ (cotangentSpaceConnectedEquiv (G.level n)).symm (y.1 n), fun n ↦ by
    dsimp only
    apply (cotangentSpaceConnectedEquiv (G.level n)).injective
    rw [LinearEquiv.apply_symm_apply, cotangentSpaceConnectedEquiv_apply,
      ← LinearMap.comp_apply, ← cotangentSpaceMap_comp, ← connectedMap_comp_incl,
      cotangentSpaceMap_comp, LinearMap.comp_apply, ← cotangentSpaceConnectedEquiv_apply,
      LinearEquiv.apply_symm_apply, y.2 n]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' r y := Subtype.ext (funext fun n ↦
    map_smul (cotangentSpaceConnectedEquiv (G.level n)).symm r (y.1 n))

/-- Over any Henselian local ring `R`, restriction to the connected components `G_n^0 ↪ G_n`
induces a canonical `R`-linear isomorphism `ω_G ≃ₗ[R] ω_{G^0}`. -/
noncomputable def formalCotangentConnectedEquiv (G : BarsottiTateGroup R p h) :
    formalCotangent G ≃ₗ[R] formalCotangentConnected G :=
  LinearEquiv.ofLinearMap (formalCotangentConnectedToFun G) (formalCotangentConnectedInvFun G)
    (by
      apply LinearMap.ext; intro y; apply Subtype.ext; funext n
      exact (cotangentSpaceConnectedEquiv (G.level n)).apply_symm_apply (y.1 n))
    (by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext n
      exact (cotangentSpaceConnectedEquiv (G.level n)).symm_apply_apply (x.1 n))

@[simp] theorem formalCotangentConnectedEquiv_apply (G : BarsottiTateGroup R p h)
    (x : formalCotangent G) (n : ℕ) :
    (formalCotangentConnectedEquiv G x).1 n =
      cotangentSpaceMap (connectedIncl (G.level n)) (x.1 n) := by
  have h1 : (formalCotangentConnectedEquiv G x).1 n =
      cotangentSpaceConnectedEquiv (G.level n) (x.1 n) := rfl
  rw [h1, cotangentSpaceConnectedEquiv_apply]

/-- Over any Henselian local ring `R`, `Lie(G^0) ≃ₗ[R] Lie(G)`. -/
noncomputable def formalLieAlgebraConnectedEquiv (G : BarsottiTateGroup R p h) :
    formalLieAlgebraConnected G ≃ₗ[R] formalLieAlgebra G :=
  (formalCotangentConnectedEquiv G).dualMap

end HenselianConnectedFormal

end FormalCotangentAndLie

end PaperLib.BarsottiTate
