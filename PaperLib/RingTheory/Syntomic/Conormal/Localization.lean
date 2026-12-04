module

public import Mathlib.RingTheory.Extension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.RingTheory.Regular.Cotangent

/-!
# Localization and Base-Change Compatibility of Extension Conormal Modules

This module develops localization and base-change infrastructure for conormal modules of
surjective algebra extensions `P : Algebra.Extension R S`, supporting the complete-intersection
conormal basis theorem (Stacks Tag 00SV):

- `Algebra.Extension.locAtPrime`: localization of a surjective `R`-algebra extension `P` at a
  prime `q` of `S`, with kernel-generation and structure-map compatibility
  (`Algebra.Extension.locAtPrime_algebraMap`, `Algebra.Extension.locAtPrime_span_ker`).
- `Algebra.Extension.bijective_cotangent_of_isWeaklyRegular`: for a weakly regular sequence
  generating `P.ker`, the classes of the sequence form a basis of `P.Cotangent`.
- `Algebra.Extension.bijective_baseChange_cotangent_locAtPrime`,
  `Algebra.Extension.bijective_liftBaseChange_ker_of_flat_quotient`, and
  `Algebra.Extension.bijective_cotangent_of_extension_hom`: base-change compatibility of conormal
  modules along localizations and flat-quotient extension homomorphisms.

## Main declarations

- `Algebra.Extension.locAtPrime`, `Algebra.Extension.locAtPrime_algebraMap`,
  `Algebra.Extension.locAtPrime_span_ker`
- `Algebra.Extension.bijective_cotangent_of_isWeaklyRegular`
- `Algebra.Extension.bijective_baseChange_cotangent_locAtPrime`,
  `Algebra.Extension.bijective_liftBaseChange_ker_of_flat_quotient`,
  `Algebra.Extension.bijective_cotangent_of_extension_hom`
-/

public section

open TensorProduct RingTheory.Sequence

namespace Algebra.Extension

/-- Localization of an algebra extension `P : Extension R S` at a prime ideal `q` of `S`,
forming the surjective `R`-algebra extension
`Localization.AtPrime (q.comap (algebraMap P.Ring S)) → Localization.AtPrime q`. -/
noncomputable abbrev locAtPrime {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : Extension R S) (q : Ideal S) [q.IsPrime] :
    Extension R (Localization.AtPrime q) :=
  let q_tilde : Ideal P.Ring := q.comap (algebraMap P.Ring S)
  have : q_tilde.IsPrime := Ideal.IsPrime.comap _
  let B := Localization.AtPrime q_tilde
  let T := Localization.AtPrime q
  let fQ : B →ₐ[R] T :=
    IsLocalization.liftAlgHom (M := q_tilde.primeCompl)
      (f := (IsScalarTower.toAlgHom R S T).comp (IsScalarTower.toAlgHom R P.Ring S))
      fun ⟨y, hy⟩ ↦ by
        have hy' : algebraMap P.Ring S y ∈ q.primeCompl := hy
        simpa using IsLocalization.map_units T ⟨algebraMap P.Ring S y, hy'⟩
  have hfQ_surj : Function.Surjective fQ := fun x ↦ by
    obtain ⟨x, ⟨s, hs⟩, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl x
    obtain ⟨x, rfl⟩ := P.algebraMap_surjective x
    obtain ⟨s, rfl⟩ := P.algebraMap_surjective s
    have hs' : s ∈ q_tilde.primeCompl := hs
    refine ⟨IsLocalization.mk' B x ⟨s, hs'⟩, ?_⟩
    simp only [fQ, IsLocalization.coe_liftAlgHom, AlgHom.toRingHom_eq_coe]
    rw [IsLocalization.lift_mk'_spec]
    simp
  Extension.ofSurjective fQ hfQ_surj

/-- The structure map of `P.locAtPrime q` agrees with `algebraMap S (Localization.AtPrime q)` on
the image of `P.Ring`. -/
theorem locAtPrime_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (P : Extension R S) (q : Ideal S) [q.IsPrime] (g : P.Ring) :
    let q_tilde : Ideal P.Ring := q.comap (algebraMap P.Ring S)
    have : q_tilde.IsPrime := Ideal.IsPrime.comap _
    algebraMap (P.locAtPrime q).Ring (Localization.AtPrime q)
      (algebraMap P.Ring (Localization.AtPrime q_tilde) g) =
      algebraMap S (Localization.AtPrime q) (algebraMap P.Ring S g) := by
  intro q_tilde _
  change IsLocalization.lift _ (algebraMap P.Ring (Localization.AtPrime q_tilde) g) = _
  rw [IsLocalization.lift_eq]; rfl

/-- If `rel : Fin c → E.Ring` generates `E.ker`, then its image in `(E.locAtPrime q).Ring`
generates `(E.locAtPrime q).ker`. -/
theorem locAtPrime_span_ker {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (E : Extension R S) {c : ℕ} (rel : Fin c → E.Ring)
    (hspan : Ideal.span (Set.range rel) = E.ker) (q : Ideal S) [q.IsPrime] :
    let Q := E.locAtPrime q
    let q_tilde : Ideal E.Ring := q.comap (algebraMap E.Ring S)
    have : q_tilde.IsPrime := Ideal.IsPrime.comap _
    Ideal.span
        (Set.range fun j ↦ (algebraMap E.Ring (Localization.AtPrime q_tilde) (rel j) : Q.Ring)) =
      Q.ker := by
  intro Q q_tilde _
  let B := Localization.AtPrime q_tilde
  let T := Localization.AtPrime q
  have hcompl : q_tilde.primeCompl.map (algebraMap E.Ring S) = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective _ E.algebraMap_surjective q
  have : IsLocalization (q_tilde.primeCompl.map (algebraMap E.Ring S)) T := by
    rw [hcompl]; infer_instance
  let fQ := IsLocalization.liftAlgHom (M := q_tilde.primeCompl) (S := B)
    (f := (IsScalarTower.toAlgHom R S T).comp (IsScalarTower.toAlgHom R E.Ring S))
    fun ⟨y, hy⟩ ↦ by
      have hy' : algebraMap E.Ring S y ∈ q.primeCompl := hy
      simpa using IsLocalization.map_units T ⟨algebraMap E.Ring S y, hy'⟩
  have hfQ_eq : fQ.toRingHom = IsLocalization.map T (algebraMap E.Ring S)
      (hcompl.symm ▸ q_tilde.primeCompl.le_comap_map) := by
    apply IsLocalization.ringHom_ext q_tilde.primeCompl
    refine RingHom.ext fun g ↦ ?_
    simp [fQ]
  change Ideal.span (Set.range (algebraMap E.Ring B ∘ rel)) = RingHom.ker fQ.toRingHom
  rw [hfQ_eq, IsLocalization.ker_map (S := B) T (algebraMap E.Ring S) hcompl]
  change Ideal.span (Set.range (algebraMap E.Ring B ∘ rel)) = Ideal.map (algebraMap E.Ring B) E.ker
  rw [← hspan, Ideal.map_span, ← Set.range_comp]

private lemma bijective_cotangent_of_ofList_eq {B : Type*} [CommRing B] {c : ℕ}
    (f : Fin c → B) (J : Ideal B) (hJ : Ideal.ofList (List.ofFn f) = J)
    (hf : ∀ j, f j ∈ J) (hreg : IsWeaklyRegular B (List.ofFn f)) :
    Function.Bijective
      (Fintype.linearCombination (B ⧸ J) fun j ↦ J.toCotangent ⟨f j, hf j⟩) := by
  subst hJ
  let b := hreg.cotangentBasis.reindex (finCongr List.length_ofFn)
  let φ := Fintype.linearCombination (B ⧸ Ideal.ofList (List.ofFn f))
    fun j ↦ (Ideal.ofList (List.ofFn f)).toCotangent ⟨f j, hf j⟩
  have hb (j : Fin c) : b j = (Ideal.ofList (List.ofFn f)).toCotangent ⟨f j, hf j⟩ := by
    rw [Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      IsWeaklyRegular.cotangentBasis_apply]
    congr 1; ext; simp
  have heq : ⇑φ = ⇑b.equivFun.symm := funext fun w ↦ by
    rw [Fintype.linearCombination_apply, b.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hb]
  change Function.Bijective ⇑φ
  rw [heq]
  exact b.equivFun.symm.bijective

/-- If `f : Fin c → Q.Ring` is a weakly regular sequence generating `Q.ker`, then the `T`-linear
combination map `(Fin c → T) →ₗ[T] Q.Cotangent` sending `e_j` to the class of `f j` is
bijective. -/
theorem bijective_cotangent_of_isWeaklyRegular
    {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]
    (Q : Extension R T) {c : ℕ} (f : Fin c → Q.Ring)
    (hspan : Ideal.span (Set.range f) = Q.ker) (hreg : IsWeaklyRegular Q.Ring (List.ofFn f)) :
    Function.Bijective
      (Fintype.linearCombination T fun j ↦
        Cotangent.mk ⟨f j, hspan ▸ Ideal.subset_span ⟨j, rfl⟩⟩) := by
  have hofList : Ideal.ofList (List.ofFn f) = Q.ker := by
    rw [← hspan]; apply congrArg Ideal.span; ext x; simp [List.mem_ofFn]
  have hf : ∀ j, f j ∈ Q.ker := fun j ↦ hspan ▸ Ideal.subset_span ⟨j, rfl⟩
  have hbij := bijective_cotangent_of_ofList_eq f Q.ker hofList hf hreg
  let e_ring : Q.Ring ⧸ Q.ker ≃+* T :=
    (Ideal.quotientKerAlgEquivOfSurjective
      (f := Algebra.ofId Q.Ring T) Q.algebraMap_surjective).toRingEquiv
  let e_dom : (Fin c → T) ≃ (Fin c → Q.Ring ⧸ Q.ker) :=
    Equiv.piCongrRight fun _ ↦ e_ring.symm.toEquiv
  let e_cod : Q.ker.Cotangent ≃ Q.Cotangent := Q.cotangentEquivCotangentKer.symm.toEquiv
  let Φ := Fintype.linearCombination T fun j ↦ Cotangent.mk (P := Q) ⟨f j, hf j⟩
  let Ψ := Fintype.linearCombination (Q.Ring ⧸ Q.ker) fun j ↦ Q.ker.toCotangent ⟨f j, hf j⟩
  have hcomm : ⇑Φ = e_cod ∘ ⇑Ψ ∘ e_dom := by
    refine funext fun w ↦ Q.cotangentEquivCotangentKer.injective ?_
    change Q.cotangentEquivCotangentKer (Φ w) =
      Q.cotangentEquivCotangentKer (Q.cotangentEquivCotangentKer.symm (Ψ (e_dom w)))
    rw [Q.cotangentEquivCotangentKer.apply_symm_apply]
    simp only [Φ, Ψ, Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have he_symm : e_dom w j = Ideal.Quotient.mk Q.ker (Q.σ (w j)) := by
      change e_ring.symm (w j) = Ideal.Quotient.mk Q.ker (Q.σ (w j))
      apply e_ring.injective
      rw [e_ring.apply_symm_apply]
      exact (Q.algebraMap_σ (w j)).symm
    have hsmul : w j • Cotangent.mk (P := Q) ⟨f j, hf j⟩ =
        Q.σ (w j) • Cotangent.mk (P := Q) ⟨f j, hf j⟩ := by
      conv_lhs => rw [← Q.algebraMap_σ (w j)]
      exact IsScalarTower.algebraMap_smul T (Q.σ (w j)) _
    rw [he_symm, hsmul, map_smul, cotangentEquivCotangentKer_apply, Cotangent.val_mk]
    change Q.σ (w j) • Q.ker.toCotangent ⟨f j, _⟩ =
      (algebraMap Q.Ring (Q.Ring ⧸ Q.ker) (Q.σ (w j))) • Q.ker.toCotangent ⟨f j, _⟩
    rw [IsScalarTower.algebraMap_smul]
  change Function.Bijective Φ
  rw [hcomm]
  exact e_cod.bijective.comp (hbij.comp e_dom.bijective)

private lemma liftBaseChange_cotangentMap_comp_linearCombination
    {R₀ S₀ R S : Type*} [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
    [CommRing R] [CommRing S] [Algebra R S] [Algebra R₀ R] [Algebra S₀ S]
    [Algebra R₀ S] [IsScalarTower R₀ R S]
    {P₀ : Extension R₀ S₀} {P : Extension R S}
    (f : P₀.Hom P) {c : ℕ} (v₀ : Fin c → P₀.Ring) (hv₀ : ∀ j, v₀ j ∈ P₀.ker)
    (v : Fin c → P.Ring) (hv : ∀ j, v j ∈ P.ker) (hfv : ∀ j, f.toRingHom (v₀ j) = v j) :
    (Cotangent.map f).liftBaseChange S ∘ₗ
        LinearMap.baseChange S
          (Fintype.linearCombination S₀ fun j : Fin c ↦
            Cotangent.mk (P := P₀) ⟨v₀ j, hv₀ j⟩) =
      (Fintype.linearCombination S fun j : Fin c ↦
          Cotangent.mk (P := P) ⟨v j, hv j⟩) ∘ₗ
        ((Pi.basisFun S₀ (Fin c)).baseChange S).equivFun.toLinearMap := by
  refine ((Pi.basisFun S₀ (Fin c)).baseChange S).ext fun j ↦ ?_
  have hb : ((Pi.basisFun S₀ (Fin c)).baseChange S) j =
      (1 : S) ⊗ₜ[S₀] Pi.basisFun S₀ (Fin c) j := Module.Basis.baseChange_apply _ _ _
  have hdom : ((Pi.basisFun S₀ (Fin c)).baseChange S).equivFun
      (((Pi.basisFun S₀ (Fin c)).baseChange S) j) = Pi.single j (1 : S) := by
    ext k
    rw [Module.Basis.equivFun_self, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  rw [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, hdom, hb, LinearMap.baseChange_tmul, Pi.basisFun_apply,
    Fintype.linearCombination_apply_single, one_smul,
    Fintype.linearCombination_apply_single, one_smul,
    LinearMap.liftBaseChange_tmul, one_smul, Cotangent.map_mk]
  congr 1; ext; exact hfv j

private lemma bijective_liftBaseChange_mapKer_of_flat
    {R S T : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    [Algebra S T]
    {E : Extension R S} {Q : Extension R T}
    (f : E.Hom Q) [Algebra E.Ring Q.Ring] (halg : algebraMap E.Ring Q.Ring = f.toRingHom)
    [Module.Flat E.Ring Q.Ring]
    {c : ℕ} (rel : Fin c → E.Ring) (hrel : ∀ j, rel j ∈ E.ker)
    (v : Fin c → Q.Ring) (hfv : ∀ j, f.toRingHom (rel j) = v j)
    (hQ_ker : Ideal.span (Set.range v) = Q.ker) :
    Function.Bijective ((f.mapKer halg).liftBaseChange Q.Ring) := by
  refine ⟨?_, ?_⟩
  · have hinj : Function.Injective (E.ker.subtype.baseChange Q.Ring) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ E.ker.injective_subtype
    have hsq : ∀ z, TensorProduct.AlgebraTensorModule.rid E.Ring Q.Ring Q.Ring
        (E.ker.subtype.baseChange Q.Ring z) =
        Q.ker.subtype ((f.mapKer halg).liftBaseChange Q.Ring z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
      | tmul b k =>
        rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
          LinearMap.liftBaseChange_tmul, Submodule.coe_subtype, Submodule.coe_subtype,
          SetLike.val_smul, smul_eq_mul, Hom.mapKer_apply_coe,
          Algebra.smul_def, mul_comm, halg]
    intro x y hxy
    refine hinj ((TensorProduct.AlgebraTensorModule.rid E.Ring Q.Ring Q.Ring).injective ?_)
    rw [hsq, hsq, hxy]
  · rw [← LinearMap.range_eq_top, _root_.eq_top_iff]
    intro y _
    have hy : y.1 ∈ Ideal.span (Set.range v) := by rw [hQ_ker]; exact y.2
    obtain ⟨w, hw⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hy
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hw
    refine ⟨∑ j : Fin c, w j • ((1 : Q.Ring) ⊗ₜ[E.Ring] ⟨rel j, hrel j⟩), Subtype.ext ?_⟩
    rw [map_sum, Submodule.coe_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hw
    rw [map_smul, LinearMap.liftBaseChange_tmul, one_smul, SetLike.val_smul, smul_eq_mul,
      Hom.mapKer_apply_coe, hfv]

private lemma bijective_liftBaseChange_cotangentMap
    {R₀ T₀ R T : Type*} [CommRing R₀] [CommRing T₀] [Algebra R₀ T₀]
    [CommRing R] [CommRing T] [Algebra R T] [Algebra R₀ R] [Algebra T₀ T]
    [Algebra R₀ T] [IsScalarTower R₀ R T]
    {Q₀ : Extension R₀ T₀} {Q : Extension R T}
    (f₀ : Q₀.Hom Q) [Algebra Q₀.Ring Q.Ring]
    (halg : algebraMap Q₀.Ring Q.Ring = f₀.toRingHom)
    (H_ker₀ : Function.Bijective ((f₀.mapKer halg).liftBaseChange Q.Ring)) :
    Function.Bijective ((Cotangent.map f₀).liftBaseChange T) := by
  let _ : Algebra Q₀.Ring T := ((algebraMap T₀ T).comp (algebraMap Q₀.Ring T₀)).toAlgebra
  have : IsScalarTower Q₀.Ring T₀ T := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower Q₀.Ring Q.Ring T :=
    .of_algebraMap_eq fun r ↦ halg ▸ (f₀.algebraMap_toRingHom r).symm
  let e_ker : Q.Ring ⊗[Q₀.Ring] Q₀.ker ≃ₗ[Q.Ring] Q.ker := LinearEquiv.ofBijective _ H_ker₀
  let e_tot : T ⊗[T₀] Q₀.Cotangent ≃ₗ[T] Q.Cotangent :=
    TensorProduct.AlgebraTensorModule.congr (.refl T T) Q₀.cotangentEquiv.symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.cancelBaseChange Q₀.Ring T₀ T T Q₀.ker ≪≫ₗ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange Q₀.Ring Q.Ring T T Q₀.ker).symm ≪≫ₗ
      TensorProduct.AlgebraTensorModule.congr (.refl T T) e_ker ≪≫ₗ
      Q.cotangentEquiv
  have heq : (Cotangent.map f₀).liftBaseChange T = e_tot.toLinearMap := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
    | tmul t c =>
      obtain ⟨k, rfl⟩ := Cotangent.mk_surjective c
      have hsymm : Q₀.cotangentEquiv.symm (Cotangent.mk k) = 1 ⊗ₜ[Q₀.Ring] k :=
        Q₀.cotangentEquiv.injective (by rw [Q₀.cotangentEquiv.apply_symm_apply]; simp)
      simp only [e_tot, e_ker, LinearMap.liftBaseChange_tmul, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
        LinearEquiv.refl_apply, hsymm, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
        LinearEquiv.ofBijective_apply, LinearMap.liftBaseChange_tmul,
        cotangentEquiv_tmul, Cotangent.map_mk, one_smul]
      rfl
  rw [heq]
  exact e_tot.bijective

/-- Base-changing the relation linear combination map `(Fin c → S) →ₗ[S] E.Cotangent` to
`Localization.AtPrime q` is bijective whenever the corresponding map for `E.locAtPrime q` is
bijective. -/
theorem bijective_baseChange_cotangent_locAtPrime
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (E : Extension R S) {c : ℕ} (rel : Fin c → E.Ring) (hrel : ∀ j, rel j ∈ E.ker)
    (hspan : Ideal.span (Set.range rel) = E.ker) (q : Ideal S) [q.IsPrime]
    (hbij_Q :
      let Q := E.locAtPrime q
      let q_tilde : Ideal E.Ring := q.comap (algebraMap E.Ring S)
      have : q_tilde.IsPrime := Ideal.IsPrime.comap _
      have hv_Q :
          ∀ j, (algebraMap E.Ring (Localization.AtPrime q_tilde) (rel j) : Q.Ring) ∈ Q.ker :=
        fun j ↦ by
          rw [← locAtPrime_span_ker E rel hspan q]
          exact Ideal.subset_span ⟨j, rfl⟩
      Function.Bijective
        (Fintype.linearCombination (Localization.AtPrime q) fun j ↦
          Cotangent.mk (P := Q)
            ⟨algebraMap E.Ring (Localization.AtPrime q_tilde) (rel j), hv_Q j⟩)) :
    Function.Bijective
      ((Fintype.linearCombination S fun j ↦
        Cotangent.mk (P := E) ⟨rel j, hrel j⟩).baseChange
          (Localization.AtPrime q)) := by
  let Q := E.locAtPrime q
  let q_tilde : Ideal E.Ring := q.comap (algebraMap E.Ring S)
  have : q_tilde.IsPrime := Ideal.IsPrime.comap _
  let B := Localization.AtPrime q_tilde
  let T := Localization.AtPrime q
  have hspan_Q := locAtPrime_span_ker E rel hspan q
  have hv_Q : ∀ j, (algebraMap E.Ring B (rel j) : Q.Ring) ∈ Q.ker := fun j ↦ by
    rw [← hspan_Q]; exact Ideal.subset_span ⟨j, rfl⟩
  let fQ := IsLocalization.liftAlgHom (M := q_tilde.primeCompl) (S := B)
    (f := (IsScalarTower.toAlgHom R S T).comp (IsScalarTower.toAlgHom R E.Ring S))
    fun ⟨y, hy⟩ ↦ by
      have hy' : algebraMap E.Ring S y ∈ q.primeCompl := hy
      simpa using IsLocalization.map_units T ⟨algebraMap E.Ring S y, hy'⟩
  let f_PQ : E.Hom Q :=
    { toRingHom := algebraMap E.Ring B
      toRingHom_algebraMap _ := (IsScalarTower.algebraMap_apply R E.Ring B _).symm
      algebraMap_toRingHom x := by
        change fQ (algebraMap E.Ring B x) = algebraMap S T (algebraMap E.Ring S x)
        rw [IsLocalization.coe_liftAlgHom, IsLocalization.lift_eq]; rfl }
  let _ : Algebra E.Ring Q.Ring := (inferInstance : Algebra E.Ring B)
  have : Module.Flat E.Ring Q.Ring := IsLocalization.flat B q_tilde.primeCompl
  have H_ker_PQ := bijective_liftBaseChange_mapKer_of_flat f_PQ rfl rel hrel
    (fun j ↦ (algebraMap E.Ring B (rel j) : Q.Ring)) (fun _ ↦ rfl) hspan_Q
  have hcomm := liftBaseChange_cotangentMap_comp_linearCombination f_PQ rel hrel
    (fun j ↦ (algebraMap E.Ring B (rel j) : Q.Ring)) hv_Q fun _ ↦ rfl
  let e_cot := LinearEquiv.ofBijective _ (bijective_liftBaseChange_cotangentMap f_PQ rfl H_ker_PQ)
  let e_dom := ((Pi.basisFun S (Fin c)).baseChange T).equivFun
  have he_cot : e_cot.toLinearMap = (Cotangent.map f_PQ).liftBaseChange T := rfl
  let Ψ := (Fintype.linearCombination S fun j ↦
    Cotangent.mk (P := E) ⟨rel j, hrel j⟩).baseChange T
  have hcomp : Function.Bijective (e_cot.toLinearMap ∘ₗ Ψ) := by
    rw [he_cot, hcomm, LinearMap.coe_comp]
    exact hbij_Q.comp e_dom.bijective
  refine ⟨fun x y hxy ↦ hcomp.1 (congrArg e_cot hxy), fun z ↦ ?_⟩
  obtain ⟨x, hx⟩ := hcomp.2 (e_cot z)
  exact ⟨x, e_cot.injective hx⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- For an extension morphism `f₀ : Q₀ → Q` whose source quotient `T₀` is flat over `R₀`, such
that `R ⊗[R₀] Q₀.Ring → Q.Ring` is flat and `Q.ker` is generated by the image of
`v₀ : Fin c → Q₀.ker`, the base-change map `Q.Ring ⊗[Q₀.Ring] Q₀.ker →ₗ[Q.Ring] Q.ker` is
bijective. -/
theorem bijective_liftBaseChange_ker_of_flat_quotient
    {R₀ T₀ R T : Type*} [CommRing R₀] [CommRing T₀] [Algebra R₀ T₀]
    [CommRing R] [CommRing T] [Algebra R T] [Algebra R₀ R] [Algebra T₀ T]
    [Module.Flat R₀ T₀] {Q₀ : Extension R₀ T₀} {Q : Extension R T}
    (f₀ : Q₀.Hom Q) [Algebra Q₀.Ring Q.Ring] (halg : algebraMap Q₀.Ring Q.Ring = f₀.toRingHom)
    (hflat_DB :
      let _ : Algebra R₀ Q.Ring := ((algebraMap R Q.Ring).comp (algebraMap R₀ R)).toAlgebra
      let D := R ⊗[R₀] Q₀.Ring
      let φ_DB : D →+* Q.Ring :=
        (Algebra.TensorProduct.lift (R := R₀) (S := R₀) (A := R) (B := Q₀.Ring) (C := Q.Ring)
          { toRingHom := algebraMap R Q.Ring, commutes' := fun _ ↦ rfl }
          ⟨f₀.toRingHom, f₀.toRingHom_algebraMap⟩
          fun _ _ ↦ Commute.all _ _).toRingHom
      @Module.Flat D Q.Ring _ _ φ_DB.toAlgebra.toModule)
    {c : ℕ} (v₀ : Fin c → Q₀.Ring) (hv₀ : ∀ j, v₀ j ∈ Q₀.ker)
    (v : Fin c → Q.Ring) (hfv₀ : ∀ j, f₀.toRingHom (v₀ j) = v j)
    (hQ_ker : Ideal.span (Set.range v) = Q.ker) :
    Function.Bijective ((f₀.mapKer halg).liftBaseChange Q.Ring) := by
  let B₀ := Q₀.Ring
  let B := Q.Ring
  refine ⟨?_, ?_⟩
  · let _ : Algebra R₀ B := ((algebraMap R B).comp (algebraMap R₀ R)).toAlgebra
    let D := R ⊗[R₀] B₀
    have : IsScalarTower R₀ B₀ D := .of_algebraMap_eq fun r₀ ↦
      Algebra.TensorProduct.tmul_one_eq_one_tmul r₀
    have : Algebra.IsPushout R₀ R B₀ D := Algebra.IsPushout.symm inferInstance
    let φ_DB : D →+* B :=
      (Algebra.TensorProduct.lift (R := R₀) (S := R₀) (A := R) (B := B₀) (C := B)
        { toRingHom := algebraMap R B, commutes' := fun _ ↦ rfl }
        ⟨f₀.toRingHom, f₀.toRingHom_algebraMap⟩
        fun _ _ ↦ Commute.all _ _).toRingHom
    let _ : Algebra D B := φ_DB.toAlgebra
    have : IsScalarTower B₀ D B := .of_algebraMap_eq fun b₀ ↦ by
      change algebraMap B₀ B b₀ = φ_DB (1 ⊗ₜ[R₀] b₀)
      have h1 : φ_DB (1 ⊗ₜ[R₀] b₀) = algebraMap R B 1 * f₀.toRingHom b₀ :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      rw [halg, h1, map_one, one_mul]
    have : Module.Flat D B := hflat_DB
    have hex_Q₀ : Function.Exact (Q₀.ker.subtype.restrictScalars R₀)
        ((Algebra.ofId B₀ T₀).toLinearMap.restrictScalars R₀) := by
      rw [LinearMap.exact_iff]
      ext b₀
      simp only [LinearMap.mem_ker, LinearMap.coe_restrictScalars, AlgHom.toLinearMap_apply,
        LinearMap.mem_range, Submodule.coe_subtype, Subtype.exists, exists_prop, exists_eq_right]
      rfl
    have hinj_R : Function.Injective ((Q₀.ker.subtype.restrictScalars R₀).lTensor R) :=
      LinearMap.lTensor_injective_of_exact_of_flat
        ((Algebra.ofId B₀ T₀).toLinearMap.restrictScalars R₀) Q₀.algebraMap_surjective
        (Q₀.ker.subtype.restrictScalars R₀) Q₀.ker.injective_subtype hex_Q₀ R
    let u_M (M : Type _) [AddCommGroup M] [Module R₀ M] [Module B₀ M] [IsScalarTower R₀ B₀ M] :
        D ⊗[B₀] M ≃ₗ[R] R ⊗[R₀] M :=
      Algebra.IsPushout.cancelBaseChange R₀ R B₀ D M
    have hinj_D : Function.Injective (Q₀.ker.subtype.baseChange D) := by
      have hu (M : Type _) [AddCommGroup M] [Module R₀ M] [Module B₀ M] [IsScalarTower R₀ B₀ M]
          (r : R) (b₀ : B₀) (m : M) : u_M M ((r ⊗ₜ[R₀] b₀) ⊗ₜ[B₀] m) = r ⊗ₜ[R₀] (b₀ • m) := by
        have hsmul : b₀ • (r • (1 : D)) = r ⊗ₜ[R₀] b₀ := by
          rw [Algebra.smul_def, Algebra.smul_def, mul_one]
          change ((1 : R) ⊗ₜ[R₀] b₀) * (r ⊗ₜ[R₀] (1 : B₀)) = r ⊗ₜ[R₀] b₀
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
        have hlin : (r • (1 : D)) ⊗ₜ[B₀] (b₀ • m) = r • ((1 : D) ⊗ₜ[B₀] (b₀ • m)) :=
          smul_tmul' r (1 : D) (b₀ • m)
        rw [← hsmul, smul_tmul, hlin, map_smul, Algebra.IsPushout.cancelBaseChange_tmul, smul_tmul']
        simp
      have hsq_D : ∀ z, u_M B₀ (Q₀.ker.subtype.baseChange D z) =
          (Q₀.ker.subtype.restrictScalars R₀).lTensor R (u_M Q₀.ker z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
        | tmul d k =>
          induction d using TensorProduct.inductionOn with
          | add x y hx hy => simp only [add_tmul, map_add] at hx hy ⊢; rw [hx, hy]
          | tmul r b₀ =>
            rw [LinearMap.baseChange_tmul, Submodule.coe_subtype,
              hu B₀ r b₀ (k : B₀), hu Q₀.ker r b₀ k]
            rfl
      intro x y hxy
      exact (u_M Q₀.ker).injective (hinj_R (by rw [← hsq_D, ← hsq_D, hxy]))
    have hinj_DB : Function.Injective ((Q₀.ker.subtype.baseChange D).lTensor B) :=
      Module.Flat.lTensor_preserves_injective_linearMap _ hinj_D
    let c_ker := TensorProduct.AlgebraTensorModule.cancelBaseChange B₀ D B B Q₀.ker
    let c_B₀ := TensorProduct.AlgebraTensorModule.cancelBaseChange B₀ D B B B₀
    have hinj_B : Function.Injective (Q₀.ker.subtype.baseChange B) := by
      have hsq_B : ∀ z, Q₀.ker.subtype.baseChange B (c_ker z) =
          c_B₀ ((Q₀.ker.subtype.baseChange D).baseChange B z) := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
        | tmul b w =>
          induction w using TensorProduct.inductionOn with
          | add x y hx hy => simp only [tmul_add, map_add] at hx hy ⊢; rw [hx, hy]
          | tmul d k => rfl
      intro x y hxy
      obtain ⟨x', rfl⟩ := c_ker.surjective x
      obtain ⟨y', rfl⟩ := c_ker.surjective y
      rw [hsq_B, hsq_B] at hxy
      exact congrArg c_ker (hinj_DB (c_B₀.injective hxy))
    have hsub_comp : ∀ z, TensorProduct.AlgebraTensorModule.rid B₀ B B
        (Q₀.ker.subtype.baseChange B z) =
        Q.ker.subtype ((f₀.mapKer halg).liftBaseChange Q.Ring z) := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]
      | tmul b k =>
        rw [LinearMap.baseChange_tmul, TensorProduct.AlgebraTensorModule.rid_tmul,
          LinearMap.liftBaseChange_tmul, Submodule.coe_subtype, Submodule.coe_subtype,
          SetLike.val_smul, smul_eq_mul, Hom.mapKer_apply_coe,
          Algebra.smul_def, mul_comm, halg]
    intro x y hxy
    refine hinj_B ((TensorProduct.AlgebraTensorModule.rid B₀ B B).injective ?_)
    rw [hsub_comp, hsub_comp, hxy]
  · rw [← LinearMap.range_eq_top, _root_.eq_top_iff]
    intro y _
    have hy : y.1 ∈ Ideal.span (Set.range v) := by rw [hQ_ker]; exact y.2
    obtain ⟨w, hw⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp hy
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)] at hw
    refine ⟨∑ j : Fin c, w j • ((1 : B) ⊗ₜ[B₀] ⟨v₀ j, hv₀ j⟩), Subtype.ext ?_⟩
    rw [map_sum, Submodule.coe_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hw
    rw [map_smul, LinearMap.liftBaseChange_tmul, one_smul, SetLike.val_smul, smul_eq_mul,
      Hom.mapKer_apply_coe, hfv₀]

/-- Along an extension morphism `f₀ : Q₀ → Q` inducing a bijection
`Q.Ring ⊗[Q₀.Ring] Q₀.ker ≃ Q.ker`, bijectivity of the relation linear combination map transfers
from `Q₀` to `Q`. -/
theorem bijective_cotangent_of_extension_hom
    {R₀ T₀ R T : Type*} [CommRing R₀] [CommRing T₀] [Algebra R₀ T₀]
    [CommRing R] [CommRing T] [Algebra R T] [Algebra R₀ R] [Algebra T₀ T]
    [Algebra R₀ T] [IsScalarTower R₀ R T]
    {Q₀ : Extension R₀ T₀} {Q : Extension R T}
    (f₀ : Q₀.Hom Q) [Algebra Q₀.Ring Q.Ring]
    (halg : algebraMap Q₀.Ring Q.Ring = f₀.toRingHom)
    (H_ker₀ : Function.Bijective ((f₀.mapKer halg).liftBaseChange Q.Ring))
    {c : ℕ} (v₀ : Fin c → Q₀.Ring) (hv₀ : ∀ j, v₀ j ∈ Q₀.ker)
    (v : Fin c → Q.Ring) (hv : ∀ j, v j ∈ Q.ker)
    (hfv₀ : ∀ j, f₀.toRingHom (v₀ j) = v j)
    (hbij₀ : Function.Bijective
      (Fintype.linearCombination T₀ fun j ↦
        Cotangent.mk (P := Q₀) ⟨v₀ j, hv₀ j⟩)) :
    Function.Bijective
      (Fintype.linearCombination T fun j ↦
        Cotangent.mk (P := Q) ⟨v j, hv j⟩) := by
  have hcomm₀ := liftBaseChange_cotangentMap_comp_linearCombination f₀ v₀ hv₀ v hv hfv₀
  have hbij_cot₀ := bijective_liftBaseChange_cotangentMap f₀ halg H_ker₀
  let e_dom₀ := ((Pi.basisFun T₀ (Fin c)).baseChange T).equivFun
  let Φ₀ := Fintype.linearCombination T₀ fun j ↦
    Cotangent.mk (P := Q₀) ⟨v₀ j, hv₀ j⟩
  have hΦ₀_bc : Function.Bijective (Φ₀.baseChange T) :=
    ((LinearEquiv.ofBijective Φ₀ hbij₀).baseChange T₀ T _ _).bijective
  let Φ_Q := Fintype.linearCombination T fun j ↦
    Cotangent.mk (P := Q) ⟨v j, hv j⟩
  have hcomp₀ : Function.Bijective (Φ_Q ∘ₗ e_dom₀.toLinearMap) := by
    rw [← hcomm₀, LinearMap.coe_comp]
    exact hbij_cot₀.comp hΦ₀_bc
  refine ⟨fun x y hxy ↦ e_dom₀.symm.injective ?_, fun z ↦ ?_⟩
  · refine hcomp₀.1 ?_
    change Φ_Q (e_dom₀ (e_dom₀.symm x)) = Φ_Q (e_dom₀ (e_dom₀.symm y))
    rw [e_dom₀.apply_symm_apply, e_dom₀.apply_symm_apply]
    exact hxy
  · obtain ⟨x, rfl⟩ := hcomp₀.2 z
    exact ⟨e_dom₀ x, rfl⟩

end Algebra.Extension
