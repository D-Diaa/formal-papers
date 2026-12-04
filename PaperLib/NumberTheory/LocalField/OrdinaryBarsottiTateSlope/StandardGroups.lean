module

public import PaperLib.NumberTheory.LocalField.OrdinaryBarsottiTateSlope.InductiveSystem
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.CartierDuality.Constant
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Exact
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Basic

/-!
# Standard Barsotti-Tate Groups: Constant Etale and Multiplicative Families

This module constructs the two fundamental families of ordinary Barsotti-Tate (`p`-divisible)
groups over an arbitrary commutative ring `R`, together with their level-wise Cartier duality
identifications and full naturality with respect to transition inclusions and projections.

## Main definitions

- `PaperLib.BarsottiTate.constantEtaleBT R p r`: the constant étale Barsotti-Tate group
  `(ℚ_p / ℤ_p)^r` of height `r`, with level `n` equal to `(ℤ / p^n ℤ)_R^r`.
- `PaperLib.BarsottiTate.multiplicativeBT R p d`: the multiplicative Barsotti-Tate group
  `μ_{p^∞}^d` of height `d`, with level `n` equal to `μ_{p^n}^d = D((ℤ / p^n ℤ)^d)`.
- `PaperLib.BarsottiTate.multiplicativeLevelCartierDualIso`,
  `PaperLib.BarsottiTate.constantEtaleLevelCartierDualIso`: canonical level-`n` Cartier duality
  isomorphisms `((μ_{p^∞}^d)[p^n])^D ≅ (ℚ_p / ℤ_p)^d[p^n]` and
  `((ℚ_p / ℤ_p)^d[p^n])^D ≅ (μ_{p^∞}^d)[p^n]`.

## Main results

- `PaperLib.BarsottiTate.etale_constantEtaleBT_level`: every level of `(ℚ_p / ℤ_p)^r` is étale.
- `PaperLib.BarsottiTate.multiplicativeLevelCartierDualIso_naturality_proj`,
  `PaperLib.BarsottiTate.multiplicativeLevelCartierDualIso_naturality_inclAdd`,
  `PaperLib.BarsottiTate.constantEtaleLevelCartierDualIso_naturality_proj`,
  `PaperLib.BarsottiTate.constantEtaleLevelCartierDualIso_naturality_inclAdd`: naturality of the
  level-wise Cartier duality isomorphisms with respect to projections and transition inclusions.

## References

- J. Tate (1967), *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966),
  Springer, 158-183.
- M. Demazure (1972), *Lectures on p-Divisible Groups*, Lecture Notes in Math. 302, Springer.

All declarations in this module are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.FiniteLocallyFreeCommAffineGroupSchemeCat

universe u

public section

namespace PaperLib.BarsottiTate

section HopfBridge

private noncomputable abbrev flfEquiv (R : Type u) [CommRing R] :=
  finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat R

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private noncomputable abbrev flfCompιIso (R : Type u) [CommRing R] :=
  functorCompιIso R

variable {R : Type u} [CommRing R]

open scoped CategoryTheory.MonObj in
private lemma hopfSpec_map_unit_comp_counit (H K : _root_.CommHopfAlgCat.{u} R) :
    (hopfSpec (CommRingCat.of R)).map
        (_root_.CommHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))).op =
      (0 : (hopfSpec (CommRingCat.of R)).obj (op K) ⟶
        (hopfSpec (CommRingCat.of R)).obj (op H)) := by
  ext : 1
  apply Over.OverMorphism.ext
  let f : H →ₐ[R] K :=
    ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H)).toAlgHom
  have hL : ((hopfSpec (CommRingCat.of R)).map
      (_root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))).op).hom.hom.left =
      eqToHom (hopfSpec_obj_X_left R K) ≫
        Spec.map (CommRingCat.ofHom f.toRingHom) ≫
        eqToHom (hopfSpec_obj_X_left R H).symm := by
    apply (conj_eqToHom_iff_heq _ _ (hopfSpec_obj_X_left R K) (hopfSpec_obj_X_left R H)).2
    exact heq_of_eq (algSpec_map_left_ofAlgHom R f)
  have h0 : ((0 : (hopfSpec (CommRingCat.of R)).obj (op K) ⟶
      (hopfSpec (CommRingCat.of R)).obj (op H)).hom.hom).left =
      ((hopfSpec (CommRingCat.of R)).obj (op K)).X.hom ≫
        η[((hopfSpec (CommRingCat.of R)).obj (op H)).X].left := rfl
  rw [hL, h0, hopfSpec_obj_X_hom R K, hopfSpec_obj_one_left R H, Category.assoc,
    ← Spec.map_comp_assoc]
  rfl

private lemma flfEquiv_map_unit_comp_counit
    (H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R) :
    (flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))).op =
      zeroHom ((flfEquiv R).functor.obj (op K)) ((flfEquiv R).functor.obj (op H)) := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  have hzeroR : (forgetToGrp R).map
      (zeroHom ((flfEquiv R).functor.obj (op K)) ((flfEquiv R).functor.obj (op H))) = 0 :=
    forgetToGrp_map_zeroHom _ _
  rw [hzeroR]
  let α := flfCompιIso R
  let u : H ⟶ K := FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
    ((Bialgebra.unitBialgHom R K).comp (Bialgebra.counitBialgHom R H))
  have hnat : (forgetToGrp R).map ((flfEquiv R).functor.map u.op) ≫ α.hom.app (op H) =
      α.hom.app (op K) ≫ (hopfSpec (CommRingCat.of R)).map u.hom.op :=
    α.hom.naturality u.op
  have hzero : (hopfSpec (CommRingCat.of R)).map u.hom.op = 0 :=
    hopfSpec_map_unit_comp_counit H.obj K.obj
  rw [hzero, comp_zero] at hnat
  exact (cancel_mono (α.hom.app (op H))).mp (by rw [hnat, zero_comp])

private lemma morphismProperty_flfEquiv_map (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : H ⟶ K)
    (hf : P (Spec.map (CommRingCat.ofHom f.hom.hom.toAlgHom.toRingHom))) :
    P ((forgetToGrp R).map ((flfEquiv R).functor.map f.op)).hom.hom.left := by
  let α := flfCompιIso R
  have hnat : ((forgetToGrp R).map ((flfEquiv R).functor.map f.op)).hom.hom.left ≫
      (α.hom.app (op H)).hom.hom.left =
      (α.hom.app (op K)).hom.hom.left ≫
      ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom.left :=
    congrArg (fun m ↦ m.hom.hom.left) (α.hom.naturality f.op)
  have hspec : ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom.left =
      Spec.map (CommRingCat.ofHom f.hom.hom.toAlgHom.toRingHom) :=
    algSpec_map_left_ofAlgHom R f.hom.hom.toAlgHom
  have hK : IsIso (α.hom.app (op K)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (op K))
  have hH : IsIso (α.hom.app (op H)).hom.hom.left :=
    Functor.map_isIso (Grp.forget _ ⋙ Over.forget _) (α.hom.app (op H))
  have h1 : P (((forgetToGrp R).map ((flfEquiv R).functor.map f.op)).hom.hom.left ≫
      (α.hom.app (op H)).hom.hom.left) := by
    rw [hnat, hspec]
    exact (P.cancel_left_of_respectsIso _ _).mpr hf
  exact (P.cancel_right_of_respectsIso _ (α.hom.app (op H)).hom.hom.left).mp h1

private theorem isShortExact_flfEquiv_map
    {HQ HG HK : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R}
    {p : HQ ⟶ HG} {i : HG ⟶ HK} (h : CommHopfAlgCat.IsShortExact p.hom i.hom) :
    IsShortExact ((flfEquiv R).functor.map i.op) ((flfEquiv R).functor.map p.op) := by
  have hcomp_hopf : p ≫ i = FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      ((Bialgebra.unitBialgHom R HK).comp (Bialgebra.counitBialgHom R HQ)) := by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    exact congrArg (fun m : HQ.obj ⟶ HK.obj ↦ m.hom) h.comp_eq_unit_comp_counit
  have hcomp : (flfEquiv R).functor.map i.op ≫ (flfEquiv R).functor.map p.op =
      zeroHom ((flfEquiv R).functor.obj (op HK)) ((flfEquiv R).functor.obj (op HQ)) := by
    rw [← (flfEquiv R).functor.map_comp, ← op_comp, hcomp_hopf]
    exact flfEquiv_map_unit_comp_counit HQ HK
  have hff_spec := (flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom p.hom.hom.toAlgHom.toRingHom)).mpr h.faithfullyFlat
  refine ⟨hcomp,
    morphismProperty_flfEquiv_map (@IsClosedImmersion) i
      (IsClosedImmersion.spec_of_surjective _ h.surjective),
    morphismProperty_flfEquiv_map (@Flat) p hff_spec.1,
    morphismProperty_flfEquiv_map (@Surjective) p hff_spec.2, ?_⟩
  intro W u hu
  let HW : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R := ((flfEquiv R).inverse.obj W).unop
  let eW : (flfEquiv R).functor.obj (op HW) ≅ W := (flfEquiv R).counitIso.app W
  let u' : (flfEquiv R).functor.obj (op HW) ⟶ (flfEquiv R).functor.obj (op HG) := eW.hom ≫ u
  let uHopf : HG ⟶ HW := ((flfEquiv R).functor.preimage u').unop
  have huHopf : (flfEquiv R).functor.map uHopf.op = u' := by simp [uHopf]
  have hpu_zero : (flfEquiv R).functor.map (p ≫ uHopf).op =
      (flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          ((Bialgebra.unitBialgHom R HW).comp (Bialgebra.counitBialgHom R HQ))).op := by
    rw [op_comp, Functor.map_comp, huHopf, flfEquiv_map_unit_comp_counit, Category.assoc, hu,
      comp_zeroHom]
  have hpu_eq : p.hom ≫ uHopf.hom =
      _root_.CommHopfAlgCat.ofHom
        ((Bialgebra.unitBialgHom R HW).comp (Bialgebra.counitBialgHom R HQ)) := by
    have h1 := Quiver.Hom.op_inj ((flfEquiv R).functor.map_injective hpu_zero)
    exact congrArg (forget₂ (FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
      (_root_.CommHopfAlgCat.{u} R)).map h1
  have hker_le : (CommHopfAlgCat.kernelHopfIdeal p.hom).toIdeal ≤
      RingHom.ker uHopf.hom.hom.toAlgHom.toRingHom :=
    (CommHopfAlgCat.comp_eq_unit_comp_counit_iff p.hom uHopf.hom).mp hpu_eq
  let lQuot : CommHopfAlgCat.quotient HG.obj (CommHopfAlgCat.kernelHopfIdeal p.hom) ⟶ HW.obj :=
    CommHopfAlgCat.liftQuotient (CommHopfAlgCat.kernelHopfIdeal p.hom) uHopf.hom hker_le
  let lHopf : HK ⟶ HW := ObjectProperty.homMk (h.kernelIso.inv ≫ lQuot)
  have hil : i ≫ lHopf = uHopf := by
    apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
    have h1 : i.hom ≫ (h.kernelIso.inv ≫ lQuot) = uHopf.hom := by
      rw [← Category.assoc, h.comp_kernelIso_inv]
      exact CommHopfAlgCat.mkQuotient_comp_liftQuotient _ _ _
    exact congrArg (fun m : HG.obj ⟶ HW.obj ↦ m.hom) h1
  let l : W ⟶ (flfEquiv R).functor.obj (op HK) := eW.inv ≫ (flfEquiv R).functor.map lHopf.op
  have hl : l ≫ (flfEquiv R).functor.map i.op = u := by
    rw [show l ≫ (flfEquiv R).functor.map i.op =
      eW.inv ≫ ((flfEquiv R).functor.map lHopf.op ≫ (flfEquiv R).functor.map i.op) by
      rw [Category.assoc], ← (flfEquiv R).functor.map_comp, ← op_comp, hil, huHopf]
    simp [u']
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  have hmono_i : Mono ((flfEquiv R).functor.map i.op) := by
    have : Epi i := ⟨fun {Z} f₁ f₂ hf ↦ by
      apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
      ext x
      obtain ⟨y, rfl⟩ := h.surjective x
      exact congrArg (fun m : HG ⟶ Z ↦ m.hom.hom y) hf⟩
    have : Mono i.op := inferInstance
    exact (flfEquiv R).functor.map_mono i.op
  exact (cancel_mono ((flfEquiv R).functor.map i.op)).mp (hl'.trans hl.symm)

open scoped CategoryTheory.Obj CategoryTheory.MonObj in
private lemma hopfSpec_nsmul_eq_convPow (H : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R)
    (k : ℕ) (f : H ⟶ H)
    (hf : WithConv.toConv f.hom.hom.toAlgHom = (WithConv.toConv (AlgHom.id R H)) ^ k) :
    (flfEquiv R).functor.map f.op = mulBy ((flfEquiv R).functor.obj (op H)) k := by
  apply toCommGrp_map_injective
  ext : 1
  rw [toCommGrp_map_mulBy, CommGrp.nsmul_hom_hom_hom, toCommGrp_map_hom_hom_hom]
  let α := flfCompιIso R
  let αH := (α.hom.app (op H)).hom.hom
  have hmono : Mono αH := Functor.map_mono (Grp.forget _) (α.hom.app (op H))
  apply (cancel_mono αH).mp
  have hnat : ((forgetToGrp R).map ((flfEquiv R).functor.map f.op)).hom.hom ≫ αH =
      αH ≫ ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom :=
    congrArg (fun m ↦ m.hom.hom) (α.hom.naturality f.op)
  rw [hnat]
  have hmon : CategoryTheory.IsMonHom αH := (α.hom.app (op H)).hom.isMonHom_hom
  let idL : ((forgetToGrp R).obj ((flfEquiv R).functor.obj (op H))).X ⟶
      ((forgetToGrp R).obj ((flfEquiv R).functor.obj (op H))).X := 𝟙 _
  let idR : ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X ⟶
      ((hopfSpec (CommRingCat.of R)).obj (op H.obj)).X := 𝟙 _
  have hpow : ∀ n : ℕ, (idL ^ n) ≫ αH = αH ≫ (idR ^ n) := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, MonObj.one_comp, MonObj.comp_one]
    | succ n ih =>
      calc (idL ^ (n + 1)) ≫ αH = (idL ^ n * idL) ≫ αH := by rw [pow_succ]
        _ = ((idL ^ n) ≫ αH) * (idL ≫ αH) := MonObj.mul_comp _ _ _
        _ = (αH ≫ idR ^ n) * (αH ≫ idR) := by
          rw [ih, show idL ≫ αH = αH from Category.id_comp αH,
            show αH ≫ idR = αH from Category.comp_id αH]
        _ = αH ≫ (idR ^ n * idR) := (MonObj.comp_mul _ _ _).symm
        _ = αH ≫ idR ^ (n + 1) := by rw [← pow_succ]
  change αH ≫ ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom = (idL ^ k) ≫ αH
  rw [hpow k]
  congr 1
  have hspec_f : ((hopfSpec (CommRingCat.of R)).map f.hom.op).hom.hom =
      AlgebraicGeometry.Spec.mapMulEquiv (WithConv.toConv f.hom.hom.toAlgHom) := by
    apply Over.OverMorphism.ext
    rw [CommHopfAlgCat.mapMulEquiv_left]
    exact algSpec_map_left_ofAlgHom R f.hom.hom.toAlgHom
  have hspec_id : idR = AlgebraicGeometry.Spec.mapMulEquiv (WithConv.toConv (AlgHom.id R H)) := by
    apply Over.OverMorphism.ext
    rw [CommHopfAlgCat.mapMulEquiv_left]
    change 𝟙 (Spec (CommRingCat.of H.obj)) = Spec.map (𝟙 (CommRingCat.of H.obj))
    simp
  rw [hspec_f, hspec_id, hf, map_pow]
  rfl

end HopfBridge

section PowerGroups

private abbrev pPowerGroup (p r n : ℕ) : Type u :=
  ULift.{u} (Multiplicative (Fin r → ZMod (p ^ n)))

local instance instNeZeroPowPrime (p : ℕ) [Fact p.Prime] (n : ℕ) : NeZero (p ^ n) :=
  ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩

private lemma fintype_card_pPowerGroup (p : ℕ) [Fact p.Prime] (r n : ℕ) :
    Fintype.card (pPowerGroup.{u} p r n) = p ^ (n * r) := by
  rw [Fintype.card_ulift, Fintype.card_congr Multiplicative.toAdd,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]

private noncomputable abbrev pPowerFGCommGrp (p : ℕ) [Fact p.Prime] (r n : ℕ) :
    FGCommGrpCat.{u} :=
  have : Group.FG (pPowerGroup.{u} p r n) := Monoid.fg_of_finite
  FGCommGrpCat.of (pPowerGroup.{u} p r n)

private lemma pPowerFGCommGrp_eqToHom_apply (p : ℕ) [Fact p.Prime] (r : ℕ) {a b : ℕ}
    (h : a = b) (x : pPowerGroup.{u} p r a) (i : Fin r) :
    Multiplicative.toAdd
        (((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) h)).hom.hom x).down) i =
      (eqToHom (congrArg (fun k ↦ ZMod (p ^ k)) h)) (Multiplicative.toAdd x.down i) := by
  cases h; rfl

private lemma pPowerFGCommGrp_eqToHom_injective (p : ℕ) [Fact p.Prime] (r : ℕ) {a b : ℕ}
    (h : a = b) :
    Function.Injective (eqToHom (congrArg (pPowerFGCommGrp.{u} p r) h)).hom.hom := by
  cases h; exact Function.injective_id

private lemma pPowerFGCommGrp_eqToHom_comp_apply (p : ℕ) [Fact p.Prime] (r : ℕ) {a b : ℕ}
    (h₁ : a = b) (h₂ : b = a) (x : pPowerGroup.{u} p r a) :
    (eqToHom (congrArg (pPowerFGCommGrp.{u} p r) h₂)).hom.hom
      ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) h₁)).hom.hom x) = x := by
  cases h₁; rfl

private lemma zmod_eqToHom_natCast (p : ℕ) {a b : ℕ} (h : a = b) (k : ℕ) :
    (eqToHom (congrArg (fun n ↦ ZMod (p ^ n)) h)) (k : ZMod (p ^ a)) = (k : ZMod (p ^ b)) := by
  cases h; rfl

private def zmodEmbedAdd (p n m : ℕ) : ZMod (p ^ n) →+ ZMod (p ^ (n + m)) :=
  ZMod.lift (p ^ n)
    ⟨(AddMonoidHom.mulLeft (p ^ m : ZMod (p ^ (n + m)))).comp (Int.castAddHom (ZMod (p ^ (n + m)))),
      by
        rw [AddMonoidHom.comp_apply]
        change (p ^ m : ZMod (p ^ (n + m))) * ((p ^ n : ℤ) : ZMod (p ^ (n + m))) = 0
        rw [Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
          ← pow_add, Nat.add_comm m n, ZMod.natCast_self]⟩

private lemma zmodEmbedAdd_natCast (p n m k : ℕ) :
    zmodEmbedAdd p n m (k : ZMod (p ^ n)) = ((p ^ m * k : ℕ) : ZMod (p ^ (n + m))) := by
  have h1 : (k : ZMod (p ^ n)) = ((k : ℤ) : ZMod (p ^ n)) := by simp
  rw [h1, zmodEmbedAdd, ZMod.lift_coe, AddMonoidHom.comp_apply]
  change (p ^ m : ZMod (p ^ (n + m))) * ((k : ℤ) : ZMod (p ^ (n + m))) = _
  rw [Int.cast_natCast, ← Nat.cast_pow, ← Nat.cast_mul]

private lemma zmodEmbedAdd_injective (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    Function.Injective (zmodEmbedAdd p n m) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hval : ((x.val : ℕ) : ZMod (p ^ n)) = x := ZMod.natCast_zmod_val x
  rw [← hval, zmodEmbedAdd_natCast] at hx
  have hdvd : p ^ (n + m) ∣ p ^ m * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hx
  rw [Nat.add_comm, pow_add] at hdvd
  have hpn : p ^ n ∣ x.val :=
    Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : p.Prime).pos m) hdvd
  rw [← hval]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hpn

private def zmodRedAdd (p n m : ℕ) : ZMod (p ^ (n + m)) →+ ZMod (p ^ m) :=
  (ZMod.castHom (pow_dvd_pow p (Nat.le_add_left m n)) (ZMod (p ^ m))).toAddMonoidHom

private lemma zmodRedAdd_natCast (p n m k : ℕ) :
    zmodRedAdd p n m (k : ZMod (p ^ (n + m))) = (k : ZMod (p ^ m)) := by
  simp [zmodRedAdd]

private lemma zmodRedAdd_surjective (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    Function.Surjective (zmodRedAdd p n m) := fun y ↦
  ⟨(y.val : ZMod (p ^ (n + m))), by rw [zmodRedAdd_natCast, ZMod.natCast_zmod_val]⟩

private lemma zmodEmbedAdd_range_eq_ker (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    (zmodEmbedAdd p n m).range = (zmodRedAdd p n m).ker := by
  ext y
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← ZMod.natCast_zmod_val x, zmodEmbedAdd_natCast, zmodRedAdd_natCast, Nat.cast_mul,
      ZMod.natCast_self, zero_mul]
  · intro hy
    have hval : ((y.val : ℕ) : ZMod (p ^ (n + m))) = y := ZMod.natCast_zmod_val y
    rw [← hval, zmodRedAdd_natCast] at hy
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff y.val (p ^ m)).mp hy
    refine ⟨(q : ZMod (p ^ n)), ?_⟩
    rw [zmodEmbedAdd_natCast, ← hq, hval]

private noncomputable def pPowerEmbed (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    pPowerFGCommGrp.{u} p r n ⟶ pPowerFGCommGrp.{u} p r (n + m) :=
  FGCommGrpCat.ofHom
    { toFun := fun x ↦ ULift.up (Multiplicative.ofAdd fun i ↦
        zmodEmbedAdd p n m (Multiplicative.toAdd x.down i))
      map_one' := by
        apply ULift.ext; change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
        congr 1; ext i; exact map_zero _
      map_mul' := fun x y ↦ by
        apply ULift.ext
        change Multiplicative.ofAdd _ =
          Multiplicative.ofAdd ((fun i ↦ zmodEmbedAdd p n m (Multiplicative.toAdd x.down i)) +
            fun i ↦ zmodEmbedAdd p n m (Multiplicative.toAdd y.down i))
        congr 1; ext i; exact map_add _ _ _ }

private noncomputable def pPowerRed (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    pPowerFGCommGrp.{u} p r (n + m) ⟶ pPowerFGCommGrp.{u} p r m :=
  FGCommGrpCat.ofHom
    { toFun := fun x ↦ ULift.up (Multiplicative.ofAdd fun i ↦
        zmodRedAdd p n m (Multiplicative.toAdd x.down i))
      map_one' := by
        apply ULift.ext; change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
        congr 1; ext i; exact map_zero _
      map_mul' := fun x y ↦ by
        apply ULift.ext
        change Multiplicative.ofAdd _ =
          Multiplicative.ofAdd ((fun i ↦ zmodRedAdd p n m (Multiplicative.toAdd x.down i)) +
            fun i ↦ zmodRedAdd p n m (Multiplicative.toAdd y.down i))
        congr 1; ext i; exact map_add _ _ _ }

private noncomputable def pPowerRedLeft (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    pPowerFGCommGrp.{u} p r (n + m) ⟶ pPowerFGCommGrp.{u} p r n :=
  eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm n m)) ≫ pPowerRed p r m n

private noncomputable def pPowerEmbedRight (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    pPowerFGCommGrp.{u} p r m ⟶ pPowerFGCommGrp.{u} p r (n + m) :=
  pPowerEmbed p r m n ≫ eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm m n))

private lemma pPowerEmbed_injective (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    Function.Injective (pPowerEmbed.{u} p r n m).hom.hom := by
  intro x y hxy
  apply ULift.ext; apply Multiplicative.toAdd.injective; ext i
  apply zmodEmbedAdd_injective p n m
  exact congrArg (fun z : pPowerGroup.{u} p r (n + m) ↦ Multiplicative.toAdd z.down i) hxy

private lemma pPowerRed_surjective (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    Function.Surjective (pPowerRed.{u} p r n m).hom.hom := by
  intro y
  choose f hf using fun i ↦ zmodRedAdd_surjective p n m (Multiplicative.toAdd y.down i)
  refine ⟨ULift.up (Multiplicative.ofAdd f), ?_⟩
  apply ULift.ext; apply Multiplicative.toAdd.injective; ext i; exact hf i

private lemma pPowerEmbed_range_eq_ker (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    (pPowerEmbed.{u} p r n m).hom.hom.range = (pPowerRed.{u} p r n m).hom.hom.ker := by
  ext y
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    apply ULift.ext; apply Multiplicative.toAdd.injective; ext i
    have hmem : zmodEmbedAdd p n m (Multiplicative.toAdd x.down i) ∈ (zmodRedAdd p n m).ker := by
      rw [← zmodEmbedAdd_range_eq_ker]; exact ⟨_, rfl⟩
    exact hmem
  · intro hy
    have hmem : ∀ i, Multiplicative.toAdd y.down i ∈ (zmodEmbedAdd p n m).range := fun i ↦ by
      rw [zmodEmbedAdd_range_eq_ker]
      exact congrArg (fun z : pPowerGroup.{u} p r m ↦ Multiplicative.toAdd z.down i) hy
    choose f hf using hmem
    refine ⟨ULift.up (Multiplicative.ofAdd f), ?_⟩
    apply ULift.ext; apply Multiplicative.toAdd.injective; ext i; exact hf i

private lemma pPowerEmbedRight_injective (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    Function.Injective (pPowerEmbedRight.{u} p r n m).hom.hom := fun _ _ hxy ↦
  pPowerEmbed_injective p r m n (pPowerFGCommGrp_eqToHom_injective p r (Nat.add_comm m n) hxy)

private lemma pPowerRedLeft_surjective (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    Function.Surjective (pPowerRedLeft.{u} p r n m).hom.hom := by
  intro y
  obtain ⟨x, hx⟩ := pPowerRed_surjective.{u} p r m n y
  refine ⟨(eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm m n))).hom.hom x, ?_⟩
  change (pPowerRed.{u} p r m n).hom.hom
    ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm n m))).hom.hom
      ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm m n))).hom.hom x)) = y
  rw [pPowerFGCommGrp_eqToHom_comp_apply p r (Nat.add_comm m n) (Nat.add_comm n m) x, hx]

private lemma pPowerEmbedRight_range_eq_ker (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    (pPowerEmbedRight.{u} p r n m).hom.hom.range = (pPowerRedLeft.{u} p r n m).hom.hom.ker := by
  ext y
  have h1 := pPowerEmbed_range_eq_ker.{u} p r m n
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    change (pPowerRed.{u} p r m n).hom.hom
      ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm n m))).hom.hom
        ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm m n))).hom.hom
          ((pPowerEmbed.{u} p r m n).hom.hom x))) = 1
    rw [pPowerFGCommGrp_eqToHom_comp_apply p r (Nat.add_comm m n) (Nat.add_comm n m)]
    have hmem : (pPowerEmbed.{u} p r m n).hom.hom x ∈ (pPowerRed.{u} p r m n).hom.hom.ker := by
      rw [← h1]; exact ⟨x, rfl⟩
    exact hmem
  · intro hy
    let y' := (eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm n m))).hom.hom y
    have hy' : y' ∈ (pPowerEmbed.{u} p r m n).hom.hom.range := by rw [h1]; exact hy
    rcases hy' with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change (eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm m n))).hom.hom
      ((pPowerEmbed.{u} p r m n).hom.hom x) = y
    rw [hx]
    exact pPowerFGCommGrp_eqToHom_comp_apply p r (Nat.add_comm n m) (Nat.add_comm m n) y

private lemma pPowerEmbed_zero (p : ℕ) [Fact p.Prime] (r n : ℕ) :
    pPowerEmbed.{u} p r n 0 = 𝟙 (pPowerFGCommGrp.{u} p r n) := by
  ext x i
  have hx := (ZMod.natCast_zmod_val (Multiplicative.toAdd x.down i)).symm
  change zmodEmbedAdd p n 0 (Multiplicative.toAdd x.down i) = Multiplicative.toAdd x.down i
  rw [hx, zmodEmbedAdd_natCast, pow_zero, one_mul]

private lemma pPowerEmbed_succ (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    pPowerEmbed.{u} p r n (m + 1) =
      pPowerEmbed.{u} p r n m ≫ pPowerEmbed.{u} p r (n + m) 1 := by
  ext x i
  have hx := (ZMod.natCast_zmod_val (Multiplicative.toAdd x.down i)).symm
  change zmodEmbedAdd p n (m + 1) (Multiplicative.toAdd x.down i) =
    zmodEmbedAdd p (n + m) 1 (zmodEmbedAdd p n m (Multiplicative.toAdd x.down i))
  rw [hx, zmodEmbedAdd_natCast, zmodEmbedAdd_natCast, zmodEmbedAdd_natCast,
    pow_one, pow_succ', mul_assoc]

private lemma pPowerRedLeft_apply_coord (p : ℕ) [Fact p.Prime] (r a b : ℕ)
    (z : pPowerGroup.{u} p r (a + b)) (i : Fin r) :
    Multiplicative.toAdd ((pPowerRedLeft.{u} p r a b).hom.hom z).down i =
      ((Multiplicative.toAdd z.down i).val : ZMod (p ^ a)) := by
  change zmodRedAdd p b a
    (Multiplicative.toAdd
      ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm a b))).hom.hom z).down i) = _
  rw [pPowerFGCommGrp_eqToHom_apply p r (Nat.add_comm a b) z i]
  conv_lhs => rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd z.down i)]
  rw [zmod_eqToHom_natCast p (Nat.add_comm a b), zmodRedAdd_natCast]

private lemma pPowerRedLeft_zero (p : ℕ) [Fact p.Prime] (r n : ℕ) :
    pPowerRedLeft.{u} p r n 0 = 𝟙 (pPowerFGCommGrp.{u} p r n) := by
  ext x i
  change Multiplicative.toAdd ((pPowerRedLeft.{u} p r n 0).hom.hom x).down i =
    Multiplicative.toAdd x.down i
  rw [pPowerRedLeft_apply_coord, ZMod.natCast_zmod_val]

private lemma pPowerRedLeft_succ (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    pPowerRedLeft.{u} p r n (m + 1) =
      pPowerRedLeft.{u} p r (n + m) 1 ≫ pPowerRedLeft.{u} p r n m := by
  ext x i
  change Multiplicative.toAdd ((pPowerRedLeft.{u} p r n (m + 1)).hom.hom x).down i =
    Multiplicative.toAdd ((pPowerRedLeft.{u} p r n m).hom.hom
      ((pPowerRedLeft.{u} p r (n + m) 1).hom.hom x)).down i
  rw [pPowerRedLeft_apply_coord, pPowerRedLeft_apply_coord, pPowerRedLeft_apply_coord]
  have hdvd : p ^ n ∣ p ^ (n + m) := pow_dvd_pow p (Nat.le_add_right n m)
  rw [ZMod.val_natCast, ← ZMod.natCast_mod ((Multiplicative.toAdd x.down i).val % p ^ (n + m)),
    Nat.mod_mod_of_dvd _ hdvd, ZMod.natCast_mod]

private lemma pPowerRed_comp_embedRight (p : ℕ) [Fact p.Prime] (r n m : ℕ) :
    pPowerRed.{u} p r n m ≫ pPowerEmbedRight.{u} p r n m =
      FGCommGrpCat.ofHom (powMonoidHom (p ^ n)) := by
  ext x i
  change Multiplicative.toAdd ((pPowerEmbedRight.{u} p r n m).hom.hom
    ((pPowerRed.{u} p r n m).hom.hom x)).down i =
    Multiplicative.toAdd ((x ^ (p ^ n)).down) i
  have hpow : Multiplicative.toAdd (x ^ (p ^ n)).down i =
      (p ^ n : ℕ) • Multiplicative.toAdd x.down i := by
    change Multiplicative.toAdd (x.down ^ (p ^ n)) i = _
    rw [toAdd_pow, Pi.smul_apply]
  rw [hpow]
  change Multiplicative.toAdd
    ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm m n))).hom.hom
      ((pPowerEmbed.{u} p r m n).hom.hom ((pPowerRed.{u} p r n m).hom.hom x))).down i = _
  rw [pPowerFGCommGrp_eqToHom_apply p r (Nat.add_comm m n)]
  change (eqToHom (congrArg (fun k ↦ ZMod (p ^ k)) (Nat.add_comm m n)))
    (zmodEmbedAdd p m n (zmodRedAdd p n m (Multiplicative.toAdd x.down i))) = _
  rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x.down i),
    zmodRedAdd_natCast, zmodEmbedAdd_natCast, zmod_eqToHom_natCast p (Nat.add_comm m n),
    nsmul_eq_mul, Nat.cast_mul]

end PowerGroups

section ConstantAndDiagonalizable

variable (R : Type u) [CommRing R]

private noncomputable def constGroupMap {G H : Type u} [CommGroup G] [Finite G]
    [CommGroup H] [Finite H] (f : G →* H) :
    ConstantGroup.finiteLocallyFreeGroupScheme R G ⟶
      ConstantGroup.finiteLocallyFreeGroupScheme R H :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G) ≫
      ConstantGroup.groupSchemeMap R f ≫
      eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R H).symm))

private noncomputable def diagGroupMap {G H : FGCommGrpCat.{u}} [Finite G] [Finite H]
    (f : G ⟶ H) :
    DiagonalizableGroup.finiteLocallyFreeGroupScheme R H ⟶
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R G :=
  ObjectProperty.homMk (ObjectProperty.homMk
    (eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R H) ≫
      DiagonalizableGroup.groupSchemeMap R f ≫
      eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm))

private lemma constGroupMap_id (G : Type u) [CommGroup G] [Finite G] :
    constGroupMap R (MonoidHom.id G) = 𝟙 (ConstantGroup.finiteLocallyFreeGroupScheme R G) := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  change eqToHom _ ≫ ConstantGroup.groupSchemeMap R (MonoidHom.id G) ≫ eqToHom _ = 𝟙 _
  rw [ConstantGroup.groupSchemeMap_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma constGroupMap_comp {G H K : Type u} [CommGroup G] [Finite G]
    [CommGroup H] [Finite H] [CommGroup K] [Finite K] (f : G →* H) (g : H →* K) :
    constGroupMap R (g.comp f) = constGroupMap R f ≫ constGroupMap R g := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  change eqToHom _ ≫ ConstantGroup.groupSchemeMap R (g.comp f) ≫ eqToHom _ =
    (eqToHom _ ≫ ConstantGroup.groupSchemeMap R f ≫ eqToHom _) ≫
      (eqToHom _ ≫ ConstantGroup.groupSchemeMap R g ≫ eqToHom _)
  rw [ConstantGroup.groupSchemeMap_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma diagGroupMap_id (G : FGCommGrpCat.{u}) [Finite G] :
    diagGroupMap R (𝟙 G) = 𝟙 (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G) := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  change eqToHom _ ≫ DiagonalizableGroup.groupSchemeMap R (𝟙 G) ≫ eqToHom _ = 𝟙 _
  rw [DiagonalizableGroup.groupSchemeMap_id, Category.id_comp, eqToHom_trans, eqToHom_refl]

private lemma diagGroupMap_comp {G H K : FGCommGrpCat.{u}} [Finite G] [Finite H] [Finite K]
    (f : G ⟶ H) (g : H ⟶ K) :
    diagGroupMap R (f ≫ g) = diagGroupMap R g ≫ diagGroupMap R f := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  change eqToHom _ ≫ DiagonalizableGroup.groupSchemeMap R (f ≫ g) ≫ eqToHom _ =
    (eqToHom _ ≫ DiagonalizableGroup.groupSchemeMap R g ≫ eqToHom _) ≫
      (eqToHom _ ≫ DiagonalizableGroup.groupSchemeMap R f ≫ eqToHom _)
  rw [DiagonalizableGroup.groupSchemeMap_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma diagGroupMap_eqToHom_level (p : ℕ) [Fact p.Prime] (r : ℕ) {a b : ℕ} (h : a = b) :
    diagGroupMap R (eqToHom (congrArg (pPowerFGCommGrp.{u} p r) h)) =
      eqToHom (congrArg (fun k ↦
        DiagonalizableGroup.finiteLocallyFreeGroupScheme R
          (pPowerFGCommGrp.{u} p r k)) h.symm) := by
  cases h; exact diagGroupMap_id R _

private lemma constGroupMap_eqToHom_level (p : ℕ) [Fact p.Prime] (r : ℕ) {a b : ℕ} (h : a = b) :
    constGroupMap R (eqToHom (congrArg (pPowerFGCommGrp.{u} p r) h)).hom.hom =
      eqToHom (congrArg (fun k ↦
        ConstantGroup.finiteLocallyFreeGroupScheme R (pPowerFGCommGrp.{u} p r k)) h) := by
  cases h; exact constGroupMap_id R _

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private noncomputable def diagHopfSpecIso (G : FGCommGrpCat.{u}) [Finite G] :
    (flfEquiv R).functor.obj
        (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G))) ≅
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R G :=
  functorObjIso R _ ≪≫
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
        (eqToIso (DiagonalizableGroup.groupScheme_def R G).symm ≪≫
          eqToIso (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm))

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private noncomputable def constHopfSpecIso (G : Type u) [CommGroup G] [Finite G] :
    (flfEquiv R).functor.obj
        (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R G))) ≅
      ConstantGroup.finiteLocallyFreeGroupScheme R G :=
  functorObjIso R _ ≪≫
    (finiteLocallyFreeCommAffineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
      ((affineGroupSchemeProperty (CommRingCat.of R)).ι.preimageIso
        (eqToIso (ConstantGroup.groupScheme_def R G).symm ≪≫
          eqToIso (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm))

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma diagHopfSpecIso_forgetToGrp_hom (G : FGCommGrpCat.{u}) [Finite G] :
    (forgetToGrp R).map (diagHopfSpecIso R G).hom =
      (flfCompιIso R).hom.app
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G))) ≫
        eqToHom (DiagonalizableGroup.groupScheme_def R G).symm ≫
        eqToHom (DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm := by
  rw [diagHopfSpecIso, Iso.trans_hom, Functor.map_comp]
  have h1 : (forgetToGrp R).map (functorObjIso R
      (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G)))).hom =
      (flfCompιIso R).hom.app _ := functorObjIso_hom_hom_hom R _
  rw [h1]
  simp only [Functor.comp_map, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    eqToIso.hom]

open finiteLocallyFreeBicommutativeHopfAlgCatOpEquivFiniteLocallyFreeCommAffineGroupSchemeCat in
private lemma constHopfSpecIso_forgetToGrp_hom (G : Type u) [CommGroup G] [Finite G] :
    (forgetToGrp R).map (constHopfSpecIso R G).hom =
      (flfCompιIso R).hom.app
          (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R
            (ConstantGroup.coordinateRing R G))) ≫
        eqToHom (ConstantGroup.groupScheme_def R G).symm ≫
        eqToHom (ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj R G).symm := by
  rw [constHopfSpecIso, Iso.trans_hom, Functor.map_comp]
  have h1 : (forgetToGrp R).map (functorObjIso R
      (op (FiniteLocallyFreeBicommutativeHopfAlgCat.of R
        (ConstantGroup.coordinateRing R G)))).hom =
      (flfCompιIso R).hom.app _ := functorObjIso_hom_hom_hom R _
  rw [h1]
  simp only [Functor.comp_map, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
    eqToIso.hom]

private lemma diagHopfSpecIso_naturality {G H : FGCommGrpCat.{u}} [Finite G] [Finite H]
    (f : G ⟶ H) :
    (diagHopfSpecIso R H).hom ≫ diagGroupMap R f =
      (flfEquiv R).functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
            (MonoidAlgebra.mapDomainBialgHom R f.hom.hom)).op ≫
        (diagHopfSpecIso R G).hom := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  rw [Functor.map_comp, Functor.map_comp, diagHopfSpecIso_forgetToGrp_hom,
    diagHopfSpecIso_forgetToGrp_hom]
  change ((flfCompιIso R).hom.app _ ≫ eqToHom _ ≫ eqToHom _) ≫
      (eqToHom _ ≫ DiagonalizableGroup.groupSchemeMap R f ≫ eqToHom _) = _
  rw [DiagonalizableGroup.groupSchemeMap_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hmap : (DiagonalizableGroup.coordinateMap R f).hom =
      _root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f.hom.hom) := by
    apply _root_.CommHopfAlgCat.hom_ext
    exact DiagonalizableGroup.toBialgHom_coordinateMap R f
  rw [hmap]
  have hnat := (flfCompιIso R).hom.naturality
    (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      (MonoidAlgebra.mapDomainBialgHom R f.hom.hom)).op
  have hnat' : (flfCompιIso R).hom.app _ ≫
      (hopfSpec (CommRingCat.of R)).map
        (_root_.CommHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f.hom.hom)).op =
      (forgetToGrp R).map ((flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (MonoidAlgebra.mapDomainBialgHom R f.hom.hom)).op) ≫
        (flfCompιIso R).hom.app _ := hnat.symm
  rw [← Category.assoc ((flfCompιIso R).hom.app _), hnat', Category.assoc]

private lemma constHopfSpecIso_naturality {G H : Type u} [CommGroup G] [Finite G]
    [CommGroup H] [Finite H] (f : G →* H) :
    (constHopfSpecIso R G).hom ≫ constGroupMap R f =
      (flfEquiv R).functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
            (ConstantGroup.coordinateBialgHom R G H f)).op ≫
        (constHopfSpecIso R H).hom := by
  apply (Functor.FullyFaithful.ofFullyFaithful (forgetToGrp R)).map_injective
  rw [Functor.map_comp, Functor.map_comp, constHopfSpecIso_forgetToGrp_hom,
    constHopfSpecIso_forgetToGrp_hom]
  change ((flfCompιIso R).hom.app _ ≫ eqToHom _ ≫ eqToHom _) ≫
      (eqToHom _ ≫ ConstantGroup.groupSchemeMap R f ≫ eqToHom _) = _
  rw [ConstantGroup.groupSchemeMap_def]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hnat := (flfCompιIso R).hom.naturality
    (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      (ConstantGroup.coordinateBialgHom R G H f)).op
  have hnat' : (flfCompιIso R).hom.app _ ≫
      (hopfSpec (CommRingCat.of R)).map
        (_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R G H f)).op =
      (forgetToGrp R).map ((flfEquiv R).functor.map
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (ConstantGroup.coordinateBialgHom R G H f)).op) ≫
        (flfCompιIso R).hom.app _ := hnat.symm
  rw [← Category.assoc ((flfCompιIso R).hom.app _), hnat', Category.assoc]

private lemma diagGroupMap_powMonoidHom (G : FGCommGrpCat.{u}) [Finite G] (k : ℕ) :
    diagGroupMap R (FGCommGrpCat.ofHom (powMonoidHom k) : G ⟶ G) =
      mulBy (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G) k := by
  let e := diagHopfSpecIso R G
  apply (cancel_epi e.hom).mp
  rw [diagHopfSpecIso_naturality, mulBy_naturality]
  congr 1
  apply hopfSpec_nsmul_eq_convPow
  apply WithConv.ofConv_injective
  apply MonoidAlgebra.algHom_ext'
  · apply MonoidHom.ext; intro g
    change MonoidAlgebra.mapDomainBialgHom R (powMonoidHom k) (MonoidAlgebra.single g 1) =
      ((WithConv.toConv (AlgHom.id R (MonoidAlgebra R G))) ^ k).ofConv (MonoidAlgebra.single g 1)
    rw [MonoidAlgebra.mapDomainBialgHom_single, powMonoidHom_apply]
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, AlgHom.convOne_def]
      simp
    | succ k ih =>
      rw [pow_succ, pow_succ, AlgHom.convMul_apply, MonoidAlgebra.comul_single]
      simp only [Bialgebra.comul_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
        MonoidAlgebra.lsingle_apply, Algebra.TensorProduct.lift_tmul, ← ih,
        AlgHom.id_apply, MonoidAlgebra.single_mul_single, one_mul]
  · ext

private lemma constGroupMap_powMonoidHom (G : Type u) [CommGroup G] [Finite G] (k : ℕ) :
    constGroupMap R (powMonoidHom k : G →* G) =
      mulBy (ConstantGroup.finiteLocallyFreeGroupScheme R G) k := by
  let e := constHopfSpecIso R G
  apply (cancel_epi e.hom).mp
  rw [constHopfSpecIso_naturality, mulBy_naturality]
  congr 1
  apply hopfSpec_nsmul_eq_convPow
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  apply (ConstantGroup.functionAlgEquiv R G).injective
  funext g
  have hcm : (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      (ConstantGroup.coordinateBialgHom R G G (powMonoidHom k))).hom.hom.toAlgHom =
      ConstantGroup.coordinateMap R G G (powMonoidHom k) :=
    ConstantGroup.coordinateBialgHom_toAlgHom R G G (powMonoidHom k)
  rw [WithConv.ofConv_toConv, hcm, ConstantGroup.functionAlgEquiv_coordinateMap_apply,
    powMonoidHom_apply, ← ConstantGroup.eval_apply R G (g ^ k), ← ConstantGroup.eval_apply R G g]
  have hval : ∀ (p : WithConv (ConstantGroup.coordinateRing R G →ₐ[R]
        ConstantGroup.coordinateRing R G)),
      ConstantGroup.eval R G g (p.ofConv a) =
      (AlgHom.mapValue (ConstantGroup.eval R G g) p).ofConv a := fun p ↦ by
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
  rw [hval, map_pow]
  have hev : AlgHom.mapValue (ConstantGroup.eval R G g)
      (WithConv.toConv (AlgHom.id R (ConstantGroup.coordinateRing R G))) =
      WithConv.toConv (ConstantGroup.eval R G g) := by
    apply WithConv.ofConv_injective; ext x
    rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply,
      WithConv.ofConv_toConv, AlgHom.id_apply]
  rw [hev]
  have hpow : ∀ n : ℕ, (WithConv.toConv (ConstantGroup.eval R G g)) ^ n =
      WithConv.toConv (ConstantGroup.eval R G (g ^ n)) := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero, ConstantGroup.eval_one]
    | succ n ih => rw [pow_succ, pow_succ, ih, ConstantGroup.eval_mul]
  rw [hpow k]

private lemma constantGroup_finrank (G : Type u) [CommGroup G] [Finite G]
    (x : Spec (CommRingCat.of R)) :
    (ConstantGroup.finiteLocallyFreeGroupScheme R G).obj.obj.X.hom.finrank x = Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
  rw [ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj, ConstantGroup.groupScheme_def]
  rw [finrank_hopfSpec R (_root_.CommHopfAlgCat.of R (ConstantGroup.coordinateRing R G)) x]
  let b : Module.Basis G R (ConstantGroup.coordinateRing R G) :=
    (Pi.basisFun R G).map (ConstantGroup.functionLinearEquiv R G).symm
  have : Module.Free R (ConstantGroup.coordinateRing R G) := Module.Free.of_basis b
  change Module.rankAtStalk (R := R) (ConstantGroup.coordinateRing R G) x = _
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_eq_card_basis b).trans Nat.card_eq_fintype_card.symm

private lemma diagonalizableGroup_finrank (G : FGCommGrpCat.{u}) [Finite G]
    (x : Spec (CommRingCat.of R)) :
    (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G).obj.obj.X.hom.finrank x =
      Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨x⟩
  rw [DiagonalizableGroup.finiteLocallyFreeGroupScheme_obj_obj,
    DiagonalizableGroup.groupScheme_def]
  rw [finrank_hopfSpec R (DiagonalizableGroup.coordinateRing R G).obj x]
  let b : Module.Basis G R (MonoidAlgebra R G) := MonoidAlgebra.basis G R
  have : Module.Free R (MonoidAlgebra R G) := Module.Free.of_basis b
  change Module.rankAtStalk (R := R) (MonoidAlgebra R G) x = _
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (Module.finrank_eq_card_basis b).trans Nat.card_eq_fintype_card.symm

private lemma isShortExact_constantGroup_coordinateBialgHom
    {K G Q : Type u} [CommGroup K] [Finite K] [CommGroup G] [Finite G] [CommGroup Q] [Finite Q]
    (ι : K →* G) (π : G →* Q)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker) :
    CommHopfAlgCat.IsShortExact
      (_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R G Q π))
      (_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R K G ι)) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fintype G := Fintype.ofFinite G
  have : Fintype Q := Fintype.ofFinite Q
  let eK := ConstantGroup.functionAlgEquiv R K
  let eG := ConstantGroup.functionAlgEquiv R G
  let eQ := ConstantGroup.functionAlgEquiv R Q
  have hcmπ : ∀ a : ConstantGroup.coordinateRing R Q,
      (_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R G Q π)).hom a =
        ConstantGroup.coordinateMap R G Q π a := fun a ↦
    congrArg (fun φ : _ →ₐ[R] _ ↦ φ a) (ConstantGroup.coordinateBialgHom_toAlgHom R G Q π)
  have hcmι : ∀ a : ConstantGroup.coordinateRing R G,
      (_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R K G ι)).hom a =
        ConstantGroup.coordinateMap R K G ι a := fun a ↦
    congrArg (fun φ : _ →ₐ[R] _ ↦ φ a) (ConstantGroup.coordinateBialgHom_toAlgHom R K G ι)
  refine ⟨?_, ?_, ?_⟩
  · -- Faithful flatness via free module basis `O(G) ≃ₗ[O(Q)] (K → O(Q))`.
    let pRing : ConstantGroup.coordinateRing R Q →+* ConstantGroup.coordinateRing R G :=
      (ConstantGroup.coordinateBialgHom R G Q π).toAlgHom.toRingHom
    let : Algebra (ConstantGroup.coordinateRing R Q) (ConstantGroup.coordinateRing R G) :=
      pRing.toAlgebra
    choose s hs using hπ
    have hsplit : ∀ g : G, ∃ k : K, ι k * s (π g) = g := fun g ↦ by
      have hmem : g * (s (π g))⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]
      rw [← hex] at hmem
      rcases hmem with ⟨k, hk⟩
      exact ⟨k, by rw [hk, inv_mul_cancel_right]⟩
    choose kOf hkOf using hsplit
    let equiv : K × Q ≃ G :=
      { toFun := fun p ↦ ι p.1 * s p.2
        invFun := fun g ↦ (kOf g, π g)
        left_inv := fun ⟨k, q⟩ ↦ by
          have hk : π (ι k) = 1 := by
            have : ι k ∈ π.ker := by rw [← hex]; exact ⟨k, rfl⟩
            exact this
          have hπeq : π (ι k * s q) = q := by rw [map_mul, hk, one_mul, hs]
          ext
          · apply hι
            have h1 := hkOf (ι k * s q)
            rw [hπeq] at h1
            exact mul_right_cancel h1
          · exact hπeq
        right_inv := fun g ↦ hkOf g }
    let lEquiv : ConstantGroup.coordinateRing R G ≃ₗ[ConstantGroup.coordinateRing R Q]
        (K → ConstantGroup.coordinateRing R Q) :=
      { toFun := fun f k ↦ eQ.symm (fun q ↦ eG f (equiv (k, q)))
        invFun := fun F ↦ eG.symm (fun g ↦ eQ (F (equiv.symm g).1) (equiv.symm g).2)
        map_add' := fun f₁ f₂ ↦ by
          funext k; apply eQ.injective; funext q
          change eQ (eQ.symm (fun q' ↦ eG (f₁ + f₂) (equiv (k, q')))) q =
            eQ (eQ.symm (fun q' ↦ eG f₁ (equiv (k, q'))) +
              eQ.symm (fun q' ↦ eG f₂ (equiv (k, q')))) q
          rw [AlgEquiv.apply_symm_apply, map_add, Pi.add_apply, map_add, Pi.add_apply,
            AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        map_smul' := fun a f ↦ by
          funext k; apply eQ.injective; funext q
          change eQ (eQ.symm (fun q' ↦ eG (pRing a * f) (equiv (k, q')))) q =
            eQ (a * eQ.symm (fun q' ↦ eG f (equiv (k, q')))) q
          rw [AlgEquiv.apply_symm_apply, map_mul, Pi.mul_apply, map_mul, Pi.mul_apply,
            AlgEquiv.apply_symm_apply]
          congr 1
          have hp : pRing a = ConstantGroup.coordinateMap R G Q π a := hcmπ a
          rw [hp, ConstantGroup.functionAlgEquiv_coordinateMap_apply]
          have hk : π (ι k) = 1 := by
            have : ι k ∈ π.ker := by rw [← hex]; exact ⟨k, rfl⟩
            exact this
          change eQ a (π (ι k * s q)) = eQ a q
          rw [map_mul, hk, one_mul, hs]
        left_inv := fun f ↦ by
          apply eG.injective; funext g
          change eG (eG.symm _) g = eG f g
          rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
          exact congrArg (eG f) (equiv.apply_symm_apply g)
        right_inv := fun F ↦ by
          funext k; apply eQ.injective; funext q
          change eQ (eQ.symm (fun q' ↦ eG (eG.symm _) (equiv (k, q')))) q = eQ (F k) q
          rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, Equiv.symm_apply_apply] }
    let b : Module.Basis K (ConstantGroup.coordinateRing R Q) (ConstantGroup.coordinateRing R G) :=
      (Pi.basisFun (ConstantGroup.coordinateRing R Q) K).map lEquiv.symm
    change (algebraMap (ConstantGroup.coordinateRing R Q)
      (ConstantGroup.coordinateRing R G)).FaithfullyFlat
    rw [RingHom.faithfullyFlat_algebraMap_iff]
    exact Module.FaithfullyFlat.of_linearEquiv (ConstantGroup.coordinateRing R Q)
      (K →₀ ConstantGroup.coordinateRing R Q) b.repr
  · -- Surjectivity of `coordinateMap R K G ι`.
    intro y
    let g : G → R := fun x ↦ if hx : x ∈ ι.range then eK y hx.choose else 0
    refine ⟨eG.symm g, ?_⟩
    apply eK.injective; funext k
    rw [hcmι, ConstantGroup.functionAlgEquiv_coordinateMap_apply, AlgEquiv.apply_symm_apply]
    have hmem : ι k ∈ ι.range := ⟨k, rfl⟩
    dsimp only [g]
    split_ifs
    rw [hι hmem.choose_spec]
  · -- Kernel equality `ker (coordinateMap ι) = kernelHopfIdeal (coordinateMap π)`.
    ext f
    rw [RingHom.mem_ker, CommHopfAlgCat.kernelHopfIdeal_toIdeal]
    constructor
    · intro hf
      let a : ConstantGroup.coordinateRing R Q := 1 - ConstantGroup.delta R Q 1
      have ha_aug : a ∈ (HopfIdeal.augmentation R (ConstantGroup.coordinateRing R Q)).toIdeal := by
        rw [HopfIdeal.mem_toIdeal, HopfIdeal.mem_augmentation, ConstantGroup.counit_apply]
        simp [a]
      have hmul : f = f * ConstantGroup.coordinateMap R G Q π a := by
        apply eG.injective; funext g
        rw [map_mul, Pi.mul_apply, ConstantGroup.functionAlgEquiv_coordinateMap_apply]
        by_cases hg : π g = 1
        · have hmem : g ∈ ι.range := by rw [hex]; exact hg
          rcases hmem with ⟨k, rfl⟩
          have hfk : eG f (ι k) = 0 := by
            have h1 : ConstantGroup.coordinateMap R K G ι f = 0 := (hcmι f).symm.trans hf
            have h2 := congrArg (fun z ↦ eK z k) h1
            rw [ConstantGroup.functionAlgEquiv_coordinateMap_apply, map_zero, Pi.zero_apply] at h2
            exact h2
          rw [hfk, zero_mul]
        · have ha_val : eQ a (π g) = 1 := by
            change eQ (1 - ConstantGroup.delta R Q 1) (π g) = 1
            rw [map_sub, map_one, Pi.sub_apply, Pi.one_apply,
              ConstantGroup.functionAlgEquiv_delta, Pi.single_apply,
              ite_eq_right_iff.mpr (fun h ↦ absurd h hg), sub_zero]
          rw [ha_val, mul_one]
      rw [hmul, ← hcmπ a]
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨a, ha_aug, rfl⟩)
    · intro hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨a, ha, rfl⟩
        apply eK.injective; funext k
        change eK ((_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R K G ι)).hom
          ((_root_.CommHopfAlgCat.ofHom (ConstantGroup.coordinateBialgHom R G Q π)).hom a)) k =
          eK 0 k
        rw [hcmπ a, hcmι, ConstantGroup.functionAlgEquiv_coordinateMap_apply,
          ConstantGroup.functionAlgEquiv_coordinateMap_apply, map_zero, Pi.zero_apply]
        have hk : π (ι k) = 1 := by
          have : ι k ∈ π.ker := by rw [← hex]; exact ⟨k, rfl⟩
          exact this
        rw [hk, ← ConstantGroup.counit_apply]
        exact (HopfIdeal.mem_augmentation R (ConstantGroup.coordinateRing R Q)).mp
          ((HopfIdeal.mem_toIdeal).mp ha)
      · simp
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro c x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]

private theorem isShortExact_constGroupMap
    {K G Q : Type u} [CommGroup K] [Finite K] [CommGroup G] [Finite G] [CommGroup Q] [Finite Q]
    (ι : K →* G) (π : G →* Q)
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : ι.range = π.ker) :
    IsShortExact (constGroupMap R ι) (constGroupMap R π) :=
  (isShortExact_flfEquiv_map
    (isShortExact_constantGroup_coordinateBialgHom R ι π hι hπ hex)).of_iso
    (constHopfSpecIso R K) (constHopfSpecIso R G) (constHopfSpecIso R Q)
    (constHopfSpecIso_naturality R ι) (constHopfSpecIso_naturality R π)

private theorem isShortExact_diagGroupMap
    {L M N : FGCommGrpCat.{u}} [Finite L] [Finite M] [Finite N]
    (p : L ⟶ M) (q : M ⟶ N)
    (hp : Function.Injective p.hom.hom) (hq : Function.Surjective q.hom.hom)
    (hex : p.hom.hom.range = q.hom.hom.ker) :
    IsShortExact (diagGroupMap R q) (diagGroupMap R p) :=
  (isShortExact_flfEquiv_map
    (DiagonalizableGroup.isShortExact_mapDomainBialgHom R p.hom.hom q.hom.hom hp hq hex)).of_iso
    (diagHopfSpecIso R N) (diagHopfSpecIso R M) (diagHopfSpecIso R L)
    (diagHopfSpecIso_naturality R q) (diagHopfSpecIso_naturality R p)

end ConstantAndDiagonalizable

section StandardBTGroups

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]

private lemma inclAdd_constGroupMap_pPowerEmbed (r a b : ℕ) :
    inclAdd (fun k ↦ constGroupMap R (pPowerEmbed.{u} p r k 1).hom.hom) a b =
      constGroupMap R (pPowerEmbed.{u} p r a b).hom.hom := by
  induction b with
  | zero => rw [inclAdd_zero, pPowerEmbed_zero]; exact (constGroupMap_id R _).symm
  | succ b ih =>
    have hcomp : (pPowerEmbed.{u} p r (a + b) 1).hom.hom.comp (pPowerEmbed.{u} p r a b).hom.hom =
        (pPowerEmbed.{u} p r a (b + 1)).hom.hom :=
      congrArg (fun f ↦ f.hom.hom) (pPowerEmbed_succ p r a b).symm
    rw [inclAdd_succ, ih, ← constGroupMap_comp, hcomp]

/-- The **constant étale Barsotti-Tate group** `(ℚ_p / ℤ_p)^r` of height `r` over `R`, with
level `n` given by the constant finite locally free group scheme `(ℤ / p^n ℤ)_R^r`. -/
noncomputable def constantEtaleBT (r : ℕ) : BarsottiTateGroup R p r where
  level n := ConstantGroup.finiteLocallyFreeGroupScheme R (pPowerFGCommGrp.{u} p r n)
  incl n := constGroupMap R (pPowerEmbed.{u} p r n 1).hom.hom
  proj n m := constGroupMap R (pPowerRed.{u} p r n m).hom.hom
  order_eq n x := by
    rw [constantGroup_finrank, Nat.card_eq_fintype_card]
    exact fintype_card_pPowerGroup.{u} p r n
  proj_comp_inclAdd n m := by
    rw [inclAdd_constGroupMap_pPowerEmbed, ← constGroupMap_eqToHom_level R p r (Nat.add_comm m n),
      ← constGroupMap_comp, ← constGroupMap_comp]
    have hcomp : ((eqToHom (congrArg (pPowerFGCommGrp.{u} p r) (Nat.add_comm m n))).hom.hom.comp
        (pPowerEmbed.{u} p r m n).hom.hom).comp (pPowerRed.{u} p r n m).hom.hom =
        powMonoidHom (p ^ n) :=
      congrArg (fun f ↦ f.hom.hom) (pPowerRed_comp_embedRight.{u} p r n m)
    rw [hcomp, constGroupMap_powMonoidHom]
  exact_seq n m := by
    rw [inclAdd_constGroupMap_pPowerEmbed]
    exact isShortExact_constGroupMap R (pPowerEmbed.{u} p r n m).hom.hom
      (pPowerRed.{u} p r n m).hom.hom (pPowerEmbed_injective p r n m)
      (pPowerRed_surjective p r n m) (pPowerEmbed_range_eq_ker p r n m)

private lemma constantEtaleBT_level_def (r n : ℕ) :
    (constantEtaleBT R p r).level n =
      ConstantGroup.finiteLocallyFreeGroupScheme R (pPowerFGCommGrp.{u} p r n) := rfl

private lemma constantEtaleBT_inclAdd_def (r n m : ℕ) :
    (constantEtaleBT R p r).inclAdd n m =
      constGroupMap R (pPowerEmbed.{u} p r n m).hom.hom :=
  inclAdd_constGroupMap_pPowerEmbed R p r n m

/-- Level `n` of `constantEtaleBT R p r` is the constant finite locally free group scheme
`(ℤ / p^n ℤ)_R^r`. -/
theorem constantEtaleBT_level_eq (r n : ℕ) [NeZero (p ^ n)] :
    (constantEtaleBT R p r).level n =
      ConstantGroup.finiteLocallyFreeGroupScheme R
        (ULift.{u} (Multiplicative (Fin r → ZMod (p ^ n)))) := by
  rfl

/-- Fiberwise rank of level `n` of `constantEtaleBT R p r`. -/
@[simp] theorem constantEtaleBT_level_finrank (r n : ℕ) (x : Spec (CommRingCat.of R)) :
    ((constantEtaleBT R p r).level n).obj.obj.X.hom.finrank x = p ^ (n * r) :=
  (constantEtaleBT R p r).order_eq n x

/-- Every level `n` of the constant étale Barsotti-Tate group `(ℚ_p / ℤ_p)^r` is finite étale
over `Spec R`. -/
theorem etale_constantEtaleBT_level (r n : ℕ) :
    Etale ((constantEtaleBT R p r).level n).obj.obj.X.hom := by
  rw [constantEtaleBT_level_def, ConstantGroup.finiteLocallyFreeGroupScheme_obj_obj]
  exact ConstantGroup.etale_groupScheme R (pPowerFGCommGrp.{u} p r n)

private lemma inclAdd_diagGroupMap_pPowerRedLeft (d a b : ℕ) :
    inclAdd (fun k ↦ diagGroupMap R (pPowerRedLeft.{u} p d k 1)) a b =
      diagGroupMap R (pPowerRedLeft.{u} p d a b) := by
  induction b with
  | zero => rw [inclAdd_zero, pPowerRedLeft_zero]; exact (diagGroupMap_id R _).symm
  | succ b ih =>
    rw [inclAdd_succ, ih, ← diagGroupMap_comp, ← pPowerRedLeft_succ p d a b]

/-- The **multiplicative Barsotti-Tate group** `μ_{p^∞}^d` of height `d` over `R`, with
level `n` given by the finite diagonalizable group scheme `μ_{p^n}^d = D((ℤ / p^n ℤ)^d)`. -/
noncomputable def multiplicativeBT (d : ℕ) : BarsottiTateGroup R p d where
  level n := DiagonalizableGroup.finiteLocallyFreeGroupScheme R (pPowerFGCommGrp.{u} p d n)
  incl n := diagGroupMap R (pPowerRedLeft.{u} p d n 1)
  proj n m := diagGroupMap R (pPowerEmbedRight.{u} p d n m)
  order_eq n x := by
    rw [diagonalizableGroup_finrank, Nat.card_eq_fintype_card]
    exact fintype_card_pPowerGroup.{u} p d n
  proj_comp_inclAdd n m := by
    rw [inclAdd_diagGroupMap_pPowerRedLeft, ← diagGroupMap_eqToHom_level R p d (Nat.add_comm n m),
      ← diagGroupMap_comp, ← diagGroupMap_comp]
    have hcomp : eqToHom (congrArg (pPowerFGCommGrp.{u} p d) (Nat.add_comm n m)) ≫
        pPowerRedLeft.{u} p d m n ≫ pPowerEmbedRight.{u} p d n m =
        FGCommGrpCat.ofHom (powMonoidHom (p ^ n)) := by
      rw [← Category.assoc]
      have hred : eqToHom (congrArg (pPowerFGCommGrp.{u} p d) (Nat.add_comm n m)) ≫
          pPowerRedLeft.{u} p d m n = pPowerRed.{u} p d n m := by
        simp [pPowerRedLeft]
      rw [hred]
      exact pPowerRed_comp_embedRight p d n m
    rw [Category.assoc, hcomp]
    exact diagGroupMap_powMonoidHom R (pPowerFGCommGrp.{u} p d (n + m)) (p ^ n)
  exact_seq n m := by
    rw [inclAdd_diagGroupMap_pPowerRedLeft]
    exact isShortExact_diagGroupMap R (pPowerEmbedRight.{u} p d n m)
      (pPowerRedLeft.{u} p d n m) (pPowerEmbedRight_injective p d n m)
      (pPowerRedLeft_surjective p d n m) (pPowerEmbedRight_range_eq_ker p d n m)

private lemma multiplicativeBT_inclAdd_def (d n m : ℕ) :
    (multiplicativeBT R p d).inclAdd n m =
      diagGroupMap R (pPowerRedLeft.{u} p d n m) :=
  inclAdd_diagGroupMap_pPowerRedLeft R p d n m

/-- Level `n` of `multiplicativeBT R p d` is the finite diagonalizable group scheme
`μ_{p^n}^d = D((ℤ / p^n ℤ)^d)`. -/
theorem multiplicativeBT_level_eq (d n : ℕ) [NeZero (p ^ n)] :
    have : Group.FG (ULift.{u} (Multiplicative (Fin d → ZMod (p ^ n)))) := Monoid.fg_of_finite
    (multiplicativeBT R p d).level n =
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R
        (FGCommGrpCat.of (ULift.{u} (Multiplicative (Fin d → ZMod (p ^ n))))) := by
  rfl

/-- Fiberwise rank of level `n` of `multiplicativeBT R p d`. -/
@[simp] theorem multiplicativeBT_level_finrank (d n : ℕ) (x : Spec (CommRingCat.of R)) :
    ((multiplicativeBT R p d).level n).obj.obj.X.hom.finrank x = p ^ (n * d) :=
  (multiplicativeBT R p d).order_eq n x

end StandardBTGroups

section CartierDualityNaturality

variable (R : Type u) [CommRing R]

private lemma cartierDualHopfSpecIso_naturality
    {H K : FiniteLocallyFreeBicommutativeHopfAlgCat.{u} R} (f : H ⟶ K) :
    (cartierDualFunctor R).map ((flfEquiv R).functor.map f.op).op ≫
        (cartierDualHopfSpecIso R K).hom =
      (cartierDualHopfSpecIso R H).hom ≫
        (flfEquiv R).functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap f).op := by
  rw [cartierDualHopfSpecIso_hom, cartierDualHopfSpecIso_hom]
  let E := flfEquiv R
  let D := FiniteLocallyFreeBicommutativeHopfAlgCat.dualFunctor (k := R)
  change E.functor.map (D.map (E.inverse.map (E.functor.map f.op))).op ≫
      E.functor.map (D.map (E.unitIso.hom.app (op K))).op =
    E.functor.map (D.map (E.unitIso.hom.app (op H))).op ≫
      E.functor.map (D.map f.op).op
  rw [← E.functor.map_comp, ← E.functor.map_comp, ← op_comp, ← op_comp,
    ← D.map_comp, ← D.map_comp]
  congr 3
  exact (E.unitIso.hom.naturality f.op).symm

private lemma dualMap_monoidAlgebra_eq_coordinateBialgHom {G H : FGCommGrpCat.{u}} [Finite G]
    [Finite H] (f : G ⟶ H) :
    FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap
        (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
          (MonoidAlgebra.mapDomainBialgHom R f.hom.hom) :
          FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G) ⟶
          FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R H)) =
      FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
        (ConstantGroup.coordinateBialgHom R G H f.hom.hom) := by
  apply FiniteLocallyFreeBicommutativeHopfAlgCat.hom_ext
  apply BialgHom.coe_toAlgHom_injective
  apply AlgHom.ext
  intro a
  apply (ConstantGroup.functionAlgEquiv R G).injective
  funext g
  rw [FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom_dualMap]
  have hL : FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
        (MonoidAlgebra.mapDomainBialgHom R f.hom.hom) :
        FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G) ⟶
        FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R H)) =
      MonoidAlgebra.mapDomainBialgHom R f.hom.hom := rfl
  have hR : (FiniteLocallyFreeBicommutativeHopfAlgCat.toBialgHom
      (FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
        (ConstantGroup.coordinateBialgHom R G H f.hom.hom) :
        FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R H) ⟶
        FiniteLocallyFreeBicommutativeHopfAlgCat.of R
          (ConstantGroup.coordinateRing R G))).toAlgHom =
      ConstantGroup.coordinateMap R G H f.hom.hom :=
    ConstantGroup.coordinateBialgHom_toAlgHom R G H f.hom.hom
  rw [hL, hR]
  change ConstantGroup.functionAlgEquiv R G
      (ConvolutionDual.map R (MonoidAlgebra.mapDomainBialgHom R f.hom.hom) a) g = _
  rw [ConstantGroup.functionAlgEquiv_apply, ConvolutionDual.map_apply_apply,
    MonoidAlgebra.mapDomainBialgHom_single, ← ConstantGroup.functionAlgEquiv_apply,
    ConstantGroup.functionAlgEquiv_coordinateMap_apply]

private noncomputable def diagCartierDualIso (G : FGCommGrpCat.{u}) [Finite G] :
    cartierDual R (DiagonalizableGroup.finiteLocallyFreeGroupScheme R G) ≅
      ConstantGroup.finiteLocallyFreeGroupScheme R G :=
  (cartierDualFunctor R).mapIso (diagHopfSpecIso R G).op ≪≫
    cartierDualHopfSpecIso R
      (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G)) ≪≫
    constHopfSpecIso R G

private noncomputable def constCartierDualIso (G : FGCommGrpCat.{u}) [Finite G] :
    cartierDual R (ConstantGroup.finiteLocallyFreeGroupScheme R G) ≅
      DiagonalizableGroup.finiteLocallyFreeGroupScheme R G :=
  (cartierDualFunctor R).mapIso (constHopfSpecIso R G).op ≪≫
    cartierDualHopfSpecIso R
      (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R G)) ≪≫
    (flfEquiv R).functor.mapIso
      (FiniteLocallyFreeBicommutativeHopfAlgCat.evalIso
        (FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G))).op ≪≫
    diagHopfSpecIso R G

private lemma diagCartierDualIso_naturality {G H : FGCommGrpCat.{u}} [Finite G] [Finite H]
    (f : G ⟶ H) :
    (cartierDualFunctor R).map (diagGroupMap R f).op ≫ (diagCartierDualIso R H).hom =
      (diagCartierDualIso R G).hom ≫ constGroupMap R f.hom.hom := by
  let m : FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G) ⟶
      FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R H) :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f.hom.hom)
  have hdual := dualMap_monoidAlgebra_eq_coordinateBialgHom R f
  have hdiag := congrArg (fun g ↦ (cartierDualFunctor R).map g.op) (diagHopfSpecIso_naturality R f)
  simp only [op_comp, Functor.map_comp] at hdiag
  change (cartierDualFunctor R).map (diagGroupMap R f).op ≫
      (cartierDualFunctor R).map (diagHopfSpecIso R H).hom.op ≫
        (cartierDualHopfSpecIso R _).hom ≫ (constHopfSpecIso R H).hom =
    ((cartierDualFunctor R).map (diagHopfSpecIso R G).hom.op ≫
      (cartierDualHopfSpecIso R _).hom ≫ (constHopfSpecIso R G).hom) ≫ constGroupMap R f.hom.hom
  rw [← Category.assoc, hdiag, Category.assoc, Category.assoc,
    ← Category.assoc ((cartierDualFunctor R).map ((flfEquiv R).functor.map m.op).op),
    cartierDualHopfSpecIso_naturality, Category.assoc, hdual,
    ← constHopfSpecIso_naturality R f.hom.hom, Category.assoc]

private lemma constCartierDualIso_naturality {G H : FGCommGrpCat.{u}} [Finite G] [Finite H]
    (f : G ⟶ H) :
    (cartierDualFunctor R).map (constGroupMap R f.hom.hom).op ≫ (constCartierDualIso R G).hom =
      (constCartierDualIso R H).hom ≫ diagGroupMap R f := by
  let m : FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R G) ⟶
      FiniteLocallyFreeBicommutativeHopfAlgCat.of R (MonoidAlgebra R H) :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom (MonoidAlgebra.mapDomainBialgHom R f.hom.hom)
  let c : FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R H) ⟶
      FiniteLocallyFreeBicommutativeHopfAlgCat.of R (ConstantGroup.coordinateRing R G) :=
    FiniteLocallyFreeBicommutativeHopfAlgCat.ofHom
      (ConstantGroup.coordinateBialgHom R G H f.hom.hom)
  have hc : c = FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap m :=
    (dualMap_monoidAlgebra_eq_coordinateBialgHom R f).symm
  have hconst := congrArg (fun g ↦ (cartierDualFunctor R).map g.op)
    (constHopfSpecIso_naturality R f.hom.hom)
  simp only [op_comp, Functor.map_comp] at hconst
  have heval := congrArg (fun g ↦ (flfEquiv R).functor.map g.op)
    (FiniteLocallyFreeBicommutativeHopfAlgCat.evalIso_hom_naturality m)
  simp only [op_comp, Functor.map_comp] at heval
  change (cartierDualFunctor R).map (constGroupMap R f.hom.hom).op ≫
      (cartierDualFunctor R).map (constHopfSpecIso R G).hom.op ≫
        (cartierDualHopfSpecIso R _).hom ≫
          (flfEquiv R).functor.map
            (FiniteLocallyFreeBicommutativeHopfAlgCat.evalIso _).hom.op ≫
            (diagHopfSpecIso R G).hom =
    ((cartierDualFunctor R).map (constHopfSpecIso R H).hom.op ≫
      (cartierDualHopfSpecIso R _).hom ≫
        (flfEquiv R).functor.map
          (FiniteLocallyFreeBicommutativeHopfAlgCat.evalIso _).hom.op ≫
          (diagHopfSpecIso R H).hom) ≫ diagGroupMap R f
  rw [← Category.assoc, hconst, Category.assoc, Category.assoc,
    ← Category.assoc ((cartierDualFunctor R).map ((flfEquiv R).functor.map c.op).op),
    cartierDualHopfSpecIso_naturality, Category.assoc,
    ← Category.assoc
      ((flfEquiv R).functor.map (FiniteLocallyFreeBicommutativeHopfAlgCat.dualMap c).op),
    hc, ← heval, Category.assoc, ← diagHopfSpecIso_naturality R f,
    Category.assoc, Category.assoc]

variable (p : ℕ) [Fact p.Prime]

/-- Level-`n` Cartier duality isomorphism `((μ_{p^∞}^d)[p^n])^D ≅ (ℚ_p / ℤ_p)^d[p^n]`. -/
noncomputable def multiplicativeLevelCartierDualIso (d n : ℕ) :
    cartierDual R ((multiplicativeBT R p d).level n) ≅ (constantEtaleBT R p d).level n :=
  diagCartierDualIso R (pPowerFGCommGrp.{u} p d n)

/-- Level-`n` Cartier duality isomorphism `((ℚ_p / ℤ_p)^d[p^n])^D ≅ (μ_{p^∞}^d)[p^n]`. -/
noncomputable def constantEtaleLevelCartierDualIso (d n : ℕ) :
    cartierDual R ((constantEtaleBT R p d).level n) ≅ (multiplicativeBT R p d).level n :=
  constCartierDualIso R (pPowerFGCommGrp.{u} p d n)

/-- Naturality of `multiplicativeLevelCartierDualIso` intertwining the Cartier dual of
`multiplicativeBT.proj` with `constantEtaleBT.inclAdd`. -/
theorem multiplicativeLevelCartierDualIso_naturality_proj (d n m : ℕ) :
    (cartierDualFunctor R).map ((multiplicativeBT R p d).proj n m).op ≫
        (multiplicativeLevelCartierDualIso R p d (n + m)).hom =
      (multiplicativeLevelCartierDualIso R p d m).hom ≫
        (constantEtaleBT R p d).inclAdd m n ≫
          eqToHom (congrArg (constantEtaleBT R p d).level (Nat.add_comm m n)) := by
  have h := diagCartierDualIso_naturality R (pPowerEmbedRight.{u} p d n m)
  rw [show constGroupMap R (pPowerEmbedRight.{u} p d n m).hom.hom =
      constGroupMap R (pPowerEmbed.{u} p d m n).hom.hom ≫
        constGroupMap R (eqToHom (congrArg (pPowerFGCommGrp.{u} p d) (Nat.add_comm m n))).hom.hom
      from constGroupMap_comp R _ _,
    constGroupMap_eqToHom_level R p d (Nat.add_comm m n)] at h
  rw [constantEtaleBT_inclAdd_def]
  exact h

/-- Naturality of `multiplicativeLevelCartierDualIso` intertwining the Cartier dual of
`multiplicativeBT.inclAdd` with `constantEtaleBT.proj`. -/
theorem multiplicativeLevelCartierDualIso_naturality_inclAdd (d n m : ℕ) :
    (cartierDualFunctor R).map ((multiplicativeBT R p d).inclAdd n m).op ≫
        (multiplicativeLevelCartierDualIso R p d n).hom =
      (multiplicativeLevelCartierDualIso R p d (n + m)).hom ≫
        eqToHom (congrArg (constantEtaleBT R p d).level (Nat.add_comm n m)) ≫
          (constantEtaleBT R p d).proj m n := by
  have h := diagCartierDualIso_naturality R (pPowerRedLeft.{u} p d n m)
  rw [show constGroupMap R (pPowerRedLeft.{u} p d n m).hom.hom =
      constGroupMap R (eqToHom (congrArg (pPowerFGCommGrp.{u} p d) (Nat.add_comm n m))).hom.hom ≫
        constGroupMap R (pPowerRed.{u} p d m n).hom.hom
      from constGroupMap_comp R _ _,
    constGroupMap_eqToHom_level R p d (Nat.add_comm n m)] at h
  rw [multiplicativeBT_inclAdd_def]
  exact h

/-- Naturality of `multiplicativeLevelCartierDualIso` intertwining the Cartier dual of
`multiplicativeBT.incl` with `constantEtaleBT.proj 1 n`. -/
theorem multiplicativeLevelCartierDualIso_naturality_incl (d n : ℕ) :
    (cartierDualFunctor R).map ((multiplicativeBT R p d).incl n).op ≫
        (multiplicativeLevelCartierDualIso R p d n).hom =
      (multiplicativeLevelCartierDualIso R p d (n + 1)).hom ≫
        eqToHom (congrArg (constantEtaleBT R p d).level (Nat.add_comm n 1)) ≫
          (constantEtaleBT R p d).proj 1 n := by
  have h := multiplicativeLevelCartierDualIso_naturality_inclAdd R p d n 1
  have h1 : (multiplicativeBT R p d).inclAdd n 1 = (multiplicativeBT R p d).incl n :=
    inclAdd_one _ n
  rwa [h1] at h

/-- Naturality of `constantEtaleLevelCartierDualIso` intertwining the Cartier dual of
`constantEtaleBT.proj` with `multiplicativeBT.inclAdd`. -/
theorem constantEtaleLevelCartierDualIso_naturality_proj (d n m : ℕ) :
    (cartierDualFunctor R).map ((constantEtaleBT R p d).proj n m).op ≫
        (constantEtaleLevelCartierDualIso R p d (n + m)).hom =
      (constantEtaleLevelCartierDualIso R p d m).hom ≫
        (multiplicativeBT R p d).inclAdd m n ≫
          eqToHom (congrArg (multiplicativeBT R p d).level (Nat.add_comm m n)) := by
  have h := constCartierDualIso_naturality R (pPowerRed.{u} p d n m)
  have hRHS : diagGroupMap R (pPowerRed.{u} p d n m) =
      diagGroupMap R (pPowerRedLeft.{u} p d m n) ≫
        eqToHom (congrArg (multiplicativeBT R p d).level (Nat.add_comm m n)) := by
    have hred : pPowerRed.{u} p d n m =
        eqToHom (congrArg (pPowerFGCommGrp.{u} p d) (Nat.add_comm n m)) ≫
          pPowerRedLeft.{u} p d m n := by
      simp [pPowerRedLeft]
    rw [hred, diagGroupMap_comp, diagGroupMap_eqToHom_level R p d (Nat.add_comm n m)]
    rfl
  rw [hRHS] at h
  rw [multiplicativeBT_inclAdd_def]
  exact h

/-- Naturality of `constantEtaleLevelCartierDualIso` intertwining the Cartier dual of
`constantEtaleBT.inclAdd` with `multiplicativeBT.proj`. -/
theorem constantEtaleLevelCartierDualIso_naturality_inclAdd (d n m : ℕ) :
    (cartierDualFunctor R).map ((constantEtaleBT R p d).inclAdd n m).op ≫
        (constantEtaleLevelCartierDualIso R p d n).hom =
      (constantEtaleLevelCartierDualIso R p d (n + m)).hom ≫
        eqToHom (congrArg (multiplicativeBT R p d).level (Nat.add_comm n m)) ≫
          (multiplicativeBT R p d).proj m n := by
  have h := constCartierDualIso_naturality R (pPowerEmbed.{u} p d n m)
  have hRHS : diagGroupMap R (pPowerEmbed.{u} p d n m) =
      eqToHom (congrArg (multiplicativeBT R p d).level (Nat.add_comm n m)) ≫
        diagGroupMap R (pPowerEmbedRight.{u} p d m n) := by
    have hemb : pPowerEmbed.{u} p d n m =
        pPowerEmbedRight.{u} p d m n ≫
          eqToHom (congrArg (pPowerFGCommGrp.{u} p d) (Nat.add_comm m n)) := by
      simp [pPowerEmbedRight]
    rw [hemb, diagGroupMap_comp, diagGroupMap_eqToHom_level R p d (Nat.add_comm m n)]
    rfl
  rw [hRHS] at h
  rw [constantEtaleBT_inclAdd_def]
  exact h

/-- Naturality of `constantEtaleLevelCartierDualIso` intertwining the Cartier dual of
`constantEtaleBT.incl` with `multiplicativeBT.proj 1 n`. -/
theorem constantEtaleLevelCartierDualIso_naturality_incl (d n : ℕ) :
    (cartierDualFunctor R).map ((constantEtaleBT R p d).incl n).op ≫
        (constantEtaleLevelCartierDualIso R p d n).hom =
      (constantEtaleLevelCartierDualIso R p d (n + 1)).hom ≫
        eqToHom (congrArg (multiplicativeBT R p d).level (Nat.add_comm n 1)) ≫
          (multiplicativeBT R p d).proj 1 n := by
  have h := constantEtaleLevelCartierDualIso_naturality_inclAdd R p d n 1
  have h1 : (constantEtaleBT R p d).inclAdd n 1 = (constantEtaleBT R p d).incl n :=
    inclAdd_one _ n
  rwa [h1] at h

end CartierDualityNaturality

end PaperLib.BarsottiTate
