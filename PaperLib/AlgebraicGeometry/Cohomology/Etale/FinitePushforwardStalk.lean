/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Idempotents
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleDegreeZero
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Semiperfect
public import TauCeti.RingTheory.StrictHenselization.Local

import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.SpreadingOutEtale
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Henselian.Section
import TauCeti.RingTheory.Henselian.Semiperfect
import TauCeti.RingTheory.StrictHenselization.Etale
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.Lift
import TauCeti.RingTheory.StrictHenselization.Map
import TauCeti.RingTheory.StrictHenselization.MaximalIdeal
import TauCeti.RingTheory.StrictHenselization.SmallModel

/-!
# Explicit Stalk Formula for Finite Pushforwards on the Small Étale Site (SGA 4 VIII §5.5)

This module proves the explicit stalk formula for finite morphisms on the small étale site
`Scheme.smallEtaleTopology` (SGA 4, Exposé VIII, §5.5):

* **Idempotent corner decomposition**: `cornerCompress`, `ker_cornerCompress`,
  `cornerCompress_surjective`, `isOpenImmersion_specCorner`, `range_specCorner_cover`, and
  `isEmpty_pullback_specCorner`, identifying a complete family of orthogonal idempotents in a
  commutative ring `B` with a finite clopen disjoint covering of `Spec B`.
* **Finite local algebras over strictly Henselian local rings**: `strictHenselian_of_finite_local`.
* **Strict Henselization lifting**: `existsUnique_strictHenselization_lift`, `finiteStalkLiftMap`,
  and `finiteStalkLiftMap_proj`.
* **SGA 4 VIII §5.5 explicit finite pushforward stalk isomorphism**: `finiteStalkToStrictLocal` and
  `finitePushforwardStalkIsoStrictLocal`, showing that for any finite morphism `f : X ⟶ Y`, affine
  open `ι : Spec R ↪ Y`, geometric point `y = Spec Ω ⟶ Spec R ⟶ Y`, and abelian small-étale sheaf
  `F` on `X`, the canonical comparison map `(f_* F)_y ⟶ Γ(X ×_Y Spec O^{sh}_{R, Ω}, p^* F)` is an
  isomorphism.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4*, Tome 2, Exposé VIII §5 (LNM 270, 1972).
* J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980, Ch. II §3.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open Category (assoc id_comp comp_id)
open scoped AlgebraicGeometry.Scheme

universe u

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology AddCommGrpCat.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev crH := @CommRingCat.ofHom.{u}

private abbrev oMk := @MorphismProperty.Over.homMk

private abbrev etMk := @Scheme.Etale.mk.{u}

private abbrev ptEt := @Scheme.pointSmallEtale.{u}

private abbrev eB {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePullback Ab.{u}

private abbrev eF {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtalePushforward Ab.{u}

private abbrev eA {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleAdjunction Ab.{u}

private abbrev sbc {X Y : Scheme.{u}} (f : X ⟶ Y) := f.smallEtaleBaseChange

private abbrev sbcP {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f

private abbrev pbI {X Y : Scheme.{u}} (f : X ⟶ Y) :=
  PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f

/-! ### Section 1: Idempotent Corners and Finite Local Algebras -/

section IdempotentCorners

/-- Canonical surjective ring homomorphism `B →+* he.Corner` sending `x` to `e * x * e`. -/
@[expose] def cornerCompress {B : Type u} [CommRing B] {e : B} (he : IsIdempotentElem e) :
    B →+* he.Corner where
  toFun := he.compress
  map_one' := Subtype.ext (by simp [he.eq])
  map_mul' x y := Subtype.ext (by
    rw [he.val_compress]; change e * (x * y) * e = (he.compress x).1 * (he.compress y).1
    rw [he.val_compress, he.val_compress]
    calc e * (x * y) * e = (e * e) * (x * y) * (e * e) := by rw [he.eq]
      _ = (e * x * e) * (e * y * e) := by ring)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    rw [he.val_compress]; change e * (x + y) * e = (he.compress x).1 + (he.compress y).1
    rw [he.val_compress, he.val_compress]; ring)

/-- The kernel of `cornerCompress he` is the principal ideal generated by `1 - e`. -/
theorem ker_cornerCompress {B : Type u} [CommRing B] {e : B} (he : IsIdempotentElem e) :
    RingHom.ker (cornerCompress he) = Ideal.span {1 - e} := by
  ext x; simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
  rw [show (cornerCompress he x = 0) ↔ (cornerCompress he x).1 = (0 : B) from Subtype.ext_iff,
    show (cornerCompress he x).1 = e * x * e from he.val_compress x]
  exact ⟨fun hx ↦ ⟨x, by linear_combination hx - x * he.eq⟩,
    fun ⟨c, hc⟩ ↦ by subst hc; linear_combination -c * e * he.eq⟩

/-- `cornerCompress he : B →+* he.Corner` is surjective. -/
theorem cornerCompress_surjective {B : Type u} [CommRing B] {e : B}
    (he : IsIdempotentElem e) : Function.Surjective (cornerCompress he) :=
  fun y ↦ ⟨y.1, he.compress_val y⟩

/-- The induced morphism `Spec (he.Corner) ⟶ Spec B` is an open immersion. -/
theorem isOpenImmersion_specCorner {B : Type u} [CommRing B] {e : B} (he : IsIdempotentElem e) :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom (cornerCompress he))) :=
  (isOpenImmersion_SpecMap_iff_of_surjective _ (cornerCompress_surjective he)).mpr
    ⟨1 - e, he.one_sub, ker_cornerCompress he⟩

/-- The open immersions `Spec ((he.idem i).Corner) ⟶ Spec B` of a complete orthogonal family of
idempotents jointly cover `Spec B`. -/
theorem range_specCorner_cover {B : Type u} [CommRing B] {n : ℕ} {e : Fin n → B}
    (he : CompleteOrthogonalIdempotents e) :
    ⋃ i : Fin n, Set.range (Spec.map (CommRingCat.ofHom (cornerCompress (he.idem i)))) =
      Set.univ := by
  ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hnot : ∃ i, e i ∉ p.asIdeal := by
    by_contra! hall; exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (he.complete ▸
      Ideal.sum_mem p.asIdeal fun i _ ↦ hall i))
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i, (_root_.range_comap_of_surjective _ _
    (cornerCompress_surjective (he.idem i))).symm ▸ ?_⟩
  change RingHom.ker (cornerCompress (he.idem i)) ≤ p.asIdeal
  rw [ker_cornerCompress (he.idem i), Ideal.span_singleton_le_iff_mem]
  exact (p.isPrime.mem_or_mem (by
    rw [show e i * (1 - e i) = 0 by linear_combination -(he.idem i).eq]; exact p.asIdeal.zero_mem
    )).resolve_left hi

/-- Distinct corners `i ≠ j` of a complete orthogonal family of idempotents have empty fiber
product over `Spec B`. -/
theorem isEmpty_pullback_specCorner {B : Type u} [CommRing B] {n : ℕ} {e : Fin n → B}
    (he : CompleteOrthogonalIdempotents e) {i j : Fin n} (hij : i ≠ j) :
    IsEmpty (Limits.pullback (Spec.map (CommRingCat.ofHom (cornerCompress (he.idem i))))
      (Spec.map (CommRingCat.ofHom (cornerCompress (he.idem j)))) : Scheme.{u}) := ⟨fun z ↦ by
  let fi := Spec.map (crH (cornerCompress (he.idem i)))
  let fj := Spec.map (crH (cornerCompress (he.idem j)))
  let p : PrimeSpectrum B := (pullback.fst fi fj ≫ fi) z
  have hpi : p ∈ Set.range (PrimeSpectrum.comap (cornerCompress (he.idem i))) := ⟨_, rfl⟩
  have hpj : p ∈ Set.range (PrimeSpectrum.comap (cornerCompress (he.idem j))) :=
    ⟨pullback.snd fi fj z,
      cA (fun φ : pullback fi fj ⟶ Spec (.of B) ↦ φ z) pullback.condition.symm⟩
  rw [_root_.range_comap_of_surjective _ _ (cornerCompress_surjective (he.idem i)),
    ker_cornerCompress] at hpi
  rw [_root_.range_comap_of_surjective _ _ (cornerCompress_surjective (he.idem j)),
    ker_cornerCompress] at hpj
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by
    rw [show (1 : B) = (1 - e i) + e i * (1 - e j) + e i * e j by ring, he.ortho hij, add_zero]
    exact p.asIdeal.add_mem (hpi (Ideal.subset_span rfl))
      (p.asIdeal.mul_mem_left (e i) (hpj (Ideal.subset_span rfl)))))⟩

/-- Every finite local algebra `B` over a strictly Henselian local ring `A` is itself strictly
Henselian local, and `algebraMap A B` is a local ring homomorphism. -/
theorem strictHenselian_of_finite_local {A B : Type u} [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] [CommRing B] [IsLocalRing B] [Algebra A B]
    [Module.Finite A B] :
    HenselianLocalRing B ∧ IsSepClosed (IsLocalRing.ResidueField B) ∧
      IsLocalHom (algebraMap A B) := by
  have hH : HenselianLocalRing B := TauCeti.HenselianLocalRing.of_finite A B
  have hLoc : IsLocalHom (algebraMap A B) := IsLocalHom.mk fun a ha ↦ by
    by_contra hna
    have hcomap := Ideal.comap_eq_maximalIdeal_of_isIntegral (R := A)
      (IsLocalRing.maximalIdeal B)
    have ha_m : a ∈ Ideal.comap (algebraMap A B) (IsLocalRing.maximalIdeal B) := by
      rw [hcomap]; exact (IsLocalRing.mem_maximalIdeal a).mpr hna
    exact (IsLocalRing.notMem_maximalIdeal.mpr ha) ha_m
  let _ : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    (IsLocalRing.ResidueField.map (algebraMap A B)).toAlgebra
  have : Algebra.IsAlgebraic (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) :=
    ⟨fun y ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨p, hpm, hpb⟩ := Algebra.IsIntegral.isIntegral (R := A) b
      refine ⟨p.map (IsLocalRing.residue A), (hpm.map _).ne_zero, ?_⟩
      change Polynomial.eval₂ (algebraMap (IsLocalRing.ResidueField A) _)
        (IsLocalRing.residue B b) (p.map (IsLocalRing.residue A)) = 0
      have hcomp : (algebraMap (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B)).comp
          (IsLocalRing.residue A) = (IsLocalRing.residue B).comp (algebraMap A B) :=
        RingHom.ext fun a ↦ IsLocalRing.ResidueField.map_residue (algebraMap A B) a
      rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hpb, map_zero]⟩
  exact ⟨hH, isSepClosed_of_isAlgebraic (IsLocalRing.ResidueField A) _, hLoc⟩

end IdempotentCorners

/-! ### Section 2: Strict Henselization Lifting and SGA 4 VIII §5.5 Stalk Formula -/

section FinitePushforwardStalkFormula

/-- Every étale neighbourhood `(V, v)` of a geometric point `Spec Ω ⟶ Spec R ⟶ Y` lifts uniquely
to a morphism `Spec O^{sh}_{R, Ω} ⟶ V` compatible with the base and the geometric point. -/
theorem existsUnique_strictHenselization_lift {Y : Scheme.{u}} {R Ω : Type u} [CommRing R]
    [Field Ω] [Algebra R Ω] (ι : Spec (.of R) ⟶ Y) (V : Y.Etale) (v : Spec (.of Ω) ⟶ V.left)
    (hv : v ≫ V.hom = Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι) :
    ∃! σ : Spec (.of (TauCeti.StrictHenselization.algebra R Ω)) ⟶ V.left,
      σ ≫ V.hom =
        Spec.map (CommRingCat.ofHom
          (algebraMap R (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι ∧
      Spec.map (CommRingCat.ofHom (TauCeti.StrictHenselization.toTarget R Ω).toRingHom) ≫
        σ = v := by
  let Rsh := TauCeti.StrictHenselization.algebra R Ω
  let t := Spec.map (crH (TauCeti.StrictHenselization.toTarget R Ω).toRingHom)
  have ht_pt : t default = IsLocalRing.closedPoint Rsh := PrimeSpectrum.ext <| by
    change Ideal.comap (TauCeti.StrictHenselization.toTarget R Ω).toRingHom ⊥ =
      IsLocalRing.maximalIdeal Rsh
    rw [← RingHom.ker_eq_comap_bot]
    exact TauCeti.StrictHenselization.ker_toTarget_eq_maximalIdeal R Ω
  obtain ⟨B, _, _, _, pt, m, hm_w, hm_v⟩ := exists_affineEtale_nbhd ι V v hv
  obtain ⟨hAlg, hhAlg⟩ := (TauCeti.StrictHenselization.toTarget_comp_bijective R Ω B).2 pt
  let σ : Spec (.of Rsh) ⟶ V.left := Spec.map (crH hAlg.toRingHom) ≫ m
  have hσ_w : σ ≫ V.hom = Spec.map (crH (algebraMap R Rsh)) ≫ ι := by
    rw [assoc, hm_w, ← assoc, ← Spec.map_comp]; congr 1
    apply cA Spec.map; apply CommRingCat.hom_ext; ext r; exact hAlg.commutes r
  have hσ_t : t ≫ σ = v := by
    rw [← assoc, ← Spec.map_comp, ← hm_v]; congr 1
    apply cA Spec.map; apply CommRingCat.hom_ext; ext b; exact DFunLike.congr_fun hhAlg b
  exact ⟨σ, ⟨hσ_w, hσ_t⟩, fun σ' ⟨h1, h2⟩ ↦ eq_of_etale_localRing_closedPoint V.hom t ht_pt
    (h1.trans hσ_w.symm) (h2.trans hσ_t.symm)⟩

private lemma pbI_inv_fst' {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}}
    (u : T ⟶ pullback f V.hom) :
    (u ≫ (pbI f V).inv) ≫ ((sbc f).obj V).hom = u ≫ pullback.fst f V.hom := by
  rw [assoc, ← PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f V,
    Iso.inv_hom_id_assoc]

private lemma pbI_inv_snd' {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) {T : Scheme.{u}}
    (u : T ⟶ pullback f V.hom) :
    (u ≫ (pbI f V).inv) ≫ sbcP f V = u ≫ pullback.snd f V.hom := by
  dsimp only [sbcP]
  rw [assoc, ← PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd f V,
    Iso.inv_hom_id_assoc]

private lemma isPullback_sbc {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Etale) :
    IsPullback ((sbc f).obj V).hom (sbcP f V) f V.hom :=
  IsPullback.of_iso (IsPullback.of_hasPullback f V.hom) (pbI f V).symm (Iso.refl _)
    (Iso.refl _) (Iso.refl _)
    ((comp_id _).trans ((Iso.eq_inv_comp (pbI f V)).mpr
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f V)))
    ((comp_id _).trans ((Iso.eq_inv_comp (pbI f V)).mpr
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_snd f V)))
    (by simp) (by simp)

/-- Canonical lift of an étale neighbourhood `(V, v)` of `y = Spec Ω ⟶ Spec R ⟶ Y` to a morphism
in the small étale site of `X ×_Y Spec O^{sh}_{R, Ω}`. -/
@[expose] def finiteStalkLiftMap {X Y : Scheme.{u}} (f : X ⟶ Y) {R Ω : Type u} [CommRing R]
    [Field Ω] [Algebra R Ω] [IsSepClosed Ω] (ι : Spec (.of R) ⟶ Y) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι)).fiber.obj V) :
    let ysh := Spec.map (CommRingCat.ofHom
      (algebraMap R (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι
    Scheme.Etale.mk (𝟙 (pullback f ysh)) ⟶
      (pullback.fst f ysh).smallEtaleBaseChange.obj (f.smallEtaleBaseChange.obj V) :=
  let A := TauCeti.StrictHenselization.algebra R Ω
  let ysh : Spec (.of A) ⟶ Y := Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ ι
  let X_A := pullback f ysh
  let p : X_A ⟶ X := pullback.fst f ysh
  let σ : Spec (.of A) ⟶ V.left :=
    (existsUnique_strictHenselization_lift ι V v.left (Over.w v)).choose
  have hσ : σ ≫ V.hom = ysh :=
    (existsUnique_strictHenselization_lift ι V v.left (Over.w v)).choose_spec.1.1
  let mV : X_A ⟶ (f.smallEtaleBaseChange.obj V).left :=
    pullback.lift p (pullback.snd f ysh ≫ σ)
      (pullback.condition.trans ((assoc _ _ _).trans (congrArg (pullback.snd f ysh ≫ ·) hσ.symm))) ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback f V).inv
  have hmV : mV ≫ (f.smallEtaleBaseChange.obj V).hom = p :=
    (assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).mpr
        (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst f V).symm)).trans
        (pullback.lift_fst _ _ _)
  MorphismProperty.Over.homMk
    (pullback.lift (𝟙 X_A) mV ((id_comp p).trans hmV.symm) ≫
      (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback p
        (f.smallEtaleBaseChange.obj V)).inv)
    ((assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).mpr
        (PaperLib.EtaleCohomology.smallEtaleBaseChangeIsoPullback_hom_fst p
          (f.smallEtaleBaseChange.obj V)).symm)).trans (pullback.lift_fst _ _ _))
    trivial

/-- Projection formula for `finiteStalkLiftMap` along the iterated base-change projections. -/
theorem finiteStalkLiftMap_proj {X Y : Scheme.{u}} (f : X ⟶ Y) {R Ω : Type u} [CommRing R]
    [Field Ω] [Algebra R Ω] [IsSepClosed Ω] (ι : Spec (.of R) ⟶ Y) (V : Y.Etale)
    (v : (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι)).fiber.obj V) :
    (finiteStalkLiftMap f ι V v).left ≫
        PaperLib.EtaleCohomology.smallEtaleBaseChangeProj
          (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R
            (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι)) (f.smallEtaleBaseChange.obj V) ≫
        PaperLib.EtaleCohomology.smallEtaleBaseChangeProj f V =
      pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R
        (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι) ≫
        (existsUnique_strictHenselization_lift ι V v.left (Over.w v)).choose := by
  let A := TauCeti.StrictHenselization.algebra R Ω
  let ysh : Spec (.of A) ⟶ Y := Spec.map (crH (algebraMap R A)) ≫ ι
  let p := pullback.fst f ysh
  dsimp only [finiteStalkLiftMap]
  exact (assoc _ _ _).symm.trans <|
    (cA (· ≫ sbcP f V) ((pbI_inv_snd' p ((sbc f).obj V) _).trans
      (pullback.lift_snd _ _ _))).trans <|
      (pbI_inv_snd' f V _).trans (pullback.lift_snd _ _ _)

private lemma finiteStalkLiftMap_nat {X Y : Scheme.{u}} (f : X ⟶ Y) {R Ω : Type u} [CommRing R]
    [Field Ω] [Algebra R Ω] [IsSepClosed Ω] (ι : Spec (.of R) ⟶ Y)
    {V W : Y.Etale} (φ : V ⟶ W)
    (v : (ptEt (Spec.map (crH (algebraMap R Ω)) ≫ ι)).fiber.obj V) :
    finiteStalkLiftMap f ι V v ≫
        (sbc (pullback.fst f (Spec.map (crH (algebraMap R
          (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι))).map ((sbc f).map φ) =
      finiteStalkLiftMap f ι W
        ((ptEt (Spec.map (crH (algebraMap R Ω)) ≫ ι)).fiber.map φ v) := by
  let A := TauCeti.StrictHenselization.algebra R Ω
  let ysh : Spec (.of A) ⟶ Y := Spec.map (crH (algebraMap R A)) ≫ ι
  let p := pullback.fst f ysh
  have hσ_nat :
      (existsUnique_strictHenselization_lift ι V v.left (Over.w v)).choose ≫ φ.left =
      (existsUnique_strictHenselization_lift ι W
        ((ptEt (Spec.map (crH (algebraMap R Ω)) ≫ ι)).fiber.map φ v).left (Over.w _)).choose :=
    (existsUnique_strictHenselization_lift ι W _ (Over.w _)).choose_spec.2 _
      ⟨(assoc _ _ _).trans <| (cA (_ ≫ ·) (MorphismProperty.Over.w φ)).trans
        (existsUnique_strictHenselization_lift ι V v.left (Over.w v)).choose_spec.1.1,
       (assoc _ _ _).symm.trans (cA (· ≫ φ.left)
        (existsUnique_strictHenselization_lift ι V v.left (Over.w v)).choose_spec.1.2)⟩
  refine PaperLib.EtaleCohomology.smallEtaleBaseChange_hom_ext p ?_
  refine PaperLib.EtaleCohomology.smallEtaleBaseChange_scheme_hom_ext f W ?_ ?_
  · exact (assoc (finiteStalkLiftMap f ι V v).left ((sbc p).map ((sbc f).map φ)).left
        (sbcP p ((sbc f).obj W) ≫ sbcP f W)).trans <|
      (cA ((finiteStalkLiftMap f ι V v).left ≫ ·)
        ((PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj_assoc p ((sbc f).map φ)
          (sbcP f W)).trans <| cA (sbcP p ((sbc f).obj V) ≫ ·)
          (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj f φ))).trans <|
      (cA ((finiteStalkLiftMap f ι V v).left ≫ ·) (assoc _ _ φ.left).symm).trans <|
      (assoc (finiteStalkLiftMap f ι V v).left _ φ.left).symm.trans <|
      (cA (· ≫ φ.left) (finiteStalkLiftMap_proj f ι V v)).trans <|
      (assoc (pullback.snd f ysh) _ φ.left).trans <|
      (cA (pullback.snd f ysh ≫ ·) hσ_nat).trans <|
      (finiteStalkLiftMap_proj f ι W _).symm.trans (assoc _ _ _).symm
  · have hw {Z : Y.Etale} (γ : etMk (𝟙 (pullback f ysh)) ⟶ (sbc p).obj ((sbc f).obj Z)) :
        (γ.left ≫ sbcP p ((sbc f).obj Z)) ≫ ((sbc f).obj Z).hom =
          (etMk (𝟙 (pullback f ysh))).hom ≫ p :=
      (assoc γ.left _ _).trans <| (cA (γ.left ≫ ·)
        (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom p ((sbc f).obj Z))).trans <|
        (assoc γ.left _ p).symm.trans (cA (· ≫ p) (MorphismProperty.Over.w γ))
    exact (hw _).trans (hw _).symm

/-- Canonical comparison morphism from the stalk `(f_* F)_y` at a geometric point
`y = Spec Ω ⟶ Spec R ⟶ Y` to global sections `Γ(X ×_Y Spec O^{sh}_{R, Ω}, p^* F)`. -/
@[expose] def finiteStalkToStrictLocal {X Y : Scheme.{u}} (f : X ⟶ Y) {R Ω : Type u} [CommRing R]
    [Field Ω] [Algebra R Ω] [IsSepClosed Ω] (ι : Spec (.of R) ⟶ Y)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι)).sheafFiber.obj
        ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F) ⟶
      (((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R
        (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι)).smallEtalePullback
        AddCommGrpCat.{u}).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 _))) :=
  let y := Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι
  let ysh := Spec.map (CommRingCat.ofHom
    (algebraMap R (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι
  let p := pullback.fst f ysh
  (Scheme.pointSmallEtale y).presheafFiberDesc
    (P := ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F).obj)
    (fun V v ↦
      ((p.smallEtaleAdjunction AddCommGrpCat.{u}).unit.app F).hom.app
        (op (f.smallEtaleBaseChange.obj V)) ≫
      ((p.smallEtalePullback AddCommGrpCat.{u}).obj F).obj.map (finiteStalkLiftMap f ι V v).op)
    fun {V W} φ v ↦ by
      let uA (Z : X.Etale) : F.obj.obj (op Z) ⟶
          ((eB p).obj F).obj.obj (op ((sbc p).obj Z)) :=
        ((eA p).unit.app F).hom.app (op Z)
      have hnat : F.obj.map ((sbc f).map φ).op ≫ uA ((sbc f).obj V) =
          uA ((sbc f).obj W) ≫ ((eB p).obj F).obj.map ((sbc p).map ((sbc f).map φ)).op :=
        ((eA p).unit.app F).hom.naturality ((sbc f).map φ).op
      exact (assoc _ _ _).symm.trans <| (cA (· ≫ _) hnat).trans <| (assoc _ _ _).trans <|
        cA (uA ((sbc f).obj W) ≫ ·) <| (((eB p).obj F).obj.map_comp _ _).symm.trans <|
          (cA ((eB p).obj F).obj.map op_comp.symm).trans <|
            cA (fun m ↦ ((eB p).obj F).obj.map m.op) (finiteStalkLiftMap_nat f ι φ v)

private lemma finiteStalkToStrictLocal_injective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω] [IsSepClosed Ω]
    (ι : Spec (.of R) ⟶ Y) (F : EtSh.{u} X) :
    Function.Injective (finiteStalkToStrictLocal (Ω := Ω) f ι F) := by
  let y := Spec.map (crH (algebraMap R Ω)) ≫ ι
  let A := TauCeti.StrictHenselization.algebra R Ω
  let ysh : Spec (.of A) ⟶ Y := Spec.map (crH (algebraMap R A)) ≫ ι
  let X_A := pullback f ysh
  let p : X_A ⟶ X := pullback.fst f ysh
  let qA : X_A ⟶ Spec (.of A) := pullback.snd f ysh
  let Φ := ptEt y
  refine (injective_iff_map_eq_zero _).mpr fun germ hgerm ↦ ?_
  obtain ⟨V, v, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective germ
  have hs0 : ((eB p).obj F).obj.map (finiteStalkLiftMap f ι V v).op
      (((eA p).unit.app F).hom.app (op ((sbc f).obj V)) s) = 0 := by
    have h1 : finiteStalkToStrictLocal (Ω := Ω) f ι F
        (Φ.toPresheafFiber V v ((eF f).obj F).obj s) =
        ((eB p).obj F).obj.map (finiteStalkLiftMap f ι V v).op
          (((eA p).unit.app F).hom.app (op ((sbc f).obj V)) s) :=
      cH (Φ.toPresheafFiber_presheafFiberDesc (P := ((eF f).obj F).obj) _ _ V v) s
    exact h1.symm.trans hgerm
  let vL : Spec (.of Ω) ⟶ V.left := v.left
  let σ : Spec (.of A) ⟶ V.left :=
    (existsUnique_strictHenselization_lift ι V vL (Over.w v)).choose
  have hσ_w : σ ≫ V.hom = ysh :=
    (existsUnique_strictHenselization_lift ι V vL (Over.w v)).choose_spec.1.1
  have hσ_t : Spec.map (crH (TauCeti.StrictHenselization.toTarget R Ω).toRingHom) ≫ σ = vL :=
    (existsUnique_strictHenselization_lift ι V vL (Over.w v)).choose_spec.1.2
  let XV := ((sbc f).obj V).left
  let fV : XV ⟶ V.left := sbcP f V
  have hpbV : IsPullback ((sbc f).obj V).hom fV f V.hom := isPullback_sbc f V
  have : IsFinite fV := MorphismProperty.of_isPullback hpbV inferInstance
  have : UniversallyClosed fV := inferInstance
  have hClosed : IsClosedMap fV := fV.isClosedMap
  have hvan (z : XV) (hz : fV z = vL default) :
      ∃ (W : X.Etale) (g : W ⟶ (sbc f).obj V),
        z ∈ Set.range g.left ∧ F.obj.map g.op s = 0 := by
    let mV : X_A ⟶ ((sbc f).obj V).left :=
      pullback.lift p (qA ≫ σ) (by rw [pullback.condition, assoc, hσ_w]) ≫ (pbI f V).inv
    have hmV_fV : mV ≫ fV = qA ≫ σ := (pbI_inv_snd' f V _).trans (pullback.lift_snd _ _ _)
    have hmV_hom : mV ≫ ((sbc f).obj V).hom = p :=
      (pbI_inv_fst' f V _).trans (pullback.lift_fst _ _ _)
    have hmV_pb : IsPullback mV qA fV σ := IsPullback.of_right
      (by simpa [hmV_hom, hσ_w] using IsPullback.of_hasPullback f ysh) hmV_fV hpbV
    have ht_pt : σ (IsLocalRing.closedPoint A) = vL default := by
      have ht : Spec.map (crH (TauCeti.StrictHenselization.toTarget R Ω).toRingHom) default =
          IsLocalRing.closedPoint A := PrimeSpectrum.ext <| by
        change Ideal.comap (TauCeti.StrictHenselization.toTarget R Ω).toRingHom ⊥ =
          IsLocalRing.maximalIdeal A
        rw [← RingHom.ker_eq_comap_bot]
        exact TauCeti.StrictHenselization.ker_toTarget_eq_maximalIdeal R Ω
      rw [← ht]; exact cA (fun φ : Spec (.of Ω) ⟶ V.left ↦ φ default) hσ_t
    obtain ⟨xA, hxA_m, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback (f := fV) (g := σ) z (IsLocalRing.closedPoint A)
        (hz.trans ht_pt.symm)
    let xA' : X_A := hmV_pb.isoPullback.inv xA
    have hxA'_m : mV xA' = z :=
      (cA (fun φ : pullback fV σ ⟶ XV ↦ φ xA) (IsPullback.isoPullback_inv_fst hmV_pb)).trans hxA_m
    let Ωx := AlgebraicClosure (X_A.residueField xA')
    let uA : Spec (.of Ωx) ⟶ X_A :=
      Spec.map (crH (algebraMap (X_A.residueField xA') Ωx)) ≫ X_A.fromSpecResidueField xA'
    have huA : uA default = xA' := (Scheme.fromSpecResidueField_apply xA' _).trans rfl
    have h0st : (ptEt uA).toPresheafFiber (etMk (𝟙 X_A)) (Over.homMk uA (comp_id uA))
        ((eB p).obj F).obj (((eB p).obj F).obj.map (finiteStalkLiftMap f ι V v).op
          (((eA p).unit.app F).hom.app (op ((sbc f).obj V)) s)) = 0 := by
      rw [hs0, map_zero]
    let stIso := smallEtalePullbackStalkObjIso p uA F
    have h1 : (ptEt (uA ≫ p)).toPresheafFiber ((sbc f).obj V)
        (Over.homMk (((ptEt uA).fiber.map (finiteStalkLiftMap f ι V v)
          (Over.homMk uA (comp_id uA))).left ≫ sbcP p ((sbc f).obj V)) _) F.obj s = 0 :=
      (smallEtalePullbackStalkObjIso_hom_toPresheafFiber p uA F ((sbc f).obj V) _ s).symm.trans <|
        (cA stIso.hom <| (cH ((ptEt uA).toPresheafFiber_w (finiteStalkLiftMap f ι V v)
          (Over.homMk uA (comp_id uA)) ((eB p).obj F).obj) _).symm.trans h0st).trans
          (map_zero stIso.hom.hom)
    have hlift_mV : (finiteStalkLiftMap f ι V v).left ≫ sbcP p ((sbc f).obj V) = mV :=
      PaperLib.EtaleCohomology.smallEtaleBaseChange_scheme_hom_ext f V
        ((assoc _ _ _).trans <| (finiteStalkLiftMap_proj f ι V v).trans hmV_fV.symm)
        ((assoc _ _ _).trans <|
          (cA (_ ≫ ·) (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom p
            ((sbc f).obj V))).trans <|
          (assoc _ _ p).symm.trans <|
          (cA (· ≫ p) (MorphismProperty.Over.w (finiteStalkLiftMap f ι V v))).trans <|
          (id_comp p).trans hmV_hom.symm)
    let uV : (ptEt (uA ≫ p)).fiber.obj ((sbc f).obj V) :=
      Over.homMk (uA ≫ mV) ((assoc uA mV _).trans (cA (uA ≫ ·) hmV_hom))
    have h2 : (ptEt (uA ≫ p)).toPresheafFiber ((sbc f).obj V) uV F.obj s = 0 :=
      (cA (fun u ↦ (ptEt (uA ≫ p)).toPresheafFiber ((sbc f).obj V) u F.obj s) <|
        Over.OverMorphism.ext <| ((assoc uA (finiteStalkLiftMap f ι V v).left
          (sbcP p ((sbc f).obj V))).trans (cA (uA ≫ ·) hlift_mV)).symm).trans h1
    obtain ⟨W, g, w, hw, hzero⟩ := ((ptEt (uA ≫ p)).toPresheafFiber_eq_iff' ((sbc f).obj V)
      uV s 0).mp (h2.trans (map_zero _).symm)
    let wL : Spec (.of Ωx) ⟶ W.left := w.left
    refine ⟨W, g, ⟨wL default, ?_⟩, hzero.trans (map_zero _)⟩
    exact (cA (fun φ : Over.mk (uA ≫ p) ⟶ _ ↦ φ.left (default : Spec (.of Ωx))) hw).trans <| by
      change mV (uA default) = z; rw [huA, hxA'_m]
  let Uset : Set XV := ⋃ (p : { z : XV // fV z = vL default }),
    Set.range (hvan p.1 p.2).choose_spec.choose.left
  have hUopen : IsOpen Uset := isOpen_iUnion fun p ↦
    (hvan p.1 p.2).choose_spec.choose.left.isOpenMap.isOpen_range
  let Zclosed : Set V.left := fV '' Usetᶜ
  have hZclosed : IsClosed Zclosed := hClosed Usetᶜ hUopen.isClosed_compl
  have hv_notMem : vL default ∉ Zclosed := by
    rintro ⟨z, hzU, hfz⟩
    exact hzU (Set.mem_iUnion.mpr ⟨⟨z, hfz⟩, (hvan z hfz).choose_spec.choose_spec.1⟩)
  let V'open : V.left.Opens := ⟨Zclosedᶜ, hZclosed.isOpen_compl⟩
  let ιV' := V.left.ofRestrict V'open.isOpenEmbedding
  have hιV' : IsOpenImmersion ιV' := IsOpenImmersion.ofRestrict V.left V'open.isOpenEmbedding
  let V' : Y.Etale := etMk (ιV' ≫ V.hom)
  let gV' : V' ⟶ V := oMk ιV' rfl trivial
  have hsub_v : Set.range vL ⊆ Set.range ιV' := fun _ ⟨pt, hpt⟩ ↦ by
    rw [← hpt, Subsingleton.elim pt default]; exact ⟨⟨vL default, hv_notMem⟩, rfl⟩
  let vLift : Spec (.of Ω) ⟶ V'.left := @IsOpenImmersion.lift _ _ _ ιV' vL hιV' hsub_v
  have hvLift : vLift ≫ ιV' = vL := @IsOpenImmersion.lift_fac _ _ _ ιV' vL hιV' hsub_v
  let v' : Φ.fiber.obj V' := Over.homMk vLift
    ((assoc vLift ιV' V.hom).symm.trans <| (cA (· ≫ V.hom) hvLift).trans (Over.w v))
  have hgv' : Φ.fiber.map gV' v' = v := Over.OverMorphism.ext hvLift
  have hres0 : ((eF f).obj F).obj.map gV'.op s = 0 := by
    let idx := { z : XV // fV z = vL default }
    let Wi (a : idx) : X.Etale := pullback ((sbc f).map gV') (hvan a.1 a.2).choose_spec.choose
    let gi (a : idx) : Wi a ⟶ (sbc f).obj V' := pullback.fst _ _
    have hcov' : ⋃ a : idx, Set.range (gi a).left = Set.univ := by
      ext w; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      let z := ((sbc f).map gV').left w
      have hzU : z ∈ Uset := by
        by_contra hnot
        have hmem : fV z ∈ (V'open : Set V.left) := by
          have hsq := cA (fun φ : ((sbc f).obj V').left ⟶ V.left ↦ φ w)
            (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj f gV')
          change fV z = ιV' (sbcP f V' w) at hsq
          rw [hsq]; exact (sbcP f V' w).2
        exact hmem ⟨z, hnot, rfl⟩
      obtain ⟨a, y, hy⟩ := Set.mem_iUnion.mp hzU
      let eP := PreservesPullback.iso (Scheme.Etale.forget X ⋙ Over.forget X)
        ((sbc f).map gV') (hvan a.1 a.2).choose_spec.choose
      obtain ⟨pt, hpt1, _⟩ := Scheme.Pullback.exists_preimage_pullback w y hy.symm
      refine ⟨a, eP.inv pt, ?_⟩
      have hfst : eP.inv ≫ (gi a).left =
          pullback.fst ((sbc f).map gV').left (hvan a.1 a.2).choose_spec.choose.left :=
        (Iso.inv_comp_eq eP).mpr (PreservesPullback.iso_hom_fst
          (Scheme.Etale.forget X ⋙ Over.forget X) ((sbc f).map gV')
          (hvan a.1 a.2).choose_spec.choose).symm
      exact (cA (fun φ : pullback ((sbc f).map gV').left (hvan a.1 a.2).choose_spec.choose.left ⟶
        ((sbc f).obj V').left ↦ φ pt) hfst).trans hpt1
    let sF : F.obj.obj (op ((sbc f).obj V)) := s
    have hsh : Presieve.IsSheafFor (F.obj ⋙ forget Ab.{u}) (Presieve.ofArrows Wi gi) :=
      (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff (Presieve.ofArrows Wi gi) F.obj).mpr
        fun E ↦ (Presieve.isSheafFor_iff_generate _).2 (F.property E.unop _
          ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr hcov'))
    have hres_zero (a : idx) : F.obj.map (gi a).op (F.obj.map ((sbc f).map gV').op sF) = 0 := by
      have h1 : F.obj.map (gi a).op (F.obj.map ((sbc f).map gV').op sF) =
          F.obj.map (gi a ≫ (sbc f).map gV').op sF :=
        cH ((F.obj.map_comp ((sbc f).map gV').op (gi a).op).symm.trans
          (cA F.obj.map op_comp.symm)) sF
      have h2 : F.obj.map (pullback.snd ((sbc f).map gV') (hvan a.1 a.2).choose_spec.choose ≫
          (hvan a.1 a.2).choose_spec.choose).op sF =
          F.obj.map (pullback.snd ((sbc f).map gV') (hvan a.1 a.2).choose_spec.choose).op
            (F.obj.map (hvan a.1 a.2).choose_spec.choose.op sF) :=
        cH ((cA F.obj.map op_comp).trans (F.obj.map_comp _ _)) sF
      exact h1.trans <| (cH (cA F.obj.map (cA Quiver.Hom.op pullback.condition)) sF).trans <|
        h2.trans <| (cA (F.obj.map _).hom (hvan a.1 a.2).choose_spec.choose_spec.2).trans
          (map_zero _)
    obtain ⟨_, -, huniq⟩ := (Presieve.isSheafFor_arrows_iff (F.obj ⋙ forget Ab.{u}) gi).mp hsh
      (fun _ ↦ (0 : F.obj.obj (op (Wi _))))
      (fun _ _ _ h₁ h₂ _ ↦ (map_zero (F.obj.map h₁.op).hom).trans
        (map_zero (F.obj.map h₂.op).hom).symm)
    exact (huniq (F.obj.map ((sbc f).map gV').op sF) hres_zero).trans
      (huniq 0 fun a ↦ (map_zero (F.obj.map (gi a).op).hom : F.obj.map (gi a).op 0 = 0)).symm
  have hw := cH (Φ.toPresheafFiber_w gV' v' ((eF f).obj F).obj) s
  rw [ConcreteCategory.comp_apply, hgv', hres0, map_zero] at hw
  exact hw.symm

private lemma ringHom_tensor_ext {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] {f g : (A ⊗[R] B) →+* C}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ[R] b) = g (a ⊗ₜ[R] b)) : f = g :=
  RingHom.ext fun z ↦ TensorProduct.inductionOn z h fun _ _ hu hv ↦ by
    rw [map_add, map_add, hu, hv]

private def tensorDiag (R B₀ Ω : Type u) [CommRing R] [CommRing B₀] [Algebra R B₀]
    [Field Ω] [Algebra R Ω] :
    SmallModel (TauCeti.StrictHenselization.Neighbourhood R Ω) ⥤ CommRingCat.{u} where
  obj j := CommRingCat.of (B₀ ⊗[R] ((TauCeti.StrictHenselization.diagram R Ω).obj j))
  map f := crH (Algebra.TensorProduct.map (AlgHom.id R B₀)
    ((TauCeti.StrictHenselization.diagram R Ω).map f).hom).toRingHom
  map_id j := CommRingCat.hom_ext <| ringHom_tensor_ext fun b a ↦ by
    change b ⊗ₜ[R] ((TauCeti.StrictHenselization.diagram R Ω).map (𝟙 j)).hom a = b ⊗ₜ[R] a
    rw [(TauCeti.StrictHenselization.diagram R Ω).map_id]; rfl
  map_comp f g := CommRingCat.hom_ext <| ringHom_tensor_ext fun b a ↦ by
    change b ⊗ₜ[R] ((TauCeti.StrictHenselization.diagram R Ω).map (f ≫ g)).hom a = _
    rw [(TauCeti.StrictHenselization.diagram R Ω).map_comp]; rfl

private def tensorCocone (R B₀ Ω : Type u) [CommRing R] [CommRing B₀] [Algebra R B₀]
    [Field Ω] [Algebra R Ω] : Cocone (tensorDiag R B₀ Ω) where
  pt := CommRingCat.of (B₀ ⊗[R] TauCeti.StrictHenselization.algebra R Ω)
  ι :=
    { app j := crH (Algebra.TensorProduct.map (AlgHom.id R B₀)
        (TauCeti.StrictHenselization.stage R Ω
          ((equivSmallModel _).inverse.obj j))).toRingHom
      naturality j k f := CommRingCat.hom_ext <| ringHom_tensor_ext fun b a ↦ by
        change b ⊗ₜ[R] TauCeti.StrictHenselization.stage R Ω _
          (((equivSmallModel _).inverse.map f).hom.left.hom a) = _
        rw [TauCeti.StrictHenselization.stage_hom_apply]; rfl }

private lemma isColimit_tensor_diagram {R B₀ Ω : Type u} [CommRing R] [CommRing B₀] [Algebra R B₀]
    [Field Ω] [Algebra R Ω] : Nonempty (IsColimit (tensorCocone R B₀ Ω)) := by
  let eM := equivSmallModel (TauCeti.StrictHenselization.Neighbourhood R Ω)
  let J := SmallModel (TauCeti.StrictHenselization.Neighbourhood R Ω)
  have : IsFiltered J := IsFiltered.of_equivalence eM
  let A := TauCeti.StrictHenselization.algebra R Ω
  let j₀ : J := IsFiltered.nonempty.some
  let ιApp (s : Cocone (tensorDiag R B₀ Ω)) (j : J) : (tensorDiag R B₀ Ω).obj j ⟶ s.pt := s.ι.app j
  have hφB_eq (s : Cocone (tensorDiag R B₀ Ω)) (j : J) (b : B₀) :
      (ιApp s j).hom (b ⊗ₜ[R] (1 : _)) = (ιApp s j₀).hom (b ⊗ₜ[R] (1 : _)) := by
    let k := IsFiltered.max j j₀
    have h1 := cH (s.w (IsFiltered.leftToMax j j₀)) (b ⊗ₜ[R] 1)
    have h2 := cH (s.w (IsFiltered.rightToMax j j₀)) (b ⊗ₜ[R] 1)
    change (ιApp s k).hom (b ⊗ₜ[R] ((TauCeti.StrictHenselization.diagram R Ω).map _).hom 1) =
      (ιApp s j).hom (b ⊗ₜ[R] 1) at h1
    change (ιApp s k).hom (b ⊗ₜ[R] ((TauCeti.StrictHenselization.diagram R Ω).map _).hom 1) =
      (ιApp s j₀).hom (b ⊗ₜ[R] 1) at h2
    rw [map_one] at h1 h2; exact h1.symm.trans h2
  let descWith (s : Cocone (tensorDiag R B₀ Ω)) :
      { φ : (tensorCocone R B₀ Ω).pt ⟶ s.pt //
        ∀ (b : B₀) (N : TauCeti.StrictHenselization.Neighbourhood R Ω) (y : N.obj.left),
          φ.hom (b ⊗ₜ[R] TauCeti.StrictHenselization.stage R Ω N y) =
            (ιApp s j₀).hom (b ⊗ₜ[R] 1) * (ιApp s (eM.functor.obj N)).hom
              ((1 : B₀) ⊗ₜ[R] (eM.unitIso.hom.app N).hom.left.hom y) } := by
    let ιs (j : J) : (tensorDiag R B₀ Ω).obj j ⟶ s.pt := ιApp s j
    let φB : B₀ →+* s.pt :=
      (ιs j₀).hom.comp (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B₀))
    let _ : Algebra R s.pt := (φB.comp (algebraMap R B₀)).toAlgebra
    let stAlg (N : TauCeti.StrictHenselization.Neighbourhood R Ω) : N.obj.left →ₐ[R] s.pt :=
      { toRingHom := ((ιs (eM.functor.obj N)).hom.comp
          (Algebra.TensorProduct.includeRight (R := R) (A := B₀)
            (B := ((eM.functor ⋙ eM.inverse).obj N).obj.left)).toRingHom).comp
          (eM.unitIso.hom.app N).hom.left.hom.toRingHom
        commutes' r := by
          change (ιs (eM.functor.obj N)).hom ((1 : B₀) ⊗ₜ[R]
            (eM.unitIso.hom.app N).hom.left.hom (algebraMap R _ r)) = φB (algebraMap R B₀ r)
          rw [AlgHom.commutes]
          have ht : ((1 : B₀) ⊗ₜ[R] algebraMap R ((eM.functor ⋙ eM.inverse).obj N).obj.left r) =
              (algebraMap R B₀ r ⊗ₜ[R] (1 : _)) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
            exact (TensorProduct.smul_tmul r (1 : B₀)
              (1 : ((eM.functor ⋙ eM.inverse).obj N).obj.left)).symm
          rw [ht]
          exact hφB_eq s (eM.functor.obj N) (algebraMap R B₀ r) }
    have hcompat {N₁ N₂ : TauCeti.StrictHenselization.Neighbourhood R Ω} (g : N₁ ⟶ N₂) :
        (stAlg N₂).comp g.hom.left.hom = stAlg N₁ := by
      ext a
      have hnat := congrArg (fun α : N₁ ⟶ _ ↦ α.hom.left.hom a) (eM.unitIso.hom.naturality g)
      have hw := cH (s.w (eM.functor.map g))
        ((1 : B₀) ⊗ₜ[R] (eM.unitIso.hom.app N₁).hom.left.hom a)
      exact (cA (fun x ↦ (ιs (eM.functor.obj N₂)).hom ((1 : B₀) ⊗ₜ[R] x)) hnat).trans hw
    let φA : A →ₐ[R] s.pt := TauCeti.StrictHenselization.descOfCompatible R Ω stAlg hcompat
    let φBAlg : B₀ →ₐ[R] s.pt := { toRingHom := φB, commutes' _ := rfl }
    let φAlg : (B₀ ⊗[R] A) →ₐ[R] s.pt :=
      Algebra.TensorProduct.lift φBAlg φA (fun _ _ ↦ Commute.all _ _)
    refine ⟨crH φAlg.toRingHom, fun b N y ↦ ?_⟩
    exact (Algebra.TensorProduct.lift_tmul φBAlg φA (fun _ _ ↦ Commute.all _ _) b
      (TauCeti.StrictHenselization.stage R Ω N y)).trans <|
      cA (φB b * ·) (TauCeti.StrictHenselization.descOfCompatible_stage_apply R Ω stAlg hcompat N y)
  refine ⟨{
    desc s := (descWith s).1
    fac s j := CommRingCat.hom_ext <| ringHom_tensor_ext fun b a ↦ by
      let ιs (j' : J) : (tensorDiag R B₀ Ω).obj j' ⟶ s.pt := s.ι.app j'
      have hdesc := (descWith s).2 b (eM.inverse.obj j) a
      have hcu := cH (s.w (eM.counitIso.hom.app j))
        ((1 : B₀) ⊗ₜ[R] (eM.unitIso.hom.app (eM.inverse.obj j)).hom.left.hom a)
      have htri := congrArg (fun α : eM.inverse.obj j ⟶ eM.inverse.obj j ↦ α.hom.left.hom a)
        (eM.unit_inverse_comp j)
      have h2 : (ιs (eM.functor.obj (eM.inverse.obj j))).hom ((1 : B₀) ⊗ₜ[R]
            (eM.unitIso.hom.app (eM.inverse.obj j)).hom.left.hom a) =
          (ιs j).hom ((1 : B₀) ⊗ₜ[R] a) :=
        hcu.symm.trans (cA (fun x ↦ (ιs j).hom ((1 : B₀) ⊗ₜ[R] x)) htri)
      let z1 : (tensorDiag R B₀ Ω).obj j := b ⊗ₜ[R] (1 : _)
      let z2 : (tensorDiag R B₀ Ω).obj j := (1 : B₀) ⊗ₜ[R] a
      exact hdesc.trans <| (cA (· * _) (hφB_eq s j b).symm).trans <|
        (cA ((ιs j).hom z1 * ·) h2).trans <| (map_mul (ιs j).hom z1 z2).symm.trans <|
          cA (ιs j).hom ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
            (by rw [mul_one, one_mul]))
    uniq s m hm := CommRingCat.hom_ext <| ringHom_tensor_ext fun b a ↦ by
      let ιs (j' : J) : (tensorDiag R B₀ Ω).obj j' ⟶ s.pt := s.ι.app j'
      obtain ⟨N, y, rfl⟩ := TauCeti.StrictHenselization.exists_stage_eq R Ω a
      let j := eM.functor.obj N
      let a' := (eM.unitIso.hom.app N).hom.left.hom y
      have hst : TauCeti.StrictHenselization.stage R Ω (eM.inverse.obj j) a' =
          TauCeti.StrictHenselization.stage R Ω N y :=
        TauCeti.StrictHenselization.stage_hom_apply R Ω (eM.unitIso.hom.app N) y
      have hm1 : m.hom (b ⊗ₜ[R] TauCeti.StrictHenselization.stage R Ω N y) =
          (ιs j).hom (b ⊗ₜ[R] a') :=
        (cA (fun t ↦ m.hom (b ⊗ₜ[R] t)) hst.symm).trans (cH (hm j) (b ⊗ₜ[R] a'))
      let z1 : (tensorDiag R B₀ Ω).obj j := b ⊗ₜ[R] (1 : _)
      let z2 : (tensorDiag R B₀ Ω).obj j := (1 : B₀) ⊗ₜ[R] a'
      have hst2 : (ιs j).hom (b ⊗ₜ[R] a') = (ιs j₀).hom (b ⊗ₜ[R] 1) * (ιs j).hom z2 :=
        ((cA (ιs j).hom ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans
          (by rw [mul_one, one_mul])).symm).trans (map_mul (ιs j).hom z1 z2)).trans
          (cA (· * (ιs j).hom z2) (hφB_eq s j b))
      exact hm1.trans (hst2.trans ((descWith s).2 b N y).symm) }⟩

private def cornerMapHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {e : R}
    (he : IsIdempotentElem e) {e' : S} (he' : IsIdempotentElem e') (h : φ e = e') :
    CommRingCat.of he.Corner ⟶ CommRingCat.of he'.Corner :=
  crH
    { toFun x := ⟨φ x.1, (Subsemigroup.mem_corner_iff he').mpr
        ⟨by rw [← h, ← map_mul, he.mul_corner_val],
         by rw [← h, ← map_mul, he.corner_val_mul]⟩⟩
      map_one' := Subtype.ext h
      map_mul' _ _ := Subtype.ext (map_mul φ _ _)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' _ _ := Subtype.ext (map_add φ _ _) }

private lemma cornerCompress_val {B : Type u} [CommRing B] {e : B} (he : IsIdempotentElem e)
    (x : B) : (cornerCompress he x).1 = e * x * e := he.val_compress x

private lemma specMap_cornerCompress_comp {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {e : R} (he : IsIdempotentElem e) {e' : S} (he' : IsIdempotentElem e') (h : φ e = e') :
    Spec.map (crH (cornerCompress he')) ≫ Spec.map (crH φ) =
      Spec.map (cornerMapHom φ he he' h) ≫ Spec.map (crH (cornerCompress he)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]; congr 1
  apply CommRingCat.hom_ext; ext x; apply Subtype.ext
  change (cornerCompress he' (φ x)).1 = φ (cornerCompress he x).1
  rw [cornerCompress_val, cornerCompress_val, map_mul, map_mul, h]

private def cornerDiag {J : Type u} [SmallCategory J] (D : J ⥤ CommRingCat.{u}) {k : J}
    {e : D.obj k} (he : IsIdempotentElem e) : Under k ⥤ CommRingCat.{u} where
  obj w := CommRingCat.of (he.map (D.map w.hom).hom).Corner
  map {w₁ w₂} α := cornerMapHom (D.map α.right).hom (he.map (D.map w₁.hom).hom)
    (he.map (D.map w₂.hom).hom) (by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← D.map_comp, Under.w α])
  map_id w := CommRingCat.hom_ext <| RingHom.ext fun x ↦ Subtype.ext (by
    change (D.map (𝟙 w.right)).hom x.1 = x.1; rw [D.map_id]; rfl)
  map_comp α β := CommRingCat.hom_ext <| RingHom.ext fun x ↦ Subtype.ext (by
    change (D.map (α.right ≫ β.right)).hom x.1 = _; rw [D.map_comp]; rfl)

private def cornerCocone {J : Type u} [SmallCategory J] (D : J ⥤ CommRingCat.{u}) (c : Cocone D)
    {k : J} {e : D.obj k} (he : IsIdempotentElem e) : Cocone (cornerDiag D he) where
  pt := CommRingCat.of (he.map (c.ι.app k).hom).Corner
  ι :=
    { app w := cornerMapHom (c.ι.app w.right).hom (he.map (D.map w.hom).hom)
        (he.map (c.ι.app k).hom) (by rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, c.w w.hom])
      naturality w₁ w₂ α := CommRingCat.hom_ext <| RingHom.ext fun x ↦ Subtype.ext (by
        change (c.ι.app w₂.right).hom ((D.map α.right).hom x.1) = (c.ι.app w₁.right).hom x.1
        rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, c.w α.right]) }

private lemma isColimit_corner_diagram {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ CommRingCat.{u}) (c : Cocone D) (hc : IsColimit c) {k : J}
    {e : D.obj k} (he : IsIdempotentElem e) : Nonempty (IsColimit (cornerCocone D c he)) := by
  let hcU := (Functor.Final.isColimitWhiskerEquiv (Under.forget k) c).symm hc
  let mkSc (s : Cocone (cornerDiag D he)) : Cocone (Under.forget k ⋙ D) :=
    let ιs (w : Under k) : CommRingCat.of (he.map (D.map w.hom).hom).Corner ⟶ s.pt := s.ι.app w
    { pt := s.pt
      ι :=
        { app w := crH (cornerCompress (he.map (D.map w.hom).hom)) ≫ ιs w
          naturality w₁ w₂ α := by
            change D.map α.right ≫ (crH (cornerCompress (he.map (D.map w₂.hom).hom)) ≫ ιs w₂) =
              (crH (cornerCompress (he.map (D.map w₁.hom).hom)) ≫ ιs w₁) ≫ 𝟙 _
            have hsq : D.map α.right ≫ crH (cornerCompress (he.map (D.map w₂.hom).hom)) =
                crH (cornerCompress (he.map (D.map w₁.hom).hom)) ≫ (cornerDiag D he).map α :=
              CommRingCat.hom_ext <| RingHom.ext fun x ↦ Subtype.ext <| by
                change (cornerCompress _ ((D.map α.right).hom x)).1 =
                  (D.map α.right).hom (cornerCompress _ x).1
                rw [cornerCompress_val, cornerCompress_val, map_mul, map_mul,
                  ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← D.map_comp, Under.w α]
            exact (assoc _ _ (ιs w₂)).symm.trans <| (cA (· ≫ ιs w₂) hsq).trans <|
              (assoc _ _ (ιs w₂)).trans <| (cA (_ ≫ ·) (s.w α)).trans (comp_id _).symm } }
  let mkDesc (s : Cocone (cornerDiag D he)) : (cornerCocone D c he).pt ⟶ s.pt :=
    let φ : c.pt ⟶ s.pt := hcU.desc (mkSc s)
    have hφ_e : φ.hom ((c.ι.app k).hom e) = 1 :=
      have h2 : cornerCompress (he.map (D.map (𝟙 k)).hom) e = 1 := Subtype.ext <|
        ((he.map (D.map (𝟙 k)).hom).val_compress e).trans (by
          rw [D.map_id]; change e * e * e = e; rw [he.eq, he.eq])
      (cH (hcU.fac (mkSc s) (Under.mk (𝟙 k))) e).trans <|
        (cA (s.ι.app (Under.mk (𝟙 k))).hom h2).trans (map_one _)
    crH ⟨⟨⟨fun x ↦ φ.hom x.1, hφ_e⟩, fun _ _ ↦ map_mul _ _ _⟩, map_zero _, fun _ _ ↦ map_add _ _ _⟩
  refine ⟨{
    desc := mkDesc
    fac s w := CommRingCat.hom_ext <| RingHom.ext fun x ↦
      (cH (hcU.fac (mkSc s) w) x.1).trans
        (cA (s.ι.app w).hom ((he.map (D.map w.hom).hom).compress_val x))
    uniq s m hm := CommRingCat.hom_ext <| RingHom.ext fun x ↦ by
      let ιc (j : J) : D.obj j ⟶ c.pt := c.ι.app j
      let m' : CommRingCat.of (he.map (ιc k).hom).Corner ⟶ s.pt := m
      let ιs (w : Under k) : CommRingCat.of (he.map (D.map w.hom).hom).Corner ⟶ s.pt := s.ι.app w
      have huniq := hcU.uniq (mkSc s) (crH (cornerCompress (he.map (ιc k).hom)) ≫ m') fun w ↦ by
        change ιc w.right ≫ crH (cornerCompress (he.map (ιc k).hom)) ≫ m' =
          crH (cornerCompress (he.map (D.map w.hom).hom)) ≫ ιs w
        have hsq : ιc w.right ≫ crH (cornerCompress (he.map (ιc k).hom)) =
            crH (cornerCompress (he.map (D.map w.hom).hom)) ≫ (cornerCocone D c he).ι.app w :=
          CommRingCat.hom_ext <| RingHom.ext fun y ↦ Subtype.ext <| by
            change (cornerCompress _ ((ιc w.right).hom y)).1 =
              (ιc w.right).hom (cornerCompress _ y).1
            rw [cornerCompress_val, cornerCompress_val, map_mul, map_mul,
              ← RingHom.comp_apply, ← CommRingCat.hom_comp, c.w w.hom]
        exact (assoc _ _ m').symm.trans <| (cA (· ≫ m') hsq).trans <|
          (assoc _ _ m').trans (cA (_ ≫ ·) (hm w))
      exact (cA m'.hom ((he.map (ιc k).hom).compress_val x).symm).trans (cH huniq x.1) }⟩

private lemma finitePresentation_piConst (R : Type u) [CommRing R] (n : ℕ) :
    (Pi.constRingHom (Fin n) R).FinitePresentation := by
  let _ : Algebra ℤ (Fin n → ℤ) := inferInstance
  have hFPZ : Algebra.FinitePresentation ℤ (Fin n → ℤ) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let f : (R ⊗[ℤ] (Fin n → ℤ)) →ₐ[R] (Fin n → R) :=
    Algebra.TensorProduct.lift (Algebra.ofId R (Fin n → R))
      { toRingHom := RingHom.pi fun i ↦ (Int.castRingHom R).comp (Pi.evalRingHom _ i)
        commutes' _ := funext fun _ ↦ by simp } (fun _ _ ↦ Commute.all _ _)
  let e : (R ⊗[ℤ] (Fin n → ℤ)) ≃ₐ[R] (Fin n → R) := AlgEquiv.ofBijective f
    ⟨fun x y hxy ↦ by
      have hsum (u : R ⊗[ℤ] (Fin n → ℤ)) : u = ∑ i : Fin n, f u i ⊗ₜ[ℤ] Pi.single i (1 : ℤ) := by
        refine TensorProduct.inductionOn u (fun r v ↦ ?_) (fun _ _ ha hb ↦ by
          rw [map_add]; simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
          rw [← ha, ← hb])
        conv_lhs => rw [show v = ∑ i : Fin n, v i • Pi.single i (1 : ℤ) by
          ext j; simp [Finset.sum_apply, Pi.single_apply]]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (TensorProduct.tmul_smul _ _ _).trans <|
          cA (· ⊗ₜ[ℤ] (Pi.single i (1 : ℤ) : Fin n → ℤ)) <| by
            rw [show f (r ⊗ₜ[ℤ] v) i = r * (v i : R) by simp [f, Algebra.TensorProduct.lift_tmul],
              zsmul_eq_mul, mul_comm]
      rw [hsum x, hsum y, hxy],
     fun v ↦ ⟨∑ i : Fin n, v i ⊗ₜ[ℤ] Pi.single i (1 : ℤ), by
      ext j; rw [map_sum, Finset.sum_apply, Finset.sum_eq_single j
        (fun _ _ hcj ↦ by simp [f, Algebra.TensorProduct.lift_tmul, Pi.single_eq_of_ne hcj.symm])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [f, Algebra.TensorProduct.lift_tmul]⟩⟩
  exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.equiv e)

private def etCornerObj {R : Type u} [CommRing R] {e : R} (he : IsIdempotentElem e)
    {X : Scheme.{u}} (g : Spec (.of R) ⟶ X) [Etale g] : X.Etale :=
  have : IsOpenImmersion (Spec.map (crH (cornerCompress he))) := isOpenImmersion_specCorner he
  etMk (Spec.map (crH (cornerCompress he)) ≫ g)

private lemma moduleFinite_tensorProduct_right (R B₀ A : Type u) [CommRing R] [CommRing B₀]
    [CommRing A] [Algebra R B₀] [Algebra R A] [Module.Finite R B₀] :
    @Module.Finite A (B₀ ⊗[R] A) _ _ Algebra.TensorProduct.rightAlgebra.toModule := by
  classical
  let _ : Algebra A (B₀ ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := B₀)
  refine Module.Finite.of_fg_top ⟨s.image (· ⊗ₜ[R] (1 : A)), eq_top_iff.mpr fun z _ ↦ ?_⟩
  refine TensorProduct.inductionOn z (fun b a ↦ ?_) (fun _ _ ↦ Submodule.add_mem _)
  refine Submodule.span_induction (p := fun b _ ↦ b ⊗ₜ[R] a ∈ Submodule.span A _)
    (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul]; exact Submodule.add_mem _ h₁ h₂)
    (fun r x _ hx ↦ ?_) (hs.symm ▸ Submodule.mem_top : b ∈ Submodule.span R (s : Set B₀))
  · rw [show x ⊗ₜ[R] a = a • (x ⊗ₜ[R] (1 : A)) by
      change x ⊗ₜ[R] a = ((1 : B₀) ⊗ₜ[R] a) * (x ⊗ₜ[R] (1 : A))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Finset.mem_image_of_mem _ hx))
  · rw [show (r • x) ⊗ₜ[R] a = (algebraMap R A r) • (x ⊗ₜ[R] a) by
      rw [TensorProduct.smul_tmul, Algebra.smul_def]
      change x ⊗ₜ[R] (algebraMap R A r * a) = ((1 : B₀) ⊗ₜ[R] algebraMap R A r) * (x ⊗ₜ[R] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
    exact Submodule.smul_mem _ _ hx

private def specPullbackTensorIso {X Y : Scheme.{u}} (f : X ⟶ Y) {R : Type u} [CommRing R]
    (ι : Spec (.of R) ⟶ Y) (B₀ : CommRingCat.{u}) [Algebra R B₀] (eXR : pullback f ι ≅ Spec B₀)
    (hφR : Spec.map (crH (algebraMap R B₀)) = eXR.inv ≫ pullback.snd f ι)
    (S : Type u) [CommRing S] [Algebra R S] {sY : Spec (.of S) ⟶ Y}
    (hsY : sY = Spec.map (crH (algebraMap R S)) ≫ ι)
    {P : Scheme.{u}} {p1 : P ⟶ X} {p2 : P ⟶ Spec (.of S)} (hP : IsPullback p1 p2 f sY) :
    { e : Spec (.of (B₀ ⊗[R] S)) ≅ P //
      e.hom ≫ p2 = Spec.map (crH (Algebra.TensorProduct.includeRight (R := R) (A := B₀)
        (B := S)).toRingHom) ∧
      e.hom ≫ p1 = Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B₀)
        (B := S))) ≫ eXR.inv ≫ pullback.fst f ι } :=
  have hpb2 : IsPullback (pullback.fst (pullback.snd f ι) (Spec.map (crH (algebraMap R S))) ≫
      pullback.fst f ι) (pullback.snd (pullback.snd f ι) (Spec.map (crH (algebraMap R S))))
      f sY :=
    hsY.symm ▸ (IsPullback.of_hasPullback (pullback.snd f ι)
      (Spec.map (crH (algebraMap R S)))).paste_horiz (IsPullback.of_hasPullback f ι)
  let iso3 : pullback (Spec.map (crH (algebraMap R B₀))) (Spec.map (crH (algebraMap R S))) ≅
      pullback (pullback.snd f ι) (Spec.map (crH (algebraMap R S))) :=
    { hom := pullback.lift (pullback.fst _ _ ≫ eXR.inv) (pullback.snd _ _)
        (by rw [assoc, ← hφR]; exact pullback.condition)
      inv := pullback.lift (pullback.fst _ _ ≫ eXR.hom) (pullback.snd _ _)
        (by rw [assoc, hφR, eXR.hom_inv_id_assoc]; exact pullback.condition)
      hom_inv_id := pullback.hom_ext (by simp) (by simp)
      inv_hom_id := pullback.hom_ext (by simp) (by simp) }
  ⟨(pullbackSpecIso R B₀ S).symm ≪≫ iso3 ≪≫ hpb2.isoIsPullback _ _ hP,
    ⟨by
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [assoc, assoc, IsPullback.isoIsPullback_hom_snd, pullback.lift_snd]
      exact pullbackSpecIso_inv_snd R B₀ S,
     by
      dsimp only [Iso.trans_hom, Iso.symm_hom]
      rw [assoc, assoc, IsPullback.isoIsPullback_hom_fst, pullback.lift_fst_assoc, assoc,
        pullbackSpecIso_inv_fst_assoc]⟩⟩

private lemma exists_etale_corner_lift {X X_A : Scheme.{u}} (p : X_A ⟶ X) (F : EtSh.{u} X)
    {A : Type u} [CommRing A] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (D : J ⥤ CommRingCat.{u}) (c : Cocone D) (hc : IsColimit c)
    [Algebra A c.pt] [Module.Finite A c.pt] (eXA : Spec c.pt ≅ X_A)
    (XV : J → X.Etale) (mkIsoX : (j : J) → Spec (D.obj j) ≅ (XV j).left)
    (hIso_nat : ∀ {j₁ j₂ : J} (u : j₁ ⟶ j₂),
      Spec.map (D.map u) ≫ (mkIsoX j₁).hom ≫ (XV j₁).hom = (mkIsoX j₂).hom ≫ (XV j₂).hom)
    (hStep : ∀ j : J, eXA.hom ≫ p = (Spec.map (c.ι.app j) ≫ (mkIsoX j).hom) ≫ (XV j).hom)
    {k₀ : J} {e_i : c.pt} (he_i : IsIdempotentElem e_i) (hloc_i : IsLocalRing he_i.Corner)
    {e₀_i : D.obj k₀} (he₀_i : IsIdempotentElem e₀_i)
    (hmap : (c.ι.app k₀).hom e₀_i = e_i)
    (mkMi : (w : Under k₀) → etCornerObj he_i eXA.hom ⟶
      (sbc p).obj (etCornerObj (he₀_i.map (D.map w.hom).hom)
        ((mkIsoX w.right).hom ≫ (XV w.right).hom)))
    (hmkMi : ∀ w : Under k₀, (mkMi w).left ≫
        sbcP p (etCornerObj (he₀_i.map (D.map w.hom).hom)
          ((mkIsoX w.right).hom ≫ (XV w.right).hom)) =
      Spec.map (cornerMapHom (c.ι.app w.right).hom (he₀_i.map (D.map w.hom).hom) he_i
        (by rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, c.w w.hom, hmap])))
    (toTopA : etCornerObj he_i eXA.hom ⟶ etMk (𝟙 X_A))
    (htoTopA : toTopA.left = (etCornerObj he_i eXA.hom).hom)
    (t : ((eB p).obj F).obj.obj (op (etMk (𝟙 X_A)))) :
    ∃ (w : Under k₀)
      (s_i : F.obj.obj (op (etCornerObj (he₀_i.map (D.map w.hom).hom)
        ((mkIsoX w.right).hom ≫ (XV w.right).hom)))),
      ((eB p).obj F).obj.map (mkMi w).op (((eA p).unit.app F).hom.app _ s_i) =
        ((eB p).obj F).obj.map toTopA.op t := by
  let B := c.pt
  let B_i := he_i.Corner
  have : IsLocalRing B_i := hloc_i
  have : Module.Finite B B_i := Module.Finite.of_surjective
    (Algebra.ofId B B_i).toLinearMap fun y ↦ ⟨y.1, Subtype.ext (he_i.corner_val_mul y)⟩
  have : IsScalarTower A B B_i := ⟨fun a b c ↦ Subtype.ext (smul_assoc a b c.1)⟩
  have : Module.Finite A B_i := Module.Finite.trans B B_i
  have hBi := strictHenselian_of_finite_local (A := A) (B := B_i)
  have : HenselianLocalRing B_i := hBi.1
  have : IsSepClosed (IsLocalRing.ResidueField B_i) := hBi.2.1
  let f_i : Spec (.of B_i) ⟶ Spec B := Spec.map (crH (cornerCompress he_i))
  have : IsOpenImmersion f_i := isOpenImmersion_specCorner he_i
  let C_i := he₀_i.Corner
  let fC_i : Spec (.of C_i) ⟶ Spec (D.obj k₀) := Spec.map (crH (cornerCompress he₀_i))
  let UC_i : X.Etale := etCornerObj he₀_i ((mkIsoX k₀).hom ≫ (XV k₀).hom)
  let hBiC : Spec (.of B_i) ⟶ Spec (.of C_i) :=
    Spec.map (cornerMapHom (c.ι.app k₀).hom he₀_i he_i hmap)
  let sBi : Spec (.of (IsLocalRing.ResidueField B_i)) ⟶ Spec (.of B_i) :=
    Spec.map (crH (IsLocalRing.residue B_i))
  let jBi : Spec (.of B_i) ⟶ X_A := f_i ≫ eXA.hom
  let uBi : Spec (.of (IsLocalRing.ResidueField B_i)) ⟶ X_A := sBi ≫ jBi
  let stIso := smallEtalePullbackStalkObjIso p uBi F
  let germBi := stIso.hom ((ptEt uBi).toPresheafFiber (etMk (𝟙 X_A))
    (Over.homMk uBi (comp_id uBi)) ((eB p).obj F).obj t)
  obtain ⟨W₀, w₀, r₀, hr₀⟩ := (ptEt (uBi ≫ p)).toPresheafFiber_jointly_surjective germBi
  have hBi_w : f_i ≫ eXA.hom ≫ p = hBiC ≫ UC_i.hom :=
    (cA (f_i ≫ ·) (hStep k₀)).trans <|
      (assoc f_i (Spec.map (c.ι.app k₀) ≫ (mkIsoX k₀).hom) _).symm.trans <|
      (cA (· ≫ _) ((assoc f_i _ _).symm.trans <|
        (cA (· ≫ _) (specMap_cornerCompress_comp (c.ι.app k₀).hom he₀_i he_i hmap)).trans
          (assoc _ _ _))).trans <| (assoc hBiC _ _).trans (cA (hBiC ≫ ·) (assoc fC_i _ _))
  let W_Ci : Scheme.{u} := pullback W₀.hom UC_i.hom
  let wCi : Spec (.of (IsLocalRing.ResidueField B_i)) ⟶ W_Ci :=
    pullback.lift w₀.left (sBi ≫ hBiC)
      ((Over.w w₀).trans <| (assoc sBi jBi p).trans <| (cA (sBi ≫ ·) <|
        (assoc f_i eXA.hom p).trans hBi_w).trans (assoc sBi hBiC UC_i.hom).symm)
  let covW := W_Ci.affineOpenCover
  let idxW := covW.idx (wCi default)
  let D_i : Type u := covW.X idxW
  let ιW : Spec (.of D_i) ⟶ W_Ci := covW.f idxW
  have hιW : IsOpenImmersion ιW := inferInstanceAs (IsOpenImmersion (covW.f idxW))
  let gDC : Spec (.of D_i) ⟶ Spec (.of C_i) := ιW ≫ pullback.snd W₀.hom UC_i.hom
  have hgDC : Etale gDC := MorphismProperty.comp_mem (@Etale) _ _
    (inferInstanceAs (Etale (covW.f idxW))) (MorphismProperty.pullback_snd W₀.hom UC_i.hom W₀.prop)
  let φDC : CommRingCat.of C_i ⟶ CommRingCat.of D_i := (Scheme.Spec.preimage gDC).unop
  have hφDC : Spec.map φDC = gDC := Scheme.Spec.map_preimage gDC
  have hFP_DC : φDC.hom.FinitePresentation :=
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (hφDC.symm ▸ hgDC)).finitePresentation
  have hsubW : Set.range wCi ⊆ Set.range ιW := fun _ ⟨pt, hpt⟩ ↦
    hpt ▸ Subsingleton.elim pt default ▸ covW.covers (wCi default)
  let wDi : Spec (.of (IsLocalRing.ResidueField B_i)) ⟶ Spec (.of D_i) :=
    @IsOpenImmersion.lift _ _ _ ιW wCi hιW hsubW
  have hwDi_fac : wDi ≫ ιW = wCi := @IsOpenImmersion.lift_fac _ _ _ ιW wCi hιW hsubW
  have hwDi : wDi ≫ gDC = sBi ≫ hBiC :=
    (assoc wDi ιW _).symm.trans <| (cA (· ≫ pullback.snd W₀.hom UC_i.hom) hwDi_fac).trans
      (pullback.lift_snd _ _ _)
  have : Etale (pullback.snd gDC hBiC) := MorphismProperty.pullback_snd gDC hBiC hgDC
  let VBi : (Spec (.of B_i)).Etale := etMk (pullback.snd gDC hBiC)
  let vBi : Spec (.of (IsLocalRing.ResidueField B_i)) ⟶ VBi.left := pullback.lift wDi sBi hwDi
  obtain ⟨secBi, hsecBi, hsecBi_res⟩ := exists_section_of_strictHenselian B_i VBi vBi
    (pullback.lift_snd _ _ _)
  let σBi : Spec (.of B_i) ⟶ Spec (.of D_i) := secBi ≫ pullback.fst gDC hBiC
  have hσBi : σBi ≫ gDC = hBiC :=
    (assoc secBi _ gDC).trans <| (cA (secBi ≫ ·) pullback.condition).trans <|
      (assoc secBi _ hBiC).symm.trans <| (cA (· ≫ hBiC) hsecBi).trans (id_comp hBiC)
  have hσBi_res : sBi ≫ σBi = wDi :=
    (assoc sBi secBi _).symm.trans <| (cA (· ≫ pullback.fst gDC hBiC) hsecBi_res).trans
      (pullback.lift_fst wDi sBi hwDi)
  let σRing : CommRingCat.of D_i ⟶ CommRingCat.of B_i := (Scheme.Spec.preimage σBi).unop
  have hσRing : Spec.map σRing = σBi := Scheme.Spec.map_preimage σBi
  let D' : Under k₀ ⥤ CommRingCat.{u} := cornerDiag D he₀_i
  let c' : Cocone D' := cornerCocone D c he₀_i
  obtain ⟨hc'⟩ := isColimit_corner_diagram D c hc he₀_i
  let eC0 : D'.obj (Under.mk (𝟙 k₀)) ≅ CommRingCat.of C_i :=
    have hid : (D.map (𝟙 k₀)).hom e₀_i = e₀_i := by rw [D.map_id]; rfl
    (RingEquiv.mk ⟨fun x ↦ ⟨x.1, (Subsemigroup.mem_corner_iff he₀_i).mpr
        ⟨(cA (· * x.1) hid.symm).trans ((he₀_i.map (D.map (𝟙 k₀)).hom).mul_corner_val x),
         (cA (x.1 * ·) hid.symm).trans ((he₀_i.map (D.map (𝟙 k₀)).hom).corner_val_mul x)⟩⟩,
      fun x ↦ ⟨x.1, (Subsemigroup.mem_corner_iff (he₀_i.map (D.map (𝟙 k₀)).hom)).mpr
        ⟨(cA (· * x.1) hid).trans (he₀_i.mul_corner_val x),
         (cA (x.1 * ·) hid).trans (he₀_i.corner_val_mul x)⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).toCommRingCatIso
  let eBiIso : CommRingCat.of B_i ≅ c'.pt :=
    (RingEquiv.mk ⟨fun x ↦ ⟨x.1, (Subsemigroup.mem_corner_iff (he₀_i.map (c.ι.app k₀).hom)).mpr
        ⟨(cA (· * x.1) hmap).trans (he_i.mul_corner_val x),
         (cA (x.1 * ·) hmap).trans (he_i.corner_val_mul x)⟩⟩,
      fun x ↦ ⟨x.1, (Subsemigroup.mem_corner_iff he_i).mpr
        ⟨(cA (· * x.1) hmap.symm).trans ((he₀_i.map (c.ι.app k₀).hom).mul_corner_val x),
         (cA (x.1 * ·) hmap.symm).trans ((he₀_i.map (c.ι.app k₀).hom).corner_val_mul x)⟩⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).toCommRingCatIso
  let φDC' : D'.obj (Under.mk (𝟙 k₀)) ⟶ CommRingCat.of D_i := eC0.hom ≫ φDC
  have hFP_DC' : φDC'.hom.FinitePresentation :=
    hFP_DC.comp (.of_bijective (ConcreteCategory.bijective_of_isIso eC0.hom))
  have hcommDC : φDC' ≫ (σRing ≫ eBiIso.hom) = c'.ι.app (Under.mk (𝟙 k₀)) := by
    apply CommRingCat.hom_ext; apply RingHom.ext; intro x; apply Subtype.ext
    have h1 : φDC ≫ σRing = (Scheme.Spec.preimage hBiC).unop := by
      apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective
      rw [op_comp, Scheme.Spec.map_comp]
      change Spec.map σRing ≫ Spec.map φDC = Scheme.Spec.map (Scheme.Spec.preimage hBiC)
      rw [hσRing, hφDC, hσBi, Scheme.Spec.map_preimage]
    have h2 := cH h1 (eC0.hom x)
    have h3 : (Scheme.Spec.preimage hBiC).unop = cornerMapHom (c.ι.app k₀).hom he₀_i he_i hmap :=
      Quiver.Hom.op_inj <| Scheme.Spec.map_injective (Scheme.Spec.map_preimage hBiC)
    rw [h3] at h2; exact cA (Subtype.val : B_i → B) h2
  obtain ⟨w, αw, gD, hgD1, hgD2⟩ := PaperLib.EtaleCohomology.exists_ringHom_descend_of_isColimit
    D' c' hc' φDC' hFP_DC' (σRing ≫ eBiIso.hom) hcommDC
  have hαw : αw.right = w.hom := (id_comp _).symm.trans αw.w
  let σw : Spec (D'.obj w) ⟶ Spec (.of D_i) := Spec.map gD
  let U_w : X.Etale :=
    etCornerObj (he₀_i.map (D.map w.hom).hom) ((mkIsoX w.right).hom ≫ (XV w.right).hom)
  let toW0 : U_w ⟶ W₀ := oMk (σw ≫ ιW ≫ pullback.fst W₀.hom UC_i.hom) (by
    have hsq : σw ≫ gDC = Spec.map (D'.map αw) ≫ Spec.map eC0.inv := by
      have h1 : eC0.inv ≫ D'.map αw = φDC ≫ gD := by rw [Iso.inv_comp_eq]; exact hgD1.symm
      rw [← hφDC]; change Spec.map gD ≫ Spec.map φDC = _
      rw [← Spec.map_comp, ← h1, Spec.map_comp]
    have hcomm_c : Spec.map (D'.map αw) ≫ Spec.map eC0.inv ≫ fC_i =
        Spec.map (crH (cornerCompress (he₀_i.map (D.map w.hom).hom))) ≫ Spec.map (D.map w.hom) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      congr 1; apply CommRingCat.hom_ext; ext x; apply Subtype.ext
      change (D.map αw.right).hom (cornerCompress he₀_i x).1 =
        (cornerCompress (he₀_i.map (D.map w.hom).hom) ((D.map w.hom).hom x)).1
      rw [hαw, cornerCompress_val, cornerCompress_val, map_mul, map_mul]
    exact (((assoc _ _ _).trans <| (cA (σw ≫ ·) ((assoc _ _ _).trans <|
      (cA (ιW ≫ ·) pullback.condition).trans (assoc ιW _ _).symm)).trans
      (assoc σw gDC _).symm).trans <| (cA (· ≫ UC_i.hom) hsq).trans <| (assoc _ _ _).trans <|
      (cA (_ ≫ ·) (assoc _ fC_i _).symm).trans (assoc _ _ _).symm).trans <|
      (cA (· ≫ (mkIsoX k₀).hom ≫ (XV k₀).hom) hcomm_c).trans <|
      (assoc _ (Spec.map (D.map w.hom)) _).trans (cA (_ ≫ ·) (hIso_nat w.hom))) trivial
  refine ⟨w, F.obj.map toW0.op r₀, ?_⟩
  let UBi_obj : X_A.Etale := etCornerObj he_i eXA.hom
  have hst_eq : (ptEt uBi).toPresheafFiber UBi_obj (Over.homMk sBi rfl) ((eB p).obj F).obj
      (((eB p).obj F).obj.map (mkMi w).op
        (((eA p).unit.app F).hom.app _ (F.obj.map toW0.op r₀))) =
      (ptEt uBi).toPresheafFiber UBi_obj (Over.homMk sBi rfl) ((eB p).obj F).obj
        (((eB p).obj F).obj.map toTopA.op t) := by
    apply (ConcreteCategory.bijective_of_isIso stIso.hom).1
    have hR : stIso.hom ((ptEt uBi).toPresheafFiber UBi_obj (Over.homMk sBi rfl)
        ((eB p).obj F).obj (((eB p).obj F).obj.map toTopA.op t)) = germBi :=
      (cA stIso.hom <| cH ((ptEt uBi).toPresheafFiber_w toTopA (Over.homMk sBi rfl)
        ((eB p).obj F).obj) t).trans <|
        cA (fun v ↦ stIso.hom ((ptEt uBi).toPresheafFiber (etMk (𝟙 X_A)) v
          ((eB p).obj F).obj t)) (Over.OverMorphism.ext (cA (sBi ≫ ·) htoTopA))
    have hL0 : (((eA p).unit.app F).hom.app (op U_w)) (F.obj.map toW0.op r₀) =
        ((eB p).obj F).obj.map ((sbc p).map toW0).op (((eA p).unit.app F).hom.app (op W₀) r₀) :=
      cH (((eA p).unit.app F).hom.naturality toW0.op) r₀
    have hL1 : ((eB p).obj F).obj.map (mkMi w).op
          (((eB p).obj F).obj.map ((sbc p).map toW0).op (((eA p).unit.app F).hom.app (op W₀) r₀)) =
        ((eB p).obj F).obj.map (mkMi w ≫ (sbc p).map toW0).op
          (((eA p).unit.app F).hom.app (op W₀) r₀) :=
      cH ((((eB p).obj F).obj.map_comp ((sbc p).map toW0).op (mkMi w).op).symm.trans
        (cA ((eB p).obj F).obj.map op_comp.symm)) _
    refine (cA (fun z ↦ stIso.hom ((ptEt uBi).toPresheafFiber UBi_obj (Over.homMk sBi rfl)
      ((eB p).obj F).obj (((eB p).obj F).obj.map (mkMi w).op z))) hL0).trans <|
      (cA (fun z ↦ stIso.hom ((ptEt uBi).toPresheafFiber UBi_obj (Over.homMk sBi rfl)
        ((eB p).obj F).obj z)) hL1).trans <|
      (cA stIso.hom <| cH ((ptEt uBi).toPresheafFiber_w (mkMi w ≫ (sbc p).map toW0)
        (Over.homMk sBi rfl) ((eB p).obj F).obj) _).trans <|
      (smallEtalePullbackStalkObjIso_hom_toPresheafFiber p uBi F W₀ _ r₀).trans <|
      (cA (fun v ↦ (ptEt (uBi ≫ p)).toPresheafFiber W₀ v F.obj r₀) ?_).trans (hr₀.trans hR.symm)
    apply Over.OverMorphism.ext
    have hsp : Spec.map eBiIso.inv ≫ Spec.map (c'.ι.app w) ≫ σw = σBi := by
      rw [← Spec.map_comp, ← Spec.map_comp, hgD2, assoc, Iso.hom_inv_id, comp_id, hσRing]
    have hhi : Spec.map (cornerMapHom (c.ι.app w.right).hom (he₀_i.map (D.map w.hom).hom) he_i
          (by rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, c.w w.hom, hmap])) =
        Spec.map eBiIso.inv ≫ Spec.map (c'.ι.app w) :=
      (cA Spec.map <| CommRingCat.hom_ext <| RingHom.ext fun _ ↦ Subtype.ext rfl).trans
        (Spec.map_comp (c'.ι.app w) eBiIso.inv)
    change (sBi ≫ (mkMi w).left ≫ ((sbc p).map toW0).left) ≫ sbcP p W₀ = w₀.left
    exact (assoc sBi _ _).trans <|
      (cA (sBi ≫ ·) ((assoc _ _ _).trans <|
        (cA ((mkMi w).left ≫ ·)
          (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj p toW0)).trans <|
        (assoc _ _ toW0.left).symm.trans <| (cA (· ≫ toW0.left) (hmkMi w)))).trans <|
      (cA (sBi ≫ ·) ((cA (· ≫ toW0.left) hhi).trans <|
        (assoc (Spec.map eBiIso.inv) (Spec.map (c'.ι.app w)) _).trans <|
        (cA (Spec.map eBiIso.inv ≫ ·) (assoc (Spec.map (c'.ι.app w)) σw _).symm).trans <|
        (assoc (Spec.map eBiIso.inv) _ _).symm.trans <|
        (cA (· ≫ _) ((assoc (Spec.map eBiIso.inv) _ σw).trans hsp)))).trans <|
      (assoc sBi σBi _).symm.trans <| (cA (· ≫ _) hσBi_res).trans <|
      (assoc wDi ιW _).symm.trans <| (cA (· ≫ _) hwDi_fac).trans (pullback.lift_fst _ _ _)
  exact (ConcreteCategory.bijective_of_isIso
    (strictHenselianEtaleSectionsIsoClosedStalk B_i jBi ((eB p).obj F)).hom).1 <|
    (cH (strictHenselianEtaleSectionsIsoClosedStalk_hom B_i jBi ((eB p).obj F)) _).trans <|
      hst_eq.trans
        (cH (strictHenselianEtaleSectionsIsoClosedStalk_hom B_i jBi ((eB p).obj F)) _).symm

private lemma finiteStalkToStrictLocal_surjective {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω] [IsSepClosed Ω]
    (ι : Spec (.of R) ⟶ Y) [IsOpenImmersion ι] (F : EtSh.{u} X) :
    Function.Surjective (finiteStalkToStrictLocal (Ω := Ω) f ι F) := by
  let y := Spec.map (crH (algebraMap R Ω)) ≫ ι
  let A := TauCeti.StrictHenselization.algebra R Ω
  let ysh : Spec (.of A) ⟶ Y := Spec.map (crH (algebraMap R A)) ≫ ι
  let X_A := pullback f ysh
  let p : X_A ⟶ X := pullback.fst f ysh
  let qA : X_A ⟶ Spec (.of A) := pullback.snd f ysh
  let Φ := ptEt y
  let X_R := pullback f ι
  have : IsFinite (pullback.snd f ι) := inferInstance
  have : IsAffine X_R := isAffine_of_isAffineHom (pullback.snd f ι)
  let eXR := X_R.isoSpec
  let B₀ := Γ(X_R, ⊤)
  let φR : CommRingCat.of R ⟶ B₀ := (Scheme.ΓSpecIso (.of R)).inv ≫ (pullback.snd f ι).appTop
  have hφR_spec : Spec.map φR = eXR.inv ≫ pullback.snd f ι := by
    rw [Iso.eq_inv_comp]; change X_R.toSpecΓ ≫ Spec.map φR = _
    rw [show Spec.map φR = Spec.map (pullback.snd f ι).appTop ≫
      Spec.map (Scheme.ΓSpecIso (.of R)).inv from Spec.map_comp _ _, ← assoc,
      ← Scheme.toSpecΓ_naturality _, assoc, ← SpecMap_ΓSpecIso_hom (.of R), ← Spec.map_comp,
      Iso.inv_hom_id, Spec.map_id, comp_id]
  let _ : Algebra R B₀ := φR.hom.toAlgebra
  have : Module.Finite R B₀ :=
    RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φR).mp (hφR_spec.symm ▸ inferInstance))
  let eM := equivSmallModel (TauCeti.StrictHenselization.Neighbourhood R Ω)
  let J := SmallModel (TauCeti.StrictHenselization.Neighbourhood R Ω)
  have : IsFiltered J := IsFiltered.of_equivalence eM
  let D : J ⥤ CommRingCat.{u} := tensorDiag R B₀ Ω
  let c : Cocone D := tensorCocone R B₀ Ω
  let B := c.pt
  let _ : Algebra A c.pt := Algebra.TensorProduct.rightAlgebra
  have : Module.Finite A c.pt := moduleFinite_tensorProduct_right R B₀ A
  have : TauCeti.IsSemiperfectRing B := TauCeti.IsSemiperfectRing.of_henselianRing A B
  obtain ⟨n, e, he, hloc⟩ :=
    TauCeti.IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := B)
  let ιc (j : J) : D.obj j ⟶ CommRingCat.of B := c.ι.app j
  obtain ⟨hc⟩ := isColimit_tensor_diagram (R := R) (B₀ := B₀) (Ω := Ω)
  let j₀ : J := IsFiltered.nonempty.some
  let fPi : D.obj j₀ ⟶ CommRingCat.of (Fin n → D.obj j₀) := crH (Pi.constRingHom (Fin n) _)
  let gPi : CommRingCat.of (Fin n → D.obj j₀) ⟶ CommRingCat.of B := crH
    { toFun v := ∑ i : Fin n, (ιc j₀).hom (v i) * e i
      map_one' := by simp [he.complete]
      map_mul' u v := by
        simp only [Pi.mul_apply, map_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · linear_combination (ιc j₀).hom (u i) * (ιc j₀).hom (v i) * (he.idem i).eq.symm
        · intro j _ hji; linear_combination (ιc j₀).hom (u j) * (ιc j₀).hom (v i) * he.ortho hji
        · intro hi; exact absurd (Finset.mem_univ i) hi
      map_zero' := by simp
      map_add' u v := by simp [add_mul, Finset.sum_add_distrib] }
  have hgPi : fPi ≫ gPi = ιc j₀ := CommRingCat.hom_ext <| RingHom.ext fun x ↦ by
    change ∑ i : Fin n, (ιc j₀).hom x * e i = (ιc j₀).hom x
    rw [← Finset.mul_sum, he.complete, mul_one]
  obtain ⟨k₀, _, g', _, hg'⟩ := PaperLib.EtaleCohomology.exists_ringHom_descend_of_isColimit
    D c hc fPi (finitePresentation_piConst _ n) gPi hgPi
  let e₀ (i : Fin n) : D.obj k₀ := g'.hom (Pi.single i 1)
  have he₀_map (i : Fin n) : (ιc k₀).hom (e₀ i) = e i := by
    let p_i : Fin n → D.obj j₀ := Pi.single i 1
    have h1 := cH hg' p_i
    change (ιc k₀).hom (e₀ i) = ∑ j : Fin n, (ιc j₀).hom (p_i j) * e j at h1
    rw [h1, Finset.sum_eq_single i (fun j _ hji ↦ by simp [p_i, Pi.single_eq_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [p_i]
  have he₀ : CompleteOrthogonalIdempotents e₀ :=
    { idem i := by
        change g'.hom (Pi.single i 1) * g'.hom (Pi.single i 1) = g'.hom (Pi.single i 1)
        rw [← map_mul]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]
      ortho {i j} hij := by
        change g'.hom (Pi.single i 1) * g'.hom (Pi.single j 1) = 0
        rw [← map_mul, show (Pi.single i (1 : D.obj j₀) : Fin n → D.obj j₀) * Pi.single j 1 = 0 by
          ext r; by_cases hr : r = i <;> simp [hr, hij], map_zero]
      complete := by
        change ∑ i : Fin n, g'.hom (Pi.single i 1) = 1
        rw [← map_sum, show ∑ i : Fin n, (Pi.single i (1 : D.obj j₀) : Fin n → D.obj j₀) = 1 by
          ext r; simp [Finset.sum_apply, Pi.single_apply], map_one] }
  let pbA := specPullbackTensorIso f ι B₀ eXR hφR_spec A rfl (IsPullback.of_hasPullback f ysh)
  let eXA : Spec (.of B) ≅ X_A := pbA.1
  have heXA_qA := pbA.2.1
  have heXA_p := pbA.2.2
  let mkVU (j : J) : Y.Etale :=
    have : Algebra.Etale R ((TauCeti.StrictHenselization.diagram R Ω).obj j) :=
      (eM.inverse.obj j).etale
    have : Etale (Spec.map (crH (algebraMap R
        ((TauCeti.StrictHenselization.diagram R Ω).obj j))) ≫ ι) :=
      MorphismProperty.comp_mem (@Etale) _ _ ((HasRingHomProperty.Spec_iff (P := @Etale)).mpr
        ((RingHom.etale_algebraMap (R := R)).mpr this)) inferInstance
    etMk (Spec.map (crH (algebraMap R ((TauCeti.StrictHenselization.diagram R Ω).obj j))) ≫ ι)
  let mkPt (j : J) : Φ.fiber.obj (mkVU j) :=
    let N := eM.inverse.obj j
    Over.homMk (Spec.map (crH N.point.toRingHom)) <| by
      change Spec.map (crH N.point.toRingHom) ≫ Spec.map (crH (algebraMap R N.obj.left)) ≫ ι = _
      rw [← assoc, ← Spec.map_comp]; congr 1; apply cA Spec.map; apply CommRingCat.hom_ext
      ext r; exact N.point.commutes r
  let pbJ (j : J) := specPullbackTensorIso f ι B₀ eXR hφR_spec
    ((TauCeti.StrictHenselization.diagram R Ω).obj j) rfl (isPullback_sbc f (mkVU j))
  let mkIsoX (j : J) : Spec (D.obj j) ≅ ((sbc f).obj (mkVU j)).left := (pbJ j).1
  have hmkIsoX_proj (j : J) := (pbJ j).2.1
  have hmkIsoX_hom (j : J) := (pbJ j).2.2
  let mkVU_map {j₁ j₂ : J} (u : j₁ ⟶ j₂) : mkVU j₂ ⟶ mkVU j₁ :=
    oMk (Spec.map (crH ((TauCeti.StrictHenselization.diagram R Ω).map u).hom.toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ ≫ ι = Spec.map _ ≫ ι
      rw [← assoc, ← Spec.map_comp]; congr 1; apply cA Spec.map; apply CommRingCat.hom_ext
      ext r; exact ((TauCeti.StrictHenselization.diagram R Ω).map u).hom.commutes r) trivial
  have hmkIsoX_nat {j₁ j₂ : J} (u : j₁ ⟶ j₂) :
      Spec.map (D.map u) ≫ (mkIsoX j₁).hom = (mkIsoX j₂).hom ≫ ((sbc f).map (mkVU_map u)).left := by
    refine PaperLib.EtaleCohomology.smallEtaleBaseChange_scheme_hom_ext f (mkVU j₁) ?_ ?_
    · have hL := (assoc _ _ _).trans (cA (Spec.map (D.map u) ≫ ·) (hmkIsoX_proj j₁))
      have hR := (assoc _ _ _).trans <| (cA ((mkIsoX j₂).hom ≫ ·)
        (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj f (mkVU_map u))).trans <|
        (assoc _ _ _).symm.trans (cA (· ≫ (mkVU_map u).left) (hmkIsoX_proj j₂))
      let incl₁ : CommRingCat.of ((TauCeti.StrictHenselization.diagram R Ω).obj j₁) ⟶ D.obj j₁ :=
        crH (Algebra.TensorProduct.includeRight (R := R) (A := B₀)
          (B := (TauCeti.StrictHenselization.diagram R Ω).obj j₁)).toRingHom
      let incl₂ : CommRingCat.of ((TauCeti.StrictHenselization.diagram R Ω).obj j₂) ⟶ D.obj j₂ :=
        crH (Algebra.TensorProduct.includeRight (R := R) (A := B₀)
          (B := (TauCeti.StrictHenselization.diagram R Ω).obj j₂)).toRingHom
      let dMap : CommRingCat.of ((TauCeti.StrictHenselization.diagram R Ω).obj j₁) ⟶
          CommRingCat.of ((TauCeti.StrictHenselization.diagram R Ω).obj j₂) :=
        crH ((TauCeti.StrictHenselization.diagram R Ω).map u).hom.toRingHom
      have hcomm : incl₁ ≫ D.map u = dMap ≫ incl₂ := CommRingCat.hom_ext <| RingHom.ext fun _ ↦ rfl
      exact hL.trans <| ((Spec.map_comp incl₁ (D.map u)).symm.trans <|
        (cA Spec.map hcomm).trans (Spec.map_comp dMap incl₂)).trans hR.symm
    · have hL := (assoc _ _ _).trans (cA (Spec.map (D.map u) ≫ ·) (hmkIsoX_hom j₁))
      have hR := (assoc _ _ _).trans <| (cA ((mkIsoX j₂).hom ≫ ·) (MorphismProperty.Over.w
        ((sbc f).map (mkVU_map u)))).trans (hmkIsoX_hom j₂)
      have hincl : Spec.map (D.map u) ≫ Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom
            (R := R) (A := B₀) (B := (TauCeti.StrictHenselization.diagram R Ω).obj j₁))) =
          Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B₀)
            (B := (TauCeti.StrictHenselization.diagram R Ω).obj j₂))) :=
        (Spec.map_comp _ (D.map u)).symm.trans <| cA Spec.map <| CommRingCat.hom_ext <|
          RingHom.ext fun b ↦ by
            change b ⊗ₜ[R] ((TauCeti.StrictHenselization.diagram R Ω).map u).hom 1 = b ⊗ₜ[R] 1
            rw [map_one]
      exact hL.trans (((assoc _ _ _).symm.trans (cA (· ≫ _) hincl)).trans hR.symm)
  have hStep (j : J) : eXA.hom ≫ p =
      (Spec.map (ιc j) ≫ (mkIsoX j).hom) ≫ ((sbc f).obj (mkVU j)).hom := by
    have hincl : Spec.map (ιc j) ≫ Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom
          (R := R) (A := B₀) (B := (TauCeti.StrictHenselization.diagram R Ω).obj j))) =
        Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := B₀) (B := A))) :=
      (Spec.map_comp _ (ιc j)).symm.trans <| cA Spec.map <| CommRingCat.hom_ext <|
        RingHom.ext fun b ↦ by
          change b ⊗ₜ[R] TauCeti.StrictHenselization.stage R Ω (eM.inverse.obj j) 1 = b ⊗ₜ[R] 1
          rw [map_one]
    exact heXA_p.trans <| ((cA (· ≫ eXR.inv ≫ pullback.fst f ι) hincl.symm).trans
      (assoc _ _ _)).trans ((assoc _ _ _).trans (cA (Spec.map (ιc j) ≫ ·) (hmkIsoX_hom j))).symm
  have hmkIsoX_lim (j : J) :
      eXA.hom ≫ (finiteStalkLiftMap f ι (mkVU j) (mkPt j)).left ≫ sbcP p ((sbc f).obj (mkVU j)) =
        Spec.map (ιc j) ≫ (mkIsoX j).hom := by
    refine PaperLib.EtaleCohomology.smallEtaleBaseChange_scheme_hom_ext f (mkVU j) ?_ ?_
    · let stj := Spec.map (crH (TauCeti.StrictHenselization.stage R Ω (eM.inverse.obj j)).toRingHom)
      have hσ_eq :
          (existsUnique_strictHenselization_lift ι (mkVU j) (mkPt j).left
            (Over.w (mkPt j))).choose = stj :=
        ((existsUnique_strictHenselization_lift ι (mkVU j) (mkPt j).left
          (Over.w (mkPt j))).choose_spec.2 stj
          ⟨(assoc stj _ ι).symm.trans <| cA (· ≫ ι) <|
            (Spec.map_comp _ _).symm.trans <| cA Spec.map <| CommRingCat.hom_ext <|
              RingHom.ext fun r ↦ (TauCeti.StrictHenselization.stage R Ω
                (eM.inverse.obj j)).commutes r,
           (Spec.map_comp _ _).symm.trans <| cA Spec.map <| CommRingCat.hom_ext <|
            RingHom.ext fun b ↦ TauCeti.StrictHenselization.toTarget_stage_apply R Ω
              (eM.inverse.obj j) b⟩).symm
      have hL := (assoc eXA.hom _ _).trans <|
        (cA (eXA.hom ≫ ·) ((assoc _ _ _).trans (finiteStalkLiftMap_proj f ι (mkVU j)
          (mkPt j)))).trans <| (assoc eXA.hom qA _).symm.trans <|
        (cA (· ≫ _) heXA_qA).trans (cA (_ ≫ ·) hσ_eq)
      have hR := (assoc _ _ _).trans (cA (Spec.map (ιc j) ≫ ·) (hmkIsoX_proj j))
      let stH : CommRingCat.of ((TauCeti.StrictHenselization.diagram R Ω).obj j) ⟶
          CommRingCat.of A :=
        crH (TauCeti.StrictHenselization.stage R Ω (eM.inverse.obj j)).toRingHom
      let inclJ : CommRingCat.of ((TauCeti.StrictHenselization.diagram R Ω).obj j) ⟶ D.obj j :=
        crH (Algebra.TensorProduct.includeRight (R := R) (A := B₀)
          (B := (TauCeti.StrictHenselization.diagram R Ω).obj j)).toRingHom
      let inclA : CommRingCat.of A ⟶ CommRingCat.of B :=
        crH (Algebra.TensorProduct.includeRight (R := R) (A := B₀) (B := A)).toRingHom
      have hcomm : stH ≫ inclA = inclJ ≫ ιc j := CommRingCat.hom_ext <| RingHom.ext fun _ ↦ rfl
      exact hL.trans <| ((Spec.map_comp stH inclA).symm.trans <|
        (cA Spec.map hcomm).trans (Spec.map_comp inclJ (ιc j))).trans hR.symm
    · exact ((assoc eXA.hom _ _).trans <|
        (cA (eXA.hom ≫ ·) ((assoc _ _ _).trans <|
          (cA (_ ≫ ·) (PaperLib.EtaleCohomology.smallEtaleBaseChangeProj_comp_hom p
            ((sbc f).obj (mkVU j)))).trans <|
          (assoc _ _ p).symm.trans <|
          (cA (· ≫ p) (MorphismProperty.Over.w (finiteStalkLiftMap f ι (mkVU j)
            (mkPt j)))).trans (id_comp p)))).trans (hStep j)
  let UBi (i : Fin n) : X_A.Etale := etCornerObj (he.idem i) eXA.hom
  let toTopA (i : Fin n) : UBi i ⟶ etMk (𝟙 X_A) := oMk (UBi i).hom (comp_id _) trivial
  let UWi (i : Fin n) (w : Under k₀) : X.Etale :=
    etCornerObj ((he₀.idem i).map (D.map w.hom).hom)
      ((mkIsoX w.right).hom ≫ ((sbc f).obj (mkVU w.right)).hom)
  have he_map (i : Fin n) (w : Under k₀) : (ιc w.right).hom ((D.map w.hom).hom (e₀ i)) = e i := by
    change (D.map w.hom ≫ c.ι.app w.right).hom (e₀ i) = e i; rw [c.w w.hom]; exact he₀_map i
  let hCorner (i : Fin n) (w : Under k₀) :
      Spec (.of (he.idem i).Corner) ⟶ Spec (.of ((he₀.idem i).map (D.map w.hom).hom).Corner) :=
    Spec.map (cornerMapHom (ιc w.right).hom ((he₀.idem i).map (D.map w.hom).hom) (he.idem i)
      (he_map i w))
  have hCorner_sp (i : Fin n) (w : Under k₀) :
      Spec.map (crH (cornerCompress (he.idem i))) ≫ Spec.map (ιc w.right) =
        hCorner i w ≫ Spec.map (crH (cornerCompress ((he₀.idem i).map (D.map w.hom).hom))) :=
    specMap_cornerCompress_comp (ιc w.right).hom _ (he.idem i) (he_map i w)
  let mkMi (i : Fin n) (w : Under k₀) : UBi i ⟶ (sbc p).obj (UWi i w) :=
    let f_i := Spec.map (crH (cornerCompress (he.idem i)))
    oMk (pullback.lift (f_i ≫ eXA.hom) (hCorner i w)
      ((assoc f_i eXA.hom p).trans <| (cA (f_i ≫ ·) (hStep w.right)).trans <|
        (assoc f_i (Spec.map (ιc w.right) ≫ (mkIsoX w.right).hom) _).symm.trans <|
        (cA (· ≫ _) ((assoc f_i (Spec.map (ιc w.right)) (mkIsoX w.right).hom).symm.trans <|
          (cA (· ≫ (mkIsoX w.right).hom) (hCorner_sp i w)).trans (assoc _ _ _))).trans <|
        (assoc (hCorner i w) _ _).trans (cA (hCorner i w ≫ ·) (assoc _ _ _))) ≫
        (pbI p (UWi i w)).inv)
      ((pbI_inv_fst' p (UWi i w) _).trans (pullback.lift_fst _ _ _)) trivial
  intro t
  have hlift (i : Fin n) :
      ∃ (w : Under k₀) (s_i : F.obj.obj (op (UWi i w))),
        ((eB p).obj F).obj.map (mkMi i w).op (((eA p).unit.app F).hom.app _ s_i) =
          ((eB p).obj F).obj.map (toTopA i).op t :=
    exists_etale_corner_lift p F (A := A) D c hc eXA (fun j ↦ (sbc f).obj (mkVU j)) mkIsoX
      (fun u ↦ (assoc (Spec.map (D.map u)) _ _).symm.trans <|
        (cA (· ≫ _) (hmkIsoX_nat u)).trans <| (assoc (mkIsoX _).hom _ _).trans <|
          cA ((mkIsoX _).hom ≫ ·) (MorphismProperty.Over.w ((sbc f).map (mkVU_map u))))
      hStep (he.idem i) (hloc i) (he₀.idem i) (he₀_map i) (mkMi i)
      (fun w ↦ (pbI_inv_snd' p (UWi i w) _).trans (pullback.lift_snd _ _ _)) (toTopA i) rfl t
  classical
  choose w_i s_i hs_i using hlift
  let O : Finset (Under k₀) := Finset.univ.image w_i
  let w_top : Under k₀ := IsFiltered.sup O ∅
  let toTop (i : Fin n) : w_i i ⟶ w_top :=
    IsFiltered.toSup O ∅ (Finset.mem_image_of_mem w_i (Finset.mem_univ i))
  let e_top (i : Fin n) : D.obj w_top.right := (D.map w_top.hom).hom (e₀ i)
  have he_top : CompleteOrthogonalIdempotents e_top :=
    { idem i := (he₀.idem i).map (D.map w_top.hom).hom
      ortho {i j} hij := (map_mul (D.map w_top.hom).hom (e₀ i) (e₀ j)).symm.trans <|
        (cA (D.map w_top.hom).hom (he₀.ortho hij)).trans (map_zero _)
      complete := (map_sum (D.map w_top.hom).hom e₀ Finset.univ).symm.trans <|
        (cA (D.map w_top.hom).hom he₀.complete).trans (map_one _) }
  let U_top (i : Fin n) : X.Etale := UWi i w_top
  let g_top (i : Fin n) : U_top i ⟶ (sbc f).obj (mkVU w_top.right) :=
    oMk (Spec.map (crH (cornerCompress (he_top.idem i))) ≫ (mkIsoX w_top.right).hom)
      (assoc _ _ _) trivial
  have hcov_top : ⋃ i : Fin n, Set.range (g_top i).left = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp
      ((range_specCorner_cover he_top).symm ▸ Set.mem_univ ((mkIsoX w_top.right).inv x))
    exact ⟨i, y, (cA (mkIsoX w_top.right).hom hy).trans <|
      cA (fun φ : ((sbc f).obj (mkVU w_top.right)).left ⟶ _ ↦ φ x) (mkIsoX w_top.right).inv_hom_id⟩
  let step_i (i : Fin n) : U_top i ⟶ UWi i (w_i i) :=
    let hce : (D.map (toTop i).right).hom ((D.map (w_i i).hom).hom (e₀ i)) = e_top i := by
      rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← D.map_comp, Under.w (toTop i)]
    let φc := Spec.map (cornerMapHom (D.map (toTop i).right).hom
      ((he₀.idem i).map (D.map (w_i i).hom).hom) (he_top.idem i) hce)
    oMk φc ((assoc φc _ _).symm.trans <| (cA (· ≫ _) (specMap_cornerCompress_comp
      (D.map (toTop i).right).hom ((he₀.idem i).map (D.map (w_i i).hom).hom)
      (he_top.idem i) hce).symm).trans <| (assoc _ _ _).trans <| cA (_ ≫ ·) <|
      (assoc _ _ _).symm.trans <| (cA (· ≫ _) (hmkIsoX_nat (toTop i).right)).trans <|
      (assoc (mkIsoX w_top.right).hom _ _).trans <| cA ((mkIsoX w_top.right).hom ≫ ·)
        (MorphismProperty.Over.w ((sbc f).map _))) trivial
  obtain ⟨s_top, hs_top⟩ := sh_glue_smallEtale F U_top g_top hcov_top
    (fun i ↦ F.obj.map (step_i i).op (s_i i)) fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have : IsOpenImmersion (Spec.map (crH (cornerCompress (he_top.idem i)))) :=
          isOpenImmersion_specCorner (he_top.idem i)
        have : IsOpenImmersion (g_top i).left :=
          MorphismProperty.comp_mem (@IsOpenImmersion) _ _ this inferInstance
        have : Mono (g_top i) := ⟨fun _ _ hab ↦ MorphismProperty.Over.Hom.ext <|
          (cancel_mono (g_top i).left).mp (cA (·.left) hab)⟩
        rw [(cancel_mono (g_top i)).mp
          (pullback.condition : pullback.fst (g_top i) (g_top i) ≫ _ = _)]
      · let eP := PreservesPullback.iso (Scheme.Etale.forget X ⋙ Over.forget X) (g_top i) (g_top j)
        have : IsEmpty (pullback (g_top i) (g_top j)).left := ⟨fun z ↦
          (isEmpty_pullback_specCorner he_top hij).false
            (pullback.lift (pullback.fst (g_top i).left (g_top j).left) (pullback.snd _ _)
              ((cancel_mono (mkIsoX w_top.right).hom).mp <| (assoc _ _ _).trans <|
                (pullback.condition (f := (g_top i).left) (g := (g_top j).left)).trans
                  (assoc _ _ _).symm) (eP.hom z))⟩
        exact @Subsingleton.elim _ (subsingleton_obj_of_isEmpty_smallEtale F _) _ _
  refine ⟨Φ.toPresheafFiber (mkVU w_top.right) (mkPt w_top.right) ((eF f).obj F).obj s_top, ?_⟩
  refine (cH (Φ.toPresheafFiber_presheafFiberDesc (P := ((eF f).obj F).obj) _ _
    (mkVU w_top.right) (mkPt w_top.right)) s_top).trans <| sub_eq_zero.mp <|
    sh_sep_smallEtale ((eB p).obj F) UBi toTopA (by
      ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp
        ((range_specCorner_cover he).symm ▸ Set.mem_univ (eXA.inv x))
      exact ⟨i, y, (cA eXA.hom hy).trans (cA (fun φ : X_A ⟶ X_A ↦ φ x) eXA.inv_hom_id)⟩)
    fun i ↦ by
      rw [map_sub, sub_eq_zero]
      have hmor1 : toTopA i ≫ finiteStalkLiftMap f ι (mkVU w_top.right) (mkPt w_top.right) =
          mkMi i w_top ≫ (sbc p).map (g_top i) :=
        PaperLib.EtaleCohomology.smallEtaleBaseChange_hom_ext p <| (assoc _ _ _).trans <|
          ((assoc _ eXA.hom _).trans (cA (_ ≫ ·) (hmkIsoX_lim w_top.right))).trans <|
          ((assoc _ _ _).symm.trans <| (cA (· ≫ _) (hCorner_sp i w_top)).trans
            (assoc _ _ _)).trans ((assoc _ _ _).trans <| (cA ((mkMi i w_top).left ≫ ·)
            (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj p (g_top i))).trans <|
            (assoc _ _ _).symm.trans <| cA (· ≫ (g_top i).left)
              ((pbI_inv_snd' p (U_top i) _).trans (pullback.lift_snd _ _ _))).symm
      have hmor2 : mkMi i w_top ≫ (sbc p).map (step_i i) = mkMi i (w_i i) :=
        PaperLib.EtaleCohomology.smallEtaleBaseChange_hom_ext p <|
          ((assoc _ _ _).trans <| (cA ((mkMi i w_top).left ≫ ·)
            (PaperLib.EtaleCohomology.smallEtaleBaseChange_map_proj p (step_i i))).trans <|
            (assoc _ _ _).symm.trans <| cA (· ≫ (step_i i).left)
              ((pbI_inv_snd' p (U_top i) _).trans (pullback.lift_snd _ _ _))).trans <|
          (((Spec.map_comp _ _).symm.trans <| cA Spec.map <| CommRingCat.hom_ext <|
            RingHom.ext fun x ↦ Subtype.ext <| by
              change (D.map (toTop i).right ≫ c.ι.app w_top.right).hom x.1 =
                (c.ι.app (w_i i).right).hom x.1
              rw [c.w (toTop i).right]) :
            hCorner i w_top ≫ (step_i i).left = hCorner i (w_i i)).trans
            ((pbI_inv_snd' p (UWi i (w_i i)) _).trans (pullback.lift_snd _ _ _)).symm
      have hnat := cH (((eA p).unit.app F).hom.naturality (g_top i).op) s_top
      have hnat2 := cH (((eA p).unit.app F).hom.naturality (step_i i).op) (s_i i)
      have hstep1 := (cH ((((eB p).obj F).obj.map_comp _ _).symm.trans <|
        (cA ((eB p).obj F).obj.map (op_comp.symm.trans <|
          (cA Quiver.Hom.op hmor1).trans op_comp)).trans
        (((eB p).obj F).obj.map_comp _ _)) (((eA p).unit.app F).hom.app _ s_top)).trans <|
        cA (((eB p).obj F).obj.map (mkMi i w_top).op) hnat.symm
      have hstep2 := (cA (((eB p).obj F).obj.map (mkMi i w_top).op) hnat2).trans <|
        cH ((((eB p).obj F).obj.map_comp _ _).symm.trans <|
          cA ((eB p).obj F).obj.map (op_comp.symm.trans (cA Quiver.Hom.op hmor2)))
          (((eA p).unit.app F).hom.app _ (s_i i))
      exact (hstep1.trans ((cA (fun x ↦ ((eB p).obj F).obj.map (mkMi i w_top).op
        (((eA p).unit.app F).hom.app _ x)) (hs_top i)).trans hstep2)).trans (hs_i i)

/-- **SGA 4 VIII §5.5 (Explicit Finite Pushforward Stalk Formula)**: for a finite morphism
`f : X ⟶ Y`, affine open `ι : Spec R ↪ Y`, and geometric point `y = Spec Ω ⟶ Spec R ⟶ Y`, the
canonical comparison map `finiteStalkToStrictLocal` is an isomorphism
`(f_* F)_y ≅ Γ(X ×_Y Spec O^{sh}_{R, Ω}, p^* F)`. -/
@[expose] def finitePushforwardStalkIsoStrictLocal {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f]
    {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω] [IsSepClosed Ω]
    (ι : Spec (.of R) ⟶ Y) [IsOpenImmersion ι]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap R Ω)) ≫ ι)).sheafFiber.obj
        ((f.smallEtalePushforward AddCommGrpCat.{u}).obj F) ≅
      (((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R
        (TauCeti.StrictHenselization.algebra R Ω))) ≫ ι)).smallEtalePullback
        AddCommGrpCat.{u}).obj F).obj.obj (op (Scheme.Etale.mk (𝟙 _))) :=
  @asIso _ _ _ _ (finiteStalkToStrictLocal (Ω := Ω) f ι F)
    ((ConcreteCategory.isIso_iff_bijective _).mpr
      (by exact ⟨finiteStalkToStrictLocal_injective (Ω := Ω) f ι F,
        finiteStalkToStrictLocal_surjective (Ω := Ω) f ι F⟩))

/-- The forward map of `finitePushforwardStalkIsoStrictLocal` is `finiteStalkToStrictLocal`. -/
@[simp] theorem finitePushforwardStalkIsoStrictLocal_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω] [IsSepClosed Ω]
    (ι : Spec (.of R) ⟶ Y) [IsOpenImmersion ι]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :
    (finitePushforwardStalkIsoStrictLocal (Ω := Ω) f ι F).hom =
      finiteStalkToStrictLocal (Ω := Ω) f ι F := rfl

end FinitePushforwardStalkFormula

end PaperLib.AlgebraicGeometry.Cohomology.Etale
