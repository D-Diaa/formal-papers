/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange.ProjLineSpec
public import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
public import TauCeti.AlgebraicGeometry.FiniteEtale.Basic
public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.FiniteEtale.Kummer
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Noetherian.Basic
import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleCurveAffine
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.Sites.EtaleSepClosed
import TauCeti.RingTheory.Etale.NoetherianDescent
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.FiniteEtale
import TauCeti.RingTheory.PowerSeries.Hensel
import TauCeti.RingTheory.StrictHenselization.Henselian
import TauCeti.RingTheory.StrictHenselization.Lift
import TauCeti.RingTheory.StrictHenselization.Noetherian
import TauCeti.RingTheory.StrictHenselization.ResidueField
import TauCeti.Topology.Sheaves.Cohomology.Instances
/-!
# Proper Base Change Equivalences, Finite Étale Covers, Descent, and Witnesses

Builds on `ProjLineSpec` for strictly Henselian local `(A, 𝔪, k)` and `n ∈ Aˣ`: `𝔾_m` and proper
base change equivalences (`H⁰, H¹, H², H^q`), naturality, finite étale cover splitting and `π₁ = 1`,
Noetherian descent, filtered colimits, and witnesses (SGA 1, 4; Milne; standard Lean axioms). -/
public section
noncomputable section
open CategoryTheory Abelian Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti
  TauCeti.AlgebraicGeometry TauCeti.CategoryTheory TauCeti.FiniteEtaleScheme
  PaperLib.AlgebraicGeometry.Cohomology PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
  PaperLib.EtaleCohomology
open scoped TensorProduct Polynomial PowerSeries
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange
attribute [local instance high] instHasSheafifySmallEtaleAddCommGrpCat
  instHasExtSheafSmallEtaleAddCommGrpCat instHasSheafifyOpensAddCommGrpCat
  instHasExtSheafOpensAddCommGrpCat instAddCommGroupSheafHBC
private lemma isUnit_nat_mapLiftBC {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (hn : IsUnit (n : R)) : IsUnit (n : S) := by simpa only [map_natCast] using hn.map φ

private lemma bijective_of_comp_eqLiftBC {X Y Z : Type*} {f : X → Y} {g : Y → Z} {h : X → Z}
    (heq : g ∘ f = h) (hf : Function.Bijective f) (hh : Function.Bijective h) :
    Function.Bijective g :=
  ⟨fun b₁ b₂ hb ↦ let ⟨_, h₁⟩ := hf.2 b₁; let ⟨_, h₂⟩ := hf.2 b₂; h₁ ▸ h₂ ▸ congrArg f
    (hh.1 (by rw [← heq, Function.comp_apply, Function.comp_apply, h₁, h₂, hb])),
   fun c ↦ let ⟨a, ha⟩ := hh.2 c; ⟨f a, (congrFun heq a).trans ha⟩⟩

private lemma torsionFree_of_inj_nsmulLiftBC {G : Type u} [AddCommGroup G] {n : ℕ}
    (h : Function.Injective (n • · : G → G)) (x : G) (hx : n • x = 0) : x = 0 :=
  h (hx.trans (smul_zero n).symm)

private def pbMuLiftBC {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ) :
    (smallEtaleMuTensor Y n r).H q →+ (smallEtaleMuTensor X n r).H q :=
  smallEtaleMuTensorCohomologyPullback f n r q

private def pbGmLiftBC {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) :
    Y.smallEtaleGm.H q →+ X.smallEtaleGm.H q := smallEtaleGmCohomologyPullback f q

private def muH0LiftBC {R : Type u} [CommRing R] {X : Scheme.{u}} (π : X ⟶ Spec (.of R)) (n r : ℕ) :
    muTensorGroup R n r →+ (smallEtaleMuTensor X n r).H 0 := muTensorToH0 π n r

private lemma muH0_bijLiftBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (muH0LiftBC (projectiveLine A ↘ Spec (.of A)) n r) :=
  muTensorToH0_projectiveLine_bijective A hn r

private lemma muH0_pbLiftBC {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {X Y : Scheme.{u}} (f : X ⟶ Y) (πX : X ⟶ Spec (.of S)) (πY : Y ⟶ Spec (.of R))
    (hsq : f ≫ πY = πX ≫ Spec.map (CommRingCat.ofHom φ)) (n r : ℕ) (a : muTensorGroup R n r) :
    pbMuLiftBC f n r 0 (muH0LiftBC πY n r a) = muH0LiftBC πX n r (muTensorGroupMap φ n r a) :=
  muTensorToH0_pullback φ f πX πY hsq n r a

private lemma pb_bij_subLiftBC {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ)
    (hY : Subsingleton ((smallEtaleMuTensor Y n r).H q))
    (hX : Subsingleton ((smallEtaleMuTensor X n r).H q)) :
    Function.Bijective (pbMuLiftBC f n r q) :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

private lemma square_comm_of_surjLiftBC {A B C D E F G H : Type*} {pA : E → A} {pB : F → B}
    {pC : G → C} {pD : H → D} {fAB : A → B} {fAC : A → C} {fBD : B → D} {fCD : C → D}
    {gEF : E → F} {gEG : E → G} {gFH : F → H} {gGH : G → H} (hpA : Function.Surjective pA)
    (h1 : ∀ e, fAB (pA e) = pB (gEF e)) (h2 : ∀ f, fBD (pB f) = pD (gFH f))
    (h3 : ∀ e, fAC (pA e) = pC (gEG e)) (h4 : ∀ g, fCD (pC g) = pD (gGH g))
    (hbot : ∀ e, gFH (gEF e) = gGH (gEG e)) (x : A) : fBD (fAB x) = fCD (fAC x) := by
  obtain ⟨e, rfl⟩ := hpA x; rw [h1, h2, h3, h4, hbot]

private lemma sheafH_iso_bijectiveLiftBC {X : Scheme.{u}}
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ G) [IsIso f] (q : ℕ) :
    Function.Bijective (Sheaf.H.map f q) :=
  Function.bijective_iff_has_inverse.mpr ⟨Sheaf.H.map (inv f) q, fun x ↦
    (Sheaf.H.map_comp_apply f (inv f) x).symm.trans (IsIso.hom_inv_id f ▸ Sheaf.H.map_id_apply x),
    fun y ↦ (Sheaf.H.map_comp_apply (inv f) f y).symm.trans
      (IsIso.inv_hom_id f ▸ Sheaf.H.map_id_apply y)⟩

private lemma muTensorGroupMap_bijectiveBC {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (n : ℕ) (hbij : Function.Bijective (restrictRootsOfUnity φ n)) :
    ∀ r : ℕ, Function.Bijective (muTensorGroupMap φ n r)
  | 0 => Function.bijective_id
  | s + 1 =>
    let h1 : Function.Bijective (muTensorGroupMap φ n 1) :=
      Additive.ofMul.bijective.comp (hbij.comp Additive.toMul.bijective)
    let rec go : ∀ t : ℕ, Function.Bijective (muTensorGroupMap φ n (t + 1))
      | 0 => h1
      | t + 1 => by
        let e := TensorProduct.congr (AddEquiv.ofBijective _ (go t)).toIntLinearEquiv
          (AddEquiv.ofBijective _ h1).toIntLinearEquiv
        have heq : (muTensorGroupMap φ n (t + 2)).toIntLinearMap = e.toLinearMap :=
          TensorProduct.ext' fun _ _ ↦ rfl
        rw [show (muTensorGroupMap φ n (t + 2) : _ → _) = e from
          funext fun x ↦ LinearMap.congr_fun heq x]; exact e.bijective
    go s

private lemma isSepClosed_residueField_fieldLiftBC (k : Type u) [Field k] [IsSepClosed k] :
    IsSepClosed (IsLocalRing.ResidueField k) :=
  let e : k ≃+* IsLocalRing.ResidueField k := RingEquiv.ofBijective (IsLocalRing.residue k)
    ⟨(IsLocalRing.residue k).injective, IsLocalRing.residue_surjective⟩
  ⟨fun p hp ↦ by
    have hsp : ((p.map e.symm.toRingHom).map e.toRingHom).Splits :=
      IsSepClosed.splits_domain (p.map e.symm.toRingHom) hp.map
    rwa [Polynomial.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
      RingEquiv.comp_symm, Polynomial.map_id] at hsp⟩

private def pbMuEquivLiftBC {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ)
    (hb : Function.Bijective (pbMuLiftBC f n r q)) :
    (smallEtaleMuTensor Y n r).H q ≃+ (smallEtaleMuTensor X n r).H q :=
  AddEquiv.ofBijective (pbMuLiftBC f n r q) hb

private lemma pbMuEquivLiftBC_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (n r q : ℕ)
    (hb : Function.Bijective (pbMuLiftBC f n r q)) (x : (smallEtaleMuTensor Y n r).H q) :
    pbMuEquivLiftBC f n r q hb x = pbMuLiftBC f n r q x := rfl
/-! ### Part 1: Proper Base Change Specialization Equivalences and Compatibilities -/
section SpecializationEquivsAndNaturality
private def gmH1SymmTransLiftBC {X Y : Scheme.{u}} (e1 : ℤ ≃+ X.smallEtaleGm.H 1)
    (e2 : ℤ ≃+ Y.smallEtaleGm.H 1) : X.smallEtaleGm.H 1 ≃+ Y.smallEtaleGm.H 1 := e1.symm.trans e2

private lemma gmH1SymmTrans_apply_oneBC {X Y : Scheme.{u}} (e1 : ℤ ≃+ X.smallEtaleGm.H 1)
    (e2 : ℤ ≃+ Y.smallEtaleGm.H 1) {a : X.smallEtaleGm.H 1} {b : Y.smallEtaleGm.H 1}
    (ha : e1 1 = a) (hb : e2 1 = b) : gmH1SymmTransLiftBC e1 e2 a = b := by
  change e2 (e1.symm a) = b; rw [← ha, e1.symm_apply_apply, hb]

/-- **Unconditional closed-fiber `H¹_ét(ℙ¹_A, 𝔾_m) ≃+ H¹_ét(ℙ¹_k, 𝔾_m)`** over local `A`. -/
def projLineClosedFiberEtaleH1GmEquiv (A : Type u) [CommRing A] [IsLocalRing A] :
    (projectiveLine A).smallEtaleGm.H 1 ≃+
      (projectiveLine (IsLocalRing.ResidueField A)).smallEtaleGm.H 1 :=
  gmH1SymmTransLiftBC (projLineEtaleH1GmEquivInt A)
    (projLineEtaleH1GmEquivInt (IsLocalRing.ResidueField A))

/-- Evaluation of `projLineClosedFiberEtaleH1GmEquiv` as closed-fiber restriction. -/
@[simp] theorem projLineClosedFiberEtaleH1GmEquiv_apply (A : Type u) [CommRing A] [IsLocalRing A]
    (x : (projectiveLine A).smallEtaleGm.H 1) :
    projLineClosedFiberEtaleH1GmEquiv A x =
      smallEtaleGmCohomologyPullback (projectiveLineClosedFiber A) 1 x := by
  obtain ⟨m, rfl⟩ := (projLineEtaleH1GmEquivInt A).surjective x
  exact (congrArg (projLineEtaleH1GmEquivInt (IsLocalRing.ResidueField A))
    ((projLineEtaleH1GmEquivInt A).symm_apply_apply m)).trans
    (projLineEtaleH1GmEquivInt_pullback (IsLocalRing.residue A) m).symm

/-- `projLineClosedFiberEtaleH1GmEquiv` maps `twistingEtaleClass A` to `twistingEtaleClass k`. -/
theorem projLineClosedFiberEtaleH1GmEquiv_twisting (A : Type u) [CommRing A] [IsLocalRing A] :
    projLineClosedFiberEtaleH1GmEquiv A (twistingEtaleClass A) =
      twistingEtaleClass (IsLocalRing.ResidueField A) :=
  gmH1SymmTrans_apply_oneBC (projLineEtaleH1GmEquivInt A)
    (projLineEtaleH1GmEquivInt (IsLocalRing.ResidueField A))
    (projLineEtaleH1GmEquivInt_one A) (projLineEtaleH1GmEquivInt_one _)

private theorem projLineSpecH0_bijBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (pbMuLiftBC (projectiveLineClosedFiber A) n r 0) :=
  have : IsSepClosed (IsLocalRing.ResidueField (IsLocalRing.ResidueField A)) :=
    isSepClosed_residueField_fieldLiftBC (IsLocalRing.ResidueField A)
  bijective_of_comp_eqLiftBC (funext fun a ↦ muH0_pbLiftBC (IsLocalRing.residue A)
      (projectiveLineClosedFiber A) _ _ (projectiveLineMap_comp_over _) n r a)
    (muH0_bijLiftBC A hn r) ((muH0_bijLiftBC (IsLocalRing.ResidueField A)
      (isUnit_nat_mapLiftBC (IsLocalRing.residue A) hn) r).comp
      (muTensorGroupResidueEquiv A hn r).bijective)

/-- **Unconditional degree-`0` base change** `H⁰(ℙ¹_A, μ_n^{⊗ r}) ≃+ H⁰(ℙ¹_k, μ_n^{⊗ r})`. -/
def projLineSpecH0Equiv (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    (smallEtaleMuTensor (projectiveLine A) n r).H 0 ≃+
      (smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H 0 :=
  pbMuEquivLiftBC (projectiveLineClosedFiber A) n r 0 (projLineSpecH0_bijBC A hn r)

/-- Evaluation of `projLineSpecH0Equiv` as closed-fiber restriction. -/
@[simp] theorem projLineSpecH0Equiv_apply (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ)
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H 0) :
    projLineSpecH0Equiv A hn r x =
      smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r 0 x :=
  pbMuEquivLiftBC_apply (projectiveLineClosedFiber A) n r 0 _ x

private theorem projLineSpecH1_bijBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ) :
    Function.Bijective (pbMuLiftBC (projectiveLineClosedFiber A) n r 1) := by
  let k := IsLocalRing.ResidueField A; have := isSepClosed_residueField_fieldLiftBC k
  exact pb_bij_subLiftBC _ n r 1 (subsingleton_projLine_H1_muTensor_uncond A hn r)
    (subsingleton_projLine_H1_muTensor_uncond k (isUnit_nat_mapLiftBC (IsLocalRing.residue A) hn) r)

private theorem projLineSpecH2_bijBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ)
    (hTors : ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0) :
    Function.Bijective (pbMuLiftBC (projectiveLineClosedFiber A) n r 2) :=
  (projLineSpecH2_bijective_iff_H2Gm_nTorsionFree A hn r).mpr hTors

/-- **Degree-`2` proper base change equivalence** under `H²_ét(ℙ¹_A, 𝔾_m)[n] = 0` alone. -/
def projLineSpecH2Equiv (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ)
    (hTors : ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0) :
    (smallEtaleMuTensor (projectiveLine A) n r).H 2 ≃+
      (smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H 2 :=
  pbMuEquivLiftBC (projectiveLineClosedFiber A) n r 2 (projLineSpecH2_bijBC A hn r hTors)

/-- Evaluation of `projLineSpecH2Equiv` as closed-fiber restriction. -/
@[simp] theorem projLineSpecH2Equiv_apply (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r : ℕ)
    (hTors : ∀ x : (projectiveLine A).smallEtaleGm.H 2, n • x = 0 → x = 0)
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H 2) :
    projLineSpecH2Equiv A hn r hTors x =
      smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r 2 x :=
  pbMuEquivLiftBC_apply (projectiveLineClosedFiber A) n r 2 _ x

private lemma nat_cases4LiftBC {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (h3 : ∀ d, P (d + 3)) : ∀ q, P q | 0 => h0 | 1 => h1 | 2 => h2 | d + 3 => h3 d

private theorem projLineSpecHAll_bijBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hDiv : ∀ d, Function.Bijective (fun x : (projectiveLine A).smallEtaleGm.H (d + 2) ↦ n • x)) :
    Function.Bijective (pbMuLiftBC (projectiveLineClosedFiber A) n r q) := by
  refine nat_cases4LiftBC
    (P := fun q ↦ Function.Bijective (pbMuLiftBC (projectiveLineClosedFiber A) n r q))
    (projLineSpecH0_bijBC A hn r) (projLineSpecH1_bijBC A hn r)
    (projLineSpecH2_bijBC A hn r (torsionFree_of_inj_nsmulLiftBC (hDiv 0).1)) (fun d ↦ ?_) q
  let k := IsLocalRing.ResidueField A; have hnk := isUnit_nat_mapLiftBC (IsLocalRing.residue A) hn
  have : NeZero n := ⟨by rintro rfl; simp at hnk⟩
  have : IsSepClosed (IsLocalRing.ResidueField k) := isSepClosed_residueField_fieldLiftBC k
  obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian k hnk
  have : IsCyclic (rootsOfUnity n k) := ⟨⟨ζ, fun u ↦ let ⟨i, hi⟩ := hpow u; ⟨i.val, by simp [hi]⟩⟩⟩
  let eZ : TensorProduct ℤ (ZMod n) (ZMod n) ≃+ ZMod n := AddEquiv.ofBijective
    (TensorProduct.lift (LinearMap.mul ℤ (ZMod n))).toAddMonoidHom <|
      Function.bijective_iff_has_inverse.mpr ⟨(· ⊗ₜ[ℤ] (1 : ZMod n)), fun t ↦
        TensorProduct.inductionOn t (fun a b ↦ by
          obtain ⟨m, rfl⟩ := ZMod.intCast_surjective b
          change (a * (m : ZMod n)) ⊗ₜ[ℤ] (1 : ZMod n) = a ⊗ₜ[ℤ] (m : ZMod n)
          rw [mul_comm a _, ← zsmul_eq_mul, TensorProduct.smul_tmul, zsmul_eq_mul, mul_one])
          (fun _ _ h₁ h₂ ↦ by dsimp only at h₁ h₂ ⊢; rw [map_add, TensorProduct.add_tmul, h₁, h₂]),
        mul_one⟩
  let e1 := (isPrimitiveRoot_of_sep hnk ζ hsep).zmodEquivRootsOfUnity
  let rec eqR : ∀ t : ℕ, ZMod n ≃+ muTensorGroup k n t
    | 0 => ⟨⟨ULift.up, ULift.down, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ | 1 => e1
    | t + 2 => eZ.symm.trans (TensorProduct.congr (eqR (t + 1)).toIntLinearEquiv
        e1.toIntLinearEquiv).toAddEquiv
  let π := projectiveLine k ↘ Spec (.of k)
  have := isIso_smallEtaleMuTensorConstHom π hnk 1; have := isIso_smallEtaleMuTensorConstHom π hnk r
  let eSh := (smallEtaleMuTensorOneIso (projectiveLine k) n).symm ≪≫
    (asIso (smallEtaleMuTensorConstHom π n 1)).symm ≪≫
    (constantSheaf (projectiveLine k).smallEtaleTopology AddCommGrpCat.{u}).mapIso
      ((eqR 1).symm.trans (eqR r)).toAddCommGrpIso ≪≫ asIso (smallEtaleMuTensorConstHom π n r)
  have := subsingleton_projLine_H_mu_of_ne_zero_ne_two k n hnk (q := d + 3) (by omega) (by omega)
  exact pb_bij_subLiftBC _ n r (d + 3)
    ((subsingleton_projLine_H_add_three_muTensor_iff A hn r d).mpr ⟨(hDiv d).2, (hDiv (d + 1)).1⟩)
    (sheafH_iso_bijectiveLiftBC eSh.inv (d + 3)).1.subsingleton

/-- **All-degree proper base change** assuming bijectivity of `n • ·` on `H^{d+2}(ℙ¹_A, 𝔾_m)`. -/
def projLineSpecHAllEquiv (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hDiv : ∀ d, Function.Bijective (fun x : (projectiveLine A).smallEtaleGm.H (d + 2) ↦ n • x)) :
    (smallEtaleMuTensor (projectiveLine A) n r).H q ≃+
      (smallEtaleMuTensor (projectiveLine (IsLocalRing.ResidueField A)) n r).H q :=
  pbMuEquivLiftBC (projectiveLineClosedFiber A) n r q (projLineSpecHAll_bijBC A hn r q hDiv)

/-- Evaluation of `projLineSpecHAllEquiv` as closed-fiber restriction. -/
@[simp] theorem projLineSpecHAllEquiv_apply (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ} (hn : IsUnit (n : A)) (r q : ℕ)
    (hDiv : ∀ d : ℕ, Function.Bijective (fun x : (projectiveLine A).smallEtaleGm.H (d + 2) ↦ n • x))
    (x : (smallEtaleMuTensor (projectiveLine A) n r).H q) :
    projLineSpecHAllEquiv A hn r q hDiv x =
      smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) n r q x :=
  pbMuEquivLiftBC_apply (projectiveLineClosedFiber A) n r q _ x

private lemma projLineSpecH0_pb_localHomW {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing A] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField A)]
    (φ : A →+* B) [IsLocalHom φ] {n : ℕ}
    (hnA : IsUnit (n : A)) (r : ℕ) (x : (smallEtaleMuTensor (projectiveLine A) n r).H 0) :
    pbMuLiftBC (projectiveLineClosedFiber B) n r 0 (pbMuLiftBC (projectiveLineMap φ) n r 0 x) =
      pbMuLiftBC (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r 0
        (pbMuLiftBC (projectiveLineClosedFiber A) n r 0 x) :=
  have hres : (IsLocalRing.residue B).comp φ = (IsLocalRing.ResidueField.map φ).comp
      (IsLocalRing.residue A) := RingHom.ext fun z ↦ (IsLocalRing.ResidueField.map_residue φ z).symm
  square_comm_of_surjLiftBC (muH0_bijLiftBC A hnA r).2
    (muH0_pbLiftBC φ _ _ _ (projectiveLineMap_comp_over _) n r)
    (muH0_pbLiftBC (IsLocalRing.residue B) _ _ _ (projectiveLineMap_comp_over _) n r)
    (muH0_pbLiftBC (IsLocalRing.residue A) _ _ _ (projectiveLineMap_comp_over _) n r)
    (muH0_pbLiftBC (IsLocalRing.ResidueField.map φ) _ _ _ (projectiveLineMap_comp_over _) n r)
    (fun a ↦ by
      rw [← AddMonoidHom.comp_apply, ← muTensorGroupMap_comp, hres, muTensorGroupMap_comp]; rfl) x

/-- **Unconditional local-homomorphism compatibility of `projLineSpecH0Equiv`**. -/
theorem projLineSpecH0_localHom_comm {A B : Type u} [CommRing A] [CommRing B]
    [HenselianLocalRing A] [HenselianLocalRing B] [IsSepClosed (IsLocalRing.ResidueField A)]
    [IsSepClosed (IsLocalRing.ResidueField B)] (φ : A →+* B) [IsLocalHom φ] {n : ℕ}
    (hnA : IsUnit (n : A)) (r : ℕ) (x : (smallEtaleMuTensor (projectiveLine A) n r).H 0) :
    projLineSpecH0Equiv B (by simpa only [map_natCast] using hnA.map φ) r
        (smallEtaleMuTensorCohomologyPullback (projectiveLineMap φ) n r 0 x) =
      smallEtaleMuTensorCohomologyPullback (projectiveLineMap (IsLocalRing.ResidueField.map φ)) n r
        0 (projLineSpecH0Equiv A hnA r x) := projLineSpecH0_pb_localHomW φ hnA r x

/-- **Unconditional modulus-reduction compatibility** of `projLineSpecH0Equiv` for `m ∣ m'`. -/
theorem projLineSpecH0_modulus_comm (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] {m m' : ℕ} (hd : m ∣ m') (hm' : IsUnit (m' : A))
    (r : ℕ) (x : (smallEtaleMuTensor (projectiveLine A) m' r).H 0) :
    projLineSpecH0Equiv A (isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hm') r
        (Sheaf.H.map (smallEtaleMuTensorModulusHom (projectiveLine A) hd r) 0 x) =
      Sheaf.H.map (smallEtaleMuTensorModulusHom (projectiveLine (IsLocalRing.ResidueField A)) hd r)
        0 (projLineSpecH0Equiv A hm' r x) := properBaseChangeProjectiveLine_modulus A hd r 0 x
end SpecializationEquivsAndNaturality
/-! ### Part 2: Finite Étale Covers and Fundamental Group over Strictly Henselian `Spec A` -/
section FiniteEtaleCovers
/-- **Closed-fiber equivalence of finite étale schemes (SGA 1 I; Stacks `09ZL`)**. -/
theorem isEquivalence_finiteEtaleScheme_pullback_closedPoint (A : Type u) [CommRing A]
    [HenselianLocalRing A] :
    (FiniteEtaleScheme.pullback
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).IsEquivalence := by
  let k := IsLocalRing.ResidueField A; rw [← IsLocalRing.ResidueField.algebraMap_eq]
  let F := spec (.of A) ⋙ FiniteEtaleScheme.pullback (Spec.algebraMap A k)
  let G := (CommAlgCat.FiniteEtale.baseChange A k).op ⋙ spec (.of k)
  let ιk := (finiteEtaleSchemeProperty (Spec (.of k))).ι
  let F' := (CommAlgCat.finiteEtale A).ι.op ⋙ algSpec (.of A) ⋙ Over.pullback (Spec.algebraMap A k)
  let G' := (CommAlgCat.FiniteEtale.baseChange A k).op ⋙ (CommAlgCat.finiteEtale k).ι.op ⋙
    algSpec (.of k)
  have hL : F ⋙ ιk = F' := by
    rw [Functor.assoc, pullback_comp_ι, ← Functor.assoc, spec_comp_ι, Functor.assoc]
  have hG : G ⋙ ιk = G' := by rw [Functor.assoc, spec_comp_ι]
  let eOver : F' ≅ G' := NatIso.ofComponents (fun B ↦ Over.isoMk (pullbackSymmetry
      (Spec.algebraMap A B.unop.obj) (Spec.algebraMap A k) ≪≫ pullbackSpecIso A k B.unop.obj) (by
        change ((pullbackSymmetry _ _).hom ≫ (pullbackSpecIso A k B.unop.obj).hom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[A] B.unop.obj))) =
          pullback.snd (Spec.algebraMap A B.unop.obj) (Spec.algebraMap A k)
        rw [Category.assoc, pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst]))
      fun {B C} f ↦ by
        apply Over.OverMorphism.ext
        let sA (X : Type u) [CommRing X] [Algebra A X] := Spec.algebraMap A X
        let sB := sA B.unop.obj; let sC := sA C.unop.obj; let sk := sA k
        let α : Limits.pullback sB sk ⟶ Limits.pullback sC sk := (((CommAlgCat.finiteEtale A).ι.op ⋙
          algSpec (.of A) ⋙ Over.pullback (Spec.algebraMap A k)).map f).left
        let φ := CommRingCat.ofHom
          (Algebra.TensorProduct.map (AlgHom.id k k) f.unop.hom.hom).toRingHom
        let ψ := CommRingCat.ofHom f.unop.hom.hom.toRingHom
        let eB := pullbackSpecIso A k B.unop.obj; let eC := pullbackSpecIso A k C.unop.obj
        have hLf : α ≫ (pullbackSymmetry sC sk).hom ≫ pullback.fst sk sC = pullback.snd sB sk := by
          rw [pullbackSymmetry_hom_comp_fst]; exact pullback.lift_snd _ _ _
        have hLs : α ≫ (pullbackSymmetry sC sk).hom ≫ pullback.snd sk sC =
            pullback.fst sB sk ≫ Spec.map ψ := by
          rw [pullbackSymmetry_hom_comp_snd]; exact pullback.lift_fst _ _ _
        have hRf : (Spec.map φ ≫ eC.inv) ≫ pullback.fst _ _ =
            Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[A] B.unop.obj))) := by
          rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun x ↦ by
            change Algebra.TensorProduct.map (AlgHom.id k k) f.unop.hom.hom (x ⊗ₜ[A] 1) = _; simp)
        have hRs : (Spec.map φ ≫ eC.inv) ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
            ↑(Algebra.TensorProduct.includeRight : B.unop.obj →ₐ[A] k ⊗[A] B.unop.obj)) ≫
            Spec.map ψ := by
          rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← Spec.map_comp]
          exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun b ↦ by
            change Algebra.TensorProduct.map (AlgHom.id k k) f.unop.hom.hom (1 ⊗ₜ[A] b) = _
            simp [ψ])
        apply (cancel_mono eC.inv).mp
        change (α ≫ ((pullbackSymmetry sC sk).hom ≫ eC.hom)) ≫ eC.inv =
          (((pullbackSymmetry sB sk).hom ≫ eB.hom) ≫ Spec.map φ) ≫ eC.inv
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
          Category.assoc]
        exact pullback.hom_ext
          (by rw [Category.assoc, hLf, Category.assoc, Category.assoc, hRf,
            pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst])
          (by rw [Category.assoc, hLs, Category.assoc, Category.assoc, hRs,
            pullbackSpecIso_hom_snd_assoc, pullbackSymmetry_hom_comp_snd_assoc])
  let eIso : F ⋙ ιk ≅ G ⋙ ιk := eqToIso hL ≪≫ eOver ≪≫ (eqToIso hG).symm
  let eComp : F ≅ G := NatIso.ofComponents (fun B ↦ (ObjectProperty.fullyFaithfulι _).preimageIso
    (eIso.app B)) fun {_ _} f ↦ (ObjectProperty.fullyFaithfulι _).map_injective (by
      simp only [Functor.map_comp]; exact eIso.hom.naturality f)
  have := CommAlgCat.FiniteEtale.isEquivalence_baseChange_residueField (R := A)
  have : (spec (.of A)).IsEquivalence := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor
    (.of A) ▸ (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of A)).isEquivalence_functor
  have : (spec (.of k)).IsEquivalence := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor
    (.of k) ▸ (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of k)).isEquivalence_functor
  have : G.IsEquivalence := Functor.isEquivalence_trans _ _
  have : F.IsEquivalence := Functor.isEquivalence_of_iso eComp.symm
  exact Functor.isEquivalence_of_comp_left (spec (.of A)) _

private def overSpecIsoOfAlgEquivBC {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (e : B ≃ₐ[A] C) :
    Over.mk (Spec.algebraMap A B) ≅ Over.mk (Spec.algebraMap A C) :=
  Over.isoMk ⟨Spec.map (CommRingCat.ofHom e.symm.toRingHom), Spec.map (CommRingCat.ofHom
    e.toRingHom), by
      change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (.of B)); rw [← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun x ↦ e.symm_apply_apply x), by
      change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (.of C)); rw [← Spec.map_comp, ← Spec.map_id]
      exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun x ↦ e.apply_symm_apply x)⟩
    (by dsimp only [Over.mk_hom]; rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext <| RingHom.ext fun a ↦ e.symm.commutes a))

/-- **Splitting of finite étale schemes over a strictly Henselian local ring (Stacks `04GG`)**. -/
theorem exists_finiteEtaleScheme_iso_specFin_of_strictlyHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)]
    (X : FiniteEtaleScheme (Spec (.of A))) :
    ∃ m : ℕ, Nonempty (X.obj ≅ Over.mk (Spec.algebraMap A (Fin m → A))) := by
  have := essSurj_spec (.of A); obtain ⟨B, ⟨eB⟩⟩ := Functor.EssSurj.mem_essImage (spec (.of A)) X
  have := Algebra.IsFiniteSplit.of_henselianLocalRing A B.unop.obj
  obtain ⟨m, ⟨eAlg⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun A B.unop.obj
  exact ⟨m, ⟨((finiteEtaleSchemeProperty (Spec (.of A))).ι.mapIso eB.symm) ≪≫
    eqToIso (spec_obj_obj (.of A) B) ≪≫ overSpecIsoOfAlgEquivBC eAlg⟩⟩

/-- **Splitting of Kummer covers over a strictly Henselian local base** (`n` copies of `Spec A`). -/
theorem kummerCover_splits_of_strictlyHenselian (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (t : Aˣ) (n : ℕ) (hn : IsUnit (n : A)) :
    Nonempty ((kummerCover (R := .of A) t n hn).obj ≅ Over.mk (Spec.algebraMap A (Fin n → A))) := by
  have hnPos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  have : NeZero n := ⟨Nat.ne_of_gt hnPos⟩; let T := TauCeti.standardTameCover A (t : A) n
  have := TauCeti.standardTameCover_etale (A := A) t.isUnit hn
  have := Algebra.IsFiniteSplit.of_henselianLocalRing A T
  obtain ⟨m, ⟨eAlg⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun A T; have hmn : m = n := by
    have h2 := eAlg.toLinearEquiv.finrank_eq; rw [Module.finrank_pi, Fintype.card_fin] at h2
    exact h2.symm.trans (TauCeti.standardTameCover_free A (t : A) n hnPos).2
  subst hmn; rw [kummerCover_def, spec_obj_obj]; exact ⟨overSpecIsoOfAlgEquivBC eAlg⟩

/-- **Triviality of `π₁^ét(Spec A)` over a strictly Henselian local ring (SGA 1 Exposé V)**. -/
theorem subsingleton_aut_fiber_spec_of_strictlyHenselian (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] :
    Subsingleton (Aut (FiniteEtaleScheme.fiber
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))))) := by
  let k := IsLocalRing.ResidueField A
  let i₀ : Spec (.of k) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))
  have := isEquivalence_finiteEtaleScheme_pullback_closedPoint A
  have : (FiniteEtaleScheme.fiber (𝟙 (Spec (.of k)))).IsEquivalence := by
    rw [FiniteEtaleScheme.fiber_def]; exact Functor.isEquivalence_trans _ _
  have : (FiniteEtaleScheme.fiber i₀).IsEquivalence := Functor.isEquivalence_of_iso
    ((FiniteEtaleScheme.pullbackCompFiberIso i₀ (𝟙 (Spec (.of k)))).trans
      (eqToIso (congrArg FiniteEtaleScheme.fiber (Category.id_comp i₀))))
  let E := (FiniteEtaleScheme.fiber i₀).asEquivalence
  let pt : FintypeCat.{u} := FintypeCat.of (ULift.{u} PUnit)
  have hEq (γ : Aut (FiniteEtaleScheme.fiber i₀)) (Y : FiniteEtaleScheme (Spec (.of A)))
      (y : (FiniteEtaleScheme.fiber i₀).obj Y) : γ.asIso.hom.app Y y = y := by
    let p : pt ⟶ (FiniteEtaleScheme.fiber i₀).obj Y := FintypeCat.homMk (fun _ ↦ y)
    let U := E.inverse.obj pt; let u₀ := E.counitIso.inv.app pt ⟨PUnit.unit⟩
    let q : U ⟶ Y := E.functor.preimage (E.counitIso.hom.app pt ≫ p)
    have hnat := congrArg (fun f : (FiniteEtaleScheme.fiber i₀).obj U ⟶ _ ↦ f u₀)
      (γ.asIso.hom.naturality q)
    have hinv (x : (FiniteEtaleScheme.fiber i₀).obj U) :
        E.counitIso.inv.app pt (E.counitIso.hom.app pt x) = x := by
      rw [← FintypeCat.comp_apply, Iso.hom_inv_id_app]; rfl
    have hSub : Subsingleton ((FiniteEtaleScheme.fiber i₀).obj U) := ⟨fun a b ↦
      (hinv a).symm.trans <| (congrArg (E.counitIso.inv.app pt)
        (Subsingleton.elim (α := ULift.{u} PUnit) _ _)).trans (hinv b)⟩
    have hqy : (FiniteEtaleScheme.fiber i₀).map q u₀ = y := by
      change E.functor.map q u₀ = y; rw [E.functor.map_preimage, FintypeCat.comp_apply]
      change p ((E.counitIso.inv.app pt ≫ E.counitIso.hom.app pt) ⟨PUnit.unit⟩) = y
      rw [Iso.inv_hom_id_app]; rfl
    rw [FintypeCat.comp_apply, FintypeCat.comp_apply, hqy,
      hSub.elim (γ.asIso.hom.app U u₀) u₀, hqy] at hnat; exact hnat
  exact ⟨fun α β ↦ Aut.isoEquiv.injective (Iso.ext <| by
    ext X x; exact (hEq α X x).trans (hEq β X x).symm)⟩
end FiniteEtaleCovers
/-! ### Part 3: Noetherian Strict-Henselization Descent and Filtered Colimits -/
section LiftingDescentAndColimits
private lemma exists_strictHensel_of_noethLocalBC {R₁ A : Type u} [CommRing R₁] [IsLocalRing R₁]
    [IsNoetherianRing R₁] [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (ιR₁ : R₁ →+* A) (hloc : IsLocalHom ιR₁) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsNoetherianRing A') (_ : HenselianLocalRing A')
      (_ : IsSepClosed (IsLocalRing.ResidueField A')) (j : R₁ →+* A') (ψ : A' →+* A),
      IsLocalHom ψ ∧ ψ.comp j = ιR₁ := by
  let _ : Algebra R₁ A := ιR₁.toAlgebra; have : IsLocalHom (algebraMap R₁ A) := hloc
  let Ω := SeparableClosure (IsLocalRing.ResidueField R₁)
  let _ : Algebra R₁ Ω := ((algebraMap (IsLocalRing.ResidueField R₁) Ω).comp
    (IsLocalRing.residue R₁)).toAlgebra
  have : IsScalarTower R₁ (IsLocalRing.ResidueField R₁) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsLocalHom (algebraMap R₁ Ω) := ⟨fun a ha ↦ by_contra fun hnu ↦ ha.ne_zero (by
    have h0 : IsLocalRing.residue R₁ a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (by_contra fun h ↦ hnu (IsLocalRing.notMem_maximalIdeal.mp h))
    exact (map_zero (algebraMap (IsLocalRing.ResidueField R₁) Ω)).symm ▸
      congrArg (algebraMap (IsLocalRing.ResidueField R₁) Ω) h0)⟩
  have hNoeth := (TauCeti.StrictHenselization.isNoetherianRing_algebra_iff R₁ Ω).mpr inferInstance
  obtain ⟨fLift, hfLoc⟩ := TauCeti.StrictHenselization.exists_isLocalHom_lift R₁ (Ω := Ω) (S := A)
  exact ⟨_, inferInstance, hNoeth, inferInstance, inferInstance, algebraMap R₁ _, fLift.toRingHom,
    ⟨fun a ha ↦ hfLoc.map_nonunit a ha⟩, RingHom.ext fun x ↦ fLift.commutes x⟩

private lemma exists_noetherian_strictHensel_of_subalgebra_fg {A : Type u} [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] (A₀ : Subalgebra ℤ A)
    (hA₀fg : A₀.FG) {n : ℕ} (hn : IsUnit (n : A)) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsNoetherianRing A') (_ : HenselianLocalRing A')
      (_ : IsSepClosed (IsLocalRing.ResidueField A')) (ι : A₀ →+* A') (ψ : A' →+* A),
      IsLocalHom ψ ∧ IsUnit (n : A') ∧ ψ.comp ι = A₀.subtype := by
  classical
  let A₁ : Subalgebra ℤ A := A₀ ⊔ Algebra.adjoin ℤ ({(hn.unit⁻¹ : Aˣ).val} : Finset A)
  have hle : A₀ ≤ A₁ := le_sup_left
  have : Algebra.FiniteType ℤ A₁ := (Subalgebra.fg_iff_finiteType A₁).mp (hA₀fg.sup
    (Subalgebra.fg_adjoin_finset _))
  have : IsNoetherianRing A₁ := Algebra.FiniteType.isNoetherianRing ℤ A₁
  let p₁ : Ideal A₁ := (IsLocalRing.maximalIdeal A).comap A₁.subtype
  have : p₁.IsPrime := Ideal.comap_isPrime A₁.subtype (IsLocalRing.maximalIdeal A)
  let R₁ := Localization.AtPrime p₁; have : IsLocalization p₁.primeCompl R₁ := inferInstance
  have : IsNoetherianRing R₁ := IsLocalization.isNoetherianRing p₁.primeCompl R₁ inferInstance
  have hInvA₁ : IsUnit (n : A₁) := isUnit_iff_exists_inv.mpr ⟨⟨(hn.unit⁻¹ : Aˣ).val,
    (@le_sup_right (Subalgebra ℤ A) _ A₀ _) (Algebra.subset_adjoin (Finset.mem_coe.mpr
      (Finset.mem_singleton_self _)))⟩, Subtype.ext <| by
      change ((n : A₁) : A) * (hn.unit⁻¹ : Aˣ).val = 1
      rw [show ((n : A₁) : A) = (n : A) from map_natCast A₁.subtype n]; exact hn.mul_val_inv⟩
  have hU (y : p₁.primeCompl) : IsUnit (A₁.subtype y) := IsLocalRing.notMem_maximalIdeal.mp y.2
  let ιR₁ : R₁ →+* A := IsLocalization.lift (M := p₁.primeCompl) (g := A₁.subtype) hU
  have hιR₁_local : IsLocalHom ιR₁ := ⟨fun y hy ↦ by
    obtain ⟨⟨x, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective p₁.primeCompl y; dsimp only at hy ⊢
    have hspec := IsLocalization.mk'_spec R₁ x ⟨s, hs⟩; have hxUnit : IsUnit (A₁.subtype x) :=
      (by rw [← IsLocalization.lift_eq (M := p₁.primeCompl) (S := R₁) (g := A₁.subtype) hU s,
        ← map_mul, hspec, IsLocalization.lift_eq (M := p₁.primeCompl) (S := R₁) hU x] :
        ιR₁ (IsLocalization.mk' R₁ x ⟨s, hs⟩) * A₁.subtype s = A₁.subtype x) ▸
        hy.mul (IsLocalRing.notMem_maximalIdeal.mp hs)
    exact isUnit_of_mul_isUnit_left (hspec.symm ▸ IsLocalization.map_units R₁
      (⟨x, fun hxp ↦ (IsLocalRing.notMem_maximalIdeal.mpr hxUnit) hxp⟩ : p₁.primeCompl))⟩
  obtain ⟨A', _, _, _, _, j, ψ, hfLoc, hψj⟩ := exists_strictHensel_of_noethLocalBC ιR₁ hιR₁_local
  exact ⟨A', inferInstance, inferInstance, inferInstance, inferInstance,
    j.comp ((algebraMap A₁ R₁).comp (Subalgebra.inclusion hle)), ψ, hfLoc,
    isUnit_nat_mapLiftBC j (isUnit_nat_mapLiftBC (algebraMap A₁ R₁) hInvA₁), RingHom.ext fun x ↦
      (RingHom.congr_fun hψj _).trans <| IsLocalization.lift_eq (M := p₁.primeCompl) (S := R₁) hU
        (Subalgebra.inclusion hle x)⟩

private theorem descent_cohom_bijBC {A' A : Type u} [CommRing A'] [CommRing A]
    [HenselianLocalRing A'] [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A')]
    [IsSepClosed (IsLocalRing.ResidueField A)] (ψ : A' →+* A) {n : ℕ} (hnA' : IsUnit (n : A'))
    (hn : IsUnit (n : A)) :
    IsPullback (projectiveLineMap ψ) (projectiveLine A ↘ Spec (.of A))
        (projectiveLine A' ↘ Spec (.of A')) (Spec.map (CommRingCat.ofHom ψ)) ∧
      Function.Bijective (pbGmLiftBC (projectiveLineMap ψ) 1) ∧
      (∀ r : ℕ, Function.Bijective (pbMuLiftBC (projectiveLineMap ψ) n r 0)) ∧
      (∀ r : ℕ, Function.Bijective (pbMuLiftBC (projectiveLineMap ψ) n r 1)) := by
  have hbijμ : Function.Bijective (restrictRootsOfUnity ψ n) := by
    obtain ⟨ζ, hsep, hpow⟩ := exists_primitiveRoot_of_strictlyHenselian A' hnA'
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun w ↦ let ⟨i, hi⟩ :=
      rootsOfUnity_eq_pow_of_isLocalRing ψ hnA' ζ hsep w; ⟨ζ ^ i.val, by rw [map_pow, hi]⟩⟩
    obtain ⟨i, rfl⟩ := hpow u₁; obtain ⟨j, rfl⟩ := hpow u₂; by_cases hij : i = j; · rw [hij]
    · exact False.elim (((hsep i j hij).map ψ).ne_zero <| by
        rw [map_sub, map_pow, map_pow]; exact sub_eq_zero.mpr (by
          simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, restrictRootsOfUnity,
            MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_map, MonoidHom.coe_ofClass, map_pow]
            using congrArg (fun z : rootsOfUnity n A ↦ z.1.val) hu))
  exact ⟨let _ : Algebra A' A := ψ.toAlgebra; isPullback_projectiveLineMap A' A,
    bijective_of_comp_eqLiftBC (funext fun m ↦ projLineEtaleH1GmEquivInt_pullback ψ m)
      (projLineEtaleH1GmEquivInt A').bijective (projLineEtaleH1GmEquivInt A).bijective,
    fun r ↦ bijective_of_comp_eqLiftBC (funext fun a ↦ muH0_pbLiftBC ψ (projectiveLineMap ψ) _ _
      (projectiveLineMap_comp_over ψ) n r a) (muH0_bijLiftBC A' hnA' r)
      ((muH0_bijLiftBC A hn r).comp (muTensorGroupMap_bijectiveBC ψ n hbijμ r)),
    fun r ↦ pb_bij_subLiftBC _ n r 1 (subsingleton_projLine_H1_muTensor_uncond A' hnA' r)
      (subsingleton_projLine_H1_muTensor_uncond A hn r)⟩

/-- **Noetherian strict-Henselization descent of finite data on `ℙ¹_A` (Stacks `06LJ`, `08HQ`)**. -/
theorem exists_noetherian_strictlyHenselian_descent_finset (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (S : Finset A) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsNoetherianRing A') (_ : HenselianLocalRing A')
      (_ : IsSepClosed (IsLocalRing.ResidueField A')) (ψ : A' →+* A),
      IsLocalHom ψ ∧ IsUnit (n : A') ∧ (∀ a ∈ S, a ∈ Set.range ψ) ∧
      IsPullback (projectiveLineMap ψ) (projectiveLine A ↘ Spec (.of A))
        (projectiveLine A' ↘ Spec (.of A')) (Spec.map (CommRingCat.ofHom ψ)) ∧
      Function.Bijective (smallEtaleGmCohomologyPullback (projectiveLineMap ψ) 1) ∧
      (∀ r : ℕ, Function.Bijective
        (smallEtaleMuTensorCohomologyPullback (projectiveLineMap ψ) n r 0)) ∧
      (∀ r : ℕ, Function.Bijective
        (smallEtaleMuTensorCohomologyPullback (projectiveLineMap ψ) n r 1)) := by
  classical
  obtain ⟨A', _, _, _, _, ι, ψ, hfLoc, hnA', hcomp⟩ :=
    exists_noetherian_strictHensel_of_subalgebra_fg (Algebra.adjoin ℤ (S : Set A))
      (Subalgebra.fg_adjoin_finset S) hn
  exact ⟨A', inferInstance, inferInstance, inferInstance, inferInstance, ψ, hfLoc, hnA',
    fun a ha ↦ ⟨ι ⟨a, Algebra.subset_adjoin (Finset.mem_coe.mpr ha)⟩, RingHom.congr_fun hcomp _⟩,
    descent_cohom_bijBC ψ hnA' hn⟩

/-- **Noetherian descent of finite étale algebras (Stacks `00U2`, `06LJ`, `08HQ`)**. -/
theorem exists_noetherian_strictlyHenselian_descent_finiteEtale (A : Type u) [CommRing A]
    [HenselianLocalRing A] [IsSepClosed (IsLocalRing.ResidueField A)] {n : ℕ}
    (hn : IsUnit (n : A)) (B : Type*) [CommRing B] [Algebra A B]
    [Algebra.Etale A B] [Module.Finite A B] :
    ∃ (A' : Type u) (_ : CommRing A') (_ : IsNoetherianRing A') (_ : HenselianLocalRing A')
      (_ : IsSepClosed (IsLocalRing.ResidueField A')) (ψ : A' →+* A)
      (B' : Type u) (_ : CommRing B') (_ : Algebra A' B'),
      IsLocalHom ψ ∧ IsUnit (n : A') ∧ Algebra.Etale A' B' ∧ Module.Finite A' B' ∧
      let _ : Algebra A' A := ψ.toAlgebra
      Nonempty (B ≃ₐ[A] A ⊗[A'] B') := by
  classical
  obtain ⟨A₀, B₀, _, _, hA₀fg, _, _, ⟨e₀⟩⟩ := Algebra.Etale.exists_subalgebra_fg_of_finite ℤ A B
  obtain ⟨A', _, _, _, _, ι, ψ, hfLoc, hnA', hcomp⟩ :=
    exists_noetherian_strictHensel_of_subalgebra_fg A₀ hA₀fg hn
  let _ : Algebra A₀ A' := ι.toAlgebra; let _ : Algebra A' A := ψ.toAlgebra
  have : IsScalarTower A₀ A' A :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (RingHom.congr_fun hcomp x).symm
  exact ⟨A', inferInstance, inferInstance, inferInstance, inferInstance, ψ,
    A' ⊗[A₀] B₀, inferInstance, inferInstance, hfLoc, hnA', inferInstance, inferInstance,
    ⟨e₀.trans (Algebra.TensorProduct.cancelBaseChange A₀ A' A A B₀).symm⟩⟩

/-- Canonical isomorphism `ℙ¹_R ≅ projSpaceOver (Spec R) 2`. -/
@[expose] def projectiveLineIsoProjSpaceOver (R : Type u) [CommRing R] :
    projectiveLine R ≅ projSpaceOver (Spec (.of R)) 2 := projSpaceOverSpecIso R 2

/-- `projectiveLineIsoProjSpaceOver R` commutes with the canonical projections to `Spec R`. -/
@[reassoc (attr := simp)] theorem projectiveLineIsoProjSpaceOver_proj (R : Type u) [CommRing R] :
    (projectiveLineIsoProjSpaceOver R).hom ≫ projSpaceOverProj (Spec (.of R)) 2 =
      (projectiveLine R ↘ Spec (.of R)) :=
  (projSpaceOverSpecIso_hom_proj R 2).trans (TauCeti.SymmetricAlgebra.over_eq_projToSpec _ _).symm

/-- **Filtered-colimit compatibility for `ℙ¹` étale cohomology (SGA 4 VII §5.8; `09YQ`)**. -/
@[expose] def projLineEtaleCohomologyFilteredColimitIso {J : Type u} [SmallCategory J]
    [IsFiltered J] (R : J ⥤ CommRingCat.{u}) (c : Cocone R) (hc : IsColimit c)
    (F : Sheaf (Scheme.smallEtaleTopology (projSpaceOver (Spec (.of (ULift.{u} ℤ))) 2))
      AddCommGrpCat.{u}) (q : ℕ) :
    let D : Jᵒᵖ ⥤ Scheme.{u} := R.op ⋙ Scheme.Spec
    let s : ∀ i : Jᵒᵖ, D.obj i ⟶ Spec (.of (ULift.{u} ℤ)) := fun _ ↦ specULiftZIsTerminal.from _
    colimit (etaleCohomologyDiagram (projSpaceOverDiagram D 2)
      (pullbackCompatibleEtaleSheaf (fun i ↦ projSpaceOverMap (s i) 2)
        (fun f ↦ (projSpaceOverMap_comp (D.map f) (s _) 2).symm.trans
          (congrArg (projSpaceOverMap · 2) (specULiftZIsTerminal.hom_ext _ _))) F) q) ≅
      AddCommGrpCat.of (Sheaf.H ((smallEtalePullback AddCommGrpCat.{u}
        ((projectiveLineIsoProjSpaceOver c.pt).hom ≫
          projSpaceOverMap (specULiftZIsTerminal.from (Spec c.pt)) 2)).obj F) q) := by
  let D : Jᵒᵖ ⥤ Scheme.{u} := R.op ⋙ Scheme.Spec; let coneD : Cone D := Scheme.Spec.mapCone c.op
  have hcD := isLimitOfPreserves Scheme.Spec hc.op
  have hAff (i : Jᵒᵖ) : IsAffine (D.obj i) := inferInstanceAs (IsAffine (Spec (R.obj i.unop)))
  have (i j : Jᵒᵖ) (f : i ⟶ j) : IsAffineHom (D.map f) := @isAffineHom_of_isAffine _ _ _ (hAff i) _
  have (i : Jᵒᵖ) : CompactSpace (D.obj i) := inferInstanceAs (CompactSpace (Spec (R.obj i.unop)))
  have (i : Jᵒᵖ) : QuasiSeparatedSpace (D.obj i) := inferInstanceAs (QuasiSeparatedSpace (Spec _))
  let P := projSpaceOverDiagram D 2; let coneP := projSpaceOverCone D coneD 2
  have (i j : Jᵒᵖ) (f : i ⟶ j) : IsAffineHom (P.map f) := isAffineHom_projSpaceOverMap (D.map f) 2
  have (i : Jᵒᵖ) : CompactSpace (P.obj i) := compactSpace_projSpaceOver (D.obj i) 2
  have (i : Jᵒᵖ) : QuasiSeparatedSpace (P.obj i) := quasiSeparatedSpace_projSpaceOver (D.obj i) 2
  let e : projectiveLine c.pt ≅ _ := projectiveLineIsoProjSpaceOver c.pt
  let coneP' : Cone P := { pt := projectiveLine c.pt, π :=
    { app i := e.hom ≫ projSpaceOverMap (coneD.π.app i) 2
      naturality _ _ f := (Category.id_comp _).trans <|
        (congrArg (e.hom ≫ ·) (coneP.w f).symm).trans (Category.assoc _ _ _).symm } }
  exact etaleCohomologyPullbackFilteredColimitIso coneP' (IsLimit.ofIsoLimit
    (isLimitProjSpaceOverCone D coneD hcD 2) (Cone.ext e.symm fun i ↦
      (Iso.inv_hom_id_assoc e (projSpaceOverMap (coneD.π.app i) 2)).symm)) _ _
    (e.hom ≫ projSpaceOverMap (specULiftZIsTerminal.from coneD.pt) 2)
    (fun i ↦ (Category.assoc e.hom (projSpaceOverMap (coneD.π.app i) 2) _).trans <|
      (congrArg (e.hom ≫ ·) (projSpaceOverMap_comp (coneD.π.app i) _ 2).symm).trans <|
        congrArg (e.hom ≫ projSpaceOverMap · 2) (specULiftZIsTerminal.hom_ext _ _)) F q
end LiftingDescentAndColimits
/-! ### Part 4: Concrete Ground Witnesses and Sharpness Counterexamples -/
section GroundWitnessesAndSharpness
/-- Over any algebraically closed field `K`, `K⟦T⟧` is a non-field strictly Henselian local ring. -/
theorem strictlyHenselian_powerSeries_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] :
    HenselianLocalRing (PowerSeries K) ∧ IsSepClosed (IsLocalRing.ResidueField (PowerSeries K)) ∧
      ¬ IsField (PowerSeries K) := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries K)) (PowerSeries K) :=
    PowerSeries.maximalIdeal_eq_span_X (k := K) ▸ inferInstance
  have : IsAlgClosed (IsLocalRing.ResidueField (PowerSeries K)) :=
    IsAlgClosed.of_ringEquiv K _ PowerSeries.residueFieldOfPowerSeries.symm
  exact ⟨inferInstance, inferInstance, fun hF ↦ (PowerSeries.isUnit_iff_constantCoeff.mp
    (isUnit_iff_exists_inv.mpr (hF.mul_inv_cancel PowerSeries.X_ne_zero))).ne_zero
    PowerSeries.constantCoeff_X⟩

private lemma ground_cohom_witnessBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (h2 : IsUnit ((2 : ℕ) : A)) (hneg : (-1 : A) ≠ 1) :
    (projLineEtaleH1GmEquivInt A 1 ≠ 0) ∧ Nontrivial (((projectiveLine A).smallEtaleMu 2).H 0) ∧
      Subsingleton (((projectiveLine A).smallEtaleMu 2).H 1) ∧
      Nontrivial (((projectiveLine A).smallEtaleMu 2).H 2) := by
  let P := projectiveLine A; let iso := smallEtaleMuTensorOneIso P 2
  have := subsingleton_projLine_H1_muTensor_uncond A h2 1
  let u : rootsOfUnity 2 Γ(P, ⊤) := ⟨-1, (mem_rootsOfUnity' 2 _).mpr (by norm_num)⟩
  have hN0 : Nontrivial ((P.smallEtaleMu 2).obj.obj (op (Scheme.Etale.mk (𝟙 P)))) :=
    ⟨Additive.ofMul u, 0, fun hEq ↦ hneg (by
      have h1 : (u : Γ(P, ⊤)ˣ).val = (1 : Γ(P, ⊤)) :=
        congrArg (fun z : Additive (rootsOfUnity 2 _) ↦ (Additive.toMul z).1.val) hEq
      simpa only [u, Units.val_neg, Units.val_one, map_neg, map_one] using
        congrArg (projectiveLineGlobalSectionsEquiv A).symm h1)⟩
  exact ⟨fun h0 ↦ one_ne_zero
      ((projLineEtaleH1GmEquivInt A).injective (h0.trans (map_zero _).symm)),
    @Function.Injective.nontrivial _ _ hN0 _ (Sheaf.H.equiv₀ (P.smallEtaleMu 2)
      (Scheme.Etale.mkIdTerminal P)).symm.injective,
    (sheafH_iso_bijectiveLiftBC iso.inv 1).1.subsingleton,
    @Function.Injective.nontrivial (muTensorGroup A 2 0) _
      ⟨⟨1⟩, ⟨0⟩, fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congrArg ULift.down h)⟩ _
      ((sheafH_iso_bijectiveLiftBC iso.hom 2).1.comp (chernTwistMap_injective_uncond A h2 0))⟩

/-- **Ground witness (`dim = 0`, `A = ℂ`)**: `H¹(𝔾_m) ≠ 0`, `H⁰/H²` nontrivial, `H¹ = 0`. -/
theorem ground_projLineSpecLift_complex :
    have h2 : IsUnit ((2 : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
    (projLineEtaleH1GmEquivInt ℂ 1 ≠ 0) ∧ Nontrivial (((projectiveLine ℂ).smallEtaleMu 2).H 0) ∧
      Subsingleton (((projectiveLine ℂ).smallEtaleMu 2).H 1) ∧
      Nontrivial (((projectiveLine ℂ).smallEtaleMu 2).H 2) ∧
      Function.Bijective (chernTwistMap ℂ 2 (isUnit_nat_projectiveLine h2) 0) := by
  have h2 : IsUnit ((2 : ℕ) : ℂ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have : IsSepClosed (IsLocalRing.ResidueField ℂ) := isSepClosed_residueField_fieldLiftBC ℂ
  have ⟨h1, h0, h1m, h2m⟩ := ground_cohom_witnessBC ℂ h2 (by norm_num)
  exact ⟨h1, h0, h1m, h2m, chernTwistMap_bijective_of_isSepClosed ℂ h2 0⟩

/-- **Ground witness (`dim ≥ 1`, `A = ℂ⟦T⟧`)**: non-field strictly Henselian local base witness. -/
theorem ground_projLineSpecLift_powerSeries_complex :
    let A := PowerSeries ℂ
    ¬ IsField A ∧ (projLineEtaleH1GmEquivInt A 1 ≠ 0) ∧
      Nontrivial (((projectiveLine A).smallEtaleMu 2).H 0) ∧
      Function.Bijective
        (smallEtaleMuTensorCohomologyPullback (projectiveLineClosedFiber A) 2 1 0) ∧
      Subsingleton (((projectiveLine A).smallEtaleMu 2).H 1) ∧
      Nontrivial (((projectiveLine A).smallEtaleMu 2).H 2) ∧
      Subsingleton ((Spec (.of A)).smallEtaleGm.H 1) ∧
      Subsingleton (((Spec (.of A)).smallEtaleMu 2).H 1) := by
  let A := PowerSeries ℂ
  have : IsAdicComplete (IsLocalRing.maximalIdeal A) A :=
    PowerSeries.maximalIdeal_eq_span_X (k := ℂ) ▸ inferInstance
  have : IsAlgClosed (IsLocalRing.ResidueField A) :=
    IsAlgClosed.of_ringEquiv ℂ _ PowerSeries.residueFieldOfPowerSeries.symm
  have h2 : IsUnit ((2 : ℕ) : A) :=
    isUnit_nat_mapLiftBC (PowerSeries.C (R := ℂ)) (isUnit_iff_ne_zero.mpr (by norm_num))
  obtain ⟨h1, h0, h1m, h2m⟩ := ground_cohom_witnessBC A h2 (fun h ↦ by
    have hC := congrArg (PowerSeries.constantCoeff (R := ℂ)) h
    simp only [map_neg, map_one] at hC; norm_num at hC)
  exact ⟨fun hF ↦ (PowerSeries.isUnit_iff_constantCoeff.mp (isUnit_iff_exists_inv.mpr
      (hF.mul_inv_cancel PowerSeries.X_ne_zero))).ne_zero PowerSeries.constantCoeff_X, h1, h0,
    properBaseChangeProjectiveLine_zero_bijective A h2 1, h1m, h2m,
    subsingleton_spec_H_succ_of_strictlyHenselian A (Spec (.of A)).smallEtaleGm 0,
    subsingleton_spec_H_succ_of_strictlyHenselian A ((Spec (.of A)).smallEtaleMu 2) 0⟩

/-- **Sharpness (dropping strict Henselianity, `A = ℚ`)**: `H¹_ét(ℙ¹_ℚ, μ_2)` is nontrivial. -/
theorem sharpness_projLine_H1_mu2_rat_nontrivial :
    IsLocalRing ℚ ∧ IsUnit ((2 : ℕ) : ℚ) ∧
      Nontrivial (((projectiveLine ℚ).smallEtaleMu 2).H 1) := by
  have h2Q : IsUnit ((2 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have h2P : IsUnit (2 : Γ(projectiveLine ℚ, ⊤)) := isUnit_nat_projectiveLine h2Q
  refine ⟨inferInstance, h2Q, ⟨(projectiveLine ℚ).kummerDelta 2 h2P (Additive.ofMul (-1)), 0,
    fun h0 ↦ ?_⟩⟩
  obtain ⟨v, hv⟩ := (Scheme.kummerDelta_eq_zero_iff (projectiveLine ℚ) 2 h2P _).mp h0
  let q : ℚ := (projectiveLineGlobalSectionsEquiv ℚ).symm v.val; have hq2 : q ^ 2 = -1 := by
    simpa only [q, toMul_ofMul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, map_pow,
      map_neg, map_one] using congrArg (fun u : Γ(projectiveLine ℚ, ⊤)ˣ ↦
        (projectiveLineGlobalSectionsEquiv ℚ).symm u.val) hv
  linarith [sq_nonneg q]

private lemma sharpness_char2_genBC (A : Type u) [CommRing A] [HenselianLocalRing A]
    [IsSepClosed (IsLocalRing.ResidueField A)] (u : Aˣ) (hnsq : ∀ f : A, f ^ 2 ≠ u.val)
    (hred : ∀ a : A, a ^ 2 = 1 → a = 1) :
    Subsingleton (((projectiveLine A).smallEtaleMu 2).H 0) ∧
      ¬ Epi ((Spec (.of A)).smallEtalePowHom 2) := by
  have hSubH0 : Subsingleton (((projectiveLine A).smallEtaleMu 2).H 0) := by
    let P := projectiveLine A
    have hSub0 : Subsingleton ((P.smallEtaleMu 2).obj.obj (op (Scheme.Etale.mk (𝟙 P)))) :=
      ⟨fun x y ↦ by
        have hOne (z : Additive (rootsOfUnity 2 Γ(P, ⊤))) : z = 0 := by
          apply Additive.toMul.injective; apply Subtype.ext; apply Units.ext
          apply (projectiveLineGlobalSectionsEquiv A).symm.injective
          have ha2 : ((projectiveLineGlobalSectionsEquiv A).symm
              (Additive.toMul z).1.val) ^ 2 = 1 := by
            simpa only [map_pow, map_one] using congrArg
              (projectiveLineGlobalSectionsEquiv A).symm
              ((mem_rootsOfUnity' 2 _).mp (Additive.toMul z).2)
          exact (hred _ ha2).trans (map_one _).symm
        exact (hOne x).trans (hOne y).symm⟩
    have := hSub0
    exact (Sheaf.H.equiv₀ (P.smallEtaleMu 2) (Scheme.Etale.mkIdTerminal P)).injective.subsingleton
  have hNotEpi : ¬ Epi ((Spec (.of A)).smallEtalePowHom 2) := fun hEpi ↦ by
    let X := Spec (.of A); let p2 := X.smallEtalePowHom 2; let J := X.smallEtaleTopology
    let _ : J.IsLocalSite := isLocalSite_smallEtaleTopology_spec A
    have := GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{u} J AddCommGrpCat.{u}
    let eΓ := Sheaf.ΓNatIsoSheafSections J AddCommGrpCat.{u} (Scheme.Etale.mkIdTerminal X)
    have hEpiTop : Epi (p2.hom.app (op (Scheme.Etale.mk (𝟙 X)))) :=
      have : Epi (eΓ.hom.app X.smallEtaleGm ≫ p2.hom.app (op (Scheme.Etale.mk (𝟙 X)))) :=
        eΓ.hom.naturality p2 ▸ epi_comp ((Sheaf.Γ _ AddCommGrpCat.{u}).map p2) (eΓ.app _).hom
      epi_of_epi (eΓ.hom.app X.smallEtaleGm) _
    let u0 : Γ(X, ⊤)ˣ := Units.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom u
    obtain ⟨v, hv⟩ := ((AddCommGrpCat.epi_iff_surjective _).mp hEpiTop) (Additive.ofMul u0)
    refine hnsq ((Scheme.ΓSpecIso (.of A)).hom (Additive.toMul v).val) ?_
    have h1 := (Units.val_pow_eq_pow_val (Additive.toMul v) 2).symm.trans (congrArg
      (fun w : Additive Γ(X, ⊤)ˣ ↦ (Additive.toMul w).val)
      ((X.smallEtalePowHom_app_apply 2 (Scheme.Etale.mk (𝟙 _)) v).symm.trans hv))
    exact ((map_pow (Scheme.ΓSpecIso (.of A)).hom.hom _ 2).symm.trans
      (congrArg (Scheme.ΓSpecIso (.of A)).hom.hom h1)).trans (by
        change ((Scheme.ΓSpecIso (.of A)).inv ≫ (Scheme.ΓSpecIso (.of A)).hom) _ = _
        rw [Iso.inv_hom_id]; rfl)
  exact ⟨hSubH0, hNotEpi⟩

/-- **Sharpness (dropping invertibility of `n`, `n = 2` over `k⟦T⟧` in char `2`)**. -/
theorem sharpness_noninvertible_two_powerSeries_char2 :
    let K := AlgebraicClosure (ZMod 2); let A := PowerSeries K
    HenselianLocalRing A ∧ IsSepClosed (IsLocalRing.ResidueField A) ∧ ¬ IsField A ∧
      ¬ IsUnit ((2 : ℕ) : A) ∧ Subsingleton (((projectiveLine A).smallEtaleMu 2).H 0) ∧
      ¬ Epi ((Spec (.of A)).smallEtalePowHom 2) := by
  let K := AlgebraicClosure (ZMod 2); let A := PowerSeries K
  obtain ⟨hHens, hSep, hNotField⟩ := strictlyHenselian_powerSeries_of_isAlgClosed K
  have : HenselianLocalRing A := hHens; have : IsSepClosed (IsLocalRing.ResidueField A) := hSep
  have h2K : (2 : K) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) K) 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
  have h2A : ((2 : ℕ) : A) = 0 := by change PowerSeries.C (R := K) (2 : K) = 0; rw [h2K, map_zero]
  let u : Aˣ := (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp) :
    IsUnit (1 + PowerSeries.X : A)).unit
  obtain ⟨hSubH0, hNotEpi⟩ := sharpness_char2_genBC A u (fun f hf2 ↦ by
    have hc1 : PowerSeries.coeff 1 (f ^ 2) = 0 := by
      rw [pow_two, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton, show PowerSeries.coeff 0 f *
          PowerSeries.coeff 1 f + PowerSeries.coeff 1 f * PowerSeries.coeff 0 f =
          (2 : K) * (PowerSeries.coeff 0 f * PowerSeries.coeff 1 f) by ring, h2K, zero_mul]
    exact one_ne_zero (by
      have hu : (u : A) = 1 + PowerSeries.X := rfl
      rwa [hf2, hu, show PowerSeries.coeff 1 (1 + PowerSeries.X : A) = 1 by simp] at hc1))
    (fun a ha2 ↦ by
      have h2a : (2 : A) = 0 := by simpa only [Nat.cast_ofNat] using h2A
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
        rw [show (a - 1) ^ 2 = a ^ 2 - (2 : A) * a + 1 by ring, ha2, h2a]; ring_nf; exact h2a)))
  exact ⟨hHens, hSep, hNotField, by rw [h2A]; exact not_isUnit_zero, hSubH0, hNotEpi⟩
end GroundWitnessesAndSharpness
end PaperLib.AlgebraicGeometry.Cohomology.Etale.BaseChange
