/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.EtaleTwistLine
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.GaloisEtaleSpec
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle.SchemeHilbert90
public import PaperLib.FieldTheory.IsAlgClosed.BrauerC1
public import PaperLib.FieldTheory.IsAlgClosed.TsenLang
public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint

import PaperLib.AlgebraicGeometry.Cohomology.ProjBundle.EtaleFilteredLimit
import PaperLib.FieldTheory.GaloisCohomology.ArtinSchreier
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.Strict
import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion

/-! # Tsen `𝔾_m`-Vanishing and Generic-Stalk Acyclicity on Smooth Curves
Tsen `cd_ℓ ≤ 1`, `R^{q+1} j_* 𝔾_m = 0`, generic-stalk acyclicity, and `H^q_ét(U, 𝔾_m) = 0`. -/
public section
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology PaperLib.EtaleCohomology
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle PaperLib.FieldTheory.GaloisCohomology
open Category (assoc id_comp comp_id)
open Sieve (ofArrows ofArrows_mk mem_ofArrows_iff)
open Abelian.Ext (mk₀ mk₀_zero mk₀_add mk₀_comp_mk₀ mk₀_id_comp add_comp)
open IsLocalRing (closedPoint maximalIdeal)
open IsOpenImmersion (lift lift_fac)
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
private local instance (priority := high) instHasSheafifySmallEtaleAbGm (X : Scheme.{u}) :
  HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance

private local instance (priority := high) instHasExtSmallEtaleAbGm (X : Scheme.{u}) : @HasExt.{u}
  (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) _ CategoryTheory.sheafIsAbelian :=
  (inferInstance : HasExt.{u} (Sheaf X.smallEtaleTopology AddCommGrpCat.{u}))

private abbrev Ab := AddCommGrpCat.{u}

private abbrev EtSh (X : Scheme.{u}) := Sheaf X.smallEtaleTopology Ab.{u}

private abbrev cA := @congrArg

private abbrev cH := @ConcreteCategory.congr_hom

private abbrev cAp := @ConcreteCategory.comp_apply

private abbrev etMk := @Scheme.Etale.mk

private abbrev hMk := @MorphismProperty.Over.homMk

private abbrev oExt := @MorphismProperty.Over.Hom.ext

private abbrev omExt := @Over.OverMorphism.ext

private abbrev crH := @CommRingCat.ofHom

private abbrev rC := @CommRingCat.comp_apply

private abbrev mSt := @Scheme.mem_smallEtaleTopology_iff

private abbrev UL (m : ℕ) := ULift.{u} (Fin m)

private abbrev gPt (U : Scheme.{u}) [IsIntegral U] := Scheme.GeometricPoint.ofPoint (genericPoint U)

private abbrev genPt (U : Scheme.{u}) [IsIntegral U] := Scheme.pointSmallEtale (gPt U).hom

private abbrev sF {X : Scheme.{u}} (Φ : GrothendieckTopology.Point X.smallEtaleTopology) :=
  Φ.sheafFiber (A := Ab.{u})

/-! ### Section 1: Tsen `cd_ℓ(K(C)) ≤ 1` and Generic Pushforward Acyclicity -/

/-- **Tsen's `C₁` theorem** for curve function fields `K / Ω` over algebraically closed `Ω`. -/
theorem isC1_of_isFunctionField {Ω K : Type u} [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K] (hK
  : TauCeti.IsFunctionField Ω K) : Field.IsC1 K := (Field.isCr_one_iff_isC1 K).mp <|
  PaperLib.Field.IsCr.of_trdeg_le (r := 1) (k := Ω) (L := K) (by rw [hK.trdeg_eq_one]; rfl)

/-- Primewise cohomological dimension of a `C₁` field: `cd_p(G_K) ≤ 1` for every prime `p`. -/
theorem cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isC1 (K : Type u) [Field K]
  [Field.IsC1 K] (p : ℕ) [hp : Fact p.Prime] :
  TauCeti.cohomologicalDimensionAt.{u} p (TauCeti.AbsoluteGaloisGroup K) ≤ 1 := by
  by_cases hp0 : (p : K) = 0
  · have _ : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp0; exact
      cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_charP K p
  · exact PaperLib.Field.IsC1.cohomologicalDimensionAt_absoluteGaloisGroup_le_one
      (isUnit_iff_ne_zero.mpr hp0)

/-- Total cohomological dimension of a `C₁` field: `cd(G_K) ≤ 1` in all characteristics. -/
theorem cohomologicalDimension_absoluteGaloisGroup_le_one_of_isC1 (K : Type u) [Field K] [Field.IsC1
  K] : TauCeti.cohomologicalDimension.{u} (TauCeti.AbsoluteGaloisGroup K) ≤ 1 :=
  (cohomologicalDimension_le_iff (G := AbsoluteGaloisGroup K) (n := 1)).mpr fun p hp ↦
    have _ : Fact p.Prime := ⟨hp⟩
    (cohomologicalDimensionAt_le_iff p _ 1).mp
      (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isC1 K p)

/-- Tsen–Serre primewise cohomological dimension bound: `cd_p(G_K) ≤ 1` for `K / Ω`. -/
theorem cohomologicalDimensionAt_functionField_le_one {Ω K : Type u} [Field Ω] [IsAlgClosed Ω]
  [Field K] [Algebra Ω K] (hK : TauCeti.IsFunctionField Ω K) (p : ℕ) [Fact p.Prime] :
  TauCeti.cohomologicalDimensionAt.{u} p (TauCeti.AbsoluteGaloisGroup K) ≤ 1 :=
  @cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isC1 K _ (isC1_of_isFunctionField hK) p _

/-- Total cohomological dimension bound for curve function fields: `cd(G_K) ≤ 1`. -/
theorem cohomologicalDimension_functionField_le_one {Ω K : Type u} [Field Ω] [IsAlgClosed Ω] [Field
  K] [Algebra Ω K] (hK : TauCeti.IsFunctionField Ω K) : TauCeti.cohomologicalDimension.{u}
  (TauCeti.AbsoluteGaloisGroup K) ≤ 1 :=
  @cohomologicalDimension_absoluteGaloisGroup_le_one_of_isC1 K _ (isC1_of_isFunctionField hK)

private lemma sub_contCoh3 (K : Type u) [Field K] [Field.IsC1 K] (M : Type u) [AddCommGroup M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction (AbsoluteGaloisGroup K) M]
  [ContinuousSMul (AbsoluteGaloisGroup K) M] (n : ℕ) :
  Subsingleton (continuousCohomology (n + 3) (ofDiscreteModule ℤ (AbsoluteGaloisGroup K) M)) := by
  have hkill : ∀ m, 0 < m → ∀ x : continuousCohomology (n + 3) (ofDiscreteModule ℤ
    (AbsoluteGaloisGroup K) M), m • x = 0 → x = 0 := fun m ↦ Nat.strong_induction_on m fun m ih hm x
    hx ↦ if hm1 : m = 1 then by simpa [hm1] using hx else
      let ⟨p, hp, m', hm'eq⟩ := Nat.exists_prime_and_dvd hm1; have _ : Fact p.Prime := ⟨hp⟩
      have hm' : 0 < m' := Nat.pos_of_ne_zero fun h0 ↦ by simp [hm'eq, h0] at hm
      ih m' (hm'eq ▸ lt_mul_of_one_lt_left hm' hp.one_lt) hm' x ((((cohomologicalDimensionAt_le_iff
        p _ 1).mp (cohomologicalDimensionAt_absoluteGaloisGroup_le_one_of_isC1 K
        p)).nsmul_right_injective M (i := n + 3) (by omega))
        (by dsimp only; rw [smul_zero, ← mul_smul, ← hm'eq]; exact hx))
  refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩; obtain ⟨U, hU⟩ :=
    ContinuousCohomology.exists_openSubgroup_index_nsmul_eq_zero (n + 2) (x - y); have _ : Finite
    (AbsoluteGaloisGroup K ⧸ (U : Subgroup _)) := Subgroup.quotient_finite_of_isOpen _ U.isOpen;
    have _ : Subgroup.FiniteIndex (U : Subgroup (AbsoluteGaloisGroup K)) := ⟨Nat.card_pos.ne'⟩;
    exact hkill _ Subgroup.index_pos _ hU

/-- **Higher `𝔾_m` vanishing on a `C₁` field**: `H^{q+1}_ét(Spec K, 𝔾_m) = 0` for all `q ≥ 0`. -/
theorem subsingleton_H_succ_smallEtaleGm_spec_of_isC1 (K : Type u) [Field K] [Field.IsC1 K] :
    ∀ q : ℕ, Subsingleton ((Spec (.of K)).smallEtaleGm.H (q + 1))
  | 0 => subsingleton_H1_smallEtaleGm_spec_field K
  | 1 =>
    have h0 := PaperLib.Field.IsC1.isZero_continuousCohomology_two_unitsCoeff K
    have _ : Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ (AbsoluteGaloisGroup K)
      (UnitsCoeff K))) := ⟨fun a b ↦ (cA (fun f ↦ f.hom a) (h0.eq_of_src (𝟙 _) 0)).trans (cA (fun f
      ↦ f.hom b) (h0.eq_of_src (𝟙 _) 0)).symm⟩
    (etaleCohomologyGmEquivGalois K 2).injective.subsingleton
  | n + 2 =>
    have _ := sub_contCoh3 K (UnitsCoeff K) n
    (etaleCohomologyGmEquivGalois K (n + 3)).injective.subsingleton

private lemma isShFgt {X : Scheme.{u}} (F : EtSh X) {W : X.Etale} {S : Sieve W}
    (hS : S ∈ X.smallEtaleTopology W) : (S : Presieve W).IsSheafFor (F.obj ⋙ forget Ab.{u}) :=
  (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff (S : Presieve W) F.obj).mpr fun E ↦
    F.property E.unop _ hS

/-- Finite clopen splitting of small-étale cohomology presheaves. -/
theorem subsingleton_H'_of_fin_clopen_cover {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology
  AddCommGrpCat.{u}) {n : ℕ} {T : X.Etale} {U : Fin n → X.Etale} (f : ∀ i, U i ⟶ T) [∀ i,
  IsOpenImmersion (f i).left] (hcov : ∀ t : T.left, ∃ i u, (f i).left u = t) (hdisj : Pairwise fun i
  j ↦ Disjoint (Set.range (f i).left) (Set.range (f j).left)) {q : ℕ} (hU : ∀ i, Subsingleton (F.H'
  q (U i))) : Subsingleton (F.H' q T) := by
  let J := X.smallEtaleTopology; let Z := freeYonedaSheafFunctor J; let sEq :=
    freeYonedaSheafSectionsEquiv J; have _ : HasFiniteBiproducts (EtSh X) :=
    HasFiniteBiproducts.of_hasFiniteProducts; let B := ⨁ fun i : Fin n ↦ Z.obj (U i); let φ : B ⟶
    Z.obj T := biproduct.desc fun i ↦ Z.map (f i); let R : Sieve T := ofArrows U f; have hR : R ∈ J
    T := (Scheme.mem_smallEtaleTopology_iff R).mpr fun x ↦ let ⟨i, u, hu⟩ := hcov x; ⟨U i, f i, u,
    ofArrows_mk U f i, hu⟩; have hmono (i) : Mono (f i) := ⟨fun _ _ h ↦ oExt ((cancel_mono (f
    i).left).mp (cA (·.left) h))⟩; have hdisjW {W : X.Etale} {i j} (u₁ : W ⟶ U i) (u₂ : W ⟶ U j)
    (hij : i ≠ j) (h : u₁ ≫ f i = u₂ ≫ f j) : IsEmpty W.left := ⟨fun w ↦ Set.disjoint_left.mp (hdisj
    hij) ⟨u₁.left w, rfl⟩ ⟨u₂.left w, (cA (fun k : _ ⟶ T ↦ k.left w) h).symm⟩⟩; let s (i : Fin n) :=
    sEq (U i) B (biproduct.ι (fun j : Fin n ↦ Z.obj (U j)) i)
  let fam : Presieve.FamilyOfElements (B.obj ⋙ forget Ab.{u}) (R : Presieve T) := fun W g _ ↦ by
    classical exact if h : ∃ i, ∃ u : W ⟶ U i, u ≫ f i = g then B.obj.map h.choose_spec.choose.op (s
      h.choose) else 0
  have hfam {W : X.Etale} (i : Fin n) (u : W ⟶ U i) (g : W ⟶ T) (hgu : u ≫ f i = g) (hg : R g) : fam
    g hg = B.obj.map u.op (s i) := by
    have hex : ∃ j, ∃ v : W ⟶ U j, v ≫ f j = g := ⟨i, u, hgu⟩; simp only [fam, dite_eq_left hex];
      generalize_proofs h1; set j := hex.choose; set v := h1.choose
    rcases eq_or_ne j i with rfl | hij
    · have _ := hmono j; rw [show v = u from (cancel_mono (f j)).mp (h1.choose_spec.trans hgu.symm)]
    · exact (isShFgt B ((mSt (⊥ : Sieve W)).mpr fun x ↦ (hdisjW v u hij (h1.choose_spec.trans
        hgu.symm)).elim x)).isSeparatedFor.ext fun _ _ hf ↦ False.elim hf
  obtain ⟨sec, hsec, -⟩ := isShFgt B hR fam fun _ _ _ g₁ g₂ f₁' f₂' h₁' h₂' heq ↦ by
    have hp {Z W : X.Etale} (g : Z ⟶ W) (h' : W ⟶ T) (hh' : R h') : B.obj.map g.op (fam h' hh') =
        fam (g ≫ h') (R.downward_closed hh' g) := by
      obtain ⟨i, u, rfl⟩ := (mem_ofArrows_iff U f h').mp hh'; rw [hfam i u _ rfl hh', hfam i (g ≫ u)
        _ (assoc g u (f i)) (R.downward_closed hh' g)]; change (B.obj.map u.op ≫ B.obj.map g.op) (s
        i) = _; rw [← B.obj.map_comp, ← op_comp]
    change B.obj.map g₁.op (fam f₁' h₁') = B.obj.map g₂.op (fam f₂' h₂')
    rw [hp g₁ f₁' h₁', hp g₂ f₂' h₂']
    exact (fun {a} (u v : a ⟶ T) (hu hv) (h : u = v) ↦ (by subst h; rfl : fam u hu = fam v hv))
      _ _ (R.downward_closed h₁' g₁) (R.downward_closed h₂' g₂) heq
  let ψ : Z.obj T ⟶ B := (sEq T B).symm sec
  have hψ (i) : Z.map (f i) ≫ ψ = biproduct.ι (fun j : Fin n ↦ Z.obj (U j)) i := (sEq (U i)
    B).injective <| by
      rw [freeYonedaSheafSectionsEquiv_naturality_left, AddEquiv.apply_symm_apply]
      exact (hsec (f i) (ofArrows_mk U f i)).trans
        (by simpa using hfam i (𝟙 (U i)) (f i) (id_comp _) (ofArrows_mk U f i))
  have hψφ : ψ ≫ φ = 𝟙 (Z.obj T) := (sEq T (Z.obj T)).injective <| (isShFgt (Z.obj T)
    hR).isSeparatedFor.ext fun _ _ hg ↦ by
      obtain ⟨i, u, rfl⟩ := (mem_ofArrows_iff U f _).mp hg; change (Z.obj T).obj.map (u ≫ f i).op _
        = (Z.obj T).obj.map (u ≫ f i).op _; rw [← freeYonedaSheafSectionsEquiv_naturality_left, ←
        freeYonedaSheafSectionsEquiv_naturality_left, comp_id, Z.map_comp, assoc, ← assoc (Z.map (f
        i)), hψ i]; simp [φ]
  refine ⟨fun x y ↦ sub_eq_zero.mp ?_⟩; set z : Abelian.Ext (Z.obj T) F q := x - y; change z = 0
  have hsum (S : Finset (Fin n)) : (mk₀ (∑ i ∈ S, (ψ ≫ biproduct.π (fun j ↦ Z.obj (U j)) i) ≫ Z.map
    (f i))).comp z (zero_add q) = 0 := Finset.cons_induction (by simp [mk₀_zero,
      Abelian.Ext.zero_comp]) (fun a _ _ ih ↦ by
      have _ : Subsingleton (Abelian.Ext (Z.obj (U a)) F q) := hU a; rw [Finset.sum_cons, mk₀_add,
        add_comp, ← mk₀_comp_mk₀, Abelian.Ext.comp_assoc _ _ _ (zero_add 0) (zero_add q) (zero_add
        q), Subsingleton.elim ((mk₀ (Z.map (f a))).comp z (zero_add q)) 0, Abelian.Ext.comp_zero,
        ih, add_zero]) S
  have hid : (𝟙 (Z.obj T) : Z.obj T ⟶ Z.obj T) = ∑ i : Fin n,
      (ψ ≫ biproduct.π (fun j ↦ Z.obj (U j)) i) ≫ Z.map (f i) := by
    conv_lhs =>
      rw [← hψφ, ← comp_id ψ, ← biproduct.total, Preadditive.comp_sum, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [φ, assoc]
  rw [← mk₀_id_comp z, hid, hsum]

/-- Open immersion `Spec (A i) ↪ Spec (∀ j, A j)` for a finite product of commutative rings. -/
theorem isOpenImmersion_spec_pi_eval {ι : Type} [DecidableEq ι] (A : ι → Type u) [∀ i, CommRing (A
  i)] (i : ι) : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Pi.evalRingHom A i))) ∧ ∀ p : Spec
  (.of (∀ j, A j)), p ∈ Set.range (Spec.map (CommRingCat.ofHom (Pi.evalRingHom A i))) ↔ (Pi.single i
  (1 : A i) : ∀ j, A j) ∉ p.asIdeal := by
  let _ : Algebra (∀ j, A j) (A i) := (Pi.evalRingHom A i).toAlgebra; let e : ∀ j, A j := Pi.single
    i (1 : A i)
  have _ : IsLocalization.Away e (A i) := ⟨fun ⟨_, n, hn⟩ ↦ by
    subst hn; rw [RingHom.algebraMap_toAlgebra, map_pow]; simp [e], fun a ↦ ⟨(Pi.single i a, ⟨1, 0,
    by simp⟩), by rw [RingHom.algebraMap_toAlgebra]; simp⟩, fun {x y} hxy ↦ ⟨⟨e, 1, pow_one _⟩,
    funext fun j ↦ if h : j = i then by subst h; rw [RingHom.algebraMap_toAlgebra] at hxy; simpa [e]
      using hxy else by simp [e, h]⟩⟩
  refine ⟨IsOpenImmersion.of_isLocalization e, fun p ↦ ⟨fun ⟨q, hq⟩ ↦ ?_, fun hp ↦ ?_⟩⟩
  · subst hq; change e ∉ (PrimeSpectrum.comap (Pi.evalRingHom A i) q).asIdeal
    simpa [e, PrimeSpectrum.comap] using q.isPrime.one_notMem
  have hsmul (c a : A i) : (Pi.single i c : ∀ j, A j) * Pi.single i a = Pi.single i (c * a) :=
    funext fun j ↦ if h : j = i then by subst h; simp else by simp [h]
  let I : Ideal (A i) := ⟨⟨⟨{a | Pi.single i a ∈ p.asIdeal}, fun ha hb ↦ by
    simpa [Pi.single_add] using p.asIdeal.add_mem ha hb⟩, by simp⟩, fun c a ha ↦ by
    change Pi.single i (c * a) ∈ p.asIdeal; rw [← hsmul]; exact p.asIdeal.mul_mem_left _ ha⟩
  refine ⟨⟨I, fun h1 ↦ hp (by simpa [e, I] using (Ideal.eq_top_iff_one I).mp h1), fun {a b} hab ↦
    p.isPrime.mem_or_mem (by rw [hsmul]; exact hab)⟩, PrimeSpectrum.ext (Ideal.ext fun f ↦ ?_)⟩
  change Pi.single i (f i) ∈ p.asIdeal ↔ f ∈ p.asIdeal; have hmul : e * f = Pi.single i (f i) :=
    funext fun j ↦ if h : j = i then by subst h; simp [e] else by simp [e, h]
  exact ⟨fun h ↦ (p.isPrime.mem_or_mem (hmul.symm ▸ h)).resolve_left hp, fun h ↦ hmul ▸
    p.asIdeal.mul_mem_left _ h⟩

/-- Product splitting of `F.H' q T` when `T ≅ Spec (∏ A_i)` and `F.H' q` vanishes on each factor. -/
theorem subsingleton_H'_of_spec_pi {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology
  AddCommGrpCat.{u}) (q : ℕ) {n : ℕ} {A : Fin n → Type u} [∀ i, CommRing (A i)] {T : X.Etale} (eT :
  Spec (.of (∀ i, A i)) ≅ T.left) (h : ∀ i : Fin n, have _ := (isOpenImmersion_spec_pi_eval A i).1
  Subsingleton (F.H' q (Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (Pi.evalRingHom A i)) ≫ eT.hom
  ≫ T.hom)))) : Subsingleton (F.H' q T) := by
  let π (i : Fin n) := Spec.map (crH (Pi.evalRingHom A i)); have hio' (i) : IsOpenImmersion (π i ≫
    eT.hom) := have _ := (isOpenImmersion_spec_pi_eval A i).1; inferInstance
  let U (i : Fin n) : X.Etale := have _ := hio' i; etMk ((π i ≫ eT.hom) ≫ T.hom); let f (i : Fin n)
    : U i ⟶ T := hMk (π i ≫ eT.hom) rfl; have _ : ∀ i, IsOpenImmersion (f i).left := hio'; refine
    subsingleton_H'_of_fin_clopen_cover F f (fun t ↦ ?_) (fun i j hij ↦ ?_) fun i ↦ ?_
  · let p := eT.inv t
    have ⟨i, hi⟩ : ∃ i : Fin n, (Pi.single i (1 : A i) : ∀ k, A k) ∉ p.asIdeal := by
      by_contra! hall
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr <| (funext fun k ↦ by simp
        [Finset.sum_apply] :
          (∑ i : Fin n, (Pi.single i (1 : A i) : ∀ k, A k)) = 1) ▸
        p.asIdeal.sum_mem fun i _ ↦ hall i)
    obtain ⟨q₀, hq₀⟩ := ((isOpenImmersion_spec_pi_eval A i).2 p).mpr hi; exact ⟨i, q₀, by
      change eT.hom (π i q₀) = t; rw [hq₀]; simp [p]⟩
  · dsimp only; rw [Set.disjoint_left]; rintro _ ⟨q₁, rfl⟩ ⟨q₂, hq⟩
    have hpeq : π i q₁ = π j q₂ := by
      have h1 := cA eT.inv hq.symm; change (π i ≫ eT.hom ≫ eT.inv) q₁ = (π j ≫ eT.hom ≫ eT.inv) q₂
        at h1; rwa [eT.hom_inv_id, comp_id, comp_id] at h1
    exact (PrimeSpectrum.isPrime _).mem_or_mem ((funext fun k ↦ by
      by_cases hki : k = i <;> simp [hki, hij.symm] :
      (Pi.single i (1 : A i) : ∀ k, A k) * Pi.single j 1 = 0).symm ▸ Ideal.zero_mem _) |>.elim
      (((isOpenImmersion_spec_pi_eval A i).2 _).mp ⟨q₁, rfl⟩)
      (((isOpenImmersion_spec_pi_eval A j).2 _).mp ⟨q₂, hpeq.symm⟩)
  · have _ := (isOpenImmersion_spec_pi_eval A i).1; have _ := h i
    let eU : etMk (π i ≫ eT.hom ≫ T.hom) ≅ U i := MorphismProperty.Over.isoMk (Iso.refl _)
      ((id_comp _).trans (assoc ..))
    exact ((F.cohomologyPresheaf q).mapIso eU.op).addCommGroupIsoToAddEquiv.injective.subsingleton

/-- Affine-local vanishing criterion for small-étale higher direct images `R^q f_* F = 0`. -/
theorem isZero_smallEtaleHigherDirectImage_of_affine {X Y : Scheme.{u}} (f : X ⟶ Y) (F : Sheaf
  X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (haff : ∀ (U₀ : Y.Opens) (_ : IsAffineOpen U₀) (W
  : Y.Etale) (_ : IsAffine W.left), (∃ g : W.left ⟶ (U₀ : Scheme.{u}), g ≫ U₀.ι = W.hom) →
  Subsingleton (F.H' q (f.smallEtaleBaseChange.obj W))) : IsZero ((f.smallEtaleHigherDirectImage
  q).obj F) := by
  rw [f.smallEtaleHigherDirectImage_def q]; refine IsZero.of_iso ?_
    (f.smallEtaleBaseChange.sheafHigherDirectImageObjIsoSheafify Y.smallEtaleTopology
    X.smallEtaleTopology F q); let P := f.smallEtaleBaseChange.op ⋙ F.cohomologyPresheaf q; let J :=
    Y.smallEtaleTopology; let shP := (presheafToSheaf J Ab.{u}).obj P
  refine (IsZero.iff_id_eq_zero shP).mpr <|
    ((sheafificationAdjunction J Ab.{u}).homEquiv P shP).injective <| by
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, (sheafToPresheaf J Ab.{u}).map_id,
        (sheafToPresheaf J Ab.{u}).map_zero, Limits.comp_zero]
      refine (comp_id _).trans (NatTrans.ext (funext fun ⟨V⟩ ↦ AddCommGrpCat.hom_ext
        (AddMonoidHom.ext fun s ↦ ?_)))
      have hcov (v : V.left) : ∃ (W : Y.Etale) (g : W ⟶ V) (w : W.left), g.left w = v ∧ Subsingleton
        (P.obj (op W)) := by
        obtain ⟨U₀, hU₀, hvU₀, -⟩ := exists_isAffineOpen_mem_and_subset
          (TopologicalSpace.Opens.mem_top (V.hom v)); obtain ⟨W₀, hW₀, hvW₀, hW₀_sub⟩ :=
          exists_isAffineOpen_mem_and_subset (show v ∈ V.hom ⁻¹ᵁ U₀ from hvU₀); have _ : IsAffine
          (W₀ : Scheme.{u}) := hW₀
        exact ⟨etMk (W₀.ι ≫ V.hom), hMk W₀.ι rfl, ⟨v, hvW₀⟩, rfl, haff U₀ hU₀ _ hW₀ ⟨lift U₀.ι (W₀.ι
          ≫ V.hom) (by rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; exact hW₀_sub x.2),
            lift_fac _ _ _⟩⟩
      choose Wf gf wf hwf hsub using hcov; refine (isShFgt shP ((mSt (ofArrows Wf gf)).mpr fun v ↦
        ⟨Wf v, gf v, wf v, ofArrows_mk Wf gf v, hwf v⟩)).isSeparatedFor.ext fun _ _ hh ↦ ?_; obtain
        ⟨v, u, rfl⟩ := (mem_ofArrows_iff Wf gf _).mp hh; change shP.obj.map (u ≫ gf v).op
        ((toSheafify J P).app (op V) s) = shP.obj.map (u ≫ gf v).op 0; rw [map_zero, op_comp,
        shP.obj.map_comp, cAp]; have hnat := cH ((toSheafify J P).naturality (gf v).op).symm s
      change shP.obj.map (gf v).op ((toSheafify J P).app (op V) s) = (toSheafify J P).app (op (Wf
        v)) (P.map (gf v).op s) at hnat
      have _ := hsub v; rw [hnat, Subsingleton.elim (P.map (gf v).op s) 0, map_zero, map_zero]

private def sliceGmIso (X : Scheme.{u}) (U : X.Etale) : (smallEtaleSliceRestrict X U Ab.{u}).obj
    X.smallEtaleGm ≅ U.left.smallEtaleGm :=
  let hobj (V : U.left.Etaleᵒᵖ) := smallEtaleSliceRestrict_obj_obj X U X.smallEtaleGm V
  let e := NatIso.ofComponents (fun V ↦ eqToIso (hobj V)) fun {V₁ V₂} φ ↦ by
    change ((smallEtaleSliceRestrict X U Ab.{u}).obj X.smallEtaleGm).obj.map φ ≫ eqToHom (hobj V₂) =
      eqToHom (hobj V₁) ≫ U.left.smallEtaleGm.obj.map φ; rw [smallEtaleSliceRestrict_obj_map]
    exact (assoc ..).trans <| cA (eqToHom _ ≫ ·) <| (assoc ..).trans <| (cA (_ ≫ ·) ((eqToHom_trans
      ..).trans (eqToHom_refl _ rfl))).trans (comp_id _)
  ⟨⟨e.hom⟩, ⟨e.inv⟩, Sheaf.hom_ext e.hom_inv_id, Sheaf.hom_ext e.inv_hom_id⟩

private lemma sub_H'_spec_aff {K : Type u} [Field K] (G : EtSh (Spec (.of K))) (q : ℕ) (T : (Spec
  (.of K)).Etale) [IsAffine T.left] (hL : ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional
  K L] [Algebra.IsSeparable K L] (f : Spec (.of L) ⟶ Spec (.of K)) [Etale f], Subsingleton (G.H' q
  (etMk f))) : Subsingleton (G.H' q T) := by
  let eSpec : Spec (.of Γ(T.left, ⊤)) ≅ T.left := T.left.isoSpec.symm; let gA := eSpec.hom ≫ T.hom;
    have hgA : Etale gA := inferInstance; let _ : Algebra K Γ(T.left, ⊤) := (Spec.preimage
    gA).hom.toAlgebra; have _ : Algebra.Etale K Γ(T.left, ⊤) := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ((Spec.map_preimage gA).symm ▸ hgA)); obtain ⟨ι,
    _, L, _, _, eProd, hLfin⟩ := (Algebra.Etale.iff_exists_algEquiv_prod (K := K) (A := Γ(T.left,
    ⊤))).mp inferInstance; let eIdx := Finite.equivFin ι; let L' (i : Fin (Nat.card ι)) := L
    (eIdx.symm i); let _ (i) : Field (L' i) := inferInstanceAs (Field (L (eIdx.symm i))); let _ (i)
    : Algebra K (L' i) := inferInstanceAs (Algebra K (L (eIdx.symm i))); let eT : Spec (.of (∀ i :
    Fin (Nat.card ι), L' i)) ≅ T.left := Scheme.Spec.mapIso (eProd.toRingEquiv.trans {
    Equiv.piCongrLeft' L eIdx with map_mul' _ _ := rfl, map_add' _ _ := rfl }).toCommRingCatIso.op
    ≪≫ eSpec; refine subsingleton_H'_of_spec_pi G q eT fun i ↦ ?_; have _ :=
    (isOpenImmersion_spec_pi_eval L' i).1; have _ : Module.Finite K (L' i) := (hLfin _).1; have _ :
    Algebra.IsSeparable K (L' i) := (hLfin _).2; exact hL (L' i) (Spec.map (crH (Pi.evalRingHom L'
    i)) ≫ eT.hom ≫ T.hom)

private def pbProj {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Etale) :
    (f.smallEtaleBaseChange.obj W).left ⟶ W.left :=
  (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫ pullback.fst W.hom f

private lemma genMem {U : Scheme.{u}} [IsIntegral U] {U₀ : U.Opens} (h : (U₀ : Set U).Nonempty) :
    genericPoint U ∈ (U₀ : Set U) := by
  obtain ⟨_, hy⟩ := h; obtain ⟨_, hz1, hz2⟩ := mem_closure_iff.mp
    (by rw [genericPoint_spec U]; trivial) U₀ U₀.2 hy; exact (Set.mem_singleton_iff.mp hz2) ▸ hz1

private def genPtLift {U : Scheme.{u}} [IsIntegral U] {U₀ : U.Opens} (hηU₀ : genericPoint U ∈ U₀) :
  Spec U.functionField ⟶ (U₀ : Scheme.{u}) := lift U₀.ι (genericPointHom U) <| by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; rw [Subsingleton.elim x (closedPoint _)]
    exact (@Scheme.fromSpecStalk_closedPoint U (genericPoint U)).symm ▸ hηU₀

private def genPbIso {U : Scheme.{u}} [IsIntegral U] {U₀ : U.Opens} (hηU₀ : genericPoint U ∈ U₀) {W
  : U.Etale} (g : W.left ⟶ (U₀ : Scheme.{u})) (hg : g ≫ U₀.ι = W.hom) :
    { e : ((genericPointHom U).smallEtaleBaseChange.obj W).left ≅ pullback g (genPtLift hηU₀) //
      e.inv ≫ pbProj (genericPointHom U) W = pullback.fst g (genPtLift hηU₀) } :=
  let j := genericPointHom U; let j₀ := genPtLift hηU₀; have hj₀ : j₀ ≫ U₀.ι = j := lift_fac ..
  have hpb : IsPullback (pullback.fst g j₀) (pullback.snd g j₀) W.hom j := IsPullback.of_isLimit (c
    := PullbackCone.mk (pullback.fst g j₀) (pullback.snd g j₀)
    (by rw [← hg, ← hj₀, ← assoc, pullback.condition, assoc])) (PullbackCone.IsLimit.mk _ (fun s ↦
    pullback.lift s.fst s.snd ((cancel_mono U₀.ι).mp (by simpa [assoc, hg, hj₀] using s.condition)))
    (fun _ ↦ pullback.lift_fst ..) (fun _ ↦ pullback.lift_snd ..) fun _ _ h1 h2 ↦ pullback.hom_ext
      (h1.trans (pullback.lift_fst ..).symm) (h2.trans (pullback.lift_snd ..).symm))
  ⟨Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W) ≪≫ (IsPullback.of_hasPullback W.hom
    j).isoIsPullback _ _ hpb, (cA (((IsPullback.of_hasPullback W.hom j).isoIsPullback _ _ hpb).inv ≫
    ·) ((Comma.leftIso (j.smallEtaleBaseChangeCompForgetIso.app W)).inv_hom_id_assoc _)).trans
    ((IsPullback.of_hasPullback W.hom j).isoIsPullback_inv_fst _ _ hpb)⟩

/-- Higher direct image vanishing for `j : Spec K(U) ⟶ U` from finite separable extensions. -/
theorem isZero_higherDirectImage_genericPoint_of_spec (U : Scheme.{u}) [IsIntegral U] (G : Sheaf
  (Spec U.functionField).smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) (hL : ∀ (L : Type u) [Field
  L] [Algebra U.functionField L] [FiniteDimensional U.functionField L] [Algebra.IsSeparable
  U.functionField L] (f : Spec (.of L) ⟶ Spec U.functionField) [Etale f], Subsingleton
  (((smallEtaleSliceRestrict (Spec U.functionField) (Scheme.Etale.mk f) AddCommGrpCat.{u}).obj G).H
  q)) : IsZero (((genericPointHom U).smallEtaleHigherDirectImage q).obj G) := by
  let j := genericPointHom U; refine isZero_smallEtaleHigherDirectImage_of_affine j G q fun U₀ hU₀ W
    _ ⟨g, hg⟩ ↦ ?_; let V := j.smallEtaleBaseChange.obj W
  by_cases hU₀ne : (U₀ : Set U).Nonempty
  · have hηU₀ := genMem hU₀ne; have _ : IsAffine (U₀ : Scheme.{u}) := hU₀; have _ : IsAffine
      (pullback g (genPtLift hηU₀)) := inferInstance; have _ : IsAffine V.left :=
      isAffine_of_isAffineHom (genPbIso hηU₀ g hg).1.hom
    exact sub_H'_spec_aff G q V fun L _ _ _ _ f _ ↦ have _ := hL L f
      (smallEtaleH'AddEquivSliceH (Spec U.functionField) (etMk f) G q).injective.subsingleton
  · let f0 : ∀ i : Fin 0, (Fin.elim0 i : (Spec U.functionField).Etale) ⟶ V := fun i ↦ i.elim0
    have _ : ∀ i : Fin 0, IsOpenImmersion (f0 i).left := fun i ↦ i.elim0
    exact subsingleton_H'_of_fin_clopen_cover G f0
      (fun t ↦ (hU₀ne ⟨U₀.ι (g (pbProj j W t)), (g _).2⟩).elim) (fun i ↦ i.elim0) (fun i ↦ i.elim0)

/-- Higher direct image vanishing `R^{q+1} j_* 𝔾_{m,K(U)} = 0` for integral `U` with `C₁` `K(U)`. -/
theorem isZero_higherDirectImage_genericPoint_gm (U : Scheme.{u}) [IsIntegral U] [Field.IsC1
  U.functionField] (q : ℕ) : IsZero (((genericPointHom U).smallEtaleHigherDirectImage (q + 1)).obj
  (Spec U.functionField).smallEtaleGm) := isZero_higherDirectImage_genericPoint_of_spec U _ (q + 1)
  fun L _ _ _ _ f _ ↦ by
    have _ : Field.IsC1 L := (Field.isCr_one_iff_isC1 L).mp (Field.IsCr.of_finiteDimensional (K :=
      U.functionField) (L := L))
    have _ : Subsingleton ((etMk f).left.smallEtaleGm.H (q + 1)) :=
      subsingleton_H_succ_smallEtaleGm_spec_of_isC1 L q
    exact Function.Injective.subsingleton (f := Sheaf.H.map (sliceGmIso (Spec U.functionField)
      (etMk f)).hom (q + 1)) fun _ _ hab ↦ by
      simpa [← Sheaf.H.map_comp_apply] using cA (Sheaf.H.map (sliceGmIso _ _).inv (q + 1)) hab

/-- **Higher cohomology vanishing for `j_* 𝔾_{m,K(U)}`**: `H^{q+1}_ét(U, j_* 𝔾_{m,K(U)}) = 0`. -/
theorem subsingleton_H_succ_genericPoint_gm (U : Scheme.{u}) [IsIntegral U] [Field.IsC1
  U.functionField] (q : ℕ) : Subsingleton ((((genericPointHom U).smallEtalePushforward
  AddCommGrpCat.{u}).obj (Spec U.functionField).smallEtaleGm).H (q + 1)) :=
  have _ := subsingleton_H_succ_smallEtaleGm_spec_of_isC1 U.functionField q
  (smallEtaleLerayEdge_bijective_of_isZero_higherDirectImage (genericPointHom U)
    (Spec U.functionField).smallEtaleGm (n := q + 1) fun r _ ↦
    isZero_higherDirectImage_genericPoint_gm U r).1.subsingleton

/-! ### Section 2: Smooth Curves, Generic-Stalk Acyclicity, and `𝔾_m`-Vanishing -/

private lemma etHomApp {U : Scheme.{u}} {Z W : U.Etale} (g : Z ⟶ W) (z : Z.left) :
    Z.hom z = W.hom (g.left z) := by
  simpa only [Scheme.Hom.comp_apply] using cA (fun k : Z.left ⟶ U ↦ k z) (Over.w g.hom).symm
section SmoothCurveGmVanishing
variable (Ω : Type u) [Field Ω] {U : Scheme.{u}} [U.Over (Spec (.of Ω))] [SmoothOfRelativeDimension
  1 (U ↘ Spec (.of Ω))]
include Ω in
/-- On an étale `W ⟶ U` over a smooth curve `U / Ω`, `w` is closed iff `W.hom w ≠ η_U`. -/
theorem isClosed_singleton_iff_ne_genericPoint_etale [IsIntegral U] {W : U.Etale} (w : W.left) :
  IsClosed ({w} : Set W.left) ↔ W.hom w ≠ genericPoint U := by
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _; have hdimU :
    topologicalKrullDim U = 1 := topologicalKrullDim_eq_of_smoothOfRelativeDimension (U ↘ Spec (.of
    Ω)); let f : W.left ⟶ U := W.hom; have _ : Etale f := W.prop; have hsmW :
    SmoothOfRelativeDimension 1 (f ≫ (U ↘ Spec (.of Ω))) := inferInstanceAs
    (SmoothOfRelativeDimension (0 + 1) (f ≫ (U ↘ Spec (.of Ω))))
  refine ⟨fun hw heq ↦ ?_, fun hne ↦ ?_⟩
  · have h1 : ringKrullDim (W.left.presheaf.stalk w) = 1 :=
      ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq _ 1).mp hsmW).2 w hw
    have hmW : maximalIdeal (W.left.presheaf.stalk w) = ⊥ := by
      have hmU : maximalIdeal (U.presheaf.stalk (f w)) = ⊥ := heq ▸ IsLocalRing.maximalIdeal_eq_bot
        (R := U.functionField)
      have hmax := Scheme.Hom.map_maximalIdeal_stalkMap_of_formallyUnramified f w
      rw [hmU, Ideal.map_bot] at hmax; exact hmax.symm
    rw [ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hmW)] at h1
    exact absurd h1 (by decide)
  · have hle1 (y : U) : Order.coheight y ≤ 1 := by
      exact_mod_cast (coheight_le_topologicalKrullDim y).trans hdimU.le
    have hu_cl : IsClosed ({f w} : Set U) :=
      isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hle1
      ((Scheme.coheight_eq_one_iff_ne_genericPoint hdimU.le).mpr hne); rw [←
      closure_eq_iff_isClosed]; refine Set.Subset.antisymm (fun w' hw' ↦ Set.mem_singleton_iff.mpr
      ?_) subset_closure; have hww' : w ⤳ w' := specializes_iff_mem_closure.mpr hw'; exact
      ((f.isDiscrete_preimage_singleton (f w)).eq_of_specializes hww' rfl (Set.mem_singleton_iff.mp
      ((hww'.map f.continuous).mem_closed hu_cl rfl))).symm

include Ω in
private lemma clHom [IsIntegral U] {W : U.Etale} {w : W.left} {u : U} (h : W.hom w = u) (hu :
  IsClosed {u}) : IsClosed {w} := (isClosed_singleton_iff_ne_genericPoint_etale Ω w).mpr <| h ▸
    (isClosed_singleton_iff_ne_genericPoint_etale Ω (W := etMk (𝟙 U)) u).mp hu

include Ω in
/-- An étale morphism over a smooth curve `U / Ω` sends closed points to closed points. -/
theorem isClosed_map_etale [IsIntegral U] {Z W : U.Etale} (g : Z ⟶ W) {z : Z.left} (hz : IsClosed
  ({z} : Set Z.left)) : IsClosed ({g.left z} : Set W.left) :=
  (isClosed_singleton_iff_ne_genericPoint_etale Ω (g.left z)).mpr <|
    etHomApp g z ▸ (isClosed_singleton_iff_ne_genericPoint_etale Ω z).mp hz
variable [IsAlgClosed Ω]
/-- At any closed point `w` of `W : U.Etale` over `U / Ω`, `κ(π w) ⟶ κ(w)` is an isomorphism. -/
theorem isIso_residueFieldMap_closed_etale {W : U.Etale} {w : W.left} (hw : IsClosed ({w} : Set
  W.left)) : IsIso ((W.hom ≫ (U ↘ Spec (.of Ω))).residueFieldMap w) := by
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _; let π := W.hom ≫ (U ↘
    Spec (.of Ω)); let _ : Algebra ((Spec (.of Ω)).residueField (π w)) (W.left.residueField w) :=
    (π.residueFieldMap w).hom.toAlgebra; have _ : Module.Finite ((Spec (.of Ω)).residueField (π w))
    (W.left.residueField w) := (π.residueDegree_ne_zero_iff w).mp
    (π.residueDegree_ne_zero_of_isClosed hw); have _ : IsAlgClosed ((Spec (.of Ω)).residueField (π
    w)) := IsAlgClosed.of_ringEquiv _ _ (Scheme.Spec.residueFieldIsoOfField (π
    w)).symm.commRingCatIsoToRingEquiv; let φ : W.left.residueField w →ₐ[(Spec (.of Ω)).residueField
    (π w)] (Spec (.of Ω)).residueField (π w) := IsAlgClosed.lift; exact
    (ConcreteCategory.isIso_iff_bijective (π.residueFieldMap w)).mpr ⟨(π.residueFieldMap
    w).hom.injective, fun y ↦ ⟨φ y, φ.injective (φ.commutes (φ y))⟩⟩

/-- Canonical `Ω`-rational section `Spec Ω ⟶ W` supported at a closed point `w` of `W : U.Etale`. -/
@[expose] def closedPtSec {W : U.Etale} {w : W.left} (hw : IsClosed ({w} : Set W.left)) : Spec (.of
  Ω) ⟶ W.left := have _ : IsIso ((W.hom ≫ (U ↘ Spec (.of Ω))).residueFieldMap w) :=
    isIso_residueFieldMap_closed_etale Ω hw
  Spec.map (inv ((W.hom ≫ (U ↘ Spec (.of Ω))).residueFieldMap w) ≫
    (Scheme.Spec.residueFieldIsoOfField ((W.hom ≫ (U ↘ Spec (.of Ω))) w)).hom) ≫
    W.left.fromSpecResidueField w

/-- `closedPtSec hw` maps the unique point of `Spec Ω` to `w`. -/
theorem closedPtSec_apply {W : U.Etale} {w : W.left} (hw : IsClosed ({w} : Set W.left)) (z : Spec
  (.of Ω)) : closedPtSec Ω hw z = w := Scheme.fromSpecResidueField_apply w _

/-- `closedPtSec hw` is a section of `W ⟶ U ⟶ Spec Ω`. -/
theorem closedPtSec_comp_over {W : U.Etale} {w : W.left} (hw : IsClosed ({w} : Set W.left)) :
  closedPtSec Ω hw ≫ W.hom ≫ (U ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := by
  let π : W.left ⟶ Spec (.of Ω) := W.hom ≫ (U ↘ Spec (.of Ω)); let x := π w; have _ : IsIso
    (π.residueFieldMap w) := isIso_residueFieldMap_closed_etale Ω hw; dsimp only [closedPtSec]
  change Spec.map (inv (π.residueFieldMap w) ≫ (Scheme.Spec.residueFieldIsoOfField x).hom) ≫
    W.left.fromSpecResidueField w ≫ π = 𝟙 _; rw [←
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField π w, ← Spec.map_comp_assoc, ← assoc,
    IsIso.hom_inv_id, id_comp]
  have h1 : (Spec (.of Ω)).fromSpecResidueField x ≫ (Spec (.of Ω)).toSpecΓ = Spec.map ((Spec (.of
    Ω)).Γevaluation x) := by
    rw [Scheme.fromSpecResidueField, assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]; rfl
  have hid : (Scheme.ΓSpecIso (.of Ω)).inv ≫ (Spec (.of Ω)).Γevaluation x ≫
    (Scheme.Spec.residueFieldIsoOfField x).hom = 𝟙 (CommRingCat.of Ω) := by
    rw [← assoc, ← Scheme.Spec.residueFieldIsoOfField_inv, Iso.inv_hom_id]
  have h2 := cA (Spec.map (Scheme.Spec.residueFieldIsoOfField x).hom ≫ (Spec (.of
    Ω)).fromSpecResidueField x ≫ ·) (toSpecΓ_SpecMap_ΓSpecIso_inv (CommRingCat.of Ω))
  rw [comp_id, ← assoc ((Spec (.of Ω)).fromSpecResidueField x), h1, ← Spec.map_comp, ←
    Spec.map_comp, assoc, hid, Spec.map_id] at h2; exact h2.symm

/-- Functoriality of `closedPtSec` along morphisms `g : Z ⟶ W` in `U.Etale`. -/
theorem closedPtSec_comp [IsIntegral U] {Z W : U.Etale} (g : Z ⟶ W) {z : Z.left} (hz : IsClosed ({z}
  : Set Z.left)) : closedPtSec Ω hz ≫ g.left = closedPtSec Ω (isClosed_map_etale Ω g hz) := by
  have hgz := isClosed_map_etale Ω g hz; have _ : Smooth (U ↘ Spec (.of Ω)) :=
    SmoothOfRelativeDimension.smooth 1 _; have _ : LocallyOfFiniteType (W.hom ≫ (U ↘ Spec (.of Ω)))
    := inferInstance; have hpt : (closedPtSec Ω hz ≫ g.left) (closedPoint Ω) = g.left z :=
    (Scheme.Hom.comp_apply ..).trans (cA g.left (closedPtSec_apply Ω hz _)); have _ : IsIso ((W.hom
    ≫ (U ↘ Spec (.of Ω))).residueFieldMap ((closedPtSec Ω hz ≫ g.left) (closedPoint Ω))) := hpt ▸
    isIso_residueFieldMap_closed_etale Ω hgz; refine hom_ext_of_isIso_residueFieldMap (f := W.hom ≫
    (U ↘ Spec (.of Ω))) ?_ (hpt.trans (closedPtSec_apply Ω hgz _).symm); rw [assoc, ← assoc g.left,
    Over.w g.hom]; exact (closedPtSec_comp_over Ω hz).trans (closedPtSec_comp_over Ω hgz).symm

private lemma fin_closed_noeth {X : Scheme.{u}} [IsNoetherian X] {K : Set X} (hK : IsClosed K) (hcl
  : ∀ x ∈ K, IsClosed ({x} : Set X)) : K.Finite := by
  have _ : TopologicalSpace.NoetherianSpace X := inferInstance
  have _ : QuasiSober K := hK.isClosedEmbedding_subtypeVal.quasiSober
  exact Set.finite_coe_iff.mp <| Set.finite_univ_iff.mp <| (by rw [← Set.sUnion_eq_biUnion,
    sUnion_irreducibleComponents] : (Set.univ : Set K) = ⋃ Z ∈ irreducibleComponents K, Z) ▸
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := K)).biUnion fun Z hZ ↦ by
      let x := hZ.1.genericPoint; have hzcl : IsClosed ({x} : Set K) := (show ({x} : Set K) =
        Subtype.val ⁻¹' {x.1} by ext; simp [Subtype.ext_iff]) ▸ (hcl x.1 x.2).preimage
        continuous_subtype_val
      exact ((hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z
        hZ)).symm.trans hzcl.closure_eq).symm ▸ Set.finite_singleton x

private def overEtObj {X : Scheme.{u}} {W : X.Etale} (V : Over W) : W.left.Etale :=
  have _ : Etale (V.hom.left ≫ W.hom) := (Over.w V.hom.hom).symm ▸ V.left.prop
  have _ : Etale V.hom.left := Etale.of_comp V.hom.left W.hom
  etMk V.hom.left

private def overEtaleEquiv {X : Scheme.{u}} (W : X.Etale) : Over W ≌ W.left.Etale where
  functor := { obj := overEtObj, map := fun f ↦ hMk f.left.left (cA (·.left) (Over.w f)) }
  inverse :=
    { obj := fun Z ↦ Over.mk (hMk Z.hom rfl : etMk (Z.hom ≫ W.hom) ⟶ W)
      map := fun f ↦ Over.homMk (hMk f.left ((assoc ..).symm.trans (cA (· ≫ W.hom) (Over.w
        f.hom)))) (oExt (Over.w f.hom)) }
  unitIso := NatIso.ofComponents (fun V ↦ Over.isoMk (MorphismProperty.Over.isoMk (Iso.refl _)
      ((id_comp _).trans (Over.w V.hom.hom))) (oExt (id_comp _))) fun f ↦
      omExt (oExt ((comp_id f.left.left).trans (id_comp _).symm))
  counitIso := NatIso.ofComponents (fun _ ↦ MorphismProperty.Over.isoMk (Iso.refl _) (id_comp _))
    fun f ↦ oExt ((comp_id f.left).trans (id_comp f.left).symm)

private lemma qcqs_pi_over {X : Scheme.{u}} {W : X.Etale} [QuasiSeparatedSpace W.left] {ι : Type*}
  (V : ι → Over W) (hV : ∀ a, CompactSpace (V a).left.left ∧ QuasiSeparatedSpace (V a).left.left)
  (n : ℕ) (a : Fin (n + 1) → ι) : CompactSpace (∏ᶜ fun j : Fin (n + 1) ↦ V (a j)).left.left ∧
  QuasiSeparatedSpace (∏ᶜ fun j : Fin (n + 1) ↦ V (a j)).left.left := by
  have qIso {A B : Over W} (e : A ≅ B) [CompactSpace B.left.left] [QuasiSeparatedSpace B.left.left]
    : CompactSpace A.left.left ∧ QuasiSeparatedSpace A.left.left :=
    have _ : IsIso e.hom.left.left := (Over.forget W ⋙ Scheme.Etale.forget X ⋙ Over.forget
      X).map_isIso e.hom
    ⟨QuasiCompact.compactSpace_of_compactSpace e.hom.left.left,
      quasiSeparatedSpace_of_quasiSeparated e.hom.left.left⟩
  induction n with
  | zero => have _ : Unique (Fin 1) := Fin.instUnique
            exact @qIso _ _ (productUniqueIso fun j : Fin 1 ↦ V (a j)) (hV _).1 (hV _).2
  | succ n ih =>
    obtain ⟨_, _⟩ := ih (fun j ↦ a j.castSucc); obtain ⟨_, _⟩ := hV (a (Fin.last (n + 1))); let P :=
      ∏ᶜ fun j : Fin (n + 1) ↦ V (a j.castSucc); let Q := V (a (Fin.last (n + 1))); let pb : Over W
      := Over.mk (pullback.fst P.hom Q.hom ≫ P.hom); let qP : pb ⟶ P := Over.homMk (pullback.fst
      P.hom Q.hom) rfl; let qQ : pb ⟶ Q := Over.homMk (pullback.snd P.hom Q.hom)
      pullback.condition.symm; let pP (i : Fin (n + 1)) := Pi.π (fun k : Fin (n + 1) ↦ V (a
      k.castSucc)) i; let cPb : Fan fun j : Fin (n + 2) ↦ V (a j) := Fan.mk pb fun j ↦ Fin.lastCases
      (motive := fun j ↦ pb ⟶ V (a j)) qQ (fun i ↦ qP ≫ pP i) j; let fk (s : Fan fun j : Fin (n +
      2) ↦ V (a j)) := Fan.mk s.pt fun k : Fin (n + 1) ↦ s.proj k.castSucc
    have hcL : cPb.proj (Fin.last (n + 1)) = qQ := by simp [cPb]
    have hcC (i : Fin (n + 1)) : cPb.proj i.castSucc = qP ≫ pP i := by simp [cPb]
    let eSucc : (∏ᶜ fun j : Fin (n + 2) ↦ V (a j)) ≅ pb := (limit.isLimit _).conePointUniqueUpToIso
      <| Fan.IsLimit.mk cPb (fun s ↦ Over.homMk (pullback.lift (Pi.lift (f := fun k : Fin (n + 1) ↦
      V (a k.castSucc)) fun i ↦ s.proj i.castSucc).left (s.proj (Fin.last _)).left ((Over.w _).trans
      (Over.w _).symm)) ((pullback.lift_fst_assoc ..).trans (Over.w _))) (fun s j ↦ Fin.lastCases
      (motive := fun j ↦ _ ≫ _ = s.proj j) (hcL.symm ▸ omExt (pullback.lift_snd ..)) (fun i ↦
        (hcC i).symm ▸ omExt ((pullback.lift_fst_assoc ..).trans (cA CommaMorphism.left
          (limit.lift_π (fk s) ⟨i⟩)))) j) (fun s m hm ↦ omExt <| pullback.hom_ext ((cA
      CommaMorphism.left <| Pi.hom_ext (m ≫ qP) _ fun i ↦ ((assoc m qP _).trans (hcC i ▸ hm
      i.castSucc)).trans (limit.lift_π (fk s) ⟨i⟩).symm).trans (pullback.lift_fst ..).symm) ((cA
      CommaMorphism.left (hcL ▸ hm (Fin.last _))).trans (pullback.lift_snd ..).symm))
    let ePB : pb.left.left ≅ pullback P.hom.left Q.hom.left :=
      PreservesPullback.iso (Scheme.Etale.forget X ⋙ Over.forget X) P.hom Q.hom
    have _ := compactSpace_pullback_of_qcqs P.hom.left Q.hom.left; have _ :=
      quasiSeparatedSpace_pullback_of_qcqs P.hom.left Q.hom.left; exact @qIso _ _ eSucc
      (QuasiCompact.compactSpace_of_compactSpace ePB.hom)
      (quasiSeparatedSpace_of_quasiSeparated ePB.hom)
section IntegralCurveVanishing
variable [IsIntegral U]
private abbrev clIff := @isClosed_singleton_iff_ne_genericPoint_etale

private abbrev cP := @closedPtSec

private abbrev closedPt {u : U} (hu : IsClosed {u}) : U.smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (cP Ω (W := etMk (𝟙 U)) hu)

private lemma cPtHom {W : U.Etale} {w : W.left} {u : U} (h : W.hom w = u) (hu : IsClosed {u}) :
  cP Ω (clHom Ω h hu) ≫ W.hom = cP Ω (W := etMk (𝟙 U)) hu := by
  have hc := closedPtSec_comp Ω (g := (hMk W.hom (comp_id W.hom) : W ⟶ etMk (𝟙 U))) (clHom Ω h hu)
  subst h; exact hc

private def evCl (S : EtSh U) {u : U} (hu : IsClosed {u}) (W : U.Etale) (s : S.obj.obj (op W)) (w :
  W.left) (h : W.hom w = u) : (sF (closedPt Ω hu)).obj S := (closedPt Ω hu).toPresheafFiber W
  (Over.homMk (cP Ω (clHom Ω h hu)) (cPtHom Ω h hu)) S.obj s

private lemma evCl_map (S : EtSh U) {u : U} (hu : IsClosed {u}) {Z W : U.Etale} (g : Z ⟶ W) (s :
  S.obj.obj (op W)) (z : Z.left) (h : Z.hom z = u) : evCl Ω S hu Z (S.obj.map g.op s) z h = evCl Ω S
  hu W s (g.left z) ((etHomApp g z).symm.trans h) := by
  dsimp only [evCl]; have hf : (closedPt Ω hu).fiber.map g (Over.homMk (cP Ω (clHom Ω h hu))
    (cPtHom Ω h hu)) = Over.homMk (cP Ω (clHom Ω ((etHomApp g z).symm.trans h) hu)) (cPtHom Ω
    ((etHomApp g z).symm.trans h) hu) := omExt (closedPtSec_comp Ω g (clHom Ω h hu))
  exact (cH ((closedPt Ω hu).toPresheafFiber_w (P := S.obj) g _) s).trans (by rw [hf])

private lemma evCl_sum {ι : Type*} (S : EtSh U) {u : U} (hu : IsClosed {u}) (T : Finset ι)
    (Z : U.Etale) (g : ι → S.obj.obj (op Z)) (z : Z.left) (h : Z.hom z = u) :
    evCl Ω S hu Z (∑ i ∈ T, g i) z h = ∑ i ∈ T, evCl Ω S hu Z (g i) z h :=
  map_sum ((closedPt Ω hu).toPresheafFiber Z _ S.obj).hom g T

private lemma evCl_sub (S : EtSh U) {u : U} (hu : IsClosed {u}) {W : U.Etale} (s₁ s₂ : S.obj.obj (op
  W)) (w : W.left) (h : W.hom w = u) : evCl Ω S hu W (s₁ - s₂) w h = evCl Ω S hu W s₁ w h - evCl Ω S
  hu W s₂ w h := map_sub ((closedPt Ω hu).toPresheafFiber W _ S.obj).hom s₁ s₂

private lemma evCl_zsmul (S : EtSh U) {u : U} (hu : IsClosed {u}) {W : U.Etale} (k : ℤ) (s :
  S.obj.obj (op W)) (w : W.left) (h : W.hom w = u) : evCl Ω S hu W (k • s) w h = k • evCl Ω S hu W
  s w h := map_zsmul ((closedPt Ω hu).toPresheafFiber W _ S.obj).hom k s

private lemma evCl_congr (S : EtSh U) {u : U} (hu : IsClosed {u}) {W : U.Etale} (s : S.obj.obj (op
  W)) {w₁ w₂ : W.left} (hw : w₁ = w₂) (h1 : W.hom w₁ = u) (h2 : W.hom w₂ = u) : evCl Ω S hu W s w₁
  h1 = evCl Ω S hu W s w₂ h2 := by subst hw; rfl

private lemma exists_vanish_pt (S : EtSh U) (hgen : Subsingleton ((sF (genPt U)).obj S)) {W :
  U.Etale} (s : S.obj.obj (op W)) (w : W.left) (h0 : ∀ (hu : IsClosed ({W.hom w} : Set U)),
  evCl Ω S hu W s w rfl = 0) :
    ∃ (Z : U.Etale) (g : Z ⟶ W) (z : Z.left), g.left z = w ∧ S.obj.map g.op s = 0 := by
  by_cases hne : W.hom w = genericPoint U
  · obtain ⟨φ, hφ⟩ := Scheme.pointSmallEtaleFiberObjToPreimage_surjective _
      (Scheme.GeometricPoint.ofPoint_hom_apply (genericPoint U) default) W ⟨w, hne⟩
    have _ : Subsingleton (((genPt U).presheafFiber (A := Ab.{u})).obj S.obj) := hgen
    obtain ⟨Z, f₁, ψ, hψ₁, heq⟩ := ((genPt U).toPresheafFiber_eq_iff' W φ s 0).mp
      (Subsingleton.elim _ _)
    exact ⟨Z, f₁, ψ.left (default : Spec (.of (gPt U).Ω)), (cA (fun k : Over.mk (gPt U).hom ⟶
      (Scheme.Etale.forget U).obj W ↦ k.left (default : Spec (.of (gPt U).Ω))) hψ₁).trans
      (cA Subtype.val hφ), by simpa using heq⟩
  · let u : U := W.hom w; have hu : IsClosed ({u} : Set U) := (clIff Ω (W := etMk (𝟙 U)) u).mpr hne
    have hw : IsClosed ({w} : Set W.left) := (clIff Ω w).mpr hne
    obtain ⟨Z, f₁, ψ, hψ₁, heq⟩ := ((closedPt Ω hu).toPresheafFiber_eq_iff' W
      (Over.homMk (cP Ω (U := U) hw) (closedPtSec_comp Ω (U := U) (hMk W.hom (comp_id W.hom) : W ⟶
      etMk (𝟙 U)) hw)) s 0).mp ((h0 hu).trans (map_zero ((closedPt Ω hu).toPresheafFiber W _
      S.obj).hom).symm)
    exact ⟨Z, f₁, ψ.left (closedPoint Ω), (cA (fun k : Over.mk (cP Ω (W := etMk (𝟙 U)) hu) ⟶
      (Scheme.Etale.forget U).obj W ↦ k.left (closedPoint Ω)) hψ₁).trans (closedPtSec_apply Ω hw _),
      by simpa using heq⟩

private lemma evCl_eq_zero_iff (S : EtSh U) (hgen : Subsingleton ((sF (genPt U)).obj S)) {W :
  U.Etale} (s : S.obj.obj (op W)) : (∀ (u : U) (hu : IsClosed {u}) (w : W.left) (h : W.hom w = u),
  evCl Ω S hu W s w h = 0) ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h _ hu _ _ ↦ h ▸ map_zero ((closedPt Ω hu).toPresheafFiber W _
    S.obj).hom⟩; choose Z g z hgz hgs using fun w : W.left ↦ exists_vanish_pt Ω S hgen s w fun hu ↦
    h (W.hom w) hu w rfl; refine (isShFgt S ((mSt (ofArrows Z g)).mpr fun w ↦ ⟨Z w, g w, z w,
    ofArrows_mk Z g w, hgz w⟩)).isSeparatedFor.ext fun _ _ hf ↦ ?_; obtain ⟨w, u, rfl⟩ :=
    (mem_ofArrows_iff Z g _).mp hf; change S.obj.map (u ≫ g w).op s = S.obj.map (u ≫ g w).op 0; rw
    [map_zero, op_comp, S.obj.map_comp, cAp, hgs w, map_zero]

private lemma finite_supp_evCl (S : EtSh U) (hgen : Subsingleton ((sF (genPt U)).obj S)) {W :
  U.Etale} [CompactSpace W.left] (s : S.obj.obj (op W)) : {w : W.left | ∃ hu : IsClosed {W.hom w},
  evCl Ω S hu W s w rfl ≠ 0}.Finite := by
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _; have _ :
    IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian (W.hom ≫ (U ↘ Spec (.of
    Ω))); have _ : IsNoetherian W.left := {}; let oEt (V : W.left.Opens) : U.Etale := etMk (V.ι ≫
    W.hom); let oHom (V : W.left.Opens) : oEt V ⟶ W := hMk V.ι rfl; let Vset : Set W.left := ⋃ (V :
    W.left.Opens) (_ : S.obj.map (oHom V).op s = 0), (V : Set W.left)
  have hKcl : ∀ w ∈ Vsetᶜ, IsClosed ({w} : Set W.left) := fun w hw ↦ by
    rw [clIff Ω]; intro hgenw; obtain ⟨Z, g, z, hgz, hgs⟩ := exists_vanish_pt Ω S hgen s w fun hu ↦
      False.elim (((clIff Ω (W := etMk (𝟙 U)) (W.hom w)).mp hu) hgenw)
    let V : W.left.Opens := ⟨Set.range g.left, g.left.isOpenMap.isOpen_range⟩
    let gl : Z.left ⟶ (V : Scheme.{u}) := lift V.ι g.left (by rw [Scheme.Opens.range_ι]; rfl)
    let g' : Z ⟶ oEt V := hMk gl ((assoc gl V.ι W.hom).symm.trans ((cA (· ≫ W.hom)
      (lift_fac ..)).trans (Over.w g.hom)))
    have hV0 : S.obj.map (oHom V).op s = 0 := (isShFgt S ((mSt (ofArrows (fun _ : Unit ↦ Z) (fun _ ↦
      g'))).mpr fun v ↦ let ⟨z', hz'⟩ := v.2; ⟨Z, g', z', ofArrows_mk _ _ (), Subtype.ext <|
      (cA (fun k : Z.left ⟶ W.left ↦ k z') (lift_fac V.ι g.left _)).trans hz'⟩)).isSeparatedFor.ext
      fun _ _ hf ↦ by
      obtain ⟨_, u, rfl⟩ := (mem_ofArrows_iff _ _ _).mp hf; change S.obj.map (u ≫ g').op (S.obj.map
        (oHom V).op s) = S.obj.map (u ≫ g').op 0; rw [map_zero, ← cAp, ← S.obj.map_comp, ← op_comp,
        assoc, show g' ≫ oHom V = g from oExt (lift_fac V.ι g.left _), op_comp, S.obj.map_comp, cAp,
        hgs, map_zero]
    exact hw (Set.mem_iUnion₂.mpr ⟨V, hV0, z, hgz⟩)
  refine (fin_closed_noeth (isOpen_iUnion fun V ↦ isOpen_iUnion fun _ ↦ V.isOpen).isClosed_compl
    hKcl).subset fun w ⟨hu, hne⟩ hwV ↦ ?_; obtain ⟨V, hV0, hwV'⟩ := Set.mem_iUnion₂.mp hwV; have h1
    := evCl_map Ω S hu (oHom V) s ⟨w, hwV'⟩ rfl; rw [hV0, show evCl Ω S hu (oEt V) 0 ⟨w, hwV'⟩ rfl =
    0 from map_zero _] at h1; exact hne h1.symm

private lemma exists_sec_single_pt (S : EtSh U) (hgen : Subsingleton ((sF (genPt U)).obj S)) {W :
  U.Etale} (w₀ : W.left) {u₀ : U} (hw₀u : W.hom w₀ = u₀) (hu₀ : IsClosed {u₀}) (g₀ : (sF (closedPt Ω
  hu₀)).obj S) : ∃ s : S.obj.obj (op W), evCl Ω S hu₀ W s w₀ hw₀u = g₀ ∧ ∀ (u : U) (hu : IsClosed
  {u}) (w : W.left) (hwu : W.hom w = u), w ≠ w₀ → evCl Ω S hu W s w hwu = 0 := by
  have _ : Smooth (U ↘ Spec (.of Ω)) := SmoothOfRelativeDimension.smooth 1 _; have hw₀ := clHom Ω
    hw₀u hu₀; obtain ⟨Z₀, φ₀, t₀, rfl⟩ := (closedPt Ω hu₀).toPresheafFiber_jointly_surjective (P :=
    S.obj) g₀; let Z₁ : U.Etale := etMk (pullback.snd Z₀.hom W.hom ≫ W.hom); let p₁ : Z₁ ⟶ Z₀ := hMk
    (pullback.fst Z₀.hom W.hom) pullback.condition; let f₁ : Z₁ ⟶ W := hMk (pullback.snd Z₀.hom
    W.hom) rfl; let ψ₁ : Spec (.of Ω) ⟶ Z₁.left := pullback.lift φ₀.left (cP Ω hw₀) ((Over.w
    φ₀).trans (cPtHom Ω hw₀u hu₀).symm); let z₁ : Z₁.left := ψ₁ (closedPoint Ω); have hf₁z : f₁.left
    z₁ = w₀ := (cA (fun k : Spec (.of Ω) ⟶ W.left ↦ k (closedPoint Ω)) (pullback.lift_snd _ _
    _)).trans (closedPtSec_apply Ω hw₀ _); obtain ⟨V, hVaff, hz₁V, -⟩ :=
    exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z₁); let Z : U.Etale := etMk
    (V.ι ≫ Z₁.hom); let jV : Z ⟶ Z₁ := hMk V.ι rfl; let f : Z ⟶ W := jV ≫ f₁; let t := S.obj.map (jV
    ≫ p₁).op t₀; let z₀ : Z.left := ⟨z₁, hz₁V⟩; have _ : IsAffine Z.left := hVaff; have _ :
    IsLocallyNoetherian Z.left := LocallyOfFiniteType.isLocallyNoetherian (Z.hom ≫ (U ↘ Spec (.of
    Ω))); have _ : IsNoetherian Z.left := {}; let K : Set Z.left := ({z : Z.left | ∃ hu : IsClosed
    {Z.hom z}, evCl Ω S hu Z t z rfl ≠ 0} ∪ f.left ⁻¹' {w₀}) \ {z₀}
  have hKcl : IsClosed K := by
    have hKf : K.Finite := ((finite_supp_evCl Ω S hgen t).union (fin_closed_noeth (hw₀.preimage
      f.left.continuous) fun z hz ↦ clHom Ω ((etHomApp f z).trans ((Set.mem_singleton_iff.mp
      hz).symm ▸ hw₀u)) hu₀)).sdiff
    rw [show K = ⋃ z ∈ hKf.toFinset, ({z} : Set Z.left) by ext z; simp [hKf.mem_toFinset]]
    exact Set.Finite.isClosed_biUnion hKf.toFinset.finite_toSet fun z hz ↦ by
      rcases (hKf.mem_toFinset.mp hz).1 with ⟨hu, _⟩ | hpre
      · exact clHom Ω rfl hu
      · exact clHom Ω ((etHomApp f z).trans (by rw [Set.mem_singleton_iff.mp hpre, hw₀u])) hu₀
  let Z'o : Z.left.Opens := ⟨Kᶜ, hKcl.isOpen_compl⟩; let Z' : U.Etale := etMk (Z'o.ι ≫ Z.hom); let
    ιZ' : Z' ⟶ Z := hMk Z'o.ι rfl; let f' : Z' ⟶ W := ιZ' ≫ f; let t' := S.obj.map ιZ'.op t; let Wo
    : W.left.Opens := ⟨{w₀}ᶜ, hw₀.isOpen_compl⟩; let W' : U.Etale := etMk (Wo.ι ≫ W.hom); let ιW' :
    W' ⟶ W := hMk Wo.ι rfl; let Ucov (b : Bool) : U.Etale := if b then Z' else W'; let fcov : ∀ b :
    Bool, Ucov b ⟶ W := fun b ↦ match b with | true => f' | false => ιW'; let R : Sieve W :=
    ofArrows Ucov fcov; have hz₀_mem : z₀ ∈ Z'o := fun h ↦ h.2 rfl; have hf'z : f'.left ⟨z₀,
    hz₀_mem⟩ = w₀ := hf₁z
  have hR : R ∈ U.smallEtaleTopology W := (mSt R).mpr fun w ↦ by
    by_cases hww : w = w₀
    · exact hww ▸ ⟨Z', f', ⟨z₀, hz₀_mem⟩, ofArrows_mk Ucov fcov true, hf'z⟩
    · exact ⟨W', ιW', ⟨w, hww⟩, ofArrows_mk Ucov fcov false, rfl⟩
  have ht'_supp (z : Z'.left) (hu : IsClosed {Z'.hom z}) (hzne : z.1 ≠ z₀) : evCl Ω S hu Z' t' z rfl
    = 0 := (by rw [evCl_map Ω S hu ιZ' t z rfl]; by_contra hne; exact z.2 ⟨Or.inl ⟨hu, hne⟩, hzne⟩)
  have hf'_pre (z : Z'.left) (hfw : f'.left z = w₀) : z.1 = z₀ :=
    (by by_contra hzne; exact z.2 ⟨Or.inr hfw, hzne⟩)
  let fam : Presieve.FamilyOfElements (S.obj ⋙ forget Ab.{u}) (R : Presieve W) := fun T g _ ↦ by
    classical exact if h : ∃ u : T ⟶ Z', u ≫ f' = g then S.obj.map h.choose.op t' else 0
  have hfamT {T : U.Etale} (u : T ⟶ Z') (g : T ⟶ W) (hg : u ≫ f' = g) (hR' : R g) : fam g hR' =
    S.obj.map u.op t' := by
    have hex : ∃ v : T ⟶ Z', v ≫ f' = g := ⟨u, hg⟩; simp only [fam, dite_eq_left hex]; set v :=
      hex.choose; refine sub_eq_zero.mp ((evCl_eq_zero_iff Ω S hgen _).mp fun u₁ hu₁ y hyu ↦ ?_);
      change evCl Ω S hu₁ T (S.obj.map v.op t' - S.obj.map u.op t') y hyu = 0; rw [evCl_sub,
      evCl_map Ω S hu₁ v t' y hyu, evCl_map Ω S hu₁ u t' y hyu]; have hfeq : f'.left (v.left y) =
      f'.left (u.left y) := ((Scheme.Hom.comp_apply ..).symm.trans (cA (fun k : T ⟶ W ↦ k.left y)
      (hex.choose_spec.trans hg.symm))).trans (Scheme.Hom.comp_apply ..)
    by_cases hvw : f'.left (v.left y) = w₀
    · rw [evCl_congr Ω S hu₁ t' (Subtype.ext ((hf'_pre _ hvw).trans (hf'_pre _ (hfeq.symm.trans
      hvw)).symm)) ((etHomApp v y).symm.trans hyu) ((etHomApp u y).symm.trans hyu), sub_self]
    · have h1' : (v.left y).1 ≠ z₀ := fun h ↦ hvw ((cA f'.left (Subtype.ext h)).trans hf'z); have
      h2' : (u.left y).1 ≠ z₀ := fun h ↦ hvw (hfeq.trans ((cA f'.left (Subtype.ext h)).trans hf'z));
      have hv_eq := (etHomApp v y).symm.trans hyu; have hu_eq := (etHomApp u y).symm.trans hyu
      rw [show evCl Ω S hu₁ Z' t' (v.left y) hv_eq = 0 by subst hv_eq; exact ht'_supp _ hu₁ h1',
        show evCl Ω S hu₁ Z' t' (u.left y) hu_eq = 0 by subst hu_eq; exact ht'_supp _ hu₁ h2',
        sub_self]
  have hfamF {T : U.Etale} (u : T ⟶ W') (g : T ⟶ W) (hg : u ≫ ιW' = g) (hR' : R g) :
      fam g hR' = 0 := by
    by_cases hex : ∃ v : T ⟶ Z', v ≫ f' = g
    · obtain ⟨v, hv⟩ := hex; rw [hfamT v g hv hR']; refine (evCl_eq_zero_iff Ω S hgen _).mp fun u₁
      hu₁ y hyu ↦ ?_; rw [evCl_map Ω S hu₁ v t' y hyu]; have hne : f'.left (v.left y) ≠ w₀ :=
      (((Scheme.Hom.comp_apply ..).symm.trans (cA (fun k : T ⟶ W ↦ k.left y) (hv.trans
      hg.symm))).trans (Scheme.Hom.comp_apply ..)) ▸ (u.left y).2; have hv_eq := (etHomApp v
      y).symm.trans hyu; subst hv_eq
      exact ht'_supp _ hu₁ fun h ↦ hne ((cA f'.left (Subtype.ext h)).trans hf'z)
    · simp [fam, hex]
  obtain ⟨s, hs, -⟩ := isShFgt S hR fam fun _ _ _ g₁ g₂ f₁' f₂' h₁' h₂' heq ↦ by
    have hpull {Z T : U.Etale} (g : Z ⟶ T) (h' : T ⟶ W) (hh' : R h') : S.obj.map g.op (fam h' hh') =
        fam (g ≫ h') (R.downward_closed hh' g) := by
      obtain ⟨b, u, rfl⟩ := (mem_ofArrows_iff Ucov fcov h').mp hh'
      cases b <;> dsimp only [Ucov, fcov] at u hh' ⊢
      · rw [hfamF u _ rfl hh', hfamF (g ≫ u) _ (assoc g u ιW') (R.downward_closed hh' g)]
        exact map_zero _
      · rw [hfamT u _ rfl hh', hfamT (g ≫ u) _ (assoc g u f') (R.downward_closed hh' g), op_comp,
        S.obj.map_comp, cAp]
    change S.obj.map g₁.op (fam f₁' h₁') = S.obj.map g₂.op (fam f₂' h₂')
    rw [hpull g₁ f₁' h₁', hpull g₂ f₂' h₂']
    exact (fun {a} (u v : a ⟶ W) (hu hv) (h : u = v) ↦ (by subst h; rfl : fam u hu = fam v hv))
      _ _ (R.downward_closed h₁' g₁) (R.downward_closed h₂' g₂) heq
  refine ⟨s, ?_, fun u hu w hwu hne ↦ ?_⟩
  · have hsf' : S.obj.map f'.op s = t' := (hs f' (ofArrows_mk Ucov fcov true)).trans (by
      simpa using hfamT (𝟙 Z') f' (id_comp f') (ofArrows_mk Ucov fcov true))
    have he1 := evCl_map Ω S hu₀ f' s ⟨z₀, hz₀_mem⟩ ((etHomApp f' ⟨z₀, hz₀_mem⟩).trans (hf'z.symm ▸
      hw₀u)); rw [hsf'] at he1; rw [evCl_congr Ω S hu₀ s hf'z.symm hw₀u ((cA W.hom hf'z).trans
      hw₀u), ← he1]
    have hpt_z0 : (ιZ' ≫ jV ≫ p₁).left ⟨z₀, hz₀_mem⟩ = φ₀.left (closedPoint Ω) := cA (fun k : Spec
      (.of Ω) ⟶ Z₀.left ↦ k (closedPoint Ω)) (pullback.lift_fst _ _ _)
    have hφ_sec : φ₀.left ≫ Z₀.hom ≫ (U ↘ Spec (.of Ω)) = 𝟙 (Spec (.of Ω)) := ((assoc φ₀.left Z₀.hom
      _).symm.trans (cA (· ≫ (U ↘ Spec (.of Ω))) (Over.w φ₀))).trans (closedPtSec_comp_over Ω hu₀);
      have hcl_z0 : IsClosed {(ιZ' ≫ jV ≫ p₁).left ⟨z₀, hz₀_mem⟩} := hpt_z0.symm ▸
      isClosed_singleton_of_section (f := Z₀.hom ≫ (U ↘ Spec (.of Ω))) hφ_sec
    rw [show t' = S.obj.map (ιZ' ≫ jV ≫ p₁).op t₀ by simp [t', t], evCl_map Ω S hu₀ (ιZ' ≫ jV ≫ p₁)
      t₀ ⟨z₀, hz₀_mem⟩ _]
    have hlift : cP Ω (W := Z₀) hcl_z0 = φ₀.left := by
      have _ : IsIso ((Z₀.hom ≫ (U ↘ Spec (.of Ω))).residueFieldMap (cP Ω (W := Z₀) hcl_z0
        (closedPoint Ω))) := (closedPtSec_apply Ω (W := Z₀) hcl_z0 _).symm ▸
        isIso_residueFieldMap_closed_etale Ω (W := Z₀) hcl_z0
      exact hom_ext_of_isIso_residueFieldMap (f := Z₀.hom ≫ (U ↘ Spec (.of Ω)))
        ((closedPtSec_comp_over Ω (W := Z₀) hcl_z0).trans hφ_sec.symm)
        ((closedPtSec_apply Ω hcl_z0 _).trans hpt_z0)
    exact cA (fun ψ : (closedPt Ω hu₀).fiber.obj Z₀ ↦ ((closedPt Ω hu₀).toPresheafFiber Z₀ ψ
      S.obj) t₀) (omExt hlift)
  · have hsw' : S.obj.map ιW'.op s = 0 := (hs ιW' (ofArrows_mk Ucov fcov false)).trans (hfamF (𝟙 W')
      ιW' (id_comp ιW') (ofArrows_mk Ucov fcov false)); have he1 := evCl_map Ω S hu ιW' s ⟨w, hne⟩
      hwu; rw [hsw'] at he1; exact he1.symm.trans (map_zero ((closedPt Ω hu).toPresheafFiber W' _
      S.obj).hom)

private lemma exists_sec_fin_supp (S : EtSh U) (hgen : Subsingleton ((sF (genPt U)).obj S)) {W :
  U.Etale} (val : ∀ (u : U) (hu : IsClosed {u}) (w : W.left) (_ : W.hom w = u), (sF (closedPt Ω
  hu)).obj S) (hfin : {w : W.left | ∃ hu : IsClosed ({W.hom w} : Set U), val (W.hom w) hu w rfl ≠
  0}.Finite) : ∃ s : S.obj.obj (op W), ∀ (u : U) (hu : IsClosed {u}) (w : W.left) (hwu : W.hom w =
  u), evCl Ω S hu W s w hwu = val u hu w hwu := by
  classical
  have hch (w₀ : W.left) (hw₀ : w₀ ∈ hfin.toFinset) : ∃ s : S.obj.obj (op W), ∀ (u : U) (hu :
      IsClosed {u}) (w : W.left) (hwu : W.hom w = u), evCl Ω S hu W s w hwu = if w = w₀ then val u
      hu w hwu else 0 := by
    obtain ⟨hu₀, -⟩ := hfin.mem_toFinset.mp hw₀; obtain ⟨s, hs1, hs2⟩ := exists_sec_single_pt Ω S
      hgen w₀ rfl hu₀ (val (W.hom w₀) hu₀ w₀ rfl)
    exact ⟨s, fun u hu w hwu ↦ if hww : w = w₀ then by subst hww; subst hwu; simpa using hs1 else by
      simpa [hww] using hs2 u hu w hwu hww⟩
  choose sw hsw using hch; refine ⟨∑ w₀ : hfin.toFinset, sw w₀.1 w₀.2, fun u hu w hwu ↦ ?_⟩
  rw [evCl_sum]; by_cases hw : w ∈ hfin.toFinset
  · rw [Finset.sum_eq_single ⟨w, hw⟩ (fun b _ hb ↦ by
      rw [hsw b.1 b.2 u hu w hwu, ite_eq_right_iff.mpr fun h ↦ (hb (Subtype.ext h.symm)).elim])
      (fun h ↦ False.elim (h (Finset.mem_univ _))), hsw w hw u hu w hwu]; simp only [↓reduceIte]
  · rw [Finset.sum_eq_zero fun b _ ↦ by
      rw [hsw b.1 b.2 u hu w hwu, ite_eq_right_iff.mpr fun h ↦ by subst h; exact (hw b.2).elim]]
    symm; by_contra hne; subst hwu; exact hw (hfin.mem_toFinset.mpr ⟨hu, hne⟩)

include Ω in
/-- Higher cohomology vanishing `H^{q+1}_ét(U, S) = 0` for sheaves with trivial generic stalk. -/
theorem subsingleton_H_succ_of_isZero_genericStalk [CompactSpace U] [QuasiSeparatedSpace U] (S :
  Sheaf U.smallEtaleTopology AddCommGrpCat.{u}) (hgen : Subsingleton (((Scheme.pointSmallEtale
  (TauCeti.AlgebraicGeometry.Scheme.GeometricPoint.ofPoint (genericPoint U)).hom).sheafFiber (A :=
  AddCommGrpCat.{u})).obj S)) (q : ℕ) : Subsingleton (S.H (q + 1)) := by
  let P (W : U.Etale) : Prop := CompactSpace W.left ∧ QuasiSeparatedSpace W.left; let Cov {W :
    U.Etale} {m : ℕ} (V : UL m → Over W) : Prop := (∀ a, P (V a).left) ∧ (⋃ a, Set.range (V
    a).hom.left = Set.univ)
  have hRef (W : U.Etale) (hW : P W) {R : Sieve W} (hR : R ∈ U.smallEtaleTopology W) : ∃ (m : ℕ) (V
    : UL m → Over W), Cov V ∧ (⋃ a, Set.range (V a).hom.left = Set.univ) ∧ ∀ a, R (V a).hom := by
    have _ : CompactSpace W.left := hW.1; obtain ⟨m, Z, f, hZf, hcov⟩ :=
      exists_fin_affine_etale_cover_of_mem_smallEtaleTopology hR
    have hcov' : ⋃ a : UL m, Set.range (Over.mk (f a.down)).hom.left = Set.univ := Set.ext fun x ↦
      iff_of_true (let ⟨_, ⟨i, rfl⟩, y, hy⟩ := (show x ∈ ⋃ i, Set.range (f i).left by
        rw [hcov]; trivial)
        Set.mem_iUnion.mpr ⟨ULift.up i, y, hy⟩) trivial
    exact ⟨m, fun a ↦ Over.mk (f a.down), ⟨fun a ↦ have _ : IsAffine (Over.mk (f a.down)).left.left
      := (hZf a.down).1; ⟨inferInstance, inferInstance⟩, hcov'⟩, hcov', fun a ↦ (hZf a.down).2.1⟩
  have hCech (W : U.Etale) (hW : P W) (m : ℕ) (V : UL m → Over W) (hV : Cov V) (n : ℕ) :
    ((cechComplexFunctor V).obj (S.over W).obj).ExactAt (n + 1) := by
    let K := (cechComplexFunctor V).obj (S.over W).obj; rw [HomologicalComplex.exactAt_iff' _ n (n +
      1) (n + 2) (by simp) (by simp), ShortComplex.ab_exact_iff]; intro c hc
    have hpick (w : W.left) : ∃ (a : UL m) (v : (V a).left.left), (V a).hom.left v = w := by
      obtain ⟨_, ⟨a, rfl⟩, v, hv⟩ := show w ∈ ⋃ a, Set.range (V a).hom.left by rw [hV.2]; trivial
      exact ⟨a, v, hv⟩
    choose iw vw hvw using hpick; let Q {r : ℕ} (a : Fin (r + 1) → UL m) : Over W := ∏ᶜ fun j ↦ V (a
      j); let F_ (r : ℕ) (a : Fin (r + 1) → UL m) : Ab.{u} := S.obj.obj (op (Q a).left); let fc {r :
      ℕ} (a : Fin (r + 2) → UL m) (j : Fin (r + 2)) : Q a ⟶ Q (a ∘ j.succAbove) := Pi.lift fun x ↦
      Pi.π (fun i ↦ V (a i)) (j.succAbove x); let ca {r : ℕ} (a : Fin (r + 1) → UL m) (y : (Q
      a).left.left) : Fin (r + 2) → UL m := Fin.cons (iw ((Q a).hom.left y)) a; let fA {w : W.left}
      (hw : IsClosed {w}) : Over W ⥤ Type u := (overEtaleEquiv W).functor ⋙ (Scheme.pointSmallEtale
      (closedPtSec Ω hw)).fiber; have _ {w : W.left} (hw : IsClosed {w}) : PreservesFiniteLimits (fA
      hw) := comp_preservesFiniteLimits _ _; let pF {r : ℕ} {w : W.left} (hw : IsClosed {w}) (a :
      Fin (r + 1) → UL m) : (fA hw).obj (Q a) ≃ ∀ j, (fA hw).obj (V (a j)) := (PreservesProduct.iso
      (fA hw) fun j ↦ V (a j)).toEquiv.trans (Types.productIso _).toEquiv
    have hpFA {r : ℕ} {w : W.left} (hw : IsClosed {w}) (a : Fin (r + 1) → UL m) (φ : (fA hw).obj (Q
      a)) (j) : pF hw a φ j = (fA hw).map (Pi.π (fun i ↦ V (a i)) j) φ := by
      change (Types.productIso _).hom ((PreservesProduct.iso (fA hw) _).hom φ) j = _; rw
        [PreservesProduct.iso_hom]; exact (cH (limit.isoLimitCone_hom_π (Types.productLimitCone fun
        i ↦ (fA hw).obj (V (a i))) ⟨j⟩) ((piComparison (fA hw) fun i ↦ V (a i)) φ)).trans (cH
        (piComparison_comp_π (fA hw) (fun i ↦ V (a i)) j) φ)
    have hpFF {r : ℕ} {w : W.left} (hw : IsClosed {w}) (a : Fin (r + 2) → UL m) (j) (φ : (fA hw).obj
      (Q a)) : pF hw (a ∘ j.succAbove) ((fA hw).map (fc a j) φ) = fun k ↦ pF hw a φ (j.succAbove k)
      := funext fun k ↦ by
        rw [hpFA, hpFA]; change ((fA hw).map (fc a j) ≫ (fA hw).map (Pi.π _ k)) φ = _
        rw [← Functor.map_comp]; exact cA (fun m ↦ (fA hw).map m φ) (limit.lift_π (Fan.mk (Q a)
          fun x ↦ Pi.π (fun i ↦ V (a i)) (j.succAbove x)) ⟨k⟩)
    have hpS {w₁ w₂ : W.left} (e : w₁ = w₂) (h1 : IsClosed {w₁}) (h2 : IsClosed {w₂}) :
      cP Ω h1 = cP Ω h2 := by subst e; rfl
    let lS {r : ℕ} (a : Fin (r + 1) → UL m) {y : (Q a).left.left} (hy : IsClosed {y}) {w : W.left}
      (hw : IsClosed {w}) (hyw : (Q a).hom.left y = w) : (fA hw).obj (Q (Fin.cons (iw w) a)) :=
      have hvw_cl : IsClosed {vw w} := by rw [clIff Ω] at hw ⊢; rwa [etHomApp (V (iw w)).hom, hvw]
      (pF hw (Fin.cons (iw w) a)).symm <| Fin.cases (Over.homMk (cP Ω (U := U) hvw_cl)
        ((closedPtSec_comp Ω (U := U) (V (iw w)).hom hvw_cl).trans (hpS (hvw w) _ hw)))
        (pF hw a (Over.homMk (cP Ω (U := U) hy) ((closedPtSec_comp Ω (U := U) (Q a).hom hy).trans
          (hpS hyw _ hw))))
    let lP {r : ℕ} (a : Fin (r + 1) → UL m) {y : (Q a).left.left} (hy : IsClosed {y}) : (Q (ca a
      y)).left.left := (lS a hy (isClosed_map_etale Ω (Q a).hom hy) rfl).left (closedPoint Ω)
    have hlPe {r : ℕ} (a : Fin (r + 1) → UL m) {y : (Q a).left.left} (hy : IsClosed {y}) {w :
      W.left} (hw : IsClosed {w}) (hyw : (Q a).hom.left y = w) : (lS a hy hw hyw).left (closedPoint
      Ω) = cast (cA (fun x ↦ ↥(Q (Fin.cons (iw x) a)).left.left) hyw) (lP a hy) := by subst hyw; rfl
    have hf0 {r : ℕ} (a : Fin (r + 1) → UL m) {y : (Q a).left.left} (hy : IsClosed {y}) : (fc (ca a
      y) 0).left.left (lP a hy) = y := by
      let w := (Q a).hom.left y; have hw := isClosed_map_etale Ω (Q a).hom hy
      have hsec : (fA hw).map (fc (Fin.cons (iw w) a) 0) (lS a hy hw rfl) = Over.homMk (cP Ω hy)
        (closedPtSec_comp Ω (Q a).hom hy) := (pF hw a).injective <| by
        change pF hw (Fin.cons (iw w) a ∘ (0 : Fin (r + 2)).succAbove) ((fA hw).map (fc (Fin.cons
          (iw w) a) 0) (lS a hy hw rfl)) = _; rw [hpFF, Equiv.apply_symm_apply]; funext k; rfl
      exact (cA (fun k : (fA hw).obj (Q a) ↦ k.left (closedPoint Ω)) hsec).trans (closedPtSec_apply
        Ω hy _)
    have hfS {r : ℕ} (a : Fin (r + 2) → UL m) (j : Fin (r + 2)) {y : (Q a).left.left} (hy : IsClosed
        {y}) : have hfy := isClosed_map_etale Ω (fc a j).left hy
        have hweq : (Q (a ∘ j.succAbove)).hom.left ((fc a j).left.left y) = (Q a).hom.left y :=
          (Scheme.Hom.comp_apply ..).symm.trans (cA (fun k : (Q a).left.left ⟶ W.left ↦ k y)
          (cA (·.left) (Over.w (fc a j))))
        have hcc : ca (a ∘ j.succAbove) ((fc a j).left.left y) = ca a y ∘ j.succ.succAbove :=
          funext fun i ↦ Fin.cases (by simp [ca, hweq]) (fun k ↦ by simp [ca,
          Fin.succ_succAbove_succ]) i
        (fc (ca a y) j.succ).left.left (lP a hy) = cast (cA (fun f ↦ ↥(Q f).left.left) hcc) (lP (a ∘
          j.succAbove) hfy) := by
      intro hfy hweq hcc; let w := (Q a).hom.left y; have hw := isClosed_map_etale Ω (Q a).hom hy;
        have hcc0 : Fin.cons (iw w) (a ∘ j.succAbove) = Fin.cons (iw w) a ∘ j.succ.succAbove :=
        funext fun i ↦ Fin.cases (by simp) (fun k ↦ by simp [Fin.succ_succAbove_succ]) i
      have hsec : (fA hw).map (fc (Fin.cons (iw w) a) j.succ) (lS a hy hw rfl) = (fA hw).map
        (eqToHom (cA Q hcc0)) (lS (a ∘ j.succAbove) hfy hw hweq) := by
        apply (pF hw _).injective; rw [hpFF, Equiv.apply_symm_apply]; have heq_f : ∀ {f₁ f₂ : Fin (r
          + 2) → UL m} (he : f₁ = f₂) (φ : (fA hw).obj (Q f₁)) (k), pF hw f₂ ((fA hw).map (eqToHom
          (cA Q he)) φ) k = cast (cA (fun x ↦ (fA hw).obj (V x)) (congrFun he k)) (pF hw f₁ φ k) :=
          (by rintro _ _ rfl _ _; simp)
        have hfc : ∀ {g : Fin (r + 3) → UL m} {t₁ t₂ : Fin (r + 3)} (_ : t₁ = t₂) (f : ∀ x, (fA
          hw).obj (V (g x))) {a' : UL m} (h : a' = g t₁) (p : (fA hw).obj (V a')), (∀ h' : a' = g
          t₂, p = cast (cA (fun x ↦ (fA hw).obj (V x)) h'.symm) (f t₂)) → f t₁ = cast (cA (fun x ↦
          (fA hw).obj (V x)) h) p := (by rintro _ _ _ rfl _ _ rfl _ hp; exact (hp rfl).symm)
        funext i; rw [heq_f hcc0]
        refine Fin.cases (hfc (Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)) _ (congrFun hcc0 0)
          _ fun _ ↦ by rw [Equiv.apply_symm_apply]; rfl) (fun k ↦ hfc (Fin.succ_succAbove_succ j k)
          _ (congrFun hcc0 k.succ) _ fun _ ↦ by
            rw [Equiv.apply_symm_apply]
            exact (cA (fun ψ ↦ pF hw (a ∘ j.succAbove) ψ k) (omExt (closedPtSec_comp Ω (U := U)
              (fc a j).left hy).symm)).trans (congrFun (hpFF hw a j (Over.homMk (cP Ω (U := U) hy)
              (closedPtSec_comp Ω (U := U) (Q a).hom hy))) k)) i
      exact ((cA (fun k : (fA hw).obj _ ↦ k.left (closedPoint Ω)) hsec).trans <|
        ((by rintro _ _ rfl _; rw [eqToHom_refl, CategoryTheory.Functor.map_id]; rfl : ∀ {f₁ f₂ :
            Fin (r + 2) → UL m} (he : f₁ = f₂) (φ : (fA hw).obj (Q f₁)), ((fA hw).map (eqToHom (cA
            Q he)) φ).left (closedPoint Ω) = cast (cA (fun f ↦ ↥(Q f).left.left) he) (φ.left
            (closedPoint Ω))) hcc0 _).trans (cA (cast _) (hlPe (a ∘ j.succAbove) hfy hw
            hweq))).trans (cast_cast ..)
    have hlH {r : ℕ} (a : Fin (r + 1) → UL m) {y : (Q a).left.left} (hy : IsClosed {y}) : (Q (ca a
      y)).left.hom (lP a hy) = (Q a).left.hom y := (etHomApp (fc _ 0).left (lP a hy)).trans (cA (Q
      a).left.hom (hf0 a hy)); let uZ (G : Ab.{u}) := AddCommGrpCat.uliftZMultiplesAddEquiv G; let
      pi_mk {J : Type u} (G : J → Ab.{u}) [HasLimit (Discrete.functor G)] (f : ∀ j, G j) : (∏ᶜ G :
      Ab.{u}) := Pi.lift (fun j ↦ (uZ (G j)).symm (f j)) ⟨1⟩; let cAt (a : Fin (n + 2) → UL m) : F_
      (n + 1) a := Pi.π (F_ (n + 1)) a c
    have hb_ex (a : Fin (n + 1) → UL m) : ∃ ba : F_ n a, ∀ (u : U) (hu : IsClosed {u}) (y : (Q
      a).left.left) (hyu : (Q a).left.hom y = u), evCl Ω S hu (Q a).left ba y hyu = evCl Ω S hu (Q
      (ca a y)).left (cAt (ca a y)) (lP a (clHom Ω hyu hu)) ((hlH a _).trans hyu) :=
      exists_sec_fin_supp Ω S hgen (W := (Q a).left) _ <|
        (Set.finite_iUnion fun k : UL m ↦ have _ : CompactSpace (Q (Fin.cons k a)).left.left :=
          (have _ := hW.2; qcqs_pi_over V hV.1 (n + 1) _).1
          (finite_supp_evCl Ω S hgen (cAt (Fin.cons k a))).image (fc (Fin.cons k a) 0).left.left
        ).subset fun y ⟨hu, hne⟩ ↦ by
          have hy := clHom Ω rfl hu; have h1 := hlH a hy
          refine Set.mem_iUnion.mpr ⟨iw ((Q a).hom.left y), lP a hy, ⟨h1 ▸ hu, fun heq ↦ hne ?_⟩,
            hf0 a hy⟩
          exact (fun {u₁ u₂ : U} (he : u₁ = u₂) (h1 : IsClosed {u₁}) (h2 : IsClosed {u₂})
            {W : U.Etale} (s) (w : W.left) (p1 : W.hom w = u₁) (p2 : W.hom w = u₂)
            (h : evCl Ω S h1 W s w p1 = 0) ↦ (by subst he; exact h : evCl Ω S h2 W s w p2 = 0))
            h1 _ hu _ _ rfl h1 heq
    choose b hb using hb_ex; let bObj : K.X n := pi_mk (F_ n) b
    have hsum_app {G H : Ab.{u}} {ι : Type} (s : Finset ι) (f : ι → (G ⟶ H)) (x : G) : (∑ i ∈ s, f
      i) x = ∑ i ∈ s, f i x := Finset.cons_induction (by simp) (fun i t _ ih ↦ by
        rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl) s
    have hpi (a : Fin (n + 1) → UL m) : Pi.π (F_ n) a bObj = b a := by
      dsimp only [bObj, pi_mk]; rw [← cAp, limit.lift_π]; exact (uZ (F_ n a)).apply_symm_apply (b a)
    refine ⟨bObj, (uZ (K.X (n + 1))).symm.injective <| Pi.hom_ext _ _ fun a ↦ (uZ _).injective <| by
      change Pi.π (F_ (n + 1)) a (uZ (K.X (n + 1)) ((uZ (K.X (n + 1))).symm (K.d n (n + 1) bObj))) =
        Pi.π (F_ (n + 1)) a (uZ (K.X (n + 1)) ((uZ (K.X (n + 1))).symm c))
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      refine sub_eq_zero.mp ((evCl_eq_zero_iff Ω S hgen _).mp fun u hu y hyu ↦ ?_)
      have hy := clHom Ω hyu hu; let a' := ca a y
      have hd_b : Pi.π (F_ (n + 1)) a (K.d n (n + 1) bObj) = ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
        S.obj.map (fc a j).left.op (b (a ∘ j.succAbove)) := (cH (cechComplexFunctor_obj_d_comp_π V
        (S.over W).obj n a) bObj).trans <| (hsum_app Finset.univ _ bObj).trans <| Finset.sum_congr
        rfl fun j _ ↦ by
          change (-1 : ℤ) ^ (j : ℕ) • S.obj.map (fc a j).left.op (Pi.π (F_ n) _ bObj) = _; rw [hpi]
      have hd_c : Pi.π (F_ (n + 2)) a' (K.d (n + 1) (n + 2) c) = ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j :
        ℕ) • S.obj.map (fc a' j).left.op (cAt (a' ∘ j.succAbove)) := (cH
        (cechComplexFunctor_obj_d_comp_π V (S.over W).obj (n + 1) a') c).trans ((hsum_app
        Finset.univ _ c).trans (Finset.sum_congr rfl fun _ _ ↦ rfl))
      have hc0 : evCl Ω S hu (Q a').left (Pi.π (F_ (n + 2)) a' (K.d (n + 1) (n + 2) c)) (lP a hy)
        ((hlH a hy).trans hyu) = 0 := (by rw [show K.d (n + 1) (n + 2) c = 0 from hc]; exact (cA
          (fun s ↦ evCl Ω S hu _ s _ _) (map_zero (Pi.π (F_ (n + 2)) a').hom)).trans (map_zero _))
      rw [hd_c, evCl_sum, Fin.sum_univ_succ] at hc0; change evCl Ω S hu (Q a).left (Pi.π (F_ (n +
        1)) a (K.d n (n + 1) bObj) - cAt a) y hyu = 0; rw [evCl_sub, hd_b, evCl_sum]; have htr {f₁
        f₂ : Fin (n + 2) → UL m} (he : f₁ = f₂) (p₁ : (Q f₁).left.left) (p₂ : (Q f₂).left.left) (hp
        : p₂ = cast (cA (fun f ↦ ↥(Q f).left.left) he) p₁) (h1 h2) : evCl Ω S hu (Q f₁).left (cAt
        f₁) p₁ h1 = evCl Ω S hu (Q f₂).left (cAt f₂) p₂ h2 := (by subst he; subst hp; rfl)
      have h0term : evCl Ω S hu (Q a').left ((-1 : ℤ) ^ ((0 : Fin (n + 3)) : ℕ) • S.obj.map
        (fc a' 0).left.op (cAt (a' ∘ (0 : Fin (n + 3)).succAbove))) (lP a hy) ((hlH a hy).trans hyu)
        = evCl Ω S hu (Q a).left (cAt a) y hyu := by
        rw [Fin.val_zero, pow_zero, one_zsmul, evCl_map]
        exact htr (funext fun _ ↦ rfl) _ y (hf0 a hy).symm _ hyu
      have hjterm (j : Fin (n + 2)) : evCl Ω S hu (Q a).left ((-1 : ℤ) ^ (j : ℕ) • S.obj.map (fc a
        j).left.op (b (a ∘ j.succAbove))) y hyu = - evCl Ω S hu (Q a').left ((-1 : ℤ) ^ (j.succ : ℕ)
        • S.obj.map (fc a' j.succ).left.op (cAt (a' ∘ j.succ.succAbove))) (lP a hy) ((hlH a
        hy).trans hyu) := by
        rw [evCl_zsmul, evCl_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_zsmul, neg_neg,
          evCl_map, evCl_map, hb (a ∘ j.succAbove)]; congr 1
        refine htr (funext fun i ↦ Fin.cases ?_ (fun k ↦ by
          simp [ca, Fin.succ_succAbove_succ]; rfl) i) _ _ (hfS a j hy) _ _
        simp [ca, (Scheme.Hom.comp_apply _ (Q (a ∘ j.succAbove)).hom.left y).symm.trans
          (cA (fun k : (Q a).left.left ⟶ W.left ↦ k y) (cA (·.left) (Over.w (fc a j))))]; rfl
      simp_rw [hjterm, Finset.sum_neg_distrib]; rw [h0term] at hc0
      exact sub_eq_zero.mpr (eq_neg_of_add_eq_zero_left hc0).symm⟩
  have _ := subsingleton_H'_of_cech_exact P Cov hRef (fun _ hW _ V hV k a ↦ have _ := hW.2;
    qcqs_pi_over V hV.1 k a) S hCech q (etMk (𝟙 U)) ⟨‹CompactSpace U›, ‹QuasiSeparatedSpace U›⟩
  exact (Sheaf.cohomologyPresheafObjIsoH S (q + 1) (Scheme.Etale.mkIdTerminal
    U)).addCommGroupIsoToAddEquiv.symm.subsingleton

private lemma pbProj_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) {Z W : Y.Etale} (g : Z ⟶ W) (s :
  Γ(W.left, ⊤)) : (f.smallEtaleBaseChange.map g).left.appTop ((pbProj f W).appTop s) = (pbProj f
  Z).appTop (g.left.appTop s) := by
  have he : (f.smallEtaleBaseChange.map g).left ≫ pbProj f W = pbProj f Z ≫ g.left :=
    (assoc ..).symm.trans <| (cA (· ≫ pullback.fst W.hom f) (cA (·.left)
    (f.smallEtaleBaseChangeCompForgetIso.hom.naturality g))).trans <| (assoc ..).trans <| (cA (_ ≫
    ·) (pullback.lift_fst ..)).trans (assoc ..).symm
  have h := cA (fun m : (f.smallEtaleBaseChange.obj Z).left ⟶ W.left ↦ m.appTop s) he
  rwa [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, rC, rC] at h

private lemma genPullbackEquiv {W : U.Etale} {U₀ : U.Opens} [Nonempty U₀] (hU₀ : IsAffineOpen U₀)
  (hηU₀ : genericPoint U ∈ U₀) {W₀ : W.left.Opens} (hW₀ : IsAffineOpen W₀)
  (hW₀U₀ : W₀ ≤ W.hom ⁻¹ᵁ U₀) :
    let _ : Algebra Γ(U, U₀) Γ(W.left, W₀) := (W.hom.appLE U₀ W₀ hW₀U₀).hom.toAlgebra
    let _ : Algebra Γ(U, U₀) U.functionField := (U.germToFunctionField U₀).hom.toAlgebra
    ∃ φT : Γ(((genericPointHom U).smallEtaleBaseChange.obj (etMk (W₀.ι ≫ W.hom))).left, ⊤) ≃+*
      Γ(W.left, W₀) ⊗[Γ(U, U₀)] U.functionField, ∀ a : Γ(W.left, W₀), φT ((pbProj (genericPointHom
      U) (etMk (W₀.ι ≫ W.hom))).appTop (W₀.topIso.inv a)) =
      a ⊗ₜ[Γ(U, U₀)] (1 : U.functionField) := by
  let j := genericPointHom U; let K := U.functionField; let R := Γ(U, U₀); let A := Γ(W.left, W₀);
    let f₀ : (W₀ : Scheme.{u}) ⟶ (U₀ : Scheme.{u}) := W.hom.resLE U₀ W₀ hW₀U₀; let W₀e : U.Etale :=
    etMk (W₀.ι ≫ W.hom); let V₀ := j.smallEtaleBaseChange.obj W₀e; have hf₀_ι : f₀ ≫ U₀.ι = W₀e.hom
    := W.hom.resLE_comp_ι hW₀U₀; let eV₀ := genPbIso hηU₀ (W := W₀e) f₀ hf₀_ι; let j₀ := genPtLift
    hηU₀; let fR : CommRingCat.of R ⟶ CommRingCat.of A := W.hom.appLE U₀ W₀ hW₀U₀; let jR :
    CommRingCat.of R ⟶ K := U.germToFunctionField U₀
  have hf₀_spec : hW₀.isoSpec.inv ≫ f₀ ≫ hU₀.isoSpec.hom = Spec.map fR := by
    rw [← cancel_mono hU₀.fromSpec, assoc, assoc, hU₀.isoSpec_hom, hU₀.toSpecΓ_fromSpec,
      IsAffineOpen.SpecMap_appLE_fromSpec W.hom hU₀ hW₀ hW₀U₀, IsAffineOpen.fromSpec, assoc]
    exact cA (hW₀.isoSpec.inv ≫ ·) hf₀_ι
  have hj₀_spec : j₀ ≫ hU₀.isoSpec.hom = Spec.map jR := by
    have h1 : U₀.fromSpecStalkOfMem (genericPoint U) hηU₀ = j₀ :=
      (cancel_mono U₀.ι).mp ((U₀.fromSpecStalkOfMem_ι _ hηU₀).trans (lift_fac ..).symm)
    rw [← h1]; exact U₀.fromSpecStalkOfMem_toSpecΓ (genericPoint U) hηU₀
  let _ : Algebra R A := fR.hom.toAlgebra; let _ : Algebra R K := jR.hom.toAlgebra; let ePB :
    pullback f₀ j₀ ≅ pullback (Spec.map fR) (Spec.map jR) := asIso (pullback.map f₀ j₀ (Spec.map fR)
    (Spec.map jR) hW₀.isoSpec.hom (𝟙 _) hU₀.isoSpec.hom (by rw [← hf₀_spec]; simp)
    (by simpa using hj₀_spec)); let AK := A ⊗[R] K; let eT : V₀.left ≅ Spec (.of AK) := eV₀.1 ≪≫ ePB
    ≪≫ pullbackSpecIso R A K; refine ⟨(Scheme.Γ.mapIso eT.symm.op ≪≫ Scheme.ΓSpecIso (.of
    AK)).commRingCatIsoToRingEquiv, fun a ↦ ?_⟩; let incL : A →+* AK :=
    Algebra.TensorProduct.includeLeftRingHom
  have hePB : ePB.inv ≫ pullback.fst f₀ j₀ = pullback.fst (Spec.map fR) (Spec.map jR) ≫
      hW₀.isoSpec.inv := by
    rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv]; exact (pullback.lift_fst ..).symm
  have hcomp : eT.inv ≫ pbProj j W₀e = Spec.map (crH incL) ≫ hW₀.isoSpec.inv := ((assoc _ _ _).trans
    (assoc _ _ _)).trans <| (cA ((pullbackSpecIso R A K).inv ≫ ePB.inv ≫ ·) eV₀.2).trans <| (cA
    ((pullbackSpecIso R A K).inv ≫ ·) hePB).trans <| pullbackSpecIso_inv_fst_assoc R A K
    hW₀.isoSpec.inv
  have hw1 : hW₀.isoSpec.inv.appTop (W₀.topIso.inv a) = (Scheme.ΓSpecIso A).inv a := by
    have h5 := cA (fun m : Γ(Spec A, ⊤) ⟶ Γ(W₀.toScheme, ⊤) ↦ m (hW₀.isoSpec.inv.appTop
      (W₀.topIso.inv a))) (Scheme.Opens.toSpecΓ_appTop W₀); rw [rC] at h5
    have h6 : (Scheme.ΓSpecIso A).hom (hW₀.isoSpec.inv.appTop (W₀.topIso.inv a)) = a :=
      W₀.topIso.symm.commRingCatIsoToRingEquiv.injective <| h5.symm.trans <| by
        have := cA (fun k ↦ k.appTop (W₀.topIso.inv a)) hW₀.isoSpec.hom_inv_id
        rwa [Scheme.Hom.comp_appTop, rC, Scheme.Hom.id_appTop, IsAffineOpen.isoSpec_hom] at this
    exact (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.injective (h6.trans (cH (Scheme.ΓSpecIso
      A).inv_hom_id a).symm)
  have h1 := cA (fun m : Spec (.of AK) ⟶ W₀.toScheme ↦ (Scheme.ΓSpecIso (.of AK)).hom (m.appTop
    (W₀.topIso.inv a))) hcomp; rw [Scheme.Hom.comp_appTop, rC, hw1] at h1
  have h2 := cH (Scheme.ΓSpecIso_inv_naturality (crH incL : A ⟶ .of AK)) a; rw [rC, rC] at h2
  exact h1.trans (by rw [← h2, ← rC, Iso.inv_hom_id]; rfl)

private lemma mono_gmPush_gen : Mono (smallEtaleGmPushHom (genericPointHom U)) := by
  let j := genericPointHom U; let α := smallEtaleGmPushHom j; let K := U.functionField
  have hApp (W : U.Etaleᵒᵖ) : Mono (α.hom.app W) := by
    rw [AddCommGrpCat.mono_iff_injective]; intro a b hab; let X : Scheme.{u} := W.unop.left; let fW
      : X ⟶ U := W.unop.hom; have _ : Etale fW := W.unop.prop; have htop : (pbProj j W.unop).appTop
      (Additive.toMul a).val = (pbProj j W.unop).appTop (Additive.toMul b).val := cA (fun z :
      Additive Γ((j.smallEtaleBaseChange.obj W.unop).left, ⊤)ˣ ↦ (Additive.toMul z).val) hab; refine
      Additive.toMul.injective (Units.ext (TopCat.Presheaf.section_ext X.sheaf ⊤ _ _ fun x _ ↦ ?_));
      obtain ⟨U₀, hU₀, hxu, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top
      (fW x)); have hηU₀ := genMem ⟨fW x, hxu⟩; obtain ⟨W₀, hW₀, hxW₀, hW₀U₀⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ fW ⁻¹ᵁ U₀ from hxu); let R := Γ(U, U₀); let A :=
      Γ(X, W₀); have _ : Nonempty U₀ := ⟨⟨genericPoint U, hηU₀⟩⟩; have _ : IsDomain R :=
      IsIntegral.component_integral U₀; let _ : Algebra R A := (fW.appLE U₀ W₀ hW₀U₀).hom.toAlgebra;
      let _ : Algebra R K := (U.germToFunctionField U₀).hom.toAlgebra; have _ : IsFractionRing R K
      := functionField_isFractionRing_of_isAffineOpen U U₀ hU₀; have _ : Module.Flat R A :=
      fW.flat_appLE hU₀ hW₀ hW₀U₀; let W₀e : U.Etale := etMk (W₀.ι ≫ fW); let ιW₀ : W₀e ⟶ W.unop :=
      hMk W₀.ι rfl; obtain ⟨φT, hφT⟩ := genPullbackEquiv hU₀ hηU₀ hW₀ hW₀U₀; let res (s : Γ(X, ⊤)) :
      A := X.presheaf.map (homOfLE le_top : W₀ ⟶ ⊤).op s
    have hrt (s : Γ(X, ⊤)) : W₀.topIso.inv (res s) = W₀.ι.appTop s :=
      ((rC ..).symm.trans (cH (Functor.map_comp ..).symm s))
    have hnat (s : Γ(X, ⊤)) : (j.smallEtaleBaseChange.map ιW₀).left.appTop ((pbProj j W.unop).appTop
      s) = (pbProj j W₀e).appTop (W₀.topIso.inv (res s)) := (pbProj_appTop j ιW₀ s).trans (cA
      (pbProj j W₀e).appTop (hrt s).symm); have hreseq : res (Additive.toMul a).val = res
      (Additive.toMul b).val := Algebra.TensorProduct.includeLeft_injective (S := R)
      (IsFractionRing.injective R K) <| (hφT _).symm.trans ((cA φT ((hnat _).symm.trans ((cA _
      htop).trans (hnat _)))).trans (hφT _)); have hg (s : Γ(X, ⊤)) : X.sheaf.presheaf.germ ⊤ x
      trivial s = X.presheaf.germ W₀ x hxW₀ (res s) := (cH (X.presheaf.germ_res' (homOfLE le_top :
      W₀ ⟶ ⊤).op x hxW₀) s).symm; exact (hg _).trans ((cA _ hreseq).trans (hg _).symm)
  exact ⟨fun {Z} f g hfg ↦ Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ have _ := hApp W;
    (cancel_mono (α.hom.app W)).mp (cA (fun k : Z ⟶ _ ↦ k.hom.app W) hfg)))⟩

private lemma exists_denom_unit_tensor {R A K : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [Algebra R K] [IsFractionRing R K] (u : (A ⊗[R] K)ˣ) : ∃ (a b : A) (r₁ r₂ r₃ :
  nonZeroDivisors R), u.1 * (algebraMap R A r₁.1 ⊗ₜ[R] (1 : K)) = a ⊗ₜ[R] 1 ∧ algebraMap R A r₃.1 *
  (a * b - algebraMap R A (r₁.1 * r₂.1)) = 0 := by
  let inc : A →ₗ[R] K ⊗[R] A := TensorProduct.mk R K A 1; let eC := TensorProduct.comm R A K
  have hsm (r : R) (x : A ⊗[R] K) : eC.symm (r • eC x) = x * (algebraMap R A r ⊗ₜ[R] (1 : K)) := by
    rw [map_smul, LinearEquiv.symm_apply_apply]; exact TensorProduct.inductionOn (motive := fun x ↦
      r • x = x * (algebraMap R A r ⊗ₜ[R] (1 : K))) x (fun a k ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm a, ← Algebra.smul_def,
        TensorProduct.smul_tmul']) fun _ _ hx hy ↦ by rw [smul_add, add_mul, hx, hy]
  obtain ⟨⟨a, r₁⟩, ha'⟩ := IsLocalizedModule.surj (nonZeroDivisors R) inc (eC u.1)
  obtain ⟨⟨b, r₂⟩, hb'⟩ := IsLocalizedModule.surj (nonZeroDivisors R) inc (eC u.inv)
  have ha : u.1 * (algebraMap R A r₁.1 ⊗ₜ[R] (1 : K)) = a ⊗ₜ[R] 1 := (hsm ..).symm.trans (cA _ ha')
  have hb : u.inv * (algebraMap R A r₂.1 ⊗ₜ[R] 1) = b ⊗ₜ[R] 1 := (hsm ..).symm.trans (cA _ hb')
  have hab0 : inc (a * b - algebraMap R A (r₁.1 * r₂.1)) = 0 := eC.symm.injective <| by
    rw [map_zero]; change (a * b - algebraMap R A (r₁.1 * r₂.1)) ⊗ₜ[R] (1 : K) = 0
    rw [TensorProduct.sub_tmul, sub_eq_zero, map_mul, show (1 : K) = 1 * 1 from (mul_one _).symm, ←
      Algebra.TensorProduct.tmul_mul_tmul, ← Algebra.TensorProduct.tmul_mul_tmul, ← ha, ← hb,
      mul_mul_mul_comm, u.val_inv, one_mul]
  obtain ⟨r₃, hr₃⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors R) inc).mp (hab0.trans
    (map_zero _).symm); exact ⟨a, b, r₁, r₂, r₃, ha, by simpa [Submonoid.smul_def, Algebra.smul_def]
    using hr₃⟩

private lemma isUnit_appTop_basicOpen {X : Scheme.{u}} (g : Γ(X, ⊤)) :
    IsUnit ((X.basicOpen g).ι.appTop g) := by
  have h : X.presheaf.map (homOfLE le_top : X.basicOpen g ⟶ ⊤).op ≫ (X.basicOpen g).topIso.inv =
      (X.basicOpen g).ι.appTop := by
    change X.presheaf.map _ ≫ X.presheaf.map _ = X.presheaf.map _; rw [← Functor.map_comp]; congr 1
  exact (cH h g) ▸ (X.toRingedSpace.isUnit_res_basicOpen g).map (X.basicOpen g).topIso.inv.hom

private lemma sub_genStalk_coker_gm : Subsingleton ((sF (genPt U)).obj (cokernel
  (smallEtaleGmPushHom (genericPointHom U)))) := by
  let j := genericPointHom U; let α := smallEtaleGmPushHom j; let K := U.functionField; let bc :=
    j.smallEtaleBaseChange; let jG := (j.smallEtalePushforward Ab.{u}).obj (Spec K).smallEtaleGm
  have hsurj : Function.Surjective ((sF (genPt U)).map α).hom := by
    intro g; obtain ⟨W, φ, u, rfl⟩ := (genPt U).toPresheafFiber_jointly_surjective (P := _) g; let w
      : W.left := φ.left (closedPoint _); have hw_gen : W.hom w = genericPoint U := (cA (fun k :
      Spec _ ⟶ U ↦ k (closedPoint _)) (Over.w φ)).trans (Scheme.GeometricPoint.ofPoint_hom_apply _
      _); obtain ⟨U₀, hU₀, hηU₀, -⟩ := exists_isAffineOpen_mem_and_subset
      (TopologicalSpace.Opens.mem_top (genericPoint U)); obtain ⟨W₀, hW₀, hwW₀, hW₀U₀⟩ :=
      exists_isAffineOpen_mem_and_subset (show w ∈ W.hom ⁻¹ᵁ U₀ by change W.hom w ∈ U₀; rwa
      [hw_gen]); let R := Γ(U, U₀); let A := Γ(W.left, W₀); have _ : Nonempty U₀ := ⟨⟨genericPoint
      U, hηU₀⟩⟩; have _ : IsDomain R := IsIntegral.component_integral U₀; let fR : CommRingCat.of R
      ⟶ CommRingCat.of A := W.hom.appLE U₀ W₀ hW₀U₀; let _ : Algebra R A := fR.hom.toAlgebra; let _
      : Algebra R K := (U.germToFunctionField U₀).hom.toAlgebra; have _ : IsFractionRing R K :=
      functionField_isFractionRing_of_isAffineOpen U U₀ hU₀; let W₀e : U.Etale := etMk (W₀.ι ≫
      W.hom); let ιW₀ : W₀e ⟶ W := hMk W₀.ι rfl; obtain ⟨φT, hφT⟩ := genPullbackEquiv hU₀ hηU₀ hW₀
      hW₀U₀; let u0 : Γ((bc.obj W₀e).left, ⊤)ˣ := Additive.toMul (jG.obj.map ιW₀.op u); obtain ⟨a,
      b, r₁, r₂, r₃, ha, hr₃eq⟩ := exists_denom_unit_tensor (R := R) (A := A) (K := K) (Units.map
      φT.toMonoidHom u0); let r : R := r₁.1 * r₂.1 * r₃.1; let D₀ : W₀.toScheme.Opens :=
      W₀.toScheme.basicOpen (W₀.topIso.inv (fR r)); let fD : (D₀ : Scheme.{u}) ⟶ W.left := D₀.ι ≫
      W₀.ι; have hfD : IsOpenImmersion fD := inferInstance; let D : U.Etale := etMk (fD ≫ W.hom);
      let ιD : D ⟶ W₀e := hMk D₀.ι (assoc D₀.ι W₀.ι W.hom)
    have hwD : ⟨w, hwW₀⟩ ∈ D₀ := by
      have hmem : w ∈ W₀.ι ''ᵁ D₀ := by
        rw [W₀.ι_image_basicOpen_topIso_inv (fR r)]
        refine (W.left.mem_basicOpen (fR r) w hwW₀).mpr ?_; have hr_u :
          IsUnit (U.presheaf.germ U₀ (genericPoint U) hηU₀ r) := IsUnit.mk0 _ <|
          (IsFractionRing.injective R K).ne_iff' (map_zero _) |>.mpr (mul_ne_zero (mul_ne_zero
          (nonZeroDivisors.ne_zero r₁.2) (nonZeroDivisors.ne_zero r₂.2)) (nonZeroDivisors.ne_zero
          r₃.2)); have hle : fR ≫ W.left.presheaf.germ W₀ w hwW₀ = U.presheaf.germ U₀ (W.hom w)
          (hW₀U₀ hwW₀) ≫ W.hom.stalkMap w := (assoc _ _ _).trans ((cA (W.hom.app U₀ ≫ ·)
          (W.left.presheaf.germ_res' (homOfLE hW₀U₀).op w hwW₀)).trans (Scheme.Hom.germ_stalkMap
          W.hom U₀ w (hW₀U₀ hwW₀)).symm)
        exact (cH hle r).symm ▸ ((show ∀ (u : U) (hu : u ∈ U₀), u = genericPoint U →
          IsUnit (U.presheaf.germ U₀ u hu r) from by rintro _ _ rfl; exact hr_u) _ _ hw_gen).map
          (W.hom.stalkMap w).hom
      rcases hmem with ⟨z, hz, hzw⟩; exact (Subtype.ext hzw : z = ⟨w, hwW₀⟩) ▸ hz
    let resD : A →+* Γ(D.left, ⊤) := (D₀.ι.appTop.hom).comp W₀.topIso.inv.hom; have hres_r : IsUnit
      (resD (fR r)) := isUnit_appTop_basicOpen (W₀.topIso.inv (fR r)); have hrm : IsUnit (resD (fR
      r₁.1)) ∧ IsUnit (resD (fR r₂.1)) ∧ IsUnit (resD (fR r₃.1)) :=
      (by simpa only [r, map_mul, IsUnit.mul_iff, and_assoc] using hres_r)
    have hres_ab : resD a * resD b = resD (fR r₁.1) * resD (fR r₂.1) := by
      have h1 := cA resD hr₃eq; rw [map_mul, map_sub, map_mul, map_mul, map_mul, map_zero] at h1
      exact sub_eq_zero.mp (hrm.2.2.mul_right_eq_zero.mp h1)
    have hinv_eq : resD a * hrm.1.unit.inv * (resD b * hrm.2.1.unit.inv) = 1 := by
      have h1u := hrm.1.unit.val_inv; have h2u := hrm.2.1.unit.val_inv; rw [hrm.1.unit_spec] at h1u
      rw [hrm.2.1.unit_spec] at h2u; rw [mul_mul_mul_comm, hres_ab, mul_mul_mul_comm, h1u, h2u,
        mul_one]
    let vD : Γ(D.left, ⊤)ˣ := ⟨resD a * hrm.1.unit.inv, resD b * hrm.2.1.unit.inv, hinv_eq,
      (mul_comm _ _).trans hinv_eq⟩; have hrg : Set.range φ.left ⊆ Set.range fD := fun _ ⟨z, hz⟩ ↦
      hz ▸ Subsingleton.elim (α := Spec (.of (gPt U).Ω)) z (closedPoint _) ▸ ⟨⟨⟨w, hwW₀⟩, hwD⟩,
      rfl⟩; let φD : (genPt U).fiber.obj D := Over.homMk (@lift _ _ _ fD φ.left hfD hrg) (((assoc _
      fD W.hom).symm.trans (cA (· ≫ W.hom) (@lift_fac _ _ _ fD φ.left hfD hrg))).trans (Over.w φ));
      have hw_eq := cH ((genPt U).toPresheafFiber_w (P := _) (ιD ≫ ιW₀) φD) u; rw [show (genPt
      U).fiber.map (ιD ≫ ιW₀) φD = φ from omExt (@lift_fac _ _ _ fD φ.left hfD hrg), cAp] at hw_eq;
      refine ⟨(genPt U).toPresheafFiber D φD U.smallEtaleGm.obj (Additive.ofMul vD), ((genPt
      U).toPresheafFiber_naturality_apply α.hom D φD (Additive.ofMul vD)).trans ((cA ((genPt
      U).toPresheafFiber D φD jG.obj) ?_).trans hw_eq)⟩
    apply Additive.toMul.injective; apply Units.ext; symm; have h1 := cA (bc.map ιD).left.appTop
      (φT.injective ((map_mul φT _ _).trans ((cA (φT u0.1 * ·) (hφT (fR r₁.1))).trans (ha.trans
      (hφT a).symm))))
    have h1' : (bc.map ιD).left.appTop u0.1 * (pbProj j D).appTop (resD (fR r₁.1)) =
        (pbProj j D).appTop (resD a) := (cA ((bc.map ιD).left.appTop u0.1 * ·)
      (pbProj_appTop j ιD (W₀.topIso.inv (fR r₁.1))).symm).trans (((map_mul (bc.map
      ιD).left.appTop.hom _ _).symm.trans h1).trans (pbProj_appTop j ιD (W₀.topIso.inv a)))
    refine (show (Additive.toMul (jG.obj.map (ιD ≫ ιW₀).op u)).1 = (bc.map ιD).left.appTop u0.1 by
      rw [op_comp, Functor.map_comp, cAp]; rfl).trans ((hrm.1.map (pbProj j
      D).appTop.hom).mul_right_cancel (h1'.trans ?_))
    change (pbProj j D).appTop (resD a) = (pbProj j D).appTop vD.1 * (pbProj j D).appTop (resD (fR
      r₁.1)); rw [← map_mul]; congr 1; simp [vD, mul_assoc]
  have _ : Epi ((sF (genPt U)).map α) := (AddCommGrpCat.epi_iff_surjective _).mpr hsurj
  have h0 : (sF (genPt U)).map (cokernel.π α) = 0 := (cancel_epi ((sF (genPt U)).map α)).mp
    (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero])
  have hid : 𝟙 ((sF (genPt U)).obj (cokernel α)) = 0 := (cancel_epi ((sF (genPt U)).map
    (cokernel.π α))).mp (by simp [h0]); exact ⟨fun a b ↦ (cH hid a).trans (cH hid b).symm⟩

include Ω in
/-- **Grothendieck's `𝔾_m` vanishing (SGA 4 IX)**: `H^q_ét(U, 𝔾_m) = 0` (`q ≥ 2`) on smooth `U`. -/
theorem curve_smallEtaleH_Gm_subsingleton_of_ge_two [CompactSpace U] [QuasiSeparatedSpace U] {q : ℕ}
  (hq : 2 ≤ q) : Subsingleton (U.smallEtaleGm.H q) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hq; have _ : Smooth (U ↘ Spec (.of Ω)) :=
    SmoothOfRelativeDimension.smooth 1 _; have _ : Field.IsC1 U.functionField :=
    isC1_of_isFunctionField ((isFunctionField_functionField_iff Ω).2
    (topologicalKrullDim_eq_of_smoothOfRelativeDimension (U ↘ Spec (.of Ω)))); have _ : Mono
    (smallEtaleGmPushHom (genericPointHom U)) := mono_gmPush_gen (U := U); exact
    Sheaf.H.subsingleton_X₁ (cokernelSequence_shortExact (smallEtaleGmPushHom (genericPointHom U)))
    (r + 1) (r + 2) rfl (subsingleton_H_succ_of_isZero_genericStalk Ω (U := U) _
    (sub_genStalk_coker_gm (U := U)) r) (subsingleton_H_succ_genericPoint_gm U (r + 1))
end IntegralCurveVanishing
end SmoothCurveGmVanishing
end PaperLib.AlgebraicGeometry.Cohomology.Etale
