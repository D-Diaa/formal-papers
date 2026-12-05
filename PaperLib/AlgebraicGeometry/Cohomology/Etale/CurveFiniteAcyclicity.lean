/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveGmVanishing
public import TauCeti.RingTheory.StrictHenselization.Henselian

import Mathlib.Algebra.Category.Grp.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.CategoryTheory.Sites.Point.Comap
import Mathlib.CategoryTheory.Sites.Point.Conservative
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.Algebra.Category.Grp.IsSheafFor
import TauCeti.AlgebraicGeometry.Sites.Etale.Localization
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Henselian.Etale
import TauCeti.RingTheory.Henselian.Semiperfect
import TauCeti.RingTheory.Idempotents.Semiperfect

/-! # Strictly Henselian Local-Site Acyclicity and Finite-Morphism Exactness
Strictly Henselian local-site acyclicity (`H^{q+1}_ét(Spec R, F) = 0`), finite-algebra splitting
over strictly Henselian local rings, affine étale pullback comparisons over strict Henselization
neighbourhoods, and finite-morphism acyclicity (`R^{q+1} π_* F = 0`, SGA 4 VIII.5.5). -/
public section
noncomputable section
open scoped TensorProduct Polynomial PaperLib.AlgebraicGeometry.Cohomology
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
  TauCeti.CategoryTheory PaperLib.AlgebraicGeometry.Cohomology
  PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjBundle
open Category (assoc id_comp comp_id)
open IsLocalRing (closedPoint maximalIdeal residue ResidueField)
universe u
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale
private local instance (priority := high) instHasSheafifySmallEtaleAbFA (X : Scheme.{u}) :
  HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} := inferInstance

private local instance (priority := high) instHasExtSmallEtaleAbFA (X : Scheme.{u}) : @HasExt.{u}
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

private abbrev shN := @StrictHenselization.Neighbourhood.{u}

private abbrev shA := @StrictHenselization.algebra.{u}

private abbrev shSt := @StrictHenselization.stage.{u}

private abbrev tMap := @Algebra.TensorProduct.map

private lemma overW {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {s : Spec (.of Ω) ⟶ X} {V : X.Etale} (φ : (Scheme.pointSmallEtale s).fiber.obj V) :
    φ.left ≫ V.hom = s := Over.w (φ : Over.mk s ⟶ (Scheme.Etale.forget X).obj V)

private def isLimitKernelForkOfPreserves {C D : Type*} [Category* C] [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] (H : C ⥤ D) [H.PreservesZeroMorphisms] {X Y Z : C} {f :
  X ⟶ Y} {g : Y ⟶ Z} (w : f ≫ g = 0) (cL : IsLimit (H.mapCone (KernelFork.ofι f w))) (h0 : H.map f
  ≫ H.map g = 0) : IsLimit (KernelFork.ofι (H.map f) h0) :=
  let toC {W : D} (i : W ⟶ H.obj Y) (hw : i ≫ H.map g = 0) : Cone (parallelPair g 0 ⋙ H) :=
    { pt := W
      π := { app := fun j ↦ match j with | .zero => i | .one => (0 : W ⟶ H.obj Z)
             naturality := fun _ _ u ↦ by cases u <;> simp [hw, H.map_zero] } }
  KernelFork.IsLimit.ofι (H.map f) h0 (fun i hw ↦ cL.lift (toC i hw)) (fun i hw ↦ cL.fac (toC i hw)
    WalkingParallelPair.zero) (fun i hw m hm ↦ cL.uniq (toC i hw) m fun j ↦ match j with
      | .zero => hm
      | .one => by change m ≫ H.map (f ≫ g) = 0; rw [w, H.map_zero, Limits.comp_zero])

private lemma mono_cokernelDesc_of_isLimit_kernel {D : Type*} [Category* D] [Abelian D]
    {A B C : D} (f : A ⟶ B) (g : B ⟶ C) (w : f ≫ g = 0)
    (hker : IsLimit (KernelFork.ofι f w)) : Mono (cokernel.desc f g w) := by
  refine (Preadditive.mono_iff_cancel_zero _).mpr fun {Z} h1 hh1 ↦ ?_
  let p₁ := pullback.fst h1 (cokernel.π f); let p₂ := pullback.snd h1 (cokernel.π f)
  have hp₂0 : p₂ ≫ g = 0 := by
    rw [← cokernel.π_desc f g w, ← assoc, ← pullback.condition, assoc, hh1, Limits.comp_zero]
  have hp₁h1 : p₁ ≫ h1 = 0 := by
    have hu : hker.lift (KernelFork.ofι p₂ hp₂0) ≫ f = p₂ := hker.fac _ WalkingParallelPair.zero
    rw [pullback.condition]; change p₂ ≫ cokernel.π f = 0
    rw [← hu, assoc, cokernel.condition, Limits.comp_zero]
  exact (cancel_epi p₁).mp (hp₁h1.trans Limits.comp_zero.symm)

/-! ### Section 1: Strictly Henselian Local Rings and Finite-Morphism Acyclicity -/

/-- Any algebraic field extension of a separably closed field is separably closed. -/
theorem curve_isSepClosed_of_isAlgebraic {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsSepClosed k] [Algebra.IsAlgebraic k K] : IsSepClosed K := by
  refine ⟨fun p hp ↦ ?_⟩
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h0 : p.natDegree ≤ 1
    · exact Polynomial.Splits.of_natDegree_le_one h0
    · push Not at h0; have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at h0
      obtain ⟨r, hr_irr, hr_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_ne_zero (f := p)
        (by omega)
      have hr_sep : r.Separable := hp.of_dvd hr_dvd; let _ : Fact (Irreducible r) := ⟨hr_irr⟩
      let L := AdjoinRoot r; let α : L := AdjoinRoot.root r; have hα_alg : IsAlgebraic k α :=
        ((AdjoinRoot.isIntegral_root hr_irr.ne_zero).isAlgebraic).restrictScalars k
      obtain ⟨q, hq⟩ := ExpChar.exists k
      have hmin_irr : Irreducible (minpoly k α) := minpoly.irreducible hα_alg.isIntegral
      obtain ⟨m, g, hg_sep, hgf⟩ : ∃ (m : ℕ) (g : k[X]), g.Separable ∧
          Polynomial.expand k (q ^ m) g = minpoly k α := by
        cases hq with
        | zero => exact ⟨0, minpoly k α, hmin_irr.separable, by simp⟩
        | prime hp => have _ : Fact q.Prime := ⟨hp⟩
                      exact Polynomial.exists_separable_of_irreducible q hmin_irr hp.ne_zero
      have _ : ExpChar L q := expChar_of_injective_ringHom (algebraMap k L).injective q
      have haeval_exp (n : ℕ) (f : k[X]) :
          Polynomial.aeval α (Polynomial.expand k n f) = Polynomial.aeval (α ^ n) f :=
        Polynomial.induction_on' f (fun _ _ h₁ h₂ ↦ by simp [h₁, h₂]) fun _ _ ↦ by
          simp [Polynomial.expand_monomial, ← pow_mul, mul_comm]
      obtain ⟨c₀, hc₀⟩ : α ^ q ^ m ∈ Set.range (algebraMap k L) := by
        obtain ⟨a, ha⟩ := Polynomial.splits_iff_exists_multiset.mp
          (IsSepClosed.splits_of_separable g hg_sep)
        have h0' : Polynomial.aeval (α ^ q ^ m) (g.map (RingHom.id k)) = 0 := by
          rw [Polynomial.map_id, ← haeval_exp, hgf]; exact minpoly.aeval k α
        rw [Polynomial.map_id, ha, map_mul, Polynomial.aeval_C, map_multiset_prod, mul_eq_zero,
          Multiset.prod_eq_zero_iff] at h0'
        rcases h0' with hlc | hmem
        · exact ((map_ne_zero_iff _ (algebraMap k L).injective).mpr (hg_sep.ne_zero |>
            Polynomial.leadingCoeff_ne_zero.mpr) hlc).elim
        · obtain ⟨_, hf, hfe⟩ := Multiset.mem_map.mp hmem
          obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hf
          exact ⟨c, (sub_eq_zero.mp (by simpa using hfe)).symm⟩
      let c : K := algebraMap k K c₀; have hαpow : α ^ q ^ m = algebraMap K L c :=
        hc₀.symm.trans (IsScalarTower.algebraMap_apply k K L c₀).symm
      have hroot_r : Polynomial.aeval α r = 0 := (AdjoinRoot.aeval_eq r).trans (AdjoinRoot.mk_self)
      have hdvd_pow : r ∣ Polynomial.X ^ q ^ m - Polynomial.C c :=
        ((minpoly.irreducible (AdjoinRoot.isIntegral_root hr_irr.ne_zero)).dvd_symm hr_irr
          (minpoly.dvd K α hroot_r)).trans (minpoly.dvd K α (by simp [hαpow]))
      have hdvd_map : r.map (algebraMap K L) ∣ (Polynomial.X - Polynomial.C α) ^ q ^ m := by
        have h1 := Polynomial.map_dvd (algebraMap K L) hdvd_pow
        rwa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, ← hαpow,
          map_pow, ← sub_pow_expChar_pow] at h1
      have hdeg1 : r.natDegree = 1 := by
        obtain ⟨s, hs⟩ : (Polynomial.X - Polynomial.C α) ∣ r.map (algebraMap K L) :=
          Polynomial.dvd_iff_isRoot.mpr (by
            rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]; exact hroot_r)
        have hs0 : s ≠ 0 := fun h ↦ hr_irr.ne_zero ((Polynomial.map_eq_zero_iff
          (algebraMap K L).injective).mp (by rwa [h, mul_zero] at hs))
        by_cases hsdeg : s.natDegree = 0
        · have hdeg := cA Polynomial.natDegree hs
          rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective,
            Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hs0,
            Polynomial.natDegree_X_sub_C, hsdeg, add_zero] at hdeg; exact hdeg
        · exfalso
          obtain ⟨u, hu_irr, hu_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_ne_zero (f := s)
            hsdeg
          have hXa_dvd_u : (Polynomial.X - Polynomial.C α) ∣ u := hu_irr.dvd_symm
            (Polynomial.irreducible_X_sub_C α) (hu_irr.prime.dvd_of_dvd_pow
            (hu_dvd.trans ((dvd_mul_left s _).trans (hs ▸ hdvd_map))))
          obtain ⟨t, ht⟩ : (Polynomial.X - Polynomial.C α) ^ 2 ∣ r.map (algebraMap K L) := by
            rw [sq, hs]; exact mul_dvd_mul_left _ (hXa_dvd_u.trans hu_dvd)
          have hder : (Polynomial.X - Polynomial.C α) ∣ (r.map (algebraMap K L)).derivative := by
            rw [ht, sq, Polynomial.derivative_mul, Polynomial.derivative_mul]
            exact dvd_add (dvd_mul_of_dvd_left (dvd_add (dvd_mul_left _ _) (dvd_mul_right _ _)) _)
              (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          exact Polynomial.not_isUnit_X_sub_C α (hr_sep.map.isUnit_of_dvd'
            (dvd_trans (dvd_pow_self _ (by decide)) ⟨t, ht⟩) hder)
      obtain ⟨w, hw⟩ := hr_dvd; have hw_ne : w ≠ 0 := fun h ↦ hp_ne (by rw [hw, h, mul_zero])
      have hw_deg : w.natDegree < d := by
        rw [← hn, hw, Polynomial.natDegree_mul hr_irr.ne_zero hw_ne, hdeg1]; omega
      rw [hw]; exact (Polynomial.Splits.of_natDegree_le_one hdeg1.le).mul
        (ih w.natDegree hw_deg w (hp.of_dvd ⟨r, by rw [hw, mul_comm]⟩) rfl)

/-- For any commutative ring `R` and separably closed field `Ω` with `Algebra R Ω`, the residue
field of `shA R Ω` is separably closed. -/
theorem isSepClosed_residueField_strictHenselization (R Ω : Type u) [CommRing R] [Field Ω]
    [IsSepClosed Ω] [Algebra R Ω] :
    IsSepClosed (ResidueField (StrictHenselization.algebra R Ω)) := by
  let A := shA R Ω; let κ := ResidueField A
  have hker : ∀ x ∈ maximalIdeal A, (StrictHenselization.toTarget R Ω).toRingHom x = 0 :=
    fun _ hx ↦ RingHom.mem_ker.mp ((StrictHenselization.ker_toTarget_eq_maximalIdeal R Ω).symm ▸ hx)
  let ι : κ →+* Ω := Ideal.Quotient.lift (maximalIdeal A) (StrictHenselization.toTarget R
    Ω).toRingHom hker
  have htoT : (StrictHenselization.toTarget R Ω).toRingHom = ι.comp (residue A) :=
    (RingHom.ext fun _ ↦ Ideal.Quotient.lift_mk (maximalIdeal A) _ hker).symm
  refine ⟨fun p hp ↦ ?_⟩
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h0 : p.natDegree ≤ 1
    · exact Polynomial.Splits.of_natDegree_le_one h0
    · push Not at h0; have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at h0
      let pm := p * Polynomial.C p.leadingCoeff⁻¹
      have hpm_monic : pm.Monic := Polynomial.monic_mul_leadingCoeff_inv hp_ne
      have hpm_deg : pm.natDegree = d := by
        rw [← hn]
        exact Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp_ne))
      have hp_eq : p = pm * Polynomial.C p.leadingCoeff := by
        simp [pm, mul_assoc, ← map_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp_ne)]
      have hpm_sep : pm.Separable := hp.of_dvd ⟨Polynomial.C p.leadingCoeff, hp_eq⟩
      have hmap_deg_ne : (pm.map ι).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (hpm_monic.map ι).ne_zero,
          Polynomial.natDegree_map_eq_of_injective ι.injective, hpm_deg]
        exact_mod_cast (by omega : d ≠ 0)
      obtain ⟨α, hα⟩ := (IsSepClosed.splits_of_separable _ hpm_sep.map).exists_eval_eq_zero
        hmap_deg_ne
      have hα_deriv : (pm.map ι).derivative.eval α ≠ 0 := fun hder ↦
        Polynomial.not_isUnit_X_sub_C α (hpm_sep.map.isUnit_of_dvd'
          (Polynomial.dvd_iff_isRoot.mpr hα) (Polynomial.dvd_iff_isRoot.mpr hder))
      choose a ha using fun j : Fin d ↦
        Ideal.Quotient.mk_surjective (I := maximalIdeal A) (pm.coeff j)
      let P : Polynomial A := Polynomial.monicOfCoeff a; have hP_map : P.map (residue A) = pm := by
        have ha' (j : Fin d) : residue A (a j) = pm.coeff j := ha j
        simpa only [P, Polynomial.map_monicOfCoeff, ha'] using
          Polynomial.monicOfCoeff_coeff hpm_monic hpm_deg
      obtain ⟨B, b, hb⟩ := StrictHenselization.exists_stage_family R Ω a
      let g : Polynomial B.obj.left := Polynomial.monicOfCoeff b
      have hgf : g.map (shSt R Ω B).toRingHom = P := by
        simp only [g, P, Polynomial.map_monicOfCoeff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          hb]
      have hread (q : Polynomial B.obj.left) : (q.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩).down = ((q.map
        (shSt R Ω B).toRingHom).map (StrictHenselization.toTarget R Ω).toRingHom).eval α := by
        rw [Polynomial.map_map, Polynomial.eval_map]; apply Eq.symm
        change Polynomial.eval₂ ((StrictHenselization.toTarget R Ω).comp
          (shSt R Ω B)).toRingHom α q = _
        rw [StrictHenselization.toTarget_comp_stage]; simp only [Polynomial.eval₂_eq_sum_range]
        change _ = ULift.ringEquiv (R := Ω) (∑ i ∈ Finset.range (q.natDegree + 1),
          B.obj.hom.hom.toRingHom (q.coeff i) * (⟨α⟩ : ULift Ω) ^ i)
        rw [map_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp [ULift.ringEquiv, StrictHenselization.Neighbourhood.point_apply]
      have hroot : g.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩ = 0 :=
        ULift.ext (by rw [hread, hgf, htoT, ← Polynomial.map_map, hP_map]; exact hα)
      have hunit : IsUnit (g.derivative.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩) :=
        (MulEquiv.isUnit_map (ULift.ringEquiv (R := Ω))).mp (by
          change IsUnit (g.derivative.eval₂ B.obj.hom.hom.toRingHom ⟨α⟩).down
          rw [hread, ← Polynomial.derivative_map, hgf, ← Polynomial.derivative_map, htoT,
            ← Polynomial.map_map, hP_map]; exact isUnit_iff_ne_zero.mpr hα_deriv)
      obtain ⟨D, φ, c, hc, -⟩ :=
        B.exists_refinement_isRoot R Ω g (Polynomial.monic_monicOfCoeff _) ⟨α⟩ hroot hunit
      have hφ : (shSt R Ω D).toRingHom.comp φ.hom.left.hom.toRingHom = (shSt R Ω B).toRingHom :=
        RingHom.ext fun y ↦ StrictHenselization.stage_hom_apply R Ω φ y
      let r : κ := residue A (shSt R Ω D c); have hrm : pm.IsRoot r := by
        have h1 := hc.map (shSt R Ω D).toRingHom
        rw [Polynomial.map_map, hφ, hgf] at h1; have h2 := h1.map (residue A); rwa [hP_map] at h2
      obtain ⟨w, hw⟩ := Polynomial.dvd_iff_isRoot.mpr hrm
      have hw_ne : w ≠ 0 := fun h ↦ hpm_monic.ne_zero (by rw [hw, h, mul_zero])
      have hw_deg : w.natDegree < d := by
        have := cA Polynomial.natDegree hw
        rw [hpm_deg, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hw_ne,
          Polynomial.natDegree_X_sub_C] at this; omega
      rw [hp_eq]; exact (hw ▸ (Polynomial.Splits.X_sub_C r).mul (ih w.natDegree hw_deg w
        (hpm_sep.of_dvd ⟨_, by rw [hw, mul_comm]⟩) rfl)).mul (Polynomial.Splits.C _)

/-- The small étale site of `Spec R` is a local site for every strictly Henselian local ring `R`. -/
theorem isLocalSite_smallEtaleTopology_of_strictlyHenselian (R : Type u) [CommRing R]
    [HenselianLocalRing R] [IsSepClosed (ResidueField R)] :
    (Spec (.of R)).smallEtaleTopology.IsLocalSite := by
  let X := Spec (.of R); have _ : HasTerminal X.Etale := (Scheme.Etale.mkIdTerminal X).hasTerminal
  refine ⟨fun S hS ↦ ?_⟩
  let T : X.Etale := etMk (𝟙 X); let e : ⊤_ X.Etale ≅ T :=
    terminalIsoIsTerminal (Scheme.Etale.mkIdTerminal X)
  rw [← Sieve.id_mem_iff_eq_top, ← e.hom_inv_id]; apply S.downward_closed _ e.hom
  have hST : S.pullback e.inv ∈ X.smallEtaleTopology T := X.smallEtaleTopology.pullback_stable _ hS
  obtain ⟨Y, f, y, hfS, hfy⟩ := (Scheme.mem_smallEtaleTopology_iff _).mp hST (closedPoint R)
  obtain ⟨U, hU, hyU, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  let A := Γ(Y.left, U); let fU : (U : Scheme.{u}) ⟶ X := U.ι ≫ Y.hom
  let φR : CommRingCat.of R ⟶ CommRingCat.of A := (Scheme.Spec.preimage (hU.isoSpec.inv ≫ fU)).unop
  have hSpec : Spec.map φR = hU.isoSpec.inv ≫ fU := Scheme.Spec.map_preimage _
  let _ : Algebra R A := φR.hom.toAlgebra
  have _ : Etale fU := have _ : Etale Y.hom := Y.prop; inferInstance
  have _ : Etale (Spec.map φR) := by rw [hSpec]; infer_instance
  have _ : Algebra.Etale R A := RingHom.etale_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance
  let x₀ : Spec (.of A) := hU.isoSpec.hom ⟨y, hyU⟩
  have hx₀_comap : x₀.asIdeal.comap φR.hom = maximalIdeal R := by
    have hpt : (Spec.map φR) x₀ = closedPoint R := by
      rw [hSpec, Scheme.Hom.comp_apply, show hU.isoSpec.inv x₀ = ⟨y, hyU⟩ from by
        change (hU.isoSpec.hom ≫ hU.isoSpec.inv) ⟨y, hyU⟩ = _; simp; rfl]
      exact (Scheme.Hom.comp_apply U.ι Y.hom ⟨y, hyU⟩).trans (show Y.hom y = closedPoint R from by
        rw [← hfy]; exact (cA (fun k : Y.left ⟶ X ↦ k y) (Over.w f.hom)).symm)
    exact cA PrimeSpectrum.asIdeal hpt
  have _ : x₀.asIdeal.IsPrime := x₀.isPrime; let κx := x₀.asIdeal.ResidueField
  let ρx : ResidueField R →+* κx := Ideal.Quotient.lift (maximalIdeal R)
    ((algebraMap A κx).comp φR.hom) fun r hr ↦ by
      change algebraMap A κx (φR.hom r) = 0
      rw [Ideal.algebraMap_residueField_eq_zero]; exact Ideal.mem_comap.mp (hx₀_comap.symm ▸ hr)
  let _ : Algebra R κx := ((algebraMap A κx).comp φR.hom).toAlgebra
  have _ : IsScalarTower R R κx := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let liftT : ResidueField R ⊗[R] A →ₐ[R] κx := Algebra.TensorProduct.lift
    { ρx with commutes' := fun r ↦ Ideal.Quotient.lift_mk (maximalIdeal R) _ _ }
    { algebraMap A κx with commutes' := fun _ ↦ rfl } (fun _ _ ↦ mul_comm _ _)
  have _ : Nontrivial (ResidueField R ⊗[R] A) := liftT.toRingHom.domain_nontrivial
  have _ : Algebra.Etale (ResidueField R) (ResidueField R ⊗[R] A) := inferInstance
  obtain ⟨I, _, Li, _, _, eProd, hLi⟩ := (Algebra.Etale.iff_exists_algEquiv_prod
    (ResidueField R) (ResidueField R ⊗[R] A)).mp inferInstance
  obtain ⟨i⟩ : Nonempty I := by
    by_contra hI; rw [not_nonempty_iff] at hI
    exact not_subsingleton (ResidueField R ⊗[R] A) eProd.injective.subsingleton
  have _ : Algebra.IsSeparable (ResidueField R) (Li i) := (hLi i).2
  let eLi : Li i ≃ₐ[ResidueField R] ResidueField R := (AlgEquiv.ofBijective (Algebra.ofId
    (ResidueField R) (Li i)) ⟨(algebraMap (ResidueField R) (Li i)).injective, fun z ↦
    Algebra.mem_bot.mp (IsSeparable.mem_bot_of_isSepClosed (Algebra.IsSeparable.isSeparable
    (ResidueField R) z))⟩).symm
  let ψ : A →ₐ[R] ResidueField R := ((eLi.toAlgHom.comp ((Pi.evalAlgHom (ResidueField R) Li i).comp
    eProd.toAlgHom)).restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨sA, _⟩ := (TauCeti.HenselianLocalRing.comp_bijective (R := R) (S := A)).2 ψ
  let sec : T ⟶ Y := hMk (Spec.map (crH sA.toRingHom) ≫ hU.isoSpec.inv ≫ U.ι) <| by
    change (Spec.map (crH sA.toRingHom) ≫ hU.isoSpec.inv ≫ U.ι) ≫ Y.hom = 𝟙 X
    rw [assoc, assoc]; change Spec.map (crH sA.toRingHom) ≫ hU.isoSpec.inv ≫ fU = 𝟙 X
    rw [← hSpec, ← Spec.map_comp, show φR ≫ crH sA.toRingHom = 𝟙 (CommRingCat.of R) from
      CommRingCat.hom_ext (RingHom.ext fun r ↦ sA.commutes r), Spec.map_id]
  have hsecf : sec ≫ f = 𝟙 T := oExt ((Over.w (sec ≫ f).hom).trans (comp_id _).symm)
  have h1T : (S.pullback e.inv).arrows (𝟙 T) := hsecf ▸ (S.pullback e.inv).downward_closed hfS sec
  simpa only [Sieve.pullback_apply, id_comp] using h1T

/-- **Strictly Henselian acyclicity**: `H^{q+1}_ét(Spec R, F) = 0` for every abelian étale sheaf
`F` on a strictly Henselian local ring `R` and every `q ≥ 0`. -/
theorem subsingleton_H_succ_of_strictlyHenselian (R : Type u) [CommRing R] [HenselianLocalRing R]
    [IsSepClosed (ResidueField R)] (F : Sheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u})
    (q : ℕ) : Subsingleton (F.H (q + 1)) :=
  have _ := isLocalSite_smallEtaleTopology_of_strictlyHenselian R
  have _ := GrothendieckTopology.IsLocalSite.Γ_isLeftAdjoint.{u}
    (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u}
  have _ : Projective ((constantSheaf (Spec (.of R)).smallEtaleTopology AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))) := (constantSheafΓAdj _ _).map_projective _ inferInstance
  Abelian.Ext.subsingleton_of_projective _ F q

private def ringEquivPiQuotientOfIdem {S : Type u} [CommRing S] {n : ℕ} (e : Fin n → S)
    (hidem : ∀ i, e i * e i = e i) (hortho : ∀ {i j}, i ≠ j → e i * e j = 0)
    (hsum : ∑ i : Fin n, e i = 1) : S ≃+* ∀ i, S ⧸ Ideal.span {1 - e i} :=
  RingEquiv.ofBijective (RingHom.pi fun i ↦ Ideal.Quotient.mk (Ideal.span {1 - e i})) <| by
    refine ⟨fun x y hxy ↦ sub_eq_zero.mp ?_, fun g ↦ ?_⟩
    · have h0 (i : Fin n) : e i * (x - y) = 0 := by
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun hxy i))
        rw [ha, show e i * ((1 - e i) * a) = (e i - e i * e i) * a by ring, hidem i, sub_self,
          zero_mul]
      rw [← one_mul (x - y), ← hsum, Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ ↦ h0 i
    · choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (g i)
      refine ⟨∑ j, e j * r j, funext fun i ↦ (hr i).symm ▸ Ideal.Quotient.eq.mpr ?_⟩
      have hmul : e i * ((∑ j, e j * r j) - r i) = 0 := by
        rw [mul_sub, Finset.mul_sum, Finset.sum_eq_single i]
        · rw [← mul_assoc, hidem i, sub_self]
        · intro j _ hji; rw [← mul_assoc, hortho hji.symm, zero_mul]
        · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
      exact Ideal.mem_span_singleton.mpr ⟨(∑ j, e j * r j) - r i, by linear_combination hmul⟩

/-- Every finite commutative algebra over a strictly Henselian local ring decomposes as a finite
product of strictly Henselian local rings. -/
theorem exists_ringEquiv_pi_strictlyHenselian_of_finite (R S : Type u) [CommRing R]
  [HenselianLocalRing R] [IsSepClosed (ResidueField R)] [CommRing S] [Algebra R S] [Module.Finite R
  S] : ∃ (n : ℕ) (B : Fin n → Type u) (_ : ∀ i, CommRing (B i)) (_ : ∀ i, HenselianLocalRing (B i))
  (_ : ∀ i, IsSepClosed (ResidueField (B i))), Nonempty (S ≃+* ∀ i, B i) := by
  have _ : IsSemiperfectRing S := IsSemiperfectRing.of_henselianRing R S
  obtain ⟨n, f, hf, hloc⟩ :=
    IsSemiperfectRing.exists_completeOrthogonalIdempotents_isLocalRing_corner (A := S)
  let B (i : Fin n) := S ⧸ Ideal.span {1 - f i}
  have hcomp_eq (i : Fin n) (x : S) : ((hf.idem i).compress x).1 = f i * x := by
    rw [IsIdempotentElem.val_compress, mul_comm _ (f i), ← mul_assoc, (hf.idem i).eq]
  let cHom (i : Fin n) : S →+* (hf.idem i).Corner :=
    { toFun := (hf.idem i).compress
      map_one' := Subtype.ext (by rw [hcomp_eq, mul_one]; rfl)
      map_zero' := Subtype.ext (by rw [hcomp_eq, mul_zero]; rfl)
      map_add' x y := Subtype.ext (by
        change ((hf.idem i).compress (x + y)).1 = ((hf.idem i).compress x).1 +
          ((hf.idem i).compress y).1; rw [hcomp_eq, hcomp_eq, hcomp_eq, mul_add])
      map_mul' x y := Subtype.ext (by
        change ((hf.idem i).compress (x * y)).1 = ((hf.idem i).compress x).1 *
          ((hf.idem i).compress y).1; rw [hcomp_eq, hcomp_eq, hcomp_eq]
        linear_combination (x * y) * (hf.idem i).eq.symm) }
  let eB (i : Fin n) : B i ≃+* (hf.idem i).Corner :=
    RingEquiv.ofBijective (Ideal.Quotient.lift _ (cHom i) fun x hx ↦ by
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx; apply Subtype.ext
      change ((hf.idem i).compress ((1 - f i) * a)).1 = 0
      rw [hcomp_eq]; linear_combination -a * (hf.idem i).eq)
      ⟨fun x y hxy ↦ by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y; rw [Ideal.Quotient.eq]
        have h0 : f i * (x - y) = 0 := by
          have := cA Subtype.val hxy
          change ((hf.idem i).compress x).1 = ((hf.idem i).compress y).1 at this
          rw [hcomp_eq, hcomp_eq] at this; rw [mul_sub, this, sub_self]
        exact Ideal.mem_span_singleton.mpr ⟨x - y, by linear_combination h0⟩,
       fun y ↦ ⟨Ideal.Quotient.mk _ y.1, (hf.idem i).compress_val y⟩⟩
  have hlocB (i : Fin n) : IsLocalRing (B i) := by
    have _ : IsLocalRing (hf.idem i).Corner := hloc i
    have _ : Nontrivial (B i) := (eB i).toRingHom.domain_nontrivial
    exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
      (IsLocalRing.isUnit_or_isUnit_one_sub_self (eB i a)).imp (fun h ↦ by simpa using h.map (eB
      i).symm) (fun h ↦ by simpa [map_sub, map_one] using h.map (eB i).symm)
  have hfin (i : Fin n) : Module.Finite R (B i) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap Ideal.Quotient.mk_surjective
  have hhens (i : Fin n) : HenselianLocalRing (B i) :=
    have _ := hlocB i; have _ := hfin i; HenselianLocalRing.of_finite R (B i)
  have hsep (i : Fin n) : IsSepClosed (ResidueField (B i)) := by
    have _ := hlocB i; have _ := hfin i; have _ : IsLocalHom (algebraMap R (B i)) := by
      have : Algebra.IsIntegral R (B i) := Algebra.IsIntegral.of_finite R (B i)
      refine ⟨fun r hr ↦ by_contra fun hnr ↦ (IsLocalRing.notMem_maximalIdeal.mpr hr)
        (Ideal.mem_comap.mp ((Ideal.comap_eq_maximalIdeal_of_isIntegral (R := R)
          (maximalIdeal (B i))).symm ▸ (IsLocalRing.mem_maximalIdeal r).mpr hnr))⟩
    have _ : Module.Finite R (ResidueField (B i)) := Module.Finite.of_surjective
      (IsScalarTower.toAlgHom R (B i) (ResidueField (B i))).toLinearMap
        IsLocalRing.residue_surjective
    have _ := Module.Finite.of_restrictScalars_finite R (ResidueField R) (ResidueField (B i))
    have _ := Algebra.IsIntegral.of_finite (ResidueField R) (ResidueField (B i))
    have _ : Algebra.IsAlgebraic (ResidueField R) (ResidueField (B i)) :=
      Algebra.IsIntegral.isAlgebraic
    exact curve_isSepClosed_of_isAlgebraic (k := ResidueField R)
  exact ⟨n, B, fun _ ↦ inferInstance, hhens, hsep,
    ⟨ringEquivPiQuotientOfIdem f (fun i ↦ (hf.idem i).eq) (fun hij ↦ hf.ortho hij) hf.complete⟩⟩

private lemma tensorMap_comp_apply {R A B C S : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [CommRing S] [Algebra R A] [Algebra R B] [Algebra R C] [Algebra R S]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C) (x : A ⊗[R] S) :
    tMap g (AlgHom.id R S) (tMap f (AlgHom.id R S) x) = tMap (g.comp f) (AlgHom.id R S) x := by
  induction x using TensorProduct.inductionOn with
  | tmul _ _ => rfl
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private lemma exists_stage_tensor_eq_zero {R Ω S : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
    [CommRing S] [Algebra R S] (B : shN R Ω) (z : B.obj.left ⊗[R] S)
    (hz : tMap (shSt R Ω B) (AlgHom.id R S) z = 0) :
    ∃ (C : shN R Ω) (f : B ⟶ C), tMap f.hom.left.hom (AlgHom.id R S) z = 0 := by
  let eqM := equivSmallModel (shN R Ω); have _ : IsFiltered (SmallModel (shN R Ω)) :=
    IsFiltered.of_equivalence eqM
  let T : SmallModel (shN R Ω) ⥤ ModuleCat.{u} R :=
    { obj := fun j ↦ ModuleCat.of R ((eqM.inverse.obj j).obj.left ⊗[R] S)
      map := fun u ↦ ModuleCat.ofHom (tMap
        (eqM.inverse.map u).hom.left.hom (AlgHom.id R S)).toLinearMap
      map_id := fun j ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a s => change ((eqM.inverse.map (𝟙 j)).hom.left.hom a) ⊗ₜ[R] s = a ⊗ₜ[R] s
                      rw [eqM.inverse.map_id]; rfl
        | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      map_comp := fun u v ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul a s => change ((eqM.inverse.map (u ≫ v)).hom.left.hom a) ⊗ₜ[R] s = _
                      rw [eqM.inverse.map_comp]; rfl
        | add _ _ h₁ h₂ => simp only [map_add, ModuleCat.hom_comp, LinearMap.comp_apply, h₁, h₂] }
  let M : Type u := (colimit T : ModuleCat.{u} R)
  let toCol (C : shN R Ω) : C.obj.left ⊗[R] S →ₗ[R] M := ((colimit.ι T (eqM.functor.obj
    C)).hom).comp (tMap (eqM.unitIso.app C).hom.hom.left.hom (AlgHom.id R S)).toLinearMap
  have htoCol {C₁ C₂ : shN R Ω} (f : C₁ ⟶ C₂) (x : C₁.obj.left ⊗[R] S) :
      toCol C₂ (tMap f.hom.left.hom (AlgHom.id R S) x) = toCol C₁ x := by
    have halg : (eqM.unitIso.app C₂).hom.hom.left.hom.comp f.hom.left.hom = (eqM.inverse.map
      (eqM.functor.map f)).hom.left.hom.comp (eqM.unitIso.app C₁).hom.hom.left.hom := cA (fun ψ :
      C₁ ⟶ _ ↦ ψ.hom.left.hom) (eqM.unitIso.hom.naturality f)
    have h1 : tMap (eqM.unitIso.app C₂).hom.hom.left.hom (AlgHom.id R S) (tMap f.hom.left.hom
      (AlgHom.id R S) x) = tMap (eqM.inverse.map (eqM.functor.map f)).hom.left.hom (AlgHom.id R S)
      (tMap (eqM.unitIso.app C₁).hom.hom.left.hom (AlgHom.id R S) x) := by
      rw [tensorMap_comp_apply, tensorMap_comp_apply, halg]
    change (colimit.ι T (eqM.functor.obj C₂)).hom (tMap (eqM.unitIso.app C₂).hom.hom.left.hom
      (AlgHom.id R S) (tMap f.hom.left.hom (AlgHom.id R S) x)) = (colimit.ι T (eqM.functor.obj
      C₁)).hom _
    rw [h1]; exact cH (colimit.w T (eqM.functor.map f)) _
  have hst_eq {C : shN R Ω} {b₁ b₂ : C.obj.left} (h : shSt R Ω C b₁ = shSt R Ω C b₂) :
      ∃ (D : shN R Ω) (g : C ⟶ D), g.hom.left.hom b₁ = g.hom.left.hom b₂ := by
    let hc := isColimitOfPreserves (forget (CommAlgCat.{u} R))
      (colimit.isColimit (StrictHenselization.diagram R Ω))
    let jC := eqM.functor.obj C; let x₁ := (eqM.unitIso.app C).hom.hom.left.hom b₁
    let x₂ := (eqM.unitIso.app C).hom.hom.left.hom b₂
    have h1 : (colimit.ι (StrictHenselization.diagram R Ω) jC).hom x₁ =
        (colimit.ι (StrictHenselization.diagram R Ω) jC).hom x₂ := by
      apply (ConcreteCategory.bijective_of_isIso
        (StrictHenselization.algebraIsoColimitDiagram R Ω).inv).1
      change ((StrictHenselization.algebraIsoColimitDiagram R Ω).inv.hom.comp
          (colimit.ι (StrictHenselization.diagram R Ω) jC).hom) x₁ =
        ((StrictHenselization.algebraIsoColimitDiagram R Ω).inv.hom.comp
          (colimit.ι (StrictHenselization.diagram R Ω) jC).hom) x₂
      rw [StrictHenselization.algebraIsoColimitDiagram_inv_comp_ι,
        StrictHenselization.stage_hom_apply, StrictHenselization.stage_hom_apply]; exact h
    obtain ⟨k, u, v, huv⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).mp h1
    let w := IsFiltered.coeqHom u v
    refine ⟨eqM.inverse.obj (IsFiltered.coeq u v), (eqM.unitIso.app C).hom ≫
      eqM.inverse.map (u ≫ w), ?_⟩
    have hl : ((StrictHenselization.diagram R Ω).map (u ≫ w)).hom x₁ =
        ((StrictHenselization.diagram R Ω).map (v ≫ w)).hom x₂ := by
      rw [Functor.map_comp, Functor.map_comp]
      exact cA ((StrictHenselization.diagram R Ω).map w).hom huv
    exact hl.trans (cA (fun φ : (StrictHenselization.diagram R Ω).obj jC ⟶
        (StrictHenselization.diagram R Ω).obj (IsFiltered.coeq u v) ↦ φ.hom x₂)
      (cA (StrictHenselization.diagram R Ω).map (IsFiltered.coeq_condition u v).symm))
  have hwell (a : shA R Ω) (s : S) (C₁ C₂ : shN R Ω) (b₁ : C₁.obj.left) (b₂ : C₂.obj.left) (h₁ :
    shSt R Ω C₁ b₁ = a) (h₂ : shSt R Ω C₂ b₂ = a) : toCol C₁ (b₁ ⊗ₜ[R] s) = toCol C₂ (b₂ ⊗ₜ[R] s)
    := by
    let C₃ := IsFiltered.max C₁ C₂; let f₁ : C₁ ⟶ C₃ := IsFiltered.leftToMax C₁ C₂
    let f₂ : C₂ ⟶ C₃ := IsFiltered.rightToMax C₁ C₂
    obtain ⟨D, g, hg⟩ := hst_eq (show shSt R Ω C₃ (f₁.hom.left.hom b₁) =
        shSt R Ω C₃ (f₂.hom.left.hom b₂) by
      rw [StrictHenselization.stage_hom_apply, StrictHenselization.stage_hom_apply, h₁, h₂])
    rw [← htoCol (f₁ ≫ g), ← htoCol (f₂ ≫ g)]
    change toCol D (g.hom.left.hom (f₁.hom.left.hom b₁) ⊗ₜ[R] s) =
      toCol D (g.hom.left.hom (f₂.hom.left.hom b₂) ⊗ₜ[R] s); rw [hg]
  let repF (a : shA R Ω) (s : S) : M :=
    let h := StrictHenselization.exists_stage_eq R Ω a
    toCol h.choose (h.choose_spec.choose ⊗ₜ[R] s)
  have hrepF (C : shN R Ω) (b : C.obj.left) (s : S) : repF (shSt R Ω C b) s = toCol C (b ⊗ₜ[R] s)
    := hwell _ s _ C _ b (StrictHenselization.exists_stage_eq R Ω _).choose_spec.choose_spec rfl
  let bil : shA R Ω →ₗ[R] S →ₗ[R] M :=
    { toFun a :=
        { toFun := repF a
          map_add' _ _ := by dsimp only [repF]; rw [TensorProduct.tmul_add, map_add]
          map_smul' _ _ := by dsimp only [repF]; rw [TensorProduct.tmul_smul, map_smul]; rfl }
      map_add' a₁ a₂ := LinearMap.ext fun s ↦ by
        change repF (a₁ + a₂) s = repF a₁ s + repF a₂ s
        obtain ⟨C₁, b₁, h₁⟩ := StrictHenselization.exists_stage_eq R Ω a₁
        obtain ⟨C₂, b₂, h₂⟩ := StrictHenselization.exists_stage_eq R Ω a₂; rw [← h₁, ← h₂]
        let C := IsFiltered.max C₁ C₂; let f₁ : C₁ ⟶ C := IsFiltered.leftToMax C₁ C₂
        let f₂ : C₂ ⟶ C := IsFiltered.rightToMax C₁ C₂
        let c₁ := f₁.hom.left.hom b₁; let c₂ := f₂.hom.left.hom b₂
        have hc₁ : shSt R Ω C c₁ = shSt R Ω C₁ b₁ := StrictHenselization.stage_hom_apply R Ω f₁ b₁
        have hc₂ : shSt R Ω C c₂ = shSt R Ω C₂ b₂ := StrictHenselization.stage_hom_apply R Ω f₂ b₂
        have h12 : shSt R Ω C (c₁ + c₂) = shSt R Ω C₁ b₁ + shSt R Ω C₂ b₂ := by
          rw [map_add, hc₁, hc₂]
        calc repF _ s = repF (shSt R Ω C (c₁ + c₂)) s := cA (repF · s) h12.symm
          _ = toCol C ((c₁ + c₂) ⊗ₜ[R] s) := hrepF C (c₁ + c₂) s
          _ = toCol C (c₁ ⊗ₜ[R] s) + toCol C (c₂ ⊗ₜ[R] s) := by rw [TensorProduct.add_tmul, map_add]
          _ = repF (shSt R Ω C c₁) s + repF (shSt R Ω C c₂) s := by rw [hrepF, hrepF]
          _ = repF _ s + repF _ s := by rw [hc₁, hc₂]
      map_smul' r a := LinearMap.ext fun s ↦ by
        change repF (r • a) s = r • repF a s
        obtain ⟨C, b, h⟩ := StrictHenselization.exists_stage_eq R Ω a; rw [← h]
        calc repF (r • shSt R Ω C b) s = repF (shSt R Ω C (r • b)) s :=
              cA (repF · s) (map_smul (shSt R Ω C) r b).symm
          _ = toCol C ((r • b) ⊗ₜ[R] s) := hrepF C (r • b) s
          _ = r • toCol C (b ⊗ₜ[R] s) := by rw [← TensorProduct.smul_tmul', map_smul]
          _ = r • repF (shSt R Ω C b) s := cA (r • ·) (hrepF C b s).symm }
  have hΦ (C : shN R Ω) (x : C.obj.left ⊗[R] S) :
      TensorProduct.lift bil (tMap (shSt R Ω C) (AlgHom.id R S) x) = toCol C x := by
    induction x using TensorProduct.inductionOn with
    | tmul b s => exact hrepF C b s
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hcol0 : colimit.ι T (eqM.functor.obj B)
      (tMap (eqM.unitIso.app B).hom.hom.left.hom (AlgHom.id R S) z) = 0 := by
    change toCol B z = 0; rw [← hΦ B z, hz, map_zero]
  let hc := isColimitOfPreserves (forget (ModuleCat.{u} R)) (colimit.isColimit T)
  have h1 : ((forget (ModuleCat.{u} R)).mapCocone (colimit.cocone T)).ι.app (eqM.functor.obj B)
        (tMap (eqM.unitIso.app B).hom.hom.left.hom (AlgHom.id R S) z) =
      ((forget (ModuleCat.{u} R)).mapCocone (colimit.cocone T)).ι.app (eqM.functor.obj B) 0 := by
    change colimit.ι T (eqM.functor.obj B) _ = colimit.ι T (eqM.functor.obj B) 0
    rw [hcol0, map_zero]
  obtain ⟨k, u, v, huv⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hc).mp h1
  let w := IsFiltered.coeqHom u v
  refine ⟨eqM.inverse.obj (IsFiltered.coeq u v), (eqM.unitIso.app B).hom ≫
    eqM.inverse.map (u ≫ w), ?_⟩
  rw [show tMap ((eqM.unitIso.app B).hom ≫ eqM.inverse.map (u ≫ w)).hom.left.hom (AlgHom.id R S) z
    = (T.map (u ≫ w)).hom (tMap (eqM.unitIso.app B).hom.hom.left.hom (AlgHom.id R S) z) from
    (tensorMap_comp_apply ..).symm, T.map_comp]
  have huv' : (T.map u).hom (tMap (eqM.unitIso.app B).hom.hom.left.hom (AlgHom.id R S) z) =
      (T.map v).hom 0 := huv
  change (T.map w).hom ((T.map u).hom _) = 0; rw [huv']
  change (T.map (v ≫ w)).hom 0 = 0; exact map_zero _

/-- Any finite family of elements in `B ⊗_R S` vanishing in `A^sh ⊗_R S` already vanishes at a
finite étale neighbourhood stage `C` over `B`. -/
theorem strictHenselization_exists_stage_tensor_finset_eq_zero {R Ω S : Type u} [CommRing R] [Field
  Ω] [Algebra R Ω] [CommRing S] [Algebra R S] {ι : Type*} :
    ∀ (s : Finset ι) (B : StrictHenselization.Neighbourhood R Ω) (z : ι → B.obj.left ⊗[R] S),
      (∀ i ∈ s, Algebra.TensorProduct.map (StrictHenselization.stage R Ω B) (AlgHom.id R S) (z i)
        = 0) → ∃ (C : StrictHenselization.Neighbourhood R Ω) (f : B ⟶ C),
      ∀ i ∈ s, Algebra.TensorProduct.map f.hom.left.hom (AlgHom.id R S) (z i) = 0 := by
  classical
  intro s; induction s using Finset.induction with
  | empty => exact fun B _ _ ↦ ⟨B, 𝟙 B, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a t _ ih =>
    intro B z hz
    obtain ⟨C₁, f₁, hf₁⟩ := exists_stage_tensor_eq_zero B (z a) (hz a (Finset.mem_insert_self a t))
    let z' (i : ι) := tMap f₁.hom.left.hom (AlgHom.id R S) (z i)
    have hz' (i : ι) (hi : i ∈ t) : tMap (shSt R Ω C₁) (AlgHom.id R S) (z' i) = 0 := by
      rw [tensorMap_comp_apply, show (shSt R Ω C₁).comp f₁.hom.left.hom =
        shSt R Ω B from StrictHenselization.stage_naturality R Ω f₁]
      exact hz i (Finset.mem_insert_of_mem hi)
    obtain ⟨C₂, f₂, hf₂⟩ := ih C₁ z' hz'; refine ⟨C₂, f₁ ≫ f₂, fun i hi ↦ ?_⟩
    rw [show tMap (f₁ ≫ f₂).hom.left.hom (AlgHom.id R S) (z i) =
      tMap f₂.hom.left.hom (AlgHom.id R S) (z' i) from (tensorMap_comp_apply ..).symm]
    rcases Finset.mem_insert.mp hi with rfl | hit
    · rw [show z' i = 0 from hf₁, map_zero]
    · exact hf₂ i hit

/-- Any finite family of elements in `A^sh ⊗_R S` lifts to `B ⊗_R S` at some finite étale
neighbourhood stage `B` above `B₀`. -/
theorem strictHenselization_exists_stage_tensor_family {R Ω S : Type u} [CommRing R] [Field Ω]
  [Algebra R Ω] [CommRing S] [Algebra R S] (B₀ : StrictHenselization.Neighbourhood R Ω) {ι : Type*}
  [Finite ι] (x : ι → StrictHenselization.algebra R Ω ⊗[R] S) : ∃ (B :
  StrictHenselization.Neighbourhood R Ω) (_ : B₀ ⟶ B) (y : ι → B.obj.left ⊗[R] S), ∀ i,
  Algebra.TensorProduct.map (StrictHenselization.stage R Ω B) (AlgHom.id R S) (y i) = x i := by
  classical
  cases nonempty_fintype ι; choose s hs using fun i ↦ TensorProduct.exists_finset (x i)
  have _ : Finite (Σ i : ι, s i) := inferInstance
  obtain ⟨B₁, a, ha⟩ := StrictHenselization.exists_stage_family R Ω (fun p : Σ i : ι, s i ↦ p.2.1.1)
  let B := IsFiltered.max B₀ B₁; let f₁ : B₁ ⟶ B := IsFiltered.rightToMax B₀ B₁
  refine ⟨B, IsFiltered.leftToMax B₀ B₁, fun i ↦ ∑ p ∈ (s i).attach,
    (f₁.hom.left.hom (a ⟨i, p⟩)) ⊗ₜ[R] p.1.2, fun i ↦ ?_⟩
  rw [map_sum, hs i]
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans (Finset.sum_attach (s i) fun q ↦ q.1 ⊗ₜ[R] q.2)
  change (shSt R Ω B (f₁.hom.left.hom (a ⟨i, p⟩))) ⊗ₜ[R] p.1.2 = _
  rw [StrictHenselization.stage_hom_apply, ha ⟨i, p⟩]

/-- The étale `Y`-scheme `Spec B ⟶ U₀ ↪ Y` attached to a strict Henselization neighbourhood
`B` over an affine open `U₀ ⊆ Y`. -/
@[expose] def strictHenselizationNbhdEtale {Y : Scheme.{u}} (U₀ : Y.Opens) (hU₀ : IsAffineOpen U₀)
  {Ω : Type u}
    [Field Ω] [Algebra Γ(Y, U₀) Ω] (B : StrictHenselization.Neighbourhood Γ(Y, U₀) Ω) : Y.Etale :=
  have _ : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U₀) B.obj.left))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr B.etale)
  Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap Γ(Y,
    U₀) B.obj.left)) ≫ hU₀.isoSpec.inv ≫ U₀.ι)

/-- Canonical isomorphism `Spec(B ⊗_R S) ≅ (f.smallEtaleBaseChange.obj W).left` over an affine
open `U₀ ⊆ Y` with affine preimage `f ⁻¹ᵁ U₀`. -/
@[expose] def affineEtalePullbackSpecIso {X Y : Scheme.{u}} (f : X ⟶ Y) (U₀ : Y.Opens) (hU₀ :
  IsAffineOpen U₀) (hXU₀ : IsAffineOpen (f ⁻¹ᵁ U₀)) {Ω : Type u} [Field Ω] [Algebra Γ(Y, U₀) Ω]
    (B : StrictHenselization.Neighbourhood Γ(Y, U₀) Ω) :
    let _ : Algebra Γ(Y, U₀) Γ(X, f ⁻¹ᵁ U₀) := (f.app U₀).hom.toAlgebra
    let W : Y.Etale := strictHenselizationNbhdEtale U₀ hU₀ B
    { e : Spec (.of (B.obj.left ⊗[Γ(Y, U₀)] Γ(X, f ⁻¹ᵁ U₀))) ≅ (f.smallEtaleBaseChange.obj W).left
      // e.hom ≫ (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫ pullback.fst
      W.hom f = Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : B.obj.left
      →+* B.obj.left ⊗[Γ(Y, U₀)] Γ(X, f ⁻¹ᵁ U₀))) ∧ e.hom ≫ (Comma.leftIso
      (f.smallEtaleBaseChangeCompForgetIso.app W)).hom ≫ pullback.snd W.hom f = Spec.map
      (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom : Γ(X, f ⁻¹ᵁ U₀) →+*
      B.obj.left ⊗[Γ(Y, U₀)] Γ(X, f ⁻¹ᵁ U₀))) ≫ hXU₀.isoSpec.inv ≫ (f ⁻¹ᵁ U₀).ι } := by
  let R := Γ(Y, U₀); let S := Γ(X, f ⁻¹ᵁ U₀)
  let fR : CommRingCat.of R ⟶ CommRingCat.of S := f.app U₀; let _ : Algebra R S := fR.hom.toAlgebra
  let W : Y.Etale := strictHenselizationNbhdEtale U₀ hU₀ B
  let fU : ((f ⁻¹ᵁ U₀ : X.Opens) : Scheme.{u}) ⟶ (U₀ : Scheme.{u}) := f.resLE U₀ (f ⁻¹ᵁ U₀) le_rfl
  have hfU_ι : fU ≫ U₀.ι = (f ⁻¹ᵁ U₀).ι ≫ f := f.resLE_comp_ι le_rfl
  have hXU₀_spec : hXU₀.isoSpec.inv ≫ fU ≫ hU₀.isoSpec.hom = Spec.map fR := by
    rw [← cancel_mono hU₀.fromSpec, assoc, assoc, hU₀.isoSpec_hom, hU₀.toSpecΓ_fromSpec]
    have h1 := IsAffineOpen.SpecMap_appLE_fromSpec f hU₀ hXU₀ le_rfl
    have h2 : f.appLE U₀ (f ⁻¹ᵁ U₀) le_rfl = fR := by
      change f.app U₀ ≫ X.presheaf.map (𝟙 (op (f ⁻¹ᵁ U₀))) = f.app U₀
      rw [CategoryTheory.Functor.map_id, comp_id]
    rw [h2] at h1; rw [h1, IsAffineOpen.fromSpec, assoc]
    exact congrArg (hXU₀.isoSpec.inv ≫ ·) hfU_ι
  let gB : Spec (.of B.obj.left) ⟶ (U₀ : Scheme.{u}) :=
    Spec.map (CommRingCat.ofHom (algebraMap R B.obj.left)) ≫ hU₀.isoSpec.inv
  have hWhom : W.hom = gB ≫ U₀.ι := rfl
  let lift_c (c : PullbackCone W.hom f) : c.pt ⟶ pullback gB fU :=
    pullback.lift c.fst (IsOpenImmersion.lift (f ⁻¹ᵁ U₀).ι c.snd (by
      rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩; change f (c.snd x) ∈ U₀
      have hfx : f (c.snd x) = W.hom (c.fst x) := (Scheme.Hom.comp_apply ..).symm.trans
        ((congrArg (fun k : _ ⟶ Y ↦ k x) c.condition.symm).trans (Scheme.Hom.comp_apply ..))
      rw [hfx]; exact (hU₀.isoSpec.inv _).2))
      ((cancel_mono U₀.ι).mp <| by
        rw [assoc, hfU_ι, ← assoc, IsOpenImmersion.lift_fac]; exact c.condition)
  have hpb : IsPullback (pullback.fst gB fU) (pullback.snd gB fU ≫ (f ⁻¹ᵁ U₀).ι) W.hom f :=
    IsPullback.of_isLimit (c := PullbackCone.mk (pullback.fst gB fU)
      (pullback.snd gB fU ≫ (f ⁻¹ᵁ U₀).ι) <| by
        rw [hWhom, assoc (pullback.snd gB fU), ← hfU_ι, ← assoc, pullback.condition, assoc])
      (PullbackCone.IsLimit.mk _ lift_c (fun _ ↦ pullback.lift_fst ..) (fun c ↦ (assoc
        ..).symm.trans <| (congrArg (· ≫ (f ⁻¹ᵁ U₀).ι) (pullback.lift_snd ..)).trans
        (IsOpenImmersion.lift_fac ..)) fun c m h1 h2 ↦ pullback.hom_ext (h1.trans
        (pullback.lift_fst ..).symm) ((cancel_mono (f ⁻¹ᵁ U₀).ι).mp <| (assoc ..).trans <| h2.trans
        <| (IsOpenImmersion.lift_fac ..).symm.trans <| (congrArg (· ≫ (f ⁻¹ᵁ U₀).ι)
        (pullback.lift_snd ..).symm).trans (assoc ..)))
  let ePB : pullback gB fU ≅ pullback (Spec.map (CommRingCat.ofHom (algebraMap R B.obj.left)))
    (Spec.map fR) := asIso (pullback.map _ _ _ _ (𝟙 _) hXU₀.isoSpec.hom hU₀.isoSpec.hom (by rw
    [id_comp, assoc, Iso.inv_hom_id, comp_id]) (by rw [← hXU₀_spec]; simp))
  let e1 := (pullbackSpecIso R B.obj.left S).symm ≪≫ ePB.symm
  let e2 := ((IsPullback.of_hasPullback W.hom f).isoIsPullback _ _ hpb).symm
  let e3 := (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app W)).symm
  have h3 : e3.hom ≫ (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app W)).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  refine ⟨e1 ≪≫ e2 ≪≫ e3, ?_, ?_⟩
  · have h2 : e2.hom ≫ pullback.fst W.hom f = pullback.fst gB fU :=
      (IsPullback.of_hasPullback W.hom f).isoIsPullback_inv_fst _ _ hpb
    have hp : ePB.inv ≫ pullback.fst gB fU = pullback.fst _ _ := by
      rw [Iso.inv_comp_eq]; exact (pullback.lift_fst ..).symm.trans (comp_id _).symm
    exact (assoc ..).trans <| (assoc ..).trans <| (congrArg (e1.hom ≫ ·) <| (assoc ..).trans <|
      (congrArg (e2.hom ≫ ·) <| (assoc ..).symm.trans <| (congrArg (· ≫ pullback.fst W.hom f)
      h3).trans (id_comp _)).trans h2).trans ((assoc ..).trans ((congrArg (_ ≫ ·) hp).trans
      (pullbackSpecIso_inv_fst ..)))
  · have h2 : e2.hom ≫ pullback.snd W.hom f = pullback.snd gB fU ≫ (f ⁻¹ᵁ U₀).ι :=
      (IsPullback.of_hasPullback W.hom f).isoIsPullback_inv_snd _ _ hpb
    have hp : ePB.inv ≫ pullback.snd gB fU = pullback.snd _ _ ≫ hXU₀.isoSpec.inv := by
      rw [Iso.inv_comp_eq, ← assoc, Iso.eq_comp_inv]; exact (pullback.lift_snd ..).symm
    exact (assoc ..).trans <| (assoc ..).trans <| (congrArg (e1.hom ≫ ·) <| (assoc ..).trans <|
      (congrArg (e2.hom ≫ ·) <| (assoc ..).symm.trans <| (congrArg (· ≫ pullback.snd W.hom f)
      h3).trans (id_comp _)).trans h2).trans ((assoc ..).trans <| (congrArg
      ((pullbackSpecIso R B.obj.left S).inv ≫ ·) <| (assoc ..).symm.trans (congrArg
      (· ≫ (f ⁻¹ᵁ U₀).ι) hp)).trans <| (assoc ..).symm.trans <| (congrArg (· ≫ (f ⁻¹ᵁ U₀).ι)
      (pullbackSpecIso_inv_snd_assoc ..)).trans (assoc ..))

/-- Naturality of `affineEtalePullbackSpecIso` along morphisms `B₁ ⟶ B₂` of strict
Henselization neighbourhoods. -/
theorem affineEtalePullbackSpecIso_naturality {X Y : Scheme.{u}} (f : X ⟶ Y) (U₀ : Y.Opens)
    (hU₀ : IsAffineOpen U₀) (hXU₀ : IsAffineOpen (f ⁻¹ᵁ U₀)) {Ω : Type u} [Field Ω]
    [Algebra Γ(Y, U₀) Ω] {B₁ B₂ : StrictHenselization.Neighbourhood Γ(Y, U₀) Ω} (φB : B₁ ⟶ B₂) :
    let R := Γ(Y, U₀); let S := Γ(X, f ⁻¹ᵁ U₀); let _ : Algebra R S := (f.app U₀).hom.toAlgebra
    let W_of (B : StrictHenselization.Neighbourhood R Ω) : Y.Etale :=
      strictHenselizationNbhdEtale U₀ hU₀ B
    let mapW : W_of B₂ ⟶ W_of B₁ :=
      MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom φB.hom.left.hom.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom φB.hom.left.hom.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap R B₁.obj.left)) ≫ hU₀.isoSpec.inv ≫ U₀.ι =
          Spec.map (CommRingCat.ofHom (algebraMap R B₂.obj.left)) ≫ hU₀.isoSpec.inv ≫ U₀.ι
        rw [← Spec.map_comp_assoc]; congr 2
        exact CommRingCat.hom_ext (RingHom.ext fun r ↦ φB.hom.left.hom.commutes r))
    (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B₂).1.hom ≫ (f.smallEtaleBaseChange.map mapW).left =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map φB.hom.left.hom
        (AlgHom.id R S)).toRingHom) ≫ (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B₁).1.hom := by
  let R := Γ(Y, U₀); let S := Γ(X, f ⁻¹ᵁ U₀); let _ : Algebra R S := (f.app U₀).hom.toAlgebra
  let W_of (B : shN R Ω) : Y.Etale := strictHenselizationNbhdEtale U₀ hU₀ B
  let mapW : W_of B₂ ⟶ W_of B₁ := hMk (Spec.map (crH φB.hom.left.hom.toRingHom)) (by
    change Spec.map (crH φB.hom.left.hom.toRingHom) ≫ Spec.map (crH (algebraMap R B₁.obj.left)) ≫
      hU₀.isoSpec.inv ≫ U₀.ι = Spec.map (crH (algebraMap R B₂.obj.left)) ≫ hU₀.isoSpec.inv ≫ U₀.ι
    rw [← Spec.map_comp_assoc]; congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦ φB.hom.left.hom.commutes r))
  let cI (B : shN R Ω) := (Comma.leftIso (f.smallEtaleBaseChangeCompForgetIso.app (W_of B))).hom
  let eZ₁ := (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B₁).1
  let eZ₂ := (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B₂).1
  let mB := Spec.map (crH (tMap φB.hom.left.hom (AlgHom.id R S)).toRingHom)
  have hnat := cA (·.left) (f.smallEtaleBaseChangeCompForgetIso.hom.naturality mapW)
  apply (cancel_mono (cI B₁)).mp; apply pullback.hom_ext
  · have h1 : (f.smallEtaleBaseChange.map mapW).left ≫ cI B₁ ≫ pullback.fst (W_of B₁).hom f =
        cI B₂ ≫ pullback.fst (W_of B₂).hom f ≫ mapW.left :=
      (assoc ..).symm.trans <| (cA (· ≫ pullback.fst (W_of B₁).hom f) hnat).trans <|
        (assoc ..).trans (cA (_ ≫ ·) (pullback.lift_fst ..))
    have hL : (eZ₂.hom ≫ (f.smallEtaleBaseChange.map mapW).left) ≫ cI B₁ ≫
        pullback.fst (W_of B₁).hom f = Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom :
        B₂.obj.left →+* B₂.obj.left ⊗[R] S)) ≫ mapW.left :=
      (assoc ..).trans <| (cA (eZ₂.hom ≫ ·) h1).trans <| (assoc ..).symm.trans <|
        (assoc ..).symm.trans <| cA (· ≫ mapW.left) (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀
        B₂).2.1
    have hR : (mB ≫ eZ₁.hom) ≫ cI B₁ ≫ pullback.fst (W_of B₁).hom f = mB ≫ Spec.map (crH
        (Algebra.TensorProduct.includeLeftRingHom : B₁.obj.left →+* B₁.obj.left ⊗[R] S)) :=
      (assoc ..).trans (cA (mB ≫ ·) (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B₁).2.1)
    have hMid : Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom : B₂.obj.left →+*
        B₂.obj.left ⊗[R] S)) ≫ mapW.left = mB ≫ Spec.map (crH
        (Algebra.TensorProduct.includeLeftRingHom : B₁.obj.left →+* B₁.obj.left ⊗[R] S)) := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      exact cA Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
    exact (assoc ..).trans (hL.trans (hMid.trans (hR.symm.trans (assoc ..).symm)))
  · have h2 : (f.smallEtaleBaseChange.map mapW).left ≫ cI B₁ ≫ pullback.snd (W_of B₁).hom f =
        cI B₂ ≫ pullback.snd (W_of B₂).hom f :=
      (assoc ..).symm.trans <| (cA (· ≫ pullback.snd (W_of B₁).hom f) hnat).trans <|
        (assoc ..).trans (cA (_ ≫ ·) (pullback.lift_snd ..))
    have hL : (eZ₂.hom ≫ (f.smallEtaleBaseChange.map mapW).left) ≫ cI B₁ ≫
        pullback.snd (W_of B₁).hom f = Spec.map (crH (Algebra.TensorProduct.includeRight.toRingHom :
        S →+* B₂.obj.left ⊗[R] S)) ≫ hXU₀.isoSpec.inv ≫ (f ⁻¹ᵁ U₀).ι :=
      (assoc ..).trans <| (cA (eZ₂.hom ≫ ·) h2).trans
        (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B₂).2.2
    have hR : (mB ≫ eZ₁.hom) ≫ cI B₁ ≫ pullback.snd (W_of B₁).hom f = mB ≫ Spec.map (crH
        (Algebra.TensorProduct.includeRight.toRingHom : S →+* B₁.obj.left ⊗[R] S)) ≫
        hXU₀.isoSpec.inv ≫ (f ⁻¹ᵁ U₀).ι :=
      (assoc ..).trans (cA (mB ≫ ·) (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B₁).2.2)
    have hsp : Spec.map (crH (Algebra.TensorProduct.includeRight.toRingHom : S →+* B₂.obj.left
        ⊗[R] S)) = mB ≫ Spec.map (crH (Algebra.TensorProduct.includeRight.toRingHom : S →+*
        B₁.obj.left ⊗[R] S)) := by
      change Spec.map _ = Spec.map _ ≫ Spec.map _; rw [← Spec.map_comp]
      exact cA Spec.map (CommRingCat.hom_ext (RingHom.ext fun s ↦ by
        change (1 : B₂.obj.left) ⊗ₜ[R] s = (φB.hom.left.hom 1) ⊗ₜ[R] s; rw [map_one]))
    exact (assoc ..).trans (hL.trans (((cA (· ≫ hXU₀.isoSpec.inv ≫ (f ⁻¹ᵁ U₀).ι) hsp).trans
      (assoc ..)).trans (hR.symm.trans (assoc ..).symm)))

private lemma exists_fin_affine_lift_of_epi {X : Scheme.{u}} {F G : EtSh X} (α : F ⟶ G) [Epi α] (Z₀
  : X.Etale) [CompactSpace Z₀.left] (s₀ : G.obj.obj (op Z₀)) : ∃ (m : ℕ) (Uf : Fin m → X.Etale) (_
  : ∀ k, IsAffine (Uf k).left) (hf : ∀ k, Uf k ⟶ Z₀) (tf : ∀ k, F.obj.obj (op (Uf k))), (∀ z :
  Z₀.left, ∃ k u, (hf k).left u = z) ∧ ∀ k, α.hom.app (op (Uf k)) (tf k) = G.obj.map (hf k).op s₀
  := by
  classical
  have hcov_pt (z : Z₀.left) : ∃ (U : X.Etale) (_ : IsAffine U.left) (h : U ⟶ Z₀) (u : U.left)
      (t : F.obj.obj (op U)), h.left u = z ∧ α.hom.app (op U) t = G.obj.map h.op s₀ := by
    let Ωz := SeparableClosure (Z₀.left.residueField z); let zBar : Spec (.of Ωz) ⟶ Z₀.left :=
      Spec.map (crH (algebraMap (Z₀.left.residueField z) Ωz)) ≫ Z₀.left.fromSpecResidueField z
    let Φz : X.smallEtaleTopology.Point := Scheme.pointSmallEtale (zBar ≫ Z₀.hom)
    let φZ₀ : Φz.fiber.obj Z₀ := Over.homMk zBar rfl
    obtain ⟨g, hg⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
      (inferInstance : Epi (Φz.sheafFiber.map α)) (Φz.toPresheafFiber Z₀ φZ₀ G.obj s₀)
    obtain ⟨T, φT, tT, rfl⟩ := Φz.toPresheafFiber_jointly_surjective (P := _) g
    have heq_st : Φz.toPresheafFiber T φT G.obj (α.hom.app (op T) tT) = Φz.toPresheafFiber Z₀ φZ₀
      G.obj s₀ := (Φz.toPresheafFiber_naturality_apply α.hom T φT tT).symm.trans hg
    have _ : Etale T.hom := T.prop; have _ : Etale Z₀.hom := Z₀.prop
    let P0 : X.Etale := etMk (pullback.fst T.hom Z₀.hom ≫ T.hom)
    let a0 : P0 ⟶ T := hMk (pullback.fst T.hom Z₀.hom) rfl
    let b0 : P0 ⟶ Z₀ := hMk (pullback.snd T.hom Z₀.hom) pullback.condition.symm
    let φP0 : Φz.fiber.obj P0 := Over.homMk (pullback.lift φT.left φZ₀.left
      ((overW φT).trans (overW φZ₀).symm)) <|
        (assoc _ _ T.hom).symm.trans <| (cA (· ≫ T.hom) (pullback.lift_fst ..)).trans (overW φT)
    have hP0_eq : Φz.toPresheafFiber P0 φP0 G.obj (G.obj.map a0.op (α.hom.app (op T) tT)) =
        Φz.toPresheafFiber P0 φP0 G.obj (G.obj.map b0.op s₀) := by
      have ha0 := cH (Φz.toPresheafFiber_w (P := G.obj) a0 φP0) (α.hom.app (op T) tT)
      have hb0 := cH (Φz.toPresheafFiber_w (P := G.obj) b0 φP0) s₀
      rw [show Φz.fiber.map a0 φP0 = φT from omExt (pullback.lift_fst ..), cAp] at ha0
      rw [show Φz.fiber.map b0 φP0 = φZ₀ from omExt (pullback.lift_snd ..), cAp] at hb0
      exact ha0.trans (heq_st.trans hb0.symm)
    obtain ⟨W, c, φW, hφW, hc⟩ := (Φz.toPresheafFiber_eq_iff' P0 φP0 _ _).mp hP0_eq
    let a : W ⟶ T := c ≫ a0; let b : W ⟶ Z₀ := c ≫ b0; have hb : Φz.fiber.map b φW = φZ₀ := by
      rw [Φz.fiber.map_comp]; change Φz.fiber.map b0 (Φz.fiber.map c φW) = _
      rw [hφW]; exact omExt (pullback.lift_snd ..)
    have hab : G.obj.map a.op (α.hom.app (op T) tT) = G.obj.map b.op s₀ := by
      simpa only [a, b, op_comp, G.obj.map_comp, cAp] using hc
    let w : W.left := φW.left (closedPoint Ωz); obtain ⟨Uw, hUw, hwUw, -⟩ :=
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top w)
    let U : X.Etale := etMk (Uw.ι ≫ W.hom); let ιU : U ⟶ W := hMk Uw.ι rfl
    have hbw : b.left w = z := (cA (fun k : Spec (.of Ωz) ⟶ Z₀.left ↦ k (closedPoint Ωz)) (cA
      (·.left) hb)).trans (Scheme.fromSpecResidueField_apply z _)
    refine ⟨U, hUw, ιU ≫ b, ⟨w, hwUw⟩, F.obj.map (ιU ≫ a).op tT, hbw, ?_⟩
    have h1 := cH (α.hom.naturality ιU.op) (F.obj.map a.op tT)
    have h2 : α.hom.app (op W) (F.obj.map a.op tT) = G.obj.map b.op s₀ :=
      (cH (α.hom.naturality a.op) tT).trans hab
    rw [op_comp, F.obj.map_comp, cAp, ← cAp, h1, cAp, h2, ← cAp, ← G.obj.map_comp, ← op_comp]
  choose Uz hUz hz uz tz hzu hαz using hcov_pt
  obtain ⟨fin, hfin⟩ := CompactSpace.elim_nhds_subcover (fun z : Z₀.left ↦ Set.range (hz z).left)
    (fun z ↦ (hz z).left.isOpenMap.isOpen_range.mem_nhds ⟨uz z, hzu z⟩)
  let eFin : Fin fin.card ≃ fin := (Fintype.equivFinOfCardEq (Fintype.card_coe fin)).symm
  refine ⟨fin.card, fun k ↦ Uz (eFin k).1, fun k ↦ hUz (eFin k).1, fun k ↦ hz (eFin k).1,
    fun k ↦ tz (eFin k).1, fun z ↦ ?_, fun k ↦ hαz (eFin k).1⟩
  obtain ⟨w, hw, u, hu⟩ := Set.mem_iUnion₂.mp (show z ∈ ⋃ w ∈ fin, Set.range (hz w).left by
    rw [hfin]; trivial)
  obtain ⟨k, hk⟩ := eFin.surjective ⟨w, hw⟩; have hkw : (eFin k).1 = w := cA Subtype.val hk
  subst hkw; exact ⟨k, u, hu⟩

private lemma exists_etale_lift_of_pi_quotient {X : Scheme.{u}} {F G : EtSh X} (α : F ⟶ G) {Z₀ Z₁ :
  X.Etale} (gZ : Z₁ ⟶ Z₀) (s₀ : G.obj.obj (op Z₀)) {m : ℕ} (Uf : Fin m → X.Etale) (hUf_aff : ∀ k,
  IsAffine (Uf k).left) (hf : ∀ k, Uf k ⟶ Z₀) (tf : ∀ k, F.obj.obj (op (Uf k))) (hαf : ∀ k,
  α.hom.app (op (Uf k)) (tf k) = G.obj.map (hf k).op s₀) {n : ℕ} (Q : Fin n → Type u) [∀ i,
  CommRing (Q i)] (eSpecPi : Spec (.of (∀ i, Q i)) ≅ Z₁.left) (ki : Fin n → Fin m) (ψQ : ∀ i, Γ((Uf
  (ki i)).left, ⊤) →+* Q i) (hsq_Q : ∀ i, (Spec.map (crH (ψQ i)) ≫ (@Scheme.isoSpec (Uf (ki
  i)).left (hUf_aff (ki i))).inv) ≫ (hf (ki i)).left = (Spec.map (crH (Pi.evalRingHom Q i)) ≫
  eSpecPi.hom) ≫ gZ.left) : ∃ t₁ : F.obj.obj (op Z₁), α.hom.app (op Z₁) t₁ = G.obj.map gZ.op s₀ :=
  by
  let πQ (i : Fin n) := Spec.map (crH (Pi.evalRingHom Q i)); let Oi (i : Fin n) : X.Etale :=
    have _ := (isOpenImmersion_spec_pi_eval Q i).1; have _ : Etale Z₁.hom := Z₁.prop
    etMk ((πQ i ≫ eSpecPi.hom) ≫ Z₁.hom)
  let fi_Q (i : Fin n) : Oi i ⟶ Z₁ := hMk (πQ i ≫ eSpecPi.hom) rfl
  have hcov_Q : ⋃ i : Fin n, Set.range (fi_Q i).left = Set.univ := by
    ext z; simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    let p := eSpecPi.inv z
    have ⟨i, hi⟩ : ∃ i : Fin n, (Pi.single i (1 : Q i) : ∀ k, Q k) ∉ p.asIdeal := by
      by_contra! hall
      have hsum1 : (∑ i : Fin n, (Pi.single i (1 : Q i) : ∀ k, Q k)) = 1 :=
        funext fun k ↦ by simp [Finset.sum_apply]
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr <|
        hsum1 ▸ p.asIdeal.sum_mem fun i _ ↦ hall i)
    obtain ⟨q₀, hq₀⟩ := ((isOpenImmersion_spec_pi_eval Q i).2 p).mpr hi
    have hinv : eSpecPi.hom (eSpecPi.inv z) = z :=
      (Scheme.Hom.comp_apply eSpecPi.inv eSpecPi.hom z).symm.trans (by rw [Iso.inv_hom_id]; rfl)
    exact ⟨i, q₀, (Scheme.Hom.comp_apply (πQ i) eSpecPi.hom q₀).symm.trans <|
      (cA eSpecPi.hom hq₀).trans hinv⟩
  have hdisj_Q {i j : Fin n} (hij : i ≠ j) : IsEmpty (pullback (fi_Q i) (fi_Q j)).left :=
    ⟨fun w ↦ by
    let p₁ := (pullback.fst (fi_Q i) (fi_Q j)).left w
    let p₂ := (pullback.snd (fi_Q i) (fi_Q j)).left w; have hpeq : πQ i p₁ = πQ j p₂ := by
      have h1 := cA eSpecPi.inv ((Scheme.Hom.comp_apply ..).symm.trans <|
        (cA (fun k : _ ⟶ Z₁ ↦ k.left w) (pullback.condition (f := fi_Q i) (g := fi_Q j))).trans
        (Scheme.Hom.comp_apply ..))
      have h2 (q : Spec (.of (∀ i, Q i))) : eSpecPi.inv (eSpecPi.hom q) = q :=
        (Scheme.Hom.comp_apply eSpecPi.hom eSpecPi.inv q).symm.trans (by rw [Iso.hom_inv_id]; rfl)
      change eSpecPi.inv (eSpecPi.hom (πQ i p₁)) = eSpecPi.inv (eSpecPi.hom (πQ j p₂)) at h1
      rwa [h2, h2] at h1
    have hmul0 : (Pi.single i (1 : Q i) : ∀ k, Q k) * Pi.single j 1 = 0 :=
      funext fun k ↦ by by_cases hki : k = i <;> simp [hki, hij.symm]
    exact (PrimeSpectrum.isPrime _).mem_or_mem (hmul0.symm ▸ Ideal.zero_mem _) |>.elim
      (((isOpenImmersion_spec_pi_eval Q i).2 _).mp ⟨p₁, rfl⟩)
      (((isOpenImmersion_spec_pi_eval Q j).2 _).mp ⟨p₂, hpeq.symm⟩)⟩
  let lift_i (i : Fin n) : Oi i ⟶ Uf (ki i) := hMk (Spec.map (crH (ψQ i)) ≫ (@Scheme.isoSpec (Uf
    (ki i)).left (hUf_aff (ki i))).inv) <| (cA (_ ≫ ·) (Over.w (hf (ki i)).hom).symm).trans <|
    (assoc ..).symm.trans <| (cA (· ≫ Z₀.hom) (hsq_Q i)).trans <| (assoc ..).trans <| cA ((fi_Q
    i).left ≫ ·) (Over.w gZ.hom)
  have hshF (H : EtSh X) : Presieve.IsSheafFor (H.obj ⋙ forget Ab.{u}) (Presieve.ofArrows Oi fi_Q)
    := (Presieve.isSheafFor_comp_forget_addCommGrpCat_iff _ H.obj).mpr fun E ↦
    (Presieve.isSheafFor_iff_generate _).2 (H.property E.unop _
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff _).mpr hcov_Q))
  obtain ⟨t₁, ht₁, -⟩ := (Presieve.isSheafFor_arrows_iff_pullbacks (F.obj ⋙ forget Ab.{u})
    fi_Q).mp (hshF F) (fun i ↦ F.obj.map (lift_i i).op (tf (ki i))) fun i j ↦ by
    by_cases hij : i = j
    · subst hij; have _ := (isOpenImmersion_spec_pi_eval Q i).1
      have _ : Mono (πQ i) := inferInstance
      have _ : Mono (fi_Q i).left := mono_comp (πQ i) eSpecPi.hom
      have _ : Mono (fi_Q i) := ⟨fun _ _ h ↦ oExt ((cancel_mono (fi_Q i).left).mp (cA (·.left) h))⟩
      rw [(cancel_mono (fi_Q i)).mp pullback.condition]
    · have hempty := hdisj_Q hij
      have hbot : (⊥ : Sieve (pullback (fi_Q i) (fi_Q j))) ∈ X.smallEtaleTopology _ :=
        (Scheme.mem_smallEtaleTopology_iff _).mpr fun w ↦ hempty.elim w
      exact ((Presieve.isSheafFor_comp_forget_addCommGrpCat_iff _ F.obj).mpr fun E ↦
        F.property E.unop _ hbot).isSeparatedFor.ext fun _ _ hf ↦ False.elim hf
  refine ⟨t₁, (hshF G).isSeparatedFor.ext fun _ _ hmem ↦ ?_⟩; rcases hmem with ⟨i⟩
  have h1 := cH (α.hom.naturality (fi_Q i).op) t₁
  have ht₁' : F.obj.map (fi_Q i).op t₁ = F.obj.map (lift_i i).op (tf (ki i)) := ht₁ i
  rw [cAp, cAp, ht₁'] at h1; change G.obj.map (fi_Q i).op (α.hom.app (op Z₁) t₁) =
    G.obj.map (fi_Q i).op (G.obj.map gZ.op s₀)
  rw [← h1]; change α.hom.app (op (Oi i)) (F.obj.map (lift_i i).op (tf (ki i))) = _
  rw [← cAp, α.hom.naturality (lift_i i).op, cAp, hαf (ki i), ← cAp, ← G.obj.map_comp, ← op_comp,
    ← cAp, ← G.obj.map_comp, ← op_comp, show lift_i i ≫ hf (ki i) = fi_Q i ≫ gZ from oExt (hsq_Q i)]

private lemma exists_nbhd_pi_quotient_lifts {R Ω S : Type u} [CommRing R] [Field Ω] [Algebra R Ω]
  [CommRing S] [Algebra R S] (B₀ : shN R Ω) {n : ℕ} (C : Fin n → Type u) [∀ i, CommRing (C i)]
  (eProd : shA R Ω ⊗[R] S ≃+* ∀ i, C i) (D : Fin n → Type u) [∀ i, CommRing (D i)] [∀ i, Algebra
  (B₀.obj.left ⊗[R] S) (D i)] [∀ i, Algebra.FinitePresentation (B₀.obj.left ⊗[R] S) (D i)] (ψi : ∀
  i,
      let _ : Algebra (B₀.obj.left ⊗[R] S) (C i) := ((Pi.evalRingHom C i).comp
        (eProd.toRingHom.comp (tMap (shSt R Ω B₀) (AlgHom.id R S)).toRingHom )).toAlgebra
      D i →ₐ[B₀.obj.left ⊗[R] S] C i) :
    ∃ (B₁ : shN R Ω) (φB : B₀ ⟶ B₁) (e1 : Fin n → B₁.obj.left ⊗[R] S) (eSplit : B₁.obj.left ⊗[R] S
      ≃+* ∀ i, (B₁.obj.left ⊗[R] S) ⧸ Ideal.span {1 - e1 i}) (ψQ : ∀ i, D i →+* (B₁.obj.left ⊗[R]
      S) ⧸ Ideal.span {1 - e1 i}), (∀ i x, eSplit x i = Ideal.Quotient.mk (Ideal.span {1 - e1 i})
      x) ∧ ∀ i, (ψQ i).comp (algebraMap (B₀.obj.left ⊗[R] S) (D i)) = (Ideal.Quotient.mk
      (Ideal.span {1 - e1 i})).comp (tMap φB.hom.left.hom (AlgHom.id R S)).toRingHom := by
  let A_sh := shA R Ω; let stage0 : B₀.obj.left ⊗[R] S →+* A_sh ⊗[R] S :=
    (tMap (shSt R Ω B₀) (AlgHom.id R S)).toRingHom
  let _ (i : Fin n) : Algebra (B₀.obj.left ⊗[R] S) (C i) :=
    ((Pi.evalRingHom C i).comp (eProd.toRingHom.comp stage0)).toAlgebra
  choose di fi hfi_surj hfi_fg using fun i ↦
    Algebra.FinitePresentation.out (R := B₀.obj.left ⊗[R] S) (A := D i)
  choose Ki hKi using hfi_fg; let e_sh (i : Fin n) : A_sh ⊗[R] S := eProd.symm (Pi.single i 1)
  let u_sh (i : Fin n) (j : Fin (di i)) : A_sh ⊗[R] S :=
    eProd.symm (Pi.single i (ψi i (fi i (MvPolynomial.X j))))
  let Igen := Fin n ⊕ (Σ i : Fin n, Fin (di i)); have _ : Finite Igen := inferInstance
  let fgen : Igen → A_sh ⊗[R] S := Sum.elim e_sh fun p ↦ u_sh p.1 p.2
  obtain ⟨B', φB', y', hy'⟩ := strictHenselization_exists_stage_tensor_family B₀ fgen
  let e' (i : Fin n) := y' (.inl i); let u' (i : Fin n) (j : Fin (di i)) := y' (.inr ⟨i, j⟩)
  let st' : B'.obj.left ⊗[R] S →+* A_sh ⊗[R] S := (tMap (shSt R Ω B') (AlgHom.id R S)).toRingHom
  let b0' : B₀.obj.left ⊗[R] S →+* B'.obj.left ⊗[R] S :=
    (tMap φB'.hom.left.hom (AlgHom.id R S)).toRingHom
  let _ : Algebra (B₀.obj.left ⊗[R] S) (B'.obj.left ⊗[R] S) := b0'.toAlgebra
  have he'_st (i : Fin n) : st' (e' i) = e_sh i := hy' (.inl i)
  have hu'_st (i : Fin n) (j : Fin (di i)) : st' (u' i j) = u_sh i j := hy' (.inr ⟨i, j⟩)
  have hst'_b0' (x : B₀.obj.left ⊗[R] S) : st' (b0' x) = stage0 x :=
    (tensorMap_comp_apply ..).trans <| by
      rw [StrictHenselization.stage_naturality R Ω φB']; rfl
  let Irel := Fin n ⊕ {p : Fin n × Fin n // p.1 ≠ p.2} ⊕ Unit ⊕ (Σ i : Fin n, Ki i)
  have _ : Fintype Irel := Fintype.ofFinite Irel; let rel : Irel → B'.obj.left ⊗[R] S
    | .inl i => e' i * e' i - e' i
    | .inr (.inl ⟨⟨i, j⟩, _⟩) => e' i * e' j
    | .inr (.inr (.inl ())) => (∑ i : Fin n, e' i) - 1
    | .inr (.inr (.inr ⟨i, ⟨p, _⟩⟩)) => e' i * MvPolynomial.aeval (u' i) p
  have hrel0 (r : Irel) (_ : r ∈ (Finset.univ : Finset Irel)) : st' (rel r) = 0 := by
    apply eProd.injective; rw [map_zero]; funext l
    rcases r with i | ⟨⟨i, j⟩, hij⟩ | ⟨⟩ | ⟨i, ⟨p, hp⟩⟩
    · simp only [rel, map_sub, map_mul, he'_st, e_sh, RingEquiv.apply_symm_apply, Pi.sub_apply,
        Pi.mul_apply]; by_cases hli : l = i; · subst hli; simp
      · simp [hli]
    · simp only [rel, map_mul, he'_st, e_sh, RingEquiv.apply_symm_apply, Pi.mul_apply]
      by_cases hli : l = i; · subst hli; simp [hij.symm]
      · simp [hli]
    · simp [rel, he'_st, e_sh]
    · simp only [rel, map_mul, he'_st, e_sh, RingEquiv.apply_symm_apply, Pi.mul_apply]
      by_cases hli : l = i
      · subst hli; simp only [Pi.single_eq_same, one_mul]
        let evL : B'.obj.left ⊗[R] S →+* C l :=
          (Pi.evalRingHom C l).comp (eProd.toRingHom.comp st')
        have hev : evL (MvPolynomial.aeval (u' l) p) = ψi l (fi l p) := by
          rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
          have h2 : evL.comp (algebraMap (B₀.obj.left ⊗[R] S) (B'.obj.left ⊗[R] S)) = (ψi
            l).toRingHom.comp (algebraMap (B₀.obj.left ⊗[R] S) (D l)) := RingHom.ext fun x ↦ by
              change (eProd (st' (b0' x))) l = ψi l (algebraMap (B₀.obj.left ⊗[R] S) (D l) x)
              rw [hst'_b0']; exact ((ψi l).commutes x).symm
          have h3 (j : Fin (di l)) : evL (u' l j) = ψi l (fi l (MvPolynomial.X j)) := by
            change (eProd (st' (u' l j))) l = _; rw [hu'_st]; simp [u_sh]
          rw [h2, funext h3]; exact MvPolynomial.induction_on (motive := fun q ↦ MvPolynomial.eval₂
            ((ψi l).toRingHom.comp (algebraMap (B₀.obj.left ⊗[R] S) (D l))) (fun x ↦ ψi l (fi l
            (MvPolynomial.X x))) q = ψi l (fi l q)) p (fun a ↦ by
              rw [MvPolynomial.eval₂_C, RingHom.comp_apply]
              exact cA (ψi l) ((fi l).commutes a).symm)
            (fun _ _ h₁ h₂ ↦ by simp only [MvPolynomial.eval₂_add, map_add, h₁, h₂])
            (fun _ _ hq ↦ by simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, hq])
        have hfp0 : fi l p = 0 := RingHom.mem_ker.mp
          ((hKi l) ▸ Ideal.subset_span (Finset.mem_coe.mpr hp))
        change evL (MvPolynomial.aeval (u' l) p) = 0; rw [hev, hfp0, map_zero]
      · simp [hli]
  obtain ⟨B₁, φ', hφ'⟩ :=
    strictHenselization_exists_stage_tensor_finset_eq_zero Finset.univ B' rel hrel0
  let φB : B₀ ⟶ B₁ := φB' ≫ φ'; let tr : B'.obj.left ⊗[R] S →+* B₁.obj.left ⊗[R] S :=
    (tMap φ'.hom.left.hom (AlgHom.id R S)).toRingHom
  have hφ'_tr (r : Irel) : tr (rel r) = 0 := hφ' r (Finset.mem_univ _)
  let e1 (i : Fin n) := tr (e' i); let u1 (i : Fin n) (j : Fin (di i)) := tr (u' i j)
  let b01 : B₀.obj.left ⊗[R] S →+* B₁.obj.left ⊗[R] S :=
    (tMap φB.hom.left.hom (AlgHom.id R S)).toRingHom
  have htr_b0' (x : B₀.obj.left ⊗[R] S) : tr (b0' x) = b01 x := tensorMap_comp_apply ..
  let Q (i : Fin n) := (B₁.obj.left ⊗[R] S) ⧸ Ideal.span {1 - e1 i}
  let eSplit : B₁.obj.left ⊗[R] S ≃+* ∀ i, Q i := ringEquivPiQuotientOfIdem e1
    (fun i ↦ sub_eq_zero.mp (by simpa [rel, e1] using hφ'_tr (.inl i)))
    (fun hij ↦ by simpa [rel, e1] using hφ'_tr (.inr (.inl ⟨⟨_, _⟩, hij⟩)))
    (sub_eq_zero.mp (by simpa [rel, e1] using hφ'_tr (.inr (.inr (.inl ())))))
  have hQhom (i : Fin n) : ∃ ψ : D i →+* Q i, ψ.comp (algebraMap (B₀.obj.left ⊗[R] S) (D i)) =
        (Ideal.Quotient.mk (Ideal.span {1 - e1 i})).comp b01 := by
    let mkQ : B₁.obj.left ⊗[R] S →+* Q i := Ideal.Quotient.mk (Ideal.span {1 - e1 i})
    let evM : MvPolynomial (Fin (di i)) (B₀.obj.left ⊗[R] S) →+* Q i :=
      MvPolynomial.eval₂Hom (mkQ.comp b01) (fun j ↦ mkQ (u1 i j))
    have hker : RingHom.ker (fi i).toRingHom ≤ RingHom.ker evM := by
      rw [← hKi i, Ideal.span_le]; intro p hp; rw [SetLike.mem_coe, RingHom.mem_ker]
      have h0 := hφ'_tr (.inr (.inr (.inr ⟨i, ⟨p, Finset.mem_coe.mp hp⟩⟩)))
      have he1_mk : mkQ (e1 i) = 1 := eq_of_sub_eq_zero <| by
        rw [← map_one mkQ, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr <|
          (neg_sub (1 : B₁.obj.left ⊗[R] S) (e1 i)) ▸ neg_mem (Ideal.subset_span rfl)
      have hev_tr : tr (MvPolynomial.aeval (u' i) p) = MvPolynomial.eval₂ b01 (u1 i) p :=
        MvPolynomial.induction_on (motive := fun q ↦ tr (MvPolynomial.aeval (u' i) q) =
          MvPolynomial.eval₂ b01 (u1 i) q) p
          (fun a ↦ by simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]; exact htr_b0' a)
          (fun _ _ h₁ h₂ ↦ by simp only [MvPolynomial.eval₂_add, map_add, h₁, h₂])
          (fun _ j hq ↦ by
            simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.aeval_X,
              hq, u1])
      have h1 := cA mkQ h0; simp only [rel, map_mul, map_zero, hev_tr] at h1
      rwa [show mkQ (tr (e' i)) = 1 from he1_mk, one_mul, MvPolynomial.hom_eval₂] at h1
    let eD := RingHom.quotientKerEquivOfSurjective (hfi_surj i)
    let liftQ : (MvPolynomial (Fin (di i)) (B₀.obj.left ⊗[R] S) ⧸ RingHom.ker (fi i).toRingHom) →+*
        Q i := Ideal.Quotient.lift _ evM fun _ hp ↦ RingHom.mem_ker.mp (hker hp)
    refine ⟨liftQ.comp eD.symm.toRingHom, RingHom.ext fun x ↦ ?_⟩
    have hC : eD.symm (algebraMap (B₀.obj.left ⊗[R] S) (D i) x) =
        Ideal.Quotient.mk _ (MvPolynomial.C x) :=
      eD.injective ((RingEquiv.apply_symm_apply eD _).trans ((fi i).commutes x).symm)
    change liftQ (eD.symm (algebraMap (B₀.obj.left ⊗[R] S) (D i) x)) = mkQ (b01 x)
    rw [hC]; exact MvPolynomial.eval₂_C ..
  choose ψQ hψQ using hQhom; exact ⟨B₁, φB, e1, eSplit, ψQ, fun _ _ ↦ rfl, hψQ⟩

/-- Stalk-level exactness of `f_*` at a geometric point whose strict Henselization base change
`A^sh ⊗_R S` splits as a finite product of strictly Henselian local rings. -/
theorem surjective_stalk_pushforward_of_strictHenselization_split {X Y : Scheme.{u}} (f : X ⟶ Y)
  (U₀ : Y.Opens) (hU₀ : IsAffineOpen U₀) (hXU₀ : IsAffineOpen (f ⁻¹ᵁ U₀)) {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] (yBar : Spec (.of Ω) ⟶ Y) (hyU₀ : yBar (closedPoint Ω) ∈ U₀) [Algebra Γ(Y, U₀) Ω]
  (hy_alg : Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U₀) Ω)) ≫ hU₀.isoSpec.inv ≫ U₀.ι = yBar)
  (hSplit :
      let _ : Algebra Γ(Y, U₀) Γ(X, f ⁻¹ᵁ U₀) := (f.app U₀).hom.toAlgebra
      let A_sh := StrictHenselization.algebra Γ(Y, U₀) Ω
      ∃ (n : ℕ) (C : Fin n → Type u) (_ : ∀ i, CommRing (C i))
        (_ : ∀ i, HenselianLocalRing (C i)) (_ : ∀ i, IsSepClosed (ResidueField (C i))),
        Nonempty (A_sh ⊗[Γ(Y, U₀)] Γ(X, f ⁻¹ᵁ U₀) ≃+* ∀ i, C i))
    {F G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}} (α : F ⟶ G) [Epi α] :
    Function.Surjective (((Scheme.pointSmallEtale yBar).sheafFiber (A := AddCommGrpCat.{u})).map
      ((f.smallEtalePushforward AddCommGrpCat.{u}).map α)).hom := by
  classical
  let Φ := Scheme.pointSmallEtale yBar; let R := Γ(Y, U₀); let S := Γ(X, f ⁻¹ᵁ U₀)
  let _ : Algebra R S := (f.app U₀).hom.toAlgebra; let A_sh := shA R Ω
  obtain ⟨n, C, hCcomm, hChens, hCsep, ⟨eProd⟩⟩ := hSplit; let W_of (B : shN R Ω) : Y.Etale :=
    strictHenselizationNbhdEtale U₀ hU₀ B
  let Z_of (B : shN R Ω) := f.smallEtaleBaseChange.obj (W_of B)
  let mapW {B₁ B₂ : shN R Ω} (φB : B₁ ⟶ B₂) : W_of B₂ ⟶ W_of B₁ :=
    hMk (Spec.map (crH φB.hom.left.hom.toRingHom)) <| by
      change Spec.map (crH φB.hom.left.hom.toRingHom) ≫ Spec.map (crH (algebraMap R B₁.obj.left)) ≫
        hU₀.isoSpec.inv ≫ U₀.ι = Spec.map (crH (algebraMap R B₂.obj.left)) ≫ hU₀.isoSpec.inv ≫ U₀.ι
      rw [← Spec.map_comp_assoc]; congr 2
      exact CommRingCat.hom_ext (RingHom.ext fun r ↦ φB.hom.left.hom.commutes r)
  let eZ_of (B : shN R Ω) := (affineEtalePullbackSpecIso f U₀ hU₀ hXU₀ B).1
  have heZ_nat {B₁ B₂ : shN R Ω} (φB : B₁ ⟶ B₂) : (eZ_of B₂).hom ≫ (f.smallEtaleBaseChange.map
    (mapW φB)).left = Spec.map (crH (tMap φB.hom.left.hom (AlgHom.id R S)).toRingHom) ≫ (eZ_of
    B₁).hom := affineEtalePullbackSpecIso_naturality f U₀ hU₀ hXU₀ φB
  intro ξ; obtain ⟨V, φ, s, rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := _) ξ
  let v : V.left := φ.left (closedPoint Ω); have hvU₀ : V.hom v ∈ U₀ := by
    have h1 : V.hom v = yBar (closedPoint Ω) := (Scheme.Hom.comp_apply φ.left V.hom _).symm.trans
      (cA (fun k : Spec (.of Ω) ⟶ Y ↦ k (closedPoint Ω)) (overW φ))
    rwa [h1]
  obtain ⟨W₀, hW₀, hvW₀, hW₀U₀⟩ :=
    exists_isAffineOpen_mem_and_subset (show v ∈ V.hom ⁻¹ᵁ U₀ from hvU₀)
  let A₀ := Γ(V.left, W₀); let φ₀ : CommRingCat.of R ⟶ CommRingCat.of A₀ := V.hom.appLE U₀ W₀ hW₀U₀
  let _ : Algebra R A₀ := φ₀.hom.toAlgebra; let f₀ := V.hom.resLE U₀ W₀ hW₀U₀
  have hW₀_spec : hW₀.isoSpec.inv ≫ f₀ ≫ hU₀.isoSpec.hom = Spec.map φ₀ := by
    rw [← cancel_mono hU₀.fromSpec, assoc, assoc, hU₀.isoSpec_hom, hU₀.toSpecΓ_fromSpec,
      IsAffineOpen.SpecMap_appLE_fromSpec V.hom hU₀ hW₀ hW₀U₀, IsAffineOpen.fromSpec, assoc]
    exact cA (hW₀.isoSpec.inv ≫ ·) (V.hom.resLE_comp_ι hW₀U₀)
  have _ : Etale f₀ := by
    have _ : Etale V.hom := V.prop; have hEtW : Etale (W₀.ι ≫ V.hom) := inferInstance
    rw [← V.hom.resLE_comp_ι hW₀U₀] at hEtW; exact Etale.of_comp _ U₀.ι
  have _ : Etale (Spec.map φ₀) := by rw [← hW₀_spec]; infer_instance
  have _ : Algebra.Etale R A₀ :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance)
  let φ_W₀ : Spec (.of Ω) ⟶ (W₀ : Scheme.{u}) := IsOpenImmersion.lift W₀.ι φ.left (by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩; exact Subsingleton.elim z (closedPoint Ω) ▸ hvW₀)
  have hφ_W₀ : φ_W₀ ≫ W₀.ι = φ.left := IsOpenImmersion.lift_fac ..
  let ptR : CommRingCat.of A₀ ⟶ CommRingCat.of Ω :=
    (Scheme.Spec.preimage (φ_W₀ ≫ hW₀.isoSpec.hom)).unop
  have hptR : Spec.map ptR = φ_W₀ ≫ hW₀.isoSpec.hom := Scheme.Spec.map_preimage _
  have hpt_comm : φ₀ ≫ ptR = crH (algebraMap R Ω) := by
    apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective; rw [op_comp, Functor.map_comp]
    change Spec.map ptR ≫ Spec.map φ₀ = Spec.map (crH (algebraMap R Ω))
    rw [hptR, ← hW₀_spec, assoc, Iso.hom_inv_id_assoc]
    apply (cancel_mono (hU₀.isoSpec.inv ≫ U₀.ι)).mp
    rw [assoc, assoc, Iso.hom_inv_id_assoc, V.hom.resLE_comp_ι hW₀U₀, ← assoc, hφ_W₀]
    exact (overW φ).trans hy_alg.symm
  let B₀ : shN R Ω := StrictHenselization.Neighbourhood.mk' A₀
    { ptR.hom with commutes' := fun r ↦ cH hpt_comm r }
  let ιB₀ : W_of B₀ ⟶ V := hMk (hW₀.isoSpec.inv ≫ W₀.ι) <| by
    change (hW₀.isoSpec.inv ≫ W₀.ι) ≫ V.hom = Spec.map φ₀ ≫ hU₀.isoSpec.inv ≫ U₀.ι
    rw [assoc, ← V.hom.resLE_comp_ι hW₀U₀, ← assoc, ← hW₀_spec, assoc, assoc, assoc,
      Iso.hom_inv_id_assoc]
  let Z₀ := Z_of B₀; let eZ₀ := eZ_of B₀
  let s₀ : G.obj.obj (op Z₀) := G.obj.map (f.smallEtaleBaseChange.map ιB₀).op s
  have _ : CompactSpace Z₀.left := QuasiCompact.compactSpace_of_compactSpace eZ₀.inv
  obtain ⟨m, Uf, hUf_aff, hf, tf, hcov_f, hαf⟩ := exists_fin_affine_lift_of_epi α Z₀ s₀
  let D (k : Fin m) : Type u := Γ((Uf k).left, ⊤)
  let φD (k : Fin m) : CommRingCat.of (A₀ ⊗[R] S) ⟶ CommRingCat.of (D k) := (Scheme.Spec.preimage
    ((@Scheme.isoSpec (Uf k).left (hUf_aff k)).inv ≫ (hf k).left ≫ eZ₀.inv)).unop
  have hSpecD (k : Fin m) : Spec.map (φD k) = (@Scheme.isoSpec (Uf k).left (hUf_aff k)).inv ≫ (hf
    k).left ≫ eZ₀.inv := Scheme.Spec.map_preimage _
  let _ (k : Fin m) : Algebra (A₀ ⊗[R] S) (D k) := (φD k).hom.toAlgebra
  have hEtD (k : Fin m) : Algebra.Etale (A₀ ⊗[R] S) (D k) := by
    let _ : IsAffine (Uf k).left := hUf_aff k
    have _ : Etale ((hf k).left ≫ Z₀.hom) := (Over.w (hf k).hom).symm ▸ (Uf k).prop
    have hEtk : Etale (hf k).left := Etale.of_comp (hf k).left Z₀.hom
    have hEt1 : Etale ((hf k).left ≫ eZ₀.inv) := MorphismProperty.comp_mem _ _ _ hEtk inferInstance
    have _ : Etale (Spec.map (φD k)) := by
      rw [hSpecD k]; exact MorphismProperty.comp_mem _ _ _ inferInstance hEt1
    exact RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance)
  let stage0 : A₀ ⊗[R] S →+* A_sh ⊗[R] S := (tMap (shSt R Ω B₀) (AlgHom.id R S)).toRingHom
  let _ (i : Fin n) : CommRing (C i) := hCcomm i
  let ρi (i : Fin n) : A₀ ⊗[R] S →+* C i := (Pi.evalRingHom C i).comp (eProd.toRingHom.comp stage0)
  let _ (i : Fin n) : Algebra (A₀ ⊗[R] S) (C i) := (ρi i).toAlgebra
  have hliftC (i : Fin n) : ∃ (k : Fin m), Nonempty (D k →ₐ[A₀ ⊗[R] S] C i) := by
    let _ : HenselianLocalRing (C i) := hChens i
    have _ : IsSepClosed (ResidueField (C i)) := hCsep i
    let T_i (k : Fin m) : (Spec (.of (C i))).Etale :=
      have _ := hEtD k; have _ : Algebra.Etale (C i) (C i ⊗[A₀ ⊗[R] S] D k) := inferInstance
      have _ : Etale (Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom :
          C i →+* C i ⊗[A₀ ⊗[R] S] D k))) :=
        (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
      etMk (Spec.map (crH (Algebra.TensorProduct.includeLeftRingHom :
        C i →+* C i ⊗[A₀ ⊗[R] S] D k)))
    let a_i (k : Fin m) : T_i k ⟶ etMk (𝟙 (Spec (.of (C i)))) := hMk (T_i k).hom (comp_id _)
    let Scov : Sieve (etMk (𝟙 (Spec (.of (C i))))) := Sieve.ofArrows T_i a_i
    have hScov : Scov ∈ (Spec (.of (C i))).smallEtaleTopology (etMk (𝟙 (Spec (.of (C i))))) := by
      rw [Scheme.mem_smallEtaleTopology_iff]; intro p
      let q : Spec (.of (A₀ ⊗[R] S)) := Spec.map (crH (ρi i)) p
      obtain ⟨k, u, hu⟩ := hcov_f (eZ₀.hom q); let _ : IsAffine (Uf k).left := hUf_aff k
      have huD : Spec.map (φD k) ((@Scheme.isoSpec (Uf k).left (hUf_aff k)).hom u) = q := by
        rw [hSpecD k]; change eZ₀.inv ((hf k).left (((@Scheme.isoSpec (Uf k).left
          (hUf_aff k)).hom ≫ (@Scheme.isoSpec (Uf k).left (hUf_aff k)).inv) u)) = q
        rw [Iso.hom_inv_id]; change eZ₀.inv ((hf k).left u) = q; rw [hu]
        exact (Scheme.Hom.comp_apply eZ₀.hom eZ₀.inv q).symm.trans (by rw [Iso.hom_inv_id]; rfl)
      obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback p
        ((@Scheme.isoSpec (Uf k).left (hUf_aff k)).hom u) huD.symm
      refine ⟨T_i k, a_i k, (pullbackSpecIso (A₀ ⊗[R] S) (C i) (D k)).hom w,
        Sieve.ofArrows_mk T_i a_i k, ?_⟩
      change ((pullbackSpecIso (A₀ ⊗[R] S) (C i) (D k)).hom ≫
        Spec.map (crH Algebra.TensorProduct.includeLeftRingHom)) w = p
      rw [pullbackSpecIso_hom_fst]; exact hw1
    let eT : ⊤_ (Spec (.of (C i))).Etale ≅ etMk (𝟙 (Spec (.of (C i)))) :=
      terminalIsoIsTerminal (Scheme.Etale.mkIdTerminal (Spec (.of (C i))))
    have htop := (isLocalSite_smallEtaleTopology_of_strictlyHenselian (C i)).eq_top_of_mem
      (Scov.pullback eT.hom) ((Spec (.of (C i))).smallEtaleTopology.pullback_stable _ hScov)
    obtain ⟨k, g, hg⟩ := (Sieve.mem_ofArrows_iff T_i a_i _).mp (by
      have hm : (Scov.pullback eT.hom).arrows (𝟙 _) := htop.symm ▸ trivial
      simpa only [Sieve.pullback_apply, id_comp,
        Iso.inv_hom_id] using Scov.downward_closed hm eT.inv)
    let ψ_ring : C i ⊗[A₀ ⊗[R] S] D k →+* C i := (Scheme.Spec.preimage g.left).unop.hom
    have hψ_L : ψ_ring.comp Algebra.TensorProduct.includeLeftRingHom = RingHom.id (C i) := by
      have h2' : Spec.map (crH (ψ_ring.comp Algebra.TensorProduct.includeLeftRingHom)) =
          Spec.map (𝟙 (CommRingCat.of (C i))) := by
        dsimp only [crH]; rw [CommRingCat.ofHom_comp, Spec.map_comp,
          show Spec.map (CommRingCat.ofHom ψ_ring) = g.left from Scheme.Spec.map_preimage g.left,
          Spec.map_id]; exact (cA (·.left) hg).symm
      exact cA CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective h2'))
    exact ⟨k, ⟨{ ψ_ring.comp Algebra.TensorProduct.includeRight.toRingHom with
      commutes' := fun x ↦ by
        change ψ_ring (1 ⊗ₜ[A₀ ⊗[R] S] algebraMap (A₀ ⊗[R] S) (D k) x) = ρi i x
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one]; exact RingHom.congr_fun hψ_L (ρi i x) }⟩⟩
  choose ki hψi using hliftC; let ψi (i : Fin n) := (hψi i).some
  let _ (i : Fin n) : Algebra (B₀.obj.left ⊗[R] S) (D (ki i)) := (φD (ki i)).hom.toAlgebra
  have _ (i : Fin n) : Algebra.FinitePresentation (B₀.obj.left ⊗[R] S) (D (ki i)) := by
    have _ := hEtD (ki i); change Algebra.FinitePresentation (A₀ ⊗[R] S) (D (ki i)); infer_instance
  obtain ⟨B₁, φB, e1, eSplit, ψQ, heSplit_eval, hψQ⟩ :=
    exists_nbhd_pi_quotient_lifts B₀ C eProd (fun i ↦ D (ki i)) ψi
  let Q (i : Fin n) := (B₁.obj.left ⊗[R] S) ⧸ Ideal.span {1 - e1 i}
  let b01 : A₀ ⊗[R] S →+* B₁.obj.left ⊗[R] S := (tMap φB.hom.left.hom (AlgHom.id R S)).toRingHom
  let Z₁ := Z_of B₁; let eZ₁ := eZ_of B₁; let g₁ : W_of B₁ ⟶ W_of B₀ := mapW φB
  let eSpecPi : Spec (.of (∀ i, Q i)) ≅ Z₁.left :=
    Scheme.Spec.mapIso eSplit.toCommRingCatIso.op ≪≫ eZ₁
  have hsq_Q (i : Fin n) : (Spec.map (crH (ψQ i)) ≫ (@Scheme.isoSpec (Uf (ki i)).left (hUf_aff (ki
    i))).inv) ≫ (hf (ki i)).left = (Spec.map (crH (Pi.evalRingHom Q i)) ≫ eSpecPi.hom) ≫
    (f.smallEtaleBaseChange.map g₁).left := by
    apply (cancel_mono eZ₀.inv).mp
    have hL : ((Spec.map (crH (ψQ i)) ≫ (@Scheme.isoSpec (Uf (ki i)).left (hUf_aff (ki i))).inv) ≫
        (hf (ki i)).left) ≫ eZ₀.inv = Spec.map (crH (ψQ i)) ≫ Spec.map (φD (ki i)) :=
      (assoc ..).trans <| (assoc ..).trans <| cA (Spec.map (crH (ψQ i)) ≫ ·) (hSpecD (ki i)).symm
    have hcomp : Spec.map (crH (ψQ i)) ≫ Spec.map (φD (ki i)) = Spec.map (crH (Pi.evalRingHom Q i))
      ≫ (Scheme.Spec.mapIso eSplit.toCommRingCatIso.op).hom ≫ Spec.map (crH b01) := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫
        Spec.map eSplit.toCommRingCatIso.hom ≫ Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      exact cA Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
        (RingHom.congr_fun (hψQ i) x).trans (heSplit_eval i (b01 x)).symm))
    have h1 : (eZ₁.hom ≫ (f.smallEtaleBaseChange.map g₁).left) ≫ eZ₀.inv = Spec.map (crH b01) :=
      (cA (· ≫ eZ₀.inv) (heZ_nat φB)).trans <| (assoc ..).trans <|
        (cA (_ ≫ ·) eZ₀.hom_inv_id).trans (comp_id _)
    exact hL.trans (hcomp.trans (((assoc ..).trans <| (assoc ..).trans <|
      cA (Spec.map (crH (Pi.evalRingHom Q i)) ≫ ·) <| (assoc ..).trans <|
      (cA ((Scheme.Spec.mapIso eSplit.toCommRingCatIso.op).hom ≫ ·) <| (assoc ..).symm.trans
        h1)).symm))
  obtain ⟨t₁, ht₁_eq⟩ := exists_etale_lift_of_pi_quotient α (f.smallEtaleBaseChange.map g₁) s₀
    Uf hUf_aff hf tf hαf Q eSpecPi ki ψQ hsq_Q
  have hαt₁ : α.hom.app (op Z₁) t₁ = G.obj.map (f.smallEtaleBaseChange.map (g₁ ≫ ιB₀)).op s := by
    rw [ht₁_eq, Functor.map_comp, op_comp, G.obj.map_comp]; rfl
  let φ₁_s : Spec (.of Ω) ⟶ (W_of B₁).left := Spec.map (crH B₁.point.toRingHom)
  have hφ₁_w : φ₁_s ≫ (g₁ ≫ ιB₀).left = φ.left := by
    change Spec.map (crH B₁.point.toRingHom) ≫ Spec.map (crH φB.hom.left.hom.toRingHom) ≫
      hW₀.isoSpec.inv ≫ W₀.ι = φ.left
    have hcomp_pt : crH φB.hom.left.hom.toRingHom ≫ crH B₁.point.toRingHom = ptR :=
      CommRingCat.hom_ext (RingHom.ext fun a ↦
        (StrictHenselization.Neighbourhood.point_hom_apply φB a).trans <| by
          change B₀.point a = ptR.hom a
          simp only [B₀, StrictHenselization.Neighbourhood.point_mk']
          rfl)
    exact (assoc ..).symm.trans <| (cA (· ≫ hW₀.isoSpec.inv ≫ W₀.ι)
      ((Spec.map_comp ..).symm.trans <| (cA Spec.map hcomp_pt).trans hptR)).trans <|
      (assoc ..).trans <| (cA (φ_W₀ ≫ ·) (Iso.hom_inv_id_assoc ..)).trans hφ_W₀
  let φ₁ : Φ.fiber.obj (W_of B₁) := Over.homMk φ₁_s <| (cA (φ₁_s ≫ ·) (Over.w (g₁ ≫
    ιB₀).hom).symm).trans <| (assoc ..).symm.trans <| (cA (· ≫ V.hom) hφ₁_w).trans (overW φ)
  refine ⟨Φ.toPresheafFiber (W_of B₁) φ₁ ((f.smallEtalePushforward Ab.{u}).obj F).obj t₁, ?_⟩
  change Φ.presheafFiber.map ((f.smallEtalePushforward Ab.{u}).map α).hom
    (Φ.toPresheafFiber (W_of B₁) φ₁ ((f.smallEtalePushforward Ab.{u}).obj F).obj t₁) = _
  rw [Φ.toPresheafFiber_naturality_apply ((f.smallEtalePushforward Ab.{u}).map α).hom (W_of B₁) φ₁
    t₁]
  change Φ.toPresheafFiber (W_of B₁) φ₁ ((f.smallEtalePushforward Ab.{u}).obj G).obj
    (α.hom.app (op Z₁) t₁) = _
  rw [hαt₁]; have hw := cH (Φ.toPresheafFiber_w (P := _) (g₁ ≫ ιB₀) φ₁) s
  rwa [show Φ.fiber.map (g₁ ≫ ιB₀) φ₁ = φ from omExt hφ₁_w, cAp] at hw

/-- An additive finite-limit-preserving functor preserving epimorphisms preserves exactness of
cochain complexes, yielding zero homology in degree `n + 1`. -/
theorem isZero_homology_of_exact_postcomp {C D : Type*} [Category* C] [Category* D] [Abelian C]
  [Abelian D] (H : C ⥤ D) [H.Additive] [PreservesFiniteLimits H] (hEpi : ∀ {A B : C} (p : A ⟶ B)
  [Epi p], Epi (H.map p)) (K : CochainComplex C ℕ) (n : ℕ) (hK : K.ExactAt (n + 1)) : IsZero
  (((H.mapHomologicalComplex _).obj K).homology (n + 1)) := by
  let S := K.sc (n + 1); have hS : S.Exact := hK; have hSE : (S.map H).Exact := by
    have _ : Epi S.toCycles := hS.epi_toCycles; have _ : Epi (H.map S.toCycles) := hEpi S.toCycles
    let cH_lim := isLimitOfPreserves H S.cyclesIsKernel
    have h0 : H.map S.iCycles ≫ (S.map H).g = 0 := by
      change H.map S.iCycles ≫ H.map S.g = 0; rw [← H.map_comp, S.iCycles_g, H.map_zero]
    let hK_map : IsLimit (KernelFork.ofι (H.map S.iCycles) h0) :=
      isLimitKernelForkOfPreserves H S.iCycles_g cH_lim h0
    let eCyc : H.obj S.cycles ≅ (S.map H).cycles :=
      IsLimit.conePointUniqueUpToIso hK_map (S.map H).cyclesIsKernel
    have hfac : (S.map H).toCycles = H.map S.toCycles ≫ eCyc.hom := by
      apply (cancel_mono (S.map H).iCycles).mp
      have hfac_e : eCyc.hom ≫ (S.map H).iCycles = H.map S.iCycles :=
        IsLimit.conePointUniqueUpToIso_hom_comp hK_map (S.map H).cyclesIsKernel
          WalkingParallelPair.zero
      rw [ShortComplex.toCycles_i, assoc, hfac_e]
      exact ((H.map_comp _ _).symm.trans (cA H.map S.toCycles_i)).symm
    rw [ShortComplex.exact_iff_epi_toCycles, hfac]; infer_instance
  exact (S.map H).exact_iff_isZero_homology.mp hSE

/-- **Finite-morphism acyclicity** (SGA 4 VIII.5.5): `R^{q+1} π_* F = 0` for every finite
morphism `π : X ⟶ Y`, every abelian étale sheaf `F` on `X`, and every `q ≥ 0`. -/
theorem isZero_higherDirectImage_of_isFinite {X Y : Scheme.{u}} (π : X ⟶ Y) [IsFinite π]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (q : ℕ) :
    IsZero ((π.smallEtaleHigherDirectImage (q + 1)).obj F) := by
  let P := π.smallEtalePushforward Ab.{u}
  have _ : P.Additive := Functor.additive_of_preserves_binary_products P
  have hEpi : ∀ {A B : EtSh X} (p : A ⟶ B) [Epi p], Epi (P.map p) := fun {A B} p _ ↦ by
    have hcons := (Scheme.isConservativeFamilyOfPoints_pointSmallEtale'
      Y).jointlyReflectIsomorphisms Ab.{u}
    have hst : ∀ y : Y, Epi (((Scheme.pointSmallEtale (Scheme.GeometricPoint.ofPoint y).hom
        ).sheafFiber (A := Ab.{u})).map (P.map p)) := fun y ↦ by
      let gPt := Scheme.GeometricPoint.ofPoint y; let Ω := gPt.Ω
      have hyBar : gPt.hom (closedPoint Ω) = y := Scheme.GeometricPoint.ofPoint_hom_apply y _
      obtain ⟨U₀, hU₀, hyU₀, -⟩ :=
        exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
      let y₀ : Spec (.of Ω) ⟶ (U₀ : Scheme.{u}) := IsOpenImmersion.lift U₀.ι gPt.hom (by
        rw [Scheme.Opens.range_ι]; rintro _ ⟨z, rfl⟩
        exact Subsingleton.elim z (closedPoint Ω) ▸ hyBar.symm ▸ hyU₀)
      let rΩ : CommRingCat.of Γ(Y, U₀) ⟶ CommRingCat.of Ω :=
        (Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)).unop
      let _ : Algebra Γ(Y, U₀) Ω := rΩ.hom.toAlgebra
      have hy_alg : Spec.map (crH (algebraMap Γ(Y, U₀) Ω)) ≫ hU₀.isoSpec.inv ≫ U₀.ι = gPt.hom := by
        change Scheme.Spec.map (Scheme.Spec.preimage (y₀ ≫ hU₀.isoSpec.hom)) ≫ hU₀.isoSpec.inv ≫
          U₀.ι = gPt.hom
        rw [Scheme.Spec.map_preimage, assoc, Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
      rw [AddCommGrpCat.epi_iff_surjective]
      refine surjective_stalk_pushforward_of_strictHenselization_split π U₀ hU₀ (hU₀.preimage π)
        gPt.hom (hyBar.symm ▸ hyU₀) hy_alg ?_ p
      let R := Γ(Y, U₀); let S := Γ(X, π ⁻¹ᵁ U₀); let _ : Algebra R S := (π.app U₀).hom.toAlgebra
      have _ : Module.Finite R S := RingHom.finite_algebraMap.mp (π.finite_app U₀ hU₀)
      let A_sh := shA R Ω
      have _ : IsSepClosed (ResidueField A_sh) := isSepClosed_residueField_strictHenselization R Ω
      have _ : Module.Finite A_sh (A_sh ⊗[R] S) := inferInstance
      exact exists_ringEquiv_pi_strictlyHenselian_of_finite A_sh (A_sh ⊗[R] S)
    have hck0 : IsZero (cokernel (P.map p)) := by
      rw [IsZero.iff_id_eq_zero]
      have _ : ∀ i : (ObjectProperty.ofObj fun s : Y ↦ Scheme.pointSmallEtale
          ((Scheme.SpecToEquivOfField (SeparableClosure (Y.residueField s)) Y).symm
            ⟨s, crH (algebraMap (Y.residueField s) (SeparableClosure (Y.residueField s)))⟩)
          ).FullSubcategory, IsIso ((i.obj.sheafFiber (A := Ab.{u})).map
            (0 : cokernel (P.map p) ⟶ cokernel (P.map p))) := by
        rintro ⟨Φ, hΦ⟩; obtain ⟨y, rfl⟩ := (ObjectProperty.ofObj_iff _ Φ).mp hΦ
        let Φy := Scheme.pointSmallEtale ((Scheme.SpecToEquivOfField
          (SeparableClosure (Y.residueField y)) Y).symm ⟨y, crH (algebraMap (Y.residueField y)
          (SeparableClosure (Y.residueField y)))⟩)
        have heq_pt : (Scheme.SpecToEquivOfField (SeparableClosure (Y.residueField y)) Y).symm
            ⟨y, crH (algebraMap (Y.residueField y) (SeparableClosure (Y.residueField y)))⟩ =
            (Scheme.GeometricPoint.ofPoint y).hom := by rw [Scheme.GeometricPoint.ofPoint_hom]; rfl
        have _ : Epi ((Φy.sheafFiber (A := Ab.{u})).map (P.map p)) := by
          dsimp only [Φy]; rw [heq_pt]; exact hst y
        have h0 : (Φy.sheafFiber (A := Ab.{u})).map (cokernel.π (P.map p)) = 0 := (cancel_epi _).mp
          (by rw [← Functor.map_comp, cokernel.condition, Functor.map_zero, Limits.comp_zero])
        have hid : 𝟙 ((Φy.sheafFiber (A := Ab.{u})).obj (cokernel (P.map p))) = 0 :=
          (cancel_epi ((Φy.sheafFiber (A := Ab.{u})).map (cokernel.π (P.map p)))).mp (by simp [h0])
        change IsIso ((Φy.sheafFiber (A := Ab.{u})).map
          (0 : cokernel (P.map p) ⟶ cokernel (P.map p)))
        rw [Functor.map_zero, ← hid]; infer_instance
      have _ : IsIso (0 : cokernel (P.map p) ⟶ cokernel (P.map p)) := hcons.isIso 0
      exact (cancel_mono (0 : cokernel (P.map p) ⟶ cokernel (P.map p))).mp (by simp)
    refine ⟨fun {Z} g₁ g₂ hg ↦ sub_eq_zero.mp ?_⟩
    have h0 : cokernel.π (P.map p) = 0 := hck0.eq_of_tgt _ _
    have hd := cokernel.π_desc (P.map p) (g₁ - g₂) (by simp [hg])
    rw [h0, Limits.zero_comp] at hd; exact hd.symm
  let I := injectiveResolution F; rw [π.smallEtaleHigherDirectImage_def (q + 1)]
  exact (isZero_homology_of_exact_postcomp P hEpi I.cocomplex q
    (I.cocomplex_exactAt_succ q)).of_iso (I.isoRightDerivedObj P (q + 1))
end PaperLib.AlgebraicGeometry.Cohomology.Etale
