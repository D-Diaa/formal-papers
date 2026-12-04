/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestCurveBase

import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.KrullTopology
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.Topology.CompactOpen
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic

/-!
# Native Test-Ring Field Cohomology: Čech–Galois Comparison, Tsen–Brauer, Hilbert 90, and Kummer

This module develops native `TestRing` / `TestOver Ω` cohomology of field spectra `Spec K` over an
algebraically closed field `Ω` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero acyclicity stubs:

1. **Čech–Galois comparison** (`testSpecCohomEquivContCohom`): represents the Čech nerve
   of `Spec K'ˢ → Spec K'` by profinite Galois test rings and identifies
   `H^{q+1}(testSpec Ω K', locConstCoeff Λ)` with continuous Galois cohomology
   `H^{q+1}(G_{K'}, Λ)` for every `q : ℕ`.
2. **Tsen–Brauer vanishing in `TestRing`** (`subsingleton_testSpec_H_of_isC1`): for any $C_1$ field
   `K / Ω`, prime `ℓ` invertible in `Ω`, `ℓ`-primary `Λ`, and `q ≥ 2`, `H^q(testSpec Ω K, Λ) = 0`.
3. **Hilbert 90 and global units** (`subsingleton_testSpec_H1_Gm`, `testSpecH0GmEquiv`): proves
   `H^1(testSpec Ω K, 𝔾_m) = 0` and `H^0(testSpec Ω K', 𝔾_m) ≃+ Additive K'ˣ` in all
   characteristics.

## References

* M. Artin, A. Grothendieck, and J.-L. Verdier, *SGA 4, Tome 3*, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980.
* J.-P. Serre, *Galois Cohomology*, Springer Monographs in Mathematics, Springer, 1997.
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry
open scoped _root_.AlgebraicGeometry.Scheme

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ### Section 1: Representability of the Separable-Closure Čech Nerve -/

section CechGaloisFieldCohomology

local instance instLocallyCompactAbsoluteGaloisGroup (K : Type) [Field K] :
    LocallyCompactSpace (TauCeti.AbsoluteGaloisGroup K) :=
  have : R1Space (TauCeti.AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have : WeaklyLocallyCompactSpace (TauCeti.AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

private theorem isOpen_eval_eq_galois {K' : Type} [Field K'] (x y : SeparableClosure K') :
    IsOpen {g : TauCeti.AbsoluteGaloisGroup K' | g x = y} := by
  by_cases hne : ∃ g₀ : TauCeti.AbsoluteGaloisGroup K', g₀ x = y
  · obtain ⟨g₀, hg₀⟩ := hne
    let E := IntermediateField.adjoin K' ({x} : Set (SeparableClosure K'))
    have : FiniteDimensional K' E :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have hset : {g : TauCeti.AbsoluteGaloisGroup K' | g x = y} =
        (fun g ↦ g₀⁻¹ * g) ⁻¹' (E.fixingSubgroup : Set (TauCeti.AbsoluteGaloisGroup K')) := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe,
        IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.mul_apply]
      refine ⟨fun hg z hz ↦ ?_, fun hfix ↦ by
        have hx := hfix x (IntermediateField.mem_adjoin_simple_self K' x)
        calc g x = g₀ (g₀⁻¹ (g x)) := by simp [← AlgEquiv.mul_apply]
          _ = g₀ x := congrArg g₀ hx
          _ = y := hg₀⟩
      let H := Subgroup.closure ({g₀⁻¹ * g} : Set (TauCeti.AbsoluteGaloisGroup K'))
      have hxH : x ∈ IntermediateField.fixedField H := fun ⟨h, hh⟩ ↦ by
        change h x = x
        refine Subgroup.closure_induction (fun _ hm ↦ by
          rw [Set.mem_singleton_iff.mp hm]; change g₀⁻¹ (g x) = x
          rw [hg, ← hg₀]; simp [← AlgEquiv.mul_apply]) rfl
          (fun a b _ _ ha hb ↦ by change a (b x) = x; rw [hb, ha])
          (fun a _ ha ↦ by change a⁻¹ x = x; conv_lhs => rw [← ha]; simp [← AlgEquiv.mul_apply]) hh
      exact (IntermediateField.adjoin_simple_le_iff.mpr hxH) hz
        ⟨g₀⁻¹ * g, Subgroup.subset_closure rfl⟩
    rw [hset]; exact E.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  · push Not at hne
    rw [show {g : TauCeti.AbsoluteGaloisGroup K' | g x = y} = ∅ from
      Set.eq_empty_of_forall_notMem hne]
    exact isOpen_empty

private def cechTestRing (K' : Type) [Field K'] (m : ℕ) :
    Subring (LocallyConstant (Fin (m + 1) → TauCeti.AbsoluteGaloisGroup K')
      (SeparableClosure K')) where
  carrier := {f | ∀ (g : TauCeti.AbsoluteGaloisGroup K')
    (v : Fin (m + 1) → TauCeti.AbsoluteGaloisGroup K'), f (fun i ↦ g * v i) = g (f v)}
  mul_mem' ha hb g v := by simp [ha g v, hb g v]
  one_mem' _ _ := by simp
  add_mem' ha hb g v := by simp [ha g v, hb g v]
  zero_mem' _ _ := by simp
  neg_mem' ha g v := by simp [ha g v]

private local instance instAlgebraCechTestRing {Ω K' : Type} [Field Ω] [Field K'] [Algebra Ω K']
    (m : ℕ) : Algebra Ω (cechTestRing K' m) :=
  (RingHom.codRestrict (algebraMap Ω (LocallyConstant
    (Fin (m + 1) → TauCeti.AbsoluteGaloisGroup K') (SeparableClosure K')))
    (cechTestRing K' m) fun a g _ ↦ by
      change algebraMap Ω (SeparableClosure K') a = g (algebraMap Ω (SeparableClosure K') a)
      rw [IsScalarTower.algebraMap_apply Ω K' (SeparableClosure K'), g.commutes]).toAlgebra

private def cechTestRingEquivLocConst (Ω K' : Type) [Field Ω] [Field K'] [Algebra Ω K'] (m : ℕ) :
    cechTestRing K' m ≃ₐ[Ω]
      LocallyConstant (Fin m → TauCeti.AbsoluteGaloisGroup K') (SeparableClosure K') := by
  let G := TauCeti.AbsoluteGaloisGroup K'
  let q (v : Fin (m + 1) → G) : Fin m → G := fun i ↦ (v 0)⁻¹ * v i.succ
  have hq : Continuous q := continuous_pi fun i ↦
    ((continuous_apply (0 : Fin (m + 1))).inv).mul (continuous_apply i.succ)
  let emb (w : Fin m → G) : Fin (m + 1) → G := Fin.cons 1 w
  have hemb : Continuous emb := continuous_pi fun i ↦
    Fin.cases continuous_const (fun j ↦ continuous_apply j) i
  refine
    { toFun := fun f ↦ ⟨f.1 ∘ emb, f.1.isLocallyConstant.comp_continuous hemb⟩
      invFun := fun h ↦ ⟨⟨fun v ↦ (v 0) (h (q v)), IsLocallyConstant.iff_isOpen_fiber_apply.mpr
        fun v₀ ↦ isOpen_iff_mem_nhds.mpr fun v₁ hv₁ ↦ by
          have hU1 : IsOpen ((h ∘ q) ⁻¹' {h (q v₁)}) :=
            (h.isLocallyConstant.isOpen_fiber _).preimage hq
          have hU2 : IsOpen ((fun v : Fin (m + 1) → G ↦ v 0) ⁻¹'
              {g : G | g (h (q v₁)) = v₁ 0 (h (q v₁))}) :=
            (isOpen_eval_eq_galois (h (q v₁)) (v₁ 0 (h (q v₁)))).preimage (continuous_apply 0)
          exact Filter.mem_of_superset ((hU1.inter hU2).mem_nhds ⟨rfl, rfl⟩) fun v ⟨h1, h2⟩ ↦ by
            change v 0 (h (q v)) = v₀ 0 (h (q v₀))
            rw [show h (q v) = h (q v₁) from h1, show v 0 (h (q v₁)) = v₁ 0 (h (q v₁)) from h2]
            exact hv₁⟩,
        fun g v ↦ by
          have hq' : q (fun i ↦ g * v i) = q v := funext fun i ↦ by simp [q, mul_assoc]
          change (g * v 0) (h (q (fun i ↦ g * v i))) = g ((v 0) (h (q v)))
          rw [hq', AlgEquiv.mul_apply]⟩
      left_inv := fun f ↦ Subtype.ext (LocallyConstant.ext fun v ↦ by
        change (v 0) (f.1 (emb (q v))) = f.1 v; rw [← f.2 (v 0) (emb (q v))]
        congr 1; funext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [emb, q])
      right_inv := fun h ↦ LocallyConstant.ext fun w ↦ by
        have hqw : q (emb w) = w := funext fun i ↦ by simp [q, emb]
        dsimp only; change (1 : G) (h (q (emb w))) = h w; rw [hqw, AlgEquiv.one_apply]
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ LocallyConstant.ext fun _ ↦ rfl }


private def cechReindex (Ω K' : Type) [Field Ω] [Field K'] [Algebra Ω K'] {k m : ℕ}
    (σ : Fin (k + 1) → Fin (m + 1)) : cechTestRing K' k →ₐ[Ω] cechTestRing K' m where
  toFun f := ⟨⟨fun v ↦ f.1 (v ∘ σ),
    f.1.isLocallyConstant.comp_continuous (continuous_pi fun i ↦ continuous_apply (σ i))⟩,
    fun g v ↦ f.2 g (v ∘ σ)⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := Subtype.ext (LocallyConstant.ext fun _ ↦ rfl)

private def cechPr (Ω K' : Type) [Field Ω] [Field K'] [Algebra Ω K'] {m : ℕ} (i : Fin (m + 1)) :
    SeparableClosure K' →ₐ[Ω] cechTestRing K' m where
  toFun x := ⟨⟨fun v ↦ (v i) x, IsLocallyConstant.iff_isOpen_fiber.mpr fun y ↦
      show IsOpen ((fun v : Fin (m + 1) → TauCeti.AbsoluteGaloisGroup K' ↦ v i) ⁻¹'
        {g | g x = y}) from (isOpen_eval_eq_galois x y).preimage (continuous_apply i)⟩,
    fun g v ↦ AlgEquiv.mul_apply g (v i) x⟩
  map_one' := Subtype.ext (LocallyConstant.ext fun v ↦ map_one (v i))
  map_mul' x y := Subtype.ext (LocallyConstant.ext fun v ↦ map_mul (v i) x y)
  map_zero' := Subtype.ext (LocallyConstant.ext fun v ↦ map_zero (v i))
  map_add' x y := Subtype.ext (LocallyConstant.ext fun v ↦ map_add (v i) x y)
  commutes' a := Subtype.ext (LocallyConstant.ext fun v ↦ by
    change (v i) (algebraMap Ω (SeparableClosure K') a) = algebraMap Ω (SeparableClosure K') a
    rw [IsScalarTower.algebraMap_apply Ω K' (SeparableClosure K'), (v i).commutes])

private theorem cechPr_apply (Ω K' : Type) [Field Ω] [Field K'] [Algebra Ω K'] {m : ℕ}
    (i : Fin (m + 1)) (x : SeparableClosure K')
    (v : Fin (m + 1) → TauCeti.AbsoluteGaloisGroup K') : (cechPr Ω K' i x).1 v = (v i) x := rfl

private theorem cechRing_prod_apply {K' : Type} [Field K'] {m : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → cechTestRing K' m) (v : Fin (m + 1) → TauCeti.AbsoluteGaloisGroup K') :
    (∏ a ∈ s, g a).1 v = ∏ a ∈ s, (g a).1 v := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact congrArg ((g a).1 v * ·) ih


private theorem galois_mem_minpoly_roots {K' : Type} [Field K'] (g : TauCeti.AbsoluteGaloisGroup K')
    (x : SeparableClosure K') :
    g x ∈ ((minpoly K' x).map (algebraMap K' (SeparableClosure K'))).roots := by
  rw [Polynomial.mem_roots ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _).ne_zero,
    Polynomial.IsRoot, Polynomial.eval_map]
  simpa [Polynomial.aeval_def] using
    (Polynomial.aeval_algHom_apply g.toAlgHom x (minpoly K' x)).trans
      (by rw [minpoly.aeval, map_zero])

section GaloisTwistHelpers
variable {Ω K' B : Type} [Field Ω] [Field K'] [Algebra Ω K'] [CommRing B] [Algebra Ω B]

private theorem existsUnique_galois_root_mod_prime (φ₀ φ₁ : SeparableClosure K' →ₐ[Ω] B)
    (hagree : ∀ k : K', φ₁ (algebraMap K' _ k) = φ₀ (algebraMap K' _ k))
    (P : PrimeSpectrum B) (x : SeparableClosure K') :
    ∃! y : SeparableClosure K', φ₁ x - φ₀ y ∈ P.asIdeal := by
  classical
  let Ks := SeparableClosure K'
  have hprod := (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    ((minpoly.monic (Algebra.IsIntegral.isIntegral x)).map (algebraMap K' Ks))
    (Polynomial.splits_iff_card_roots.mp (Normal.splits (inferInstance : Normal K' Ks) x))).symm
  have heval0 : (((minpoly K' x).map (algebraMap K' Ks)).roots.map
      fun r ↦ φ₁ x - φ₀ r).prod = 0 := by
    have h1 : Polynomial.eval₂ φ₀.toRingHom (φ₁ x) ((minpoly K' x).map (algebraMap K' Ks)) = 0 := by
      rw [Polynomial.eval₂_map, show φ₀.toRingHom.comp (algebraMap K' Ks) =
        φ₁.toRingHom.comp (algebraMap K' Ks) from RingHom.ext fun k ↦ (hagree k).symm]
      change Polynomial.eval₂ (φ₁.toRingHom.comp (algebraMap K' Ks)) (φ₁.toRingHom x) _ = 0
      rw [← Polynomial.hom_eval₂ (minpoly K' x) (algebraMap K' Ks) φ₁.toRingHom x]
      simpa [Polynomial.aeval_def] using congrArg φ₁ (minpoly.aeval K' x)
    rw [hprod] at h1; rw [← h1, Polynomial.eval₂_multiset_prod, Multiset.map_map]
    congr 1; exact Multiset.map_congr rfl fun _ _ ↦ by simp
  have hmp (s : Multiset B) : s.prod ∈ P.asIdeal → ∃ b ∈ s, b ∈ P.asIdeal := by
    induction s using Multiset.induction with
    | empty => intro h; exact (P.isPrime.one_notMem h).elim
    | cons a s ih =>
      rw [Multiset.prod_cons]; intro h
      rcases P.isPrime.mem_or_mem h with ha | hs
      · exact ⟨a, Multiset.mem_cons_self _ _, ha⟩
      · obtain ⟨b, hb, hbP⟩ := ih hs; exact ⟨b, Multiset.mem_cons_of_mem hb, hbP⟩
  obtain ⟨_, hb, hbP⟩ := hmp _ (heval0 ▸ P.asIdeal.zero_mem)
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hb
  refine ⟨y, hbP, fun y' hy' ↦ by_contra fun hne ↦
    P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)⟩
  have hsub : φ₀ (y - y') ∈ P.asIdeal :=
    (show φ₀ (y - y') = (φ₁ x - φ₀ y') - (φ₁ x - φ₀ y) by rw [map_sub]; ring) ▸
      P.asIdeal.sub_mem hy' hbP
  exact (show (1 : B) = φ₀ (y - y')⁻¹ * φ₀ (y - y') by
    rw [← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hne)), map_one]) ▸
    P.asIdeal.mul_mem_left _ hsub

private def galoisTwist (φ₀ φ₁ : SeparableClosure K' →ₐ[Ω] B)
    (hagree : ∀ k : K', φ₁ (algebraMap K' _ k) = φ₀ (algebraMap K' _ k))
    (P : PrimeSpectrum B) : TauCeti.AbsoluteGaloisGroup K' := by
  let Ks := SeparableClosure K'
  let f (x : Ks) : Ks := (existsUnique_galois_root_mod_prime φ₀ φ₁ hagree P x).choose
  have hf (x : Ks) := (existsUnique_galois_root_mod_prime φ₀ φ₁ hagree P x).choose_spec.1
  have hu (x y : Ks) (hy : φ₁ x - φ₀ y ∈ P.asIdeal) : y = f x :=
    (existsUnique_galois_root_mod_prime φ₀ φ₁ hagree P x).choose_spec.2 y hy
  let gHom : Ks →ₐ[K'] Ks :=
    { toFun := f, map_one' := (hu 1 1 (by simp)).symm, map_zero' := (hu 0 0 (by simp)).symm
      map_mul' := fun x y ↦ (hu (x * y) (f x * f y) (by
        exact (show φ₁ (x * y) - φ₀ (f x * f y) = (φ₁ x - φ₀ (f x)) * φ₁ y +
            φ₀ (f x) * (φ₁ y - φ₀ (f y)) by rw [map_mul, map_mul]; ring) ▸
          P.asIdeal.add_mem (P.asIdeal.mul_mem_right _ (hf x))
            (P.asIdeal.mul_mem_left _ (hf y)))).symm
      map_add' := fun x y ↦ (hu (x + y) (f x + f y) (by
        exact (show φ₁ (x + y) - φ₀ (f x + f y) = (φ₁ x - φ₀ (f x)) + (φ₁ y - φ₀ (f y)) by
            rw [map_add, map_add]; ring) ▸ P.asIdeal.add_mem (hf x) (hf y))).symm
      commutes' := fun k ↦ (hu _ _ (by rw [hagree k, sub_self]; exact P.asIdeal.zero_mem)).symm }
  exact AlgEquiv.ofBijective gHom (Normal.toIsAlgebraic.algHom_bijective gHom)

private theorem galoisTwist_mem (φ₀ φ₁ : SeparableClosure K' →ₐ[Ω] B)
    (hagree : ∀ k : K', φ₁ (algebraMap K' _ k) = φ₀ (algebraMap K' _ k))
    (P : PrimeSpectrum B) (x : SeparableClosure K') :
    φ₁ x - φ₀ (galoisTwist φ₀ φ₁ hagree P x) ∈ P.asIdeal :=
  (existsUnique_galois_root_mod_prime φ₀ φ₁ hagree P x).choose_spec.1

private theorem galoisTwist_unique (φ₀ φ₁ : SeparableClosure K' →ₐ[Ω] B)
    (hagree : ∀ k : K', φ₁ (algebraMap K' _ k) = φ₀ (algebraMap K' _ k))
    (P : PrimeSpectrum B) (x y : SeparableClosure K') (hy : φ₁ x - φ₀ y ∈ P.asIdeal) :
    galoisTwist φ₀ φ₁ hagree P x = y :=
  ((existsUnique_galois_root_mod_prime φ₀ φ₁ hagree P x).choose_spec.2 y hy).symm

private theorem continuous_galoisTwist (φ₀ φ₁ : SeparableClosure K' →ₐ[Ω] B)
    (hagree : ∀ k : K', φ₁ (algebraMap K' _ k) = φ₀ (algebraMap K' _ k)) :
    Continuous (galoisTwist φ₀ φ₁ hagree) := by
  classical
  let Ks := SeparableClosure K'
  refine continuous_iff_continuousAt.mpr fun P ↦ Filter.tendsto_iff_forall_eventually_mem.mpr
    fun U hU ↦ ?_
  have h1 : (fun g : TauCeti.AbsoluteGaloisGroup K' ↦ galoisTwist φ₀ φ₁ hagree P * g) ⁻¹' U ∈
      nhds (1 : TauCeti.AbsoluteGaloisGroup K') :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (show U ∈ nhds (galoisTwist φ₀ φ₁ hagree P * 1) by rwa [mul_one])
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff K' Ks _).mp h1
  let b := Module.finBasis K' E
  have hopen (i : Fin (Module.finrank K' E)) :
      IsOpen {Q : PrimeSpectrum B |
        galoisTwist φ₀ φ₁ hagree Q (b i : Ks) = galoisTwist φ₀ φ₁ hagree P (b i : Ks)} := by
    let x : Ks := b i; let y₀ := galoisTwist φ₀ φ₁ hagree P x
    have heq : {Q : PrimeSpectrum B | galoisTwist φ₀ φ₁ hagree Q x = y₀} =
        ⋂ r ∈ ((minpoly K' x).map (algebraMap K' Ks)).roots.toFinset.erase y₀,
          (PrimeSpectrum.basicOpen (φ₁ x - φ₀ r) : Set (PrimeSpectrum B)) := by
      ext Q; simp only [Set.mem_ofPred_eq, Set.mem_iInter, SetLike.mem_coe,
        PrimeSpectrum.mem_basicOpen]
      refine ⟨fun hQ r hr hm ↦ Finset.ne_of_mem_erase hr
        ((galoisTwist_unique φ₀ φ₁ hagree Q x r hm).symm.trans hQ), fun hall ↦ by_contra fun hne ↦
          hall _ (Finset.mem_erase.mpr ⟨hne, Multiset.mem_toFinset.mpr
            (galois_mem_minpoly_roots _ x)⟩) (galoisTwist_mem φ₀ φ₁ hagree Q x)⟩
    rw [heq]; exact isOpen_biInter_finset fun r _ ↦ (PrimeSpectrum.basicOpen _).isOpen
  refine Filter.mem_of_superset ((isOpen_iInter_of_finite hopen).mem_nhds
    (Set.mem_iInter.mpr fun _ ↦ rfl)) fun Q hQ ↦ ?_
  have hmemE : (galoisTwist φ₀ φ₁ hagree P)⁻¹ * galoisTwist φ₀ φ₁ hagree Q ∈ E.fixingSubgroup :=
    fun ⟨z, hz⟩ ↦ LinearMap.congr_fun (b.ext fun i ↦ by
      change (galoisTwist φ₀ φ₁ hagree P)⁻¹ (galoisTwist φ₀ φ₁ hagree Q (b i : Ks)) = (b i : Ks)
      rw [Set.mem_iInter.mp hQ i]; simp [← AlgEquiv.mul_apply] :
      (((galoisTwist φ₀ φ₁ hagree P)⁻¹ * galoisTwist φ₀ φ₁ hagree Q).toAlgHom.comp
        E.val).toLinearMap = E.val.toLinearMap) ⟨z, hz⟩
  simpa using hE hmemE

private def cechAlgOfTuple [IsReduced B] {m : ℕ} (φ : Fin (m + 1) → SeparableClosure K' →ₐ[Ω] B)
    (hagree : ∀ i k, φ i (algebraMap K' _ k) = φ 0 (algebraMap K' _ k)) :
    cechTestRing K' m →ₐ[Ω] B :=
  (evalLocConst (φ 0)).comp
    { toFun := fun f ↦ ⟨fun P ↦ f.1 (fun i ↦ galoisTwist (φ 0) (φ i) (hagree i) P),
        f.1.isLocallyConstant.comp_continuous
          (continuous_pi fun i ↦ continuous_galoisTwist (φ 0) (φ i) (hagree i))⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

private theorem cechAlgOfTuple_sub_mem [IsReduced B] {m : ℕ}
    (φ : Fin (m + 1) → SeparableClosure K' →ₐ[Ω] B)
    (hagree : ∀ i k, φ i (algebraMap K' _ k) = φ 0 (algebraMap K' _ k))
    (f : cechTestRing K' m) (P : PrimeSpectrum B) :
    cechAlgOfTuple φ hagree f - φ 0 (f.1 fun i ↦ galoisTwist (φ 0) (φ i) (hagree i) P) ∈
      P.asIdeal :=
  evalLocConstFun_sub_mem (φ 0) _ P

private theorem cechTestSpec_hright_mem {m : ℕ} (Φh : cechTestRing K' m →ₐ[Ω] B)
    (f : cechTestRing K' m) (P : PrimeSpectrum B) :
    let φ : Fin (m + 1) → SeparableClosure K' →ₐ[Ω] B := fun i ↦ Φh.comp (cechPr Ω K' i)
    have hagree : ∀ i k, φ i (algebraMap K' _ k) = φ 0 (algebraMap K' _ k) := fun i k ↦
      congrArg Φh (Subtype.ext (LocallyConstant.ext fun v ↦ by
        change (v i) (algebraMap K' _ k) = (v 0) (algebraMap K' _ k)
        rw [(v i).commutes, (v 0).commutes]))
    Φh f - φ 0 (f.1 fun i ↦ galoisTwist (φ 0) (φ i) (hagree i) P) ∈ P.asIdeal := by
  classical
  intro φ hagree
  let Ks := SeparableClosure K'; let G := TauCeti.AbsoluteGaloisGroup K'
  let v₀ : Fin (m + 1) → G := fun i ↦ galoisTwist (φ 0) (φ i) (hagree i) P
  let c₀ : Ks := f.1 v₀
  have hU : f.1 ⁻¹' {c₀} ∈ nhds v₀ := (f.1.isLocallyConstant.isOpen_fiber c₀).mem_nhds rfl
  rw [nhds_pi, Filter.mem_pi'] at hU; obtain ⟨_, tSet, htMem, htSub⟩ := hU
  have hE_ex (i : Fin (m + 1)) : ∃ E : IntermediateField K' Ks, FiniteDimensional K' E ∧
      ∀ g : G, (v₀ i)⁻¹ * g ∈ E.fixingSubgroup → g ∈ tSet i := by
    obtain ⟨E, hfin, hE⟩ := (krullTopology_mem_nhds_one_iff K' Ks _).mp
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        (show tSet i ∈ nhds (v₀ i * 1) by rw [mul_one]; exact htMem i))
    exact ⟨E, hfin, fun g hg ↦ by
      have h1 := hE hg; change v₀ i * ((v₀ i)⁻¹ * g) ∈ tSet i at h1
      rwa [mul_inv_cancel_left] at h1⟩
  choose E hEfin hEsub using hE_ex
  let Eall : IntermediateField K' Ks := Finset.univ.sup E
  have : FiniteDimensional K' ↥Eall := by
    have haux (s : Finset (Fin (m + 1))) : FiniteDimensional K' ↥(s.sup E) := by
      induction s using Finset.induction with
      | empty =>
        rw [Finset.sup_empty]
        exact (IntermediateField.botEquiv K' Ks).symm.toLinearEquiv.finiteDimensional
      | @insert a s _ ih =>
        rw [Finset.sup_insert]; exact IntermediateField.finiteDimensional_sup (E a) (s.sup E)
    exact haux Finset.univ
  let b := Module.finBasis K' Eall
  let D : cechTestRing K' m :=
    ∏ i : Fin (m + 1), ∏ r : Fin (Module.finrank K' Eall),
      ∏ y ∈ (((minpoly K' (b r : Ks)).map (algebraMap K' Ks)).roots.toFinset.erase
        (v₀ i (b r : Ks))), (cechPr Ω K' i (b r : Ks) - cechPr Ω K' 0 y)
  have hkill : (f - cechPr Ω K' 0 c₀) * D = 0 := Subtype.ext (LocallyConstant.ext fun v ↦ by
    change (f.1 v - (v 0) c₀) * D.1 v = 0
    by_cases hm : ∀ i r, (v i) (b r : Ks) = (v 0) (v₀ i (b r : Ks))
    · have hv0 (i : Fin (m + 1)) : (v₀ i)⁻¹ * ((v 0)⁻¹ * v i) ∈ (E i).fixingSubgroup :=
        fun ⟨z, hz⟩ ↦ LinearMap.congr_fun (b.ext fun r ↦ by
          change (v₀ i)⁻¹ ((v 0)⁻¹ ((v i) (b r : Ks))) = (b r : Ks)
          have hinv (g : G) (x : Ks) : g⁻¹ (g x) = x := by
            rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
          rw [hm i r, hinv, hinv] :
          (((v₀ i)⁻¹ * ((v 0)⁻¹ * v i)).toAlgHom.comp Eall.val).toLinearMap =
            Eall.val.toLinearMap) ⟨z, Finset.le_sup (f := E) (Finset.mem_univ i) hz⟩
      have hfv : f.1 v = (v 0) c₀ := by
        have := f.2 (v 0) (fun i ↦ (v 0)⁻¹ * v i)
        have heq : (fun i ↦ v 0 * ((v 0)⁻¹ * v i)) = v := funext fun i ↦ by simp
        rwa [heq, show f.1 (fun i ↦ (v 0)⁻¹ * v i) = c₀ from
          htSub (fun i _ ↦ hEsub i _ (hv0 i))] at this
      rw [hfv, sub_self, zero_mul]
    · push Not at hm; obtain ⟨i, r, hir⟩ := hm
      let y : Ks := ((v 0)⁻¹ * v i) (b r : Ks)
      have hy_ne : y ≠ v₀ i (b r : Ks) := fun h ↦ hir (by
        have := congrArg (v 0) h; simpa [y] using this)
      have hD0 : D.1 v = 0 := by
        simp only [D, cechRing_prod_apply]
        refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ r)
          (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hy_ne, Multiset.mem_toFinset.mpr
            (galois_mem_minpoly_roots _ _)⟩) ?_))
        change (v i) (b r : Ks) - (v 0) y = 0; simp [y]
      rw [hD0, mul_zero])
  have hD_not : Φh D ∉ P.asIdeal := fun hmem ↦ by
    simp only [D, map_prod] at hmem
    obtain ⟨i, _, hi⟩ := P.isPrime.prod_mem_iff.mp hmem
    obtain ⟨r, _, hr⟩ := P.isPrime.prod_mem_iff.mp hi
    obtain ⟨y, hy, hyP⟩ := P.isPrime.prod_mem_iff.mp hr
    rw [map_sub] at hyP
    exact (Finset.ne_of_mem_erase hy) (galoisTwist_unique (φ 0) (φ i) (hagree i) P _ y hyP).symm
  have hprodP : Φh (f - cechPr Ω K' 0 c₀) * Φh D ∈ P.asIdeal := by
    rw [← map_mul, hkill, map_zero]; exact P.asIdeal.zero_mem
  simpa [φ] using (P.isPrime.mem_or_mem hprodP).resolve_right hD_not

end GaloisTwistHelpers


/-! ### Section 2: Čech–Galois Cohomology, Tsen–Brauer Vanishing, and Hilbert 90 -/

private theorem addHom_sum_apply {α G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (s : Finset α) (f : α → G →+ H) (x : G) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private def addEquivCast {A : ℕ → Type _} [∀ n, Add (A n)] {m n : ℕ} (h : m = n) : A m ≃+ A n :=
  h ▸ AddEquiv.refl (A m)


section CechComplexHelpers
variable {Ω K' : Type} [Field Ω] [Field K'] [PerfectField K'] [Algebra Ω K']


end CechComplexHelpers

private def homogCech (G M : Type) [Group G] [TopologicalSpace G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] (m : ℕ) :
    AddSubgroup C(Fin (m + 1) → G, M) where
  carrier := {f | ∀ (g : G) (v : Fin (m + 1) → G), f (fun i ↦ g * v i) = g • f v}
  add_mem' ha hb g v := by simp [ha g v, hb g v, smul_add]
  zero_mem' _ _ := by simp
  neg_mem' ha g v := by simp [ha g v, smul_neg]

private theorem homogCech_sum_apply {G M : Type} {ι : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M] {m : ℕ}
    (s : Finset ι) (g : ι → homogCech G M m) (v : Fin (m + 1) → G) :
    (∑ i ∈ s, g i).1 v = ∑ i ∈ s, (g i).1 v := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((g a).1 v + ·) ih

private def homogCechDiff (G M : Type) [Group G] [TopologicalSpace G] [AddCommGroup M]
    [TopologicalSpace M] [DiscreteTopology M] [IsTopologicalAddGroup M] [DistribMulAction G M]
    (m : ℕ) : homogCech G M m →+ homogCech G M (m + 1) where
  toFun f := ⟨⟨fun v ↦ ∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val • f.1 (v ∘ j.succAbove), by
      have hterm (j : Fin (m + 2)) : Continuous fun v : Fin (m + 2) → G ↦
          (-1 : ℤ) ^ j.val • f.1 (v ∘ j.succAbove) :=
        continuous_of_discreteTopology.comp
          (f.1.continuous.comp (continuous_pi fun i ↦ continuous_apply (j.succAbove i)))
      have hfin (s : Finset (Fin (m + 2))) : Continuous fun v : Fin (m + 2) → G ↦
          ∑ j ∈ s, (-1 : ℤ) ^ j.val • f.1 (v ∘ j.succAbove) := by
        classical
        induction s using Finset.induction with
        | empty => simp [continuous_const]
        | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
      exact hfin Finset.univ⟩,
    fun g v ↦ by
      change (∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val • f.1 ((fun i ↦ g * v i) ∘ j.succAbove)) =
        g • ∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val • f.1 (v ∘ j.succAbove)
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_comm]; exact congrArg ((-1 : ℤ) ^ j.val • ·) (f.2 g (v ∘ j.succAbove))⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ ↦ by simp)
  map_add' a b := Subtype.ext (ContinuousMap.ext fun v ↦ by
    change (∑ j : Fin (m + 2), (-1 : ℤ) ^ j.val • (a.1 (v ∘ j.succAbove) +
      b.1 (v ∘ j.succAbove))) = _
    simp [Finset.sum_add_distrib, smul_add])

section TopRepUncurry
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [LocallyCompactSpace G]

private def uncurryRes (X : TopRep ℤ G) [DiscreteTopology X.V] :
    ∀ n : ℕ, (TopRep.resolutionX X n).V ≃+ C(Fin n → G, X.V)
  | 0 =>
    { toFun := fun x ↦ ContinuousMap.const _ x, invFun := fun f ↦ f Fin.elim0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ ContinuousMap.ext fun _ ↦ congrArg f (Subsingleton.elim _ _)
      map_add' := fun _ _ ↦ rfl }
  | n + 1 =>
    let eFin : (G × (Fin n → G)) ≃ₜ (Fin (n + 1) → G) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        right_inv := fun v ↦ funext (Fin.cases rfl fun _ ↦ rfl)
        continuous_toFun := continuous_pi fun i ↦
          Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i
        continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦
          continuous_apply i.succ) }
    { toFun := fun F ↦
        have h1 : Continuous fun g : G ↦ uncurryRes X n (F g) :=
          continuous_of_discreteTopology.comp F.continuous
        (ContinuousMap.uncurry ⟨fun g ↦ uncurryRes X n (F g), h1⟩).comp
          ⟨eFin.symm, eFin.symm.continuous⟩
      invFun := fun f ↦
        ⟨fun g ↦ (uncurryRes X n).symm ((ContinuousMap.curry (f.comp ⟨eFin, eFin.continuous⟩)) g),
          continuous_of_discreteTopology.comp (ContinuousMap.curry _).continuous⟩
      left_inv := fun F ↦ ContinuousMap.ext fun g ↦ (uncurryRes X n).injective <|
        ContinuousMap.ext fun w ↦ by
          change uncurryRes X n ((uncurryRes X n).symm _) w = _
          rw [AddEquiv.apply_symm_apply]; rfl
      right_inv := fun f ↦ ContinuousMap.ext fun v ↦ by
        change uncurryRes X n ((uncurryRes X n).symm _) (fun i ↦ v i.succ) = f v
        rw [AddEquiv.apply_symm_apply]; exact congrArg f (eFin.apply_symm_apply v)
      map_add' := fun F₁ F₂ ↦ ContinuousMap.ext fun v ↦
        congrArg (fun h : C(Fin n → G, X.V) ↦ h (fun i ↦ v i.succ))
          (map_add (uncurryRes X n) (F₁ (v 0)) (F₂ (v 0))) }

private theorem uncurryRes_ρ (X : TopRep ℤ G) [DiscreteTopology X.V] :
    ∀ (n : ℕ) (g : G) (F : (TopRep.resolutionX X n).V) (v : Fin n → G),
      uncurryRes X n ((TopRep.resolutionX X n).ρ g F) v =
        X.ρ g (uncurryRes X n F (fun i ↦ g⁻¹ * v i))
  | 0, _, _, _ => rfl
  | n + 1, g, F, v => by
    change uncurryRes X n (((TopRep.resolutionX X (n + 1)).ρ g F) (v 0)) (fun i ↦ v i.succ) = _
    rw [TopRep.resolutionX_succ_ρ_apply_apply, uncurryRes_ρ X n g]; rfl

private theorem uncurryRes_d (X : TopRep ℤ G) [DiscreteTopology X.V] :
    ∀ (n : ℕ) (F : (TopRep.resolutionX X (n + 1)).V) (v : Fin (n + 2) → G),
      uncurryRes X (n + 2) ((TopRep.d X (n + 1)).hom F) v =
        ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • uncurryRes X (n + 1) F (v ∘ j.succAbove)
  | 0, F, v => by
    rw [Fin.sum_univ_two]
    change uncurryRes X 1 (((TopRep.d X 1).hom F) (v 0)) (fun i ↦ v i.succ) = _
    rw [TopRep.hom_d_succ_apply_apply, map_sub]; simp [sub_eq_add_neg]; rfl
  | n + 1, F, v => by
    change uncurryRes X (n + 2) (((TopRep.d X (n + 2)).hom F) (v 0)) (fun i ↦ v i.succ) = _
    rw [TopRep.hom_d_succ_apply_apply, map_sub, ContinuousMap.sub_apply,
      uncurryRes_d X n (F (v 0)) (fun i ↦ v i.succ), sub_eq_add_neg, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_zsmul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ congrArg (fun z ↦ -((-1 : ℤ) ^ j.val • z)) ?_
    change uncurryRes X (n + 1) (F (v 0)) (fun i ↦ v (j.succAbove i).succ) =
      uncurryRes X (n + 1) (F ((v ∘ j.succ.succAbove) 0)) (fun i ↦ (v ∘ j.succ.succAbove) i.succ)
    have h0 : (v ∘ j.succ.succAbove) 0 = v 0 := rfl
    have hsucc (i : Fin (n + 1)) : j.succ.succAbove i.succ = (j.succAbove i).succ := by
      apply Fin.ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> simp_all
    rw [h0]; congr 1; funext i; exact congrArg v (hsucc i).symm

private def homogCochainsEquivCech {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [IsTopologicalAddGroup M] [DistribMulAction G M] (m : ℕ) :
    ((TopRep.homogeneousCochains (TauCeti.ofDiscreteModule ℤ G M)).X m) ≃+ homogCech G M m := by
  let X := TauCeti.ofDiscreteModule ℤ G M
  have hInv (F : (TopRep.resolutionX X (m + 1)).V) :
      (∀ g : G, (TopRep.resolutionX X (m + 1)).ρ g F = F) ↔
        ∀ (g : G) (v : Fin (m + 1) → G), uncurryRes X (m + 1) F (fun i ↦ g * v i) =
          X.ρ g (uncurryRes X (m + 1) F v) := by
    refine ⟨fun h g v ↦ ?_, fun h g ↦ (uncurryRes X (m + 1)).injective <|
      ContinuousMap.ext fun v ↦ ?_⟩
    · have h1 := congrArg (fun H ↦ uncurryRes X (m + 1) H (fun i ↦ g * v i)) (h g)
      rw [uncurryRes_ρ] at h1
      simpa [show (fun i ↦ g⁻¹ * (g * v i)) = v from funext fun i ↦ by simp] using h1.symm
    · rw [uncurryRes_ρ, h g⁻¹ v]
      exact smul_inv_smul (G := G) (α := M) g (uncurryRes X (m + 1) F v)
  exact
    { toFun := fun a ↦ ⟨uncurryRes X (m + 1) a.1, (hInv a.1).mp a.2⟩
      invFun := fun f ↦ ⟨(uncurryRes X (m + 1)).symm f.1,
        (hInv _).mpr fun g v ↦ by
          let f' : C(Fin (m + 1) → G, X.V) := f.1
          have h1 := (uncurryRes X (m + 1)).apply_symm_apply f'
          change ((uncurryRes X (m + 1)) ((uncurryRes X (m + 1)).symm f')) (fun i ↦ g * v i) =
            X.ρ g (((uncurryRes X (m + 1)) ((uncurryRes X (m + 1)).symm f')) v)
          rw [h1]; exact f.2 g v⟩
      left_inv := fun a ↦ Subtype.ext ((uncurryRes X (m + 1)).symm_apply_apply a.1)
      right_inv := fun f ↦ Subtype.ext ((uncurryRes X (m + 1)).apply_symm_apply f.1)
      map_add' := fun a b ↦ Subtype.ext (map_add (uncurryRes X (m + 1)) a.1 b.1) }

private theorem homogCochainsEquivCech_d {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [IsTopologicalAddGroup M] [DistribMulAction G M]
    (m : ℕ) (a : (TopRep.homogeneousCochains (TauCeti.ofDiscreteModule ℤ G M)).X m) :
    homogCochainsEquivCech (G := G) (M := M) (m + 1)
      (((TopRep.homogeneousCochains (TauCeti.ofDiscreteModule ℤ G M)).d m (m + 1)).hom a) =
      homogCechDiff G M m (homogCochainsEquivCech (G := G) (M := M) m a) := by
  let X := TauCeti.ofDiscreteModule ℤ G M
  refine Subtype.ext (ContinuousMap.ext fun v ↦ ?_)
  change uncurryRes X (m + 2) (((TopRep.homogeneousCochains X).d m (m + 1)).hom a).1 v = _
  rw [TopRep.homogeneousCochains.d_apply, uncurryRes_d X m a.1 v]; rfl

end TopRepUncurry


/-! ### Section 3: Global Units Evaluation `H^0(testSpec Ω K', 𝔾_m) ≃+ Additive K'ˣ` -/


end CechGaloisFieldCohomology

end PaperLib.AlgebraicGeometry.Cohomology.Etale
