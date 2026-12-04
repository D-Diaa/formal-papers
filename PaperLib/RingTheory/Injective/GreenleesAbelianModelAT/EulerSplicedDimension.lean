module

public import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.EulerSplicedAbelian
public import PaperLib.CategoryTheory.Abelian.GlobalDimension
public import TauCeti.RingTheory.GlobalDimension
import PaperLib.RingTheory.Injective.GreenleesAbelianModelAT.EulerSplicedCategory
import PaperLib.RingTheory.MatlisDuality.InjectiveStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.Localization.Module
import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Global Homological Dimension of Noetherian Euler-Spliced Module Categories

This module proves the general global injective-dimension bound
`HasGlobalHomologicalDimLE (EulerSplicedModule R S) r` for any Noetherian commutative
`ℚ`-algebra `R` of global dimension `≤ r` and multiplicative submonoid `S ⊆ R` (with `S = ⊥`
when `r = 0`), by Matlis injective-envelope splitting of `S`-torsion submodules, surjective
localization of injectives, and the three-term short-exact-sequence argument for Euler-spliced
objects.

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.eulerSpliced_hasGlobalHomologicalDimLE`:
  `HasGlobalHomologicalDimLE (EulerSplicedModule R S) r` whenever `R` is a commutative
  Noetherian `ℚ`-algebra with `TauCeti.globalDimension.{u} R ≤ r` and `r = 0 → S = ⊥`.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy II: the algebra of the standard
  model*, J. Pure Appl. Algebra 216 (2012), 2541–2582.
-/

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open scoped TensorProduct DirectSum

universe u

public section

private def sTorsionSubmodule (R : Type u) [CommRing R] (S : Submonoid R)
    (M : Type u) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := { x : M | ∃ s ∈ S, s • x = 0 }
  add_mem' := fun {a b} ⟨s₁, hs₁, ha⟩ ⟨s₂, hs₂, hb⟩ ↦
    ⟨s₁ * s₂, S.mul_mem hs₁ hs₂, by
      rw [smul_add, mul_smul, smul_comm s₁ s₂ a, ha, smul_zero, zero_add, mul_smul, hb,
        smul_zero]⟩
  zero_mem' := ⟨1, S.one_mem, smul_zero 1⟩
  smul_mem' := fun r {x} ⟨s, hs, hx⟩ ↦
    ⟨s, hs, by rw [smul_comm, hx, smul_zero]⟩

private theorem sTorsionSubmodule_torsion {R : Type u} [CommRing R] (S : Submonoid R)
    {M : Type u} [AddCommGroup M] [Module R M] (x : sTorsionSubmodule R S M) :
    ∃ s ∈ S, s • x = 0 :=
  let ⟨s, hs, hx⟩ := x.2; ⟨s, hs, Subtype.ext hx⟩

private theorem sTorsion_of_injectiveEnvelope_mem_prime {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    {p : Ideal R} {E : Type u} [AddCommGroup E] [Module R E]
    {f : (R ⧸ p) →ₗ[R] E} (hf : TauCeti.IsInjectiveEnvelope f)
    {s : R} (hs : s ∈ p) (x : E) : ∃ n : ℕ, (s ^ n) • x = 0 := by
  let J : ℕ →o Ideal R :=
    { toFun := fun n ↦
        { carrier := { r : R | (r * s ^ n) • x = 0 }
          add_mem' := fun {a b} ha hb ↦ by
            change ((a + b) * s ^ n) • x = 0
            rw [add_mul, add_smul, ha, hb, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {a} ha ↦ by
            change ((c * a) * s ^ n) • x = 0
            rw [mul_assoc, mul_smul, ha, smul_zero] }
      monotone' := fun m n hmn r hr ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
        change (r * s ^ (m + k)) • x = 0
        rw [pow_add, ← mul_assoc, mul_comm (r * s ^ m) (s ^ k), mul_smul, hr, smul_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing R› J
  refine ⟨n, ?_⟩
  by_contra hne
  let y : E := (s ^ n) • x
  have hy_ne : Submodule.span R ({y} : Set E) ≠ ⊥ := by
    intro hbot
    apply hne
    have hy_mem : y ∈ (⊥ : Submodule R E) := hbot ▸ Submodule.subset_span (Set.mem_singleton y)
    exact hy_mem
  have hmeet : LinearMap.range f ⊓ Submodule.span R ({y} : Set E) ≠ ⊥ := fun hbot ↦
    hy_ne (TauCeti.isEssential_iff.mp hf.isEssential_range _ hbot)
  obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
  obtain ⟨q, hq⟩ := hz_mem.1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz_mem.2
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective p q
  have hsy : s • z = 0 := by
    rw [← hq, ← map_smul]
    have hsm : s • Submodule.Quotient.mk (p := p) a = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact p.mul_mem_right a hs
    rw [hsm, map_zero]
  have hr_succ : r ∈ J (n + 1) := by
    change (r * s ^ (n + 1)) • x = 0
    rw [pow_succ', ← mul_assoc, mul_comm r s, mul_assoc, mul_smul, mul_smul]
    change s • (r • y) = 0
    rw [hr, hsy]
  have hr_n : r ∈ J n := (hn (n + 1) (Nat.le_succ n)).symm ▸ hr_succ
  apply hz_ne
  rw [← hr]
  change r • (s ^ n • x) = 0
  rw [← mul_smul]
  exact hr_n

private theorem module_injective_of_retract {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Injective R N] (i : M →ₗ[R] N) (p : N →ₗ[R] M) (hpi : p.comp i = LinearMap.id) :
    Module.Injective R M where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨h, hh⟩ := Module.Injective.out f hf (i.comp g)
    refine ⟨p.comp h, fun x ↦ ?_⟩
    change p (h (f x)) = g x
    rw [hh x]
    exact LinearMap.congr_fun hpi (g x)

private theorem injective_sTorsionSubmodule_and_surj_loc {R : Type u} [CommRing R]
    [IsNoetherianRing R]
    (S : Submonoid R) (I : Type u) [AddCommGroup I] [Module R I] [Module.Injective R I] :
    Module.Injective R (sTorsionSubmodule R S I) ∧
    Function.Surjective (LocalizedModule.mkLinearMap S I) := by
  obtain ⟨ι, p, hp, E, hEadd, hEmod, f, hf, ⟨e⟩⟩ :=
    Module.Injective.exists_family_isInjectiveEnvelope_directSum_linearEquiv (R := R) (I := I)
  have _ : ∀ i, (p i).IsPrime := hp
  let _ : ∀ i, AddCommGroup (E i) := hEadd
  let _ : ∀ i, Module R (E i) := hEmod
  classical
  let P : ι → Prop := fun i ↦ ∃ s ∈ S, s ∈ p i
  have htor_E : ∀ i, P i → ∀ x : E i, ∃ s ∈ S, s • x = 0 := by
    intro i ⟨s, hsS, hsp⟩ x
    obtain ⟨n, hn⟩ := sTorsion_of_injectiveEnvelope_mem_prime (hf i) hsp x
    exact ⟨s ^ n, S.pow_mem hsS n, hn⟩
  have hbij_E : ∀ i, ¬ P i → ∀ s ∈ S, Function.Bijective (DistribSMul.toLinearMap R (E i) s) := by
    intro i hni s hsS
    have hs_not : s ∉ p i := fun hsp ↦ hni ⟨s, hsS, hsp⟩
    exact (hf i).bijective_toLinearMap_smul_of_notMem hs_not
  let projTor : (⨁ i : ι, E i) →ₗ[R] (⨁ i : ι, E i) :=
    DirectSum.toModule R ι (⨁ i : ι, E i) fun i ↦
      if P i then DirectSum.lof R ι E i else 0
  have hprojTor_apply : ∀ (z : ⨁ i : ι, E i) (i : ι),
      projTor z i = if P i then z i else 0 := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => intro i; simp
    | of j x =>
      intro i
      rw [← DirectSum.lof_eq_of (R := R)]
      change (DirectSum.toModule R ι (⨁ k : ι, E k)
        (fun k ↦ if P k then DirectSum.lof R ι E k else 0) (DirectSum.lof R ι E j x)) i =
        if P i then (DirectSum.lof R ι E j x) i else 0
      rw [DirectSum.toModule_lof]
      by_cases hj : P j
      · simp only [hj, ↓reduceIte, DirectSum.lof_eq_of]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [DirectSum.of_eq_of_ne _ _ _ hij]
      · simp only [hj, ↓reduceIte, LinearMap.zero_apply, DirectSum.zero_apply, DirectSum.lof_eq_of]
        by_cases hij : i = j
        · subst hij; simp [hj]
        · simp [DirectSum.of_eq_of_ne _ _ _ hij]
    | add z₁ z₂ h₁ h₂ =>
      intro i
      rw [map_add, DirectSum.add_apply, h₁ i, h₂ i, DirectSum.add_apply]
      by_cases hi : P i <;> simp [hi]
  have hprojTor_mem : ∀ z : ⨁ i : ι, E i, projTor z ∈ sTorsionSubmodule R S (⨁ i : ι, E i) := by
    intro z
    induction z using DirectSum.induction_on with
    | zero => exact (sTorsionSubmodule R S _).zero_mem
    | of j x =>
      rw [← DirectSum.lof_eq_of (R := R)]
      change (DirectSum.toModule R ι (⨁ k : ι, E k)
        (fun k ↦ if P k then DirectSum.lof R ι E k else 0) (DirectSum.lof R ι E j x)) ∈ _
      rw [DirectSum.toModule_lof]
      by_cases hj : P j
      · simp only [hj, ↓reduceIte]
        obtain ⟨s, hsS, hsx⟩ := htor_E j hj x
        exact ⟨s, hsS, by rw [← map_smul, hsx, map_zero]⟩
      · simp only [hj, ↓reduceIte, LinearMap.zero_apply]
        exact (sTorsionSubmodule R S _).zero_mem
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add]
      exact (sTorsionSubmodule R S _).add_mem h₁ h₂
  have hprojTor_eq : ∀ z ∈ sTorsionSubmodule R S (⨁ i : ι, E i), projTor z = z := by
    intro z ⟨s, hsS, hsz⟩
    ext i
    rw [hprojTor_apply]
    by_cases hi : P i
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      have hsi : s • z i = 0 := by
        simpa [DirectSum.smul_apply] using congrArg (fun w : ⨁ i, E i ↦ w i) hsz
      exact ((hbij_E i hi s hsS).1 (by simpa [DistribSMul.toLinearMap_apply] using hsi)).symm
  refine ⟨?_, ?_⟩
  · let retract : I →ₗ[R] sTorsionSubmodule R S I :=
      { toFun := fun x ↦ ⟨e (projTor (e.symm x)), by
          obtain ⟨s, hsS, hsx⟩ := hprojTor_mem (e.symm x)
          exact ⟨s, hsS, by rw [← map_smul, hsx, map_zero]⟩⟩
        map_add' := fun x y ↦ Subtype.ext (by simp)
        map_smul' := fun r x ↦ Subtype.ext (by simp) }
    have hretract : retract.comp (sTorsionSubmodule R S I).subtype = LinearMap.id := by
      ext ⟨x, ⟨s, hsS, hsx⟩⟩
      change e (projTor (e.symm x)) = x
      have hex : e.symm x ∈ sTorsionSubmodule R S (⨁ i : ι, E i) :=
        ⟨s, hsS, by rw [← map_smul, hsx, map_zero]⟩
      rw [hprojTor_eq (e.symm x) hex, LinearEquiv.apply_symm_apply]
    exact module_injective_of_retract (sTorsionSubmodule R S I).subtype retract hretract
  · intro y
    induction y using LocalizedModule.induction_on with
    | h x s =>
      let z : ⨁ i : ι, E i := e.symm x
      let zDiv : ⨁ i : ι, E i := z - projTor z
      have htor_diff : z - zDiv ∈ sTorsionSubmodule R S (⨁ i : ι, E i) := by
        simpa [zDiv, sub_sub_cancel] using hprojTor_mem z
      have hdiv_exists : ∃ w : ⨁ i : ι, E i, s.1 • w = zDiv := by
        have hcoord : ∀ i : ι, ∃ wi : E i, s.1 • wi = zDiv i ∧ (zDiv i = 0 → wi = 0) := by
          intro i
          by_cases hi : P i
          · refine ⟨0, ?_, fun _ ↦ rfl⟩
            have h0 : zDiv i = 0 := by simp [zDiv, hprojTor_apply, hi]
            simp [h0]
          · obtain ⟨wi, hwi⟩ := (hbij_E i hi s.1 s.2).2 (zDiv i)
            refine ⟨wi, hwi, fun h0 ↦ (hbij_E i hi s.1 s.2).1 ?_⟩
            simpa [DistribSMul.toLinearMap_apply, h0] using hwi
        choose w hw hw0 using hcoord
        refine ⟨DFinsupp.mk zDiv.support (fun i ↦ w i.1), ?_⟩
        ext i
        rw [DirectSum.smul_apply]
        by_cases hi : i ∈ zDiv.support
        · simp [DFinsupp.mk_apply, hi, hw i]
        · have h0 : zDiv i = 0 := DFinsupp.notMem_support_iff.mp hi
          simp [DFinsupp.mk_apply, hi, h0]
      obtain ⟨w, hw⟩ := hdiv_exists
      obtain ⟨t, htS, htz⟩ := htor_diff
      refine ⟨e w, ?_⟩
      change LocalizedModule.mk (e w) 1 = LocalizedModule.mk x s
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨t, htS⟩, ?_⟩
      apply e.symm.injective
      change e.symm (t • (s.1 • e w)) = e.symm (t • ((1 : R) • x))
      rw [one_smul, map_smul, map_smul, map_smul, LinearEquiv.symm_apply_apply]
      have h1 : t • (s.1 • w) = t • zDiv := congrArg (t • ·) hw
      have h2 : t • z = t • zDiv := sub_eq_zero.mp (by simpa [smul_sub] using htz)
      exact h1.trans h2.symm

private theorem hasInjectiveDimensionLE_eulerSplicedTorsion_of_surj_loc
    {R : Type u} [CommRing R] [Algebra ℚ R] [IsNoetherianRing R] (S : Submonoid R) :
    ∀ (n : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module ℚ M] [IsScalarTower ℚ R M],
      HasInjectiveDimensionLE (ModuleCat.of R M) n →
      Function.Surjective (LocalizedModule.mkLinearMap S M) →
      HasInjectiveDimensionLE
        (eulerSplicedTorsion R S (sTorsionSubmodule R S M) (sTorsionSubmodule_torsion S)) n := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ hM _
    have hInjCat : Injective (ModuleCat.of R M) :=
      (injective_iff_hasInjectiveDimensionLE_zero (ModuleCat.of R M)).mpr hM
    have hInjMod : Module.Injective R M := Module.injective_module_of_injective_object R M
    have hInjTor : Module.Injective R (sTorsionSubmodule R S M) :=
      (injective_sTorsionSubmodule_and_surj_loc S M).1
    have hInjObj : Injective
        (eulerSplicedTorsion R S (sTorsionSubmodule R S M) (sTorsionSubmodule_torsion S)) :=
      eulerSplicedTorsion_injective_of_extends _ _ fun i hi f ↦ by
        obtain ⟨g, hg⟩ := Module.Injective.out i hi f
        exact ⟨g, hg⟩
    exact (injective_iff_hasInjectiveDimensionLE_zero _).mp hInjObj
  | succ n ih =>
    intro M _ _ _ _ hM hsurjM
    obtain ⟨I, hIadd, hImod, ι, hEnv⟩ := TauCeti.exists_isInjectiveEnvelope (R := R) (M := M)
    let _ : AddCommGroup I := hIadd
    let _ : Module R I := hImod
    have _ : Module.Injective R I := hEnv.moduleInjective
    let _ : Module ℚ I := Module.compHom I (algebraMap ℚ R)
    have _ : IsScalarTower ℚ R I := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    let C := I ⧸ LinearMap.range ι
    let q : I →ₗ[R] C := Submodule.mkQ (LinearMap.range ι)
    let _ : Module ℚ C := Module.compHom C (algebraMap ℚ R)
    have _ : IsScalarTower ℚ R C := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hI_inj_cat : Injective (ModuleCat.of R I) :=
      Module.injective_object_of_injective_module R I
    let SC_mod : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom q) (by
        ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
    have hSC_mod : SC_mod.ShortExact := by
      have hmono : Mono (ModuleCat.ofHom ι) := (ModuleCat.mono_iff_injective _).mpr hEnv.injective
      have hepi : Epi (ModuleCat.ofHom q) :=
        (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
      refine ShortComplex.ShortExact.mk' ?_ hmono hepi
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      exact (Submodule.Quotient.mk_eq_zero _).mp hy
    have hC_dim : HasInjectiveDimensionLE (ModuleCat.of R C) n :=
      (hSC_mod.hasInjectiveDimensionLT_X₃_iff n hI_inj_cat).mpr hM
    have hsurjI : Function.Surjective (LocalizedModule.mkLinearMap S I) :=
      (injective_sTorsionSubmodule_and_surj_loc S I).2
    have hsurjC : Function.Surjective (LocalizedModule.mkLinearMap S C) := by
      intro y
      induction y using LocalizedModule.induction_on with
      | h c s =>
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ι) c
        obtain ⟨x', hx'⟩ := hsurjI (LocalizedModule.mk x s)
        change LocalizedModule.mk x' 1 = LocalizedModule.mk x s at hx'
        refine ⟨q x', ?_⟩
        change LocalizedModule.mk (q x') 1 = LocalizedModule.mk (q x) s
        rw [LocalizedModule.mk_eq] at hx' ⊢
        obtain ⟨u, hu⟩ := hx'
        refine ⟨u, ?_⟩
        simpa [map_smul] using congrArg q hu
    have hC_tor_dim : HasInjectiveDimensionLE
        (eulerSplicedTorsion R S (sTorsionSubmodule R S C) (sTorsionSubmodule_torsion S)) n :=
      ih C hC_dim hsurjC
    have hI_tor_inj_mod : Module.Injective R (sTorsionSubmodule R S I) :=
      (injective_sTorsionSubmodule_and_surj_loc S I).1
    have hI_tor_inj :
        Injective
          (eulerSplicedTorsion R S (sTorsionSubmodule R S I) (sTorsionSubmodule_torsion S)) :=
      eulerSplicedTorsion_injective_of_extends _ _ fun f hf g ↦ by
        obtain ⟨h, hh⟩ := Module.Injective.out f hf g
        exact ⟨h, hh⟩
    let fTor : sTorsionSubmodule R S M →ₗ[R] sTorsionSubmodule R S I :=
      { toFun := fun x ↦ ⟨ι x.1, let ⟨s, hsS, hsm⟩ := x.2
          ⟨s, hsS, by rw [← map_smul, hsm, map_zero]⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _)
        map_smul' := fun r _ ↦ Subtype.ext (map_smul ι r _) }
    let gTor : sTorsionSubmodule R S I →ₗ[R] sTorsionSubmodule R S C :=
      { toFun := fun x ↦ ⟨q x.1, let ⟨s, hsS, hsx⟩ := x.2
          ⟨s, hsS, by rw [← map_smul, hsx, map_zero]⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add q _ _)
        map_smul' := fun r _ ↦ Subtype.ext (map_smul q r _) }
    let fHom : eulerSplicedTorsion R S (sTorsionSubmodule R S M) (sTorsionSubmodule_torsion S) ⟶
        eulerSplicedTorsion R S (sTorsionSubmodule R S I) (sTorsionSubmodule_torsion S) :=
      { borelHom := fTor, geomHom := 0, comm := fun _ ↦ rfl }
    let gHom : eulerSplicedTorsion R S (sTorsionSubmodule R S I) (sTorsionSubmodule_torsion S) ⟶
        eulerSplicedTorsion R S (sTorsionSubmodule R S C) (sTorsionSubmodule_torsion S) :=
      { borelHom := gTor, geomHom := 0, comm := fun _ ↦ rfl }
    let SC_tor : ShortComplex (EulerSplicedModule R S) :=
      ShortComplex.mk fHom gHom (eulerSplicedHom_ext
        (LinearMap.ext fun x ↦ Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x.1, rfl⟩))
        (LinearMap.ext fun _ ↦ rfl))
    have hSC_tor : SC_tor.ShortExact := by
      refine eulerSpliced_shortExact SC_tor ?_ ?_ ?_ ?_ ?_ ?_
      · intro a b hab
        exact Subtype.ext (hEnv.injective (congrArg Subtype.val hab))
      · intro a b _; exact Subsingleton.elim (α := PUnit) a b
      · rintro ⟨c, s, hsS, hsc⟩
        obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range ι) c
        have hsx_ker : s • x ∈ LinearMap.range ι := by
          rw [← Submodule.Quotient.mk_eq_zero]
          simpa [q, map_smul] using hsc
        obtain ⟨m, hm⟩ := hsx_ker
        obtain ⟨m', hm'⟩ := hsurjM (LocalizedModule.mk m ⟨s, hsS⟩)
        change LocalizedModule.mk m' 1 = LocalizedModule.mk m ⟨s, hsS⟩ at hm'
        rw [LocalizedModule.mk_eq] at hm'
        obtain ⟨t, ht⟩ := hm'
        simp only [one_smul] at ht
        have hts : (t.1 * s) • (x - ι m') = 0 := by
          rw [smul_sub, mul_smul, ← hm, ← map_smul, ← map_smul, mul_smul]
          change ι (t.1 • m) - ι (t.1 • (s • m')) = 0
          rw [show t.1 • (s • m') = t.1 • m from ht, sub_self]
        refine ⟨⟨x - ι m', t.1 * s, S.mul_mem t.2 hsS, hts⟩, Subtype.ext ?_⟩
        change q (x - ι m') = q x
        rw [map_sub, show q (ι m') = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨m', rfl⟩,
          sub_zero]
      · intro v; exact ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩
      · rintro ⟨x, s, hsS, hsx⟩ hgx
        have hx_mem : x ∈ LinearMap.range ι :=
          (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hgx)
        obtain ⟨m, rfl⟩ := hx_mem
        have hsm : s • m = 0 := hEnv.injective (by rw [map_smul, hsx, map_zero])
        exact ⟨⟨m, s, hsS, hsm⟩, rfl⟩
      · intro v _; exact ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩
    have hI_dim : HasInjectiveDimensionLT SC_tor.X₂ (n + 1 + 1) :=
      hasInjectiveDimensionLT_of_ge (X := SC_tor.X₂) (n := 1) (n + 1 + 1) (by omega)
    exact hSC_tor.hasInjectiveDimensionLT_X₁ (n + 1) hC_tor_dim hI_dim

private theorem hasInjectiveDimensionLE_eulerSpliced_of_noetherian {R : Type u} [CommRing R]
    [Algebra ℚ R] [IsNoetherianRing R] (S : Submonoid R) (r : ℕ)
    (hgl : TauCeti.globalDimension.{u} R ≤ (r : WithBot ℕ∞))
    (h0 : r = 0 → S = ⊥) (X : EulerSplicedModule R S) :
    HasInjectiveDimensionLE X r := by
  cases r with
  | zero =>
    have hSbot : S = ⊥ := h0 rfl
    have hbij : Function.Bijective X.splicing := by
      refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨s, hsS, hs⟩ := X.ker_torsion (x₁ - x₂) (by rw [map_sub, h, sub_self])
        rw [hSbot, Submonoid.mem_bot] at hsS
        subst hsS; exact sub_eq_zero.mp (by simpa using hs)
      · obtain ⟨s, hsS, x, hx⟩ := X.coker_torsion y
        rw [hSbot, Submonoid.mem_bot] at hsS
        subst hsS; exact ⟨x, by simpa using hx⟩
    let iso : X ≅ eulerSplicedFreeInj R S X.geomFixed :=
      eulerSplicedIsoOfEquiv (LinearEquiv.ofBijective X.splicing hbij) (LinearEquiv.refl ℚ _)
        (fun x ↦ by
          change X.splicing x = LinearMap.lTensor (Localization S) LinearMap.id (X.splicing x)
          rw [LinearMap.lTensor_id, LinearMap.id_apply])
    have hInj : Injective (eulerSplicedFreeInj R S X.geomFixed) :=
      eulerSplicedFreeInj_injective R S X.geomFixed
    have hInjX : Injective X := Injective.of_iso iso.symm hInj
    exact (injective_iff_hasInjectiveDimensionLE_zero X).mp hInjX
  | succ d =>
    have hModDim : ∀ M : ModuleCat.{u} R, HasInjectiveDimensionLE M (d + 1) :=
      (TauCeti.globalDimension_le_iff_hasInjectiveDimensionLE (R := R) (d + 1)).mp hgl
    let K := LinearMap.ker X.splicing
    have hK_tor : ∀ x : K, ∃ s ∈ S, s • x = 0 := fun ⟨x, hx⟩ ↦ by
      obtain ⟨s, hsS, hsx⟩ := X.ker_torsion x hx
      exact ⟨s, hsS, Subtype.ext hsx⟩
    have hK_surj : Function.Surjective (LocalizedModule.mkLinearMap S K) := fun y ↦ by
      refine ⟨0, ?_⟩
      induction y using LocalizedModule.induction_on with
      | h k s =>
        obtain ⟨t, htS, htk⟩ := hK_tor k
        change LocalizedModule.mk 0 1 = LocalizedModule.mk k s
        rw [LocalizedModule.mk_eq]
        exact ⟨⟨t, htS⟩, by simp [htk]⟩
    have hK_eq_tor : sTorsionSubmodule R S K ≃ₗ[R] K :=
      { toFun := Subtype.val
        invFun := fun x ↦ ⟨x, hK_tor x⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hK_dim_tor : HasInjectiveDimensionLE
        (eulerSplicedTorsion R S (sTorsionSubmodule R S K) (sTorsionSubmodule_torsion S))
        (d + 1) :=
      hasInjectiveDimensionLE_eulerSplicedTorsion_of_surj_loc S (d + 1) K
        (hModDim (ModuleCat.of R K)) hK_surj
    let isoK : eulerSplicedTorsion R S (sTorsionSubmodule R S K) (sTorsionSubmodule_torsion S) ≅
        eulerSplicedTorsion R S K hK_tor :=
      eulerSplicedIsoOfEquiv hK_eq_tor (LinearEquiv.refl ℚ PUnit) (fun _ ↦ by
        change (0 : Localization S ⊗[ℚ] PUnit) =
          LinearMap.lTensor (Localization S) (LinearEquiv.refl ℚ PUnit).toLinearMap 0
        simp)
    have hK_dim : HasInjectiveDimensionLE (eulerSplicedTorsion R S K hK_tor) (d + 1) :=
      hasInjectiveDimensionLT_of_iso isoK (d + 1 + 1)
    let N' := LinearMap.range X.splicing
    let Q := (Localization S ⊗[ℚ] X.geomFixed) ⧸ N'
    have hN'_tf : ∀ (s : S) (x : N'), s.1 • x = 0 → x = 0 := by
      intro s x hsx
      apply Subtype.ext
      have h1 : (algebraMap R (Localization S) s.1) • x.1 = 0 := by
        simpa [algebraMap_smul] using congrArg Subtype.val hsx
      let u := (IsLocalization.map_units (Localization S) s).unit
      have hu_eq : (u : Localization S) = algebraMap R (Localization S) s.1 :=
        (IsLocalization.map_units (Localization S) s).unit_spec
      have h2 := congrArg (u.inv • ·) h1
      rw [smul_smul, ← hu_eq, Units.inv_val, one_smul, smul_zero] at h2
      exact h2
    have hQ_tor : ∀ q : Q, ∃ s ∈ S, s • q = 0 := by
      intro q
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective N' q
      obtain ⟨s, hsS, x, hx⟩ := X.coker_torsion y
      exact ⟨s, hsS, by
        rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨x, hx⟩⟩
    obtain ⟨J₀, hJ₀add, hJ₀mod, f₀, hf₀⟩ := TauCeti.exists_isInjectiveEnvelope (R := R) (M := N')
    let _ : AddCommGroup J₀ := hJ₀add
    let _ : Module R J₀ := hJ₀mod
    have _ : Module.Injective R J₀ := hf₀.moduleInjective
    let _ : Module ℚ J₀ := Module.compHom J₀ (algebraMap ℚ R)
    have _ : IsScalarTower ℚ R J₀ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hJ₀_tf : ∀ (s : S) (j : J₀), s.1 • j = 0 → j = 0 := by
      intro s j hsj
      by_contra hne
      have hspan : Submodule.span R ({j} : Set J₀) ≠ ⊥ := by
        intro hbot
        apply hne
        have hj_mem : j ∈ (⊥ : Submodule R J₀) :=
          hbot ▸ Submodule.subset_span (Set.mem_singleton j)
        exact hj_mem
      have hmeet : LinearMap.range f₀ ⊓ Submodule.span R ({j} : Set J₀) ≠ ⊥ := fun hbot ↦
        hspan (TauCeti.isEssential_iff.mp hf₀.isEssential_range _ hbot)
      obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmeet
      obtain ⟨x, hx⟩ := hz_mem.1
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz_mem.2
      have hsx : s.1 • x = 0 := hf₀.injective (by
        rw [map_smul, hx, ← hr, smul_comm, hsj, smul_zero, map_zero])
      have hx0 : x = 0 := hN'_tf s x hsx
      exact hz_ne (by rw [← hx, hx0, map_zero])
    have hJ₀_surj : Function.Surjective (LocalizedModule.mkLinearMap S J₀) :=
      (injective_sTorsionSubmodule_and_surj_loc S J₀).2
    have hJ₀_smul_bij : ∀ s : S, Function.Bijective (fun j : J₀ ↦ s.1 • j) := by
      intro s
      refine ⟨fun j₁ j₂ h ↦ ?_, fun j ↦ ?_⟩
      · dsimp only at h
        exact sub_eq_zero.mp (hJ₀_tf s (j₁ - j₂) (by rw [smul_sub, h, sub_self]))
      · obtain ⟨j', hj'⟩ := hJ₀_surj (LocalizedModule.mk j s)
        change LocalizedModule.mk j' 1 = LocalizedModule.mk j s at hj'
        rw [LocalizedModule.mk_eq] at hj'
        obtain ⟨t, ht⟩ := hj'
        simp only [one_smul] at ht
        refine ⟨j', ?_⟩
        have hdiff : t.1 • (s.1 • j' - j) = 0 := by
          rw [smul_sub, sub_eq_zero]
          exact ht
        exact sub_eq_zero.mp (hJ₀_tf t _ hdiff)
    let C₁ := J₀ ⧸ LinearMap.range f₀
    let q₁ : J₀ →ₗ[R] C₁ := Submodule.mkQ (LinearMap.range f₀)
    let _ : Module ℚ C₁ := Module.compHom C₁ (algebraMap ℚ R)
    have _ : IsScalarTower ℚ R C₁ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
    have hJ₀_inj_cat : Injective (ModuleCat.of R J₀) :=
      Module.injective_object_of_injective_module R J₀
    let SC₁ : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk (ModuleCat.ofHom f₀) (ModuleCat.ofHom q₁) (by
        ext x; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)
    have hSC₁ : SC₁.ShortExact := by
      have hmono : Mono (ModuleCat.ofHom f₀) :=
        (ModuleCat.mono_iff_injective _).mpr hf₀.injective
      have hepi : Epi (ModuleCat.ofHom q₁) :=
        (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _)
      refine ShortComplex.ShortExact.mk' ?_ hmono hepi
      rw [ShortComplex.moduleCat_exact_iff]
      intro y hy; exact (Submodule.Quotient.mk_eq_zero _).mp hy
    have hC₁_dim : HasInjectiveDimensionLE (ModuleCat.of R C₁) d :=
      (hSC₁.hasInjectiveDimensionLT_X₃_iff d hJ₀_inj_cat).mpr (hModDim (ModuleCat.of R N'))
    have hC₁_surj : Function.Surjective (LocalizedModule.mkLinearMap S C₁) := by
      intro y
      induction y using LocalizedModule.induction_on with
      | h c s =>
        obtain ⟨j, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range f₀) c
        obtain ⟨j', hj'⟩ := (hJ₀_smul_bij s).2 j
        refine ⟨q₁ j', ?_⟩
        change LocalizedModule.mk (q₁ j') 1 = LocalizedModule.mk (q₁ j) s
        rw [LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        change (1 : R) • (s.1 • q₁ j') = (1 : R) • ((1 : R) • q₁ j)
        rw [one_smul, one_smul, one_smul, ← map_smul]
        exact congrArg q₁ hj'
    have hC₁_tor_dim : HasInjectiveDimensionLE
        (eulerSplicedTorsion R S (sTorsionSubmodule R S C₁) (sTorsionSubmodule_torsion S)) d :=
      hasInjectiveDimensionLE_eulerSplicedTorsion_of_surj_loc S d C₁ hC₁_dim hC₁_surj
    have hN'_loc : IsLocalizedModule S (N'.subtype : N' →ₗ[R] (Localization S ⊗[ℚ] X.geomFixed)) :=
      IsLocalizedModule.mk
        (fun s ↦ by
          let u := (IsLocalization.map_units (Localization S) s).unit
          refine ⟨⟨algebraMap R (Module.End R _) s.1,
            { toFun := fun z ↦ u.inv • z, map_add' := fun _ _ ↦ smul_add _ _ _
              map_smul' := fun r z ↦ by
                simp only [RingHom.id_apply, ← algebraMap_smul (Localization S) r, smul_smul,
                  mul_comm] },
            LinearMap.ext fun z ↦ by
              change s.1 • (u.inv • z) = z
              rw [← algebraMap_smul (Localization S) s.1, smul_smul,
                ← (IsLocalization.map_units (Localization S) s).unit_spec,
                Units.val_inv, one_smul],
            LinearMap.ext fun z ↦ by
              change u.inv • (s.1 • z) = z
              rw [← algebraMap_smul (Localization S) s.1, smul_smul,
                ← (IsLocalization.map_units (Localization S) s).unit_spec,
                Units.inv_val, one_smul]⟩, rfl⟩)
        (fun y ↦ by
          obtain ⟨s, hsS, x, hx⟩ := X.coker_torsion y
          exact ⟨⟨⟨X.splicing x, x, rfl⟩, ⟨s, hsS⟩⟩, hx.symm⟩)
        (fun {a b} h ↦ ⟨1, by simp [Subtype.ext h]⟩)
    have hJ₀_units : ∀ s : S, IsUnit ((algebraMap R (Module.End R J₀)) s.1) := fun s ↦ by
      let e_s : J₀ ≃ₗ[R] J₀ := LinearEquiv.ofBijective (DistribSMul.toLinearMap R J₀ s.1)
        (hJ₀_smul_bij s)
      exact ⟨⟨algebraMap R (Module.End R J₀) s.1, e_s.symm.toLinearMap,
        LinearMap.ext fun j ↦ e_s.apply_symm_apply j,
        LinearMap.ext fun j ↦ e_s.symm_apply_apply j⟩, rfl⟩
    let g₀ : (Localization S ⊗[ℚ] X.geomFixed) →ₗ[R] J₀ :=
      IsLocalizedModule.lift S N'.subtype f₀ hJ₀_units
    have hg₀_comp : ∀ x : N', g₀ x.1 = f₀ x := fun x ↦ by
      simpa using LinearMap.congr_fun (IsLocalizedModule.lift_comp S N'.subtype f₀ hJ₀_units) x
    have hg₀_inj : Function.Injective g₀ := by
      intro y₁ y₂ h
      obtain ⟨s, hsS, x, hx⟩ := X.coker_torsion (y₁ - y₂)
      have h0 : g₀ (s • (y₁ - y₂)) = 0 := by rw [map_smul, map_sub, h, sub_self, smul_zero]
      let nx : N' := ⟨X.splicing x, x, rfl⟩
      have hx0 : f₀ nx = 0 := (hg₀_comp nx).symm.trans (by
        change g₀ (X.splicing x) = 0; rw [hx]; exact h0)
      have hx_val : X.splicing x = 0 :=
        congrArg Subtype.val (hf₀.injective (hx0.trans (map_zero f₀).symm))
      have hs_diff : s • (y₁ - y₂) = 0 := by rw [← hx, hx_val]
      have h1 : (algebraMap R (Localization S) s) • (y₁ - y₂) = 0 := by
        simpa [algebraMap_smul] using hs_diff
      let u := (IsLocalization.map_units (Localization S) ⟨s, hsS⟩).unit
      have hu_eq : (u : Localization S) = algebraMap R (Localization S) s :=
        (IsLocalization.map_units (Localization S) ⟨s, hsS⟩).unit_spec
      have h2 := congrArg (u.inv • ·) h1
      rw [smul_smul, ← hu_eq, Units.inv_val, one_smul, smul_zero] at h2
      exact sub_eq_zero.mp h2
    let gToTor : (Localization S ⊗[ℚ] X.geomFixed) →ₗ[R] sTorsionSubmodule R S C₁ :=
      { toFun := fun y ↦ ⟨q₁ (g₀ y), by
          obtain ⟨s, hsS, x, hx⟩ := X.coker_torsion y
          refine ⟨s, hsS, ?_⟩
          rw [← map_smul, ← map_smul, ← hx, hg₀_comp ⟨X.splicing x, x, rfl⟩]
          exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    let gBar : Q →ₗ[R] sTorsionSubmodule R S C₁ :=
      Submodule.liftQ N' gToTor (fun y hy ↦ Subtype.ext (by
        change q₁ (g₀ y) = 0
        rw [hg₀_comp ⟨y, hy⟩]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, rfl⟩))
    have hgBar_bij : Function.Bijective gBar := by
      refine ⟨fun q₁' q₂' hq ↦ ?_, fun ⟨c, s, hsS, hsc⟩ ↦ ?_⟩
      · obtain ⟨y₁, rfl⟩ := Submodule.mkQ_surjective N' q₁'
        obtain ⟨y₂, rfl⟩ := Submodule.mkQ_surjective N' q₂'
        have hq' : q₁ (g₀ (y₁ - y₂)) = 0 := by
          have := congrArg Subtype.val hq
          change q₁ (g₀ y₁) = q₁ (g₀ y₂) at this
          rw [map_sub, map_sub, this, sub_self]
        obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).mp hq'
        have hy : y₁ - y₂ = x.1 := hg₀_inj (by rw [hg₀_comp, hx])
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact hy ▸ x.2
      · obtain ⟨j, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range f₀) c
        have hsj : s • j ∈ LinearMap.range f₀ :=
          (Submodule.Quotient.mk_eq_zero _).mp (by simpa [q₁, map_smul] using hsc)
        obtain ⟨x, hx⟩ := hsj
        let u := (IsLocalization.map_units (Localization S) ⟨s, hsS⟩).unit
        let y : Localization S ⊗[ℚ] X.geomFixed := u.inv • x.1
        have hsy : s • y = x.1 := by
          change s • (u.inv • x.1) = x.1
          rw [← algebraMap_smul (Localization S) s, smul_smul,
            ← (IsLocalization.map_units (Localization S) ⟨s, hsS⟩).unit_spec,
            Units.val_inv, one_smul]
        have hgy : g₀ y = j := by
          apply (hJ₀_smul_bij ⟨s, hsS⟩).1
          change s • g₀ y = s • j
          rw [← map_smul, hsy, hg₀_comp, hx]
        exact ⟨Submodule.mkQ N' y, Subtype.ext (by change q₁ (g₀ y) = q₁ j; rw [hgy])⟩
    let isoQ : eulerSplicedTorsion R S Q hQ_tor ≅
        eulerSplicedTorsion R S (sTorsionSubmodule R S C₁) (sTorsionSubmodule_torsion S) :=
      eulerSplicedIsoOfEquiv (LinearEquiv.ofBijective gBar hgBar_bij) (LinearEquiv.refl ℚ PUnit)
        (fun _ ↦ by
          change (0 : Localization S ⊗[ℚ] PUnit) =
            LinearMap.lTensor (Localization S) (LinearEquiv.refl ℚ PUnit).toLinearMap 0
          simp)
    have hQ_dim : HasInjectiveDimensionLE (eulerSplicedTorsion R S Q hQ_tor) d :=
      hasInjectiveDimensionLT_of_iso isoQ.symm (d + 1)
    let X' : EulerSplicedModule R S :=
      { borelMod := N'
        geomFixed := X.geomFixed
        splicing := N'.subtype
        ker_torsion := fun x hx ↦ ⟨1, S.one_mem, Subtype.ext (by simpa using hx)⟩
        coker_torsion := fun y ↦ by
          obtain ⟨s, hsS, x, hx⟩ := X.coker_torsion y
          exact ⟨s, hsS, ⟨X.splicing x, x, rfl⟩, hx⟩ }
    let SC_X' : ShortComplex (EulerSplicedModule R S) :=
      ShortComplex.mk
        (X₁ := X') (X₂ := eulerSplicedFreeInj R S X.geomFixed)
        (X₃ := eulerSplicedTorsion R S Q hQ_tor)
        { borelHom := N'.subtype, geomHom := LinearMap.id
          comm := fun x ↦ by
            change x.1 = LinearMap.lTensor (Localization S) LinearMap.id x.1
            rw [LinearMap.lTensor_id, LinearMap.id_apply] }
        { borelHom := Submodule.mkQ N', geomHom := 0, comm := fun y ↦ by
            change (0 : Localization S ⊗[ℚ] PUnit) =
              LinearMap.lTensor (Localization S) (0 : X.geomFixed →ₗ[ℚ] PUnit) y
            induction y using TensorProduct.inductionOn with
            | tmul _ _ => simp
            | add _ _ _ _ => simp }
        (eulerSplicedHom_ext
          (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).mpr x.2)
          (LinearMap.ext fun _ ↦ rfl))
    have hSC_X' : SC_X'.ShortExact :=
      eulerSpliced_shortExact SC_X' Subtype.val_injective Function.injective_id
        (Submodule.mkQ_surjective N') (fun _ ↦ ⟨0, Subsingleton.elim (α := PUnit) _ _⟩)
        (fun y hy ↦ by
          have hyN : y ∈ N' := (Submodule.Quotient.mk_eq_zero _).mp hy
          exact ⟨⟨y, hyN⟩, rfl⟩)
        (fun v _ ↦ ⟨v, rfl⟩)
    have hFree_inj : Injective (eulerSplicedFreeInj R S X.geomFixed) :=
      eulerSplicedFreeInj_injective R S X.geomFixed
    have hFree_dim : HasInjectiveDimensionLT SC_X'.X₂ (d + 1 + 1) :=
      hasInjectiveDimensionLT_of_ge (X := SC_X'.X₂) (n := 1) (d + 1 + 1) (by omega)
    have hX'_dim : HasInjectiveDimensionLE X' (d + 1) :=
      hSC_X'.hasInjectiveDimensionLT_X₁ (d + 1) hQ_dim hFree_dim
    let SC_X : ShortComplex (EulerSplicedModule R S) :=
      ShortComplex.mk
        (X₁ := eulerSplicedTorsion R S K hK_tor) (X₂ := X) (X₃ := X')
        { borelHom := K.subtype, geomHom := 0, comm := fun k ↦ by
            have hk : X.splicing k.1 = 0 := k.2
            change X.splicing k.1 = _
            rw [hk]; simp }
        { borelHom := X.splicing.rangeRestrict, geomHom := LinearMap.id
          comm := fun x ↦ by simp [X'] }
        (eulerSplicedHom_ext
          (LinearMap.ext fun k ↦ Subtype.ext k.2)
          (LinearMap.ext fun _ ↦ rfl))
    have hSC_X : SC_X.ShortExact :=
      eulerSpliced_shortExact SC_X Subtype.val_injective
        (fun a b _ ↦ Subsingleton.elim (α := PUnit) a b)
        (fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩) Function.surjective_id
        (fun x hx ↦ ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩)
        (fun v hv ↦ ⟨PUnit.unit, by change (0 : X.geomFixed) = v; exact hv.symm⟩)
    exact hSC_X.hasInjectiveDimensionLT_X₂ (d + 1 + 1) hK_dim hX'_dim

/-- **Global Homological Dimension of Noetherian Euler-Spliced Module Categories**:
for any commutative Noetherian `ℚ`-algebra `R` of global homological dimension `≤ r` and any
multiplicative submonoid `S ⊆ R` (with `S = ⊥` when `r = 0`), the Euler-spliced category
`EulerSplicedModule R S` has global homological dimension at most `r`. -/
theorem eulerSpliced_hasGlobalHomologicalDimLE {R : Type u} [CommRing R] [Algebra ℚ R]
    [IsNoetherianRing R] (S : Submonoid R) (r : ℕ)
    (hgl : TauCeti.globalDimension.{u} R ≤ (r : WithBot ℕ∞)) (h0 : r = 0 → S = ⊥) :
    HasGlobalHomologicalDimLE (EulerSplicedModule R S) r := by
  rw [hasGlobalHomologicalDimLE_iff_forall_hasInjectiveDimensionLE]
  exact hasInjectiveDimensionLE_eulerSpliced_of_noetherian S r hgl h0

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
