/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Flat
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv

import Mathlib.Algebra.Homology.Homotopy
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import TauCeti.RingTheory.Flat.Extensions

/-!
# Generic Freeness, Bounded Flat-Complex Base Change, and Cohomology Vanishing Transfer

This module establishes the three (under standard Lean axioms) commutative-algebra and
homological-algebra bridges
needed to transfer characteristic-`p` cohomology vanishing back to characteristic zero along a
spreading-out base `Spec R`:

1. **Generic freeness over integral domains** (`exists_ne_zero_free_baseChange_away`,
   `exists_ne_zero_forall_free_baseChange_away`): every finite family of finitely generated modules
   over an integral domain `R` becomes simultaneously free after localizing away from a single
   nonzero element `f ∈ R`.
2. **Bounded flat-complex universal-coefficient theorem**
   (`nonempty_linearEquiv_homology_extendScalars_of_flat_of_bounded`): if a bounded-above cochain
   complex `C` of flat `R`-modules has flat cohomology `H^n(C)` in every degree, then for every
   `R`-algebra `S` (not necessarily flat over `R`) there is an `S`-linear isomorphism
   `S ⊗_R H^n(C) ≃ₗ[S] H^n(S ⊗_R C)`.
3. **Cohomology and base change for flat-cohomology sheaves**
   (`nonempty_linearEquiv_tensor_cohomology_pullback_of_flat_cohomology`,
   `subsingleton_cohomology_pullback_of_free_of_subsingleton_fiber`): combining the homotopy
   equivalence between the Čech complex and the bounded ordered Čech complex with (2), if `M` is
   quasi-coherent on `X / Spec R` with flat stalks over `R` and free cohomology modules
   `H^j(X, M)` over `R`, then vanishing of `H^q` on any nontrivial fiber `X ×_R k` forces
   vanishing of `H^q` on every base change `X ×_R K`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace AlgebraicGeometry.NoriConnectivityLefschetz

universe u

/-! ### 1. Generic Freeness over Integral Domains -/

section GenericFreeness

/-- A free module over a commutative ring `R` whose base change to a nontrivial `R`-algebra `k` is
subsingleton must already be subsingleton. -/
theorem subsingleton_of_free_of_subsingleton_baseChange {R k : Type*} [CommRing R] [CommRing k]
    [Nontrivial k] [Algebra R k] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M]
    (hsub : Subsingleton (k ⊗[R] M)) : Subsingleton M := by
  let b := Module.Free.chooseBasis R M
  have hempty : IsEmpty (Module.Free.ChooseBasisIndex R M) := by
    refine ⟨fun i ↦ ?_⟩
    let bk := b.baseChange k
    have hne : bk i ≠ 0 := bk.ne_zero i
    exact hne (Subsingleton.elim _ _)
  exact b.repr.toEquiv.subsingleton_congr.mpr inferInstance

/-- **Generic freeness over an integral domain**: for any finitely generated module `M` over an
integral domain `R`, there exists a nonzero element `f ∈ R` such that `R_f ⊗_R M` is a free
`R_f`-module. -/
theorem exists_ne_zero_free_baseChange_away {R : Type u} [CommRing R] [IsDomain R]
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ f : R, f ≠ 0 ∧ Module.Free (Localization.Away f) (Localization.Away f ⊗[R] M) := by
  classical
  let K := FractionRing R
  have hfinK : Module.Finite K (K ⊗[R] M) := by
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
    refine Module.Finite.of_fg_top (R := K) (M := K ⊗[R] M) ?_
    refine ⟨S.image (fun m ↦ (1 : K) ⊗ₜ[R] m), Submodule.eq_top_iff'.mpr fun z ↦ ?_⟩
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      have hm : m ∈ Submodule.span R (S : Set M) := by rw [hS]; trivial
      have h1 : (1 : K) ⊗ₜ[R] m ∈
          Submodule.span K ((S.image (fun x ↦ (1 : K) ⊗ₜ[R] x)) : Set _) := by
        refine Submodule.span_induction (p := fun x _ ↦
          (1 : K) ⊗ₜ[R] x ∈ Submodule.span K ((S.image (fun y ↦ (1 : K) ⊗ₜ[R] y)) : Set _))
          (fun x hx ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx)))
          (by simp)
          (fun x y _ _ hx hy ↦ by rw [TensorProduct.tmul_add]; exact add_mem hx hy)
          (fun r x _ hx ↦ by
            rw [TensorProduct.tmul_smul, ← algebraMap_smul K r]
            exact Submodule.smul_mem _ (algebraMap R K r) hx) hm
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        Submodule.smul_mem _ a h1
    | add x y hx hy => exact add_mem hx hy
  -- Pick a finite `K`-basis of `K ⊗[R] M` and clear denominators to obtain `m : Fin r → M`.
  let b₀ := Module.Basis.ofVectorSpace K (K ⊗[R] M)
  let ι := Module.Basis.ofVectorSpaceIndex K (K ⊗[R] M)
  have _ : Finite ι := inferInstance
  let _ := Fintype.ofFinite ι
  let r : ℕ := Fintype.card ι
  let e : Module.Basis (Fin r) K (K ⊗[R] M) := b₀.reindex (Fintype.equivFin ι)
  have hclear : ∀ i : Fin r, ∃ (m : M) (s : nonZeroDivisors R),
      (s : R) • e i = (1 : K) ⊗ₜ[R] m := fun i ↦ by
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj (nonZeroDivisors R)
      (TensorProduct.mk R K M 1) (e i)
    exact ⟨m, s, hms⟩
  choose m s hs using hclear
  let φ : (Fin r → R) →ₗ[R] M :=
    { toFun := fun v ↦ ∑ i : Fin r, v i • m i
      map_add' := fun v w ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  -- Step 1: `φ` is injective over `R` because `1 ⊗ m i = s i • e i` is `K`-linearly independent.
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hK : ∑ i : Fin r, (algebraMap R K (v i) * algebraMap R K (s i)) • e i = 0 := by
      have h0 : (1 : K) ⊗ₜ[R] (∑ i : Fin r, v i • m i) = 0 := by
        change (1 : K) ⊗ₜ[R] (φ v) = 0
        rw [hv, TensorProduct.tmul_zero]
      rw [TensorProduct.tmul_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_smul, algebraMap_smul K (s i : R) (e i), hs i,
        TensorProduct.tmul_smul, algebraMap_smul K (v i)]
    have hcoeff : ∀ i : Fin r, algebraMap R K (v i) * algebraMap R K (s i) = 0 := by
      intro i
      have hlin := Fintype.linearIndependent_iff.mp e.linearIndependent
        (fun j ↦ algebraMap R K (v j) * algebraMap R K (s j)) hK i
      exact hlin
    ext i
    have hs_ne : (s i : R) ≠ 0 := nonZeroDivisors.ne_zero (s i).2
    have hKs_ne : algebraMap R K (s i : R) ≠ 0 := by
      intro h0
      exact hs_ne (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    have hKv : algebraMap R K (v i) = 0 := (mul_eq_zero.mp (hcoeff i)).resolve_right hKs_ne
    exact IsFractionRing.injective R K (hKv.trans (map_zero _).symm)
  -- Step 2: Each generator `x ∈ S` of `M` lands in `range φ` after multiplying by some `u_x ≠ 0`.
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M)
  have hgen : ∀ x : S, ∃ (u : nonZeroDivisors R) (v : Fin r → R), (u : R) • x.1 = φ v := by
    intro x
    let c : Fin r → K := fun i ↦ e.repr ((1 : K) ⊗ₜ[R] x.1) i * (algebraMap R K (s i : R))⁻¹
    have hexp : (1 : K) ⊗ₜ[R] x.1 = ∑ i : Fin r, c i • ((1 : K) ⊗ₜ[R] m i) := by
      conv_lhs => rw [← e.sum_repr ((1 : K) ⊗ₜ[R] x.1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs_ne : algebraMap R K (s i : R) ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero (s i).2
          (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
      rw [← hs i, ← algebraMap_smul K (s i : R) (e i), smul_smul,
        show c i * algebraMap R K (s i : R) = e.repr ((1 : K) ⊗ₜ[R] x.1) i by
          dsimp only [c]; exact inv_mul_cancel_right₀ hs_ne _]
    have hfrac : ∀ i : Fin r, ∃ (a : R) (b : nonZeroDivisors R),
        IsLocalization.mk' K a b = c i := fun i ↦ by
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (c i)
      exact ⟨a, b, hab⟩
    choose a b hb using hfrac
    let d : nonZeroDivisors R := ∏ i : Fin r, b i
    let v : Fin r → R := fun i ↦ a i * ∏ j ∈ Finset.univ.erase i, (b j : R)
    have hvc : ∀ i : Fin r, algebraMap R K (v i) = algebraMap R K (d : R) * c i := by
      intro i
      have hbi_ne : algebraMap R K (b i : R) ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero (b i).2
          (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
      apply mul_right_cancel₀ hbi_ne
      rw [mul_assoc, ← hb i, mul_comm (IsLocalization.mk' K (a i) (b i)),
        IsLocalization.mk'_spec' K (a i) (b i), ← map_mul, ← map_mul]
      congr 1
      dsimp only [v, d]
      rw [show ((∏ j : Fin r, b j : nonZeroDivisors R) : R) = ∏ j : Fin r, (b j : R) from
        map_prod (nonZeroDivisors R).subtype b Finset.univ,
        mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm]
    have hzero : (TensorProduct.mk R K M 1) ((d : R) • x.1 - φ v) = 0 := by
      change (1 : K) ⊗ₜ[R] ((d : R) • x.1 - φ v) = 0
      rw [TensorProduct.tmul_sub, sub_eq_zero, TensorProduct.tmul_smul,
        ← algebraMap_smul K (d : R), hexp, Finset.smul_sum]
      change _ = (1 : K) ⊗ₜ[R] (∑ i : Fin r, v i • m i)
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← hvc i, TensorProduct.tmul_smul, ← algebraMap_smul K (v i)]
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors R)
      (TensorProduct.mk R K M 1)).mp (hzero.trans (map_zero _).symm)
    rw [smul_zero, Submonoid.smul_def, smul_sub, sub_eq_zero] at ht
    refine ⟨t * d, (t : R) • v, ?_⟩
    rw [Submonoid.coe_mul, mul_smul, ht, map_smul]
  choose u v huv using hgen
  -- Step 3: Invert `f = ∏_{x ∈ S} u_x ≠ 0`; then `φ.baseChange (Localization.Away f)` is bijective.
  let uProd : nonZeroDivisors R := ∏ x : S, u x
  let f : R := uProd.1
  have hf_ne : f ≠ 0 := nonZeroDivisors.ne_zero uProd.2
  let Rf := Localization.Away f
  let φf : Rf ⊗[R] (Fin r → R) →ₗ[Rf] Rf ⊗[R] M := φ.baseChange Rf
  have hφf_inj : Function.Injective φf :=
    Module.Flat.lTensor_preserves_injective_linearMap φ hφ_inj
  have hφf_surj : Function.Surjective φf := by
    rw [← LinearMap.range_eq_top, Submodule.eq_top_iff']
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a m₀ =>
      have hm₀ : m₀ ∈ Submodule.span R (S : Set M) := by rw [hS]; trivial
      have h1 : (1 : Rf) ⊗ₜ[R] m₀ ∈ LinearMap.range φf := by
        refine Submodule.span_induction (p := fun y _ ↦ (1 : Rf) ⊗ₜ[R] y ∈ LinearMap.range φf)
          (fun y hy ↦ ?_)
          (by rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _)
          (fun y₁ y₂ _ _ h₁ h₂ ↦ by rw [TensorProduct.tmul_add]; exact add_mem h₁ h₂)
          (fun r₀ y _ hy ↦ by
            rw [TensorProduct.tmul_smul, ← algebraMap_smul Rf r₀]
            exact Submodule.smul_mem _ (algebraMap R Rf r₀) hy) hm₀
        let yS : S := ⟨y, hy⟩
        have hdvd : (u yS : R) ∣ f := by
          dsimp only [f, uProd]
          rw [show ((∏ x : S, u x : nonZeroDivisors R) : R) = ∏ x : S, (u x : R) from
            map_prod (nonZeroDivisors R).subtype u Finset.univ]
          exact Finset.dvd_prod_of_mem (fun x : S ↦ (u x : R)) (Finset.mem_univ yS)
        obtain ⟨q, hq⟩ := hdvd
        obtain ⟨uf, huf⟩ := IsLocalization.Away.algebraMap_isUnit (S := Rf) f
        refine ⟨((uf⁻¹ : Rfˣ) : Rf) ⊗ₜ[R] (q • v yS), ?_⟩
        dsimp only [φf]
        rw [LinearMap.baseChange_tmul, map_smul, ← huv yS, ← mul_smul, mul_comm q, ← hq,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm,
          ← huf, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        Submodule.smul_mem _ a h1
    | add x y hx hy => exact add_mem hx hy
  refine ⟨f, hf_ne, ?_⟩
  let eFin : Module.Basis (Fin r) Rf (Rf ⊗[R] (Fin r → R)) :=
    (Pi.basisFun R (Fin r)).baseChange Rf
  have _ : Module.Free Rf (Rf ⊗[R] (Fin r → R)) := Module.Free.of_basis eFin
  exact Module.Free.of_equiv (LinearEquiv.ofBijective φf ⟨hφf_inj, hφf_surj⟩)

/-- **Simultaneous generic freeness over an integral domain**: for any finite family of finitely
generated modules `M i` over an integral domain `R`, there exists a single nonzero `f ∈ R` such
that `R_f ⊗_R M i` is free over `R_f` for every `i`. -/
theorem exists_ne_zero_forall_free_baseChange_away {R : Type u} [CommRing R] [IsDomain R]
    {ι : Type*} [Finite ι] (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] :
    ∃ f : R, f ≠ 0 ∧
      ∀ i, Module.Free (Localization.Away f) (Localization.Away f ⊗[R] M i) := by
  let _ := Fintype.ofFinite ι
  choose g hg_ne hg_free using fun i : ι ↦ exists_ne_zero_free_baseChange_away (R := R) (M i)
  let f : R := ∏ i : ι, g i
  have hf_ne : f ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hg_ne i
  refine ⟨f, hf_ne, fun i ↦ ?_⟩
  have hdvd : g i ∣ f := Finset.dvd_prod_of_mem g (Finset.mem_univ i)
  obtain ⟨q, hq⟩ := hdvd
  have hunit_gi : IsUnit (algebraMap R (Localization.Away f) (g i)) := by
    have hunit_f : IsUnit (algebraMap R (Localization.Away f) (g i) *
        algebraMap R (Localization.Away f) q) := by
      rw [← map_mul, ← hq]
      exact IsLocalization.Away.algebraMap_isUnit f
    exact isUnit_of_mul_isUnit_left hunit_f
  let alg : Localization.Away (g i) →ₐ[R] Localization.Away f :=
    { toRingHom := IsLocalization.Away.lift (g i) hunit_gi
      commutes' := fun r ↦ IsLocalization.lift_eq (M := Submonoid.powers (g i)) _ r }
  let _ : Algebra (Localization.Away (g i)) (Localization.Away f) := alg.toRingHom.toAlgebra
  have _ : IsScalarTower R (Localization.Away (g i)) (Localization.Away f) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (alg.commutes r).symm
  have _ : Module.Free (Localization.Away (g i)) (Localization.Away (g i) ⊗[R] M i) := hg_free i
  let b := (Module.Free.chooseBasis (Localization.Away (g i))
    (Localization.Away (g i) ⊗[R] M i)).baseChange (Localization.Away f)
  have _ : Module.Free (Localization.Away f)
      (Localization.Away f ⊗[Localization.Away (g i)] (Localization.Away (g i) ⊗[R] M i)) :=
    Module.Free.of_basis b
  exact Module.Free.of_equiv
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R
      (Localization.Away (g i)) (Localization.Away f) (Localization.Away f) (M i))

end GenericFreeness

/-! ### 2. Bounded Flat-Complex Universal-Coefficient Theorem -/

section BoundedFlatComplex

private lemma flat_of_subsingleton {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [Subsingleton M] : Module.Flat R M := by
  have _ : Module.Free R M := Module.Free.of_equiv
    (LinearEquiv.ofSubsingleton (R := R) (M := PEmpty.{u + 1} →₀ R) (M₂ := M))
  infer_instance

private lemma extendScalarsAlgebraMapIso_d {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    (((ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapHomologicalComplex _).obj C).d
        k (k + 1) ≫
      (ModuleCat.extendScalarsAlgebraMapIso (C.X (k + 1))).hom =
    (ModuleCat.extendScalarsAlgebraMapIso (C.X k)).hom ≫
      ModuleCat.ofHom ((C.d k (k + 1)).hom.baseChange S) := by
  rw [← Iso.inv_comp_eq]
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  induction z using TensorProduct.inductionOn with
  | tmul s x =>
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.baseChange_tmul]
    change (ModuleCat.extendScalarsAlgebraMapIso (C.X (k + 1))).hom
        (((ModuleCat.extendScalars (algebraMap R S)).map (C.d k (k + 1)))
          ((ModuleCat.extendScalarsAlgebraMapIso (C.X k)).inv (s ⊗ₜ[R] x))) =
      s ⊗ₜ[R] ((C.d k (k + 1)) x)
    rw [ModuleCat.extendScalarsAlgebraMapIso_inv_tmul]
    exact (congrArg (ModuleCat.extendScalarsAlgebraMapIso (C.X (k + 1))).hom
      (ModuleCat.ExtendScalars.map_tmul (algebraMap R S) (C.d k (k + 1)) s x)).trans
      (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul (C.X (k + 1)) s ((C.d k (k + 1)) x))
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **Bounded flat-complex universal-coefficient theorem**: if `C` is a bounded-above cochain
complex of flat `R`-modules whose cohomology `C.homology n` is flat over `R` in every degree `n`,
then for every `R`-algebra `S` (without assuming `S` is flat over `R`), base change commutes with
cohomology: `S ⊗_R H^n(C) ≃ₗ[S] H^n(S ⊗_R C)`. -/
theorem nonempty_linearEquiv_homology_extendScalars_of_flat_of_bounded
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (C : CochainComplex (ModuleCat.{u} R) ℕ)
    (hflatX : ∀ n, Module.Flat R (C.X n))
    (hbound : ∃ N, ∀ n ≥ N, Subsingleton (C.X n))
    (hflatH : ∀ n, Module.Flat R (C.homology n)) (n : ℕ) :
    Nonempty (S ⊗[R] C.homology n ≃ₗ[S]
      (HomologicalComplex.homology
        (((ModuleCat.extendScalars.{u, u, u} (algebraMap R S)).mapHomologicalComplex _).obj C)
        n : ModuleCat.{u} S)) := by
  let Z (k : ℕ) : Submodule R (C.X k) := LinearMap.ker (C.d k (k + 1)).hom
  let B (k : ℕ) : Submodule R (C.X k) :=
    LinearMap.range (C.d ((ComplexShape.up ℕ).prev k) k).hom
  have hB_le_Z (k : ℕ) : B k ≤ Z k := C.range_d_le_ker_d k ((ComplexShape.up ℕ).prev k) (k + 1)
  have hB_succ (k : ℕ) : B (k + 1) = LinearMap.range (C.d k (k + 1)).hom := by
    dsimp only [B]
    rw [CochainComplex.prev_nat_succ]
  have hB_zero : B 0 = ⊥ := by
    dsimp only [B]
    rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp)]
    exact LinearMap.range_zero
  -- Descending induction from the upper bound `N` shows every `Z k` and `B k` is flat over `R`.
  obtain ⟨N, hN⟩ := hbound
  have hflatZB : ∀ k : ℕ, Module.Flat R (Z k) ∧ Module.Flat R (B k) := by
    have hdown : ∀ m : ℕ, ∀ k : ℕ, N ≤ k + m → Module.Flat R (Z k) ∧ Module.Flat R (B k) := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have _ : Subsingleton (C.X k) := hN k (by omega)
        exact ⟨flat_of_subsingleton, flat_of_subsingleton⟩
      | succ m ih =>
        intro k hk
        have hflat_Bsucc : Module.Flat R (B (k + 1)) := (ih (k + 1) (by omega)).2
        have _ : Module.Flat R (C.X k) := hflatX k
        have _ : Module.Flat R (LinearMap.range (C.d k (k + 1)).hom) := by
          rwa [← hB_succ k]
        have hflat_Z : Module.Flat R (Z k) :=
          Function.Exact.flat_left_of_injective_of_surjective
            (LinearMap.exact_iff.mpr (by
              rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict]))
            (Z k).injective_subtype (C.d k (k + 1)).hom.surjective_rangeRestrict
        have _ : Module.Flat R (Z k) := hflat_Z
        have _ : Module.Flat R (C.homology k) := hflatH k
        have hflat_B : Module.Flat R (B k) :=
          Function.Exact.flat_left_of_injective_of_surjective
            (C.exact_inclusion_moduleCatKerHomologyClass (CochainComplex.next ℕ k) rfl)
            (Submodule.inclusion_injective _)
            (C.moduleCatKerHomologyClass_surjective _)
        exact ⟨hflat_Z, hflat_B⟩
    intro k
    exact hdown N k (by omega)
  -- Helper: for every `k`, `S ⊗ Z k → S ⊗ C.X k` and `S ⊗ B k → S ⊗ C.X k` are injective.
  have hZ_inj : ∀ k : ℕ, Function.Injective ((Z k).subtype.baseChange S) := fun k ↦ by
    have _ : Module.Flat R (LinearMap.range (C.d k (k + 1)).hom) := by
      rw [← hB_succ k]
      exact (hflatZB (k + 1)).2
    exact LinearMap.lTensor_injective_of_exact_of_flat
      (C.d k (k + 1)).hom.rangeRestrict (C.d k (k + 1)).hom.surjective_rangeRestrict
      (Z k).subtype (Z k).injective_subtype
      (LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict])) S
  have hB_inj_Z : ∀ k : ℕ, Function.Injective ((Submodule.inclusion (hB_le_Z k)).baseChange S) :=
    fun k ↦ by
      have _ : Module.Flat R (C.homology k) := hflatH k
      exact LinearMap.lTensor_injective_of_exact_of_flat
        (C.moduleCatKerHomologyClass (CochainComplex.next ℕ k))
        (C.moduleCatKerHomologyClass_surjective _)
        (Submodule.inclusion (hB_le_Z k)) (Submodule.inclusion_injective _)
        (C.exact_inclusion_moduleCatKerHomologyClass (CochainComplex.next ℕ k) rfl) S
  -- Compare `S ⊗_R H^n(C)` and `H^n(S ⊗_R C)` as quotients of `S ⊗_R Z n`.
  let E := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  let CS := (E.mapHomologicalComplex _).obj C
  let eX (k : ℕ) := ModuleCat.extendScalarsAlgebraMapIso (R := R) (S := S) (C.X k)
  let δ (k : ℕ) : S ⊗[R] C.X k →ₗ[S] S ⊗[R] C.X (k + 1) := (C.d k (k + 1)).hom.baseChange S
  have hδ_compat (k : ℕ) (x : CS.X k) :
      (eX (k + 1)).hom (CS.d k (k + 1) x) = δ k ((eX k).hom x) := by
    have h := congrArg (fun f ↦ f.hom x) (extendScalarsAlgebraMapIso_d (S := S) C k)
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] using h
  have hδ_inv (k : ℕ) (x : S ⊗[R] C.X k) :
      CS.d k (k + 1) ((eX k).inv x) = (eX (k + 1)).inv (δ k x) := by
    apply (ModuleCat.mono_iff_injective (eX (k + 1)).hom).mp inferInstance
    rw [hδ_compat, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  let qn : S ⊗[R] Z n →ₗ[S] S ⊗[R] C.X n := (Z n).subtype.baseChange S
  let jn : S ⊗[R] Z n →ₗ[S] CS.X n := (eX n).inv.hom ∘ₗ qn
  have hjn_cycle : ∀ z : S ⊗[R] Z n, CS.d n (n + 1) (jn z) = 0 := by
    intro z
    change CS.d n (n + 1) ((eX n).inv (qn z)) = 0
    rw [hδ_inv]
    have hcomp : δ n ∘ₗ qn = 0 := by
      ext z₀
      simp [δ, qn, Z]
    rw [show δ n (qn z) = 0 from LinearMap.congr_fun hcomp z, map_zero]
  -- Every cocycle of `CS` in degree `n` lifts to `S ⊗_R Z n`.
  have hjn_surj_ker : ∀ x : CS.X n, CS.d n (n + 1) x = 0 → ∃ z : S ⊗[R] Z n, jn z = x := by
    intro x hx
    have hδx : δ n ((eX n).hom x) = 0 := by
      rw [← hδ_compat n x, hx, map_zero]
    let eBsucc : LinearMap.range (C.d n (n + 1)).hom ≃ₗ[R] B (n + 1) :=
      LinearEquiv.ofEq _ _ (hB_succ n).symm
    have hsub_inj : Function.Injective
        ((LinearMap.range (C.d n (n + 1)).hom).subtype.baseChange S) := by
      have hfac : (LinearMap.range (C.d n (n + 1)).hom).subtype =
          (Z (n + 1)).subtype ∘ₗ Submodule.inclusion (hB_le_Z (n + 1)) ∘ₗ eBsucc.toLinearMap := by
        ext ⟨_, _⟩
        rfl
      have hfacS : (LinearMap.range (C.d n (n + 1)).hom).subtype.baseChange S =
          (Z (n + 1)).subtype.baseChange S ∘ₗ
            (Submodule.inclusion (hB_le_Z (n + 1))).baseChange S ∘ₗ
            eBsucc.toLinearMap.baseChange S := by
        rw [hfac, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
      rw [hfacS]
      exact (hZ_inj (n + 1)).comp ((hB_inj_Z (n + 1)).comp
        (LinearEquiv.baseChange R S _ _ eBsucc).injective)
    have hfac_d : δ n =
        (LinearMap.range (C.d n (n + 1)).hom).subtype.baseChange S ∘ₗ
          (C.d n (n + 1)).hom.rangeRestrict.baseChange S := by
      rw [← LinearMap.baseChange_comp]
      rfl
    have hrr0 : (C.d n (n + 1)).hom.rangeRestrict.baseChange S ((eX n).hom x) = 0 := by
      apply hsub_inj
      rw [map_zero, ← LinearMap.comp_apply, ← hfac_d, hδx]
    have hex_S := lTensor_exact S
      (LinearMap.exact_iff.mpr (by
        rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict] :
          LinearMap.ker (C.d n (n + 1)).hom.rangeRestrict = LinearMap.range (Z n).subtype))
      (C.d n (n + 1)).hom.surjective_rangeRestrict
    obtain ⟨z, hz⟩ := (hex_S ((eX n).hom x)).mp hrr0
    refine ⟨z, ?_⟩
    change (eX n).inv (qn z) = x
    rw [show qn z = (eX n).hom x from hz, Iso.hom_inv_id_apply]
  -- Define the two surjections out of `S ⊗_R Z n` and prove they share the same kernel.
  let φn : S ⊗[R] Z n →ₗ[S] CS.homology n :=
    CS.moduleCatHomologyClass (CochainComplex.next ℕ n) jn hjn_cycle
  have hφn_surj : Function.Surjective φn :=
    CS.moduleCatHomologyClass_surjective (CochainComplex.next ℕ n) jn hjn_cycle hjn_surj_ker
  let πn : S ⊗[R] Z n →ₗ[S] S ⊗[R] C.homology n :=
    (C.moduleCatKerHomologyClass (CochainComplex.next ℕ n)).baseChange S
  have hπn_surj : Function.Surjective πn :=
    LinearMap.lTensor_surjective S (C.moduleCatKerHomologyClass_surjective _)
  have hker_eq : LinearMap.ker πn = LinearMap.ker φn := by
    have hker_π : LinearMap.ker πn =
        LinearMap.range ((Submodule.inclusion (hB_le_Z n)).baseChange S) := by
      ext z
      exact lTensor_exact S
        (C.exact_inclusion_moduleCatKerHomologyClass (CochainComplex.next ℕ n) rfl)
        (C.moduleCatKerHomologyClass_surjective _) z
    rw [hker_π]
    ext z
    rw [LinearMap.mem_ker,
      CS.moduleCatHomologyClass_eq_zero_iff (CochainComplex.next ℕ n) jn hjn_cycle rfl]
    cases n with
    | zero =>
      rw [CochainComplex.prev_nat_zero, CS.shape 0 0 (by simp)]
      constructor
      · rintro ⟨b, rfl⟩
        have hb : b = 0 := by
          have : Subsingleton (B 0) := by rw [hB_zero]; infer_instance
          exact Subsingleton.elim _ _
        rw [hb, map_zero, map_zero]
        exact ⟨0, rfl⟩
      · rintro ⟨_, hy⟩
        have hjn0 : jn z = 0 := hy.symm
        have hqn0 : qn z = 0 := by
          have h1 := congrArg (eX 0).hom hjn0
          simpa only [jn, LinearMap.comp_apply, Iso.inv_hom_id_apply, map_zero] using h1
        have hz0 : z = 0 := hZ_inj 0 (hqn0.trans (map_zero _).symm)
        exact ⟨0, by rw [hz0, map_zero]⟩
    | succ m =>
      rw [CochainComplex.prev_nat_succ]
      let eBsucc : LinearMap.range (C.d m (m + 1)).hom ≃ₗ[R] B (m + 1) :=
        LinearEquiv.ofEq _ _ (hB_succ m).symm
      let rr : C.X m →ₗ[R] B (m + 1) := eBsucc.toLinearMap ∘ₗ (C.d m (m + 1)).hom.rangeRestrict
      have hrr_surj : Function.Surjective rr :=
        eBsucc.surjective.comp (C.d m (m + 1)).hom.surjective_rangeRestrict
      have hfac_d : δ m = qn ∘ₗ (Submodule.inclusion (hB_le_Z (m + 1))).baseChange S ∘ₗ
          rr.baseChange S := by
        rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
        rfl
      constructor
      · rintro ⟨b, rfl⟩
        obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective S hrr_surj b
        change rr.baseChange S x = b at hx
        refine ⟨(eX m).inv x, ?_⟩
        rw [hδ_inv, hfac_d]
        change (eX (m + 1)).inv (qn (((Submodule.inclusion (hB_le_Z (m + 1))).baseChange S)
          ((rr.baseChange S) x))) = _
        rw [hx]
        rfl
      · rintro ⟨y, hy⟩
        have hy' : δ m ((eX m).hom y) = qn z := by
          have h1 := congrArg (eX (m + 1)).hom hy
          rw [hδ_compat m y] at h1
          simpa only [jn, LinearMap.comp_apply, Iso.inv_hom_id_apply] using h1
        rw [hfac_d] at hy'
        exact ⟨rr.baseChange S ((eX m).hom y), hZ_inj (m + 1) hy'⟩
  exact ⟨(LinearMap.quotKerEquivOfSurjective πn hπn_surj).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker_eq ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective φn hφn_surj⟩

end BoundedFlatComplex

/-! ### 3. Ordered Čech Base Change and Cohomology Vanishing Transfer -/

section CechBaseChange

/-- The ordered Čech complex of a presheaf with flat values on nonempty finite intersections
consists of flat `R`-modules in every degree. -/
theorem flat_strictMonoCechComplexFunctor_obj_X {R : Type u} [CommRing R]
    {α : Type*} [SemilatticeInf α] [OrderTop α]
    {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → α)
    (P : αᵒᵖ ⥤ ModuleCat.{u} R)
    (hP : ∀ s : Finset ι, s.Nonempty → Module.Flat R (P.obj (op (s.inf U)))) (n : ℕ) :
    Module.Flat R (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U).obj P).X n) := by
  have (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) :=
    CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Module.Flat R (P.obj (op W))) U hP a.1
  let e : ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦ P.obj (op (∏ᶜ fun j ↦ U (a.1 j))) :=
    IsLimit.conePointUniqueUpToIso
      (TauCeti.CategoryTheory.isLimitStrictMonoCechComplexFan U P n) (limit.isLimit _)
  let e' := e ≪≫ ModuleCat.piIsoPi
    fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦ P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))
  exact Module.Flat.of_linearEquiv e'.toLinearEquiv

/-- **Arbitrary base change for flat-cohomology sheaves**: if `X` over `Spec R` admits a finite
open cover `U` whose nonempty finite intersections are affine, and `M` is a quasi-coherent
`𝒪_X`-module with stalks flat over `R` and cohomology `H^j(X, M)` flat over `R` in every degree
`j`, then for EVERY ring map `R → S` (not necessarily flat) and pullback `Y = X ×_R S`,
`S ⊗_R H^n(X, M) ≃ₗ[S] H^n(Y, g^* M)`. -/
theorem nonempty_linearEquiv_tensor_cohomology_pullback_of_flat_cohomology
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent]
    (hstalk : ∀ (i : ι) (x : U i), Module.Flat R (M.presheaf.stalk x))
    (hcoh : ∀ j : ℕ, Module.Flat R (Cohomology M j)) (n : ℕ) :
    Nonempty (S ⊗[R] Cohomology M n ≃ₗ[S] Cohomology ((Scheme.Modules.pullback g).obj M) n) := by
  let _ := Fintype.ofFinite ι
  let _ : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj M
  let C := (cechComplexFunctor U).obj P
  let C₀ := (TauCeti.CategoryTheory.strictMonoCechComplexFunctor U).obj P
  let he : HomotopyEquiv C C₀ :=
    TauCeti.CategoryTheory.strictMonoCechComplexHomotopyEquiv U P
  have hflatX : ∀ k, Module.Flat R (C₀.X k) := fun k ↦
    flat_strictMonoCechComplexFunctor_obj_X U P (fun s hs ↦ by
      obtain ⟨i, hi⟩ := hs
      exact Scheme.Modules.flat_sections_of_flat_stalk R M (hU s ⟨i, hi⟩) fun x ↦
        hstalk i ⟨x, (Finset.inf_le (f := U) hi) x.2⟩) k
  have hbound : ∃ N, ∀ k ≥ N, Subsingleton (C₀.X k) :=
    ⟨Nat.card ι, fun k hk ↦
      ModuleCat.subsingleton_of_isZero
        (TauCeti.CategoryTheory.isZero_strictMonoCechComplexFunctor_obj_X U hk P)⟩
  have hflatH : ∀ k, Module.Flat R (C₀.homology k) := fun k ↦ by
    have _ : Module.Flat R (Cohomology M k) := hcoh k
    let eH : Cohomology M k ≃ₗ[R] C₀.homology k :=
      (Scheme.Modules.homologyCechComplexLinearEquiv U hU hcover M k).symm ≪≫ₗ
        (he.toHomologyIso k).toLinearEquiv
    exact Module.Flat.of_linearEquiv eH.symm
  let E := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  obtain ⟨eBC⟩ := nonempty_linearEquiv_homology_extendScalars_of_flat_of_bounded
    (S := S) C₀ hflatX hbound hflatH n
  obtain ⟨eCech⟩ :=
    nonempty_linearEquiv_homology_extendScalars_cechComplex_cohomology_pullback_of_iSup_eq_top
      H M U hU hcover n
  let eTop : Cohomology M n ≃ₗ[R] C₀.homology n :=
    (Scheme.Modules.homologyCechComplexLinearEquiv U hU hcover M n).symm ≪≫ₗ
      (he.toHomologyIso n).toLinearEquiv
  let eBot : ((E.mapHomologicalComplex _).obj C₀).homology n ≃ₗ[S]
      ((E.mapHomologicalComplex _).obj C).homology n :=
    ((E.mapHomotopyEquiv he).toHomologyIso n).symm.toLinearEquiv
  exact ⟨LinearEquiv.baseChange R S _ _ eTop ≪≫ₗ eBC ≪≫ₗ eBot ≪≫ₗ eCech⟩

/-- **Cohomology vanishing transfer from a closed fiber to the generic fiber**: let `X / Spec R`
have a finite affine cover with affine nonempty finite intersections, and let `M` be a
quasi-coherent `𝒪_X`-module whose stalks are flat over `R` and whose cohomology modules
`H^j(X, M)` are free over `R` for every `j`. If `H^q(X ×_R k, g_k^* M) = 0` for some nontrivial
`R`-algebra `k`, then `H^q(X ×_R K, g_K^* M) = 0` for every `R`-algebra `K`. -/
theorem subsingleton_cohomology_pullback_of_free_of_subsingleton_fiber
    {R k K : Type u} [CommRing R] [CommRing k] [Nontrivial k] [Algebra R k]
    [CommRing K] [Algebra R K]
    {X Yk YK : Scheme.{u}} [X.Over (Spec (.of R))] [Yk.Over (Spec (.of k))]
    [YK.Over (Spec (.of K))]
    {gk : Yk ⟶ X} {gK : YK ⟶ X}
    (Hk : IsPullback gk (Yk ↘ Spec (.of k)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R k))))
    (HK : IsPullback gK (YK ↘ Spec (.of K)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) [M.IsQuasicoherent]
    (hstalk : ∀ (i : ι) (x : U i), Module.Flat R (M.presheaf.stalk x))
    (hfree : ∀ j : ℕ, Module.Free R (Cohomology M j))
    {q : ℕ} (hvan : Subsingleton (Cohomology ((Scheme.Modules.pullback gk).obj M) q)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback gK).obj M) q) := by
  have hflat : ∀ j : ℕ, Module.Flat R (Cohomology M j) := fun j ↦
    let _ := hfree j
    inferInstance
  obtain ⟨ek⟩ := nonempty_linearEquiv_tensor_cohomology_pullback_of_flat_cohomology
    Hk U hU hcover M hstalk hflat q
  obtain ⟨eK⟩ := nonempty_linearEquiv_tensor_cohomology_pullback_of_flat_cohomology
    HK U hU hcover M hstalk hflat q
  have hsub_k : Subsingleton (k ⊗[R] Cohomology M q) :=
    ek.toEquiv.subsingleton_congr.mpr hvan
  have _ : Module.Free R (Cohomology M q) := hfree q
  have _ : Subsingleton (Cohomology M q) :=
    subsingleton_of_free_of_subsingleton_baseChange hsub_k
  exact eK.toEquiv.subsingleton_congr.mp inferInstance

end CechBaseChange

end AlgebraicGeometry.NoriConnectivityLefschetz
