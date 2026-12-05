/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Additive.KunzCone.BettiInvariance

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.NumericalSemigroup.Apery
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Multiplicity-2 and Multiplicity-3 Examples for the Kunz Cone

This module evaluates embedding dimensions, minimal-generator residue sets, Kunz-cone face
membership, and ungraded total Betti numbers `β_i(k[S])` for the multiplicity-2 and
multiplicity-3 families of numerical semigroups in `ex:kunz-cone-witnesses`:

- `PaperLib.NumericalSemigroup.multiplicityTwo_betti`: every numerical semigroup of multiplicity
  `2` lies in the interior of `C_2`, has `e(S) = 2`, `k[S] / (t^2) ≅ k[x] / (x^2)`, and
  `β₀ = 1, β₁ = 1, β_{i+2} = 0`.
- `PaperLib.NumericalSemigroup.multiplicityThree_interior_betti`: `⟨3, 4, 5⟩` and `⟨3, 7, 8⟩` lie
  in the interior of `C_3`, have `e = 3`, Apéry quotient `k[x, y] / (x^2, xy, y^2)`, and
  `β₀ = 1, β₁ = 3, β₂ = 2, β_{i+3} = 0`.
- `PaperLib.NumericalSemigroup.multiplicityThree_boundary_betti`: `⟨3, 4⟩` lies on the
  `a_1 + a_1 = a_2` boundary ray of `C_3`, has `e(⟨3, 4⟩) = 2`, Apéry quotient `k[x] / (x^3)`,
  and `β₀ = 1, β₁ = 1, β_{i+2} = 0`.

## References

- B. Braun, T. Gomes, E. Miller, C. O'Neill, and A. Sobieska, *Minimal free resolutions of
  numerical semigroup algebras via Apéry specialization*, Pacific J. Math. 334 (2025), no. 2,
  211–231, doi:10.2140/pjm.2025.334.211.

## Tags

numerical semigroup, Kunz cone, Apéry quotient, total Betti numbers, free resolution
-/

public section

namespace PaperLib.NumericalSemigroup

open AddSubmonoid CategoryTheory CategoryTheory.Abelian Polynomial

section KunzConeExamples

universe uk

private noncomputable def freeOneZeroIso {P : Type*} [CommRing P] :
    (DirectSum PUnit fun _ ↦ P) ≃ₗ[P] P :=
  { toFun := fun v ↦ v PUnit.unit
    invFun := fun p ↦ DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit p
    left_inv := fun v ↦ by ext ⟨⟩; rfl
    right_inv := fun p ↦ by simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private lemma mvPolyTotalBetti_finOne_X_pow (k : Type uk) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    let P := MvPolynomial (Fin 1) k
    let I : Ideal P := Ideal.span {(MvPolynomial.X 0 : P) ^ d}
    let M := TauCeti.mvPolyQuotientModule I
    TauCeti.mvPolyTotalBetti M 0 = 1 ∧ TauCeti.mvPolyTotalBetti M 1 = 1 ∧
      ∀ i : ℕ, TauCeti.mvPolyTotalBetti M (i + 2) = 0 := by
  classical
  let P := MvPolynomial (Fin 1) k
  let x : P := MvPolynomial.X 0
  let I : Ideal P := Ideal.span {x ^ d}
  let M : ModuleCat.{uk} P := TauCeti.mvPolyQuotientModule I
  let F₀ : ModuleCat.{uk} P := TauCeti.mvPolyFreeModule (Fin 1) k PUnit
  let F₁ : ModuleCat.{uk} P := TauCeti.mvPolyFreeModule (Fin 1) k PUnit
  let Fempty : ModuleCat.{uk} P := TauCeti.mvPolyFreeModule (Fin 1) k Empty
  let X_obj : ℕ → ModuleCat.{uk} P
    | 0 => F₀
    | 1 => F₁
    | _ + 2 => Fempty
  let d10 : F₁ ⟶ F₀ :=
    ModuleCat.ofHom (freeOneZeroIso.symm.toLinearMap.comp
      ((LinearMap.mulLeft P (x ^ d)).comp freeOneZeroIso.toLinearMap))
  let d_fn : ∀ n : ℕ, X_obj (n + 1) ⟶ X_obj n
    | 0 => d10
    | _ + 1 => 0
  have hd_comp : ∀ n : ℕ, d_fn (n + 1) ≫ d_fn n = 0 := fun n ↦ by
    rcases n with _ | m <;> simp [d_fn]
  let C_cplx : ChainComplex (ModuleCat.{uk} P) ℕ := ChainComplex.of X_obj d_fn hd_comp
  have hdn (j : ℕ) : C_cplx.d (j + 1) j = d_fn j := ChainComplex.of_d X_obj d_fn j
  let ε : F₀ ⟶ M :=
    ModuleCat.ofHom ((Ideal.Quotient.mkₐ P I).toLinearMap.comp freeOneZeroIso.toLinearMap)
  have hε_comp : C_cplx.d 1 0 ≫ ε = 0 := by
    rw [hdn 0]
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
    change Ideal.Quotient.mk I (x ^ d * freeOneZeroIso v) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  let π_map : C_cplx ⟶ (ChainComplex.single₀ _).obj M :=
    (ChainComplex.toSingle₀Equiv C_cplx M).symm ⟨ε, hε_comp⟩
  have hπ0 : π_map.f 0 = ε :=
    @ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _ _ _ C_cplx M ε hε_comp
  have hxd_ne : x ^ d ≠ 0 := pow_ne_zero d (MvPolynomial.X_ne_zero (R := k) 0)
  let R : ProjectiveResolution M :=
    { complex := C_cplx
      projective := fun n ↦ by
        rcases n with _ | _ | m
        · exact (inferInstance : Projective F₀)
        · exact (inferInstance : Projective F₁)
        · exact (inferInstance : Projective Fempty)
      π := π_map
      quasiIso := by
        refine ⟨?_⟩; rintro (_ | n)
        · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
          · refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr fun q ↦ ?_⟩
            · rw [ShortComplex.moduleCat_exact_iff]
              intro v hv
              change Ideal.Quotient.mk I (freeOneZeroIso v) = 0 at hv
              have hmem : freeOneZeroIso v ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hv
              rw [Ideal.mem_span_singleton] at hmem
              rcases hmem with ⟨u, hu⟩
              refine ⟨freeOneZeroIso.symm u, ?_⟩
              change (C_cplx.d 1 0).hom (freeOneZeroIso.symm u) = v
              rw [hdn 0]
              apply freeOneZeroIso.injective
              change x ^ d * u = freeOneZeroIso v
              exact hu.symm
            · change ∃ x₀, (π_map.f 0).hom x₀ = q
              rw [hπ0]
              obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
              refine ⟨freeOneZeroIso.symm p, ?_⟩
              change (Ideal.Quotient.mkₐ P I) (freeOneZeroIso (freeOneZeroIso.symm p)) =
                Ideal.Quotient.mk I p
              rw [freeOneZeroIso.apply_symm_apply]
              rfl
          all_goals rfl
        · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
            HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
            ShortComplex.moduleCat_exact_iff]
          intro v hv
          rcases n with _ | m
          · have hv' : (C_cplx.d 1 0).hom v = 0 := hv
            rw [hdn 0] at hv'
            have hmul0 : x ^ d * freeOneZeroIso v = 0 := by
              have := congrArg freeOneZeroIso hv'
              simpa [d_fn, d10] using this
            have hv0 : freeOneZeroIso v = 0 := (mul_eq_zero.mp hmul0).resolve_left hxd_ne
            refine ⟨0, ?_⟩
            rw [map_zero]
            exact freeOneZeroIso.injective (by simp [hv0])
          · refine ⟨0, ?_⟩
            rw [map_zero]
            change (0 : DirectSum Empty fun _ ↦ P) = v
            ext a; exact Empty.elim a }
  have h10_zero : ∀ f : F₀ ⟶ TauCeti.mvPolyResidueModule (Fin 1) k,
      C_cplx.d 1 0 ≫ f = 0 := by
    rw [hdn 0]
    intro f
    have hcoeff : ∀ (j i : PUnit), MvPolynomial.constantCoeff
        ((d10.hom (DirectSum.lof P PUnit (fun _ ↦ P) j 1)) i) = 0 := by
      intro _ _
      change MvPolynomial.constantCoeff (x ^ d * 1) = 0
      rw [mul_one, map_pow, MvPolynomial.constantCoeff_X, zero_pow (by omega)]
    exact (TauCeti.forall_comp_freeHomResidue_eq_zero_iff d10).mp hcoeff f
  have h21_zero : ∀ f : F₁ ⟶ TauCeti.mvPolyResidueModule (Fin 1) k,
      C_cplx.d 2 1 ≫ f = 0 := fun f ↦ by
    rw [hdn 1]; simp [d_fn]
  have hf0 : Module.finrank k (Ext.{uk} M (TauCeti.mvPolyResidueModule (Fin 1) k) 0) = 1 := by
    rw [TauCeti.finrank_ext_eq_finrank_hom_zero_of_differential_comp_eq_zero (k := k) R h10_zero]
    exact (TauCeti.finrank_freeHomResidue_eq_card (Fin 1) k PUnit).trans Fintype.card_punit
  have hf1 : Module.finrank k (Ext.{uk} M (TauCeti.mvPolyResidueModule (Fin 1) k) 1) = 1 := by
    rw [TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero (k := k) R 0
      h21_zero h10_zero]
    exact (TauCeti.finrank_freeHomResidue_eq_card (Fin 1) k PUnit).trans Fintype.card_punit
  have hf_ge2 : ∀ i : ℕ,
      Module.finrank k (Ext.{uk} M (TauCeti.mvPolyResidueModule (Fin 1) k) (i + 2)) = 0 := by
    intro i
    have h_hi : ∀ f : X_obj (i + 2) ⟶ TauCeti.mvPolyResidueModule (Fin 1) k,
        C_cplx.d (i + 3) (i + 2) ≫ f = 0 := fun f ↦ by
      rw [hdn (i + 2)]; simp [d_fn]
    have h_lo : ∀ g : X_obj (i + 1) ⟶ TauCeti.mvPolyResidueModule (Fin 1) k,
        C_cplx.d (i + 2) (i + 1) ≫ g = 0 := fun g ↦ by
      rw [hdn (i + 1)]; simp [d_fn]
    rw [TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero (k := k) R (i + 1)
      h_hi h_lo]
    exact (TauCeti.finrank_freeHomResidue_eq_card (Fin 1) k Empty).trans Fintype.card_empty
  exact ⟨hf0, hf1, hf_ge2⟩

private lemma mvPoly_finTwo_coeff_X_mul_zero {k : Type uk} [CommRing k]
    (v : Fin 2) (p : MvPolynomial (Fin 2) k) {m : Fin 2 →₀ ℕ} (hm : m v = 0) :
    (MvPolynomial.X v * p).coeff m = 0 := by
  classical
  rw [MvPolynomial.coeff_X_mul', ite_eq_right]
  intro hmem
  rw [Finsupp.mem_support_iff] at hmem
  exact hmem hm

private lemma mvPoly_finTwo_X_factor {k : Type uk} [CommRing k]
    (v : Fin 2) (p : MvPolynomial (Fin 2) k)
    (hp : ∀ m : Fin 2 →₀ ℕ, m v = 0 → p.coeff m = 0) :
    ∃ q : MvPolynomial (Fin 2) k, MvPolynomial.X v * q = p := by
  classical
  let q_supp : Finset (Fin 2 →₀ ℕ) :=
    p.support.image (fun m ↦ m - Finsupp.single v 1)
  let q : MvPolynomial (Fin 2) k :=
    ∑ d ∈ q_supp, MvPolynomial.monomial d (p.coeff (d + Finsupp.single v 1))
  refine ⟨q, ?_⟩
  ext m
  rw [MvPolynomial.coeff_X_mul']
  by_cases hm0 : m v = 0
  · rw [ite_eq_right (by simpa [Finsupp.mem_support_iff] using hm0), (hp m hm0).symm]
  · have hmem : v ∈ m.support := Finsupp.mem_support_iff.mpr hm0
    rw [ite_eq_left hmem]
    have hsub_add : m - Finsupp.single v 1 + Finsupp.single v 1 = m := by
      ext w
      simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      split_ifs with hvw
      · subst hvw; omega
      · omega
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hq
    · rw [hsub_add]
    · by_contra hne
      apply hq
      exact Finset.mem_image.mpr ⟨m, MvPolynomial.mem_support_iff.mpr (Ne.symm hne), rfl⟩

private lemma mem_ideal_span_triple {R : Type*} [CommRing R] (a b c w : R) :
    w ∈ Ideal.span ({a, b, c} : Set R) ↔ ∃ p q r : R, p * a + q * b + r * c = w := by
  constructor
  · intro hw
    rcases Ideal.mem_span_insert.mp hw with ⟨p, z₁, hz₁, rfl⟩
    rcases Ideal.mem_span_insert.mp hz₁ with ⟨q, z₂, hz₂, rfl⟩
    rcases Ideal.mem_span_singleton.mp hz₂ with ⟨r, rfl⟩
    exact ⟨p, q, r, by ring⟩
  · rintro ⟨p, q, r, rfl⟩
    refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ p ?_)
      (Ideal.mul_mem_left _ q ?_)) (Ideal.mul_mem_left _ r ?_) <;>
      exact Ideal.subset_span (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
        true_or, or_true])

private lemma forall_fin_three {p : Fin 3 → Prop} : (∀ i : Fin 3, p i) ↔ p 0 ∧ p 1 ∧ p 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma mvPolyTotalBetti_finTwo_squareMaxIdeal (k : Type uk) [Field k] :
    let P := MvPolynomial (Fin 2) k
    let x := MvPolynomial.X (R := k) (0 : Fin 2)
    let y := MvPolynomial.X (R := k) (1 : Fin 2)
    let I : Ideal P := Ideal.span {x ^ 2, x * y, y ^ 2}
    let M := TauCeti.mvPolyQuotientModule I
    TauCeti.mvPolyTotalBetti M 0 = 1 ∧ TauCeti.mvPolyTotalBetti M 1 = 3 ∧
      TauCeti.mvPolyTotalBetti M 2 = 2 ∧ ∀ i : ℕ, TauCeti.mvPolyTotalBetti M (i + 3) = 0 := by
  classical
  let P := MvPolynomial (Fin 2) k
  let x : P := MvPolynomial.X 0
  let y : P := MvPolynomial.X 1
  let I : Ideal P := Ideal.span {x ^ 2, x * y, y ^ 2}
  let M : ModuleCat.{uk} P := TauCeti.mvPolyQuotientModule I
  let F₀ : ModuleCat.{uk} P := TauCeti.mvPolyFreeModule (Fin 2) k PUnit
  let F₁ : ModuleCat.{uk} P := TauCeti.mvPolyFreeModule (Fin 2) k (Fin 3)
  let F₂ : ModuleCat.{uk} P := TauCeti.mvPolyFreeModule (Fin 2) k (Fin 2)
  let Fempty : ModuleCat.{uk} P := TauCeti.mvPolyFreeModule (Fin 2) k Empty
  let X_obj : ℕ → ModuleCat.{uk} P
    | 0 => F₀
    | 1 => F₁
    | 2 => F₂
    | _ + 3 => Fempty
  let col₁ : Fin 3 → P := ![x ^ 2, x * y, y ^ 2]
  let d10 : F₁ ⟶ F₀ :=
    ModuleCat.ofHom (DirectSum.toModule P (Fin 3) F₀ fun j ↦
      LinearMap.toSpanSingleton P F₀ (DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ j)))
  let col₂ : Fin 2 → DirectSum (Fin 3) fun _ ↦ P :=
    ![DirectSum.lof P (Fin 3) (fun _ ↦ P) 0 (-y) + DirectSum.lof P (Fin 3) (fun _ ↦ P) 1 x,
      DirectSum.lof P (Fin 3) (fun _ ↦ P) 1 (-y) + DirectSum.lof P (Fin 3) (fun _ ↦ P) 2 x]
  let d21 : F₂ ⟶ F₁ :=
    ModuleCat.ofHom (DirectSum.toModule P (Fin 2) F₁ fun j ↦
      LinearMap.toSpanSingleton P F₁ (col₂ j))
  have hd21_comp : d21 ≫ d10 = 0 := by
    apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext P; intro j; apply LinearMap.ext_ring
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_comp,
      LinearMap.zero_apply]
    change d10.hom ((DirectSum.toModule P (Fin 2) F₁ fun i ↦
      LinearMap.toSpanSingleton P F₁ (col₂ i)) (DirectSum.lof P (Fin 2) (fun _ ↦ P) j 1)) = 0
    rw [DirectSum.toModule_lof]
    change d10.hom ((1 : P) • col₂ j) = 0
    rw [one_smul]
    fin_cases j
    · change d10.hom (col₂ 0) = 0
      have hcol0 : col₂ 0 =
          DirectSum.lof P (Fin 3) (fun _ ↦ P) 0 (-y) +
            DirectSum.lof P (Fin 3) (fun _ ↦ P) 1 x := rfl
      rw [hcol0, LinearMap.map_add]
      dsimp only [d10, ModuleCat.hom_ofHom]
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof,
        LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
      change (((-y) • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 0) +
        x • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 1) :
          DirectSum PUnit (fun _ ↦ P))) = 0
      apply DFinsupp.ext; rintro ⟨⟩
      simp only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
        DirectSum.of_eq_same, DirectSum.zero_apply, smul_eq_mul, col₁, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    · change d10.hom (col₂ 1) = 0
      have hcol1 : col₂ 1 =
          DirectSum.lof P (Fin 3) (fun _ ↦ P) 1 (-y) +
            DirectSum.lof P (Fin 3) (fun _ ↦ P) 2 x := rfl
      rw [hcol1, LinearMap.map_add]
      dsimp only [d10, ModuleCat.hom_ofHom]
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof,
        LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
      change (((-y) • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 1) +
        x • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 2) :
          DirectSum PUnit (fun _ ↦ P))) = 0
      apply DFinsupp.ext; rintro ⟨⟩
      simp only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
        DirectSum.of_eq_same, DirectSum.zero_apply, smul_eq_mul, col₁, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
  let d_fn : ∀ n : ℕ, X_obj (n + 1) ⟶ X_obj n
    | 0 => d10
    | 1 => d21
    | _ + 2 => 0
  have hd_comp : ∀ n : ℕ, d_fn (n + 1) ≫ d_fn n = 0 := fun n ↦ by
    rcases n with _ | _ | m <;> simp [d_fn, hd21_comp]
  let C_cplx : ChainComplex (ModuleCat.{uk} P) ℕ := ChainComplex.of X_obj d_fn hd_comp
  have hdn (j : ℕ) : C_cplx.d (j + 1) j = d_fn j := ChainComplex.of_d X_obj d_fn j
  let ε : F₀ ⟶ M :=
    ModuleCat.ofHom ((Ideal.Quotient.mkₐ P I).toLinearMap.comp freeOneZeroIso.toLinearMap)
  have hε_comp : C_cplx.d 1 0 ≫ ε = 0 := by
    rw [hdn 0]
    apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext P; intro j; apply LinearMap.ext_ring
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_comp,
      LinearMap.zero_apply]
    dsimp only [d_fn, d10, ε, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rw [DirectSum.toModule_lof]
    change (Ideal.Quotient.mkₐ P I) (freeOneZeroIso ((1 : P) •
      DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ j))) = 0
    rw [one_smul]
    change Ideal.Quotient.mk I (col₁ j) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    fin_cases j <;> exact Ideal.subset_span (by simp [col₁])
  let π_map : C_cplx ⟶ (ChainComplex.single₀ _).obj M :=
    (ChainComplex.toSingle₀Equiv C_cplx M).symm ⟨ε, hε_comp⟩
  have hπ0 : π_map.f 0 = ε :=
    @ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _ _ _ C_cplx M ε hε_comp
  have hx_ne : x ≠ 0 := MvPolynomial.X_ne_zero (R := k) 0
  have hy_ne : y ≠ 0 := MvPolynomial.X_ne_zero (R := k) 1
  let R : ProjectiveResolution M :=
    { complex := C_cplx
      projective := fun n ↦ by
        rcases n with _ | _ | _ | m
        · exact (inferInstance : Projective F₀)
        · exact (inferInstance : Projective F₁)
        · exact (inferInstance : Projective F₂)
        · exact (inferInstance : Projective Fempty)
      π := π_map
      quasiIso := by
        refine ⟨?_⟩; rintro (_ | n)
        · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
          · refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr fun q ↦ ?_⟩
            · rw [ShortComplex.moduleCat_exact_iff]
              intro v hv
              change Ideal.Quotient.mk I (freeOneZeroIso v) = 0 at hv
              have hmem : freeOneZeroIso v ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hv
              rw [mem_ideal_span_triple] at hmem
              rcases hmem with ⟨p, q, r, hsum⟩
              refine ⟨DirectSum.lof P (Fin 3) (fun _ ↦ P) 0 p +
                  DirectSum.lof P (Fin 3) (fun _ ↦ P) 1 q +
                  DirectSum.lof P (Fin 3) (fun _ ↦ P) 2 r, ?_⟩
              change (C_cplx.d 1 0).hom _ = v
              rw [hdn 0]
              apply freeOneZeroIso.injective
              have hlhs : freeOneZeroIso (d10.hom (DirectSum.lof P (Fin 3) (fun _ ↦ P) 0 p +
                  DirectSum.lof P (Fin 3) (fun _ ↦ P) 1 q +
                  DirectSum.lof P (Fin 3) (fun _ ↦ P) 2 r)) =
                  p * x ^ 2 + q * (x * y) + r * y ^ 2 := by
                dsimp only [d10, ModuleCat.hom_ofHom]
                rw [LinearMap.map_add, LinearMap.map_add, DirectSum.toModule_lof,
                  DirectSum.toModule_lof, DirectSum.toModule_lof]
                change freeOneZeroIso (p • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 0) +
                  q • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 1) +
                  r • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 2)) = _
                rw [map_add, map_add, LinearEquiv.map_smul, LinearEquiv.map_smul,
                  LinearEquiv.map_smul]
                rfl
              rw [hlhs]
              exact hsum
            · change ∃ x₀, (π_map.f 0).hom x₀ = q
              rw [hπ0]
              obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
              refine ⟨freeOneZeroIso.symm p, ?_⟩
              change (Ideal.Quotient.mkₐ P I) (freeOneZeroIso (freeOneZeroIso.symm p)) =
                Ideal.Quotient.mk I p
              rw [freeOneZeroIso.apply_symm_apply]
              rfl
          all_goals rfl
        · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
            HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
            ShortComplex.moduleCat_exact_iff]
          intro v hv
          rcases n with (_ | _ | m)
          · change DirectSum (Fin 3) (fun _ ↦ P) at v
            have hv' : (C_cplx.d 1 0).hom v = 0 := hv
            rw [hdn 0] at hv'
            have h0 : x ^ 2 * v 0 + x * y * v 1 + y ^ 2 * v 2 = 0 := by
              have h1 := congrArg (fun z : DirectSum PUnit (fun _ ↦ P) ↦ z PUnit.unit) hv'
              have hv_sum : v = DirectSum.lof P (Fin 3) (fun _ ↦ P) 0 (v 0) +
                  DirectSum.lof P (Fin 3) (fun _ ↦ P) 1 (v 1) +
                  DirectSum.lof P (Fin 3) (fun _ ↦ P) 2 (v 2) := by
                apply DFinsupp.ext
                rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
                  simp only [DirectSum.lof_eq_of, DirectSum.add_apply, DirectSum.of_eq_same]
                · rw [DirectSum.of_eq_of_ne 1 0 _ (by decide),
                    DirectSum.of_eq_of_ne 2 0 _ (by decide), add_zero, add_zero]
                · rw [DirectSum.of_eq_of_ne 0 1 _ (by decide),
                    DirectSum.of_eq_of_ne 2 1 _ (by decide), zero_add, add_zero]
                · rw [DirectSum.of_eq_of_ne 0 2 _ (by decide),
                    DirectSum.of_eq_of_ne 1 2 _ (by decide), zero_add, zero_add]
              rw [hv_sum] at h1
              dsimp only [d_fn, d10, ModuleCat.hom_ofHom] at h1
              rw [LinearMap.map_add, LinearMap.map_add, DirectSum.toModule_lof,
                DirectSum.toModule_lof, DirectSum.toModule_lof] at h1
              change (v 0 • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 0) +
                  v 1 • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 1) +
                  v 2 • DirectSum.lof P PUnit (fun _ ↦ P) PUnit.unit (col₁ 2) :
                  DirectSum PUnit (fun _ ↦ P)) PUnit.unit = 0 at h1
              simp only [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
                DirectSum.of_eq_same, smul_eq_mul, col₁, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val] at h1
              simpa [mul_comm, mul_assoc, add_assoc] using h1
            have hr0 : ∀ m : Fin 2 →₀ ℕ, m 0 = 0 → (v 2).coeff m = 0 := by
              intro m hm0
              have hm2 : ((m + Finsupp.single (1 : Fin 2) 2) : Fin 2 →₀ ℕ) 0 = 0 := by
                rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), add_zero, hm0]
              have hcm := congrArg (fun p : P ↦ p.coeff (m + Finsupp.single (1 : Fin 2) 2)) h0
              rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_add,
                AddMonoidAlgebra.coeff_add] at hcm
              simp only [Finsupp.zero_apply, Finsupp.add_apply,
                show x ^ 2 * v 0 = x * (x * v 0) by ring,
                show x * y * v 1 = x * (y * v 1) by ring] at hcm
              have hy2v : y ^ 2 * v 2 = MvPolynomial.X 1 * (MvPolynomial.X 1 * v 2) := by
                simp only [y, sq, mul_assoc]
              have hsing : m + Finsupp.single (1 : Fin 2) 2 =
                  (m + Finsupp.single (1 : Fin 2) 1) + Finsupp.single (1 : Fin 2) 1 := by
                rw [add_assoc, ← Finsupp.single_add]
              rw [mvPoly_finTwo_coeff_X_mul_zero 0 (x * v 0) hm2,
                mvPoly_finTwo_coeff_X_mul_zero 0 (y * v 1) hm2, zero_add, zero_add,
                hy2v, hsing, MvPolynomial.coeff_X_mul', MvPolynomial.coeff_X_mul'] at hcm
              simpa [Finsupp.mem_support_iff] using hcm
            obtain ⟨g, hg⟩ := mvPoly_finTwo_X_factor 0 (v 2) hr0
            have h0' : x * v 0 + y * (v 1 + y * g) = 0 := by
              have hmul : x * (x * v 0 + y * (v 1 + y * g)) = 0 := by
                calc x * (x * v 0 + y * (v 1 + y * g))
                    = x ^ 2 * v 0 + x * y * v 1 + y ^ 2 * (x * g) := by ring
                  _ = x ^ 2 * v 0 + x * y * v 1 + y ^ 2 * v 2 := by rw [hg]
                  _ = 0 := h0
              exact (mul_eq_zero.mp hmul).resolve_left hx_ne
            have hp0 : ∀ m : Fin 2 →₀ ℕ, m 1 = 0 → (v 0).coeff m = 0 := by
              intro m hm1
              have hm01 : ((m + Finsupp.single (0 : Fin 2) 1) : Fin 2 →₀ ℕ) 1 = 0 := by
                rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide), add_zero, hm1]
              have hcm := congrArg (fun p : P ↦ p.coeff (m + Finsupp.single (0 : Fin 2) 1)) h0'
              rw [AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_add] at hcm
              simp only [Finsupp.zero_apply, Finsupp.add_apply] at hcm
              rw [mvPoly_finTwo_coeff_X_mul_zero 1 (v 1 + y * g) hm01, add_zero] at hcm
              rw [MvPolynomial.coeff_X_mul'] at hcm
              simpa [Finsupp.mem_support_iff] using hcm
            obtain ⟨f0, hf0⟩ := mvPoly_finTwo_X_factor 1 (v 0) hp0
            let f := -f0
            have hf : -y * f = v 0 := by simp only [f, neg_mul, mul_neg, neg_neg]; exact hf0
            have hq : v 1 = x * f - y * g := by
              have hy_eq : y * (v 1 - (x * f - y * g)) = 0 := by
                calc y * (v 1 - (x * f - y * g))
                    = x * (-y * f) + y * (v 1 + y * g) := by ring
                  _ = x * v 0 + y * (v 1 + y * g) := by rw [hf]
                  _ = 0 := h0'
              exact sub_eq_zero.mp ((mul_eq_zero.mp hy_eq).resolve_left hy_ne)
            refine ⟨DirectSum.lof P (Fin 2) (fun _ ↦ P) 0 f +
                DirectSum.lof P (Fin 2) (fun _ ↦ P) 1 g, ?_⟩
            change (C_cplx.d 2 1).hom _ = v
            rw [hdn 1]
            dsimp only [d_fn, d21, ModuleCat.hom_ofHom]
            rw [LinearMap.map_add, DirectSum.toModule_lof, DirectSum.toModule_lof,
              LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply]
            have ds_of_ne : ∀ (i j : Fin 3) (_ : j ≠ i) (p : P),
                DirectSum.of (fun _ ↦ P) i p j = 0 :=
              fun i j h p ↦ DirectSum.of_eq_of_ne (β := fun _ ↦ P) i j p h
            change (f • col₂ 0 + g • col₂ 1 : DirectSum (Fin 3) (fun _ ↦ P)) = v
            apply DFinsupp.ext
            rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩
            · simp only [col₂, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add,
                DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
                DirectSum.of_eq_same, ds_of_ne 1 0 (by decide), ds_of_ne 2 0 (by decide),
                smul_eq_mul, mul_zero, add_zero]
              rw [mul_neg, mul_comm f y, ← neg_mul, hf]
            · simp only [col₂, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add,
                DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
                DirectSum.of_eq_same, ds_of_ne 0 1 (by decide), ds_of_ne 2 1 (by decide),
                smul_eq_mul, mul_zero, zero_add, add_zero]
              rw [hq]; ring
            · simp only [col₂, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add,
                DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
                DirectSum.of_eq_same, ds_of_ne 0 2 (by decide), ds_of_ne 1 2 (by decide),
                smul_eq_mul, mul_zero, zero_add, add_zero]
              rw [mul_comm, hg]
          · change DirectSum (Fin 2) (fun _ ↦ P) at v
            have hv' : (C_cplx.d 2 1).hom v = 0 := hv
            rw [hdn 1] at hv'
            have hv_sum : v = DirectSum.lof P (Fin 2) (fun _ ↦ P) 0 (v 0) +
                DirectSum.lof P (Fin 2) (fun _ ↦ P) 1 (v 1) := by
              apply DFinsupp.ext
              rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩ <;>
                simp only [DirectSum.lof_eq_of, DirectSum.add_apply, DirectSum.of_eq_same]
              · rw [DirectSum.of_eq_of_ne 1 0 _ (by decide), add_zero]
              · rw [DirectSum.of_eq_of_ne 0 1 _ (by decide), zero_add]
            rw [hv_sum] at hv'
            dsimp only [d_fn, d21, ModuleCat.hom_ofHom] at hv'
            rw [LinearMap.map_add, DirectSum.toModule_lof, DirectSum.toModule_lof,
              LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply] at hv'
            have ds_of_ne : ∀ (i j : Fin 3) (_ : j ≠ i) (p : P),
                DirectSum.of (fun _ ↦ P) i p j = 0 :=
              fun i j h p ↦ DirectSum.of_eq_of_ne (β := fun _ ↦ P) i j p h
            have hv0 : v 0 = 0 := by
              have h0 := congrArg (fun z : DirectSum (Fin 3) (fun _ ↦ P) ↦ z 0) hv'
              change (v 0 • col₂ 0 + v 1 • col₂ 1 : DirectSum (Fin 3) (fun _ ↦ P)) 0 =
                (0 : DirectSum (Fin 3) (fun _ ↦ P)) 0 at h0
              simp only [col₂, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add,
                DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
                DirectSum.of_eq_same, DirectSum.zero_apply, ds_of_ne 1 0 (by decide),
                ds_of_ne 2 0 (by decide), smul_eq_mul, mul_zero, add_zero] at h0
              exact (mul_eq_zero.mp h0).resolve_right (neg_ne_zero.mpr hy_ne)
            have hv1 : v 1 = 0 := by
              have h2 := congrArg (fun z : DirectSum (Fin 3) (fun _ ↦ P) ↦ z 2) hv'
              change (v 0 • col₂ 0 + v 1 • col₂ 1 : DirectSum (Fin 3) (fun _ ↦ P)) 2 =
                (0 : DirectSum (Fin 3) (fun _ ↦ P)) 2 at h2
              simp only [col₂, Matrix.cons_val_zero, Matrix.cons_val_one, smul_add,
                DirectSum.add_apply, DirectSum.smul_apply, DirectSum.lof_eq_of,
                DirectSum.of_eq_same, DirectSum.zero_apply, ds_of_ne 0 2 (by decide),
                ds_of_ne 1 2 (by decide), smul_eq_mul, mul_zero, zero_add, add_zero] at h2
              exact (mul_eq_zero.mp h2).resolve_right hx_ne
            refine ⟨0, ?_⟩
            rw [map_zero]
            change (0 : DirectSum (Fin 2) fun _ ↦ P) = v
            apply DFinsupp.ext; intro j; fin_cases j <;> simp [hv0, hv1]
          · refine ⟨0, ?_⟩
            rw [map_zero]
            change (0 : DirectSum Empty fun _ ↦ P) = v
            ext a; exact Empty.elim a }
  have h10_zero : ∀ f : F₀ ⟶ TauCeti.mvPolyResidueModule (Fin 2) k,
      C_cplx.d 1 0 ≫ f = 0 := by
    rw [hdn 0]
    intro f
    have hcoeff : ∀ (j : Fin 3) (i : PUnit), MvPolynomial.constantCoeff
        ((d10.hom (DirectSum.lof P (Fin 3) (fun _ ↦ P) j 1)) i) = 0 := by
      intro j i
      dsimp only [d10, ModuleCat.hom_ofHom]
      rw [DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply, one_smul]
      fin_cases j <;> simp [col₁, x, y, DirectSum.lof_eq_of]
    exact (TauCeti.forall_comp_freeHomResidue_eq_zero_iff d10).mp hcoeff f
  have h21_zero : ∀ f : F₁ ⟶ TauCeti.mvPolyResidueModule (Fin 2) k,
      C_cplx.d 2 1 ≫ f = 0 := by
    rw [hdn 1]
    intro f
    have hcoeff : ∀ (j : Fin 2) (i : Fin 3), MvPolynomial.constantCoeff
        ((d21.hom (DirectSum.lof P (Fin 2) (fun _ ↦ P) j 1)) i) = 0 := by
      have hcol : ∀ (j : Fin 2) (i : Fin 3),
          MvPolynomial.constantCoeff ((col₂ j : DirectSum (Fin 3) (fun _ ↦ P)) i) = 0 := by
        rw [Fin.forall_fin_two]; simp only [forall_fin_three]
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
          simp only [col₂, Matrix.cons_val_zero, Matrix.cons_val_one, DirectSum.add_apply,
            DirectSum.lof_eq_of]
        · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne 1 0 _ (by decide), add_zero]
          simp [y]
        · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne 0 1 _ (by decide), zero_add]
          simp [x]
        · rw [DirectSum.of_eq_of_ne 0 2 _ (by decide),
            DirectSum.of_eq_of_ne 1 2 _ (by decide), add_zero, map_zero]
        · rw [DirectSum.of_eq_of_ne 1 0 _ (by decide),
            DirectSum.of_eq_of_ne 2 0 _ (by decide), add_zero, map_zero]
        · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne 2 1 _ (by decide), add_zero]
          simp [y]
        · rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne 1 2 _ (by decide), zero_add]
          simp [x]
      intro j i
      dsimp only [d21, ModuleCat.hom_ofHom]
      rw [DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply, one_smul]
      exact hcol j i
    exact (TauCeti.forall_comp_freeHomResidue_eq_zero_iff d21).mp hcoeff f
  have h32_zero : ∀ f : F₂ ⟶ TauCeti.mvPolyResidueModule (Fin 2) k,
      C_cplx.d 3 2 ≫ f = 0 := fun f ↦ by
    rw [hdn 2]; simp [d_fn]
  have hf0 : Module.finrank k (Ext.{uk} M (TauCeti.mvPolyResidueModule (Fin 2) k) 0) = 1 := by
    rw [TauCeti.finrank_ext_eq_finrank_hom_zero_of_differential_comp_eq_zero (k := k) R h10_zero]
    exact (TauCeti.finrank_freeHomResidue_eq_card (Fin 2) k PUnit).trans Fintype.card_punit
  have hf1 : Module.finrank k (Ext.{uk} M (TauCeti.mvPolyResidueModule (Fin 2) k) 1) = 3 := by
    rw [TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero (k := k) R 0
      h21_zero h10_zero]
    exact (TauCeti.finrank_freeHomResidue_eq_card (Fin 2) k (Fin 3)).trans (Fintype.card_fin 3)
  have hf2 : Module.finrank k (Ext.{uk} M (TauCeti.mvPolyResidueModule (Fin 2) k) 2) = 2 := by
    rw [TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero (k := k) R 1
      h32_zero h21_zero]
    exact (TauCeti.finrank_freeHomResidue_eq_card (Fin 2) k (Fin 2)).trans (Fintype.card_fin 2)
  have hf_ge3 : ∀ i : ℕ,
      Module.finrank k (Ext.{uk} M (TauCeti.mvPolyResidueModule (Fin 2) k) (i + 3)) = 0 := by
    intro i
    have h_hi : ∀ f : X_obj (i + 3) ⟶ TauCeti.mvPolyResidueModule (Fin 2) k,
        C_cplx.d (i + 4) (i + 3) ≫ f = 0 := fun f ↦ by
      rw [hdn (i + 3)]; simp [d_fn]
    have h_lo : ∀ g : X_obj (i + 2) ⟶ TauCeti.mvPolyResidueModule (Fin 2) k,
        C_cplx.d (i + 3) (i + 2) ≫ g = 0 := fun g ↦ by
      rw [hdn (i + 2)]; simp [d_fn]
    rw [TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero (k := k) R (i + 2)
      h_hi h_lo]
    exact (TauCeti.finrank_freeHomResidue_eq_card (Fin 2) k Empty).trans Fintype.card_empty
  exact ⟨hf0, hf1, hf2, hf_ge3⟩

private noncomputable def aperyQuotientModuleIsoMvPolyQuotient
    (k : Type uk) [Field k] {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : 2 ≤ m) (hmS : m ∈ S) {R : Type 0} (res : R → Fin (m - 1))
    (J : Ideal (MvPolynomial R k))
    (hkill : ∀ a ∈ J,
      (MvPolynomial.aeval fun r : R ↦
        Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m hmS} :
          Set (S.semigroupSubalgebra k)))
          (semigroupMonomial k (S.aperyMin m ((res r).val + 1))
            (aperyMin_mem hS (by omega) ((res r).val + 1)))) a = 0)
    (hbij : Function.Bijective (Ideal.Quotient.liftₐ J _ hkill)) :
    aperyQuotientModule k hS hm hmS res ≅ TauCeti.mvPolyQuotientModule J :=
  let φ : MvPolynomial R k →ₐ[k] aperyQuotientRing k S m hmS :=
    MvPolynomial.aeval fun r : R ↦
      Ideal.Quotient.mk (Ideal.span ({semigroupMonomial k m hmS} :
        Set (S.semigroupSubalgebra k)))
        (semigroupMonomial k (S.aperyMin m ((res r).val + 1))
          (aperyMin_mem hS (by omega) ((res r).val + 1)))
  let eAlg : (MvPolynomial R k ⧸ J) ≃ₐ[k] aperyQuotientRing k S m hmS :=
    AlgEquiv.ofBijective (Ideal.Quotient.liftₐ J φ hkill) hbij
  ({ toFun := fun ⟨z⟩ ↦ eAlg.symm z
     invFun := fun w ↦ ⟨eAlg w⟩
     left_inv := fun ⟨z⟩ ↦ congrArg ULift.up (eAlg.apply_symm_apply z)
     right_inv := fun w ↦ eAlg.symm_apply_apply w
     map_add' := fun ⟨z₁⟩ ⟨z₂⟩ ↦ map_add eAlg.symm z₁ z₂
     map_smul' := fun p ⟨z⟩ ↦ by
       change eAlg.symm (φ p * z) = Ideal.Quotient.mk J p * eAlg.symm z
       have hp : φ p = eAlg (Ideal.Quotient.mk J p) := by
         change φ p = Ideal.Quotient.liftₐ J φ hkill (Ideal.Quotient.mk J p)
         rfl
       rw [hp, map_mul, eAlg.symm_apply_apply] } :
    aperyQuotientModule k hS hm hmS res ≃ₗ[MvPolynomial R k]
      TauCeti.mvPolyQuotientModule J).toModuleIso

private lemma mvPoly_quotient_submodule_eq_top {k : Type uk} [CommRing k] {σ : Type*}
    (J : Ideal (MvPolynomial σ k)) (S : Submodule k (MvPolynomial σ k ⧸ J))
    (h1 : (1 : MvPolynomial σ k ⧸ J) ∈ S)
    (hmulX : ∀ z ∈ S, ∀ v : σ, z * Ideal.Quotient.mk J (MvPolynomial.X v) ∈ S) :
    S = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq]
    change Ideal.Quotient.mkₐ k J (algebraMap k _ c) ∈ S
    rw [AlgHom.commutes, ← mul_one (algebraMap k _ c), ← Algebra.smul_def]
    exact S.smul_mem c h1
  | add a b ha hb => exact S.add_mem ha hb
  | mul_X a v ha => exact hmulX _ ha v

private lemma mvPoly_finOne_X_sq_span (k : Type uk) [CommRing k] :
    let P := MvPolynomial (Fin 1) k
    let x : P := MvPolynomial.X 0
    let J : Ideal P := Ideal.span {x ^ 2}
    ∀ z : P ⧸ J, ∃ c : Fin 2 → k,
      z = c 0 • (1 : P ⧸ J) + c 1 • Ideal.Quotient.mk J x := by
  intro P x J z
  let b : Fin 2 → P ⧸ J := ![(1 : P ⧸ J), Ideal.Quotient.mk J x]
  have hx2 : Ideal.Quotient.mk J x * Ideal.Quotient.mk J x = 0 := by
    rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have htop : Submodule.span k (Set.range b) = ⊤ := by
    refine mvPoly_quotient_submodule_eq_top J _ (Submodule.subset_span ⟨0, rfl⟩) ?_
    intro w hw v
    have hv0 : v = 0 := by fin_cases v; rfl
    subst hv0
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    rw [Fin.sum_univ_two, add_mul, smul_mul_assoc, smul_mul_assoc]
    simp only [b, x, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, hx2, smul_zero, add_zero]
    exact Submodule.smul_mem (Submodule.span k (Set.range b)) (c 0)
      (Submodule.subset_span ⟨1, rfl⟩)
  have hz : z ∈ Submodule.span k (Set.range b) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  rcases hz with ⟨c, hcz⟩
  rw [Fin.sum_univ_two] at hcz
  exact ⟨c, hcz.symm⟩

private lemma mvPoly_finOne_X_cube_span (k : Type uk) [CommRing k] :
    let P := MvPolynomial (Fin 1) k
    let x : P := MvPolynomial.X 0
    let J : Ideal P := Ideal.span {x ^ 3}
    ∀ z : P ⧸ J, ∃ c : Fin 3 → k,
      z = c 0 • (1 : P ⧸ J) + c 1 • Ideal.Quotient.mk J x +
        c 2 • (Ideal.Quotient.mk J x) ^ 2 := by
  intro P x J z
  let b : Fin 3 → P ⧸ J := ![(1 : P ⧸ J), Ideal.Quotient.mk J x, (Ideal.Quotient.mk J x) ^ 2]
  have hx3 : (Ideal.Quotient.mk J x) ^ 2 * Ideal.Quotient.mk J x = 0 := by
    rw [← pow_succ, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have htop : Submodule.span k (Set.range b) = ⊤ := by
    refine mvPoly_quotient_submodule_eq_top J _ (Submodule.subset_span ⟨0, rfl⟩) ?_
    intro w hw v
    have hv0 : v = 0 := by fin_cases v; rfl
    subst hv0
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    rw [Fin.sum_univ_three]
    change (c 0 • (1 : P ⧸ J) + c 1 • Ideal.Quotient.mk J x +
      c 2 • (Ideal.Quotient.mk J x) ^ 2) * Ideal.Quotient.mk J x ∈ Submodule.span k (Set.range b)
    rw [add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← sq, smul_mul_assoc, hx3,
      smul_zero, add_zero]
    exact (Submodule.span k (Set.range b)).add_mem
      (Submodule.smul_mem (Submodule.span k (Set.range b)) (c 0) (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem (Submodule.span k (Set.range b)) (c 1) (Submodule.subset_span ⟨2, rfl⟩))
  have hz : z ∈ Submodule.span k (Set.range b) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  rcases hz with ⟨c, hcz⟩
  rw [Fin.sum_univ_three] at hcz
  exact ⟨c, hcz.symm⟩

private lemma mvPoly_finTwo_squareMaxIdeal_span (k : Type uk) [CommRing k] :
    let P := MvPolynomial (Fin 2) k
    let x : P := MvPolynomial.X 0
    let y : P := MvPolynomial.X 1
    let J : Ideal P := Ideal.span {x ^ 2, x * y, y ^ 2}
    ∀ z : P ⧸ J, ∃ c : Fin 3 → k,
      z = c 0 • (1 : P ⧸ J) + c 1 • Ideal.Quotient.mk J x + c 2 • Ideal.Quotient.mk J y := by
  intro P x y J z
  let b : Fin 3 → P ⧸ J := ![(1 : P ⧸ J), Ideal.Quotient.mk J x, Ideal.Quotient.mk J y]
  have hx2 : Ideal.Quotient.mk J x * Ideal.Quotient.mk J x = 0 := by
    rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hxy : Ideal.Quotient.mk J x * Ideal.Quotient.mk J y = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hyx : Ideal.Quotient.mk J y * Ideal.Quotient.mk J x = 0 := by rw [mul_comm]; exact hxy
  have hy2 : Ideal.Quotient.mk J y * Ideal.Quotient.mk J y = 0 := by
    rw [← map_mul, ← pow_two, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have htop : Submodule.span k (Set.range b) = ⊤ := by
    refine mvPoly_quotient_submodule_eq_top J _ (Submodule.subset_span ⟨0, rfl⟩) ?_
    intro w hw v
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    rcases hw with ⟨c, rfl⟩
    rw [Fin.sum_univ_three]
    fin_cases v
    · change (c 0 • (1 : P ⧸ J) + c 1 • Ideal.Quotient.mk J x +
        c 2 • Ideal.Quotient.mk J y) * Ideal.Quotient.mk J x ∈ Submodule.span k (Set.range b)
      rw [add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hx2, smul_mul_assoc, hyx,
        smul_zero, smul_zero, add_zero, add_zero]
      exact Submodule.smul_mem (Submodule.span k (Set.range b)) (c 0)
        (Submodule.subset_span ⟨1, rfl⟩)
    · change (c 0 • (1 : P ⧸ J) + c 1 • Ideal.Quotient.mk J x +
        c 2 • Ideal.Quotient.mk J y) * Ideal.Quotient.mk J y ∈ Submodule.span k (Set.range b)
      rw [add_mul, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hxy, smul_mul_assoc, hy2,
        smul_zero, smul_zero, add_zero, add_zero]
      exact Submodule.smul_mem (Submodule.span k (Set.range b)) (c 0)
        (Submodule.subset_span ⟨2, rfl⟩)
  have hz : z ∈ Submodule.span k (Set.range b) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hz
  rcases hz with ⟨c, hcz⟩
  rw [Fin.sum_univ_three] at hcz
  exact ⟨c, hcz.symm⟩

private lemma aperyMin_zero_eq_zero {S : AddSubmonoid ℕ} {m : ℕ} :
    S.aperyMin m 0 = 0 :=
  le_antisymm (S.aperyMin_le S.zero_mem (by rw [Nat.ModEq])) (Nat.zero_le _)

/-- Multiplicity-2 evaluation (`ex:kunz-cone-witnesses` (a)): every numerical semigroup `S ≤ ℕ` of
multiplicity `2` has `a(S) ∈ C_2`, `minGenResidues S 2 = Set.univ`, `e(S) = 2`,
`β₀(k[S]) = 1`, `β₁(k[S]) = 1`, and `β_{i+2}(k[S]) = 0` over every field `k`. -/
theorem multiplicityTwo_betti (k : Type uk) [Field k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hm : S.numericalMultiplicity = 2) :
    aperyVector S 2 ∈ kunzCone 2 ∧
      minGenResidues S 2 = Set.univ ∧ S.embeddingDimension = 2 ∧
      semigroupTotalBetti k S 0 = 1 ∧ semigroupTotalBetti k S 1 = 1 ∧
      ∀ i : ℕ, semigroupTotalBetti k S (i + 2) = 0 := by
  have hx : aperyVector S 2 ∈ kunzCone 2 := hm ▸ aperyVector_mem_kunzCone hS
  have hmingen := minimalGenerators_eq_insert_image_minGenResidues hS (by omega)
  rw [hm] at hmingen
  have hR_ne := hmingen.right.right
  have hR_univ : minGenResidues S 2 = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro r
    obtain ⟨r₀, hr₀⟩ := hR_ne
    have hrr₀ : r = r₀ := by fin_cases r; fin_cases r₀; rfl
    exact hrr₀ ▸ hr₀
  have he : S.embeddingDimension = 2 := by
    have hcard := embeddingDimension_eq_one_add_card_minGenResidues hS (by omega)
    rw [hm, hR_univ] at hcard
    simpa using hcard.left
  let P := MvPolynomial (Fin 1) k
  let x : P := MvPolynomial.X 0
  let R : Type 0 := Fin 1
  let res : R → Fin (2 - 1) := fun _ ↦ 0
  let hfn : Option R ≃ S.minimalGenerators :=
    Equiv.ofBijective (fun
      | none => ⟨2, by rw [hmingen.left]; exact Set.mem_insert _ _⟩
      | some _ => ⟨S.aperyMin 2 1, by
          rw [hmingen.left]; exact Set.mem_insert_of_mem _ ⟨0, by rw [hR_univ]; trivial, rfl⟩⟩)
      ⟨fun a b hab ↦ by
          have hab' := congrArg Subtype.val hab
          rcases a with _ | ⟨i, hi⟩ <;> rcases b with _ | ⟨j, hj⟩
          · rfl
          · exfalso; exact hmingen.right.left ⟨0, by rw [hR_univ]; trivial, hab'.symm⟩
          · exfalso; exact hmingen.right.left ⟨0, by rw [hR_univ]; trivial, hab'⟩
          · congr 1; apply Fin.ext; omega,
        fun ⟨g, hg⟩ ↦ by
          rw [hmingen.left] at hg
          rcases Set.mem_insert_iff.mp hg with rfl | ⟨r, _, rfl⟩
          · exact ⟨none, rfl⟩
          · refine ⟨some 0, Subtype.ext ?_⟩
            change S.aperyMin 2 1 = S.aperyMin 2 (r.val + 1)
            rw [show r.val = 0 from by omega]⟩
  have hm2 : (2 : ℕ) ∈ S := hm ▸ S.numericalMultiplicity_mem hS
  let I₂ : Ideal (S.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k 2 hm2}
  let y₁ : aperyQuotientRing k S 2 hm2 :=
    Ideal.Quotient.mk I₂ (semigroupMonomial k (S.aperyMin 2 1) (aperyMin_mem hS (by omega) 1))
  have hy1_sq : y₁ ^ 2 = 0 := by
    change Ideal.Quotient.mk I₂ ((semigroupMonomial k (S.aperyMin 2 1) _) ^ 2) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_ideal_span_semigroupMonomial_iff k hm2]
    intro n hn
    rw [SubmonoidClass.coe_pow, coe_semigroupMonomial, ← pow_mul, Polynomial.mem_support_iff,
      Polynomial.coeff_X_pow] at hn
    split_ifs at hn with hne
    · subst hne
      have ha1_gt : 2 < S.aperyMin 2 1 := by
        simpa [hm] using numericalMultiplicity_lt_aperyMin hS (by omega) (by omega) (by omega)
      have hmul2 : ∀ q : ℕ, 2 * q ∈ S := fun q ↦ by
        induction q with
        | zero => exact S.zero_mem
        | succ q ih => simpa [Nat.mul_succ] using add_mem ih hm2
      refine ⟨2 * (S.aperyMin 2 1 - 1), hmul2 (S.aperyMin 2 1 - 1), by omega⟩
    · exact False.elim (hn rfl)
  let J_sq : Ideal P := Ideal.span {x ^ 2}
  let φ_ap : P →ₐ[k] aperyQuotientRing k S 2 hm2 := MvPolynomial.aeval fun _ ↦ y₁
  have hkill : ∀ a ∈ J_sq, φ_ap a = 0 := fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    rw [map_mul, map_pow, MvPolynomial.aeval_X, hy1_sq, zero_mul]
  let φ_bar : (P ⧸ J_sq) →ₐ[k] aperyQuotientRing k S 2 hm2 := Ideal.Quotient.liftₐ J_sq φ_ap hkill
  have hφ_eval : ∀ c : Fin 2 → k,
      φ_bar (c 0 • (1 : P ⧸ J_sq) + c 1 • Ideal.Quotient.mk J_sq x) =
        ∑ r : Fin 2, c r • Ideal.Quotient.mk I₂
          (semigroupMonomial k (S.aperyMin 2 r.val) (aperyMin_mem hS (by omega) r.val)) := by
    intro c
    rw [map_add, map_smul, map_smul, map_one]
    have hq1 : φ_bar (Ideal.Quotient.mk J_sq x) = y₁ := by
      change φ_ap x = y₁; exact MvPolynomial.aeval_X _ 0
    have hy0 : Ideal.Quotient.mk I₂
        (semigroupMonomial k (S.aperyMin 2 0) (aperyMin_mem hS (by omega) 0)) = 1 := by
      have h1 : semigroupMonomial k (S.aperyMin 2 0) (aperyMin_mem hS (by omega) 0) = 1 :=
        Subtype.ext (by rw [coe_semigroupMonomial, aperyMin_zero_eq_zero, pow_zero]; rfl)
      rw [h1, map_one]
    rw [hq1, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [hy0]
  have hbij : Function.Bijective φ_bar := by
    refine ⟨(injective_iff_map_eq_zero φ_bar).mpr fun z hz ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := mvPoly_finOne_X_sq_span k z
      rw [hφ_eval, sum_smul_mk_aperyMin_eq_zero_iff k hS hm2 (by omega)] at hz
      simp [hz 0, hz 1]
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hap := aperyQuotient_mk_eq_sum k hS hm2 (by omega) f
      change Ideal.Quotient.mk I₂ f = _ at hap
      rw [hap]
      let c : Fin 2 → k := fun r ↦ (f : k[X]).coeff (S.aperyMin 2 r.val)
      exact ⟨c 0 • 1 + c 1 • Ideal.Quotient.mk J_sq x, hφ_eval c⟩
  have hiso := aperyQuotientModuleIsoMvPolyQuotient k hS (by omega) hm2 res J_sq hkill hbij
  have hbetti : ∀ i : ℕ, semigroupTotalBetti k S i =
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule J_sq) i := fun i ↦ by
    rw [← mvPolyTotalBetti_toricIdeal_eq_semigroupTotalBetti k S hfn i,
      mvPolyTotalBetti_quotient_mod_var (toricIdeal k S hfn)
        (isSMulRegular_X_none_quotientToricIdeal k S hfn) i,
      TauCeti.mvPolyTotalBetti_of_iso (mvPolyQuotientModVarIsoAperyQuotient k hS (by omega) hm2
        res hfn rfl (fun r ↦ by fin_cases r; rfl)) i]
    exact TauCeti.mvPolyTotalBetti_of_iso hiso i
  obtain ⟨h0, h1, h2⟩ := mvPolyTotalBetti_finOne_X_pow k 2 (by omega)
  exact ⟨hx, hR_univ, he, hbetti 0 ▸ h0, hbetti 1 ▸ h1, fun i ↦ (hbetti (i + 2)).trans (h2 i)⟩

private lemma mem_closure_three_seven_eight_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 7, 8} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ 6 ≤ n := by
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy => omega
  · rintro (rfl | rfl | hn)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (Or.inl rfl)
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases le_or_gt k 8 with hk8 | hk8
        · interval_cases k
          · simpa using add_mem (AddSubmonoid.subset_closure (Set.mem_insert (3 : ℕ) _))
              (AddSubmonoid.subset_closure (Set.mem_insert (3 : ℕ) _))
          · exact AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))
          · exact AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))
        · have hmem := add_mem (ih (k - 3) (by omega) (by omega))
            (AddSubmonoid.subset_closure (Or.inl rfl))
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ k)] using hmem

private lemma isNumericalSemigroup_closure_three_seven_eight :
    (AddSubmonoid.closure ({3, 7, 8} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨6, fun _ hn ↦ (mem_closure_three_seven_eight_iff _).mpr (Or.inr (Or.inr hn))⟩

private lemma mem_closure_three_four_iff (n : ℕ) :
    n ∈ AddSubmonoid.closure ({3, 4} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n := by
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add x y _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact AddSubmonoid.subset_closure (Or.inl rfl)
    · exact AddSubmonoid.subset_closure (Or.inr rfl)
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases le_or_gt k 8 with hk8 | hk8
        · interval_cases k
          · simpa using add_mem (AddSubmonoid.subset_closure (Set.mem_insert (3 : ℕ) _))
              (AddSubmonoid.subset_closure (Set.mem_insert (3 : ℕ) _))
          · simpa using add_mem (AddSubmonoid.subset_closure (Set.mem_insert (3 : ℕ) _))
              (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton (4 : ℕ))))
          · simpa using add_mem
              (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton (4 : ℕ))))
              (AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton (4 : ℕ))))
        · have hmem := add_mem (ih (k - 3) (by omega) (by omega))
            (AddSubmonoid.subset_closure (Or.inl rfl))
          simpa [Nat.sub_add_cancel (by omega : 3 ≤ k)] using hmem

private lemma numericalMultiplicity_eq_three_of_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (h3 : 3 ∈ S) (h1 : 1 ∉ S) (h2 : 2 ∉ S) :
    S.numericalMultiplicity = 3 := by
  have hm_mem := S.numericalMultiplicity_mem hS
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hm_le : S.numericalMultiplicity ≤ 3 := S.numericalMultiplicity_le h3 (by decide)
  interval_cases h : S.numericalMultiplicity
  · exfalso; exact h1 (h ▸ hm_mem)
  · exfalso; exact h2 (h ▸ hm_mem)
  · rfl

private lemma aperyMin_eq_of_mem_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m r w : ℕ} (hm : 0 < m) (hw : w ∈ S) (hmod : w ≡ r [MOD m])
    (hle : ∀ s ∈ S, s ≡ r [MOD m] → w ≤ s) :
    S.aperyMin m r = w :=
  (aperyMin_eq_iff hS hm r w).mpr ⟨⟨hw, hmod⟩, fun s hs ↦ hle s hs.1 hs.2⟩

/-- Interior multiplicity-3 witnesses (`ex:kunz-cone-witnesses` (b)): `S₁ = ⟨3, 4, 5⟩` and
`S₂ = ⟨3, 7, 8⟩` both have multiplicity `3`, lie in the relative interior of the same (full) face
of `C_3`, have `minGenResidues S_u 3 = Set.univ`, `e(S_u) = 3`, and over every field `k` satisfy
`β₀ = 1`, `β₁ = 3`, `β₂ = 2`, and `β_{i+3} = 0`. -/
theorem multiplicityThree_interior_betti (k : Type uk) [Field k] :
    let S₁ := AddSubmonoid.closure ({3, 4, 5} : Set ℕ)
    let S₂ := AddSubmonoid.closure ({3, 7, 8} : Set ℕ)
    S₁.IsNumericalSemigroup ∧ S₂.IsNumericalSemigroup ∧
      S₁.numericalMultiplicity = 3 ∧ S₂.numericalMultiplicity = 3 ∧
      (∃ F : Set (Fin 2 → ℝ), Convex.IsFace (kunzCone 3) F ∧
        aperyVector S₁ 3 ∈ intrinsicInterior ℝ F ∧
        aperyVector S₂ 3 ∈ intrinsicInterior ℝ F) ∧
      minGenResidues S₁ 3 = Set.univ ∧ minGenResidues S₂ 3 = Set.univ ∧
      S₁.embeddingDimension = 3 ∧ S₂.embeddingDimension = 3 ∧
      semigroupTotalBetti k S₁ 0 = 1 ∧ semigroupTotalBetti k S₁ 1 = 3 ∧
      semigroupTotalBetti k S₁ 2 = 2 ∧ (∀ i : ℕ, semigroupTotalBetti k S₁ (i + 3) = 0) ∧
      (∀ i : ℕ, semigroupTotalBetti k S₂ i = semigroupTotalBetti k S₁ i) := by
  let S₁ := AddSubmonoid.closure ({3, 4, 5} : Set ℕ)
  let S₂ := AddSubmonoid.closure ({3, 7, 8} : Set ℕ)
  have hS₁ : S₁.IsNumericalSemigroup := isNumericalSemigroup_closure_three_four_five
  have hS₂ : S₂.IsNumericalSemigroup := isNumericalSemigroup_closure_three_seven_eight
  have hm₁ : S₁.numericalMultiplicity = 3 :=
    numericalMultiplicity_eq_three_of_iff hS₁ (AddSubmonoid.subset_closure (Or.inl rfl))
      (by rw [mem_closure_three_four_five_iff]; omega)
      (by rw [mem_closure_three_four_five_iff]; omega)
  have hm₂ : S₂.numericalMultiplicity = 3 :=
    numericalMultiplicity_eq_three_of_iff hS₂ (AddSubmonoid.subset_closure (Or.inl rfl))
      (by rw [mem_closure_three_seven_eight_iff]; omega)
      (by rw [mem_closure_three_seven_eight_iff]; omega)
  have ha1_1 : S₁.aperyMin 3 1 = 4 := aperyMin_eq_of_mem_le hS₁ (by omega)
    (AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))) (by decide) fun s hs hmod ↦ by
      rw [mem_closure_three_four_five_iff] at hs; change s % 3 = 1 % 3 at hmod; omega
  have ha1_2 : S₁.aperyMin 3 2 = 5 := aperyMin_eq_of_mem_le hS₁ (by omega)
    (AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))) (by decide) fun s hs hmod ↦ by
      rw [mem_closure_three_four_five_iff] at hs; change s % 3 = 2 % 3 at hmod; omega
  have ha2_1 : S₂.aperyMin 3 1 = 7 := aperyMin_eq_of_mem_le hS₂ (by omega)
    (AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))) (by decide) fun s hs hmod ↦ by
      rw [mem_closure_three_seven_eight_iff] at hs; change s % 3 = 1 % 3 at hmod; omega
  have ha2_2 : S₂.aperyMin 3 2 = 8 := aperyMin_eq_of_mem_le hS₂ (by omega)
    (AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))) (by decide) fun s hs hmod ↦ by
      rw [mem_closure_three_seven_eight_iff] at hs; change s % 3 = 2 % 3 at hmod; omega
  have hZ1 : activeConstraintSet (kunzFunctional 3) (aperyVector S₁ 3) = ∅ := by
    have hact := activeConstraintSet_aperyVector hS₁ (hm₁ ▸ (by omega : 2 ≤ 3))
    rw [hm₁] at hact
    rw [hact]
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, hij, rfl, heq⟩
    fin_cases i <;> fin_cases j <;> simp [ha1_1, ha1_2] at heq hij
  have hZ2 : activeConstraintSet (kunzFunctional 3) (aperyVector S₂ 3) = ∅ := by
    have hact := activeConstraintSet_aperyVector hS₂ (hm₂ ▸ (by omega : 2 ≤ 3))
    rw [hm₂] at hact
    rw [hact]
    ext α; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, j, hij, rfl, heq⟩
    fin_cases i <;> fin_cases j <;> simp [ha2_1, ha2_2] at heq hij
  have hface : ∃ F : Set (Fin 2 → ℝ), Convex.IsFace (kunzCone 3) F ∧
      aperyVector S₁ 3 ∈ intrinsicInterior ℝ F ∧
      aperyVector S₂ 3 ∈ intrinsicInterior ℝ F := by
    have hmem1 := aperyVector_mem_kunzCone hS₁
    have hmem2 := aperyVector_mem_kunzCone hS₂
    rw [hm₁] at hmem1
    rw [hm₂] at hmem2
    exact (exists_isFace_mem_intrinsicInterior_iff_activeConstraintSet_eq hmem1 hmem2).mpr
      (hZ1.trans hZ2.symm)
  have hR1 : minGenResidues S₁ 3 = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro r i j hij
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [ha1_1, ha1_2] at hij ⊢
  have hR_emb := minGenResidues_eq_of_activeConstraintSet_eq hS₁ hS₂ (by omega) hm₁ hm₂
    (hZ1.trans hZ2.symm)
  have hR2 : minGenResidues S₂ 3 = Set.univ := hR_emb.left.symm.trans hR1
  have he1 : S₁.embeddingDimension = 3 := by
    have hc := embeddingDimension_eq_one_add_card_minGenResidues hS₁ (by omega)
    rw [hm₁, hR1] at hc
    simpa using hc.left
  have h_inv := embeddingDimension_and_totalBetti_eq_of_same_kunzCone_face hS₁ hS₂ (by omega)
    hm₁ hm₂ hface
  have he2 : S₂.embeddingDimension = 3 := h_inv.left.symm.trans he1
  have hm1_3 : (3 : ℕ) ∈ S₁ := hm₁ ▸ S₁.numericalMultiplicity_mem hS₁
  have hmingen1 := minimalGenerators_eq_insert_image_minGenResidues hS₁ (by omega)
  rw [hm₁, hR1] at hmingen1
  let R : Type 0 := Fin 2
  let res : R → Fin (3 - 1) := id
  let hfn1 : Option R ≃ S₁.minimalGenerators :=
    Equiv.ofBijective (fun
      | none => ⟨3, by rw [hmingen1.left]; exact Set.mem_insert _ _⟩
      | some r => ⟨S₁.aperyMin 3 (r.val + 1), by
          rw [hmingen1.left]; exact Set.mem_insert_of_mem _ ⟨r, trivial, rfl⟩⟩)
      ⟨fun a b hab ↦ by
          have hab' := congrArg Subtype.val hab
          rcases a with _ | i <;> rcases b with _ | j
          · rfl
          · exfalso; exact hmingen1.right.left ⟨j, trivial, hab'.symm⟩
          · exfalso; exact hmingen1.right.left ⟨i, trivial, hab'⟩
          · congr 1; apply Fin.ext
            have := injOn_aperyMin_range hS₁ (by omega : 0 < 3)
              (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) hab'
            omega,
        fun ⟨g, hg⟩ ↦ by
          rw [hmingen1.left] at hg
          rcases Set.mem_insert_iff.mp hg with rfl | ⟨r, _, rfl⟩
          · exact ⟨none, rfl⟩
          · exact ⟨some r, rfl⟩⟩
  let Pbar := MvPolynomial (Fin 2) k
  let x : Pbar := MvPolynomial.X 0
  let y : Pbar := MvPolynomial.X 1
  let I3 : Ideal (S₁.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k 3 hm1_3}
  let y₁ : aperyQuotientRing k S₁ 3 hm1_3 :=
    Ideal.Quotient.mk I3 (semigroupMonomial k (S₁.aperyMin 3 1) (aperyMin_mem hS₁ (by omega) 1))
  let y₂ : aperyQuotientRing k S₁ 3 hm1_3 :=
    Ideal.Quotient.mk I3 (semigroupMonomial k (S₁.aperyMin 3 2) (aperyMin_mem hS₁ (by omega) 2))
  have hprod_zero : ∀ a b : ℕ, 6 ≤ a + b → ∀ (ha : a ∈ S₁) (hb : b ∈ S₁),
      Ideal.Quotient.mk I3 (semigroupMonomial k a ha) *
        Ideal.Quotient.mk I3 (semigroupMonomial k b hb) = 0 := fun a b hsum ha hb ↦ by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, mem_ideal_span_semigroupMonomial_iff k hm1_3]
    intro n hn
    rw [MulMemClass.coe_mul, coe_semigroupMonomial, coe_semigroupMonomial, ← pow_add,
      Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hn
    split_ifs at hn with hne
    · subst hne
      refine ⟨a + b - 3, (mem_closure_three_four_five_iff _).mpr (Or.inr (by omega)), by omega⟩
    · exact False.elim (hn rfl)
  have hy1_sq : y₁ ^ 2 = 0 := by
    rw [sq]
    exact hprod_zero (S₁.aperyMin 3 1) (S₁.aperyMin 3 1) (by rw [ha1_1]; omega)
      (aperyMin_mem hS₁ (by omega) 1) (aperyMin_mem hS₁ (by omega) 1)
  have hy12 : y₁ * y₂ = 0 :=
    hprod_zero (S₁.aperyMin 3 1) (S₁.aperyMin 3 2) (by rw [ha1_1, ha1_2]; omega)
      (aperyMin_mem hS₁ (by omega) 1) (aperyMin_mem hS₁ (by omega) 2)
  have hy2_sq : y₂ ^ 2 = 0 := by
    rw [sq]
    exact hprod_zero (S₁.aperyMin 3 2) (S₁.aperyMin 3 2) (by rw [ha1_2]; omega)
      (aperyMin_mem hS₁ (by omega) 2) (aperyMin_mem hS₁ (by omega) 2)
  let J_sq : Ideal Pbar := Ideal.span {x ^ 2, x * y, y ^ 2}
  let φ_ap : Pbar →ₐ[k] aperyQuotientRing k S₁ 3 hm1_3 :=
    MvPolynomial.aeval fun r : Fin 2 ↦
      Ideal.Quotient.mk I3 (semigroupMonomial k (S₁.aperyMin 3 (r.val + 1))
        (aperyMin_mem hS₁ (by omega) (r.val + 1)))
  have hkill : ∀ a ∈ J_sq, φ_ap a = 0 := fun a ha ↦ by
    rw [mem_ideal_span_triple] at ha
    rcases ha with ⟨p, q, r, rfl⟩
    have hqx : φ_ap x = y₁ := MvPolynomial.aeval_X _ 0
    have hqy : φ_ap y = y₂ := MvPolynomial.aeval_X _ 1
    simp only [map_add, map_mul, map_pow, hqx, hqy, hy1_sq, hy12, hy2_sq, mul_zero, add_zero]
  let φ_bar : (Pbar ⧸ J_sq) →ₐ[k] aperyQuotientRing k S₁ 3 hm1_3 :=
    Ideal.Quotient.liftₐ J_sq φ_ap hkill
  have hφ_eval : ∀ c : Fin 3 → k,
      φ_bar (c 0 • (1 : Pbar ⧸ J_sq) + c 1 • Ideal.Quotient.mk J_sq x +
          c 2 • Ideal.Quotient.mk J_sq y) =
        ∑ r : Fin 3, c r • Ideal.Quotient.mk I3
          (semigroupMonomial k (S₁.aperyMin 3 r.val)
            (aperyMin_mem hS₁ (by omega) r.val)) := by
    intro c
    simp only [map_add, map_smul, map_one]
    have hqx : φ_bar (Ideal.Quotient.mk J_sq x) = y₁ := by
      change φ_ap x = y₁; exact MvPolynomial.aeval_X _ 0
    have hqy : φ_bar (Ideal.Quotient.mk J_sq y) = y₂ := by
      change φ_ap y = y₂; exact MvPolynomial.aeval_X _ 1
    have hy0 : Ideal.Quotient.mk I3
        (semigroupMonomial k (S₁.aperyMin 3 0) (aperyMin_mem hS₁ (by omega) 0)) = 1 := by
      have h1 : semigroupMonomial k (S₁.aperyMin 3 0) (aperyMin_mem hS₁ (by omega) 0) = 1 :=
        Subtype.ext (by rw [coe_semigroupMonomial, aperyMin_zero_eq_zero, pow_zero]; rfl)
      rw [h1, map_one]
    rw [hqx, hqy, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hy0]
  have hbij : Function.Bijective φ_bar := by
    refine ⟨(injective_iff_map_eq_zero φ_bar).mpr fun z hz ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := mvPoly_finTwo_squareMaxIdeal_span k z
      rw [hφ_eval, sum_smul_mk_aperyMin_eq_zero_iff k hS₁ hm1_3 (by omega)] at hz
      simp [hz 0, hz 1, hz 2]
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hap := aperyQuotient_mk_eq_sum k hS₁ hm1_3 (by omega) f
      change Ideal.Quotient.mk I3 f = _ at hap
      rw [hap]
      let c : Fin 3 → k := fun r ↦ (f : k[X]).coeff (S₁.aperyMin 3 r.val)
      exact ⟨c 0 • 1 + c 1 • Ideal.Quotient.mk J_sq x + c 2 • Ideal.Quotient.mk J_sq y, hφ_eval c⟩
  have hiso := aperyQuotientModuleIsoMvPolyQuotient k hS₁ (by omega) hm1_3 res J_sq hkill hbij
  have hbetti : ∀ i : ℕ, semigroupTotalBetti k S₁ i =
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule J_sq) i := fun i ↦ by
    rw [← mvPolyTotalBetti_toricIdeal_eq_semigroupTotalBetti k S₁ hfn1 i,
      mvPolyTotalBetti_quotient_mod_var (toricIdeal k S₁ hfn1)
        (isSMulRegular_X_none_quotientToricIdeal k S₁ hfn1) i,
      TauCeti.mvPolyTotalBetti_of_iso (mvPolyQuotientModVarIsoAperyQuotient k hS₁ (by omega) hm1_3
        res hfn1 rfl (fun r ↦ by fin_cases r <;> rfl)) i]
    exact TauCeti.mvPolyTotalBetti_of_iso hiso i
  obtain ⟨h0, h1, h2, h3⟩ := mvPolyTotalBetti_finTwo_squareMaxIdeal k
  exact ⟨hS₁, hS₂, hm₁, hm₂, hface, hR1, hR2, he1, he2,
    hbetti 0 ▸ h0, hbetti 1 ▸ h1, hbetti 2 ▸ h2,
    fun i ↦ (hbetti (i + 3)).trans (h3 i), fun i ↦ (h_inv.right k i).symm⟩

/-- Boundary multiplicity-3 witness (`ex:kunz-cone-witnesses` (c)): `S₃ = ⟨3, 4⟩` has
multiplicity `3`, lies on the active Kunz triangle face `a_1 + a_1 = a_2`, has
`minGenResidues S₃ 3 = {0}`, `e(S₃) = 2`, Apéry quotient `k[x] / (x^3)`, and over every field
`k` satisfies `β₀ = 1`, `β₁ = 1`, and `β_{i+2} = 0`. -/
theorem multiplicityThree_boundary_betti (k : Type uk) [Field k] :
    let S₃ := AddSubmonoid.closure ({3, 4} : Set ℕ)
    S₃.IsNumericalSemigroup ∧ S₃.numericalMultiplicity = 3 ∧
      KunzConstraintIndex.triangle ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) ∈
        activeConstraintSet (kunzFunctional 3) (aperyVector S₃ 3) ∧
      minGenResidues S₃ 3 = {(0 : Fin 2)} ∧ S₃.embeddingDimension = 2 ∧
      semigroupTotalBetti k S₃ 0 = 1 ∧ semigroupTotalBetti k S₃ 1 = 1 ∧
      ∀ i : ℕ, semigroupTotalBetti k S₃ (i + 2) = 0 := by
  let S₃ := AddSubmonoid.closure ({3, 4} : Set ℕ)
  have hS₃ : S₃.IsNumericalSemigroup := (isNumericalSemigroup_closure_pair_iff 3 4).mpr (by decide)
  have hm₃ : S₃.numericalMultiplicity = 3 :=
    numericalMultiplicity_eq_three_of_iff hS₃ (AddSubmonoid.subset_closure (Or.inl rfl))
      (by rw [mem_closure_three_four_iff]; omega)
      (by rw [mem_closure_three_four_iff]; omega)
  have ha1 : S₃.aperyMin 3 1 = 4 := aperyMin_eq_of_mem_le hS₃ (by omega)
    (AddSubmonoid.subset_closure (Or.inr rfl)) (by decide) fun s hs hmod ↦ by
      rw [mem_closure_three_four_iff] at hs; change s % 3 = 1 % 3 at hmod; omega
  have ha2 : S₃.aperyMin 3 2 = 8 := aperyMin_eq_of_mem_le hS₃ (by omega)
    ((mem_closure_three_four_iff 8).mpr (by omega)) (by decide) fun s hs hmod ↦ by
      rw [mem_closure_three_four_iff] at hs; change s % 3 = 2 % 3 at hmod; omega
  have hact : KunzConstraintIndex.triangle ⟨0, by decide⟩ ⟨0, by decide⟩ (by decide) ∈
      activeConstraintSet (kunzFunctional 3) (aperyVector S₃ 3) := by
    rw [mem_activeConstraintSet_iff, kunzFunctional_triangle]
    simp only [aperyVector_apply]
    rw [show ((0 : ℕ) + 1 + (0 + 1)) % 3 - 1 = 1 from by decide, ha1, ha2]
    norm_num
  have hR : minGenResidues S₃ 3 = {(0 : Fin 2)} := by
    ext r
    simp only [mem_minGenResidues_iff, Set.mem_singleton_iff]
    fin_cases r
    · refine ⟨fun _ ↦ rfl, fun _ i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp [ha1, ha2] at hij ⊢
    · refine ⟨fun h ↦ False.elim ?_, fun h ↦ by cases h⟩
      have hbad := h 0 0 (by decide)
      simp [ha1, ha2] at hbad
  have he : S₃.embeddingDimension = 2 := by
    have hc := embeddingDimension_eq_one_add_card_minGenResidues hS₃ (by omega)
    rw [hm₃, hR, Set.ncard_singleton] at hc
    exact hc.left
  have hm3 : (3 : ℕ) ∈ S₃ := hm₃ ▸ S₃.numericalMultiplicity_mem hS₃
  have hmingen := minimalGenerators_eq_insert_image_minGenResidues hS₃ (by omega)
  rw [hm₃, hR] at hmingen
  let R : Type 0 := Fin 1
  let res : R → Fin (3 - 1) := fun _ ↦ 0
  let hfn : Option R ≃ S₃.minimalGenerators :=
    Equiv.ofBijective (fun
      | none => ⟨3, by rw [hmingen.left]; exact Set.mem_insert _ _⟩
      | some _ => ⟨S₃.aperyMin 3 1, by
          rw [hmingen.left]; exact Set.mem_insert_of_mem _ ⟨0, Set.mem_singleton 0, rfl⟩⟩)
      ⟨fun a b hab ↦ by
          have hab' := congrArg Subtype.val hab
          rcases a with _ | i <;> rcases b with _ | j
          · rfl
          · exfalso; exact hmingen.right.left ⟨0, Set.mem_singleton 0, hab'.symm⟩
          · exfalso; exact hmingen.right.left ⟨0, Set.mem_singleton 0, hab'⟩
          · congr 1; apply Fin.ext; omega,
        fun ⟨g, hg⟩ ↦ by
          rw [hmingen.left] at hg
          rcases Set.mem_insert_iff.mp hg with rfl | ⟨r, hr, rfl⟩
          · exact ⟨none, rfl⟩
          · exact ⟨some 0, Subtype.ext (by
              change S₃.aperyMin 3 1 = S₃.aperyMin 3 (r.val + 1)
              rw [congrArg Fin.val (Set.mem_singleton_iff.mp hr), Fin.val_zero])⟩⟩
  let P := MvPolynomial (Fin 1) k
  let x : P := MvPolynomial.X 0
  let I3 : Ideal (S₃.semigroupSubalgebra k) := Ideal.span {semigroupMonomial k 3 hm3}
  let y₁ : aperyQuotientRing k S₃ 3 hm3 :=
    Ideal.Quotient.mk I3 (semigroupMonomial k (S₃.aperyMin 3 1) (aperyMin_mem hS₃ (by omega) 1))
  have hy1_sq : y₁ ^ 2 =
      Ideal.Quotient.mk I3
        (semigroupMonomial k (S₃.aperyMin 3 2) (aperyMin_mem hS₃ (by omega) 2)) := by
    rw [sq]; change Ideal.Quotient.mk I3 _ * Ideal.Quotient.mk I3 _ = Ideal.Quotient.mk I3 _
    rw [← map_mul]; congr 1; apply Subtype.ext
    simp only [MulMemClass.coe_mul, coe_semigroupMonomial, ← pow_add, ha1, ha2]
  have hy1_cube : y₁ ^ 3 = 0 := by
    change Ideal.Quotient.mk I3 ((semigroupMonomial k (S₃.aperyMin 3 1) _) ^ 3) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_ideal_span_semigroupMonomial_iff k hm3]
    intro n hn
    rw [SubmonoidClass.coe_pow, coe_semigroupMonomial, ← pow_mul, Polynomial.mem_support_iff,
      Polynomial.coeff_X_pow] at hn
    split_ifs at hn with hne
    · subst hne
      rw [ha1]
      exact ⟨9, (mem_closure_three_four_iff 9).mpr (by omega), rfl⟩
    · exact False.elim (hn rfl)
  let J_cube : Ideal P := Ideal.span {x ^ 3}
  let φ_ap : P →ₐ[k] aperyQuotientRing k S₃ 3 hm3 := MvPolynomial.aeval fun _ ↦ y₁
  have hkill : ∀ a ∈ J_cube, φ_ap a = 0 := fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨q, rfl⟩
    rw [map_mul, map_pow, MvPolynomial.aeval_X, hy1_cube, zero_mul]
  let φ_bar : (P ⧸ J_cube) →ₐ[k] aperyQuotientRing k S₃ 3 hm3 :=
    Ideal.Quotient.liftₐ J_cube φ_ap hkill
  have hφ_eval : ∀ c : Fin 3 → k,
      φ_bar (c 0 • (1 : P ⧸ J_cube) + c 1 • Ideal.Quotient.mk J_cube x +
          c 2 • (Ideal.Quotient.mk J_cube x) ^ 2) =
        ∑ r : Fin 3, c r • Ideal.Quotient.mk I3
          (semigroupMonomial k (S₃.aperyMin 3 r.val)
            (aperyMin_mem hS₃ (by omega) r.val)) := by
    intro c
    simp only [map_add, map_smul, map_one, map_pow]
    have hq1 : φ_bar (Ideal.Quotient.mk J_cube x) = y₁ := by
      change φ_ap x = y₁; exact MvPolynomial.aeval_X _ 0
    have hy0 : Ideal.Quotient.mk I3
        (semigroupMonomial k (S₃.aperyMin 3 0) (aperyMin_mem hS₃ (by omega) 0)) = 1 := by
      have h1 : semigroupMonomial k (S₃.aperyMin 3 0) (aperyMin_mem hS₃ (by omega) 0) = 1 :=
        Subtype.ext (by rw [coe_semigroupMonomial, aperyMin_zero_eq_zero, pow_zero]; rfl)
      rw [h1, map_one]
    rw [hq1, hy1_sq, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hy0]
  have hbij : Function.Bijective φ_bar := by
    refine ⟨(injective_iff_map_eq_zero φ_bar).mpr fun z hz ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := mvPoly_finOne_X_cube_span k z
      rw [hφ_eval, sum_smul_mk_aperyMin_eq_zero_iff k hS₃ hm3 (by omega)] at hz
      simp [hz 0, hz 1, hz 2]
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
      have hap := aperyQuotient_mk_eq_sum k hS₃ hm3 (by omega) f
      change Ideal.Quotient.mk I3 f = _ at hap
      rw [hap]
      let c : Fin 3 → k := fun r ↦ (f : k[X]).coeff (S₃.aperyMin 3 r.val)
      exact ⟨c 0 • 1 + c 1 • Ideal.Quotient.mk J_cube x + c 2 • (Ideal.Quotient.mk J_cube x) ^ 2,
        hφ_eval c⟩
  have hiso := aperyQuotientModuleIsoMvPolyQuotient k hS₃ (by omega) hm3 res J_cube hkill hbij
  have hbetti : ∀ i : ℕ, semigroupTotalBetti k S₃ i =
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule J_cube) i := fun i ↦ by
    rw [← mvPolyTotalBetti_toricIdeal_eq_semigroupTotalBetti k S₃ hfn i,
      mvPolyTotalBetti_quotient_mod_var (toricIdeal k S₃ hfn)
        (isSMulRegular_X_none_quotientToricIdeal k S₃ hfn) i,
      TauCeti.mvPolyTotalBetti_of_iso (mvPolyQuotientModVarIsoAperyQuotient k hS₃ (by omega) hm3
        res hfn rfl (fun r ↦ by fin_cases r; rfl)) i]
    exact TauCeti.mvPolyTotalBetti_of_iso hiso i
  obtain ⟨h0, h1, h2⟩ := mvPolyTotalBetti_finOne_X_pow k 3 (by omega)
  exact ⟨hS₃, hm₃, hact, hR, he, hbetti 0 ▸ h0, hbetti 1 ▸ h1,
    fun i ↦ (hbetti (i + 2)).trans (h2 i)⟩

end KunzConeExamples

end PaperLib.NumericalSemigroup
