/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.Chromatic
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Combinatorics.Enumerative.DyckWord

import PaperLib.Combinatorics.SymmetricFunction.Jack.ThomaBase

/-!
# Symmetric Function Plethysm Scaling, Graph Operations, and Dyck Path Conjectures

This module develops foundational operations on `TauCeti.SymmetricFunction R` and chromatic
quasisymmetric functions of natural unit-interval graphs under standard Lean axioms:

1. **Degree scaling, $(q - 1)$-plethysm, and base change**: `TauCeti.SymmetricFunction.scaleAlgEnd`,
   `TauCeti.SymmetricFunction.qSubOnePlethysm` (and its injectivity on integral-domain
   $\mathbb{Q}$-algebras when $q^k \ne 1$ for $k \ge 1$), and
   `TauCeti.SymmetricFunction.mapSymFun`.
2. **Graph operations and base-case evaluations**: order-isomorphism invariance, separable
   vertex-partition multiplicativity `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun_split`,
   and explicit $e$-positive formulas for edgeless and complete graphs
   (`SimpleGraph.IsNaturalUnitInterval.chromaticSymFun_bot` and
   `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun_top`).
3. **Dyck path incomparability graphs and $e$-positivity conjectures**: the column-start boundary
   representation `DyckWord.colStart` / `DyckWord.ofColStarts`, the incomparability graph
   `DyckWord.incompGraph`, and the open conjectures `SimpleGraph.ShareshianWachsConjecture` and
   `SimpleGraph.StanleyStembridgeConjecture` together with their implication.

## Main declarations

- `TauCeti.SymmetricFunction.scaleAlgEnd`, `TauCeti.SymmetricFunction.qSubOnePlethysm`,
  `TauCeti.SymmetricFunction.qSubOnePlethysm_injective`, `TauCeti.SymmetricFunction.mapSymFun`.
- `SimpleGraph.chromaticQuasisymPoly_comap_orderIso`,
  `SimpleGraph.unicellularLLTPoly_comap_orderIso`, `SimpleGraph.chromaticQuasisymPoly_split`,
  `SimpleGraph.unicellularLLTPoly_split`,
  `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun_split`,
  `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun_bot`,
  `SimpleGraph.IsNaturalUnitInterval.chromaticSymFun_top`.
- `DyckWord.colStart`, `DyckWord.ofColStarts`, `DyckWord.incompGraph`,
  `DyckWord.isNaturalUnitInterval_incompGraph`, `SimpleGraph.ShareshianWachsConjecture`,
  `SimpleGraph.StanleyStembridgeConjecture`,
  `SimpleGraph.shareshianWachsConjecture_implies_stanleyStembridgeConjecture`.
-/

public section

namespace TauCeti.SymmetricFunction

open DirectSum Finset MvPolynomial

/-! ### 1. Degree scaling, `q - 1` plethysm, and coefficient base change -/

section ScaleAlgEnd

/-- Degree-scaling endomorphism $f \mapsto f[cX]$ multiplying degree-$n$ summands by $c^n$. -/
noncomputable def scaleAlgEnd (R : Type*) [CommRing R] (c : R) :
    SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  DirectSum.toAlgebra R _
    (fun n ↦ c ^ n • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n)
    (by
      change c ^ 0 • (DirectSum.of _ 0 (stableSymmetricOne R) : SymmetricFunction R) = 1
      rw [pow_zero, one_smul, of_stableSymmetricOne])
    (fun {i j} f g ↦ by
      change c ^ (i + j) •
          (DirectSum.of _ (i + j)
            (GradedMonoid.GMul.mul (A := fun n ↦ stableSymmetricSubmodule R n) f g) :
              SymmetricFunction R) =
        (c ^ i • (DirectSum.of _ i f : SymmetricFunction R)) *
          (c ^ j • (DirectSum.of _ j g : SymmetricFunction R))
      rw [pow_add, ← DirectSum.of_mul_of, smul_mul_smul_comm])

/-- Definitional expansion of `TauCeti.SymmetricFunction.scaleAlgEnd`. -/
theorem scaleAlgEnd_def (R : Type*) [CommRing R] (c : R) :
    scaleAlgEnd R c =
      DirectSum.toAlgebra R _
        (fun n ↦ c ^ n • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) n)
        (by
          change c ^ 0 • (DirectSum.of _ 0 (stableSymmetricOne R) : SymmetricFunction R) = 1
          rw [pow_zero, one_smul, of_stableSymmetricOne])
        (fun {i j} f g ↦ by
          change c ^ (i + j) •
              (DirectSum.of _ (i + j)
                (GradedMonoid.GMul.mul (A := fun n ↦ stableSymmetricSubmodule R n) f g) :
                  SymmetricFunction R) =
            (c ^ i • (DirectSum.of _ i f : SymmetricFunction R)) *
              (c ^ j • (DirectSum.of _ j g : SymmetricFunction R))
          rw [pow_add, ← DirectSum.of_mul_of, smul_mul_smul_comm]) :=
  (rfl)

variable {R : Type*} [CommRing R]

@[simp, grind =]
theorem scaleAlgEnd_of (c : R) (n : ℕ) (f : stableSymmetricSubmodule R n) :
    scaleAlgEnd R c (DirectSum.of _ n f) = c ^ n • (DirectSum.of _ n f : SymmetricFunction R) := by
  rw [scaleAlgEnd_def, DirectSum.toAlgebra_apply]
  exact DirectSum.toSemiring_of
    (fun i ↦ (c ^ i • DirectSum.lof R ℕ (fun m ↦ stableSymmetricSubmodule R m) i).toAddMonoidHom)
    _ _ n f

@[simp, grind =]
theorem scaleAlgEnd_apply_degree (c : R) (x : SymmetricFunction R) (n : ℕ) :
    scaleAlgEnd R c x n = c ^ n • x n := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of m f =>
    rw [scaleAlgEnd_of, DirectSum.smul_apply]
    obtain rfl | hmn := eq_or_ne m n
    · rfl
    · simp only [DirectSum.of_eq_of_ne _ _ _ hmn.symm, smul_zero]
  | add x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, smul_add, hx, hy]

@[simp, grind =]
theorem scaleAlgEnd_one : scaleAlgEnd R 1 = AlgHom.id R (SymmetricFunction R) :=
  algHom_ext fun r ↦ by simp

@[simp, grind =]
theorem scaleAlgEnd_mul (c₁ c₂ : R) (x : SymmetricFunction R) :
    scaleAlgEnd R (c₁ * c₂) x = scaleAlgEnd R c₁ (scaleAlgEnd R c₂ x) := by
  have h : scaleAlgEnd R (c₁ * c₂) = (scaleAlgEnd R c₁).comp (scaleAlgEnd R c₂) :=
    algHom_ext fun r ↦ by simp [mul_pow, smul_smul, mul_comm c₁ c₂]
  exact DFunLike.congr_fun h x

@[simp, grind =]
theorem scaleAlgEnd_neg_one (x : SymmetricFunction R) :
    scaleAlgEnd R (-1) x = degreeSignAlgEquiv R x := by
  have h : scaleAlgEnd R (-1) = (degreeSignAlgEquiv R).toAlgHom :=
    algHom_ext fun r ↦ by simp
  exact DFunLike.congr_fun h x

/-- `scaleAlgEnd` commutes with the fundamental involution `omega`. -/
theorem scaleAlgEnd_comm_omega (c : R) (x : SymmetricFunction R) :
    scaleAlgEnd R c (omega R x) = omega R (scaleAlgEnd R c x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of n f => rw [omega_of, scaleAlgEnd_of, scaleAlgEnd_of, map_smul, omega_of]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Specialization commutes with `scaleAlgEnd` via variable scaling $x_i \mapsto c x_i$. -/
theorem specialization_scaleAlgEnd (c : R) (d : ℕ) (x : SymmetricFunction R) :
    specialization R d (scaleAlgEnd R c x) =
      MvPolynomial.aeval (fun i ↦ c • MvPolynomial.X i) (specialization R d x) := by
  have hcomp : (specialization R d).comp (scaleAlgEnd R c) =
      (MvPolynomial.aeval fun i : Fin d ↦ c • MvPolynomial.X i).comp (specialization R d) := by
    refine algHom_ext fun r ↦ ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, scaleAlgEnd_of, map_smul, specialization_of,
      coe_stableSymmetricProj_stableEsymm, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      MvPolynomial.esymm_eq_multiset_esymm, Multiset.pow_smul_esymm, Multiset.map_map]
    rfl
  exact DFunLike.congr_fun hcomp x

end ScaleAlgEnd

section QSubOnePlethysm

variable (R : Type*) [CommRing R]

/-- The **$(q - 1)$-plethysm endomorphism** $f \mapsto f[(q - 1)X]$ on $\Lambda_R$, defined as the
plethystic difference between $f \mapsto f[qX]$ and the identity. -/
noncomputable def qSubOnePlethysm (q : R) : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  plethysmSub (scaleAlgEnd R q) (AlgHom.id R (SymmetricFunction R))

/-- Definitional expansion of `TauCeti.SymmetricFunction.qSubOnePlethysm`. -/
theorem qSubOnePlethysm_def (q : R) :
    qSubOnePlethysm R q = plethysmSub (scaleAlgEnd R q) (AlgHom.id R (SymmetricFunction R)) :=
  (rfl)

variable {R}

@[simp, grind =]
theorem qSubOnePlethysm_of_stableEsymm (q : R) (n : ℕ) :
    qSubOnePlethysm R q (DirectSum.of _ n (stableEsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        ((-1 : R) ^ p.2 * q ^ p.1) •
          ((DirectSum.of _ p.1 (stableEsymm R p.1) : SymmetricFunction R) *
            DirectSum.of _ p.2 (stableHsymm R p.2)) := by
  rw [qSubOnePlethysm_def, plethysmSub_of_stableEsymm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [scaleAlgEnd_of, AlgHom.id_apply, smul_mul_assoc, smul_smul]

@[simp, grind =]
theorem qSubOnePlethysm_of_stableHsymm (q : R) (n : ℕ) :
    qSubOnePlethysm R q (DirectSum.of _ n (stableHsymm R n)) =
      ∑ p ∈ Finset.antidiagonal n,
        ((-1 : R) ^ p.2 * q ^ p.1) •
          ((DirectSum.of _ p.1 (stableHsymm R p.1) : SymmetricFunction R) *
            DirectSum.of _ p.2 (stableEsymm R p.2)) := by
  rw [qSubOnePlethysm_def, plethysmSub_of_stableHsymm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [scaleAlgEnd_of, AlgHom.id_apply, smul_mul_assoc, smul_smul]

@[simp, grind =]
theorem qSubOnePlethysm_of_stablePsum (q : R) {k : ℕ} (hk : k ≠ 0) :
    qSubOnePlethysm R q (DirectSum.of _ k (stablePsum R hk)) =
      (q ^ k - 1) • (DirectSum.of _ k (stablePsum R hk) : SymmetricFunction R) := by
  rw [qSubOnePlethysm_def, plethysmSub_of_stablePsum, scaleAlgEnd_of, AlgHom.id_apply, sub_smul,
    one_smul]

/-- Over a commutative $\mathbb{Q}$-algebra domain $R$, `qSubOnePlethysm R q` is injective whenever
$q^k \ne 1$ for every $k \ge 1$. -/
theorem qSubOnePlethysm_injective [IsDomain R] [Algebra ℚ R] {q : R}
    (hq : ∀ k : ℕ, k ≠ 0 → q ^ k ≠ 1) : Function.Injective (qSubOnePlethysm R q) := by
  let ψ : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
    MvPolynomial.aeval fun r ↦ (q ^ (r + 1) - 1) • MvPolynomial.X r
  have hcomm : (qSubOnePlethysm R q).comp (PaperLib.SymmetricFunction.psumAlgEquiv R).toAlgHom =
      (PaperLib.SymmetricFunction.psumAlgEquiv R).toAlgHom.comp ψ := by
    refine MvPolynomial.algHom_ext fun r ↦ ?_
    simp [ψ, qSubOnePlethysm_of_stablePsum]
  have hψ : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp ↦ ?_
    ext s
    have hcoeff : p.coeff s * (∏ r ∈ s.support, (q ^ (r + 1) - 1) ^ s r) = 0 := by
      have h0 := congrArg (fun f : MvPolynomial ℕ R ↦ f.coeff s) hp
      change (ψ p).coeff s = (0 : MvPolynomial ℕ R).coeff s at h0
      rw [AddMonoidAlgebra.coeff_zero] at h0
      have hsum : ψ p = ∑ m ∈ p.support,
          (p.coeff m * (∏ r ∈ m.support, (q ^ (r + 1) - 1) ^ m r)) •
            MvPolynomial.monomial m 1 := by
        conv_lhs => rw [p.as_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C,
          Algebra.algebraMap_eq_smul_one, Finsupp.prod, map_prod, smul_mul_assoc]
        have hprod : ∏ r ∈ m.support, ψ (MvPolynomial.X r ^ m r) =
            (∏ r ∈ m.support, (q ^ (r + 1) - 1) ^ m r) • MvPolynomial.monomial m 1 := by
          have hterm : ∀ r ∈ m.support, ψ (MvPolynomial.X r ^ m r) =
              MvPolynomial.C ((q ^ (r + 1) - 1) ^ m r) * MvPolynomial.X r ^ m r := fun r _ ↦ by
            rw [map_pow, MvPolynomial.aeval_X, Algebra.smul_def, mul_pow,
              MvPolynomial.algebraMap_eq, ← map_pow]
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod,
            MvPolynomial.prod_X_pow_eq_monomial, ← MvPolynomial.algebraMap_eq,
            ← Algebra.smul_def]
        rw [hprod, one_mul, smul_smul]
      rw [hsum, MvPolynomial.coeff_sum] at h0
      by_cases hs : s ∈ p.support
      · rw [Finset.sum_eq_single s] at h0
        · simpa [MvPolynomial.coeff_monomial] using h0
        · intro m _ hms
          simp [MvPolynomial.coeff_monomial, hms]
        · exact fun h ↦ absurd hs h
      · rw [MvPolynomial.notMem_support_iff.mp hs, zero_mul]
    rw [mul_eq_zero] at hcoeff
    rcases hcoeff with h | hprod
    · exact h
    · exfalso
      rw [Finset.prod_eq_zero_iff] at hprod
      obtain ⟨r, _, hr⟩ := hprod
      exact hq (r + 1) (Nat.succ_ne_zero r) (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hr))
  intro x y hxy
  obtain ⟨p, rfl⟩ := (PaperLib.SymmetricFunction.psumAlgEquiv R).surjective x
  obtain ⟨p', rfl⟩ := (PaperLib.SymmetricFunction.psumAlgEquiv R).surjective y
  change (qSubOnePlethysm R q).comp (PaperLib.SymmetricFunction.psumAlgEquiv R).toAlgHom p =
    (qSubOnePlethysm R q).comp (PaperLib.SymmetricFunction.psumAlgEquiv R).toAlgHom p' at hxy
  rw [hcomm] at hxy
  exact congrArg (PaperLib.SymmetricFunction.psumAlgEquiv R)
    (hψ ((PaperLib.SymmetricFunction.psumAlgEquiv R).injective hxy))

end QSubOnePlethysm

section MapSymFun

/-- Coefficient base change $\Lambda_R \to \Lambda_S$ induced by a ring homomorphism $f : R \to S$,
sending each $e_n$ to $e_n$. -/
noncomputable def mapSymFun {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    SymmetricFunction R →+* SymmetricFunction S :=
  (esymmAlgEquiv S).toRingEquiv.toRingHom.comp
    ((MvPolynomial.map f).comp (esymmAlgEquiv R).symm.toRingEquiv.toRingHom)

/-- Definitional expansion of `TauCeti.SymmetricFunction.mapSymFun`. -/
theorem mapSymFun_def {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    mapSymFun f =
      (esymmAlgEquiv S).toRingEquiv.toRingHom.comp
        ((MvPolynomial.map f).comp (esymmAlgEquiv R).symm.toRingEquiv.toRingHom) :=
  (rfl)

theorem mapSymFun_injective {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) : Function.Injective (mapSymFun f) :=
  (esymmAlgEquiv S).injective.comp
    ((MvPolynomial.map_injective f hf).comp (esymmAlgEquiv R).symm.injective)

@[simp, grind =]
theorem mapSymFun_of_stableEsymm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    mapSymFun f (DirectSum.of _ n (stableEsymm R n)) = DirectSum.of _ n (stableEsymm S n) := by
  cases n with
  | zero => simp [stableEsymm_zero, of_stableSymmetricOne]
  | succ r =>
    rw [mapSymFun_def, RingHom.comp_apply, RingHom.comp_apply]
    change (esymmAlgEquiv S) (MvPolynomial.map f ((esymmAlgEquiv R).symm
      (DirectSum.of _ (r + 1) (stableEsymm R (r + 1))))) =
      DirectSum.of _ (r + 1) (stableEsymm S (r + 1))
    rw [esymmAlgEquiv_symm_of_stableEsymm, MvPolynomial.map_X, esymmAlgEquiv_apply, esymmAlgHom_X]

private theorem mapSymFun_algebraMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (r : R) :
    mapSymFun f (algebraMap R (SymmetricFunction R) r) =
      algebraMap S (SymmetricFunction S) (f r) := by
  rw [mapSymFun_def, RingHom.comp_apply, RingHom.comp_apply]
  change (esymmAlgEquiv S) (MvPolynomial.map f ((esymmAlgEquiv R).symm
    (algebraMap R (SymmetricFunction R) r))) = algebraMap S (SymmetricFunction S) (f r)
  rw [← (esymmAlgEquiv R).commutes, AlgEquiv.symm_apply_apply, MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

private theorem specialization_mapSymFun_aux {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (d : ℕ) :
    ((specialization S d).toRingHom.comp (mapSymFun f)).comp
        (esymmAlgEquiv R).toRingEquiv.toRingHom =
      (MvPolynomial.map f).comp
        (((specialization R d).toRingHom).comp (esymmAlgEquiv R).toRingEquiv.toRingHom) := by
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun r ↦ ?_)
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    change specialization S d (mapSymFun f ((esymmAlgEquiv R) (MvPolynomial.C r))) =
      MvPolynomial.map f (specialization R d ((esymmAlgEquiv R) (MvPolynomial.C r)))
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, mapSymFun_algebraMap,
      AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq,
      MvPolynomial.map_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    change specialization S d (mapSymFun f ((esymmAlgEquiv R) (MvPolynomial.X r))) =
      MvPolynomial.map f (specialization R d ((esymmAlgEquiv R) (MvPolynomial.X r)))
    rw [esymmAlgEquiv_apply, esymmAlgHom_X, mapSymFun_of_stableEsymm, specialization_of,
      specialization_of, coe_stableSymmetricProj_stableEsymm,
      coe_stableSymmetricProj_stableEsymm, MvPolynomial.map_esymm]

@[simp, grind =]
theorem specialization_mapSymFun {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : ℕ)
    (x : SymmetricFunction R) :
    specialization S d (mapSymFun f x) = MvPolynomial.map f (specialization R d x) := by
  obtain ⟨p, rfl⟩ := (esymmAlgEquiv R).surjective x
  exact DFunLike.congr_fun (specialization_mapSymFun_aux f d) p

@[simp, grind =]
theorem mapSymFun_of_stableHsymm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    mapSymFun f (DirectSum.of _ n (stableHsymm R n)) = DirectSum.of _ n (stableHsymm S n) :=
  ext_specialization fun d ↦ by simp [MvPolynomial.map_hsymm]

@[simp, grind =]
theorem mapSymFun_scaleAlgEnd {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R)
    (x : SymmetricFunction R) :
    mapSymFun f (scaleAlgEnd R c x) = scaleAlgEnd S (f c) (mapSymFun f x) := by
  refine ext_specialization fun d ↦ ?_
  rw [specialization_mapSymFun, specialization_scaleAlgEnd, specialization_scaleAlgEnd,
    specialization_mapSymFun]
  have hring : (MvPolynomial.map f).comp
        (MvPolynomial.aeval (fun i : Fin d ↦ c • MvPolynomial.X i)).toRingHom =
      (MvPolynomial.aeval (fun i : Fin d ↦ f c • MvPolynomial.X i)).toRingHom.comp
        (MvPolynomial.map f) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
    · simp [MvPolynomial.algebraMap_eq]
    · simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun hring (specialization R d x)

@[simp, grind =]
theorem mapSymFun_omega {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (x : SymmetricFunction R) :
    mapSymFun f (omega R x) = omega S (mapSymFun f x) := by
  obtain ⟨p, rfl⟩ := (esymmAlgEquiv R).surjective x
  have hring : (mapSymFun f).comp
        ((omega R).toRingEquiv.toRingHom.comp (esymmAlgEquiv R).toRingEquiv.toRingHom) =
      (omega S).toRingEquiv.toRingHom.comp
        ((mapSymFun f).comp (esymmAlgEquiv R).toRingEquiv.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun r ↦ ?_)
    · change mapSymFun f (omega R ((esymmAlgEquiv R) (MvPolynomial.C r))) =
        omega S (mapSymFun f ((esymmAlgEquiv R) (MvPolynomial.C r)))
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgEquiv.commutes,
        mapSymFun_algebraMap, AlgEquiv.commutes]
    · change mapSymFun f (omega R ((esymmAlgEquiv R) (MvPolynomial.X r))) =
        omega S (mapSymFun f ((esymmAlgEquiv R) (MvPolynomial.X r)))
      rw [esymmAlgEquiv_apply, esymmAlgHom_X, omega_of_stableEsymm, mapSymFun_of_stableEsymm,
        mapSymFun_of_stableHsymm, omega_of_stableEsymm]
  exact DFunLike.congr_fun hring p

@[simp, grind =]
theorem mapSymFun_qSubOnePlethysm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    (x : SymmetricFunction R) :
    mapSymFun f (qSubOnePlethysm R q x) = qSubOnePlethysm S (f q) (mapSymFun f x) := by
  obtain ⟨p, rfl⟩ := (esymmAlgEquiv R).surjective x
  have hring : (mapSymFun f).comp
        ((qSubOnePlethysm R q).toRingHom.comp (esymmAlgEquiv R).toRingEquiv.toRingHom) =
      (qSubOnePlethysm S (f q)).toRingHom.comp
        ((mapSymFun f).comp (esymmAlgEquiv R).toRingEquiv.toRingHom) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun r ↦ ?_)
    · change mapSymFun f (qSubOnePlethysm R q (esymmAlgEquiv R (MvPolynomial.C r))) =
        qSubOnePlethysm S (f q) (mapSymFun f (esymmAlgEquiv R (MvPolynomial.C r)))
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes,
        mapSymFun_algebraMap, AlgHom.commutes]
    · change mapSymFun f (qSubOnePlethysm R q (esymmAlgEquiv R (MvPolynomial.X r))) =
        qSubOnePlethysm S (f q) (mapSymFun f (esymmAlgEquiv R (MvPolynomial.X r)))
      rw [esymmAlgEquiv_apply, esymmAlgHom_X, mapSymFun_of_stableEsymm,
        qSubOnePlethysm_of_stableEsymm, qSubOnePlethysm_of_stableEsymm, map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Algebra.smul_def, map_mul, mapSymFun_algebraMap, map_mul, map_pow, map_neg,
        map_one, map_pow, ← Algebra.smul_def, map_mul, mapSymFun_of_stableEsymm,
        mapSymFun_of_stableHsymm]
  exact DFunLike.congr_fun hring p

/-- Applying `mapSymFun f` preserves degree-$n$ components and scales `stableEsymmBasis`
coordinates by `f`. -/
theorem stableEsymmBasis_repr_mapSymFun {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (x : stableSymmetricSubmodule R n) (μ : n.Partition) :
    (stableEsymmBasis S n).repr ((mapSymFun f (DirectSum.of _ n x)) n) μ =
      f ((stableEsymmBasis R n).repr x μ) := by
  have hx : DirectSum.of (fun m ↦ stableSymmetricSubmodule R m) n x =
      ∑ ν : n.Partition, (stableEsymmBasis R n).repr x ν •
        DirectSum.of _ n (stableEsymmPart R ν) := by
    conv_lhs => rw [← (stableEsymmBasis R n).sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [stableEsymmBasis_apply, DirectSum.of_smul]
  have hmap_part (ν : n.Partition) :
      mapSymFun f (DirectSum.of _ n (stableEsymmPart R ν)) =
        DirectSum.of _ n (stableEsymmPart S ν) := by
    rw [of_stableEsymmPart, of_stableEsymmPart, map_multiset_prod, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun k _ ↦ mapSymFun_of_stableEsymm f k)
  have hmap_x : mapSymFun f (DirectSum.of _ n x) = DirectSum.of _ n
      (∑ ν : n.Partition, f ((stableEsymmBasis R n).repr x ν) • stableEsymmPart S ν) := by
    rw [hx, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hmap_part, mapSymFun_algebraMap,
      ← Algebra.smul_def, DirectSum.of_smul]
  rw [hmap_x, DirectSum.of_eq_same, map_sum, Finsupp.finsetSum_apply]
  simp [← stableEsymmBasis_apply, Finsupp.single_apply]

end MapSymFun

end TauCeti.SymmetricFunction

/-! ### 2. Graph operations and base-case evaluations -/

namespace SimpleGraph

open Finset MvPolynomial TauCeti

section GraphOps

private theorem coloringMonomial_comp_equiv {V W : Type*} [Fintype V] [Fintype W] (R : Type*)
    [CommSemiring R] (e : V ≃ W) {M : ℕ} (κ : W → Fin M) :
    coloringMonomial R (κ ∘ e) = coloringMonomial R κ := by
  rw [coloringMonomial_def, coloringMonomial_def]
  exact Fintype.prod_equiv e _ _ fun _ ↦ rfl

private theorem coloringAscents_comap_orderIso {V W α : Type*} [Fintype V] [Fintype W] [Preorder V]
    [Preorder W] [Preorder α] (G : SimpleGraph W) (e : V ≃o W) (κ : W → α) :
    (G.comap e).coloringAscents (κ ∘ e) = G.coloringAscents κ := by
  classical
  rw [coloringAscents_def, coloringAscents_def]
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
  · intro ⟨u, v⟩ hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      e.lt_iff_lt.mpr hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  · intro ⟨u', v'⟩ hp'
    rw [Finset.mem_filter] at hp'
    refine ⟨(e.symm u', e.symm v'), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        e.symm.lt_iff_lt.mpr hp'.2.1, ?_, ?_⟩, Prod.ext (e.apply_symm_apply u')
      (e.apply_symm_apply v')⟩
    · simp only [SimpleGraph.comap_adj, e.apply_symm_apply, hp'.2.2.1]
    · simpa [Function.comp_apply, e.apply_symm_apply] using hp'.2.2.2

/-- Pulling back a graph along an order isomorphism preserves `chromaticQuasisymPoly`. -/
theorem chromaticQuasisymPoly_comap_orderIso {V W : Type*} [Fintype V] [Fintype W] [Preorder V]
    [Preorder W] (R : Type*) [CommSemiring R] (q : R) (G : SimpleGraph W) (e : V ≃o W) (M : ℕ) :
    (G.comap e).chromaticQuasisymPoly R q M = G.chromaticQuasisymPoly R q M := by
  classical
  rw [chromaticQuasisymPoly_def, chromaticQuasisymPoly_def]
  symm
  refine Finset.sum_bij (fun κ _ ↦ κ ∘ e) ?_ ?_ ?_ ?_
  · intro κ hκ
    rw [Finset.mem_filter] at hκ ⊢
    exact ⟨Finset.mem_univ _, fun u v huv ↦ hκ.2 huv⟩
  · intro κ₁ _ κ₂ _ h
    funext w
    have h' := congrFun h (e.symm w)
    simpa [Function.comp_apply, e.apply_symm_apply] using h'
  · intro κ' hκ'
    rw [Finset.mem_filter] at hκ'
    refine ⟨κ' ∘ e.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u v huv ↦ ?_⟩,
      funext fun v ↦ congrArg κ' (e.symm_apply_apply v)⟩
    apply hκ'.2
    simpa [SimpleGraph.comap_adj, e.symm_apply_apply] using huv
  · intro κ _
    rw [coloringAscents_comap_orderIso]
    exact congrArg ((q ^ G.coloringAscents κ) • ·) (coloringMonomial_comp_equiv R e.toEquiv κ).symm

/-- Pulling back a graph along an order isomorphism preserves `unicellularLLTPoly`. -/
theorem unicellularLLTPoly_comap_orderIso {V W : Type*} [Fintype V] [Fintype W] [Preorder V]
    [Preorder W] (R : Type*) [CommSemiring R] (q : R) (G : SimpleGraph W) (e : V ≃o W) (M : ℕ) :
    (G.comap e).unicellularLLTPoly R q M = G.unicellularLLTPoly R q M := by
  classical
  rw [unicellularLLTPoly_def, unicellularLLTPoly_def]
  symm
  refine Finset.sum_bij (fun κ _ ↦ κ ∘ e) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro κ₁ _ κ₂ _ h
    funext w
    have h' := congrFun h (e.symm w)
    simpa [Function.comp_apply, e.apply_symm_apply] using h'
  · intro κ' _
    exact ⟨κ' ∘ e.symm, Finset.mem_univ _, funext fun v ↦ congrArg κ' (e.symm_apply_apply v)⟩
  · intro κ _
    rw [coloringAscents_comap_orderIso]
    exact congrArg ((q ^ G.coloringAscents κ) • ·) (coloringMonomial_comp_equiv R e.toEquiv κ).symm

/-- Pulling back a natural unit-interval graph along an order isomorphism preserves
`chromaticSymFun`. -/
theorem IsNaturalUnitInterval.chromaticSymFun_comap_orderIso {V W : Type*} [Fintype V] [Fintype W]
    [LinearOrder V] [LinearOrder W] (R : Type*) [CommRing R] (q : R) {G : SimpleGraph W}
    (hG : G.IsNaturalUnitInterval) (e : V ≃o W) :
    (hG.comap e.strictMono).chromaticSymFun R q = hG.chromaticSymFun R q :=
  SymmetricFunction.ext_specialization fun M ↦ by
    simp [chromaticQuasisymPoly_comap_orderIso]

private def splitColoringEquiv {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) (M : ℕ) :
    (V → Fin M) ≃ ((s → Fin M) × ((sᶜ : Finset V) → Fin M)) where
  toFun κ := (fun v ↦ κ v.1, fun v ↦ κ v.1)
  invFun p v := if hv : v ∈ s then p.1 ⟨v, hv⟩ else p.2 ⟨v, Finset.mem_compl.mpr hv⟩
  left_inv κ := by
    funext v
    dsimp only
    split_ifs <;> rfl
  right_inv p := by
    ext v
    · simp [v.2]
    · have hv : v.1 ∉ s := Finset.mem_compl.mp v.2
      simp [hv]

private theorem mem_univ_any {α : Type*} (inst : Fintype α) (x : α) :
    x ∈ @Finset.univ α inst :=
  @Finset.mem_univ α inst x

private theorem sum_filter_univ_eq_univ {α M : Type*} [AddCommMonoid M]
    (inst1 inst2 : Fintype α) {p : α → Prop} (dp : DecidablePred p) (h : ∀ x, p x)
    (f : α → M) :
    ∑ x ∈ @Finset.filter α p dp (@Finset.univ α inst1), f x =
      ∑ x ∈ @Finset.univ α inst2, f x := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true_intro (h x)]

private theorem sum_filter_univ_congr {α M : Type*} [AddCommMonoid M] (inst1 inst2 : Fintype α)
    {p q : α → Prop} (dp : DecidablePred p) (dq : DecidablePred q)
    (h : ∀ x, p x ↔ q x) (f : α → M) :
    ∑ x ∈ @Finset.filter α p dp (@Finset.univ α inst1), f x =
      ∑ x ∈ @Finset.filter α q dq (@Finset.univ α inst2), f x := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, h x]

private theorem coloringAscents_split {V : Type*} [Fintype V] [DecidableEq V] [Preorder V]
    (G : SimpleGraph V) (s : Finset V) (hs : ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v) {M : ℕ}
    (κ : V → Fin M) :
    G.coloringAscents κ =
      (G.induce (s : Set V)).coloringAscents (fun v ↦ κ v.1) +
        (G.induce ((sᶜ : Finset V) : Set V)).coloringAscents (fun v ↦ κ v.1) := by
  classical
  let A := (Finset.univ : Finset (V × V)).filter
    fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ κ p.1 < κ p.2
  have hLHS : G.coloringAscents κ = A.card := by
    rw [coloringAscents_def]
    congr 1
    ext p
    simp [A]
  have hpart : A = A.filter (fun p ↦ p.1 ∈ s) ∪ A.filter (fun p ↦ p.1 ∉ s) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint (A.filter fun p ↦ p.1 ∈ s) (A.filter fun p ↦ p.1 ∉ s) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let B₁ := (Finset.univ : Finset (s × s)).filter
    fun p ↦ p.1 < p.2 ∧ (G.induce (s : Set V)).Adj p.1 p.2 ∧ κ p.1.1 < κ p.2.1
  let B₂ := (Finset.univ : Finset ((sᶜ : Finset V) × (sᶜ : Finset V))).filter
    fun p ↦ p.1 < p.2 ∧ (G.induce ((sᶜ : Finset V) : Set V)).Adj p.1 p.2 ∧ κ p.1.1 < κ p.2.1
  have hRHS₁ : (G.induce (s : Set V)).coloringAscents (fun v ↦ κ v.1) = B₁.card := by
    rw [coloringAscents_def]; congr 1; ext p; simp [B₁]
  have hRHS₂ : (G.induce ((sᶜ : Finset V) : Set V)).coloringAscents (fun v ↦ κ v.1) =
      B₂.card := by
    rw [coloringAscents_def]; congr 1; ext p; simp [B₂]
  rw [hLHS, hRHS₁, hRHS₂, hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun p hp ↦ (⟨p.1, (Finset.mem_filter.mp hp).2⟩,
      ⟨p.2, by
        by_contra hv
        have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact hs p.1 (Finset.mem_filter.mp hp).2 p.2 hv hp'.2.2.1⟩)) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩
    · intro _ _ _ _ h
      exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
        (congrArg Subtype.val (congrArg Prod.snd h))
    · intro ⟨u, v⟩ huv
      rw [Finset.mem_filter] at huv
      refine ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huv.2.1, huv.2.2.1, huv.2.2.2⟩, u.2⟩, rfl⟩
  · refine Finset.card_bij (fun p hp ↦ (⟨p.1, Finset.mem_compl.mpr (Finset.mem_filter.mp hp).2⟩,
      ⟨p.2, Finset.mem_compl.mpr fun hv ↦ by
        have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
        exact hs p.2 hv p.1 (Finset.mem_filter.mp hp).2 hp'.2.2.1.symm⟩)) ?_ ?_ ?_
    · intro p hp
      have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp'.2.1, hp'.2.2.1, hp'.2.2.2⟩
    · intro _ _ _ _ h
      exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
        (congrArg Subtype.val (congrArg Prod.snd h))
    · intro ⟨u, v⟩ huv
      rw [Finset.mem_filter] at huv
      refine ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, huv.2.1, huv.2.2.1, huv.2.2.2⟩, Finset.mem_compl.mp u.2⟩, rfl⟩

private theorem coloringMonomial_split {V : Type*} [Fintype V] [DecidableEq V] (R : Type*)
    [CommSemiring R] (s : Finset V) {M : ℕ} (κ : V → Fin M) :
    coloringMonomial R κ =
      coloringMonomial R (fun v : s ↦ κ v.1) *
        coloringMonomial R (fun v : (sᶜ : Finset V) ↦ κ v.1) := by
  classical
  rw [coloringMonomial_def, coloringMonomial_def, coloringMonomial_def,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset V) (· ∈ s)]
  congr 1
  · symm
    refine Finset.prod_bij (fun v _ ↦ v.1)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  · symm
    refine Finset.prod_bij (fun v _ ↦ v.1)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_compl.mp v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2⟩,
        Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- If a vertex set partitions into $s$ and $s^c$ with no crossing edges, then
`chromaticQuasisymPoly` factors as the product of the induced polynomials. -/
theorem chromaticQuasisymPoly_split {V : Type*} [Fintype V] [DecidableEq V] [Preorder V]
    (R : Type*) [CommSemiring R] (q : R) (G : SimpleGraph V) (s : Finset V)
    (hs : ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v) (M : ℕ) :
    G.chromaticQuasisymPoly R q M =
      (G.induce (s : Set V)).chromaticQuasisymPoly R q M *
        (G.induce ((sᶜ : Finset V) : Set V)).chromaticQuasisymPoly R q M := by
  classical
  rw [chromaticQuasisymPoly_def, chromaticQuasisymPoly_def, chromaticQuasisymPoly_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  let e := splitColoringEquiv s M
  refine Finset.sum_bij (fun κ _ ↦ e κ) ?_ ?_ ?_ ?_
  · intro κ hκ
    rw [Finset.mem_filter] at hκ
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨mem_univ_any _ _, fun u v huv ↦ hκ.2 huv⟩,
      ⟨mem_univ_any _ _, fun u v huv ↦ hκ.2 huv⟩⟩
  · intro κ₁ _ κ₂ _ h
    exact e.injective h
  · intro p hp
    rcases p with ⟨κ₁, κ₂⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
    refine ⟨e.symm (κ₁, κ₂), Finset.mem_filter.mpr ⟨mem_univ_any _ _, fun u v huv ↦ ?_⟩,
      e.apply_symm_apply _⟩
    change (if hu : u ∈ s then κ₁ ⟨u, hu⟩ else κ₂ ⟨u, Finset.mem_compl.mpr hu⟩) ≠
      if hv : v ∈ s then κ₁ ⟨v, hv⟩ else κ₂ ⟨v, Finset.mem_compl.mpr hv⟩
    by_cases hu : u ∈ s <;> by_cases hv : v ∈ s
    · simp only [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)]
      exact hp.1.2 huv
    · exact absurd huv (hs u hu v hv)
    · exact absurd huv.symm (hs v hv u hu)
    · simp only [dite_eq_right_of_eq_false (eq_false hu),
        dite_eq_right_of_eq_false (eq_false hv)]
      exact hp.2.2 huv
  · intro κ _
    rw [coloringAscents_split G s hs κ, coloringMonomial_split R s κ, pow_add,
      smul_mul_smul_comm]
    rfl

/-- If a vertex set partitions into $s$ and $s^c$ with no crossing edges, then `unicellularLLTPoly`
factors as the product of the induced polynomials. -/
theorem unicellularLLTPoly_split {V : Type*} [Fintype V] [DecidableEq V] [Preorder V]
    (R : Type*) [CommSemiring R] (q : R) (G : SimpleGraph V) (s : Finset V)
    (hs : ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v) (M : ℕ) :
    G.unicellularLLTPoly R q M =
      (G.induce (s : Set V)).unicellularLLTPoly R q M *
        (G.induce ((sᶜ : Finset V) : Set V)).unicellularLLTPoly R q M := by
  classical
  rw [unicellularLLTPoly_def, unicellularLLTPoly_def, unicellularLLTPoly_def,
    Finset.sum_mul_sum, ← Finset.sum_product']
  let e := splitColoringEquiv s M
  refine Finset.sum_bij (fun κ _ ↦ e κ) (fun _ _ ↦ Finset.mem_product.mpr
      ⟨mem_univ_any _ _, mem_univ_any _ _⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun p _ ↦ ⟨e.symm p, mem_univ_any _ _, e.apply_symm_apply p⟩) fun κ _ ↦ ?_
  dsimp only [e, splitColoringEquiv, Equiv.coe_fn_mk]
  rw [coloringAscents_split G s hs κ, coloringMonomial_split R s κ, pow_add, smul_mul_smul_comm]
  rfl

/-- Separable vertex-partition multiplicativity for `chromaticSymFun`. -/
theorem IsNaturalUnitInterval.chromaticSymFun_split {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (R : Type*) [CommRing R] (q : R) {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) (s : Finset V) (hs : ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v) :
    hG.chromaticSymFun R q =
      (hG.induce (s : Set V)).chromaticSymFun R q *
        (hG.induce ((sᶜ : Finset V) : Set V)).chromaticSymFun R q := by
  classical
  refine SymmetricFunction.ext_specialization fun M ↦ ?_
  rw [IsNaturalUnitInterval.specialization_chromaticSymFun, map_mul,
    IsNaturalUnitInterval.specialization_chromaticSymFun,
    IsNaturalUnitInterval.specialization_chromaticSymFun]
  exact G.chromaticQuasisymPoly_split R q s hs M

/-- For the edgeless graph on `Fin n`, $X_{\bot_n}(X; q) = e_1^n$. -/
theorem IsNaturalUnitInterval.chromaticSymFun_bot (R : Type*) [CommRing R] (q : R) (n : ℕ) :
    (isNaturalUnitInterval_bot (Fin n)).chromaticSymFun R q =
      (DirectSum.of _ 1 (stableEsymm R 1)) ^ n := by
  refine SymmetricFunction.ext_specialization fun M ↦ ?_
  rw [IsNaturalUnitInterval.specialization_chromaticSymFun, map_pow,
    SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableEsymm, esymm_one,
    chromaticQuasisymPoly_def]
  have hasc : ∀ κ : Fin n → Fin M, (⊥ : SimpleGraph (Fin n)).coloringAscents κ = 0 := fun κ ↦ by
    classical
    rw [coloringAscents_def]
    simp
  have hfilter : ∀ κ : Fin n → Fin M,
      ∀ ⦃u v : Fin n⦄, (⊥ : SimpleGraph (Fin n)).Adj u v → κ u ≠ κ v :=
    fun _ _ _ h ↦ h.elim
  refine Eq.trans (sum_filter_univ_eq_univ _ Pi.instFintype _ hfilter _) ?_
  calc ∑ κ : Fin n → Fin M, q ^ (⊥ : SimpleGraph (Fin n)).coloringAscents κ •
          coloringMonomial R κ
      = ∑ κ : Fin n → Fin M, ∏ i : Fin n, (MvPolynomial.X (κ i) : MvPolynomial (Fin M) R) :=
        Finset.sum_congr rfl fun κ _ ↦ by rw [hasc κ, pow_zero, one_smul, coloringMonomial_def]
    _ = ∏ _i : Fin n, ∑ j : Fin M, (MvPolynomial.X j : MvPolynomial (Fin M) R) :=
          (Fintype.prod_sum fun (_ : Fin n) (j : Fin M) ↦
            (MvPolynomial.X j : MvPolynomial (Fin M) R)).symm
    _ = (∑ j : Fin M, (MvPolynomial.X j : MvPolynomial (Fin M) R)) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_emb_pow_coloringAscents_aux {α : Type*} [LinearOrder α] (R : Type*)
    [CommRing R] (q : R) :
    ∀ (n : ℕ) (S : Finset α), S.card = n →
      ∑ e : Fin n ↪ S,
          q ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
            fun p ↦ p.1 < p.2 ∧ (e p.1).1 < (e p.2).1).card =
        QAnalogue.qFactorial q n
  | 0, S, _ => by
    have huniq : Unique (Fin 0 ↪ S) :=
      ⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩⟩, fun f ↦ DFunLike.ext f _ fun i ↦ Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    have hzero : ((Finset.univ : Finset (Fin 0 × Fin 0)).filter
        fun p ↦ p.1 < p.2 ∧ ((default : Fin 0 ↪ S) p.1).1 <
          ((default : Fin 0 ↪ S) p.2).1).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      exact fun p _ ↦ Fin.elim0 p.1
    rw [hzero, pow_zero, QAnalogue.qFactorial_zero]
  | n + 1, S, hS => by
    classical
    let rankOf (x : S) : ℕ := (S.filter fun y ↦ y < x.1).card
    let Φ (e : Fin (n + 1) ↪ S) : Σ x : S, Fin n ↪ ↥(S.erase x.1) :=
      ⟨e (Fin.last n),
        ⟨fun i ↦ ⟨(e i.castSucc).1,
            Finset.mem_erase.mpr ⟨fun heq ↦ (Fin.castSucc_lt_last i).ne
              (e.injective (Subtype.ext heq)), (e i.castSucc).2⟩⟩,
          fun i j hij ↦ by
            have hval : (e i.castSucc).1 = (e j.castSucc).1 := by
              simpa using congrArg Subtype.val hij
            exact Fin.castSucc_injective n (e.injective (Subtype.ext hval))⟩⟩
    have hΦ_bij : Function.Bijective Φ := by
      refine ⟨fun e₁ e₂ h ↦ ?_, fun ⟨x, e'⟩ ↦ ?_⟩
      · have hlast : e₁ (Fin.last n) = e₂ (Fin.last n) := congrArg Sigma.fst h
        have hσ := Sigma.ext_iff.mp h
        have hrest : ∀ i : Fin n, e₁ i.castSucc = e₂ i.castSucc := fun i ↦ by
          have hsub : ∀ x₁ x₂ : S, x₁ = x₂ →
              ∀ (f₁ : Fin n ↪ ↥(S.erase x₁.1)) (f₂ : Fin n ↪ ↥(S.erase x₂.1)),
              f₁ ≍ f₂ → (f₁ i).1 = (f₂ i).1 := by
            rintro _ _ rfl f₁ f₂ hf
            rw [eq_of_heq hf]
          exact Subtype.ext (hsub (Φ e₁).1 (Φ e₂).1 hσ.1 (Φ e₁).2 (Φ e₂).2 hσ.2)
        ext1 i
        induction i using Fin.lastCases with
        | last => exact hlast
        | cast j => exact hrest j
      · let g : Fin (n + 1) → S :=
          Fin.lastCases x fun i ↦ ⟨(e' i).1, (Finset.mem_erase.mp (e' i).2).2⟩
        have hg_inj : Function.Injective g := by
          intro i j hij
          induction i using Fin.lastCases with
          | last =>
            induction j using Fin.lastCases with
            | last => rfl
            | cast j' =>
              have hval : (e' j').1 = x.1 := by
                have h := congrArg Subtype.val hij
                simpa [g] using h.symm
              exact absurd hval (Finset.mem_erase.mp (e' j').2).1
          | cast i' =>
            induction j using Fin.lastCases with
            | last =>
              have hval : (e' i').1 = x.1 := by
                have h := congrArg Subtype.val hij
                simpa [g] using h
              exact absurd hval (Finset.mem_erase.mp (e' i').2).1
            | cast j' =>
              have hval : e' i' = e' j' := Subtype.ext (by
                have h := congrArg Subtype.val hij
                simpa [g] using h)
              exact congrArg Fin.castSucc (e'.injective hval)
        have hfst : (Φ ⟨g, hg_inj⟩).1 = x := by simp [Φ, g]
        have hheq : ∀ {y : S}, y = x → ∀ (f : Fin n ↪ ↥(S.erase y.1)),
            (∀ i, (f i).1 = (e' i).1) → f ≍ e' := by
          rintro y rfl f hf
          exact heq_of_eq (by ext i; exact hf i)
        refine ⟨⟨g, hg_inj⟩, Sigma.ext hfst (hheq hfst _ fun i ↦ ?_)⟩
        simp [Φ, g]
    have hasc_split (e : Fin (n + 1) ↪ S) :
        ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
            fun p ↦ p.1 < p.2 ∧ (e p.1).1 < (e p.2).1).card =
          ((Finset.univ : Finset (Fin n × Fin n)).filter
            fun p ↦ p.1 < p.2 ∧ ((Φ e).2 p.1).1 < ((Φ e).2 p.2).1).card +
              rankOf (e (Fin.last n)) := by
      let A := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
        fun p ↦ p.1 < p.2 ∧ (e p.1).1 < (e p.2).1
      have hpart : A =
          A.filter (fun p ↦ p.2 ≠ Fin.last n) ∪ A.filter (fun p ↦ p.2 = Fin.last n) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint (A.filter fun p ↦ p.2 ≠ Fin.last n)
          (A.filter fun p ↦ p.2 = Fin.last n) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [show ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
          fun p ↦ p.1 < p.2 ∧ (e p.1).1 < (e p.2).1) = A from rfl, hpart,
        Finset.card_union_of_disjoint hdisj]
      congr 1
      · refine Finset.card_bij (fun p hp ↦ (p.1.castPred (by
          have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          exact (lt_of_lt_of_le hp'.2.1 (Fin.le_last p.2)).ne),
          p.2.castPred (Finset.mem_filter.mp hp).2)) ?_ ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_, ?_⟩
          · exact Fin.castPred_lt_castPred hp'.2.1 (Finset.mem_filter.mp hp).2
          · have h1 : p.1 ≠ Fin.last n :=
              (lt_of_lt_of_le hp'.2.1 (Fin.le_last p.2)).ne
            have h2 : p.2 ≠ Fin.last n := (Finset.mem_filter.mp hp).2
            change (e ((p.1.castPred h1).castSucc)).1 < (e ((p.2.castPred h2).castSucc)).1
            rw [Fin.castSucc_castPred, Fin.castSucc_castPred]
            exact hp'.2.2
        · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
          have h1 := Prod.ext_iff.mp heq
          have hu : u₁.1 = u₂.1 := by
            have := congrArg Fin.val h1.1
            simpa [Fin.coe_castPred] using this
          have hv : v₁.1 = v₂.1 := by
            have := congrArg Fin.val h1.2
            simpa [Fin.coe_castPred] using this
          exact Prod.ext (Fin.ext hu) (Fin.ext hv)
        · intro ⟨u, v⟩ huv
          rw [Finset.mem_filter] at huv
          refine ⟨(u.castSucc, v.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              Fin.castSucc_lt_castSucc_iff.mpr huv.2.1, huv.2.2⟩,
            Fin.castSucc_ne_last v⟩, Prod.ext (Fin.castPred_castSucc (Fin.castSucc_ne_last u))
              (Fin.castPred_castSucc (Fin.castSucc_ne_last v))⟩
      · refine Finset.card_bij (fun p _ ↦ (e p.1).1) ?_ ?_ ?_
        · intro p hp
          have hp' := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          rw [Finset.mem_filter]
          exact ⟨(e p.1).2, (Finset.mem_filter.mp hp).2 ▸ hp'.2.2⟩
        · intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
          exact Prod.ext (e.injective (Subtype.ext heq))
            ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
        · intro y hy
          rw [Finset.mem_filter] at hy
          have hne_last : (⟨y, hy.1⟩ : S) ≠ e (Fin.last n) := fun h ↦
            lt_irrefl y (by
              have h' : y = (e (Fin.last n)).1 := congrArg Subtype.val h
              exact h' ▸ hy.2)
          have hsurj : Function.Surjective e :=
            ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by simp [hS]⟩).2
          obtain ⟨i, hi⟩ := hsurj ⟨y, hy.1⟩
          have hi_lt : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) fun h ↦ by
            apply hne_last; rw [← hi, h]
          refine ⟨(i, Fin.last n), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hi_lt,
              by rw [hi]; exact hy.2⟩, rfl⟩, ?_⟩
          rw [hi]
    have hsum_eq := Fintype.sum_equiv (Equiv.ofBijective Φ hΦ_bij)
      (fun e ↦ q ^ ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter
        fun p ↦ p.1 < p.2 ∧ (e p.1).1 < (e p.2).1).card)
      (fun p ↦ q ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
        fun r ↦ r.1 < r.2 ∧ (p.2 r.1).1 < (p.2 r.2).1).card * q ^ rankOf p.1)
      fun e ↦ by
        rw [Equiv.ofBijective_apply, ← pow_add, ← hasc_split e]
    rw [hsum_eq, Fintype.sum_sigma]
    have hinner : ∀ x : S,
        ∑ e' : Fin n ↪ ↥(S.erase x.1),
          q ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
            fun r ↦ r.1 < r.2 ∧ (e' r.1).1 < (e' r.2).1).card * q ^ rankOf x =
          QAnalogue.qFactorial q n * q ^ rankOf x := fun x ↦ by
      rw [← Finset.sum_mul, sum_emb_pow_coloringAscents_aux R q n (S.erase x.1)
        (by rw [Finset.card_erase_of_mem x.2, hS]; rfl)]
    simp_rw [hinner, ← Finset.mul_sum, QAnalogue.qFactorial_succ,
      mul_comm (QAnalogue.qFactorial q n)]
    congr 1
    have hrank_lt : ∀ x : S, rankOf x < n + 1 := fun x ↦ by
      have hsub : S.filter (· < x.1) ⊆ S.erase x.1 := fun z hz ↦ by
        rw [Finset.mem_filter] at hz
        exact Finset.mem_erase.mpr ⟨ne_of_lt hz.2, hz.1⟩
      have hle : rankOf x ≤ n := by
        have := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem x.2, hS, Nat.add_sub_cancel] at this
      exact Nat.lt_succ_of_le hle
    rw [QAnalogue.qInt_def, ← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_bijective (fun x : S ↦ (⟨rankOf x, hrank_lt x⟩ : Fin (n + 1))) ?_
      _ (fun r : Fin (n + 1) ↦ q ^ r.1) fun _ ↦ rfl
    have hcard_S : Fintype.card S = n + 1 := (Fintype.card_coe S).trans hS
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro x y hxy'
      have hxy : rankOf x = rankOf y := Fin.mk.inj hxy'
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exfalso
        have hsub : S.filter (· < x.1) ⊂ S.filter (· < y.1) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hlt⟩,
              fun hx ↦ lt_irrefl _ (Finset.mem_filter.mp hx).2⟩
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hz.2 hlt⟩
        exact (Finset.card_lt_card hsub).ne hxy
      · rfl
      · exfalso
        have hsub : S.filter (· < y.1) ⊂ S.filter (· < x.1) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hgt⟩,
              fun hy ↦ lt_irrefl _ (Finset.mem_filter.mp hy).2⟩
          · intro z hz
            rw [Finset.mem_filter] at hz ⊢
            exact ⟨hz.1, lt_trans hz.2 hgt⟩
        exact (Finset.card_lt_card hsub).ne hxy.symm
    · simp [hcard_S]

/-- For the complete graph on `Fin n`, $X_{K_n}(X; q) = [n]_q!\, e_n$. -/
theorem IsNaturalUnitInterval.chromaticSymFun_top (R : Type*) [CommRing R] (q : R) (n : ℕ) :
    (isNaturalUnitInterval_top (Fin n)).chromaticSymFun R q =
      QAnalogue.qFactorial q n • (DirectSum.of _ n (stableEsymm R n) :
        TauCeti.SymmetricFunction R) := by
  classical
  refine SymmetricFunction.ext_specialization fun M ↦ ?_
  rw [IsNaturalUnitInterval.specialization_chromaticSymFun, map_smul,
    SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableEsymm,
    chromaticQuasisymPoly_def, esymm_eq_sum_subtype]
  have hfilter : ∀ κ : Fin n → Fin M,
      (∀ ⦃u v : Fin n⦄, (⊤ : SimpleGraph (Fin n)).Adj u v → κ u ≠ κ v) ↔
        Function.Injective κ := by
    intro κ
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h u v huv ↦ by_contra fun hne ↦ h hne huv, fun h _ _ hne heq ↦ hne (h heq)⟩
  refine Eq.trans (sum_filter_univ_congr _ Pi.instFintype _
    Fintype.decidableInjectiveFintype hfilter _) ?_
  rw [Finset.smul_sum]
  symm
  have hterm : ∀ S : {S : Finset (Fin M) // S.card = n},
      QAnalogue.qFactorial q n •
          (∏ i ∈ (S : Finset (Fin M)), (MvPolynomial.X i : MvPolynomial (Fin M) R)) =
        ∑ e : Fin n ↪ S.1, q ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
          fun p ↦ p.1 < p.2 ∧ (e p.1).1 < (e p.2).1).card •
          (∏ i ∈ (S : Finset (Fin M)), (MvPolynomial.X i : MvPolynomial (Fin M) R)) := fun S ↦ by
    rw [← Finset.sum_smul, sum_emb_pow_coloringAscents_aux R q n S.1 S.2]
  conv_lhs => arg 2; ext S; rw [hterm S]
  have hsigma :
      (∑ S : {S : Finset (Fin M) // S.card = n}, ∑ e : Fin n ↪ S.1,
          q ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
            fun p ↦ p.1 < p.2 ∧ (e p.1).1 < (e p.2).1).card •
            ∏ i ∈ (S : Finset (Fin M)), (MvPolynomial.X i : MvPolynomial (Fin M) R)) =
        ∑ p : (S : {S : Finset (Fin M) // S.card = n}) × (Fin n ↪ S.1),
          q ^ ((Finset.univ : Finset (Fin n × Fin n)).filter
            fun r ↦ r.1 < r.2 ∧ (p.2 r.1).1 < (p.2 r.2).1).card •
            ∏ i ∈ (p.1 : Finset (Fin M)), (MvPolynomial.X i : MvPolynomial (Fin M) R) :=
    Eq.symm (Fintype.sum_sigma _)
  rw [hsigma]
  refine Finset.sum_bij (fun p _ ↦ fun i ↦ (p.2 i).1) ?_ ?_ ?_ ?_
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i j hij ↦ p.2.injective (Subtype.ext hij)
  · intro p₁ _ p₂ _ h
    have himg : p₁.1 = p₂.1 := by
      ext1; ext y
      have hsurj₁ : Function.Surjective p₁.2 :=
        ((Fintype.bijective_iff_injective_and_card p₁.2).mpr
          ⟨p₁.2.injective, by simp [p₁.1.2]⟩).2
      have hsurj₂ : Function.Surjective p₂.2 :=
        ((Fintype.bijective_iff_injective_and_card p₂.2).mpr
          ⟨p₂.2.injective, by simp [p₂.1.2]⟩).2
      constructor <;> intro hy
      · obtain ⟨i, hi⟩ := hsurj₁ ⟨y, hy⟩
        have hy' : y = (p₁.2 i).1 := (congrArg Subtype.val hi).symm
        rw [hy', congrFun h i]; exact (p₂.2 i).2
      · obtain ⟨i, hi⟩ := hsurj₂ ⟨y, hy⟩
        have hy' : y = (p₂.2 i).1 := (congrArg Subtype.val hi).symm
        rw [hy', ← congrFun h i]; exact (p₁.2 i).2
    have hheq : ∀ (S₁ S₂ : {S : Finset (Fin M) // S.card = n}), S₁ = S₂ →
        ∀ (e₁ : Fin n ↪ S₁.1) (e₂ : Fin n ↪ S₂.1),
        (∀ i, (e₁ i).1 = (e₂ i).1) → e₁ ≍ e₂ := by
      intro S₁ S₂ hS12 e₁ e₂ he; subst hS12
      exact heq_of_eq (DFunLike.ext e₁ e₂ fun i ↦ Subtype.ext (he i))
    exact Sigma.ext himg (hheq _ _ himg _ _ fun i ↦ congrFun h i)
  · intro κ hκ
    rw [Finset.mem_filter] at hκ
    let S : Finset (Fin M) := Finset.univ.image κ
    have hS : S.card = n := by
      rw [Finset.card_image_of_injective _ hκ.2, Finset.card_univ, Fintype.card_fin]
    refine ⟨⟨⟨S, hS⟩,
      ⟨fun i ↦ ⟨κ i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩,
        fun i j hij ↦ hκ.2 (congrArg Subtype.val hij)⟩⟩, Finset.mem_univ _, rfl⟩
  · intro ⟨⟨S, hS⟩, e⟩ _
    have he_bij : Function.Bijective e :=
      (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, by simp [hS]⟩
    have hprod : ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin M) R) =
        coloringMonomial R (fun i ↦ (e i).1) := by
      rw [coloringMonomial_def]
      symm
      calc ∏ i : Fin n, (MvPolynomial.X (e i).1 : MvPolynomial (Fin M) R)
          = ∏ y : S, (MvPolynomial.X y.1 : MvPolynomial (Fin M) R) :=
            Fintype.prod_bijective e he_bij _ _ fun _ ↦ rfl
        _ = ∏ i ∈ S, MvPolynomial.X i := Finset.prod_coe_sort S _
    rw [hprod]
    congr 2
    rw [coloringAscents_def]
    congr 1
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      SimpleGraph.top_adj]
    exact ⟨fun ⟨huv, hev⟩ ↦ ⟨huv, huv.ne, hev⟩, fun ⟨huv, _, hev⟩ ↦ ⟨huv, hev⟩⟩

end GraphOps

end SimpleGraph

/-! ### 3. Dyck path incomparability graphs and $e$-positivity conjectures -/

namespace DyckWord

private def uDCountsAux : ℕ → List DyckStep → List ℕ
  | _, [] => []
  | d, DyckStep.U :: rest => d :: uDCountsAux d rest
  | d, DyckStep.D :: rest => uDCountsAux (d + 1) rest

private theorem length_uDCountsAux (d : ℕ) (l : List DyckStep) :
    (uDCountsAux d l).length = l.count DyckStep.U := by
  induction l generalizing d with
  | nil => simp [uDCountsAux]
  | cons s rest ih => cases s <;> simp [uDCountsAux, ih]

private theorem uDCountsAux_ge (d : ℕ) (l : List DyckStep) :
    ∀ x ∈ uDCountsAux d l, d ≤ x := by
  induction l generalizing d with
  | nil => intro x hx; simp [uDCountsAux] at hx
  | cons s rest ih =>
    cases s with
    | U =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_rfl
      · exact ih d x hx'
    | D =>
      intro x hx
      exact le_trans (Nat.le_succ d) (ih (d + 1) x hx)

private theorem uDCountsAux_pairwise_le (d : ℕ) (l : List DyckStep) :
    (uDCountsAux d l).Pairwise (· ≤ ·) := by
  induction l generalizing d with
  | nil => simp [uDCountsAux]
  | cons s rest ih =>
    cases s with
    | U =>
      rw [uDCountsAux, List.pairwise_cons]
      exact ⟨fun x hx ↦ uDCountsAux_ge d rest x hx, ih d⟩
    | D => exact ih (d + 1)

private theorem uDCountsAux_getElem_le :
    ∀ (l : List DyckStep) (d u : ℕ),
      (∀ i, d + (l.take i).count DyckStep.D ≤ u + (l.take i).count DyckStep.U) →
      ∀ (j : ℕ) (hj : j < (uDCountsAux d l).length), (uDCountsAux d l)[j] ≤ u + j
  | [], _, _, _, j, hj => by simp [uDCountsAux] at hj
  | DyckStep.U :: rest, d, u, hbal, j, hj => by
    have hbal_rest : ∀ i, d + (rest.take i).count DyckStep.D ≤
        (u + 1) + (rest.take i).count DyckStep.U := fun i ↦ by
      have hi := hbal (i + 1)
      have hDU : (DyckStep.U == DyckStep.D) = false := rfl
      have hUU : (DyckStep.U == DyckStep.U) = true := rfl
      rw [List.take_succ_cons, List.count_cons, List.count_cons, hDU, hUU] at hi
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
      omega
    cases j with
    | zero =>
      have h0 := hbal 0
      simpa [uDCountsAux] using h0
    | succ j' =>
      have hj' : j' < (uDCountsAux d rest).length := by simpa [uDCountsAux] using hj
      have ih := uDCountsAux_getElem_le rest d (u + 1) hbal_rest j' hj'
      change (uDCountsAux d rest)[j'] ≤ u + (j' + 1)
      omega
  | DyckStep.D :: rest, d, u, hbal, j, hj => by
    have hbal_rest : ∀ i, (d + 1) + (rest.take i).count DyckStep.D ≤
        u + (rest.take i).count DyckStep.U := fun i ↦ by
      have hi := hbal (i + 1)
      have hDD : (DyckStep.D == DyckStep.D) = true := rfl
      have hUD : (DyckStep.D == DyckStep.U) = false := rfl
      rw [List.take_succ_cons, List.count_cons, List.count_cons, hDD, hUD] at hi
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hi
      omega
    have ih := uDCountsAux_getElem_le rest (d + 1) u hbal_rest j (by simpa [uDCountsAux] using hj)
    exact ih

/-- Number of down-steps preceding the $j$-th up-step of a Dyck word ($0$-indexed). -/
def colStart (d : DyckWord) (j : Fin d.semilength) : ℕ :=
  (uDCountsAux 0 d.toList)[j.1]'(by rw [length_uDCountsAux]; exact j.2)

/-- The boundary heights `DyckWord.colStart d` are monotonically non-decreasing. -/
theorem monotone_colStart (d : DyckWord) : Monotone d.colStart := by
  intro i j hij
  have hp := List.pairwise_iff_getElem.mp (uDCountsAux_pairwise_le 0 d.toList)
  by_cases heq : i = j
  · subst heq; exact le_rfl
  · exact hp i.1 j.1 (by rw [length_uDCountsAux]; exact i.2)
      (by rw [length_uDCountsAux]; exact j.2) (lt_of_le_of_ne hij (Fin.val_injective.ne heq))

/-- At every column $j$, the Dyck path stays weakly above the diagonal: `d.colStart j ≤ j.1`. -/
theorem colStart_le (d : DyckWord) (j : Fin d.semilength) : d.colStart j ≤ j.1 := by
  have hle := uDCountsAux_getElem_le d.toList 0 0 (fun i ↦ by
    simpa using d.count_D_le_count_U i) j.1 (by rw [length_uDCountsAux]; exact j.2)
  simpa [colStart] using hle

private def ofColStartsPrefix (b : ℕ → ℕ) (prev : ℕ) : ℕ → List DyckStep
  | 0 => []
  | m + 1 => List.replicate (b 0 - prev) DyckStep.D ++ [DyckStep.U] ++
      ofColStartsPrefix (fun j ↦ b (j + 1)) (b 0) m

private theorem count_U_ofColStartsPrefix (b : ℕ → ℕ) (prev : ℕ) :
    ∀ m, (ofColStartsPrefix b prev m).count DyckStep.U = m
  | 0 => rfl
  | m + 1 => by
    simp [ofColStartsPrefix, List.count_append, List.count_replicate,
      count_U_ofColStartsPrefix (fun j ↦ b (j + 1)) (b 0) m]

private theorem count_D_ofColStartsPrefix :
    ∀ (m : ℕ) (b : ℕ → ℕ) (prev : ℕ), Monotone b → prev ≤ b 0 →
      (ofColStartsPrefix b prev m).count DyckStep.D + prev =
        if m = 0 then prev else b (m - 1)
  | 0, b, prev, _, _ => by simp [ofColStartsPrefix]
  | m + 1, b, prev, hb, hprev => by
    have ih := count_D_ofColStartsPrefix m (fun j ↦ b (j + 1)) (b 0)
      (fun _ _ h ↦ hb (Nat.add_le_add_right h 1)) (hb (Nat.zero_le 1))
    rw [ofColStartsPrefix, List.count_append, List.count_append, List.count_replicate]
    simp only [beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel]
    have hcu : ([DyckStep.U] : List DyckStep).count DyckStep.D = 0 := rfl
    rw [hcu, add_zero]
    cases m with
    | zero =>
      simp only [↓reduceIte] at ih
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h0 : (ofColStartsPrefix (fun j ↦ b (j + 1)) (b 0) 0).count DyckStep.D = 0 := rfl
      rw [h0]; omega
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at ih ⊢
      omega

private theorem bal_ofColStartsPrefix :
    ∀ (m : ℕ) (b : ℕ → ℕ) (prev d0 u0 : ℕ),
      Monotone b → prev ≤ b 0 → (∀ j < m, b j ≤ u0 + j) → d0 ≤ u0 → prev = d0 →
      ∀ i, d0 + ((ofColStartsPrefix b prev m).take i).count DyckStep.D ≤
        u0 + ((ofColStartsPrefix b prev m).take i).count DyckStep.U
  | 0, _, prev, d0, u0, _, _, _, hdu, _, i => by simpa [ofColStartsPrefix] using hdu
  | m + 1, b, prev, d0, u0, hb, hprev, hle, hdu, hpd, i => by
    subst hpd
    let c := b 0 - prev
    have hc_le : prev + c ≤ u0 := by have := hle 0 (Nat.succ_pos m); omega
    rw [ofColStartsPrefix, List.append_assoc]
    by_cases hi1 : i ≤ c
    · rw [List.take_append_of_le_length (by simp [c, hi1])]
      have hcd : ((List.replicate c DyckStep.D).take i).count DyckStep.D ≤ c :=
        (List.count_le_length).trans
          (by rw [List.length_take, List.length_replicate]; exact Nat.min_le_right _ _)
      dsimp only [c] at hcd
      omega
    · have hi1' : c < i := Nat.lt_of_not_ge hi1
      rw [List.take_append, List.take_of_length_le (by simp [c, hi1'.le]),
        List.count_append, List.count_append]
      have hD_rep : (List.replicate c DyckStep.D).count DyckStep.D = c := by
        rw [List.count_replicate]; simp
      have hU_rep : (List.replicate c DyckStep.D).count DyckStep.U = 0 :=
        List.count_eq_zero.mpr fun h ↦ by cases (List.mem_replicate.mp h).2
      rw [hD_rep, hU_rep, List.length_replicate]
      change prev + (c + _) ≤ u0 + (0 + _)
      cases k : i - c with
      | zero => omega
      | succ k' =>
        have htake : ([DyckStep.U] ++
            ofColStartsPrefix (fun j ↦ b (j + 1)) (b 0) m).take (k' + 1) =
            DyckStep.U :: (ofColStartsPrefix (fun j ↦ b (j + 1)) (b 0) m).take k' := by
          simp
        have hUD : (DyckStep.U == DyckStep.D) = false := rfl
        have hUU : (DyckStep.U == DyckStep.U) = true := rfl
        rw [htake, List.count_cons, List.count_cons, hUD, hUU]
        have ih := bal_ofColStartsPrefix m (fun j ↦ b (j + 1)) (b 0) (b 0) (u0 + 1)
          (fun _ _ h ↦ hb (Nat.add_le_add_right h 1)) (hb (Nat.zero_le 1))
          (fun j hj ↦ by have := hle (j + 1) (Nat.succ_lt_succ hj); omega)
          (by have := hle 0 (Nat.succ_pos m); omega) rfl k'
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at *
        omega

private theorem uDCountsAux_ofColStartsPrefix :
    ∀ (m : ℕ) (b : ℕ → ℕ) (prev : ℕ) (tail : List DyckStep),
      Monotone b → prev ≤ b 0 →
      uDCountsAux prev (ofColStartsPrefix b prev m ++ tail) =
        List.ofFn (fun j : Fin m ↦ b j.1) ++
          uDCountsAux (if m = 0 then prev else b (m - 1)) tail
  | 0, _, prev, tail, _, _ => by simp [ofColStartsPrefix]
  | m + 1, b, prev, tail, hb, hprev => by
    rw [ofColStartsPrefix, List.append_assoc, List.append_assoc]
    have hD : ∀ (c : ℕ) (d : ℕ) (l : List DyckStep),
        uDCountsAux d (List.replicate c DyckStep.D ++ l) = uDCountsAux (d + c) l := by
      intro c; induction c with
      | zero => intro d l; simp
      | succ c ihc =>
        intro d l
        rw [List.replicate_succ, List.cons_append, uDCountsAux, ihc]
        congr 1; omega
    rw [hD, show prev + (b 0 - prev) = b 0 by omega, List.singleton_append, uDCountsAux]
    have ih := uDCountsAux_ofColStartsPrefix m (fun j ↦ b (j + 1)) (b 0) tail
      (fun _ _ h ↦ hb (Nat.add_le_add_right h 1)) (hb (Nat.zero_le 1))
    rw [ih]
    cases m with
    | zero =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, tsub_self]
      rfl
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.ofFn_succ (f := fun j : Fin (k + 2) ↦ b j.1), List.cons_append]
      rfl

/-- Construct the unique Dyck word of semilength $n$ with prescribed column boundary heights
$a(0) \le a(1) \le \dots \le a(n-1)$ satisfying $a(j) \le j$. -/
def ofColStarts {n : ℕ} (a : Fin n → ℕ) (hmono : Monotone a) (hle : ∀ j : Fin n, a j ≤ j.1) :
    DyckWord :=
  let b : ℕ → ℕ := fun j ↦ if h : j < n then a ⟨j, h⟩ else n
  let last : ℕ := if h : 0 < n then a ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
  have hb_mono : Monotone b := by
    intro i j hij
    dsimp only [b]
    split_ifs with hi hj hj
    · exact hmono (Fin.mk_le_mk.mpr hij)
    · exact (hle ⟨i, hi⟩).trans hi.le
    · exact absurd (lt_of_le_of_lt hij hj) hi
    · exact le_rfl
  have hlast_le : last ≤ n := by
    dsimp only [last]
    split_ifs with hn
    · exact (hle ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩).trans (Nat.sub_le n 1)
    · exact Nat.zero_le n
  have hb0 : 0 ≤ b 0 := Nat.zero_le _
  { toList := ofColStartsPrefix b 0 n ++ List.replicate (n - last) DyckStep.D
    count_U_eq_count_D := by
      have hU_rep : (List.replicate (n - last) DyckStep.D).count DyckStep.U = 0 :=
        List.count_eq_zero.mpr fun h ↦ by cases (List.mem_replicate.mp h).2
      have hcd := count_D_ofColStartsPrefix n b 0 hb_mono hb0
      have hlast_eq : (if n = 0 then 0 else b (n - 1)) = last := by
        cases n with
        | zero => rfl
        | succ m => simp [b, last]
      rw [List.count_append, List.count_append, count_U_ofColStartsPrefix, hU_rep, add_zero,
        List.count_replicate]
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hlast_eq] at hcd
      omega
    count_D_le_count_U := fun i ↦ by
      by_cases hi : i ≤ (ofColStartsPrefix b 0 n).length
      · rw [List.take_append_of_le_length hi]
        simpa using bal_ofColStartsPrefix n b 0 0 0 hb_mono hb0 (fun j hj ↦ by
          simpa [b, hj] using hle ⟨j, hj⟩) le_rfl rfl i
      · have hi' : (ofColStartsPrefix b 0 n).length ≤ i := le_of_not_ge hi
        rw [List.take_append, List.take_of_length_le hi', List.count_append,
          List.count_append]
        have hU_rep : ((List.replicate (n - last) DyckStep.D).take
            (i - (ofColStartsPrefix b 0 n).length)).count DyckStep.U = 0 :=
          List.count_eq_zero.mpr fun h ↦ by
            have := List.mem_of_mem_take h
            cases (List.mem_replicate.mp this).2
        have hD_rep : ((List.replicate (n - last) DyckStep.D).take
            (i - (ofColStartsPrefix b 0 n).length)).count DyckStep.D ≤ n - last :=
          (List.count_le_length).trans
            (by rw [List.length_take, List.length_replicate]; exact Nat.min_le_right _ _)
        have hcd := count_D_ofColStartsPrefix n b 0 hb_mono hb0
        have hlast_eq : (if n = 0 then 0 else b (n - 1)) = last := by
          cases n with
          | zero => rfl
          | succ m => simp [b, last]
        rw [hlast_eq] at hcd
        rw [count_U_ofColStartsPrefix, hU_rep, add_zero]
        omega }

@[simp, grind =]
theorem semilength_ofColStarts {n : ℕ} (a : Fin n → ℕ) (hmono : Monotone a)
    (hle : ∀ j : Fin n, a j ≤ j.1) : (ofColStarts a hmono hle).semilength = n := by
  have hU : (List.replicate (n - if h : 0 < n then a ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0)
      DyckStep.D).count DyckStep.U = 0 :=
    List.count_eq_zero.mpr fun h ↦ by cases (List.mem_replicate.mp h).2
  rw [semilength, ofColStarts, List.count_append, count_U_ofColStartsPrefix, hU, Nat.add_zero]

@[simp, grind =]
theorem colStart_ofColStarts {n : ℕ} (a : Fin n → ℕ) (hmono : Monotone a)
    (hle : ∀ j : Fin n, a j ≤ j.1) (j : Fin (ofColStarts a hmono hle).semilength) :
    (ofColStarts a hmono hle).colStart j =
      a ⟨j.1, Nat.lt_of_lt_of_eq j.2 (semilength_ofColStarts a hmono hle)⟩ := by
  let b : ℕ → ℕ := fun k ↦ if h : k < n then a ⟨k, h⟩ else n
  have hb_mono : Monotone b := by
    intro x y hxy; dsimp only [b]; split_ifs with hx hy hy
    · exact hmono (Fin.mk_le_mk.mpr hxy)
    · exact (hle ⟨x, hx⟩).trans hx.le
    · exact absurd (lt_of_le_of_lt hxy hy) hx
    · exact le_rfl
  have huf := uDCountsAux_ofColStartsPrefix n b 0
    (List.replicate (n - if h : 0 < n then a ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0) DyckStep.D)
    hb_mono (Nat.zero_le _)
  have huD_nil : ∀ (c d : ℕ), uDCountsAux d (List.replicate c DyckStep.D) = [] := by
    intro c; induction c with
    | zero => intro d; rfl
    | succ c ihc => intro d; rw [List.replicate_succ, uDCountsAux, ihc]
  rw [huD_nil, List.append_nil] at huf
  have hj : j.1 < n := Nat.lt_of_lt_of_eq j.2 (semilength_ofColStarts a hmono hle)
  have hget := congrArg (fun l : List ℕ ↦ l[j.1]?) huf
  rw [List.getElem?_eq_getElem (by rw [length_uDCountsAux]; exact j.2),
    List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hj), List.getElem_ofFn] at hget
  have heq : (uDCountsAux 0 (ofColStarts a hmono hle).toList)[j.1]'(by
      rw [length_uDCountsAux]; exact j.2) = b j.1 :=
    Option.some.inj hget
  change (uDCountsAux 0 (ofColStarts a hmono hle).toList)[j.1]'_ = a ⟨j.1, hj⟩
  rw [heq]
  simp [b, hj]

/-- The **incomparability graph** $G(d)$ of a Dyck word $d$ on vertices $\mathrm{Fin}\,n$, where
$i < j$ are adjacent iff the $(i, j)$ cell lies below the Dyck path (`d.colStart j ≤ i`). -/
def incompGraph (d : DyckWord) : SimpleGraph (Fin d.semilength) where
  Adj i j := (i < j ∧ d.colStart j ≤ i.1) ∨ (j < i ∧ d.colStart i ≤ j.1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

/-- Explicit adjacency criterion for `DyckWord.incompGraph`. -/
theorem incompGraph_adj (d : DyckWord) (i j : Fin d.semilength) :
    d.incompGraph.Adj i j ↔
      (i < j ∧ d.colStart j ≤ i.1) ∨ (j < i ∧ d.colStart i ≤ j.1) :=
  Iff.rfl

/-- Every Dyck word incomparability graph $G(d)$ is a natural unit-interval graph. -/
theorem isNaturalUnitInterval_incompGraph (d : DyckWord) :
    d.incompGraph.IsNaturalUnitInterval :=
  SimpleGraph.isNaturalUnitInterval_iff.mpr fun u v w huv hvw hadj ↦ by
    rcases hadj with ⟨_, hwu⟩ | ⟨hwu, _⟩
    · have hvu : d.colStart v ≤ u.1 := le_trans (d.monotone_colStart hvw.le) hwu
      have hwv : d.colStart w ≤ v.1 := le_trans hwu huv.le
      exact ⟨Or.inl ⟨huv, hvu⟩, Or.inl ⟨hvw, hwv⟩⟩
    · exact absurd (lt_trans huv hvw) (lt_asymm hwu)

end DyckWord

namespace SimpleGraph

/-- **Shareshian--Wachs $e$-positivity conjecture**: for every Dyck word $d$, the chromatic
quasisymmetric function $X_{G(d)}(\mathbf{x}; q)$ expands with coefficients in $\mathbb{N}[q]$ in
the elementary symmetric basis $\{e_\mu\}$. -/
def ShareshianWachsConjecture : Prop :=
  ∀ (d : DyckWord) (μ : d.semilength.Partition) (k : ℕ),
    0 ≤ ((TauCeti.stableEsymmBasis (Polynomial ℤ) d.semilength).repr
      ((d.isNaturalUnitInterval_incompGraph.chromaticSymFun
        (Polynomial ℤ) Polynomial.X) d.semilength) μ).coeff k

/-- Definitional expansion of `SimpleGraph.ShareshianWachsConjecture`. -/
theorem shareshianWachsConjecture_def :
    ShareshianWachsConjecture =
      ∀ (d : DyckWord) (μ : d.semilength.Partition) (k : ℕ),
        0 ≤ ((TauCeti.stableEsymmBasis (Polynomial ℤ) d.semilength).repr
          ((d.isNaturalUnitInterval_incompGraph.chromaticSymFun
            (Polynomial ℤ) Polynomial.X) d.semilength) μ).coeff k :=
  (rfl)

/-- **Stanley--Stembridge $e$-positivity conjecture**: for every Dyck word $d$, the chromatic
symmetric function $X_{G(d)}(\mathbf{x})$ expands with non-negative integer coefficients in the
elementary symmetric basis $\{e_\mu\}$. -/
def StanleyStembridgeConjecture : Prop :=
  ∀ (d : DyckWord) (μ : d.semilength.Partition),
    0 ≤ (TauCeti.stableEsymmBasis ℤ d.semilength).repr
      ((d.isNaturalUnitInterval_incompGraph.chromaticSymFun ℤ 1) d.semilength) μ

/-- Definitional expansion of `SimpleGraph.StanleyStembridgeConjecture`. -/
theorem stanleyStembridgeConjecture_def :
    StanleyStembridgeConjecture =
      ∀ (d : DyckWord) (μ : d.semilength.Partition),
        0 ≤ (TauCeti.stableEsymmBasis ℤ d.semilength).repr
          ((d.isNaturalUnitInterval_incompGraph.chromaticSymFun ℤ 1) d.semilength) μ :=
  (rfl)

private theorem directSum_of_eq_of_apply {R : Type*} [CommRing R] {k m : ℕ} (hk : k = m)
    (x : TauCeti.stableSymmetricSubmodule R k) :
    (DirectSum.of _ k x : TauCeti.SymmetricFunction R) =
      DirectSum.of _ m ((DirectSum.of _ k x : TauCeti.SymmetricFunction R) m) := by
  subst hk
  rw [DirectSum.of_eq_same]

/-- The Shareshian--Wachs conjecture implies the Stanley--Stembridge conjecture upon setting
$q = 1$. -/
theorem shareshianWachsConjecture_implies_stanleyStembridgeConjecture
    (hSW : ShareshianWachsConjecture) : StanleyStembridgeConjecture := by
  intro d μ
  let ev1 : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 1
  have hsym :
      TauCeti.SymmetricFunction.mapSymFun ev1
          (d.isNaturalUnitInterval_incompGraph.chromaticSymFun (Polynomial ℤ) Polynomial.X) =
        d.isNaturalUnitInterval_incompGraph.chromaticSymFun ℤ 1 := by
    refine TauCeti.SymmetricFunction.ext_specialization fun M ↦ ?_
    simp [ev1, map_chromaticQuasisymPoly]
  have hof :
      d.isNaturalUnitInterval_incompGraph.chromaticSymFun (Polynomial ℤ) Polynomial.X =
        DirectSum.of _ d.semilength
          ((d.isNaturalUnitInterval_incompGraph.chromaticSymFun
            (Polynomial ℤ) Polynomial.X) d.semilength) := by
    rw [IsNaturalUnitInterval.chromaticSymFun_def]
    exact directSum_of_eq_of_apply (Fintype.card_fin d.semilength) _
  have hdeg :
      ((TauCeti.SymmetricFunction.mapSymFun ev1
        (DirectSum.of _ d.semilength
          ((d.isNaturalUnitInterval_incompGraph.chromaticSymFun
            (Polynomial ℤ) Polynomial.X) d.semilength))) d.semilength) =
        (d.isNaturalUnitInterval_incompGraph.chromaticSymFun ℤ 1) d.semilength := by
    rw [← hof]
    exact congrArg (fun x : TauCeti.SymmetricFunction ℤ ↦ x d.semilength) hsym
  rw [← hdeg, TauCeti.SymmetricFunction.stableEsymmBasis_repr_mapSymFun]
  change ((TauCeti.stableEsymmBasis (Polynomial ℤ) d.semilength).repr
    ((d.isNaturalUnitInterval_incompGraph.chromaticSymFun
      (Polynomial ℤ) Polynomial.X) d.semilength) μ).eval 1 ≥ 0
  rw [Polynomial.eval_eq_sum]
  exact Finset.sum_nonneg fun k _ ↦ by
    simpa using hSW d μ k

end SimpleGraph
