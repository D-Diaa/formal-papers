/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.EisensteinLatticeExtraction
public import PaperLib.NumberTheory.ReducibleGMARibetExtension.PadicSemidirectCharacters
public import Mathlib.Topology.Instances.Matrix

import PaperLib.NumberTheory.ReducibleGMARibetExtension.ProfiniteGMAWitness
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

/-!
# Profinite Semidirect GMA Cohomology and $p$-adic Submodule Trivialization

Establishes two results on $p$-adic generalized matrix algebras (GMAs) and profinite semidirect
Galois cohomology, proved under standard Lean axioms:

1. **Finite faithful $p$-adic submodule isomorphism**
   (`padicSubmodule_linearEquiv_padicInt_of_finite_faithful`): every finitely generated faithful
   `ℤ_[p]`-submodule `B ≤ ℚ_[p]` is `ℤ_[p]`-linearly equivalent to `ℤ_[p]` via continuous
   scaling by `d / c` (`c ≠ 0`).
2. **Simultaneous mod-`p^m` and divisible profinite semidirect GMA cohomology**
   (`profiniteSemidirectGMA_mod_cohomology`): for every odd prime `p`, exponent `m ≥ 1`, and prime
   `ℓ ≡ 1 [MOD p ^ m]`, constructs a profinite topological group
   `G ≃* (Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ)` with `1`-dimensional
   characters `ρ₁ = 1` and `ρ₂ = legendreSym ℓ` over `ℤ_[p]` and their mod-`p ^ m` reductions
   `ρ₁_mod, ρ₂_mod` over `ZMod (p ^ m)`, a `ℤ_[p]`-GMA surjection matching a continuous
   irreducible `2`-dimensional `ℚ_[p]`-representation, and simultaneous injective
   `ZMod (p ^ m) →+ H¹` embeddings in algebraic `FirstCohomology`, profinite
   `TauCeti.ContCohomology.H1`, and condensed `continuousCohomology 1` for both
   `BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))` and
   `BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])`.

## Main results

* `PaperLib.NumberTheory.GaloisDeformation.padicSubmodule_linearEquiv_padicInt_of_finite_faithful`
* `PaperLib.NumberTheory.GaloisDeformation.profiniteSemidirectGMA_mod_cohomology`

## References

* K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. 34 (1976), 151–162 (DOI: 10.1007/bf01403065).
* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324, Société Mathématique de France, 2009 (DOI: 10.24033/ast.782).
* G. Cornell, J. H. Silverman, and G. Stevens (eds.), *Modular Forms and Fermat's Last Theorem*,
  Springer, 1997 (ISBN: 978-0-387-98998-3; DOI: 10.1007/978-1-4612-1974-3).
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer, 1997 (ISBN: 978-0-387-94762-4; DOI: 10.1007/978-1-4612-1934-7).
-/

open IsLocalRing Matrix NumberTheory
open scoped MonoidAlgebra TensorProduct
open _root_.GaloisDeformation
open Representation (ofMatrixGL)

namespace PaperLib.NumberTheory.GaloisDeformation

/-- **Finite Faithful $p$-adic Submodule Isomorphism** (`lem:gd_psc_padic_submodule`): any finite
faithful `ℤ_[p]`-submodule `B ≤ ℚ_[p]` is `ℤ_[p]`-linearly equivalent to `ℤ_[p]` via continuous
scaling by `d / c` (`c ≠ 0`) in `ℚ_[p]`. -/
public theorem padicSubmodule_linearEquiv_padicInt_of_finite_faithful {p : ℕ} [Fact p.Prime]
    (B : Submodule ℤ_[p] ℚ_[p]) [hfin : Module.Finite ℤ_[p] B]
    [hfaith : FaithfulSMul ℤ_[p] B] :
    ∃ (eB : B ≃ₗ[ℤ_[p]] ℤ_[p]) (d c : ℚ_[p]), c ≠ 0 ∧
      ∀ x : B, ((eB x : ℤ_[p]) : ℚ_[p]) = (d / c) * (x : ℚ_[p]) := by
  obtain ⟨S, hS⟩ := Module.finite_def.mp hfin
  have hfrac : ∀ s : B, ∃ a : ℤ_[p], ∃ b : nonZeroDivisors ℤ_[p],
      (s : ℚ_[p]) = (a : ℚ_[p]) / ((b : ℤ_[p]) : ℚ_[p]) := fun s ↦ by
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) (K := ℚ_[p]) s.1
    exact ⟨x, ⟨y, hy⟩, by simpa [PadicInt.algebraMap_apply] using hxy.symm⟩
  choose a b hab using hfrac
  let D : ℤ_[p] := ∏ s ∈ S, (b s : ℤ_[p])
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦
    nonZeroDivisors.ne_zero (b s).2
  have hmem_D : ∀ x : B, (D : ℚ_[p]) * (x : ℚ_[p]) ∈ Set.range (algebraMap ℤ_[p] ℚ_[p]) := by
    intro x
    have hx : x ∈ Submodule.span ℤ_[p] (S : Set B) := by rw [hS]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      have hy' : y ∈ S := Finset.mem_coe.mp hy
      have hdiv : (b y : ℤ_[p]) ∣ D := Finset.dvd_prod_of_mem _ hy'
      obtain ⟨k, hk⟩ := hdiv
      refine ⟨a y * k, ?_⟩
      have hb0 : ((b y : ℤ_[p]) : ℚ_[p]) ≠ 0 := by
        rw [PadicInt.coe_ne_zero]; exact nonZeroDivisors.ne_zero (b y).2
      rw [PadicInt.algebraMap_apply, PadicInt.coe_mul, hab y, hk, PadicInt.coe_mul]
      field_simp [hb0]
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨ru, hru⟩ := hu; obtain ⟨rv, hrv⟩ := hv
      refine ⟨ru + rv, ?_⟩
      simp only [Submodule.coe_add, mul_add, map_add, hru, hrv]
    | smul r u _ hu =>
      obtain ⟨ru, hru⟩ := hu
      refine ⟨r * ru, ?_⟩
      simp only [SetLike.val_smul, Algebra.smul_def, PadicInt.algebraMap_apply, map_mul, hru]
      ring
  let mulD : B →ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := fun x ↦ Classical.choose (hmem_D x)
      map_add' := fun u v ↦ IsFractionRing.injective ℤ_[p] ℚ_[p] (by
        rw [map_add, Classical.choose_spec (hmem_D (u + v)),
          Classical.choose_spec (hmem_D u), Classical.choose_spec (hmem_D v)]
        simp only [Submodule.coe_add, mul_add])
      map_smul' := fun r u ↦ IsFractionRing.injective ℤ_[p] ℚ_[p] (by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, Classical.choose_spec (hmem_D (r • u)),
          Classical.choose_spec (hmem_D u)]
        simp only [SetLike.val_smul, Algebra.smul_def, PadicInt.algebraMap_apply]
        ring) }
  have hmulD_inj : Function.Injective mulD := fun u v huv ↦ Subtype.ext (by
    have hu := Classical.choose_spec (hmem_D u)
    have hv := Classical.choose_spec (hmem_D v)
    change algebraMap ℤ_[p] ℚ_[p] (mulD u) = _ at hu
    change algebraMap ℤ_[p] ℚ_[p] (mulD v) = _ at hv
    have hD_Q : (D : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hD0
    exact mul_left_cancel₀ hD_Q
      (hu.symm.trans ((congrArg (algebraMap ℤ_[p] ℚ_[p]) huv).trans hv)))
  have hB_nontriv : Nontrivial B := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    exact one_ne_zero
      (hfaith.eq_of_smul_eq_smul fun _ ↦ Subsingleton.elim _ _ : (1 : ℤ_[p]) = 0)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : B)
  have hrange_ne : LinearMap.range mulD ≠ ⊥ := by
    intro hbot
    have h0 : mulD x₀ = 0 := by
      have hmem : mulD x₀ ∈ (⊥ : Ideal ℤ_[p]) := hbot ▸ ⟨x₀, rfl⟩
      simpa using hmem
    exact hx₀ (hmulD_inj (h0.trans (map_zero mulD).symm))
  obtain ⟨c, hc⟩ := IsPrincipalIdealRing.principal (LinearMap.range mulD)
  have hc0 : c ≠ 0 := fun h0 ↦ hrange_ne (by
    rw [hc, h0, Ideal.submodule_span_eq, Ideal.span_singleton_zero])
  have hdiv_c : ∀ x : B, c ∣ mulD x := fun x ↦ by
    have hmem : mulD x ∈ Ideal.span {c} := by
      rw [← Ideal.submodule_span_eq, ← hc]; exact ⟨x, rfl⟩
    exact Ideal.mem_span_singleton.mp hmem
  let eB : B ≃ₗ[ℤ_[p]] ℤ_[p] :=
    { toFun := fun x ↦ Classical.choose (hdiv_c x)
      invFun := fun r ↦ Classical.choose (show c * r ∈ LinearMap.range mulD from by
        rw [hc, Ideal.submodule_span_eq, Ideal.mem_span_singleton]
        exact dvd_mul_right c r)
      map_add' := fun u v ↦ mul_left_cancel₀ hc0 (by
        calc c * Classical.choose (hdiv_c (u + v)) = mulD (u + v) :=
              (Classical.choose_spec (hdiv_c (u + v))).symm
          _ = mulD u + mulD v := map_add mulD u v
          _ = c * Classical.choose (hdiv_c u) + c * Classical.choose (hdiv_c v) := by
              rw [← Classical.choose_spec (hdiv_c u), ← Classical.choose_spec (hdiv_c v)]
          _ = c * (Classical.choose (hdiv_c u) + Classical.choose (hdiv_c v)) := by ring)
      map_smul' := fun r u ↦ mul_left_cancel₀ hc0 (by
        rw [RingHom.id_apply, smul_eq_mul]
        calc c * Classical.choose (hdiv_c (r • u)) = mulD (r • u) :=
              (Classical.choose_spec (hdiv_c (r • u))).symm
          _ = r * mulD u := by rw [map_smul, smul_eq_mul]
          _ = r * (c * Classical.choose (hdiv_c u)) := by
              rw [← Classical.choose_spec (hdiv_c u)]
          _ = c * (r * Classical.choose (hdiv_c u)) := by ring)
      left_inv := fun u ↦ hmulD_inj (by
        have h1 := Classical.choose_spec
          (show c * (Classical.choose (hdiv_c u)) ∈ LinearMap.range mulD from by
            rw [hc, Ideal.submodule_span_eq, Ideal.mem_span_singleton]; exact dvd_mul_right c _)
        rw [h1, ← Classical.choose_spec (hdiv_c u)])
      right_inv := fun r ↦ mul_left_cancel₀ hc0 (by
        have h1 := Classical.choose_spec (show c * r ∈ LinearMap.range mulD from by
          rw [hc, Ideal.submodule_span_eq, Ideal.mem_span_singleton]; exact dvd_mul_right c r)
        rw [← Classical.choose_spec (hdiv_c _), h1]) }
  refine ⟨eB, (D : ℚ_[p]), (c : ℚ_[p]), PadicInt.coe_ne_zero.mpr hc0, fun x ↦ ?_⟩
  have hspec := Classical.choose_spec (hdiv_c x)
  have hxQ := Classical.choose_spec (hmem_D x)
  have hc_Q : (c : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hc0
  have hmul : (c : ℚ_[p]) * ((eB x : ℤ_[p]) : ℚ_[p]) = (D : ℚ_[p]) * (x : ℚ_[p]) := by
    change (c : ℚ_[p]) * ((Classical.choose (hdiv_c x) : ℤ_[p]) : ℚ_[p]) = _
    rw [← PadicInt.coe_mul, ← hspec]
    simpa [mulD, PadicInt.algebraMap_apply] using hxQ
  have hdiv := (eq_div_iff_mul_eq hc_Q).mpr (by rw [mul_comm, hmul])
  rw [hdiv]; ring

/-- **Profinite Semidirect GMA Mod-`p^m` and Divisible Cohomology Embeddings**
(`thm:gd_psc_mod_cohomology`): for every odd prime `p`, exponent `m ≥ 1`, and prime
`ℓ ≡ 1 [MOD p ^ m]`, yields a profinite topological group
`G ≃* (Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ)` with `1`-dimensional
characters `ρ₁ = 1` and `ρ₂ = legendreSym ℓ` over `ℤ_[p]` and their mod-`p^m` reductions
`ρ₁_mod, ρ₂_mod` over `ZMod (p ^ m)`, a `ℤ_[p]`-GMA surjection matching a continuous
irreducible `2`-dimensional `ℚ_[p]`-representation, and simultaneous injective
`ZMod (p ^ m) →+ H¹` embeddings in algebraic `FirstCohomology`, profinite
`TauCeti.ContCohomology.H1`, and condensed `continuousCohomology 1` for both
`BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))` and
`BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])`. -/
public theorem profiniteSemidirectGMA_mod_cohomology
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {m : ℕ} (hm : 1 ≤ m) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ℓ ≡ 1 [MOD p ^ m]) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (e : G ≃* (Multiplicative ℤ_[p] ⋊[legendrePadicMulAut p ℓ] (ZMod ℓ)ˣ)),
      Continuous (fun g : G ↦ (e g).left) ∧
      Continuous (fun x : Multiplicative ℤ_[p] ↦ e.symm ⟨x, 1⟩) ∧
      ∃ (B C : Submodule ℤ_[p] ℚ_[p])
        (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ_[p] ℚ_[p]))
        (_ : Module.Finite ℤ_[p] B) (_ : FaithfulSMul ℤ_[p] B)
        (I : Ideal ℤ_[p]) (_ : reducibilityIdeal B C ≤ I)
        (π : (ℤ_[p] ⧸ I) →ₐ[ℤ_[p]] (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m))
        (ρ : G →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ)
        (ρ_Q : G →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[p])
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[p])
        (ρ₁_mod ρ₂_mod : G →* Matrix.GeneralLinearGroup (Fin 1) (ZMod (p ^ m))),
        Continuous (fun g : G ↦ (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[p])) ∧
        (ofMatrixGL ρ_Q).IsIrreducible ∧
        (∀ (g : G) (i j : Fin 1 ⊕ Fin 1),
          (ρ g).1.1 i j =
            (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[p]) (finSumFinEquiv i) (finSumFinEquiv j)) ∧
        Function.Surjective (MonoidAlgebra.lift ℤ_[p] (blockGMA (Fin 1) (Fin 1) B C hBC) G
          ((Units.coeHom (blockGMA (Fin 1) (Fin 1) B C hBC)).comp ρ)) ∧
        (∀ g : G, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0 = 1) ∧
        (∀ g : G, (ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0 =
          (legendreSym ℓ (((e g).right : ZMod ℓ).val : ℤ) : ℤ_[p])) ∧
        (∀ g : G, (ρ₁_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0 = 1) ∧
        (∀ g : G, (ρ₂_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0 =
          (legendreSym ℓ (((e g).right : ZMod ℓ).val : ℤ) : ZMod (p ^ m))) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) ‹_› (ρ g).1 a b) =
            (dvrModRep m ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[p] ℚ_[p]) ‹_› (ρ g).1 a b) =
            (dvrModRep m ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m)) a b) ∧
        (∃ g₁ : ZMod (p ^ m) →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))),
          Function.Injective g₁) ∧
        (∃ f₁ : ZMod (p ^ m) →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])),
          Function.Injective f₁) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)))],
            (∃ g₂ : ZMod (p ^ m) →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))),
              Function.Injective g₂) ∧
            (∃ g₃ : ZMod (p ^ m) →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)))),
              Function.Injective g₃))) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))],
            (∃ f₂ : ZMod (p ^ m) →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p])),
              Function.Injective f₂) ∧
            (∃ f₃ : ZMod (p ^ m) →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[p] ℚ_[p]))),
              Function.Injective f₃))) := by
  obtain ⟨G, grpG, topG, tgrpG, cmpG, t2G, tdG, e, hcontL, hcont_inl, B, C, hBC, hBfin, hBfaith,
    I, hI, π, ρ, ρ_Q, ρ₁, ρ₂, hcontQ, hirrQ, hcompatGMA, hsurj, hρ1_eq, hρ2_eq, hdiag₁, hdiag₂,
    ⟨f₁, hf₁⟩, hdivCont⟩ := profiniteSemidirectGMA_witness hp2 hm hℓ
  have hI_eq : maximalIdeal ℤ_[p] ^ m = Ideal.span {(p : ℤ_[p]) ^ m} := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
  let Q := ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ m
  let eMod : Q ≃+* ZMod (p ^ m) :=
    (Ideal.quotEquivOfEq hI_eq).trans (PadicInt.quotientSpanPowEquivZMod (p := p) m)
  let qToZMod : ℤ_[p] →+* ZMod (p ^ m) :=
    eMod.toRingHom.comp (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m))
  have hqToZMod_eq : ∀ r : ℤ_[p], qToZMod r = PadicInt.toZModPow m r := fun r ↦ by
    dsimp [qToZMod, eMod]
    change PadicInt.quotientSpanPowEquivZMod m
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ m}) r) =
      PadicInt.toZModPow m r
    exact PadicInt.quotientSpanPowEquivZMod_mk m r
  let ρ₁_mod : G →* Matrix.GeneralLinearGroup (Fin 1) (ZMod (p ^ m)) :=
    (Matrix.GeneralLinearGroup.map qToZMod).comp ρ₁
  let ρ₂_mod : G →* Matrix.GeneralLinearGroup (Fin 1) (ZMod (p ^ m)) :=
    (Matrix.GeneralLinearGroup.map qToZMod).comp ρ₂
  have hρ1_mod_eq : ∀ g : G, (ρ₁_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0 = 1 := by
    intro g; change qToZMod ((ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0) = 1
    rw [hρ1_eq g, map_one]
  have hρ2_mod_eq : ∀ g : G, (ρ₂_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0 =
      (legendreSym ℓ (((e g).right : ZMod ℓ).val : ℤ) : ZMod (p ^ m)) := by
    intro g; change qToZMod ((ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0) = _
    rw [hρ2_eq g, map_intCast]
  let _ : Algebra ℤ_[p] (ZMod (p ^ m)) :=
    (eMod.toRingHom.comp (π.toRingHom.comp (Ideal.Quotient.mk I))).toAlgebra
  have hcomp_mk : ∀ r : ℤ_[p],
      algebraMap ℤ_[p] (ZMod (p ^ m)) r = qToZMod r := fun r ↦ by
    change eMod (π (Ideal.Quotient.mk I r)) = eMod (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m) r)
    rw [← Ideal.Quotient.algebraMap_eq, π.commutes, Ideal.Quotient.algebraMap_eq]
  have hIQ : ∀ r ∈ I, algebraMap ℤ_[p] (ZMod (p ^ m)) r = 0 := fun r hr ↦ by
    change eMod (π (Ideal.Quotient.mk I r)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero, map_zero]
  obtain ⟨eB, dB, cB, hcB0, heB_coe⟩ :=
    padicSubmodule_linearEquiv_padicInt_of_finite_faithful B
  let φ₀ : B →ₗ[ℤ_[p]] ZMod (p ^ m) :=
    { toFun := fun b ↦ qToZMod (eB b)
      map_add' := fun b₁ b₂ ↦ by rw [map_add, map_add]
      map_smul' := fun r b ↦ by
        rw [RingHom.id_apply, map_smul, smul_eq_mul, map_mul, Algebra.smul_def, hcomp_mk] }
  let lineMod : ZMod (p ^ m) →ₗ[ℤ_[p]] (B →ₗ[ℤ_[p]] ZMod (p ^ m)) :=
    { toFun := fun z ↦ z • φ₀
      map_add' := fun _ _ ↦ add_smul _ _ φ₀
      map_smul' := fun r z ↦ by
        ext b
        change (r • z) * φ₀ b = r • (z * φ₀ b)
        rw [← algebraMap_smul (ZMod (p ^ m)) r z, Algebra.smul_def, mul_assoc,
          ← Algebra.smul_def, algebraMap_smul] }
  have hline_inj : Function.Injective lineMod := fun z₁ z₂ hz ↦ by
    have h1 := LinearMap.congr_fun hz (eB.symm 1)
    have hφ1 : φ₀ (eB.symm 1) = 1 := by
      dsimp [φ₀]; rw [LinearEquiv.apply_symm_apply, map_one]
    change z₁ * φ₀ (eB.symm 1) = z₂ * φ₀ (eB.symm 1) at h1
    rwa [hφ1, mul_one, mul_one] at h1
  have hEq₁ : ∀ (g : G) (a b : Fin 1),
      (blockGMADiagLeftRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ g :
        Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) a b =
        (ρ₁_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) a b := fun g a b ↦ by
    fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
    rw [coe_blockGMADiagLeftRep]
    change eMod (π (Ideal.Quotient.mk I (blockGMADiagLeft (ρ g).1 0 0))) =
      eMod (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m)
        ((ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0))
    rw [← blockGMADiagLeftMod_apply (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI, hdiag₁ g 0 0]
    rfl
  have hEq₂ : ∀ (g : G) (a b : Fin 1),
      (blockGMADiagRightRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ g :
        Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) a b =
        (ρ₂_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) a b := fun g a b ↦ by
    fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
    rw [coe_blockGMADiagRightRep]
    change eMod (π (Ideal.Quotient.mk I (blockGMADiagRight (ρ g).1 0 0))) =
      eMod (Ideal.Quotient.mk (maximalIdeal ℤ_[p] ^ m)
        ((ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[p]) 0 0))
    rw [← blockGMADiagRightMod_apply (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI, hdiag₂ g 0 0]
    rfl
  let eCongr := firstCohomologyBlockAdjointCongrOfEq (R := ℤ_[p]) hEq₁ hEq₂ (ZMod (p ^ m))
  let g₁_lin : ZMod (p ^ m) →ₗ[ℤ_[p]]
      NumberTheory.FirstCohomology G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))) :=
    eCongr.toLinearMap.comp ((gmaCocycleClass (ZMod (p ^ m))
      (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ).comp lineMod)
  have hg₁_inj : Function.Injective g₁_lin :=
    eCongr.injective.comp ((gmaCocycleClass_injective (M := ZMod (p ^ m))
      (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ hsurj).comp hline_inj)
  have hcont_upper : Continuous (fun g : G ↦ eB (blockGMAUpperRight (ρ g).1 0 0)) := by
    rw [PadicInt.isEmbedding_coe_ringHom.continuous_iff]
    change Continuous (fun g : G ↦ ((eB (blockGMAUpperRight (ρ g).1 0 0) : ℤ_[p]) : ℚ_[p]))
    have heq : (fun g : G ↦ ((eB (blockGMAUpperRight (ρ g).1 0 0) : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ (dB / cB) * (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1 := by
      funext g
      rw [heB_coe, coe_blockGMAUpperRight, hcompatGMA g (Sum.inl 0) (Sum.inr 0)]
      rfl
    rw [heq]
    exact continuous_const.mul ((continuous_apply 1).comp ((continuous_apply 0).comp hcontQ))
  have hcont_diagR : Continuous (fun g : G ↦ blockGMADiagRight (ρ g).1 0 0) := by
    rw [PadicInt.isEmbedding_coe_ringHom.continuous_iff]
    change Continuous (fun g : G ↦ ((blockGMADiagRight (ρ g).1 0 0 : ℤ_[p]) : ℚ_[p]))
    have heq : (fun g : G ↦ ((blockGMADiagRight (ρ g).1 0 0 : ℤ_[p]) : ℚ_[p])) =
        fun g ↦ (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1 := by
      funext g
      rw [← PadicInt.algebraMap_apply, algebraMap_blockGMADiagRight,
        hcompatGMA g (Sum.inr 0) (Sum.inr 0)]
      rfl
    rw [heq]
    exact (continuous_apply 1).comp ((continuous_apply 1).comp hcontQ)
  have hcont_ρ2mod : Continuous
      (fun g : G ↦ (ρ₂_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0) := by
    have heq : (fun g : G ↦ (ρ₂_mod g : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0) =
        fun g ↦ PadicInt.toZModPow m (blockGMADiagRight (ρ g).1 0 0) := by
      funext g
      rw [← hEq₂ g 0 0, coe_blockGMADiagRightRep, hcomp_mk, hqToZMod_eq]
    rw [heq]
    exact (PadicInt.continuous_toZModPow m).comp hcont_diagR
  refine ⟨G, grpG, topG, tgrpG, cmpG, t2G, tdG, e, hcontL, hcont_inl, B, C, hBC, hBfin, hBfaith,
    I, hI, π, ρ, ρ_Q, ρ₁, ρ₂, ρ₁_mod, ρ₂_mod, hcontQ, hirrQ, hcompatGMA, hsurj, hρ1_eq, hρ2_eq,
    hρ1_mod_eq, hρ2_mod_eq, hdiag₁, hdiag₂, ⟨g₁_lin.toAddMonoidHom, hg₁_inj⟩,
    ⟨f₁, hf₁⟩, ?_, hdivCont⟩
  intro _ _
  have hcontSMul_mod : ContinuousSMul G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))) := by
    refine ⟨?_⟩
    have hact : (fun q : G × BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)) ↦ q.1 • q.2) =
        fun q ↦ BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦
          ((ρ₂_mod q.1⁻¹ : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0) •
            q.2.toMatrix 0 0) := by
      funext ⟨g, X⟩; apply BlockGMAAdjoint.ext; ext a b
      fin_cases a; fin_cases b; dsimp only; simp only [Fin.zero_eta]
      rw [BlockGMAAdjoint.toMatrix_smul_group, matMulRight_apply, Fin.sum_univ_one,
        matMulLeft_apply, Fin.sum_univ_one, hρ1_mod_eq g, one_smul, ← map_inv ρ₂_mod g]
      rfl
    rw [hact]
    refine (continuous_of_discreteTopology (f := fun pair : ZMod (p ^ m) ×
        BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)) ↦
        BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦ pair.1 • pair.2.toMatrix 0 0))).comp
      (Continuous.prodMk (hcont_ρ2mod.comp (continuous_inv.comp continuous_fst)) continuous_snd)
  refine ⟨hcontSMul_mod, ?_⟩
  intro _
  have hcoc_eq : ∀ (z : ZMod (p ^ m)) (g : G),
      (⟨(gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ (lineMod z) g).toMatrix⟩ :
        BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))) =
      BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦
        ((ρ₂_mod g⁻¹ : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0) •
          (z * PadicInt.toZModPow m (eB (blockGMAUpperRight (ρ g).1 0 0)))) := fun z g ↦ by
    apply BlockGMAAdjoint.ext; ext a b; fin_cases a; fin_cases b
    dsimp only; simp only [Fin.zero_eta]
    rw [toMatrix_gmaCocycle, matMulRight_apply, Fin.sum_univ_one, Matrix.map_apply,
      ← map_inv (blockGMADiagRightRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ) g,
      hEq₂ g⁻¹ 0 0]
    change ((ρ₂_mod g⁻¹ : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0) •
        (z * qToZMod (eB (blockGMAUpperRight (ρ g).1 0 0))) =
      ((ρ₂_mod g⁻¹ : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0) •
        (z * PadicInt.toZModPow m (eB (blockGMAUpperRight (ρ g).1 0 0)))
    rw [hqToZMod_eq]
  let toZ1 : ZMod (p ^ m) →+
      TauCeti.ContCohomology.Z1 G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))) :=
    { toFun := fun z ↦
        ⟨fun g ↦ ⟨(gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ
          (lineMod z) g).toMatrix⟩, TauCeti.ContCohomology.mem_Z1_iff.mpr ⟨by
          have heq : (fun g : G ↦ (⟨(gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ
                (lineMod z) g).toMatrix⟩ :
                BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)))) = fun g ↦
              BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦
                ((ρ₂_mod g⁻¹ : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m))) 0 0) •
                  (z * PadicInt.toZModPow m (eB (blockGMAUpperRight (ρ g).1 0 0)))) :=
            funext (hcoc_eq z)
          rw [heq]
          exact (continuous_of_discreteTopology (f := fun pair : ZMod (p ^ m) × ZMod (p ^ m) ↦
            BlockGMAAdjoint.ofMatrix (Matrix.of fun _ _ ↦ pair.1 • (z * pair.2)))).comp
            (Continuous.prodMk (hcont_ρ2mod.comp continuous_inv)
              ((PadicInt.continuous_toZModPow m).comp hcont_upper)),
          by
            intro g h
            have hOrig := isOneCocycle_gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ
              ρ (lineMod z) g h
            apply BlockGMAAdjoint.ext; ext a b
            have hpq := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m)) ↦ M a b)
              (congrArg BlockGMAAdjoint.toMatrix hOrig)
            have hU₁ : blockGMADiagLeftRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ g =
                ρ₁_mod g := Units.ext <| Matrix.ext fun u v ↦ hEq₁ g u v
            have hU₂ : blockGMADiagRightRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ g =
                ρ₂_mod g := Units.ext <| Matrix.ext fun u v ↦ hEq₂ g u v
            simp only [BlockGMAAdjoint.toMatrix_add, Matrix.add_apply,
              BlockGMAAdjoint.toMatrix_smul_group, hU₁, hU₂] at hpq ⊢
            exact hpq.trans (add_comm _ _)⟩⟩
      map_zero' := by
        apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext; ext a b
        simp [toMatrix_gmaCocycle]
      map_add' := fun z₁ z₂ ↦ by
        apply Subtype.ext; funext g; apply BlockGMAAdjoint.ext
        change (gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ
          (lineMod (z₁ + z₂)) g).toMatrix =
          (gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ
            (lineMod z₁) g).toMatrix +
          (gmaCocycle (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ
            (lineMod z₂) g).toMatrix
        rw [toMatrix_gmaCocycle, toMatrix_gmaCocycle, toMatrix_gmaCocycle,
          map_add lineMod z₁ z₂]
        ext i j
        simp only [matMulRight_apply, Matrix.add_apply, Matrix.map_apply, LinearMap.add_apply,
          smul_add, Finset.sum_add_distrib] }
  let g₂ : ZMod (p ^ m) →+
      TauCeti.ContCohomology.H1 G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m))) :=
    (QuotientAddGroup.mk' _).comp toZ1
  have hg₂_inj : Function.Injective g₂ := by
    rw [injective_iff_map_eq_zero]; intro z hz
    rw [show g₂ z = (toZ1 z : TauCeti.ContCohomology.H1 G _) from rfl,
      TauCeti.ContCohomology.H1pi_eq_zero_iff, TauCeti.ContCohomology.mem_B1_iff] at hz
    obtain ⟨Y, hY⟩ := hz
    have hg₁_zero : g₁_lin z = 0 := by
      change eCongr (gmaCocycleClass (ZMod (p ^ m)) (IsFractionRing.injective ℤ_[p] ℚ_[p])
        hI hIQ ρ (lineMod z)) = 0
      rw [map_eq_zero_iff eCongr eCongr.injective, gmaCocycleClass_apply,
        NumberTheory.firstCohomologyMk_eq_zero_iff_exists]
      refine ⟨⟨Y.toMatrix⟩, fun g ↦ ?_⟩
      have hg := hY g
      apply BlockGMAAdjoint.ext; ext a b
      have hpq := congrArg (fun M : Matrix (Fin 1) (Fin 1) (ZMod (p ^ m)) ↦ M a b)
        (congrArg BlockGMAAdjoint.toMatrix hg)
      have hU₁ : blockGMADiagLeftRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ g =
          ρ₁_mod g := Units.ext <| Matrix.ext fun u v ↦ hEq₁ g u v
      have hU₂ : blockGMADiagRightRep (IsFractionRing.injective ℤ_[p] ℚ_[p]) hI hIQ ρ g =
          ρ₂_mod g := Units.ext <| Matrix.ext fun u v ↦ hEq₂ g u v
      simp only [toZ1, BlockGMAAdjoint.toMatrix_sub, Matrix.sub_apply,
        BlockGMAAdjoint.toMatrix_smul_group, hU₁, hU₂] at hpq ⊢
      exact hpq.symm
    exact hg₁_inj (hg₁_zero.trans (map_zero g₁_lin).symm)
  let eCont := TauCeti.ContCohomology.explicitH1AddEquivContinuousCohomology G
    (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod (p ^ m)))
  exact ⟨⟨g₂, hg₂_inj⟩, ⟨eCont.toAddMonoidHom.comp g₂, eCont.injective.comp hg₂_inj⟩⟩

example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (e : G ≃* (Multiplicative ℤ_[3] ⋊[legendrePadicMulAut 3 7] (ZMod 7)ˣ)),
      Continuous (fun g : G ↦ (e g).left) ∧
      Continuous (fun x : Multiplicative ℤ_[3] ↦ e.symm ⟨x, 1⟩) ∧
      ∃ (B C : Submodule ℤ_[3] ℚ_[3])
        (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ_[3] ℚ_[3]))
        (_ : Module.Finite ℤ_[3] B) (_ : FaithfulSMul ℤ_[3] B)
        (I : Ideal ℤ_[3]) (_ : reducibilityIdeal B C ≤ I)
        (π : (ℤ_[3] ⧸ I) →ₐ[ℤ_[3]] (ℤ_[3] ⧸ maximalIdeal ℤ_[3] ^ 1))
        (ρ : G →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ)
        (ρ_Q : G →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[3])
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[3])
        (ρ₁_mod ρ₂_mod : G →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 3)),
        Continuous (fun g : G ↦ (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[3])) ∧
        (ofMatrixGL ρ_Q).IsIrreducible ∧
        (∀ (g : G) (i j : Fin 1 ⊕ Fin 1),
          (ρ g).1.1 i j =
            (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[3]) (finSumFinEquiv i) (finSumFinEquiv j)) ∧
        Function.Surjective (MonoidAlgebra.lift ℤ_[3] (blockGMA (Fin 1) (Fin 1) B C hBC) G
          ((Units.coeHom (blockGMA (Fin 1) (Fin 1) B C hBC)).comp ρ)) ∧
        (∀ g : G, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[3]) 0 0 = 1) ∧
        (∀ g : G, (ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[3]) 0 0 =
          (legendreSym 7 (((e g).right : ZMod 7).val : ℤ) : ℤ_[3])) ∧
        (∀ g : G, (ρ₁_mod g : Matrix (Fin 1) (Fin 1) (ZMod 3)) 0 0 = 1) ∧
        (∀ g : G, (ρ₂_mod g : Matrix (Fin 1) (Fin 1) (ZMod 3)) 0 0 =
          (legendreSym 7 (((e g).right : ZMod 7).val : ℤ) : ZMod 3)) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[3] ℚ_[3]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[3] ⧸ maximalIdeal ℤ_[3] ^ 1)) a b) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[3] ℚ_[3]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[3] ⧸ maximalIdeal ℤ_[3] ^ 1)) a b) ∧
        (∃ g₁ : ZMod 3 →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 3)),
          Function.Injective g₁) ∧
        (∃ f₁ : ZMod 3 →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3])),
          Function.Injective f₁) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 3))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 3))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 3)) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 3))],
            (∃ g₂ : ZMod 3 →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 3)),
              Function.Injective g₂) ∧
            (∃ g₃ : ZMod 3 →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 3))),
              Function.Injective g₃))) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3])) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))],
            (∃ f₂ : ZMod 3 →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3])),
              Function.Injective f₂) ∧
            (∃ f₃ : ZMod 3 →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[3] ℚ_[3]))),
              Function.Injective f₃))) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact profiniteSemidirectGMA_mod_cohomology (p := 3) (by decide) (m := 1) (by decide)
    (ℓ := 7) (by decide)

example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : TotallyDisconnectedSpace G)
      (e : G ≃* (Multiplicative ℤ_[5] ⋊[legendrePadicMulAut 5 11] (ZMod 11)ˣ)),
      Continuous (fun g : G ↦ (e g).left) ∧
      Continuous (fun x : Multiplicative ℤ_[5] ↦ e.symm ⟨x, 1⟩) ∧
      ∃ (B C : Submodule ℤ_[5] ℚ_[5])
        (hBC : ∀ b ∈ B, ∀ c ∈ C, b * c ∈ Set.range (algebraMap ℤ_[5] ℚ_[5]))
        (_ : Module.Finite ℤ_[5] B) (_ : FaithfulSMul ℤ_[5] B)
        (I : Ideal ℤ_[5]) (_ : reducibilityIdeal B C ≤ I)
        (π : (ℤ_[5] ⧸ I) →ₐ[ℤ_[5]] (ℤ_[5] ⧸ maximalIdeal ℤ_[5] ^ 1))
        (ρ : G →* (blockGMA (Fin 1) (Fin 1) B C hBC)ˣ)
        (ρ_Q : G →* Matrix.GeneralLinearGroup (Fin 2) ℚ_[5])
        (ρ₁ ρ₂ : G →* Matrix.GeneralLinearGroup (Fin 1) ℤ_[5])
        (ρ₁_mod ρ₂_mod : G →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 5)),
        Continuous (fun g : G ↦ (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[5])) ∧
        (ofMatrixGL ρ_Q).IsIrreducible ∧
        (∀ (g : G) (i j : Fin 1 ⊕ Fin 1),
          (ρ g).1.1 i j =
            (ρ_Q g : Matrix (Fin 2) (Fin 2) ℚ_[5]) (finSumFinEquiv i) (finSumFinEquiv j)) ∧
        Function.Surjective (MonoidAlgebra.lift ℤ_[5] (blockGMA (Fin 1) (Fin 1) B C hBC) G
          ((Units.coeHom (blockGMA (Fin 1) (Fin 1) B C hBC)).comp ρ)) ∧
        (∀ g : G, (ρ₁ g : Matrix (Fin 1) (Fin 1) ℤ_[5]) 0 0 = 1) ∧
        (∀ g : G, (ρ₂ g : Matrix (Fin 1) (Fin 1) ℤ_[5]) 0 0 =
          (legendreSym 11 (((e g).right : ZMod 11).val : ℤ) : ℤ_[5])) ∧
        (∀ g : G, (ρ₁_mod g : Matrix (Fin 1) (Fin 1) (ZMod 5)) 0 0 = 1) ∧
        (∀ g : G, (ρ₂_mod g : Matrix (Fin 1) (Fin 1) (ZMod 5)) 0 0 =
          (legendreSym 11 (((e g).right : ZMod 11).val : ℤ) : ZMod 5)) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagLeftMod (IsFractionRing.injective ℤ_[5] ℚ_[5]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₁ g : Matrix (Fin 1) (Fin 1) (ℤ_[5] ⧸ maximalIdeal ℤ_[5] ^ 1)) a b) ∧
        (∀ (g : G) (a b : Fin 1),
          π (blockGMADiagRightMod (IsFractionRing.injective ℤ_[5] ℚ_[5]) ‹_› (ρ g).1 a b) =
            (dvrModRep 1 ρ₂ g : Matrix (Fin 1) (Fin 1) (ℤ_[5] ⧸ maximalIdeal ℤ_[5] ^ 1)) a b) ∧
        (∃ g₁ : ZMod 5 →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 5)),
          Function.Injective g₁) ∧
        (∃ f₁ : ZMod 5 →+ NumberTheory.FirstCohomology G
            (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5])),
          Function.Injective f₁) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 5))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 5))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 5)) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 5))],
            (∃ g₂ : ZMod 5 →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 5)),
              Function.Injective g₂) ∧
            (∃ g₃ : ZMod 5 →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁_mod ρ₂_mod (ZMod 5))),
              Function.Injective g₃))) ∧
        (∀ [TopologicalSpace (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))]
          [DiscreteTopology (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))],
          ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5])) ∧
          (∀ [ContinuousSMul G (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))],
            (∃ f₂ : ZMod 5 →+ TauCeti.ContCohomology.H1 G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5])),
              Function.Injective f₂) ∧
            (∃ f₃ : ZMod 5 →+ continuousCohomology 1 (TauCeti.ofDiscreteModule ℤ G
                (BlockGMAAdjoint ρ₁ ρ₂ (dvrDivisibleQuotient ℤ_[5] ℚ_[5]))),
              Function.Injective f₃))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact profiniteSemidirectGMA_mod_cohomology (p := 5) (by decide) (m := 1) (by decide)
    (ℓ := 11) (by decide)

end PaperLib.NumberTheory.GaloisDeformation
