/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.ExtensionCocycleMap
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Multi-Block Burnside–Nakayama Surjectivity and Cocycle Injectivity

This module establishes residual Burnside–Nakayama surjectivity for representations into
multi-block generalized matrix algebras `multiBlockGMA d Aij hdiag hmul` over a local ring
`(A, 𝔪)` and deduces end-to-end injectivity of the off-diagonal Bellaïche–Chenevier extension
cocycle class map, all proved under standard Lean axioms.

## Main results

* `PaperLib.NumberTheory.GaloisDeformation.surjective_monoidAlgebraLift_of_pairwise_noniso_offDiag`:
  surjectivity of `MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G` along
  `((Units.coeHom _).comp ρ)` from pairwise non-isomorphic irreducible residual blocks with
  scalar endomorphisms and off-diagonal generation modulo `maximalIdeal A`.
* `PaperLib.NumberTheory.GaloisDeformation.surjective_monoidAlgebraLift_of_isAlgClosed_offDiag`:
  specialization when `ResidueField A` is algebraically closed.
* `PaperLib.NumberTheory.GaloisDeformation.`
  `multiBlockGMACocycleClass_injective_of_pairwise_noniso_offDiag`:
  end-to-end injectivity of `multiBlockGMACocycleClass` under the residual irreducibility and
  off-diagonal generation hypotheses.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Société Mathématique de France. DOI: `10.24033/ast.782`.
* C. M. Skinner and A. J. Wiles, *Residually reducible representations and modular forms*,
  Publ. Math. IHÉS 89 (1999), 5–126. DOI: `10.1007/bf02698855`.
* G. Cornell, J. H. Silverman, and G. Stevens (eds.), *Modular Forms and Fermat's Last Theorem*,
  Springer (1997). DOI: `10.1007/978-1-4612-1974-3`.
-/

open IsLocalRing
open scoped MonoidAlgebra

namespace PaperLib.NumberTheory.GaloisDeformation
open _root_.GaloisDeformation
open Representation (ofMatrixGL ofMatrixGL_apply_apply)

section ResidualBurnsideOffDiag

private lemma multiBlockGMA_val_sum {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    {α : Type*} (s : Finset α) (f : α → multiBlockGMA d Aij hdiag hmul) (a b : Σ k, d k) :
    ((multiBlockGMA d Aij hdiag hmul).val (∑ x ∈ s, f x)) a b =
      ∑ x ∈ s, ((multiBlockGMA d Aij hdiag hmul).val (f x)) a b := by
  rw [map_sum, Matrix.sum_apply]

/-- **Multi-Block Burnside–Nakayama Surjectivity**: over a local ring `(A, 𝔪)`, if
`E := multiBlockGMA d Aij hdiag hmul` is finite over `A` with `blockReducibilityIdeal Aij i ≤ 𝔪`,
the residual reductions `ρbar i` of `ρ : G →* Eˣ` are pairwise non-isomorphic irreducibles with
scalar endomorphisms, and every elementary off-diagonal generator `multiBlockSingle i j hij p q b`
lies in the range of `MonoidAlgebra.lift A E G ρ` modulo `𝔪 • ⊤`, then
`MonoidAlgebra.lift A E G ((Units.coeHom E).comp ρ)` is surjective. -/
public theorem surjective_monoidAlgebraLift_of_pairwise_noniso_offDiag
    {A K G : Type*} [CommRing A] [IsLocalRing A] [CommRing K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K))
    [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    [Module.Finite A (multiBlockGMA d Aij hdiag hmul)]
    (hred : ∀ i, blockReducibilityIdeal Aij i ≤ maximalIdeal A)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (ρbar : ∀ i : ι, G →* Matrix.GeneralLinearGroup (d i) (ResidueField A))
    (hcompat : ∀ i (g : G) (p q : d i),
      (ρbar i g : Matrix (d i) (d i) (ResidueField A)) p q =
        residue A (multiBlockGMADiag (ρ g).1 i p q))
    (hirr : ∀ i, (ofMatrixGL (ρbar i)).IsIrreducible)
    (hscalar : ∀ i (f : (ofMatrixGL (ρbar i)).IntertwiningMap
        (ofMatrixGL (ρbar i))), ∃ c : ResidueField A, ∀ v, f v = c • v)
    (hnoniso : ∀ i j, i ≠ j →
      IsEmpty ((ofMatrixGL (ρbar i)).Equiv (ofMatrixGL (ρbar j))))
    (hoff : ∀ i j (hij : i ≠ j) (p : d i) (q : d j) (b : Aij i j),
      ∃ w : MonoidAlgebra A G,
        multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b -
          MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
            ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ) w ∈
          maximalIdeal A • (⊤ : Submodule A (multiBlockGMA d Aij hdiag hmul))) :
    Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)) := by
  let E := multiBlockGMA d Aij hdiag hmul
  let L := MonoidAlgebra.lift A E G ((Units.coeHom E).comp ρ)
  let k := ResidueField A
  let toRes : (A ⧸ maximalIdeal A) →+* k :=
    Ideal.Quotient.lift (maximalIdeal A) (residue A) fun _ hr ↦
      (residue_eq_zero_iff _).mpr hr
  let ψ (i : ι) : E →+* Matrix (d i) (d i) k :=
    toRes.mapMatrix.comp (multiBlockGMADiagMod hinj i (hred i)).toRingHom
  have hψ_apply : ∀ (i : ι) (x : E) (p q : d i),
      ψ i x p q = residue A (multiBlockGMADiag x i p q) := fun i x p q ↦ by
    change toRes (multiBlockGMADiagMod hinj i (hred i) x p q) = _
    rw [multiBlockGMADiagMod_apply]; rfl
  let Φ : E →+* (∀ i : ι, Module.End k (d i → k)) :=
    RingHom.pi fun i ↦ (Matrix.toLinAlgEquiv' (R := k) (n := d i)).toRingHom.comp (ψ i)
  have hΦ_single : ∀ (g : G) (c : A),
      Φ (L (MonoidAlgebra.single g c)) =
        (residue A c) • MonoidHom.pi (fun i ↦ ofMatrixGL (ρbar i)) g := by
    intro g c
    funext i
    apply LinearMap.ext; intro v
    change Matrix.toLinAlgEquiv' (ψ i (L (MonoidAlgebra.single g c))) v =
      (residue A c) • ((ofMatrixGL (ρbar i) g) v)
    dsimp only [L]
    rw [MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
      Matrix.toLinAlgEquiv'_apply, ofMatrixGL_apply_apply]
    ext p
    rw [Pi.smul_apply, Matrix.mulVec_apply, Matrix.mulVec_apply, dotProduct, dotProduct,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.row_apply]
    rw [hψ_apply, multiBlockGMADiag_smul hinj c (ρ g : E) i, Matrix.smul_apply, smul_eq_mul,
      map_mul, hcompat i g p q, smul_eq_mul, mul_assoc]
  have hpi_surj : Function.Surjective (MonoidAlgebra.lift k (∀ i : ι, Module.End k (d i → k)) G
      (MonoidHom.pi fun i ↦ ofMatrixGL (ρbar i))) :=
    monoidAlgebra_pi_end_surjective_of_pairwise_noniso
      (fun i ↦ ofMatrixGL (ρbar i)) hirr hscalar hnoniso
  let J : Submodule A E :=
    LinearMap.range L.toLinearMap ⊔ (maximalIdeal A • (⊤ : Submodule A E))
  refine surjective_monoidAlgebraLift_of_mod_maximalIdeal ρ fun x ↦ ?_
  have hx_mem : x ∈ J := by
    obtain ⟨wk, hwk⟩ := hpi_surj (Φ x)
    let liftC (c : k) : A := Classical.choose (IsLocalRing.residue_surjective c)
    have hliftC : ∀ c : k, residue A (liftC c) = c := fun c ↦
      Classical.choose_spec (IsLocalRing.residue_surjective c)
    let wA : MonoidAlgebra A G :=
      ∑ g ∈ wk.coeff.support, MonoidAlgebra.single g (liftC (wk.coeff g))
    have hΦ_wA : Φ (L wA) = Φ x := by
      have hL_sum : L wA =
          ∑ g ∈ wk.coeff.support, L (MonoidAlgebra.single g (liftC (wk.coeff g))) := by
        dsimp [wA]; rw [map_sum]
      rw [hL_sum, map_sum]
      calc ∑ g ∈ wk.coeff.support, Φ (L (MonoidAlgebra.single g (liftC (wk.coeff g))))
          = ∑ g ∈ wk.coeff.support,
              (wk.coeff g) • MonoidHom.pi (fun i ↦ ofMatrixGL (ρbar i)) g :=
            Finset.sum_congr rfl fun g _ ↦ by rw [hΦ_single, hliftC]
        _ = MonoidAlgebra.lift k (∀ i : ι, Module.End k (d i → k)) G
              (MonoidHom.pi fun i ↦ ofMatrixGL (ρbar i))
              (∑ g ∈ wk.coeff.support, MonoidAlgebra.single g (wk.coeff g)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun g _ ↦ ?_
            rw [MonoidAlgebra.lift_single]
        _ = Φ x := by
            rw [show (∑ g ∈ wk.coeff.support, MonoidAlgebra.single g (wk.coeff g)) =
                wk.coeff.sum MonoidAlgebra.single from rfl,
              MonoidAlgebra.sum_coeff_single, hwk]
    let y : E := x - L wA
    have hy_diag_mem : ∀ (i : ι) (p q : d i), multiBlockGMADiag y i p q ∈ maximalIdeal A := by
      intro i p q
      rw [← residue_eq_zero_iff, ← hψ_apply i y p q]
      have hΦy : Φ y = 0 := by dsimp [y]; rw [map_sub, hΦ_wA, sub_self]
      have hψy : ψ i y = 0 := (Matrix.toLinAlgEquiv' (R := k) (n := d i)).injective (by
        have hi := congrFun hΦy i
        dsimp only [Φ] at hi
        rw [RingHom.pi_apply, RingHom.comp_apply] at hi
        exact hi.trans (map_zero _).symm)
      rw [hψy]; rfl
    let Eij (i : ι) (p q : d i) : E :=
      multiBlockGMAMk (fun r ↦ if hri : r = i then
        hri ▸ (Matrix.of fun a b ↦ if a = p ∧ b = q then (1 : A) else 0) else 0)
        (fun _ _ _ ↦ 0)
    let yDiag : E := ∑ i : ι, ∑ p : d i, ∑ q : d i, (multiBlockGMADiag y i p q) • Eij i p q
    let yOff : E := ∑ i : ι, ∑ j : ι, if hij : i = j then 0 else
      ∑ p : d i, ∑ q : d j,
        multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q
          ⟨y.1 ⟨i, p⟩ ⟨j, q⟩, (mem_multiBlockGMA_iff.mp y.2) i j p q⟩
    have hDiag_diag : ∀ (u : ι) (r s : d u),
        (yDiag : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨u, s⟩ =
          algebraMap A K (multiBlockGMADiag y u r s) := by
      intro u r s
      change (E.val yDiag) ⟨u, r⟩ ⟨u, s⟩ = _
      dsimp only [yDiag]
      simp only [map_sum, Subalgebra.val_apply, SetLike.val_smul, Matrix.sum_apply,
        Matrix.smul_apply]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single s]
          · simp [Eij, coe_multiBlockGMAMk, Algebra.smul_def]
          · intro q _ hqs; simp [Eij, coe_multiBlockGMAMk, hqs.symm, Algebra.smul_def]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        · intro p _ hpr
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          simp [Eij, coe_multiBlockGMAMk, hpr.symm, Algebra.smul_def]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · intro i _ hiu
        refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
        simp [Eij, coe_multiBlockGMAMk, hiu.symm, Algebra.smul_def]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hDiag_off : ∀ (u v : ι) (_huv : u ≠ v) (r : d u) (s : d v),
        (yDiag : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨v, s⟩ = 0 := by
      intro u v huv r s
      change (E.val yDiag) ⟨u, r⟩ ⟨v, s⟩ = 0
      dsimp only [yDiag]
      simp only [map_sum, Subalgebra.val_apply, SetLike.val_smul, Matrix.sum_apply,
        Matrix.smul_apply]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun p _ ↦
        Finset.sum_eq_zero fun q _ ↦ ?_
      simp [Eij, coe_multiBlockGMAMk, huv, Algebra.smul_def]
    have hOff_diag : ∀ (u : ι) (r s : d u),
        (yOff : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨u, s⟩ = 0 := by
      intro u r s
      change (E.val yOff) ⟨u, r⟩ ⟨u, s⟩ = 0
      dsimp only [yOff]
      rw [multiBlockGMA_val_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [multiBlockGMA_val_sum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hij
      · rfl
      · rw [multiBlockGMA_val_sum]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [multiBlockGMA_val_sum]
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        change (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q
          ⟨y.1 ⟨i, p⟩ ⟨j, q⟩, _⟩ : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨u, s⟩ = 0
        rw [coe_multiBlockSingle]
        split_ifs with hmatch
        · exfalso; exact hij ((Sigma.ext_iff.mp hmatch.1).1.symm.trans
            (Sigma.ext_iff.mp hmatch.2).1)
        · rfl
    have hOff_off : ∀ (u v : ι) (huv : u ≠ v) (r : d u) (s : d v),
        (yOff : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨v, s⟩ = y.1 ⟨u, r⟩ ⟨v, s⟩ := by
      intro u v huv r s
      change (E.val yOff) ⟨u, r⟩ ⟨v, s⟩ = y.1 ⟨u, r⟩ ⟨v, s⟩
      dsimp only [yOff]
      rw [multiBlockGMA_val_sum, Finset.sum_eq_single u]
      · rw [multiBlockGMA_val_sum, Finset.sum_eq_single v]
        · split_ifs with hij
          · exact absurd hij huv
          · rw [multiBlockGMA_val_sum, Finset.sum_eq_single r]
            · rw [multiBlockGMA_val_sum, Finset.sum_eq_single s]
              · change (multiBlockSingle (hdiag := hdiag) (hmul := hmul) u v hij r s
                  ⟨y.1 ⟨u, r⟩ ⟨v, s⟩, _⟩ : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨v, s⟩ = _
                rw [coe_multiBlockSingle]; simp
              · intro q _ hqs
                change (multiBlockSingle (hdiag := hdiag) (hmul := hmul) u v hij r q
                  ⟨y.1 ⟨u, r⟩ ⟨v, q⟩, _⟩ : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨v, s⟩ = 0
                rw [coe_multiBlockSingle]; simp [hqs.symm]
              · intro hs; exact absurd (Finset.mem_univ s) hs
            · intro p _ hpr
              rw [multiBlockGMA_val_sum]
              refine Finset.sum_eq_zero fun q _ ↦ ?_
              change (multiBlockSingle (hdiag := hdiag) (hmul := hmul) u v hij p q
                ⟨y.1 ⟨u, p⟩ ⟨v, q⟩, _⟩ : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨v, s⟩ = 0
              rw [coe_multiBlockSingle]; simp [hpr.symm]
            · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro j _ hjv
          split_ifs with hij
          · rfl
          · rw [multiBlockGMA_val_sum]
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            rw [multiBlockGMA_val_sum]
            refine Finset.sum_eq_zero fun q _ ↦ ?_
            change (multiBlockSingle (hdiag := hdiag) (hmul := hmul) u j hij p q
              ⟨y.1 ⟨u, p⟩ ⟨j, q⟩, _⟩ : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨v, s⟩ = 0
            rw [coe_multiBlockSingle]
            split_ifs with hmatch
            · exact absurd (Sigma.ext_iff.mp hmatch.2).1 hjv.symm
            · rfl
        · intro hv; exact absurd (Finset.mem_univ v) hv
      · intro i _ hiu
        rw [multiBlockGMA_val_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        split_ifs with hij
        · rfl
        · rw [multiBlockGMA_val_sum]
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          rw [multiBlockGMA_val_sum]
          refine Finset.sum_eq_zero fun q _ ↦ ?_
          change (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q
            ⟨y.1 ⟨i, p⟩ ⟨j, q⟩, _⟩ : Matrix (Σ k, d k) (Σ k, d k) K) ⟨u, r⟩ ⟨v, s⟩ = 0
          rw [coe_multiBlockSingle]
          split_ifs with hmatch
          · exact absurd (Sigma.ext_iff.mp hmatch.1).1 hiu.symm
          · rfl
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hy_eq : y = yDiag + yOff := by
      apply Subtype.ext; ext a b
      rcases a with ⟨u, r⟩; rcases b with ⟨v, s⟩
      rw [Subalgebra.coe_add, Matrix.add_apply]
      by_cases huv : u = v
      · subst huv
        rw [hDiag_diag u r s, hOff_diag u r s, add_zero, algebraMap_multiBlockGMADiag]
      · rw [hDiag_off u v huv r s, hOff_off u v huv r s, zero_add]
    have hyDiag_J : yDiag ∈ J := Submodule.mem_sup_right <|
      Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦
        Submodule.smul_mem_smul (hy_diag_mem i p q) trivial
    have hyOff_J : yOff ∈ J := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs with hij
      · exact J.zero_mem
      · refine Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦ ?_
        let b : Aij i j := ⟨y.1 ⟨i, p⟩ ⟨j, q⟩, (mem_multiBlockGMA_iff.mp y.2) i j p q⟩
        obtain ⟨w, hw⟩ := hoff i j hij p q b
        have hsub : multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b =
            L w + (multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b - L w) := by
          abel
        change multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b ∈ J
        rw [hsub]
        exact J.add_mem (Submodule.mem_sup_left ⟨w, rfl⟩) (Submodule.mem_sup_right hw)
    have hy_J : y ∈ J := hy_eq ▸ J.add_mem hyDiag_J hyOff_J
    rw [show x = L wA + y from by dsimp [y]; abel]
    exact J.add_mem (Submodule.mem_sup_left ⟨wA, rfl⟩) hy_J
  obtain ⟨u, hu, z, hz, hx_eq⟩ := Submodule.mem_sup.mp hx_mem
  obtain ⟨w, rfl⟩ := hu
  refine ⟨w, ?_⟩
  change x - L w ∈ maximalIdeal A • (⊤ : Submodule A E)
  change L w + z = x at hx_eq
  rw [← hx_eq, add_sub_cancel_left]
  exact hz

/-- Algebraically closed specialization of
`surjective_monoidAlgebraLift_of_pairwise_noniso_offDiag`. -/
public theorem surjective_monoidAlgebraLift_of_isAlgClosed_offDiag
    {A K G : Type*} [CommRing A] [IsLocalRing A]
    [CommRing K] [Algebra A K] (hinj : Function.Injective (algebraMap A K))
    [IsAlgClosed (ResidueField A)]
    [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    [Module.Finite A (multiBlockGMA d Aij hdiag hmul)]
    (hred : ∀ i, blockReducibilityIdeal Aij i ≤ maximalIdeal A)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (ρbar : ∀ i : ι, G →* Matrix.GeneralLinearGroup (d i) (ResidueField A))
    (hcompat : ∀ i (g : G) (p q : d i),
      (ρbar i g : Matrix (d i) (d i) (ResidueField A)) p q =
        residue A (multiBlockGMADiag (ρ g).1 i p q))
    (hirr : ∀ i, (ofMatrixGL (ρbar i)).IsIrreducible)
    (hnoniso : ∀ i j, i ≠ j →
      IsEmpty ((ofMatrixGL (ρbar i)).Equiv (ofMatrixGL (ρbar j))))
    (hoff : ∀ i j (hij : i ≠ j) (p : d i) (q : d j) (b : Aij i j),
      ∃ w : MonoidAlgebra A G,
        multiBlockSingle (hdiag := hdiag) (hmul := hmul) i j hij p q b -
          MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
            ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ) w ∈
          maximalIdeal A • (⊤ : Submodule A (multiBlockGMA d Aij hdiag hmul))) :
    Function.Surjective (MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
      ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ)) :=
  surjective_monoidAlgebraLift_of_pairwise_noniso_offDiag hinj hred ρ ρbar hcompat hirr
    (fun i f ↦ have := hirr i
      Representation.IsIrreducible.exists_forall_apply_eq_smul
        (ρ := ofMatrixGL (ρbar i)) f.toLinearMap
        fun g v ↦ LinearMap.congr_fun (f.isIntertwining' g) v)
    hnoniso hoff

/-- **End-to-End Cocycle Injectivity from Residual Irreducibility and Off-Diagonal Generation**:
combines `surjective_monoidAlgebraLift_of_pairwise_noniso_offDiag` with
`multiBlockGMACocycleClass_injective` to deduce injectivity of
`multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ`. -/
public theorem multiBlockGMACocycleClass_injective_of_pairwise_noniso_offDiag
    {A K S G : Type*} [CommRing A] [IsLocalRing A] [CommRing K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K)) [CommRing S] [Algebra A S] [Group G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    [Module.Finite A (multiBlockGMA d Aij hdiag hmul)]
    (hred : ∀ k, blockReducibilityIdeal Aij k ≤ maximalIdeal A)
    {i j : ι} (hij : i ≠ j) [Nonempty (d i)] [Nonempty (d j)]
    {I : Ideal A} (hIi : blockReducibilityIdeal Aij i ≤ I) (hIj : blockReducibilityIdeal Aij j ≤ I)
    (hIS : ∀ r ∈ I, algebraMap A S r = 0)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (ρbar : ∀ k : ι, G →* Matrix.GeneralLinearGroup (d k) (ResidueField A))
    (hcompat : ∀ k (g : G) (p q : d k),
      (ρbar k g : Matrix (d k) (d k) (ResidueField A)) p q =
        residue A (multiBlockGMADiag (ρ g).1 k p q))
    (hirr : ∀ k, (ofMatrixGL (ρbar k)).IsIrreducible)
    (hscalar : ∀ k (f : (ofMatrixGL (ρbar k)).IntertwiningMap
        (ofMatrixGL (ρbar k))), ∃ c : ResidueField A, ∀ v, f v = c • v)
    (hnoniso : ∀ a b, a ≠ b →
      IsEmpty ((ofMatrixGL (ρbar a)).Equiv (ofMatrixGL (ρbar b))))
    (hoff : ∀ a b (hab : a ≠ b) (p : d a) (q : d b) (x : Aij a b),
      ∃ w : MonoidAlgebra A G,
        multiBlockSingle (hdiag := hdiag) (hmul := hmul) a b hab p q x -
          MonoidAlgebra.lift A (multiBlockGMA d Aij hdiag hmul) G
            ((Units.coeHom (multiBlockGMA d Aij hdiag hmul)).comp ρ) w ∈
          maximalIdeal A • (⊤ : Submodule A (multiBlockGMA d Aij hdiag hmul)))
    (M : Type*) [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower A S M] :
    Function.Injective (multiBlockGMACocycleClass M hinj hij hIi hIj hIS ρ) :=
  multiBlockGMACocycleClass_injective hinj hij hIi hIj hIS ρ
    (surjective_monoidAlgebraLift_of_pairwise_noniso_offDiag hinj hred ρ ρbar hcompat hirr
      hscalar hnoniso hoff)

end ResidualBurnsideOffDiag

end PaperLib.NumberTheory.GaloisDeformation
