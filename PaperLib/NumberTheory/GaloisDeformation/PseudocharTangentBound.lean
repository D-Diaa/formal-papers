/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.BorelGmaDeformation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Length

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reducibility Ideal Length Bounds and Cup-Product Lift Obstructions

Extends `BorelGmaDeformation` with: (1) reducibility ideal length bounds via Bloch-Kato Selmer
subspaces (`reducibilityIdeal_length_le_selmer_sum` and depth-`N` bound); (2) degree-2 Galois
cohomology (`GlobalExt2`), cup products (`extCupProd`), `TruncCubeRing` (`k[ε]/(ε^3)`), and
cup-product obstructions (`cupProduct_obstruction_rules_out_reducible_lift`, converse, `3 x 3`
Borel, and `2 x 2` GMA pairing); (3) closed 0-binder witnesses and 4 drop-one counterexamples.

## References
* Bellaiche-Chenevier, Asterisque **324** (2009), Ch. 1 & 9, MR2656025.
* Wake-Wang-Erickson, Duke Math. J. **169** (2020), no. 1, 31-115, MR4047548; Taylor,
  *Galois representations associated to Siegel modular forms of low weight*, Duke Math. J. **63**
  (1991), no. 2, 281-332, MR1115109.
-/

public section

open scoped BigOperators PaperLib.NumberTheory.GaloisDeformation.BorelGmaDeformation
open PaperLib.NumberTheory.GaloisDeformation.PseudocharReducibility
open PaperLib.NumberTheory.GaloisDeformation.BorelGmaDeformation

namespace PaperLib.NumberTheory.GaloisDeformation.PseudocharTangentBound
universe uO uR uK uG uB uP uL uM

/-! ### 1. Reducibility Ideal Length Bounds via Bloch-Kato Selmer Subspaces -/
section LengthPreliminaries
/-- An `R`-module annihilated by `borelAugIdeal R k` has `R`-length equal to its `k`-dimension. -/
theorem length_eq_finrank_of_augAnn {R : Type uR} {k : Type uK} {M : Type uM}
    [CommRing R] [Field k] [Algebra R k] [AddCommGroup M] [Module R M]
    (hsurj : Function.Surjective (algebraMap R k))
    (hann : ∀ a ∈ borelAugIdeal R k, ∀ m : M, a • m = 0)
    (hfin : @Module.Finite k M _ _ (augQuotModuleK hsurj hann)) :
    let _ : Module k M := augQuotModuleK hsurj hann
    Module.length R M = (Module.finrank k M : ℕ∞) := by
  let _ : Module k M := augQuotModuleK hsurj hann
  have _ : IsScalarTower R k M :=
    ⟨fun _ _ _ ↦ by rw [Algebra.smul_def, mul_smul, augQuotModuleK_smul]⟩
  have _ : Module.Finite k M := hfin
  exact (Module.length_eq_of_surjective hsurj).trans (Module.length_eq_finrank k M)

/-- Bilinear spanning bound: `β : U →ₗ[k] V →ₗ[k] M` spanning `M` gives `dim M ≤ dim U * dim V`. -/
theorem finrank_le_mul_of_bilinear_span {k : Type uK} {U V M : Type*} [Field k]
    [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]
    [Module.Finite k U] [Module.Finite k V] (β : U →ₗ[k] V →ₗ[k] M)
    (hspan : Submodule.span k (Set.range fun p : U × V ↦ β p.1 p.2) = ⊤) :
    Module.Finite k M ∧ Module.finrank k M ≤ Module.finrank k U * Module.finrank k V := by
  let bU := Module.finBasis k U; let bV := Module.finBasis k V
  let Φ : (Fin (Module.finrank k U) × Fin (Module.finrank k V) → k) →ₗ[k] M :=
    { toFun := fun f ↦ ∑ p, f p • β (bU p.1) (bV p.2)
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨⟨u, v⟩, rfl⟩; refine ⟨fun p ↦ bU.repr u p.1 * bV.repr v p.2, ?_⟩
    change ∑ p : Fin (Module.finrank k U) × Fin (Module.finrank k V),
      (bU.repr u p.1 * bV.repr v p.2) • β (bU p.1) (bV p.2) = β u v
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [← bU.sum_repr u, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply]
    conv_rhs => rw [← bV.sum_repr v, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [map_smul, mul_smul]
  exact ⟨Module.Finite.of_surjective Φ hsurj, by
    simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_surjective hsurj⟩

/-- Principal nilpotency filtration bound: `ϖ^N • M = 0` implies `length M ≤ N * length (M/ϖM)`. -/
theorem length_le_mul_of_pow_smul_eq_zero {R : Type uR} [CommRing R] (ϖ : R) :
    ∀ (N : ℕ) {M : Type uM} [AddCommGroup M] [Module R M],
      (∀ m : M, ϖ ^ N • m = 0) →
      Module.length R M ≤ (N : ℕ∞) * Module.length R (M ⧸ (Ideal.span {ϖ} • (⊤ : Submodule R M)))
  | 0, M, _, _, hAnn => by
    have _ : Subsingleton M := subsingleton_iff.mpr fun x y ↦ by
      have hx := hAnn x; have hy := hAnn y; rw [pow_zero, one_smul] at hx hy; exact hx.trans hy.symm
    simp
  | N + 1, M, _, _, hAnn => by
    let μ : M →ₗ[R] M := ϖ • LinearMap.id; let K := LinearMap.range μ
    have hrange : K = Ideal.span {ϖ} • (⊤ : Submodule R M) := le_antisymm
      (fun _ ⟨_, hm⟩ ↦ hm ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)
      (Submodule.smul_le.mpr fun a ha m _ ↦ let ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha
        ⟨r • m, by change ϖ • (r • m) = a • m; rw [hr, mul_smul]⟩)
    have hex := Module.length_eq_add_of_exact K.subtype K.mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    have hIH := length_le_mul_of_pow_smul_eq_zero ϖ N (M := K) fun ⟨_, m, hm⟩ ↦ Subtype.ext <| by
      subst hm; change ϖ ^ N • (ϖ • m) = 0; rw [← mul_smul, ← pow_succ]; exact hAnn m
    have hleQ : Module.length R (K ⧸ (Ideal.span {ϖ} • (⊤ : Submodule R K))) ≤
        Module.length R (M ⧸ K) := Module.length_le_of_surjective (Submodule.liftQ K
      ((Ideal.span {ϖ} • (⊤ : Submodule R K)).mkQ.comp (LinearMap.rangeRestrict μ)) (by
        rintro _ ⟨m, rfl⟩; rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (⟨ϖ • (ϖ • m), ⟨ϖ • m, rfl⟩⟩ : K) = 0
        rw [Submodule.Quotient.mk_eq_zero]; exact Submodule.smul_mem_smul (Ideal.subset_span rfl)
          (Submodule.mem_top : (⟨ϖ • m, ⟨m, rfl⟩⟩ : K) ∈ ⊤))) fun y ↦
      let ⟨⟨_, m, hm⟩, hy⟩ := Submodule.mkQ_surjective _ y
      ⟨Submodule.Quotient.mk m, by subst hm; exact hy⟩
    rw [hex, ← hrange]
    exact (add_le_add (hIH.trans (mul_le_mul_right hleQ _)) le_rfl).trans_eq <| by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- In rank `r = 2`, intermediate path submodules `pathSubmod D i j` (`i ≠ j`) vanish. -/
theorem pathSubmod_eq_bot_of_rank_two {O : Type uO} {R : Type uR} {k : Type uK} {G : Type uG}
    [CommRing O] [CommRing R] [Field k] [Monoid G] [Algebra O R] [Algebra O k] [Algebra R k]
    {B : Fin 2 → Fin 2 → Type uB} [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]
    (D : ReducibleBorelGmaDeformDatum O R k G 2 B) {i j : Fin 2} (hij : i ≠ j) :
    pathSubmod D i j = ⊥ := eq_bot_iff.mpr <| iSup_le fun ⟨h, h1, h2⟩ ↦ by
  exfalso; fin_cases i <;> fin_cases j <;> fin_cases h <;>
    first | exact hij rfl | exact h1 rfl | exact h2 rfl
end LengthPreliminaries
section ReducibilityLengthBounds
variable {O : Type uO} {R : Type uR} {k : Type uK} {G : Type uG}
  [CommRing O] [CommRing R] [Field k] [Monoid G] [Algebra O R] [Algebra O k] [Algebra R k]
  {r : ℕ} {B : Fin r → Fin r → Type uB} [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]
private theorem finrank_reducedOffDiag_le_selmer {D : ReducibleBorelGmaDeformDatum O R k G r B}
    (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D)
    (hsurjR : Function.Surjective (algebraMap R k)) {i j : Fin r} (hij : i ≠ j)
    (hspan : IsBlockCoordSpanning D i j) (hsep : IsAdaptedIdempSep D i j)
    {Places : Type uP} {LocG : Places → Type uL} [∀ v, Monoid (LocG v)]
    (S : SelmerLocalCondition G k (D.resChar j) (D.resChar i) Places LocG)
    (hadm : IsOffDiagSelmerAdmissible hAlg hRep hij S) [Module.Finite k (SelmerExt1 S)] :
    let _ : Module k (ReducedOffDiagBlock D i j) :=
      augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j)
    Module.Finite k (ReducedOffDiagBlock D i j) ∧
      Module.finrank k (ReducedOffDiagBlock D i j) ≤ Module.finrank k (SelmerExt1 S) := by
  let modB := augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j)
  let Φ : (@LinearMap k k _ _ (RingHom.id k) (ReducedOffDiagBlock D i j) k _ _ modB _) →ₗ[k]
      SelmerExt1 S :=
    { toFun := fun g ↦ ⟨offDiagExtMap hAlg hRep hij ((homREquivDualK hsurjR _).symm g), hadm _⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp), map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  exact @finrank_le_of_dual_injective k _ (ReducedOffDiagBlock D i j) (SelmerExt1 S) _ modB _ _ _ Φ
    fun _ _ h ↦ (homREquivDualK hsurjR _).symm.injective
      (offDiagExtMap_injective hAlg hRep hij hspan hsep (congrArg Subtype.val h))

/-- Cotangent quotient of the total reducibility ideal: `I_tot(D) / (m_R * I_tot(D))`. -/
abbrev ReducibilityIdealCotangent (D : ReducibleBorelGmaDeformDatum O R k G r B) : Type uR :=
  totalRedIdeal D ⧸ (borelAugIdeal R k • (⊤ : Submodule R (totalRedIdeal D)))

/-- `borelAugIdeal R k` annihilates `ReducibilityIdealCotangent D`. -/
theorem borelAugIdeal_ann_reducibilityIdealCotangent
    (D : ReducibleBorelGmaDeformDatum O R k G r B) :
    ∀ a ∈ borelAugIdeal R k, ∀ q : ReducibilityIdealCotangent D, a • q = 0 := fun a ha q ↦ by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
  change Submodule.Quotient.mk (a • x) = 0; rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_smul ha trivial
section SelmerLengthTheorems
variable {Places : Fin r → Fin r → Type uP} {LocG : ∀ i j, Places i j → Type uL}
  [∀ i j v, Monoid (LocG i j v)]
  (D : ReducibleBorelGmaDeformDatum O R k G r B)
  (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D)
  (hsurjR : Function.Surjective (algebraMap R k))
  (hPath : ∀ i j : Fin r, i ≠ j → pathSubmod D i j ≤ borelAugIdeal R k • ⊤)
  (hSpan : ∀ i j : Fin r, i ≠ j → IsBlockCoordSpanning D i j)
  (hSep : ∀ i j : Fin r, i ≠ j → IsAdaptedIdempSep D i j)
  (S : ∀ i j : Fin r,
    SelmerLocalCondition G k (D.resChar j) (D.resChar i) (Places i j) (LocG i j))
  (hOffAdm : ∀ (i j : Fin r) (hij : i ≠ j), IsOffDiagSelmerAdmissible hAlg hRep hij (S i j))
  [∀ i j : Fin r, Module.Finite k (SelmerExt1 (S i j))]
include hAlg hRep hsurjR hPath hSpan hSep hOffAdm
/-- Bilinear Selmer length bound on `I_tot(D) / (m_R * I_tot(D))`. -/
theorem reducibilityIdeal_cotangent_length_le_selmer_prod :
    Module.length R (ReducibilityIdealCotangent D) ≤
      ∑ i : Fin r, ∑ j : {j : Fin r // i < j},
        ((Module.finrank k (SelmerExt1 (S i j.1)) *
          Module.finrank k (SelmerExt1 (S j.1 i)) : ℕ) : ℕ∞) := by
  classical
  let Q := ReducibilityIdealCotangent D
  let qProj := (borelAugIdeal R k • (⊤ : Submodule R (totalRedIdeal D))).mkQ
  let _ : Module k Q := augQuotModuleK hsurjR (borelAugIdeal_ann_reducibilityIdealCotangent D)
  have _ : IsScalarTower R k Q :=
    ⟨fun _ _ _ ↦ by rw [Algebra.smul_def, mul_smul, augQuotModuleK_smul]⟩
  have hRelEq : ∀ (i j : Fin r), i ≠ j →
      reducedOffDiagRel D i j = borelAugIdeal R k • (⊤ : Submodule R (B i j)) :=
    fun i j hij ↦ sup_eq_left.mpr (hPath i j hij)
  let Idx := {p : Fin r × Fin r // p.1 < p.2}
  let mkElem (i j : Fin r) (hij : i ≠ j) (x : B i j) (y : B j i) : totalRedIdeal D :=
    ⟨D.diagProj i (D.gmaMul i j i x y),
      Ideal.mem_iSup_of_mem i (Ideal.mem_iSup_of_mem ⟨j, hij⟩ (Ideal.subset_span ⟨(x, y), rfl⟩))⟩
  let pairIm (p : Idx) : Submodule k Q := Submodule.span k (Set.range fun uv : B p.1.1 p.1.2 ×
    B p.1.2 p.1.1 ↦ qProj (mkElem p.1.1 p.1.2 (ne_of_lt p.2) uv.1 uv.2))
  have hPairBound : ∀ p : Idx, Module.Finite k (pairIm p) ∧ Module.finrank k (pairIm p) ≤
      Module.finrank k (SelmerExt1 (S p.1.1 p.1.2)) *
        Module.finrank k (SelmerExt1 (S p.1.2 p.1.1)) := by
    rintro ⟨⟨i, j⟩, hij_lt⟩; have hij := ne_of_lt hij_lt; have hji := hij.symm
    let _ : Module k (ReducedOffDiagBlock D i j) :=
      augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j)
    let _ : Module k (ReducedOffDiagBlock D j i) :=
      augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D j i)
    have hB1 := finrank_reducedOffDiag_le_selmer hAlg hRep hsurjR hij (hSpan i j hij)
      (hSep i j hij) (S i j) (hOffAdm i j hij)
    have hB2 := finrank_reducedOffDiag_le_selmer hAlg hRep hsurjR hji (hSpan j i hji)
      (hSep j i hji) (S j i) (hOffAdm j i hji)
    have _ : Module.Finite k (ReducedOffDiagBlock D i j) := hB1.1
    have _ : Module.Finite k (ReducedOffDiagBlock D j i) := hB2.1
    let p : Idx := ⟨(i, j), hij_lt⟩
    let rawPair : B i j →ₗ[R] B j i →ₗ[R] pairIm p :=
      LinearMap.mk₂ R (fun x y ↦ ⟨qProj (mkElem i j hij x y), Submodule.subset_span ⟨(x, y), rfl⟩⟩)
        (fun _ _ _ ↦ Subtype.ext <| by change qProj _ = _ + _; rw [← map_add]
                                       exact congrArg qProj (Subtype.ext (by simp [mkElem])))
        (fun _ _ _ ↦ Subtype.ext <| by change qProj _ = _ • _; rw [← map_smul]
                                       exact congrArg qProj (Subtype.ext (by simp [mkElem])))
        (fun _ _ _ ↦ Subtype.ext <| by change qProj _ = _ + _; rw [← map_add]
                                       exact congrArg qProj (Subtype.ext (by simp [mkElem])))
        (fun _ _ _ ↦ Subtype.ext <| by change qProj _ = _ • _; rw [← map_smul]
                                       exact congrArg qProj (Subtype.ext (by simp [mkElem])))
    let liftR : B i j →ₗ[R] (ReducedOffDiagBlock D j i →ₗ[R] pairIm p) :=
      { toFun := fun x ↦ Submodule.liftQ _ (rawPair x) (by
          rw [hRelEq j i hji, Submodule.smul_le]; intro a ha y _; rw [LinearMap.mem_ker]
          apply Subtype.ext; change qProj (mkElem i j hij x (a • y)) = 0
          rw [show mkElem i j hij x (a • y) = a • mkElem i j hij x y from
            Subtype.ext (by simp [mkElem]), map_smul]
          exact borelAugIdeal_ann_reducibilityIdealCotangent D a ha _)
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun q2 ↦ by
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q2
          change rawPair (x₁ + x₂) y = rawPair x₁ y + rawPair x₂ y
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun s x ↦ LinearMap.ext fun q2 ↦ by
          obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q2
          change rawPair (s • x) y = s • rawPair x y; rw [map_smul, LinearMap.smul_apply] }
    let βR : ReducedOffDiagBlock D i j →ₗ[R] ReducedOffDiagBlock D j i →ₗ[R] pairIm p :=
      Submodule.liftQ _ liftR (by
        rw [hRelEq i j hij, Submodule.smul_le]; intro a ha x _; rw [LinearMap.mem_ker]
        apply LinearMap.ext; intro q2; obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q2
        apply Subtype.ext; change qProj (mkElem i j hij (a • x) y) = 0
        rw [show mkElem i j hij (a • x) y = a • mkElem i j hij x y from
          Subtype.ext (by simp [mkElem]), map_smul]
        exact borelAugIdeal_ann_reducibilityIdealCotangent D a ha _)
    let β : ReducedOffDiagBlock D i j →ₗ[k] ReducedOffDiagBlock D j i →ₗ[k] pairIm p :=
      LinearMap.mk₂ k (fun q1 q2 ↦ βR q1 q2) (fun _ _ _ ↦ by simp)
        (fun c _ _ ↦ by
          obtain ⟨s, rfl⟩ := hsurjR c; rw [augQuotModuleK_smul, map_smul, LinearMap.smul_apply]
          exact Subtype.ext (augQuotModuleK_smul _ _ _ _).symm)
        (fun _ _ _ ↦ map_add _ _ _)
        (fun c _ _ ↦ by
          obtain ⟨s, rfl⟩ := hsurjR c; rw [augQuotModuleK_smul, map_smul]
          exact Subtype.ext (augQuotModuleK_smul _ _ _ _).symm)
    have hres := finrank_le_mul_of_bilinear_span β (eq_top_iff.mpr fun ⟨_, hz⟩ _ ↦
      Submodule.span_induction (fun _ ⟨⟨x, y⟩, hxy⟩ ↦ Submodule.subset_span
          ⟨(reducedOffDiagMk D i j x, reducedOffDiagMk D j i y), Subtype.ext hxy⟩)
        (Submodule.zero_mem _) (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
        (fun c _ _ hu ↦ Submodule.smul_mem _ c hu) hz)
    exact ⟨hres.1, hres.2.trans (Nat.mul_le_mul hB1.2 hB2.2)⟩
  have hSupTop : (⨆ p : Idx, pairIm p) = ⊤ := by
    let J : Ideal R := Submodule.map (totalRedIdeal D).subtype
      (Submodule.comap qProj ((⨆ p : Idx, pairIm p).restrictScalars R))
    have hJ : totalRedIdeal D ≤ J := (totalRedIdeal_eq_iSup_lt hAlg).symm ▸
      iSup_le fun i ↦ iSup_le fun j ↦ (blockPairIdeal_le_iff D i j.1 J).mpr fun x y ↦
        ⟨mkElem i j.1 (ne_of_lt j.2) x y, Submodule.mem_iSup_of_mem (⟨(i, j.1), j.2⟩ : Idx)
          (Submodule.subset_span ⟨(x, y), rfl⟩), rfl⟩
    rw [eq_top_iff]; intro q _; obtain ⟨⟨_, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨⟨_, _⟩, hyL, hyx⟩ := hJ hx; subst hyx; exact hyL
  let P := ∀ p : Idx, pairIm p
  have _ : ∀ p : Idx, Module.Finite k (pairIm p) := fun p ↦ (hPairBound p).1
  let sumMap : P →ₗ[k] Q :=
    { toFun := fun f ↦ ∑ p : Idx, (f p : Q)
      map_add' := fun f g ↦ by change ∑ p : Idx, ((f p : Q) + (g p : Q)) = _; exact
        Finset.sum_add_distrib
      map_smul' := fun c f ↦ by change ∑ p : Idx, c • (f p : Q) = _; exact Finset.smul_sum.symm }
  have hsumSurj : Function.Surjective sumMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hSupTop]
    refine iSup_le fun p₀ q hq ↦ ⟨fun p ↦ if h : p = p₀ then h ▸ ⟨q, hq⟩ else 0, ?_⟩
    change ∑ p : Idx, ((if h : p = p₀ then h ▸ (⟨q, hq⟩ : pairIm p₀) else 0 : pairIm p) : Q) = q
    rw [Finset.sum_eq_single p₀ (fun _ _ hp ↦ by simp [hp]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hdimQ : Module.finrank k Q ≤ ∑ i : Fin r, ∑ j : {j : Fin r // i < j},
      Module.finrank k (SelmerExt1 (S i j.1)) * Module.finrank k (SelmerExt1 (S j.1 i)) := by
    let eIdx : (Σ i : Fin r, {j : Fin r // i < j}) ≃ Idx :=
      ⟨fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩, fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h1 : Module.finrank k Q ≤ ∑ p : Idx, Module.finrank k (SelmerExt1 (S p.1.1 p.1.2)) *
        Module.finrank k (SelmerExt1 (S p.1.2 p.1.1)) :=
      (LinearMap.finrank_le_finrank_of_surjective hsumSurj).trans <| by
        rw [show Module.finrank k P = ∑ p : Idx, Module.finrank k (pairIm p) by
          simp [P, Module.finrank_pi_fintype]]
        exact Finset.sum_le_sum fun p _ ↦ (hPairBound p).2
    exact h1.trans_eq (by rw [← Fintype.sum_equiv eIdx _ _ (fun _ ↦ rfl), Fintype.sum_sigma]; rfl)
  rw [length_eq_finrank_of_augAnn hsurjR (borelAugIdeal_ann_reducibilityIdealCotangent D)
    (Module.Finite.of_surjective sumMap hsumSurj)]
  exact_mod_cast hdimQ

/-- Linear Selmer length bound on `I_tot(D) / (m_R * I_tot(D))` under opposite-side cyclicity. -/
theorem reducibilityIdeal_cotangent_length_le_selmer_sum
    (hOpp : ∀ (i : Fin r) (j : {j : Fin r // i < j}),
      Module.finrank k (SelmerExt1 (S j.1 i)) ≤ 1) :
    Module.length R (ReducibilityIdealCotangent D) ≤
      ∑ i : Fin r, ∑ j : {j : Fin r // i < j}, (Module.finrank k (SelmerExt1 (S i j.1)) : ℕ∞) :=
  (reducibilityIdeal_cotangent_length_le_selmer_prod D hAlg hRep hsurjR hPath hSpan hSep S
    hOffAdm).trans <| Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      exact_mod_cast (Nat.mul_le_mul_left _ (hOpp i j)).trans_eq (Nat.mul_one _)

/-- Reducibility ideal length bound by Bloch-Kato Selmer sum (`m_R * I_tot(D) = 0`, cyclic dual). -/
theorem reducibilityIdeal_length_le_selmer_sum
    (hOpp : ∀ (i : Fin r) (j : {j : Fin r // i < j}),
      Module.finrank k (SelmerExt1 (S j.1 i)) ≤ 1)
    (hSqZero : borelAugIdeal R k • (⊤ : Submodule R (totalRedIdeal D)) = ⊥) :
    Module.length R (totalRedIdeal D) ≤
      ∑ i : Fin r, ∑ j : {j : Fin r // i < j}, (Module.finrank k (SelmerExt1 (S i j.1)) : ℕ∞) := by
  rw [(Submodule.quotEquivOfEqBot _ hSqZero).symm.length_eq]
  exact reducibilityIdeal_cotangent_length_le_selmer_sum D hAlg hRep hsurjR hPath hSpan hSep S
    hOffAdm hOpp

/-- Arbitrary-depth reducibility ideal length bound when `m_R = (ϖ)` and `ϖ^N • I_tot(D) = 0`. -/
theorem reducibilityIdeal_length_le_depth_mul_selmer_sum
    (hOpp : ∀ (i : Fin r) (j : {j : Fin r // i < j}),
      Module.finrank k (SelmerExt1 (S j.1 i)) ≤ 1)
    (ϖ : R) (hPrin : borelAugIdeal R k = Ideal.span {ϖ}) (N : ℕ)
    (hNil : ∀ x : totalRedIdeal D, ϖ ^ N • x = 0) :
    Module.length R (totalRedIdeal D) ≤
      (N : ℕ∞) * ∑ i : Fin r, ∑ j : {j : Fin r // i < j},
        (Module.finrank k (SelmerExt1 (S i j.1)) : ℕ∞) := by
  have h1 := length_le_mul_of_pow_smul_eq_zero ϖ N hNil; rw [← hPrin] at h1
  exact h1.trans (mul_le_mul_right (reducibilityIdeal_cotangent_length_le_selmer_sum D hAlg hRep
    hsurjR hPath hSpan hSep S hOffAdm hOpp) _)
end SelmerLengthTheorems
end ReducibilityLengthBounds

/-! ### 2. Degree-2 Galois Cohomology, Cup Products, and Lift Obstructions -/
section CupProductObstructions
variable {G : Type uG} [Monoid G] {k : Type uK} [Field k]
/-- Degree-`2` twisted Hochschild differential `d^2 : (G × G → k) →ₗ[k] (G × G × G → k)`. -/
@[expose] def galDiff2 (chi_a chi_b : G →* kˣ) : (G × G → k) →ₗ[k] (G × G × G → k) where
  toFun η t := (chi_a t.1 : k) * η (t.2.1, t.2.2) - η (t.1 * t.2.1, t.2.2) +
    η (t.1, t.2.1 * t.2.2) - η (t.1, t.2.1) * (chi_b t.2.2 : k)
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply]; ring
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Degree-2 cochain complex identity `galDiff2 ∘ galDiff1 = 0`. -/
theorem galDiff2_comp_galDiff1 (chi_a chi_b : G →* kˣ) :
    (galDiff2 chi_a chi_b).comp (galDiff1 chi_a chi_b) = 0 :=
  LinearMap.ext fun c ↦ funext fun ⟨g₁, g₂, g₃⟩ ↦ by
    change (chi_a g₁ : k) * ((chi_a g₂ : k) * c g₃ - c (g₂ * g₃) + c g₂ * (chi_b g₃ : k)) -
      ((chi_a (g₁ * g₂) : k) * c g₃ - c ((g₁ * g₂) * g₃) + c (g₁ * g₂) * (chi_b g₃ : k)) +
      ((chi_a g₁ : k) * c (g₂ * g₃) - c (g₁ * (g₂ * g₃)) + c g₁ * (chi_b (g₂ * g₃) : k)) -
      ((chi_a g₁ : k) * c g₂ - c (g₁ * g₂) + c g₁ * (chi_b g₂ : k)) * (chi_b g₃ : k) = 0
    simp only [map_mul, Units.val_mul, mul_assoc]; ring

/-- Twisted `2`-cocycle space `Z^2(G, Hom_k(chi_b, chi_a)) = ker (galDiff2 chi_a chi_b)`. -/
@[expose] def galTwoCocycleSubmod (chi_a chi_b : G →* kˣ) : Submodule k (G × G → k) :=
  LinearMap.ker (galDiff2 chi_a chi_b)

/-- Twisted `2`-coboundary subspace `B^2(G, Hom_k(chi_b, chi_a)) = range (galDiff1 chi_a chi_b)`. -/
@[expose] def galTwoCoboundSubmod (chi_a chi_b : G →* kˣ) : Submodule k (G × G → k) :=
  LinearMap.range (galDiff1 chi_a chi_b)

/-- Corestricted `2`-coboundary map `(G → k) →ₗ[k] galTwoCocycleSubmod chi_a chi_b`. -/
@[expose] def twoCoboundToCocycle (chi_a chi_b : G →* kˣ) :
    (G → k) →ₗ[k] galTwoCocycleSubmod chi_a chi_b :=
  LinearMap.codRestrict (galTwoCocycleSubmod chi_a chi_b) (galDiff1 chi_a chi_b) fun c ↦
    LinearMap.mem_ker.mpr <| congrArg (fun f : (G → k) →ₗ[k] (G × G × G → k) ↦ f c)
      (galDiff2_comp_galDiff1 chi_a chi_b)

/-- Global degree-2 Galois extension group `Ext^2_{k[G]}(chi_b, chi_a) = Z^2 / B^2`. -/
abbrev GlobalExt2 (chi_b chi_a : G →* kˣ) : Type (max uG uK) :=
  galTwoCocycleSubmod chi_a chi_b ⧸ LinearMap.range (twoCoboundToCocycle chi_a chi_b)

/-- Canonical degree-2 cohomology projection `Z^2 →ₗ[k] GlobalExt2 chi_b chi_a`. -/
@[expose] def ext2Mk (chi_a chi_b : G →* kˣ) :
    galTwoCocycleSubmod chi_a chi_b →ₗ[k] GlobalExt2 chi_b chi_a :=
  (LinearMap.range (twoCoboundToCocycle chi_a chi_b)).mkQ

/-- Vanishing characterization of cohomology classes in `GlobalExt2`. -/
theorem ext2Mk_eq_zero_iff (chi_a chi_b : G →* kˣ) (η : galTwoCocycleSubmod chi_a chi_b) :
    ext2Mk chi_a chi_b η = 0 ↔ (η : G × G → k) ∈ galTwoCoboundSubmod chi_a chi_b := by
  rw [ext2Mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, congrArg Subtype.val hh⟩, fun ⟨h, hh⟩ ↦ ⟨h, Subtype.ext hh⟩⟩

/-- Commuting-pair non-vanishing criterion for `GlobalExt2`. -/
theorem ext2Mk_ne_zero_of_commute {chi_a chi_b : G →* kˣ} (η : galTwoCocycleSubmod chi_a chi_b)
    {g₁ g₂ : G} (hcomm : g₁ * g₂ = g₂ * g₁)
    (heq1 : (chi_a g₁ : k) = (chi_b g₁ : k)) (heq2 : (chi_a g₂ : k) = (chi_b g₂ : k))
    (hne : η.1 (g₁, g₂) ≠ η.1 (g₂, g₁)) : ext2Mk chi_a chi_b η ≠ 0 := by
  intro h0; rcases (ext2Mk_eq_zero_iff chi_a chi_b η).mp h0 with ⟨h, hh⟩
  have h12 : (chi_a g₁ : k) * h g₂ - h (g₁ * g₂) + h g₁ * (chi_b g₂ : k) = η.1 (g₁, g₂) :=
    congrFun hh (g₁, g₂)
  have h21 : (chi_a g₂ : k) * h g₁ - h (g₂ * g₁) + h g₂ * (chi_b g₁ : k) = η.1 (g₂, g₁) :=
    congrFun hh (g₂, g₁)
  apply hne; rw [← h12, ← h21, hcomm, heq1, heq2]; ring

/-- Raw cochain cup product `(c₁ ∪ c₂)(g₁, g₂) = c₁(g₁) * c₂(g₂)`. -/
@[expose] def cupCochain (c₁ c₂ : G → k) (p : G × G) : k := c₁ p.1 * c₂ p.2

/-- The cup product of two twisted `1`-cocycles is a twisted `2`-cocycle. -/
theorem cupCochain_mem_twoCocycle {chi_a chi_b chi_c : G →* kˣ}
    {c₁ c₂ : G → k} (h₁ : c₁ ∈ galCocycleSubmod chi_a chi_b)
    (h₂ : c₂ ∈ galCocycleSubmod chi_b chi_c) :
    cupCochain c₁ c₂ ∈ galTwoCocycleSubmod chi_a chi_c := by
  rw [galTwoCocycleSubmod, LinearMap.mem_ker]; funext ⟨g₁, g₂, g₃⟩
  have hc1 := (mem_galCocycleSubmod_iff.mp h₁) g₁ g₂
  have hc2 := (mem_galCocycleSubmod_iff.mp h₂) g₂ g₃
  change (chi_a g₁ : k) * (c₁ g₂ * c₂ g₃) - c₁ (g₁ * g₂) * c₂ g₃ +
    c₁ g₁ * c₂ (g₂ * g₃) - c₁ g₁ * c₂ g₂ * (chi_c g₃ : k) = 0; rw [hc1, hc2]; ring

/-- Bilinear cup product `extCupProd : GlobalExt1 chi_b chi_a →ₗ GlobalExt1 chi_c chi_b →ₗ Ext2`. -/
@[expose] def extCupProd (chi_a chi_b chi_c : G →* kˣ) :
    GlobalExt1 chi_b chi_a →ₗ[k] GlobalExt1 chi_c chi_b →ₗ[k] GlobalExt2 chi_c chi_a := by
  let raw : galCocycleSubmod chi_a chi_b →ₗ[k]
      galCocycleSubmod chi_b chi_c →ₗ[k] GlobalExt2 chi_c chi_a :=
    LinearMap.mk₂ k (fun c₁ c₂ ↦ ext2Mk chi_a chi_c
        ⟨cupCochain c₁.1 c₂.1, cupCochain_mem_twoCocycle c₁.2 c₂.2⟩)
      (fun c₁ c₁' c₂ ↦ by rw [← map_add]; exact congrArg _ (Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
        change (c₁.1 _ + c₁'.1 _) * c₂.1 _ = c₁.1 _ * c₂.1 _ + c₁'.1 _ * c₂.1 _; ring))
      (fun r c₁ c₂ ↦ by rw [← map_smul]; exact congrArg _ (Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
        change (r * c₁.1 _) * c₂.1 _ = r * (c₁.1 _ * c₂.1 _); ring))
      (fun c₁ c₂ c₂' ↦ by rw [← map_add]; exact congrArg _ (Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
        change c₁.1 _ * (c₂.1 _ + c₂'.1 _) = c₁.1 _ * c₂.1 _ + c₁.1 _ * c₂'.1 _; ring))
      (fun r c₁ c₂ ↦ by rw [← map_smul]; exact congrArg _ (Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
        change c₁.1 _ * (r * c₂.1 _) = r * (c₁.1 _ * c₂.1 _); ring))
  let liftR : galCocycleSubmod chi_a chi_b →ₗ[k]
      (GlobalExt1 chi_c chi_b →ₗ[k] GlobalExt2 chi_c chi_a) :=
    { toFun := fun c₁ ↦ Submodule.liftQ _ (raw c₁) (by
        rintro _ ⟨s, rfl⟩; rw [LinearMap.mem_ker]; change ext2Mk chi_a chi_c _ = 0
        rw [ext2Mk_eq_zero_iff]; refine ⟨fun g ↦ c₁.1 g * s, funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
        have hc1 := (mem_galCocycleSubmod_iff.mp c₁.2) g₁ g₂
        change (chi_a g₁ : k) * (c₁.1 g₂ * s) - c₁.1 (g₁ * g₂) * s + c₁.1 g₁ * s * (chi_c g₂ : k) =
          c₁.1 g₁ * (((chi_c g₂ : k) - (chi_b g₂ : k)) * s); rw [hc1]; ring)
      map_add' := fun _ _ ↦ LinearMap.ext fun q2 ↦ by
        obtain ⟨c₂, rfl⟩ := Submodule.mkQ_surjective _ q2
        change raw (_ + _) c₂ = raw _ c₂ + raw _ c₂; rw [map_add, LinearMap.add_apply]
      map_smul' := fun r c₁ ↦ LinearMap.ext fun q2 ↦ by
        obtain ⟨c₂, rfl⟩ := Submodule.mkQ_surjective _ q2
        change raw (r • c₁) c₂ = (RingHom.id k r) • raw c₁ c₂
        rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact Submodule.liftQ _ liftR (by
    rintro _ ⟨s, rfl⟩; rw [LinearMap.mem_ker]; apply LinearMap.ext; intro q2
    obtain ⟨c₂, rfl⟩ := Submodule.mkQ_surjective _ q2
    change ext2Mk chi_a chi_c _ = 0; rw [ext2Mk_eq_zero_iff]
    refine ⟨fun g ↦ -(s * c₂.1 g), funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
    have hc2 := (mem_galCocycleSubmod_iff.mp c₂.2) g₁ g₂
    change (chi_a g₁ : k) * -(s * c₂.1 g₂) - -(s * c₂.1 (g₁ * g₂)) +
      -(s * c₂.1 g₁) * (chi_c g₂ : k) = (((chi_b g₁ : k) - (chi_a g₁ : k)) * s) * c₂.1 g₂
    rw [hc2]; ring)

/-- Evaluation of `extCupProd` on quotient classes `ext1Mk`. -/
theorem extCupProd_mk (chi_a chi_b chi_c : G →* kˣ) (c₁ : galCocycleSubmod chi_a chi_b)
    (c₂ : galCocycleSubmod chi_b chi_c) :
    extCupProd chi_a chi_b chi_c (ext1Mk chi_a chi_b c₁) (ext1Mk chi_b chi_c c₂) =
      ext2Mk chi_a chi_c ⟨cupCochain c₁.1 c₂.1, cupCochain_mem_twoCocycle c₁.2 c₂.2⟩ := rfl

private theorem selfCup_primitive_eq [Invertible (2 : k)] (chi : G →* kˣ)
    (a : galCocycleSubmod chi chi) (g₁ g₂ : G) :
    ⅟(2 : k) * (((chi (g₁ * g₂))⁻¹ : kˣ) : k) * (a.1 (g₁ * g₂)) ^ 2 =
      (chi g₁ : k) * (⅟(2 : k) * (((chi g₂)⁻¹ : kˣ) : k) * (a.1 g₂) ^ 2) +
      a.1 g₁ * a.1 g₂ + (⅟(2 : k) * (((chi g₁)⁻¹ : kˣ) : k) * (a.1 g₁) ^ 2) * (chi g₂ : k) := by
  have ha := (mem_galCocycleSubmod_iff.mp a.2) g₁ g₂
  have hinv : (((chi (g₁ * g₂))⁻¹ : kˣ) : k) = (((chi g₁)⁻¹ : kˣ) : k) * (((chi g₂)⁻¹ : kˣ) : k) :=
    by simp only [map_mul, mul_inv, Units.val_mul]
  have hu1 : (chi g₁ : k) * (((chi g₁)⁻¹ : kˣ) : k) = 1 := by exact_mod_cast Units.mul_inv (chi g₁)
  have hu2 : (chi g₂ : k) * (((chi g₂)⁻¹ : kˣ) : k) = 1 := by exact_mod_cast Units.mul_inv (chi g₂)
  rw [hinv, ha]
  linear_combination (⅟(2 : k) * (chi g₁ : k) * (((chi g₂)⁻¹ : kˣ) : k) * (a.1 g₂) ^ 2) * hu1 +
    (⅟(2 : k) * (((chi g₁)⁻¹ : kˣ) : k) * (chi g₂ : k) * (a.1 g₁) ^ 2) * hu2 +
    (a.1 g₁ * a.1 g₂) * (2 * ⅟(2 : k) * (chi g₁ : k) * (((chi g₁)⁻¹ : kˣ) : k) * hu2 +
      2 * ⅟(2 : k) * hu1 + mul_invOf_self (2 : k))

/-- Self-cup vanishing in odd characteristic (`[Invertible (2 : k)]`): `a ∪ a = 0`. -/
theorem extCupProd_self_eq_zero [Invertible (2 : k)] (chi : G →* kˣ) (a : GlobalExt1 chi chi) :
    extCupProd chi chi chi a a = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ a
  change extCupProd chi chi chi (ext1Mk chi chi c) (ext1Mk chi chi c) = 0
  rw [extCupProd_mk, ext2Mk_eq_zero_iff]
  refine ⟨fun g ↦ -(⅟(2 : k)) * (((chi g)⁻¹ : kˣ) : k) * (c.1 g) ^ 2, funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
  change (chi g₁ : k) * (-(⅟(2 : k)) * (((chi g₂)⁻¹ : kˣ) : k) * (c.1 g₂) ^ 2) -
    (-(⅟(2 : k)) * (((chi (g₁ * g₂))⁻¹ : kˣ) : k) * (c.1 (g₁ * g₂)) ^ 2) +
    (-(⅟(2 : k)) * (((chi g₁)⁻¹ : kˣ) : k) * (c.1 g₁) ^ 2) * (chi g₂ : k) = c.1 g₁ * c.1 g₂
  linear_combination selfCup_primitive_eq chi c g₁ g₂

/-- Data-only truncated cubic Artinian ring `TruncCubeRing R = R[ε]/(ε^3)`. -/
structure TruncCubeRing (R : Type*) where
  /-- Constant coefficient `c_0`. -/
  c0 : R
  /-- Linear coefficient `c_1` of `ε`. -/
  c1 : R
  /-- Quadratic coefficient `c_2` of `ε^2`. -/
  c2 : R
  deriving DecidableEq

/-- Extensionality for `TruncCubeRing R`. -/
@[scoped ext] theorem TruncCubeRing.ext {R : Type*} {x y : TruncCubeRing R}
    (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by cases x; cases y; congr

/-- Commutative ring structure on `TruncCubeRing R = R[ε]/(ε^3)`. -/
scoped instance instCommRingTruncCubeRing (R : Type*) [CommRing R] :
    CommRing (TruncCubeRing R) where
  zero := ⟨0, 0, 0⟩; one := ⟨1, 0, 0⟩; natCast n := ⟨n, 0, 0⟩; intCast n := ⟨n, 0, 0⟩
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩; neg x := ⟨-x.c0, -x.c1, -x.c2⟩
  mul x y := ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0⟩
  nsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩; zsmul n x := ⟨n • x.c0, n • x.c1, n • x.c2⟩
  add_assoc _ _ _ := TruncCubeRing.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TruncCubeRing.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := TruncCubeRing.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := TruncCubeRing.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := TruncCubeRing.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  nsmul_zero _ := TruncCubeRing.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := TruncCubeRing.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := TruncCubeRing.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := TruncCubeRing.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
    (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := TruncCubeRing.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
    (SubNegMonoid.zsmul_neg' n _)
  natCast_zero := TruncCubeRing.ext Nat.cast_zero rfl rfl
  natCast_succ _ := TruncCubeRing.ext (Nat.cast_succ _) (add_zero _).symm (add_zero _).symm
  intCast_ofNat _ := TruncCubeRing.ext (Int.cast_natCast _) rfl rfl
  intCast_negSucc _ := TruncCubeRing.ext (Int.cast_negSucc _) neg_zero.symm neg_zero.symm
  mul_assoc x y z := TruncCubeRing.ext (mul_assoc _ _ _)
    (by change (x.c0 * y.c0) * z.c1 + (x.c0 * y.c1 + x.c1 * y.c0) * z.c0 =
        x.c0 * (y.c0 * z.c1 + y.c1 * z.c0) + x.c1 * (y.c0 * z.c0); ring)
    (by change (x.c0 * y.c0) * z.c2 + (x.c0 * y.c1 + x.c1 * y.c0) * z.c1 + (x.c0 * y.c2 +
        x.c1 * y.c1 + x.c2 * y.c0) * z.c0 = x.c0 * (y.c0 * z.c2 + y.c1 * z.c1 + y.c2 * z.c0) +
        x.c1 * (y.c0 * z.c1 + y.c1 * z.c0) + x.c2 * (y.c0 * z.c0); ring)
  one_mul _ := TruncCubeRing.ext (one_mul _) (by change 1 * _ + 0 * _ = _; ring)
    (by change 1 * _ + 0 * _ + 0 * _ = _; ring)
  mul_one _ := TruncCubeRing.ext (mul_one _) (by change _ * 0 + _ * 1 = _; ring)
    (by change _ * 0 + _ * 0 + _ * 1 = _; ring)
  left_distrib x y z := TruncCubeRing.ext (left_distrib _ _ _)
    (by change x.c0 * (y.c1 + z.c1) + x.c1 * (y.c0 + z.c0) =
        (x.c0 * y.c1 + x.c1 * y.c0) + (x.c0 * z.c1 + x.c1 * z.c0); ring)
    (by change x.c0 * (y.c2 + z.c2) + x.c1 * (y.c1 + z.c1) + x.c2 * (y.c0 + z.c0) =
        (x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0) + (x.c0 * z.c2 + x.c1 * z.c1 + x.c2 * z.c0); ring)
  right_distrib x y z := TruncCubeRing.ext (right_distrib _ _ _)
    (by change (x.c0 + y.c0) * z.c1 + (x.c1 + y.c1) * z.c0 =
        (x.c0 * z.c1 + x.c1 * z.c0) + (y.c0 * z.c1 + y.c1 * z.c0); ring)
    (by change (x.c0 + y.c0) * z.c2 + (x.c1 + y.c1) * z.c1 + (x.c2 + y.c2) * z.c0 =
        (x.c0 * z.c2 + x.c1 * z.c1 + x.c2 * z.c0) + (y.c0 * z.c2 + y.c1 * z.c1 + y.c2 * z.c0); ring)
  zero_mul _ := TruncCubeRing.ext (zero_mul _) (by change 0 * _ + 0 * _ = 0; ring)
    (by change 0 * _ + 0 * _ + 0 * _ = 0; ring)
  mul_zero _ := TruncCubeRing.ext (mul_zero _) (by change _ * 0 + _ * 0 = 0; ring)
    (by change _ * 0 + _ * 0 + _ * 0 = 0; ring)
  mul_comm _ _ := TruncCubeRing.ext (mul_comm _ _) (by change _ * _ + _ * _ = _ * _ + _ * _; ring)
    (by change _ * _ + _ * _ + _ * _ = _ * _ + _ * _ + _ * _; ring)

private theorem tcrZero0 {R} [CommRing R] : (0 : TruncCubeRing R).c0 = 0 := rfl

private theorem tcrZero1 {R} [CommRing R] : (0 : TruncCubeRing R).c1 = 0 := rfl

private theorem tcrZero2 {R} [CommRing R] : (0 : TruncCubeRing R).c2 = 0 := rfl

private theorem tcrAdd0 {R} [CommRing R] (x y : TruncCubeRing R) : (x + y).c0 = x.c0 + y.c0 := rfl

private theorem tcrAdd1 {R} [CommRing R] (x y : TruncCubeRing R) : (x + y).c1 = x.c1 + y.c1 := rfl

private theorem tcrAdd2 {R} [CommRing R] (x y : TruncCubeRing R) : (x + y).c2 = x.c2 + y.c2 := rfl

private theorem tcrMul0 {R} [CommRing R] (x y : TruncCubeRing R) : (x * y).c0 = x.c0 * y.c0 := rfl

private theorem tcrMul1 {R} [CommRing R] (x y : TruncCubeRing R) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl

private theorem tcrMul2 {R} [CommRing R] (x y : TruncCubeRing R) :
    (x * y).c2 = x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 := rfl

private theorem gmaTwoScale_mul_eq {R} [CommRing R] (p b c : R) :
    (gmaTwoScale R p).mul b c = p * b * c := rfl

/-- Existence of a 2nd-order upper-triangular reducible lift over `k[ε]/(ε^3)`. -/
@[expose] def HasSecondOrderReducibleLift (chi_1 chi_2 : G →* kˣ) (a_1 a_2 c : G → k) : Prop :=
  ∃ ρ : G →* Matrix (Fin 2) (Fin 2) (TruncCubeRing k),
    (∀ g : G, (ρ g 0 0).c0 = (chi_1 g : k) ∧ (ρ g 0 0).c1 = a_1 g) ∧
    (∀ g : G, (ρ g 1 1).c0 = (chi_2 g : k) ∧ (ρ g 1 1).c1 = a_2 g) ∧
    (∀ g : G, (ρ g 0 1).c0 = 0 ∧ (ρ g 0 1).c1 = c g) ∧ (∀ g : G, ρ g 1 0 = 0)

/-- Nonzero cup product `[a_1] ∪ [c] + [c] ∪ [a_2] ≠ 0` rules out 2nd-order reducible lifts. -/
theorem cupProduct_obstruction_rules_out_reducible_lift (chi_1 chi_2 : G →* kˣ)
    (a_1 : galCocycleSubmod chi_1 chi_1) (a_2 : galCocycleSubmod chi_2 chi_2)
    (c : galCocycleSubmod chi_1 chi_2)
    (hobstr : extCupProd chi_1 chi_1 chi_2 (ext1Mk chi_1 chi_1 a_1) (ext1Mk chi_1 chi_2 c) +
      extCupProd chi_1 chi_2 chi_2 (ext1Mk chi_1 chi_2 c) (ext1Mk chi_2 chi_2 a_2) ≠ 0) :
    ¬ HasSecondOrderReducibleLift chi_1 chi_2 a_1.1 a_2.1 c.1 := by
  rintro ⟨ρ, h00, h11, h01, _⟩
  apply hobstr; rw [extCupProd_mk, extCupProd_mk, ← map_add, ext2Mk_eq_zero_iff]
  refine ⟨fun g ↦ -(ρ g 0 1).c2, funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
  have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) (TruncCubeRing k) ↦ (M 0 1).c2)
    (ρ.map_mul g₁ g₂)
  rw [Matrix.mul_apply, Fin.sum_univ_two, tcrAdd2, tcrMul2, tcrMul2, (h00 g₁).1, (h00 g₁).2,
    (h11 g₂).1, (h11 g₂).2, (h01 g₁).1, (h01 g₁).2, (h01 g₂).1, (h01 g₂).2] at hmul
  change (chi_1 g₁ : k) * -(ρ g₂ 0 1).c2 - -(ρ (g₁ * g₂) 0 1).c2 +
    -(ρ g₁ 0 1).c2 * (chi_2 g₂ : k) = a_1.1 g₁ * c.1 g₂ + c.1 g₁ * a_2.1 g₂
  linear_combination hmul

private theorem cocycle_map_one {chi_a chi_b : G →* kˣ} {c : G → k}
    (hc : c ∈ galCocycleSubmod chi_a chi_b) : c 1 = 0 := by
  have h := (mem_galCocycleSubmod_iff.mp hc) 1 1
  simp only [mul_one, map_one, Units.val_one, one_mul, mul_one] at h; linear_combination -h

/-- Exact characterization of 2nd-order reducible lifts in odd characteristic (`[Invertible 2]`). -/
theorem hasSecondOrderReducibleLift_iff_cupProduct_eq_zero [Invertible (2 : k)]
    (chi_1 chi_2 : G →* kˣ) (a_1 : galCocycleSubmod chi_1 chi_1)
    (a_2 : galCocycleSubmod chi_2 chi_2) (c : galCocycleSubmod chi_1 chi_2) :
    HasSecondOrderReducibleLift chi_1 chi_2 a_1.1 a_2.1 c.1 ↔
      extCupProd chi_1 chi_1 chi_2 (ext1Mk chi_1 chi_1 a_1) (ext1Mk chi_1 chi_2 c) +
        extCupProd chi_1 chi_2 chi_2 (ext1Mk chi_1 chi_2 c) (ext1Mk chi_2 chi_2 a_2) = 0 := by
  refine ⟨fun h ↦ by_contra fun hne ↦
    cupProduct_obstruction_rules_out_reducible_lift chi_1 chi_2 a_1 a_2 c hne h, fun h0 ↦ ?_⟩
  rw [extCupProd_mk, extCupProd_mk, ← map_add, ext2Mk_eq_zero_iff] at h0; rcases h0 with ⟨h, hh⟩
  let d1 : G → k := fun g ↦ ⅟(2 : k) * (((chi_1 g)⁻¹ : kˣ) : k) * (a_1.1 g) ^ 2
  let d2 : G → k := fun g ↦ ⅟(2 : k) * (((chi_2 g)⁻¹ : kˣ) : k) * (a_2.1 g) ^ 2
  have he1 : -h 1 = 0 := by
    have h1 := congrFun hh (1, 1)
    change (chi_1 1 : k) * h 1 - h (1 * 1) + h 1 * (chi_2 1 : k) =
      a_1.1 1 * c.1 1 + c.1 1 * a_2.1 1 at h1
    simp only [map_one, Units.val_one, mul_one, one_mul, cocycle_map_one a_1.2,
      cocycle_map_one a_2.2, cocycle_map_one c.2, mul_zero, add_zero] at h1; linear_combination -h1
  let ρ : G →* Matrix (Fin 2) (Fin 2) (TruncCubeRing k) :=
    { toFun := fun g ↦ Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => ⟨(chi_1 g : k), a_1.1 g, d1 g⟩
        | ⟨0, _⟩, ⟨_ + 1, _⟩ => ⟨0, c.1 g, -h g⟩
        | ⟨_ + 1, _⟩, ⟨0, _⟩ => 0 | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => ⟨(chi_2 g : k), a_2.1 g, d2 g⟩
      map_one' := by
        ext i j; fin_cases i <;> fin_cases j <;> apply TruncCubeRing.ext <;>
          simp [d1, d2, cocycle_map_one a_1.2, cocycle_map_one a_2.2, cocycle_map_one c.2, he1] <;>
          rfl
      map_mul' := fun g₁ g₂ ↦ by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        have ha1 := (mem_galCocycleSubmod_iff.mp a_1.2) g₁ g₂
        have ha2 := (mem_galCocycleSubmod_iff.mp a_2.2) g₁ g₂
        have hc := (mem_galCocycleSubmod_iff.mp c.2) g₁ g₂; have he := congrFun hh (g₁, g₂)
        change (chi_1 g₁ : k) * h g₂ - h (g₁ * g₂) + h g₁ * (chi_2 g₂ : k) =
          a_1.1 g₁ * c.1 g₂ + c.1 g₁ * a_2.1 g₂ at he
        fin_cases i <;> fin_cases j <;> (dsimp only; apply TruncCubeRing.ext <;>
          simp only [Matrix.of_apply, tcrAdd0, tcrAdd1, tcrAdd2, tcrMul0, tcrMul1, tcrMul2,
            tcrZero0, tcrZero1, tcrZero2, map_mul, Units.val_mul]) <;> first
          | ring1 | (rw [ha1]; ring1) | (rw [ha2]; ring1) | (rw [hc]; ring1) | linear_combination he
          | (dsimp only [d1]; rw [selfCup_primitive_eq chi_1 a_1 g₁ g₂]; ring1)
          | (dsimp only [d2]; rw [selfCup_primitive_eq chi_2 a_2 g₁ g₂]; ring1) }
  exact ⟨ρ, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩

/-- Existence of a 2nd-order `3 x 3` upper-triangular Borel lift over `k[ε]/(ε^3)`. -/
@[expose] def HasBorelThreeLift (chi_0 chi_1 chi_2 : G →* kˣ) (c_12 c_23 : G → k) : Prop :=
  ∃ ρ : G →* Matrix (Fin 3) (Fin 3) (TruncCubeRing k),
    (∀ g : G, (ρ g 0 0).c0 = (chi_0 g : k) ∧ (ρ g 1 1).c0 = (chi_1 g : k) ∧
      (ρ g 2 2).c0 = (chi_2 g : k)) ∧ (∀ g : G, (ρ g 0 1).c0 = 0 ∧ (ρ g 0 1).c1 = c_12 g) ∧
    (∀ g : G, (ρ g 1 2).c0 = 0 ∧ (ρ g 1 2).c1 = c_23 g) ∧
    (∀ g : G, (ρ g 0 2).c0 = 0 ∧ (ρ g 0 2).c1 = 0) ∧
    (∀ g : G, ρ g 1 0 = 0 ∧ ρ g 2 0 = 0 ∧ ρ g 2 1 = 0)

/-- Nonzero cup product `[c_12] ∪ [c_23] ≠ 0` rules out `3 x 3` Borel lifts. -/
theorem cupProduct_obstruction_rules_out_borelThree_lift (chi_0 chi_1 chi_2 : G →* kˣ)
    (c_12 : galCocycleSubmod chi_0 chi_1) (c_23 : galCocycleSubmod chi_1 chi_2)
    (hobstr : extCupProd chi_0 chi_1 chi_2 (ext1Mk chi_0 chi_1 c_12)
      (ext1Mk chi_1 chi_2 c_23) ≠ 0) :
    ¬ HasBorelThreeLift chi_0 chi_1 chi_2 c_12.1 c_23.1 := by
  rintro ⟨ρ, hdiag, h01, h12, h02, _⟩
  apply hobstr; rw [extCupProd_mk, ext2Mk_eq_zero_iff]
  refine ⟨fun g ↦ -(ρ g 0 2).c2, funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
  have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) (TruncCubeRing k) ↦ (M 0 2).c2)
    (ρ.map_mul g₁ g₂)
  rw [Matrix.mul_apply, Fin.sum_univ_three, tcrAdd2, tcrAdd2, tcrMul2, tcrMul2, tcrMul2,
    (hdiag g₁).1, (hdiag g₂).2.2, (h01 g₁).1, (h01 g₁).2, (h12 g₂).1, (h12 g₂).2, (h02 g₁).1,
    (h02 g₁).2, (h02 g₂).1, (h02 g₂).2] at hmul
  change (chi_0 g₁ : k) * -(ρ g₂ 0 2).c2 - -(ρ (g₁ * g₂) 0 2).c2 +
    -(ρ g₁ 0 2).c2 * (chi_2 g₂ : k) = c_12.1 g₁ * c_23.1 g₂; linear_combination hmul

/-- Existence of a 2nd-order `2 x 2` GMA lift over `gmaTwoScale (TruncCubeRing k) ⟨0,0,lam⟩`. -/
@[expose] def HasSecondOrderGmaTwoLift (chi_0 chi_1 : G →* kˣ) (c_01 c_10 : G → k) (lam : k) :
    Prop :=
  ∃ ρ : G →* GmaTwoElem (gmaTwoScale (TruncCubeRing k) ⟨0, 0, lam⟩),
    (∀ g : G, (ρ g).a.c0 = (chi_0 g : k) ∧ (ρ g).d.c0 = (chi_1 g : k)) ∧
    (∀ g : G, (ρ g).b.c0 = c_01 g ∧ (ρ g).c.c0 = c_10 g)

/-- Wake-Wang-Erickson GMA pairing obstruction: `[c_01] ∪ [c_10] ≠ 0` forces `lam = 0`. -/
theorem cupProduct_obstruction_kills_gmaTwo_pairing [Invertible (2 : k)] (chi_0 chi_1 : G →* kˣ)
    (c_01 : galCocycleSubmod chi_0 chi_1) (c_10 : galCocycleSubmod chi_1 chi_0) (lam : k)
    (hobstr : extCupProd chi_0 chi_1 chi_0 (ext1Mk chi_0 chi_1 c_01)
      (ext1Mk chi_1 chi_0 c_10) ≠ 0)
    (hlift : HasSecondOrderGmaTwoLift chi_0 chi_1 c_01.1 c_10.1 lam) : lam = 0 := by
  rcases hlift with ⟨ρ, hdiag, hoff⟩; let a0 : G → k := fun g ↦ (ρ g).a.c1
  have ha0 : a0 ∈ galCocycleSubmod chi_0 chi_0 := mem_galCocycleSubmod_iff.mpr fun g₁ g₂ ↦ by
    have hmul := congrArg (fun x : GmaTwoElem (gmaTwoScale (TruncCubeRing k) ⟨0, 0, lam⟩) ↦
      x.a.c1) (ρ.map_mul g₁ g₂)
    rw [GmaTwoElem.mul_a, gmaTwoScale_mul_eq, tcrAdd1, tcrMul1, tcrMul1, tcrMul0, tcrMul1,
      (hdiag g₁).1, (hdiag g₂).1] at hmul; change a0 (g₁ * g₂) = _ at hmul; linear_combination hmul
  have hvan : extCupProd chi_0 chi_0 chi_0 (ext1Mk chi_0 chi_0 ⟨a0, ha0⟩)
      (ext1Mk chi_0 chi_0 ⟨a0, ha0⟩) + lam • extCupProd chi_0 chi_1 chi_0
        (ext1Mk chi_0 chi_1 c_01) (ext1Mk chi_1 chi_0 c_10) = 0 := by
    rw [extCupProd_mk, extCupProd_mk, ← map_smul, ← map_add, ext2Mk_eq_zero_iff]
    refine ⟨fun g ↦ -(ρ g).a.c2, funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
    have hmul := congrArg (fun x : GmaTwoElem (gmaTwoScale (TruncCubeRing k) ⟨0, 0, lam⟩) ↦
      x.a.c2) (ρ.map_mul g₁ g₂)
    rw [GmaTwoElem.mul_a, gmaTwoScale_mul_eq, tcrAdd2, tcrMul2, tcrMul2, tcrMul0, tcrMul1,
      tcrMul2, (hdiag g₁).1, (hdiag g₂).1, (hoff g₁).1, (hoff g₂).2] at hmul
    change (chi_0 g₁ : k) * -(ρ g₂).a.c2 - -(ρ (g₁ * g₂)).a.c2 +
      -(ρ g₁).a.c2 * (chi_0 g₂ : k) = a0 g₁ * a0 g₂ + lam * (c_01.1 g₁ * c_10.1 g₂)
    linear_combination hmul
  rw [extCupProd_self_eq_zero chi_0 (ext1Mk chi_0 chi_0 ⟨a0, ha0⟩), zero_add] at hvan
  exact (smul_eq_zero.mp hvan).resolve_right hobstr
end CupProductObstructions

/-! ### 3. Closed 0-Binder Realizations and Drop-One Sharpness Counterexamples -/
section ConcreteRealizationsAndSharpness
/-- Primality instance `Fact (Nat.Prime 5)` for `ZMod 5` field realizations. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Canonical mod-3 reduction algebra structure `ZMod 27 →+* ZMod 3`. -/
scoped instance instAlgebraZMod27ZMod3 : Algebra (ZMod 27) (ZMod 3) :=
  (ZMod.castHom (by decide : 3 ∣ 27) (ZMod 3)).toAlgebra

/-- 0-binder realization 1: `rank2ZMod9BorelDatum` has exact reducibility ideal length `1`. -/
theorem rank2ZMod9_reducibilityIdeal_length_eq_one :
    Module.length (ZMod 9) (totalRedIdeal rank2ZMod9BorelDatum) = 1 := by
  have hTot := rank2ZMod9_borelGma_realization.2.2.2.2.2.2.2.1
  have hsurj : Function.Surjective (algebraMap (ZMod 9) (ZMod 3)) := fun c ↦ ⟨(c.val : ZMod 9), by
    change ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) (c.val : ZMod 9) = c
    rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hann : ∀ a ∈ borelAugIdeal (ZMod 9) (ZMod 3),
      ∀ m : totalRedIdeal rank2ZMod9BorelDatum, a • m = 0 := fun a ha ⟨_, hx⟩ ↦ Subtype.ext <| by
    rw [hTot, Ideal.mem_span_singleton] at hx; rcases hx with ⟨y, rfl⟩
    have ⟨u, hu⟩ : 3 ∣ a.val := (ZMod.natCast_eq_zero_iff a.val 3).mp <| by
      have h0 : ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) a = 0 := ha
      rwa [← ZMod.natCast_zmod_val a, map_natCast] at h0
    have ha3 : a = 3 * (u : ZMod 9) := by rw [← ZMod.natCast_zmod_val a, hu, Nat.cast_mul]; rfl
    change a * (3 * y) = 0; rw [ha3]
    linear_combination (u : ZMod 9) * y * (by decide : (3 : ZMod 9) * 3 = 0)
  let _ : Module (ZMod 3) (totalRedIdeal rank2ZMod9BorelDatum) := augQuotModuleK hsurj hann
  let g3 : totalRedIdeal rank2ZMod9BorelDatum := ⟨3, by rw [hTot]; exact Ideal.subset_span rfl⟩
  let f : ZMod 3 →ₗ[ZMod 3] totalRedIdeal rank2ZMod9BorelDatum :=
    { toFun := (· • g3), map_add' := fun _ _ ↦ add_smul _ _ _,
      map_smul' := fun _ _ ↦ by simp [mul_smul] }
  have hfSurj : Function.Surjective f := fun ⟨_, hx⟩ ↦ by
    rw [hTot, Ideal.mem_span_singleton] at hx; rcases hx with ⟨y, rfl⟩
    refine ⟨algebraMap (ZMod 9) (ZMod 3) y, Subtype.ext ?_⟩
    change (algebraMap (ZMod 9) (ZMod 3) y • g3 : totalRedIdeal rank2ZMod9BorelDatum).1 = 3 * y
    rw [augQuotModuleK_smul]; change y * 3 = 3 * y; ring
  have _ : Nontrivial (totalRedIdeal rank2ZMod9BorelDatum) :=
    ⟨⟨g3, 0, fun h ↦ absurd (show (3 : ZMod 9) = 0 from congrArg Subtype.val h) (by decide)⟩⟩
  refine le_antisymm ?_ (Order.one_le_iff_pos.mpr Module.length_pos)
  rw [length_eq_finrank_of_augAnn hsurj hann (Module.Finite.of_surjective f hfSurj)]
  exact_mod_cast (LinearMap.finrank_le_finrank_of_surjective hfSurj).trans_eq (by simp)

private theorem aff5_prod_cocycles :
    let G := AffGroup 5 × Multiplicative (ZMod 5)
    let chi1 : G →* (ZMod 5)ˣ := (chiScale 5).comp (MonoidHom.fst _ _)
    let chi2 : G →* (ZMod 5)ˣ := chiTriv G (ZMod 5)
    (fun g : G ↦ (g.1.scale : ZMod 5) * Multiplicative.toAdd g.2) ∈ galCocycleSubmod chi1 chi1 ∧
    (fun g : G ↦ Multiplicative.toAdd g.2) ∈ galCocycleSubmod chi2 chi2 ∧
    (fun g : G ↦ g.1.trans) ∈ galCocycleSubmod chi1 chi2 :=
  ⟨mem_galCocycleSubmod_iff.mpr fun g₁ g₂ ↦ by
      change ((g₁.1.scale * g₂.1.scale : (ZMod 5)ˣ) : ZMod 5) * (Multiplicative.toAdd g₁.2 +
        Multiplicative.toAdd g₂.2) = (g₁.1.scale : ZMod 5) * ((g₂.1.scale : ZMod 5) *
        Multiplicative.toAdd g₂.2) + ((g₁.1.scale : ZMod 5) * Multiplicative.toAdd g₁.2) *
        (g₂.1.scale : ZMod 5); rw [Units.val_mul]; ring,
   mem_galCocycleSubmod_iff.mpr fun g₁ g₂ ↦ by
      change Multiplicative.toAdd g₁.2 + Multiplicative.toAdd g₂.2 =
        1 * Multiplicative.toAdd g₂.2 + Multiplicative.toAdd g₁.2 * 1; ring,
   mem_galCocycleSubmod_iff.mpr fun g₁ g₂ ↦ by
      change g₁.1.trans + (g₁.1.scale : ZMod 5) * g₂.1.trans =
        (g₁.1.scale : ZMod 5) * g₂.1.trans + g₁.1.trans * 1; ring⟩

/-- 0-binder realization 2: distinct-character cup-product obstruction over `ZMod 5`. -/
theorem obstruction_distinctChar_zmod5_realization :
    let G := AffGroup 5 × Multiplicative (ZMod 5)
    let chi1 : G →* (ZMod 5)ˣ := (chiScale 5).comp (MonoidHom.fst _ _)
    let chi2 : G →* (ZMod 5)ˣ := chiTriv G (ZMod 5)
    let a1 : G → ZMod 5 := fun g ↦ (g.1.scale : ZMod 5) * Multiplicative.toAdd g.2
    let c : G → ZMod 5 := fun g ↦ g.1.trans
    chi1 ≠ chi2 ∧ ¬ HasSecondOrderReducibleLift chi1 chi2 a1 (fun _ ↦ 0) c := by
  extract_lets G chi1 chi2 a1 c; obtain ⟨ha1, _, hc⟩ := aff5_prod_cocycles
  have ha2 : (fun _ : G ↦ (0 : ZMod 5)) ∈ galCocycleSubmod chi2 chi2 :=
    mem_galCocycleSubmod_iff.mpr fun _ _ ↦ by ring
  exact ⟨fun h ↦ absurd (congrArg (fun f : G →* (ZMod 5)ˣ ↦ (f (⟨-1, 0⟩, 1) : ZMod 5)) h)
      (by decide),
    cupProduct_obstruction_rules_out_reducible_lift chi1 chi2 ⟨a1, ha1⟩ ⟨_, ha2⟩ ⟨c, hc⟩ (by
      rw [extCupProd_mk, extCupProd_mk, ← map_add]
      exact ext2Mk_ne_zero_of_commute _ (g₁ := (⟨1, 0⟩, Multiplicative.ofAdd 1))
        (g₂ := (⟨1, 1⟩, 1)) (Prod.ext (AffGroup.ext rfl (by decide)) (by decide)) rfl rfl
        (by change (1 : ZMod 5) * 1 + 0 * 0 ≠ 0 * 0 + 1 * 0; decide))⟩

/-- 0-binder realization 3: pairwise-distinct CSD `3 x 3` Borel obstruction over `ZMod 5`. -/
theorem obstruction_borelThree_zmod5_realization :
    let G := AffGroup 5 × AffGroup 5
    let conjSwap : G →* G := ⟨⟨Prod.swap, rfl⟩, fun _ _ ↦ rfl⟩
    let chi0 : G →* (ZMod 5)ˣ :=
      ((chiScale 5).comp (MonoidHom.fst _ _)) * ((chiScale 5).comp (MonoidHom.snd _ _))
    let chi1 : G →* (ZMod 5)ˣ := (chiScale 5).comp (MonoidHom.snd _ _)
    let chi2 : G →* (ZMod 5)ˣ := chiTriv G (ZMod 5)
    let c12 : G → ZMod 5 := fun g ↦ g.1.trans * (g.2.scale : ZMod 5)
    let c23 : G → ZMod 5 := fun g ↦ g.2.trans
    ArePairwiseDistinctChars ![chi0, chi1, chi2] ∧
      IsConjSelfDualChars conjSwap chi0 Fin.rev ![chi0, chi1, chi2] ∧
      ¬ HasBorelThreeLift chi0 chi1 chi2 c12 c23 := by
  extract_lets G conjSwap chi0 chi1 chi2 c12 c23
  have hc12 : c12 ∈ galCocycleSubmod chi0 chi1 := mem_galCocycleSubmod_iff.mpr fun g₁ g₂ ↦ by
    change (g₁.1.trans + (g₁.1.scale : ZMod 5) * g₂.1.trans) *
      ((g₁.2.scale * g₂.2.scale : (ZMod 5)ˣ) : ZMod 5) =
      ((g₁.1.scale * g₁.2.scale : (ZMod 5)ˣ) : ZMod 5) * (g₂.1.trans * (g₂.2.scale : ZMod 5)) +
      (g₁.1.trans * (g₁.2.scale : ZMod 5)) * (g₂.2.scale : ZMod 5); simp only [Units.val_mul]; ring
  have hc23 : c23 ∈ galCocycleSubmod chi1 chi2 := mem_galCocycleSubmod_iff.mpr fun g₁ g₂ ↦ by
    change g₁.2.trans + (g₁.2.scale : ZMod 5) * g₂.2.trans =
      (g₁.2.scale : ZMod 5) * g₂.2.trans + g₁.2.trans * 1; ring
  refine ⟨fun i j hij heq ↦ by
      have hv1 := congrArg (fun f : G →* (ZMod 5)ˣ ↦ (f (⟨-1, 0⟩, ⟨1, 0⟩) : ZMod 5)) heq
      have hv2 := congrArg (fun f : G →* (ZMod 5)ˣ ↦ (f (⟨1, 0⟩, ⟨-1, 0⟩) : ZMod 5)) heq
      fin_cases i <;> fin_cases j <;>
        first | exact hij rfl | exact absurd hv1 (by decide) | exact absurd hv2 (by decide),
    fun i ↦ by
      fin_cases i <;> ext g
      · change (((g.1.scale * g.2.scale) * (g.2.scale * g.1.scale)⁻¹ : (ZMod 5)ˣ) : ZMod 5) = 1
        rw [mul_comm g.2.scale g.1.scale, mul_inv_cancel]; rfl
      · change (((g.1.scale * g.2.scale) * g.1.scale⁻¹ : (ZMod 5)ˣ) : ZMod 5) = (g.2.scale : ZMod 5)
        rw [mul_comm g.1.scale g.2.scale, mul_inv_cancel_right]
      · change (((g.1.scale * g.2.scale) * (1 : (ZMod 5)ˣ)⁻¹ : (ZMod 5)ˣ) : ZMod 5) =
          ((g.1.scale * g.2.scale : (ZMod 5)ˣ) : ZMod 5); simp,
    cupProduct_obstruction_rules_out_borelThree_lift chi0 chi1 chi2 ⟨c12, hc12⟩ ⟨c23, hc23⟩ (by
      rw [extCupProd_mk]
      exact ext2Mk_ne_zero_of_commute _ (g₁ := (⟨1, 1⟩, ⟨1, 0⟩)) (g₂ := (⟨1, 0⟩, ⟨1, 1⟩))
        (Prod.ext (AffGroup.ext rfl (by decide)) (AffGroup.ext rfl (by decide))) rfl rfl
        (by change (1 : ZMod 5) * 1 * 1 ≠ 0 * 1 * 0; decide))⟩

/-- 0-binder realization 4: cup-product obstruction over `ZMod 3` killing GMA pairing `lam`. -/
theorem obstruction_gmaTwo_zmod3_realization (lam : ZMod 3) :
    let G := Multiplicative (ZMod 3 × ZMod 3)
    let chi := chiTriv G (ZMod 3)
    let c01 : G → ZMod 3 := fun g ↦ (Multiplicative.toAdd g).1
    let c10 : G → ZMod 3 := fun g ↦ (Multiplicative.toAdd g).2
    HasSecondOrderGmaTwoLift chi chi c01 c10 lam → lam = 0 := by
  extract_lets G chi c01 c10
  have hc01 : c01 ∈ galCocycleSubmod chi chi :=
    mem_galCocycleSubmod_iff.mpr fun _ _ ↦ by change _ + _ = 1 * _ + _ * 1; ring
  have hc10 : c10 ∈ galCocycleSubmod chi chi :=
    mem_galCocycleSubmod_iff.mpr fun _ _ ↦ by change _ + _ = 1 * _ + _ * 1; ring
  have _ : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  exact cupProduct_obstruction_kills_gmaTwo_pairing chi chi ⟨c01, hc01⟩ ⟨c10, hc10⟩ lam (by
    rw [extCupProd_mk]
    exact ext2Mk_ne_zero_of_commute _ (g₁ := Multiplicative.ofAdd (1, 0))
      (g₂ := Multiplicative.ofAdd (0, 1)) (by decide) rfl rfl
      (by change (1 : ZMod 3) * 1 ≠ 0 * 0; decide))
section RangeSelmerHelpers
variable {O : Type uO} {R : Type uR} {k : Type uK} {G : Type uG}
  [CommRing O] [CommRing R] [Field k] [Monoid G] [Algebra O R] [Algebra O k] [Algebra R k]
  {r : ℕ} {B : Fin r → Fin r → Type uB} [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]
  {D : ReducibleBorelGmaDeformDatum O R k G r B}
private def rangeSelmer (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (i j : Fin r) :
    SelmerLocalCondition G k (D.resChar j) (D.resChar i) Unit (fun _ ↦ G) :=
  ⟨fun _ ↦ MonoidHom.id _, fun _ ↦
    if h : i ≠ j then LinearMap.range (offDiagExtMap hAlg hRep h) else ⊥⟩

private theorem rangeSelmer_eq (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D) (i j : Fin r) :
    SelmerExt1 (rangeSelmer hAlg hRep i j) =
      if h : i ≠ j then LinearMap.range (offDiagExtMap hAlg hRep h) else ⊥ := by
  have hid : ext1Restrict (MonoidHom.id G) (D.resChar i) (D.resChar j) = LinearMap.id := by
    apply LinearMap.ext; intro q; obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q; rfl
  change ⨅ _ : Unit, (if h : i ≠ j then LinearMap.range (offDiagExtMap hAlg hRep h) else ⊥).comap
    (ext1Restrict (MonoidHom.id G) _ _) = _
  rw [iInf_unique, hid, Submodule.comap_id]

private theorem rangeSelmer_adm (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D)
    {i j : Fin r} (hij : i ≠ j) :
    IsOffDiagSelmerAdmissible hAlg hRep hij (rangeSelmer hAlg hRep i j) := fun f ↦ by
  rw [rangeSelmer_eq]; split_ifs; exact ⟨f, rfl⟩

private theorem rangeSelmer_finrank (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D)
    (hsurjR : Function.Surjective (algebraMap R k)) {i j : Fin r} (hij : i ≠ j)
    (hspan : IsBlockCoordSpanning D i j) (hsep : IsAdaptedIdempSep D i j)
    (hfin : @Module.Finite k (ReducedOffDiagBlock D i j) _ _
      (augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j))) :
    let _ : Module k (ReducedOffDiagBlock D i j) :=
      augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j)
    Module.finrank k (SelmerExt1 (rangeSelmer hAlg hRep i j)) =
      Module.finrank k (ReducedOffDiagBlock D i j) := by
  let _ : Module k (ReducedOffDiagBlock D i j) :=
    augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j)
  have _ : Module.Finite k (ReducedOffDiagBlock D i j) := hfin
  have hEq : SelmerExt1 (rangeSelmer hAlg hRep i j) =
      LinearMap.range (offDiagExtMap hAlg hRep hij) := by rw [rangeSelmer_eq]; split_ifs; rfl
  rw [hEq, LinearMap.finrank_range_of_inj (offDiagExtMap_injective hAlg hRep hij hspan hsep),
    (homREquivDualK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j)).finrank_eq]
  exact Subspace.dual_finrank_eq (K := k) (V := ReducedOffDiagBlock D i j)
end RangeSelmerHelpers
/-- `2 x 2` tensor-pairing GMA monoid over `TrivSqZeroExt (ZMod 5) (Fin 2 × Fin 2 → ZMod 5)`. -/
structure TensorPairMonoid where
  /-- Diagonal unit `u ∈ (ZMod 5)ˣ`. -/
  u : (ZMod 5)ˣ
  /-- Upper-right `2`-vector `v ∈ Fin 2 → ZMod 5`. -/
  v : Fin 2 → ZMod 5
  /-- Lower-left `2`-vector `w ∈ Fin 2 → ZMod 5`. -/
  w : Fin 2 → ZMod 5
  /-- Upper-left square-zero tensor entry `q0 ∈ Fin 2 × Fin 2 → ZMod 5`. -/
  q0 : Fin 2 × Fin 2 → ZMod 5
  /-- Lower-right square-zero tensor entry `q1 ∈ Fin 2 × Fin 2 → ZMod 5`. -/
  q1 : Fin 2 × Fin 2 → ZMod 5

/-- Extensionality for `TensorPairMonoid`. -/
@[scoped ext] theorem TensorPairMonoid.ext {x y : TensorPairMonoid}
    (hu : x.u = y.u) (hv : x.v = y.v) (hw : x.w = y.w) (hq0 : x.q0 = y.q0) (hq1 : x.q1 = y.q1) :
    x = y := by cases x; cases y; congr

/-- Monoid structure on `TensorPairMonoid`. -/
scoped instance instMonoidTensorPairMonoid : Monoid TensorPairMonoid where
  one := ⟨1, 0, 0, 0, 0⟩
  mul x y := ⟨x.u * y.u, fun a ↦ (x.u : ZMod 5) * y.v a + x.v a,
    fun b ↦ x.w b * (y.u : ZMod 5) + y.w b,
    fun p ↦ (x.u : ZMod 5) * y.q0 p + x.q0 p * (y.u : ZMod 5) + x.v p.1 * y.w p.2,
    fun p ↦ x.q1 p + y.q1 p + y.v p.1 * x.w p.2⟩
  mul_assoc x y z := TensorPairMonoid.ext (mul_assoc _ _ _)
    (funext fun a ↦ by
      change ((x.u * y.u : (ZMod 5)ˣ) : ZMod 5) * z.v a + ((x.u : ZMod 5) * y.v a + x.v a) =
        (x.u : ZMod 5) * ((y.u : ZMod 5) * z.v a + y.v a) + x.v a; simp only [Units.val_mul]; ring)
    (funext fun b ↦ by
      change (x.w b * (y.u : ZMod 5) + y.w b) * (z.u : ZMod 5) + z.w b =
        x.w b * ((y.u * z.u : (ZMod 5)ˣ) : ZMod 5) + (y.w b * (z.u : ZMod 5) + z.w b)
      simp only [Units.val_mul]; ring)
    (funext fun p ↦ by
      change ((x.u * y.u : (ZMod 5)ˣ) : ZMod 5) * z.q0 p + ((x.u : ZMod 5) * y.q0 p + x.q0 p *
        (y.u : ZMod 5) + x.v p.1 * y.w p.2) * (z.u : ZMod 5) + ((x.u : ZMod 5) * y.v p.1 + x.v p.1)
        * z.w p.2 = (x.u : ZMod 5) * ((y.u : ZMod 5) * z.q0 p + y.q0 p * (z.u : ZMod 5) + y.v p.1 *
        z.w p.2) + x.q0 p * ((y.u * z.u : (ZMod 5)ˣ) : ZMod 5) + x.v p.1 * (y.w p.2 * (z.u : ZMod 5)
        + z.w p.2); simp only [Units.val_mul]; ring)
    (funext fun p ↦ by
      change (x.q1 p + y.q1 p + y.v p.1 * x.w p.2) + z.q1 p + z.v p.1 * (x.w p.2 * (y.u : ZMod 5) +
        y.w p.2) = x.q1 p + (y.q1 p + z.q1 p + z.v p.1 * y.w p.2) + ((y.u : ZMod 5) * z.v p.1 +
        y.v p.1) * x.w p.2; ring)
  one_mul _ := TensorPairMonoid.ext (one_mul _)
    (funext fun _ ↦ by change (1 : ZMod 5) * _ + 0 = _; ring)
    (funext fun _ ↦ by change (0 : ZMod 5) * _ + _ = _; ring)
    (funext fun _ ↦ by change (1 : ZMod 5) * _ + 0 * _ + 0 * _ = _; ring)
    (funext fun _ ↦ by change (0 : ZMod 5) + _ + _ * 0 = _; ring)
  mul_one _ := TensorPairMonoid.ext (mul_one _)
    (funext fun _ ↦ by change _ * (0 : ZMod 5) + _ = _; ring)
    (funext fun _ ↦ by change _ * (1 : ZMod 5) + 0 = _; ring)
    (funext fun _ ↦ by change _ * (0 : ZMod 5) + _ * 1 + _ * 0 = _; ring)
    (funext fun _ ↦ by change _ + (0 : ZMod 5) + 0 * _ = _; ring)

/-- Square-zero tensor ring `TrivSqZeroExt (ZMod 5) (Fin 2 × Fin 2 → ZMod 5)`. -/
abbrev TensorSqZeroRing : Type := TrivSqZeroExt (ZMod 5) (Fin 2 × Fin 2 → ZMod 5)

/-- Canonical augmentation `TensorSqZeroRing →+* ZMod 5`. -/
scoped instance instAlgebraTensorSqZero : Algebra TensorSqZeroRing (ZMod 5) :=
  (TrivSqZeroExt.fstHom (ZMod 5) (ZMod 5) (Fin 2 × Fin 2 → ZMod 5)).toRingHom.toAlgebra

/-- Block module family for the `2 x 2` tensor-pairing GMA over `TensorSqZeroRing`. -/
@[expose] def TensorPairBlock : Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨0, _⟩ => TensorSqZeroRing | ⟨0, _⟩, ⟨_ + 1, _⟩ => Fin 2 → ZMod 5
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => Fin 2 → ZMod 5 | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => TensorSqZeroRing

/-- `AddCommGroup` on `TensorPairBlock i j`. -/
scoped instance instAddCommGroupTensorPairBlock : (i j : Fin 2) → AddCommGroup (TensorPairBlock i j)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (AddCommGroup TensorSqZeroRing)
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => inferInstanceAs (AddCommGroup (Fin 2 → ZMod 5))
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => inferInstanceAs (AddCommGroup (Fin 2 → ZMod 5))
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => inferInstanceAs (AddCommGroup TensorSqZeroRing)

/-- `TensorSqZeroRing`-module structure on `TensorPairBlock i j`. -/
scoped instance instModuleTensorPairBlock :
    (i j : Fin 2) → Module TensorSqZeroRing (TensorPairBlock i j)
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (Module TensorSqZeroRing TensorSqZeroRing)
  | ⟨0, _⟩, ⟨_ + 1, _⟩ => Module.compHom (Fin 2 → ZMod 5)
      (TrivSqZeroExt.fstHom (ZMod 5) (ZMod 5) (Fin 2 × Fin 2 → ZMod 5)).toRingHom
  | ⟨_ + 1, _⟩, ⟨0, _⟩ => Module.compHom (Fin 2 → ZMod 5)
      (TrivSqZeroExt.fstHom (ZMod 5) (ZMod 5) (Fin 2 × Fin 2 → ZMod 5)).toRingHom
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => inferInstanceAs (Module TensorSqZeroRing TensorSqZeroRing)

private theorem tensorPair_selmer_dim {D : ReducibleBorelGmaDeformDatum (ZMod 5) TensorSqZeroRing
    (ZMod 5) TensorPairMonoid 2 TensorPairBlock} (hAlg : IsBorelGmaAlgebra D)
    (hRep : IsBorelGmaRep D) (hsurjR : Function.Surjective (algebraMap TensorSqZeroRing (ZMod 5)))
    {i j : Fin 2} (hij : i ≠ j)
    (hPath : pathSubmod D i j ≤ borelAugIdeal TensorSqZeroRing (ZMod 5) • ⊤)
    (hSpan : IsBlockCoordSpanning D i j) (hSep : IsAdaptedIdempSep D i j)
    (e : (Fin 2 → ZMod 5) ≃ₗ[TensorSqZeroRing] TensorPairBlock i j)
    (hannB : ∀ a ∈ borelAugIdeal TensorSqZeroRing (ZMod 5), ∀ x : TensorPairBlock i j, a • x = 0) :
    Module.finrank (ZMod 5) (SelmerExt1 (rangeSelmer hAlg hRep i j)) = 2 := by
  let _ : Module (ZMod 5) (ReducedOffDiagBlock D i j) :=
    augQuotModuleK hsurjR (borelAugIdeal_ann_reducedOffDiagBlock D i j)
  have hrel0 : reducedOffDiagRel D i j = ⊥ := eq_bot_iff.mpr <| by
    have hre : reducedOffDiagRel D i j = borelAugIdeal TensorSqZeroRing (ZMod 5) • ⊤ :=
      sup_eq_left.mpr hPath
    rw [hre]; exact Submodule.smul_le.mpr fun a ha x _ ↦ (Submodule.mem_bot _).mpr (hannB a ha x)
  let eB : (Fin 2 → ZMod 5) ≃ₗ[ZMod 5] ReducedOffDiagBlock D i j :=
    { toFun := fun v ↦ reducedOffDiagMk D i j (e v)
      invFun := Submodule.liftQ _ e.symm.toLinearMap (hrel0.symm ▸ bot_le)
      map_add' := fun _ _ ↦ by rw [map_add, map_add]
      map_smul' := fun c _ ↦ by
        change reducedOffDiagMk D i j _ =
          (algebraMap TensorSqZeroRing (ZMod 5) (TrivSqZeroExt.inl c)) • reducedOffDiagMk D i j _
        rw [augQuotModuleK_smul, ← map_smul, ← map_smul]; rfl
      left_inv := fun v ↦ e.symm_apply_apply v
      right_inv := fun q ↦ let ⟨x, hx⟩ := Submodule.mkQ_surjective _ q
        hx ▸ by change reducedOffDiagMk D i j (e (e.symm x)) = _; rw [e.apply_symm_apply]; rfl }
  rw [rangeSelmer_finrank hAlg hRep hsurjR hij hSpan hSep (Module.Finite.equiv eB), ← eB.finrank_eq]
  simp

/-- Drop-one counterexample 1: dropping opposite-side cyclicity `≤ 1` yields `length_R(I_tot) = 4`
while `dim_k(SelmerExt1 (S 0 1)) = dim_k(SelmerExt1 (S 1 0)) = 2`. -/
theorem sharpness_drop_opposite_cyclic :
    ∃ (D : ReducibleBorelGmaDeformDatum (ZMod 5) TensorSqZeroRing (ZMod 5) TensorPairMonoid 2
        TensorPairBlock)
      (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D)
      (S : ∀ i j : Fin 2, SelmerLocalCondition TensorPairMonoid (ZMod 5) (D.resChar j)
        (D.resChar i) Unit (fun _ ↦ TensorPairMonoid)),
      (∀ i j : Fin 2, i ≠ j →
        pathSubmod D i j ≤ borelAugIdeal TensorSqZeroRing (ZMod 5) • ⊤) ∧
      (∀ i j : Fin 2, i ≠ j → IsBlockCoordSpanning D i j) ∧
      (∀ i j : Fin 2, i ≠ j → IsAdaptedIdempSep D i j) ∧
      (∀ (i j : Fin 2) (hij : i ≠ j), IsOffDiagSelmerAdmissible hAlg hRep hij (S i j)) ∧
      borelAugIdeal TensorSqZeroRing (ZMod 5) • (⊤ : Submodule TensorSqZeroRing (totalRedIdeal D)) =
        ⊥ ∧ Module.length TensorSqZeroRing (totalRedIdeal D) = 4 ∧
      Module.finrank (ZMod 5) (SelmerExt1 (S 0 1)) = 2 ∧
      Module.finrank (ZMod 5) (SelmerExt1 (S 1 0)) = 2 := by
  let R := TensorSqZeroRing
  let chiU : TensorPairMonoid →* (ZMod 5)ˣ := ⟨⟨TensorPairMonoid.u, rfl⟩, fun _ _ ↦ rfl⟩
  let chi1 : TensorPairMonoid →* (ZMod 5)ˣ := chiTriv TensorPairMonoid (ZMod 5)
  let inrTens : TensorPairBlock 0 1 →ₗ[R] TensorPairBlock 1 0 →ₗ[R] R :=
    LinearMap.mk₂ R (fun v w ↦ TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ v p.1 * w p.2))
      (fun v₁ v₂ w ↦ by rw [← TrivSqZeroExt.inr_add]; exact congrArg _ (funext fun p ↦ by
        change (v₁ p.1 + v₂ p.1) * w p.2 = v₁ p.1 * w p.2 + v₂ p.1 * w p.2; ring))
      (fun s v w ↦ TrivSqZeroExt.ext (by change (0 : ZMod 5) = s.fst * 0; ring) (funext fun p ↦ by
        change (s.fst * v p.1) * w p.2 = s.fst * (v p.1 * w p.2) + s.snd p * 0; ring))
      (fun v w₁ w₂ ↦ by rw [← TrivSqZeroExt.inr_add]; exact congrArg _ (funext fun p ↦ by
        change v p.1 * (w₁ p.2 + w₂ p.2) = v p.1 * w₁ p.2 + v p.1 * w₂ p.2; ring))
      (fun s v w ↦ TrivSqZeroExt.ext (by change (0 : ZMod 5) = s.fst * 0; ring) (funext fun p ↦ by
        change v p.1 * (s.fst * w p.2) = s.fst * (v p.1 * w p.2) + s.snd p * 0; ring))
  let D : ReducibleBorelGmaDeformDatum (ZMod 5) R (ZMod 5) TensorPairMonoid 2 TensorPairBlock :=
    { resChar := ![chiU, chi1], conjAut := MonoidHom.id _, polMult := chiU, indexInv := Fin.rev
      gmaMul := fun i h j ↦ match i, h, j with
        | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩ => LinearMap.mul R R
        | ⟨0, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩ => LinearMap.lsmul R (TensorPairBlock 0 1)
        | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩ => inrTens
        | ⟨0, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => (LinearMap.lsmul R (TensorPairBlock 0 1)).flip
        | ⟨_ + 1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => (LinearMap.lsmul R (TensorPairBlock 1 0)).flip
        | ⟨_ + 1, _⟩, ⟨0, _⟩, ⟨_ + 1, _⟩ => inrTens.flip
        | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨0, _⟩ => LinearMap.lsmul R (TensorPairBlock 1 0)
        | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => LinearMap.mul R R
      diagProj := fun i ↦ match i with | ⟨0, _⟩ => LinearMap.id | ⟨_ + 1, _⟩ => LinearMap.id
      diagUnit := fun i ↦ match i with | ⟨0, _⟩ => (1 : R) | ⟨_ + 1, _⟩ => (1 : R)
      repCoord := fun g i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => TrivSqZeroExt.inl (g.u : ZMod 5) + TrivSqZeroExt.inr g.q0
        | ⟨0, _⟩, ⟨_ + 1, _⟩ => g.v | ⟨_ + 1, _⟩, ⟨0, _⟩ => g.w
        | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩ => TrivSqZeroExt.inl (1 : ZMod 5) + TrivSqZeroExt.inr g.q1
      antiInv := fun i j ↦ match i, j with
        | 0, 0 => LinearMap.id | 0, 1 => LinearMap.id
        | 1, 0 => LinearMap.id | 1, 1 => LinearMap.id }
  have hAlg : IsBorelGmaAlgebra D :=
    ⟨fun i h l j ↦ by
      fin_cases i <;> fin_cases h <;> fin_cases l <;> fin_cases j <;>
        (dsimp only [D, TensorPairBlock]; intro x y z) <;> first
          | exact mul_assoc x y z
          | (funext a; change (x.fst * y.fst) * z a = x.fst * (y.fst * z a); ring)
          | (funext a; change z.fst * (x.fst * y a) = x.fst * (z.fst * y a); ring)
          | (funext a; change z.fst * (y.fst * x a) = (y.fst * z.fst) * x a; ring)
          | (funext a; change (0 : ZMod 5) * z a = 0 * x a; ring)
          | (change TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ (x.fst * y p.1) * z p.2) =
              x * TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ y p.1 * z p.2)
             exact TrivSqZeroExt.ext (by simp) (funext fun _ ↦ by simp; ring))
          | (change TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ z p.1 * (x.fst * y p.2)) =
              x * TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ z p.1 * y p.2)
             exact TrivSqZeroExt.ext (by simp) (funext fun _ ↦ by simp; ring))
          | (change TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ x p.1 * y p.2) * z =
              TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ x p.1 * (z.fst * y p.2))
             exact TrivSqZeroExt.ext (by simp) (funext fun _ ↦ by simp; ring))
          | (change TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ y p.1 * x p.2) * z =
              TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ (z.fst * y p.1) * x p.2)
             exact TrivSqZeroExt.ext (by simp) (funext fun _ ↦ by simp; ring))
          | (change TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ (y.fst * x p.1) * z p.2) =
              TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ x p.1 * (y.fst * z p.2))
             exact congrArg _ (funext fun _ ↦ by ring))
          | (change TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ z p.1 * (y.fst * x p.2)) =
              TrivSqZeroExt.inr (fun p : Fin 2 × Fin 2 ↦ (y.fst * z p.1) * x p.2)
             exact congrArg _ (funext fun _ ↦ by ring)),
     fun i ↦ by fin_cases i <;> rfl, fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> rfl,
     fun i j ↦ by fin_cases i <;> fin_cases j <;> (dsimp only [D, TensorPairBlock]; intro _ _) <;>
       first | exact mul_comm _ _ | rfl,
     fun i j ↦ by fin_cases i <;> fin_cases j <;> (dsimp only [D, TensorPairBlock]; intro _ _) <;>
       first | exact mul_comm _ _ | rfl⟩
  have hRep : IsBorelGmaRep D :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp only [D] <;> rfl,
     fun g₁ g₂ i j ↦ by
      rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> dsimp only [D]
      · change TrivSqZeroExt.inl ((g₁.u * g₂.u : (ZMod 5)ˣ) : ZMod 5) + TrivSqZeroExt.inr
          (fun p ↦ (g₁.u : ZMod 5) * g₂.q0 p + g₁.q0 p * (g₂.u : ZMod 5) + g₁.v p.1 * g₂.w p.2) =
          (TrivSqZeroExt.inl (g₁.u : ZMod 5) + TrivSqZeroExt.inr g₁.q0) * (TrivSqZeroExt.inl
          (g₂.u : ZMod 5) + TrivSqZeroExt.inr g₂.q0) +
          TrivSqZeroExt.inr (fun p ↦ g₁.v p.1 * g₂.w p.2)
        exact TrivSqZeroExt.ext (by simp [Units.val_mul])
          (funext fun _ ↦ by simp [Units.val_mul]; ring)
      · funext a; change (g₁.u : ZMod 5) * g₂.v a + g₁.v a =
          ((g₁.u : ZMod 5) + 0) * g₂.v a + (1 + 0) * g₁.v a; ring
      · funext b; change g₁.w b * (g₂.u : ZMod 5) + g₂.w b =
          ((g₂.u : ZMod 5) + 0) * g₁.w b + (1 + 0) * g₂.w b; ring
      · change TrivSqZeroExt.inl (1 : ZMod 5) + TrivSqZeroExt.inr
          (fun p ↦ g₁.q1 p + g₂.q1 p + g₂.v p.1 * g₁.w p.2) = TrivSqZeroExt.inr
          (fun p ↦ g₂.v p.1 * g₁.w p.2) + (TrivSqZeroExt.inl (1 : ZMod 5) +
          TrivSqZeroExt.inr g₁.q1) * (TrivSqZeroExt.inl (1 : ZMod 5) + TrivSqZeroExt.inr g₂.q1)
        exact TrivSqZeroExt.ext (by simp) (funext fun _ ↦ by simp; ring),
     fun g i ↦ by
      fin_cases i <;> dsimp only [D]
      · change (TrivSqZeroExt.inl (g.u : ZMod 5) + TrivSqZeroExt.inr g.q0).fst = (g.u : ZMod 5)
        simp
      · change (TrivSqZeroExt.inl (1 : ZMod 5) + TrivSqZeroExt.inr g.q1).fst = 1; simp⟩
  have hPath : ∀ i j : Fin 2, i ≠ j → pathSubmod D i j ≤ borelAugIdeal R (ZMod 5) • ⊤ :=
    fun _ _ hij ↦ by rw [pathSubmod_eq_bot_of_rank_two D hij]; exact bot_le
  have hSpan : ∀ i j : Fin 2, i ≠ j → IsBlockCoordSpanning D i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (change Submodule.span R _ = ⊤; rw [eq_top_iff]; intro v _)
    · exact Submodule.subset_span ⟨⟨1, v, 0, 0, 0⟩, rfl⟩
    · exact Submodule.subset_span ⟨⟨1, 0, v, 0, 0⟩, rfl⟩
  have hsurjR : Function.Surjective (algebraMap R (ZMod 5)) := fun c ↦ ⟨TrivSqZeroExt.inl c, rfl⟩
  have hSep : ∀ i j : Fin 2, i ≠ j → IsAdaptedIdempSep D i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      exact isAdaptedIdempSep_of_diag_elem hsurjR (⟨-1, 0, 0, 0, 0⟩ : TensorPairMonoid)
        (by decide) (Submodule.zero_mem _) (Submodule.zero_mem _)
  let S := rangeSelmer hAlg hRep
  have hTotEq : totalRedIdeal D = borelAugIdeal R (ZMod 5) := le_antisymm
    ((totalRedIdeal_le_iff D _).mpr fun i j hij _ _ ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl)
    (fun x hx ↦ by
      have hdecomp : x = ∑ p : Fin 2 × Fin 2, TrivSqZeroExt.inl (x.snd p) * TrivSqZeroExt.inr
          (fun q : Fin 2 × Fin 2 ↦ (if q.1 = p.1 then (1 : ZMod 5) else 0) *
            (if q.2 = p.2 then 1 else 0)) := TrivSqZeroExt.ext
        (by dsimp only [R]; rw [show x.fst = 0 from hx, Fintype.sum_prod_type]
            simp [Fin.sum_univ_two])
        (funext fun ⟨a, b⟩ ↦ by
          dsimp only [R]; rw [Fintype.sum_prod_type]
          fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two])
      let j1 : {j : Fin 2 // (0 : Fin 2) ≠ j} := ⟨1, by decide⟩
      rw [hdecomp]; exact Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ <|
        Ideal.mem_iSup_of_mem (0 : Fin 2) (Ideal.mem_iSup_of_mem j1
          (Ideal.subset_span ⟨((fun a ↦ if a = p.1 then (1 : ZMod 5) else 0 : TensorPairBlock 0 1),
            (fun b ↦ if b = p.2 then (1 : ZMod 5) else 0 : TensorPairBlock 1 0)), rfl⟩)))
  have hSqZero : borelAugIdeal R (ZMod 5) • (⊤ : Submodule R (totalRedIdeal D)) = ⊥ := by
    rw [eq_bot_iff, Submodule.smul_le]; rintro a ha ⟨x, hx⟩ _; rw [Submodule.mem_bot]
    rw [hTotEq] at hx; exact Subtype.ext (TrivSqZeroExt.ext (mul_eq_zero_of_left ha _)
      (by change (a * x : TensorSqZeroRing).snd = 0
          rw [TrivSqZeroExt.snd_mul, show a.fst = 0 from ha, show x.fst = 0 from hx]; simp))
  have hannTot : ∀ a ∈ borelAugIdeal R (ZMod 5), ∀ m : totalRedIdeal D, a • m = 0 := fun a ha _ ↦
    (Submodule.mem_bot R).mp (hSqZero ▸ Submodule.smul_mem_smul ha trivial)
  let _ : Module (ZMod 5) (totalRedIdeal D) := augQuotModuleK hsurjR hannTot
  let eTot : (Fin 2 × Fin 2 → ZMod 5) ≃ₗ[ZMod 5] totalRedIdeal D :=
    { toFun := fun f ↦ ⟨TrivSqZeroExt.inr f, by rw [hTotEq]; rfl⟩
      invFun := fun x ↦ x.1.snd, map_add' := fun _ _ ↦ Subtype.ext (TrivSqZeroExt.ext rfl rfl)
      map_smul' := fun c f ↦ Subtype.ext <| by
        rw [RingHom.id_apply, ← show algebraMap R (ZMod 5) (TrivSqZeroExt.inl c) = c from rfl,
          augQuotModuleK_smul]
        change TrivSqZeroExt.inr (c • f) = (TrivSqZeroExt.inl c * TrivSqZeroExt.inr f :
          TensorSqZeroRing)
        exact TrivSqZeroExt.ext (by simp) (by simp)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        rw [hTotEq] at hx; exact TrivSqZeroExt.ext (show x.fst = 0 from hx).symm rfl }
  have hannOff : ∀ a ∈ borelAugIdeal R (ZMod 5), ∀ x : Fin 2 → ZMod 5,
      (TrivSqZeroExt.fstHom (ZMod 5) (ZMod 5) _ a) • x = 0 := fun a ha x ↦ funext fun t ↦ by
    change a.fst * x t = 0; rw [show a.fst = 0 from ha, zero_mul]
  exact ⟨D, hAlg, hRep, S, hPath, hSpan, hSep, fun _ _ h ↦ rangeSelmer_adm hAlg hRep h, hSqZero,
    by rw [length_eq_finrank_of_augAnn hsurjR hannTot (Module.Finite.equiv eTot), ← eTot.finrank_eq]
       simp,
    tensorPair_selmer_dim hAlg hRep hsurjR (by decide) (hPath 0 1 (by decide)) (hSpan 0 1
      (by decide)) (hSep 0 1 (by decide)) (LinearEquiv.refl R (Fin 2 → ZMod 5)) hannOff,
    tensorPair_selmer_dim hAlg hRep hsurjR (by decide) (hPath 1 0 (by decide)) (hSpan 1 0
      (by decide)) (hSep 1 0 (by decide)) (LinearEquiv.refl R (Fin 2 → ZMod 5)) hannOff⟩

/-- Drop-one counterexample 2: dropping `m_R • I_tot(D) = ⊥` over `ZMod 27` yields
`length_R(I_tot) = 2 > 1 = dim_k(SelmerExt1 (S 0 1))` (matching the depth-`2` bound `2 ≤ 2 * 1`). -/
theorem sharpness_drop_squareZero_reducibility :
    let G := {x : GmaTwoElem (gmaTwoScale (ZMod 27) 3) //
      IsUnit (algebraMap (ZMod 27) (ZMod 3) x.a) ∧ IsUnit (algebraMap (ZMod 27) (ZMod 3) x.d)}
    ∃ (_ : Monoid G)
      (D : ReducibleBorelGmaDeformDatum (ZMod 27) (ZMod 27) (ZMod 3) G 2 (fun _ _ ↦ ZMod 27))
      (hAlg : IsBorelGmaAlgebra D) (hRep : IsBorelGmaRep D)
      (S : ∀ i j : Fin 2, SelmerLocalCondition G (ZMod 3) (D.resChar j) (D.resChar i)
        Unit (fun _ ↦ G)),
      (∀ i j : Fin 2, i ≠ j → pathSubmod D i j ≤ borelAugIdeal (ZMod 27) (ZMod 3) • ⊤) ∧
      (∀ i j : Fin 2, i ≠ j → IsBlockCoordSpanning D i j) ∧
      (∀ i j : Fin 2, i ≠ j → IsAdaptedIdempSep D i j) ∧
      (∀ (i j : Fin 2) (hij : i ≠ j), IsOffDiagSelmerAdmissible hAlg hRep hij (S i j)) ∧
      Module.finrank (ZMod 3) (SelmerExt1 (S 0 1)) = 1 ∧
      Module.finrank (ZMod 3) (SelmerExt1 (S 1 0)) = 1 ∧
      Module.length (ZMod 27) (totalRedIdeal D) = 2 := by
  let A := gmaTwoScale (ZMod 27) 3; let π : ZMod 27 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)
  have h3 : π 3 = 0 := by decide
  have h1u : IsUnit (π 1) := by rw [map_one]; exact isUnit_one
  have h2u : IsUnit (π 2) := ⟨⟨2, 2, by decide, by decide⟩, by change (2 : ZMod 3) = π 2; decide⟩
  have hπa : ∀ x y : GmaTwoElem A, π (x * y).a = π x.a * π y.a := fun _ _ ↦ by
    rw [GmaTwoElem.mul_a, gmaTwoScale_mul_eq, map_add, map_mul, map_mul, map_mul, h3]; ring
  have hπd : ∀ x y : GmaTwoElem A, π (x * y).d = π x.d * π y.d := fun _ _ ↦ by
    rw [GmaTwoElem.mul_d, gmaTwoScale_mul_eq, map_add, map_mul, map_mul, map_mul, h3]; ring
  let GSub : Submonoid (GmaTwoElem A) := ⟨⟨{x | IsUnit (π x.a) ∧ IsUnit (π x.d)},
    fun hx hy ↦ ⟨(hπa _ _).symm ▸ hx.1.mul hy.1, (hπd _ _).symm ▸ hx.2.mul hy.2⟩⟩, ⟨h1u, h1u⟩⟩
  let chi0 : GSub →* (ZMod 3)ˣ := ⟨⟨fun g ↦ g.2.1.unit,
    Units.ext (by change π 1 = 1; exact map_one π)⟩, fun x y ↦ Units.ext (hπa x.1 y.1)⟩
  let chi1 : GSub →* (ZMod 3)ˣ := ⟨⟨fun g ↦ g.2.2.unit,
    Units.ext (by change π 1 = 1; exact map_one π)⟩, fun x y ↦ Units.ext (hπd x.1 y.1)⟩
  let D : ReducibleBorelGmaDeformDatum (ZMod 27) (ZMod 27) (ZMod 3) GSub 2 (fun _ _ ↦ ZMod 27) :=
    { resChar := ![chi0, chi1], conjAut := MonoidHom.id _, polMult := chi0, indexInv := Fin.rev
      gmaMul := fun i h j ↦ if h = i ∨ h = j then LinearMap.mul (ZMod 27) (ZMod 27)
        else (3 : ZMod 27) • LinearMap.mul (ZMod 27) (ZMod 27)
      diagProj := fun _ ↦ LinearMap.id, diagUnit := fun _ ↦ 1, antiInv := fun _ _ ↦ LinearMap.id
      repCoord := fun g i j ↦ match i, j with
        | 0, 0 => g.1.a | 0, 1 => g.1.b | 1, 0 => g.1.c | 1, 1 => g.1.d }
  have hAlg : IsBorelGmaAlgebra D :=
    ⟨fun i h l j _ _ _ ↦ by
      fin_cases i <;> fin_cases h <;> fin_cases l <;> fin_cases j <;> simp [D] <;> ring,
     fun _ ↦ rfl, fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> simp [D],
     fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> simp [D, mul_comm],
     fun i j _ _ ↦ by fin_cases i <;> fin_cases j <;> simp [D] <;> ring⟩
  have hRep : IsBorelGmaRep D :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl, fun x y i j ↦ by
      rw [Fin.sum_univ_two]; fin_cases i <;> fin_cases j
      · change (x.1 * y.1).a = _; rw [GmaTwoElem.mul_a, gmaTwoScale_mul_eq]; dsimp [D]; ring
      · change (x.1 * y.1).b = _; rw [GmaTwoElem.mul_b]; dsimp [D]; ring
      · change (x.1 * y.1).c = _; rw [GmaTwoElem.mul_c]; dsimp [D]; ring
      · change (x.1 * y.1).d = _; rw [GmaTwoElem.mul_d, gmaTwoScale_mul_eq]; dsimp [D]; ring,
     fun g i ↦ by fin_cases i <;> [exact g.2.1.unit_spec.symm; exact g.2.2.unit_spec.symm]⟩
  have hPath : ∀ i j : Fin 2, i ≠ j → pathSubmod D i j ≤ borelAugIdeal (ZMod 27) (ZMod 3) • ⊤ :=
    fun _ _ hij ↦ by rw [pathSubmod_eq_bot_of_rank_two D hij]; exact bot_le
  have hSpan : ∀ i j : Fin 2, i ≠ j → IsBlockCoordSpanning D i j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (change Submodule.span (ZMod 27) _ = ⊤; rw [eq_top_iff]; intro x _)
    · have h1 : (1 : ZMod 27) ∈ Submodule.span (ZMod 27) (Set.range fun g : GSub ↦
          D.repCoord g 0 1) := Submodule.subset_span ⟨⟨⟨1, 1, 0, 1⟩, h1u, h1u⟩, rfl⟩
      simpa using Submodule.smul_mem _ x h1
    · have h1 : (1 : ZMod 27) ∈ Submodule.span (ZMod 27) (Set.range fun g : GSub ↦
          D.repCoord g 1 0) := Submodule.subset_span ⟨⟨⟨1, 0, 1, 1⟩, h1u, h1u⟩, rfl⟩
      simpa using Submodule.smul_mem _ x h1
  have hsurj : Function.Surjective (algebraMap (ZMod 27) (ZMod 3)) := fun c ↦
    ⟨(c.val : ZMod 27), by change π (c.val : ZMod 27) = c; rw [map_natCast, ZMod.natCast_zmod_val]⟩
  have hSep : ∀ i j : Fin 2, i ≠ j → IsAdaptedIdempSep D i j := fun i j hij ↦ by
    let gSep : GSub := ⟨⟨2, 0, 0, 1⟩, h2u, h1u⟩
    have h01 : (D.resChar 0 gSep : ZMod 3) ≠ (D.resChar 1 gSep : ZMod 3) := by
      change (h2u.unit : ZMod 3) ≠ (h1u.unit : ZMod 3); rw [h2u.unit_spec, h1u.unit_spec]; decide
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact isAdaptedIdempSep_of_diag_elem hsurj gSep h01 (Submodule.zero_mem _)
          (Submodule.zero_mem _)
      | exact isAdaptedIdempSep_of_diag_elem hsurj gSep h01.symm (Submodule.zero_mem _)
          (Submodule.zero_mem _)
  let S := rangeSelmer hAlg hRep
  have hAugEq : borelAugIdeal (ZMod 27) (ZMod 3) = Ideal.span {(3 : ZMod 27)} := le_antisymm
    (fun a ha ↦ Ideal.mem_span_singleton.mpr <| by
      have ⟨u, hu⟩ : 3 ∣ a.val := (ZMod.natCast_eq_zero_iff a.val 3).mp <| by
        have h0 : π a = 0 := ha; rwa [← ZMod.natCast_zmod_val a, map_natCast] at h0
      exact ⟨(u : ZMod 27), by rw [← ZMod.natCast_zmod_val a, hu, Nat.cast_mul]; rfl⟩)
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr h3)
  have hBFinDim : ∀ (i j : Fin 2) (hij : i ≠ j),
      let _ : Module (ZMod 3) (ReducedOffDiagBlock D i j) :=
        augQuotModuleK hsurj (borelAugIdeal_ann_reducedOffDiagBlock D i j)
      Module.Finite (ZMod 3) (ReducedOffDiagBlock D i j) ∧
        Module.finrank (ZMod 3) (ReducedOffDiagBlock D i j) = 1 := fun i j hij ↦ by
    let _ : Module (ZMod 3) (ReducedOffDiagBlock D i j) :=
      augQuotModuleK hsurj (borelAugIdeal_ann_reducedOffDiagBlock D i j)
    have hRel : reducedOffDiagRel D i j = borelAugIdeal (ZMod 27) (ZMod 3) := by
      rw [show reducedOffDiagRel D i j = borelAugIdeal (ZMod 27) (ZMod 3) • ⊤ from
        sup_eq_left.mpr (hPath i j hij), Ideal.smul_eq_mul, Ideal.mul_top]
    let πLin : ZMod 27 →ₗ[ZMod 27] ZMod 3 := Algebra.linearMap (ZMod 27) (ZMod 3)
    let eB : ZMod 3 ≃ₗ[ZMod 3] ReducedOffDiagBlock D i j :=
      { toFun := (· • reducedOffDiagMk D i j 1)
        invFun := Submodule.liftQ _ πLin (hRel.symm ▸ le_rfl)
        map_add' := fun _ _ ↦ add_smul _ _ _, map_smul' := fun _ _ ↦ by simp [mul_smul]
        left_inv := fun c ↦ let ⟨s, hs⟩ := hsurj c; hs ▸ by
          change Submodule.liftQ _ πLin _ ((algebraMap (ZMod 27) (ZMod 3) s) • _) = _
          rw [augQuotModuleK_smul, ← map_smul, smul_eq_mul, mul_one]; rfl
        right_inv := fun q ↦ let ⟨x, hx⟩ := Submodule.mkQ_surjective _ q; hx ▸ by
          change (algebraMap (ZMod 27) (ZMod 3) x) • reducedOffDiagMk D i j 1 = _
          rw [augQuotModuleK_smul, ← map_smul, smul_eq_mul, mul_one]; rfl }
    exact ⟨Module.Finite.equiv eB, eB.finrank_eq.symm.trans (Module.finrank_self (ZMod 3))⟩
  have hSelDim : ∀ (i j : Fin 2) (hij : i ≠ j),
      Module.finrank (ZMod 3) (SelmerExt1 (S i j)) = 1 := fun i j hij ↦
    (rangeSelmer_finrank hAlg hRep hsurj hij (hSpan i j hij) (hSep i j hij)
      (hBFinDim i j hij).1).trans (hBFinDim i j hij).2
  have _ : ∀ i j : Fin 2, Module.Finite (ZMod 3) (SelmerExt1 (S i j)) := fun i j ↦ by
    rw [rangeSelmer_eq]; by_cases hij : i ≠ j
    · rw [dite_eq_left_of_eq_true (eq_true hij)]
      let _ : Module (ZMod 3) (ReducedOffDiagBlock D i j) :=
        augQuotModuleK hsurj (borelAugIdeal_ann_reducedOffDiagBlock D i j)
      have _ := (hBFinDim i j hij).1
      have hAnn := borelAugIdeal_ann_reducedOffDiagBlock D i j
      have _ := Module.Finite.equiv (homREquivDualK hsurj hAnn).symm
      exact Module.Finite.range (offDiagExtMap hAlg hRep hij)
    · rw [dite_eq_right_of_eq_false (eq_false hij)]; infer_instance
  have hTot : totalRedIdeal D = Ideal.span {(3 : ZMod 27)} := le_antisymm
    ((totalRedIdeal_le_iff D _).mpr fun i j hij x y ↦ by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
        exact Ideal.mem_span_singleton.mpr ⟨x * y, rfl⟩)
    (Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <| by
      have hmem : D.diagProj 0 (D.gmaMul 0 1 0 1 1) ∈ totalRedIdeal D :=
        Ideal.mem_iSup_of_mem (0 : Fin 2)
          (Ideal.mem_iSup_of_mem ⟨(1 : Fin 2), by decide⟩ (Ideal.subset_span ⟨(1, 1), rfl⟩))
      simpa [D] using hmem)
  have hLen2 : Module.length (ZMod 27) (totalRedIdeal D) = 2 := by
    let K : Submodule (ZMod 27) (totalRedIdeal D) :=
      Ideal.span {(3 : ZMod 27)} • (⊤ : Submodule (ZMod 27) (totalRedIdeal D))
    have hBotLtK : (⊥ : Submodule (ZMod 27) (totalRedIdeal D)) < K := lt_of_le_of_ne bot_le fun h ↦
      let g9 : totalRedIdeal D := ⟨9, by rw [hTot, Ideal.mem_span_singleton]; exact ⟨3, by decide⟩⟩
      have h9eq : g9 = (3 : ZMod 27) • ⟨3, by rw [hTot]; exact Ideal.subset_span rfl⟩ :=
        Subtype.ext (show (9 : ZMod 27) = 3 * 3 by decide)
      have h0 : g9 = 0 := (Submodule.mem_bot (ZMod 27)).mp
        (h ▸ h9eq ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial)
      absurd (show (9 : ZMod 27) = 0 from congrArg Subtype.val h0) (by decide)
    have hKLtTop : K < (⊤ : Submodule (ZMod 27) (totalRedIdeal D)) := lt_of_le_of_ne le_top fun h ↦
      have h3k : ∀ m ∈ K, (3 : ZMod 27) • m = 0 := fun _ hm ↦ Submodule.smul_induction_on hm
        (fun _ ha ⟨_, hy⟩ _ ↦ Subtype.ext <| by
          rcases Ideal.mem_span_singleton.mp ha with ⟨u, rfl⟩
          rw [hTot, Ideal.mem_span_singleton] at hy; rcases hy with ⟨v, rfl⟩
          have h27 : (3 : ZMod 27) * (3 * 3) = 0 := by decide
          change 3 * (3 * u * (3 * v)) = 0; linear_combination u * v * h27)
        (fun _ _ h1 h2 ↦ by rw [smul_add, h1, h2, add_zero])
      absurd (show (3 : ZMod 27) * 3 = 0 from congrArg Subtype.val
        (h3k ⟨3, by rw [hTot]; exact Ideal.subset_span rfl⟩ (h.symm ▸ Submodule.mem_top)))
        (by decide)
    have hge2 : (2 : ℕ∞) ≤ Module.length (ZMod 27) (totalRedIdeal D) := by
      rw [← WithBot.coe_le_coe, Module.coe_length]
      exact Order.LTSeries.length_le_krullDim
        ⟨2, ![⊥, K, ⊤], fun i ↦ by fin_cases i <;> [exact hBotLtK; exact hKLtTop]⟩
    have hle2 := reducibilityIdeal_length_le_depth_mul_selmer_sum D hAlg hRep hsurj hPath hSpan
      hSep S (fun _ _ h ↦ rangeSelmer_adm hAlg hRep h) (fun i ⟨j, hj⟩ ↦ by
        fin_cases i <;> fin_cases j <;> first
          | exact absurd hj (by decide) | exact (hSelDim 1 0 (by decide)).le)
      3 hAugEq 2 (fun ⟨_, hx⟩ ↦ Subtype.ext <| by
        rw [hTot, Ideal.mem_span_singleton] at hx; rcases hx with ⟨u, rfl⟩
        have h27 : (3 : ZMod 27) ^ 2 * 3 = 0 := by decide
        change 3 ^ 2 * (3 * u) = 0; linear_combination u * h27)
    have h0 : (∑ j : {j : Fin 2 // (0 : Fin 2) < j},
        (Module.finrank (ZMod 3) (SelmerExt1 (S 0 j.1)) : ℕ∞)) = 1 := by
      rw [Finset.sum_eq_single ⟨1, by decide⟩ (fun ⟨j, h0j⟩ _ hj ↦ by
        fin_cases j <;> [exact absurd h0j (by decide); exact absurd rfl hj])
        (fun h ↦ absurd (Finset.mem_univ _) h), hSelDim 0 1 (by decide), Nat.cast_one]
    have h1 : (∑ j : {j : Fin 2 // (1 : Fin 2) < j},
        (Module.finrank (ZMod 3) (SelmerExt1 (S 1 j.1)) : ℕ∞)) = 0 :=
      Finset.sum_eq_zero fun ⟨j, hj⟩ _ ↦ by fin_cases j <;> exact absurd hj (by decide)
    rw [Fin.sum_univ_two, h0, h1, add_zero, mul_one] at hle2; exact le_antisymm hle2 hge2
  exact ⟨GSub.toMonoid, D, hAlg, hRep, S, hPath, hSpan, hSep,
    fun _ _ h ↦ rangeSelmer_adm hAlg hRep h, hSelDim 0 1 (by decide), hSelDim 1 0 (by decide),
    hLen2⟩

/-- Drop-one counterexample 3: dropping nonzero sum `[a_1] ∪ [c] + [c] ∪ [a_2] ≠ 0` allows a
2nd-order reducible lift even though both `[a_1] ∪ [c] ≠ 0` and `[c] ∪ [a_2] ≠ 0`. -/
theorem sharpness_drop_nonzero_cupSum :
    let G := AffGroup 5 × Multiplicative (ZMod 5)
    let chi1 : G →* (ZMod 5)ˣ := (chiScale 5).comp (MonoidHom.fst _ _)
    let chi2 : G →* (ZMod 5)ˣ := chiTriv G (ZMod 5)
    let a1 : G → ZMod 5 := fun g ↦ (g.1.scale : ZMod 5) * Multiplicative.toAdd g.2
    let a2 : G → ZMod 5 := fun g ↦ Multiplicative.toAdd g.2
    let c : G → ZMod 5 := fun g ↦ g.1.trans
    ∃ (ha1 : a1 ∈ galCocycleSubmod chi1 chi1) (ha2 : a2 ∈ galCocycleSubmod chi2 chi2)
      (hc : c ∈ galCocycleSubmod chi1 chi2),
      extCupProd chi1 chi1 chi2 (ext1Mk chi1 chi1 ⟨a1, ha1⟩) (ext1Mk chi1 chi2 ⟨c, hc⟩) ≠ 0 ∧
      extCupProd chi1 chi2 chi2 (ext1Mk chi1 chi2 ⟨c, hc⟩) (ext1Mk chi2 chi2 ⟨a2, ha2⟩) ≠ 0 ∧
      HasSecondOrderReducibleLift chi1 chi2 a1 a2 c := by
  extract_lets G chi1 chi2 a1 a2 c; obtain ⟨ha1, ha2, hc⟩ := aff5_prod_cocycles
  have _ : Invertible (2 : ZMod 5) := ⟨3, by decide, by decide⟩
  refine ⟨ha1, ha2, hc, ?_, ?_,
    (hasSecondOrderReducibleLift_iff_cupProduct_eq_zero chi1 chi2 ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨c, hc⟩).mpr
      ?_⟩
  · rw [extCupProd_mk]; exact ext2Mk_ne_zero_of_commute _ (g₁ := (⟨1, 0⟩, Multiplicative.ofAdd 1))
      (g₂ := (⟨1, 1⟩, 1)) (Prod.ext (AffGroup.ext rfl (by decide)) (by decide)) rfl rfl
      (by change (1 : ZMod 5) * 1 ≠ 0 * 0; decide)
  · rw [extCupProd_mk]; exact ext2Mk_ne_zero_of_commute _ (g₁ := (⟨1, 1⟩, 1))
      (g₂ := (⟨1, 0⟩, Multiplicative.ofAdd 1)) (Prod.ext (AffGroup.ext rfl (by decide)) (by decide))
      rfl rfl (by change (1 : ZMod 5) * 1 ≠ 0 * 0; decide)
  · rw [extCupProd_mk, extCupProd_mk, ← map_add, ext2Mk_eq_zero_iff]
    refine ⟨fun g ↦ -(g.1.trans * Multiplicative.toAdd g.2), funext fun ⟨g₁, g₂⟩ ↦ ?_⟩
    change (g₁.1.scale : ZMod 5) * -(g₂.1.trans * Multiplicative.toAdd g₂.2) - -((g₁.1.trans +
      (g₁.1.scale : ZMod 5) * g₂.1.trans) * (Multiplicative.toAdd g₁.2 +
      Multiplicative.toAdd g₂.2)) + -(g₁.1.trans * Multiplicative.toAdd g₁.2) * 1 =
      (g₁.1.scale : ZMod 5) * Multiplicative.toAdd g₁.2 * g₂.1.trans +
      g₁.1.trans * Multiplicative.toAdd g₂.2; ring

/-- Drop-one counterexample 4: dropping `[Invertible (2 : k)]` over `ZMod 2` gives `[a] ∪ [a] ≠ 0`
and a 2nd-order `2 x 2` GMA lift with `lam = 1 ≠ 0`. -/
theorem sharpness_drop_invertibleTwo :
    let G := Multiplicative (ZMod 2)
    let chi := chiTriv G (ZMod 2)
    let a : G → ZMod 2 := fun g ↦ Multiplicative.toAdd g
    ∃ ha : a ∈ galCocycleSubmod chi chi,
      extCupProd chi chi chi (ext1Mk chi chi ⟨a, ha⟩) (ext1Mk chi chi ⟨a, ha⟩) ≠ 0 ∧
      HasSecondOrderGmaTwoLift chi chi a a (1 : ZMod 2) := by
  extract_lets G chi a
  have ha : a ∈ galCocycleSubmod chi chi := mem_galCocycleSubmod_iff.mpr fun g₁ g₂ ↦ by
    change Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂ =
      1 * Multiplicative.toAdd g₂ + Multiplicative.toAdd g₁ * 1; ring
  have hne : extCupProd chi chi chi (ext1Mk chi chi ⟨a, ha⟩) (ext1Mk chi chi ⟨a, ha⟩) ≠ 0 := by
    rw [extCupProd_mk]; intro h0; rcases (ext2Mk_eq_zero_iff chi chi _).mp h0 with ⟨h, hh⟩
    have h11 := congrFun hh (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
    have h00 := congrFun hh (1, 1)
    change 1 * h (Multiplicative.ofAdd 1) - h (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) +
      h (Multiplicative.ofAdd 1) * 1 = 1 * 1 at h11
    rw [show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 from by decide] at h11
    change 1 * h 1 - h 1 + h 1 * 1 = 0 * 0 at h00
    exact absurd (show (0 : ZMod 2) = 1 by
      linear_combination h11 + h00 - h (Multiplicative.ofAdd 1) * (by decide : (2 : ZMod 2) = 0))
      (by decide)
  let ρ : G →* GmaTwoElem (gmaTwoScale (TruncCubeRing (ZMod 2)) ⟨0, 0, 1⟩) :=
    { toFun := fun g ↦ ⟨⟨1, a g, 0⟩, ⟨a g, 0, 0⟩, ⟨a g, 0, 0⟩, ⟨1, a g, 0⟩⟩
      map_one' := GmaTwoElem.ext (by decide) (by decide) (by decide) (by decide)
      map_mul' := fun g₁ g₂ ↦ by
        fin_cases g₁ <;> fin_cases g₂ <;>
          exact GmaTwoElem.ext (by decide) (by decide) (by decide) (by decide) }
  exact ⟨ha, hne, ⟨ρ, fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl⟩⟩⟩
end ConcreteRealizationsAndSharpness
end PaperLib.NumberTheory.GaloisDeformation.PseudocharTangentBound
