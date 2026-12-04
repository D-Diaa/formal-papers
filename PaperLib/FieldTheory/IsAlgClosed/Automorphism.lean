/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import TauCeti.FieldTheory.Galois.Restriction

import PaperLib.FieldTheory.IsAlgClosed.Complex
import PaperLib.FieldTheory.IsAlgClosed.Steinitz
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Cardinality
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.FieldTheory.RatFunc.Valuation

/-!
# Automorphism Groups of Algebraically Closed Fields

This module complements `PaperLib.FieldTheory.IsAlgClosed.Steinitz` and
`PaperLib.FieldTheory.IsAlgClosed.Complex` with the structural theory of the automorphism group
`Ω ≃ₐ[K] Ω` of an arbitrary algebraically closed field extension `Ω / K` (with no perfection or
algebraicity hypothesis on `K` or `Ω`):

1. **Extension of subfield isomorphisms via residual transcendence degree**:
   an isomorphism `σ : E₁ ≃ₐ[K] E₂` between intermediate fields of `Ω / K` extends to a
   `K`-automorphism of `Ω` if and only if `Algebra.trdeg E₁ Ω = Algebra.trdeg E₂ Ω`
   (`PaperLib.IsAlgClosed.exists_algEquiv_extends_iff_trdeg_eq`), unconditionally when
   `trdeg K E₁ < ℵ₀` (`PaperLib.IsAlgClosed.exists_algEquiv_extends_of_trdeg_lt_aleph0`) or
   `E₁ / K` is algebraic (`PaperLib.IsAlgClosed.exists_algEquiv_extends_of_isAlgebraic`), with an
   explicit countable-basis shift obstruction witnessing sharpness
   (`PaperLib.IsAlgClosed.exists_algEquiv_not_extends`).
2. **Finite `n`-transitivity and unified `minpoly` orbit classification**:
   transitivity on finite algebraically independent families
   (`PaperLib.IsAlgClosed.exists_algEquiv_comp_eq_of_algebraicIndependent`), unified orbit criterion
   `(∃ τ : Ω ≃ₐ[K] Ω, τ x = y) ↔ minpoly K x = minpoly K y` for all `x y : Ω`
   (`PaperLib.IsAlgClosed.exists_algEquiv_apply_eq_iff_minpoly_eq`,
   `PaperLib.IsAlgClosed.mem_orbit_iff_minpoly_eq`).
3. **Algebraic embedding extension and surjectivity of normal restriction**:
   extension of `K`-embeddings of algebraic intermediate fields
   (`PaperLib.IsAlgClosed.exists_algEquiv_comp_eq_of_isAlgebraic`,
   `PaperLib.IsAlgClosed.exists_algEquiv_comp_algHom_eq_of_isAlgebraic`), surjectivity of
   `AlgEquiv.restrictNormalHom` for every normal subextension `L / K`
   (`PaperLib.IsAlgClosed.surjective_restrictNormalHom`,
   `PaperLib.IsAlgClosed.surjective_restrictAlgebraicClosure`,
   `PaperLib.IsAlgClosed.surjective_algHom_restrictNormalHom`), and the quotient isomorphism
   `(Ω ≃ₐ[K] Ω) ⧸ L.fixingSubgroup ≃* (L ≃ₐ[K] L)`
   (`PaperLib.IsAlgClosed.quotientFixingSubgroupEquivOfNormal`).
4. **Unrestricted fixed-field map/comap, perfection criterion, and imperfect witnesses**:
   pullback and pushforward identifications of `fixedField ⊤` along `algebraicClosure K Ω → Ω`
   (`PaperLib.IsAlgClosed.comap_fixedField_top_eq_perfectClosure`,
   `PaperLib.IsAlgClosed.fixedField_top_eq_map_perfectClosure`), perfection characterization
   (`PaperLib.IsAlgClosed.perfectField_fixedField_top`,
   `PaperLib.IsAlgClosed.fixedField_top_eq_bot_iff_perfectField`,
   `PaperLib.IsAlgClosed.fixingSubgroup_eq_top_iff_le_perfectClosure`,
   `PaperLib.IsAlgClosed.fixingSubgroup_eq_top_iff_isPurelyInseparable`), explicit `p`-th root
   witness in `AlgebraicClosure (RatFunc (ZMod p))`
   (`PaperLib.IsAlgClosed.exists_fixed_notMem_range_algebraMap_ratFunc_zmod`), and the concrete
   characteristic-2 counterexample `PaperLib.IsAlgClosed.fixedField_top_ne_bot_ratFunc_zmod_two`.
5. **Cardinality of automorphism groups and wild discontinuous automorphisms of `ℂ`**:
   cardinality lower bounds `#Ω ≤ #(Ω ≃ₐ[K] Ω)` when `¬ Algebra.IsAlgebraic K Ω` and
   `#Ω ≤ #(Ω ≃+* Ω)` for uncountable `Ω`, classification of continuous ring automorphisms of `ℂ`
   (`PaperLib.Complex.continuous_ringEquiv_iff`), an explicit automorphism negating `√2`
   (`PaperLib.Complex.exists_ringEquiv_sqrt_two_eq_neg`), and infinitely many discontinuous
   automorphisms of `ℂ` (`PaperLib.Complex.exists_ringEquiv_ne_id_and_ne_conj`,
   `PaperLib.Complex.cardinalMk_le_ringEquiv`, `PaperLib.Complex.infinite_discontinuous_ringEquiv`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.IsAlgClosed.quotientFixingSubgroupEquivOfNormal`: canonical group isomorphism
  `(Ω ≃ₐ[K] Ω) ⧸ L.fixingSubgroup ≃* (L ≃ₐ[K] L)` induced by `AlgEquiv.restrictNormalHom L` for
  a normal intermediate field `L` of an algebraically closed extension `Ω / K`.

## Main results

- `PaperLib.IsAlgClosed.exists_algEquiv_extends_iff_trdeg_eq`,
  `PaperLib.IsAlgClosed.exists_algEquiv_extends_of_trdeg_lt_aleph0`,
  `PaperLib.IsAlgClosed.exists_algEquiv_extends_of_isAlgebraic`,
  `PaperLib.IsAlgClosed.exists_algEquiv_not_extends`
- `PaperLib.IsAlgClosed.exists_algEquiv_comp_eq_of_algebraicIndependent`,
  `PaperLib.IsAlgClosed.exists_algEquiv_apply_eq_iff_minpoly_eq`,
  `PaperLib.IsAlgClosed.mem_orbit_iff_minpoly_eq`
- `PaperLib.IsAlgClosed.exists_algEquiv_comp_eq_of_isAlgebraic`,
  `PaperLib.IsAlgClosed.exists_algEquiv_comp_algHom_eq_of_isAlgebraic`,
  `PaperLib.IsAlgClosed.surjective_restrictNormalHom`,
  `PaperLib.IsAlgClosed.surjective_restrictAlgebraicClosure`,
  `PaperLib.IsAlgClosed.surjective_algHom_restrictNormalHom`
- `PaperLib.IsAlgClosed.comap_fixedField_top_eq_perfectClosure`,
  `PaperLib.IsAlgClosed.fixedField_top_eq_map_perfectClosure`,
  `PaperLib.IsAlgClosed.perfectField_fixedField_top`,
  `PaperLib.IsAlgClosed.fixedField_top_eq_bot_iff_perfectField`,
  `PaperLib.IsAlgClosed.fixingSubgroup_eq_top_iff_le_perfectClosure`,
  `PaperLib.IsAlgClosed.fixingSubgroup_eq_top_iff_isPurelyInseparable`,
  `PaperLib.IsAlgClosed.exists_fixed_notMem_range_algebraMap_ratFunc_zmod`,
  `PaperLib.IsAlgClosed.fixedField_top_ne_bot_ratFunc_zmod_two`
- `PaperLib.IsAlgClosed.cardinalMk_le_algEquiv_of_not_isAlgebraic`,
  `PaperLib.IsAlgClosed.infinite_algEquiv_of_not_isAlgebraic`,
  `PaperLib.IsAlgClosed.cardinalMk_le_ringEquiv_of_aleph0_lt`,
  `PaperLib.IsAlgClosed.infinite_ringEquiv_of_aleph0_lt`,
  `PaperLib.Complex.continuous_ringEquiv_iff`,
  `PaperLib.Complex.exists_ringEquiv_sqrt_two_eq_neg`,
  `PaperLib.Complex.exists_ringEquiv_ne_id_and_ne_conj`,
  `PaperLib.Complex.cardinalMk_le_ringEquiv`,
  `PaperLib.Complex.infinite_discontinuous_ringEquiv`

## References

* [A. Ostrowski, *Über einige Lösungen der Funktionalgleichung ψ(x) · ψ(x) = ψ(xy)*][ostrowski1916]
  (1916), Acta Mathematica 41(1), 271--284, doi:10.1007/bf02422947, MR1555153.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Springer-Verlag, Berlin, Ch. V,
  Commutative Fields, ISBN 3-540-19375-8, MR1080964.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. VI, Sections 1--2; Ch.
  VIII, Section 1, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

algebraically closed field, automorphism group, transcendence basis, fixed field, perfect closure,
complex automorphisms
-/

public section

open Polynomial IntermediateField
open scoped Cardinal

namespace PaperLib

namespace IsAlgClosed

/-! ### Extending subfield isomorphisms via residual transcendence degree -/

section SubfieldExtension

private lemma algebraicIndependent_comp_of_ringEquiv {R S A B ι : Type*}
    [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Algebra R A] [Algebra S B]
    {v : ι → A} (hv : AlgebraicIndependent R v) (σ : R ≃+* S) (τ : A ≃+* B)
    (hcomm : ∀ r : R, τ (algebraMap R A r) = algebraMap S B (σ r)) :
    AlgebraicIndependent S (τ ∘ v) := by
  have hcomp : (MvPolynomial.aeval (R := S) (τ ∘ v)).toRingHom =
      (τ.toRingHom.comp (MvPolynomial.aeval (R := R) v).toRingHom).comp
        (MvPolynomial.mapEquiv ι σ.symm).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simpa using (hcomm (σ.symm s)).symm
    · intro i
      simp
  intro p q hpq
  have hpq' :
      ((τ.toRingHom.comp (MvPolynomial.aeval (R := R) v).toRingHom).comp
        (MvPolynomial.mapEquiv ι σ.symm).toRingHom) p =
      ((τ.toRingHom.comp (MvPolynomial.aeval (R := R) v).toRingHom).comp
        (MvPolynomial.mapEquiv ι σ.symm).toRingHom) q := by
    have h1 := congrArg (fun f : MvPolynomial ι S →+* B ↦ f p = f q) hcomp
    rw [eq_iff_iff] at h1
    exact h1.mp hpq
  exact (MvPolynomial.mapEquiv ι σ.symm).injective (hv (τ.injective hpq'))

private lemma trdeg_le_of_ringEquiv {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] [Nontrivial S] (σ : R ≃+* S) (τ : A ≃+* A)
    (hcomm : ∀ r : R, τ (algebraMap R A r) = algebraMap S A (σ r)) :
    Algebra.trdeg R A ≤ Algebra.trdeg S A := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun s ↦ ?_
  simpa using (algebraicIndependent_comp_of_ringEquiv s.2 σ τ hcomm).lift_cardinalMk_le_trdeg

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [_root_.IsAlgClosed Ω]

/-- An isomorphism `σ : E₁ ≃ₐ[K] E₂` between intermediate fields of an algebraically closed
extension `Ω / K` extends to a `K`-automorphism of `Ω` if and only if the residual transcendence
degrees `Algebra.trdeg E₁ Ω` and `Algebra.trdeg E₂ Ω` coincide. -/
theorem exists_algEquiv_extends_iff_trdeg_eq {E₁ E₂ : IntermediateField K Ω} (σ : E₁ ≃ₐ[K] E₂) :
    (∃ τ : Ω ≃ₐ[K] Ω, ∀ x : E₁, τ x = σ x) ↔ Algebra.trdeg E₁ Ω = Algebra.trdeg E₂ Ω := by
  constructor
  · rintro ⟨τ, hτ⟩
    refine le_antisymm (trdeg_le_of_ringEquiv σ.toRingEquiv τ.toRingEquiv hτ) ?_
    exact trdeg_le_of_ringEquiv σ.symm.toRingEquiv τ.symm.toRingEquiv fun s ↦ by
      simpa using (congrArg τ.symm (hτ (σ.symm s))).symm
  · intro htr
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis E₁ Ω
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis E₂ Ω
    have hcard : #s = #t := by rw [hs.cardinalMk_eq_trdeg, ht.cardinalMk_eq_trdeg, htr]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    obtain ⟨τ, hτ, -⟩ := hs.exists_ringEquiv_comp_algebraMap ht σ.toRingEquiv e
    refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun k ↦ ?_, fun x ↦ RingHom.congr_fun hτ x⟩
    have hk : τ (algebraMap E₁ Ω (algebraMap K E₁ k)) =
        algebraMap E₂ Ω (σ (algebraMap K E₁ k)) := RingHom.congr_fun hτ (algebraMap K E₁ k)
    change τ (algebraMap K Ω k) = algebraMap K Ω k
    rw [IsScalarTower.algebraMap_apply K E₁ Ω, hk, AlgEquiv.commutes]
    rfl

/-- Every `K`-isomorphism `σ : E₁ ≃ₐ[K] E₂` between intermediate fields of an algebraically closed
extension `Ω / K` extends to a `K`-automorphism of `Ω` whenever `Algebra.trdeg K E₁ < ℵ₀`. -/
theorem exists_algEquiv_extends_of_trdeg_lt_aleph0 {E₁ E₂ : IntermediateField K Ω}
    (σ : E₁ ≃ₐ[K] E₂) (hfin : Algebra.trdeg K E₁ < ℵ₀) :
    ∃ τ : Ω ≃ₐ[K] Ω, ∀ x : E₁, τ x = σ x := by
  rw [exists_algEquiv_extends_iff_trdeg_eq]
  have h1 : Algebra.trdeg K E₁ + Algebra.trdeg E₁ Ω = Algebra.trdeg K Ω := trdeg_add_eq K E₁
  have h2 : Algebra.trdeg K E₂ + Algebra.trdeg E₂ Ω = Algebra.trdeg K Ω := trdeg_add_eq K E₂
  rw [← σ.trdeg_eq] at h2
  have hsum : Algebra.trdeg E₁ Ω + Algebra.trdeg K E₁ =
      Algebra.trdeg E₂ Ω + Algebra.trdeg K E₁ := by
    rw [add_comm, h1, add_comm, h2]
  exact (Cardinal.add_right_inj_of_lt_aleph0 hfin).mp hsum

/-- Every `K`-isomorphism `σ : E₁ ≃ₐ[K] E₂` between intermediate fields of an algebraically closed
extension `Ω / K` extends to a `K`-automorphism of `Ω` whenever `E₁ / K` is algebraic. -/
theorem exists_algEquiv_extends_of_isAlgebraic {E₁ E₂ : IntermediateField K Ω}
    (σ : E₁ ≃ₐ[K] E₂) [Algebra.IsAlgebraic K E₁] :
    ∃ τ : Ω ≃ₐ[K] Ω, ∀ x : E₁, τ x = σ x :=
  exists_algEquiv_extends_of_trdeg_lt_aleph0 σ <| by
    rw [trdeg_eq_zero_iff.mpr inferInstance]
    exact Cardinal.aleph0_pos

end SubfieldExtension

/-- Sharpness counterexample for `PaperLib.IsAlgClosed.exists_algEquiv_extends_iff_trdeg_eq`:
over any field `K`, inside `Ω := AlgebraicClosure (FractionRing (MvPolynomial ℕ K))`, the shift
isomorphism `σ` sending `x_n ↦ x_{n+1}` from `K(x_0, x_1, …)` to `K(x_1, x_2, …)` satisfies
`Algebra.trdeg E₁ Ω = 0`, `Algebra.trdeg E₂ Ω = 1`, and does not extend to any `K`-automorphism
of `Ω`. -/
theorem exists_algEquiv_not_extends (K : Type*) [Field K] :
    let F := FractionRing (MvPolynomial ℕ K)
    let Ω := AlgebraicClosure F
    let x : ℕ → Ω := fun n ↦
      algebraMap F Ω (algebraMap (MvPolynomial ℕ K) F (MvPolynomial.X n))
    let E₁ : IntermediateField K Ω := IntermediateField.adjoin K (Set.range x)
    let E₂ : IntermediateField K Ω :=
      IntermediateField.adjoin K (Set.range fun n : ℕ ↦ x (n + 1))
    ∃ σ : E₁ ≃ₐ[K] E₂,
      (∀ n : ℕ, (σ ⟨x n, IntermediateField.subset_adjoin K _ ⟨n, rfl⟩⟩ : Ω) = x (n + 1)) ∧
      Algebra.trdeg E₁ Ω = 0 ∧
      Algebra.trdeg E₂ Ω = 1 ∧
      ¬ ∃ τ : Ω ≃ₐ[K] Ω, ∀ a : E₁, τ a = σ a := by
  intro F Ω x E₁ E₂
  -- Step 1: Build the shift `K`-isomorphism `σ : E₁ ≃ₐ[K] E₂` sending `x_n ↦ x_{n+1}`.
  have : Algebra.IsAlgebraic (MvPolynomial ℕ K) F :=
    IsLocalization.isAlgebraic F (nonZeroDivisors (MvPolynomial ℕ K))
  have hX_tb_F : IsTranscendenceBasis K
      (fun n : ℕ ↦ algebraMap (MvPolynomial ℕ K) F (MvPolynomial.X n)) :=
    (IsTranscendenceBasis.mvPolynomial ℕ K).algebraMap_comp
  have hX_tb_Ω : IsTranscendenceBasis K x := hX_tb_F.algebraMap_comp
  have hx_ind : AlgebraicIndependent K x := hX_tb_Ω.1
  have hsucc_ind : AlgebraicIndependent K (fun n : ℕ ↦ x (n + 1)) :=
    hx_ind.comp Nat.succ Nat.succ_injective
  let σ : E₁ ≃ₐ[K] E₂ := hx_ind.aevalEquivField.symm.trans hsucc_ind.aevalEquivField
  -- Step 2: Compute `Algebra.trdeg E₁ Ω = 0` and `Algebra.trdeg E₂ Ω = 1`.
  have hE1_alg : Algebra.IsAlgebraic E₁ Ω := hX_tb_Ω.isAlgebraic_field
  have htr1 : Algebra.trdeg E₁ Ω = 0 := trdeg_eq_zero_iff.mpr hE1_alg
  have h0_tr : Transcendental E₂ (x 0) := by
    rw [IntermediateField.transcendental_adjoin_iff]
    have hdisj : (0 : ℕ) ∉ Set.range Nat.succ := by
      rintro ⟨n, hn⟩
      exact Nat.succ_ne_zero n hn
    have htr := hx_ind.transcendental_adjoin hdisj
    have himg : x '' Set.range Nat.succ = Set.range (fun n : ℕ ↦ x (n + 1)) := by
      rw [← Set.range_comp]; rfl
    rwa [himg] at htr
  have hE2_tb : IsTranscendenceBasis E₂ (fun _ : Unit ↦ x 0) := by
    have hind : AlgebraicIndependent E₂ (fun _ : Unit ↦ x 0) :=
      algebraicIndependent_unique_type_iff.mpr h0_tr
    rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    have hrange : Set.range (fun _ : Unit ↦ x 0) = {x 0} := by ext y; simp
    rw [hrange, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    let M : IntermediateField E₂ Ω := IntermediateField.adjoin E₂ {x 0}
    have hE1_le_M : E₁ ≤ M.restrictScalars K := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact IntermediateField.subset_adjoin E₂ {x 0} (Set.mem_singleton _)
      | succ k =>
        exact M.algebraMap_mem ⟨x (k + 1), IntermediateField.subset_adjoin K _ ⟨k, rfl⟩⟩
    let i : E₁ →ₐ[K] M := IntermediateField.inclusion hE1_le_M
    let _ : Algebra E₁ M := i.toRingHom.toAlgebra
    have : IsScalarTower E₁ M Ω := IsScalarTower.of_algebraMap_eq' rfl
    exact Algebra.IsAlgebraic.tower_top (K := E₁) M
  have htr2 : Algebra.trdeg E₂ Ω = 1 := by simpa using hE2_tb.lift_cardinalMk_eq_trdeg.symm
  -- Step 3: Verify the shift formula and deduce non-extendability from `0 ≠ 1`.
  have hσ_shift : ∀ n : ℕ,
      (σ ⟨x n, IntermediateField.subset_adjoin K _ ⟨n, rfl⟩⟩ : Ω) = x (n + 1) := by
    intro n
    let u : FractionRing (MvPolynomial ℕ K) :=
      algebraMap (MvPolynomial ℕ K) (FractionRing (MvPolynomial ℕ K)) (MvPolynomial.X n)
    have h1 : hx_ind.aevalEquivField u =
        ⟨x n, IntermediateField.subset_adjoin K _ ⟨n, rfl⟩⟩ := by
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
    rw [← h1]
    simp only [σ, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  refine ⟨σ, hσ_shift, htr1, htr2, fun h ↦ ?_⟩
  have hEq : Algebra.trdeg E₁ Ω = Algebra.trdeg E₂ Ω :=
    (exists_algEquiv_extends_iff_trdeg_eq σ).mp h
  rw [htr1, htr2] at hEq
  exact zero_ne_one hEq

/-! ### Finite `n`-transitivity and unified `minpoly` orbit criterion -/

section Orbits

private lemma exists_equiv_comp_eq_fin {α β : Type*} (e₀ : α ≃ β) :
    ∀ {n : ℕ} {f : Fin n → α} {g : Fin n → β},
      Function.Injective f → Function.Injective g → ∃ e : α ≃ β, ∀ i, e (f i) = g i
  | 0, _, _, _, _ => ⟨e₀, fun i ↦ Fin.elim0 i⟩
  | n + 1, f, g, hf, hg => by
    classical
    obtain ⟨e₁, he₁⟩ := exists_equiv_comp_eq_fin e₀
      (hf.comp (Fin.castSucc_injective n)) (hg.comp (Fin.castSucc_injective n))
    refine ⟨e₁.trans (Equiv.swap (e₁ (f (Fin.last n))) (g (Fin.last n))), fun i ↦ ?_⟩
    refine Fin.lastCases (by simp) (fun j ↦ ?_) i
    have hj : e₁ (f j.castSucc) = g j.castSucc := he₁ j
    have hne_last : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    have h1 : g j.castSucc ≠ e₁ (f (Fin.last n)) := by
      rw [← hj]
      exact e₁.injective.ne (hf.ne hne_last)
    have h2 : g j.castSucc ≠ g (Fin.last n) := hg.ne hne_last
    simp [hj, Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma exists_equiv_comp_eq_of_finite {α β ι : Type*} [Finite ι] (e₀ : α ≃ β)
    {f : ι → α} {g : ι → β} (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ e : α ≃ β, ∀ i, e (f i) = g i := by
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨e, he⟩ := exists_equiv_comp_eq_fin e₀ (hf.comp φ.symm.injective)
    (hg.comp φ.symm.injective)
  refine ⟨e, fun i ↦ ?_⟩
  simpa using he (φ i)

/-- **Finite `n`-transitivity on algebraically independent families**: in an algebraically closed
field `Ω` over a commutative ring `R`, any two finite algebraically independent families
`v, w : ι → Ω` over `R` lie in the same `Aut(Ω / R)`-orbit. -/
theorem exists_algEquiv_comp_eq_of_algebraicIndependent {R Ω ι : Type*} [CommRing R] [Field Ω]
    [Algebra R Ω] [_root_.IsAlgClosed Ω] [Finite ι] {v w : ι → Ω}
    (hv : AlgebraicIndependent R v) (hw : AlgebraicIndependent R w) :
    ∃ τ : Ω ≃ₐ[R] Ω, ∀ i, τ (v i) = w i := by
  have : Nontrivial R := RingHom.domain_nontrivial (algebraMap R Ω)
  obtain ⟨s, hvs, hs⟩ := exists_isTranscendenceBasis_superset hv.coe_range
  obtain ⟨t, hwt, ht⟩ := exists_isTranscendenceBasis_superset hw.coe_range
  obtain ⟨e₀⟩ := Cardinal.eq.mp (hs.cardinalMk_eq ht)
  let f : ι → s := fun i ↦ ⟨v i, hvs ⟨i, rfl⟩⟩
  let g : ι → t := fun i ↦ ⟨w i, hwt ⟨i, rfl⟩⟩
  have hf : Function.Injective f := fun i j h ↦ hv.injective (congrArg Subtype.val h)
  have hg : Function.Injective g := fun i j h ↦ hw.injective (congrArg Subtype.val h)
  obtain ⟨e, he⟩ := exists_equiv_comp_eq_of_finite e₀ hf hg
  obtain ⟨τ, hτ_base, hτ_basis⟩ := hs.exists_ringEquiv_comp_algebraMap ht (RingEquiv.refl R) e
  refine ⟨AlgEquiv.ofRingEquiv (f := τ) fun r ↦ ?_, fun i ↦ ?_⟩
  · simpa using RingHom.congr_fun hτ_base r
  · simpa [f, g, he i] using hτ_basis (f i)

/-- **Unified orbit classification for `Aut(Ω / K)`**: two elements `x, y` of an algebraically
closed extension `Ω / K` (whether algebraic or transcendental over `K`) lie in the same
`Aut(Ω / K)`-orbit if and only if `minpoly K x = minpoly K y`. -/
theorem exists_algEquiv_apply_eq_iff_minpoly_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [_root_.IsAlgClosed Ω] {x y : Ω} :
    (∃ τ : Ω ≃ₐ[K] Ω, τ x = y) ↔ minpoly K x = minpoly K y := by
  refine ⟨by rintro ⟨τ, rfl⟩; exact (minpoly.algEquiv_eq τ x).symm, fun h ↦ ?_⟩
  by_cases hx : IsAlgebraic K x
  · have hy_mem : y ∈ (minpoly K x).rootSet Ω := by
      rw [mem_rootSet_of_ne (minpoly.ne_zero hx.isIntegral), h]
      exact minpoly.aeval K y
    rw [← hx.range_algEquiv_apply_eq_rootSet_minpoly] at hy_mem
    exact hy_mem
  · have h0 : minpoly K x = 0 := minpoly.eq_zero fun hint ↦ hx hint.isAlgebraic
    have hy : Transcendental K y := fun halg ↦ minpoly.ne_zero halg.isIntegral (h.symm.trans h0)
    exact Transcendental.exists_algEquiv_apply_eq hx hy

/-- Multiplicative-action form of `PaperLib.IsAlgClosed.exists_algEquiv_apply_eq_iff_minpoly_eq`:
`y` lies in `MulAction.orbit (Ω ≃ₐ[K] Ω) x` if and only if `minpoly K x = minpoly K y`. -/
theorem mem_orbit_iff_minpoly_eq {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [_root_.IsAlgClosed Ω] {x y : Ω} :
    y ∈ MulAction.orbit (Ω ≃ₐ[K] Ω) x ↔ minpoly K x = minpoly K y :=
  exists_algEquiv_apply_eq_iff_minpoly_eq

end Orbits

/-! ### Extension of algebraic embeddings and surjectivity of normal restriction -/

section ExtensionAndRestriction

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [_root_.IsAlgClosed Ω]

/-- Every `K`-algebra embedding `f : E →ₐ[K] Ω` of an algebraic intermediate field `E` of `Ω / K`
extends to a global `K`-automorphism `τ : Ω ≃ₐ[K] Ω`. -/
theorem exists_algEquiv_comp_eq_of_isAlgebraic (E : IntermediateField K Ω) [Algebra.IsAlgebraic K E]
    (f : E →ₐ[K] Ω) : ∃ τ : Ω ≃ₐ[K] Ω, ∀ e : E, τ e = f e := by
  let A := algebraicClosure K Ω
  have : _root_.IsAlgClosed A := IsAlgClosure.isAlgClosed K
  have hEA : E ≤ A := le_algebraicClosure K Ω E
  let ιEA : E →ₐ[K] A := IntermediateField.inclusion hEA
  let _ : Algebra E A := ιEA.toRingHom.toAlgebra
  have : IsScalarTower K E A := IsScalarTower.of_algebraMap_eq fun k ↦ (ιEA.commutes k).symm
  have : Algebra.IsAlgebraic E A :=
    ⟨fun a ↦ (Algebra.IsAlgebraic.isAlgebraic (R := K) a).tower_top E⟩
  let f₀ : E →ₐ[K] A := f.codRestrict A.toSubalgebra fun e ↦
    mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral e).map f)
  obtain ⟨g, hg⟩ := _root_.IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := K) (L := E)
    (M := A) (E := A) f₀
  let gEquiv : A ≃ₐ[K] A := AlgEquiv.ofBijective g (g.normal_bijective K A A)
  obtain ⟨τ, hτ⟩ := gEquiv.exists_algEquiv_apply_algebraMap (R := A) (Ω := Ω)
  refine ⟨τ, fun e ↦ ?_⟩
  have hge : g (ιEA e) = f₀ e := AlgHom.congr_fun hg e
  have hval : (gEquiv (ιEA e) : Ω) = f e := congrArg Subtype.val hge
  simpa [ιEA, hval] using hτ (ιEA e)

/-- `Aut(Ω / K)` acts transitively on `L →ₐ[K] Ω` for every algebraic field extension `L / K`. -/
theorem exists_algEquiv_comp_algHom_eq_of_isAlgebraic {L : Type*} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] (ι f : L →ₐ[K] Ω) :
    ∃ τ : Ω ≃ₐ[K] Ω, τ.toAlgHom.comp ι = f := by
  let eι : L ≃ₐ[K] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have : Algebra.IsAlgebraic K ι.fieldRange := eι.isAlgebraic
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_isAlgebraic ι.fieldRange (f.comp eι.symm.toAlgHom)
  refine ⟨τ, AlgHom.ext fun x ↦ ?_⟩
  have hval : ((eι x : ι.fieldRange) : Ω) = ι x := rfl
  change τ (ι x) = f x
  simpa [hval] using hτ (eι x)

/-- For any normal subextension `L / K` inside an algebraically closed extension `Ω / K` (without
assuming `Ω / K` is algebraic), the restriction homomorphism `AlgEquiv.restrictNormalHom L` from
`Ω ≃ₐ[K] Ω` to `L ≃ₐ[K] L` is surjective. -/
theorem surjective_restrictNormalHom (L : Type*) [Field L] [Algebra K L] [Algebra L Ω]
    [IsScalarTower K L Ω] [Normal K L] :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L) := by
  intro σ
  obtain ⟨τ, hτ⟩ := σ.exists_algEquiv_apply_algebraMap (R := L) (Ω := Ω)
  refine ⟨τ, AlgEquiv.ext fun x ↦ (algebraMap L Ω).injective ?_⟩
  simpa [AlgEquiv.restrictNormalHom] using (AlgEquiv.restrictNormal_commutes τ L x).trans (hτ x)

/-- Restriction `AlgEquiv.restrictNormalHom` from `Aut(Ω / K)` to
`Gal(algebraicClosure K Ω / K)` is surjective. -/
theorem surjective_restrictAlgebraicClosure :
    Function.Surjective (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) (algebraicClosure K Ω)) :=
  surjective_restrictNormalHom (K := K) (Ω := Ω) (algebraicClosure K Ω)

/-- Restriction `f.restrictNormalHom : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L)` along any `K`-embedding
`f : L →ₐ[K] Ω` of a normal extension `L / K` is surjective. -/
theorem surjective_algHom_restrictNormalHom {L : Type*} [Field L] [Algebra K L] [Normal K L]
    (f : L →ₐ[K] Ω) : Function.Surjective f.restrictNormalHom := by
  let _ : Algebra L Ω := f.toRingHom.toAlgebra
  have : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq fun k ↦ (f.commutes k).symm
  have hEq : f.restrictNormalHom = AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L := by
    ext σ x
    exact f.injective ((f.restrictNormalHom_commutes σ x).trans
      (AlgEquiv.restrictNormal_commutes σ L x).symm)
  rw [hEq]
  exact surjective_restrictNormalHom (K := K) (Ω := Ω) L

/-- The canonical group isomorphism `(Ω ≃ₐ[K] Ω) ⧸ L.fixingSubgroup ≃* (L ≃ₐ[K] L)` induced by
the surjective restriction homomorphism `AlgEquiv.restrictNormalHom L` for any normal intermediate
field `L` of an algebraically closed extension `Ω / K`. -/
noncomputable def quotientFixingSubgroupEquivOfNormal (L : IntermediateField K Ω) [Normal K L] :
    (Ω ≃ₐ[K] Ω) ⧸ L.fixingSubgroup ≃* (L ≃ₐ[K] L) :=
  QuotientGroup.liftEquiv L.fixingSubgroup
    (surjective_restrictNormalHom (K := K) (Ω := Ω) L)
    (IntermediateField.restrictNormalHom_ker L).symm

/-- `quotientFixingSubgroupEquivOfNormal L` evaluates on a coset `⟦τ⟧` as the restriction
`AlgEquiv.restrictNormalHom L τ`. -/
@[simp]
theorem quotientFixingSubgroupEquivOfNormal_mk (L : IntermediateField K Ω) [Normal K L]
    (τ : Ω ≃ₐ[K] Ω) :
    quotientFixingSubgroupEquivOfNormal (K := K) (Ω := Ω) L (QuotientGroup.mk τ) =
      AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L τ := by
  rw [quotientFixingSubgroupEquivOfNormal, QuotientGroup.liftEquiv_mk]

/-- The inverse of `quotientFixingSubgroupEquivOfNormal L` maps `AlgEquiv.restrictNormalHom L τ`
back to the coset of `τ`. -/
@[simp]
theorem quotientFixingSubgroupEquivOfNormal_symm_apply_restrictNormalHom
    (L : IntermediateField K Ω) [Normal K L] (τ : Ω ≃ₐ[K] Ω) :
    (quotientFixingSubgroupEquivOfNormal (K := K) (Ω := Ω) L).symm
        (AlgEquiv.restrictNormalHom (F := K) (K₁ := Ω) L τ) =
      QuotientGroup.mk τ := by
  rw [← quotientFixingSubgroupEquivOfNormal_mk, MulEquiv.symm_apply_apply]

end ExtensionAndRestriction

/-! ### Unrestricted fixed field along `algebraicClosure K Ω`, perfection, and witnesses -/

section FixedField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [_root_.IsAlgClosed Ω]

/-- The preimage of the fixed field of `Ω ≃ₐ[K] Ω` along the inclusion `algebraicClosure K Ω → Ω`
equals the relative perfect closure `perfectClosure K (algebraicClosure K Ω)`. -/
theorem comap_fixedField_top_eq_perfectClosure :
    (IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[K] Ω))).comap (algebraicClosure K Ω).val =
      perfectClosure K (algebraicClosure K Ω) := by
  ext y
  change (y : Ω) ∈ IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) ↔
    y ∈ perfectClosure K (algebraicClosure K Ω)
  rw [_root_.IsAlgClosed.fixedField_top_eq_perfectClosure,
    ← map_mem_perfectClosure_iff (algebraicClosure K Ω).val]
  rfl

/-- Under the inclusion `algebraicClosure K Ω → Ω`, the fixed field of `Ω ≃ₐ[K] Ω` equals the
image of `perfectClosure K (algebraicClosure K Ω)`. -/
theorem fixedField_top_eq_map_perfectClosure :
    IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) =
      (perfectClosure K (algebraicClosure K Ω)).map (algebraicClosure K Ω).val := by
  ext x
  rw [_root_.IsAlgClosed.fixedField_top_eq_perfectClosure, IntermediateField.mem_map]
  constructor
  · intro hx
    obtain ⟨n, k, hk⟩ := mem_perfectClosure_iff.mp hx
    have hpow : 0 < (ringExpChar K) ^ n := pow_pos (expChar_pos K (ringExpChar K)) n
    have halg : IsAlgebraic K x :=
      (IsIntegral.of_pow hpow (hk ▸ isIntegral_algebraMap)).isAlgebraic
    refine ⟨⟨x, mem_algebraicClosure_iff.mpr halg⟩, ?_, rfl⟩
    exact (map_mem_perfectClosure_iff (algebraicClosure K Ω).val).mp hx
  · rintro ⟨y, hy, rfl⟩
    exact (map_mem_perfectClosure_iff (algebraicClosure K Ω).val).mpr hy

/-- The fixed field of `Aut(Ω / K)` in an algebraically closed extension `Ω / K` is always a
perfect field. -/
theorem perfectField_fixedField_top :
    PerfectField (IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[K] Ω))) := by
  rw [_root_.IsAlgClosed.fixedField_top_eq_perfectClosure]
  exact inferInstance

/-- **Exact perfection criterion**: the fixed field of `Aut(Ω / K)` in an algebraically closed
extension `Ω / K` equals `⊥` (i.e., `K`) if and only if `K` is a perfect field. -/
theorem fixedField_top_eq_bot_iff_perfectField :
    IntermediateField.fixedField (⊤ : Subgroup (Ω ≃ₐ[K] Ω)) = ⊥ ↔ PerfectField K := by
  rw [_root_.IsAlgClosed.fixedField_top_eq_perfectClosure]
  refine ⟨fun h ↦ perfectField_of_perfectClosure_eq_bot K Ω h, fun _ ↦ ?_⟩
  rw [← _root_.IsAlgClosed.fixedField_top_eq_perfectClosure]
  exact TauCeti.IsAlgClosed.fixedField_top_eq_bot

/-- An intermediate field `L` of an algebraically closed extension `Ω / K` is fixed pointwise by
every `τ : Ω ≃ₐ[K] Ω` if and only if `L ≤ perfectClosure K Ω`. -/
theorem fixingSubgroup_eq_top_iff_le_perfectClosure (L : IntermediateField K Ω) :
    L.fixingSubgroup = ⊤ ↔ L ≤ perfectClosure K Ω := by
  rw [eq_top_iff, ← IntermediateField.le_fixedField_iff_le_fixingSubgroup,
    _root_.IsAlgClosed.fixedField_top_eq_perfectClosure]

/-- An intermediate field `L` of an algebraically closed extension `Ω / K` is fixed pointwise by
every `τ : Ω ≃ₐ[K] Ω` if and only if `L / K` is purely inseparable. -/
theorem fixingSubgroup_eq_top_iff_isPurelyInseparable (L : IntermediateField K Ω) :
    L.fixingSubgroup = ⊤ ↔ IsPurelyInseparable K L := by
  rw [fixingSubgroup_eq_top_iff_le_perfectClosure, le_perfectClosure_iff]

/-- **Explicit imperfect witness in every prime characteristic `p`**: in
`AlgebraicClosure (RatFunc (ZMod p))`, a `p`-th root `α` of `RatFunc.X` is fixed by every
`RatFunc (ZMod p)`-automorphism yet does not lie in the image of `RatFunc (ZMod p)`. -/
theorem exists_fixed_notMem_range_algebraMap_ratFunc_zmod (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (RatFunc (ZMod p)),
      α ^ p = algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p))) RatFunc.X ∧
        (∀ τ : AlgebraicClosure (RatFunc (ZMod p)) ≃ₐ[RatFunc (ZMod p)]
            AlgebraicClosure (RatFunc (ZMod p)), τ α = α) ∧
        α ∉ Set.range (algebraMap (RatFunc (ZMod p)) (AlgebraicClosure (RatFunc (ZMod p)))) := by
  let K := RatFunc (ZMod p)
  let Ω := AlgebraicClosure K
  have hp : p.Prime := Fact.out
  have : ExpChar (ZMod p) p := ExpChar.prime hp
  have : ExpChar K p := inferInstance
  obtain ⟨α, hα⟩ := _root_.IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω RatFunc.X) hp.pos
  refine ⟨α, hα, fun τ ↦ ?_, ?_⟩
  · have hmem : α ∈ perfectClosure K Ω :=
      (mem_perfectClosure_iff_pow_mem p).2 ⟨1, RatFunc.X, by simpa [pow_one] using hα.symm⟩
    exact (_root_.IsAlgClosed.forall_algEquiv_apply_eq_iff_mem_perfectClosure α).mpr hmem τ
  · rintro ⟨g, hg⟩
    have hpow : algebraMap K Ω (g ^ p) = algebraMap K Ω RatFunc.X := by
      rw [map_pow, hg, hα]
    exact TauCeti.ratFunc_pow_ne_X hp.one_lt g ((algebraMap K Ω).injective hpow)

/-- **Concrete characteristic-2 imperfect witness**: over `K = RatFunc (ZMod 2)`, the fixed field
of `AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K` strictly contains `⊥`. -/
theorem fixedField_top_ne_bot_ratFunc_zmod_two :
    IntermediateField.fixedField
        (⊤ : Subgroup (AlgebraicClosure (RatFunc (ZMod 2)) ≃ₐ[RatFunc (ZMod 2)]
          AlgebraicClosure (RatFunc (ZMod 2)))) ≠ ⊥ :=
  _root_.IsAlgClosed.fixedField_top_algebraicClosure_ratFunc_zmod_ne_bot 2

end FixedField

/-! ### Cardinality of `Aut(Ω / K)` and wild discontinuous automorphisms of `ℂ` -/

section Infinitude

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [_root_.IsAlgClosed Ω]

/-- Whenever an algebraically closed extension `Ω / K` is not algebraic, its automorphism group
has cardinality at least `#Ω`. -/
theorem cardinalMk_le_algEquiv_of_not_isAlgebraic (h : ¬ Algebra.IsAlgebraic K Ω) :
    #Ω ≤ #(Ω ≃ₐ[K] Ω) := by
  classical
  -- Step 1: Pick a transcendental element `x : Ω` and inject `A := algebraicClosure K Ω` into `Aᶜ`.
  have hex : ∃ x : Ω, Transcendental K x := by
    by_contra hall
    exact h ⟨fun x ↦ by_contra fun hx ↦ hall ⟨x, hx⟩⟩
  obtain ⟨x, hx⟩ := hex
  have : _root_.IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  let A : Set Ω := (algebraicClosure K Ω : Set Ω)
  have : Infinite A := inferInstanceAs (Infinite (algebraicClosure K Ω))
  let shift : A → (Aᶜ : Set Ω) := fun a ↦
    ⟨x + a.1, fun halg ↦ hx (by
      have hsub : (x + a.1) - a.1 ∈ algebraicClosure K Ω :=
        (algebraicClosure K Ω).sub_mem halg a.2
      simpa [mem_algebraicClosure_iff] using hsub)⟩
  have hshift_inj : Function.Injective shift := fun a b hab ↦
    Subtype.ext (add_left_cancel (congrArg Subtype.val hab))
  -- Step 2: Deduce `#Ω = #(Aᶜ : Set Ω)` by cardinal addition.
  have hA_le_compl : #A ≤ #(Aᶜ : Set Ω) := Cardinal.mk_le_of_injective hshift_inj
  have hΩ_eq_compl : #Ω = #(Aᶜ : Set Ω) := by
    calc
      #Ω = #(A ⊕ (Aᶜ : Set Ω)) := Cardinal.mk_congr (Equiv.Set.sumCompl A).symm
      _ = #A + #(Aᶜ : Set Ω) := by simp only [Cardinal.mk_sum, Cardinal.lift_id]
      _ = max #A #(Aᶜ : Set Ω) := Cardinal.add_eq_max (Cardinal.aleph0_le_mk A)
      _ = #(Aᶜ : Set Ω) := max_eq_right hA_le_compl
  -- Step 3: Choose an automorphism sending `x ↦ y` for each `y ∈ Aᶜ` to inject `Aᶜ` into
  -- `Aut_K(Ω)`.
  choose φ hφ using fun y : (Aᶜ : Set Ω) ↦
    Transcendental.exists_algEquiv_apply_eq (k := K) hx
      (show Transcendental K y.1 from fun halg ↦ y.2 (mem_algebraicClosure_iff.2 halg))
  have hφ_inj : Function.Injective φ := fun y₁ y₂ heq ↦ by
    have hval : y₁.1 = y₂.1 := by rw [← hφ y₁, ← hφ y₂, heq]
    exact Subtype.ext hval
  exact hΩ_eq_compl.le.trans (Cardinal.mk_le_of_injective hφ_inj)

/-- Whenever an algebraically closed extension `Ω / K` is not algebraic (in any characteristic),
the automorphism group `Ω ≃ₐ[K] Ω` is infinite. -/
theorem infinite_algEquiv_of_not_isAlgebraic (h : ¬ Algebra.IsAlgebraic K Ω) :
    Infinite (Ω ≃ₐ[K] Ω) :=
  Cardinal.aleph0_le_mk_iff.1 ((Cardinal.aleph0_le_mk Ω).trans
    (cardinalMk_le_algEquiv_of_not_isAlgebraic h))

end Infinitude

private lemma cardinalMk_le_ringEquiv_of_countable_base {K Ω : Type*} [Field K] [Countable K]
    [Field Ω] [Algebra K Ω] [_root_.IsAlgClosed Ω] (hΩ : ℵ₀ < #Ω) : #Ω ≤ #(Ω ≃+* Ω) := by
  have hnot : ¬ Algebra.IsAlgebraic K Ω := fun halg ↦ by
    have hle : #Ω ≤ ℵ₀ := by simpa using Algebra.IsAlgebraic.lift_cardinalMk_le_max K Ω
    exact hΩ.not_ge hle
  refine (cardinalMk_le_algEquiv_of_not_isAlgebraic hnot).trans ?_
  exact Cardinal.mk_le_of_injective (f := AlgEquiv.toRingEquiv) fun a b hab ↦
    AlgEquiv.ext fun x ↦ RingEquiv.congr_fun hab x

/-- Every uncountable algebraically closed field `Ω` (of arbitrary characteristic) has at least
`#Ω` ring automorphisms. -/
theorem cardinalMk_le_ringEquiv_of_aleph0_lt {Ω : Type*} [Field Ω] [_root_.IsAlgClosed Ω]
    (hΩ : ℵ₀ < #Ω) : #Ω ≤ #(Ω ≃+* Ω) := by
  obtain ⟨p, _⟩ := CharP.exists Ω
  rcases CharP.char_is_prime_or_zero Ω p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    let _ : Algebra (ZMod p) Ω := ZMod.algebra Ω p
    exact cardinalMk_le_ringEquiv_of_countable_base (K := ZMod p) hΩ
  · have : CharZero Ω := CharP.charP_to_charZero Ω
    exact cardinalMk_le_ringEquiv_of_countable_base (K := ℚ) hΩ

/-- Every uncountable algebraically closed field `Ω` has infinitely many ring automorphisms. -/
theorem infinite_ringEquiv_of_aleph0_lt {Ω : Type*} [Field Ω] [_root_.IsAlgClosed Ω]
    (hΩ : ℵ₀ < #Ω) : Infinite (Ω ≃+* Ω) :=
  Cardinal.aleph0_le_mk_iff.1 ((Cardinal.aleph0_le_mk Ω).trans
    (cardinalMk_le_ringEquiv_of_aleph0_lt hΩ))

end IsAlgClosed

namespace Complex

/-- A ring automorphism of `ℂ` is continuous if and only if it is the identity `1` or complex
conjugation `starRingAut`. -/
theorem continuous_ringEquiv_iff (τ : ℂ ≃+* ℂ) :
    Continuous τ ↔ τ = 1 ∨ τ = starRingAut := by
  rw [show Continuous τ ↔ Continuous τ.toRingHom from Iff.rfl,
    _root_.Complex.continuous_ringHom_iff_eq_id_or_conj]
  constructor
  · rintro (h | h)
    · exact Or.inl (RingEquiv.ext fun z ↦ RingHom.congr_fun h z)
    · exact Or.inr (RingEquiv.ext fun z ↦ RingHom.congr_fun h z)
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr rfl

private lemma irreducible_X_sq_sub_two_rat : Irreducible (X ^ 2 - C (2 : ℚ)) := by
  have hdeg : (X ^ 2 - C (2 : ℚ)).natDegree = 2 := by compute_degree!
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg]) fun q hq ↦ ?_
  have hq2 : (q : ℝ) ^ 2 = 2 := by
    have h := congrArg (Rat.cast (K := ℝ)) (sub_eq_zero.mp (by simpa [Polynomial.IsRoot] using hq))
    simpa using h
  have habs : |(q : ℝ)| = Real.sqrt 2 := by rw [← Real.sqrt_sq_eq_abs, hq2]
  have hrat : ¬ Irrational (Real.sqrt 2) := by
    rw [← habs]
    rcases le_or_gt (0 : ℝ) (q : ℝ) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg]; exact fun hirr ↦ hirr ⟨q, rfl⟩
    · rw [abs_of_neg hneg]; exact fun hirr ↦ hirr ⟨-q, by simp⟩
  exact hrat irrational_sqrt_two

/-- There exists a ring automorphism of `ℂ` sending `Real.sqrt 2` to `-Real.sqrt 2`. -/
theorem exists_ringEquiv_sqrt_two_eq_neg :
    ∃ τ : ℂ ≃+* ℂ, τ (Real.sqrt 2 : ℂ) = -(Real.sqrt 2 : ℂ) := by
  have hmon : (X ^ 2 - C (2 : ℚ)).Monic := monic_X_pow_sub_C 2 (by norm_num)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hroot₁ : aeval ((Real.sqrt 2 : ℝ) : ℂ) (X ^ 2 - C (2 : ℚ)) = 0 := by simp [hsq]
  have hroot₂ : aeval (-((Real.sqrt 2 : ℝ) : ℂ)) (X ^ 2 - C (2 : ℚ)) = 0 := by simp [hsq]
  have hmin₁ : minpoly ℚ ((Real.sqrt 2 : ℝ) : ℂ) = X ^ 2 - C (2 : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_sub_two_rat hroot₁ hmon).symm
  have hmin₂ : minpoly ℚ (-((Real.sqrt 2 : ℝ) : ℂ)) = X ^ 2 - C (2 : ℚ) :=
    (minpoly.eq_of_irreducible_of_monic irreducible_X_sq_sub_two_rat hroot₂ hmon).symm
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_iff_minpoly_eq.mpr
    (hmin₁.trans hmin₂.symm)
  exact ⟨τ.toRingEquiv, hτ⟩

/-- **Wild discontinuous automorphism of `ℂ`**: there exists a field automorphism `τ : ℂ ≃+* ℂ`
distinct from both `1` and `starRingAut` that is not continuous. -/
theorem exists_ringEquiv_ne_id_and_ne_conj :
    ∃ τ : ℂ ≃+* ℂ, τ ≠ 1 ∧ τ ≠ starRingAut ∧ ¬ Continuous τ := by
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_sqrt_two_eq_neg
  have hsqrt_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hneg_ne : -((Real.sqrt 2 : ℝ) : ℂ) ≠ ((Real.sqrt 2 : ℝ) : ℂ) := fun heq ↦
    (mul_ne_zero two_ne_zero hsqrt_ne) (by linear_combination -heq)
  have hne1 : τ ≠ 1 := fun h1 ↦ hneg_ne (by rw [h1] at hτ; exact hτ.symm)
  have hneConj : τ ≠ starRingAut := fun hc ↦ hneg_ne (by
    rw [hc] at hτ
    have hfix : starRingAut ((Real.sqrt 2 : ℝ) : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by simp
    exact hτ.symm.trans hfix)
  refine ⟨τ, hne1, hneConj, fun hcont ↦ ?_⟩
  rcases (continuous_ringEquiv_iff τ).mp hcont with h1 | hc
  · exact hne1 h1
  · exact hneConj hc

/-- The ring automorphism group of `ℂ` has cardinality at least `#ℂ` (continuum). -/
theorem cardinalMk_le_ringEquiv : #ℂ ≤ #(ℂ ≃+* ℂ) :=
  IsAlgClosed.cardinalMk_le_ringEquiv_of_aleph0_lt (by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum)

/-- There are infinitely many discontinuous ring automorphisms of `ℂ`. -/
theorem infinite_discontinuous_ringEquiv : {τ : ℂ ≃+* ℂ | ¬ Continuous τ}.Infinite := by
  have : Infinite (ℂ ≃+* ℂ) := IsAlgClosed.infinite_ringEquiv_of_aleph0_lt (by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum)
  have hcont_fin : {τ : ℂ ≃+* ℂ | Continuous τ}.Finite := by
    have heq : {τ : ℂ ≃+* ℂ | Continuous τ} = ({1, starRingAut} : Set (ℂ ≃+* ℂ)) := by
      ext τ; simp [continuous_ringEquiv_iff]
    rw [heq]
    exact Set.toFinite _
  have hsub : Set.univ \ {τ : ℂ ≃+* ℂ | Continuous τ} ⊆ {τ : ℂ ≃+* ℂ | ¬ Continuous τ} :=
    fun _ h ↦ h.2
  exact (Set.infinite_univ.sdiff hcont_fin).mono hsub

end Complex

end PaperLib
