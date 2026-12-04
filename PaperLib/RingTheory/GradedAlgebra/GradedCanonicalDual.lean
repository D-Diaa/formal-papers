/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Polynomial.LefschetzPolynomial
public import PaperLib.RingTheory.Gorenstein.TracePairing
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import TauCeti.RingTheory.IwanagaGorenstein

import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-!
# Graded Freeness, Polynomial Iwanaga–Gorensteinness, and the Graded Canonical Dual

This module establishes the Noether-normalization graded freeness and Gorenstein trace
machinery underlying Stanley's Gorenstein criterion for graded Cohen–Macaulay domains:

1. **Regular finite-dimensional rings and polynomial rings over fields**: any regular ring of
   finite Krull dimension is Iwanaga–Gorenstein (`IsRegularRing.hasInjectiveDimensionLE_self`,
   `IsRegularRing.isIwanagaGorenstein_of_ringKrullDim_le`), hence `MvPolynomial σ k` is
   Iwanaga–Gorenstein for any finite variable type `σ` and field `k`
   (`MvPolynomial.isIwanagaGorenstein_of_field`).
2. **Weighted polynomial Hilbert series**: for positive weights `w : σ → ℕ`, the graded
   pieces of `MvPolynomial.weightedHomogeneousSubmodule k w` are finite-dimensional over `k`,
   the irrelevant ideal equals `(Xᵢ)` (`GradedAlgebra.moduleFinite_weightedHomogeneousSubmodule`,
   `GradedAlgebra.irrelevant_weightedHomogeneousSubmodule_eq_span_X`), and for `σ = Fin r`
   the Hilbert series satisfies
   `hilbertSeries k (MvPolynomial.weightedHomogeneousSubmodule k w) * ∏ i, (1 - X ^ w i) = 1`
   (`GradedAlgebra.hilbertSeries_weightedMvPolynomial_mul`).
3. **Graded freeness via Hilbert series**: if `S → A` is a degree-preserving `k`-algebra map
   with Artinian fiber `B = A ⧸ S₊ A` of Hilbert polynomial `hB` satisfying `H_A = hB · H_S`,
   then any lifted homogeneous `k`-basis of `B` is a homogeneous `S`-basis of `A`
   (`GradedAlgebra.exists_gradedLinearEquiv_of_hilbertSeries_eq`).
4. **Existence of a Gorenstein trace for palindromic graded extensions of domains**: when `S` and
   `A` are integral domains satisfying the graded freeness hypotheses and `hB` is palindromic at
   `N = hB.natDegree`, the minimal-degree `S`-linear dual component is nonzero and any nonzero
   minimal-degree functional is a Gorenstein trace `A →ₗ[S] S`, yielding
   `TauCeti.IsIwanagaGorenstein A` when `S` is Iwanaga–Gorenstein
   (`GradedAlgebra.exists_isGorensteinTrace_of_hilbertSeries_eq_of_isPalindromic`,
   `GradedAlgebra.isIwanagaGorenstein_of_hilbertSeries_eq_of_isPalindromic`).

## Main declarations

- `IsRegularRing.hasInjectiveDimensionLE_self`
- `IsRegularRing.isIwanagaGorenstein_of_ringKrullDim_le`
- `MvPolynomial.isIwanagaGorenstein_of_field`
- `GradedAlgebra.moduleFinite_weightedHomogeneousSubmodule`
- `GradedAlgebra.irrelevant_weightedHomogeneousSubmodule_eq_span_X`
- `GradedAlgebra.hilbertSeries_weightedMvPolynomial_mul`
- `GradedAlgebra.zPiece`
- `GradedAlgebra.exists_gradedLinearEquiv_of_hilbertSeries_eq`
- `GradedAlgebra.exists_isGorensteinTrace_of_hilbertSeries_eq_of_isPalindromic`
- `GradedAlgebra.isIwanagaGorenstein_of_hilbertSeries_eq_of_isPalindromic`
-/

public section

universe u v w

/-! ### 1. Finite-dimensional regular rings and polynomial rings over fields -/

namespace IsRegularRing

open CategoryTheory Abelian

/-- Every regular ring `R` of Krull dimension at most `n : ℕ` has left self-injective dimension
at most `n`. -/
theorem hasInjectiveDimensionLE_self {R : Type u} [CommRing R] [IsRegularRing R] {n : ℕ}
    (hn : ringKrullDim R ≤ n) :
    HasInjectiveDimensionLE (ModuleCat.of R R) n := by
  refine HasInjectiveDimensionLT.mk fun i hi Y e ↦ ?_
  have : HasProjectiveDimensionLE Y n := TauCeti.IsRegularRing.hasProjectiveDimensionLE hn Y
  exact e.eq_zero_of_hasProjectiveDimensionLT (n + 1) hi

/-- Every regular ring `R` of Krull dimension at most `n : ℕ` is Iwanaga–Gorenstein. -/
theorem isIwanagaGorenstein_of_ringKrullDim_le {R : Type u} [CommRing R] [IsRegularRing R]
    {n : ℕ} (hn : ringKrullDim R ≤ n) :
    TauCeti.IsIwanagaGorenstein R :=
  TauCeti.isIwanagaGorenstein_commRing_iff.mpr
    ⟨inferInstance, n, hasInjectiveDimensionLE_self hn⟩

end IsRegularRing

namespace MvPolynomial

/-- Every multivariate polynomial ring `MvPolynomial σ k` in finitely many variables over a field
`k` is Iwanaga–Gorenstein. -/
theorem isIwanagaGorenstein_of_field (σ : Type*) [Finite σ] (k : Type u) [Field k] :
    TauCeti.IsIwanagaGorenstein (MvPolynomial σ k) := by
  have : IsRegularRing k := isRegularRing_iff.mpr fun p hp ↦ by
    have hp0 : p = ⊥ := (Ideal.eq_bot_or_top p).resolve_right hp.ne_top
    have hField : IsField (Localization.AtPrime p) := by
      rw [IsLocalRing.isField_iff_maximalIdeal_eq,
        ← Localization.AtPrime.map_eq_maximalIdeal]
      exact le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by
        rw [hp0, Ideal.mem_bot] at hx; simp [hx])
    let _ : Field (Localization.AtPrime p) := hField.toField
    infer_instance
  have : IsRegularRing (MvPolynomial σ k) := MvPolynomial.isRegularRing_of_isRegularRing k
  have hdim : ringKrullDim (MvPolynomial σ k) ≤ (Nat.card σ : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add]
  exact IsRegularRing.isIwanagaGorenstein_of_ringKrullDim_le hdim

end MvPolynomial

namespace GradedAlgebra

open DirectSum HomogeneousIdeal

/-! ### 2. Weighted polynomial algebras and Hilbert series -/

section WeightedMvPolynomial

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Over a field `k`, every weighted homogeneous component of `MvPolynomial σ k` with finite
variable type `σ` and positive weights `∀ i, 1 ≤ w i` is finite-dimensional over `k`. -/
theorem moduleFinite_weightedHomogeneousSubmodule {σ : Type*} [Finite σ] (k : Type u) [Field k]
    {w : σ → ℕ} (hw : ∀ i, 1 ≤ w i) (n : ℕ) :
    Module.Finite k (MvPolynomial.weightedHomogeneousSubmodule k w n) := by
  classical
  let _ := Fintype.ofFinite σ
  let S : Set (σ →₀ ℕ) := {d : σ →₀ ℕ | Finsupp.weight w d = n}
  have hS_fin : S.Finite := by
    have hbox : (Set.pi Set.univ fun _ : σ ↦ Set.Iic n).Finite :=
      Set.Finite.pi fun _ ↦ Set.finite_le_nat n
    refine (hbox.preimage (DFunLike.coe_injective.injOn)).subset fun d hd i _ ↦ ?_
    change d i ≤ n
    have hsum : Finsupp.weight w d = ∑ j : σ, d j * w j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
    have hterm : d i * w i ≤ ∑ j : σ, d j * w j :=
      Finset.single_le_sum (f := fun j ↦ d j * w j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h1 : d i ≤ d i * w i := Nat.le_mul_of_pos_right (d i) (hw i)
    have hwt : Finsupp.weight w d = n := hd
    omega
  let f : MvPolynomial.weightedHomogeneousSubmodule k w n →ₗ[k] (S → k) :=
    { toFun := fun p d ↦ (p : MvPolynomial σ k).coeff d.1
      map_add' := fun p q ↦ by ext d; simp
      map_smul' := fun c p ↦ by ext d; simp }
  have hinj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext; ext d
    by_cases hd : Finsupp.weight w d = n
    · exact congr_fun hpq ⟨d, hd⟩
    · have hp0 : (p : MvPolynomial σ k).coeff d = 0 := by
        by_contra hne
        exact hd ((MvPolynomial.mem_weightedHomogeneousSubmodule k w n p).mp p.2 hne)
      have hq0 : (q : MvPolynomial σ k).coeff d = 0 := by
        by_contra hne
        exact hd ((MvPolynomial.mem_weightedHomogeneousSubmodule k w n q).mp q.2 hne)
      exact hp0.trans hq0.symm
  let _ : Finite S := hS_fin.to_subtype
  exact Module.Finite.of_injective f hinj

/-- For positive integer weights `w : σ → ℕ`, the irrelevant ideal of the weighted polynomial
algebra `MvPolynomial.weightedHomogeneousSubmodule k w` equals the ideal generated by all variables
`MvPolynomial.X i`. -/
theorem irrelevant_weightedHomogeneousSubmodule_eq_span_X {σ : Type*} (k : Type u) [CommSemiring k]
    {w : σ → ℕ} (hw : ∀ i, 1 ≤ w i) :
    (irrelevant (MvPolynomial.weightedHomogeneousSubmodule k w)).toIdeal =
      Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ k)) := by
  classical
  let 𝒮 := MvPolynomial.weightedHomogeneousSubmodule k w
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro p hp
    have hp0 : p.coeff 0 = 0 := by
      have hcomp := (mem_irrelevant_iff 𝒮 p).mp hp
      have h0 : MvPolynomial.weightedHomogeneousComponent w 0 p = 0 := by
        rw [GradedRing.proj_apply] at hcomp
        exact (MvPolynomial.weightedDecomposition.decompose'_apply k w p 0).symm.trans hcomp
      have hc := congr_arg (fun q : MvPolynomial σ k ↦ q.coeff 0) h0
      rw [MvPolynomial.coeff_weightedHomogeneousComponent,
        ite_eq_left (by simp [Finsupp.weight_apply]), AddMonoidAlgebra.coeff_zero] at hc
      exact hc
    rw [p.as_sum]
    refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hd_ne : d ≠ 0 := fun h0 ↦ (MvPolynomial.mem_support_iff.mp hd) (h0 ▸ hp0)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd_ne
    have hle : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
    have hfac : MvPolynomial.monomial d (p.coeff d) =
        MvPolynomial.X i * MvPolynomial.monomial (d - Finsupp.single i 1) (p.coeff d) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_tsub_cancel_of_le hle]
    rw [hfac]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact mem_irrelevant_of_mem 𝒮 (hw i)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule k w (w i) _).mpr
        (MvPolynomial.isWeightedHomogeneous_X k w i))

/-- For positive weights `w : Fin r → ℕ`, the Hilbert series of `MvPolynomial (Fin r) k` graded
by `w` satisfies `hilbertSeries k 𝒮 * ∏ i : Fin r, (1 - PowerSeries.X ^ w i) = 1`. -/
theorem hilbertSeries_weightedMvPolynomial_mul {r : ℕ} (k : Type u) [Field k]
    (w : Fin r → ℕ) (hw : ∀ i, 1 ≤ w i) :
    let := MvPolynomial.weightedGradedAlgebra k w
    hilbertSeries k (MvPolynomial.weightedHomogeneousSubmodule k w) *
      ∏ i : Fin r, (1 - PowerSeries.X ^ w i) = 1 := by
  classical
  let 𝒮 := MvPolynomial.weightedHomogeneousSubmodule k w
  have _ : ∀ n, Module.Finite k (𝒮 n) := moduleFinite_weightedHomogeneousSubmodule k hw
  let fs : List (MvPolynomial (Fin r) k × ℕ) :=
    (List.finRange r).map fun i ↦ (MvPolynomial.X i, w i)
  have hfs_hom : ∀ p ∈ fs, p.1 ∈ 𝒮 p.2 := fun p hp ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
    exact (MvPolynomial.mem_weightedHomogeneousSubmodule k w (w i) _).mpr
      (MvPolynomial.isWeightedHomogeneous_X k w i)
  have hfs_fst : fs.map Prod.fst = (List.finRange r).map MvPolynomial.X := by
    simp [fs, List.map_map, Function.comp_def]
  have hfs_reg :
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin r) k) (fs.map Prod.fst) := by
    rw [hfs_fst]
    exact MvPolynomial.isWeaklyRegular_map_X (List.finRange r) (List.nodup_finRange r)
  have hI_eq : Ideal.ofList (fs.map Prod.fst) = (irrelevant 𝒮).toIdeal := by
    rw [irrelevant_weightedHomogeneousSubmodule_eq_span_X k hw, hfs_fst, Ideal.ofList]
    congr 1; ext p
    simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_finRange, true_and, Set.mem_range]
  have hmk := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) 𝒮 fs
    hfs_hom hfs_reg
  have hprod : (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      ∏ i : Fin r, (1 - PowerSeries.X ^ w i) := by
    simp only [fs, List.map_map, Function.comp_def]
    rw [← List.prod_toFinset (fun i : Fin r ↦ (1 - PowerSeries.X ^ w i : PowerSeries ℤ))
      (List.nodup_finRange r), List.toFinset_finRange]
  have hconn0 : ∀ x ∈ 𝒮 0, x ∈ (⊥ : Subalgebra k (MvPolynomial (Fin r) k)) := fun x hx ↦ by
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hx
    refine Algebra.mem_bot.mpr ⟨x.coeff 0, ?_⟩
    ext d
    by_cases hd : d = 0
    · subst hd; simp [MvPolynomial.algebraMap_eq]
    · have hx0 : x.coeff d = 0 := by
        by_contra hne
        have hwt := hx hne
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hd
        have hsum : Finsupp.weight w d = ∑ j : Fin r, d j * w j := by
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]; rfl
        have hterm : d i * w i ≤ ∑ j : Fin r, d j * w j := Finset.single_le_sum
          (f := fun j ↦ d j * w j) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have h1 := hw i
        have hmul : 1 ≤ d i * w i := Left.one_le_mul (Nat.pos_of_ne_zero hi) h1
        omega
      rw [hx0, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, ite_eq_right (Ne.symm hd)]
  have hfin0 :
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒮 (irrelevant 𝒮).toIdeal 0) = 1 := by
    let I := (irrelevant 𝒮).toIdeal
    have _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒮 I (irrelevant 𝒮).isHomogeneous
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒮 I
    have hIrr_max : I.IsMaximal := TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒮 hconn0
    have hNontriv : Nontrivial (MvPolynomial (Fin r) k ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr hIrr_max.ne_top
    let f : k →ₗ[k] ℬ 0 :=
      { toFun := fun c ↦ ⟨algebraMap k _ c, by
          simpa [Algebra.smul_def] using (ℬ 0).smul_mem c SetLike.GradedOne.one_mem⟩
        map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
        map_smul' := fun c a ↦ Subtype.ext (by simp [Algebra.smul_def]) }
    have hbij : Function.Bijective f := by
      refine ⟨fun a b hab ↦ (algebraMap k _).injective (congr_arg Subtype.val hab),
        fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒮 I).mp hy
      obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn0 x hx)
      refine ⟨c, Subtype.ext ?_⟩
      change algebraMap k (MvPolynomial (Fin r) k ⧸ I) c = Ideal.Quotient.mk I x
      rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin r) k) _, hc]
      rfl
    rw [← (LinearEquiv.ofBijective f hbij).finrank_eq, Module.finrank_self]
  have hfin_succ (n : ℕ) :
      Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece 𝒮 (irrelevant 𝒮).toIdeal (n + 1)) = 0 := by
    rw [Submodule.finrank_eq_zero, TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]
    intro x hx
    exact mem_irrelevant_of_mem 𝒮 (Nat.succ_pos n) hx
  have hcoeff (n : ℕ) :
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒮
        (Ideal.ofList (fs.map Prod.fst)) n) = if n = 0 then 1 else 0 := by
    rw [hI_eq]
    cases n with
    | zero => exact hfin0
    | succ n => exact hfin_succ n
  have hLHS : PowerSeries.mk (fun n ↦
      (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒮
        (Ideal.ofList (fs.map Prod.fst)) n) : ℤ)) = 1 := by
    ext n
    rw [PowerSeries.coeff_mk, hcoeff n]
    cases n <;> simp
  rw [hLHS, hprod] at hmk
  change 1 = hilbertSeries k 𝒮 * ∏ i : Fin r, (1 - PowerSeries.X ^ w i) at hmk
  exact hmk.symm

end WeightedMvPolynomial

/-! ### 3. Integer-indexed grading extension and graded Nakayama freeness -/

section GradedCanonicalDual

section ZPiece

variable {k S : Type*} [CommSemiring k] [Ring S] [Algebra k S] (𝒮 : ℕ → Submodule k S)

/-- Extend an `ℕ`-graded family `𝒮 : ℕ → Submodule k S` to `ℤ` by setting negative degrees to
`⊥`. -/
@[expose] def zPiece (m : ℤ) : Submodule k S :=
  if _hm : 0 ≤ m then 𝒮 m.toNat else ⊥

/-- Definitional unfolding of `GradedAlgebra.zPiece`. -/
theorem zPiece_def (m : ℤ) : zPiece 𝒮 m = if _hm : 0 ≤ m then 𝒮 m.toNat else ⊥ := rfl

/-- On natural numbers `(n : ℤ)`, `zPiece 𝒮 (n : ℤ)` reduces to `𝒮 n`. -/
@[simp]
theorem zPiece_ofNat (n : ℕ) : zPiece 𝒮 (n : ℤ) = 𝒮 n := by
  simp [zPiece]

/-- For strictly negative integers `m < 0`, `zPiece 𝒮 m = ⊥`. -/
@[simp]
theorem zPiece_neg {m : ℤ} (hm : m < 0) : zPiece 𝒮 m = ⊥ := by
  rw [zPiece_def]; simp only [not_le.mpr hm, ↓reduceDIte]

/-- Multiplication in a graded algebra respects `zPiece`. -/
theorem mul_mem_zPiece [GradedAlgebra 𝒮] {a b : ℤ} {x y : S}
    (hx : x ∈ zPiece 𝒮 a) (hy : y ∈ zPiece 𝒮 b) :
    x * y ∈ zPiece 𝒮 (a + b) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hab : 0 ≤ a + b := add_nonneg ha hb
      rw [zPiece_def] at hx hy ⊢
      simp only [ha, ↓reduceDIte] at hx
      simp only [hb, ↓reduceDIte] at hy
      simp only [hab, ↓reduceDIte, show (a + b).toNat = a.toNat + b.toNat by omega]
      exact SetLike.mul_mem_graded hx hy
    · rw [zPiece_neg 𝒮 (not_le.mp hb), Submodule.mem_bot] at hy
      simp [hy]
  · rw [zPiece_neg 𝒮 (not_le.mp ha), Submodule.mem_bot] at hx
    simp [hx]

/-- Every `zPiece 𝒮 m` is finite over `k` whenever all `𝒮 n` are finite over `k`. -/
theorem moduleFinite_zPiece [∀ n, Module.Finite k (𝒮 n)] (m : ℤ) :
    Module.Finite k (zPiece 𝒮 m) := by
  by_cases hm : 0 ≤ m
  · rw [zPiece_def, dite_eq_left hm]; infer_instance
  · rw [zPiece_neg 𝒮 (not_le.mp hm)]; infer_instance

end ZPiece

private theorem span_eq_top_of_graded_fiber_span
    {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S]
    (ℛ : ℕ → Submodule k R) (𝒮 : ℕ → Submodule k S)
    [GradedAlgebra ℛ] [GradedAlgebra 𝒮]
    (hgr : ∀ n, ∀ r ∈ ℛ n, algebraMap R S r ∈ 𝒮 n)
    {ι : Type*} (d : ι → ℕ) (u : ι → S) (hu : ∀ i, u i ∈ 𝒮 (d i))
    (hspan : ∀ n, ∀ y ∈ 𝒮 n,
      Ideal.Quotient.mk ((irrelevant ℛ).toIdeal.map (algebraMap R S)) y ∈
        Submodule.span k (Set.range fun i : {i : ι // d i = n} ↦
          Ideal.Quotient.mk ((irrelevant ℛ).toIdeal.map (algebraMap R S)) (u i.1))) :
    Submodule.span R (Set.range u) = ⊤ := by
  classical
  set N : Submodule R S := Submodule.span R (Set.range u)
  set mR : Ideal R := (irrelevant ℛ).toIdeal
  have hpiece : ∀ n, ∀ y ∈ 𝒮 n, y ∈ N := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan n y hy)
      set z : S := ∑ i ∈ c.support, c i • u i.1
      have hzN : z ∈ N := Submodule.sum_mem _ fun i _ ↦ by
        rw [← algebraMap_smul R (c i) (u i.1)]
        exact N.smul_mem _ (Submodule.subset_span ⟨i.1, rfl⟩)
      have hz_deg : z ∈ 𝒮 n := Submodule.sum_mem _ fun ⟨i₀, hi₀⟩ _ ↦
        (𝒮 n).smul_mem (c ⟨i₀, hi₀⟩) (by simpa [hi₀] using hu i₀)
      have hsub_mem : y - z ∈ mR.map (algebraMap R S) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hc, Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Ideal.Quotient.mkₐ_eq_mk k _, map_smul]
      obtain ⟨m, a, g, hga⟩ := Submodule.mem_span_set'.mp hsub_mem
      have hproj : y - z = (decompose 𝒮 (∑ idx, a idx • (g idx : S)) n : S) := by
        rw [hga]; exact (decompose_of_mem_same 𝒮 (sub_mem hy hz_deg)).symm
      have hsubN : y - z ∈ N := by
        rw [hproj, decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
        refine N.sum_mem fun idx _ ↦ ?_
        obtain ⟨r, hr_mR, hrg⟩ := (g idx).2
        rw [smul_eq_mul, ← hrg, ← DirectSum.sum_support_decompose ℛ r, map_sum,
          Finset.mul_sum, decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
        refine N.sum_mem fun j hj ↦ ?_
        have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ DFinsupp.mem_support_iff.mp hj
          (hj0 ▸ Subtype.ext ((mem_irrelevant_iff ℛ r).mp hr_mR))
        rw [mul_comm (a idx), coe_decompose_mul_of_left_mem 𝒮 n (hgr j _ (decompose ℛ r j).2)]
        split_ifs with hjn
        · rw [← Algebra.smul_def]
          exact N.smul_mem (decompose ℛ r j : R)
            (ih (n - j) (by omega) _ (decompose 𝒮 (a idx) (n - j)).2)
        · exact N.zero_mem
      simpa [sub_add_cancel] using N.add_mem hsubN hzN
  refine _root_.eq_top_iff.mpr fun s _ ↦ ?_
  rw [← sum_support_decompose 𝒮 s]
  exact N.sum_mem fun n _ ↦ hpiece n _ (decompose 𝒮 s n).2

private lemma exists_gradedLinearEquiv_aux
    {k : Type u} {S : Type w} {A : Type v} [Field k] [CommRing S] [CommRing A]
    [Algebra k S] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
    (𝒮 : ℕ → Submodule k S) (𝒜 : ℕ → Submodule k A)
    [GradedAlgebra 𝒮] [GradedAlgebra 𝒜]
    (hgr : ∀ n, ∀ s ∈ 𝒮 n, algebraMap S A s ∈ 𝒜 n)
    [∀ n, Module.Finite k (𝒮 n)] [∀ n, Module.Finite k (𝒜 n)]
    {hB : Polynomial ℤ}
    (hhB : hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜
      ((irrelevant 𝒮).toIdeal.map (algebraMap S A))) = (hB : PowerSeries ℤ))
    (hh : hilbertSeries k 𝒜 = (hB : PowerSeries ℤ) * hilbertSeries k 𝒮) :
    ∃ (u : (Σ q : Fin (hB.natDegree + 1), Fin (Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece 𝒜
          ((irrelevant 𝒮).toIdeal.map (algebraMap S A)) q.1))) → A)
      (Φ : ((Σ q : Fin (hB.natDegree + 1), Fin (Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece 𝒜
          ((irrelevant 𝒮).toIdeal.map (algebraMap S A)) q.1))) → S) ≃ₗ[S] A),
      (∀ i, u i ∈ 𝒜 i.1.1 ∧ Φ (Pi.single i 1) = u i) ∧
      (∀ n (a : A), a ∈ 𝒜 n → ∀ i, Φ.symm a i ∈ zPiece 𝒮 ((n : ℤ) - i.1.1)) ∧
      (∀ n, Module.finrank k (𝒜 n) =
        ∑ q ∈ Finset.range (hB.natDegree + 1),
          Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜
            ((irrelevant 𝒮).toIdeal.map (algebraMap S A)) q) *
          Module.finrank k (zPiece 𝒮 ((n : ℤ) - q))) := by
  classical
  let mSA : Ideal A := (irrelevant 𝒮).toIdeal.map (algebraMap S A)
  let ℬ : ℕ → Submodule k (A ⧸ mSA) := TauCeti.GradedAlgebra.quotientPiece 𝒜 mSA
  let N : ℕ := hB.natDegree
  let ι := Σ q : Fin (N + 1), Fin (Module.finrank k (ℬ q.1))
  let d : ι → ℕ := fun i ↦ i.1.1
  have hhB' : hilbertSeries k ℬ = (hB : PowerSeries ℤ) := hhB
  have hB_fin (q : ℕ) : Module.Finite k (ℬ q) :=
    TauCeti.GradedAlgebra.finite_quotientPiece 𝒜 mSA q
  have hcoeffB (q : ℕ) : hB.coeff q = (Module.finrank k (ℬ q) : ℤ) := by
    simpa [coeff_hilbertSeries] using (congr_arg (PowerSeries.coeff q) hhB').symm
  have hvan (q : ℕ) (hq : N < q) : ℬ q = ⊥ := by
    have h0 : hB.coeff q = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hq
    rw [hcoeffB q] at h0
    exact Submodule.finrank_eq_zero.mp (by exact_mod_cast h0)
  let b : ∀ q : Fin (N + 1), Module.Basis (Fin (Module.finrank k (ℬ q.1))) k (ℬ q.1) :=
    fun q ↦ Module.finBasis k (ℬ q.1)
  choose u hu_mem hu_mk using fun i : ι ↦
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 mSA).mp (b i.1 i.2).2
  let Φ_lin : (ι → S) →ₗ[S] A :=
    { toFun := fun g ↦ ∑ i : ι, g i • u i
      map_add' := fun g₁ g₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun s g ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.smul_sum, mul_smul] }
  have hΦ_apply (g : ι → S) : Φ_lin g = ∑ i : ι, algebraMap S A (g i) * u i := by
    simp [Φ_lin, Algebra.smul_def]
  have hΦ_single (i : ι) : Φ_lin (Pi.single i 1) = u i := by
    rw [hΦ_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hΦ_surj : Function.Surjective Φ_lin := by
    rw [← LinearMap.range_eq_top]
    have hrange : LinearMap.range Φ_lin = Submodule.span S (Set.range u) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rintro _ ⟨g, rfl⟩
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ (g i) (Submodule.subset_span ⟨i, rfl⟩)
      · rintro _ ⟨i, rfl⟩
        exact ⟨Pi.single i 1, hΦ_single i⟩
    rw [hrange]
    refine span_eq_top_of_graded_fiber_span 𝒮 𝒜 hgr d u hu_mem fun n y hy ↦ ?_
    by_cases hn : n < N + 1
    · have hyB : Ideal.Quotient.mk mSA y ∈ ℬ n :=
        TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 mSA hy
      have hval : ∑ j : Fin (Module.finrank k (ℬ n)),
          ((b ⟨n, hn⟩).repr ⟨Ideal.Quotient.mk mSA y, hyB⟩ j) • (b ⟨n, hn⟩ j : A ⧸ mSA) =
          Ideal.Quotient.mk mSA y := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congr_arg Subtype.val ((b ⟨n, hn⟩).sum_repr ⟨Ideal.Quotient.mk mSA y, hyB⟩)
      rw [← hval]
      refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨⟨⟨n, hn⟩, j⟩, rfl⟩, hu_mk ⟨⟨n, hn⟩, j⟩⟩
    · have hy0 : Ideal.Quotient.mk mSA y = 0 := by
        have hbot := hvan n (by omega)
        have hyB : Ideal.Quotient.mk mSA y ∈ ℬ n :=
          TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 mSA hy
        rwa [hbot, Submodule.mem_bot] at hyB
      rw [hy0]; exact Submodule.zero_mem _
  have hmap_dec (s : S) (m : ℕ) :
      (decompose 𝒜 (algebraMap S A s) m : A) = algebraMap S A (decompose 𝒮 s m : S) := by
    induction s using DirectSum.Decomposition.inductionOn 𝒮 with
    | zero => simp
    | add x y hx hy => simp [map_add, decompose_add, hx, hy]
    | @homogeneous i x =>
      by_cases him : i = m
      · subst him
        rw [decompose_of_mem_same 𝒮 x.2, decompose_of_mem_same 𝒜 (hgr i x.1 x.2)]
      · rw [decompose_of_mem_ne 𝒮 x.2 him, decompose_of_mem_ne 𝒜 (hgr i x.1 x.2) him, map_zero]
  have hfin_eq (n : ℕ) : Module.finrank k (𝒜 n) =
      ∑ q ∈ Finset.range (N + 1),
        Module.finrank k (ℬ q) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) := by
    have hc := congr_arg (PowerSeries.coeff n) hh
    rw [coeff_hilbertSeries, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p m ↦ (hB : PowerSeries ℤ).coeff p * (hilbertSeries k 𝒮).coeff m)] at hc
    simp only [Polynomial.coeff_coe, coeff_hilbertSeries, hcoeffB] at hc
    have hsum1 :
        (∑ q ∈ Finset.range (n + 1),
          (Module.finrank k (ℬ q) : ℤ) * (Module.finrank k (𝒮 (n - q)) : ℤ)) =
        ∑ q ∈ Finset.range (max n N + 1),
          (Module.finrank k (ℬ q) : ℤ) * (Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) : ℤ) := by
      have hcongr :
          (∑ q ∈ Finset.range (n + 1),
            (Module.finrank k (ℬ q) : ℤ) * (Module.finrank k (𝒮 (n - q)) : ℤ)) =
          ∑ q ∈ Finset.range (n + 1),
            (Module.finrank k (ℬ q) : ℤ) * (Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) : ℤ) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [show (n : ℤ) - q = ((n - q : ℕ) : ℤ) by omega, zPiece_ofNat]
      rw [hcongr]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hnmem ↦ ?_
      have hgt : n < q := by simp only [Finset.mem_range, not_lt] at hnmem; omega
      rw [zPiece_neg 𝒮 (by omega : (n : ℤ) - q < 0)]
      simp
    have hsum2 :
        (∑ q ∈ Finset.range (N + 1),
          (Module.finrank k (ℬ q) : ℤ) * (Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) : ℤ)) =
        ∑ q ∈ Finset.range (max n N + 1),
          (Module.finrank k (ℬ q) : ℤ) * (Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) : ℤ) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hnmem ↦ ?_
      have hgt : N < q := by simp only [Finset.mem_range, not_lt] at hnmem; omega
      simp [hvan q hgt]
    rw [hsum1, ← hsum2] at hc
    exact_mod_cast hc
  let Φₙ (n : ℕ) : ((i : ι) → zPiece 𝒮 ((n : ℤ) - d i)) →ₗ[k] 𝒜 n :=
    { toFun := fun g ↦ ⟨∑ i : ι, algebraMap S A (g i : S) * u i,
        Submodule.sum_mem _ fun i _ ↦ by
          by_cases hdi : d i ≤ n
          · have heq : zPiece 𝒮 ((n : ℤ) - d i) = 𝒮 (n - d i) := by
              rw [show (n : ℤ) - d i = ((n - d i : ℕ) : ℤ) by omega, zPiece_ofNat]
            have hmem : (g i : S) ∈ 𝒮 (n - d i) :=
              (SetLike.ext_iff.mp heq (g i : S)).mp (g i).2
            have hmul := SetLike.mul_mem_graded (hgr (n - d i) _ hmem) (hu_mem i)
            rwa [Nat.sub_add_cancel hdi] at hmul
          · have heq : zPiece 𝒮 ((n : ℤ) - d i) = ⊥ :=
              zPiece_neg 𝒮 (by omega : (n : ℤ) - d i < 0)
            have h0 : (g i : S) = 0 :=
              (Submodule.mem_bot k).mp ((SetLike.ext_iff.mp heq (g i : S)).mp (g i).2)
            simp [h0]⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (by
        simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib])
      map_smul' := fun c g ↦ Subtype.ext (by
        simp only [Pi.smul_apply, SetLike.val_smul, RingHom.id_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply k S A, map_mul, mul_assoc, ← Finset.mul_sum]) }
  let projVec (n : ℕ) (f : ι → S) : (i : ι) → zPiece 𝒮 ((n : ℤ) - d i) := fun i ↦
    if hdi : d i ≤ n then
      ⟨(decompose 𝒮 (f i) (n - d i) : S), by
        rw [show (n : ℤ) - d i = ((n - d i : ℕ) : ℤ) by omega, zPiece_ofNat]
        exact (decompose 𝒮 (f i) (n - d i)).2⟩
    else 0
  have hΦₙ_projVec (n : ℕ) (f : ι → S) :
      (Φₙ n (projVec n f) : A) = (decompose 𝒜 (Φ_lin f) n : A) := by
    rw [hΦ_apply, decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [coe_decompose_mul_of_right_mem 𝒜 n (hu_mem i)]
    by_cases hdi : i.1.1 ≤ n
    · simp [projVec, d, hdi, hmap_dec]
    · simp [projVec, d, hdi]
  have hΦₙ_surj (n : ℕ) : Function.Surjective (Φₙ n) := by
    rintro ⟨y, hy⟩
    obtain ⟨f, hf⟩ := hΦ_surj y
    refine ⟨projVec n f, Subtype.ext ?_⟩
    rw [hΦₙ_projVec n f, hf, decompose_of_mem_same 𝒜 hy]
  have hΦₙ_bij (n : ℕ) : Function.Bijective (Φₙ n) := by
    have _ (i : ι) : Module.Finite k (zPiece 𝒮 ((n : ℤ) - d i)) := moduleFinite_zPiece 𝒮 _
    have hfin_dom : Module.finrank k ((i : ι) → zPiece 𝒮 ((n : ℤ) - d i)) =
        Module.finrank k (𝒜 n) := by
      rw [Module.finrank_pi_fintype]
      calc ∑ i : ι, Module.finrank k (zPiece 𝒮 ((n : ℤ) - d i))
          = ∑ q : Fin (N + 1), ∑ _ : Fin (Module.finrank k (ℬ q.1)),
              Module.finrank k (zPiece 𝒮 ((n : ℤ) - q.1)) := Fintype.sum_sigma _
        _ = ∑ q : Fin (N + 1),
              Module.finrank k (ℬ q.1) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - q.1)) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ = ∑ q ∈ Finset.range (N + 1),
              Module.finrank k (ℬ q) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) :=
            Fin.sum_univ_eq_sum_range
              (fun q ↦ Module.finrank k (ℬ q) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - q))) (N + 1)
        _ = Module.finrank k (𝒜 n) := (hfin_eq n).symm
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dom).mpr (hΦₙ_surj n),
      hΦₙ_surj n⟩
  have hΦ_inj : Function.Injective Φ_lin := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext i₀
    rw [Pi.zero_apply]
    have hdec : decompose 𝒮 (f i₀) = 0 := by
      ext m : 1
      let n : ℕ := m + d i₀
      have h0 : Φₙ n (projVec n f) = 0 := Subtype.ext (by simp [hΦₙ_projVec n f, hf])
      have hp0 := (hΦₙ_bij n).1 (h0.trans (map_zero (Φₙ n)).symm)
      have hpi₀ := congr_arg (fun g : (i : ι) → zPiece 𝒮 ((n : ℤ) - d i) ↦ (g i₀ : S)) hp0
      have hle : d i₀ ≤ n := Nat.le_add_left (d i₀) m
      simp only [projVec, hle, ↓reduceDIte, Pi.zero_apply, ZeroMemClass.coe_zero] at hpi₀
      rw [Nat.add_sub_cancel] at hpi₀
      exact Subtype.ext hpi₀
    simpa using congr_arg (decompose 𝒮).symm hdec
  let Φ : (ι → S) ≃ₗ[S] A := LinearEquiv.ofBijective Φ_lin ⟨hΦ_inj, hΦ_surj⟩
  refine ⟨u, Φ, fun i ↦ ⟨hu_mem i, hΦ_single i⟩, fun n a ha i ↦ ?_, hfin_eq⟩
  obtain ⟨g, hg⟩ := (hΦₙ_bij n).2 ⟨a, ha⟩
  have hΦg : Φ (fun j ↦ (g j : S)) = a := by
    change Φ_lin (fun j ↦ (g j : S)) = a
    rw [hΦ_apply]
    exact congr_arg Subtype.val hg
  have hsymm : Φ.symm a = fun j ↦ (g j : S) := Φ.injective (by simp [hΦg])
  rw [hsymm]
  exact (g i).2

/-- **Graded Nakayama freeness from Hilbert series.** Let `S → A` be a degree-preserving
`k`-algebra homomorphism between locally finite `ℕ`-graded `k`-algebras such that `B = A ⧸ S₊ A`
has polynomial Hilbert series `hB : Polynomial ℤ` and `H_A(t) = hB(t) * H_S(t)`. Then `A` is a
graded free `S`-module: there exist a finite index type `ι`, degrees `d : ι → ℕ` with
`d i ≤ deg hB`, homogeneous generators `u i ∈ 𝒜 (d i)` whose count in degree `q ≤ deg hB` equals
`finrank k (ℬ q)`, and an `S`-linear equivalence `Φ : (ι → S) ≃ₗ[S] A` sending `e_i ↦ u i` such
that `a ∈ 𝒜 n` implies `Φ.symm a i ∈ zPiece 𝒮 ((n : ℤ) - d i)` for every `i`. -/
theorem exists_gradedLinearEquiv_of_hilbertSeries_eq
    {k : Type u} {S : Type w} {A : Type v} [Field k] [CommRing S] [CommRing A]
    [Algebra k S] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
    (𝒮 : ℕ → Submodule k S) (𝒜 : ℕ → Submodule k A)
    [GradedAlgebra 𝒮] [GradedAlgebra 𝒜]
    (hgr : ∀ n, ∀ s ∈ 𝒮 n, algebraMap S A s ∈ 𝒜 n)
    [∀ n, Module.Finite k (𝒮 n)] [∀ n, Module.Finite k (𝒜 n)]
    {hB : Polynomial ℤ}
    (hhB : hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜
      ((irrelevant 𝒮).toIdeal.map (algebraMap S A))) = (hB : PowerSeries ℤ))
    (hh : hilbertSeries k 𝒜 = (hB : PowerSeries ℤ) * hilbertSeries k 𝒮) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (d : ι → ℕ) (u : ι → A) (Φ : (ι → S) ≃ₗ[S] A),
      (∀ i, d i ≤ hB.natDegree ∧ u i ∈ 𝒜 (d i) ∧ Φ (Pi.single i 1) = u i) ∧
      (∀ q : Fin (hB.natDegree + 1),
        Nat.card {i : ι // d i = q.1} =
          Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜
            ((irrelevant 𝒮).toIdeal.map (algebraMap S A)) q.1)) ∧
      (∀ n (a : A), a ∈ 𝒜 n → ∀ i, Φ.symm a i ∈ zPiece 𝒮 ((n : ℤ) - d i)) := by
  classical
  obtain ⟨u, Φ, hspec, hinv, _⟩ := exists_gradedLinearEquiv_aux 𝒮 𝒜 hgr hhB hh
  let mSA := (irrelevant 𝒮).toIdeal.map (algebraMap S A)
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 mSA
  let ι := Σ q : Fin (hB.natDegree + 1), Fin (Module.finrank k (ℬ q.1))
  let d : ι → ℕ := fun i ↦ i.1.1
  refine ⟨ι, inferInstance, inferInstance, d, u, Φ, fun i ↦ ⟨Nat.lt_succ_iff.mp i.1.2,
    (hspec i).1, (hspec i).2⟩, fun q ↦ ?_, hinv⟩
  let e : {i : ι // d i = q.1} ≃ Fin (Module.finrank k (ℬ q.1)) :=
    { toFun := fun ⟨i, hi⟩ ↦ Fin.cast (congrArg (fun n ↦ Module.finrank k (ℬ n)) hi) i.2
      invFun := fun j ↦ ⟨⟨q, j⟩, rfl⟩
      left_inv := fun ⟨⟨q', j⟩, hq'⟩ ↦ by
        apply Subtype.ext
        have hqq : q' = q := Fin.ext hq'
        subst hqq; rfl
      right_inv := fun j ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-! ### 4. Graded canonical dual and existence of a Gorenstein trace -/

private lemma exists_nonzero_smul_eq_mul_of_free
    {ι S A : Type*} [Finite ι] [CommRing S] [IsDomain S] [CommRing A]
    [Algebra S A] (Φ : (ι → S) ≃ₗ[S] A) (a : A)
    (ha_inj : Function.Injective (fun x : A ↦ a * x)) :
    ∃ c : S, c ≠ 0 ∧ ∀ z : A, ∃ b : A, a * b = c • z := by
  classical
  let _ := Fintype.ofFinite ι
  let T : (ι → S) →ₗ[S] (ι → S) :=
    Φ.symm.toLinearMap ∘ₗ LinearMap.mulLeft S a ∘ₗ Φ.toLinearMap
  have hT_inj : Function.Injective T :=
    Φ.symm.injective.comp (ha_inj.comp Φ.injective)
  let M : Matrix ι ι S := LinearMap.toMatrix' T
  have hM_eq : Matrix.toLin' M = T := Matrix.toLin'_toMatrix' T
  have hM_inj : Function.Injective M.mulVec := by
    intro v₁ v₂ hv
    exact hT_inj (by simpa only [← hM_eq, Matrix.toLin'_apply] using hv)
  have hdet_ne : M.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_ne (hM_inj (hv0.trans (Matrix.mulVec_zero M).symm))
  refine ⟨M.det, hdet_ne, fun z ↦ ⟨Φ (M.adjugate.mulVec (Φ.symm z)), ?_⟩⟩
  apply Φ.symm.injective
  calc Φ.symm (a * Φ (M.adjugate.mulVec (Φ.symm z)))
      = T (M.adjugate.mulVec (Φ.symm z)) := rfl
    _ = M.mulVec (M.adjugate.mulVec (Φ.symm z)) := by rw [← hM_eq, Matrix.toLin'_apply]
    _ = (M * M.adjugate).mulVec (Φ.symm z) := by rw [Matrix.mulVec_mulVec]
    _ = (M.det • (1 : Matrix ι ι S)).mulVec (Φ.symm z) := by rw [Matrix.mul_adjugate]
    _ = M.det • Φ.symm z := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    _ = Φ.symm (M.det • z) := (Φ.symm.map_smul _ _).symm

/-- **Existence of a Gorenstein trace for palindromic graded extensions of domains.** Let `S` and
`A` be integral domains with a degree-preserving `k`-algebra map `S → A` between locally finite
`ℕ`-graded `k`-algebras such that `B = A ⧸ S₊ A` has palindromic Hilbert polynomial `hB` and
`H_A(t) = hB(t) * H_S(t)`. Then there exists an `S`-linear Gorenstein trace `τ : A →ₗ[S] S`. -/
theorem exists_isGorensteinTrace_of_hilbertSeries_eq_of_isPalindromic
    {k : Type u} {S : Type w} {A : Type v} [Field k] [CommRing S] [CommRing A]
    [IsDomain S] [IsDomain A]
    [Algebra k S] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
    (𝒮 : ℕ → Submodule k S) (𝒜 : ℕ → Submodule k A)
    [GradedAlgebra 𝒮] [GradedAlgebra 𝒜]
    (hgr : ∀ n, ∀ s ∈ 𝒮 n, algebraMap S A s ∈ 𝒜 n)
    [∀ n, Module.Finite k (𝒮 n)] [∀ n, Module.Finite k (𝒜 n)]
    {hB : Polynomial ℤ}
    (hhB : hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜
      ((irrelevant 𝒮).toIdeal.map (algebraMap S A))) = (hB : PowerSeries ℤ))
    (hh : hilbertSeries k 𝒜 = (hB : PowerSeries ℤ) * hilbertSeries k 𝒮)
    (hpal : PaperLib.Polynomial.IsPalindromicAt hB.natDegree hB) :
    ∃ τ : A →ₗ[S] S, Algebra.IsGorensteinTrace τ := by
  classical
  obtain ⟨u, Φ, hspec, hinv, hfin_eq⟩ := exists_gradedLinearEquiv_aux 𝒮 𝒜 hgr hhB hh
  let mSA := (irrelevant 𝒮).toIdeal.map (algebraMap S A)
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 mSA
  let N : ℕ := hB.natDegree
  let ι := Σ q : Fin (N + 1), Fin (Module.finrank k (ℬ q.1))
  let d : ι → ℕ := fun i ↦ i.1.1
  have hhB' : hilbertSeries k ℬ = (hB : PowerSeries ℤ) := hhB
  have hcoeffB (q : ℕ) : hB.coeff q = (Module.finrank k (ℬ q) : ℤ) := by
    simpa [coeff_hilbertSeries] using (congr_arg (PowerSeries.coeff q) hhB').symm
  have hB_pal (q : ℕ) (hq : q ≤ N) : Module.finrank k (ℬ (N - q)) = Module.finrank k (ℬ q) := by
    have hcoeff := hpal.coeff_sub hq
    rw [hcoeffB (N - q), hcoeffB q] at hcoeff
    exact_mod_cast hcoeff
  let dualHomog (q : ℤ) : Submodule k (A →ₗ[S] S) :=
    { carrier := {ψ | ∀ (n : ℕ) (a : A), a ∈ 𝒜 n → ψ a ∈ zPiece 𝒮 ((n : ℤ) + q)}
      add_mem' := fun h₁ h₂ n a ha ↦ (zPiece 𝒮 _).add_mem (h₁ n a ha) (h₂ n a ha)
      zero_mem' := fun n _ _ ↦ (zPiece 𝒮 _).zero_mem
      smul_mem' := fun c ψ hψ n a ha ↦ by
        change (c • ψ) a ∈ zPiece 𝒮 ((n : ℤ) + q)
        exact (zPiece 𝒮 _).smul_mem c (hψ n a ha) }
  have hsymm_u (j : ι) : Φ.symm (u j) = Pi.single j 1 :=
    Φ.injective ((Φ.apply_symm_apply (u j)).trans (hspec j).2.symm)
  have hdecomp_A (ψ : A →ₗ[S] S) (a : A) : ψ a = ∑ i : ι, Φ.symm a i * ψ (u i) := by
    have ha_sum : a = ∑ i : ι, Φ.symm a i • u i := by
      calc a = Φ (Φ.symm a) := (Φ.apply_symm_apply a).symm
        _ = Φ (∑ i : ι, Φ.symm a i • Pi.single i 1) := by
            congr 1; ext j
            rw [Finset.sum_apply, Finset.sum_eq_single j]
            · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
            · intro i _ hij
              simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij.symm, mul_zero]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
        _ = ∑ i : ι, Φ.symm a i • u i := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, (hspec i).2]
    conv_lhs => rw [ha_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  let evalDual (q : ℤ) : dualHomog q ≃ₗ[k] ((i : ι) → zPiece 𝒮 ((d i : ℤ) + q)) :=
    { toFun := fun ψ i ↦ ⟨ψ.1 (u i), ψ.2 (d i) (u i) (hspec i).1⟩
      map_add' := fun ψ₁ ψ₂ ↦ by ext i; simp
      map_smul' := fun c ψ ↦ by ext i; simp
      invFun := fun h ↦
        ⟨{ toFun := fun a ↦ ∑ i : ι, Φ.symm a i * (h i : S)
           map_add' := fun a₁ a₂ ↦ by
             simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
           map_smul' := fun s a ↦ by
             simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc,
               ← Finset.mul_sum] },
         fun n a ha ↦ Submodule.sum_mem _ fun i _ ↦ by
           have hmem := mul_mem_zPiece 𝒮 (hinv n a ha i) (h i).2
           rwa [show ((n : ℤ) - d i) + ((d i : ℤ) + q) = (n : ℤ) + q by omega] at hmem⟩
      left_inv := fun ψ ↦ by
        apply Subtype.ext; ext a
        exact (hdecomp_A ψ.1 a).symm
      right_inv := fun h ↦ by
        ext j
        change (∑ i : ι, Φ.symm (u j) i * (h i : S)) = (h j : S)
        rw [hsymm_u j, Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro i _ hij; simp [Pi.single_eq_of_ne hij]
        · intro hj; exact (hj (Finset.mem_univ j)).elim }
  have hdual_fin (q : ℤ) : Module.Finite k (dualHomog q) := by
    have _ (i : ι) : Module.Finite k (zPiece 𝒮 ((d i : ℤ) + q)) := moduleFinite_zPiece 𝒮 _
    exact Module.Finite.equiv (evalDual q).symm
  have hdual_bot {q : ℤ} (hq : q < -(N : ℤ)) : dualHomog q = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro ψ hψ
    have hsub (i : ι) : (d i : ℤ) + q < 0 := by
      have hle : i.1.1 ≤ N := Nat.lt_succ_iff.mp i.1.2
      dsimp only [d]
      omega
    have hz : evalDual q ⟨ψ, hψ⟩ = 0 := by
      ext i
      have h0 : (⟨ψ, hψ⟩ : dualHomog q).1 (u i) ∈ (⊥ : Submodule k S) := by
        rw [← zPiece_neg 𝒮 (hsub i)]
        exact hψ (d i) (u i) (hspec i).1
      rwa [Submodule.mem_bot] at h0
    exact congr_arg Subtype.val ((evalDual q).injective (hz.trans (map_zero (evalDual q)).symm))
  have hfin_dual (n : ℕ) : Module.finrank k (dualHomog ((n : ℤ) - N)) = Module.finrank k (𝒜 n) := by
    have _ (i : ι) : Module.Finite k (zPiece 𝒮 ((d i : ℤ) + ((n : ℤ) - N))) :=
      moduleFinite_zPiece 𝒮 _
    rw [(evalDual ((n : ℤ) - N)).finrank_eq, Module.finrank_pi_fintype, hfin_eq n]
    calc ∑ i : ι, Module.finrank k (zPiece 𝒮 ((d i : ℤ) + ((n : ℤ) - N)))
        = ∑ q : Fin (N + 1), ∑ _ : Fin (Module.finrank k (ℬ q.1)),
            Module.finrank k (zPiece 𝒮 ((q.1 : ℤ) + ((n : ℤ) - N))) := Fintype.sum_sigma _
      _ = ∑ q : Fin (N + 1),
            Module.finrank k (ℬ q.1) * Module.finrank k (zPiece 𝒮 ((q.1 : ℤ) + ((n : ℤ) - N))) := by
          simp [Finset.sum_const, smul_eq_mul]
      _ = ∑ q ∈ Finset.range (N + 1),
            Module.finrank k (ℬ q) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - (N - q : ℕ))) := by
          rw [Fin.sum_univ_eq_sum_range (fun q ↦
            Module.finrank k (ℬ q) * Module.finrank k (zPiece 𝒮 ((q : ℤ) + ((n : ℤ) - N)))) (N + 1)]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          rw [show (q : ℤ) + ((n : ℤ) - N) = (n : ℤ) - (N - q : ℕ) by omega]
      _ = ∑ q ∈ Finset.range (N + 1),
            Module.finrank k (ℬ (N - q)) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) := by
          rw [← Finset.sum_range_reflect (fun q ↦
            Module.finrank k (ℬ q) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - (N - q : ℕ)))) (N + 1)]
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have hqN : q ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
          rw [show N + 1 - 1 - q = N - q by omega, Nat.sub_sub_self hqN]
      _ = ∑ q ∈ Finset.range (N + 1),
            Module.finrank k (ℬ q) * Module.finrank k (zPiece 𝒮 ((n : ℤ) - q)) := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [hB_pal q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
  have hfin_pos : 0 < Module.finrank k (dualHomog (-(N : ℤ))) := by
    have h0 : Module.finrank k (dualHomog (-(N : ℤ))) = Module.finrank k (𝒜 0) := by
      rw [show (-(N : ℤ)) = ((0 : ℕ) : ℤ) - N by omega, hfin_dual 0]
    rw [h0, Module.finrank_pos_iff]
    exact ⟨⟨1, SetLike.GradedOne.one_mem⟩, 0, fun h ↦ one_ne_zero (congr_arg Subtype.val h)⟩
  have hne_bot : dualHomog (-(N : ℤ)) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfin_pos; exact Nat.lt_irrefl 0 hfin_pos
  obtain ⟨φ, hφ_mem, hφ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  refine ⟨φ, ?_⟩
  rw [Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing]
  set μ : A →ₗ[S] (A →ₗ[S] S) := Algebra.gorensteinPairing φ
  have hμ_inj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro a ha0
    by_contra ha_ne
    obtain ⟨c, hc_ne, hc_mul⟩ :=
      exists_nonzero_smul_eq_mul_of_free Φ a (mul_right_injective₀ ha_ne)
    have hex_z : ∃ z : A, φ z ≠ 0 := by
      by_contra! h0
      exact hφ_ne (LinearMap.ext h0)
    obtain ⟨z, hz_ne⟩ := hex_z
    obtain ⟨b, hmul_ab⟩ := hc_mul z
    have hkill := congr_arg (fun f : A →ₗ[S] S ↦ f b) ha0
    simp only [μ, Algebra.gorensteinPairing_apply, LinearMap.zero_apply, hmul_ab,
      map_smul, smul_eq_mul] at hkill
    exact (mul_ne_zero hc_ne hz_ne) hkill
  refine ⟨hμ_inj, fun ψ ↦ ?_⟩
  let R_mod : Submodule S (A →ₗ[S] S) := LinearMap.range μ
  have hdual_mem (q : ℤ) (χ : dualHomog q) : χ.1 ∈ R_mod := by
    by_cases hq : q < -(N : ℤ)
    · have hbot := hdual_bot hq
      have h0 : χ.1 = 0 := (Submodule.mem_bot k).mp (hbot ▸ χ.2)
      rw [h0]; exact R_mod.zero_mem
    · let n : ℕ := (q + N).toNat
      have hqn : (n : ℤ) - N = q := by dsimp [n]; omega
      let μₙ : 𝒜 n →ₗ[k] dualHomog ((n : ℤ) - N) :=
        { toFun := fun a ↦ ⟨μ a.1, fun m b hb ↦ by
            simp only [μ, Algebra.gorensteinPairing_apply]
            have hm := hφ_mem (n + m) (a.1 * b) (SetLike.mul_mem_graded a.2 hb)
            rwa [show ((n + m : ℕ) : ℤ) + -(N : ℤ) = (m : ℤ) + ((n : ℤ) - N) by omega] at hm⟩
          map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add μ a₁.1 a₂.1)
          map_smul' := fun c a ↦ Subtype.ext (by
            change μ (c • a.1) = c • μ a.1
            rw [← algebraMap_smul S c a.1, map_smul, algebraMap_smul]) }
      have _ := hdual_fin ((n : ℤ) - N)
      have hμₙ_inj : Function.Injective μₙ := fun a₁ a₂ h ↦
        Subtype.ext (hμ_inj (congr_arg Subtype.val h))
      have hμₙ_surj : Function.Surjective μₙ :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin_dual n).symm).mp hμₙ_inj
      have hχn : χ.1 ∈ dualHomog ((n : ℤ) - N) := by rw [hqn]; exact χ.2
      obtain ⟨a, ha⟩ := hμₙ_surj ⟨χ.1, hχn⟩
      exact ⟨a.1, congr_arg Subtype.val ha⟩
  let projDualVec (q : ℤ) (χ : A →ₗ[S] S) : (i : ι) → zPiece 𝒮 ((d i : ℤ) + q) :=
    fun i ↦
      if h : 0 ≤ (d i : ℤ) + q then
        ⟨(decompose 𝒮 (χ (u i)) ((d i : ℤ) + q).toNat : S), by
          rw [zPiece_def]; simp only [h, ↓reduceDIte]; exact (decompose 𝒮 _ _).2⟩
      else 0
  let projDual (q : ℤ) (χ : A →ₗ[S] S) : dualHomog q :=
    (evalDual q).symm (projDualVec q χ)
  let Q : Finset ℤ := Finset.univ.biUnion fun i : ι ↦
    (decompose 𝒮 (ψ (u i))).support.image (fun m : ℕ ↦ (m : ℤ) - d i)
  have hsum_ψ : ψ = ∑ q ∈ Q, (projDual q ψ).1 := by
    ext a
    rw [hdecomp_A ψ a, hdecomp_A (∑ q ∈ Q, (projDual q ψ).1) a]
    simp only [LinearMap.sum_apply]
    have hsum_u (i : ι) : (∑ q ∈ Q, (projDual q ψ).1 (u i)) = ψ (u i) := by
      have hcoeff_u (q : ℤ) : (projDual q ψ).1 (u i) =
          if 0 ≤ (d i : ℤ) + q then
            (decompose 𝒮 (ψ (u i)) ((d i : ℤ) + q).toNat : S)
          else 0 := by
        have h := congr_arg (fun f : (j : ι) → zPiece 𝒮 ((d j : ℤ) + q) ↦ (f i : S))
          ((evalDual q).apply_symm_apply (projDualVec q ψ))
        change (evalDual q (projDual q ψ) i : S) = (projDualVec q ψ i : S) at h
        dsimp only [projDualVec] at h
        split_ifs at h ⊢ <;> exact h
      simp_rw [hcoeff_u]
      let f_s (j : ι) : Finset ℤ :=
        (decompose 𝒮 (ψ (u j))).support.image (fun m : ℕ ↦ (m : ℤ) - d j)
      have hsᵢ_sub : f_s i ⊆ Q := Finset.subset_biUnion_of_mem f_s (Finset.mem_univ i)
      rw [← Finset.sum_subset hsᵢ_sub fun q _ hqs ↦ by
        split_ifs with h0
        · have hnot : ((d i : ℤ) + q).toNat ∉ (decompose 𝒮 (ψ (u i))).support := fun hm ↦
            hqs (Finset.mem_image.mpr ⟨_, hm, by omega⟩)
          have hzero := DFinsupp.notMem_support_iff.mp hnot
          simpa using congr_arg Subtype.val hzero
        · rfl]
      rw [Finset.sum_image (fun m₁ _ m₂ _ h ↦ by omega)]
      conv_rhs => rw [← DirectSum.sum_support_decompose 𝒮 (ψ (u i))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm0 : 0 ≤ (d i : ℤ) + ((m : ℤ) - d i) := by omega
      simp only [hm0, ↓reduceIte]
      rw [show ((d i : ℤ) + ((m : ℤ) - d i)).toNat = m by omega]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsum_u i]
  rw [hsum_ψ]
  exact R_mod.sum_mem fun q _ ↦ hdual_mem q (projDual q ψ)

/-- **Iwanaga–Gorensteinness for palindromic graded extensions of domains.** Under the hypotheses
of `GradedAlgebra.exists_isGorensteinTrace_of_hilbertSeries_eq_of_isPalindromic`, if `S` is
Iwanaga–Gorenstein, then so is `A`. -/
theorem isIwanagaGorenstein_of_hilbertSeries_eq_of_isPalindromic
    {k : Type u} {S : Type w} {A : Type v} [Field k] [CommRing S] [CommRing A]
    [IsDomain S] [IsDomain A] [TauCeti.IsIwanagaGorenstein S]
    [Algebra k S] [Algebra k A] [Algebra S A] [IsScalarTower k S A]
    (𝒮 : ℕ → Submodule k S) (𝒜 : ℕ → Submodule k A)
    [GradedAlgebra 𝒮] [GradedAlgebra 𝒜]
    (hgr : ∀ n, ∀ s ∈ 𝒮 n, algebraMap S A s ∈ 𝒜 n)
    [∀ n, Module.Finite k (𝒮 n)] [∀ n, Module.Finite k (𝒜 n)]
    {hB : Polynomial ℤ}
    (hhB : hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜
      ((irrelevant 𝒮).toIdeal.map (algebraMap S A))) = (hB : PowerSeries ℤ))
    (hh : hilbertSeries k 𝒜 = (hB : PowerSeries ℤ) * hilbertSeries k 𝒮)
    (hpal : PaperLib.Polynomial.IsPalindromicAt hB.natDegree hB) :
    TauCeti.IsIwanagaGorenstein A := by
  classical
  obtain ⟨ι, _, _, _, _, Φ, _, _, _⟩ :=
    exists_gradedLinearEquiv_of_hilbertSeries_eq 𝒮 𝒜 hgr hhB hh
  have : Module.Finite S A := Module.Finite.equiv Φ
  have : Module.Projective S A := Module.Projective.of_equiv Φ
  obtain ⟨τ, hτ⟩ :=
    exists_isGorensteinTrace_of_hilbertSeries_eq_of_isPalindromic 𝒮 𝒜 hgr hhB hh hpal
  exact hτ.isIwanagaGorenstein

end GradedCanonicalDual

end GradedAlgebra
