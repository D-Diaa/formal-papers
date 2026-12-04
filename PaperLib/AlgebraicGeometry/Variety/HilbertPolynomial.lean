/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.Homogenization
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import TauCeti.RingTheory.GradedAlgebra.Quotient

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Graded Hilbert Functions, Hilbert Polynomials, and Affine Ideal Degree

Extends `MvPolynomial.hilbertFunction` from
`PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert` with graded
exactness lemmas, Noetherian-induction rational Hilbert polynomials, top-coefficient additivity over
incomparable homogeneous primes, and affine ideal dimension and degree over an arbitrary field `K`.

## Main declarations

- `AlgebraicGeometry.hilbertFunction_eq_finrank_quotientPiece`,
  `AlgebraicGeometry.hilbertFunction_top`, `AlgebraicGeometry.hilbertFunction_anti`,
  `AlgebraicGeometry.hilbertFunction_fin_succ_bot`,
  `AlgebraicGeometry.hilbertFunction_inf_add_sup`, `AlgebraicGeometry.hilbertFunction_mul_exact`.
- `AlgebraicGeometry.exists_hilbertPoly_of_isHomogeneous`, `AlgebraicGeometry.idealHilbertPoly`,
  `AlgebraicGeometry.eventually_hilbertFunction_eq_eval_idealHilbertPoly`,
  `AlgebraicGeometry.eq_idealHilbertPoly_of_eventually_eval`,
  `AlgebraicGeometry.idealHilbertPoly_inf_add_sup`,
  `AlgebraicGeometry.coeff_idealHilbertPoly_biInf_prime`.
- `AlgebraicGeometry.idealDim`, `AlgebraicGeometry.idealDegree`,
  `AlgebraicGeometry.exists_hilbertPoly_homogenization`,
  `AlgebraicGeometry.one_le_idealDegree_of_isPrime`,
  `AlgebraicGeometry.eq_idealDegree_of_hilbertPoly`.
-/

public section

open MvPolynomial TauCeti.GradedAlgebra
open scoped DirectSum
attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry
section HilbertPoly
variable {K : Type*} [Field K]

/-- The graded Hilbert function `MvPolynomial.hilbertFunction I m` agrees with the `K`-dimension
of `TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ K) I m`. -/
theorem hilbertFunction_eq_finrank_quotientPiece {σ : Type*} (I : Ideal (MvPolynomial σ K))
    (m : ℕ) :
    MvPolynomial.hilbertFunction I m =
      Module.finrank K (quotientPiece (homogeneousSubmodule σ K) I m) := by
  let L := (Ideal.Quotient.mkₐ K I).toLinearMap.comp (homogeneousSubmodule σ K m).subtype
  have hrng : LinearMap.range L = quotientPiece (homogeneousSubmodule σ K) I m := by
    rw [quotientPiece_def, LinearMap.range_comp, Submodule.range_subtype]
  have hker : LinearMap.ker L = idealHomogeneousSubmodule I m := by
    ext x; simp [L, Ideal.Quotient.eq_zero_iff_mem]
  rw [MvPolynomial.hilbertFunction_def, ← hrng]
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans L.quotKerEquivRange).finrank_eq

private theorem hilbertFunction_add_finrank_idealHomogeneousSubmodule {N : ℕ}
    (I : Ideal (MvPolynomial (Fin N) K)) (m : ℕ) :
    MvPolynomial.hilbertFunction I m + Module.finrank K (idealHomogeneousSubmodule I m) =
      Module.finrank K (homogeneousSubmodule (Fin N) K m) := by
  rw [MvPolynomial.hilbertFunction_def]
  exact Submodule.finrank_quotient_add_finrank (idealHomogeneousSubmodule I m)

/-- The Hilbert function of the unit ideal `⊤` vanishes in every degree. -/
theorem hilbertFunction_top (N m : ℕ) :
    MvPolynomial.hilbertFunction (⊤ : Ideal (MvPolynomial (Fin N) K)) m = 0 := by
  have h := hilbertFunction_add_finrank_idealHomogeneousSubmodule
    (⊤ : Ideal (MvPolynomial (Fin N) K)) m
  rw [show idealHomogeneousSubmodule (⊤ : Ideal (MvPolynomial (Fin N) K)) m = ⊤ from rfl,
    finrank_top] at h
  omega

/-- Larger ideals have smaller or equal Hilbert functions in every degree. -/
theorem hilbertFunction_anti {N : ℕ} {I J : Ideal (MvPolynomial (Fin N) K)} (hIJ : I ≤ J)
    (m : ℕ) :
    MvPolynomial.hilbertFunction J m ≤ MvPolynomial.hilbertFunction I m := by
  have hle : Module.finrank K (idealHomogeneousSubmodule I m) ≤
      Module.finrank K (idealHomogeneousSubmodule J m) :=
    Submodule.finrank_mono fun _ hx ↦ hIJ hx
  have h1 := hilbertFunction_add_finrank_idealHomogeneousSubmodule I m
  have h2 := hilbertFunction_add_finrank_idealHomogeneousSubmodule J m
  omega

/-- The Hilbert function of `⊥ ⊆ K[X₀, …, X_N]` in degree `m` equals `(m + N).choose N`. -/
theorem hilbertFunction_fin_succ_bot (N m : ℕ) :
    MvPolynomial.hilbertFunction (⊥ : Ideal (MvPolynomial (Fin (N + 1)) K)) m =
      (m + N).choose N := by
  rw [MvPolynomial.hilbertFunction_bot, Fintype.card_fin, Nat.multichoose_eq,
    show N + 1 + m - 1 = m + N by omega, Nat.choose_symm_add]

/-- Modular additivity of Hilbert functions across intersection and sum of homogeneous ideals. -/
theorem hilbertFunction_inf_add_sup {N : ℕ} {A B : Ideal (MvPolynomial (Fin N) K)}
    (hA : A.IsHomogeneous (homogeneousSubmodule (Fin N) K))
    (hB : B.IsHomogeneous (homogeneousSubmodule (Fin N) K)) (m : ℕ) :
    MvPolynomial.hilbertFunction (A ⊓ B) m + MvPolynomial.hilbertFunction (A ⊔ B) m =
      MvPolynomial.hilbertFunction A m + MvPolynomial.hilbertFunction B m := by
  have hinf : idealHomogeneousSubmodule (A ⊓ B) m =
      idealHomogeneousSubmodule A m ⊓ idealHomogeneousSubmodule B m := rfl
  have hsup : idealHomogeneousSubmodule (A ⊔ B) m =
      idealHomogeneousSubmodule A m ⊔ idealHomogeneousSubmodule B m := by
    refine le_antisymm ?_ (sup_le (fun _ hx ↦ Ideal.mem_sup_left hx)
      (fun _ hx ↦ Ideal.mem_sup_right hx))
    intro x hx; obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    simp only [Submodule.coe_subtype] at hab
    let a' : homogeneousSubmodule (Fin N) K m :=
      ⟨homogeneousComponent m a, (mem_homogeneousSubmodule m _).mpr
        (homogeneousComponent_isHomogeneous m a)⟩
    let b' : homogeneousSubmodule (Fin N) K m :=
      ⟨homogeneousComponent m b, (mem_homogeneousSubmodule m _).mpr
        (homogeneousComponent_isHomogeneous m b)⟩
    have hx_eq : x = a' + b' := Subtype.ext <| by
      have h := congrArg (homogeneousComponent m) hab
      rw [homogeneousComponent_eq_self ((mem_homogeneousSubmodule m x.1).mp x.2), map_add] at h
      exact h.symm
    rw [hx_eq]
    exact Submodule.add_mem_sup (homogeneousComponent_mem_of_mem hA ha m)
      (homogeneousComponent_mem_of_mem hB hb m)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (idealHomogeneousSubmodule A m) (idealHomogeneousSubmodule B m)
  rw [← hinf, ← hsup] at hmod
  have h1 := hilbertFunction_add_finrank_idealHomogeneousSubmodule A m
  have h2 := hilbertFunction_add_finrank_idealHomogeneousSubmodule B m
  have h3 := hilbertFunction_add_finrank_idealHomogeneousSubmodule (A ⊓ B) m
  have h4 := hilbertFunction_add_finrank_idealHomogeneousSubmodule (A ⊔ B) m
  omega

private lemma isHomogeneous_span_singleton {N : ℕ} {f : MvPolynomial (Fin N) K} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    (Ideal.span {f}).IsHomogeneous (homogeneousSubmodule (Fin N) K) :=
  (Ideal.IsHomogeneous.iff_exists (homogeneousSubmodule (Fin N) K) (Ideal.span {f})).mpr
    ⟨{⟨f, d, (mem_homogeneousSubmodule d f).mpr hf⟩}, by simp⟩

private lemma isHomogeneous_colon_singleton {N : ℕ} {I : Ideal (MvPolynomial (Fin N) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K))
    {f : MvPolynomial (Fin N) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (I.colon (Ideal.span {f})).IsHomogeneous (homogeneousSubmodule (Fin N) K) := by
  intro e h hh
  change GradedRing.proj (homogeneousSubmodule (Fin N) K) e h ∈ I.colon (Ideal.span {f})
  rw [(GradedRing.proj_apply _ _ _).trans (MvPolynomial.decomposition.decompose'_apply h e),
    Submodule.mem_colon]
  intro p hp; obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hp
  have hfh_mem : f * h ∈ I := by
    simpa [smul_eq_mul, mul_comm] using
      Submodule.mem_colon.mp hh f (Ideal.subset_span (Set.mem_singleton f))
  have hfe : f * homogeneousComponent e h = homogeneousComponent (d + e) (f * h) := by
    rw [homogeneousComponent_mul_eq_sum, Finset.sum_eq_single d]
    · rw [homogeneousComponent_eq_self hf, Nat.add_sub_cancel_left]
    · intro k _ hkd; rw [homogeneousComponent_of_mem hf]; simp [hkd]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  change homogeneousComponent e h * (f * a) ∈ I
  rw [← mul_assoc, mul_comm (homogeneousComponent e h) f, hfe]
  exact I.mul_mem_right a (homogeneousComponent_mem_of_mem hI hfh_mem (d + e))

/-- Exact-sequence identity for `MvPolynomial.hilbertFunction` under multiplication by a
degree-`d` homogeneous polynomial `f` (`d ≤ m`). -/
theorem hilbertFunction_mul_exact {N : ℕ} {I : Ideal (MvPolynomial (Fin N) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K))
    {f : MvPolynomial (Fin N) K} {d : ℕ} (hf : f.IsHomogeneous d) (m : ℕ) (hm : d ≤ m) :
    MvPolynomial.hilbertFunction I m =
      MvPolynomial.hilbertFunction (I ⊔ Ideal.span {f}) m +
        MvPolynomial.hilbertFunction (I.colon (Ideal.span {f})) (m - d) := by
  by_cases hf0 : f = 0
  · subst hf0
    have hbot : Ideal.span {(0 : MvPolynomial (Fin N) K)} = ⊥ := Ideal.span_singleton_eq_bot.mpr rfl
    have hcol : I.colon (⊥ : Ideal (MvPolynomial (Fin N) K)) = ⊤ :=
      eq_top_iff.mpr fun _ _ ↦ Submodule.mem_colon.mpr fun p hp ↦ by
        rw [Ideal.mem_bot.mp hp, smul_zero]; exact I.zero_mem
    rw [hbot, sup_bot_eq, hcol, hilbertFunction_top, add_zero]
  let J₁ := I ⊔ Ideal.span {f}
  let J₂ := I.colon (Ideal.span {f})
  let μ : homogeneousSubmodule (Fin N) K (m - d) →ₗ[K] homogeneousSubmodule (Fin N) K m :=
    ((LinearMap.mulLeft K f).domRestrict _).codRestrict _ fun x ↦ by
      rw [mem_homogeneousSubmodule]
      have h := hf.mul ((mem_homogeneousSubmodule (m - d) x.1).mp x.2)
      rwa [Nat.add_sub_of_le hm] at h
  have hμ_inj : Function.Injective μ := fun x y hxy ↦
    Subtype.ext (mul_right_injective₀ hf0 (congrArg Subtype.val hxy))
  have hμ_sub_inj : Function.Injective (μ.comp (idealHomogeneousSubmodule J₂ (m - d)).subtype) :=
    fun x y hxy ↦ Subtype.ext (hμ_inj hxy)
  have hsup :
      idealHomogeneousSubmodule J₁ m = idealHomogeneousSubmodule I m ⊔ LinearMap.range μ := by
    refine le_antisymm ?_ (sup_le (fun _ hx ↦ Ideal.mem_sup_left hx) ?_)
    · intro u hu; obtain ⟨i, hi, s, hs, his⟩ := Submodule.mem_sup.mp hu
      simp only [Submodule.coe_subtype] at his; obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hs
      let i' : homogeneousSubmodule (Fin N) K m :=
        ⟨homogeneousComponent m i, (mem_homogeneousSubmodule m _).mpr
          (homogeneousComponent_isHomogeneous m i)⟩
      let a' : homogeneousSubmodule (Fin N) K (m - d) :=
        ⟨homogeneousComponent (m - d) a, (mem_homogeneousSubmodule _ _).mpr
          (homogeneousComponent_isHomogeneous _ a)⟩
      have hu_eq : u = i' + μ a' := Subtype.ext <| by
        have hcomp := congrArg (homogeneousComponent m) his
        rw [homogeneousComponent_eq_self ((mem_homogeneousSubmodule m u.1).mp u.2), map_add,
          homogeneousComponent_mul_eq_sum, Finset.sum_eq_single d] at hcomp
        · rw [homogeneousComponent_eq_self hf] at hcomp; exact hcomp.symm
        · intro k _ hkd; rw [homogeneousComponent_of_mem hf]; simp [hkd]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      rw [hu_eq]
      exact Submodule.add_mem_sup (homogeneousComponent_mem_of_mem hI hi m) ⟨a', rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact Ideal.mem_sup_right (Ideal.mul_mem_right a.1 _ (Ideal.mem_span_singleton_self f))
  have hinf_eq : LinearMap.range (μ.comp (idealHomogeneousSubmodule J₂ (m - d)).subtype) =
      idealHomogeneousSubmodule I m ⊓ LinearMap.range μ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    ext u; simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range]
    refine ⟨fun ⟨a, ha, hau⟩ ↦ ⟨?_, a, hau⟩, fun ⟨huI, a, hau⟩ ↦ ⟨a, ?_, hau⟩⟩
    · rw [← hau]
      simpa [μ, smul_eq_mul, mul_comm] using
        Submodule.mem_colon.mp ha f (Ideal.subset_span (Set.mem_singleton f))
    · rw [← hau] at huI
      exact Submodule.mem_colon.mpr fun p hp ↦ by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp
        change a.1 * (f * c) ∈ I; rw [← mul_assoc, mul_comm a.1 f]
        exact I.mul_mem_right c (show f * a.1 ∈ I from huI)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (idealHomogeneousSubmodule I m) (LinearMap.range μ)
  rw [← hsup, ← hinf_eq, LinearMap.finrank_range_of_inj hμ_sub_inj,
    LinearMap.finrank_range_of_inj hμ_inj] at hmod
  have h1 := hilbertFunction_add_finrank_idealHomogeneousSubmodule I m
  have h2 := hilbertFunction_add_finrank_idealHomogeneousSubmodule J₁ m
  have h3 := hilbertFunction_add_finrank_idealHomogeneousSubmodule J₂ (m - d)
  dsimp only [J₁, J₂] at hmod h2 h3; omega

private lemma eq_of_eventually_eval_eq {P₁ P₂ : Polynomial ℚ} {M₀ : ℕ}
    (h : ∀ m ≥ M₀, P₁.eval (m : ℚ) = P₂.eval (m : ℚ)) : P₁ = P₂ := by
  refine Polynomial.eq_of_infinite_eval_eq P₁ P₂
    (((Set.Ici_infinite M₀).image Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨m, hm, rfl⟩; exact h m hm

private lemma natDegree_and_coeff_comp_X_sub_C (P : Polynomial ℚ) (d : ℕ) (c : ℚ)
    (hP : P.natDegree ≤ d) :
    (P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree ∧
      (P.comp (Polynomial.X - Polynomial.C c)).coeff d = P.coeff d := by
  have hlin : (Polynomial.X - Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_sub_C c
  have hdeg : (P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hlin, mul_one]
  refine ⟨hdeg, ?_⟩
  rcases eq_or_lt_of_le hP with rfl | hlt
  · rw [← Polynomial.leadingCoeff, ← hdeg, ← Polynomial.leadingCoeff,
      Polynomial.leadingCoeff_comp (by rw [hlin]; exact one_ne_zero),
      Polynomial.leadingCoeff_X_sub_C, one_pow, mul_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private lemma exists_shift_poly (q : Polynomial ℚ) :
    ∃ P : Polynomial ℚ,
      P.comp (Polynomial.X + 1) - P = q ∧
      (q ≠ 0 → P.natDegree = q.natDegree + 1 ∧
        ((q.natDegree + 1).factorial : ℚ) * P.coeff (q.natDegree + 1) =
          (q.natDegree.factorial : ℚ) * q.coeff q.natDegree) := by
  let B : ℕ → Polynomial ℚ := fun k ↦ Polynomial.preHilbertPoly ℚ k 0
  have hB_deg (k : ℕ) : (B k).natDegree = k := Polynomial.natDegree_preHilbertPoly ℚ k 0
  have hB_diff (k : ℕ) :
      ((B (k + 1)).comp (Polynomial.X - Polynomial.C 1)).comp (Polynomial.X + 1) -
        (B (k + 1)).comp (Polynomial.X - Polynomial.C 1) = B k := by
    refine eq_of_eventually_eval_eq (M₀ := 1) fun m hm ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    rw [show (m : ℚ) + 1 - 1 = (m : ℚ) by ring,
      show ((m : ℚ) - 1) = ((m - 1 : ℕ) : ℚ) from (Nat.cast_sub hm).symm,
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (k + 1) (Nat.zero_le _),
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ (k + 1) (Nat.zero_le _),
      Polynomial.preHilbertPoly_eq_choose_add_sub ℚ k (Nat.zero_le _)]
    simp only [Nat.sub_zero]
    rw [show m + (k + 1) = (m + k) + 1 by omega, show m - 1 + (k + 1) = m + k by omega,
      Nat.choose_succ_succ (m + k) k]; push_cast; ring
  suffices hrec : ∀ d : ℕ, ∀ q : Polynomial ℚ, q.natDegree = d →
      ∃ P : Polynomial ℚ, P.comp (Polynomial.X + 1) - P = q ∧
        (q ≠ 0 → P.natDegree = d + 1 ∧
          ((d + 1).factorial : ℚ) * P.coeff (d + 1) = (d.factorial : ℚ) * q.coeff d) from
    hrec q.natDegree q rfl
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro q hd; by_cases hq0 : q = 0
    · exact ⟨0, by simp [hq0], fun h ↦ absurd hq0 h⟩
    set a : ℚ := (d.factorial : ℚ) * q.coeff d
    let P_top : Polynomial ℚ := Polynomial.C a * (B (d + 1)).comp (Polynomial.X - Polynomial.C 1)
    have htop_diff : P_top.comp (Polynomial.X + 1) - P_top = Polynomial.C a * B d := by
      simp only [P_top, Polynomial.mul_comp, Polynomial.C_comp, ← mul_sub, hB_diff]
    have htc : (Polynomial.C a * B d).coeff d = q.coeff d := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_preHilbertPoly_self]; dsimp only [a]
      rw [mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]
    set q' : Polynomial ℚ := q - Polynomial.C a * B d
    have hq'_zero : ∀ m ≥ d, q'.coeff m = 0 := fun m hm ↦ by
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [htc, sub_self]
      · have hB_lt := (Polynomial.natDegree_C_mul_le a (B d)).trans_lt (hB_deg d ▸ hlt)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt hB_lt, sub_self]
    have hex_P' : ∃ P' : Polynomial ℚ,
        P'.comp (Polynomial.X + 1) - P' = q' ∧ P'.natDegree ≤ d := by
      by_cases hq'0 : q' = 0
      · exact ⟨0, by simp [hq'0], Nat.zero_le d⟩
      · have hlt : q'.natDegree < d := lt_of_not_ge fun hge ↦
          Polynomial.leadingCoeff_ne_zero.mpr hq'0 (hq'_zero _ hge)
        obtain ⟨P', hP'd, hP'i⟩ := ih q'.natDegree hlt q' rfl
        exact ⟨P', hP'd, by have := (hP'i hq'0).1; omega⟩
    obtain ⟨P', hP'_diff, hP'_le⟩ := hex_P'
    let P := P_top + P'
    have hP_diff : P.comp (Polynomial.X + 1) - P = q := by
      simp only [P, Polynomial.add_comp, add_sub_add_comm, htop_diff, hP'_diff, q']; ring
    refine ⟨P, hP_diff, fun _ ↦ ?_⟩
    have hcB := natDegree_and_coeff_comp_X_sub_C (B (d + 1)) (d + 1) 1 (hB_deg _).le
    have hP_le : P.natDegree ≤ d + 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (hcB.1.trans (hB_deg _)).le)
        (Nat.le_succ_of_le hP'_le))
    have hP_c : P.coeff (d + 1) = a * ((d + 1).factorial : ℚ)⁻¹ := by
      simp only [P, P_top, Polynomial.coeff_add, Polynomial.coeff_C_mul, hcB.2, B,
        Polynomial.coeff_preHilbertPoly_self,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hP'_le), add_zero]
    have hfact : ((d + 1).factorial : ℚ) * P.coeff (d + 1) = (d.factorial : ℚ) * q.coeff d := by
      rw [hP_c, mul_left_comm,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (d + 1))), mul_one]
    have hP_ne0 : P.coeff (d + 1) ≠ 0 := fun h0 ↦
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (show q.coeff d ≠ 0 by rw [← hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0)
        (by rw [h0, mul_zero] at hfact; exact hfact.symm)
    exact ⟨le_antisymm hP_le (Polynomial.le_natDegree_of_ne_zero hP_ne0), hfact⟩

private lemma poly_bound_of_krullDim_le {N r : ℕ} (hr : 1 ≤ r)
    (J : Ideal (MvPolynomial (Fin N) K)) (PJ : Polynomial ℚ)
    (hJle : ringKrullDim (MvPolynomial (Fin N) K ⧸ J) ≤ (r : WithBot ℕ∞))
    (hJ0 : ringKrullDim (MvPolynomial (Fin N) K ⧸ J) ≤ 0 → PJ = 0)
    (hJpos : ∀ s : ℕ, 1 ≤ s → ringKrullDim (MvPolynomial (Fin N) K ⧸ J) = (s : WithBot ℕ∞) →
      PJ.natDegree = s - 1 ∧
        ∃ deg : ℕ, 1 ≤ deg ∧ ((s - 1).factorial : ℚ) * PJ.coeff (s - 1) = (deg : ℚ)) :
    PJ.natDegree ≤ r - 1 ∧
      (ringKrullDim (MvPolynomial (Fin N) K ⧸ J) < (r : WithBot ℕ∞) → PJ.coeff (r - 1) = 0) ∧
      ∃ deg : ℕ, ((r - 1).factorial : ℚ) * PJ.coeff (r - 1) = (deg : ℚ) ∧
        (ringKrullDim (MvPolynomial (Fin N) K ⧸ J) = (r : WithBot ℕ∞) → 1 ≤ deg) := by
  by_cases hJtop : J = ⊤
  · subst hJtop
    have hbot : ringKrullDim (MvPolynomial (Fin N) K ⧸ (⊤ : Ideal (MvPolynomial (Fin N) K))) = ⊥ :=
      ringKrullDim_eq_bot_of_subsingleton
    have hPJ0 : PJ = 0 := hJ0 (by rw [hbot]; exact bot_le)
    exact ⟨by simp [hPJ0], fun _ ↦ by simp [hPJ0], 0, by simp [hPJ0],
      fun heq ↦ absurd (hbot ▸ heq) (by simp)⟩
  obtain ⟨s, hs⟩ := ringKrullDim_quotient_eq_natCast (K := K) hJtop
  have hsr : s ≤ r := by rw [hs] at hJle; exact_mod_cast hJle
  rcases eq_or_lt_of_le (Nat.zero_le s) with rfl | hs_pos
  · have hPJ0 : PJ = 0 := hJ0 (by simp [hs])
    refine ⟨by simp [hPJ0], fun _ ↦ by simp [hPJ0], 0, by simp [hPJ0], fun heq ↦ ?_⟩
    rw [hs] at heq; have : 0 = r := (by exact_mod_cast heq); omega
  · obtain ⟨hdeg_s, d_s, hd_s, hlc_s⟩ := hJpos s hs_pos hs
    rcases eq_or_lt_of_le hsr with rfl | hslt
    · exact ⟨hdeg_s.le, fun hlt ↦ absurd (hs ▸ hlt) (lt_irrefl _), d_s, hlc_s, fun _ ↦ hd_s⟩
    · have hcoeff0 : PJ.coeff (r - 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      refine ⟨by omega, fun _ ↦ hcoeff0, 0, by simp [hcoeff0], fun heq ↦ ?_⟩
      rw [hs] at heq; have : s = r := (by exact_mod_cast heq); omega

/-- Every homogeneous ideal `I ⊆ K[X₀, …, X_{N-1}]` admits a rational Hilbert polynomial `P`
agreeing with `MvPolynomial.hilbertFunction I m` for all sufficiently large `m`, vanishing when
`ringKrullDim (R ⧸ I) ≤ 0`, and having degree `r - 1` with positive integer normalized leading
coefficient `(r - 1)! * P.coeff (r - 1)` when `ringKrullDim (R ⧸ I) = r ≥ 1`. -/
theorem exists_hilbertPoly_of_isHomogeneous {N : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K)) :
    ∃ P : Polynomial ℚ,
      (∃ M₀ : ℕ, ∀ m ≥ M₀, (MvPolynomial.hilbertFunction I m : ℚ) = P.eval (m : ℚ)) ∧
      (ringKrullDim (MvPolynomial (Fin N) K ⧸ I) ≤ 0 → P = 0) ∧
      ∀ r : ℕ, 1 ≤ r →
        ringKrullDim (MvPolynomial (Fin N) K ⧸ I) = (r : WithBot ℕ∞) →
          P.natDegree = r - 1 ∧
            ∃ deg : ℕ, 1 ≤ deg ∧ ((r - 1).factorial : ℚ) * P.coeff (r - 1) = (deg : ℚ) := by
  classical
  induction I using (wellFounded_gt :
      WellFounded ((· > ·) : Ideal (MvPolynomial (Fin N) K) → _ → Prop)).induction with
  | h I ih =>
    by_cases htop : I = ⊤
    · subst htop
      refine ⟨0, ⟨0, fun m _ ↦ by simp [hilbertFunction_top]⟩, fun _ ↦ rfl, fun r _ hdim ↦ ?_⟩
      rw [ringKrullDim_eq_bot_of_subsingleton] at hdim; exact absurd hdim (by simp)
    obtain ⟨r₀, hr₀⟩ := ringKrullDim_quotient_eq_natCast (K := K) htop
    by_cases hprime : I.IsPrime
    · by_cases hallX : ∀ i : Fin N, X i ∈ I
      · have hmem_c0 : ∀ p : MvPolynomial (Fin N) K, constantCoeff p = 0 → p ∈ I := fun p hp ↦ by
          rw [constantCoeff_eq] at hp; rw [p.as_sum]; refine I.sum_mem fun s hs ↦ ?_
          by_cases hs0 : s = 0
          · subst hs0; exact absurd hp (mem_support_iff.mp hs)
          · obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
              by_contra h0; push Not at h0; exact hs0 (Finsupp.ext h0)
            rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp),
              ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
              ← Nat.sub_add_cancel (Nat.pos_of_ne_zero hi), pow_succ]
            exact I.mul_mem_left _ (I.mul_mem_right _ (I.mul_mem_left _ (hallX i)))
        have hzero : ∀ m ≥ 1, MvPolynomial.hilbertFunction I m = 0 := fun m hm ↦ by
          rw [hilbertFunction_eq_finrank_quotientPiece,
            (quotientPiece_eq_bot_iff _ _).mpr fun p hp ↦ hmem_c0 p ?_, finrank_bot]
          rw [constantCoeff_eq]
          exact ((mem_homogeneousSubmodule m p).mp hp).coeff_eq_zero (by simp; omega)
        have hmax : (RingHom.ker (constantCoeff (R := K) (σ := Fin N))).IsMaximal :=
          RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨C c, constantCoeff_C (σ := Fin N) c⟩
        let _ : Field (MvPolynomial (Fin N) K ⧸ I) :=
          ((Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mp
            (hmax.eq_of_le htop (fun p hp ↦ hmem_c0 p hp) ▸ hmax)).toField
        have hr0_zero : r₀ = 0 := by
          rw [ringKrullDim_eq_zero_of_field] at hr₀; exact_mod_cast hr₀.symm
        refine ⟨0, ⟨1, fun m hm ↦ by simp [hzero m hm]⟩, fun _ ↦ rfl, fun r _ hdim ↦ ?_⟩
        rw [hr₀, hr0_zero] at hdim; have : r = 0 := (by exact_mod_cast hdim.symm); omega
      · push Not at hallX; obtain ⟨i, hiI⟩ := hallX
        let J₁ : Ideal (MvPolynomial (Fin N) K) := I ⊔ Ideal.span {X (R := K) i}
        have hlt₁ : I < J₁ := lt_of_le_of_ne le_sup_left fun heq ↦
          hiI (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self (X i)))
        have hJ₁_hom : J₁.IsHomogeneous (homogeneousSubmodule (Fin N) K) :=
          hI.sup (isHomogeneous_span_singleton (isHomogeneous_X K i))
        have hJ₁_ne_top : J₁ ≠ ⊤ := fun h1 ↦ by
          obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
            (h1 ▸ Submodule.mem_top : (1 : MvPolynomial (Fin N) K) ∈ J₁)
          obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hv
          have hcomp := congrArg (homogeneousComponent 0) huv
          rw [map_add, homogeneousComponent_mul_eq_sum, Finset.sum_range_one, Nat.sub_zero,
            homogeneousComponent_of_mem (isHomogeneous_X K i),
            ite_eq_right_iff.mpr (fun h ↦ absurd h zero_ne_one), zero_mul, add_zero,
            homogeneousComponent_eq_self (isHomogeneous_one (Fin N) K)] at hcomp
          exact htop (I.eq_top_iff_one.mpr (hcomp ▸ homogeneousComponent_mem_of_mem hI hu 0))
        have hcol : I.colon (Ideal.span {X (R := K) i}) = I := le_antisymm
          (fun g hg ↦ (hprime.mem_or_mem (by
            simpa [smul_eq_mul] using Submodule.mem_colon.mp hg (X (R := K) i)
              (Ideal.mem_span_singleton_self (X (R := K) i)))).resolve_right hiI)
          (fun g hg ↦ Submodule.mem_colon.mpr fun p _ ↦ I.mul_mem_right p hg)
        have hdim_drop := (ringKrullDim_quotient_sup_span_singleton I hiI hJ₁_ne_top).1
        obtain ⟨s₁, hs₁⟩ := ringKrullDim_quotient_eq_natCast (K := K) hJ₁_ne_top
        have hr₀_eq : r₀ = s₁ + 1 := by rw [hr₀, hs₁] at hdim_drop; exact_mod_cast hdim_drop.symm
        obtain ⟨Q, ⟨M₁, hM₁⟩, hQ_zero, hQ_pos⟩ := ih J₁ hlt₁ hJ₁_hom
        have hstep (n : ℕ) :
            MvPolynomial.hilbertFunction I (n + 1) =
              MvPolynomial.hilbertFunction J₁ (n + 1) + MvPolynomial.hilbertFunction I n := by
          simpa [hcol] using
            hilbertFunction_mul_exact hI (isHomogeneous_X K i) (n + 1) (Nat.le_add_left 1 n)
        rcases eq_or_lt_of_le (Nat.zero_le s₁) with rfl | hs₁_pos
        · have hQ0 : Q = 0 := hQ_zero (by simp [hs₁])
          have hconst : ∀ m ≥ M₁,
              MvPolynomial.hilbertFunction I m = MvPolynomial.hilbertFunction I M₁ :=
            fun m hm ↦ by
              induction m, hm using Nat.le_induction with
              | base => rfl
              | succ k _ ihk =>
                have hJ0 : MvPolynomial.hilbertFunction J₁ (k + 1) = 0 := by
                  have := hM₁ (k + 1) (by omega); rw [hQ0, Polynomial.eval_zero] at this
                  exact_mod_cast this
                rw [hstep k, hJ0, zero_add, ihk]
          have hpos_M₁ : 1 ≤ MvPolynomial.hilbertFunction I M₁ := by
            rw [hilbertFunction_eq_finrank_quotientPiece]
            have hne0 : (⟨Ideal.Quotient.mk I ((X i) ^ M₁), mk_mem_quotientPiece _ _
                ((mem_homogeneousSubmodule M₁ _).mpr (isHomogeneous_X_pow i M₁))⟩ :
                quotientPiece (homogeneousSubmodule (Fin N) K) I M₁) ≠ 0 := fun h0 ↦
              hiI (hprime.mem_of_pow_mem M₁
                (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h0)))
            let _ : Nontrivial (quotientPiece (homogeneousSubmodule (Fin N) K) I M₁) :=
              ⟨_, 0, hne0⟩
            exact Module.finrank_pos
          refine ⟨Polynomial.C (MvPolynomial.hilbertFunction I M₁ : ℚ),
            ⟨M₁, fun m hm ↦ by simp [hconst m hm]⟩,
            fun hle0 ↦ absurd (hr₀ ▸ hle0) (by simp [hr₀_eq]), fun r _ hdim ↦ ?_⟩
          have hr1 : r = 1 := by rw [hr₀, hr₀_eq] at hdim; exact_mod_cast hdim.symm
          subst hr1
          exact ⟨Polynomial.natDegree_C _, MvPolynomial.hilbertFunction I M₁, hpos_M₁, by simp⟩
        · obtain ⟨hQ_deg, deg₁, hdeg₁_pos, hQ_lc⟩ := hQ_pos s₁ hs₁_pos hs₁
          let Q' := Q.comp (Polynomial.X + 1)
          have hQ'_info := natDegree_and_coeff_comp_X_sub_C Q (s₁ - 1) (-1) hQ_deg.le
          rw [show Polynomial.X - Polynomial.C (-1 : ℚ) = Polynomial.X + 1 by
            simp [sub_eq_add_neg]] at hQ'_info
          have hQ'_ne0 : Q'.coeff (s₁ - 1) ≠ 0 := fun h0 ↦ by
            rw [hQ'_info.2] at h0; rw [h0, mul_zero] at hQ_lc
            exact (Nat.cast_ne_zero.mpr (show deg₁ ≠ 0 by omega)) hQ_lc.symm
          obtain ⟨P₀, hP₀_diff, hP₀_fn⟩ := exists_shift_poly Q'
          obtain ⟨hP₀_deg, hP₀_lc⟩ := hP₀_fn (fun h0 ↦ hQ'_ne0 (by simp [h0]))
          have hQ'_deg : Q'.natDegree = s₁ - 1 := hQ'_info.1.trans hQ_deg
          rw [hQ'_deg, Nat.sub_add_cancel hs₁_pos] at hP₀_deg hP₀_lc
          rw [show Q'.coeff (s₁ - 1) = Q.coeff (s₁ - 1) from hQ'_info.2] at hP₀_lc
          let P := P₀ + Polynomial.C ((MvPolynomial.hilbertFunction I M₁ : ℚ) - P₀.eval (M₁ : ℚ))
          have hP_eval : ∀ m ≥ M₁, (MvPolynomial.hilbertFunction I m : ℚ) = P.eval (m : ℚ) :=
            fun m hm ↦ by
              induction m, hm using Nat.le_induction with
              | base => simp [P]
              | succ k _ ihk =>
                have hdiff_ev := congrArg (Polynomial.eval (k : ℚ)) hP₀_diff
                simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
                  Polynomial.eval_X, Polynomial.eval_one, Q'] at hdiff_ev
                rw [hstep k, Nat.cast_add, hM₁ (k + 1) (by omega), ihk, Nat.cast_add,
                  Nat.cast_one, ← hdiff_ev]
                simp [P]; ring
          refine ⟨P, ⟨M₁, hP_eval⟩, fun hle0 ↦ absurd (hr₀ ▸ hle0) (by simp [hr₀_eq]),
            fun r _ hdim ↦ ?_⟩
          have hrs : r = s₁ + 1 := by rw [hr₀, hr₀_eq] at hdim; exact_mod_cast hdim.symm
          subst hrs; refine ⟨by rw [Polynomial.natDegree_add_C, hP₀_deg]; rfl, deg₁, hdeg₁_pos, ?_⟩
          have hP_c : P.coeff s₁ = P₀.coeff s₁ := by
            rw [Polynomial.coeff_add, Polynomial.coeff_C,
              ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hs₁_pos)), add_zero]
          rw [Nat.add_sub_cancel, hP_c, hP₀_lc, hQ_lc]
    · rw [Ideal.isPrime_iff] at hprime; push Not at hprime
      obtain ⟨A, B, hAB, hA, hB⟩ := hprime htop
      have hA_ex : ∃ c, homogeneousComponent c A ∉ I := by
        by_contra h; push Not at h; exact hA (sum_homogeneousComponent A ▸ I.sum_mem fun c _ ↦ h c)
      have hB_ex : ∃ e, homogeneousComponent e B ∉ I := by
        by_contra h; push Not at h; exact hB (sum_homogeneousComponent B ▸ I.sum_mem fun e _ ↦ h e)
      set d₁ := Nat.find hA_ex; set d₂ := Nat.find hB_ex
      set a := homogeneousComponent d₁ A; set b := homogeneousComponent d₂ B
      have haI : a ∉ I := Nat.find_spec hA_ex
      have hbI : b ∉ I := Nat.find_spec hB_ex
      have hab_mem : a * b ∈ I := by
        have hsum := homogeneousComponent_mem_of_mem hI hAB (d₁ + d₂)
        rw [homogeneousComponent_mul_eq_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega) : d₁ ∈ _),
          Nat.add_sub_cancel_left] at hsum
        have hrest : ∑ c ∈ (Finset.range (d₁ + d₂ + 1)).erase d₁,
            homogeneousComponent c A * homogeneousComponent (d₁ + d₂ - c) B ∈ I :=
          I.sum_mem fun c hc ↦ by
            have hne : c ≠ d₁ := (Finset.mem_erase.mp hc).1
            have hlt_s : c < d₁ + d₂ + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hc).2
            by_cases hcd : c < d₁
            · exact I.mul_mem_right _ (by_contra (Nat.find_min hA_ex hcd))
            · exact I.mul_mem_left _ (by_contra (Nat.find_min hB_ex (by omega)))
        simpa [a, b] using I.sub_mem hsum hrest
      let J₁ := I ⊔ Ideal.span {a}
      let J₂ := I.colon (Ideal.span {a})
      have hlt₁ : I < J₁ := lt_of_le_of_ne le_sup_left fun heq ↦
        haI (heq ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
      have hlt₂ : I < J₂ := lt_of_le_of_ne
        (fun g hg ↦ Submodule.mem_colon.mpr fun p _ ↦ I.mul_mem_right p hg) fun heq ↦
        hbI (heq ▸ Submodule.mem_colon.mpr fun p hp ↦ by
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hp
          change b * (a * c) ∈ I; rw [← mul_assoc, mul_comm b a]
          exact I.mul_mem_right c hab_mem)
      have ha_hom : a.IsHomogeneous d₁ := homogeneousComponent_isHomogeneous d₁ A
      obtain ⟨P₁, ⟨M₁, hM₁⟩, hP₁_zero, hP₁_pos⟩ :=
        ih J₁ hlt₁ (hI.sup (isHomogeneous_span_singleton ha_hom))
      obtain ⟨P₂, ⟨M₂, hM₂⟩, hP₂_zero, hP₂_pos⟩ :=
        ih J₂ hlt₂ (isHomogeneous_colon_singleton hI ha_hom)
      let P := P₁ + P₂.comp (Polynomial.X - Polynomial.C (d₁ : ℚ))
      have hP_eval : ∀ m ≥ max M₁ (M₂ + d₁),
          (MvPolynomial.hilbertFunction I m : ℚ) = P.eval (m : ℚ) := fun m hm ↦ by
        have hmd : d₁ ≤ m := by omega
        rw [hilbertFunction_mul_exact hI ha_hom m hmd, Nat.cast_add, hM₁ m (by omega),
          hM₂ (m - d₁) (by omega)]; simp [P, Nat.cast_sub hmd]
      have hdim_le₁ : ringKrullDim (MvPolynomial (Fin N) K ⧸ J₁) ≤
          ringKrullDim (MvPolynomial (Fin N) K ⧸ I) :=
        ringKrullDim_le_of_surjective (Ideal.Quotient.factor le_sup_left)
          (Ideal.Quotient.factor_surjective le_sup_left)
      have hdim_le₂ : ringKrullDim (MvPolynomial (Fin N) K ⧸ J₂) ≤
          ringKrullDim (MvPolynomial (Fin N) K ⧸ I) :=
        ringKrullDim_le_of_surjective (Ideal.Quotient.factor hlt₂.le)
          (Ideal.Quotient.factor_surjective hlt₂.le)
      refine ⟨P, ⟨max M₁ (M₂ + d₁), hP_eval⟩, fun hle0 ↦ ?_, fun r hr hdim ↦ ?_⟩
      · simp [P, hP₁_zero (hdim_le₁.trans hle0), hP₂_zero (hdim_le₂.trans hle0)]
      · let Z := PrimeSpectrum.zeroLocus (I : Set (MvPolynomial (Fin N) K))
        have hex_chain : ∃ l : LTSeries Z, l.length = r := by
          rw [ringKrullDim_quotient] at hdim; by_contra hno; push Not at hno
          have hle : Order.krullDim Z ≤ ((r - 1 : ℕ) : WithBot ℕ∞) := iSup_le fun l ↦ by
            have hlt_r : l.length < r := lt_of_le_of_ne
              (by have h := Order.LTSeries.length_le_krullDim l; rw [hdim] at h; exact_mod_cast h)
              (hno l)
            exact_mod_cast (show l.length ≤ r - 1 by omega)
          rw [hdim] at hle; have : r ≤ r - 1 := (by exact_mod_cast hle); omega
        obtain ⟨l, hl⟩ := hex_chain
        have hmax_dim : ringKrullDim (MvPolynomial (Fin N) K ⧸ J₁) = (r : WithBot ℕ∞) ∨
            ringKrullDim (MvPolynomial (Fin N) K ⧸ J₂) = (r : WithBot ℕ∞) := by
          by_cases hap : a ∈ (l 0).1.asIdeal
          · left; refine le_antisymm (hdim ▸ hdim_le₁) ?_
            rw [ringKrullDim_quotient, ← hl]
            exact Order.LTSeries.length_le_krullDim
              ⟨l.length, fun k ↦ ⟨(l k).1, (sup_le (l 0).2
                ((Ideal.span_singleton_le_iff_mem _).mpr hap)).trans (l.monotone (Fin.zero_le k))⟩,
                fun k ↦ l.step k⟩
          · right; refine le_antisymm (hdim ▸ hdim_le₂) ?_
            rw [ringKrullDim_quotient, ← hl]
            have hJ₂_p₀ : J₂ ≤ (l 0).1.asIdeal := fun x hx ↦
              ((l 0).1.isPrime.mem_or_mem ((l 0).2 (by
                simpa [smul_eq_mul] using Submodule.mem_colon.mp hx a
                  (Ideal.mem_span_singleton_self a)))).resolve_right hap
            exact Order.LTSeries.length_le_krullDim
              ⟨l.length, fun k ↦ ⟨(l k).1, hJ₂_p₀.trans (l.monotone (Fin.zero_le k))⟩,
                fun k ↦ l.step k⟩
        obtain ⟨hP₁_d, _, deg₁, hdeg₁_eq, hdeg₁_pos⟩ :=
          poly_bound_of_krullDim_le hr J₁ P₁ (hdim ▸ hdim_le₁) hP₁_zero hP₁_pos
        obtain ⟨hP₂_d, _, deg₂, hdeg₂_eq, hdeg₂_pos⟩ :=
          poly_bound_of_krullDim_le hr J₂ P₂ (hdim ▸ hdim_le₂) hP₂_zero hP₂_pos
        have hcomp₂ := natDegree_and_coeff_comp_X_sub_C P₂ (r - 1) (d₁ : ℚ) hP₂_d
        have hP_le : P.natDegree ≤ r - 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le hP₁_d (hcomp₂.1.trans_le hP₂_d))
        have hP_coeff : ((r - 1).factorial : ℚ) * P.coeff (r - 1) = ((deg₁ + deg₂ : ℕ) : ℚ) := by
          simp only [P, Polynomial.coeff_add, hcomp₂.2, mul_add, hdeg₁_eq, hdeg₂_eq, Nat.cast_add]
        have hsum_pos : 1 ≤ deg₁ + deg₂ := hmax_dim.elim
          (fun h1 ↦ by have := hdeg₁_pos h1; omega) (fun h2 ↦ by have := hdeg₂_pos h2; omega)
        have hP_ne0 : P.coeff (r - 1) ≠ 0 := fun h0 ↦
          (Nat.cast_ne_zero.mpr (show deg₁ + deg₂ ≠ 0 by omega))
            (by rw [h0, mul_zero] at hP_coeff; exact hP_coeff.symm)
        exact ⟨le_antisymm hP_le (Polynomial.le_natDegree_of_ne_zero hP_ne0),
          deg₁ + deg₂, hsum_pos, hP_coeff⟩

/-- The Hilbert polynomial of an ideal `I ⊆ K[X₀, …, X_{N-1}]` (`0` if `I` is not homogeneous). -/
noncomputable def idealHilbertPoly {N : ℕ} (I : Ideal (MvPolynomial (Fin N) K)) : Polynomial ℚ := by
  classical
  exact if hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K) then
    (exists_hilbertPoly_of_isHomogeneous hI).choose else 0

/-- For any homogeneous ideal `I`, `MvPolynomial.hilbertFunction I m` eventually equals
`(idealHilbertPoly I).eval (m : ℚ)`. -/
theorem eventually_hilbertFunction_eq_eval_idealHilbertPoly {N : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K)) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀,
      (MvPolynomial.hilbertFunction I m : ℚ) = (idealHilbertPoly I).eval (m : ℚ) := by
  simp only [idealHilbertPoly, hI, ↓reduceDIte]
  exact (exists_hilbertPoly_of_isHomogeneous hI).choose_spec.1

/-- Uniqueness of `idealHilbertPoly`: any polynomial agreeing with `MvPolynomial.hilbertFunction I`
for all sufficiently large degrees equals `idealHilbertPoly I`. -/
theorem eq_idealHilbertPoly_of_eventually_eval {N : ℕ}
    {I : Ideal (MvPolynomial (Fin N) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K))
    {P : Polynomial ℚ} {M₀ : ℕ}
    (hP : ∀ m ≥ M₀, (MvPolynomial.hilbertFunction I m : ℚ) = P.eval (m : ℚ)) :
    P = idealHilbertPoly I := by
  obtain ⟨M₁, hM₁⟩ := eventually_hilbertFunction_eq_eval_idealHilbertPoly hI
  exact eq_of_eventually_eval_eq (M₀ := max M₀ M₁) fun m hm ↦
    (hP m (le_of_max_le_left hm)).symm.trans (hM₁ m (le_of_max_le_right hm))

/-- Modular additivity of `idealHilbertPoly` across `⊓` and `⊔` of homogeneous ideals. -/
theorem idealHilbertPoly_inf_add_sup {N : ℕ} {A B : Ideal (MvPolynomial (Fin N) K)}
    (hA : A.IsHomogeneous (homogeneousSubmodule (Fin N) K))
    (hB : B.IsHomogeneous (homogeneousSubmodule (Fin N) K)) :
    idealHilbertPoly (A ⊓ B) + idealHilbertPoly (A ⊔ B) =
      idealHilbertPoly A + idealHilbertPoly B := by
  obtain ⟨M₁, hM₁⟩ := eventually_hilbertFunction_eq_eval_idealHilbertPoly hA
  obtain ⟨M₂, hM₂⟩ := eventually_hilbertFunction_eq_eval_idealHilbertPoly hB
  obtain ⟨M₃, hM₃⟩ := eventually_hilbertFunction_eq_eval_idealHilbertPoly (hA.inf hB)
  obtain ⟨M₄, hM₄⟩ := eventually_hilbertFunction_eq_eval_idealHilbertPoly (hA.sup hB)
  refine eq_of_eventually_eval_eq (M₀ := max (max M₁ M₂) (max M₃ M₄)) fun m hm ↦ ?_
  simp only [Polynomial.eval_add, ← hM₁ m (by omega), ← hM₂ m (by omega),
    ← hM₃ m (by omega), ← hM₄ m (by omega), ← Nat.cast_add, hilbertFunction_inf_add_sup hA hB m]

private lemma idealHilbertPoly_top (N : ℕ) :
    idealHilbertPoly (⊤ : Ideal (MvPolynomial (Fin N) K)) = 0 :=
  (eq_idealHilbertPoly_of_eventually_eval (fun _ _ _ ↦ Submodule.mem_top)
    (P := 0) (M₀ := 0) fun m _ ↦ by simp [hilbertFunction_top]).symm

/-- For a finite family of pairwise incomparable homogeneous prime ideals `Q i` of Krull dimension
at most `r` (`1 ≤ r`), the `(r - 1)`-th coefficient of `idealHilbertPoly (⨅ i ∈ S, Q i)` equals
the sum of `(idealHilbertPoly (Q i)).coeff (r - 1)` and its degree is at most `r - 1`. -/
theorem coeff_idealHilbertPoly_biInf_prime {N r : ℕ} {ι : Type*} (hr : 1 ≤ r)
    (S : Finset ι) (Q : ι → Ideal (MvPolynomial (Fin N) K))
    (hQ_hom : ∀ i ∈ S, (Q i).IsHomogeneous (homogeneousSubmodule (Fin N) K))
    (hQ_prime : ∀ i ∈ S, (Q i).IsPrime)
    (hQ_dim : ∀ i ∈ S, ringKrullDim (MvPolynomial (Fin N) K ⧸ Q i) ≤ (r : WithBot ℕ∞))
    (hQ_incomp : ∀ i ∈ S, ∀ j ∈ S, Q i ≤ Q j → i = j) :
    (idealHilbertPoly (⨅ i ∈ S, Q i)).natDegree ≤ r - 1 ∧
      (idealHilbertPoly (⨅ i ∈ S, Q i)).coeff (r - 1) =
        ∑ i ∈ S, (idealHilbertPoly (Q i)).coeff (r - 1) := by
  classical
  have hbound (I : Ideal (MvPolynomial (Fin N) K))
      (hI : I.IsHomogeneous (homogeneousSubmodule (Fin N) K))
      (hd : ringKrullDim (MvPolynomial (Fin N) K ⧸ I) ≤ (r : WithBot ℕ∞)) :
      (idealHilbertPoly I).natDegree ≤ r - 1 ∧
        (ringKrullDim (MvPolynomial (Fin N) K ⧸ I) < (r : WithBot ℕ∞) →
          (idealHilbertPoly I).coeff (r - 1) = 0) := by
    simp only [idealHilbertPoly, hI, ↓reduceDIte]
    have hsp := (exists_hilbertPoly_of_isHomogeneous hI).choose_spec
    exact ⟨(poly_bound_of_krullDim_le hr I _ hd hsp.2.1 hsp.2.2).1,
      (poly_bound_of_krullDim_le hr I _ hd hsp.2.1 hsp.2.2).2.1⟩
  induction S using Finset.induction_on with
  | empty => simp [idealHilbertPoly_top]
  | insert k S hkS ih =>
    have hhom_k := hQ_hom k (Finset.mem_insert_self k S)
    have hprime_k := hQ_prime k (Finset.mem_insert_self k S)
    have hdim_k := hQ_dim k (Finset.mem_insert_self k S)
    rcases S.eq_empty_or_nonempty with rfl | _
    · rw [Finset.insert_empty, Finset.iInf_singleton, Finset.sum_singleton]
      exact ⟨(hbound (Q k) hhom_k hdim_k).1, rfl⟩
    · obtain ⟨hdeg_S, hcoeff_S⟩ := ih
        (fun i hi ↦ hQ_hom i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hQ_prime i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hQ_dim i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij ↦ hQ_incomp i (Finset.mem_insert_of_mem hi)
          j (Finset.mem_insert_of_mem hj) hij)
      let B := ⨅ i ∈ S, Q i
      have hB_hom : B.IsHomogeneous (homogeneousSubmodule (Fin N) K) :=
        Ideal.IsHomogeneous.iInf fun i ↦ Ideal.IsHomogeneous.iInf fun hi ↦
          hQ_hom i (Finset.mem_insert_of_mem hi)
      have hlt_sup : Q k < Q k ⊔ B := lt_of_le_of_ne le_sup_left fun heq ↦ by
        have hB_le : S.inf Q ≤ Q k := by
          rw [Finset.inf_eq_iInf]; exact le_sup_right.trans heq.symm.le
        obtain ⟨j, hjS, hj_le⟩ := hprime_k.inf_le'.mp hB_le
        exact hkS (hQ_incomp j (Finset.mem_insert_of_mem hjS) k (Finset.mem_insert_self k S) hj_le ▸
          hjS)
      have _ : (Q k).IsPrime := hprime_k
      have hsup_dim_lt : ringKrullDim (MvPolynomial (Fin N) K ⧸ (Q k ⊔ B)) < (r : WithBot ℕ∞) := by
        have hle := (TauCeti.ringKrullDim_quotient_add_one_le_of_lt hlt_sup).trans hdim_k
        by_cases htop_s : Q k ⊔ B = ⊤
        · rw [htop_s, ringKrullDim_eq_bot_of_subsingleton]; exact WithBot.bot_lt_coe _
        obtain ⟨t, ht⟩ := ringKrullDim_quotient_eq_natCast (K := K) htop_s
        rw [ht] at hle ⊢; have : t + 1 ≤ r := by exact_mod_cast hle
        exact_mod_cast (show t < r by omega)
      have hsup_info := hbound (Q k ⊔ B) (hhom_k.sup hB_hom) hsup_dim_lt.le
      have hpoly_eq := eq_sub_of_add_eq (idealHilbertPoly_inf_add_sup hhom_k hB_hom)
      rw [Finset.iInf_insert, Finset.sum_insert hkS]
      change (idealHilbertPoly (Q k ⊓ B)).natDegree ≤ r - 1 ∧
        (idealHilbertPoly (Q k ⊓ B)).coeff (r - 1) = _
      rw [hpoly_eq, Polynomial.coeff_sub, Polynomial.coeff_add, hsup_info.2 hsup_dim_lt,
        sub_zero, hcoeff_S]
      exact ⟨(Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans
          (max_le (hbound (Q k) hhom_k hdim_k).1 hdeg_S)) hsup_info.1), rfl⟩

/-- The affine dimension of an ideal `I ⊆ K[X₀, …, X_{n-1}]`, defined as the natural-number Krull
dimension of `K[X₀, …, X_{n-1}] ⧸ I` (and `0` at `⊤`). -/
noncomputable def idealDim {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  ((ringKrullDim (MvPolynomial (Fin n) K ⧸ I)).unbotD 0).toNat

/-- Definitional formula for `idealDim`. -/
theorem idealDim_def {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    idealDim I = ((ringKrullDim (MvPolynomial (Fin n) K ⧸ I)).unbotD 0).toNat := by rw [idealDim]

/-- The unit ideal `⊤` has `idealDim ⊤ = 0`. -/
@[simp]
theorem idealDim_top (n : ℕ) : idealDim (⊤ : Ideal (MvPolynomial (Fin n) K)) = 0 := by
  rw [idealDim_def, ringKrullDim_eq_bot_of_subsingleton]; rfl

/-- For any proper ideal `I ≠ ⊤`, `ringKrullDim (K[X₀, …, X_{n-1}] ⧸ I)` equals `(idealDim I)`. -/
theorem ringKrullDim_quotient_eq_idealDim {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I ≠ ⊤) :
    ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (idealDim I : WithBot ℕ∞) := by
  obtain ⟨r, hr⟩ := ringKrullDim_quotient_eq_natCast (K := K) hI; rw [idealDim_def, hr]; rfl

/-- The projective-closure degree of an affine ideal `I ⊆ K[X₀, …, X_{n-1}]`. -/
noncomputable def idealDegree {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) : ℕ :=
  (((idealDim I).factorial : ℚ) *
    (idealHilbertPoly (I.homogenization 0).toIdeal).coeff (idealDim I)).num.toNat

/-- Definitional formula for `idealDegree`. -/
theorem idealDegree_def {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    idealDegree I = (((idealDim I).factorial : ℚ) *
      (idealHilbertPoly (I.homogenization 0).toIdeal).coeff (idealDim I)).num.toNat := by
  rw [idealDegree]

/-- The unit ideal `⊤` has `idealDegree ⊤ = 0`. -/
@[simp]
theorem idealDegree_top (n : ℕ) : idealDegree (⊤ : Ideal (MvPolynomial (Fin n) K)) = 0 := by
  simp [idealDegree_def, homogenization_top, idealHilbertPoly_top]

/-- For every prime ideal `P ⊆ K[X₀, …, X_{n-1}]`,
`idealHilbertPoly (P.homogenization 0).toIdeal` has degree `idealDim P` and normalized top
coefficient `(idealDegree P : ℚ)` with `1 ≤ idealDegree P`. -/
theorem exists_hilbertPoly_homogenization {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K))
    [hP : P.IsPrime] :
    (idealHilbertPoly (P.homogenization 0).toIdeal).natDegree = idealDim P ∧
      1 ≤ idealDegree P ∧
      ((idealDim P).factorial : ℚ) *
        (idealHilbertPoly (P.homogenization 0).toIdeal).coeff (idealDim P) =
        (idealDegree P : ℚ) := by
  have hhom := (P.homogenization 0).isHomogeneous
  have hdim_hom : ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ (P.homogenization 0).toIdeal) =
      ((idealDim P + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_quotient_homogenization_eq P 0,
      ringKrullDim_quotient_eq_idealDim hP.ne_top]
    simp
  have hspec := (exists_hilbertPoly_of_isHomogeneous hhom).choose_spec.2.2
    (idealDim P + 1) (Nat.le_add_left 1 _) hdim_hom
  have heq : idealHilbertPoly (P.homogenization 0).toIdeal =
      (exists_hilbertPoly_of_isHomogeneous hhom).choose := by
    simp only [idealHilbertPoly, hhom, ↓reduceDIte]
  rw [Nat.add_sub_cancel] at hspec
  obtain ⟨hdeg, d, hd_pos, hcoeff⟩ := hspec
  rw [← heq] at hdeg hcoeff
  have hdeg_eq : idealDegree P = d := by rw [idealDegree_def, hcoeff]; simp
  exact ⟨hdeg, hdeg_eq ▸ hd_pos, hdeg_eq ▸ hcoeff⟩

/-- Every prime ideal `P ⊆ K[X₀, …, X_{n-1}]` has `1 ≤ idealDegree P`. -/
theorem one_le_idealDegree_of_isPrime {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] : 1 ≤ idealDegree P := (exists_hilbertPoly_homogenization P).2.1

/-- Any polynomial `Q : Polynomial ℚ` eventually agreeing with
`MvPolynomial.hilbertFunction (P.homogenization 0).toIdeal` determines `idealDegree P` via its
`(idealDim P)`-th coefficient. -/
theorem eq_idealDegree_of_hilbertPoly {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] {Q : Polynomial ℚ} {M₀ : ℕ}
    (hQ : ∀ m ≥ M₀,
      (MvPolynomial.hilbertFunction (P.homogenization 0).toIdeal m : ℚ) = Q.eval (m : ℚ)) :
    ((idealDim P).factorial : ℚ) * Q.coeff (idealDim P) = (idealDegree P : ℚ) := by
  rw [eq_idealHilbertPoly_of_eventually_eval (P.homogenization 0).isHomogeneous hQ]
  exact (exists_hilbertPoly_homogenization P).2.2

end HilbertPoly
end AlgebraicGeometry
