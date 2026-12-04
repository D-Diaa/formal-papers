/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Homotopy.HSpaces
public import PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceWhitehead
public import PaperLib.Algebra.KTheory.QuillenFiniteField.KoszulHomotopy
public import PaperLib.Algebra.KTheory.QuillenFiniteField.ModPrimeDuality
public import PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga
public import PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
public import PaperLib.Topology.Homotopy.HomotopyLimit
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

import Mathlib.Data.Finsupp.BigOperators
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Mod-`ℓ` Cohomology of the Lang–Frobenius Fiber `FΨ^q` and Quillen's Homology Whitehead Criterion

This module brings together the polynomial–exterior differential graded algebra model
(`PolyExteriorDga`), minimum-index Koszul contracting homotopies (`KoszulHomotopy`), mod-prime
universal-coefficient duality (`ModPrimeDuality`), and the H-space homological Whitehead theorem
(`HSpaceWhitehead`) to formalize two central pillars of Quillen's (1972) computation of the
algebraic $K$-theory of finite fields under standard Lean axioms:

1. **Mod-`ℓ` Cohomology of `FΨ^q` for Every Prime `ℓ ∤ q`**:
   For `q ≥ 2` and every prime `ℓ ∤ q` with multiplicative order `r = orderOf (q : (ZMod ℓ)ˣ)`,
   computes the cohomology of the Eilenberg–Moore / Serre differential graded algebra
   `((ZMod ℓ)[c_1, c_2, …] ⊗ Λ(e_1, e_2, …), d_{2k}(e_k) = (q^k - 1) c_k)` as
   `H^*(FΨ^q; ZMod ℓ) ≃ₐ[ZMod ℓ] (ZMod ℓ)[{c_k | r ∣ k}] ⊗ Λ({e_k | r ∣ k})`,
   including the full splitting case `ℓ ∣ (q - 1)` (in particular `ℓ = 2` for odd `q`),
   characteristic-`p` collapse when `ℓ ∣ q`, degreewise finite-dimensionality, exact low-degree
   Betti numbers (`H^0`, `H^{< 2r-1}`, `H^{2r-1}`, `H^{2r}`), and finite-stage stabilization of the
   base-degree Serre spectral sequence pages.

2. **Topological Lang–Frobenius Homotopy Pullback Fibration `ΩB → FΨ → B`**:
   Constructs `LangFrobeniusPullback ψ`, proves `langFrobeniusProj ψ` is a Hurewicz fibration via
   an explicit lifting function, identifies its strict fiber over any fixed point with the loop
   space `Path b₀ b₀`, and proves `LangFrobeniusPullback ψ ≃ₕ HomotopyPullback Δ (1, ψ)`.

3. **Quillen Mod-`ℓ` Homology Whitehead Criterion**:
   Given a prime power `q = p^a` (`a ≥ 1`) and a continuous map `φ : X ⟶ Y` (in particular
   `BGL(𝔽_q)^+ → FΨ^q`) between connected H-spaces of CW type with torsion (or finitely generated)
   positive-degree integral homology such that `H_k(X; ZMod p) = 0 = H_k(Y; ZMod p)` (`k ≥ 1`) and
   `φ` induces an isomorphism on `H^*(−; ZMod ℓ)` for every prime `ℓ ∤ q`, proves that `φ` induces
   isomorphisms on integral singular homology `H_*(−; ℤ)` and on all homotopy groups
   `π_m(X, x₀) ≃* π_m(Y, φ x₀)` (`m ≥ 1`), and underlies a homotopy equivalence `X ≃ₕ Y`.

## Main definitions

* `adamsMulOrder`: multiplicative order `r = orderOf (q : (ZMod ℓ)ˣ)` for prime `ℓ ∤ q`.
* `langFrobCohomologyEquivSurv`, `langFrobCohomologyEquivTensor`: Quillen's mod-`ℓ` cohomology
  algebra equivalences for every prime `ℓ ∤ q`.
* `langFrobCohomologyEquivTensorOfDvd`: full polynomial–exterior splitting when `ℓ ∣ (q - 1)`.
* `langFrobSSPage`, `langFrobPageDiff`: pages and transgression differentials of the base-degree
  Serre spectral sequence.
* `LangFrobeniusPullback`, `langFrobeniusProj`, `langFrobeniusProjLiftingFunction`,
  `langFrobeniusFiberHomeomorphLoopSpace`, `langFrobeniusPullbackHomotopyEquivDiagonal`.
* `quillenModLHomotopyGroupEquivOfTorsion`, `quillenModLHomotopyEquivOfTorsion`,
  `quillenModLHomotopyGroupEquivOfFG`, `quillenModLHomotopyEquivOfFG`.

## Main results

* `adamsOrder_zmod_eq_zero_iff`: exact mod-`ℓ` Adams vanishing criterion
  `q^k - 1 ≡ 0 (mod ℓ) ↔ r ∣ k`.
* `langFrobCohomologyEquivSurv_grading`: grading preservation of the mod-`ℓ` cohomology isomorphism.
* `langFrobDiff_eq_zero_of_dvd_sub_one`, `langFrobCohomology_charP_collapse`.
* `finite_langFrobCohomologyGrading`, `langFrobCohomology_low_degrees`.
* `langFrobSSPage_two`, `langFrobPageDiff_eGen`, `langFrobPageDiff_bideg`, `langFrobSS_stabilizes`.
* `isHurewiczFibration_langFrobeniusProj`.
* `quillen_modL_homology_whitehead_of_torsion`, `quillen_modL_homology_whitehead_of_fg`.

## References

* D. Quillen, *On the cohomology and $K$-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, §9.
* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge University Press, 2001,
  Chapters 6–7.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, §3.A, §3.E, §4.2.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Set Topology TauCeti
open PaperLib.Algebra.KTheory.QuillenFiniteField.AdamsOrder
open PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga
open PaperLib.Algebra.KTheory.QuillenFiniteField.PolyExteriorDga.LangFrobE2Alg
open PaperLib.Algebra.KTheory.QuillenFiniteField.KoszulHomotopy
open PaperLib.Algebra.KTheory.QuillenFiniteField.ModPrimeDuality
open PaperLib.Algebra.KTheory.QuillenFiniteField.HSpaceWhitehead
open scoped ContinuousMap HSpaces TensorProduct Topology Topology.Homotopy unitInterval

namespace PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology

/-! ### 1. Mod-`ℓ` Cohomology of `FΨ^q` for Every Prime `ℓ ∤ q` -/

section ModLCohomology

/-- Multiplicative order `r = orderOf (q : (ZMod ℓ)ˣ)` of `q` modulo a prime `ℓ ∤ q`
(`\label{def:lfc-mul-order}`). -/
def adamsMulOrder (q ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q) : ℕ :=
  orderOf (Units.mk0 (q : ZMod ℓ) fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0))

theorem one_le_adamsMulOrder (q ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q) :
    1 ≤ adamsMulOrder q ℓ hndvd :=
  orderOf_pos _

theorem adamsMulOrder_dvd_pred (q ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q) :
    adamsMulOrder q ℓ hndvd ∣ ℓ - 1 := by
  have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [← hcard]
  exact orderOf_dvd_card

/-- **Exact Mod-`ℓ` Adams Vanishing Criterion**: for `2 ≤ q`, `1 ≤ k`, and prime `ℓ ∤ q`,
`q^k - 1 ≡ 0 (mod ℓ)` if and only if `adamsMulOrder q ℓ hndvd ∣ k`
(`\label{lem:lfc-adams-mod-l}`). -/
theorem adamsOrder_zmod_eq_zero_iff {q ℓ k : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hndvd : ¬ ℓ ∣ q) :
    ((adamsOrder q k : ℕ) : ZMod ℓ) = 0 ↔ adamsMulOrder q ℓ hndvd ∣ k := by
  let u : (ZMod ℓ)ˣ :=
    Units.mk0 (q : ZMod ℓ) fun h0 ↦ hndvd ((ZMod.natCast_eq_zero_iff q ℓ).mp h0)
  have hnat : adamsOrder q k + 1 = q ^ k := (one_le_adamsOrder hq hk).2.2
  have hcast : ((adamsOrder q k : ℕ) : ZMod ℓ) = (u : ZMod ℓ) ^ k - 1 := by
    have hadd : ((adamsOrder q k : ℕ) : ZMod ℓ) + 1 = (u : ZMod ℓ) ^ k := by
      simpa [Nat.cast_add, Nat.cast_pow, u] using congrArg (Nat.cast (R := ZMod ℓ)) hnat
    rw [← hadd, add_sub_cancel_right]
  rw [hcast, sub_eq_zero]
  change ((u ^ k : (ZMod ℓ)ˣ) : ZMod ℓ) = ((1 : (ZMod ℓ)ˣ) : ZMod ℓ) ↔ orderOf u ∣ k
  rw [Units.val_inj, orderOf_dvd_iff_pow_eq_one]

/-- When `ℓ ∣ (q - 1)` (`2 ≤ q`), the multiplicative order `adamsMulOrder q ℓ` equals `1`
(`\label{lem:lfc-adams-mod-l}`). -/
theorem adamsMulOrder_eq_one_of_dvd_sub_one {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    (hdvd : ℓ ∣ q - 1) :
    ∀ hndvd : ¬ ℓ ∣ q, adamsMulOrder q ℓ hndvd = 1 := fun hndvd ↦ by
  have hzero : ((adamsOrder q 1 : ℕ) : ZMod ℓ) = 0 := by
    rw [(adamsOrder_weight_one hq).2]
    exact (ZMod.natCast_eq_zero_iff (q - 1) ℓ).mpr hdvd
  exact Nat.eq_one_of_dvd_one ((adamsOrder_zmod_eq_zero_iff hq le_rfl hndvd).mp hzero)

/-- **Quillen's Mod-`ℓ` Cohomology Algebra of `FΨ^q` (General Prime `ℓ ∤ q`)**:
with `r = adamsMulOrder q ℓ hndvd`, the cohomology algebra of the Eilenberg–Moore / Serre DGA
`(LangFrobE2Alg (ZMod ℓ), langFrobDiff (ZMod ℓ) q)` is canonically isomorphic as a `ZMod ℓ`-algebra
to `(ZMod ℓ)[{c_k | r ∣ k}] ⊗ Λ({e_k | r ∣ k})` (`\label{thm:lfc-mod-l-cohom}`). -/
def langFrobCohomologyEquivSurv {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q) :
    (isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology ≃ₐ[ZMod ℓ]
      survSubalg (ZMod ℓ) (fun k : ℕ+ ↦ ¬ adamsMulOrder q ℓ hndvd ∣ (k : ℕ)) :=
  cohomologyEquivSurvSubalg
    (w := fun k : ℕ+ ↦ ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ))
    (wInv := fun k : ℕ+ ↦ (((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ))⁻¹)
    (P := fun k : ℕ+ ↦ ¬ adamsMulOrder q ℓ hndvd ∣ (k : ℕ))
    (fun k hk ↦ mul_inv_cancel₀ fun h0 ↦ hk ((adamsOrder_zmod_eq_zero_iff hq k.pos hndvd).mp h0))
    (fun k hk ↦ (adamsOrder_zmod_eq_zero_iff hq k.pos hndvd).mpr (not_not.mp hk))

/-- **Explicit Polynomial-Exterior Tensor Equivalence for `H^*(FΨ^q; ZMod ℓ)` (`ℓ ∤ q`)**:
`H^*(FΨ^q; ZMod ℓ) ≃ₐ[ZMod ℓ] (ZMod ℓ)[{c_k | r ∣ k}] ⊗ Λ({e_k | r ∣ k})`
(`\label{thm:lfc-mod-l-cohom}`). -/
def langFrobCohomologyEquivTensor {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q) :
    (isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology ≃ₐ[ZMod ℓ]
      MvPolynomial {k : ℕ+ // ¬ ¬ adamsMulOrder q ℓ hndvd ∣ (k : ℕ)} (ZMod ℓ) ⊗[ZMod ℓ]
        ExteriorAlgebra (ZMod ℓ) ({k : ℕ+ // ¬ ¬ adamsMulOrder q ℓ hndvd ∣ (k : ℕ)} →₀ ZMod ℓ) :=
  (langFrobCohomologyEquivSurv hq hndvd).trans (survSubalgEquivTensor (ZMod ℓ) _).symm

/-- `langFrobCohomologyEquivSurv` preserves the internal `ℤ`-grading
(`\label{thm:lfc-mod-l-cohom}`). -/
theorem langFrobCohomologyEquivSurv_grading {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    (hndvd : ¬ ℓ ∣ q) (n : ℤ) (c : (isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology) :
    c ∈ (isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading n ↔
      (langFrobCohomologyEquivSurv hq hndvd c : LangFrobE2Alg (ZMod ℓ)) ∈ totalGrading (ZMod ℓ) n :=
  cohomologyEquivSurvSubalg_grading
    (wInv := fun k : ℕ+ ↦ (((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ))⁻¹) _ _ n c

/-- **Splitting Case (`ℓ ∣ q - 1`, including `ℓ = 2` for odd `q`)**:
all differentials vanish identically (`langFrobDiff (ZMod ℓ) q = 0`), so `E_2 = E_∞` and
`H^*(FΨ^q; ZMod ℓ) ≃ₐ[ZMod ℓ] (ZMod ℓ)[c_1, c_2, …] ⊗ Λ(e_1, e_2, …)`
(`\label{cor:lfc-mod-l-split}`). -/
theorem langFrobDiff_eq_zero_of_dvd_sub_one {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    (hdvd : ℓ ∣ q - 1) : langFrobDiff (ZMod ℓ) q = 0 := by
  have hndvd : ¬ ℓ ∣ q := fun hq_dvd ↦ by
    have h1 : ℓ ∣ q - (q - 1) := Nat.dvd_sub hq_dvd hdvd
    rw [Nat.sub_sub_self (by omega)] at h1
    exact (Fact.out : ℓ.Prime).not_dvd_one h1
  have hr1 : adamsMulOrder q ℓ hndvd = 1 := adamsMulOrder_eq_one_of_dvd_sub_one hq hdvd hndvd
  refine (monomBasis (ZMod ℓ)).ext fun m ↦ ?_
  rw [monomBasis_apply, LinearMap.zero_apply]
  change diffWith (fun k : ℕ+ ↦ ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ))
    (monom (ZMod ℓ) m.1 m.2) = 0
  rw [diffWith_monom]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hz : ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) = 0 := by
    rw [adamsOrder_zmod_eq_zero_iff hq k.pos hndvd, hr1]
    exact one_dvd _
  rw [hz, zero_smul, smul_zero]

/-- **Full Polynomial-Exterior Cohomology Algebra when `ℓ ∣ (q - 1)`**:
`H^*(FΨ^q; ZMod ℓ) ≃ₐ[ZMod ℓ] MvPolynomial ℕ+ (ZMod ℓ) ⊗ Λ(ℕ+ →₀ ZMod ℓ)`
(`\label{cor:lfc-mod-l-split}`). -/
def langFrobCohomologyEquivTensorOfDvd {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    (hdvd : ℓ ∣ q - 1) :
    (isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology ≃ₐ[ZMod ℓ]
      MvPolynomial ℕ+ (ZMod ℓ) ⊗[ZMod ℓ] ExteriorAlgebra (ZMod ℓ) (ℕ+ →₀ ZMod ℓ) := by
  have hndvd : ¬ ℓ ∣ q := fun hq_dvd ↦ by
    have h1 : ℓ ∣ q - (q - 1) := Nat.dvd_sub hq_dvd hdvd
    rw [Nat.sub_sub_self (by omega)] at h1
    exact (Fact.out : ℓ.Prime).not_dvd_one h1
  have hr1 : adamsMulOrder q ℓ hndvd = 1 := adamsMulOrder_eq_one_of_dvd_sub_one hq hdvd hndvd
  let e1 : (isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology ≃ₐ[ZMod ℓ]
      survSubalg (ZMod ℓ) (fun _ : ℕ+ ↦ False) :=
    cohomologyEquivSurvSubalg (w := fun k : ℕ+ ↦ ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ))
      (wInv := fun _ ↦ 0) (P := fun _ ↦ False) (fun _ h ↦ h.elim) (fun k _ ↦
        (adamsOrder_zmod_eq_zero_iff hq k.pos hndvd).mpr (hr1 ▸ one_dvd _))
  let e2 : survSubalg (ZMod ℓ) (fun _ : ℕ+ ↦ False) ≃ₐ[ZMod ℓ] LangFrobE2Alg (ZMod ℓ) :=
    (Subalgebra.equivOfEq _ ⊤ (by
      rw [eq_top_iff]
      intro x _
      rw [mem_survSubalg_iff]
      intro m _
      exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩)).trans Subalgebra.topEquiv
  exact (e1.trans e2).trans (langFrobE2AlgEquivTensor (ZMod ℓ)).symm

/-- **Mod-`2` Splitting for Odd `q`**: when `q ≥ 3` is odd, `2 ∣ (q - 1)` so
`H^*(FΨ^q; ZMod 2) ≃ₐ[ZMod 2] (ZMod 2)[c_1, c_2, …] ⊗ Λ(e_1, e_2, …)`
(`\label{cor:lfc-mod-l-split}`). -/
def langFrobCohomologyEquivTensorModTwo {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    (isDGAlgebra_langFrobDiff (ZMod 2) q).Cohomology ≃ₐ[ZMod 2]
      MvPolynomial ℕ+ (ZMod 2) ⊗[ZMod 2] ExteriorAlgebra (ZMod 2) (ℕ+ →₀ ZMod 2) :=
  langFrobCohomologyEquivTensorOfDvd (by omega) (by
    obtain ⟨m, rfl⟩ := hodd
    exact ⟨m, by omega⟩)

/-- **Characteristic-`p` Collapse (`ℓ ∣ q`)**: when `ℓ ∣ q`, `q^k - 1 ≡ -1 ≠ 0 (mod ℓ)` for all
`k ≥ 1`, so `H^*(FΨ^q; ZMod ℓ)` collapses to `ZMod ℓ` in degree `0` and vanishes in every positive
degree (`\label{prop:lfc-char-p-collapse}`). -/
theorem langFrobCohomology_charP_collapse {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q) (hdvd : ℓ ∣ q) :
    Nonempty ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).Cohomology ≃ₐ[ZMod ℓ] ZMod ℓ) ∧
      ∀ n : ℤ, n ≠ 0 →
        Subsingleton ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading n) := by
  have hUnit : ∀ k : ℕ+, ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) * (-1 : ZMod ℓ) = 1 := fun k ↦ by
    have hnat : adamsOrder q (k : ℕ) + 1 = q ^ (k : ℕ) := (one_le_adamsOrder hq k.pos).2.2
    have hq0 : (q : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff q ℓ).mpr hdvd
    have hcast : ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) + 1 = (q : ZMod ℓ) ^ (k : ℕ) := by
      simpa [Nat.cast_add, Nat.cast_pow] using congrArg (Nat.cast (R := ZMod ℓ)) hnat
    rw [hq0, zero_pow (Nat.pos_iff_ne_zero.mp k.pos)] at hcast
    have hneg : ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) = -1 := eq_neg_of_add_eq_zero_left hcast
    rw [hneg]
    ring
  let e := cohomologyEquivSurvSubalg (w := fun k : ℕ+ ↦ ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ))
    (wInv := fun _ ↦ -1) (P := fun _ ↦ True) (fun k _ ↦ hUnit k) (fun _ h ↦ (h trivial).elim)
  have hSub : survSubalg (ZMod ℓ) (fun _ : ℕ+ ↦ True) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Algebra.mem_bot]
    refine ⟨x.coeff (0, ∅), ?_⟩
    refine ext_coeff fun m ↦ ?_
    by_cases hm : m = (0, ∅)
    · subst hm
      rw [Algebra.algebraMap_eq_smul_one, coeff_smul]
      have h1 : (1 : LangFrobE2Alg (ZMod ℓ)).coeff (0, ∅) = 1 := by
        rw [coeff_eq_toFinsupp, toFinsupp_one, Finsupp.single_eq_same]
      rw [h1, mul_one]
    · have h0 : x.coeff m = 0 := by
        by_contra hne
        have hs := (mem_survSubalg_iff.mp hx) m (mem_support_iff.mpr hne)
        have h1 : m.1 = 0 := Finsupp.support_eq_empty.mp (Finset.eq_empty_iff_forall_notMem.mpr
          fun k hk ↦ hs.1 k hk trivial)
        have h2 : m.2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ hs.2 k hk trivial
        exact hm (Prod.ext h1 h2)
      rw [h0, Algebra.algebraMap_eq_smul_one, coeff_smul]
      have h1 : (1 : LangFrobE2Alg (ZMod ℓ)).coeff m = 0 := by
        rw [coeff_eq_toFinsupp, toFinsupp_one, Finsupp.single_eq_of_ne hm]
      rw [h1, mul_zero]
  have : Nontrivial (LangFrobE2Alg (ZMod ℓ)) := nontrivial_of_ne 1 0 fun h ↦ by
    have h10 := congrArg (fun z : LangFrobE2Alg (ZMod ℓ) ↦ z.coeff (0, ∅)) h
    rw [coeff_eq_toFinsupp, toFinsupp_one, Finsupp.single_eq_same, coeff_zero] at h10
    exact one_ne_zero h10
  refine ⟨⟨e.trans ((Subalgebra.equivOfEq _ _ hSub).trans (Algebra.botEquiv (ZMod ℓ) _))⟩,
    fun n hn ↦ ⟨fun a b ↦ ?_⟩⟩
  apply Subtype.ext
  apply e.injective
  apply Subtype.ext
  have hval : ∀ c : (isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading n,
      (e c.1 : LangFrobE2Alg (ZMod ℓ)) = 0 := fun c ↦ by
    have hdeg : (e c.1 : LangFrobE2Alg (ZMod ℓ)) ∈ totalGrading (ZMod ℓ) n :=
      (cohomologyEquivSurvSubalg_grading (fun k _ ↦ hUnit k) (fun _ h ↦ (h trivial).elim) n
        c.1).mp c.2
    have hmem : (e c.1 : LangFrobE2Alg (ZMod ℓ)) ∈ (⊥ : Subalgebra (ZMod ℓ) _) := hSub ▸ (e c.1).2
    rw [Algebra.mem_bot] at hmem
    obtain ⟨r, hr⟩ := hmem
    rw [← hr] at hdeg ⊢
    by_cases hr0 : r = 0
    · simp [hr0]
    · exfalso
      have hsupp : (0, ∅) ∈ (algebraMap (ZMod ℓ) (LangFrobE2Alg (ZMod ℓ)) r).support := by
        rw [mem_support_iff, Algebra.algebraMap_eq_smul_one, coeff_smul]
        have h1 : (1 : LangFrobE2Alg (ZMod ℓ)).coeff (0, ∅) = 1 := by
          rw [coeff_eq_toFinsupp, toFinsupp_one, Finsupp.single_eq_same]
        rwa [h1, mul_one]
      have h0n := (mem_totalGrading_iff.mp hdeg) (0, ∅) hsupp
      simp [totalDeg_eq, baseDeg_eq, fiberDeg_eq] at h0n
      exact hn h0n.symm
  rw [hval a, hval b]

/-- **Degreewise Finite-Dimensionality of `H^n(FΨ^q; ZMod ℓ)`** for every prime `ℓ ∤ q`
(`\label{prop:lfc-betti}`). -/
theorem finite_langFrobCohomologyGrading {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    (hndvd : ¬ ℓ ∣ q) (n : ℤ) :
    Module.Finite (ZMod ℓ) ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading n) := by
  let e := langFrobCohomologyEquivSurv hq hndvd
  let f : (isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading n →ₗ[ZMod ℓ]
      totalGrading (ZMod ℓ) n :=
    { toFun := fun c ↦ ⟨(e c.1 : LangFrobE2Alg (ZMod ℓ)),
        (langFrobCohomologyEquivSurv_grading hq hndvd n c.1).mp c.2⟩
      map_add' := fun a b ↦ Subtype.ext (by
        change (e.toLinearMap (a.1 + b.1) : LangFrobE2Alg (ZMod ℓ)) =
          (e.toLinearMap a.1 : LangFrobE2Alg (ZMod ℓ)) +
            (e.toLinearMap b.1 : LangFrobE2Alg (ZMod ℓ))
        rw [LinearMap.map_add, Subalgebra.coe_add])
      map_smul' := fun r a ↦ Subtype.ext (by
        change (e.toLinearMap (r • a.1) : LangFrobE2Alg (ZMod ℓ)) =
          r • (e.toLinearMap a.1 : LangFrobE2Alg (ZMod ℓ))
        rw [LinearMap.map_smul, SetLike.val_smul]) }
  have hInj : Function.Injective f := fun a b h ↦ by
    have hval : (f a : LangFrobE2Alg (ZMod ℓ)) = (f b : LangFrobE2Alg (ZMod ℓ)) :=
      congrArg Subtype.val h
    exact Subtype.ext (e.injective (Subtype.ext hval))
  have : Module.Finite (ZMod ℓ) (totalGrading (ZMod ℓ) n) := finite_totalGrading (ZMod ℓ) n
  exact Module.Finite.of_injective f hInj

/-- **Exact Low-Degree Betti Numbers of `H^*(FΨ^q; ZMod ℓ)` (`ℓ ∤ q`)**:
with `r = adamsMulOrder q ℓ hndvd`,
- `H^0 ≃ ZMod ℓ`,
- `H^n = 0` for all `0 < n < 2r - 1`,
- `H^{2r - 1} ≃ ZMod ℓ` (generated by `[e_r]`),
- `H^{2r} ≃ ZMod ℓ` (generated by `[c_r]`)
(`\label{prop:lfc-betti}`). -/
theorem langFrobCohomology_low_degrees {q ℓ : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q) (hndvd : ¬ ℓ ∣ q) :
    let r := adamsMulOrder q ℓ hndvd
    Nonempty ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading 0 ≃ₗ[ZMod ℓ] ZMod ℓ) ∧
      (∀ n : ℕ, 0 < n → n < 2 * r - 1 →
        Subsingleton ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading n)) ∧
      Nonempty ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading
        ((2 * r - 1 : ℕ) : ℤ) ≃ₗ[ZMod ℓ] ZMod ℓ) ∧
      Nonempty ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading
        ((2 * r : ℕ) : ℤ) ≃ₗ[ZMod ℓ] ZMod ℓ) := by
  classical
  intro r
  have hrpos : 1 ≤ r := one_le_adamsMulOrder q ℓ hndvd
  let rP : ℕ+ := ⟨r, hrpos⟩
  have hrP : (rP : ℕ) = r := rfl
  let e := langFrobCohomologyEquivSurv hq hndvd
  let P : ℕ+ → Prop := fun k ↦ ¬ r ∣ (k : ℕ)
  have hOneDim : ∀ (d : ℕ) (m₀ : LangFrobMonom),
      IsSurviving P m₀ → totalDeg m₀ = d →
      (∀ m : LangFrobMonom, IsSurviving P m → totalDeg m = d → m = m₀) →
      Nonempty ((isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading (d : ℤ) ≃ₗ[ZMod ℓ]
        ZMod ℓ) := fun d m₀ hS₀ hd₀ huniq ↦ by
    let φ : (isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading (d : ℤ) →ₗ[ZMod ℓ] ZMod ℓ :=
      { toFun := fun c ↦ (e c.1 : LangFrobE2Alg (ZMod ℓ)).coeff m₀
        map_add' := fun a b ↦ by
          change (e.toLinearMap (a.1 + b.1) : LangFrobE2Alg (ZMod ℓ)).coeff m₀ =
            (e.toLinearMap a.1 : LangFrobE2Alg (ZMod ℓ)).coeff m₀ +
              (e.toLinearMap b.1 : LangFrobE2Alg (ZMod ℓ)).coeff m₀
          rw [LinearMap.map_add, Subalgebra.coe_add, coeff_add]
        map_smul' := fun s a ↦ by
          change (e.toLinearMap (s • a.1) : LangFrobE2Alg (ZMod ℓ)).coeff m₀ =
            s * (e.toLinearMap a.1 : LangFrobE2Alg (ZMod ℓ)).coeff m₀
          rw [LinearMap.map_smul, SetLike.val_smul, coeff_smul] }
    have hInj : Function.Injective φ := fun a b hab ↦ by
      apply Subtype.ext
      apply e.injective
      apply Subtype.ext
      refine ext_coeff fun m ↦ ?_
      by_cases hm : m = m₀
      · subst hm
        exact hab
      · have h0 : ∀ c : (isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading (d : ℤ),
            (e c.1 : LangFrobE2Alg (ZMod ℓ)).coeff m = 0 := fun c ↦ by
          by_contra hne
          have hsupp : m ∈ (e c.1 : LangFrobE2Alg (ZMod ℓ)).support :=
            mem_support_iff.mpr hne
          have hdeg : totalDeg m = d :=
            Int.ofNat.inj
              ((mem_totalGrading_iff.mp ((langFrobCohomologyEquivSurv_grading hq hndvd d c.1).mp
                c.2)) m hsupp)
          exact hm (huniq m (mem_survSubalg_iff.mp (e c.1).2 m hsupp) hdeg)
        rw [h0 a, h0 b]
    have hSurj : Function.Surjective φ := fun s ↦ by
      let y : survSubalg (ZMod ℓ) P :=
        ⟨s • monom (ZMod ℓ) m₀.1 m₀.2, mem_survSubalg_iff.mpr fun m hm ↦ by
          have hm0 : m = m₀ := Finset.mem_singleton.mp
            (support_monom_subset m₀.1 m₀.2 (support_smul hm))
          exact hm0 ▸ hS₀⟩
      have hmem : e.symm y ∈ (isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading (d : ℤ) := by
        rw [langFrobCohomologyEquivSurv_grading]
        change (e (e.symm y) : LangFrobE2Alg (ZMod ℓ)) ∈ totalGrading (ZMod ℓ) (d : ℤ)
        rw [AlgEquiv.apply_symm_apply]
        exact Submodule.smul_mem _ _ (mem_totalGrading_monom _ _ (congrArg Nat.cast hd₀))
      refine ⟨⟨e.symm y, hmem⟩, ?_⟩
      change (e (e.symm y) : LangFrobE2Alg (ZMod ℓ)).coeff m₀ = s
      rw [AlgEquiv.apply_symm_apply]
      change (s • monom (ZMod ℓ) m₀.1 m₀.2).coeff m₀ = s
      rw [coeff_smul]
      have hm1 : (monom (ZMod ℓ) m₀.1 m₀.2).coeff m₀ = 1 := by
        rw [coeff_eq_toFinsupp, toFinsupp_monom, Finsupp.single_eq_same]
      rw [hm1, mul_one]
    exact ⟨LinearEquiv.ofBijective φ ⟨hInj, hSurj⟩⟩
  have hMinIndex : ∀ {m : LangFrobMonom}, IsSurviving P m →
      (∀ k ∈ m.1.support, r ≤ (k : ℕ)) ∧ (∀ k ∈ m.2, r ≤ (k : ℕ)) := fun {m} hS ↦
    ⟨fun k hk ↦ Nat.le_of_dvd k.pos (not_not.mp (hS.1 k hk)),
     fun k hk ↦ Nat.le_of_dvd k.pos (not_not.mp (hS.2 k hk))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hOneDim 0 (0, ∅) ⟨by simp, by simp⟩
      (by simp [totalDeg_eq, baseDeg_eq, fiberDeg_eq]) fun m _ hdeg ↦ ?_
    have htot := (totalDeg_eq m).symm.trans hdeg
    have h1 : m.1 = 0 := by
      ext k
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hle : 2 * (k : ℕ) * m.1 k ≤ baseDeg m := by
        rw [baseDeg_eq]
        exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) * m.1 j)
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      have hkpos : 1 ≤ (k : ℕ) := k.pos
      have hmpos : 1 ≤ m.1 k := Nat.pos_of_ne_zero hne
      nlinarith
    have h2 : m.2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have hle : 2 * (k : ℕ) - 1 ≤ fiberDeg m := by
        rw [fiberDeg_eq]
        exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) - 1) (fun _ _ ↦ Nat.zero_le _) hk
      have hkpos : 1 ≤ (k : ℕ) := k.pos
      omega
    exact Prod.ext h1 h2
  · intro n hn hlt
    refine ⟨fun a b ↦ Subtype.ext (e.injective (Subtype.ext ?_))⟩
    have hz : ∀ c : (isDGAlgebra_langFrobDiff (ZMod ℓ) q).cohomologyGrading n,
        (e c.1 : LangFrobE2Alg (ZMod ℓ)) = 0 := fun c ↦ by
      refine ext_coeff fun m ↦ ?_
      rw [coeff_zero]
      by_contra hne
      have hsupp : m ∈ (e c.1 : LangFrobE2Alg (ZMod ℓ)).support :=
        mem_support_iff.mpr hne
      have hS := mem_survSubalg_iff.mp (e c.1).2 m hsupp
      have hdeg : totalDeg m = n :=
        Int.ofNat.inj
          ((mem_totalGrading_iff.mp ((langFrobCohomologyEquivSurv_grading hq hndvd n c.1).mp
            c.2)) m hsupp)
      have htot := (totalDeg_eq m).symm.trans hdeg
      rcases m.1.support.eq_empty_or_nonempty with ha0 | ⟨k, hk⟩
      · rcases m.2.eq_empty_or_nonempty with hi0 | ⟨k, hk⟩
        · have : totalDeg m = 0 := by
            simp [totalDeg_eq, baseDeg_eq, fiberDeg_eq, Finsupp.support_eq_empty.mp ha0, hi0]
          omega
        · have hle : 2 * (k : ℕ) - 1 ≤ fiberDeg m := by
            rw [fiberDeg_eq]
            exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) - 1)
              (fun _ _ ↦ Nat.zero_le _) hk
          have hkr : r ≤ (k : ℕ) := (hMinIndex hS).2 k hk
          omega
      · have hle : 2 * (k : ℕ) * m.1 k ≤ baseDeg m := by
          rw [baseDeg_eq]
          exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) * m.1 j)
            (fun _ _ ↦ Nat.zero_le _) hk
        have hkr : r ≤ (k : ℕ) := (hMinIndex hS).1 k hk
        have hmk : 1 ≤ m.1 k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        have h2r : 2 * r ≤ baseDeg m := by nlinarith
        omega
    rw [hz a, hz b]
  · refine hOneDim (2 * r - 1) (0, {rP})
      ⟨by simp, fun k hk ↦ by
        rw [Finset.mem_singleton.mp hk]
        exact not_not.mpr dvd_rfl⟩
      (by simp [totalDeg_eq, baseDeg_eq, fiberDeg_eq, hrP]) fun m hS hdeg ↦ ?_
    have htot := (totalDeg_eq m).symm.trans hdeg
    have h1 : m.1 = 0 := by
      ext k
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hle : 2 * (k : ℕ) * m.1 k ≤ baseDeg m := by
        rw [baseDeg_eq]
        exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) * m.1 j)
          (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      have hkr : r ≤ (k : ℕ) := (hMinIndex hS).1 k (Finsupp.mem_support_iff.mpr hne)
      have hmk : 1 ≤ m.1 k := Nat.pos_of_ne_zero hne
      have h2r : 2 * r ≤ baseDeg m := by nlinarith
      omega
    have h2 : m.2 = {rP} := by
      have hne : m.2.Nonempty := by
        by_contra hemp
        have hi0 := Finset.not_nonempty_iff_eq_empty.mp hemp
        have : totalDeg m = 0 := by simp [totalDeg_eq, baseDeg_eq, fiberDeg_eq, h1, hi0]
        omega
      obtain ⟨k, hk⟩ := hne
      have hkr : r ≤ (k : ℕ) := (hMinIndex hS).2 k hk
      have hle : 2 * (k : ℕ) - 1 ≤ fiberDeg m := by
        rw [fiberDeg_eq]
        exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) - 1) (fun _ _ ↦ Nat.zero_le _) hk
      have hkeq : k = rP := PNat.eq <| by
        rw [hrP]
        omega
      subst hkeq
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hj
        by_contra hne'
        have hpair : (2 * r - 1) + (2 * (j : ℕ) - 1) ≤ fiberDeg m := by
          have hsub : ({rP, j} : Finset ℕ+) ⊆ m.2 := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hk
            · exact (Finset.mem_singleton.mp hx) ▸ hj
          have hsum := Finset.sum_le_sum_of_subset (f := fun x : ℕ+ ↦ 2 * (x : ℕ) - 1) hsub
          rw [Finset.sum_pair (Ne.symm hne')] at hsum
          rw [fiberDeg_eq]
          exact hsum
        have hjr : r ≤ (j : ℕ) := (hMinIndex hS).2 j hj
        omega
      · rintro rfl
        exact hk
    exact Prod.ext h1 h2
  · refine hOneDim (2 * r) (Finsupp.single rP 1, ∅)
      ⟨fun k hk ↦ by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hk)]
        exact not_not.mpr dvd_rfl, by simp⟩
      (by simp [totalDeg_eq, baseDeg_eq, fiberDeg_eq, hrP]) fun m hS hdeg ↦ ?_
    have htot := (totalDeg_eq m).symm.trans hdeg
    have h2 : m.2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ by
      have hcard1 : m.2.card = 1 → False := fun hc1 ↦ by
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc1
        have hfib : fiberDeg m = 2 * (j : ℕ) - 1 := by simp [fiberDeg_eq, hj]
        obtain ⟨t, ht⟩ := baseDeg_even m
        have := j.pos
        omega
      have hcard2 : 2 ≤ m.2.card → False := fun hc2 ↦ by
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < m.2.card)
        have hsub : ({a, b} : Finset ℕ+) ⊆ m.2 := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ha
          · exact (Finset.mem_singleton.mp hx) ▸ hb
        have hsum := Finset.sum_le_sum_of_subset (f := fun x : ℕ+ ↦ 2 * (x : ℕ) - 1) hsub
        rw [Finset.sum_pair hab, ← fiberDeg_eq] at hsum
        have har : r ≤ (a : ℕ) := (hMinIndex hS).2 a ha
        have hbr : r ≤ (b : ℕ) := (hMinIndex hS).2 b hb
        have hne_both : a ≠ rP ∨ b ≠ rP := by
          by_contra hboth
          push Not at hboth
          exact hab (hboth.1.trans hboth.2.symm)
        have hstrict : 2 * r < (a : ℕ) + (b : ℕ) := by
          rcases hne_both with hna | hnb
          · have h2r : 2 * r ≤ (a : ℕ) := by
              obtain ⟨c, hc⟩ := not_not.mp (hS.2 a ha)
              have hc2' : 2 ≤ c := by
                by_contra hc1
                have : c = 0 ∨ c = 1 := by omega
                rcases this with rfl | rfl
                · have := a.pos
                  omega
                · exact hna (PNat.eq <| by
                    rw [hrP]
                    omega)
              nlinarith
            omega
          · have h2r : 2 * r ≤ (b : ℕ) := by
              obtain ⟨c, hc⟩ := not_not.mp (hS.2 b hb)
              have hc2' : 2 ≤ c := by
                by_contra hc1
                have : c = 0 ∨ c = 1 := by omega
                rcases this with rfl | rfl
                · have := b.pos
                  omega
                · exact hnb (PNat.eq <| by
                    rw [hrP]
                    omega)
              nlinarith
            omega
        omega
      have hpos : 1 ≤ m.2.card := Finset.one_le_card.mpr ⟨k, hk⟩
      by_cases hc : m.2.card = 1
      · exact hcard1 hc
      · exact hcard2 (by omega)
    have h1 : m.1 = Finsupp.single rP 1 := by
      have hb : baseDeg m = 2 * r := by
        have hfib0 : fiberDeg m = 0 := by simp [fiberDeg_eq, h2]
        omega
      have hne : m.1.support.Nonempty := by
        by_contra hemp
        have ha0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
        have : baseDeg m = 0 := by simp [baseDeg_eq, ha0]
        omega
      obtain ⟨k, hk⟩ := hne
      have hle : 2 * (k : ℕ) * m.1 k ≤ 2 * r := by
        rw [← hb, baseDeg_eq]
        exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) * m.1 j)
          (fun _ _ ↦ Nat.zero_le _) hk
      have hkr : r ≤ (k : ℕ) := (hMinIndex hS).1 k hk
      have hmk : 1 ≤ m.1 k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
      have hkeq : k = rP := PNat.eq <| by
        rw [hrP]
        nlinarith
      have hm1 : m.1 rP = 1 := by
        subst hkeq
        nlinarith
      ext j
      by_cases hj : j = rP
      · subst hj
        simp [hm1]
      · rw [Finsupp.single_eq_of_ne hj]
        by_contra hne'
        have hsub : ({rP, j} : Finset ℕ+) ⊆ m.1.support := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hkeq ▸ hk
          · exact (Finset.mem_singleton.mp hx) ▸ Finsupp.mem_support_iff.mpr hne'
        have hsum := Finset.sum_le_sum_of_subset (f := fun x : ℕ+ ↦ 2 * (x : ℕ) * m.1 x) hsub
        have hbase : ∑ x ∈ m.1.support, 2 * (x : ℕ) * m.1 x = 2 * r := by
          rw [← hb, baseDeg_eq, Finsupp.sum]
        rw [Finset.sum_pair (Ne.symm hj), hm1, hrP, hbase] at hsum
        have hjr : r ≤ (j : ℕ) := (hMinIndex hS).1 j (Finsupp.mem_support_iff.mpr hne')
        have hmj : 1 ≤ m.1 j := Nat.pos_of_ne_zero hne'
        nlinarith
    exact Prod.ext h1 h2

/-! ### 2. Base-Degree Serre Spectral Sequence Pages and Transgression -/

/-- Index predicate of generators already contracted before page `s` (`2k < s` and `r ∤ k`)
(`\label{def:lfc-ss}`). -/
def ssContractedBefore (q ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q) (s : ℕ) (k : ℕ+) : Prop :=
  2 * (k : ℕ) < s ∧ ¬ adamsMulOrder q ℓ hndvd ∣ (k : ℕ)

/-- The `s`-th page `E_s` of the mod-`ℓ` Serre / Eilenberg–Moore spectral sequence of `FΨ^q`
(`s ≥ 2`), realized as the surviving bigraded subalgebra after transgressions of degree `< s`
(`\label{def:lfc-ss}`). -/
abbrev langFrobSSPage (q ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q) (s : ℕ) :
    Subalgebra (ZMod ℓ) (LangFrobE2Alg (ZMod ℓ)) :=
  survSubalg (ZMod ℓ) (ssContractedBefore q ℓ hndvd s)

/-- The page-`s` differential `d_s` on `LangFrobE2Alg (ZMod ℓ)` (nonvanishing only at even page
`s = 2k`, where it acts as transgression `e_k ↦ (q^k - 1) c_k` shifting bidegree by
`(+2k, -(2k - 1))`) (`\label{def:lfc-ss}`). -/
def langFrobPageDiff (q ℓ s : ℕ) : LangFrobE2Alg (ZMod ℓ) →ₗ[ZMod ℓ] LangFrobE2Alg (ZMod ℓ) :=
  diffWith fun k ↦ if 2 * (k : ℕ) = s then ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) else 0

/-- **`E_2`-Page Identification**: on page `s = 2`, no transgression has occurred yet, so
`langFrobSSPage q ℓ hndvd 2 = ⊤`, identifying `E_2` with
`(ZMod ℓ)[c_1, c_2, …] ⊗ Λ(e_1, e_2, …)` (`\label{thm:lfc-ss-transgression}`). -/
theorem langFrobSSPage_two (q ℓ : ℕ) [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q) :
    langFrobSSPage q ℓ hndvd 2 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [mem_survSubalg_iff]
  intro m _
  exact ⟨fun k _ h ↦ by
    have := k.pos
    have := h.1
    omega,
    fun k _ h ↦ by
    have := k.pos
    have := h.1
    omega⟩

/-- **Page-`2k` Transgression Formula**:
on page `s = 2k`, `d_{2k}(e_k) = (q^k - 1) c_k = adamsOrder q k • c_k`, while `d_s(e_k) = 0` for
every page `s ≠ 2k` (`\label{thm:lfc-ss-transgression}`). -/
theorem langFrobPageDiff_eGen (q ℓ : ℕ) (k : ℕ+) :
    langFrobPageDiff q ℓ (2 * (k : ℕ)) (eGen (ZMod ℓ) k) =
      ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) • cGen (ZMod ℓ) k ∧
      ∀ s : ℕ, s ≠ 2 * (k : ℕ) → langFrobPageDiff q ℓ s (eGen (ZMod ℓ) k) = 0 := by
  refine ⟨?_, fun s hs ↦ ?_⟩
  · simp [langFrobPageDiff]
  · simp [langFrobPageDiff, Ne.symm hs]

/-- **Page-`s` Bidegree Shift**: for every `x ∈ bidegPiece (ZMod ℓ) p t` and every `s : ℕ`,
`d_s(x) ∈ bidegPiece (ZMod ℓ) (p + s) (t + 1 - s)` (`\label{thm:lfc-ss-transgression}`). -/
theorem langFrobPageDiff_bideg {q ℓ s p t : ℕ} {x : LangFrobE2Alg (ZMod ℓ)}
    (hx : x ∈ bidegPiece (ZMod ℓ) p t) :
    langFrobPageDiff q ℓ s x ∈ bidegPiece (ZMod ℓ) (p + s) (t + 1 - s) := by
  classical
  rw [← sum_monom_eq x, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  rw [map_smul, langFrobPageDiff, diffWith_monom]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk ↦ ?_)
  by_cases hs : 2 * (k : ℕ) = s
  · simp only [hs, ↓reduceIte]
    have hsm : ((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) •
        monom (ZMod ℓ) (m.1 + Finsupp.single k 1) (m.2.erase k) ∈
        bidegPiece (ZMod ℓ) (p + s) (t + 1 - s) := by
      refine Submodule.smul_mem _ _ ?_
      have hb : baseDeg (m.1 + Finsupp.single k 1, m.2.erase k) = p + s := by
        rw [baseDeg_add m.1 (Finsupp.single k 1) (m.2.erase k) m.2,
          (mem_bidegPiece_iff.mp hx m hm).1, ← hs]
        simp [baseDeg_eq]
      have hf : fiberDeg (m.1 + Finsupp.single k 1, m.2.erase k) = t + 1 - s := by
        have hstep : fiberDeg (m.1 + Finsupp.single k 1, m.2.erase k) + (2 * (k : ℕ) - 1) =
            fiberDeg m := by
          rw [fiberDeg_eq, fiberDeg_eq, add_comm]
          exact Finset.add_sum_erase m.2 (fun j ↦ 2 * (j : ℕ) - 1) hk
        have hmt := (mem_bidegPiece_iff.mp hx m hm).2
        have hkpos := k.pos
        omega
      rw [← hb, ← hf]
      exact mem_bidegPiece_monom _ _
    have hunit : extPosSign m.2 k •
        (((adamsOrder q (k : ℕ) : ℕ) : ZMod ℓ) •
          monom (ZMod ℓ) (m.1 + Finsupp.single k 1) (m.2.erase k)) ∈
        bidegPiece (ZMod ℓ) (p + s) (t + 1 - s) := by
      rw [Units.smul_def, ← Int.cast_smul_eq_zsmul (ZMod ℓ)]
      exact Submodule.smul_mem _ _ hsm
    exact hunit
  · simp only [hs, ↓reduceIte, zero_smul, smul_zero]
    exact zero_mem _

/-- **Finite-Stage Stabilization to `E_∞`**:
in total degree `n`, for every page `s > n + 1`, the `s`-th page `langFrobSSPage q ℓ hndvd s`
coincides with the `E_∞` surviving subalgebra of `H^n(FΨ^q; ZMod ℓ)`
(`\label{thm:lfc-ss-transgression}`). -/
theorem langFrobSS_stabilizes {q ℓ : ℕ} [Fact ℓ.Prime] (hndvd : ¬ ℓ ∣ q)
    {n s : ℕ} (hs : n + 1 < s) (x : LangFrobE2Alg (ZMod ℓ)) (hx : x ∈ totalGrading (ZMod ℓ) n) :
    x ∈ langFrobSSPage q ℓ hndvd s ↔
      x ∈ survSubalg (ZMod ℓ) (fun k : ℕ+ ↦ ¬ adamsMulOrder q ℓ hndvd ∣ (k : ℕ)) := by
  rw [mem_survSubalg_iff, mem_survSubalg_iff]
  constructor
  · intro hxs m hm
    have hdeg : totalDeg m = n := Int.ofNat.inj ((mem_totalGrading_iff.mp hx) m hm)
    have htot := (totalDeg_eq m).symm.trans hdeg
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hle : 2 * (k : ℕ) ≤ n := by
        have h1 : 2 * (k : ℕ) * m.1 k ≤ baseDeg m := by
          rw [baseDeg_eq]
          exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) * m.1 j)
            (fun _ _ ↦ Nat.zero_le _) hk
        have hmk : 1 ≤ m.1 k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
        nlinarith
      intro hnd
      exact (hxs m hm).1 k hk ⟨by omega, hnd⟩
    · have hle : 2 * (k : ℕ) - 1 ≤ n := by
        have h1 : 2 * (k : ℕ) - 1 ≤ fiberDeg m := by
          rw [fiberDeg_eq]
          exact Finset.single_le_sum (f := fun j : ℕ+ ↦ 2 * (j : ℕ) - 1)
            (fun _ _ ↦ Nat.zero_le _) hk
        omega
      intro hnd
      exact (hxs m hm).2 k hk ⟨by omega, hnd⟩
  · intro hxinf m hm
    exact ⟨fun k hk h ↦ (hxinf m hm).1 k hk h.2, fun k hk h ↦ (hxinf m hm).2 k hk h.2⟩

end ModLCohomology

/-! ### 3. Topological Lang–Frobenius Homotopy Pullback Fibration `ΩB → FΨ → B` -/

section TopologicalLangFrobenius

variable {B : Type*} [TopologicalSpace B]

/-- The **Lang–Frobenius homotopy fiber** `FΨ = {(b, γ) ∈ B × C(I, B) | γ(0) = b, γ(1) = ψ(b)}`
of an endomorphism `ψ : C(B, B)` (`\label{def:lfc-top-pullback}`). -/
@[ext]
structure LangFrobeniusPullback (ψ : C(B, B)) where
  /-- Base point `b ∈ B`. -/
  base : B
  /-- Path `γ : C(I, B)` from `b` to `ψ b`. -/
  path : C(I, B)
  /-- Starting endpoint condition `γ(0) = b`. -/
  source_eq : path 0 = base
  /-- Terminal endpoint condition `γ(1) = ψ b`. -/
  target_eq : path 1 = ψ base

instance (ψ : C(B, B)) : TopologicalSpace (LangFrobeniusPullback ψ) :=
  TopologicalSpace.induced (fun p : LangFrobeniusPullback ψ ↦ (p.base, p.path)) inferInstance

private lemma isInducing_langFrobeniusPullback_toProd (ψ : C(B, B)) :
    Topology.IsInducing (fun p : LangFrobeniusPullback ψ ↦ (p.base, p.path)) :=
  ⟨rfl⟩

@[fun_prop] theorem continuous_langFrobeniusPullback_base (ψ : C(B, B)) :
    Continuous (LangFrobeniusPullback.base (ψ := ψ)) :=
  continuous_fst.comp (isInducing_langFrobeniusPullback_toProd ψ).continuous

@[fun_prop] theorem continuous_langFrobeniusPullback_path (ψ : C(B, B)) :
    Continuous (LangFrobeniusPullback.path (ψ := ψ)) :=
  continuous_snd.comp (isInducing_langFrobeniusPullback_toProd ψ).continuous

private lemma continuous_langFrobeniusPullback_mk {Y : Type*} [TopologicalSpace Y] {ψ : C(B, B)}
    {f : Y → LangFrobeniusPullback ψ}
    (hb : Continuous fun y ↦ (f y).base) (hp : Continuous fun y ↦ (f y).path) :
    Continuous f :=
  (isInducing_langFrobeniusPullback_toProd ψ).continuous_iff.mpr (hb.prodMk hp)

/-- Projection `LangFrobeniusPullback ψ → B` sending `(b, γ) ↦ b`
(`\label{def:lfc-top-pullback}`). -/
def langFrobeniusProj (ψ : C(B, B)) : C(LangFrobeniusPullback ψ, B) :=
  ⟨LangFrobeniusPullback.base, continuous_langFrobeniusPullback_base ψ⟩

@[simp] theorem langFrobeniusProj_apply (ψ : C(B, B)) (p : LangFrobeniusPullback ψ) :
    langFrobeniusProj ψ p = p.base := by rfl

private def doubleExtendPath (α γ β : C(I, B)) (s u : I) : B :=
  let r : ℝ := (1 + 2 * (s : ℝ)) * (u : ℝ)
  if r ≤ s then IccExtend zero_le_one α ((s : ℝ) - r)
  else if r ≤ (s : ℝ) + 1 then IccExtend zero_le_one γ (r - s)
  else IccExtend zero_le_one β (r - (s : ℝ) - 1)

private lemma continuous_doubleExtendPath {Y : Type*} [TopologicalSpace Y]
    {α γ β : Y → C(I, B)} (hα : Continuous α) (hγ : Continuous γ) (hβ : Continuous β)
    (h1 : ∀ y, α y 0 = γ y 0) (h2 : ∀ y, γ y 1 = β y 0)
    {s u : Y → I} (hs : Continuous s) (hu : Continuous u) :
    Continuous fun y ↦ doubleExtendPath (α y) (γ y) (β y) (s y) (u y) := by
  have hα' : Continuous fun q : Y × I ↦ α q.1 q.2 := by fun_prop
  have hγ' : Continuous fun q : Y × I ↦ γ q.1 q.2 := by fun_prop
  have hβ' : Continuous fun q : Y × I ↦ β q.1 q.2 := by fun_prop
  refine Continuous.if_le (Continuous.IccExtend hα' (by fun_prop))
    (Continuous.if_le (Continuous.IccExtend hγ' (by fun_prop))
      (Continuous.IccExtend hβ' (by fun_prop)) (by fun_prop) (by fun_prop) fun y hy ↦ ?_)
    (by fun_prop) (by fun_prop) fun y hy ↦ ?_
  · have hsub1 : (1 + 2 * (s y : ℝ)) * (u y : ℝ) - (s y : ℝ) = 1 := by linarith
    rw [hsub1, sub_self, IccExtend_right, IccExtend_left]
    exact h2 y
  · have hsub1 : (s y : ℝ) - (1 + 2 * (s y : ℝ)) * (u y : ℝ) = 0 := by linarith
    have hsub2 : (1 + 2 * (s y : ℝ)) * (u y : ℝ) - (s y : ℝ) = 0 := by linarith
    have hle : (1 + 2 * (s y : ℝ)) * (u y : ℝ) ≤ (s y : ℝ) + 1 := by linarith
    simp only [hle, ↓reduceIte, hsub1, hsub2, IccExtend_left]
    exact h1 y

/-- **Fibration Theorem for `LangFrobeniusPullback ψ`**:
the projection `LangFrobeniusPullback ψ → B` admits an explicit lifting function and is therefore
a Hurewicz (hence Serre) fibration (`\label{thm:lfc-top-fibration}`). -/
def langFrobeniusProjLiftingFunction (ψ : C(B, B)) : LiftingFunction (langFrobeniusProj ψ) where
  toContinuousMap := ContinuousMap.curry
    { toFun q :=
        { base := q.1.val.2 q.2
          path := ⟨doubleExtendPath q.1.val.2 q.1.val.1.path (ψ.comp q.1.val.2) q.2,
            continuous_doubleExtendPath
              (α := fun _ : I ↦ q.1.val.2) (γ := fun _ : I ↦ q.1.val.1.path)
              (β := fun _ : I ↦ ψ.comp q.1.val.2)
              continuous_const continuous_const continuous_const
              (fun _ ↦ q.1.property.trans q.1.val.1.source_eq.symm)
              (fun _ ↦ q.1.val.1.target_eq.trans (congrArg (⇑ψ) q.1.property.symm))
              continuous_const continuous_id⟩
          source_eq := by
            simp only [doubleExtendPath, ContinuousMap.coe_mk, Set.Icc.coe_zero, mul_zero,
              q.2.2.1, ↓reduceIte, sub_zero, IccExtend_val]
          target_eq := by
            have hs0 : (0 : ℝ) ≤ (q.2 : ℝ) := q.2.2.1
            by_cases hqz : (q.2 : ℝ) = 0
            · have hq0 : q.2 = 0 := Subtype.ext hqz
              rw [hq0]
              have hlt : ¬ ((1 : ℝ) ≤ 0) := by norm_num
              simp only [doubleExtendPath, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one,
                mul_zero, add_zero, mul_one, hlt, ↓reduceIte, zero_add, le_refl, sub_zero,
                IccExtend_right]
              exact q.1.val.1.target_eq.trans (congrArg (⇑ψ) q.1.property.symm)
            · have hpos : 0 < (q.2 : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hqz)
              have hle1 : ¬ (1 + 2 * (q.2 : ℝ) ≤ (q.2 : ℝ)) := by linarith
              have hle2 : ¬ (1 + 2 * (q.2 : ℝ) ≤ (q.2 : ℝ) + 1) := by linarith
              simp only [doubleExtendPath, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one, hle1,
                ↓reduceIte, hle2]
              have heq : 1 + 2 * (q.2 : ℝ) - (q.2 : ℝ) - 1 = (q.2 : ℝ) := by ring
              rw [heq, IccExtend_val]
              rfl }
      continuous_toFun := by
        refine continuous_langFrobeniusPullback_mk (by fun_prop) ?_
        refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
        exact continuous_doubleExtendPath (by fun_prop) (by fun_prop) (by fun_prop)
          (fun q ↦ q.1.1.property.trans q.1.1.val.1.source_eq.symm)
          (fun q ↦ q.1.1.val.1.target_eq.trans (congrArg (⇑ψ) q.1.1.property.symm))
          (by fun_prop) (by fun_prop) }
  apply_zero' x := by
    refine LangFrobeniusPullback.ext x.property (ContinuousMap.ext fun u ↦ ?_)
    change doubleExtendPath x.val.2 x.val.1.path (ψ.comp x.val.2) 0 u = x.val.1.path u
    have hu0 : (0 : ℝ) ≤ (u : ℝ) := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    by_cases huz : (u : ℝ) = 0
    · have hu : u = 0 := Subtype.ext huz
      subst hu
      simp only [doubleExtendPath, Set.Icc.coe_zero, mul_zero, add_zero, le_refl, ↓reduceIte,
        sub_self, IccExtend_left]
      exact x.property.trans x.val.1.source_eq.symm
    · have hpos : 0 < (u : ℝ) := lt_of_le_of_ne hu0 (Ne.symm huz)
      have hle1 : ¬ ((u : ℝ) ≤ 0) := by linarith
      have hle2 : (u : ℝ) ≤ 0 + 1 := by linarith
      simp only [doubleExtendPath, Set.Icc.coe_zero, mul_zero, add_zero, one_mul, hle1, ↓reduceIte,
        hle2, sub_zero, IccExtend_val]
  comp_apply' x := by
    ext s
    rfl

theorem isHurewiczFibration_langFrobeniusProj (ψ : C(B, B)) :
    IsHurewiczFibration (langFrobeniusProj ψ) :=
  (langFrobeniusProjLiftingFunction ψ).isHurewiczFibration

/-- **Loop-Space Strict Fiber of `LangFrobeniusPullback ψ`**:
for any fixed point `b₀` of `ψ` (`ψ b₀ = b₀`), the strict fiber of `langFrobeniusProj ψ` over `b₀`
is homeomorphic to the loop space `Path b₀ b₀` (`\label{thm:lfc-top-fibration}`). -/
def langFrobeniusFiberHomeomorphLoopSpace (ψ : C(B, B)) {b₀ : B} (hb₀ : ψ b₀ = b₀) :
    {p : LangFrobeniusPullback ψ // langFrobeniusProj ψ p = b₀} ≃ₜ Path b₀ b₀ where
  toFun p :=
    { toContinuousMap := p.1.path
      source' := p.1.source_eq.trans p.2
      target' := p.1.target_eq.trans ((congrArg (⇑ψ) p.2).trans hb₀) }
  invFun γ :=
    ⟨⟨b₀, γ.toContinuousMap, γ.source, γ.target.trans hb₀.symm⟩, rfl⟩
  left_inv p := Subtype.ext (LangFrobeniusPullback.ext p.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun :=
    continuous_induced_rng.mpr
      ((continuous_langFrobeniusPullback_path ψ).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_langFrobeniusPullback_mk continuous_const ?_
    exact continuous_induced_dom

private def langPrependPath (δ γ : C(I, B)) (s u : I) : B :=
  if (1 + (s : ℝ)) * (u : ℝ) ≤ (s : ℝ) then
    IccExtend zero_le_one δ ((s : ℝ) - (1 + (s : ℝ)) * (u : ℝ))
  else IccExtend zero_le_one γ ((1 + (s : ℝ)) * (u : ℝ) - (s : ℝ))

private lemma continuous_langPrependPath {Y : Type*} [TopologicalSpace Y]
    {δ γ : Y → C(I, B)} (hδ : Continuous δ) (hγ : Continuous γ) (h : ∀ y, δ y 0 = γ y 0)
    {s u : Y → I} (hs : Continuous s) (hu : Continuous u) :
    Continuous fun y ↦ langPrependPath (δ y) (γ y) (s y) (u y) := by
  have hδ' : Continuous fun q : Y × I ↦ δ q.1 q.2 := by fun_prop
  have hγ' : Continuous fun q : Y × I ↦ γ q.1 q.2 := by fun_prop
  refine Continuous.if_le (Continuous.IccExtend hδ' (by fun_prop))
    (Continuous.IccExtend hγ' (by fun_prop)) (by fun_prop) (by fun_prop) fun y hy ↦ ?_
  rw [hy, sub_self, IccExtend_left, IccExtend_left]
  exact h y

private lemma langPrependPath_zero_left {δ γ : C(I, B)} (h : δ 0 = γ 0) (u : I) :
    langPrependPath δ γ 0 u = γ u := by
  by_cases hu : (u : ℝ) ≤ 0
  · have hu0 : u = 0 := Subtype.ext (le_antisymm hu u.2.1)
    subst hu0
    simp [langPrependPath, IccExtend_left, h]
  · simp only [langPrependPath, Set.Icc.coe_zero, add_zero, one_mul, hu, ↓reduceIte, sub_zero,
      IccExtend_val]

private lemma langPrependPath_zero_right (δ γ : C(I, B)) (s : I) :
    langPrependPath δ γ s 0 = δ s := by
  simp only [langPrependPath, Set.Icc.coe_zero, mul_zero, s.2.1, ↓reduceIte, sub_zero,
    IccExtend_val]

private lemma langPrependPath_one_right (δ γ : C(I, B)) (s : I) :
    langPrependPath δ γ s 1 = γ 1 := by
  have hnot : ¬ ((1 + (s : ℝ)) * ((1 : I) : ℝ) ≤ (s : ℝ)) := by
    simp only [Set.Icc.coe_one, mul_one]
    linarith
  have heq : (1 + (s : ℝ)) * ((1 : I) : ℝ) - (s : ℝ) = 1 := by
    simp only [Set.Icc.coe_one, mul_one]
    ring
  simp only [langPrependPath, hnot, ↓reduceIte, heq, IccExtend_right]
  rfl

/-- **Diagonal Homotopy Pullback Identification**:
`LangFrobeniusPullback ψ` is homotopy equivalent to `HomotopyPullback Δ (1, ψ)`, where
`Δ(b) = (b, b)` and `(1, ψ)(b) = (b, ψ b)` (`\label{thm:lfc-top-fibration}`). -/
def langFrobeniusPullbackHomotopyEquivDiagonal (ψ : C(B, B)) :
    LangFrobeniusPullback ψ ≃ₕ
      HomotopyPullback ((ContinuousMap.id B).prodMk (ContinuousMap.id B))
        ((ContinuousMap.id B).prodMk ψ) where
  toFun :=
    ⟨fun p ↦ ⟨(p.base, p.base, (ContinuousMap.const I p.base).prodMk p.path),
        Prod.ext rfl p.source_eq, Prod.ext rfl p.target_eq⟩,
      ((continuous_langFrobeniusPullback_base ψ).prodMk
        ((continuous_langFrobeniusPullback_base ψ).prodMk
          (ContinuousMap.continuous_of_continuous_uncurry _
            (((continuous_langFrobeniusPullback_base ψ).comp continuous_fst).prodMk
              (((continuous_langFrobeniusPullback_path ψ).comp continuous_fst).eval
                continuous_snd))))).subtype_mk fun p ↦ ⟨Prod.ext rfl p.source_eq,
          Prod.ext rfl p.target_eq⟩⟩
  invFun :=
    ⟨fun q ↦
        { base := q.1.2.1
          path := ⟨fun t ↦ langPrependPath (ContinuousMap.fst.comp q.1.2.2)
              (ContinuousMap.snd.comp q.1.2.2) 1 t,
            continuous_langPrependPath continuous_const continuous_const
              (fun _ ↦ (congrArg Prod.fst q.2.1).trans (congrArg Prod.snd q.2.1).symm)
              continuous_const continuous_id⟩
          source_eq := (langPrependPath_zero_right _ _ 1).trans (congrArg Prod.fst q.2.2)
          target_eq := (langPrependPath_one_right _ _ 1).trans (congrArg Prod.snd q.2.2) },
      continuous_langFrobeniusPullback_mk continuous_subtype_val.snd.fst
        (ContinuousMap.continuous_of_continuous_uncurry _
          (continuous_langPrependPath
            (ContinuousMap.continuous_postcomp ContinuousMap.fst |>.comp
              (continuous_subtype_val.snd.snd.comp continuous_fst))
            (ContinuousMap.continuous_postcomp ContinuousMap.snd |>.comp
              (continuous_subtype_val.snd.snd.comp continuous_fst))
            (fun q ↦ (congrArg Prod.fst q.1.2.1).trans (congrArg Prod.snd q.1.2.1).symm)
            continuous_const continuous_snd))⟩
  left_inv := by
    refine ⟨{
      toFun sq :=
        { base := sq.2.base
          path := ⟨fun t ↦ langPrependPath (ContinuousMap.const I sq.2.base) sq.2.path (σ sq.1) t,
            continuous_langPrependPath continuous_const continuous_const
              (fun _ ↦ sq.2.source_eq.symm) continuous_const continuous_id⟩
          source_eq := langPrependPath_zero_right _ _ _
          target_eq := (langPrependPath_one_right _ _ _).trans sq.2.target_eq }
      continuous_toFun := by
        refine continuous_langFrobeniusPullback_mk ?_ ?_
        · dsimp only
          exact (continuous_langFrobeniusPullback_base ψ).comp continuous_snd
        · exact ContinuousMap.continuous_of_continuous_uncurry _
            (continuous_langPrependPath
              (ContinuousMap.continuous_const'.comp
                ((continuous_langFrobeniusPullback_base ψ).comp
                  (continuous_snd.comp continuous_fst)))
              ((continuous_langFrobeniusPullback_path ψ).comp (continuous_snd.comp continuous_fst))
              (fun q ↦ q.1.2.source_eq.symm)
              (unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst))
              continuous_snd)
      map_zero_left p := by
        refine LangFrobeniusPullback.ext rfl (ContinuousMap.ext fun u ↦ ?_)
        change langPrependPath (ContinuousMap.const I p.base) p.path (σ 0) u =
          langPrependPath (ContinuousMap.const I p.base) p.path 1 u
        rw [unitInterval.symm_zero]
      map_one_left p := by
        refine LangFrobeniusPullback.ext rfl (ContinuousMap.ext fun u ↦ ?_)
        change langPrependPath (ContinuousMap.const I p.base) p.path (σ 1) u = p.path u
        rw [unitInterval.symm_one]
        exact langPrependPath_zero_left p.source_eq.symm u }⟩
  right_inv := by
    refine ⟨{
      toFun sq :=
        let s : I := σ sq.1
        let q := sq.2
        ⟨((q.1.2.2 s).1, q.1.2.1,
          ⟨fun u ↦ ((q.1.2.2 ⟨(s : ℝ) + (1 - (s : ℝ)) * (u : ℝ), by
              have hs0 : (0 : ℝ) ≤ s := s.2.1
              have hs1 : (s : ℝ) ≤ 1 := s.2.2
              have hu0 : (0 : ℝ) ≤ u := u.2.1
              have hu1 : (u : ℝ) ≤ 1 := u.2.2
              exact ⟨by nlinarith, by nlinarith⟩⟩).1,
            langPrependPath (ContinuousMap.fst.comp q.1.2.2)
              (ContinuousMap.snd.comp q.1.2.2) s u),
            (continuous_fst.comp (q.1.2.2.continuous.comp (by fun_prop))).prodMk
              (continuous_langPrependPath continuous_const continuous_const
                (fun _ ↦ (congrArg Prod.fst q.2.1).trans (congrArg Prod.snd q.2.1).symm)
                continuous_const continuous_id)⟩),
          ⟨Prod.ext (by
              have h0 : (⟨(s : ℝ) + (1 - (s : ℝ)) * ((0 : I) : ℝ), by simp⟩ : I) = s :=
                Subtype.ext (by simp)
              change (q.1.2.2 _).1 = (q.1.2.2 s).1
              rw [h0])
            (by
              simpa using langPrependPath_zero_right
                (ContinuousMap.fst.comp q.1.2.2) (ContinuousMap.snd.comp q.1.2.2) s),
           Prod.ext (by
              have h1 : (⟨(s : ℝ) + (1 - (s : ℝ)) * ((1 : I) : ℝ), by
                  simp⟩ : I) = 1 :=
                Subtype.ext (by simp)
              change (q.1.2.2 _).1 = q.1.2.1
              rw [h1]
              exact congrArg Prod.fst q.2.2)
            ((langPrependPath_one_right _ _ s).trans (congrArg Prod.snd q.2.2))⟩⟩
      continuous_toFun := by
        have hs : Continuous fun sq : I ×
            HomotopyPullback ((ContinuousMap.id B).prodMk (ContinuousMap.id B))
              ((ContinuousMap.id B).prodMk ψ) ↦ σ sq.1 :=
          unitInterval.continuous_symm.comp continuous_fst
        have hpath : Continuous fun sq : I ×
            HomotopyPullback ((ContinuousMap.id B).prodMk (ContinuousMap.id B))
              ((ContinuousMap.id B).prodMk ψ) ↦ sq.2.1.2.2 :=
          continuous_subtype_val.snd.snd.comp continuous_snd
        refine ((continuous_fst.comp (hpath.eval hs)).prodMk
          ((continuous_subtype_val.snd.fst.comp continuous_snd).prodMk
            (ContinuousMap.continuous_of_continuous_uncurry _ ?_))).subtype_mk _
        refine (continuous_fst.comp ((hpath.comp continuous_fst).eval ?_)).prodMk ?_
        · refine Continuous.subtype_mk ?_ _
          exact ((continuous_subtype_val.comp (hs.comp continuous_fst)).add
            ((continuous_const.sub (continuous_subtype_val.comp (hs.comp continuous_fst))).mul
              (continuous_subtype_val.comp continuous_snd)))
        · exact continuous_langPrependPath
            (ContinuousMap.continuous_postcomp ContinuousMap.fst |>.comp
              (hpath.comp continuous_fst))
            (ContinuousMap.continuous_postcomp ContinuousMap.snd |>.comp
              (hpath.comp continuous_fst))
            (fun r ↦ (congrArg Prod.fst r.1.2.2.1).trans (congrArg Prod.snd r.1.2.2.1).symm)
            (hs.comp continuous_fst) continuous_snd
      map_zero_left q := by
        apply HomotopyPullback.ext
        · change (q.1.2.2 (σ 0)).1 = q.1.2.1
          rw [unitInterval.symm_zero]
          exact congrArg Prod.fst q.2.2
        · rfl
        · refine ContinuousMap.ext fun u ↦ Prod.ext ?_ ?_
          · change (q.1.2.2 _).1 = q.1.2.1
            have h1 : (⟨(σ (0 : I) : ℝ) + (1 - (σ (0 : I) : ℝ)) * (u : ℝ), by
                have hs0 : (0 : ℝ) ≤ σ (0 : I) := (σ (0 : I)).2.1
                have hs1 : (σ (0 : I) : ℝ) ≤ 1 := (σ (0 : I)).2.2
                have hu0 : (0 : ℝ) ≤ u := u.2.1
                have hu1 : (u : ℝ) ≤ 1 := u.2.2
                exact ⟨by nlinarith, by nlinarith⟩⟩ : I) = 1 :=
              Subtype.ext (by simp)
            rw [h1]
            exact congrArg Prod.fst q.2.2
          · change langPrependPath _ _ (σ 0) u = langPrependPath _ _ 1 u
            rw [unitInterval.symm_zero]
      map_one_left q := by
        apply HomotopyPullback.ext
        · change (q.1.2.2 (σ 1)).1 = q.1.1
          rw [unitInterval.symm_one]
          exact congrArg Prod.fst q.2.1
        · rfl
        · refine ContinuousMap.ext fun u ↦ Prod.ext ?_ ?_
          · change (q.1.2.2 _).1 = (q.1.2.2 u).1
            have hu : (⟨(σ (1 : I) : ℝ) + (1 - (σ (1 : I) : ℝ)) * (u : ℝ), by
                have hs0 : (0 : ℝ) ≤ σ (1 : I) := (σ (1 : I)).2.1
                have hs1 : (σ (1 : I) : ℝ) ≤ 1 := (σ (1 : I)).2.2
                have hu0 : (0 : ℝ) ≤ u := u.2.1
                have hu1 : (u : ℝ) ≤ 1 := u.2.2
                exact ⟨by nlinarith, by nlinarith⟩⟩ : I) = u :=
              Subtype.ext (by simp)
            rw [hu]
          · change langPrependPath (ContinuousMap.fst.comp q.1.2.2)
                (ContinuousMap.snd.comp q.1.2.2) (σ 1) u = (q.1.2.2 u).2
            rw [unitInterval.symm_one]
            exact langPrependPath_zero_left
              ((congrArg Prod.fst q.2.1).trans (congrArg Prod.snd q.2.1).symm) u }⟩

end TopologicalLangFrobenius

/-! ### 4. Quillen Mod-`ℓ` Homology Whitehead Criterion -/

section QuillenModLWhitehead

private lemma not_dvd_prime_pow_of_ne {q p a ℓ : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    (hℓ : ℓ.Prime) (hne : ℓ ≠ p) : ¬ ℓ ∣ q := by
  intro hdvd
  rw [hq] at hdvd
  have hℓp : ℓ ∣ p := hℓ.dvd_of_dvd_pow hdvd
  exact hne ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp)

/-- **Quillen Mod-`ℓ` Homology Whitehead Criterion (Torsion Form)**:
given a prime power `q = p^a` (`p` prime) and a continuous map `φ : X ⟶ Y` (in particular
`BGL(𝔽_q)^+ → FΨ^q`) between path-connected H-spaces of CW type whose positive-degree integral
singular homology groups are torsion, suppose:
- `H_k(X; ZMod p) = 0 = H_k(Y; ZMod p)` for all `k ≥ 1`, and
- `φ` induces an isomorphism on mod-`ℓ` singular cohomology `H^k(−; ZMod ℓ)` for every prime
  `ℓ ∤ q` and every `k : ℕ`.
Then `φ` induces an isomorphism on integral singular homology `H_n(−; ℤ)` for all `n : ℕ`, is a
weak homotopy equivalence, induces group isomorphisms `π_m(X, x₀) ≃* π_m(Y, φ x₀)` for all
`m ≥ 1`, and underlies a homotopy equivalence `X ≃ₕ Y` (`\label{thm:lfc-quillen-whitehead}`). -/
theorem quillen_modL_homology_whitehead_of_torsion
    {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (hTorX : ∀ k : ℕ, IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj X))
    (hTorY : ∀ k : ℕ, IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj Y))
    (hCharPX : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj X))
    (hCharPY : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj Y))
    (φ : X ⟶ Y)
    (hCoh : ∀ ℓ : ℕ, [Fact ℓ.Prime] → ¬ ℓ ∣ q → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) φ k)) :
    (∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map φ)) ∧
      φ.hom.IsWeakHomotopyEquivalence ∧
      (∀ (m : ℕ) (x₀ : X), Nonempty (π_ (m + 1) X x₀ ≃* π_ (m + 1) Y (φ x₀))) ∧
      (∃ e : X ≃ₕ Y, e.toFun = φ.hom) := by
  have hInt : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map φ) :=
    isIso_singularHomologyMap_int_of_torsion_modPrime_cohomology hp hTorX hTorY hCharPX hCharPY φ
      fun ℓ [Fact ℓ.Prime] hne k ↦
        hCoh ℓ (not_dvd_prime_pow_of_ne hp hq Fact.out hne) k
  refine ⟨hInt, isWeakHomotopyEquivalence_of_isIso_singularHomology_of_hSpace φ hInt,
    fun m x₀ ↦ ⟨homotopyGroupMulEquivOfHSpaceIntegralHomologyEquiv φ hInt m x₀⟩,
    ⟨homotopyEquivOfHSpaceIntegralHomologyEquiv φ hInt,
      homotopyEquivOfHSpaceIntegralHomologyEquiv_toFun φ hInt⟩⟩

/-- **Quillen Mod-`ℓ` Homology Whitehead Criterion (Finitely Generated Form)**:
same conclusion as `quillen_modL_homology_whitehead_of_torsion`, replacing the torsion hypothesis
by finite generation `AddGroup.FG` of `H_k(X; ℤ)` and `H_k(Y; ℤ)` for `k ≥ 1` (torsion is deduced
automatically via Nakayama's lemma from `H_k(−; ZMod p) = 0`)
(`\label{thm:lfc-quillen-whitehead}`). -/
theorem quillen_modL_homology_whitehead_of_fg
    {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (hFGX : ∀ k : ℕ, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj X))
    (hFGY : ∀ k : ℕ, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj Y))
    (hCharPX : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj X))
    (hCharPY : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj Y))
    (φ : X ⟶ Y)
    (hCoh : ∀ ℓ : ℕ, [Fact ℓ.Prime] → ¬ ℓ ∣ q → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) φ k)) :
    (∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).map φ)) ∧
      φ.hom.IsWeakHomotopyEquivalence ∧
      (∀ (m : ℕ) (x₀ : X), Nonempty (π_ (m + 1) X x₀ ≃* π_ (m + 1) Y (φ x₀))) ∧
      (∃ e : X ≃ₕ Y, e.toFun = φ.hom) := by
  have hInt : ∀ n : ℕ, IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ ℤ)).map φ) :=
    isIso_singularHomologyMap_int_of_fg_modPrime_cohomology hp hFGX hFGY hCharPX hCharPY φ
      fun ℓ [Fact ℓ.Prime] hne k ↦
        hCoh ℓ (not_dvd_prime_pow_of_ne hp hq Fact.out hne) k
  refine ⟨hInt, isWeakHomotopyEquivalence_of_isIso_singularHomology_of_hSpace φ hInt,
    fun m x₀ ↦ ⟨homotopyGroupMulEquivOfHSpaceIntegralHomologyEquiv φ hInt m x₀⟩,
    ⟨homotopyEquivOfHSpaceIntegralHomologyEquiv φ hInt,
      homotopyEquivOfHSpaceIntegralHomologyEquiv_toFun φ hInt⟩⟩

/-- Bundled homotopy-group isomorphism `π_m(X, x₀) ≃* π_m(Y, φ x₀)` (`m ≥ 1`) under the torsion
Quillen Mod-`ℓ` Homology Whitehead Criterion (`\label{thm:lfc-quillen-whitehead}`). -/
def quillenModLHomotopyGroupEquivOfTorsion
    {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (hTorX : ∀ k : ℕ, IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj X))
    (hTorY : ∀ k : ℕ, IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj Y))
    (hCharPX : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj X))
    (hCharPY : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj Y))
    (φ : X ⟶ Y)
    (hCoh : ∀ ℓ : ℕ, [Fact ℓ.Prime] → ¬ ℓ ∣ q → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) φ k))
    (m : ℕ) (x₀ : X) :
    π_ (m + 1) X x₀ ≃* π_ (m + 1) Y (φ x₀) :=
  homotopyGroupMulEquivOfHSpaceIntegralHomologyEquiv φ
    (quillen_modL_homology_whitehead_of_torsion hp hq hTorX hTorY hCharPX hCharPY φ hCoh).1 m x₀

/-- Bundled homotopy equivalence `X ≃ₕ Y` extending `φ.hom` under the torsion Quillen Mod-`ℓ`
Homology Whitehead Criterion (`\label{thm:lfc-quillen-whitehead}`). -/
def quillenModLHomotopyEquivOfTorsion
    {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (hTorX : ∀ k : ℕ, IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj X))
    (hTorY : ∀ k : ℕ, IsAddTorsion
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj Y))
    (hCharPX : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj X))
    (hCharPY : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj Y))
    (φ : X ⟶ Y)
    (hCoh : ∀ ℓ : ℕ, [Fact ℓ.Prime] → ¬ ℓ ∣ q → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) φ k)) :
    X ≃ₕ Y :=
  homotopyEquivOfHSpaceIntegralHomologyEquiv φ
    (quillen_modL_homology_whitehead_of_torsion hp hq hTorX hTorY hCharPX hCharPY φ hCoh).1

/-- Bundled homotopy-group isomorphism `π_m(X, x₀) ≃* π_m(Y, φ x₀)` (`m ≥ 1`) under the finitely
generated Quillen Mod-`ℓ` Homology Whitehead Criterion (`\label{thm:lfc-quillen-whitehead}`). -/
def quillenModLHomotopyGroupEquivOfFG
    {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (hFGX : ∀ k : ℕ, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj X))
    (hFGY : ∀ k : ℕ, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj Y))
    (hCharPX : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj X))
    (hCharPY : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj Y))
    (φ : X ⟶ Y)
    (hCoh : ∀ ℓ : ℕ, [Fact ℓ.Prime] → ¬ ℓ ∣ q → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) φ k))
    (m : ℕ) (x₀ : X) :
    π_ (m + 1) X x₀ ≃* π_ (m + 1) Y (φ x₀) :=
  homotopyGroupMulEquivOfHSpaceIntegralHomologyEquiv φ
    (quillen_modL_homology_whitehead_of_fg hp hq hFGX hFGY hCharPX hCharPY φ hCoh).1 m x₀

/-- Bundled homotopy equivalence `X ≃ₕ Y` extending `φ.hom` under the finitely generated Quillen
Mod-`ℓ` Homology Whitehead Criterion (`\label{thm:lfc-quillen-whitehead}`). -/
def quillenModLHomotopyEquivOfFG
    {q p a : ℕ} (hp : p.Prime) (hq : q = p ^ a)
    {X Y : TopCat.{0}} [PathConnectedSpace X] [PathConnectedSpace Y]
    [HSpace X] [HSpace Y] [TauCeti.CWType X] [TauCeti.CWType Y]
    (hFGX : ∀ k : ℕ, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj X))
    (hFGY : ∀ k : ℕ, AddGroup.FG
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ ℤ)).obj Y))
    (hCharPX : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj X))
    (hCharPY : ∀ k : ℕ, IsZero
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj (ModuleCat.of ℤ (ZMod p))).obj Y))
    (φ : X ⟶ Y)
    (hCoh : ∀ ℓ : ℕ, [Fact ℓ.Prime] → ¬ ℓ ∣ q → ∀ k : ℕ,
      IsIso (TopCat.singularCohomologyMap
        (R := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) (k := ZMod ℓ)
        (M := ModuleCat.of (ZMod ℓ) (ZMod ℓ)) φ k)) :
    X ≃ₕ Y :=
  homotopyEquivOfHSpaceIntegralHomologyEquiv φ
    (quillen_modL_homology_whitehead_of_fg hp hq hFGX hFGY hCharPX hCharPY φ hCoh).1

end QuillenModLWhitehead

/-! ### 5. Concrete Ground Evaluations and Sharpness Checks -/

section ConcreteWitnesses

-- Ground evaluation at `(q, ℓ) = (3, 2)`: `2 ∣ (3 - 1)` gives `r = 1` and full splitting.
example :
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    adamsMulOrder 3 2 (by decide) = 1 ∧ langFrobDiff (ZMod 2) 3 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨adamsMulOrder_eq_one_of_dvd_sub_one (by norm_num) (by decide) (by decide),
    langFrobDiff_eq_zero_of_dvd_sub_one (by norm_num) (by decide)⟩

-- Ground evaluation at `(q, ℓ) = (2, 3)`: `orderOf (2 : (ZMod 3)ˣ) = 2`, so `H^1 = H^2 = 0` and
-- `H^3 ≃ H^4 ≃ ZMod 3`.
example :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    adamsMulOrder 2 3 (by decide) = 2 ∧
      Subsingleton ((isDGAlgebra_langFrobDiff (ZMod 3) 2).cohomologyGrading 1) ∧
      Subsingleton ((isDGAlgebra_langFrobDiff (ZMod 3) 2).cohomologyGrading 2) ∧
      Nonempty ((isDGAlgebra_langFrobDiff (ZMod 3) 2).cohomologyGrading 3 ≃ₗ[ZMod 3] ZMod 3) ∧
      Nonempty ((isDGAlgebra_langFrobDiff (ZMod 3) 2).cohomologyGrading 4 ≃ₗ[ZMod 3] ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hr : adamsMulOrder 2 3 (by decide) = 2 := by
    have hdvd : adamsMulOrder 2 3 (by decide) ∣ 2 := adamsMulOrder_dvd_pred 2 3 (by decide)
    have hne1 : adamsMulOrder 2 3 (by decide) ≠ 1 := fun h1 ↦ by
      have hz := (adamsOrder_zmod_eq_zero_iff (q := 2) (ℓ := 3) (k := 1)
        (by norm_num) le_rfl (by decide)).mpr (by rw [h1])
      have hval : ((adamsOrder 2 1 : ℕ) : ZMod 3) = 1 := by
        rw [(adamsOrder_weight_one (by norm_num)).2]
        norm_num
      rw [hval] at hz
      exact one_ne_zero hz
    have hge1 : 1 ≤ adamsMulOrder 2 3 (by decide) := one_le_adamsMulOrder 2 3 (by decide)
    have hle2 : adamsMulOrder 2 3 (by decide) ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hlow := langFrobCohomology_low_degrees (q := 2) (ℓ := 3) (by norm_num) (by decide)
  rw [hr] at hlow
  exact ⟨hr, hlow.2.1 1 (by norm_num) (by norm_num), hlow.2.1 2 (by norm_num) (by norm_num),
    hlow.2.2.1, hlow.2.2.2⟩

-- Sharpness at the characteristic prime `(q, ℓ) = (3, 3)`: `H^n(FΨ^3; ZMod 3) = 0` for `n ≠ 0`.
example :
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    Nonempty ((isDGAlgebra_langFrobDiff (ZMod 3) 3).Cohomology ≃ₐ[ZMod 3] ZMod 3) ∧
      ∀ n : ℤ, n ≠ 0 →
        Subsingleton ((isDGAlgebra_langFrobDiff (ZMod 3) 3).cohomologyGrading n) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact langFrobCohomology_charP_collapse (by norm_num) dvd_rfl

-- Sharpness of Nakayama's finite-generation hypothesis: `ℚ` is `p`-divisible for every prime `p`,
-- yet not torsion (`1 : ℚ` has infinite additive order).
example :
    (∀ p : ℕ, p.Prime → Function.Surjective fun x : ℚ ↦ p • x) ∧ ¬ IsAddTorsion ℚ := by
  refine ⟨fun p hp y ↦ ⟨y / p, ?_⟩, fun htor ↦ ?_⟩
  · have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    dsimp only
    rw [nsmul_eq_mul, mul_div_cancel₀ _ hp0]
  · have h1 := htor (1 : ℚ)
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at h1
    obtain ⟨n, hn, h0⟩ := h1
    rw [nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at h0
    omega

end ConcreteWitnesses

end PaperLib.Algebra.KTheory.QuillenFiniteField.LangFrobeniusCohomology
