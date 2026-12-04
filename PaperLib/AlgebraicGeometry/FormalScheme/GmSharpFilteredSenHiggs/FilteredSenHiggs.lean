/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FormalScheme.GmSharpFilteredSenHiggs.GmSharpHopf
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.Algebra.Coalgebra.Comodule.Basic

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Cartier–Sen Equivalence for `𝔾_m^♯`-Comodules and Filtered Sen–Hodge–Higgs Algebra

This module establishes the algebraic and `I`-adic Cartier–Sen equivalences between
`𝔾_m^♯`-comodules and locally Sen-nilpotent / `I`-adically topologically quasi-nilpotent Sen
endomorphisms, together with conjugate-filtered Sen modules, their extended Rees Weyl shifts,
special fiber associated graded identifications, and commuting graded Higgs differentials on smooth
polynomial models. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.FormalScheme.senRisingPoly` and
  `PaperLib.AlgebraicGeometry.FormalScheme.senComoduleCoeff`: rising-factorial Sen operators
  `∏_{k=0}^{n-1} (Θ + k · 1)` and signed comodule coefficients `(-1)^n ∏_{k=0}^{n-1} (Θ + k)`.
* `PaperLib.AlgebraicGeometry.FormalScheme.IsLocallySenNilpotent` and
  `PaperLib.AlgebraicGeometry.FormalScheme.IsAdicallySenNilpotent`: local Sen-nilpotence and
  `I`-adic topological quasi-nilpotence predicates on `Module.End R M`.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpComoduleSen`,
  `PaperLib.AlgebraicGeometry.FormalScheme.comoduleOfLocallySenNilpotent`, and
  `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpComoduleEquivSen`: Sen operator extraction,
  inverse coaction reconstruction, and algebraic Cartier–Sen bijection.
* `PaperLib.AlgebraicGeometry.FormalScheme.AdicGmSharpComodule` and
  `PaperLib.AlgebraicGeometry.FormalScheme.adicGmSharpComoduleEquivSen`: inverse systems of
  `𝔾_m^♯`-comodules on `M / I^e M` and the `I`-adic Cartier–Sen equivalence on `I`-adically
  complete modules.
* `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule` and
  `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenHom`: conjugate-filtered Sen modules
  `(M, Fil_•, Θ)` satisfying `(Θ + i)(Fil_i) ⊆ Fil_{i-1}`, and their morphisms.
* `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.ExtendedRees`,
  `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.reesShiftT`,
  `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.reesSen`,
  `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.weylShiftMap`,
  `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.reesSpecialFiberEquivGr`, and
  `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.gradedHiggs`: extended Rees
  module `⨁_i Fil_i M`, shift `t`, Weyl-shift maps, special fiber `Rees/t ≃ ⨁ gr_i`, and graded
  Higgs differentials.
* `PaperLib.AlgebraicGeometry.FormalScheme.polyDegreeFil`,
  `PaperLib.AlgebraicGeometry.FormalScheme.polyHiggsDeriv`,
  `PaperLib.AlgebraicGeometry.FormalScheme.polyEulerSen`, and
  `PaperLib.AlgebraicGeometry.FormalScheme.polyEulerFilteredSen`: smooth polynomial model
  `MvPolynomial σ R` with total-degree filtration, coordinate Higgs derivations, and Euler–Sen
  operator.

## Main results

* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpComoduleHom_iff_comm_sen`: `R`-linear maps
  intertwine `GmSharpPDAlgebra R`-coactions iff they commute with the canonical Sen operators.
* `PaperLib.AlgebraicGeometry.FormalScheme.padicInt_smul_p_isAdicallySenNilpotent`: separation
  between `p`-adic quasi-nilpotence and local Sen-nilpotence on `ℤ_[p]` via `p · id`.
* `PaperLib.AlgebraicGeometry.FormalScheme.gmSharpPDHopfAlgebra_comoduleNilpotentSen`: unified
  algebraic and `p`-adic Cartier–Sen equivalence together with `p`-adic completeness of `ℤ_[p]`
  and the `ℤ_[p]` separation theorem.
* `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.senOnGr_eq_neg_smul` and
  `FilteredSenModule.isLocallySenNilpotent_of_fil_neg_one_eq_bot` (in
  `PaperLib.AlgebraicGeometry.FormalScheme`): scalar action by `-i` on `gr_i M` and local
  Sen-nilpotence when `Fil_{-1} = ⊥`.
* `PaperLib.AlgebraicGeometry.FormalScheme.FilteredSenModule.reesSen_add_smul_eq_shiftT` and
  `PaperLib.AlgebraicGeometry.FormalScheme.polyHiggsDeriv_comm_polyEulerSen`: extended Rees
  Weyl-shift identity and Weyl commutator `[∂_j, Θ_Euler] = -∂_j`.
* `PaperLib.AlgebraicGeometry.FormalScheme.filteredSen_reesShift_hodgeHiggs`: combined theorem on
  extended Rees shifts, special fiber, smooth polynomial Higgs model, and filtration stability
  versus the Griffiths–Sen shift.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, preprint (2022), arXiv:2201.06120.
* M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*, Addison-Wesley,
  Reading, MA, 1969, MR242802.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, Cambridge, 1987,
  doi:10.1017/CBO9781139171762.
* N. Roby, *Lois polynômes et lois formelles en théorie des modules*, Ann. Sci. Éc. Norm.
  Supér. (3) **80** (1963), no. 3, 213–348, doi:10.24033/asens.1124.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Graduate Texts in Mathematics 66,
  Springer-Verlag, New York, 1979, doi:10.1007/978-1-4612-6217-6.
-/

public section

noncomputable section

open Finset TensorProduct
open scoped DirectSum TensorProduct

namespace PaperLib.AlgebraicGeometry.FormalScheme

universe u v w

/-! ### Section 2: Cartier–Sen Equivalence for `𝔾_m^♯`-Comodules -/

section CartierSenHelpers

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

private theorem tensorComponent_gmSharp_sum (N : ℕ) (f : ℕ → M) (k : ℕ) :
    LinearMap.tensorComponent (gmSharpCoeff R k)
        (∑ n ∈ Finset.range N, f n ⊗ₜ[R] gmSharpDP R n) =
      if k < N then f k else 0 := by
  rw [map_sum]
  have h : ∀ n, LinearMap.tensorComponent (gmSharpCoeff R k) (f n ⊗ₜ[R] gmSharpDP R n) =
      if n = k then f n else 0 := fun n ↦ by
    rw [LinearMap.tensorComponent_tmul, gmSharpCoeff_dp]
    split_ifs <;> simp
  simp_rw [h, Finset.sum_ite_eq', Finset.mem_range]

private theorem tensorGmSharp_exists_sum (t : M ⊗[R] GmSharpPDAlgebra R) :
    ∃ N : ℕ, (∀ n ≥ N, LinearMap.tensorComponent (gmSharpCoeff R n) t = 0) ∧
      t = ∑ n ∈ Finset.range N,
        LinearMap.tensorComponent (gmSharpCoeff R n) t ⊗ₜ[R] gmSharpDP R n := by
  suffices h : ∃ N : ℕ, ∃ f : ℕ → M, t = ∑ n ∈ Finset.range N, f n ⊗ₜ[R] gmSharpDP R n by
    obtain ⟨N, f, rfl⟩ := h
    refine ⟨N, fun n hn ↦ by rw [tensorComponent_gmSharp_sum, ite_eq_right_iff.mpr (by omega)],
      Finset.sum_congr rfl fun n hn ↦ by
        rw [tensorComponent_gmSharp_sum,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) h]⟩
  induction t using TensorProduct.inductionOn with
  | tmul m z =>
    obtain ⟨N, hz⟩ := gmSharp_eq_sum_range_dp z
    refine ⟨N, fun n ↦ gmSharpCoeff R n z • m, ?_⟩
    conv_lhs => rw [hz]; rw [TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | add _ _ hx hy =>
    obtain ⟨N₁, f₁, rfl⟩ := hx
    obtain ⟨N₂, f₂, rfl⟩ := hy
    refine ⟨max N₁ N₂, fun n ↦ (if n < N₁ then f₁ n else 0) + (if n < N₂ then f₂ n else 0), ?_⟩
    have hpad : ∀ (N K : ℕ) (f : ℕ → M), N ≤ K →
        ∑ n ∈ Finset.range N, f n ⊗ₜ[R] gmSharpDP R n =
          ∑ n ∈ Finset.range K, (if n < N then f n else 0) ⊗ₜ[R] gmSharpDP R n := fun N K f h ↦ by
      rw [← Finset.sum_subset (Finset.range_mono h)]
      · exact Finset.sum_congr rfl fun n hn ↦ by
          rw [ite_eq_left_iff.mpr fun h0 ↦ absurd (Finset.mem_range.mp hn) h0]
      · intro n _ hn
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd (Finset.mem_range.mpr h0) hn,
          TensorProduct.zero_tmul]
    rw [hpad N₁ _ f₁ (le_max_left _ _), hpad N₂ _ f₂ (le_max_right _ _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (TensorProduct.add_tmul _ _ _).symm

private theorem tensorGmSharp_ext {t₁ t₂ : M ⊗[R] GmSharpPDAlgebra R}
    (h : ∀ n, LinearMap.tensorComponent (gmSharpCoeff R n) t₁ =
      LinearMap.tensorComponent (gmSharpCoeff R n) t₂) : t₁ = t₂ := by
  obtain ⟨N₁, h10, h1⟩ := tensorGmSharp_exists_sum t₁
  obtain ⟨N₂, h20, h2⟩ := tensorGmSharp_exists_sum t₂
  let N := max N₁ N₂
  have hpad : ∀ (t : M ⊗[R] GmSharpPDAlgebra R) (K : ℕ), K ≤ N →
      (∀ n ≥ K, LinearMap.tensorComponent (gmSharpCoeff R n) t = 0) →
      t = ∑ n ∈ Finset.range K,
        LinearMap.tensorComponent (gmSharpCoeff R n) t ⊗ₜ[R] gmSharpDP R n →
      t = ∑ n ∈ Finset.range N,
        LinearMap.tensorComponent (gmSharpCoeff R n) t ⊗ₜ[R] gmSharpDP R n :=
    fun t K hKN hK ht ↦ ht.trans (Finset.sum_subset (Finset.range_mono hKN) fun n _ hn ↦ by
      rw [hK n (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn)), TensorProduct.zero_tmul])
  rw [hpad t₁ N₁ (le_max_left _ _) h10 h1, hpad t₂ N₂ (le_max_right _ _) h20 h2]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [h n]

private theorem gmSharpCoordU_mul_dp (n : ℕ) :
    gmSharpCoordU R * gmSharpDP R n = gmSharpDP R n + (n + 1) • gmSharpDP R (n + 1) := by
  rw [gmSharpCoordU_def, gmSharpX_eq_gmSharpDP_one, add_mul, one_mul, gmSharpDP_mul,
    add_comm 1 n, Nat.choose_one_right]

private theorem gmSharpCoeff_u_pow_mul_dp_succ (a b q : ℕ) :
    gmSharpCoeff R b (gmSharpCoordU R ^ (a + 1) * gmSharpDP R q) =
      gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) +
        ((q + 1 : ℕ) : R) * gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R (q + 1)) := by
  rw [pow_succ, mul_assoc, gmSharpCoordU_mul_dp, mul_add, mul_smul_comm, map_add, map_nsmul,
    nsmul_eq_mul]

private theorem gmSharpCoeff_u_pow_mul_dp_eq_zero_of_lt {a b q : ℕ} (h : b < q) :
    gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) = 0 := by
  induction a generalizing q with
  | zero =>
    rw [pow_zero, one_mul, gmSharpCoeff_dp]
    exact ite_eq_right_iff.mpr fun _ ↦ by omega
  | succ _ ih =>
    rw [gmSharpCoeff_u_pow_mul_dp_succ, ih h, ih (by omega), mul_zero, add_zero]

private theorem gmSharpCoeff_u_pow_mul_dp_eq_zero_of_gt {a b q : ℕ} (h : a + q < b) :
    gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) = 0 := by
  induction a generalizing q with
  | zero =>
    rw [pow_zero, one_mul, gmSharpCoeff_dp]
    exact ite_eq_right_iff.mpr fun _ ↦ by omega
  | succ _ ih =>
    rw [gmSharpCoeff_u_pow_mul_dp_succ, ih (by omega), ih (by omega), mul_zero, add_zero]

private theorem gmSharp_u_pow_mul_dp_eq_sum (a q : ℕ) :
    gmSharpCoordU R ^ a * gmSharpDP R q = ∑ b ∈ Finset.range (a + q + 1),
      gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) • gmSharpDP R b := by
  obtain ⟨N, hN⟩ := gmSharp_eq_sum_range_dp (gmSharpCoordU R ^ a * gmSharpDP R q)
  have hle : ∑ b ∈ Finset.range (a + q + 1),
        gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) • gmSharpDP R b =
      ∑ b ∈ Finset.range (max N (a + q + 1)),
        gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) • gmSharpDP R b :=
    Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun _ _ hb ↦ by
      rw [gmSharpCoeff_u_pow_mul_dp_eq_zero_of_gt
        (by rw [Finset.mem_range, not_lt] at hb; omega), zero_smul]
  rw [hle]
  conv_lhs => rw [hN]
  refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun b _ hb ↦ ?_
  have h0 : gmSharpCoeff R b (∑ n ∈ Finset.range N,
      gmSharpCoeff R n (gmSharpCoordU R ^ a * gmSharpDP R q) • gmSharpDP R n) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun _ hn ↦ by
      rw [map_smul, gmSharpCoeff_dp,
        ite_eq_right_iff.mpr (fun hne ↦ False.elim (by subst hne; exact hb hn)), smul_zero]
  rw [← hN] at h0
  rw [h0, zero_smul]

private theorem gmSharpCoeff_zero_eq_counit (z : GmSharpPDAlgebra R) :
    gmSharpCoeff R 0 z = Coalgebra.counit (R := R) z := by
  obtain ⟨N, hz⟩ := gmSharp_eq_sum_range_dp z
  rw [hz]
  simp only [map_sum, map_smul, gmSharpCoeff_dp, gmSharp_counit_dp]

private theorem gmSharpCoeff_one_conv (n : ℕ) :
    gmSharpCoeff R 1 ∘ₗ LinearMap.tensorComponent (gmSharpCoeff R n) ∘ₗ
        Coalgebra.comul (R := R) (A := GmSharpPDAlgebra R) =
      gmSharpCoeff R (n + 1) + (n : R) • gmSharpCoeff R n := by
  refine (gmSharpBasis R).ext fun k ↦ ?_
  simp only [LinearMap.comp_apply, gmSharpBasis_apply, gmSharp_comul_dp, map_sum,
    LinearMap.tensorComponent_tmul, map_smul, gmSharpCoeff_dp, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal k,
      gmSharpCoeff R n (gmSharpCoordU R ^ p.1 * gmSharpDP R p.2) *
        (if p.1 = 1 then (1 : R) else 0) = if p = (1, k - 1) then
        if 1 ≤ k then gmSharpCoeff R n (gmSharpCoordU R * gmSharpDP R (k - 1)) else 0 else 0 :=
    fun ⟨a, b⟩ hab ↦ by
      rw [Finset.mem_antidiagonal] at hab
      by_cases ha : a = 1
      · subst ha
        have hb : b = k - 1 := by omega
        subst hb
        simp [show 1 ≤ k by omega]
      · simp [ha, show (a, b) ≠ (1, k - 1) from fun h ↦ ha (congrArg Prod.fst h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hk1 : 1 ≤ k
  · have hmem : (1, k - 1) ∈ Finset.antidiagonal k := Finset.mem_antidiagonal.mpr (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ite_eq_left_iff.mpr fun h ↦ absurd hk1 h,
      gmSharpCoordU_mul_dp, map_add, map_nsmul, gmSharpCoeff_dp, gmSharpCoeff_dp,
      show k - 1 + 1 = k by omega, nsmul_eq_mul]
    congr 1
    · by_cases hkn1 : k = n + 1
      · simp [hkn1]
      · simp [hkn1, show k - 1 ≠ n by omega]
    · by_cases hkn : k = n <;> simp [hkn]
  · have hk0 : k = 0 := by omega
    subst hk0
    rcases n with _ | n <;> simp

end CartierSenHelpers

section CartierSenEquiv

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- The rising-factorial Sen polynomial operator `∏_{k=0}^{n-1} (Θ + k · 1)` on `M`. -/
def senRisingPoly (Θ : Module.End R M) : ℕ → Module.End R M
  | 0 => 1
  | n + 1 => (Θ + (n : R) • (1 : Module.End R M)) * senRisingPoly Θ n

/-- At `n = 0`, `senRisingPoly Θ 0` is the identity endomorphism. -/
@[simp] theorem senRisingPoly_zero (Θ : Module.End R M) : senRisingPoly Θ 0 = 1 := by rfl

/-- At `n = 1`, `senRisingPoly Θ 1` equals `Θ`. -/
@[simp] theorem senRisingPoly_one (Θ : Module.End R M) : senRisingPoly Θ 1 = Θ := by
  simp [senRisingPoly]

/-- Left-recursive step for `senRisingPoly Θ (n + 1)`. -/
theorem senRisingPoly_succ_left (Θ : Module.End R M) (n : ℕ) :
    senRisingPoly Θ (n + 1) = (Θ + (n : R) • (1 : Module.End R M)) * senRisingPoly Θ n := by rfl

/-- `senRisingPoly Θ n` commutes with `Θ + r • 1` for every scalar `r`. -/
theorem senRisingPoly_commute_add_smul (Θ : Module.End R M) (n : ℕ) (r : R) :
    Commute (senRisingPoly Θ n) (Θ + r • (1 : Module.End R M)) := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih =>
    exact (((Commute.refl Θ).add_right ((Commute.one_right Θ).smul_right r)).add_left
      ((Commute.one_left _).smul_left (n : R))).mul_left ih

/-- Right-recursive step for `senRisingPoly Θ (n + 1)`. -/
theorem senRisingPoly_succ (Θ : Module.End R M) (n : ℕ) :
    senRisingPoly Θ (n + 1) = senRisingPoly Θ n * (Θ + (n : R) • (1 : Module.End R M)) := by
  rw [senRisingPoly_succ_left, (senRisingPoly_commute_add_smul Θ n (n : R)).eq]

/-- Vanishing of `senRisingPoly Θ N m` persists for all `n ≥ N`. -/
theorem senRisingPoly_map_zero_of_le {Θ : Module.End R M} {m : M} {N n : ℕ}
    (hN : senRisingPoly Θ N m = 0) (hle : N ≤ n) : senRisingPoly Θ n m = 0 := by
  induction n, hle using Nat.le_induction with
  | base => exact hN
  | succ _ _ ih => rw [senRisingPoly_succ_left, mul_apply_eq_comp, ih, map_zero]

/-- Linear maps intertwining `Θ₁` and `Θ₂` also intertwine `senRisingPoly`. -/
theorem senRisingPoly_comm_apply {N : Type w} [AddCommGroup N] [Module R N]
    {Θ₁ : Module.End R M} {Θ₂ : Module.End R N} (f : M →ₗ[R] N)
    (hf : f.comp Θ₁ = Θ₂.comp f) (n : ℕ) (m : M) :
    f (senRisingPoly Θ₁ n m) = senRisingPoly Θ₂ n (f m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [senRisingPoly_succ_left, senRisingPoly_succ_left, mul_apply_eq_comp, mul_apply_eq_comp,
      ← ih]
    have h1 := LinearMap.congr_fun hf (senRisingPoly Θ₁ n m)
    simp only [LinearMap.comp_apply] at h1
    simp [h1]

/-- Signed falling-factorial operator `(-1)^n ∏_{k=0}^{n-1} (Θ + k)`. -/
def senComoduleCoeff (Θ : Module.End R M) (n : ℕ) : Module.End R M :=
  ((-1 : R) ^ n) • senRisingPoly Θ n

/-- At `n = 0`, `senComoduleCoeff Θ 0` is the identity endomorphism. -/
@[simp] theorem senComoduleCoeff_zero (Θ : Module.End R M) : senComoduleCoeff Θ 0 = 1 := by
  simp [senComoduleCoeff]

/-- At `n = 1`, `senComoduleCoeff Θ 1` equals `-Θ`. -/
@[simp] theorem senComoduleCoeff_one (Θ : Module.End R M) : senComoduleCoeff Θ 1 = -Θ := by
  simp [senComoduleCoeff]

/-- Recurrence relation `c_{n+1}(Θ) = (-Θ - n · 1) * c_n(Θ)`. -/
theorem senComoduleCoeff_succ (Θ : Module.End R M) (n : ℕ) :
    senComoduleCoeff Θ (n + 1) = (-Θ - (n : R) • (1 : Module.End R M)) * senComoduleCoeff Θ n := by
  rw [senComoduleCoeff, senComoduleCoeff, pow_succ, mul_comm _ (-1 : R), mul_smul, neg_one_smul,
    senRisingPoly_succ_left, Algebra.mul_smul_comm, ← smul_neg, ← neg_mul]
  congr 2
  ext m
  simp [sub_eq_add_neg]
  abel

/-- Product formula for `senComoduleCoeff Θ a * senComoduleCoeff Θ b` in terms of `gmSharpCoeff`. -/
theorem senComoduleCoeff_mul (Θ : Module.End R M) (a b : ℕ) :
    senComoduleCoeff Θ a * senComoduleCoeff Θ b = ∑ q ∈ Finset.range (b + 1),
      gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) • senComoduleCoeff Θ (a + q) := by
  induction a with
  | zero =>
    rw [senComoduleCoeff_zero, one_mul, Finset.sum_eq_single b]
    · simp
    · intro q _ hne
      simp [gmSharpCoeff_dp, hne]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self b)) h
  | succ a ih =>
    rw [senComoduleCoeff_succ, mul_assoc, ih, Finset.mul_sum]
    have hsplit : ∀ q ∈ Finset.range (b + 1), (-Θ - (a : R) • (1 : Module.End R M)) *
          (gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) • senComoduleCoeff Θ (a + q)) =
        gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) • senComoduleCoeff Θ (a + 1 + q) +
        (((q : ℕ) : R) * gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q)) •
          senComoduleCoeff Θ (a + q) := fun q _ ↦ by
      rw [Algebra.mul_smul_comm]
      have hstep : -Θ - (a : R) • (1 : Module.End R M) =
          (-Θ - ((a + q : ℕ) : R) • (1 : Module.End R M)) + ((q : ℕ) : R) • 1 := by
        ext m
        simp [Nat.cast_add, add_smul, sub_eq_add_neg]
        abel
      rw [hstep, add_mul, ← senComoduleCoeff_succ, show a + q + 1 = a + 1 + q by omega,
        smul_mul_assoc, one_mul, smul_add, smul_smul, mul_comm (gmSharpCoeff R b _)]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hshift : ∑ q ∈ Finset.range (b + 1),
        (((q : ℕ) : R) * gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q)) •
          senComoduleCoeff Θ (a + q) = ∑ r ∈ Finset.range (b + 1),
          (((r + 1 : ℕ) : R) * gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R (r + 1))) •
            senComoduleCoeff Θ (a + 1 + r) := by
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_smul, add_zero,
        Finset.sum_range_succ, gmSharpCoeff_u_pow_mul_dp_eq_zero_of_lt (Nat.lt_succ_self b),
        mul_zero, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [show a + (r + 1) = a + 1 + r by omega]
    rw [hshift, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← add_smul, ← gmSharpCoeff_u_pow_mul_dp_succ]

/-- `Θ` is locally Sen-nilpotent if `∀ m, ∃ N, ∏_{k=0}^{N-1} (Θ + k) m = 0`. -/
def IsLocallySenNilpotent (Θ : Module.End R M) : Prop :=
  ∀ m : M, ∃ N : ℕ, senRisingPoly Θ N m = 0

/-- The `n`-th divided-power operator `Θ_n : M →ₗ[R] M` of a `GmSharpPDAlgebra R`-comodule. -/
def gmSharpComoduleOp [TauCeti.Comodule R (GmSharpPDAlgebra R) M] (n : ℕ) : Module.End R M :=
  TauCeti.Comodule.coactComponent (R := R) (C := GmSharpPDAlgebra R) (M := M) (gmSharpCoeff R n)

/-- The canonical Sen endomorphism `Θ = -Θ_1` attached to a `GmSharpPDAlgebra R`-comodule. -/
def gmSharpComoduleSen [TauCeti.Comodule R (GmSharpPDAlgebra R) M] : Module.End R M :=
  -(gmSharpComoduleOp (R := R) (M := M) 1)

/-- Action of `gmSharpComoduleOp n` via `LinearMap.tensorComponent` on `coact`. -/
theorem gmSharpComoduleOp_apply [TauCeti.Comodule R (GmSharpPDAlgebra R) M] (n : ℕ) (m : M) :
    gmSharpComoduleOp (R := R) n m = LinearMap.tensorComponent (gmSharpCoeff R n)
      (TauCeti.Comodule.coact (R := R) (C := GmSharpPDAlgebra R) m) :=
  TauCeti.Comodule.coactComponent_apply (R := R) (C := GmSharpPDAlgebra R) (gmSharpCoeff R n) m

/-- The zeroth divided-power operator of a `GmSharpPDAlgebra R`-comodule is the identity. -/
@[simp] theorem gmSharpComoduleOp_zero [TauCeti.Comodule R (GmSharpPDAlgebra R) M] :
    gmSharpComoduleOp (R := R) (M := M) 0 = 1 := by
  ext m
  rw [gmSharpComoduleOp_apply,
    show gmSharpCoeff R 0 = Coalgebra.counit (R := R) (A := GmSharpPDAlgebra R) from
      LinearMap.ext gmSharpCoeff_zero_eq_counit,
    LinearMap.tensorComponent_def, LinearMap.comp_apply]
  exact TauCeti.Comodule.rid_lTensor_counit_coact (R := R) (C := GmSharpPDAlgebra R) m

/-- Composition identity `Θ_1 * Θ_n = Θ_{n+1} + n • Θ_n` for `GmSharpPDAlgebra R`-comodules. -/
theorem gmSharpComoduleOp_one_mul [TauCeti.Comodule R (GmSharpPDAlgebra R) M] (n : ℕ) :
    gmSharpComoduleOp (R := R) (M := M) 1 * gmSharpComoduleOp (R := R) (M := M) n =
      gmSharpComoduleOp (R := R) (M := M) (n + 1) +
        (n : R) • gmSharpComoduleOp (R := R) (M := M) n := by
  ext m
  rw [mul_apply_eq_comp, gmSharpComoduleOp, gmSharpComoduleOp,
    TauCeti.Comodule.coactComponent_coactComponent, gmSharpCoeff_one_conv]
  simp [gmSharpComoduleOp, TauCeti.Comodule.coactComponent_apply]

/-- Every divided-power operator `Θ_n` equals `senComoduleCoeff Θ n`. -/
theorem gmSharpComoduleOp_eq_senComoduleCoeff [TauCeti.Comodule R (GmSharpPDAlgebra R) M]
    (n : ℕ) : gmSharpComoduleOp (R := R) (M := M) n =
      senComoduleCoeff (gmSharpComoduleSen (R := R) (M := M)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [senComoduleCoeff_succ, ← ih, gmSharpComoduleSen, neg_neg,
      eq_sub_of_add_eq (gmSharpComoduleOp_one_mul (R := R) (M := M) n).symm, sub_mul,
      smul_mul_assoc, one_mul]

/-- The canonical Sen operator of any `GmSharpPDAlgebra R`-comodule is locally Sen-nilpotent. -/
theorem gmSharpComoduleSen_isLocallyNilpotent [TauCeti.Comodule R (GmSharpPDAlgebra R) M] :
    IsLocallySenNilpotent (gmSharpComoduleSen (R := R) (M := M)) := fun m ↦ by
  obtain ⟨N, hN0, _⟩ := tensorGmSharp_exists_sum
    (TauCeti.Comodule.coact (R := R) (C := GmSharpPDAlgebra R) m)
  refine ⟨N, ?_⟩
  have h := LinearMap.congr_fun (gmSharpComoduleOp_eq_senComoduleCoeff (R := R) (M := M) N) m
  rw [gmSharpComoduleOp_apply, hN0 N le_rfl, senComoduleCoeff, LinearMap.smul_apply] at h
  simpa [smul_smul, ← mul_pow] using congrArg (fun x : M ↦ ((-1 : R) ^ N) • x) h.symm

/-- Construct a `GmSharpPDAlgebra R`-comodule from any locally Sen-nilpotent endomorphism `Θ`. -/
@[instance_reducible]
def comoduleOfLocallySenNilpotent (Θ : Module.End R M) (hΘ : IsLocallySenNilpotent Θ) :
    TauCeti.Comodule R (GmSharpPDAlgebra R) M := by
  classical
  -- Step 1: Build the finite divided-power coaction map `ρ` independent of the cutoff `K`.
  let N0 : M → ℕ := fun m ↦ Classical.choose (hΘ m)
  have hN0 : ∀ m, senRisingPoly Θ (N0 m) m = 0 := fun m ↦ Classical.choose_spec (hΘ m)
  have hcz : ∀ {m : M} {N n : ℕ}, senRisingPoly Θ N m = 0 → N ≤ n →
      senComoduleCoeff Θ n m = 0 := fun hN hle ↦ by
    rw [senComoduleCoeff, LinearMap.smul_apply, senRisingPoly_map_zero_of_le hN hle, smul_zero]
  let ρFun : M → M ⊗[R] GmSharpPDAlgebra R := fun m ↦
    ∑ n ∈ Finset.range (N0 m), senComoduleCoeff Θ n m ⊗ₜ[R] gmSharpDP R n
  have hρ_eq : ∀ (m : M) (K : ℕ), senRisingPoly Θ K m = 0 →
      ρFun m = ∑ n ∈ Finset.range K, senComoduleCoeff Θ n m ⊗ₜ[R] gmSharpDP R n := fun m K hK ↦ by
    have hpad : ∀ A B, A ≤ B → senRisingPoly Θ A m = 0 →
        ∑ n ∈ Finset.range A, senComoduleCoeff Θ n m ⊗ₜ[R] gmSharpDP R n =
        ∑ n ∈ Finset.range B, senComoduleCoeff Θ n m ⊗ₜ[R] gmSharpDP R n := fun _ _ hAB hA ↦
      Finset.sum_subset (Finset.range_mono hAB) fun _ _ hn ↦ by
        rw [hcz hA (Nat.le_of_not_lt (by simpa [Finset.mem_range] using hn)),
          TensorProduct.zero_tmul]
    change ∑ n ∈ Finset.range (N0 m), senComoduleCoeff Θ n m ⊗ₜ[R] gmSharpDP R n = _
    rw [hpad (N0 m) (max (N0 m) K) (le_max_left _ _) (hN0 m),
      ← hpad K (max (N0 m) K) (le_max_right _ _) hK]
  let ρ : M →ₗ[R] M ⊗[R] GmSharpPDAlgebra R :=
    { toFun := ρFun
      map_add' := fun x y ↦ by
        let K := max (N0 x) (N0 y)
        have hx := senRisingPoly_map_zero_of_le (hN0 x) (le_max_left (N0 x) (N0 y))
        have hy := senRisingPoly_map_zero_of_le (hN0 y) (le_max_right (N0 x) (N0 y))
        rw [hρ_eq (x + y) K (by rw [map_add, hx, hy, add_zero]), hρ_eq x K hx, hρ_eq y K hy,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun r x ↦ by
        rw [hρ_eq (r • x) (N0 x) (by rw [map_smul, hN0 x, smul_zero]), RingHom.id_apply,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul'] }
  -- Step 2: Verify coassociativity and counitality by matching divided-power coefficients.
  refine TauCeti.Comodule.mk ρ ?_ ?_
  · ext m
    let K := N0 m
    have hK := hN0 m
    have hKb : ∀ b, senRisingPoly Θ K (senComoduleCoeff Θ b m) = 0 := fun b ↦ by
      have h1 := LinearMap.congr_fun (senComoduleCoeff_mul Θ K b) m
      simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply] at h1
      have hzero : senComoduleCoeff Θ K (senComoduleCoeff Θ b m) = 0 := by
        rw [h1]
        exact Finset.sum_eq_zero fun q _ ↦ by rw [hcz hK (Nat.le_add_right K q), smul_zero]
      rw [senComoduleCoeff, LinearMap.smul_apply] at hzero
      simpa [smul_smul, ← mul_pow] using congrArg (fun v : M ↦ ((-1 : R) ^ K) • v) hzero
    change (TensorProduct.assoc R M (GmSharpPDAlgebra R) (GmSharpPDAlgebra R))
        (ρ.rTensor (GmSharpPDAlgebra R) (ρ m)) =
      (Coalgebra.comul (R := R) (A := GmSharpPDAlgebra R)).lTensor M (ρ m)
    have hρm : ρ m = ∑ n ∈ Finset.range K, senComoduleCoeff Θ n m ⊗ₜ[R] gmSharpDP R n := rfl
    conv_lhs => rw [hρm]
    conv_rhs => rw [hρm]
    rw [map_sum, map_sum, map_sum]
    let T : ℕ → ℕ → ℕ → M ⊗[R] (GmSharpPDAlgebra R ⊗[R] GmSharpPDAlgebra R) := fun a b q ↦
      (gmSharpCoeff R b (gmSharpCoordU R ^ a * gmSharpDP R q) • senComoduleCoeff Θ (a + q) m) ⊗ₜ[R]
        (gmSharpDP R a ⊗ₜ[R] gmSharpDP R b)
    have hLHS : ∑ b ∈ Finset.range K, (TensorProduct.assoc R M _ _)
          (ρ.rTensor _ (senComoduleCoeff Θ b m ⊗ₜ[R] gmSharpDP R b)) =
        ∑ b ∈ Finset.range K, ∑ a ∈ Finset.range K, ∑ q ∈ Finset.range K, T a b q := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [LinearMap.rTensor_tmul, show ρ (senComoduleCoeff Θ b m) = _ from
        hρ_eq (senComoduleCoeff Θ b m) K (hKb b), TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [TensorProduct.assoc_tmul]
      have hmul := LinearMap.congr_fun (senComoduleCoeff_mul Θ a b) m
      simp only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply] at hmul
      rw [hmul, TensorProduct.sum_tmul]
      exact Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hb; omega))
        fun _ _ hq ↦ by
          rw [gmSharpCoeff_u_pow_mul_dp_eq_zero_of_lt
            (by rw [Finset.mem_range, not_lt] at hq; omega), zero_smul, TensorProduct.zero_tmul]
    have hRHS : ∑ k ∈ Finset.range K, (Coalgebra.comul (R := R) (A := GmSharpPDAlgebra R)).lTensor M
          (senComoduleCoeff Θ k m ⊗ₜ[R] gmSharpDP R k) =
        ∑ k ∈ Finset.range K, ∑ p ∈ Finset.antidiagonal k, ∑ b ∈ Finset.range K, T p.1 b p.2 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [LinearMap.lTensor_tmul, gmSharp_comul_dp, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun ⟨a, q⟩ hp ↦ ?_
      have haq : a + q = k := Finset.mem_antidiagonal.mp hp
      have hlt : a + q + 1 ≤ K := by have := Finset.mem_range.mp hk; omega
      conv_lhs => rw [gmSharp_u_pow_mul_dp_eq_sum a q]
      rw [TensorProduct.tmul_sum, TensorProduct.tmul_sum,
        ← Finset.sum_subset (Finset.range_mono hlt)]
      · exact Finset.sum_congr rfl fun _ _ ↦ by
          dsimp only [T]
          rw [haq, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      · intro _ _ hb
        dsimp only [T]
        rw [gmSharpCoeff_u_pow_mul_dp_eq_zero_of_gt
          (by rw [Finset.mem_range, not_lt] at hb; omega), zero_smul, TensorProduct.zero_tmul]
    rw [hLHS, hRHS]
    symm
    trans ∑ b ∈ Finset.range K, ∑ k ∈ Finset.range K, ∑ p ∈ Finset.antidiagonal k, T p.1 b p.2
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_sigma', ← Finset.sum_product']
      let S := (Finset.range K ×ˢ Finset.range K).filter fun y : ℕ × ℕ ↦ y.1 + y.2 < K
      trans ∑ y ∈ S, T y.1 b y.2
      · refine Finset.sum_nbij' (fun x ↦ (x.2.1, x.2.2)) (fun y ↦ ⟨y.1 + y.2, y⟩)
          (fun ⟨_, _, _⟩ hx ↦ by
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hx
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega)
          (fun ⟨_, _⟩ hy ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hy
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal]
            exact ⟨hy.2, trivial⟩)
          (fun ⟨_, _, _⟩ hx ↦ Sigma.ext (Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp hx).2)
            (heq_of_eq rfl)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · refine Finset.sum_subset (Finset.filter_subset _ _) fun ⟨_, _⟩ haq hnot ↦ ?_
        simp only [S, Finset.mem_filter, haq, true_and, not_lt] at hnot
        simp only [T, hcz hK hnot, smul_zero, TensorProduct.zero_tmul]
  · ext m
    change (Coalgebra.counit (R := R) (A := GmSharpPDAlgebra R)).lTensor M (ρ m) = m ⊗ₜ[R] 1
    rw [show ρ m = _ from hρ_eq m (max (N0 m) 1)
      (senRisingPoly_map_zero_of_le (hN0 m) (le_max_left (N0 m) 1)),
      map_sum, Finset.sum_eq_single 0]
    · simp
    · intro _ _ hn
      simp [hn]
    · exact fun h ↦
        absurd (Finset.mem_range.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))) h

/-- The `n`-th operator of `comoduleOfLocallySenNilpotent Θ hΘ` is `senComoduleCoeff Θ n`. -/
theorem comoduleOfLocallySenNilpotent_op (Θ : Module.End R M) (hΘ : IsLocallySenNilpotent Θ)
    (n : ℕ) : let _ := comoduleOfLocallySenNilpotent Θ hΘ
    gmSharpComoduleOp (R := R) (M := M) n = senComoduleCoeff Θ n := by
  let _ := comoduleOfLocallySenNilpotent Θ hΘ
  ext m
  rw [gmSharpComoduleOp_apply]
  change LinearMap.tensorComponent (gmSharpCoeff R n)
    (∑ k ∈ Finset.range (Classical.choose (hΘ m)),
      senComoduleCoeff Θ k m ⊗ₜ[R] gmSharpDP R k) = senComoduleCoeff Θ n m
  rw [tensorComponent_gmSharp_sum]
  split_ifs with hlt
  · rfl
  · rw [senComoduleCoeff, LinearMap.smul_apply,
      senRisingPoly_map_zero_of_le (Classical.choose_spec (hΘ m)) (Nat.le_of_not_lt hlt), smul_zero]

/-- A linear map intertwines `GmSharpPDAlgebra R`-coactions iff it commutes with Sen operators. -/
theorem gmSharpComoduleHom_iff_comm_sen {N : Type w} [AddCommGroup N] [Module R N]
    [TauCeti.Comodule R (GmSharpPDAlgebra R) M] [TauCeti.Comodule R (GmSharpPDAlgebra R) N]
    (f : M →ₗ[R] N) :
    (TensorProduct.map f LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := GmSharpPDAlgebra R) (M := M) =
      TauCeti.Comodule.coact (R := R) (C := GmSharpPDAlgebra R) (M := N) ∘ₗ f) ↔
    f ∘ₗ gmSharpComoduleSen (R := R) (M := M) = gmSharpComoduleSen (R := R) (M := N) ∘ₗ f := by
  constructor
  · intro hf
    ext m
    have h1 := congrArg (LinearMap.tensorComponent (gmSharpCoeff R 1)) (LinearMap.congr_fun hf m)
    simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id] at h1
    simp only [LinearMap.comp_apply, gmSharpComoduleSen, LinearMap.neg_apply, map_neg,
      gmSharpComoduleOp_apply, h1]
  · intro hcomm
    ext m
    refine tensorGmSharp_ext fun n ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.tensorComponent_map, LinearMap.comp_id,
      ← gmSharpComoduleOp_apply, gmSharpComoduleOp_eq_senComoduleCoeff, senComoduleCoeff,
      LinearMap.smul_apply, map_smul, senRisingPoly_comm_apply f hcomm n m]

/-- `Θ` is `I`-adically topologically quasi-nilpotent if `∀ e m, ∃ N, ∏_{k<N} (Θ+k) m ∈ I^e M`. -/
def IsAdicallySenNilpotent (I : Ideal R) (Θ : Module.End R M) : Prop :=
  ∀ (e : ℕ) (m : M), ∃ N : ℕ, senRisingPoly Θ N m ∈ (I ^ e • (⊤ : Submodule R M))

/-- Elemental characterization of `IsAdicallySenNilpotent` for principal ideals `Ideal.span {a}`. -/
theorem isAdicallySenNilpotent_span_singleton_iff (a : R) (Θ : Module.End R M) :
    IsAdicallySenNilpotent (Ideal.span {a}) Θ ↔
      ∀ (e : ℕ) (m : M), ∃ N : ℕ, ∃ y : M, senRisingPoly Θ N m = a ^ e • y := by
  have hmem : ∀ (e : ℕ) (x : M),
      x ∈ (Ideal.span {a} ^ e • (⊤ : Submodule R M)) ↔ ∃ y : M, x = a ^ e • y := fun e x ↦ by
    rw [Ideal.span_singleton_pow]
    constructor
    · intro hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro r hr m _
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
        exact ⟨c • m, by rw [mul_smul]⟩
      · rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩
        exact ⟨y₁ + y₂, (smul_add _ _ _).symm⟩
    · rintro ⟨y, rfl⟩
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  simp_rw [IsAdicallySenNilpotent, hmem]

private theorem end_maps_pow_smul_top (I : Ideal R) (Θ : Module.End R M) (e : ℕ) :
    (I ^ e • (⊤ : Submodule R M)) ≤ (I ^ e • (⊤ : Submodule R M)).comap Θ :=
  fun _ hx ↦ Submodule.smul_induction_on hx
    (fun _ hr _ _ ↦ by rw [Submodule.mem_comap, map_smul]; exact Submodule.smul_mem_smul hr trivial)
    fun _ _ hx hy ↦ Submodule.add_mem _ hx hy

private def adicSenLvl (I : Ideal R) (Θ : Module.End R M) (e : ℕ) :
    Module.End R (M ⧸ (I ^ e • (⊤ : Submodule R M))) :=
  Submodule.mapQ _ _ Θ (end_maps_pow_smul_top I Θ e)

private theorem adicSenLvl_isLocallyNilpotent (I : Ideal R) {Θ : Module.End R M}
    (hΘ : IsAdicallySenNilpotent I Θ) (e : ℕ) : IsLocallySenNilpotent (adicSenLvl I Θ e) :=
  fun q ↦ by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨N, hN⟩ := hΘ e m
    refine ⟨N, ?_⟩
    have hcomm : (Submodule.mkQ (I ^ e • (⊤ : Submodule R M))).comp Θ =
        (adicSenLvl I Θ e).comp (Submodule.mkQ _) := by
      ext x
      simp [adicSenLvl]
    change senRisingPoly (adicSenLvl I Θ e) N (Submodule.mkQ (I ^ e • (⊤ : Submodule R M)) m) = 0
    rw [← senRisingPoly_comm_apply (Submodule.mkQ _) hcomm N m]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hN

end CartierSenEquiv

section CartierSenMain

/-- Algebraic Cartier–Sen equivalence between `GmSharpPDAlgebra R`-comodules and locally
Sen-nilpotent endomorphisms. -/
def gmSharpComoduleEquivSen (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    TauCeti.Comodule R (GmSharpPDAlgebra R) M ≃
      {Θ : Module.End R M // IsLocallySenNilpotent Θ} where
  toFun C := ⟨@gmSharpComoduleSen R _ M _ _ C, @gmSharpComoduleSen_isLocallyNilpotent R _ M _ _ C⟩
  invFun Θ := comoduleOfLocallySenNilpotent Θ.1 Θ.2
  left_inv C := by
    let _ := C
    refine TauCeti.Comodule.ext (LinearMap.ext fun m ↦ tensorGmSharp_ext fun n ↦ ?_)
    have h1 := LinearMap.congr_fun
      (comoduleOfLocallySenNilpotent_op (gmSharpComoduleSen (R := R) (M := M))
        (gmSharpComoduleSen_isLocallyNilpotent (R := R) (M := M)) n) m
    rw [← gmSharpComoduleOp_eq_senComoduleCoeff (R := R) (M := M) n] at h1
    simpa [gmSharpComoduleOp_apply] using h1
  right_inv Θ := Subtype.ext (by
    change -(@gmSharpComoduleOp R _ M _ _ (comoduleOfLocallySenNilpotent Θ.1 Θ.2) 1) = Θ.1
    rw [comoduleOfLocallySenNilpotent_op, senComoduleCoeff_one, neg_neg])

/-- Compatible inverse system of `GmSharpPDAlgebra R`-comodules on `M / I^e M`. -/
@[ext] structure AdicGmSharpComodule (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] where
  /-- The `GmSharpPDAlgebra R`-comodule structure at level `e`. -/
  comodule : ∀ e : ℕ, TauCeti.Comodule R (GmSharpPDAlgebra R) (M ⧸ (I ^ e • (⊤ : Submodule R M)))
  /-- Compatibility with the transition maps `M / I^n M → M / I^m M` for `m ≤ n`. -/
  compat : ∀ {m n : ℕ} (hle : m ≤ n), let _ := comodule m; let _ := comodule n
    TensorProduct.map (Submodule.factorPow I M hle) LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := GmSharpPDAlgebra R) =
      TauCeti.Comodule.coact (R := R) (C := GmSharpPDAlgebra R) ∘ₗ Submodule.factorPow I M hle

/-- The `I`-adic Cartier–Sen equivalence on any `I`-adically complete `R`-module `M`. -/
def adicGmSharpComoduleEquivSen (R : Type u) [CommRing R] (I : Ideal R)
    (M : Type v) [AddCommGroup M] [Module R M] [IsAdicComplete I M] :
    AdicGmSharpComodule R I M ≃ {Θ : Module.End R M // IsAdicallySenNilpotent I Θ} where
  toFun C :=
    -- Step 1: Lift the levelwise Sen operators along the `I`-adic completion limit.
    have hcompat : ∀ {m n : ℕ} (hle : m ≤ n), Submodule.factorPow I M hle ∘ₗ
        ((@gmSharpComoduleSen R _ _ _ _ (C.comodule n)) ∘ₗ Submodule.mkQ _) =
        (@gmSharpComoduleSen R _ _ _ _ (C.comodule m)) ∘ₗ Submodule.mkQ _ := fun {m n} hle ↦ by
      let _ := C.comodule m
      let _ := C.comodule n
      have hc := (gmSharpComoduleHom_iff_comm_sen (Submodule.factorPow I M hle)).mp (C.compat hle)
      ext x
      simpa [Submodule.factorPow] using LinearMap.congr_fun hc (Submodule.mkQ _ x)
    ⟨IsAdicComplete.lift I (fun e ↦ (@gmSharpComoduleSen R _ _ _ _ (C.comodule e)) ∘ₗ
      Submodule.mkQ _) hcompat, fun e m ↦ by
      obtain ⟨N, hN⟩ := @gmSharpComoduleSen_isLocallyNilpotent R _ _ _ _ (C.comodule e)
        (Submodule.mkQ _ m)
      refine ⟨N, ?_⟩
      have h1 := senRisingPoly_comm_apply (Submodule.mkQ (I ^ e • (⊤ : Submodule R M)))
        (IsAdicComplete.mkQ_comp_lift (I := I)
          (f := fun k ↦ (@gmSharpComoduleSen R _ _ _ _ (C.comodule k)) ∘ₗ Submodule.mkQ _)
          hcompat e) N m
      rw [hN] at h1
      exact (Submodule.Quotient.mk_eq_zero _).mp h1⟩
  invFun Θ :=
    -- Step 2: Reconstruct levelwise comodules from the induced quotients `adicSenLvl I Θ e`.
    ⟨fun e ↦ comoduleOfLocallySenNilpotent (adicSenLvl I Θ.1 e)
      (adicSenLvl_isLocallyNilpotent I Θ.2 e), fun {m n} hle ↦ by
      let _ := comoduleOfLocallySenNilpotent (adicSenLvl I Θ.1 m)
        (adicSenLvl_isLocallyNilpotent I Θ.2 m)
      let _ := comoduleOfLocallySenNilpotent (adicSenLvl I Θ.1 n)
        (adicSenLvl_isLocallyNilpotent I Θ.2 n)
      refine (gmSharpComoduleHom_iff_comm_sen (Submodule.factorPow I M hle)).mpr ?_
      have hsen : ∀ e, @gmSharpComoduleSen R _ _ _ _ (comoduleOfLocallySenNilpotent
          (adicSenLvl I Θ.1 e) (adicSenLvl_isLocallyNilpotent I Θ.2 e)) = adicSenLvl I Θ.1 e :=
        fun _ ↦ by
          change -(@gmSharpComoduleOp R _ _ _ _ (comoduleOfLocallySenNilpotent _ _) 1) = _
          rw [comoduleOfLocallySenNilpotent_op, senComoduleCoeff_one, neg_neg]
      rw [hsen m, hsen n]
      ext x
      simp [adicSenLvl, Submodule.factorPow]⟩
  left_inv C := by
    ext e : 2
    dsimp only
    refine TauCeti.Comodule.ext (LinearMap.ext fun q ↦ tensorGmSharp_ext fun n ↦ ?_)
    rw [← @gmSharpComoduleOp_apply R _ _ _ _ (comoduleOfLocallySenNilpotent _ _),
      ← @gmSharpComoduleOp_apply R _ _ _ _ (C.comodule e), comoduleOfLocallySenNilpotent_op,
      show adicSenLvl I _ e = @gmSharpComoduleSen R _ _ _ _ (C.comodule e) by
        ext x; exact IsAdicComplete.mk_lift _ _ e x,
      ← @gmSharpComoduleOp_eq_senComoduleCoeff R _ _ _ _ (C.comodule e) n]
  right_inv Θ := by
    refine Subtype.ext (LinearMap.ext (congrFun (IsHausdorff.funext (I := I) fun e y ↦ ?_)))
    dsimp only
    rw [IsAdicComplete.mk_lift, LinearMap.comp_apply]
    change -(@gmSharpComoduleOp R _ _ _ _ (comoduleOfLocallySenNilpotent
      (adicSenLvl I Θ.1 e) (adicSenLvl_isLocallyNilpotent I Θ.2 e)) 1 (Submodule.mkQ _ y)) = _
    rw [comoduleOfLocallySenNilpotent_op, senComoduleCoeff_one, LinearMap.neg_apply, neg_neg]
    rfl

/-- On `ℤ_[p]`, `Θ = p · id` is `p`-adically quasi-nilpotent yet NOT locally Sen-nilpotent. -/
theorem padicInt_smul_p_isAdicallySenNilpotent (p : ℕ) [Fact p.Prime] :
    IsAdicallySenNilpotent (Ideal.span {(p : ℤ_[p])})
        ((p : ℤ_[p]) • (1 : Module.End ℤ_[p] ℤ_[p])) ∧
      ¬ IsLocallySenNilpotent ((p : ℤ_[p]) • (1 : Module.End ℤ_[p] ℤ_[p])) := by
  let Θ : Module.End ℤ_[p] ℤ_[p] := (p : ℤ_[p]) • (1 : Module.End ℤ_[p] ℤ_[p])
  have hval : ∀ (n : ℕ) (x : ℤ_[p]),
      senRisingPoly Θ n x = (∏ k ∈ Finset.range n, ((p : ℤ_[p]) + (k : ℤ_[p]))) * x := fun n x ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [senRisingPoly_succ_left, mul_apply_eq_comp, ih, Finset.prod_range_succ,
        mul_comm (∏ _ ∈ Finset.range n, _) ((p : ℤ_[p]) + (n : ℤ_[p])), mul_assoc]
      simp [Θ, add_mul]
  constructor
  · rw [isAdicallySenNilpotent_span_singleton_iff]
    intro e m
    refine ⟨e * p, ?_⟩
    have hdvd : (p : ℤ_[p]) ^ e ∣ ∏ k ∈ Finset.range (e * p), ((p : ℤ_[p]) + (k : ℤ_[p])) := by
      induction e with
      | zero => simp
      | succ e ih =>
        rw [Nat.succ_mul, Finset.prod_range_add, pow_succ]
        exact mul_dvd_mul ih (dvd_trans ⟨(e + 1 : ℤ_[p]), by push_cast; ring⟩
          (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Fact.out : p.Prime).pos)))
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c * m, by rw [hval, hc, smul_eq_mul, mul_assoc]⟩
  · intro hnil
    obtain ⟨N, hN⟩ := hnil 1
    rw [hval, mul_one] at hN
    exact Finset.prod_ne_zero_iff.mpr (fun k _ ↦ by
      have hpos : 0 < p + k := Nat.add_pos_left (Fact.out : p.Prime).pos k
      exact_mod_cast hpos.ne') hN

/-- Master theorem for `𝔾_m^♯` and the Cartier–Sen equivalence: `GmSharpHopf R` is a Hopf algebra,
algebraic `GmSharpPDAlgebra R`-comodules are bijective with locally Sen-nilpotent endomorphisms,
`p`-adic `𝔾_m^♯`-comodules on `p`-adically complete modules over `ℤ_[p]`-algebras are bijective
with `p`-adically quasi-nilpotent Sen operators, and `(ℤ_[p], p · id)` witnesses the gap. -/
theorem gmSharpPDHopfAlgebra_comoduleNilpotentSen (p : ℕ) [Fact p.Prime] :
    (∀ (R : Type u) [CommRing R],
      Nonempty (HopfAlgebra R (GmSharpHopf R)) ∧
      ∀ (M : Type v) [AddCommGroup M] [Module R M],
        Nonempty (TauCeti.Comodule R (GmSharpPDAlgebra R) M ≃
          {Θ : Module.End R M // IsLocallySenNilpotent Θ})) ∧
    (∀ (R : Type u) [CommRing R] [Algebra ℤ_[p] R] (M : Type v) [AddCommGroup M] [Module R M]
      [IsAdicComplete (Ideal.span {(p : R)}) M],
      Nonempty (AdicGmSharpComodule R (Ideal.span {(p : R)}) M ≃
        {Θ : Module.End R M // IsAdicallySenNilpotent (Ideal.span {(p : R)}) Θ})) ∧
    (IsAdicComplete (Ideal.span {(p : ℤ_[p])}) ℤ_[p] ∧
      IsAdicallySenNilpotent (Ideal.span {(p : ℤ_[p])})
        ((p : ℤ_[p]) • (1 : Module.End ℤ_[p] ℤ_[p])) ∧
      ¬ IsLocallySenNilpotent ((p : ℤ_[p]) • (1 : Module.End ℤ_[p] ℤ_[p]))) :=
  ⟨fun R _ ↦ ⟨⟨instHopfAlgebraGmSharpHopf R⟩, fun M _ _ ↦ ⟨gmSharpComoduleEquivSen R M⟩⟩,
   fun R _ _ M _ _ _ ↦ ⟨adicGmSharpComoduleEquivSen R (Ideal.span {(p : R)}) M⟩,
   ⟨PadicInt.maximalIdeal_eq_span_p (p := p) ▸ inferInstance,
    padicInt_smul_p_isAdicallySenNilpotent p⟩⟩

end CartierSenMain

/-! ### Section 3: Conjugate-Filtered Sen Modules, Extended Rees Shift, and Graded Higgs -/

section FilteredSen

/-- Conjugate-filtered Sen module `(M, Fil_•, Θ)` over `R`: an exhaustive increasing `ℤ`-filtration
`fil` and `R`-linear `sen` satisfying `Θ(Fil_i) ⊆ Fil_i` and `(Θ + i)(Fil_i) ⊆ Fil_{i-1}`. -/
structure FilteredSenModule (R : Type u) [CommRing R] where
  /-- Underlying carrier type. -/
  carrier : Type v
  /-- Additive abelian group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- `R`-module structure on `carrier`. -/
  module : Module R carrier
  /-- Increasing `ℤ`-indexed filtration `Fil_i M`. -/
  fil : ℤ → Submodule R carrier
  /-- Monotonicity `i ≤ j → Fil_i M ≤ Fil_j M`. -/
  monotone : Monotone fil
  /-- Exhaustiveness `⨆ i : ℤ, Fil_i M = ⊤`. -/
  exhaustive : ⨆ i : ℤ, fil i = ⊤
  /-- The `R`-linear Sen endomorphism `Θ`. -/
  sen : Module.End R carrier
  /-- Griffiths–Sen filtration stability `Θ(Fil_i M) ⊆ Fil_i M`. -/
  sen_fil : ∀ (i : ℤ) {x : carrier}, x ∈ fil i → sen x ∈ fil i
  /-- Griffiths–Sen shift `(Θ + i)(Fil_i M) ⊆ Fil_{i-1} M`. -/
  sen_add_id_fil : ∀ (i : ℤ) {x : carrier}, x ∈ fil i → sen x + i • x ∈ fil (i - 1)

/-- Scoped `AddCommGroup` instance on the carrier of a `FilteredSenModule`. -/
scoped instance instAddCommGroupFilteredSenCarrier {R : Type u} [CommRing R]
    (M : FilteredSenModule.{u, v} R) : AddCommGroup M.carrier := M.addCommGroup

/-- Scoped `Module` instance on the carrier of a `FilteredSenModule`. -/
scoped instance instModuleFilteredSenCarrier {R : Type u} [CommRing R]
    (M : FilteredSenModule.{u, v} R) : Module R M.carrier := M.module

/-- Construct a `FilteredSenModule R` from the shift axiom `(Θ + i)(Fil_i) ⊆ Fil_{i-1}`. -/
@[expose] def FilteredSenModule.mkOfShift {R : Type u} [CommRing R] (carrier : Type v)
    [AddCommGroup carrier] [Module R carrier] (fil : ℤ → Submodule R carrier)
    (monotone : Monotone fil) (exhaustive : ⨆ i : ℤ, fil i = ⊤) (sen : Module.End R carrier)
    (hshift : ∀ (i : ℤ) {x : carrier}, x ∈ fil i → sen x + i • x ∈ fil (i - 1)) :
    FilteredSenModule.{u, v} R where
  carrier := carrier
  addCommGroup := inferInstance
  module := inferInstance
  fil := fil
  monotone := monotone
  exhaustive := exhaustive
  sen := sen
  sen_fil := fun i x hx ↦ by
    have h1 := monotone (Int.sub_le_self i zero_le_one) (hshift i hx)
    simpa [add_sub_cancel_right] using
      Submodule.sub_mem (fil i) h1 (Submodule.smul_of_tower_mem (fil i) i hx)
  sen_add_id_fil := hshift

/-- Morphism of conjugate-filtered Sen modules over `R`. -/
@[ext] structure FilteredSenHom {R : Type u} [CommRing R]
    (M : FilteredSenModule.{u, v} R) (N : FilteredSenModule.{u, w} R) where
  /-- Underlying `R`-linear map. -/
  toLinearMap : M.carrier →ₗ[R] N.carrier
  /-- Filtration compatibility `f(Fil_i M) ⊆ Fil_i N`. -/
  map_fil : ∀ (i : ℤ) {x : M.carrier}, x ∈ M.fil i → toLinearMap x ∈ N.fil i
  /-- Equivariance with the Sen operators `f ∘ Θ_M = Θ_N ∘ f`. -/
  comm_sen : ∀ x : M.carrier, toLinearMap (M.sen x) = N.sen (toLinearMap x)

/-- Identity morphism of a `FilteredSenModule R`. -/
def FilteredSenHom.id {R : Type u} [CommRing R] (M : FilteredSenModule.{u, v} R) :
    FilteredSenHom M M := ⟨LinearMap.id, fun _ _ hx ↦ hx, fun _ ↦ rfl⟩

/-- Composition of morphisms of `FilteredSenModule R`. -/
def FilteredSenHom.comp {R : Type u} [CommRing R] {M : FilteredSenModule.{u, v} R}
    {N : FilteredSenModule.{u, w} R} {P : FilteredSenModule.{u, _} R}
    (g : FilteredSenHom N P) (f : FilteredSenHom M N) : FilteredSenHom M P :=
  ⟨g.toLinearMap.comp f.toLinearMap, fun i _ hx ↦ g.map_fil i (f.map_fil i hx),
   fun x ↦ by simp [f.comm_sen, g.comm_sen]⟩

/-- Underlying linear map of the identity morphism on a `FilteredSenModule`. -/
@[simp] theorem FilteredSenHom.id_toLinearMap {R : Type u} [CommRing R]
    (M : FilteredSenModule.{u, v} R) : (FilteredSenHom.id M).toLinearMap = LinearMap.id := by rfl

/-- Underlying linear map of a composite morphism of `FilteredSenModule`. -/
@[simp] theorem FilteredSenHom.comp_toLinearMap {R : Type u} [CommRing R]
    {M : FilteredSenModule.{u, v} R} {N : FilteredSenModule.{u, w} R}
    {P : FilteredSenModule.{u, _} R} (g : FilteredSenHom N P) (f : FilteredSenHom M N) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := by rfl

namespace FilteredSenModule

variable {R : Type u} [CommRing R]

/-- Upward inclusion along the increasing filtration `Fil_i M ≤ Fil_j M` for `i ≤ j`. -/
theorem mem_fil_of_le (M : FilteredSenModule.{u, v} R) {i j : ℤ} (hij : i ≤ j) {x : M.carrier}
    (hx : x ∈ M.fil i) : x ∈ M.fil j := M.monotone hij hx

/-- Exhaustiveness guarantees every element lies in `Fil_i M` for some `i : ℤ`. -/
theorem exists_mem_fil (M : FilteredSenModule.{u, v} R) (x : M.carrier) :
    ∃ i : ℤ, x ∈ M.fil i := by
  have hx : x ∈ ⨆ i : ℤ, M.fil i := by rw [M.exhaustive]; trivial
  have hdir : Directed (· ≤ ·) M.fil := fun i j ↦ ⟨max i j, M.monotone (le_max_left i j),
    M.monotone (le_max_right i j)⟩
  simpa [Submodule.mem_iSup_of_directed M.fil hdir] using hx

/-- The `i`-th associated graded piece `gr_i M = Fil_i M / Fil_{i-1} M`. -/
abbrev gr (M : FilteredSenModule.{u, v} R) (i : ℤ) : Type v :=
  M.fil i ⧸ (M.fil (i - 1)).comap (M.fil i).subtype

/-- Restriction of the Sen operator `Θ` to `Fil_i M`. -/
def senRestrict (M : FilteredSenModule.{u, v} R) (i : ℤ) : Module.End R (M.fil i) :=
  M.sen.restrict fun _ hx ↦ M.sen_fil i hx

/-- Coercion of `M.senRestrict i x` to `M.carrier`. -/
@[simp] theorem coe_senRestrict (M : FilteredSenModule.{u, v} R) (i : ℤ) (x : M.fil i) :
    (M.senRestrict i x : M.carrier) = M.sen x.1 := by rfl

/-- The Weyl shift linear map `(Θ + i) : Fil_i M →ₗ[R] Fil_{i-1} M`. -/
def weylShiftMap (M : FilteredSenModule.{u, v} R) (i : ℤ) : M.fil i →ₗ[R] M.fil (i - 1) where
  toFun x := ⟨M.sen x.1 + i • x.1, M.sen_add_id_fil i x.2⟩
  map_add' x y := Subtype.ext (by simp [smul_add]; abel)
  map_smul' r x := Subtype.ext (by dsimp; rw [map_smul, smul_add, smul_comm])

/-- Coercion of `M.weylShiftMap i x` to `M.carrier`. -/
@[simp] theorem coe_weylShiftMap (M : FilteredSenModule.{u, v} R) (i : ℤ) (x : M.fil i) :
    (M.weylShiftMap i x : M.carrier) = M.sen x.1 + i • x.1 := by rfl

/-- Induced Sen operator on `gr_i M = Fil_i M / Fil_{i-1} M`. -/
def senOnGr (M : FilteredSenModule.{u, v} R) (i : ℤ) : Module.End R (M.gr i) :=
  Submodule.mapQ _ _ (M.senRestrict i) fun _ hx ↦ by
    simpa [Submodule.mem_comap] using M.sen_fil (i - 1) hx

/-- On `gr_i M`, the Sen operator acts as scalar multiplication by `-i`. -/
theorem senOnGr_eq_neg_smul (M : FilteredSenModule.{u, v} R) (i : ℤ) (q : M.gr i) :
    M.senOnGr i q = (-i) • q := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.mkQ _ (M.senRestrict i x) = (-i) • Submodule.mkQ _ x
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change M.sen x.1 - (-i) • x.1 ∈ M.fil (i - 1)
  simpa [sub_neg_eq_add] using M.sen_add_id_fil i x.2

/-- Rising-factorial Sen operator lowers filtration degree into `Fil_{-1}`. -/
theorem senRisingPoly_mem_fil_neg_one (M : FilteredSenModule.{u, v} R) (n : ℕ) {x : M.carrier}
    (hx : x ∈ M.fil (n : ℤ)) : senRisingPoly M.sen (n + 1) x ∈ M.fil (-1) := by
  induction n generalizing x with
  | zero => simpa [senRisingPoly_one] using M.sen_add_id_fil 0 hx
  | succ n ih =>
    rw [senRisingPoly_succ, mul_apply_eq_comp]
    have h := M.sen_add_id_fil ((n + 1 : ℕ) : ℤ) hx
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
    exact ih (by simpa [Nat.cast_smul_eq_nsmul, natCast_zsmul, add_smul] using h)

/-- Every non-negatively filtered Sen module (`Fil_{-1} = ⊥`) is locally Sen-nilpotent. -/
theorem isLocallySenNilpotent_of_fil_neg_one_eq_bot (M : FilteredSenModule.{u, v} R)
    (hbot : M.fil (-1) = ⊥) : IsLocallySenNilpotent M.sen := fun x ↦ by
  obtain ⟨i, hi⟩ := M.exists_mem_fil x
  have hmem := M.senRisingPoly_mem_fil_neg_one i.toNat (M.monotone (by omega : i ≤ i.toNat) hi)
  rw [hbot, Submodule.mem_bot] at hmem
  exact ⟨i.toNat + 1, hmem⟩

/-- Canonical `GmSharpPDAlgebra R`-comodule attached to a non-negatively filtered Sen module. -/
@[instance_reducible]
def comoduleOfFilNegOneEqBot (M : FilteredSenModule.{u, v} R) (hbot : M.fil (-1) = ⊥) :
    TauCeti.Comodule R (GmSharpPDAlgebra R) M.carrier :=
  comoduleOfLocallySenNilpotent M.sen (M.isLocallySenNilpotent_of_fil_neg_one_eq_bot hbot)

/-- The extended Rees module `Rees(Fil_• M) = ⨁_{i : ℤ} Fil_i M`. -/
abbrev ExtendedRees (M : FilteredSenModule.{u, v} R) : Type v := ⨁ i : ℤ, M.fil i

/-- Degree-`+1` shift `t : Rees(Fil_• M) →ₗ[R] Rees(Fil_• M)` via `Fil_i ↪ Fil_{i+1}`. -/
def reesShiftT (M : FilteredSenModule.{u, v} R) : Module.End R M.ExtendedRees :=
  DirectSum.toModule R ℤ M.ExtendedRees fun i ↦
    (DirectSum.lof R ℤ (fun j ↦ M.fil j) (i + 1)).comp
      (Submodule.inclusion (M.monotone (show i ≤ i + 1 by omega)))

/-- Evaluation of `M.reesShiftT` on a summand generator `DirectSum.of _ i x`. -/
@[simp] theorem reesShiftT_of (M : FilteredSenModule.{u, v} R) (i : ℤ) (x : M.fil i) :
    M.reesShiftT (DirectSum.of (fun j ↦ M.fil j) i x) =
      DirectSum.of (fun j ↦ M.fil j) (i + 1) ⟨x.1, M.monotone (show i ≤ i + 1 by omega) x.2⟩ := by
  rw [reesShiftT, ← DirectSum.lof_eq_of R, DirectSum.toModule_lof]
  rfl

/-- Coordinate formula `(t z)_j = z_{j-1}` inside `M.carrier`. -/
theorem reesShiftT_apply_coe (M : FilteredSenModule.{u, v} R) (z : M.ExtendedRees) (j : ℤ) :
    ((M.reesShiftT z j : M.fil j) : M.carrier) = ((z (j - 1) : M.fil (j - 1)) : M.carrier) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    rw [reesShiftT_of]
    by_cases h : i + 1 = j
    · subst h
      rw [add_sub_cancel_right]
      simp
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
        DirectSum.of_eq_of_ne _ _ _ (by omega : j - 1 ≠ i)]
      rfl
  | add x y hx hy => simp [hx, hy]

/-- The extended Rees module is `t`-torsion-free: `reesShiftT` is injective. -/
theorem reesShiftT_injective (M : FilteredSenModule.{u, v} R) :
    Function.Injective M.reesShiftT := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  ext i
  have h := M.reesShiftT_apply_coe z (i + 1)
  rw [hz, DirectSum.zero_apply, Submodule.coe_zero, add_sub_cancel_right] at h
  exact h.symm

/-- Scoped `R[X]`-module structure on `M.ExtendedRees` with `X • z = M.reesShiftT z`. -/
scoped instance instModulePolyExtendedRees (M : FilteredSenModule.{u, v} R) :
    Module (Polynomial R) M.ExtendedRees :=
  Module.compHom M.ExtendedRees (Polynomial.aeval M.reesShiftT).toRingHom

/-- Multiplication by `Polynomial.X` on `M.ExtendedRees` agrees with `M.reesShiftT`. -/
@[simp] theorem reesPoly_X_smul (M : FilteredSenModule.{u, v} R) (z : M.ExtendedRees) :
    (Polynomial.X : Polynomial R) • z = M.reesShiftT z := by
  change (Polynomial.aeval M.reesShiftT Polynomial.X) z = M.reesShiftT z
  simp

/-- The lifted graded Sen operator `Θ_Rees` on `Rees(Fil_• M)`. -/
def reesSen (M : FilteredSenModule.{u, v} R) : Module.End R M.ExtendedRees :=
  DirectSum.lmap fun i ↦ M.senRestrict i

/-- Evaluation of `M.reesSen` on a summand generator `DirectSum.of _ i x`. -/
@[simp] theorem reesSen_of (M : FilteredSenModule.{u, v} R) (i : ℤ) (x : M.fil i) :
    M.reesSen (DirectSum.of (fun j ↦ M.fil j) i x) =
      DirectSum.of (fun j ↦ M.fil j) i (M.senRestrict i x) := by simp [reesSen]

/-- `Θ_Rees` commutes with `t`, so it is `R[t]`-linear. -/
theorem reesSen_comm_reesShiftT (M : FilteredSenModule.{u, v} R) :
    M.reesSen.comp M.reesShiftT = M.reesShiftT.comp M.reesSen := by
  refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, reesShiftT_of, reesSen_of]
  rfl

/-- Extended Rees Weyl-shift: `(Θ_Rees + i)(of i x) = t · of (i - 1) (weylShiftMap i x)`. -/
theorem reesSen_add_smul_eq_shiftT (M : FilteredSenModule.{u, v} R) (i : ℤ) (x : M.fil i) :
    M.reesSen (DirectSum.of (fun j ↦ M.fil j) i x) + i • DirectSum.of (fun j ↦ M.fil j) i x =
      M.reesShiftT (DirectSum.of (fun j ↦ M.fil j) (i - 1) (M.weylShiftMap i x)) := by
  ext k
  rw [DirectSum.add_apply, DirectSum.smul_apply, reesSen_of, Submodule.coe_add,
    AddSubgroupClass.coe_zsmul, M.reesShiftT_apply_coe]
  by_cases h : k = i
  · subst h
    simp
  · rw [DirectSum.of_eq_of_ne _ _ _ h, DirectSum.of_eq_of_ne _ _ _ h,
      DirectSum.of_eq_of_ne _ _ _ (by omega : k - 1 ≠ i - 1)]
    simp

/-- Canonical identification `Rees(Fil_• M) / t · Rees(Fil_• M) ≃ₗ[R] ⨁_{i : ℤ} gr_i M`. -/
def reesSpecialFiberEquivGr (M : FilteredSenModule.{u, v} R) :
    (M.ExtendedRees ⧸ LinearMap.range M.reesShiftT) ≃ₗ[R] ⨁ i : ℤ, M.gr i := by
  -- Step 1: Descend the degreewise quotient projection along `M.ExtendedRees ⧸ range t`.
  let proj : M.ExtendedRees →ₗ[R] ⨁ i : ℤ, M.gr i :=
    DirectSum.lmap fun i ↦ Submodule.mkQ ((M.fil (i - 1)).comap (M.fil i).subtype)
  have hker : LinearMap.range M.reesShiftT ≤ LinearMap.ker proj := by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      rw [reesShiftT_of]
      dsimp only [proj]
      rw [DirectSum.lmap_of, Submodule.mkQ_apply]
      have h0 : (Submodule.Quotient.mk ⟨x.1, M.monotone (show i ≤ i + 1 by omega) x.2⟩ :
          M.gr (i + 1)) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
          add_sub_cancel_right]
        exact x.2
      rw [h0, map_zero]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  let fwd := Submodule.liftQ (LinearMap.range M.reesShiftT) proj hker
  -- Step 2: Construct the inverse sending `[x] ∈ gr_i M` to `[ι_i x] ∈ Rees / t·Rees`.
  let bwd : (⨁ i : ℤ, M.gr i) →ₗ[R] (M.ExtendedRees ⧸ LinearMap.range M.reesShiftT) :=
    DirectSum.toModule R ℤ _ fun i ↦ Submodule.liftQ _
      ((Submodule.mkQ (LinearMap.range M.reesShiftT)).comp (DirectSum.lof R ℤ (fun j ↦ M.fil j) i))
      fun x hx ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
        refine ⟨DirectSum.of (fun j ↦ M.fil j) (i - 1)
          ⟨x.1, by simpa [Submodule.mem_comap] using hx⟩, ?_⟩
        ext k
        rw [M.reesShiftT_apply_coe, DirectSum.lof_eq_of]
        by_cases h : k = i
        · subst h
          simp
        · rw [DirectSum.of_eq_of_ne _ _ _ (by omega : k - 1 ≠ i - 1),
            DirectSum.of_eq_of_ne _ _ _ h]
          rfl
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine DirectSum.linearMap_ext R fun i ↦ Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_)
    change fwd (bwd (DirectSum.lof R ℤ M.gr i (Submodule.Quotient.mk x))) =
      DirectSum.lof R ℤ M.gr i (Submodule.Quotient.mk x)
    dsimp only [fwd, bwd, proj]
    rw [DirectSum.toModule_lof, Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply, DirectSum.lof_eq_of, DirectSum.lmap_of, Submodule.mkQ_apply,
      DirectSum.lof_eq_of]
  · refine Submodule.linearMap_qext _ (DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ ?_)
    change bwd (fwd (Submodule.Quotient.mk (DirectSum.lof R ℤ (fun j ↦ M.fil j) i x))) =
      Submodule.Quotient.mk (DirectSum.lof R ℤ (fun j ↦ M.fil j) i x)
    dsimp only [fwd, bwd, proj]
    rw [Submodule.liftQ_apply, DirectSum.lof_eq_of, DirectSum.lmap_of, Submodule.mkQ_apply,
      ← DirectSum.lof_eq_of R, DirectSum.toModule_lof, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, DirectSum.lof_eq_of]

/-- A filtered degree-`-1` operator `θ` induces a graded Higgs map `gr_i →ₗ[R] gr_{i-1}`. -/
def gradedHiggs (M : FilteredSenModule.{u, v} R) (θ : Module.End R M.carrier)
    (hθ : ∀ (i : ℤ) {x : M.carrier}, x ∈ M.fil i → θ x ∈ M.fil (i - 1)) (i : ℤ) :
    M.gr i →ₗ[R] M.gr (i - 1) :=
  Submodule.mapQ _ _ ⟨⟨fun x ↦ ⟨θ x.1, hθ i x.2⟩, fun _ _ ↦ Subtype.ext (map_add θ _ _)⟩,
    fun _ _ ↦ Subtype.ext (map_smul θ _ _)⟩ fun _ hx ↦ hθ (i - 1) hx

/-- Commuting filtered degree-`-1` operators induce commuting graded Higgs differentials. -/
theorem gradedHiggs_comm (M : FilteredSenModule.{u, v} R) (θ₁ θ₂ : Module.End R M.carrier)
    (h₁ : ∀ (i : ℤ) {x : M.carrier}, x ∈ M.fil i → θ₁ x ∈ M.fil (i - 1))
    (h₂ : ∀ (i : ℤ) {x : M.carrier}, x ∈ M.fil i → θ₂ x ∈ M.fil (i - 1))
    (hcomm : ∀ x, θ₁ (θ₂ x) = θ₂ (θ₁ x)) (i : ℤ) :
    (M.gradedHiggs θ₁ h₁ (i - 1)).comp (M.gradedHiggs θ₂ h₂ i) =
      (M.gradedHiggs θ₂ h₂ (i - 1)).comp (M.gradedHiggs θ₁ h₁ i) :=
  Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ congrArg Submodule.Quotient.mk
    (Subtype.ext (hcomm x.1)))

/-- If `Fil_{-1} = ⊥`, any degree-`-1` filtered Higgs operator `θ` is nilpotent on `Fil_n`. -/
theorem higgs_pow_eq_zero_of_fil_neg_one_eq_bot (M : FilteredSenModule.{u, v} R)
    (hbot : M.fil (-1) = ⊥) (θ : Module.End R M.carrier)
    (hθ : ∀ (i : ℤ) {x : M.carrier}, x ∈ M.fil i → θ x ∈ M.fil (i - 1))
    (n : ℕ) {x : M.carrier} (hx : x ∈ M.fil (n : ℤ)) : (θ ^ (n + 1)) x = 0 := by
  suffices h : (θ ^ (n + 1)) x ∈ M.fil (-1) by rwa [hbot, Submodule.mem_bot] at h
  induction n generalizing x with
  | zero => simpa using hθ 0 hx
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (by simpa [Nat.cast_add, add_sub_cancel_right] using hθ ((n + 1 : ℕ) : ℤ) hx)

end FilteredSenModule

section SmoothPolyModel

private theorem finsupp_eq_zero_of_degree_eq_zero {σ : Type*} {s : σ →₀ ℕ} (hs : s.degree = 0) :
    s = 0 := by
  ext k
  by_contra hk
  have hpos : 0 < s.degree := (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hk)).trans_lt' (Nat.pos_of_ne_zero hk)
  omega

/-- Degree filtration on `MvPolynomial σ R`: `restrictTotalDegree σ R i.toNat` for `i ≥ 0`. -/
def polyDegreeFil (σ : Type*) (R : Type u) [CommRing R] (i : ℤ) :
    Submodule R (MvPolynomial σ R) :=
  if 0 ≤ i then MvPolynomial.restrictTotalDegree σ R i.toNat else ⊥

/-- The `j`-th coordinate Higgs differential `∂/∂X_j` on `MvPolynomial σ R`. -/
def polyHiggsDeriv (σ : Type*) (R : Type u) [CommRing R] (j : σ) :
    Module.End R (MvPolynomial σ R) := (MvPolynomial.pderiv j).toLinearMap

/-- The Euler–Sen operator `Θ_Euler = -∑ j, X_j ∂/∂X_j` on `MvPolynomial σ R`. -/
def polyEulerSen (σ : Type*) [Fintype σ] (R : Type u) [CommRing R] :
    Module.End R (MvPolynomial σ R) :=
  -(∑ j : σ, (LinearMap.mulLeft R (MvPolynomial.X j)).comp (polyHiggsDeriv σ R j))

private theorem polyEulerSen_apply_homogeneous {σ : Type*} [Fintype σ] {R : Type u} [CommRing R]
    {f : MvPolynomial σ R} {d : ℕ} (hf : MvPolynomial.IsHomogeneous f d) :
    polyEulerSen σ R f = -(d • f) := by
  simp only [polyEulerSen, polyHiggsDeriv, LinearMap.neg_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, hf.sum_X_mul_pderiv]

/-- Mixed partial Higgs differentials commute on `MvPolynomial σ R`. -/
theorem polyHiggsDeriv_comm {σ : Type*} {R : Type u} [CommRing R] (j k : σ)
    (f : MvPolynomial σ R) :
    polyHiggsDeriv σ R j (polyHiggsDeriv σ R k f) =
      polyHiggsDeriv σ R k (polyHiggsDeriv σ R j f) := MvPolynomial.pderiv_comm j k f

/-- Each coordinate Higgs differential lowers total degree by one in `polyDegreeFil`. -/
theorem polyHiggsDeriv_mem_polyDegreeFil_pred {σ : Type*} {R : Type u} [CommRing R] (j : σ)
    (i : ℤ) {f : MvPolynomial σ R} (hf : f ∈ polyDegreeFil σ R i) :
    polyHiggsDeriv σ R j f ∈ polyDegreeFil σ R (i - 1) := by
  by_cases hi : 0 ≤ i
  · simp only [polyDegreeFil, hi, ↓reduceIte, MvPolynomial.restrictTotalDegree_eq_span] at hf
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [map_add]; exact Submodule.add_mem _ ha hb) (fun r _ _ ha ↦ by
      rw [map_smul]; exact Submodule.smul_mem _ r ha) hf
    rintro _ ⟨s, hs, rfl⟩
    by_cases hs0 : s.degree = 0
    · rw [finsupp_eq_zero_of_degree_eq_zero hs0]
      simp [polyHiggsDeriv]
    · have hsle : s.degree ≤ i.toNat := hs
      have hi1 : 0 ≤ i - 1 := by omega
      simp only [polyDegreeFil, hi1, ↓reduceIte]
      exact MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree σ R (by omega)
        ((MvPolynomial.isHomogeneous_monomial (d := s) (1 : R) rfl).pderiv)
  · simp only [polyDegreeFil, hi, ↓reduceIte, Submodule.mem_bot] at hf
    subst hf
    simp

/-- Smooth polynomial ring `MvPolynomial σ R` as a conjugate-filtered Sen module. -/
@[expose] def polyEulerFilteredSen (σ : Type*) [Fintype σ] (R : Type u) [CommRing R] :
    FilteredSenModule.{u, _} R :=
  FilteredSenModule.mkOfShift (MvPolynomial σ R) (polyDegreeFil σ R)
    (fun i j hij ↦ by
      by_cases hi : 0 ≤ i
      · simp only [polyDegreeFil, hi, le_trans hi hij, ↓reduceIte]
        exact MvPolynomial.restrictTotalDegree_mono σ R (Int.toNat_le_toNat hij)
      · simp [polyDegreeFil, hi])
    (eq_top_iff.mpr fun f _ ↦ Submodule.mem_iSup_of_mem (f.totalDegree : ℤ) (by
      simp only [polyDegreeFil, Nat.cast_nonneg, ↓reduceIte]
      exact (MvPolynomial.mem_restrictTotalDegree σ f.totalDegree f).mpr le_rfl))
    (polyEulerSen σ R)
    fun i f hf ↦ by
      by_cases hi : 0 ≤ i
      · simp only [polyDegreeFil, hi, ↓reduceIte, MvPolynomial.restrictTotalDegree_eq_span] at hf
        refine Submodule.span_induction ?_ (by simp)
          (fun _ _ _ _ ha hb ↦ by
            rw [map_add, smul_add, add_add_add_comm]; exact Submodule.add_mem _ ha hb)
          (fun r _ _ ha ↦ by
            rw [map_smul, smul_comm, ← smul_add]; exact Submodule.smul_mem _ r ha) hf
        rintro _ ⟨s, hs, rfl⟩
        have hsle : s.degree ≤ i.toNat := hs
        rw [polyEulerSen_apply_homogeneous (MvPolynomial.isHomogeneous_monomial (d := s) 1 rfl)]
        by_cases htop : s.degree = i.toNat
        · rw [show -(s.degree • MvPolynomial.monomial s (1 : R)) +
              i • MvPolynomial.monomial s (1 : R) = 0 by
            rw [htop, ← natCast_zsmul, Int.toNat_of_nonneg hi, neg_add_cancel]]
          exact Submodule.zero_mem _
        · have hi1 : 0 ≤ i - 1 := by omega
          simp only [polyDegreeFil, hi1, ↓reduceIte]
          have hmem : MvPolynomial.monomial s (1 : R) ∈
              MvPolynomial.restrictTotalDegree σ R (i - 1).toNat :=
            MvPolynomial.monomial_mem_restrictTotalDegree (by omega) 1
          exact Submodule.add_mem _ (Submodule.neg_mem _ (nsmul_mem hmem _))
            (Submodule.smul_of_tower_mem _ i hmem)
      · simp only [polyDegreeFil, hi, ↓reduceIte, Submodule.mem_bot] at hf
        subst hf
        simp

/-- Weyl commutation `[∂_j, Θ_Euler] = -∂_j` on `MvPolynomial σ R`. -/
theorem polyHiggsDeriv_comm_polyEulerSen {σ : Type*} [Fintype σ] {R : Type u} [CommRing R] (j : σ)
    (f : MvPolynomial σ R) :
    polyHiggsDeriv σ R j (polyEulerSen σ R f) - polyEulerSen σ R (polyHiggsDeriv σ R j f) =
      -(polyHiggsDeriv σ R j f) := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    calc polyHiggsDeriv σ R j (polyEulerSen σ R p) + polyHiggsDeriv σ R j (polyEulerSen σ R q) -
          (polyEulerSen σ R (polyHiggsDeriv σ R j p) + polyEulerSen σ R (polyHiggsDeriv σ R j q))
        = (polyHiggsDeriv σ R j (polyEulerSen σ R p) - polyEulerSen σ R (polyHiggsDeriv σ R j p)) +
          (polyHiggsDeriv σ R j (polyEulerSen σ R q) -
            polyEulerSen σ R (polyHiggsDeriv σ R j q)) := by abel
      _ = -(polyHiggsDeriv σ R j p + polyHiggsDeriv σ R j q) := by rw [hp, hq, neg_add]
  | monomial s r =>
    have h1 := MvPolynomial.isHomogeneous_monomial (d := s) r rfl
    have h2 : MvPolynomial.IsHomogeneous (polyHiggsDeriv σ R j (MvPolynomial.monomial s r))
        (s.degree - 1) := h1.pderiv
    rw [polyEulerSen_apply_homogeneous h1, map_neg, map_nsmul, polyEulerSen_apply_homogeneous h2,
      sub_neg_eq_add]
    rcases hd : s.degree with _ | d
    · rw [finsupp_eq_zero_of_degree_eq_zero hd]
      simp [polyHiggsDeriv]
    · simp only [Nat.add_sub_cancel, add_nsmul, one_nsmul, neg_add_rev, add_assoc, neg_add_cancel,
        add_zero]

/-- Master theorem uniting conjugate-filtered Sen modules, extended Rees Weyl shifts and special
fiber `Rees/t ≃ ⨁ gr_i`, commuting nilpotent graded Higgs differentials on `MvPolynomial (Fin 2) ℤ`,
and the sharp separation showing filtration stability alone neither implies the Griffiths–Sen shift
nor local Sen-nilpotence. -/
theorem filteredSen_reesShift_hodgeHiggs :
    (∀ (R : Type u) [CommRing R] (M : FilteredSenModule.{u, v} R),
      Function.Injective M.reesShiftT ∧
      M.reesSen.comp M.reesShiftT = M.reesShiftT.comp M.reesSen ∧
      (∀ (i : ℤ) (x : M.fil i), M.reesSen (DirectSum.of _ i x) + i • DirectSum.of _ i x =
        M.reesShiftT (DirectSum.of _ (i - 1) (M.weylShiftMap i x))) ∧
      Nonempty ((M.ExtendedRees ⧸ LinearMap.range M.reesShiftT) ≃ₗ[R] ⨁ i : ℤ, M.gr i) ∧
      (∀ (i : ℤ) (q : M.gr i), M.senOnGr i q = (-i) • q)) ∧
    (let M := polyEulerFilteredSen (Fin 2) ℤ;
      M.fil (-1) = ⊥ ∧ IsLocallySenNilpotent M.sen ∧
      M.sen (MvPolynomial.X 0 * MvPolynomial.X 1) =
        (-2 : ℤ) • (MvPolynomial.X 0 * MvPolynomial.X 1) ∧
      (∀ (i : ℤ), (M.gradedHiggs (polyHiggsDeriv (Fin 2) ℤ 0)
          (fun k _ hk ↦ polyHiggsDeriv_mem_polyDegreeFil_pred 0 k hk) (i - 1)).comp
        (M.gradedHiggs (polyHiggsDeriv (Fin 2) ℤ 1)
          (fun k _ hk ↦ polyHiggsDeriv_mem_polyDegreeFil_pred 1 k hk) i) =
        (M.gradedHiggs (polyHiggsDeriv (Fin 2) ℤ 1)
          (fun k _ hk ↦ polyHiggsDeriv_mem_polyDegreeFil_pred 1 k hk) (i - 1)).comp
        (M.gradedHiggs (polyHiggsDeriv (Fin 2) ℤ 0)
          (fun k _ hk ↦ polyHiggsDeriv_mem_polyDegreeFil_pred 0 k hk) i)) ∧
      (∀ (j : Fin 2) (n : ℕ) (f : MvPolynomial (Fin 2) ℤ), f ∈ M.fil (n : ℤ) →
        (polyHiggsDeriv (Fin 2) ℤ j ^ (n + 1)) f = 0)) ∧
    (∃ (fil : ℤ → Submodule ℤ ℤ) (Θ : Module.End ℤ ℤ),
      Monotone fil ∧ ⨆ i : ℤ, fil i = ⊤ ∧ (∀ i x, x ∈ fil i → Θ x ∈ fil i) ∧
      ¬ (∀ i x, x ∈ fil i → Θ x + i • x ∈ fil (i - 1)) ∧ ¬ IsLocallySenNilpotent Θ) := by
  refine ⟨fun R _ M ↦ ⟨M.reesShiftT_injective, M.reesSen_comm_reesShiftT,
    M.reesSen_add_smul_eq_shiftT, ⟨M.reesSpecialFiberEquivGr⟩, M.senOnGr_eq_neg_smul⟩, ?_, ?_⟩
  · dsimp only
    have hbot : (polyEulerFilteredSen (Fin 2) ℤ).fil (-1) = ⊥ := by
      change polyDegreeFil (Fin 2) ℤ (-1) = ⊥
      simp [polyDegreeFil]
    refine ⟨hbot, (polyEulerFilteredSen (Fin 2) ℤ).isLocallySenNilpotent_of_fil_neg_one_eq_bot hbot,
      ?_, fun i ↦ (polyEulerFilteredSen (Fin 2) ℤ).gradedHiggs_comm _ _ _ _
        (fun f ↦ polyHiggsDeriv_comm 0 1 f) i,
      fun j n f hf ↦ (polyEulerFilteredSen (Fin 2) ℤ).higgs_pow_eq_zero_of_fil_neg_one_eq_bot hbot _
        (fun k _ hk ↦ polyHiggsDeriv_mem_polyDegreeFil_pred j k hk) n hf⟩
    have hhom : MvPolynomial.IsHomogeneous
        (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) 2 :=
      (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).mul (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    change polyEulerSen (Fin 2) ℤ (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) =
      (-2 : ℤ) • (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)
    rw [polyEulerSen_apply_homogeneous hhom]
    simp
  · refine ⟨fun i ↦ if 0 ≤ i then ⊤ else ⊥, LinearMap.id,
      fun i j hij ↦ by
        by_cases hi : 0 ≤ i <;> simp [hi, show 0 ≤ i → 0 ≤ j from fun h ↦ le_trans h hij],
      eq_top_iff.mpr fun x _ ↦ Submodule.mem_iSup_of_mem (0 : ℤ) (by simp),
      fun i x hx ↦ hx, fun hshift ↦ by simpa using hshift 0 1 (by simp), fun hnil ↦ ?_⟩
    obtain ⟨N, hN⟩ := hnil 1
    have hval : ∀ n : ℕ, senRisingPoly (LinearMap.id : Module.End ℤ ℤ) n 1 =
        (Nat.factorial n : ℤ) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [senRisingPoly_succ_left, mul_apply_eq_comp, ih, Nat.factorial_succ]
        change (n.factorial : ℤ) + (n : ℤ) * (n.factorial : ℤ) = _
        push_cast
        ring
    rw [hval] at hN
    exact Nat.factorial_ne_zero N (Int.ofNat.inj hN)

end SmoothPolyModel

end FilteredSen

end PaperLib.AlgebraicGeometry.FormalScheme
