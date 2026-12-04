/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootSplit
public import PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

/-!
# Cusp-Modified Sections and Linear Parabolic Discrepancy Bounds

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CuspRootSplit` and `UnipotentCocycleGrowth`, additive integer-functional bounds, right-equivariant
cusp sections, and linear archimedean discrepancy bounds for two-step parabolic returns (`5 ≤ N`):

1. **Archimedean Valuation Bounds for Additive Functionals on `𝓞 F₀` (`bound_add_int`)**:
   uses `RingOfIntegers.basis` and `canonicalEmbedding.latticeBasis` to bound every additive
   homomorphism `φ : 𝓞 F₀ →+ ℝ` linearly by `∑ w : InfinitePlace F₀, w (algebraMap (𝓞 F₀) F₀ r)`.
2. **Right-Equivariant Cusp Sections and Level-Refined Parabolic Radicals (`cuspSec`, `pairStep`,
   `CuspRad`, `cuspRadSub`, `cusp_step_linear`, `5 ≤ N`)**:
   constructs right-`cuspUpperSub`-equivariant sections `cuspSec`, proves that block-upper
   conjugation maps `cuspRadSub δ_b (pairStep d_a d_b)` into `cuspUpperSub δ_a d_a`, and establishes
   the two-step cancellation and linear valuation bound `cusp_step_linear`.
-/

public noncomputable section

open NumberField
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CongruenceRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.UpperUnipotentSplit
open PaperLib.Algebra.KTheory.GarlandSiegel.UnipotentCocycleGrowth
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CuspRootSplit
open scoped BigOperators commutatorElement Matrix MatrixGroups NumberField

namespace PaperLib.Algebra.KTheory.GarlandSiegel.CuspParabolicLinear

/-! ### 1. Archimedean Valuation Bounds for Additive Functionals on `𝓞 F₀` -/

/-- Every additive homomorphism `φ : 𝓞 F₀ →+ ℝ` is linearly bounded by the sum of archimedean
valuations over `InfinitePlace F₀` (`\label{lem:gs-cpl-add-int}`). -/
theorem bound_add_int {F₀ : Type*} [Field F₀] [NumberField F₀] (φ : 𝓞 F₀ →+ ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ r : 𝓞 F₀, |φ r| ≤ C * ∑ w : InfinitePlace F₀, w (algebraMap (𝓞 F₀) F₀ r) := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (𝓞 F₀)
  let bZ : Module.Basis ι ℤ (𝓞 F₀) := NumberField.RingOfIntegers.basis F₀
  let bC : Module.Basis ι ℂ ((F₀ →+* ℂ) → ℂ) := NumberField.canonicalEmbedding.latticeBasis F₀
  let C_i (i : ι) : ℝ :=
    ∑ σ : (F₀ →+* ℂ), ‖bC.repr (Pi.single σ (1 : ℂ)) i‖
  have hCi_nn : ∀ i : ι, 0 ≤ C_i i := fun i ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let C_tot : ℝ := ∑ i : ι, |φ (bZ i)| * C_i i
  have hCtot_nn : 0 ≤ C_tot :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hCi_nn i)
  refine ⟨C_tot, hCtot_nn, fun r ↦ ?_⟩
  let S_r : ℝ := ∑ w : InfinitePlace F₀, w (algebraMap (𝓞 F₀) F₀ r)
  let v : (F₀ →+* ℂ) → ℂ := NumberField.canonicalEmbedding F₀ (algebraMap (𝓞 F₀) F₀ r)
  have hv_sum : v = ∑ σ : (F₀ →+* ℂ), v σ • Pi.single σ (1 : ℂ) := by
    ext τ
    rw [Finset.sum_apply, Finset.sum_eq_single τ]
    · simp
    · intro σ _ hστ
      simp [Pi.single_eq_of_ne (Ne.symm hστ)]
    · intro hτ
      exact False.elim (hτ (Finset.mem_univ τ))
  have hcoord_le : ∀ i : ι, |((bZ.repr r i : ℤ) : ℝ)| ≤ C_i i * S_r := fun i ↦ by
    have hrepr_eq : bC.repr v i = ((bZ.repr r i : ℤ) : ℂ) := by
      dsimp only [bC, bZ, v]
      rw [NumberField.canonicalEmbedding.integralBasis_repr_apply,
        NumberField.integralBasis_repr_apply]
      simp
    have hnorm_eq : ‖bC.repr v i‖ = |((bZ.repr r i : ℤ) : ℝ)| := by
      rw [hrepr_eq, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    have hexp : bC.repr v i =
        ∑ σ : (F₀ →+* ℂ), v σ * bC.repr (Pi.single σ (1 : ℂ)) i := by
      let coord_i : ((F₀ →+* ℂ) → ℂ) →ₗ[ℂ] ℂ := bC.coord i
      change coord_i v = _
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [LinearMap.map_smul, smul_eq_mul]
      rfl
    have hv_σ_le : ∀ σ : (F₀ →+* ℂ), ‖v σ‖ ≤ S_r := fun σ ↦ by
      have hmk : ‖v σ‖ = (InfinitePlace.mk σ) (algebraMap (𝓞 F₀) F₀ r) := rfl
      rw [hmk]
      exact Finset.single_le_sum (f := fun w : InfinitePlace F₀ ↦ w (algebraMap (𝓞 F₀) F₀ r))
        (fun w _ ↦ apply_nonneg w _) (Finset.mem_univ _)
    rw [← hnorm_eq, hexp]
    calc ‖∑ σ : (F₀ →+* ℂ), v σ * bC.repr (Pi.single σ (1 : ℂ)) i‖
        ≤ ∑ σ : (F₀ →+* ℂ), ‖v σ * bC.repr (Pi.single σ (1 : ℂ)) i‖ := norm_sum_le _ _
      _ = ∑ σ : (F₀ →+* ℂ), ‖v σ‖ * ‖bC.repr (Pi.single σ (1 : ℂ)) i‖ := by
          refine Finset.sum_congr rfl fun σ _ ↦ norm_mul _ _
      _ ≤ ∑ σ : (F₀ →+* ℂ), S_r * ‖bC.repr (Pi.single σ (1 : ℂ)) i‖ :=
          Finset.sum_le_sum fun σ _ ↦
            mul_le_mul_of_nonneg_right (hv_σ_le σ) (norm_nonneg _)
      _ = C_i i * S_r := by
          rw [← Finset.mul_sum, mul_comm]
  have hφ_sum : φ r = ∑ i : ι, ((bZ.repr r i : ℤ) : ℝ) * φ (bZ i) := by
    conv_lhs => rw [← bZ.sum_repr r]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul]
  rw [hφ_sum]
  calc |∑ i : ι, ((bZ.repr r i : ℤ) : ℝ) * φ (bZ i)|
      ≤ ∑ i : ι, |((bZ.repr r i : ℤ) : ℝ) * φ (bZ i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |φ (bZ i)| * |((bZ.repr r i : ℤ) : ℝ)| := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm]
    _ ≤ ∑ i : ι, |φ (bZ i)| * (C_i i * S_r) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord_le i) (abs_nonneg _)
    _ = C_tot * S_r := by
        dsimp only [C_tot]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-! ### 2. Right-`cuspUpperSub`-Equivariant Central-Cover Sections (`5 ≤ N`) -/

/-- Coset residual `(Quotient.out (mk γ))⁻¹ * γ` lies in `cuspUpperSub δ d`
(`\label{def:gs-cpl-sec}`). -/
theorem mem_cusp_coset {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀) (d : ℕ)
    (γ : congElem F₀ N) :
    ((Quotient.out (QuotientGroup.mk (s := cuspUpperSub δ d) γ))⁻¹ * γ) ∈ cuspUpperSub δ d := by
  have heq : QuotientGroup.mk (s := cuspUpperSub δ d)
      (Quotient.out (QuotientGroup.mk (s := cuspUpperSub δ d) γ)) =
      QuotientGroup.mk (s := cuspUpperSub δ d) γ :=
    Quotient.out_eq _
  exact QuotientGroup.eq.mp heq

/-- Right-`cuspUpperSub`-equivariant central-cover section attached to a cusp `(δ, d)` (`5 ≤ N`)
(`\label{def:gs-cpl-sec}`). -/
@[expose]
def cuspSec {F₀ : Type*} [Field F₀] [CharZero F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    (γ : congElem F₀ N) :
    CentralCover (congElem F₀ N) α :=
  let r := Quotient.out (QuotientGroup.mk (s := cuspUpperSub δ d) γ)
  (⟨r, 0⟩ : CentralCover (congElem F₀ N) α) *
    cuspSplit hBass hN δ hd hclear ⟨r⁻¹ * γ, mem_cusp_coset δ d γ⟩

/-- Base projection `(cuspSec ... γ).base = γ` (`\label{def:gs-cpl-sec}`). -/
@[scoped simp]
theorem cuspSec_base {F₀ : Type*} [Field F₀] [CharZero F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    (γ : congElem F₀ N) :
    (cuspSec hBass hN δ hd hclear (α := α) γ).base = γ := by
  dsimp only [cuspSec]
  let r := Quotient.out (QuotientGroup.mk (s := cuspUpperSub δ d) γ)
  change r * (cuspSplit hBass hN δ hd hclear (α := α) ⟨r⁻¹ * γ, _⟩).base = γ
  rw [cuspSplit_base]
  group

/-- Exact right-multiplication equivariance
`cuspSec ... (γ * u.1) = cuspSec ... γ * cuspSplit ... u` (`\label{def:gs-cpl-sec}`). -/
theorem cuspSec_mul {F₀ : Type*} [Field F₀] [CharZero F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δ : GL (Fin N) F₀) {d : ℕ} (hd : 0 < d)
    (hclear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (d : F₀) * (δ : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (d : F₀) * (((δ⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {α : congElem F₀ N × congElem F₀ N → ℝ}
    [Fact (NormCocycle (congElem F₀ N) α)]
    (γ : congElem F₀ N) (u : cuspUpperSub δ d) :
    cuspSec hBass hN δ hd hclear (α := α) (γ * u.1) =
      cuspSec hBass hN δ hd hclear (α := α) γ *
        cuspSplit hBass hN δ hd hclear (α := α) u := by
  have hcoset : QuotientGroup.mk (s := cuspUpperSub δ d) (γ * u.1) =
      QuotientGroup.mk (s := cuspUpperSub δ d) γ := by
    rw [QuotientGroup.eq]
    have hmem : (γ * u.1)⁻¹ * γ = (u.1)⁻¹ := by group
    rw [hmem]
    exact (cuspUpperSub δ d).inv_mem u.2
  dsimp only [cuspSec]
  let r := Quotient.out (QuotientGroup.mk (s := cuspUpperSub δ d) γ)
  let rc := Quotient.out (QuotientGroup.mk (s := cuspUpperSub δ d) (γ * u.1))
  have hrr : rc = r := congrArg Quotient.out hcoset
  have hsub : (⟨rc⁻¹ * (γ * u.1), mem_cusp_coset δ d (γ * u.1)⟩ : cuspUpperSub δ d) =
      ⟨r⁻¹ * γ, mem_cusp_coset δ d γ⟩ * u := by
    apply Subtype.ext
    change rc⁻¹ * (γ * u.1) = (r⁻¹ * γ) * u.1
    rw [hrr]
    group
  change (⟨rc, 0⟩ : CentralCover _ α) *
      cuspSplit hBass hN δ hd hclear ⟨rc⁻¹ * (γ * u.1), mem_cusp_coset δ d (γ * u.1)⟩ =
    (⟨r, 0⟩ : CentralCover _ α) *
      cuspSplit hBass hN δ hd hclear ⟨r⁻¹ * γ, mem_cusp_coset δ d γ⟩ *
      cuspSplit hBass hN δ hd hclear u
  rw [hsub, map_mul, hrr, mul_assoc]

/-! ### 3. Level-Refined Cusp Radicals and Linear Two-Step Discrepancy (`5 ≤ N`) -/

/-- Paired cusp level `cuspStep db * (cuspStep da * (da * db) ^ 2)` clearing parabolic conjugation
between cusps of denominators `da` and `db` (`\label{def:gs-cpl-rad}`). -/
@[expose]
def pairStep (da db : ℕ) : ℕ :=
  cuspStep db * (cuspStep da * (da * db) ^ 2)

/-- Positivity `0 < pairStep da db` when `0 < da` and `0 < db` (`\label{def:gs-cpl-rad}`). -/
@[scoped simp]
theorem pairStep_pos {da db : ℕ} (hda : 0 < da) (hdb : 0 < db) :
    0 < pairStep da db := by
  dsimp only [pairStep]
  exact Nat.mul_pos (cuspStep_pos hdb)
    (Nat.mul_pos (cuspStep_pos hda) (pow_pos (Nat.mul_pos hda hdb) 2))

/-- Level-`K` block-unipotent radical matrix predicate (`\label{def:gs-cpl-rad}`). -/
@[expose]
def CuspRad {F₀ : Type*} [Field F₀] {N : ℕ} (K : ℕ) (b : Fin N → ℕ)
    (V : Matrix (Fin N) (Fin N) F₀) : Prop :=
  IsUnipRad b V ∧
    ∀ i j : Fin N, i < j → ∃ r : 𝓞 F₀, (K : F₀) * algebraMap (𝓞 F₀) F₀ r = V i j

/-- Identity matrix satisfies `CuspRad K b` (`\label{def:gs-cpl-rad}`). -/
@[scoped simp]
theorem cuspRad_one {F₀ : Type*} [Field F₀] {N : ℕ} (K : ℕ) (b : Fin N → ℕ) :
    CuspRad K b (1 : Matrix (Fin N) (Fin N) F₀) :=
  ⟨⟨fun _ ↦ Matrix.one_apply_eq _, fun _ _ _ hij ↦ Matrix.one_apply_ne hij⟩,
    fun _ _ hij ↦ ⟨0, by rw [map_zero, mul_zero, Matrix.one_apply_ne hij.ne]⟩⟩

/-- Multiplicative closure of `CuspRad K b` for monotone `b` (`\label{def:gs-cpl-rad}`). -/
theorem cuspRad_mul {F₀ : Type*} [Field F₀] {N K : ℕ} {b : Fin N → ℕ} (hb : Monotone b)
    {A B : Matrix (Fin N) (Fin N) F₀} (hA : CuspRad K b A) (hB : CuspRad K b B) :
    CuspRad K b (A * B) := by
  have hAtri := unipRad_upper hb hA.1
  have hBtri := unipRad_upper hb hB.1
  have hrad : IsUnipRad b (A * B) := by
    refine ⟨fun i ↦ ?_, fun i j hji hij ↦ ?_⟩
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hA.1.1 i, hB.1.1 i, one_mul]
      · intro k _ hki
        rcases le_total (b k) (b i) with hle | hge
        · rw [hA.1.2 i k hle hki.symm, zero_mul]
        · rw [hB.1.2 k i hge hki, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    · rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hki : k = i
      · subst hki
        rw [hA.1.1 k, one_mul, hB.1.2 k j hji hij]
      · by_cases hkj : k = j
        · subst hkj
          rw [hB.1.1 k, mul_one, hA.1.2 i k hji hij]
        · by_cases hbk : b k ≤ b i
          · rw [hA.1.2 i k hbk (Ne.symm hki), zero_mul]
          · have hjk : b j ≤ b k := by omega
            rw [hB.1.2 k j hjk hkj, mul_zero]
  refine ⟨hrad, fun i j hij ↦ ?_⟩
  let termR (k : Fin N) : 𝓞 F₀ :=
    if hki : k = i then (hB.2 i j hij).choose
    else if hkj : k = j then (hA.2 i j hij).choose
    else if hmid : i < k ∧ k < j then
      (K : 𝓞 F₀) * (hA.2 i k hmid.1).choose * (hB.2 k j hmid.2).choose
    else 0
  refine ⟨∑ k : Fin N, termR k, ?_⟩
  rw [map_sum, Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [termR]
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceDIte, hA.1.1 k, one_mul]
    exact (hB.2 k j hij).choose_spec
  · simp only [hki, ↓reduceDIte]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceDIte, hB.1.1 k, mul_one]
      exact (hA.2 i k hij).choose_spec
    · simp only [hkj, ↓reduceDIte]
      by_cases hmid : i < k ∧ k < j
      · rw [dite_eq_left_of_eq_true (eq_true hmid), map_mul, map_mul, map_natCast]
        let ra := (hA.2 i k hmid.1).choose
        let rb := (hB.2 k j hmid.2).choose
        have ha_eq : (K : F₀) * algebraMap (𝓞 F₀) F₀ ra = A i k := (hA.2 i k hmid.1).choose_spec
        have hb_eq : (K : F₀) * algebraMap (𝓞 F₀) F₀ rb = B k j := (hB.2 k j hmid.2).choose_spec
        calc (K : F₀) * ((K : F₀) * algebraMap (𝓞 F₀) F₀ ra * algebraMap (𝓞 F₀) F₀ rb)
            = ((K : F₀) * algebraMap (𝓞 F₀) F₀ ra) *
                ((K : F₀) * algebraMap (𝓞 F₀) F₀ rb) := by ring
          _ = A i k * B k j := by rw [ha_eq, hb_eq]
      · rw [dite_eq_right_of_eq_false (eq_false hmid), map_zero, mul_zero]
        rcases lt_or_gt_of_ne hki with hlt_i | hgt_i
        · rw [hAtri.2 i k hlt_i, zero_mul]
        · have hgt_j : j < k := lt_of_le_of_ne (not_lt.mp fun hlt_j ↦ hmid ⟨hgt_i, hlt_j⟩)
            (Ne.symm hkj)
          rw [hBtri.2 k j hgt_j, mul_zero]

/-- Left-inverse closure `B * A = 1 → CuspRad K b A → CuspRad K b B` for monotone `b`
(`\label{def:gs-cpl-rad}`). -/
theorem cuspRad_inv {F₀ : Type*} [Field F₀] {N K : ℕ} {b : Fin N → ℕ} (hb : Monotone b)
    {A B : Matrix (Fin N) (Fin N) F₀} (hBA : B * A = 1) (hA : CuspRad K b A) :
    CuspRad K b B := by
  have hAtri := unipRad_upper hb hA.1
  obtain ⟨hBdiag, hBlow⟩ := upper_tri_inv hBA hAtri.1 hAtri.2
  have hBrad : IsUnipRad b B := by
    refine ⟨hBdiag, fun i j hji hij ↦ ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hb_eq : b i = b j := le_antisymm (hb (le_of_lt hlt)) hji
      have hstep : ∀ s : ℕ, ∀ p q : Fin N, q.1 = p.1 + s → p < q → b p = b q → B p q = 0 := by
        intro s
        induction s using Nat.strongRecOn with
        | ind s ih =>
          intro p q hqs hpq hbpq
          have hz : (B * A) p q = 0 := by
            rw [hBA]
            exact Matrix.one_apply_ne hpq.ne
          rw [Matrix.mul_apply, Finset.sum_eq_single q] at hz
          · rwa [hA.1.1 q, mul_one] at hz
          · intro k _ hkq
            rcases lt_trichotomy k p with hkp | rfl | hpk
            · rw [hBlow p k hkp, zero_mul]
            · rw [hA.1.2 k q (le_of_eq hbpq.symm) hpq.ne, mul_zero]
            · rcases lt_or_gt_of_ne hkq with hkq_lt | hkq_gt
              · have hbk : b p = b k :=
                  le_antisymm (hb (le_of_lt hpk)) (hbpq ▸ hb (le_of_lt hkq_lt))
                rw [ih (k.1 - p.1) (by omega) p k (by omega) hpk hbk, zero_mul]
              · rw [hAtri.2 k q hkq_gt, mul_zero]
          · intro hq
            exact False.elim (hq (Finset.mem_univ q))
      exact hstep (j.1 - i.1) i j (by omega) hlt hb_eq
    · exact hBlow i j hgt
  refine ⟨hBrad, ?_⟩
  have hdiv : ∀ s : ℕ, ∀ i j : Fin N, j.1 = i.1 + s → i < j →
      ∃ r : 𝓞 F₀, (K : F₀) * algebraMap (𝓞 F₀) F₀ r = B i j := by
    intro s
    induction s using Nat.strongRecOn with
    | ind s ih =>
      intro i j hjs hij
      have hz : (B * A) i j = 0 := by
        rw [hBA]
        exact Matrix.one_apply_ne hij.ne
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        hA.1.1 j, mul_one] at hz
      have hBij : B i j = -∑ k ∈ Finset.univ.erase j, B i k * A k j :=
        eq_neg_of_add_eq_zero_left hz
      have hterm : ∀ k ∈ Finset.univ.erase j,
          ∃ r : 𝓞 F₀, (K : F₀) * algebraMap (𝓞 F₀) F₀ r = B i k * A k j := by
        intro k hk
        have hkj_ne : k ≠ j := (Finset.mem_erase.mp hk).1
        rcases lt_trichotomy k i with hki | rfl | hik
        · exact ⟨0, by rw [map_zero, mul_zero, hBlow i k hki, zero_mul]⟩
        · refine ⟨(hA.2 k j hij).choose, ?_⟩
          rw [hBdiag k, one_mul]
          exact (hA.2 k j hij).choose_spec
        · rcases lt_or_gt_of_ne hkj_ne with hkj_lt | hkj_gt
          · obtain ⟨rb, hrb⟩ := ih (k.1 - i.1) (by omega) i k (by omega) hik
            obtain ⟨ra, hra⟩ := hA.2 k j hkj_lt
            refine ⟨(K : 𝓞 F₀) * rb * ra, ?_⟩
            rw [map_mul, map_mul, map_natCast, ← hrb, ← hra]
            ring
          · exact ⟨0, by rw [map_zero, mul_zero, hAtri.2 k j hkj_gt, mul_zero]⟩
      choose rk hrk using hterm
      refine ⟨-∑ k ∈ (Finset.univ.erase j).attach, rk k.1 k.2, ?_⟩
      rw [map_neg, mul_neg, hBij]
      congr 1
      rw [map_sum, Finset.mul_sum, ← Finset.sum_attach (Finset.univ.erase j)]
      exact Finset.sum_congr rfl fun k _ ↦ hrk k.1 k.2
  exact fun i j hij ↦ hdiv (j.1 - i.1) i j (by omega) hij

/-- Subgroup of `congElem F₀ N` whose `δ`-conjugate satisfies `CuspRad K b`
(`\label{def:gs-cpl-rad}`). -/
@[expose]
def cuspRadSub {F₀ : Type*} [Field F₀] {N : ℕ} (δ : GL (Fin N) F₀) (K : ℕ)
    {b : Fin N → ℕ} (hb : Monotone b) : Subgroup (congElem F₀ N) where
  carrier := { v | CuspRad K b (cuspMat δ v) }
  one_mem' := by
    change CuspRad K b (cuspMat δ 1)
    rw [cuspMat_one]
    exact cuspRad_one K b
  mul_mem' {x y} hx hy := by
    change CuspRad K b (cuspMat δ (x * y))
    rw [cuspMat_mul]
    exact cuspRad_mul hb hx hy
  inv_mem' {x} hx := by
    have hBA : cuspMat δ x⁻¹ * cuspMat δ x = 1 := by
      rw [← cuspMat_mul, inv_mul_cancel, cuspMat_one]
    exact cuspRad_inv hb hBA hx

/-- Membership characterization for `cuspRadSub δ K hb` (`\label{def:gs-cpl-rad}`). -/
@[scoped simp]
theorem mem_cuspRad {F₀ : Type*} [Field F₀] {N : ℕ} {δ : GL (Fin N) F₀} {K : ℕ}
    {b : Fin N → ℕ} (hb : Monotone b) {v : congElem F₀ N} :
    v ∈ cuspRadSub δ K hb ↔ CuspRad K b (cuspMat δ v) :=
  Iff.rfl

private theorem adj_entry_rad {N : ℕ} {R : Type*} [CommRing R] {b : Fin N → ℕ}
    {A B : Matrix (Fin N) (Fin N) R} (hA : IsUnipRad b A) (hB : IsUnipRad b B)
    {i j : Fin N} (hadj : b j = b i + 1) :
    (A * B) i j = A i j + B i j := by
  have hij : i ≠ j := ne_map_lt b (by omega : b i < b j)
  rw [Matrix.mul_apply]
  have hsplit : (∑ k : Fin N, A i k * B k j) =
      A i i * B i j + (A i j * B j j +
        ∑ k ∈ (Finset.univ.erase i).erase j, A i k * B k j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  rw [hsplit, hA.1 i, hB.1 j, one_mul, mul_one]
  have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, A i k * B k j) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    by_cases hbk : b k ≤ b i
    · rw [hA.2 i k hbk hki.symm, zero_mul]
    · have hjk : b j ≤ b k := by omega
      rw [hB.2 k j hjk hkj, mul_zero]
  rw [hrest, add_zero, add_comm]

private theorem cuspRad_hom_adj_zero {F₀ : Type*} [Field F₀] {N K : ℕ}
    (δb : GL (Fin N) F₀) {b : Fin N → ℕ} (hb : Monotone b)
    (radGen : ∀ {i j : Fin N}, b i < b j → 𝓞 F₀ → cuspRadSub δb K hb)
    (hgen_mat : ∀ {i j : Fin N} {hbij : b i < b j} (r : 𝓞 F₀),
      cuspMat δb (radGen hbij r).1 =
        Matrix.transvection i j ((K : F₀) * algebraMap (𝓞 F₀) F₀ r))
    (ψ : cuspRadSub δb K hb →* Multiplicative ℝ)
    (hroot_nonadj : ∀ {i j : Fin N} (hge : b i + 2 ≤ b j) (r : 𝓞 F₀),
      Multiplicative.toAdd (ψ (radGen (by omega : b i < b j) r)) = 0)
    (w : cuspRadSub δb K hb)
    (hadj : ∀ i j : Fin N, b j = b i + 1 → cuspMat δb w.1 i j = 0) :
    Multiplicative.toAdd (ψ w) = 0 := by
  have hcol : ∀ (k : ℕ) (hk : k ≤ N) (v : cuspRadSub δb K hb),
      ColTri k (cuspMat δb v.1) →
      (∀ i j : Fin N, b j ≤ b i + 1 → i ≠ j → cuspMat δb v.1 i j = 0) →
      Multiplicative.toAdd (ψ v) = 0 := by
    intro k hk
    induction k with
    | zero =>
        intro v hvz _
        have hv_one : v = 1 := by
          apply Subtype.ext
          change v.1 = 1
          apply cuspMat_inj δb
          rw [cuspMat_one]
          ext i j
          rcases lt_trichotomy i j with hij | rfl | hji
          · rw [hvz.2.2 i j hij (Nat.zero_le _), Matrix.one_apply_ne hij.ne]
          · rw [hvz.1 i, Matrix.one_apply_eq]
          · rw [hvz.2.1 i j hji, Matrix.one_apply_ne hji.ne']
        rw [hv_one, map_one, toAdd_one]
    | succ k ih =>
        intro v hvk hv_ge
        let kIdx : Fin N := ⟨k, hk⟩
        let colIdx (t : Fin k) : Fin N := ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hk)⟩
        let fk : Fin k → cuspRadSub δb K hb := fun t ↦
          if hge : b (colIdx t) + 2 ≤ b kIdx then
            radGen (by omega : b (colIdx t) < b kIdx)
              (v.2.2 (colIdx t) kIdx t.2).choose
          else 1
        let ck : cuspRadSub δb K hb := finProd k fk
        have hck_ψ : Multiplicative.toAdd (ψ ck) = 0 := by
          dsimp only [ck]
          rw [finProd_add ψ k fk]
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          dsimp only [fk]
          split_ifs with hge
          · exact hroot_nonadj hge _
          · rw [map_one, toAdd_one]
        have hck_mat : cuspMat δb ck.1 =
            1 + ∑ t : Fin k, Matrix.single (colIdx t) kIdx (cuspMat δb v.1 (colIdx t) kIdx) := by
          have hstep : ∀ (s : ℕ) (hs : s ≤ k),
              cuspMat δb (finProd s fun t : Fin s ↦ (fk ⟨t.1, lt_of_lt_of_le t.2 hs⟩).1) =
                1 + ∑ t : Fin s,
                  Matrix.single (colIdx ⟨t.1, lt_of_lt_of_le t.2 hs⟩) kIdx
                    (cuspMat δb v.1 (colIdx ⟨t.1, lt_of_lt_of_le t.2 hs⟩) kIdx) := by
            intro s hs
            induction s with
            | zero => simp [finProd_zero]
            | succ s ihs =>
                let fs : Fin (s + 1) → congElem F₀ N :=
                  fun t ↦ (fk ⟨t.1, lt_of_lt_of_le t.2 hs⟩).1
                change cuspMat δb (finProd (s + 1) fs) = _
                rw [finProd_succ, cuspMat_mul]
                have hfs_eq : (fs ∘ Fin.castSucc) = fun t : Fin s ↦
                    (fk ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hs)⟩).1 := rfl
                have hfs_last : cuspMat δb (fs (Fin.last s)) =
                    1 + Matrix.single (colIdx ⟨s, hs⟩) kIdx
                      (cuspMat δb v.1 (colIdx ⟨s, hs⟩) kIdx) := by
                  have hfl : fs (Fin.last s) = (fk ⟨s, hs⟩).1 := rfl
                  rw [hfl]
                  dsimp only [fk]
                  split_ifs with hge
                  · rw [hgen_mat (hbij := by omega), Matrix.transvection,
                      (v.2.2 (colIdx ⟨s, hs⟩) kIdx hs).choose_spec]
                  · have hvz : cuspMat δb v.1 (colIdx ⟨s, hs⟩) kIdx = 0 :=
                      hv_ge (colIdx ⟨s, hs⟩) kIdx (by omega) (fin_ne_val (ne_of_lt hs))
                    rw [hvz]
                    simp
                rw [hfs_eq, ihs (Nat.le_of_succ_le hs), hfs_last, mul_add, mul_one, add_mul,
                  one_mul, Finset.sum_mul]
                have hzero : (∑ t : Fin s,
                    Matrix.single (colIdx ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hs)⟩) kIdx
                      (cuspMat δb v.1 (colIdx ⟨t.1, lt_of_lt_of_le t.2 (Nat.le_of_succ_le hs)⟩)
                        kIdx) *
                    Matrix.single (colIdx ⟨s, hs⟩) kIdx
                      (cuspMat δb v.1 (colIdx ⟨s, hs⟩) kIdx)) = 0 :=
                  Finset.sum_eq_zero fun _ _ ↦
                    single_mul_ne (fin_ne_val (ne_of_gt (show s < k from hs))) _ _
                rw [hzero, add_zero, Fin.sum_univ_castSucc]
                simp [add_assoc]
          have hsub_map : ck.1 = finProd k (fun t ↦ (fk t).1) :=
            finProd_map (cuspRadSub δb K hb).subtype k fk
          rw [hsub_map]
          exact hstep k le_rfl
        have hck_inv_mat : cuspMat δb (ck⁻¹).1 =
            1 + ∑ t : Fin k,
              Matrix.single (colIdx t) kIdx (-cuspMat δb v.1 (colIdx t) kIdx) := by
          let invCand :=
            1 + ∑ t : Fin k, Matrix.single (colIdx t) kIdx (-cuspMat δb v.1 (colIdx t) kIdx)
          have hmul_id : invCand * cuspMat δb ck.1 = 1 := by
            dsimp only [invCand]
            rw [hck_mat, mul_add, mul_one, add_mul, one_mul, Finset.sum_mul]
            have hz : (∑ x : Fin k,
                Matrix.single (colIdx x) kIdx (-cuspMat δb v.1 (colIdx x) kIdx) *
                ∑ y : Fin k, Matrix.single (colIdx y) kIdx (cuspMat δb v.1 (colIdx y) kIdx)) =
                0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun y _ ↦
                single_mul_ne (fin_ne_val (ne_of_gt y.2)) _ _
            rw [hz, add_zero, add_assoc, ← Finset.sum_add_distrib]
            have hsum_neg : (∑ x : Fin k,
                (Matrix.single (colIdx x) kIdx (-cuspMat δb v.1 (colIdx x) kIdx) +
                Matrix.single (colIdx x) kIdx (cuspMat δb v.1 (colIdx x) kIdx))) = 0 := by
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              ext a c
              by_cases ha : colIdx x = a
              · by_cases hc : kIdx = c
                · simp [ha, hc]
                · simp [ha, hc]
              · simp [ha]
            rw [hsum_neg, add_zero]
          have hck_id : cuspMat δb ck.1 * cuspMat δb (ck⁻¹).1 = 1 := by
            change cuspMat δb ck.1 * cuspMat δb ck.1⁻¹ = 1
            rw [← cuspMat_mul, mul_inv_cancel, cuspMat_one]
          calc cuspMat δb (ck⁻¹).1
              = (invCand * cuspMat δb ck.1) * cuspMat δb (ck⁻¹).1 := by
                rw [hmul_id, Matrix.one_mul]
            _ = invCand * (cuspMat δb ck.1 * cuspMat δb (ck⁻¹).1) := by rw [Matrix.mul_assoc]
            _ = invCand := by rw [hck_id, Matrix.mul_one]
        let tail : cuspRadSub δb K hb := ck⁻¹ * v
        have htail_col : ColTri k (cuspMat δb tail.1) := by
          have hck_col : ColTri (k + 1) (cuspMat δb ck.1) := by
            rw [hck_mat]
            refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_, fun i j hij hkj ↦ ?_⟩
            · rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
              suffices hz : (∑ t : Fin k,
                  Matrix.single (colIdx t) kIdx (cuspMat δb v.1 (colIdx t) kIdx) i i) = 0 by
                rw [hz, add_zero]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              by_cases hti : colIdx t = i
              · subst hti
                have hne : kIdx ≠ colIdx t := fin_ne_val (ne_of_gt t.2)
                simp [hne]
              · simp [hti]
            · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), zero_add,
                Matrix.sum_apply]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              by_cases hti : colIdx t = i
              · subst hti
                have hlt : j.1 < t.1 := hji
                have hne : kIdx ≠ j := fin_ne_val (ne_of_gt (lt_trans hlt t.2))
                simp [hne]
              · simp [hti]
            · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hij), zero_add,
                Matrix.sum_apply]
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              have hne : kIdx ≠ j := fin_ne_val (ne_of_lt hkj)
              by_cases hti : colIdx t = i
              · simp [hti, hne]
              · simp [hti]
          have hck_inv_col : ColTri (k + 1) (cuspMat δb (ck⁻¹).1) := by
            have hBA : cuspMat δb (ck⁻¹).1 * cuspMat δb ck.1 = 1 := by
              change cuspMat δb ck.1⁻¹ * cuspMat δb ck.1 = 1
              rw [← cuspMat_mul, inv_mul_cancel, cuspMat_one]
            exact colTri_inv hBA hck_col
          have hsucc : ColTri (k + 1) (cuspMat δb tail.1) := by
            change ColTri (k + 1) (cuspMat δb ((ck⁻¹).1 * v.1))
            rw [cuspMat_mul]
            exact colTri_mul hck_inv_col hvk
          refine ⟨hsucc.1, hsucc.2.1, fun i j hij hkj ↦ ?_⟩
          by_cases hjk : j.1 = k
          · have hj_eq : j = kIdx := Fin.ext hjk
            subst hj_eq
            have hi_lt : i.1 < k := hij
            let ti : Fin k := ⟨i.1, hi_lt⟩
            change cuspMat δb ((ck⁻¹).1 * v.1) i kIdx = 0
            rw [cuspMat_mul, hck_inv_mat, add_mul, one_mul, Finset.sum_mul, Matrix.add_apply,
              Matrix.sum_apply]
            have hsum : (∑ t : Fin k,
                (Matrix.single (colIdx t) kIdx (-cuspMat δb v.1 (colIdx t) kIdx) *
                  cuspMat δb v.1) i kIdx) = -cuspMat δb v.1 i kIdx := by
              rw [Finset.sum_eq_single ti]
              · rw [Matrix.mul_apply, Finset.sum_eq_single kIdx]
                · have hi_fin : colIdx ti = i := Fin.ext rfl
                  simp [hi_fin, hvk.1 kIdx]
                · intro l _ hlk
                  have hi_fin : colIdx ti = i := Fin.ext rfl
                  simp [hi_fin, hlk.symm]
                · intro hku
                  exact False.elim (hku (Finset.mem_univ _))
              · intro s _ hsti
                rw [Matrix.mul_apply]
                refine Finset.sum_eq_zero fun l _ ↦ ?_
                have hs_ne : colIdx s ≠ i :=
                  fun heq ↦ hsti (Fin.ext (congrArg (Fin.val (n := N)) heq))
                simp [hs_ne]
              · intro hti
                exact False.elim (hti (Finset.mem_univ ti))
            rw [hsum, add_neg_cancel]
          · exact hsucc.2.2 i j hij (by omega)
        have htail_ge : ∀ i j : Fin N, b j ≤ b i + 1 → i ≠ j → cuspMat δb tail.1 i j = 0 := by
          intro i j hle hij
          by_cases hjk : j = kIdx
          · subst hjk
            rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact htail_col.2.2 i kIdx hlt le_rfl
            · exact htail_col.2.1 i kIdx hgt
          · change cuspMat δb ((ck⁻¹).1 * v.1) i j = 0
            rw [cuspMat_mul, hck_inv_mat, add_mul, one_mul, Finset.sum_mul, Matrix.add_apply,
              hv_ge i j hle hij, zero_add, Matrix.sum_apply]
            refine Finset.sum_eq_zero fun t _ ↦ ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_eq_zero fun l _ ↦ ?_
            by_cases hlk : l = kIdx
            · subst hlk
              rcases lt_or_gt_of_ne (Ne.symm hjk) with hlt_kj | hgt_kj
              · have hkj_le : k + 1 ≤ j.1 := hlt_kj
                rw [hvk.2.2 kIdx j hlt_kj hkj_le, mul_zero]
              · rw [hvk.2.1 kIdx j hgt_kj, mul_zero]
            · by_cases hti : colIdx t = i
              · simp [hti, Ne.symm hlk]
              · simp [hti]
        have hv_eq : v = ck * tail := by
          dsimp only [tail]
          group
        rw [hv_eq, map_mul, toAdd_mul, hck_ψ, zero_add]
        exact ih (Nat.le_of_succ_le hk) tail htail_col htail_ge
  have hw_tri : ColTri N (cuspMat δb w.1) := by
    obtain ⟨hd1, hd2⟩ := unipRad_upper hb w.2.1
    exact ⟨hd1, hd2, fun _ j _ hNj ↦ False.elim (by omega)⟩
  refine hcol N le_rfl w hw_tri fun i j hle hij ↦ ?_
  by_cases hle_base : b j ≤ b i
  · exact w.2.1.2 i j hle_base hij
  · exact hadj i j (by omega)

private theorem cuspRad_hom_eq_sum {F₀ : Type*} [Field F₀] {N K : ℕ}
    (δb : GL (Fin N) F₀) {b : Fin N → ℕ} (hb : Monotone b)
    (radGen : ∀ {i j : Fin N}, b i < b j → 𝓞 F₀ → cuspRadSub δb K hb)
    (hgen_mat : ∀ {i j : Fin N} {hbij : b i < b j} (r : 𝓞 F₀),
      cuspMat δb (radGen hbij r).1 =
        Matrix.transvection i j ((K : F₀) * algebraMap (𝓞 F₀) F₀ r))
    (ψ : cuspRadSub δb K hb →* Multiplicative ℝ)
    (hdiscrep_adj_zero : ∀ w : cuspRadSub δb K hb,
      (∀ i j : Fin N, b j = b i + 1 → cuspMat δb w.1 i j = 0) →
      Multiplicative.toAdd (ψ w) = 0)
    (u : cuspRadSub δb K hb) :
    Multiplicative.toAdd (ψ u) =
      ∑ i : Fin N, ∑ j : Fin N,
        if hij : i < j ∧ b j = b i + 1 then
          Multiplicative.toAdd (ψ (radGen (by omega : b i < b j) (u.2.2 i j hij.1).choose))
        else 0 := by
  let term (i j : Fin N) : cuspRadSub δb K hb :=
    if hij : i < j ∧ b j = b i + 1 then
      radGen (by omega : b i < b j) (u.2.2 i j hij.1).choose
    else 1
  let uAdj : cuspRadSub δb K hb := finProd N fun i ↦ finProd N fun j ↦ term i j
  have hadj_hom : ∀ (p q : Fin N) (hpq : b q = b p + 1),
      ∃ e : cuspRadSub δb K hb →* Multiplicative F₀,
        ∀ x : cuspRadSub δb K hb, Multiplicative.toAdd (e x) = cuspMat δb x.1 p q :=
    fun p q hpq ↦
      ⟨{ toFun := fun x ↦ Multiplicative.ofAdd (cuspMat δb x.1 p q)
         map_one' := by
           change Multiplicative.ofAdd (cuspMat δb 1 p q) = 1
           rw [cuspMat_one, Matrix.one_apply_ne (ne_map_lt b (by omega : b p < b q)),
             ofAdd_zero]
         map_mul' := fun x y ↦ by
           change Multiplicative.ofAdd (cuspMat δb (x.1 * y.1) p q) = _
           rw [cuspMat_mul, adj_entry_rad x.2.1 y.2.1 hpq, ofAdd_add] }, fun _ ↦ rfl⟩
  have huAdj_entry : ∀ (p q : Fin N) (hpq : b q = b p + 1),
      cuspMat δb uAdj.1 p q = cuspMat δb u.1 p q := by
    intro p q hpq
    have hpq_lt : p < q := by
      by_contra hnot
      have hle := hb (not_lt.mp hnot)
      omega
    have hpq_ne : p ≠ q := hpq_lt.ne
    obtain ⟨e, he⟩ := hadj_hom p q hpq
    rw [← he uAdj, finProd_add e N, Finset.sum_eq_single p]
    · rw [finProd_add e N, Finset.sum_eq_single q]
      · rw [he (term p q)]
        dsimp only [term]
        have hpq_and : p < q ∧ b q = b p + 1 := ⟨hpq_lt, hpq⟩
        rw [dite_eq_left_of_eq_true (eq_true hpq_and), hgen_mat (hbij := by omega),
          Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hpq_ne, zero_add,
          Matrix.single_apply_same, (u.2.2 p q hpq_lt).choose_spec]
      · intro j _ hjq
        rw [he (term p j)]
        dsimp only [term]
        split_ifs with hpj
        · rw [hgen_mat (hbij := by omega), Matrix.transvection, Matrix.add_apply,
            Matrix.one_apply_ne hpq_ne, zero_add]
          simp [hjq]
        · change cuspMat δb 1 p q = 0
          rw [cuspMat_one, Matrix.one_apply_ne hpq_ne]
      · intro hq
        exact False.elim (hq (Finset.mem_univ q))
    · intro i _ hip
      rw [finProd_add e N]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [he (term i j)]
      dsimp only [term]
      split_ifs with hij
      · rw [hgen_mat (hbij := by omega), Matrix.transvection, Matrix.add_apply,
          Matrix.one_apply_ne hpq_ne, zero_add]
        simp [hip]
      · change cuspMat δb 1 p q = 0
        rw [cuspMat_one, Matrix.one_apply_ne hpq_ne]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  let w : cuspRadSub δb K hb := uAdj⁻¹ * u
  have hw_adj : ∀ p q : Fin N, b q = b p + 1 → cuspMat δb w.1 p q = 0 := by
    intro p q hpq
    obtain ⟨e, he⟩ := hadj_hom p q hpq
    rw [← he w]
    change Multiplicative.toAdd (e (uAdj⁻¹ * u)) = 0
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, he uAdj, he u, huAdj_entry p q hpq,
      neg_add_cancel]
  have hw_zero := hdiscrep_adj_zero w hw_adj
  have hu_eq : u = uAdj * w := by
    dsimp only [w]
    group
  conv_lhs => rw [hu_eq, map_mul, toAdd_mul, hw_zero, add_zero]
  dsimp only [uAdj]
  rw [finProd_add ψ N]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finProd_add ψ N]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [term]
  split_ifs with hij
  · rfl
  · rw [map_one, toAdd_one]

/-- **Two-Step Cusp Parabolic Cancellation and Linear Valuation Bound (`5 ≤ N`)**: when
`δ_b * map(μ₁) * δ_a⁻¹` and its inverse are block-upper-triangular for a `StepBlocks` map `b`,
right `cuspUpperSub`-equivariance cancels `u₁ ∈ cuspUpperSub δ_a da` identically and bounds the
two-step section fiber linearly in the archimedean valuations of `cuspMat δ_b u₂` for all
`u₂ ∈ cuspRadSub δ_b (pairStep da db) hb` (`\label{thm:gs-cpl-linear}`). -/
theorem cusp_step_linear {F₀ : Type*} [Field F₀] [NumberField F₀]
    (hBass : HasBassStab (𝓞 F₀)) {N : ℕ} (hN : 5 ≤ N)
    (δa δb : GL (Fin N) F₀) {da db : ℕ} (hda : 0 < da) (hdb : 0 < db)
    (hca : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (da : F₀) * (δa : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (da : F₀) * (((δa⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    (hcb : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, (db : F₀) * (δb : Matrix (Fin N) (Fin N) F₀) i j = algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, (db : F₀) * (((δb⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q))
    {b : Fin N → ℕ} {hb : Monotone b}
    (hstep_b : ∀ i j : Fin N, b i + 2 ≤ b j → ∃ k : Fin N, b k = b i + 1)
    (μ₁ μ₂ : congElem F₀ N)
    (hX_tri :
      let X : GL (Fin N) F₀ :=
        δb * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ₁.1.1.toGL * δa⁻¹
      (∀ i j : Fin N, b j < b i → (X : Matrix (Fin N) (Fin N) F₀) i j = 0) ∧
        (∀ i j : Fin N, b j < b i → ((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀) i j = 0))
    (α : congElem F₀ N × congElem F₀ N → ℝ)
    [hα : Fact (NormCocycle (congElem F₀ N) α)] :
    ∃ C_step : ℝ, 0 ≤ C_step ∧
      ∀ (u₁ : cuspUpperSub δa da) (u₂ : cuspRadSub δb (pairStep da db) hb),
        |(cuspSec hBass hN δb hdb hcb (α := α) (μ₂ * u₂.1) *
            cuspSec hBass hN δa hda hca (α := α) (μ₁ * u₁.1) *
            (cuspSec hBass hN δa hda hca (α := α) ((μ₂ * u₂.1) * (μ₁ * u₁.1)))⁻¹).fiber| ≤
          C_step * (1 + ∑ i : Fin N, ∑ j : Fin N, ∑ w : InfinitePlace F₀,
            w (cuspMat δb u₂.1 i j)) := by
  classical
  let K : ℕ := pairStep da db
  have hK_pos : 0 < K := pairStep_pos hda hdb
  let mStep : ℕ := cuspStep da * (da * db) ^ 2
  have hK_eq : K = cuspStep db * mStep := rfl
  let X : GL (Fin N) F₀ :=
    δb * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ₁.1.1.toGL * δa⁻¹
  have hX_clear : ∀ i j : Fin N,
      (∃ p : 𝓞 F₀, ((da * db : ℕ) : F₀) * (X : Matrix (Fin N) (Fin N) F₀) i j =
        algebraMap (𝓞 F₀) F₀ p) ∧
      (∃ q : 𝓞 F₀, ((da * db : ℕ) : F₀) *
        (((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) i j =
        algebraMap (𝓞 F₀) F₀ q) := by
    intro i j
    choose Pa hPa using fun p q : Fin N ↦ (hca p q).1
    choose Qa hQa using fun p q : Fin N ↦ (hca p q).2
    choose Pb hPb using fun p q : Fin N ↦ (hcb p q).1
    choose Qb hQb using fun p q : Fin N ↦ (hcb p q).2
    refine ⟨⟨∑ l : Fin N, ∑ k : Fin N, Pb i k * μ₁.1.1.1 k l * Qa l j, ?_⟩,
      ⟨∑ l : Fin N, ∑ k : Fin N, Pa i k * (μ₁⁻¹).1.1.1 k l * Qb l j, ?_⟩⟩
    · symm
      rw [map_sum]
      have hX_val : (X : Matrix (Fin N) (Fin N) F₀) =
          (δb : Matrix _ _ F₀) *
            ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ₁.1.1.toGL : GL _ F₀) :
              Matrix _ _ F₀) *
            (((δa⁻¹ : GL _ F₀) : Matrix _ _ F₀)) := rfl
      rw [hX_val, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_sum, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hμ : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) μ₁.1.1.toGL : GL _ F₀) :
          Matrix _ _ F₀) k l = algebraMap (𝓞 F₀) F₀ (μ₁.1.1.1 k l) := rfl
      rw [map_mul, map_mul, ← hPb i k, ← hQa l j, hμ]
      push_cast
      ring
    · symm
      rw [map_sum]
      have hXinv : X⁻¹ =
          δa * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (μ₁⁻¹).1.1.toGL * δb⁻¹ := by
        dsimp only [X]
        have hinv_sl : (μ₁⁻¹).1.1 = (μ₁.1.1)⁻¹ := rfl
        rw [hinv_sl, map_inv, map_inv]
        group
      have hXi_val : (((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) =
          (δa : Matrix _ _ F₀) *
            ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (μ₁⁻¹).1.1.toGL : GL _ F₀) :
              Matrix _ _ F₀) *
            (((δb⁻¹ : GL _ F₀) : Matrix _ _ F₀)) :=
        congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀)) hXinv
      rw [hXi_val, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_sum, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hμi : ((Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) (μ₁⁻¹).1.1.toGL : GL _ F₀) :
          Matrix _ _ F₀) k l = algebraMap (𝓞 F₀) F₀ ((μ₁⁻¹).1.1.1 k l) := rfl
      rw [map_mul, map_mul, ← hPa i k, ← hQb l j, hμi]
      push_cast
      ring
  have hinc_b : ∀ v : cuspRadSub δb K hb, v.1 ∈ cuspUpperSub δb db := fun v ↦ by
    rw [mem_cuspUpper]
    refine ⟨unipRad_upper hb v.2.1, fun i j hij ↦ ?_⟩
    obtain ⟨r, hr⟩ := v.2.2 i j hij
    refine ⟨(mStep : 𝓞 F₀) * r, ?_⟩
    rw [map_mul, map_natCast, ← mul_assoc, ← hr, hK_eq]
    push_cast
    ring
  have hconj_a : ∀ v : cuspRadSub δb K hb, μ₁⁻¹ * v.1 * μ₁ ∈ cuspUpperSub δa da := fun v ↦ by
    rw [mem_cuspUpper]
    let Nv : Matrix (Fin N) (Fin N) F₀ :=
      Matrix.of fun p q ↦ if p = q then 0 else cuspMat δb v.1 p q
    have hv_split : cuspMat δb v.1 = 1 + Nv := by
      ext p q
      dsimp only [Nv]
      rw [Matrix.add_apply, Matrix.of_apply]
      by_cases hpq : p = q
      · subst hpq
        simp [v.2.1.1 p]
      · simp [hpq, Matrix.one_apply_ne hpq]
    have hNv_zero : ∀ p q : Fin N, b q ≤ b p → Nv p q = 0 := fun p q hle ↦ by
      dsimp only [Nv]
      rw [Matrix.of_apply]
      by_cases hpq : p = q
      · simp [hpq]
      · simp [hpq, v.2.1.2 p q hle hpq]
    have hmat_conj : cuspMat δa (μ₁⁻¹ * v.1 * μ₁) =
        1 + (((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) * Nv *
          (X : Matrix (Fin N) (Fin N) F₀) := by
      have hgl : δa * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀)
            (μ₁⁻¹ * v.1 * μ₁).1.1.toGL * δa⁻¹ =
          X⁻¹ * (δb * Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F₀) F₀) v.1.1.1.toGL * δb⁻¹) *
            X := by
        have hmul_sl : (μ₁⁻¹ * v.1 * μ₁).1.1 = (μ₁.1.1)⁻¹ * v.1.1.1 * μ₁.1.1 := rfl
        dsimp only [X]
        rw [hmul_sl, Matrix.SpecialLinearGroup.toGL.map_mul,
          Matrix.SpecialLinearGroup.toGL.map_mul, Matrix.SpecialLinearGroup.toGL.map_inv,
          map_mul, map_mul, map_inv]
        group
      have hval := congrArg (fun A : GL (Fin N) F₀ ↦ (A : Matrix (Fin N) (Fin N) F₀)) hgl
      change cuspMat δa (μ₁⁻¹ * v.1 * μ₁) =
        (((X⁻¹ : GL _ F₀) : Matrix _ _ F₀)) * cuspMat δb v.1 * (X : Matrix _ _ F₀) at hval
      have hXiX : (((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) *
          (X : Matrix (Fin N) (Fin N) F₀) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hval, hv_split, mul_add, mul_one, add_mul, hXiX]
    have hlow_zero : ∀ i j : Fin N, j ≤ i →
        ((((X⁻¹ : GL (Fin N) F₀) : Matrix (Fin N) (Fin N) F₀)) * Nv *
          (X : Matrix (Fin N) (Fin N) F₀)) i j = 0 := by
      intro i j hji
      have hb_ji : b j ≤ b i := hb hji
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hb_pi : b p < b i
      · rw [hX_tri.2 i p hb_pi, zero_mul, zero_mul]
      · by_cases hb_qp : b q ≤ b p
        · rw [hNv_zero p q hb_qp, mul_zero, zero_mul]
        · have hb_jq : b j < b q := by omega
          rw [hX_tri.1 q j hb_jq, mul_zero]
    refine ⟨⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩, fun i j hij ↦ ?_⟩
    · rw [hmat_conj, Matrix.add_apply, Matrix.one_apply_eq, hlow_zero i i le_rfl, add_zero]
    · rw [hmat_conj, Matrix.add_apply, Matrix.one_apply_ne hji.ne',
        hlow_zero i j (le_of_lt hji), add_zero]
    · rw [hmat_conj, Matrix.add_apply, Matrix.one_apply_ne hij.ne, zero_add]
      choose P hP using fun p q : Fin N ↦ (hX_clear p q).1
      choose Q hQ using fun p q : Fin N ↦ (hX_clear p q).2
      let rNv (p q : Fin N) : 𝓞 F₀ :=
        if hpq : p < q then (v.2.2 p q hpq).choose else 0
      refine ⟨∑ q : Fin N, ∑ p : Fin N, (cuspStep db : 𝓞 F₀) * Q i p * rNv p q * P q j, ?_⟩
      rw [map_sum, Finset.mul_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_sum, Finset.mul_sum, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [rNv, Nv]
      rw [Matrix.of_apply]
      by_cases hpq : p < q
      · have hite_ne : (if p = q then (0 : F₀) else cuspMat δb v.1 p q) = cuspMat δb v.1 p q :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hpq.ne h)
        rw [dite_eq_left_of_eq_true (eq_true hpq), hite_ne,
          map_mul, map_mul, map_mul, map_natCast, ← hQ i p, ← hP q j]
        have hr_spec : (K : F₀) * algebraMap (𝓞 F₀) F₀ (v.2.2 p q hpq).choose =
            cuspMat δb v.1 p q := (v.2.2 p q hpq).choose_spec
        calc (cuspStep da : F₀) *
              ((cuspStep db : F₀) *
                (((da * db : ℕ) : F₀) * (((X⁻¹ : GL (Fin N) F₀) : Matrix _ _ F₀)) i p) *
                algebraMap (𝓞 F₀) F₀ (v.2.2 p q hpq).choose *
                (((da * db : ℕ) : F₀) * (X : Matrix _ _ F₀) q j))
            = (((X⁻¹ : GL (Fin N) F₀) : Matrix _ _ F₀)) i p *
                ((K : F₀) * algebraMap (𝓞 F₀) F₀ (v.2.2 p q hpq).choose) *
                (X : Matrix _ _ F₀) q j := by
              dsimp only [K, pairStep]
              push_cast
              ring
          _ = (((X⁻¹ : GL (Fin N) F₀) : Matrix _ _ F₀)) i p * cuspMat δb v.1 p q *
                (X : Matrix _ _ F₀) q j := by rw [hr_spec]
      · have hle : q ≤ p := not_lt.mp hpq
        rw [dite_eq_right_of_eq_false (eq_false hpq), mul_zero, zero_mul, map_zero, mul_zero]
        by_cases heq : p = q
        · simp [heq]
        · have hite_ne : (if p = q then (0 : F₀) else cuspMat δb v.1 p q) = cuspMat δb v.1 p q :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (heq h)
          rw [hite_ne, v.2.1.2 p q (hb hle) heq, mul_zero, zero_mul]
  let sa := cuspSec hBass hN δa hda hca (α := α)
  let sb := cuspSec hBass hN δb hdb hcb (α := α)
  let Φa := cuspSplit hBass hN δa hda hca (α := α)
  let Φb := cuspSplit hBass hN δb hdb hcb (α := α)
  let sm₁ := sa μ₁
  let φ₁ : cuspRadSub δb K hb →* CentralCover (congElem F₀ N) α :=
    { toFun := fun v ↦ sm₁⁻¹ * Φb ⟨v.1, hinc_b v⟩ * sm₁
      map_one' := by
        have hone : (⟨(1 : cuspRadSub δb K hb).1, hinc_b 1⟩ : cuspUpperSub δb db) = 1 := rfl
        rw [hone, map_one]
        group
      map_mul' := fun x y ↦ by
        have hmul : (⟨(x * y).1, hinc_b (x * y)⟩ : cuspUpperSub δb db) =
            ⟨x.1, hinc_b x⟩ * ⟨y.1, hinc_b y⟩ := rfl
        rw [hmul, map_mul]
        group }
  let φ₂ : cuspRadSub δb K hb →* CentralCover (congElem F₀ N) α :=
    { toFun := fun v ↦ Φa ⟨μ₁⁻¹ * v.1 * μ₁, hconj_a v⟩
      map_one' := by
        have hone : (⟨μ₁⁻¹ * (1 : cuspRadSub δb K hb).1 * μ₁, hconj_a 1⟩ :
            cuspUpperSub δa da) = 1 := by
          apply Subtype.ext
          change μ₁⁻¹ * 1 * μ₁ = 1
          group
        rw [hone, map_one]
      map_mul' := fun x y ↦ by
        have hmul : (⟨μ₁⁻¹ * (x * y).1 * μ₁, hconj_a (x * y)⟩ : cuspUpperSub δa da) =
            ⟨μ₁⁻¹ * x.1 * μ₁, hconj_a x⟩ * ⟨μ₁⁻¹ * y.1 * μ₁, hconj_a y⟩ := by
          apply Subtype.ext
          change μ₁⁻¹ * (x.1 * y.1) * μ₁ = (μ₁⁻¹ * x.1 * μ₁) * (μ₁⁻¹ * y.1 * μ₁)
          group
        rw [hmul, map_mul] }
  have hφ_base : ∀ v : cuspRadSub δb K hb, (φ₁ v * (φ₂ v)⁻¹).base = 1 := fun v ↦ by
    change coverBase (α := α) (φ₁ v * (φ₂ v)⁻¹) = 1
    rw [map_mul, map_inv, coverBase_apply, coverBase_apply]
    dsimp only [φ₁, φ₂, sm₁, sa, Φa, Φb]
    change (cuspSec hBass hN δa hda hca μ₁).base⁻¹ *
      (cuspSplit hBass hN δb hdb hcb ⟨v.1, hinc_b v⟩).base *
      (cuspSec hBass hN δa hda hca μ₁).base *
      ((cuspSplit hBass hN δa hda hca ⟨μ₁⁻¹ * v.1 * μ₁, hconj_a v⟩).base)⁻¹ = 1
    rw [cuspSec_base, cuspSplit_base, cuspSplit_base]
    change μ₁⁻¹ * v.1 * μ₁ * (μ₁⁻¹ * v.1 * μ₁)⁻¹ = 1
    group
  let ψ : cuspRadSub δb K hb →* Multiplicative ℝ :=
    { toFun := fun v ↦ Multiplicative.ofAdd (φ₁ v * (φ₂ v)⁻¹).fiber
      map_one' := by
        rw [φ₁.map_one, φ₂.map_one, inv_one, mul_one]
        rfl
      map_mul' := fun x y ↦ by
        have hprod : φ₁ (x * y) * (φ₂ (x * y))⁻¹ =
            (φ₁ x * (φ₂ x)⁻¹) * (φ₁ y * (φ₂ y)⁻¹) := by
          rw [φ₁.map_mul, φ₂.map_mul, mul_inv_rev]
          have hcomm : Commute (φ₁ y * (φ₂ y)⁻¹) (φ₂ x) := comm_base_one (hφ_base y) (φ₂ x)
          calc φ₁ x * φ₁ y * ((φ₂ y)⁻¹ * (φ₂ x)⁻¹)
              = (φ₁ x * (φ₂ x)⁻¹) * (φ₂ x * (φ₁ y * (φ₂ y)⁻¹)) * (φ₂ x)⁻¹ := by group
            _ = (φ₁ x * (φ₂ x)⁻¹) * ((φ₁ y * (φ₂ y)⁻¹) * φ₂ x) * (φ₂ x)⁻¹ := by
                  rw [hcomm.symm.eq]
            _ = (φ₁ x * (φ₂ x)⁻¹) * (φ₁ y * (φ₂ y)⁻¹) := by group
        rw [← ofAdd_add, hprod]
        congr 1
        change (φ₁ x * (φ₂ x)⁻¹).fiber + (φ₁ y * (φ₂ y)⁻¹).fiber +
          α ((φ₁ x * (φ₂ x)⁻¹).base, (φ₁ y * (φ₂ y)⁻¹).base) = _
        rw [hφ_base x, hφ_base y, hα.out.2, add_zero] }
  have htwo_step : ∀ (u₁ : cuspUpperSub δa da) (u₂ : cuspRadSub δb K hb),
      (sb (μ₂ * u₂.1) * sa (μ₁ * u₁.1) * (sa ((μ₂ * u₂.1) * (μ₁ * u₁.1)))⁻¹).fiber =
        (sb μ₂ * sa μ₁ * (sa (μ₂ * μ₁))⁻¹).fiber + Multiplicative.toAdd (ψ u₂) := by
    intro u₁ u₂
    have hs₂ : sb (μ₂ * u₂.1) = sb μ₂ * Φb ⟨u₂.1, hinc_b u₂⟩ :=
      cuspSec_mul hBass hN δb hdb hcb μ₂ ⟨u₂.1, hinc_b u₂⟩
    have hs₁ : sa (μ₁ * u₁.1) = sa μ₁ * Φa u₁ :=
      cuspSec_mul hBass hN δa hda hca μ₁ u₁
    let cu₂ : cuspUpperSub δa da := ⟨μ₁⁻¹ * u₂.1 * μ₁, hconj_a u₂⟩
    have hprod_eq : (μ₂ * u₂.1) * (μ₁ * u₁.1) = (μ₂ * μ₁) * (cu₂ * u₁).1 := by
      change (μ₂ * u₂.1) * (μ₁ * u₁.1) = (μ₂ * μ₁) * ((μ₁⁻¹ * u₂.1 * μ₁) * u₁.1)
      group
    have hs₁₂ : sa ((μ₂ * u₂.1) * (μ₁ * u₁.1)) = sa (μ₂ * μ₁) * (Φa cu₂ * Φa u₁) := by
      rw [hprod_eq]
      dsimp only [sa, Φa]
      rw [cuspSec_mul hBass hN δa hda hca (μ₂ * μ₁) (cu₂ * u₁), map_mul]
    let cM := sb μ₂ * sa μ₁ * (sa (μ₂ * μ₁))⁻¹
    let cD := φ₁ u₂ * (φ₂ u₂)⁻¹
    have hcM_one : cM.base = 1 := by
      change coverBase (α := α) (sb μ₂ * sa μ₁ * (sa (μ₂ * μ₁))⁻¹) = 1
      rw [map_mul, map_mul, map_inv, coverBase_apply, coverBase_apply, coverBase_apply]
      dsimp only [sa, sb]
      rw [cuspSec_base, cuspSec_base, cuspSec_base]
      group
    have hcD_one : cD.base = 1 := hφ_base u₂
    have hident :
        (sb μ₂ * Φb ⟨u₂.1, hinc_b u₂⟩) * (sa μ₁ * Φa u₁) *
          (sa (μ₂ * μ₁) * (Φa cu₂ * Φa u₁))⁻¹ = cM * cD := by
      have hcomm : Commute cD (sa (μ₂ * μ₁))⁻¹ := comm_base_one hcD_one (sa (μ₂ * μ₁))⁻¹
      have hφ₁_u₂ : φ₁ u₂ = sm₁⁻¹ * Φb ⟨u₂.1, hinc_b u₂⟩ * sm₁ := rfl
      have hφ₂_u₂ : φ₂ u₂ = Φa cu₂ := rfl
      calc (sb μ₂ * Φb ⟨u₂.1, hinc_b u₂⟩) * (sa μ₁ * Φa u₁) *
            (sa (μ₂ * μ₁) * (Φa cu₂ * Φa u₁))⁻¹
          = sb μ₂ * sa μ₁ * (cD * (sa (μ₂ * μ₁))⁻¹) := by
              dsimp only [cD]
              rw [hφ₁_u₂, hφ₂_u₂]
              dsimp only [sm₁]
              group
        _ = sb μ₂ * sa μ₁ * ((sa (μ₂ * μ₁))⁻¹ * cD) := by rw [hcomm.eq]
        _ = cM * cD := by
              dsimp only [cM]
              group
    rw [hs₂, hs₁, hs₁₂, hident]
    change cM.fiber + cD.fiber + α (cM.base, cD.base) = cM.fiber + _
    rw [hcM_one, hcD_one, hα.out.2, add_zero]
    rfl
  let radGen {i j : Fin N} (hbij : b i < b j) (r : 𝓞 F₀) : cuspRadSub δb K hb :=
    ⟨cuspTransvec hBass hN δb db hcb (ne_map_lt b hbij) ((mStep : 𝓞 F₀) * r), by
      rw [mem_cuspRad hb, CuspRad, cuspTransvec_mat]
      refine ⟨⟨fun k ↦ ?_, fun p q hqp hpq ↦ ?_⟩, fun p q hpq ↦ ?_⟩
      · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq]
        by_cases hik : i = k
        · subst hik
          simp [(ne_map_lt b hbij).symm]
        · simp [hik]
      · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hpq, zero_add]
        by_cases hip : i = p
        · subst hip
          have hjq : j ≠ q := (ne_map_lt b (lt_of_le_of_lt hqp hbij)).symm
          simp [hjq]
        · simp [hip]
      · rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hpq.ne, zero_add]
        by_cases hip : i = p
        · by_cases hjq : j = q
          · refine ⟨r, ?_⟩
            simp only [hip, hjq, Matrix.single_apply_same, map_mul, map_natCast, hK_eq]
            push_cast
            ring
          · exact ⟨0, by simp [hip, hjq]⟩
        · exact ⟨0, by simp [hip]⟩⟩
  have hgen_mat : ∀ {i j : Fin N} {hbij : b i < b j} (r : 𝓞 F₀),
      cuspMat δb (radGen hbij r).1 =
        Matrix.transvection i j ((K : F₀) * algebraMap (𝓞 F₀) F₀ r) := fun {i j} {hbij} r ↦ by
    change cuspMat δb (cuspTransvec hBass hN δb db hcb (ne_map_lt b hbij)
      ((mStep : 𝓞 F₀) * r)) = _
    rw [cuspTransvec_mat, map_mul, map_natCast, ← mul_assoc, hK_eq]
    push_cast
    rfl
  have hgen_zero : ∀ {i j : Fin N} (hbij : b i < b j), radGen hbij 0 = 1 := fun {i j} hbij ↦ by
    apply Subtype.ext
    change cuspTransvec hBass hN δb db hcb (ne_map_lt b hbij) ((mStep : 𝓞 F₀) * 0) = 1
    rw [mul_zero, cuspTransvec_zero]
  have hgen_add : ∀ {i j : Fin N} (hbij : b i < b j) (r s : 𝓞 F₀),
      radGen hbij (r + s) = radGen hbij r * radGen hbij s := fun {i j} hbij r s ↦ by
    apply Subtype.ext
    change cuspTransvec hBass hN δb db hcb (ne_map_lt b hbij) ((mStep : 𝓞 F₀) * (r + s)) =
      cuspTransvec hBass hN δb db hcb (ne_map_lt b hbij) ((mStep : 𝓞 F₀) * r) *
        cuspTransvec hBass hN δb db hcb (ne_map_lt b hbij) ((mStep : 𝓞 F₀) * s)
    rw [mul_add, ← cuspTransvec_add]
  let rootHom {i j : Fin N} (hbij : b i < b j) : 𝓞 F₀ →+ ℝ :=
    { toFun := fun r ↦ Multiplicative.toAdd (ψ (radGen hbij r))
      map_zero' := by rw [hgen_zero hbij, map_one, toAdd_one]
      map_add' := fun r s ↦ by rw [hgen_add hbij r s, map_mul, toAdd_mul] }
  have hroot_nonadj : ∀ {i j : Fin N} (hge : b i + 2 ≤ b j) (r : 𝓞 F₀),
      rootHom (by omega : b i < b j) r = 0 := by
    intro i j hge r
    obtain ⟨k, hbk⟩ := hstep_b i j hge
    have hbik : b i < b k := by omega
    have hbkj : b k < b j := by omega
    have hbij : b i < b j := by omega
    let x := radGen hbik 1
    let y := radGen hbkj r
    have hcomm_xy : ⁅x, y⁆ = (radGen hbij r) ^ K := by
      apply Subtype.ext
      change ⁅cuspTransvec hBass hN δb db hcb (ne_map_lt b hbik) _,
          cuspTransvec hBass hN δb db hcb (ne_map_lt b hbkj) _⁆ =
        (cuspTransvec hBass hN δb db hcb (ne_map_lt b hbij) _) ^ K
      rw [cuspTransvec_chain hBass hN δb db hcb (ne_map_lt b hbik) (ne_map_lt b hbkj)
        (ne_map_lt b hbij), cuspTransvec_pow]
      congr 1
      dsimp only [K, pairStep, mStep]
      push_cast
      ring
    have hψ_comm : Multiplicative.toAdd (ψ ⁅x, y⁆) = 0 := by
      have hc1 : ψ ⁅x, y⁆ = 1 := by
        rw [map_commutatorElement, commutatorElement_def, mul_comm (ψ x) (ψ y)]
        group
      rw [hc1, toAdd_one]
    rw [hcomm_xy, map_pow, toAdd_pow, nsmul_eq_mul] at hψ_comm
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    exact (mul_eq_zero.mp hψ_comm).resolve_left hK_ne
  have hdiscrep_adj_zero : ∀ w : cuspRadSub δb K hb,
      (∀ i j : Fin N, b j = b i + 1 → cuspMat δb w.1 i j = 0) →
      Multiplicative.toAdd (ψ w) = 0 :=
    cuspRad_hom_adj_zero δb hb (fun hbij r ↦ radGen hbij r)
      (fun {i j} {hbij} r ↦ hgen_mat (hbij := hbij) r) ψ hroot_nonadj
  have hψ_sum : ∀ u : cuspRadSub δb K hb,
      Multiplicative.toAdd (ψ u) =
        ∑ i : Fin N, ∑ j : Fin N,
          if hij : i < j ∧ b j = b i + 1 then
            rootHom (by omega : b i < b j) (u.2.2 i j hij.1).choose
          else 0 :=
    cuspRad_hom_eq_sum δb hb (fun hbij r ↦ radGen hbij r)
      (fun {i j} {hbij} r ↦ hgen_mat (hbij := hbij) r) ψ hdiscrep_adj_zero
  let boundPair (i j : Fin N) : ℝ :=
    if hij : b i < b j then (bound_add_int (rootHom hij)).choose else 0
  have hbp_nn : ∀ i j : Fin N, 0 ≤ boundPair i j := fun i j ↦ by
    dsimp only [boundPair]
    split_ifs with hij
    · exact (bound_add_int (rootHom hij)).choose_spec.1
    · exact le_rfl
  let C_root : ℝ := ∑ i : Fin N, ∑ j : Fin N, boundPair i j
  have hCr_nn : 0 ≤ C_root :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hbp_nn i j
  let c0 : ℝ := |(sb μ₂ * sa μ₁ * (sa (μ₂ * μ₁))⁻¹).fiber|
  let C_step : ℝ := c0 + C_root
  refine ⟨C_step, add_nonneg (abs_nonneg _) hCr_nn, fun u₁ u₂ ↦ ?_⟩
  rw [htwo_step u₁ u₂]
  let S_val : ℝ := ∑ i : Fin N, ∑ j : Fin N, ∑ w : InfinitePlace F₀, w (cuspMat δb u₂.1 i j)
  have hSval_nn : 0 ≤ S_val :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun w _ ↦ apply_nonneg w _
  have hψ_le : |Multiplicative.toAdd (ψ u₂)| ≤ C_step * S_val := by
    rw [hψ_sum u₂]
    have hterm_le : ∀ i j : Fin N,
        |if hij : i < j ∧ b j = b i + 1 then
            rootHom (by omega : b i < b j) (u₂.2.2 i j hij.1).choose
          else 0| ≤
          boundPair i j * ∑ w : InfinitePlace F₀, w (cuspMat δb u₂.1 i j) := by
      intro i j
      split_ifs with hij
      · have hlt_b : b i < b j := by omega
        have hbp_eq : boundPair i j = (bound_add_int (rootHom hlt_b)).choose :=
          dite_eq_left_of_eq_true (eq_true hlt_b)
        rw [hbp_eq]
        have hb_spec := (bound_add_int (rootHom hlt_b)).choose_spec.2 (u₂.2.2 i j hij.1).choose
        have hr_spec := (u₂.2.2 i j hij.1).choose_spec
        have hw_le : ∀ w : InfinitePlace F₀,
            w (algebraMap (𝓞 F₀) F₀ (u₂.2.2 i j hij.1).choose) ≤ w (cuspMat δb u₂.1 i j) := by
          intro w
          have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
          have hwK : (1 : ℝ) ≤ w (K : F₀) := by
            have h := w.norm_embedding_eq (K : F₀)
            rw [map_natCast, Complex.norm_natCast] at h
            linarith
          calc w (algebraMap (𝓞 F₀) F₀ (u₂.2.2 i j hij.1).choose)
              ≤ w (K : F₀) * w (algebraMap (𝓞 F₀) F₀ (u₂.2.2 i j hij.1).choose) :=
                le_mul_of_one_le_left (apply_nonneg w _) hwK
            _ = w (cuspMat δb u₂.1 i j) := by rw [← map_mul, hr_spec]
        exact hb_spec.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun w _ ↦ hw_le w)
          (bound_add_int (rootHom hlt_b)).choose_spec.1)
      · rw [abs_zero]
        exact mul_nonneg (hbp_nn i j) (Finset.sum_nonneg fun w _ ↦ apply_nonneg w _)
    calc |∑ i : Fin N, ∑ j : Fin N, _|
        ≤ ∑ i : Fin N, |∑ j : Fin N, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, |if hij : i < j ∧ b j = b i + 1 then
            rootHom (by omega : b i < b j) (u₂.2.2 i j hij.1).choose else 0| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N,
            boundPair i j * ∑ w : InfinitePlace F₀, w (cuspMat δb u₂.1 i j) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, boundPair i j * S_val := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left ?_ (hbp_nn i j)
          have h1 : (∑ w : InfinitePlace F₀, w (cuspMat δb u₂.1 i j)) ≤
              ∑ j' : Fin N, ∑ w : InfinitePlace F₀, w (cuspMat δb u₂.1 i j') :=
            Finset.single_le_sum
              (f := fun j' : Fin N ↦ ∑ w : InfinitePlace F₀, w (cuspMat δb u₂.1 i j'))
              (fun _ _ ↦ Finset.sum_nonneg fun w _ ↦ apply_nonneg w _) (Finset.mem_univ j)
          exact h1.trans (Finset.single_le_sum
            (f := fun i' : Fin N ↦ ∑ j' : Fin N, ∑ w : InfinitePlace F₀, w (cuspMat δb u₂.1 i' j'))
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun w _ ↦ apply_nonneg w _)
            (Finset.mem_univ i))
      _ = C_root * S_val := by
          dsimp only [C_root]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ C_step * S_val :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) hSval_nn
  calc |(sb μ₂ * sa μ₁ * (sa (μ₂ * μ₁))⁻¹).fiber + Multiplicative.toAdd (ψ u₂)|
      ≤ c0 + |Multiplicative.toAdd (ψ u₂)| := abs_add_le _ _
    _ ≤ C_step * 1 + C_step * S_val := by
        have hc0_le : c0 ≤ C_step * 1 := by
          dsimp only [C_step]
          linarith
        exact add_le_add hc0_le hψ_le
    _ = C_step * (1 + S_val) := by ring

/-! ### 4. Ground Realization over `ℚ` at Rank `5` -/

/-- Ground witness exercising `pairStep`, `CuspRad`, `cuspRadSub`, and `bound_add_int` over `ℚ` at
rank `5` (`\label{prop:gs-cpl-ground}`). -/
theorem ground_cusp_linear :
    0 < pairStep 1 1 ∧
      CuspRad 1 (Fin.val : Fin 5 → ℕ) (1 : Matrix (Fin 5) (Fin 5) ℚ) ∧
      (1 : congElem ℚ 5) ∈
        cuspRadSub (1 : GL (Fin 5) ℚ) 1 (fun _ _ h ↦ h : Monotone (Fin.val : Fin 5 → ℕ)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ r : 𝓞 ℚ, |(0 : 𝓞 ℚ →+ ℝ) r| ≤
        C * ∑ w : InfinitePlace ℚ, w (algebraMap (𝓞 ℚ) ℚ r) :=
  ⟨pairStep_pos Nat.one_pos Nat.one_pos,
    cuspRad_one 1 Fin.val,
    (cuspRadSub 1 1 (fun _ _ h ↦ h)).one_mem,
    bound_add_int (0 : 𝓞 ℚ →+ ℝ)⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.CuspParabolicLinear

end
