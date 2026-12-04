module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Split and Quasi-Split Unitary Cartan Cones, Half-Sums, and Shell Volume Bounds

This module develops the discrete non-Archimedean and Archimedean Cartan Weyl chambers,
quasi-split unitary restricted positive-root half-sums $\rho_{U_m}$ (relative to the local
residue cardinality $q = q_F$) and split-type / quadratic-extension weights `cartanRhoWeight`,
Borel modular characters $\delta_B$, Cartan log-norms $\sigma$, and Iwahori-Macdonald Cartan
double-coset shell volume envelopes underlying absolute convergence of tempered local Bessel and
matrix-coefficient integrals on classical and unitary groups. All results are proved under
standard Lean axioms.

## Main declarations

* **Dominant coweight cones, Weyl chambers, and cone coordinates**:
  `CartanCoweight`, `IsDominantCoweight`, `IsDominantLogChamber`, `isDominantCoweight_iff`,
  `isDominantLogChamber_iff`, `isDominantCoweight_iff_succ`, `isDominantCoweight_iff_last`,
  `isDominantCoweight_zero`, `IsDominantCoweight.antitone`, `IsDominantCoweight.nonneg`,
  `IsDominantCoweight.add`, `IsDominantCoweight.nsmul`, `IsDominantCoweight.le_first`,
  `IsDominantCoweight.eq_zero_iff_first_eq_zero`, `isDominantLogChamber_zero`,
  `IsDominantLogChamber.antitone`, `IsDominantLogChamber.nonneg`, `IsDominantLogChamber.add`,
  `IsDominantLogChamber.smul_nonneg`, `IsDominantCoweight.cast_real`, `dominantProjection`,
  `archDominantProjection`, `sortedCoweight`, `isDominantCoweight_dominantProjection`,
  `dominantProjection_eq_self`, `dominantProjection_idem`, `dominantProjection_zero`,
  `dominantProjection_neg`, `dominantProjection_comp_perm`,
  `isDominantLogChamber_archDominantProjection`, `archDominantProjection_eq_self`,
  `archDominantProjection_idem`, `archDominantProjection_neg`, `archDominantProjection_comp_perm`,
  `antitone_sortedCoweight`, `sortedCoweight_eq_self`, `sortedCoweight_comp_perm`,
  `dominantCoweightOfNat`, `dominantCoweightOfNat_apply`,
  `isDominantCoweight_dominantCoweightOfNat`, `natDiffOfDominant`,
  `natDiffOfDominant_dominantCoweightOfNat`, `dominantCoweightOfNat_natDiffOfDominant`,
  `dominantConeEquivNat`, `dominantConeEquivNat_apply_coe`, `dominantConeEquivNat_symm_apply`,
  `dominantConeEquivNat_zero`.
* **Unitary restricted root half-sums and split $\mathrm{GL}_m$ pairings**:
  `cartanRhoWeight`, `cartanRhoWeight_apply`, `unitaryHalfSumRho`, `unitaryHalfSumRho_apply`,
  `unitaryHalfSumRho_eq_two_mul_cartanRhoWeight`, `unitaryHalfSumRho_even`,
  `unitaryHalfSumRho_odd`, `strictAnti_cartanRhoWeight`, `half_le_cartanRhoWeight`,
  `cartanRhoWeight_le_half_pred`, `cartanRhoWeight_mono_m`, `cartanRhoWeight_strictMono_m`,
  `strictAnti_unitaryHalfSumRho`, `one_le_unitaryHalfSumRho`, `unitaryHalfSumRho_le_pred`,
  `twoRhoPairing`, `twoRhoPairing_apply`, `twoRhoPairing_zero`, `twoRhoPairing_add`,
  `twoRhoPairing_neg`, `twoRhoPairing_sub`, `twoRhoPairing_nsmul`, `twoRhoPairing_zsmul`,
  `twoRhoPairing_mono_m`, `unitaryTwoRhoPairing`, `unitaryTwoRhoPairing_apply`,
  `unitaryTwoRhoPairing_nonneg`, `unitaryTwoRhoPairing_pos`, `unitaryTwoRhoPairing_eq_zero_iff`,
  `glHalfSumRho`, `glHalfSumRho_apply`, `glHalfSumRhoPairing`, `glHalfSumRhoPairing_apply`,
  `sum_glHalfSumRho`, `glHalfSumRhoPairing_const`, `glHalfSumRhoPairing_nonneg_of_antitone`,
  `unitaryHalfSumRho_two`, `unitaryHalfSumRho_three`, `unitaryHalfSumRho_four`,
  `unitaryHalfSumRho_five`.
* **Cartan log-norms $\sigma$ and Borel modular character $\delta_B$**:
  `cartanLogNorm`, `cartanLogNorm_apply`, `archCartanNorm`, `archCartanNorm_apply`,
  `cartanLogNorm_zero`, `cartanLogNorm_eq_zero_iff`, `cartanLogNorm_pos_iff`, `cartanLogNorm_neg`,
  `cartanLogNorm_comp_perm`, `cartanLogNorm_dominantProjection`, `cartanLogNorm_add_le`,
  `cartanLogNorm_sub_le`, `cartanLogNorm_nsmul`, `cartanLogNorm_cast_of_dominant`,
  `cartanLogNorm_add_of_dominant`, `cartanLogNorm_dominantCoweightOfNat`, `archCartanNorm_zero`,
  `archCartanNorm_nonneg`, `archCartanNorm_eq_zero_iff`, `archCartanNorm_neg`,
  `archCartanNorm_comp_perm`, `archCartanNorm_archDominantProjection`, `archCartanNorm_add_le`,
  `archCartanNorm_smul`, `archCartanNorm_cast_int`,
  `two_mul_cartanLogNorm_le_unitaryTwoRhoPairing`, `cartanLogNorm_le_unitaryTwoRhoPairing`,
  `unitaryTwoRhoPairing_le_two_mul_pred_mul_cartanLogNorm`,
  `unitaryTwoRhoPairing_bounds_of_dominant`, `borelModulus`, `borelModulus_eq_rpow_twoRhoPairing`,
  `borelModulus_zero`, `borelModulus_pos`, `borelModulus_nonneg`, `borelModulus_add`,
  `borelModulus_neg`, `borelModulus_sub`, `borelModulusHom`, `borelModulusHom_apply`,
  `one_le_borelModulus_unitary`, `rpow_two_mul_cartanLogNorm_le_borelModulus_unitary`,
  `four_pow_cartanLogNorm_le_borelModulus_unitary`,
  `rpow_cartanLogNorm_le_borelModulus_unitary`, `two_pow_cartanLogNorm_le_borelModulus_unitary`,
  `borelModulus_unitary_le_rpow`.
* **Shell volume bounds, cone summability, and sharpness**:
  `cartanShellVolume`, `cartanShellVolume_zero`, `cartanShellVolume_of_dominant_ne_zero`,
  `cartanShellVolume_neg`, `cartanShellVolume_comp_perm`, `cartanShellVolume_dominantProjection`,
  `rankOneShellVolume`, `rankOneShellVolume_zero`, `rankOneShellVolume_pos_nat`,
  `pgl2ShellVolume`, `pgl2ShellVolume_zero`, `pgl2ShellVolume_succ`, `pgl2ShellVolume_bounds`,
  `IsCartanVolumeEnvelope`, `isCartanVolumeEnvelope_borelModulus`,
  `isCartanVolumeEnvelope_cartanShellVolume`,
  `isCartanVolumeEnvelope_cartanShellVolume_of_one_le`,
  `IsCartanVolumeEnvelope.nonneg_of_dominant`, `IsCartanVolumeEnvelope.pos_of_dominant`,
  `IsCartanVolumeEnvelope.smul_pos`, `IsCartanVolumeEnvelope.summable_iff_borelModulus`,
  `summable_poly_rpow_neg_natCone`, `summable_poly_rpow_neg_cartanLogNorm`,
  `summable_poly_borelModulus_rpow_neg_unitary`,
  `IsCartanVolumeEnvelope.summable_shell_weighted_of_decay`,
  `not_summable_poly_rpow_of_nonpos_decay`, `not_summable_poly_rpow_at_base_one`,
  `summable_poly_rpow_dominantCone_zero`, `summable_poly_rpow_neg_cartanLogNorm_iff`,
  `summable_poly_rpow_neg_cartanLogNorm_base_iff`.

## Source correspondence

* Companion TeX exposition (`\label{sec:crv-main}`): `\label{def:crv-coweight-cones}`,
  `\label{prop:crv-cone-closure}`, `\label{def:crv-weyl-projections}`,
  `\label{prop:crv-weyl-projections}`, `\label{thm:crv-cone-nat-equiv}`,
  `\label{def:crv-unitary-rho}`, `\label{prop:crv-unitary-rho-props}`,
  `\label{def:crv-lognorm-modulus}`, `\label{prop:crv-lognorm-bounds}`,
  `\label{prop:crv-borel-modulus}`, `\label{def:crv-shell-envelope}`,
  `\label{lem:crv-shell-envelope-props}`, `\label{thm:crv-cone-summability}`,
  `\label{thm:crv-sharpness}`.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras. Chapters 4--6*, Springer-Verlag, Berlin, 2002
  (original edition 1968), ISBN 3-540-42650-7, MR1890629.
* R. N. Harris, *The refined Gross–Prasad conjecture for unitary groups*, Int. Math. Res. Not.
  **2014** (2014), no. 2, 303–389, DOI `10.1093/imrn/rns219`.
* Y. Liu, *Refined global Gan–Gross–Prasad conjecture for Bessel periods*, J. Reine Angew. Math.
  **717** (2016), 133–194, §2.1 and Lemma 2.2, DOI `10.1515/crelle-2014-0016`.
* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, Ramanujan Institute,
  1971 (Springer reprint 2026), DOI `10.1007/978-3-032-15671-6`.
-/

public section

open Finset Filter
open scoped Topology

namespace PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.CartanRootVolume

/-! ### Section 1: Dominant Coweight Cones, Weyl Chambers, and Cone Coordinates -/

/-- Cartan coweight lattice $X_*(A_0) \cong \mathbb{Z}^r$ (`\label{def:crv-coweight-cones}`). -/
abbrev CartanCoweight (r : ℕ) : Type := Fin r → ℤ

/-- Dominant coweight cone $\Lambda_r^+$ (`\label{def:crv-coweight-cones}`). -/
@[expose] def IsDominantCoweight {r : ℕ} (lam : Fin r → ℤ) : Prop :=
  Antitone lam ∧ ∀ i : Fin r, 0 ≤ lam i

/-- Archimedean Cartan Weyl chamber $\mathfrak{a}_0^+$ (`\label{def:crv-coweight-cones}`). -/
@[expose] def IsDominantLogChamber {r : ℕ} (H : Fin r → ℝ) : Prop :=
  Antitone H ∧ ∀ i : Fin r, 0 ≤ H i

theorem isDominantCoweight_iff {r : ℕ} {lam : Fin r → ℤ} :
    IsDominantCoweight lam ↔ Antitone lam ∧ ∀ i : Fin r, 0 ≤ lam i := Iff.rfl
theorem isDominantLogChamber_iff {r : ℕ} {H : Fin r → ℝ} :
    IsDominantLogChamber H ↔ Antitone H ∧ ∀ i : Fin r, 0 ≤ H i := Iff.rfl

/-- Adjacent-coordinate characterization of $\Lambda_r^+$ (`\label{def:crv-coweight-cones}`). -/
theorem isDominantCoweight_iff_succ {r : ℕ} {lam : Fin r → ℤ} :
    IsDominantCoweight lam ↔
      (∀ (i : ℕ) (hi : i + 1 < r), lam ⟨i + 1, hi⟩ ≤ lam ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
        ∀ i : Fin r, 0 ≤ lam i := by
  refine ⟨fun ⟨hant, hnn⟩ => ⟨fun i _ => hant (Fin.mk_le_mk.mpr (Nat.le_succ i)), hnn⟩, ?_⟩
  rintro ⟨hstep, hnn⟩
  have hnat : ∀ d (i : ℕ) (hi : i + d < r),
      lam ⟨i + d, hi⟩ ≤ lam ⟨i, Nat.lt_of_le_of_lt (Nat.le_add_right i d) hi⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hi
      simp
    | succ d ih =>
      exact fun i hi => le_trans (hstep (i + d) hi) (ih i (Nat.lt_of_succ_lt hi))
  refine ⟨fun a b hab => ?_, hnn⟩
  have hd : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hlt : a.val + (b.val - a.val) < r := hd.symm ▸ b.isLt
  have hmk : (⟨a.val + (b.val - a.val), hlt⟩ : Fin r) = b := Fin.ext hd
  simpa only [hmk] using hnat (b.val - a.val) a.val hlt
theorem isDominantCoweight_iff_last {r : ℕ} (hr : 0 < r) {lam : Fin r → ℤ} :
    IsDominantCoweight lam ↔ Antitone lam ∧ 0 ≤ lam ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ := by
  refine ⟨fun h => ⟨h.1, h.2 _⟩, fun ⟨hant, hlast⟩ => ⟨hant, fun i => ?_⟩⟩
  exact le_trans hlast (hant (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt)))
@[simp] theorem isDominantCoweight_zero (r : ℕ) : IsDominantCoweight (0 : Fin r → ℤ) :=
  ⟨antitone_const, fun _ => le_rfl⟩
theorem IsDominantCoweight.antitone {r : ℕ} {lam : Fin r → ℤ} (h : IsDominantCoweight lam) :
    Antitone lam := h.1
theorem IsDominantCoweight.nonneg {r : ℕ} {lam : Fin r → ℤ} (h : IsDominantCoweight lam)
    (i : Fin r) : 0 ≤ lam i := h.2 i
theorem IsDominantCoweight.add {r : ℕ} {lam μ : Fin r → ℤ} (hlam : IsDominantCoweight lam)
    (hμ : IsDominantCoweight μ) : IsDominantCoweight (lam + μ) :=
  ⟨hlam.1.add hμ.1, fun i => add_nonneg (hlam.2 i) (hμ.2 i)⟩
theorem IsDominantCoweight.nsmul {r : ℕ} {lam : Fin r → ℤ} (hlam : IsDominantCoweight lam)
    (n : ℕ) : IsDominantCoweight (n • lam) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · change ↑n * lam j ≤ ↑n * lam i
    exact mul_le_mul_of_nonneg_left (hlam.1 hij) (Nat.cast_nonneg n)
  · change 0 ≤ ↑n * lam i
    exact mul_nonneg (Nat.cast_nonneg n) (hlam.2 i)
theorem IsDominantCoweight.le_first {r : ℕ} {lam : Fin (r + 1) → ℤ}
    (h : IsDominantCoweight lam) (i : Fin (r + 1)) : lam i ≤ lam 0 := h.1 (Fin.zero_le i)
theorem IsDominantCoweight.eq_zero_iff_first_eq_zero {r : ℕ} {lam : Fin (r + 1) → ℤ}
    (h : IsDominantCoweight lam) : lam = 0 ↔ lam 0 = 0 := by
  refine ⟨fun h0 => by simp [h0], fun h0 => funext fun i => ?_⟩
  have hle := h.le_first i
  have hnn := h.nonneg i
  change lam i = 0
  omega
@[simp] theorem isDominantLogChamber_zero (r : ℕ) : IsDominantLogChamber (0 : Fin r → ℝ) :=
  ⟨antitone_const, fun _ => le_rfl⟩
theorem IsDominantLogChamber.antitone {r : ℕ} {H : Fin r → ℝ} (h : IsDominantLogChamber H) :
    Antitone H := h.1
theorem IsDominantLogChamber.nonneg {r : ℕ} {H : Fin r → ℝ} (h : IsDominantLogChamber H)
    (i : Fin r) : 0 ≤ H i := h.2 i
theorem IsDominantLogChamber.add {r : ℕ} {H₁ H₂ : Fin r → ℝ} (h₁ : IsDominantLogChamber H₁)
    (h₂ : IsDominantLogChamber H₂) : IsDominantLogChamber (H₁ + H₂) :=
  ⟨h₁.1.add h₂.1, fun i => add_nonneg (h₁.2 i) (h₂.2 i)⟩
theorem IsDominantLogChamber.smul_nonneg {r : ℕ} {H : Fin r → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hH : IsDominantLogChamber H) : IsDominantLogChamber (c • H) :=
  ⟨fun _ _ hij => mul_le_mul_of_nonneg_left (hH.1 hij) hc, fun i => mul_nonneg hc (hH.2 i)⟩
theorem IsDominantCoweight.cast_real {r : ℕ} {lam : Fin r → ℤ} (h : IsDominantCoweight lam) :
    IsDominantLogChamber (fun i => (lam i : ℝ)) :=
  ⟨fun _ _ hij => Int.cast_le.mpr (h.1 hij), fun i => show (0 : ℝ) ≤ (lam i : ℝ) by
    exact_mod_cast h.2 i⟩

/-- Hyperoctahedral Weyl projection onto $\Lambda_r^+$ (`\label{def:crv-weyl-projections}`). -/
def dominantProjection {r : ℕ} (lam : Fin r → ℤ) : Fin r → ℤ :=
  (fun i => ((lam i).natAbs : ℤ)) ∘ Tuple.sortDesc (fun i => ((lam i).natAbs : ℤ))

/-- Hyperoctahedral Weyl projection onto $\mathfrak{a}_0^+$ (`\label{def:crv-weyl-projections}`). -/
noncomputable def archDominantProjection {r : ℕ} (H : Fin r → ℝ) : Fin r → ℝ :=
  (fun i => |H i|) ∘ Tuple.sortDesc (fun i => |H i|)

/-- Decreasing $S_m$-sort of a coweight of split $\mathrm{GL}_m$
(`\label{def:crv-weyl-projections}`). -/
def sortedCoweight {m : ℕ} (lam : Fin m → ℤ) : Fin m → ℤ :=
  lam ∘ Tuple.sortDesc lam
theorem isDominantCoweight_dominantProjection {r : ℕ} (lam : Fin r → ℤ) :
    IsDominantCoweight (dominantProjection lam) :=
  ⟨Tuple.antitone_sortDesc _, fun _ => Int.natCast_nonneg _⟩
theorem dominantProjection_eq_self {r : ℕ} {lam : Fin r → ℤ} (h : IsDominantCoweight lam) :
    dominantProjection lam = lam := by
  have habs : (fun i => ((lam i).natAbs : ℤ)) = lam := funext fun i => Int.natAbs_of_nonneg (h.2 i)
  unfold dominantProjection
  rw [habs]
  exact Tuple.unique_antitone (σ := Tuple.sortDesc lam) (τ := Equiv.refl _)
    (Tuple.antitone_sortDesc lam) h.antitone
@[simp] theorem dominantProjection_idem {r : ℕ} (lam : Fin r → ℤ) :
    dominantProjection (dominantProjection lam) = dominantProjection lam :=
  dominantProjection_eq_self (isDominantCoweight_dominantProjection lam)
@[simp] theorem dominantProjection_zero (r : ℕ) : dominantProjection (0 : Fin r → ℤ) = 0 :=
  dominantProjection_eq_self (isDominantCoweight_zero r)
@[simp] theorem dominantProjection_neg {r : ℕ} (lam : Fin r → ℤ) :
    dominantProjection (-lam) = dominantProjection lam := by
  have hfun : (fun i => (((-lam) i).natAbs : ℤ)) = fun i => ((lam i).natAbs : ℤ) :=
    funext fun _ => by simp
  unfold dominantProjection
  rw [hfun]
theorem dominantProjection_comp_perm {r : ℕ} (lam : Fin r → ℤ) (π : Equiv.Perm (Fin r)) :
    dominantProjection (lam ∘ π) = dominantProjection lam := by
  let a : Fin r → ℤ := fun i => ((lam i).natAbs : ℤ)
  unfold dominantProjection
  change (a ∘ π) ∘ Tuple.sortDesc (a ∘ π) = a ∘ Tuple.sortDesc a
  have h1 : Antitone (a ∘ (π * Tuple.sortDesc (a ∘ π))) := Tuple.antitone_sortDesc (a ∘ π)
  exact Tuple.unique_antitone (σ := π * Tuple.sortDesc (a ∘ π)) (τ := Tuple.sortDesc a)
    h1 (Tuple.antitone_sortDesc a)
theorem isDominantLogChamber_archDominantProjection {r : ℕ} (H : Fin r → ℝ) :
    IsDominantLogChamber (archDominantProjection H) :=
  ⟨Tuple.antitone_sortDesc _, fun _ => abs_nonneg _⟩
theorem archDominantProjection_eq_self {r : ℕ} {H : Fin r → ℝ} (h : IsDominantLogChamber H) :
    archDominantProjection H = H := by
  have habs : (fun i => |H i|) = H := funext fun i => abs_of_nonneg (h.2 i)
  unfold archDominantProjection
  rw [habs]
  exact Tuple.unique_antitone (σ := Tuple.sortDesc H) (τ := Equiv.refl _)
    (Tuple.antitone_sortDesc H) h.antitone
@[simp] theorem archDominantProjection_idem {r : ℕ} (H : Fin r → ℝ) :
    archDominantProjection (archDominantProjection H) = archDominantProjection H :=
  archDominantProjection_eq_self (isDominantLogChamber_archDominantProjection H)
@[simp] theorem archDominantProjection_neg {r : ℕ} (H : Fin r → ℝ) :
    archDominantProjection (-H) = archDominantProjection H := by
  have hfun : (fun i => |(-H) i|) = fun i => |H i| := funext fun _ => by simp
  unfold archDominantProjection
  rw [hfun]
theorem archDominantProjection_comp_perm {r : ℕ} (H : Fin r → ℝ) (π : Equiv.Perm (Fin r)) :
    archDominantProjection (H ∘ π) = archDominantProjection H := by
  let a : Fin r → ℝ := fun i => |H i|
  unfold archDominantProjection
  change (a ∘ π) ∘ Tuple.sortDesc (a ∘ π) = a ∘ Tuple.sortDesc a
  have h1 : Antitone (a ∘ (π * Tuple.sortDesc (a ∘ π))) := Tuple.antitone_sortDesc (a ∘ π)
  exact Tuple.unique_antitone (σ := π * Tuple.sortDesc (a ∘ π)) (τ := Tuple.sortDesc a)
    h1 (Tuple.antitone_sortDesc a)
theorem antitone_sortedCoweight {m : ℕ} (lam : Fin m → ℤ) : Antitone (sortedCoweight lam) :=
  Tuple.antitone_sortDesc lam
theorem sortedCoweight_eq_self {m : ℕ} {lam : Fin m → ℤ} (h : Antitone lam) :
    sortedCoweight lam = lam :=
  Tuple.unique_antitone (σ := Tuple.sortDesc lam) (τ := Equiv.refl _)
    (Tuple.antitone_sortDesc lam) h
theorem sortedCoweight_comp_perm {m : ℕ} (lam : Fin m → ℤ) (π : Equiv.Perm (Fin m)) :
    sortedCoweight (lam ∘ π) = sortedCoweight lam := by
  have h1 : Antitone (lam ∘ (π * Tuple.sortDesc (lam ∘ π))) := Tuple.antitone_sortDesc (lam ∘ π)
  exact Tuple.unique_antitone (σ := π * Tuple.sortDesc (lam ∘ π)) (τ := Tuple.sortDesc lam)
    h1 (Tuple.antitone_sortDesc lam)

/-- Tail-sum map $\lambda_i = \sum_{j=i}^{r-1} c_j$ (`\label{thm:crv-cone-nat-equiv}`). -/
def dominantCoweightOfNat {r : ℕ} (c : Fin r → ℕ) : Fin r → ℤ :=
  fun i => ∑ j ∈ univ.filter (fun j : Fin r => i ≤ j), (c j : ℤ)
theorem dominantCoweightOfNat_apply {r : ℕ} (c : Fin r → ℕ) (i : Fin r) :
    dominantCoweightOfNat c i = ∑ j ∈ univ.filter (fun j : Fin r => i ≤ j), (c j : ℤ) := by rfl
theorem isDominantCoweight_dominantCoweightOfNat {r : ℕ} (c : Fin r → ℕ) :
    IsDominantCoweight (dominantCoweightOfNat c) := by
  refine ⟨fun i₁ i₂ hi => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Int.natCast_nonneg _),
    fun _ => sum_nonneg fun j _ => Int.natCast_nonneg (c j)⟩
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact le_trans hi hj

/-- Adjacent-difference inverse map into `Fin r → ℕ` (`\label{thm:crv-cone-nat-equiv}`). -/
def natDiffOfDominant {r : ℕ} (lam : Fin r → ℤ) (i : Fin r) : ℕ :=
  if h : i.val + 1 < r then (lam i - lam ⟨i.val + 1, h⟩).natAbs else (lam i).natAbs
private lemma dominantCoweightOfNat_succ {r : ℕ} (c : Fin r → ℕ) (i : Fin r) (h : i.val + 1 < r) :
    dominantCoweightOfNat c i = (c i : ℤ) + dominantCoweightOfNat c ⟨i.val + 1, h⟩ := by
  have hset : univ.filter (fun j : Fin r => i ≤ j) =
      insert i (univ.filter (fun j : Fin r => (⟨i.val + 1, h⟩ : Fin r) ≤ j)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def]
    refine ⟨fun hij => ?_, ?_⟩
    · rcases eq_or_lt_of_le hij with heq | hlt
      · exact Or.inl (Fin.ext heq.symm)
      · exact Or.inr (Nat.succ_le_of_lt hlt)
    · rintro (rfl | hij)
      · exact le_rfl
      · exact le_trans (Nat.le_succ i.val) hij
  have hmem : i ∉ univ.filter (fun j : Fin r => (⟨i.val + 1, h⟩ : Fin r) ≤ j) := by
    simp [Fin.le_def]
  simp only [dominantCoweightOfNat_apply, hset, sum_insert hmem]
private lemma dominantCoweightOfNat_last {r : ℕ} (c : Fin r → ℕ) (i : Fin r)
    (h : ¬ i.val + 1 < r) : dominantCoweightOfNat c i = (c i : ℤ) := by
  have hset : univ.filter (fun j : Fin r => i ≤ j) = {i} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.le_def]
    refine ⟨fun hij => Fin.ext ?_, fun hji => hji ▸ le_rfl⟩
    have hj := j.isLt
    omega
  simp only [dominantCoweightOfNat_apply, hset, sum_singleton]
@[simp] theorem natDiffOfDominant_dominantCoweightOfNat {r : ℕ} (c : Fin r → ℕ) :
    natDiffOfDominant (dominantCoweightOfNat c) = c := by
  ext i
  unfold natDiffOfDominant
  split_ifs with h
  · rw [dominantCoweightOfNat_succ c i h, add_sub_cancel_right, Int.natAbs_natCast]
  · rw [dominantCoweightOfNat_last c i h, Int.natAbs_natCast]
theorem dominantCoweightOfNat_natDiffOfDominant {r : ℕ} {lam : Fin r → ℤ}
    (hdom : IsDominantCoweight lam) : dominantCoweightOfNat (natDiffOfDominant lam) = lam := by
  have hrec : ∀ (k : ℕ) (i : Fin r), r - i.val ≤ k →
      dominantCoweightOfNat (natDiffOfDominant lam) i = lam i := by
    intro k
    induction k with
    | zero =>
      intro i hk
      have hi := i.isLt
      omega
    | succ k ih =>
      intro i hk
      by_cases h : i.val + 1 < r
      · have hk' : r - (⟨i.val + 1, h⟩ : Fin r).val ≤ k := by
          change r - (i.val + 1) ≤ k
          omega
        rw [dominantCoweightOfNat_succ _ i h, ih ⟨i.val + 1, h⟩ hk']
        simp only [natDiffOfDominant, h, ↓reduceDIte]
        rw [Int.natAbs_of_nonneg
          (sub_nonneg.mpr (hdom.antitone (Fin.mk_le_mk.mpr (Nat.le_succ i.val)))), sub_add_cancel]
      · rw [dominantCoweightOfNat_last _ i h]
        simp only [natDiffOfDominant, h, ↓reduceDIte]
        exact Int.natAbs_of_nonneg (hdom.nonneg i)
  exact funext fun i => hrec r i (Nat.sub_le r i.val)

/-- Bijection `(Fin r → ℕ) ≃ {lam : Fin r → ℤ // IsDominantCoweight lam}`
(`\label{thm:crv-cone-nat-equiv}`). -/
def dominantConeEquivNat (r : ℕ) :
    (Fin r → ℕ) ≃ {lam : Fin r → ℤ // IsDominantCoweight lam} :=
  ⟨fun c => ⟨dominantCoweightOfNat c, isDominantCoweight_dominantCoweightOfNat c⟩,
    fun lam => natDiffOfDominant lam.val, natDiffOfDominant_dominantCoweightOfNat,
    fun lam => Subtype.ext (dominantCoweightOfNat_natDiffOfDominant lam.property)⟩
@[simp] theorem dominantConeEquivNat_apply_coe {r : ℕ} (c : Fin r → ℕ) :
    ((dominantConeEquivNat r c) : Fin r → ℤ) = dominantCoweightOfNat c := by rfl
@[simp] theorem dominantConeEquivNat_symm_apply {r : ℕ}
    (lam : {lam : Fin r → ℤ // IsDominantCoweight lam}) :
    (dominantConeEquivNat r).symm lam = natDiffOfDominant lam.val := by rfl
theorem dominantConeEquivNat_zero (r : ℕ) :
    ((dominantConeEquivNat r 0) : Fin r → ℤ) = 0 := funext fun _ => by simp [dominantCoweightOfNat]

/-! ### Section 2: Unitary Restricted Root Multiplicities and Half-Sums $\rho_{U_m}$ -/

/-- Rank-`r` split-type / quadratic-extension-base-$q_E$ restricted half-sum weight
$(m - 1 - 2i) / 2$ (`\label{def:crv-unitary-rho}`). Agrees with `glHalfSumRho m` when $r = m$,
and with the quasi-split unitary half-sum weight in the $q_E = q_F^2$ normalization
(`unitaryHalfSumRho m i = 2 * cartanRhoWeight m (m / 2) i`). -/
noncomputable def cartanRhoWeight (m r : ℕ) : Fin r → ℝ :=
  fun i => ((m : ℝ) - 1 - 2 * (i.val : ℝ)) / 2
theorem cartanRhoWeight_apply (m r : ℕ) (i : Fin r) :
    cartanRhoWeight m r i = ((m : ℝ) - 1 - 2 * (i.val : ℝ)) / 2 := by rfl

/-- Quasi-split unitary restricted positive-root half-sum $\rho_{U_m}$ relative to $q = q_F$,
given by $(\rho_{U_m})_i = m - 1 - 2i$ (`\label{def:crv-unitary-rho}`). -/
noncomputable def unitaryHalfSumRho (m : ℕ) : Fin (m / 2) → ℝ :=
  fun i => (m : ℝ) - 1 - 2 * (i.val : ℝ)
theorem unitaryHalfSumRho_apply (m : ℕ) (i : Fin (m / 2)) :
    unitaryHalfSumRho m i = (m : ℝ) - 1 - 2 * (i.val : ℝ) := by rfl
theorem unitaryHalfSumRho_eq_two_mul_cartanRhoWeight (m : ℕ) (i : Fin (m / 2)) :
    unitaryHalfSumRho m i = 2 * cartanRhoWeight m (m / 2) i := by
  simp only [unitaryHalfSumRho_apply, cartanRhoWeight_apply]
  ring
theorem unitaryHalfSumRho_even (r : ℕ) (i : Fin ((2 * r) / 2)) :
    unitaryHalfSumRho (2 * r) i = 2 * (r : ℝ) - 1 - 2 * (i.val : ℝ) := by
  simp only [unitaryHalfSumRho_apply, Nat.cast_mul, Nat.cast_ofNat]
theorem unitaryHalfSumRho_odd (r : ℕ) (i : Fin ((2 * r + 1) / 2)) :
    unitaryHalfSumRho (2 * r + 1) i = 2 * (r : ℝ) - 2 * (i.val : ℝ) := by
  simp only [unitaryHalfSumRho_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring
theorem strictAnti_cartanRhoWeight (m r : ℕ) :
    StrictAnti (cartanRhoWeight m r) := fun i j hij => by
  simp only [cartanRhoWeight_apply]
  linarith [show (i.val : ℝ) < (j.val : ℝ) from Nat.cast_lt.mpr hij]
theorem half_le_cartanRhoWeight (m r : ℕ) (hr : 2 * r ≤ m) (i : Fin r) :
    (1 / 2 : ℝ) ≤ cartanRhoWeight m r i := by
  simp only [cartanRhoWeight_apply]
  have hi : 2 * i.val + 2 ≤ m := by
    have hlt := i.isLt
    omega
  linarith [show 2 * (i.val : ℝ) + 2 ≤ (m : ℝ) by exact_mod_cast hi]
theorem cartanRhoWeight_le_half_pred (m r : ℕ) (i : Fin r) :
    cartanRhoWeight m r i ≤ ((m : ℝ) - 1) / 2 := by
  simp only [cartanRhoWeight_apply]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]
theorem cartanRhoWeight_mono_m {m₁ m₂ r : ℕ} (hm : m₁ ≤ m₂) (i : Fin r) :
    cartanRhoWeight m₁ r i ≤ cartanRhoWeight m₂ r i := by
  simp only [cartanRhoWeight_apply]
  linarith [show (m₁ : ℝ) ≤ (m₂ : ℝ) from Nat.cast_le.mpr hm]
theorem cartanRhoWeight_strictMono_m {m₁ m₂ r : ℕ} (hm : m₁ < m₂) (i : Fin r) :
    cartanRhoWeight m₁ r i < cartanRhoWeight m₂ r i := by
  simp only [cartanRhoWeight_apply]
  linarith [show (m₁ : ℝ) < (m₂ : ℝ) from Nat.cast_lt.mpr hm]
theorem strictAnti_unitaryHalfSumRho (m : ℕ) : StrictAnti (unitaryHalfSumRho m) :=
  fun i j hij => by
    simp only [unitaryHalfSumRho_apply]
    linarith [show (i.val : ℝ) < (j.val : ℝ) from Nat.cast_lt.mpr hij]
theorem one_le_unitaryHalfSumRho (m : ℕ) (i : Fin (m / 2)) :
    (1 : ℝ) ≤ unitaryHalfSumRho m i := by
  rw [unitaryHalfSumRho_eq_two_mul_cartanRhoWeight]
  linarith [half_le_cartanRhoWeight m (m / 2) (Nat.mul_div_le m 2) i]
theorem unitaryHalfSumRho_le_pred (m : ℕ) (i : Fin (m / 2)) :
    unitaryHalfSumRho m i ≤ (m : ℝ) - 1 := by
  simp only [unitaryHalfSumRho_apply]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

/-- Positive-root sum pairing $\langle 2\rho, \lambda \rangle$ (`\label{def:crv-unitary-rho}`). -/
noncomputable def twoRhoPairing {r : ℕ} (ρ : Fin r → ℝ) (lam : Fin r → ℤ) : ℝ :=
  ∑ i : Fin r, 2 * ρ i * (lam i : ℝ)
theorem twoRhoPairing_apply {r : ℕ} (ρ : Fin r → ℝ) (lam : Fin r → ℤ) :
    twoRhoPairing ρ lam = ∑ i : Fin r, 2 * ρ i * (lam i : ℝ) := by rfl
@[simp] theorem twoRhoPairing_zero {r : ℕ} (ρ : Fin r → ℝ) : twoRhoPairing ρ 0 = 0 := by
  simp [twoRhoPairing]
theorem twoRhoPairing_add {r : ℕ} (ρ : Fin r → ℝ) (lam μ : Fin r → ℤ) :
    twoRhoPairing ρ (lam + μ) = twoRhoPairing ρ lam + twoRhoPairing ρ μ := by
  simp only [twoRhoPairing_apply, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
@[simp] theorem twoRhoPairing_neg {r : ℕ} (ρ : Fin r → ℝ) (lam : Fin r → ℤ) :
    twoRhoPairing ρ (-lam) = -twoRhoPairing ρ lam := by
  simp only [twoRhoPairing_apply, Pi.neg_apply, Int.cast_neg, mul_neg, sum_neg_distrib]
theorem twoRhoPairing_sub {r : ℕ} (ρ : Fin r → ℝ) (lam μ : Fin r → ℤ) :
    twoRhoPairing ρ (lam - μ) = twoRhoPairing ρ lam - twoRhoPairing ρ μ := by
  rw [sub_eq_add_neg, twoRhoPairing_add, twoRhoPairing_neg, sub_eq_add_neg]
theorem twoRhoPairing_nsmul {r : ℕ} (ρ : Fin r → ℝ) (n : ℕ) (lam : Fin r → ℤ) :
    twoRhoPairing ρ (n • lam) = (n : ℝ) * twoRhoPairing ρ lam := by
  rw [twoRhoPairing_apply, twoRhoPairing_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change 2 * ρ i * (((n * lam i : ℤ) : ℝ)) = (n : ℝ) * (2 * ρ i * (lam i : ℝ))
  rw [Int.cast_mul, Int.cast_natCast]
  ring
theorem twoRhoPairing_zsmul {r : ℕ} (ρ : Fin r → ℝ) (c : ℤ) (lam : Fin r → ℤ) :
    twoRhoPairing ρ (c • lam) = (c : ℝ) * twoRhoPairing ρ lam := by
  rw [twoRhoPairing_apply, twoRhoPairing_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change 2 * ρ i * (((c * lam i : ℤ) : ℝ)) = (c : ℝ) * (2 * ρ i * (lam i : ℝ))
  rw [Int.cast_mul]
  ring
theorem twoRhoPairing_mono_m {m₁ m₂ r : ℕ} (hm : m₁ ≤ m₂)
    {lam : Fin r → ℤ} (hnn : ∀ i : Fin r, 0 ≤ lam i) :
    twoRhoPairing (cartanRhoWeight m₁ r) lam ≤
      twoRhoPairing (cartanRhoWeight m₂ r) lam := by
  refine sum_le_sum fun i _ => ?_
  have hρ := cartanRhoWeight_mono_m hm i
  have hli : (0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hnn i
  nlinarith

/-- Unitary pairing $\langle 2\rho_{U_m}, \lambda \rangle$ (`\label{def:crv-unitary-rho}`). -/
noncomputable def unitaryTwoRhoPairing (m : ℕ) (lam : Fin (m / 2) → ℤ) : ℝ :=
  twoRhoPairing (unitaryHalfSumRho m) lam
theorem unitaryTwoRhoPairing_apply (m : ℕ) (lam : Fin (m / 2) → ℤ) :
    unitaryTwoRhoPairing m lam = ∑ i : Fin (m / 2), 2 * unitaryHalfSumRho m i * (lam i : ℝ) := by
  rfl
theorem unitaryTwoRhoPairing_nonneg {m : ℕ} {lam : Fin (m / 2) → ℤ}
    (hdom : IsDominantCoweight lam) : 0 ≤ unitaryTwoRhoPairing m lam := by
  rw [unitaryTwoRhoPairing_apply]
  refine sum_nonneg fun i _ => ?_
  have hρ := one_le_unitaryHalfSumRho m i
  have hli : (0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hdom.nonneg i
  nlinarith
private lemma exists_coord_ne_zero {r : ℕ} {lam : Fin r → ℤ} (hne : lam ≠ 0) :
    ∃ i₀ : Fin r, lam i₀ ≠ 0 := by
  by_contra hno
  exact hne (funext fun i => Classical.not_not.mp fun hi => hno ⟨i, hi⟩)

/-- Strict positivity $\langle 2\rho_{U_m}, \lambda \rangle > 0$ for nonzero dominant $\lambda$
(`\label{prop:crv-unitary-rho-props}`). -/
theorem unitaryTwoRhoPairing_pos {m : ℕ} {lam : Fin (m / 2) → ℤ}
    (hdom : IsDominantCoweight lam) (hne : lam ≠ 0) : 0 < unitaryTwoRhoPairing m lam := by
  rcases exists_coord_ne_zero hne with ⟨i₀, hi₀⟩
  have h1 : 1 ≤ lam i₀ := by
    have hnn := hdom.nonneg i₀
    omega
  have hi₀_pos : (1 : ℝ) ≤ (lam i₀ : ℝ) := by exact_mod_cast h1
  rw [unitaryTwoRhoPairing_apply]
  refine sum_pos' (fun i _ => ?_) ⟨i₀, mem_univ i₀, ?_⟩
  · have hρ := one_le_unitaryHalfSumRho m i
    have hli : (0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hdom.nonneg i
    nlinarith
  · have hρ := one_le_unitaryHalfSumRho m i₀
    nlinarith
theorem unitaryTwoRhoPairing_eq_zero_iff {m : ℕ} {lam : Fin (m / 2) → ℤ}
    (hdom : IsDominantCoweight lam) : unitaryTwoRhoPairing m lam = 0 ↔ lam = 0 := by
  refine ⟨fun h0 => ?_, fun h => by simp [h, unitaryTwoRhoPairing]⟩
  by_contra hne
  linarith [unitaryTwoRhoPairing_pos hdom hne]

/-- Split $\mathrm{GL}_m$ half-sum weight $\rho_{\mathrm{GL}_m}$ (`\label{def:crv-unitary-rho}`). -/
noncomputable def glHalfSumRho (m : ℕ) : Fin m → ℝ :=
  fun i => ((m : ℝ) - 1 - 2 * (i.val : ℝ)) / 2
theorem glHalfSumRho_apply (m : ℕ) (i : Fin m) :
    glHalfSumRho m i = ((m : ℝ) - 1 - 2 * (i.val : ℝ)) / 2 := by rfl

/-- Split $\mathrm{GL}_m$ half-sum pairing $\langle \rho_{\mathrm{GL}_m}, \lambda \rangle$
(`\label{def:crv-unitary-rho}`). -/
noncomputable def glHalfSumRhoPairing (m : ℕ) (lam : Fin m → ℤ) : ℝ :=
  ∑ i : Fin m, glHalfSumRho m i * (lam i : ℝ)
theorem glHalfSumRhoPairing_apply (m : ℕ) (lam : Fin m → ℤ) :
    glHalfSumRhoPairing m lam = ∑ i : Fin m, glHalfSumRho m i * (lam i : ℝ) := by rfl
private lemma glHalfSumRho_rev (m : ℕ) (i : Fin m) :
    glHalfSumRho m (Fin.rev i) = -glHalfSumRho m i := by
  simp only [glHalfSumRho_apply, Fin.val_rev]
  have hi : i.val + 1 ≤ m := i.isLt
  have hsub : ((m - (i.val + 1) : ℕ) : ℝ) = (m : ℝ) - ((i.val : ℝ) + 1) := by
    rw [Nat.cast_sub hi]
    push_cast
    rfl
  rw [hsub]
  ring
theorem sum_glHalfSumRho (m : ℕ) : ∑ i : Fin m, glHalfSumRho m i = 0 := by
  have hrev : ∑ i : Fin m, glHalfSumRho m (Fin.rev i) = ∑ i : Fin m, glHalfSumRho m i :=
    Equiv.sum_comp Fin.revPerm (glHalfSumRho m)
  have hsum : (∑ i : Fin m, glHalfSumRho m i) + ∑ i : Fin m, glHalfSumRho m (Fin.rev i) = 0 := by
    rw [← sum_add_distrib]
    exact sum_eq_zero fun i _ => by linarith [glHalfSumRho_rev m i]
  linarith
theorem glHalfSumRhoPairing_const (m : ℕ) (c : ℤ) :
    glHalfSumRhoPairing m (fun _ => c) = 0 := by
  have hfac : glHalfSumRhoPairing m (fun _ => c) =
      (∑ i : Fin m, glHalfSumRho m i) * (c : ℝ) := by
    simp only [glHalfSumRhoPairing_apply, sum_mul]
  rw [hfac, sum_glHalfSumRho, zero_mul]

/-- Nonnegativity of the split $\mathrm{GL}_m$ pairing on sorted coweights
$\lambda_0 \ge \dots \ge \lambda_{m-1}$ (`\label{prop:crv-unitary-rho-props}`). -/
theorem glHalfSumRhoPairing_nonneg_of_antitone {m : ℕ} {lam : Fin m → ℤ}
    (h : Antitone lam) : 0 ≤ glHalfSumRhoPairing m lam := by
  let f : Fin m → ℝ := fun i => glHalfSumRho m i * (lam i : ℝ)
  have hrev : ∑ i : Fin m, f (Fin.rev i) = ∑ i : Fin m, f i := Equiv.sum_comp Fin.revPerm f
  have hpair : ∀ i : Fin m, 0 ≤ f i + f (Fin.rev i) := by
    intro i
    have hrew : f i + f (Fin.rev i) =
        glHalfSumRho m i * ((lam i : ℝ) - (lam (Fin.rev i) : ℝ)) := by
      dsimp only [f]
      rw [glHalfSumRho_rev m i]
      ring
    rw [hrew]
    by_cases hle : i ≤ Fin.rev i
    · have h1 : (0 : ℝ) ≤ glHalfSumRho m i := by
        have hle_nat : i.val ≤ m - (i.val + 1) := Fin.le_def.mp hle
        have h2i_nat : 2 * i.val + 1 ≤ m := by omega
        have h2i : 2 * (i.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2i_nat
        simp only [glHalfSumRho_apply]
        linarith
      exact mul_nonneg h1 (sub_nonneg.mpr (Int.cast_le.mpr (h hle)))
    · have hgt : Fin.rev i ≤ i := le_of_not_ge hle
      have h1 : glHalfSumRho m i ≤ 0 := by
        have hnot : ¬ i.val ≤ m - (i.val + 1) := by simpa [Fin.le_def] using hle
        have h2i_nat : m ≤ 2 * i.val + 1 := by omega
        have h2i : (m : ℝ) ≤ 2 * (i.val : ℝ) + 1 := by exact_mod_cast h2i_nat
        simp only [glHalfSumRho_apply]
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 (sub_nonpos.mpr (Int.cast_le.mpr (h hgt)))
  have h2sum : 0 ≤ (∑ i : Fin m, f i) + ∑ i : Fin m, f (Fin.rev i) := by
    rw [← sum_add_distrib]
    exact sum_nonneg fun i _ => hpair i
  have heq : glHalfSumRhoPairing m lam = ∑ i : Fin m, f i := rfl
  linarith
theorem unitaryHalfSumRho_two : unitaryHalfSumRho 2 ⟨0, by decide⟩ = 1 := by
  norm_num [unitaryHalfSumRho]
theorem unitaryHalfSumRho_three : unitaryHalfSumRho 3 ⟨0, by decide⟩ = 2 := by
  norm_num [unitaryHalfSumRho]
theorem unitaryHalfSumRho_four :
    unitaryHalfSumRho 4 ⟨0, by decide⟩ = 3 ∧
      unitaryHalfSumRho 4 ⟨1, by decide⟩ = 1 := by norm_num [unitaryHalfSumRho]
theorem unitaryHalfSumRho_five :
    unitaryHalfSumRho 5 ⟨0, by decide⟩ = 4 ∧
      unitaryHalfSumRho 5 ⟨1, by decide⟩ = 2 := by norm_num [unitaryHalfSumRho]

/-! ### Section 3: Cartan Log-Norm $\sigma$ and Borel Modular Character $\delta_B$ -/

/-- Discrete Cartan log-norm $\sigma(\lambda) = \sum_i \lvert \lambda_i \rvert$
(`\label{def:crv-lognorm-modulus}`). -/
def cartanLogNorm {r : ℕ} (lam : Fin r → ℤ) : ℕ := ∑ i : Fin r, (lam i).natAbs
theorem cartanLogNorm_apply {r : ℕ} (lam : Fin r → ℤ) :
    cartanLogNorm lam = ∑ i : Fin r, (lam i).natAbs := by rfl

/-- Archimedean Cartan $\ell^1$ log-norm $\sigma_{\mathbb{R}}(H) = \sum_i \lvert H_i \rvert$
(`\label{def:crv-lognorm-modulus}`). -/
noncomputable def archCartanNorm {r : ℕ} (H : Fin r → ℝ) : ℝ := ∑ i : Fin r, |H i|
theorem archCartanNorm_apply {r : ℕ} (H : Fin r → ℝ) :
    archCartanNorm H = ∑ i : Fin r, |H i| := by rfl
@[simp] theorem cartanLogNorm_zero (r : ℕ) : cartanLogNorm (0 : Fin r → ℤ) = 0 := by
  simp [cartanLogNorm]
@[simp] theorem cartanLogNorm_eq_zero_iff {r : ℕ} {lam : Fin r → ℤ} :
    cartanLogNorm lam = 0 ↔ lam = 0 := by
  simp only [cartanLogNorm_apply, sum_eq_zero_iff, mem_univ, forall_true_left, Int.natAbs_eq_zero]
  exact ⟨funext, fun h i => congrFun h i⟩
theorem cartanLogNorm_pos_iff {r : ℕ} {lam : Fin r → ℤ} :
    0 < cartanLogNorm lam ↔ lam ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, cartanLogNorm_eq_zero_iff]
@[simp] theorem cartanLogNorm_neg {r : ℕ} (lam : Fin r → ℤ) :
    cartanLogNorm (-lam) = cartanLogNorm lam := by simp [cartanLogNorm]
theorem cartanLogNorm_comp_perm {r : ℕ} (lam : Fin r → ℤ) (π : Equiv.Perm (Fin r)) :
    cartanLogNorm (lam ∘ π) = cartanLogNorm lam := Equiv.sum_comp π (fun i => (lam i).natAbs)
@[simp] theorem cartanLogNorm_dominantProjection {r : ℕ} (lam : Fin r → ℤ) :
    cartanLogNorm (dominantProjection lam) = cartanLogNorm lam := by
  unfold dominantProjection cartanLogNorm
  have hcomp := Equiv.sum_comp (Tuple.sortDesc (fun i => ((lam i).natAbs : ℤ)))
    (fun i => (((lam i).natAbs : ℤ)).natAbs)
  simpa only [Function.comp_apply, Int.natAbs_natCast] using hcomp
theorem cartanLogNorm_add_le {r : ℕ} (lam μ : Fin r → ℤ) :
    cartanLogNorm (lam + μ) ≤ cartanLogNorm lam + cartanLogNorm μ := by
  rw [cartanLogNorm_apply, cartanLogNorm_apply, cartanLogNorm_apply, ← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le (lam i) (μ i)
theorem cartanLogNorm_sub_le {r : ℕ} (lam μ : Fin r → ℤ) :
    cartanLogNorm (lam - μ) ≤ cartanLogNorm lam + cartanLogNorm μ := by
  rw [sub_eq_add_neg, ← cartanLogNorm_neg μ]
  exact cartanLogNorm_add_le lam (-μ)
theorem cartanLogNorm_nsmul {r : ℕ} (n : ℕ) (lam : Fin r → ℤ) :
    cartanLogNorm (n • lam) = n * cartanLogNorm lam := by
  rw [cartanLogNorm_apply, cartanLogNorm_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (n • lam i).natAbs = n * (lam i).natAbs
  rw [nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
theorem cartanLogNorm_cast_of_dominant {r : ℕ} {lam : Fin r → ℤ}
    (hdom : IsDominantCoweight lam) :
    (cartanLogNorm lam : ℝ) = ∑ i : Fin r, (lam i : ℝ) := by
  simp only [cartanLogNorm_apply, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi : ((lam i).natAbs : ℤ) = lam i := Int.natAbs_of_nonneg (hdom.nonneg i)
  simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) hi
theorem cartanLogNorm_add_of_dominant {r : ℕ} {lam μ : Fin r → ℤ}
    (hlam : IsDominantCoweight lam) (hμ : IsDominantCoweight μ) :
    cartanLogNorm (lam + μ) = cartanLogNorm lam + cartanLogNorm μ := by
  refine Nat.cast_injective (R := ℝ) ?_
  rw [cartanLogNorm_cast_of_dominant (hlam.add hμ), Nat.cast_add,
    cartanLogNorm_cast_of_dominant hlam, cartanLogNorm_cast_of_dominant hμ]
  simp only [Pi.add_apply, Int.cast_add, sum_add_distrib]

/-- Exact wall-coordinate formula $\sigma(\lambda(c)) = \sum_{j=0}^{r-1} (j + 1) c_j$
(`\label{prop:crv-lognorm-bounds}`). -/
theorem cartanLogNorm_dominantCoweightOfNat {r : ℕ} (c : Fin r → ℕ) :
    cartanLogNorm (dominantCoweightOfNat c) = ∑ j : Fin r, (j.val + 1) * c j := by
  refine Nat.cast_injective (R := ℝ) ?_
  rw [cartanLogNorm_cast_of_dominant (isDominantCoweight_dominantCoweightOfNat c)]
  simp only [dominantCoweightOfNat_apply, Int.cast_sum, Int.cast_natCast, Nat.cast_sum,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hswap : (∑ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => i ≤ j), (c j : ℝ)) =
      ∑ j : Fin r, ∑ _i ∈ univ.filter (fun i : Fin r => i ≤ j), (c j : ℝ) := by
    simp only [sum_filter]
    exact sum_comm
  rw [hswap]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (univ.filter (fun i : Fin r => i ≤ j)).card = (range (j.val + 1)).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ hv => Fin.ext hv) ?_
    · intro i hi
      simp only [mem_filter, mem_univ, true_and, Fin.le_def] at hi
      exact mem_range.mpr (Nat.lt_succ_of_le hi)
    · intro k hk
      have hlt : k < j.val + 1 := mem_range.mp hk
      have hkr : k < r := by
        have hj := j.isLt
        omega
      exact ⟨⟨k, hkr⟩, mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.le_of_lt_succ hlt)⟩, rfl⟩
  rw [hcard, card_range]
  push_cast
  rfl
@[simp] theorem archCartanNorm_zero (r : ℕ) : archCartanNorm (0 : Fin r → ℝ) = 0 := by
  simp [archCartanNorm]
theorem archCartanNorm_nonneg {r : ℕ} (H : Fin r → ℝ) : 0 ≤ archCartanNorm H :=
  sum_nonneg fun i _ => abs_nonneg (H i)
@[simp] theorem archCartanNorm_eq_zero_iff {r : ℕ} {H : Fin r → ℝ} :
    archCartanNorm H = 0 ↔ H = 0 := by
  refine ⟨fun h0 => funext fun i => abs_eq_zero.mp ?_, fun h => by simp [h]⟩
  exact (sum_eq_zero_iff_of_nonneg fun j _ => abs_nonneg (H j)).mp h0 i (mem_univ i)
@[simp] theorem archCartanNorm_neg {r : ℕ} (H : Fin r → ℝ) :
    archCartanNorm (-H) = archCartanNorm H := by simp [archCartanNorm]
theorem archCartanNorm_comp_perm {r : ℕ} (H : Fin r → ℝ) (π : Equiv.Perm (Fin r)) :
    archCartanNorm (H ∘ π) = archCartanNorm H := Equiv.sum_comp π (fun i => |H i|)
@[simp] theorem archCartanNorm_archDominantProjection {r : ℕ} (H : Fin r → ℝ) :
    archCartanNorm (archDominantProjection H) = archCartanNorm H := by
  unfold archDominantProjection archCartanNorm
  have hcomp := Equiv.sum_comp (Tuple.sortDesc (fun i => |H i|)) (fun i => |(|H i|)|)
  simpa only [Function.comp_apply, abs_abs] using hcomp
theorem archCartanNorm_add_le {r : ℕ} (H₁ H₂ : Fin r → ℝ) :
    archCartanNorm (H₁ + H₂) ≤ archCartanNorm H₁ + archCartanNorm H₂ := by
  rw [archCartanNorm_apply, archCartanNorm_apply, archCartanNorm_apply, ← sum_add_distrib]
  exact sum_le_sum fun i _ => abs_add_le (H₁ i) (H₂ i)
theorem archCartanNorm_smul {r : ℕ} (c : ℝ) (H : Fin r → ℝ) :
    archCartanNorm (c • H) = |c| * archCartanNorm H := by
  simp only [archCartanNorm_apply, Pi.smul_apply, smul_eq_mul, abs_mul, mul_sum]
@[simp] theorem archCartanNorm_cast_int {r : ℕ} (lam : Fin r → ℤ) :
    archCartanNorm (fun i => (lam i : ℝ)) = (cartanLogNorm lam : ℝ) := by
  simp only [archCartanNorm_apply, cartanLogNorm_apply, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Int.cast_abs, ← Int.cast_natCast, Int.natCast_natAbs]
theorem two_mul_cartanLogNorm_le_unitaryTwoRhoPairing {m : ℕ} {lam : Fin (m / 2) → ℤ}
    (hdom : IsDominantCoweight lam) :
    2 * (cartanLogNorm lam : ℝ) ≤ unitaryTwoRhoPairing m lam := by
  rw [cartanLogNorm_cast_of_dominant hdom, mul_sum, unitaryTwoRhoPairing_apply]
  refine sum_le_sum fun i _ => ?_
  have hρ := one_le_unitaryHalfSumRho m i
  have hli : (0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hdom.nonneg i
  nlinarith
theorem cartanLogNorm_le_unitaryTwoRhoPairing {m : ℕ} {lam : Fin (m / 2) → ℤ}
    (hdom : IsDominantCoweight lam) :
    (cartanLogNorm lam : ℝ) ≤ unitaryTwoRhoPairing m lam := by
  have hnn : (0 : ℝ) ≤ (cartanLogNorm lam : ℝ) := Nat.cast_nonneg _
  linarith [two_mul_cartanLogNorm_le_unitaryTwoRhoPairing hdom]
theorem unitaryTwoRhoPairing_le_two_mul_pred_mul_cartanLogNorm {m : ℕ}
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    unitaryTwoRhoPairing m lam ≤ 2 * ((m : ℝ) - 1) * (cartanLogNorm lam : ℝ) := by
  rw [cartanLogNorm_cast_of_dominant hdom, mul_sum, unitaryTwoRhoPairing_apply]
  refine sum_le_sum fun i _ => ?_
  have hρ := unitaryHalfSumRho_le_pred m i
  have hli : (0 : ℝ) ≤ (lam i : ℝ) := by exact_mod_cast hdom.nonneg i
  nlinarith

/-- Two-sided linear equivalence
$2\sigma(\lambda) \le \langle 2\rho_{U_m}, \lambda \rangle \le 2(m - 1)\sigma(\lambda)$
on the dominant cone (`\label{prop:crv-lognorm-bounds}`). -/
theorem unitaryTwoRhoPairing_bounds_of_dominant {m : ℕ}
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    2 * (cartanLogNorm lam : ℝ) ≤ unitaryTwoRhoPairing m lam ∧
      unitaryTwoRhoPairing m lam ≤ 2 * ((m : ℝ) - 1) * (cartanLogNorm lam : ℝ) :=
  ⟨two_mul_cartanLogNorm_le_unitaryTwoRhoPairing hdom,
    unitaryTwoRhoPairing_le_two_mul_pred_mul_cartanLogNorm hdom⟩

/-- Borel modular character $\delta_B(q, \rho, \lambda) = q^{\sum_i 2\rho_i \lambda_i}$
(`\label{def:crv-lognorm-modulus}`). -/
noncomputable def borelModulus {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (lam : Fin r → ℤ) : ℝ :=
  q ^ (∑ i : Fin r, 2 * ρ i * (lam i : ℝ))
theorem borelModulus_eq_rpow_twoRhoPairing {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ)
    (lam : Fin r → ℤ) : borelModulus q ρ lam = q ^ twoRhoPairing ρ lam := by rfl
@[simp] theorem borelModulus_zero {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) : borelModulus q ρ 0 = 1 := by
  simp [borelModulus_eq_rpow_twoRhoPairing]
theorem borelModulus_pos {r : ℕ} {q : ℝ} (hq : 0 < q) (ρ : Fin r → ℝ) (lam : Fin r → ℤ) :
    0 < borelModulus q ρ lam := Real.rpow_pos_of_pos hq _
theorem borelModulus_nonneg {r : ℕ} {q : ℝ} (hq : 0 ≤ q) (ρ : Fin r → ℝ) (lam : Fin r → ℤ) :
    0 ≤ borelModulus q ρ lam := Real.rpow_nonneg hq _
theorem borelModulus_add {r : ℕ} {q : ℝ} (hq : 0 < q) (ρ : Fin r → ℝ) (lam μ : Fin r → ℤ) :
    borelModulus q ρ (lam + μ) = borelModulus q ρ lam * borelModulus q ρ μ := by
  rw [borelModulus_eq_rpow_twoRhoPairing, borelModulus_eq_rpow_twoRhoPairing,
    borelModulus_eq_rpow_twoRhoPairing, twoRhoPairing_add]
  exact Real.rpow_add hq _ _
theorem borelModulus_neg {r : ℕ} {q : ℝ} (hq : 0 ≤ q) (ρ : Fin r → ℝ) (lam : Fin r → ℤ) :
    borelModulus q ρ (-lam) = (borelModulus q ρ lam)⁻¹ := by
  rw [borelModulus_eq_rpow_twoRhoPairing, borelModulus_eq_rpow_twoRhoPairing, twoRhoPairing_neg]
  exact Real.rpow_neg hq _
theorem borelModulus_sub {r : ℕ} {q : ℝ} (hq : 0 < q) (ρ : Fin r → ℝ) (lam μ : Fin r → ℤ) :
    borelModulus q ρ (lam - μ) = borelModulus q ρ lam / borelModulus q ρ μ := by
  rw [sub_eq_add_neg, borelModulus_add hq, borelModulus_neg hq.le, div_eq_mul_inv]

/-- Bundled multiplicative character `Multiplicative (Fin r → ℤ) →* ℝ` for $q > 0$
(`\label{def:crv-lognorm-modulus}`). -/
noncomputable def borelModulusHom {r : ℕ} (q : ℝ) (hq : 0 < q) (ρ : Fin r → ℝ) :
    Multiplicative (Fin r → ℤ) →* ℝ where
  toFun x := borelModulus q ρ (Multiplicative.toAdd x)
  map_one' := borelModulus_zero q ρ
  map_mul' x y := borelModulus_add hq ρ (Multiplicative.toAdd x) (Multiplicative.toAdd y)
theorem borelModulusHom_apply {r : ℕ} (q : ℝ) (hq : 0 < q) (ρ : Fin r → ℝ)
    (x : Multiplicative (Fin r → ℤ)) :
    borelModulusHom q hq ρ x = borelModulus q ρ (Multiplicative.toAdd x) := by rfl
theorem one_le_borelModulus_unitary {m : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    1 ≤ borelModulus q (unitaryHalfSumRho m) lam :=
  Real.one_le_rpow hq (unitaryTwoRhoPairing_nonneg hdom)
theorem rpow_two_mul_cartanLogNorm_le_borelModulus_unitary {m : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    q ^ (2 * (cartanLogNorm lam : ℝ)) ≤ borelModulus q (unitaryHalfSumRho m) lam :=
  Real.rpow_le_rpow_of_exponent_le hq (two_mul_cartanLogNorm_le_unitaryTwoRhoPairing hdom)
theorem four_pow_cartanLogNorm_le_borelModulus_unitary {m : ℕ} {q : ℝ} (hq : 2 ≤ q)
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    (4 : ℝ) ^ cartanLogNorm lam ≤ borelModulus q (unitaryHalfSumRho m) lam := by
  have h1 : (4 : ℝ) ^ cartanLogNorm lam = (2 : ℝ) ^ (2 * (cartanLogNorm lam : ℝ)) := by
    rw [← Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
  have h2 : (2 : ℝ) ^ (2 * (cartanLogNorm lam : ℝ)) ≤ q ^ (2 * (cartanLogNorm lam : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) hq (by positivity)
  exact le_trans (h1.trans_le h2)
    (rpow_two_mul_cartanLogNorm_le_borelModulus_unitary (by linarith) hdom)
theorem rpow_cartanLogNorm_le_borelModulus_unitary {m : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    q ^ (cartanLogNorm lam : ℝ) ≤ borelModulus q (unitaryHalfSumRho m) lam :=
  Real.rpow_le_rpow_of_exponent_le hq (cartanLogNorm_le_unitaryTwoRhoPairing hdom)
theorem two_pow_cartanLogNorm_le_borelModulus_unitary {m : ℕ} {q : ℝ} (hq : 2 ≤ q)
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    (2 : ℝ) ^ cartanLogNorm lam ≤ borelModulus q (unitaryHalfSumRho m) lam := by
  have h1 : (2 : ℝ) ^ cartanLogNorm lam = (2 : ℝ) ^ (cartanLogNorm lam : ℝ) :=
    (Real.rpow_natCast 2 (cartanLogNorm lam)).symm
  have h2 : (2 : ℝ) ^ (cartanLogNorm lam : ℝ) ≤ q ^ (cartanLogNorm lam : ℝ) :=
    Real.rpow_le_rpow (by norm_num) hq (Nat.cast_nonneg _)
  exact le_trans (h1.trans_le h2) (rpow_cartanLogNorm_le_borelModulus_unitary (by linarith) hdom)
theorem borelModulus_unitary_le_rpow {m : ℕ} {q : ℝ} (hq : 1 ≤ q)
    {lam : Fin (m / 2) → ℤ} (hdom : IsDominantCoweight lam) :
    borelModulus q (unitaryHalfSumRho m) lam ≤
      q ^ (2 * ((m : ℝ) - 1) * (cartanLogNorm lam : ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le hq
    (unitaryTwoRhoPairing_le_two_mul_pred_mul_cartanLogNorm hdom)

/-! ### Section 4: Two-Sided Cartan Shell Volume Bounds and Cone Summability -/

/-- Iwahori-Macdonald shell volume model $V_q(\lambda)$ (`\label{def:crv-shell-envelope}`). -/
noncomputable def cartanShellVolume {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (cPoin : ℝ)
    (lam : Fin r → ℤ) : ℝ :=
  if lam = 0 then 1 else cPoin * borelModulus q ρ (dominantProjection lam)
@[simp] theorem cartanShellVolume_zero {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (cPoin : ℝ) :
    cartanShellVolume q ρ cPoin 0 = 1 := by simp [cartanShellVolume]
theorem cartanShellVolume_of_dominant_ne_zero {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (cPoin : ℝ)
    {lam : Fin r → ℤ} (hdom : IsDominantCoweight lam) (hne : lam ≠ 0) :
    cartanShellVolume q ρ cPoin lam = cPoin * borelModulus q ρ lam := by
  simp [cartanShellVolume, hne, dominantProjection_eq_self hdom]
@[simp] theorem cartanShellVolume_neg {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (cPoin : ℝ)
    (lam : Fin r → ℤ) : cartanShellVolume q ρ cPoin (-lam) = cartanShellVolume q ρ cPoin lam := by
  by_cases h0 : lam = 0
  · simp [h0]
  · simp [cartanShellVolume, h0, neg_ne_zero.mpr h0]
theorem cartanShellVolume_comp_perm {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (cPoin : ℝ)
    (lam : Fin r → ℤ) (π : Equiv.Perm (Fin r)) :
    cartanShellVolume q ρ cPoin (lam ∘ π) = cartanShellVolume q ρ cPoin lam := by
  have hzero_iff : lam ∘ π = 0 ↔ lam = 0 :=
    ⟨fun h => funext fun i => by simpa using congrFun h (π.symm i), fun h => by
      subst h
      rfl⟩
  by_cases h0 : lam = 0
  · subst h0
    rfl
  · simp [cartanShellVolume, h0, mt hzero_iff.mp h0, dominantProjection_comp_perm]
@[simp] theorem cartanShellVolume_dominantProjection {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) (cPoin : ℝ)
    (lam : Fin r → ℤ) :
    cartanShellVolume q ρ cPoin (dominantProjection lam) = cartanShellVolume q ρ cPoin lam := by
  have hzero_iff : dominantProjection lam = 0 ↔ lam = 0 := by
    rw [← cartanLogNorm_eq_zero_iff, cartanLogNorm_dominantProjection, cartanLogNorm_eq_zero_iff]
  by_cases h0 : lam = 0
  · simp [h0]
  · simp [cartanShellVolume, h0, mt hzero_iff.mp h0]

/-- Rank-$1$ shell index $V_q(n)$ (`\label{def:crv-shell-envelope}`). -/
noncomputable def rankOneShellVolume (q : ℝ) (ρ₀ : ℝ) (n : ℕ) : ℝ :=
  cartanShellVolume q (fun _ : Fin 1 => ρ₀) (1 + q⁻¹) (fun _ : Fin 1 => (n : ℤ))
@[simp] theorem rankOneShellVolume_zero (q : ℝ) (ρ₀ : ℝ) : rankOneShellVolume q ρ₀ 0 = 1 :=
  cartanShellVolume_zero q _ _
theorem rankOneShellVolume_pos_nat (q : ℝ) (ρ₀ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    rankOneShellVolume q ρ₀ n = q ^ (2 * ρ₀ * (n : ℝ)) * (1 + q⁻¹) := by
  unfold rankOneShellVolume
  let lam : Fin 1 → ℤ := fun _ => (n : ℤ)
  have hdom : IsDominantCoweight lam := ⟨antitone_const, fun _ => Int.natCast_nonneg n⟩
  have hne : lam ≠ 0 := fun h0 => by
    have hv := congrFun h0 0
    simp only [lam, Pi.zero_apply, Nat.cast_eq_zero] at hv
    omega
  rw [cartanShellVolume_of_dominant_ne_zero q _ _ hdom hne]
  simp only [borelModulus, lam, Fin.sum_univ_one, Int.cast_natCast]
  ring

/-- $\mathrm{PGL}_2 / U_2$ shell index ($\rho_0 = 1 / 2$) (`\label{def:crv-shell-envelope}`). -/
noncomputable def pgl2ShellVolume (q : ℝ) (n : ℕ) : ℝ := rankOneShellVolume q (1 / 2) n
@[simp] theorem pgl2ShellVolume_zero (q : ℝ) : pgl2ShellVolume q 0 = 1 :=
  rankOneShellVolume_zero q (1 / 2)
theorem pgl2ShellVolume_succ {q : ℝ} (hq : 0 < q) (n : ℕ) :
    pgl2ShellVolume q (n + 1) = q ^ n * (q + 1) := by
  unfold pgl2ShellVolume
  rw [rankOneShellVolume_pos_nat q (1 / 2) (Nat.succ_pos n)]
  have hexp : (2 : ℝ) * (1 / 2) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by ring
  rw [hexp, Real.rpow_natCast, pow_succ]
  have hne : q ≠ 0 := ne_of_gt hq
  field_simp
theorem pgl2ShellVolume_bounds {q : ℝ} (hq : 0 < q) (n : ℕ) :
    q ^ n ≤ pgl2ShellVolume q n ∧ pgl2ShellVolume q n ≤ (1 + q⁻¹) * q ^ n := by
  cases n with
  | zero =>
    simp only [pow_zero, pgl2ShellVolume_zero, mul_one, le_refl, true_and]
    linarith [inv_pos.mpr hq]
  | succ m =>
    rw [pgl2ShellVolume_succ hq m, pow_succ]
    have hpow : 0 ≤ q ^ m := pow_nonneg hq.le m
    have hne : q ≠ 0 := ne_of_gt hq
    refine ⟨by nlinarith, ?_⟩
    have heq : (1 + q⁻¹) * (q ^ m * q) = q ^ m * (q + 1) := by field_simp
    linarith

/-- Two-sided Cartan shell volume envelope on $\Lambda_r^+$ (`\label{def:crv-shell-envelope}`). -/
structure IsCartanVolumeEnvelope {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ)
    (V : (Fin r → ℤ) → ℝ) (c₁ C₁ : ℝ) : Prop where
  /-- Strict positivity $c_1 > 0$. -/
  lower_pos : 0 < c₁
  /-- Constant ordering $c_1 \le C_1$. -/
  lower_le_upper : c₁ ≤ C₁
  /-- Lower shell volume bound on $\Lambda_r^+$. -/
  lower_bound : ∀ ⦃lam : Fin r → ℤ⦄, IsDominantCoweight lam → c₁ * borelModulus q ρ lam ≤ V lam
  /-- Upper shell volume bound on $\Lambda_r^+$. -/
  upper_bound : ∀ ⦃lam : Fin r → ℤ⦄, IsDominantCoweight lam → V lam ≤ C₁ * borelModulus q ρ lam
theorem isCartanVolumeEnvelope_borelModulus {r : ℕ} (q : ℝ) (ρ : Fin r → ℝ) :
    IsCartanVolumeEnvelope q ρ (borelModulus q ρ) 1 1 :=
  ⟨zero_lt_one, le_rfl, fun _ _ => by simp, fun _ _ => by simp⟩
theorem isCartanVolumeEnvelope_cartanShellVolume {r : ℕ} {q cPoin : ℝ} (hq : 0 < q)
    (hc : 0 < cPoin) (ρ : Fin r → ℝ) :
    IsCartanVolumeEnvelope q ρ (cartanShellVolume q ρ cPoin) (min 1 cPoin) (max 1 cPoin) where
  lower_pos := lt_min zero_lt_one hc
  lower_le_upper := le_trans (min_le_left 1 cPoin) (le_max_left 1 cPoin)
  lower_bound lam hdom := by
    by_cases h0 : lam = 0
    · subst h0
      simp
    · rw [cartanShellVolume_of_dominant_ne_zero q ρ cPoin hdom h0]
      exact mul_le_mul_of_nonneg_right (min_le_right 1 cPoin) (borelModulus_pos hq ρ lam).le
  upper_bound lam hdom := by
    by_cases h0 : lam = 0
    · subst h0
      simp
    · rw [cartanShellVolume_of_dominant_ne_zero q ρ cPoin hdom h0]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 cPoin) (borelModulus_pos hq ρ lam).le
theorem isCartanVolumeEnvelope_cartanShellVolume_of_one_le {r : ℕ} {q cPoin : ℝ} (hq : 0 < q)
    (hc : 1 ≤ cPoin) (ρ : Fin r → ℝ) :
    IsCartanVolumeEnvelope q ρ (cartanShellVolume q ρ cPoin) 1 cPoin := by
  have henv := isCartanVolumeEnvelope_cartanShellVolume hq (by linarith) ρ
  rwa [min_eq_left hc, max_eq_right hc] at henv
theorem IsCartanVolumeEnvelope.nonneg_of_dominant {r : ℕ} {q c₁ C₁ : ℝ} {ρ : Fin r → ℝ}
    {V : (Fin r → ℤ) → ℝ} (henv : IsCartanVolumeEnvelope q ρ V c₁ C₁) (hq : 0 ≤ q)
    {lam : Fin r → ℤ} (hdom : IsDominantCoweight lam) : 0 ≤ V lam :=
  le_trans (mul_nonneg henv.lower_pos.le (borelModulus_nonneg hq ρ lam)) (henv.lower_bound hdom)
theorem IsCartanVolumeEnvelope.pos_of_dominant {r : ℕ} {q c₁ C₁ : ℝ} {ρ : Fin r → ℝ}
    {V : (Fin r → ℤ) → ℝ} (henv : IsCartanVolumeEnvelope q ρ V c₁ C₁) (hq : 0 < q)
    {lam : Fin r → ℤ} (hdom : IsDominantCoweight lam) : 0 < V lam :=
  lt_of_lt_of_le (mul_pos henv.lower_pos (borelModulus_pos hq ρ lam)) (henv.lower_bound hdom)
theorem IsCartanVolumeEnvelope.smul_pos {r : ℕ} {q c₁ C₁ a : ℝ} {ρ : Fin r → ℝ}
    {V : (Fin r → ℤ) → ℝ} (henv : IsCartanVolumeEnvelope q ρ V c₁ C₁) (ha : 0 < a) :
    IsCartanVolumeEnvelope q ρ (fun lam => a * V lam) (a * c₁) (a * C₁) where
  lower_pos := mul_pos ha henv.lower_pos
  lower_le_upper := mul_le_mul_of_nonneg_left henv.lower_le_upper ha.le
  lower_bound _ hdom := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (henv.lower_bound hdom) ha.le
  upper_bound _ hdom := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (henv.upper_bound hdom) ha.le
theorem IsCartanVolumeEnvelope.summable_iff_borelModulus {r : ℕ} {q c₁ C₁ : ℝ} {ρ : Fin r → ℝ}
    {V : (Fin r → ℤ) → ℝ} (henv : IsCartanVolumeEnvelope q ρ V c₁ C₁) (hq : 0 ≤ q)
    {F : {lam : Fin r → ℤ // IsDominantCoweight lam} → ℝ} (hF : ∀ x, 0 ≤ F x) :
    Summable (fun x => V x.val * F x) ↔ Summable (fun x => borelModulus q ρ x.val * F x) := by
  constructor
  · intro hV
    have hc₁_ne : c₁ ≠ 0 := ne_of_gt henv.lower_pos
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (borelModulus_nonneg hq ρ x.val) (hF x))
      (fun x => ?_) (hV.mul_left c₁⁻¹)
    have hlow := mul_le_mul_of_nonneg_right (henv.lower_bound x.property) (hF x)
    have hmul := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr henv.lower_pos.le)
    have hleft : c₁⁻¹ * (c₁ * borelModulus q ρ x.val * F x) = borelModulus q ρ x.val * F x := by
      field_simp
    linarith
  · intro hB
    refine Summable.of_nonneg_of_le
      (fun x => mul_nonneg (henv.nonneg_of_dominant hq x.property) (hF x))
      (fun x => ?_) (hB.mul_left C₁)
    linarith [mul_le_mul_of_nonneg_right (henv.upper_bound x.property) (hF x)]
private lemma one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : 1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  have hboth : (1 ≤ ∏ i ∈ s, (1 + a i)) ∧ (1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hxs ih =>
      have hx : 0 ≤ a x := ha x (mem_insert_self x s)
      rcases ih (fun i hi => ha i (mem_insert_of_mem hi)) with ⟨hp, hs⟩
      rw [sum_insert hxs, prod_insert hxs]
      exact ⟨by nlinarith, by nlinarith⟩
  exact hboth.2
private lemma rpow_sum_of_pos {ι : Type*} {q : ℝ} (hq : 0 < q) (s : Finset ι) (b : ι → ℝ) :
    q ^ (∑ i ∈ s, b i) = ∏ i ∈ s, q ^ (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih => rw [sum_insert hxs, prod_insert hxs, Real.rpow_add hq, ih]
private lemma summable_one_dim_poly_geom (k d : ℕ) {u : ℝ} (hu₀ : 0 < u) (hu₁ : u < 1) :
    Summable (fun n : ℕ => (1 + (k : ℝ) * (n : ℝ)) ^ d * u ^ n) := by
  have hunorm : ‖u‖ < 1 := by
    rw [Real.norm_of_nonneg hu₀.le]
    exact hu₁
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * u ^ (n + 1)) :=
    (summable_pow_mul_geometric_of_norm_lt_one d hunorm).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg (by positivity) d) (pow_nonneg hu₀.le n))
    (fun n => ?_) (hshift.mul_left ((k + 1 : ℝ) ^ d * u⁻¹))
  have hbase_le : 1 + (k : ℝ) * (n : ℝ) ≤ (k + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hpow_le := pow_le_pow_left₀ (by positivity) hbase_le d
  have hmul_le := mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hu₀.le n)
  have hu_ne : u ≠ 0 := ne_of_gt hu₀
  have hident : ((k + 1 : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ d * u ^ n =
      ((k + 1 : ℝ) ^ d * u⁻¹) * (((n + 1 : ℕ) : ℝ) ^ d * u ^ (n + 1)) := by
    rw [mul_pow, pow_succ]
    field_simp
  linarith
private lemma summable_mul_prod_of_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg fun p => mul_nonneg (hf0 p.1) (hg0 p.2)]
  refine ⟨fun a => hg.mul_left (f a), ?_⟩
  have htsum : (fun a => ∑' b, f a * g b) = fun a => f a * ∑' b, g b :=
    funext fun _ => tsum_mul_left
  rw [htsum]
  exact hf.mul_right (∑' b, g b)

private def consNatEquiv (r : ℕ) : (ℕ × (Fin r → ℕ)) ≃ (Fin (r + 1) → ℕ) where
  toFun p := Fin.cons (α := fun _ : Fin (r + 1) => ℕ) p.1 p.2
  invFun c := (c 0, Fin.tail c)
  left_inv := fun ⟨_, _⟩ => by simp
  right_inv c := Fin.cons_self_tail c
private lemma summable_fin_pi_prod (r : ℕ) :
    ∀ (g : Fin r → ℕ → ℝ), (∀ j n, 0 ≤ g j n) → (∀ j, Summable (g j)) →
      Summable (fun c : Fin r → ℕ => ∏ j : Fin r, g j (c j)) := by
  induction r with
  | zero =>
    intro _ _ _
    exact Summable.of_finite
  | succ r ih =>
    intro g hg0 hgs
    rw [← (consNatEquiv r).summable_iff]
    have htail := ih (fun j => g j.succ) (fun j n => hg0 j.succ n) (fun j => hgs j.succ)
    have hprod := summable_mul_prod_of_nonneg (hg0 0)
      (fun c => prod_nonneg fun j _ => hg0 j.succ (c j)) (hgs 0) htail
    refine hprod.congr fun ⟨n, c⟩ => ?_
    exact (Fin.prod_univ_succ
      (fun j : Fin (r + 1) => g j (Fin.cons (α := fun _ : Fin (r + 1) => ℕ) n c j))).symm

/-- Polynomial-exponential summability on `Fin r → ℕ` for $q > 1$ and $\varepsilon > 0$
(`\label{thm:crv-cone-summability}`). -/
theorem summable_poly_rpow_neg_natCone (r d : ℕ) {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    Summable (fun c : Fin r → ℕ =>
      (1 + (cartanLogNorm (dominantCoweightOfNat c) : ℝ)) ^ d *
        q ^ (-ε * (cartanLogNorm (dominantCoweightOfNat c) : ℝ))) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  let u : Fin r → ℝ := fun j => q ^ (-ε * ((j.val + 1 : ℕ) : ℝ))
  let g : Fin r → ℕ → ℝ := fun j n => (1 + ((j.val + 1 : ℕ) : ℝ) * (n : ℝ)) ^ d * (u j) ^ n
  have hu0 : ∀ j : Fin r, 0 < u j := fun j => Real.rpow_pos_of_pos hq0 _
  have hu1 : ∀ j : Fin r, u j < 1 := by
    intro j
    dsimp only [u]
    have hj_pos : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
    have hexp_neg : -ε * ((j.val + 1 : ℕ) : ℝ) < 0 := by nlinarith
    have hlt := Real.rpow_lt_rpow_of_exponent_lt hq hexp_neg
    rwa [Real.rpow_zero] at hlt
  have hprod_sum := summable_fin_pi_prod r g
    (fun j n => mul_nonneg (pow_nonneg (by positivity) d) (pow_nonneg (hu0 j).le n))
    (fun j => summable_one_dim_poly_geom (j.val + 1) d (hu0 j) (hu1 j))
  refine Summable.of_nonneg_of_le
    (fun c => mul_nonneg (pow_nonneg (by positivity) d) (Real.rpow_nonneg hq0.le _))
    (fun c => ?_) hprod_sum
  have hS : (cartanLogNorm (dominantCoweightOfNat c) : ℝ) =
      ∑ j : Fin r, ((j.val + 1 : ℕ) : ℝ) * (c j : ℝ) := by
    rw [cartanLogNorm_dominantCoweightOfNat, Nat.cast_sum]
    exact sum_congr rfl fun j _ => Nat.cast_mul _ _
  have hpoly : (1 + (cartanLogNorm (dominantCoweightOfNat c) : ℝ)) ^ d ≤
      ∏ j : Fin r, (1 + ((j.val + 1 : ℕ) : ℝ) * (c j : ℝ)) ^ d := by
    rw [hS]
    refine le_trans (pow_le_pow_left₀ (by positivity)
      (one_add_sum_le_prod_one_add univ _ fun j _ => by positivity) d) ?_
    rw [prod_pow]
  have hexp : q ^ (-ε * (cartanLogNorm (dominantCoweightOfNat c) : ℝ)) =
      ∏ j : Fin r, (u j) ^ (c j) := by
    rw [hS, mul_sum, rpow_sum_of_pos hq0]
    refine prod_congr rfl fun j _ => ?_
    have hmul : -ε * (((j.val + 1 : ℕ) : ℝ) * (c j : ℝ)) =
        (-ε * ((j.val + 1 : ℕ) : ℝ)) * (c j : ℝ) := by ring
    rw [hmul, Real.rpow_mul hq0.le, Real.rpow_natCast]
  calc (1 + (cartanLogNorm (dominantCoweightOfNat c) : ℝ)) ^ d *
        q ^ (-ε * (cartanLogNorm (dominantCoweightOfNat c) : ℝ))
      ≤ (∏ j : Fin r, (1 + ((j.val + 1 : ℕ) : ℝ) * (c j : ℝ)) ^ d) *
          ∏ j : Fin r, (u j) ^ (c j) := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_right hpoly (prod_nonneg fun j _ => pow_nonneg (hu0 j).le (c j))
    _ = ∏ j : Fin r, g j (c j) := by rw [← prod_mul_distrib]

/-- **Polynomial-Exponential Cartan Cone Summability** (Liu 2016, Lemma 2.2): for $q > 1$,
$d \in \mathbb{N}$, and $\varepsilon > 0$,
$\sum_{\lambda \in \Lambda_r^+} (1 + \sigma(\lambda))^d q^{-\varepsilon \sigma(\lambda)} < \infty$
(`\label{thm:crv-cone-summability}`). -/
theorem summable_poly_rpow_neg_cartanLogNorm (r d : ℕ) {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    Summable (fun lam : {lam : Fin r → ℤ // IsDominantCoweight lam} =>
      (1 + (cartanLogNorm lam.val : ℝ)) ^ d * q ^ (-ε * (cartanLogNorm lam.val : ℝ))) := by
  rw [← (dominantConeEquivNat r).summable_iff]
  exact summable_poly_rpow_neg_natCone r d hq hε
theorem summable_poly_borelModulus_rpow_neg_unitary (m d : ℕ) {q ε : ℝ} (hq : 1 < q)
    (hε : 0 < ε) :
    Summable (fun lam : {lam : Fin (m / 2) → ℤ // IsDominantCoweight lam} =>
      (1 + (cartanLogNorm lam.val : ℝ)) ^ d *
        (borelModulus q (unitaryHalfSumRho m) lam.val) ^ (-ε)) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  refine Summable.of_nonneg_of_le
    (fun lam => mul_nonneg (pow_nonneg (by positivity) d)
      (Real.rpow_nonneg (borelModulus_pos hq0 _ lam.val).le _))
    (fun lam => ?_) (summable_poly_rpow_neg_cartanLogNorm (m / 2) d hq hε)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by positivity) d)
  rw [borelModulus_eq_rpow_twoRhoPairing, ← Real.rpow_mul hq0.le]
  apply Real.rpow_le_rpow_of_exponent_le hq.le
  have hle := cartanLogNorm_le_unitaryTwoRhoPairing lam.property
  unfold unitaryTwoRhoPairing at hle
  nlinarith

/-- Shell-weighted absolute summability under a Harish-Chandra $\Xi$-type decay bound
(`\label{thm:crv-cone-summability}`). -/
theorem IsCartanVolumeEnvelope.summable_shell_weighted_of_decay {r : ℕ} (d : ℕ)
    {q c₁ C₁ M ε : ℝ} {ρ : Fin r → ℝ} {V Φ : (Fin r → ℤ) → ℝ}
    (henv : IsCartanVolumeEnvelope q ρ V c₁ C₁) (hq : 1 < q) (hε : 0 < ε)
    (hΦ : ∀ ⦃lam : Fin r → ℤ⦄, IsDominantCoweight lam →
      |Φ lam| ≤ M * (1 + (cartanLogNorm lam : ℝ)) ^ d * (borelModulus q ρ lam)⁻¹ *
        q ^ (-ε * (cartanLogNorm lam : ℝ))) :
    Summable (fun lam : {lam : Fin r → ℤ // IsDominantCoweight lam} =>
      |V lam.val * Φ lam.val|) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun lam => ?_)
    ((summable_poly_rpow_neg_cartanLogNorm r d hq hε).mul_left (C₁ * M))
  rw [abs_mul, abs_of_nonneg (henv.nonneg_of_dominant hq0.le lam.property)]
  have hB_pos := borelModulus_pos hq0 ρ lam.val
  have hB_ne : borelModulus q ρ lam.val ≠ 0 := ne_of_gt hB_pos
  have hC₁_nn : 0 ≤ C₁ := le_trans henv.lower_pos.le henv.lower_le_upper
  have hprod := mul_le_mul (henv.upper_bound lam.property) (hΦ lam.property) (abs_nonneg _)
    (mul_nonneg hC₁_nn hB_pos.le)
  have hcancel : (C₁ * borelModulus q ρ lam.val) *
      (M * (1 + (cartanLogNorm lam.val : ℝ)) ^ d * (borelModulus q ρ lam.val)⁻¹ *
        q ^ (-ε * (cartanLogNorm lam.val : ℝ))) =
      (C₁ * M) * ((1 + (cartanLogNorm lam.val : ℝ)) ^ d *
        q ^ (-ε * (cartanLogNorm lam.val : ℝ))) := by field_simp
  linarith

/-! ### Section 5: Concrete Non-Vacuity Witnesses and Sharpness Counterexamples -/

private lemma vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
private lemma isDominantCoweight_vec2 {a b : ℤ} (hab : b ≤ a) (hb : 0 ≤ b) :
    IsDominantCoweight (![a, b] : CartanCoweight 2) := by
  rw [isDominantCoweight_iff_succ]
  refine ⟨fun i hi => ?_, fun i => ?_⟩
  · have hi0 : i = 0 := by omega
    cases hi0
    exact hab
  · fin_cases i
    · exact le_trans hb hab
    · exact hb

example : IsDominantCoweight (![1, 0] : CartanCoweight 2) :=
  isDominantCoweight_vec2 (by decide) (by decide)

example : IsDominantCoweight (![3, 1] : CartanCoweight 2) :=
  isDominantCoweight_vec2 (by decide) (by decide)

example :
    ¬ IsDominantCoweight (![1, 2] : CartanCoweight 2) ∧
      sortedCoweight (![1, 2] : CartanCoweight 2) = ![2, 1] := by
  refine ⟨fun h => ?_, ?_⟩
  · have hle := h.antitone (show (0 : Fin 2) ≤ 1 by decide)
    norm_num at hle
  · rw [vec2_ext (u := (![1, 2] : Fin 2 → ℤ)) (v := (![2, 1] : Fin 2 → ℤ) ∘ Equiv.swap 0 1) rfl rfl,
      sortedCoweight_comp_perm]
    exact sortedCoweight_eq_self (isDominantCoweight_vec2 (by decide) (by decide)).antitone

example :
    dominantProjection (![-3, 1] : CartanCoweight 2) = ![3, 1] ∧
      dominantProjection (![0, -2] : CartanCoweight 2) = ![2, 0] := by
  refine ⟨?_, ?_⟩
  · have heq : dominantProjection (![-3, 1] : CartanCoweight 2) =
        dominantProjection (![3, 1] : CartanCoweight 2) := by
      unfold dominantProjection
      rw [vec2_ext (u := fun i : Fin 2 => (((![-3, 1] : Fin 2 → ℤ) i).natAbs : ℤ))
        (v := fun i : Fin 2 => (((![3, 1] : Fin 2 → ℤ) i).natAbs : ℤ)) rfl rfl]
    rw [heq, dominantProjection_eq_self (isDominantCoweight_vec2 (by decide) (by decide))]
  · have hperm : dominantProjection (![0, -2] : CartanCoweight 2) =
        dominantProjection ((![2, 0] : CartanCoweight 2) ∘ Equiv.swap 0 1) := by
      unfold dominantProjection
      rw [vec2_ext (u := fun i : Fin 2 => (((![0, -2] : Fin 2 → ℤ) i).natAbs : ℤ))
        (v := fun i : Fin 2 => ((((![2, 0] : CartanCoweight 2) ∘ Equiv.swap 0 1) i).natAbs : ℤ))
        rfl rfl]
    rw [hperm, dominantProjection_comp_perm]
    exact dominantProjection_eq_self (isDominantCoweight_vec2 (by decide) (by decide))

example :
    IsDominantLogChamber (![(5 / 2 : ℝ), (1 / 2 : ℝ)]) ∧
      IsDominantLogChamber (archDominantProjection (![(-1 : ℝ), (3 : ℝ)])) ∧
      archCartanNorm (![(-1 : ℝ), (3 : ℝ)]) = 4 := by
  have hcast : (![(5 / 2 : ℝ), (1 / 2 : ℝ)]) =
      (1 / 2 : ℝ) • fun i => ((![5, 1] : Fin 2 → ℤ) i : ℝ) := vec2_ext (by norm_num) (by norm_num)
  refine ⟨?_, isDominantLogChamber_archDominantProjection _, ?_⟩
  · rw [hcast]
    exact ((isDominantCoweight_vec2 (by decide) (by decide)).cast_real).smul_nonneg (by norm_num)
  · simp only [archCartanNorm_apply, Fin.sum_univ_two]
    norm_num

example :
    ((dominantConeEquivNat 2 ![2, 1]) : Fin 2 → ℤ) = ![3, 1] ∧
      natDiffOfDominant (![3, 1] : Fin 2 → ℤ) = ![2, 1] := by
  have heq : dominantCoweightOfNat (![2, 1] : Fin 2 → ℕ) = ![3, 1] :=
    vec2_ext (by decide) (by decide)
  exact ⟨heq, heq ▸ natDiffOfDominant_dominantCoweightOfNat _⟩

example :
    ((dominantConeEquivNat 3 ![1, 2, 1]) : Fin 3 → ℤ) = ![4, 3, 1] ∧
      cartanLogNorm (dominantCoweightOfNat (![1, 2, 1] : Fin 3 → ℕ)) = 8 := by
  have heq : dominantCoweightOfNat (![1, 2, 1] : Fin 3 → ℕ) = ![4, 3, 1] := by
    ext i
    fin_cases i
    · decide
    · decide
    · decide
  exact ⟨heq, heq.symm ▸ by decide⟩

example :
    unitaryTwoRhoPairing 4 ![3, 1] = 20 ∧ unitaryTwoRhoPairing 5 ![3, 1] = 28 := by
  refine ⟨?_, ?_⟩
  · change ∑ x : Fin 2, 2 * unitaryHalfSumRho 4 x * ((![3, 1] : Fin 2 → ℤ) x : ℝ) = 20
    rw [Fin.sum_univ_two]
    norm_num [unitaryHalfSumRho]
  · change ∑ x : Fin 2, 2 * unitaryHalfSumRho 5 x * ((![3, 1] : Fin 2 → ℤ) x : ℝ) = 28
    rw [Fin.sum_univ_two]
    norm_num [unitaryHalfSumRho]

example :
    glHalfSumRhoPairing 2 ![3, 1] = 1 ∧ glHalfSumRhoPairing 3 ![2, 0, -2] = 4 :=
  ⟨by norm_num [glHalfSumRhoPairing_apply, glHalfSumRho_apply, Fin.sum_univ_two],
    by norm_num [glHalfSumRhoPairing_apply, glHalfSumRho_apply, Fin.sum_univ_three]⟩

example :
    borelModulus 2 (unitaryHalfSumRho 2) ![2] = 16 ∧
      borelModulus 3 (unitaryHalfSumRho 3) ![2] = 6561 ∧
      borelModulusHom 2 (by norm_num) (unitaryHalfSumRho 4) (Multiplicative.ofAdd ![2, 1]) =
        16384 := by
  refine ⟨?_, ?_, ?_⟩
  · change (2 : ℝ) ^ (∑ x : Fin 1, 2 * unitaryHalfSumRho 2 x * ((![2] : Fin 1 → ℤ) x : ℝ)) = 16
    rw [Fin.sum_univ_one]
    norm_num [unitaryHalfSumRho]
  · change (3 : ℝ) ^ (∑ x : Fin 1, 2 * unitaryHalfSumRho 3 x * ((![2] : Fin 1 → ℤ) x : ℝ)) =
        6561
    rw [Fin.sum_univ_one]
    norm_num [unitaryHalfSumRho]
  · change (2 : ℝ) ^ (∑ x : Fin 2, 2 * unitaryHalfSumRho 4 x * ((![2, 1] : Fin 2 → ℤ) x : ℝ)) =
        16384
    rw [Fin.sum_univ_two]
    norm_num [unitaryHalfSumRho]

example :
    pgl2ShellVolume 2 0 = 1 ∧ pgl2ShellVolume 2 1 = 3 ∧
      pgl2ShellVolume 2 2 = 6 ∧ pgl2ShellVolume 2 3 = 12 := by
  refine ⟨pgl2ShellVolume_zero 2, ?_, ?_, ?_⟩
  · norm_num [pgl2ShellVolume_succ (q := 2) (by norm_num) 0]
  · norm_num [pgl2ShellVolume_succ (q := 2) (by norm_num) 1]
  · norm_num [pgl2ShellVolume_succ (q := 2) (by norm_num) 2]

example :
    pgl2ShellVolume 3 0 = 1 ∧ pgl2ShellVolume 3 1 = 4 ∧
      pgl2ShellVolume 3 2 = 12 ∧ rankOneShellVolume 3 1 1 = 12 := by
  refine ⟨pgl2ShellVolume_zero 3, ?_, ?_, ?_⟩
  · norm_num [pgl2ShellVolume_succ (q := 3) (by norm_num) 0]
  · norm_num [pgl2ShellVolume_succ (q := 3) (by norm_num) 1]
  · norm_num [rankOneShellVolume_pos_nat 3 1 le_rfl]

example :
    IsCartanVolumeEnvelope 2 (unitaryHalfSumRho 2)
      (cartanShellVolume 2 (unitaryHalfSumRho 2) (3 / 2)) 1 (3 / 2) :=
  isCartanVolumeEnvelope_cartanShellVolume_of_one_le (by norm_num) (by norm_num) _

example :
    IsCartanVolumeEnvelope 3 (unitaryHalfSumRho 4)
      (cartanShellVolume 3 (unitaryHalfSumRho 4) (16 / 9)) 1 (16 / 9) :=
  isCartanVolumeEnvelope_cartanShellVolume_of_one_le (by norm_num) (by norm_num) _

example :
    Summable (fun lam : {lam : Fin 2 → ℤ // IsDominantCoweight lam} =>
      |cartanShellVolume 2 (unitaryHalfSumRho 4) (3 / 2) lam.val *
        ((1 + (cartanLogNorm lam.val : ℝ)) ^ 1 *
          (borelModulus 2 (unitaryHalfSumRho 4) lam.val)⁻¹ *
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * (cartanLogNorm lam.val : ℝ)))|) := by
  have henv : IsCartanVolumeEnvelope (r := 2) 2 (unitaryHalfSumRho 4)
      (cartanShellVolume (r := 2) 2 (unitaryHalfSumRho 4) (3 / 2)) 1 (3 / 2) :=
    isCartanVolumeEnvelope_cartanShellVolume_of_one_le (r := 2) (by norm_num) (by norm_num) _
  exact henv.summable_shell_weighted_of_decay 1 (M := 1) (ε := 1 / 2)
    (Φ := fun lam : Fin 2 → ℤ => (1 + (cartanLogNorm lam : ℝ)) ^ 1 *
      (borelModulus (r := 2) 2 (unitaryHalfSumRho 4) lam)⁻¹ *
      (2 : ℝ) ^ (-(1 / 2 : ℝ) * (cartanLogNorm lam : ℝ)))
    (by norm_num) (by norm_num) fun lam _ => by
      rw [one_mul, abs_of_nonneg]
      exact mul_nonneg (mul_nonneg (by positivity)
        (inv_nonneg.mpr (borelModulus_pos (by norm_num) _ lam).le))
        (Real.rpow_nonneg (by norm_num) _)

private def rayDominantCoweight {r : ℕ} (n : ℕ) :
    {lam : Fin r → ℤ // IsDominantCoweight lam} :=
  ⟨fun i => if i.val = 0 then (n : ℤ) else 0, by
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · by_cases hj0 : j.val = 0
      · have hi0 : i.val = 0 := by
          have hle := Fin.le_def.mp hij
          omega
        simp [hi0, hj0]
      · dsimp only
        simp only [hj0, ↓reduceIte]
        split_ifs
        · exact Int.natCast_nonneg n
        · exact le_rfl
    · dsimp only
      split_ifs
      · exact Int.natCast_nonneg n
      · exact le_rfl⟩
private lemma not_summable_of_one_le_on_ray {r : ℕ} (hr : 0 < r)
    {f : {lam : Fin r → ℤ // IsDominantCoweight lam} → ℝ}
    (hf : ∀ n : ℕ, (1 : ℝ) ≤ f (rayDominantCoweight n)) : ¬ Summable f := by
  intro hsum
  have hinj : Function.Injective (rayDominantCoweight (r := r)) := fun n₁ n₂ h => by
    simpa [rayDominantCoweight] using congrFun (congrArg Subtype.val h) ⟨0, hr⟩
  have hray := hsum.comp_injective hinj
  linarith [ge_of_tendsto hray.tendsto_atTop_zero (Eventually.of_forall hf)]
private lemma cartanLogNorm_rayDominantCoweight {r : ℕ} (hr : 0 < r) (n : ℕ) :
    cartanLogNorm (rayDominantCoweight (r := r) n).val = n := by
  simp only [cartanLogNorm_apply, rayDominantCoweight]
  have hterm : (fun i : Fin r => (if i.val = 0 then (n : ℤ) else 0).natAbs) =
      fun i : Fin r => if i = ⟨0, hr⟩ then n else 0 := funext fun i => by
    by_cases hi : i.val = 0
    · have hmk : i = ⟨0, hr⟩ := Fin.ext hi
      simp [hmk]
    · simp [hi, show i ≠ ⟨0, hr⟩ from fun hmk => hi (congrArg Fin.val hmk)]
  simp [hterm]

/-- **Sharpness Counterexample 1 ($\varepsilon \le 0$)**: fails `Summable` for $r \ge 1, q \ge 1$
(`\label{thm:crv-sharpness}`). -/
theorem not_summable_poly_rpow_of_nonpos_decay {r : ℕ} (hr : 0 < r) (d : ℕ) {q ε : ℝ}
    (hq : 1 ≤ q) (hε : ε ≤ 0) :
    ¬ Summable (fun lam : {lam : Fin r → ℤ // IsDominantCoweight lam} =>
      (1 + (cartanLogNorm lam.val : ℝ)) ^ d * q ^ (-ε * (cartanLogNorm lam.val : ℝ))) := by
  refine not_summable_of_one_le_on_ray hr fun n => ?_
  rw [cartanLogNorm_rayDominantCoweight hr n]
  have hpoly : (1 : ℝ) ≤ (1 + (n : ℝ)) ^ d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrpow : (1 : ℝ) ≤ q ^ (-ε * (n : ℝ)) :=
    Real.one_le_rpow hq (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  nlinarith

/-- **Sharpness Counterexample 2 ($q = 1$)**: fails `Summable` for $r \ge 1$
(`\label{thm:crv-sharpness}`). -/
theorem not_summable_poly_rpow_at_base_one {r : ℕ} (hr : 0 < r) (d : ℕ) (ε : ℝ) :
    ¬ Summable (fun lam : {lam : Fin r → ℤ // IsDominantCoweight lam} =>
      (1 + (cartanLogNorm lam.val : ℝ)) ^ d * (1 : ℝ) ^ (-ε * (cartanLogNorm lam.val : ℝ))) := by
  refine not_summable_of_one_le_on_ray hr fun n => ?_
  rw [cartanLogNorm_rayDominantCoweight hr n, Real.one_rpow, mul_one]
  exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
theorem summable_poly_rpow_dominantCone_zero (d : ℕ) (q ε : ℝ) :
    Summable (fun lam : {lam : Fin 0 → ℤ // IsDominantCoweight lam} =>
      (1 + (cartanLogNorm lam.val : ℝ)) ^ d * q ^ (-ε * (cartanLogNorm lam.val : ℝ))) := by
  rw [← (dominantConeEquivNat 0).summable_iff]
  exact Summable.of_finite

/-- Exact decay exponent equivalence on $\Lambda_r^+$ for $r \ge 1$ and $q > 1$: `Summable` iff
$\varepsilon > 0$ (`\label{thm:crv-sharpness}`). -/
theorem summable_poly_rpow_neg_cartanLogNorm_iff {r : ℕ} (hr : 0 < r) (d : ℕ) {q ε : ℝ}
    (hq : 1 < q) :
    Summable (fun lam : {lam : Fin r → ℤ // IsDominantCoweight lam} =>
      (1 + (cartanLogNorm lam.val : ℝ)) ^ d * q ^ (-ε * (cartanLogNorm lam.val : ℝ))) ↔
      0 < ε := by
  refine ⟨fun hsum => ?_, summable_poly_rpow_neg_cartanLogNorm r d hq⟩
  by_contra hnot
  exact not_summable_poly_rpow_of_nonpos_decay hr d hq.le (le_of_not_gt hnot) hsum

/-- Exact base equivalence on $\Lambda_r^+$ for $r \ge 1$, $q \ge 1$, and $\varepsilon > 0$:
`Summable` iff $q > 1$ (`\label{thm:crv-sharpness}`). -/
theorem summable_poly_rpow_neg_cartanLogNorm_base_iff {r : ℕ} (hr : 0 < r) (d : ℕ) {q ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 < ε) :
    Summable (fun lam : {lam : Fin r → ℤ // IsDominantCoweight lam} =>
      (1 + (cartanLogNorm lam.val : ℝ)) ^ d * q ^ (-ε * (cartanLogNorm lam.val : ℝ))) ↔
      1 < q := by
  refine ⟨fun hsum => ?_, fun hgt => summable_poly_rpow_neg_cartanLogNorm r d hgt hε⟩
  rcases eq_or_lt_of_le hq with rfl | hgt
  · exact False.elim (not_summable_poly_rpow_at_base_one hr d ε hsum)
  · exact hgt

end PaperLib.RepresentationTheory.ClassicalGroups.TemperedBesselConvergence.CartanRootVolume
