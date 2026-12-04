module

public import PaperLib.Combinatorics.IPSet.AlmostIP
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.GroupTheory.Index
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure

/-!
# Spectral Polynomial $\mathrm{IP}$-Limits on the Circle and Finite-Index Subgroups

This module characterizes finite-index subgroups of `Polynomial.zeroConstDegLe N` (integer
polynomials with zero constant term and degree at most `N`) via $\mathrm{IP}$-limits of
Fourier--Stieltjes integrals of Borel probability measures on `UnitAddCircle` (V. Bergelson,
S. Kasjan, and M. Lemańczyk, *Studia Mathematica* **237** (2017), no. 1, 65–102, Corollary E):

1. **Bounded-degree zero-constant polynomials (`Polynomial.zeroConstDegLe`)**: the additive
   subgroup `{p : Polynomial ℤ | p.eval 0 = 0 ∧ p.natDegree ≤ N}` and its coefficient isomorphism
   `Polynomial.zeroConstDegLeEquiv N : zeroConstDegLe N ≃+ (Fin N → ℤ)`.
2. **Forward direction (`MeasureTheory.exists_probMeasure_ipLim_fourier_of_finiteIndex`)**: for any
   finite-index subgroup `G`, pushing forward an infinite product measure over characters of
   `zeroConstDegLe N ⧸ G` along a super-lacunary real series yields `(σ, n)` whose
   Fourier--Stieltjes $\mathrm{IP}$-limit along `p(∑_{k ∈ α} n_k)` equals the indicator of `G`.
3. **Characterization (`MeasureTheory.finiteIndex_iff_exists_probMeasure_ipLim_fourier`)**: when
   `G` contains a polynomial of exact degree `N`, `G.FiniteIndex` is equivalent to the existence of
   such `(σ, n)`, proved by discrete-derivative degree descent and triangular elimination.
4. **Base case and sharpness**: `Measure.dirac 0` realizes `G = ⊤`, while `AddCircle.haarAddCircle`
   with `n_k = k + 1` realizes `G = ⊥` at `N = 1`, showing the degree hypothesis is sharp.

## Main declarations

* `Polynomial.zeroConstDegLe`, `Polynomial.zeroConstDegLe_def`, `Polynomial.mem_zeroConstDegLe_iff`,
  `Polynomial.zeroConstDegLeEquiv`, `Polynomial.zeroConstDegLeEquiv_def`,
  `Polynomial.zeroConstDegLeEquiv_apply`, `Polynomial.coe_zeroConstDegLeEquiv_symm`,
  `Polynomial.coeff_zeroConstDegLeEquiv_symm_succ`.
* `MeasureTheory.exists_probMeasure_ipLim_fourier_of_finiteIndex`,
  `MeasureTheory.finiteIndex_iff_exists_probMeasure_ipLim_fourier`.
* `MeasureTheory.hasIPLim_fourier_dirac_zero`,
  `MeasureTheory.hasIPLim_fourier_haarAddCircle_bot_one`,
  `MeasureTheory.not_finiteIndex_bot_zeroConstDegLe_one`,
  `MeasureTheory.exists_probMeasure_ipLim_fourier_not_finiteIndex`.
-/

public section

open Filter Topology
open scoped BigOperators ComplexConjugate DirectSum ENNReal

/-! ### 1. Zero-constant bounded-degree integer polynomials -/

namespace Polynomial

/-- The additive subgroup of `Polynomial ℤ` consisting of integer polynomials with zero constant
term (`p.eval 0 = 0`) and degree at most `N` (`p.natDegree ≤ N`). -/
def zeroConstDegLe (N : ℕ) : AddSubgroup (Polynomial ℤ) where
  carrier := {p : Polynomial ℤ | p.eval 0 = 0 ∧ p.natDegree ≤ N}
  zero_mem' := ⟨eval_zero, by simp⟩
  add_mem' {p q} hp hq :=
    ⟨by rw [eval_add, hp.1, hq.1, add_zero], (natDegree_add_le p q).trans (max_le hp.2 hq.2)⟩
  neg_mem' {p} hp := ⟨by rw [eval_neg, hp.1, neg_zero], by rw [natDegree_neg]; exact hp.2⟩

/-- Carrier characterization of `Polynomial.zeroConstDegLe`. -/
theorem zeroConstDegLe_def (N : ℕ) :
    (zeroConstDegLe N : Set (Polynomial ℤ)) =
      {p : Polynomial ℤ | p.eval 0 = 0 ∧ p.natDegree ≤ N} := by rfl

@[simp, grind =]
theorem mem_zeroConstDegLe_iff {N : ℕ} {p : Polynomial ℤ} :
    p ∈ zeroConstDegLe N ↔ p.eval 0 = 0 ∧ p.natDegree ≤ N := by rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma coeff_sum_monomial_succ (N : ℕ) (c : Fin N → ℤ) (k : ℕ) :
    (∑ i : Fin N, monomial (i.val + 1) (c i)).coeff k =
      if hk : 1 ≤ k ∧ k ≤ N then c ⟨k - 1, by omega⟩ else 0 := by
  rw [coeff_finset_sum]; simp only [coeff_monomial]; split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · simp [show (⟨k - 1, by omega⟩ : Fin N).val + 1 = k by simp; omega]
    · intro i _ hne; simp [show i.val + 1 ≠ k from fun heq ↦ hne (Fin.ext (by simp; omega))]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.val + 1 ≠ k by omega]

private lemma sum_monomial_succ_mem_zeroConstDegLe (N : ℕ) (c : Fin N → ℤ) :
    (∑ i : Fin N, monomial (i.val + 1) (c i)) ∈ zeroConstDegLe N := by
  rw [mem_zeroConstDegLe_iff, ← coeff_zero_eq_eval_zero, natDegree_le_iff_coeff_eq_zero]
  exact ⟨by rw [coeff_sum_monomial_succ]; simp,
    fun k hk ↦ by rw [coeff_sum_monomial_succ]; simp [show ¬ (1 ≤ k ∧ k ≤ N) by omega]⟩

/-- Canonical additive equivalence `zeroConstDegLe N ≃+ (Fin N → ℤ)` sending `p` to its
nonconstant coefficients `i ↦ p.coeff (i.val + 1)` (`0 ≤ i < N`). -/
noncomputable def zeroConstDegLeEquiv (N : ℕ) : zeroConstDegLe N ≃+ (Fin N → ℤ) where
  toFun p i := (p : Polynomial ℤ).coeff (i.val + 1)
  invFun c := ⟨∑ i : Fin N, monomial (i.val + 1) (c i), sum_monomial_succ_mem_zeroConstDegLe N c⟩
  left_inv p := by
    apply Subtype.ext; ext k; dsimp only; rw [coeff_sum_monomial_succ]; split_ifs with hk
    · congr 1; simp; omega
    · rcases eq_or_ne k 0 with rfl | hk0
      · rw [coeff_zero_eq_eval_zero, p.2.1]
      · exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt p.2.2 (by omega))).symm
  right_inv c := by
    funext i; dsimp only; rw [coeff_sum_monomial_succ]
    simp [show 1 ≤ i.val + 1 ∧ i.val + 1 ≤ N from ⟨by omega, by omega⟩]
  map_add' p q := by ext i; exact coeff_add (p : Polynomial ℤ) (q : Polynomial ℤ) (i.val + 1)

/-- Definitional formula for `Polynomial.zeroConstDegLeEquiv`. -/
theorem zeroConstDegLeEquiv_def (N : ℕ) (p : zeroConstDegLe N) :
    zeroConstDegLeEquiv N p = fun i : Fin N ↦ (p : Polynomial ℤ).coeff (i.val + 1) := by rfl

@[simp, grind =]
theorem zeroConstDegLeEquiv_apply (N : ℕ) (p : zeroConstDegLe N) (i : Fin N) :
    zeroConstDegLeEquiv N p i = (p : Polynomial ℤ).coeff (i.val + 1) := by rfl

/-- Underlying polynomial of `(Polynomial.zeroConstDegLeEquiv N).symm c`. -/
theorem coe_zeroConstDegLeEquiv_symm (N : ℕ) (c : Fin N → ℤ) :
    ((zeroConstDegLeEquiv N).symm c : Polynomial ℤ) =
      ∑ i : Fin N, monomial (i.val + 1) (c i) := by rfl

@[simp, grind =]
theorem coeff_zeroConstDegLeEquiv_symm_succ (N : ℕ) (c : Fin N → ℤ) (i : Fin N) :
    ((zeroConstDegLeEquiv N).symm c : Polynomial ℤ).coeff (i.val + 1) = c i := by
  rw [← zeroConstDegLeEquiv_apply N ((zeroConstDegLeEquiv N).symm c) i, AddEquiv.apply_symm_apply]

end Polynomial

/-! ### 2. Dual separation on finite abelian quotients and uniform product expectations -/

namespace MeasureTheory

section FiniteAbelianCharacters

private noncomputable def zmodChar (M : ℕ) (z : ZMod M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (z.val : ℂ) / (M : ℂ))

private lemma zmodChar_zero (M : ℕ) : zmodChar M 0 = 1 := by simp [zmodChar]

private lemma norm_zmodChar (M : ℕ) (z : ZMod M) : ‖zmodChar M z‖ = 1 := by
  unfold zmodChar
  rw [show 2 * Real.pi * Complex.I * (z.val : ℂ) / (M : ℂ) =
      (((2 * Real.pi * (z.val : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma zmodChar_add (M : ℕ) [NeZero M] (z₁ z₂ : ZMod M) :
    zmodChar M (z₁ + z₂) = zmodChar M z₁ * zmodChar M z₂ := by
  unfold zmodChar; rw [← Complex.exp_add]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdiv := (Nat.div_add_mod (z₁.val + z₂.val) M).symm
  set q : ℕ := (z₁.val + z₂.val) / M
  have hval : ((z₁ + z₂).val : ℂ) = (z₁.val : ℂ) + (z₂.val : ℂ) - (M : ℂ) * (q : ℂ) := by
    rw [ZMod.val_add]
    have hc : ((z₁.val + z₂.val : ℕ) : ℂ) = ((M * q + (z₁.val + z₂.val) % M : ℕ) : ℂ) := by
      rw [← hdiv]
    push_cast at hc; linear_combination -hc
  have hexp : 2 * Real.pi * Complex.I * ((z₁ + z₂).val : ℂ) / (M : ℂ) +
        (q : ℕ) * (2 * Real.pi * Complex.I) =
      2 * Real.pi * Complex.I * (z₁.val : ℂ) / (M : ℂ) +
        2 * Real.pi * Complex.I * (z₂.val : ℂ) / (M : ℂ) := by
    rw [hval]; field_simp [hM]; ring
  rw [← hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private lemma zmodChar_ne_one_of_ne_zero {M : ℕ} [NeZero M] {z : ZMod M} (hz : z ≠ 0) :
    zmodChar M z ≠ 1 := by
  unfold zmodChar; rw [ne_eq, Complex.exp_eq_one_iff]; rintro ⟨k, hk⟩
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I) * ((z.val : ℂ) - (k : ℂ) * (M : ℂ)) = 0 := by
    have hk' := congr_arg (· * (M : ℂ)) hk; rw [div_mul_cancel₀ _ hM] at hk'; linear_combination hk'
  have hint : (z.val : ℤ) = k * (M : ℤ) := Int.cast_injective (α := ℂ) (by
    push_cast; linear_combination (mul_eq_zero.mp hmul).resolve_left hpiI)
  have hz_pos : 0 < z.val := Nat.pos_of_ne_zero fun h0 ↦
    hz (by rw [← ZMod.natCast_zmod_val z, h0, Nat.cast_zero])
  have hz_lt : z.val < M := ZMod.val_lt z
  rcases le_or_gt k 0 with hk0 | hk0
  · have := mul_nonpos_of_nonpos_of_nonneg hk0 (by positivity : (0 : ℤ) ≤ M); omega
  · have : (M : ℤ) ≤ k * (M : ℤ) := by nlinarith
    omega

private lemma exists_addMonoidHom_zmod_ne_zero {A : Type*} [AddCommGroup A] [Fintype A]
    {a : A} (ha : a ≠ 0) : ∃ ψ : A →+ ZMod (Fintype.card A), ψ a ≠ 0 := by
  classical
  set M := Fintype.card A
  have hM_pos : 0 < M := Fintype.card_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  obtain ⟨ι, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  have hea : e a ≠ 0 := fun h ↦ ha (e.injective (h.trans (map_zero e).symm))
  obtain ⟨i, hi⟩ : ∃ i : ι, e a i ≠ 0 := by by_contra! hall; exact hea (DFinsupp.ext hall)
  set d := m i
  have : NeZero d := ⟨by have := hm i; omega⟩
  let proj : (⨁ j : ι, ZMod (m j)) →+ ZMod d := ⟨⟨fun w ↦ w i, rfl⟩, fun _ _ ↦ rfl⟩
  have hdM : d ∣ M := by
    let x : A := e.symm (DirectSum.of (fun j ↦ ZMod (m j)) i 1)
    have hex : proj (e (M • x)) = 0 := by rw [card_nsmul_eq_zero, map_zero, map_zero]
    rw [map_nsmul, map_nsmul, AddEquiv.apply_symm_apply] at hex
    change M • (DirectSum.of (fun j ↦ ZMod (m j)) i 1 i) = 0 at hex
    rw [DirectSum.of_eq_same, nsmul_eq_mul, mul_one] at hex
    exact (ZMod.natCast_eq_zero_iff M d).mp hex
  set q := M / d
  have hqd : d * q = M := Nat.mul_div_cancel' hdM
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ hM_pos.ne' (by rw [← hqd, hq0, mul_zero])
  let φ : ZMod d →+ ZMod M :=
    { toFun := fun z ↦ ((z.val * q : ℕ) : ZMod M), map_zero' := by simp
      map_add' := fun x y ↦ by
        have hdiv := (Nat.div_add_mod (x.val + y.val) d).symm
        set r := (x.val + y.val) / d
        have hmul : (x + y).val * q + M * r = x.val * q + y.val * q := by
          rw [ZMod.val_add, ← hqd]
          calc ((x.val + y.val) % d) * q + d * q * r = (d * r + (x.val + y.val) % d) * q := by ring
            _ = (x.val + y.val) * q := by rw [← hdiv]
            _ = x.val * q + y.val * q := by ring
        have hc := congr_arg (Nat.cast (R := ZMod M)) hmul
        push_cast at hc; simpa [ZMod.natCast_self] using hc }
  refine ⟨(φ.comp proj).comp e.toAddMonoidHom, ?_⟩
  change (((e a i).val * q : ℕ) : ZMod M) ≠ 0; rw [ne_eq, ZMod.natCast_eq_zero_iff]
  have hval_pos : 0 < (e a i).val := Nat.pos_of_ne_zero fun h0 ↦
    hi (by rw [← ZMod.natCast_zmod_val (e a i), h0, Nat.cast_zero])
  exact Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hval_pos hq_pos)
    (by rw [← hqd]; exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt (e a i)) hq_pos)

private lemma sum_zmodChar_addMonoidHom {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (hH : Fintype (A →+ ZMod (Fintype.card A))) (a : A) :
    (∑ ψ : A →+ ZMod (Fintype.card A), zmodChar (Fintype.card A) (ψ a)) =
      if a = 0 then (hH.card : ℂ) else 0 := by
  have : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
  split_ifs with ha
  · subst ha; simp [zmodChar_zero]
  · obtain ⟨ψ₀, hψ₀⟩ := exists_addMonoidHom_zmod_ne_zero ha
    set S : ℂ := ∑ ψ : A →+ ZMod (Fintype.card A), zmodChar (Fintype.card A) (ψ a)
    have hshift : S = S * zmodChar (Fintype.card A) (ψ₀ a) := by
      calc S = ∑ ψ : A →+ ZMod (Fintype.card A), zmodChar (Fintype.card A) ((ψ + ψ₀) a) :=
            (Equiv.sum_comp (Equiv.addRight ψ₀)
              (fun ψ : A →+ ZMod (Fintype.card A) ↦ zmodChar (Fintype.card A) (ψ a))).symm
        _ = ∑ ψ : A →+ ZMod (Fintype.card A),
              zmodChar (Fintype.card A) (ψ a) * zmodChar (Fintype.card A) (ψ₀ a) :=
            Finset.sum_congr rfl fun ψ _ ↦ by rw [AddMonoidHom.add_apply, zmodChar_add]
        _ = S * zmodChar (Fintype.card A) (ψ₀ a) := (Finset.sum_mul _ _ _).symm
    have hmul : S * (zmodChar (Fintype.card A) (ψ₀ a) - 1) = 0 := by linear_combination -hshift
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (zmodChar_ne_one_of_ne_zero hψ₀))

private lemma finset_sum_dirac_univ (K : ℕ) (s : Finset (Fin K)) :
    (∑ i ∈ s, (Measure.dirac i : Measure (Fin K))) Set.univ = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

private lemma integral_finset_sum_dirac (K : ℕ) (s : Finset (Fin K)) (f : Fin K → ℂ) :
    ∫ i : Fin K, f i ∂(∑ j ∈ s, Measure.dirac j) = ∑ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure, ih, integral_dirac]
      <;> exact Integrable.of_finite

private noncomputable def unifFin (K : ℕ) : Measure (Fin K) :=
  (K : ℝ≥0∞)⁻¹ • ∑ i : Fin K, Measure.dirac i

private lemma isProbabilityMeasure_unifFin (K : ℕ) [NeZero K] :
    IsProbabilityMeasure (unifFin K) where
  measure_univ := by
    rw [unifFin, smul_apply, finset_sum_dirac_univ, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)) (ENNReal.natCast_ne_top K)

private lemma integral_unifFin (K : ℕ) (f : Fin K → ℂ) :
    ∫ i : Fin K, f i ∂unifFin K = (K : ℂ)⁻¹ * ∑ i : Fin K, f i := by
  rw [unifFin, integral_smul_measure, integral_finset_sum_dirac]; simp [Complex.real_smul]

private lemma integral_infinitePi_prod_finset {K : ℕ} [NeZero K] (α : Finset ℕ)
    (F : ℕ → Fin K → ℂ) :
    ∫ ω : ℕ → Fin K, (∏ k ∈ α, F k (ω k)) ∂Measure.infinitePi (fun _ : ℕ ↦ unifFin K) =
      ∏ k ∈ α, ∫ i : Fin K, F k i ∂unifFin K := by
  have : IsProbabilityMeasure (unifFin K) := isProbabilityMeasure_unifFin K
  let g : (α → Fin K) → ℂ := fun x ↦ ∏ k : α, F k.1 (x k)
  have hrew : ∀ ω : ℕ → Fin K, (∏ k ∈ α, F k (ω k)) = g (α.restrict ω) := fun ω ↦
    (Finset.prod_coe_sort α (fun k ↦ F k (ω k))).symm
  simp_rw [hrew]
  have hmeas_rest : Measurable (Finset.restrict (π := fun _ : ℕ ↦ Fin K) α) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  rw [← integral_map hmeas_rest.aemeasurable (Measurable.of_discrete (f := g)).aestronglyMeasurable,
    Measure.infinitePi_map_restrict, integral_fintype_prod_eq_prod (fun k : α ↦ F k.1)]
  exact Finset.prod_coe_sort α (fun k ↦ ∫ i : Fin K, F k i ∂unifFin K)

end FiniteAbelianCharacters

/-! ### 3. Spectral $\mathrm{IP}$-limit characterization of finite-index polynomial subgroups -/

section ForwardDirection

private def lacSeq (M N : ℕ) : ℕ → ℕ
  | 0 => M * 2
  | t + 1 => M * 2 ^ (t + 2) * (2 * (t + 2) * lacSeq M N t) ^ (2 * N)

private lemma two_pow_succ_le_lacSeq {M N : ℕ} (hM : 0 < M) (r : ℕ) :
    2 ^ (r + 1) ≤ lacSeq M N r := by
  induction r with
  | zero => simp only [lacSeq, zero_add, pow_one]; omega
  | succ t ih =>
    have hpos : 0 < lacSeq M N t := lt_of_lt_of_le (by positivity) ih
    have hpow : 1 ≤ (2 * (t + 2) * lacSeq M N t) ^ (2 * N) := Nat.one_le_pow _ _ (by nlinarith)
    calc 2 ^ (t + 2) = 1 * 2 ^ (t + 2) * 1 := by ring
      _ ≤ M * 2 ^ (t + 2) * (2 * (t + 2) * lacSeq M N t) ^ (2 * N) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) hpow

private lemma lacSeq_pos {M N : ℕ} (hM : 0 < M) (r : ℕ) : 0 < lacSeq M N r :=
  lt_of_lt_of_le (by positivity) (two_pow_succ_le_lacSeq hM r)

private lemma strictMono_lacSeq {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) :
    StrictMono (lacSeq M N) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  have hpos : 0 < lacSeq M N t := lacSeq_pos hM t
  have hle2 : 2 * (t + 2) * lacSeq M N t ≤ (2 * (t + 2) * lacSeq M N t) ^ (2 * N) := by
    simpa using Nat.pow_le_pow_right (n := 2 * (t + 2) * lacSeq M N t) (by nlinarith)
      (show 1 ≤ 2 * N by omega)
  have hle3 : (2 * (t + 2) * lacSeq M N t) ^ (2 * N) ≤ lacSeq M N (t + 1) := by
    simpa [lacSeq] using Nat.mul_le_mul_right ((2 * (t + 2) * lacSeq M N t) ^ (2 * N))
      (Nat.mul_pos hM (by positivity))
  exact lt_of_lt_of_le (by nlinarith) (hle2.trans hle3)

private lemma dvd_lacSeq (M N r : ℕ) : M ∣ lacSeq M N r := by
  cases r <;> simp [lacSeq, mul_assoc]

private lemma mul_pow_dvd_lacSeq_succ (M N r : ℕ) :
    M * (lacSeq M N r) ^ N ∣ lacSeq M N (r + 1) :=
  ⟨2 ^ (r + 2) * ((2 * (r + 2)) ^ (2 * N) * (lacSeq M N r) ^ N),
    by simp only [lacSeq, mul_pow, two_mul, pow_add]; ring⟩

private lemma mul_pow_dvd_lacSeq_of_lt {M N : ℕ} (hN : 1 ≤ N) {r i : ℕ} (hri : r < i) :
    M * (lacSeq M N r) ^ N ∣ lacSeq M N i := by
  induction i with
  | zero => omega
  | succ t ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hri with hlt | rfl
    · exact (ih hlt).trans ((dvd_pow_self _ (by omega)).trans
        ((dvd_mul_left _ _).trans (mul_pow_dvd_lacSeq_succ M N t)))
    · exact mul_pow_dvd_lacSeq_succ M N r

private lemma two_pow_mul_pow_le_lacSeq_succ {M N : ℕ} (hM : 0 < M) (t : ℕ) :
    2 ^ (t + 2) * (2 * (t + 2) * lacSeq M N t) ^ N ≤ lacSeq M N (t + 1) := by
  have hpos : 0 < lacSeq M N t := lacSeq_pos hM t
  have hbase : 1 ≤ (2 * (t + 2) * lacSeq M N t) ^ N := Nat.one_le_pow _ _ (by nlinarith)
  calc 2 ^ (t + 2) * (2 * (t + 2) * lacSeq M N t) ^ N
      = 1 * 2 ^ (t + 2) * ((2 * (t + 2) * lacSeq M N t) ^ N * 1) := by ring
    _ ≤ M * 2 ^ (t + 2) *
          ((2 * (t + 2) * lacSeq M N t) ^ N * (2 * (t + 2) * lacSeq M N t) ^ N) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) (Nat.mul_le_mul_left _ hbase)
    _ = lacSeq M N (t + 1) := by simp only [lacSeq, two_mul, pow_add]

private lemma finset_sum_split_lt_eq_gt (α : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) :
    ∑ i ∈ α, f i = ((if r ∈ α then 1 else 0) * f r + ∑ i ∈ α.filter (· < r), f i) +
      ∑ i ∈ α.filter (r < ·), f i := by
  have h1 : α = α.filter (· ≤ r) ∪ α.filter (r < ·) := by
    ext i; by_cases hi : i ∈ α <;> simp [hi]; omega
  have hdisj1 : Disjoint (α.filter (· ≤ r)) (α.filter (r < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ hle hlt ↦ not_lt_of_ge hle hlt
  have h2 : α.filter (· ≤ r) = α.filter (· = r) ∪ α.filter (· < r) := by
    ext i; by_cases hi : i ∈ α <;> simp [hi]; omega
  have hdisj2 : Disjoint (α.filter (· = r)) (α.filter (· < r)) :=
    Finset.disjoint_filter.mpr fun _ _ heq hlt ↦ ne_of_gt hlt heq.symm
  have heq : ∑ i ∈ α.filter (· = r), f i = (if r ∈ α then 1 else 0) * f r := by
    split_ifs with hr
    · rw [show α.filter (· = r) = {r} by
        ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hr, h⟩⟩, Finset.sum_singleton, one_mul]
    · rw [show α.filter (· = r) = ∅ by
        ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hi, rfl⟩; exact hr hi, Finset.sum_empty, zero_mul]
  conv_lhs => rw [h1]
  rw [Finset.sum_union hdisj1, h2, Finset.sum_union hdisj2, heq]

private lemma div_eq_intCast_of_dvd {a b : ℤ} (hb : b ≠ 0) (h : b ∣ a) :
    ∃ m : ℤ, (a : ℝ) / (b : ℝ) = (m : ℝ) := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨m, by push_cast; exact mul_div_cancel_left₀ (m : ℝ) (Int.cast_ne_zero.mpr hb)⟩

private lemma filter_lt_sum_lacSeq_le {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N) (α : Finset ℕ) (t : ℕ) :
    ∑ i ∈ α.filter (· < t + 1), lacSeq M N i ≤ (t + 1) * lacSeq M N t := by
  have hsub : α.filter (· < t + 1) ⊆ Finset.range (t + 1) := fun i hi ↦
    Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  calc ∑ i ∈ α.filter (· < t + 1), lacSeq M N i
      ≤ ∑ _i ∈ α.filter (· < t + 1), lacSeq M N t := Finset.sum_le_sum fun i hi ↦
          (strictMono_lacSeq hM hN).monotone (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hi).2)
    _ = (α.filter (· < t + 1)).card * lacSeq M N t := by simp
    _ ≤ (Finset.range (t + 1)).card * lacSeq M N t :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ = (t + 1) * lacSeq M N t := by simp

private lemma monomial_lacSeq_top_decomp {M N : ℕ} (hM : 0 < M)
    {D J : ℕ} (hD1 : 1 ≤ D) {a : ℕ} (ha : a < M) {α : Finset ℕ} (t : ℕ) :
    ∃ (m₀ : ℤ) (e₀ : ℝ),
      ((a : ℝ) * (if t + 1 ∈ α then (1 : ℝ) else 0) * (lacSeq M N (t + 1) : ℝ) ^ D) /
        ((M * (lacSeq M N (t + 1)) ^ J : ℕ) : ℝ) =
        (m₀ : ℝ) + (if J = D ∧ t + 1 ∈ α then (a : ℝ) / (M : ℝ) else 0) + e₀ ∧
      |e₀| ≤ (1 / 2 : ℝ) ^ (t + 2) := by
  set n := lacSeq M N; set δ : ℕ := if t + 1 ∈ α then 1 else 0
  set d_denom : ℕ := M * (n (t + 1)) ^ J
  have hn_pos : 0 < n (t + 1) := lacSeq_pos hM (t + 1)
  have hdenom_pos : 0 < d_denom := Nat.mul_pos hM (pow_pos hn_pos J)
  have hdenom_ne : (d_denom : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hdenom_pos.ne'
  rw [show (if t + 1 ∈ α then (1 : ℝ) else 0) = (δ : ℝ) by by_cases h : t + 1 ∈ α <;> simp [δ, h]]
  rcases lt_trichotomy J D with hJD | rfl | hDJ
  · have hdvd0 : d_denom ∣ a * δ * (n (t + 1)) ^ D := by
      rw [show (n (t + 1)) ^ D = (n (t + 1)) ^ J * (n (t + 1)) ^ (D - J) by
        rw [← pow_add, Nat.add_sub_of_le hJD.le]]
      refine dvd_mul_of_dvd_right ?_ (a * δ)
      change M * (n (t + 1)) ^ J ∣ (n (t + 1)) ^ J * (n (t + 1)) ^ (D - J); rw [mul_comm M]
      exact Nat.mul_dvd_mul_left _ ((dvd_lacSeq M N (t + 1)).trans (dvd_pow_self _ (by omega)))
    obtain ⟨m₀, hm₀⟩ := div_eq_intCast_of_dvd hdenom_ne (Int.ofNat_dvd.mpr hdvd0)
    exact ⟨m₀, 0, by simp only [hJD.ne, false_and, ↓reduceIte, add_zero]; simpa using hm₀, by simp⟩
  · refine ⟨0, 0, ?_, by simp⟩
    have hnr_ne : (n (t + 1) : ℝ) ^ J ≠ 0 := pow_ne_zero J (Nat.cast_ne_zero.mpr hn_pos.ne')
    by_cases hmem : t + 1 ∈ α
    · simp only [true_and, hmem, ↓reduceIte, δ, Int.cast_zero, zero_add, add_zero, Nat.cast_one,
        mul_one, d_denom, Nat.cast_mul, Nat.cast_pow]
      exact mul_div_mul_right (a : ℝ) (M : ℝ) hnr_ne
    · simp [hmem, δ]
  · refine ⟨0, ((a : ℝ) * (δ : ℝ) * (n (t + 1) : ℝ) ^ D) / (d_denom : ℝ), by simp [hDJ.ne'], ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have hδ_le : (δ : ℝ) ≤ 1 := by by_cases hmem : t + 1 ∈ α <;> simp [δ, hmem]
    have ha_le : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha.le
    have hpow_le : (n (t + 1) : ℝ) ^ (D + 1) ≤ (n (t + 1) : ℝ) ^ J :=
      pow_le_pow_right₀ (by exact_mod_cast hn_pos) hDJ
    have hnum_le : (a : ℝ) * (δ : ℝ) * (n (t + 1) : ℝ) ^ D * (n (t + 1) : ℝ) ≤ (d_denom : ℝ) := by
      calc (a : ℝ) * (δ : ℝ) * (n (t + 1) : ℝ) ^ D * (n (t + 1) : ℝ)
          ≤ (M : ℝ) * 1 * (n (t + 1) : ℝ) ^ D * (n (t + 1) : ℝ) := by gcongr
        _ = (M : ℝ) * (n (t + 1) : ℝ) ^ (D + 1) := by rw [pow_succ]; ring
        _ ≤ (M : ℝ) * (n (t + 1) : ℝ) ^ J := by gcongr
        _ = (d_denom : ℝ) := by simp [d_denom]
    refine (?_ : _ ≤ 1 / (n (t + 1) : ℝ)).trans ?_
    · rw [div_le_div_iff₀ (by exact_mod_cast hdenom_pos) (by exact_mod_cast hn_pos)]; linarith
    · rw [one_div_pow, div_le_div_iff₀ (by exact_mod_cast hn_pos) (by positivity)]
      simpa using (show ((2 ^ (t + 2) : ℕ) : ℝ) ≤ (n (t + 1) : ℝ) from by
        exact_mod_cast two_pow_succ_le_lacSeq hM (t + 1))

private lemma monomial_lacSeq_low_decomp {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N)
    {D J : ℕ} (hDN : D ≤ N) {a : ℕ} (ha : a < M) (α : Finset ℕ) (t : ℕ) {s : ℕ} (hsD : s < D) :
    ∃ (ms : ℤ) (es : ℝ),
      ((a : ℝ) * ((((if t + 1 ∈ α then 1 else 0) * lacSeq M N (t + 1)) ^ s *
        (∑ i ∈ α.filter (· < t + 1), lacSeq M N i) ^ (D - s) * D.choose s : ℕ) : ℝ)) /
        ((M * (lacSeq M N (t + 1)) ^ J : ℕ) : ℝ) = (ms : ℝ) + es ∧
      |es| ≤ (1 / 2 : ℝ) ^ (t + 2) := by
  set n := lacSeq M N; set δ : ℕ := if t + 1 ∈ α then 1 else 0
  set A₀ : ℕ := ∑ i ∈ α.filter (· < t + 1), n i; set d_denom : ℕ := M * (n (t + 1)) ^ J
  have hn_pos : 0 < n (t + 1) := lacSeq_pos hM (t + 1)
  have hdenom_pos : 0 < d_denom := Nat.mul_pos hM (pow_pos hn_pos J)
  have hdenom_ne : (d_denom : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hdenom_pos.ne'
  have hdvdA₀ : M ∣ A₀ := Finset.dvd_sum fun i _ ↦ dvd_lacSeq M N i
  rcases le_or_gt J s with hJs | hsJ
  · have hdvd_s : d_denom ∣ a * ((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s) := by
      refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ?_ _) a
      change M * (n (t + 1)) ^ J ∣ (δ * n (t + 1)) ^ s * A₀ ^ (D - s); rw [mul_comm M]
      exact Nat.mul_dvd_mul ((Nat.pow_dvd_pow (n (t + 1)) hJs).trans
        (pow_dvd_pow_of_dvd (dvd_mul_left (n (t + 1)) δ) s))
        (hdvdA₀.trans (dvd_pow_self _ (by omega)))
    obtain ⟨ms, hms⟩ := div_eq_intCast_of_dvd hdenom_ne (Int.ofNat_dvd.mpr hdvd_s)
    exact ⟨ms, 0, by simpa using hms, by simp⟩
  · refine ⟨0, ((a : ℝ) * (((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s : ℕ) : ℝ)) /
        (d_denom : ℝ), by simp, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have hδs : (δ * n (t + 1)) ^ s ≤ (n (t + 1)) ^ s := by
      by_cases hmem : t + 1 ∈ α
      · simp [δ, hmem]
      · rcases eq_or_ne s 0 with rfl | hs0 <;> simp [δ, *]
    have hchoose : D.choose s ≤ 2 ^ N :=
      (Nat.choose_le_two_pow D s).trans (Nat.pow_le_pow_right (by omega) hDN)
    have hApow : A₀ ^ (D - s) ≤ (t + 2) ^ N * (n t) ^ N := by
      have hA1 : A₀ ≤ (t + 2) * n t := (filter_lt_sum_lacSeq_le hM hN α t).trans (by nlinarith)
      calc A₀ ^ (D - s) ≤ ((t + 2) * n t) ^ (D - s) := Nat.pow_le_pow_left hA1 _
        _ ≤ ((t + 2) * n t) ^ N :=
            Nat.pow_le_pow_right (Nat.mul_pos (by omega) (lacSeq_pos hM t)) (by omega)
        _ = (t + 2) ^ N * (n t) ^ N := mul_pow _ _ _
    have hprod_nat :
        2 ^ (t + 2) * ((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s) ≤ (n (t + 1)) ^ J := by
      calc 2 ^ (t + 2) * ((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s)
          ≤ 2 ^ (t + 2) * ((n (t + 1)) ^ s * ((t + 2) ^ N * (n t) ^ N) * 2 ^ N) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hδs hApow) hchoose)
        _ = (2 ^ (t + 2) * (2 * (t + 2) * n t) ^ N) * (n (t + 1)) ^ s := by
            rw [mul_pow, mul_pow]; ring
        _ ≤ n (t + 1) * (n (t + 1)) ^ s :=
            Nat.mul_le_mul_right _ (two_pow_mul_pow_le_lacSeq_succ hM t)
        _ = (n (t + 1)) ^ (s + 1) := by rw [pow_succ']
        _ ≤ (n (t + 1)) ^ J := Nat.pow_le_pow_right hn_pos hsJ
    have ha_le : (a : ℝ) ≤ (M : ℝ) := by exact_mod_cast ha.le
    have hp_le : (2 : ℝ) ^ (t + 2) *
        (((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s : ℕ) : ℝ) ≤ ((n (t + 1)) ^ J : ℝ) := by
      exact_mod_cast hprod_nat
    have hreal_bound : (2 : ℝ) ^ (t + 2) * ((a : ℝ) *
          (((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s : ℕ) : ℝ)) ≤ (d_denom : ℝ) := by
      calc (2 : ℝ) ^ (t + 2) * ((a : ℝ) *
            (((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s : ℕ) : ℝ))
          = (a : ℝ) * ((2 : ℝ) ^ (t + 2) *
              (((δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s : ℕ) : ℝ)) := by ring
        _ ≤ (M : ℝ) * ((n (t + 1)) ^ J : ℝ) := by gcongr
        _ = (d_denom : ℝ) := by simp [d_denom]
    rw [one_div_pow, div_le_div_iff₀ (by exact_mod_cast hdenom_pos) (by positivity)]; linarith

private lemma monomial_lacSeq_decomp {M N : ℕ} (hM : 0 < M) (hN : 1 ≤ N)
    {D J : ℕ} (hD1 : 1 ≤ D) (hDN : D ≤ N) (_hJ1 : 1 ≤ J) (hJN : J ≤ N)
    {a : ℕ} (ha : a < M) {α : Finset ℕ} {k : ℕ} (hk : ∀ i ∈ α, k < i) (r : ℕ) :
    ∃ (m : ℤ) (e : ℝ),
      ((a : ℝ) * ((∑ i ∈ α, lacSeq M N i : ℕ) : ℝ) ^ D) / ((M : ℝ) * (lacSeq M N r : ℝ) ^ J) =
        (m : ℝ) + (if J = D ∧ r ∈ α then (a : ℝ) / (M : ℝ) else 0) + e ∧
      |e| ≤ (if k < r then ((N + 1 : ℝ) * (1 / 2 : ℝ) ^ (r + 1)) else 0) := by
  set n := lacSeq M N; set d_denom : ℕ := M * (n r) ^ J
  have hn_pos : 0 < n r := lacSeq_pos hM r
  have hdenom_ne : (d_denom : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hM (pow_pos hn_pos J)).ne'
  have hdvd_gt : ∀ i ∈ α, r < i → d_denom ∣ n i := fun i _ hri ↦
    (Nat.mul_dvd_mul_left M (Nat.pow_dvd_pow (n r) hJN)).trans (mul_pow_dvd_lacSeq_of_lt hN hri)
  rcases le_or_gt r k with hrk | hkr
  · have hr_notMem : r ∉ α := fun hr ↦ by have := hk r hr; omega
    have hdvdS : d_denom ∣ ∑ i ∈ α, n i :=
      Finset.dvd_sum fun i hi ↦ hdvd_gt i hi (lt_of_le_of_lt hrk (hk i hi))
    have hdvd_num : (d_denom : ℤ) ∣ ((a * (∑ i ∈ α, n i) ^ D : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_right (hdvdS.trans (dvd_pow_self _ (by omega))) a
    obtain ⟨m, hm⟩ := div_eq_intCast_of_dvd hdenom_ne hdvd_num
    exact ⟨m, 0,
      by simp only [hr_notMem, and_false, ↓reduceIte, add_zero]; simpa [d_denom] using hm,
      by simp [show ¬ k < r by omega]⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t + 1 := ⟨r - 1, by omega⟩
    set δ : ℕ := if t + 1 ∈ α then 1 else 0; set A₀ : ℕ := ∑ i ∈ α.filter (· < t + 1), n i
    set B : ℕ := δ * n (t + 1) + A₀; set C : ℕ := ∑ i ∈ α.filter (t + 1 < ·), n i
    have hsplit : ∑ i ∈ α, n i = B + C := finset_sum_split_lt_eq_gt α n (t + 1)
    have hdvdC : d_denom ∣ C :=
      Finset.dvd_sum fun i hi ↦ hdvd_gt i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    have hdvd_diff : (d_denom : ℤ) ∣ (a : ℤ) * (((B + C : ℕ) : ℤ) ^ D - (B : ℤ) ^ D) :=
      dvd_mul_of_dvd_right ((Int.ofNat_dvd.mpr hdvdC).trans
        (by simpa using sub_dvd_pow_sub_pow ((B : ℤ) + (C : ℤ)) (B : ℤ) D)) _
    obtain ⟨mC, hmC⟩ := div_eq_intCast_of_dvd hdenom_ne hdvd_diff
    have hδ_pow : (δ * n (t + 1)) ^ D = δ * (n (t + 1)) ^ D := by
      rw [mul_pow]; by_cases hmem : t + 1 ∈ α <;> simp [δ, hmem, zero_pow (by omega : D ≠ 0)]
    have hbinom : B ^ D = δ * (n (t + 1)) ^ D +
        ∑ s ∈ Finset.range D, (δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s := by
      have hb := add_pow (δ * n (t + 1)) A₀ D
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
        mul_one, hδ_pow, add_comm _ (δ * (n (t + 1)) ^ D)] at hb; exact hb
    obtain ⟨m₀, e₀, htop_eq, htop_le⟩ := monomial_lacSeq_top_decomp (N := N) (J := J) hM hD1 ha t
    rw [show (if t + 1 ∈ α then (1 : ℝ) else 0) = (δ : ℝ) by
      by_cases hmem : t + 1 ∈ α <;> simp [δ, hmem]] at htop_eq
    choose ms es hms_eq hms_le using fun s : Fin D ↦
      monomial_lacSeq_low_decomp (J := J) hM hN hDN ha α t s.2
    refine ⟨mC + m₀ + ∑ s : Fin D, ms s, e₀ + ∑ s : Fin D, es s, ?_, ?_⟩
    · have hsum_low : ((a : ℝ) * ((∑ s ∈ Finset.range D,
            (δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s : ℕ) : ℝ)) / (d_denom : ℝ) =
          (∑ s : Fin D, (ms s : ℝ)) + ∑ s : Fin D, es s := by
        rw [← Finset.sum_add_distrib, Nat.cast_sum, Finset.mul_sum, Finset.sum_div,
          ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun s _ ↦ hms_eq s
      have hB_eq : ((a : ℝ) * (B : ℝ) ^ D) / (d_denom : ℝ) =
          (m₀ : ℝ) + (if J = D ∧ t + 1 ∈ α then (a : ℝ) / (M : ℝ) else 0) + e₀ +
            ((∑ s : Fin D, (ms s : ℝ)) + ∑ s : Fin D, es s) := by
        have hb' : (B : ℝ) ^ D = (δ : ℝ) * (n (t + 1) : ℝ) ^ D +
            ((∑ s ∈ Finset.range D,
              (δ * n (t + 1)) ^ s * A₀ ^ (D - s) * D.choose s : ℕ) : ℝ) := by exact_mod_cast hbinom
        rw [hb', mul_add, add_div, ← mul_assoc, show (d_denom : ℝ) = ((M * n (t + 1) ^ J : ℕ) : ℝ)
          by rfl, htop_eq, ← show (d_denom : ℝ) = ((M * n (t + 1) ^ J : ℕ) : ℝ) by rfl, hsum_low]
      have hS_eq : ((a : ℝ) * ((∑ i ∈ α, n i : ℕ) : ℝ) ^ D) / (d_denom : ℝ) =
          (mC : ℝ) + ((a : ℝ) * (B : ℝ) ^ D) / (d_denom : ℝ) := by
        rw [hsplit]
        have hdiff : ((a : ℝ) * ((B + C : ℕ) : ℝ) ^ D) / (d_denom : ℝ) -
            ((a : ℝ) * (B : ℝ) ^ D) / (d_denom : ℝ) = (mC : ℝ) := by
          rw [← sub_div, ← mul_sub]; simpa using hmC
        linarith
      rw [show (M : ℝ) * (n (t + 1) : ℝ) ^ J = (d_denom : ℝ) by simp [d_denom], hS_eq, hB_eq]
      push_cast; ring
    · simp only [hkr, ↓reduceIte]
      have hsum_abs : |∑ s : Fin D, es s| ≤ (D : ℝ) * (1 / 2 : ℝ) ^ (t + 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_sum fun s _ ↦ hms_le s).trans_eq (by simp))
      have hDN_real : (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast hDN
      calc |e₀ + ∑ s : Fin D, es s|
          ≤ (1 / 2 : ℝ) ^ (t + 2) + (D : ℝ) * (1 / 2 : ℝ) ^ (t + 2) :=
            (abs_add_le _ _).trans (add_le_add htop_le hsum_abs)
        _ ≤ (1 / 2 : ℝ) ^ (t + 2) + (N : ℝ) * (1 / 2 : ℝ) ^ (t + 2) := by gcongr
        _ = (N + 1 : ℝ) * (1 / 2 : ℝ) ^ (t + 2) := by ring

private noncomputable def basisPoly (N : ℕ) (j : Fin N) : Polynomial.zeroConstDegLe N :=
  ⟨Polynomial.monomial (j.1 + 1) 1, Polynomial.mem_zeroConstDegLe_iff.mpr
    ⟨by simp [Polynomial.eval_monomial],
      (Polynomial.natDegree_monomial_le (1 : ℤ)).trans (by omega)⟩⟩

private lemma poly_eq_sum_monomial_of_mem {N : ℕ} {p : Polynomial ℤ}
    (hp : p ∈ Polynomial.zeroConstDegLe N) :
    p = ∑ d : Fin N, Polynomial.monomial (d.1 + 1) (p.coeff (d.1 + 1)) := by
  have h :=
    (congr_arg Subtype.val ((Polynomial.zeroConstDegLeEquiv N).symm_apply_apply ⟨p, hp⟩)).symm
  rw [Polynomial.coe_zeroConstDegLeEquiv_symm] at h
  simpa only [Polynomial.zeroConstDegLeEquiv_apply] using h

private lemma eval_eq_sum_fin {N : ℕ} {p : Polynomial ℤ}
    (hp : p ∈ Polynomial.zeroConstDegLe N) (x : ℤ) :
    p.eval x = ∑ d : Fin N, p.coeff (d.1 + 1) * x ^ (d.1 + 1) := by
  conv_lhs => rw [poly_eq_sum_monomial_of_mem hp]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Polynomial.eval_monomial

private lemma subtype_eq_sum_zsmul_basisPoly {N : ℕ} {p : Polynomial ℤ}
    (hp : p ∈ Polynomial.zeroConstDegLe N) :
    (⟨p, hp⟩ : Polynomial.zeroConstDegLe N) = ∑ d : Fin N, p.coeff (d.1 + 1) • basisPoly N d := by
  apply Subtype.ext
  change p = (Polynomial.zeroConstDegLe N).subtype (∑ d : Fin N, p.coeff (d.1 + 1) • basisPoly N d)
  rw [map_sum]; conv_lhs => rw [poly_eq_sum_monomial_of_mem hp]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  change Polynomial.monomial (d.1 + 1) (p.coeff (d.1 + 1)) =
    p.coeff (d.1 + 1) • Polynomial.monomial (d.1 + 1) (1 : ℤ)
  rw [Polynomial.smul_monomial, zsmul_eq_mul, Int.cast_id, mul_one]

private lemma zmod_sum_coeff_div_eq {M N : ℕ} [NeZero M] (χ : Polynomial.zeroConstDegLe N →+ ZMod M)
    {p : Polynomial ℤ} (hp : p ∈ Polynomial.zeroConstDegLe N) :
    ∃ q : ℤ, (∑ d : Fin N, (p.coeff (d.1 + 1) : ℝ) * ((χ (basisPoly N d)).val : ℝ)) / (M : ℝ) =
      (q : ℝ) + ((χ ⟨p, hp⟩).val : ℝ) / (M : ℝ) := by
  set u : ℤ := ∑ d : Fin N, p.coeff (d.1 + 1) * ((χ (basisPoly N d)).val : ℤ)
  set v : ℤ := ((χ ⟨p, hp⟩).val : ℤ)
  have hmod : (u : ZMod M) = (v : ZMod M) := by
    dsimp only [u, v]; push_cast; simp only [ZMod.natCast_zmod_val]
    conv_rhs => rw [subtype_eq_sum_zsmul_basisPoly hp, map_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [map_zsmul, zsmul_eq_mul]
  have hdvd : (M : ℤ) ∣ (u - v) := by
    simpa [dvd_sub_comm] using (ZMod.intCast_eq_intCast_iff_dvd_sub u v M).mp hmod
  obtain ⟨q, hq⟩ := div_eq_intCast_of_dvd (Nat.cast_ne_zero.mpr (NeZero.ne M)) hdvd
  refine ⟨q, ?_⟩
  rw [show (∑ d : Fin N, (p.coeff (d.1 + 1) : ℝ) * ((χ (basisPoly N d)).val : ℝ)) = (u : ℝ) by
    dsimp only [u]; push_cast; rfl]
  have hsub' : (u : ℝ) / (M : ℝ) - (v : ℝ) / (M : ℝ) = (q : ℝ) := by rw [← sub_div]; simpa using hq
  have hsub : (u : ℝ) / (M : ℝ) - ((χ ⟨p, hp⟩).val : ℝ) / (M : ℝ) = (q : ℝ) := by
    simpa [v] using hsub'
  linarith

private lemma fourier_ofReal_unit (k : ℤ) (t : ℝ) :
    fourier k (t : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
  rw [fourier_coe_apply]; simp

private lemma exp_two_pi_I_add_int (m : ℤ) (z : ℂ) :
    Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) + z)) =
      Complex.exp (2 * Real.pi * Complex.I * z) := by
  rw [mul_add, Complex.exp_add,
    show 2 * Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, one_mul]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |θ| := by
  rw [show Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I by
    rw [Complex.exp_mul_I]; push_cast; ring]
  have htri : ‖((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I‖ ≤
      |Real.cos θ - 1| + |Real.sin θ| := (norm_add_le _ _).trans_eq (by
    rw [Complex.norm_real, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one]; rfl)
  have hcos : |Real.cos θ - 1| ≤ |θ| := by
    rw [abs_of_nonpos (by linarith [Real.cos_le_one θ]), neg_sub]
    have hhalf := Real.sin_sq_eq_half_sub (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at hhalf
    have h1 : 1 - Real.cos θ = 2 * (|Real.sin (θ / 2)| * |Real.sin (θ / 2)|) := by
      rw [← sq, sq_abs]; linarith
    have hs1 : |Real.sin (θ / 2)| ≤ 1 := Real.abs_sin_le_one (θ / 2)
    have hs2 : |Real.sin (θ / 2)| ≤ |θ| / 2 := by
      simpa [abs_div] using Real.abs_sin_le_abs (x := θ / 2)
    nlinarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg θ]
  linarith [Real.abs_sin_le_abs (x := θ)]

private lemma norm_exp_two_pi_I_ofReal_add_sub (z err : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((z + err : ℝ) : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))‖ ≤ 4 * Real.pi * |err| := by
  have hfac : Complex.exp (2 * Real.pi * Complex.I * ((z + err : ℝ) : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (z : ℂ)) =
      Complex.exp (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((2 * Real.pi * err : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [show 2 * Real.pi * Complex.I * ((z + err : ℝ) : ℂ) =
          (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I) + (((2 * Real.pi * err : ℝ) : ℂ) * Complex.I)
        by push_cast; ring,
      show 2 * Real.pi * Complex.I * (z : ℂ) = (((2 * Real.pi * z : ℝ) : ℂ) * Complex.I)
        by push_cast; ring, Complex.exp_add]; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  calc ‖Complex.exp (((2 * Real.pi * err : ℝ) : ℂ) * Complex.I) - 1‖
      ≤ 2 * |2 * Real.pi * err| := norm_exp_ofReal_mul_I_sub_one_le (2 * Real.pi * err)
    _ = 4 * Real.pi * |err| := by rw [abs_mul, abs_of_pos (by positivity)]; ring

private lemma sum_range_half_pow_succ_le_one (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  have heq : ∀ s : ℕ, ∑ j ∈ Finset.range s, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ s := by
    intro s; induction s with
    | zero => simp
    | succ s ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq m]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) m]

private lemma sum_range_ite_gt_half_pow_le (k R : ℕ) :
    ∑ r ∈ Finset.range R, (if k < r then (1 / 2 : ℝ) ^ (r + 1) else 0) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  rcases le_or_gt R (k + 1) with hRk | hkR
  · refine (le_of_eq (Finset.sum_eq_zero fun r hr ↦ ?_)).trans (by positivity)
    simp [show ¬ k < r by rw [Finset.mem_range] at hr; omega]
  · set m := R - (k + 1)
    rw [show R = (k + 1) + m by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun r hr ↦ by simp [show ¬ k < r by rw [Finset.mem_range] at hr; omega],
      zero_add]
    have hright : ∑ j ∈ Finset.range m, (if k < k + 1 + j then (1 / 2 : ℝ) ^ (k + 1 + j + 1) else 0)
        = (1 / 2 : ℝ) ^ (k + 1) * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [show k < k + 1 + j by omega, ↓reduceIte]
      rw [show k + 1 + j + 1 = (k + 1) + (j + 1) by omega, pow_add]
    rw [hright]; exact mul_le_of_le_one_right (by positivity) (sum_range_half_pow_succ_le_one m)

private noncomputable def phaseTerm {A : Type*} [AddCommGroup A] (M N : ℕ)
    (π : Polynomial.zeroConstDegLe N →+ A) (r : ℕ) (ψ : A →+ ZMod M) : ℝ :=
  ∑ j : Fin N, ((ψ (π (basisPoly N j))).val : ℝ) / ((M : ℝ) * (lacSeq M N r : ℝ) ^ (j.1 + 1))

private lemma phaseTerm_le_div_lacSeq {A : Type*} [AddCommGroup A] {M N : ℕ} [NeZero M]
    (π : Polynomial.zeroConstDegLe N →+ A) (r : ℕ) (ψ : A →+ ZMod M) :
    phaseTerm M N π r ψ ≤ (N : ℝ) / (lacSeq M N r : ℝ) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hnr_pos : 0 < lacSeq M N r := lacSeq_pos hM r
  dsimp only [phaseTerm]
  calc ∑ j : Fin N, ((ψ (π (basisPoly N j))).val : ℝ) / ((M : ℝ) * (lacSeq M N r : ℝ) ^ (j.1 + 1))
      ≤ ∑ _j : Fin N, 1 / (lacSeq M N r : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        have hval : ((ψ (π (basisPoly N j))).val : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast (ZMod.val_lt _).le
        have hp1 : (lacSeq M N r : ℝ) ≤ (lacSeq M N r : ℝ) ^ (j.1 + 1) := by
          simpa using pow_le_pow_right₀ (a := (lacSeq M N r : ℝ))
            (by exact_mod_cast hnr_pos) (show 1 ≤ j.1 + 1 by omega)
        have hnr_real : 0 < (lacSeq M N r : ℝ) := by exact_mod_cast hnr_pos
        rw [div_le_div_iff₀ (by positivity) hnr_real]
        calc ((ψ (π (basisPoly N j))).val : ℝ) * (lacSeq M N r : ℝ)
            ≤ (M : ℝ) * (lacSeq M N r : ℝ) ^ (j.1 + 1) := by gcongr
          _ = 1 * ((M : ℝ) * (lacSeq M N r : ℝ) ^ (j.1 + 1)) := by ring
    _ = (N : ℝ) / (lacSeq M N r : ℝ) := by simp [div_eq_mul_inv]

private lemma phaseTerm_nonneg_and_le {A : Type*} [AddCommGroup A] {M N : ℕ} [NeZero M]
    (π : Polynomial.zeroConstDegLe N →+ A) (r : ℕ) (ψ : A →+ ZMod M) :
    0 ≤ phaseTerm M N π r ψ ∧ phaseTerm M N π r ψ ≤ (N : ℝ) * (1 / 2 : ℝ) ^ (r + 1) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hnr_pos : 0 < (lacSeq M N r : ℝ) := by exact_mod_cast lacSeq_pos hM r
  refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, (phaseTerm_le_div_lacSeq π r ψ).trans ?_⟩
  have hpow : (2 ^ (r + 1) : ℝ) ≤ (lacSeq M N r : ℝ) := by
    exact_mod_cast two_pow_succ_le_lacSeq hM r
  rw [one_div_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ hnr_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg N)

private lemma summable_half_pow_succ : Summable (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) := by
  rw [show (fun r : ℕ ↦ (1 / 2 : ℝ) ^ (r + 1)) = fun r : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r by
    ext r; rw [pow_succ']]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma tsum_half_pow_succ_le_one : ∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1) ≤ 1 :=
  summable_half_pow_succ.tsum_le_of_sum_range_le sum_range_half_pow_succ_le_one

private lemma summable_phaseTerm {A : Type*} [AddCommGroup A] {M N : ℕ} [NeZero M]
    (π : Polynomial.zeroConstDegLe N →+ A) (f : ℕ → (A →+ ZMod M)) :
    Summable (fun r : ℕ ↦ phaseTerm M N π r (f r)) :=
  Summable.of_nonneg_of_le (fun r ↦ (phaseTerm_nonneg_and_le π r (f r)).1)
    (fun r ↦ (phaseTerm_nonneg_and_le π r (f r)).2) (summable_half_pow_succ.mul_left (N : ℝ))

private def polyCoeffL1 (N : ℕ) (p : Polynomial ℤ) : ℝ := ∑ d : Fin N, |(p.coeff (d.1 + 1) : ℝ)|

private lemma polyCoeffL1_nonneg (N : ℕ) (p : Polynomial ℤ) : 0 ≤ polyCoeffL1 N p :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma poly_phaseTerm_decomp {A : Type*} [AddCommGroup A] {M N : ℕ} [NeZero M]
    (hN : 1 ≤ N) (π : Polynomial.zeroConstDegLe N →+ A) {p : Polynomial ℤ}
    (hp : p ∈ Polynomial.zeroConstDegLe N) {α : Finset ℕ} {k : ℕ} (hkα : ∀ i ∈ α, k < i)
    (ψ : A →+ ZMod M) (r : ℕ) :
    ∃ (Lr : ℤ) (Er : ℝ),
      ((p.eval ((∑ i ∈ α, lacSeq M N i : ℕ) : ℤ) : ℤ) : ℝ) * phaseTerm M N π r ψ =
        (Lr : ℝ) + (if r ∈ α then ((ψ (π ⟨p, hp⟩)).val : ℝ) / (M : ℝ) else 0) + Er ∧
      |Er| ≤ polyCoeffL1 N p * ((N : ℝ) * (N + 1 : ℝ)) *
        (if k < r then (1 / 2 : ℝ) ^ (r + 1) else 0) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set S_nat : ℕ := ∑ i ∈ α, lacSeq M N i; set P_S : ℤ := p.eval (S_nat : ℤ); let χ := ψ.comp π
  have hd_each : ∀ d : Fin N, ∃ (md : ℤ) (ed : ℝ),
        ((S_nat : ℝ) ^ (d.1 + 1)) * phaseTerm M N π r ψ =
          (md : ℝ) + (if r ∈ α then ((χ (basisPoly N d)).val : ℝ) / (M : ℝ) else 0) + ed ∧
        |ed| ≤ ((N : ℝ) * (N + 1 : ℝ)) * (if k < r then (1 / 2 : ℝ) ^ (r + 1) else 0) := by
    intro d
    choose mj ej hmj_eq hmj_le using fun j : Fin N ↦
      monomial_lacSeq_decomp hM hN (D := d.1 + 1) (J := j.1 + 1)
        (by omega) (by omega) (by omega) (by omega) (ZMod.val_lt (χ (basisPoly N j))) hkα r
    refine ⟨∑ j : Fin N, mj j, ∑ j : Fin N, ej j, ?_, ?_⟩
    · dsimp only [phaseTerm]; rw [Finset.mul_sum]
      have hcongr : ∑ j : Fin N, (S_nat : ℝ) ^ (d.1 + 1) *
            (((ψ (π (basisPoly N j))).val : ℝ) / ((M : ℝ) * (lacSeq M N r : ℝ) ^ (j.1 + 1))) =
          ∑ j : Fin N, (((mj j : ℝ) + (if j.1 + 1 = d.1 + 1 ∧ r ∈ α then
            ((χ (basisPoly N j)).val : ℝ) / (M : ℝ) else 0)) + ej j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [show (S_nat : ℝ) ^ (d.1 + 1) * (((ψ (π (basisPoly N j))).val : ℝ) /
              ((M : ℝ) * (lacSeq M N r : ℝ) ^ (j.1 + 1))) =
            (((χ (basisPoly N j)).val : ℝ) * (S_nat : ℝ) ^ (d.1 + 1)) /
              ((M : ℝ) * (lacSeq M N r : ℝ) ^ (j.1 + 1)) by
            change _ = (((ψ (π (basisPoly N j))).val : ℝ) * _) / _; ring]
          exact hmj_eq j
      have hite_sum : ∑ j : Fin N, (if j.1 + 1 = d.1 + 1 ∧ r ∈ α then
            ((χ (basisPoly N j)).val : ℝ) / (M : ℝ) else 0) =
          if r ∈ α then ((χ (basisPoly N d)).val : ℝ) / (M : ℝ) else 0 := by
        rw [Finset.sum_eq_single d
          (fun j _ hj ↦ ite_eq_right_iff.mpr fun ⟨hjd, _⟩ ↦ False.elim (hj (Fin.ext (by omega))))
          (fun hd_abs ↦ False.elim (hd_abs (Finset.mem_univ d)))]
        simp
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, hite_sum]; push_cast; ring
    · calc |∑ j : Fin N, ej j| ≤ ∑ j : Fin N, |ej j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (if k < r then (N + 1 : ℝ) * (1 / 2 : ℝ) ^ (r + 1) else 0) :=
            Finset.sum_le_sum fun j _ ↦ hmj_le j
        _ = ((N : ℝ) * (N + 1 : ℝ)) * (if k < r then (1 / 2 : ℝ) ^ (r + 1) else 0) := by
            by_cases hkr : k < r <;> simp [hkr, mul_assoc]
  choose md ed hmd_eq hmd_le using hd_each
  obtain ⟨qp, hqp⟩ := zmod_sum_coeff_div_eq χ hp
  refine ⟨(∑ d : Fin N, p.coeff (d.1 + 1) * md d) + (if r ∈ α then qp else 0),
    ∑ d : Fin N, (p.coeff (d.1 + 1) : ℝ) * ed d, ?_, ?_⟩
  · rw [show (P_S : ℝ) = ∑ d : Fin N, (p.coeff (d.1 + 1) : ℝ) * (S_nat : ℝ) ^ (d.1 + 1) by
      dsimp only [P_S]; rw [eval_eq_sum_fin hp]; push_cast; rfl, Finset.sum_mul]
    have hstep : ∑ d : Fin N, ((p.coeff (d.1 + 1) : ℝ) * (S_nat : ℝ) ^ (d.1 + 1)) *
          phaseTerm M N π r ψ =
        ∑ d : Fin N, (((p.coeff (d.1 + 1) : ℝ) * (md d : ℝ) + (if r ∈ α then
          (p.coeff (d.1 + 1) : ℝ) * ((χ (basisPoly N d)).val : ℝ) / (M : ℝ) else 0)) +
          (p.coeff (d.1 + 1) : ℝ) * ed d) :=
      Finset.sum_congr rfl fun d _ ↦ by
        rw [mul_assoc, hmd_eq d]; by_cases hr : r ∈ α <;> simp [hr, mul_div_assoc] <;> ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_add_distrib]
    by_cases hr : r ∈ α
    · simp only [hr, ↓reduceIte]; rw [← Finset.sum_div, hqp]
      dsimp only [χ, AddMonoidHom.comp_apply]; push_cast; ring
    · simp only [hr, ↓reduceIte, Finset.sum_const_zero]; push_cast; ring
  · calc |∑ d : Fin N, (p.coeff (d.1 + 1) : ℝ) * ed d|
        ≤ ∑ d : Fin N, |(p.coeff (d.1 + 1) : ℝ)| * |ed d| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ d : Fin N, |(p.coeff (d.1 + 1) : ℝ)| *
            (((N : ℝ) * (N + 1 : ℝ)) * (if k < r then (1 / 2 : ℝ) ^ (r + 1) else 0)) :=
          Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (hmd_le d) (abs_nonneg _)
      _ = polyCoeffL1 N p * ((N : ℝ) * (N + 1 : ℝ)) *
            (if k < r then (1 / 2 : ℝ) ^ (r + 1) else 0) := by
          dsimp only [polyCoeffL1]; rw [← Finset.sum_mul]; ring

private lemma poly_phaseTerm_tail_le {A : Type*} [AddCommGroup A] {M N : ℕ} [NeZero M]
    (hN : 1 ≤ N) (π : Polynomial.zeroConstDegLe N →+ A) {p : Polynomial ℤ}
    (hp : p ∈ Polynomial.zeroConstDegLe N) {α : Finset ℕ} (hα : α.Nonempty) {k : ℕ}
    (hkα : ∀ i ∈ α, k < i) (f : ℕ → (A →+ ZMod M)) (m : ℕ) :
    |((p.eval ((∑ i ∈ α, lacSeq M N i : ℕ) : ℤ) : ℤ) : ℝ) *
        phaseTerm M N π (m + (α.max' hα + 1)) (f (m + (α.max' hα + 1)))| ≤
      polyCoeffL1 N p * (N : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  set S_nat : ℕ := ∑ i ∈ α, lacSeq M N i
  set P_S : ℤ := p.eval (S_nat : ℤ)
  set t : ℕ := m + α.max' hα
  have hkt : k < α.max' hα := hkα _ (α.max'_mem hα)
  have hS_le : S_nat ≤ (t + 2) * lacSeq M N t := by
    have hflt : α.filter (· < t + 1) = α :=
      Finset.filter_eq_self.mpr fun i hi ↦ by have := α.le_max' i hi; dsimp only [t]; omega
    calc S_nat = ∑ i ∈ α.filter (· < t + 1), lacSeq M N i := by rw [hflt]
      _ ≤ (t + 1) * lacSeq M N t := filter_lt_sum_lacSeq_le hM hN α t
      _ ≤ (t + 2) * lacSeq M N t := Nat.mul_le_mul_right _ (by omega)
  have heval_le : |(P_S : ℝ)| ≤ polyCoeffL1 N p * ((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N := by
    rw [show (P_S : ℝ) = ∑ d : Fin N, (p.coeff (d.1 + 1) : ℝ) * (S_nat : ℝ) ^ (d.1 + 1) by
      dsimp only [P_S]; rw [eval_eq_sum_fin hp]; push_cast; rfl]
    calc |∑ d : Fin N, (p.coeff (d.1 + 1) : ℝ) * (S_nat : ℝ) ^ (d.1 + 1)|
        ≤ ∑ d : Fin N, |(p.coeff (d.1 + 1) : ℝ)| * ((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S_nat : ℝ) ^ (d.1 + 1))]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hb : 1 ≤ 2 * (t + 2) * lacSeq M N t := Nat.mul_pos (by omega) (lacSeq_pos hM t)
            exact_mod_cast (Nat.pow_le_pow_left (hS_le.trans (by nlinarith)) _).trans
              (Nat.pow_le_pow_right hb (by omega)))
      _ = polyCoeffL1 N p * ((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N := by
          dsimp only [polyCoeffL1]; rw [← Finset.sum_mul]
  have hph_le : |phaseTerm M N π (t + 1) (f (t + 1))| ≤ (N : ℝ) / (lacSeq M N (t + 1) : ℝ) := by
    rw [abs_of_nonneg (phaseTerm_nonneg_and_le π (t + 1) _).1]
    exact phaseTerm_le_div_lacSeq π (t + 1) (f (t + 1))
  rw [show m + (α.max' hα + 1) = t + 1 by dsimp only [t]; omega, abs_mul]
  have hPabs_nn := polyCoeffL1_nonneg N p
  have hratio : ((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N / (lacSeq M N (t + 1) : ℝ) ≤
      (1 / 2 : ℝ) ^ (t + 2) := by
    have hpos1 : 0 < (lacSeq M N (t + 1) : ℝ) := by exact_mod_cast lacSeq_pos hM (t + 1)
    rw [one_div_pow, div_le_div_iff₀ hpos1 (by positivity)]
    have hreal : (2 : ℝ) ^ (t + 2) * ((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N ≤
        (lacSeq M N (t + 1) : ℝ) := by exact_mod_cast two_pow_mul_pow_le_lacSeq_succ (N := N) hM t
    linarith
  have hpow_le : (1 / 2 : ℝ) ^ (t + 2) ≤ (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1) := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  calc |(P_S : ℝ)| * |phaseTerm M N π (t + 1) (f (t + 1))|
      ≤ polyCoeffL1 N p * (N : ℝ) *
          (((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N / (lacSeq M N (t + 1) : ℝ)) := by
        have hm1 := mul_le_mul heval_le hph_le (abs_nonneg _) (by positivity)
        linarith [show (polyCoeffL1 N p * ((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N) *
          ((N : ℝ) / (lacSeq M N (t + 1) : ℝ)) = polyCoeffL1 N p * (N : ℝ) *
          (((2 * (t + 2) * lacSeq M N t : ℕ) : ℝ) ^ N / (lacSeq M N (t + 1) : ℝ)) by ring]
    _ ≤ polyCoeffL1 N p * (N : ℝ) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1)) :=
        mul_le_mul_of_nonneg_left (hratio.trans hpow_le) (by positivity)
    _ = polyCoeffL1 N p * (N : ℝ) * (1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (m + 1) := by ring

private lemma norm_fourier_tsum_phaseTerm_sub_prod_le {A : Type*} [AddCommGroup A] {M N : ℕ}
    [NeZero M] (hN : 1 ≤ N) (π : Polynomial.zeroConstDegLe N →+ A) {p : Polynomial ℤ}
    (hp : p ∈ Polynomial.zeroConstDegLe N) {α : Finset ℕ} (hα : α.Nonempty) {k : ℕ}
    (hkα : ∀ i ∈ α, k < i) (f : ℕ → (A →+ ZMod M)) :
    ‖fourier (p.eval ((∑ i ∈ α, lacSeq M N i : ℕ) : ℤ))
        (((∑' r : ℕ, phaseTerm M N π r (f r) : ℝ) : UnitAddCircle)) -
      ∏ r ∈ α, zmodChar M (f r (π ⟨p, hp⟩))‖ ≤
      4 * Real.pi * (polyCoeffL1 N p * ((N : ℝ) * (N + 1 : ℝ) + (N : ℝ))) *
        (1 / 2 : ℝ) ^ (k + 1) := by
  set P_S : ℤ := p.eval ((∑ i ∈ α, lacSeq M N i : ℕ) : ℤ)
  set T_sum : ℝ := ∑' r : ℕ, phaseTerm M N π r (f r)
  set B_const : ℝ := polyCoeffL1 N p * ((N : ℝ) * (N + 1 : ℝ) + (N : ℝ))
  set R : ℕ := α.max' hα + 1
  have hsubR : α ⊆ Finset.range R := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (α.le_max' i hi))
  have hsum_split : (P_S : ℝ) * T_sum =
      (∑ r ∈ Finset.range R, (P_S : ℝ) * phaseTerm M N π r (f r)) +
        ∑' m : ℕ, (P_S : ℝ) * phaseTerm M N π (m + R) (f (m + R)) := by
    have hs := (summable_phaseTerm π f).mul_left (P_S : ℝ)
    dsimp only [T_sum]; rw [← tsum_mul_left, ← hs.sum_add_tsum_nat_add R]
  choose Lr Er hLr_eq hEr_le using fun r : ℕ ↦ poly_phaseTerm_decomp hN π hp hkα (f r) r
  have htail_le := poly_phaseTerm_tail_le hN π hp hα hkα f
  set tail_err : ℝ := ∑' m : ℕ, (P_S : ℝ) * phaseTerm M N π (m + R) (f (m + R))
  set err_tot : ℝ := (∑ r ∈ Finset.range R, Er r) + tail_err
  set Z_main : ℝ := ∑ r ∈ α, ((f r (π ⟨p, hp⟩)).val : ℝ) / (M : ℝ)
  set L_tot : ℤ := ∑ r ∈ Finset.range R, Lr r
  have htotal_eq : (P_S : ℝ) * T_sum = (L_tot : ℝ) + (Z_main + err_tot) := by
    rw [hsum_split, Finset.sum_congr rfl (fun r _ ↦ hLr_eq r), Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsubR]
    dsimp only [L_tot, Z_main, err_tot]; push_cast; ring
  have herr_le : |err_tot| ≤ B_const * (1 / 2 : ℝ) ^ (k + 1) := by
    have hPabs_nn := polyCoeffL1_nonneg N p
    have hpref_abs : |∑ r ∈ Finset.range R, Er r| ≤
        polyCoeffL1 N p * ((N : ℝ) * (N + 1 : ℝ)) * (1 / 2 : ℝ) ^ (k + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ hEr_le r).trans ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_range_ite_gt_half_pow_le k R) (by positivity)
    have htail_summ : Summable (fun m : ℕ ↦ ‖(P_S : ℝ) * phaseTerm M N π (m + R) (f (m + R))‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun m ↦ by rw [Real.norm_eq_abs]; exact htail_le m)
        (summable_half_pow_succ.mul_left (polyCoeffL1 N p * (N : ℝ) * (1 / 2 : ℝ) ^ (k + 1)))
    have htail_abs : |tail_err| ≤ polyCoeffL1 N p * (N : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm htail_summ).trans
        ((htail_summ.tsum_le_tsum (fun m ↦ by rw [Real.norm_eq_abs]; exact htail_le m)
          (summable_half_pow_succ.mul_left _)).trans ?_)
      rw [tsum_mul_left]
      exact (mul_le_mul_of_nonneg_left tsum_half_pow_succ_le_one (by positivity)).trans_eq
        (mul_one _)
    exact (abs_add_le _ _).trans ((add_le_add hpref_abs htail_abs).trans_eq
      (by dsimp only [B_const]; ring))
  have hfour_eq : fourier P_S ((T_sum : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ((Z_main + err_tot : ℝ) : ℂ)) := by
    rw [fourier_ofReal_unit, show 2 * Real.pi * Complex.I * (P_S : ℂ) * (T_sum : ℂ) =
      2 * Real.pi * Complex.I * (((P_S : ℝ) * T_sum : ℝ) : ℂ) by push_cast; ring, htotal_eq]
    push_cast; exact exp_two_pi_I_add_int L_tot ((Z_main : ℂ) + (err_tot : ℂ))
  have hG_eq : (∏ r ∈ α, zmodChar M (f r (π ⟨p, hp⟩))) =
      Complex.exp (2 * Real.pi * Complex.I * (Z_main : ℂ)) := by
    dsimp only [Z_main, zmodChar]; rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun r _ ↦ by push_cast; congr 1; ring
  rw [hfour_eq, hG_eq]
  exact (norm_exp_two_pi_I_ofReal_add_sub Z_main err_tot).trans
    ((mul_le_mul_of_nonneg_left herr_le (by positivity)).trans_eq (by ring))

private theorem exists_probMeasure_ipLim_fourier_of_hom {N : ℕ} (hN : 1 ≤ N)
    (G : AddSubgroup (Polynomial.zeroConstDegLe N)) {A : Type*} [AddCommGroup A] [Finite A]
    (π : Polynomial.zeroConstDegLe N →+ A) (hker : ∀ x, π x = 0 ↔ x ∈ G) :
    ∃ σ : Measure UnitAddCircle, IsProbabilityMeasure σ ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
        ∀ (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe N),
          Combinatorics.HasIPLim
            (fun α : Finset ℕ ↦ ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂σ)
            ((G : Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩) := by
  classical
  let hA : Fintype A := Fintype.ofFinite A
  set M : ℕ := hA.card
  have hM : 0 < M := @Fintype.card_pos A hA _
  have : NeZero M := ⟨hM.ne'⟩
  have : Finite (A →+ ZMod M) :=
    Finite.of_injective (fun ψ : A →+ ZMod M ↦ (ψ : A → ZMod M)) DFunLike.coe_injective
  let hHom : Fintype (A →+ ZMod M) := Fintype.ofFinite (A →+ ZMod M)
  set K : ℕ := hHom.card
  have hK_pos : 0 < K := @Fintype.card_pos (A →+ ZMod M) hHom ⟨0⟩
  have : NeZero K := ⟨hK_pos.ne'⟩
  let eHom : Fin K ≃ (A →+ ZMod M) := (@Fintype.equivFinOfCardEq (A →+ ZMod M) hHom K rfl).symm
  have hunif_char : ∀ a : A,
      ∫ i : Fin K, zmodChar M (eHom i a) ∂unifFin K = if a = 0 then 1 else 0 := fun a ↦ by
    rw [integral_unifFin K, @Equiv.sum_comp (Fin K) (A →+ ZMod M) ℂ _ hHom _ eHom
      (fun ψ ↦ zmodChar M (ψ a)), @sum_zmodChar_addMonoidHom A _ hA _ hHom a]
    split_ifs with ha
    · exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hK_pos.ne')
    · simp
  let Φ_real : (ℕ → Fin K) → ℝ := fun ω ↦ ∑' r : ℕ, phaseTerm M N π r (eHom (ω r))
  have hΦ_meas : Measurable (fun ω : ℕ → Fin K ↦ (Φ_real ω : UnitAddCircle)) :=
    (QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples (1 : ℝ))).measurable.comp
      (measurable_of_tendsto_metrizable
        (f := fun m (ω : ℕ → Fin K) ↦ ∑ r ∈ Finset.range m, phaseTerm M N π r (eHom (ω r)))
        (fun m ↦ Finset.measurable_sum (Finset.range m) fun r _ ↦
          (Measurable.of_discrete (f := fun i : Fin K ↦ phaseTerm M N π r (eHom i))).comp
            (measurable_pi_apply r))
        (tendsto_pi_nhds.mpr fun ω ↦
          (summable_phaseTerm π (fun r ↦ eHom (ω r))).hasSum.tendsto_sum_nat))
  have : IsProbabilityMeasure (unifFin K) := isProbabilityMeasure_unifFin K
  let μΩ : Measure (ℕ → Fin K) := Measure.infinitePi (fun _ : ℕ ↦ unifFin K)
  let Φ : (ℕ → Fin K) → UnitAddCircle := fun ω ↦ (Φ_real ω : UnitAddCircle)
  let σ : Measure UnitAddCircle := μΩ.map Φ
  have hσ_prob : IsProbabilityMeasure σ :=
    { measure_univ := by rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ] }
  refine ⟨σ, hσ_prob, lacSeq M N, strictMono_lacSeq hM hN, lacSeq_pos hM, fun p hp ↦ ?_⟩
  set B_const : ℝ := polyCoeffL1 N p * ((N : ℝ) * (N + 1 : ℝ) + (N : ℝ))
  rw [Combinatorics.hasIPLim_iff_dist]; intro ε hε
  have hlim : Filter.Tendsto (fun k : ℕ ↦ 4 * Real.pi * B_const * (1 / 2 : ℝ) ^ (k + 1))
      Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).const_mul
      (4 * Real.pi * B_const)
  obtain ⟨k, hk_bound⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨k, fun α hα hkα ↦ ?_⟩
  set S_nat : ℕ := ∑ i ∈ α, lacSeq M N i
  set P_S : ℤ := p.eval (S_nat : ℤ)
  rw [show p.eval (∑ i ∈ α, (lacSeq M N i : ℤ)) = P_S by simp [S_nat, P_S]]
  let G_prod : (ℕ → Fin K) → ℂ := fun ω ↦ ∏ r ∈ α, zmodChar M (eHom (ω r) (π ⟨p, hp⟩))
  have hint_G : ∫ ω : ℕ → Fin K, G_prod ω ∂μΩ =
      (G : Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩ := by
    dsimp only [G_prod]
    rw [integral_infinitePi_prod_finset α (fun _r i ↦ zmodChar M (eHom i (π ⟨p, hp⟩)))]
    simp_rw [hunif_char (π ⟨p, hp⟩), hker ⟨p, hp⟩]
    by_cases hmem : (⟨p, hp⟩ : Polynomial.zeroConstDegLe N) ∈ G
    · rw [Set.indicator_of_mem hmem, Pi.one_apply]; simp [hmem]
    · rw [Set.indicator_of_notMem hmem]
      obtain ⟨i₀, hi₀⟩ := hα; exact Finset.prod_eq_zero hi₀ (by simp [hmem])
  have hf_int : Integrable (fun ω : ℕ → Fin K ↦ fourier P_S (Φ ω)) μΩ :=
    Integrable.of_bound ((fourier P_S).continuous.measurable.comp hΦ_meas).aestronglyMeasurable
      1 (ae_of_all _ fun ω ↦ by rw [fourier_apply, Circle.norm_coe])
  have hG_int : Integrable G_prod μΩ :=
    Integrable.of_bound (Finset.measurable_prod α fun r _ ↦
      (Measurable.of_discrete (f := fun i : Fin K ↦ zmodChar M (eHom i (π ⟨p, hp⟩)))).comp
        (measurable_pi_apply r)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      dsimp only [G_prod]; rw [norm_prod]
      exact le_of_eq (Finset.prod_eq_one fun _ _ ↦ norm_zmodChar M _))
  rw [dist_eq_norm, integral_map hΦ_meas.aemeasurable (fourier P_S).continuous.aestronglyMeasurable,
    ← hint_G, ← integral_sub hf_int hG_int]
  refine lt_of_le_of_lt ?_ (hk_bound k le_rfl)
  calc ‖∫ ω : ℕ → Fin K, (fourier P_S (Φ ω) - G_prod ω) ∂μΩ‖
      ≤ ∫ ω : ℕ → Fin K, ‖fourier P_S (Φ ω) - G_prod ω‖ ∂μΩ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : ℕ → Fin K, (4 * Real.pi * B_const * (1 / 2 : ℝ) ^ (k + 1)) ∂μΩ :=
        integral_mono (hf_int.sub hG_int).norm (integrable_const _) fun ω ↦
          norm_fourier_tsum_phaseTerm_sub_prod_le hN π hp hα hkα (fun r ↦ eHom (ω r))
    _ = 4 * Real.pi * B_const * (1 / 2 : ℝ) ^ (k + 1) := by simp

/-- **Forward spectral $\mathrm{IP}$-limit realization for finite-index polynomial subgroups**
(V. Bergelson, S. Kasjan, and M. Lemańczyk, *Studia Mathematica* **237** (2017), no. 1, 65–102,
Corollary E, forward implication): for any degree bound `N : ℕ` and any finite-index additive
subgroup `G : AddSubgroup (Polynomial.zeroConstDegLe N)`, there exist a Borel probability measure
`σ : Measure UnitAddCircle` and a strictly increasing sequence `n : ℕ → ℕ` of positive integers
such that for every `p ∈ Polynomial.zeroConstDegLe N`, the $\mathrm{IP}$-limit of the
Fourier--Stieltjes integral `∫ x, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂σ` equals the
indicator value `((G : Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩)` (`1` on `G` and
`0` outside `G`). -/
theorem exists_probMeasure_ipLim_fourier_of_finiteIndex (N : ℕ)
    (G : AddSubgroup (Polynomial.zeroConstDegLe N)) [G.FiniteIndex] :
    ∃ σ : Measure UnitAddCircle, IsProbabilityMeasure σ ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
        ∀ (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe N),
          Combinatorics.HasIPLim
            (fun α : Finset ℕ ↦
              ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂σ)
            ((G : Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · refine ⟨Measure.dirac 0, inferInstance, fun k ↦ k + 1,
      fun a b hab ↦ Nat.add_lt_add_right hab 1, Nat.succ_pos, fun p hp ↦ ?_⟩
    have hx0 : (⟨p, hp⟩ : Polynomial.zeroConstDegLe 0) = 0 :=
      (Polynomial.zeroConstDegLeEquiv 0).injective (Subsingleton.elim _ _)
    rw [hx0, Set.indicator_of_mem G.zero_mem, Pi.one_apply, Combinatorics.hasIPLim_iff]
    have hconst : (fun α : Finset ℕ ↦
        ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, ((k + 1 : ℕ) : ℤ))) x ∂Measure.dirac 0) =
        fun _ ↦ (1 : ℂ) := by ext α; rw [integral_dirac, fourier_eval_zero]
    rw [hconst]; exact tendsto_const_nhds
  · exact exists_probMeasure_ipLim_fourier_of_hom (by omega) G
      (QuotientAddGroup.mk' G) fun x ↦ QuotientAddGroup.eq_zero_iff x

end ForwardDirection

section ConverseDirection

private lemma integrable_fourier_prob (σ : Measure UnitAddCircle) [IsProbabilityMeasure σ]
    (m : ℤ) : Integrable (fun x : UnitAddCircle ↦ fourier m x) σ :=
  Integrable.of_bound (fourier m).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [fourier_apply, Circle.norm_coe])

private lemma integral_norm_fourier_sub_one_le {σ : Measure UnitAddCircle}
    [IsProbabilityMeasure σ] {m : ℤ}
    (hm : ‖(∫ x : UnitAddCircle, fourier m x ∂σ) - 1‖ < 1 / 50) :
    ∫ x : UnitAddCircle, ‖fourier m x - 1‖ ∂σ ≤ 1 / 5 := by
  have hpt : ∀ x : UnitAddCircle,
      ‖fourier m x - 1‖ ≤ (1 / 10 : ℝ) + 5 * (1 - (fourier m x).re) := fun x ↦ by
    have hsq1 : (fourier m x).re * (fourier m x).re + (fourier m x).im * (fourier m x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, fourier_apply, Circle.norm_coe,
        one_pow]
    have hsq2 : ‖fourier m x - 1‖ ^ 2 = 2 * (1 - (fourier m x).re) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]; nlinarith
    nlinarith [sq_nonneg (‖fourier m x - 1‖ - 1 / 5)]
  have hf := integrable_fourier_prob σ m
  have hf_re : Integrable (fun x : UnitAddCircle ↦ (fourier m x).re) σ :=
    Complex.reCLM.integrable_comp hf
  have hg5 : Integrable (fun x : UnitAddCircle ↦ 5 * (1 - (fourier m x).re)) σ :=
    ((integrable_const (1 : ℝ)).sub hf_re).const_mul 5
  have h1 : ∫ x : UnitAddCircle, ‖fourier m x - 1‖ ∂σ ≤
      ∫ x : UnitAddCircle, ((1 / 10 : ℝ) + 5 * (1 - (fourier m x).re)) ∂σ :=
    integral_mono (hf.sub (integrable_const 1)).norm ((integrable_const _).add hg5) hpt
  have h2 : ∫ x : UnitAddCircle, ((1 / 10 : ℝ) + 5 * (1 - (fourier m x).re)) ∂σ =
      (1 / 10 : ℝ) + 5 * (1 - (∫ x : UnitAddCircle, fourier m x ∂σ).re) := by
    have hre : ∫ x : UnitAddCircle, (fourier m x).re ∂σ =
        (∫ x : UnitAddCircle, fourier m x ∂σ).re := Complex.reCLM.integral_comp_comm hf
    rw [integral_add (integrable_const _) hg5, integral_const_mul,
      integral_sub (integrable_const _) hf_re, hre]; simp
  have habs := Complex.abs_re_le_norm ((∫ x : UnitAddCircle, fourier m x ∂σ) - 1)
  simp only [Complex.sub_re, Complex.one_re] at habs
  linarith [le_abs_self (1 - (∫ x : UnitAddCircle, fourier m x ∂σ).re),
    abs_sub_comm ((∫ x : UnitAddCircle, fourier m x ∂σ).re) 1]

private lemma norm_integral_fourier_sub_sub_le {σ : Measure UnitAddCircle}
    [IsProbabilityMeasure σ] {a b c : ℤ}
    (ha : ‖(∫ x : UnitAddCircle, fourier a x ∂σ) - 1‖ < 1 / 50)
    (hb : ‖(∫ x : UnitAddCircle, fourier b x ∂σ) - 1‖ < 1 / 50)
    (hc : ‖(∫ x : UnitAddCircle, fourier c x ∂σ) - 1‖ < 1 / 50) :
    ‖(∫ x : UnitAddCircle, fourier (a - b - c) x ∂σ) - 1‖ ≤ 3 / 5 := by
  have hpt : ∀ x : UnitAddCircle, ‖fourier (a - b - c) x - 1‖ ≤
      ‖fourier a x - 1‖ + ‖fourier b x - 1‖ + ‖fourier c x - 1‖ := fun x ↦ by
    have hprod : fourier (a - b - c) x * fourier b x * fourier c x = fourier a x := by
      rw [← fourier_add, ← fourier_add, show a - b - c + b + c = a by omega]
    have hid : (fourier (a - b - c) x - 1) * (fourier b x * fourier c x) =
        ((fourier a x - 1) - (fourier b x - 1) * fourier c x) - (fourier c x - 1) := by
      rw [← hprod]; ring
    have hnb : ‖fourier b x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    have hnc : ‖fourier c x‖ = 1 := by rw [fourier_apply, Circle.norm_coe]
    have hnorm := congr_arg norm hid
    rw [norm_mul, norm_mul, hnb, hnc, mul_one, mul_one] at hnorm
    have h1 := norm_sub_le ((fourier a x - 1) - (fourier b x - 1) * fourier c x) (fourier c x - 1)
    have h2 := norm_sub_le (fourier a x - 1) ((fourier b x - 1) * fourier c x)
    rw [norm_mul, hnc, mul_one] at h2; linarith
  have hna : Integrable (fun x ↦ ‖fourier a x - 1‖) σ :=
    ((integrable_fourier_prob σ a).sub (integrable_const 1)).norm
  have hnb : Integrable (fun x ↦ ‖fourier b x - 1‖) σ :=
    ((integrable_fourier_prob σ b).sub (integrable_const 1)).norm
  have hnc : Integrable (fun x ↦ ‖fourier c x - 1‖) σ :=
    ((integrable_fourier_prob σ c).sub (integrable_const 1)).norm
  have hnab : Integrable (fun x ↦ ‖fourier a x - 1‖ + ‖fourier b x - 1‖) σ := hna.add hnb
  have hid := (integrable_fourier_prob σ (a - b - c)).sub (integrable_const 1)
  rw [show (∫ x : UnitAddCircle, fourier (a - b - c) x ∂σ) - 1 =
      ∫ x : UnitAddCircle, (fourier (a - b - c) x - 1) ∂σ by
    rw [integral_sub (integrable_fourier_prob σ _) (integrable_const 1)]; simp]
  calc ‖∫ x : UnitAddCircle, (fourier (a - b - c) x - 1) ∂σ‖
      ≤ ∫ x : UnitAddCircle, ‖fourier (a - b - c) x - 1‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : UnitAddCircle, (‖fourier a x - 1‖ + ‖fourier b x - 1‖ + ‖fourier c x - 1‖) ∂σ :=
        integral_mono hid.norm (hnab.add hnc) hpt
    _ = (∫ x, ‖fourier a x - 1‖ ∂σ) + (∫ x, ‖fourier b x - 1‖ ∂σ) + ∫ x, ‖fourier c x - 1‖ ∂σ := by
        rw [integral_add hnab hnc, integral_add hna hnb]
    _ ≤ 1 / 5 + 1 / 5 + 1 / 5 := add_le_add (add_le_add (integral_norm_fourier_sub_one_le ha)
        (integral_norm_fourier_sub_one_le hb)) (integral_norm_fourier_sub_one_le hc)
    _ = 3 / 5 := by norm_num

private noncomputable def shiftDiff (q : Polynomial ℤ) (m : ℤ) : Polynomial ℤ :=
  q.comp (Polynomial.X + Polynomial.C m) - q - Polynomial.C (q.eval m)

private lemma eval_shiftDiff (q : Polynomial ℤ) (m z : ℤ) :
    (shiftDiff q m).eval z = q.eval (z + m) - q.eval z - q.eval m := by
  simp [shiftDiff, Polynomial.eval_comp]

private lemma coeff_X_add_C_pow (m : ℤ) (i k : ℕ) :
    ((Polynomial.X + Polynomial.C m) ^ i).coeff k =
      if k ≤ i then m ^ (i - k) * (i.choose k : ℤ) else 0 := by
  rw [add_pow, Polynomial.coeff_finset_sum]
  have hterm : ∀ s : ℕ,
      (Polynomial.X ^ s * Polynomial.C m ^ (i - s) * (i.choose s : Polynomial ℤ)).coeff k =
        if s = k then m ^ (i - s) * (i.choose s : ℤ) else 0 := fun s ↦ by
    rw [← Polynomial.C_pow, show (i.choose s : Polynomial ℤ) = Polynomial.C (i.choose s : ℤ)
      by simp, mul_assoc, ← Polynomial.C_mul, mul_comm (Polynomial.X ^ s),
      Polynomial.coeff_C_mul_X_pow]
    by_cases hsk : k = s <;> simp [hsk, eq_comm]
  simp_rw [hterm]; split_ifs with hki
  · rw [Finset.sum_eq_single k (fun s _ hsk ↦ by simp [hsk])
      (fun hmem ↦ False.elim (hmem (Finset.mem_range.mpr (by omega))))]; simp
  · exact Finset.sum_eq_zero fun s hs ↦ by simp [show s ≠ k by rw [Finset.mem_range] at hs; omega]

private lemma comp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (g : Polynomial ℤ) : (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.add_comp, ih, Finset.sum_insert ha]

private lemma natDegree_shiftDiff {q : Polynomial ℤ} {d : ℕ} (hd : q.natDegree = d)
    (hd2 : 2 ≤ d) {m : ℤ} (hm : 0 < m) : (shiftDiff q m).natDegree = d - 1 := by
  obtain ⟨e, rfl⟩ : ∃ e : ℕ, d = e + 2 := ⟨d - 2, by omega⟩
  have hcoeff_pos : ∀ k : ℕ, 1 ≤ k → (shiftDiff q m).coeff k =
      (∑ i ∈ Finset.range (e + 3),
        q.coeff i * (if k ≤ i then m ^ (i - k) * (i.choose k : ℤ) else 0)) - q.coeff k := by
    intro k hk
    have hq_sum : q.comp (Polynomial.X + Polynomial.C m) = ∑ i ∈ Finset.range (e + 3),
        Polynomial.C (q.coeff i) * (Polynomial.X + Polynomial.C m) ^ i := by
      conv_lhs => rw [q.as_sum_range, hd]
      rw [comp_finset_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    dsimp only [shiftDiff]
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero (by omega),
      sub_zero, hq_sum, Polynomial.coeff_finset_sum]
    exact congr_arg (· - q.coeff k)
      (Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow])
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
  · rw [hcoeff_pos k (by omega)]
    rcases eq_or_lt_of_le (show e + 2 ≤ k by omega) with rfl | hlt
    · rw [show e + 3 = (e + 2) + 1 from rfl, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        simp [show ¬ e + 2 ≤ i by rw [Finset.mem_range] at hi; omega]]; simp
    · rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [show ¬ k ≤ i by rw [Finset.mem_range] at hi; omega],
        Polynomial.coeff_eq_zero_of_natDegree_lt (hd ▸ hlt), sub_zero]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    change (shiftDiff q m).coeff (e + 1) ≠ 0
    rw [hcoeff_pos (e + 1) (by omega), show e + 3 = (e + 1) + 1 + 1 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
        simp [show ¬ e + 1 ≤ i by rw [Finset.mem_range] at hi; omega]]
    have hle1 : e + 1 ≤ (e + 1) + 1 := Nat.le_succ (e + 1)
    simp only [zero_add, le_rfl, hle1, ↓reduceIte, Nat.sub_self, pow_zero, Nat.choose_self,
      Nat.cast_one, mul_one, Nat.choose_succ_self_right]
    rw [show e + 2 - (e + 1) = 1 by omega, pow_one,
      show q.coeff (e + 1) + q.coeff (e + 2) * (m * (((e + 1) + 1 : ℕ) : ℤ)) -
        q.coeff (e + 1) = q.coeff (e + 2) * (m * ((e + 2 : ℕ) : ℤ)) by push_cast; ring]
    have hq_ne : q ≠ 0 := by rintro rfl; simp at hd
    have hlead : q.coeff (e + 2) ≠ 0 := by
      rw [← hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    exact mul_ne_zero hlead (mul_ne_zero hm.ne' (by positivity))

private lemma exists_deg_pred_mem_of_ipLim {N : ℕ} {G : AddSubgroup (Polynomial.zeroConstDegLe N)}
    {σ : Measure UnitAddCircle} [IsProbabilityMeasure σ] {n : ℕ → ℕ} (hn_pos : ∀ k : ℕ, 0 < n k)
    (hip : ∀ (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe N),
      Combinatorics.HasIPLim
        (fun α : Finset ℕ ↦ ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂σ)
        ((G : Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩))
    {q : Polynomial ℤ} (hq : q ∈ Polynomial.zeroConstDegLe N)
    (hqG : (⟨q, hq⟩ : Polynomial.zeroConstDegLe N) ∈ G) {d : ℕ} (hd : q.natDegree = d)
    (hd2 : 2 ≤ d) :
    ∃ (r : Polynomial ℤ) (hr : r ∈ Polynomial.zeroConstDegLe N),
      (⟨r, hr⟩ : Polynomial.zeroConstDegLe N) ∈ G ∧ r.natDegree = d - 1 := by
  have hq_lim := hip q hq
  rw [Set.indicator_of_mem hqG, Pi.one_apply, Combinatorics.hasIPLim_iff_dist] at hq_lim
  obtain ⟨k₁, hk₁⟩ := hq_lim (1 / 50) (by positivity)
  set m : ℤ := (n (k₁ + 1) : ℤ); set r : Polynomial ℤ := shiftDiff q m
  have hr_deg : r.natDegree = d - 1 := natDegree_shiftDiff hd hd2 (Nat.cast_pos.mpr (hn_pos _))
  have hr_mem : r ∈ Polynomial.zeroConstDegLe N := Polynomial.mem_zeroConstDegLe_iff.mpr
    ⟨by rw [eval_shiftDiff, zero_add, hq.1, sub_zero, sub_self],
      hr_deg.le.trans ((Nat.sub_le d 1).trans (hd ▸ hq.2))⟩
  refine ⟨r, hr_mem, ?_, hr_deg⟩
  by_contra hr_notG
  have hr_lim := hip r hr_mem
  rw [Set.indicator_of_notMem hr_notG, Combinatorics.hasIPLim_iff_dist] at hr_lim
  obtain ⟨k₀, hk₀⟩ := hr_lim (1 / 5) (by positivity)
  set k₂ : ℕ := max (k₁ + 1) k₀ + 1
  have hk₁_lt : k₁ + 1 < k₂ := by omega
  have ha := hk₁ {k₁ + 1, k₂} ⟨k₁ + 1, by simp⟩ fun i hi ↦ by
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · omega
    · rw [Finset.mem_singleton.mp hi']; omega
  have hb := hk₁ {k₂} ⟨k₂, by simp⟩ fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; omega
  have hc := hk₁ {k₁ + 1} ⟨k₁ + 1, by simp⟩ fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; omega
  rw [dist_eq_norm, Finset.sum_pair hk₁_lt.ne, add_comm (n (k₁ + 1) : ℤ)] at ha
  rw [dist_eq_norm, Finset.sum_singleton] at hb hc
  have h35 := norm_integral_fourier_sub_sub_le ha hb hc
  rw [← eval_shiftDiff q m (n k₂ : ℤ)] at h35
  have h15 := hk₀ {k₂} ⟨k₂, by simp⟩ fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; omega
  rw [dist_zero_right, Finset.sum_singleton] at h15
  set I_r : ℂ := ∫ x : UnitAddCircle, fourier (r.eval (n k₂ : ℤ)) x ∂σ
  have h1 : (1 : ℝ) = ‖I_r - (I_r - 1)‖ := by rw [sub_sub_cancel, norm_one]
  linarith [norm_sub_le I_r (I_r - 1)]

private lemma finiteIndex_of_all_deg_mem {N : ℕ} (G : AddSubgroup (Polynomial.zeroConstDegLe N))
    (hall : ∀ d : ℕ, 1 ≤ d → d ≤ N →
      ∃ (q : Polynomial ℤ) (hq : q ∈ Polynomial.zeroConstDegLe N),
        (⟨q, hq⟩ : Polynomial.zeroConstDegLe N) ∈ G ∧ q.natDegree = d) :
    G.FiniteIndex := by
  have htri : ∀ t : ℕ, t ≤ N →
      ∃ K : ℕ, 0 < K ∧ ∀ j : Fin N, j.1 < t → (K : ℤ) • basisPoly N j ∈ G := by
    intro t; induction t with
    | zero => intro _; exact ⟨1, Nat.one_pos, fun j hj ↦ by omega⟩
    | succ t ih =>
      intro htN
      obtain ⟨K₀, hK₀, hmem₀⟩ := ih (by omega)
      obtain ⟨q, hq, hqG, hq_deg⟩ := hall (t + 1) (by omega) htN
      set c : ℤ := q.coeff (t + 1)
      have hq_ne : q ≠ 0 := by rintro rfl; simp at hq_deg
      have hc_ne : c ≠ 0 := by
        dsimp only [c]; rw [← hq_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      let jt : Fin N := ⟨t, htN⟩
      have hdecomp : (⟨q, hq⟩ : Polynomial.zeroConstDegLe N) = c • basisPoly N jt +
          ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t),
            q.coeff (j.1 + 1) • basisPoly N j := by
        have hsplit : (Finset.univ : Finset (Fin N)) =
            insert jt (Finset.univ.filter (fun j : Fin N ↦ j.1 ≠ t)) := by
          ext j; by_cases hj : j = jt
          · subst hj; simp
          · simp [hj, show j.1 ≠ t from fun h ↦ hj (Fin.ext h)]
        conv_lhs => rw [subtype_eq_sum_zsmul_basisPoly hq, hsplit, Finset.sum_insert (by simp [jt])]
        congr 1
        refine (Finset.sum_subset
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.ne⟩)
          fun j hj hnot ↦ ?_).symm
        have hj1 : j.1 ≠ t := (Finset.mem_filter.mp hj).2
        have hj2 : ¬ j.1 < t := fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
      have hKc_mem : ((K₀ : ℤ) * c) • basisPoly N jt ∈ G := by
        have hsum_G : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t),
            ((K₀ : ℤ) * q.coeff (j.1 + 1)) • basisPoly N j ∈ G :=
          sum_mem fun j hj ↦ by
            rw [mul_comm, mul_smul]; exact G.zsmul_mem (hmem₀ j (Finset.mem_filter.mp hj).2) _
        have heq : ((K₀ : ℤ) * c) • basisPoly N jt =
            (K₀ : ℤ) • (⟨q, hq⟩ : Polynomial.zeroConstDegLe N) -
              ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t),
                ((K₀ : ℤ) * q.coeff (j.1 + 1)) • basisPoly N j := by
          rw [hdecomp, smul_add, Finset.smul_sum, mul_smul]; simp_rw [← mul_smul]
          exact (add_sub_cancel_right _ _).symm
        rw [heq]; exact G.sub_mem (G.zsmul_mem hqG _) hsum_G
      refine ⟨K₀ * c.natAbs, Nat.mul_pos hK₀ (Int.natAbs_pos.mpr hc_ne), fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq_j
      · rw [Nat.cast_mul, mul_comm, mul_smul]; exact G.zsmul_mem (hmem₀ j hlt) _
      · rw [show j = jt from Fin.ext heq_j, Nat.cast_mul]
        rcases Int.natAbs_eq c with hc_eq | hc_eq
        · rw [← hc_eq]; exact hKc_mem
        · rw [show ((K₀ : ℤ) * (c.natAbs : ℤ)) = -((K₀ : ℤ) * c) by
            rw [show (c.natAbs : ℤ) = -c by omega]; ring, neg_smul]
          exact G.neg_mem hKc_mem
  obtain ⟨K, hK, hbasisG⟩ := htri N le_rfl
  have : NeZero K := ⟨hK.ne'⟩
  let φ : Polynomial.zeroConstDegLe N →+ (Fin N → ZMod K) :=
    { toFun := fun x j ↦ ((Polynomial.zeroConstDegLeEquiv N x j : ℤ) : ZMod K)
      map_zero' := by ext j; simp
      map_add' := fun x y ↦ by ext j; simp }
  refine AddSubgroup.finiteIndex_of_le (H := φ.ker) fun ⟨p, hp⟩ hx ↦ ?_
  rw [AddMonoidHom.mem_ker] at hx
  choose m hm using fun j : Fin N ↦ by
    have hxj : ((p.coeff (j.1 + 1) : ℤ) : ZMod K) = 0 := by
      simpa [φ, Polynomial.zeroConstDegLeEquiv_apply] using congr_fun hx j
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (p.coeff (j.1 + 1)) K).mp hxj
  rw [subtype_eq_sum_zsmul_basisPoly hp]
  exact sum_mem fun j _ ↦ by rw [hm j, mul_comm, mul_smul]; exact G.zsmul_mem (hbasisG j j.2) (m j)

/-- **Spectral polynomial $\mathrm{IP}$-limit characterization of finite-index subgroups**
(V. Bergelson, S. Kasjan, and M. Lemańczyk, *Studia Mathematica* **237** (2017), no. 1, 65–102,
Corollary E): if an additive subgroup `G` of `Polynomial.zeroConstDegLe N` contains at least one
polynomial of exact degree `N`, then `G.FiniteIndex` holds if and only if there exist a Borel
probability measure `σ` on `UnitAddCircle` and a strictly increasing sequence `n : ℕ → ℕ` of
positive integers whose Fourier--Stieltjes $\mathrm{IP}$-limit along `p.eval (∑ k ∈ α, (n k : ℤ))`
equals `((G : Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩)` for every
`p ∈ Polynomial.zeroConstDegLe N`. -/
theorem finiteIndex_iff_exists_probMeasure_ipLim_fourier (N : ℕ)
    (G : AddSubgroup (Polynomial.zeroConstDegLe N))
    (hdeg : ∃ (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe N),
      (⟨p, hp⟩ : Polynomial.zeroConstDegLe N) ∈ G ∧ p.natDegree = N) :
    G.FiniteIndex ↔
      ∃ σ : Measure UnitAddCircle, IsProbabilityMeasure σ ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          ∀ (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe N),
            Combinatorics.HasIPLim
              (fun α : Finset ℕ ↦
                ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂σ)
              ((G : Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩) := by
  refine ⟨fun _ ↦ exists_probMeasure_ipLim_fourier_of_finiteIndex N G, ?_⟩
  rintro ⟨σ, _, n, _, hn_pos, hip⟩
  rcases eq_or_ne N 0 with rfl | hN0
  · have : Finite (Polynomial.zeroConstDegLe 0) :=
      Finite.of_equiv (Fin 0 → ℤ) (Polynomial.zeroConstDegLeEquiv 0).symm.toEquiv
    infer_instance
  · have hdesc : ∀ m : ℕ, m ≤ N - 1 →
        ∃ (q : Polynomial ℤ) (hq : q ∈ Polynomial.zeroConstDegLe N),
          (⟨q, hq⟩ : Polynomial.zeroConstDegLe N) ∈ G ∧ q.natDegree = N - m := by
      intro m; induction m with
      | zero => intro _; simpa using hdeg
      | succ m ih =>
        intro hm; obtain ⟨q, hq, hqG, hq_deg⟩ := ih (by omega)
        obtain ⟨r, hr, hrG, hr_deg⟩ :=
          exists_deg_pred_mem_of_ipLim hn_pos hip hq hqG hq_deg (by omega)
        exact ⟨r, hr, hrG, by omega⟩
    refine finiteIndex_of_all_deg_mem G fun d hd1 hdN ↦ ?_
    obtain ⟨q, hq, hqG, hq_deg⟩ := hdesc (N - d) (by omega)
    exact ⟨q, hq, hqG, by omega⟩

end ConverseDirection

/-! ### 4. Base case and sharpness of the maximal-degree hypothesis -/

section Sharpness

/-- **Base case (`G = ⊤`)**: for every degree bound `N`, sequence `n : ℕ → ℕ`, and polynomial
`p ∈ Polynomial.zeroConstDegLe N`, the Dirac probability measure at `0 : UnitAddCircle` has
constant Fourier--Stieltjes integral `1`, realizing the indicator of the full subgroup `⊤`. -/
theorem hasIPLim_fourier_dirac_zero (N : ℕ) (n : ℕ → ℕ)
    (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe N) :
    Combinatorics.HasIPLim
      (fun α : Finset ℕ ↦
        ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂Measure.dirac 0)
      (((⊤ : AddSubgroup (Polynomial.zeroConstDegLe N)) :
        Set (Polynomial.zeroConstDegLe N)).indicator 1 ⟨p, hp⟩) := by
  rw [Set.indicator_of_mem (AddSubgroup.mem_top _), Pi.one_apply, Combinatorics.hasIPLim_iff]
  have hconst : (fun α : Finset ℕ ↦
      ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂Measure.dirac 0) =
      fun _ ↦ (1 : ℂ) := by ext α; rw [integral_dirac, fourier_eval_zero]
  rw [hconst]; exact tendsto_const_nhds

/-- **Haar realization of the trivial subgroup at `N = 1`**: normalized Haar probability measure
`AddCircle.haarAddCircle` on `UnitAddCircle` along `n k = k + 1` has Fourier--Stieltjes
$\mathrm{IP}$-limit equal to the indicator of `⊥ : AddSubgroup (Polynomial.zeroConstDegLe 1)`. -/
theorem hasIPLim_fourier_haarAddCircle_bot_one
    (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe 1) :
    Combinatorics.HasIPLim
      (fun α : Finset ℕ ↦ ∫ x : UnitAddCircle,
        fourier (p.eval (∑ k ∈ α, ((k + 1 : ℕ) : ℤ))) x ∂AddCircle.haarAddCircle)
      (((⊥ : AddSubgroup (Polynomial.zeroConstDegLe 1)) :
        Set (Polynomial.zeroConstDegLe 1)).indicator 1 ⟨p, hp⟩) := by
  by_cases hmem : (⟨p, hp⟩ : Polynomial.zeroConstDegLe 1) ∈
      (⊥ : AddSubgroup (Polynomial.zeroConstDegLe 1))
  · rw [Set.indicator_of_mem hmem, Pi.one_apply]
    obtain rfl : p = 0 := congr_arg Subtype.val (AddSubgroup.mem_bot.mp hmem)
    have hconst : (fun α : Finset ℕ ↦ ∫ x : UnitAddCircle,
        fourier ((0 : Polynomial ℤ).eval (∑ k ∈ α, ((k + 1 : ℕ) : ℤ))) x
          ∂AddCircle.haarAddCircle) = fun _ ↦ (1 : ℂ) := by ext α; simp
    rw [Combinatorics.hasIPLim_iff, hconst]; exact tendsto_const_nhds
  · rw [Set.indicator_of_notMem hmem]
    have hc_ne : p.coeff 1 ≠ 0 := fun hc0 ↦ hmem (AddSubgroup.mem_bot.mpr (Subtype.ext (by
      change p = 0; rw [poly_eq_sum_monomial_of_mem hp, Fin.sum_univ_one]; simp [hc0])))
    refine (Combinatorics.hasIPLim_iff.mpr tendsto_const_nhds).congr_nonempty fun α hα ↦
      (?_ : _ = (0 : ℂ)).symm
    have hsum_pos : 0 < ∑ k ∈ α, (k + 1) := Finset.sum_pos (fun k _ ↦ Nat.succ_pos k) hα
    set m : ℤ := p.eval (∑ k ∈ α, ((k + 1 : ℕ) : ℤ))
    have hm_ne : m ≠ 0 := by
      dsimp only [m]; rw [eval_eq_sum_fin hp, Fin.sum_univ_one]
      simp only [Fin.val_zero, zero_add, pow_one]
      exact mul_ne_zero hc_ne (by exact_mod_cast hsum_pos.ne')
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hm_ne zero_lt_one)

/-- The trivial subgroup `⊥` does not have finite index in `Polynomial.zeroConstDegLe 1`. -/
theorem not_finiteIndex_bot_zeroConstDegLe_one :
    ¬ (⊥ : AddSubgroup (Polynomial.zeroConstDegLe 1)).FiniteIndex := by
  rw [AddSubgroup.finiteIndex_bot_iff]; intro hfin
  have hinj : Function.Injective
      (fun z : ℤ ↦ (Polynomial.zeroConstDegLeEquiv 1).symm (fun _ ↦ z)) := fun _ _ hab ↦
    congr_fun ((Polynomial.zeroConstDegLeEquiv 1).symm.injective hab) 0
  have : Finite ℤ := Finite.of_injective _ hinj
  exact not_finite ℤ

/-- **Sharpness of the maximal-degree hypothesis**: at `N = 1`, there exists an infinite-index
additive subgroup `G` of `Polynomial.zeroConstDegLe 1` (`G = ⊥`, containing no polynomial of degree
`1`) whose indicator is realized as the Fourier--Stieltjes $\mathrm{IP}$-limit of a Borel
probability measure on `UnitAddCircle` along a strictly increasing sequence of positive integers. -/
theorem exists_probMeasure_ipLim_fourier_not_finiteIndex :
    ∃ G : AddSubgroup (Polynomial.zeroConstDegLe 1), ¬ G.FiniteIndex ∧
      ∃ σ : Measure UnitAddCircle, IsProbabilityMeasure σ ∧
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          ∀ (p : Polynomial ℤ) (hp : p ∈ Polynomial.zeroConstDegLe 1),
            Combinatorics.HasIPLim
              (fun α : Finset ℕ ↦
                ∫ x : UnitAddCircle, fourier (p.eval (∑ k ∈ α, (n k : ℤ))) x ∂σ)
              ((G : Set (Polynomial.zeroConstDegLe 1)).indicator 1 ⟨p, hp⟩) :=
  ⟨⊥, not_finiteIndex_bot_zeroConstDegLe_one, AddCircle.haarAddCircle, inferInstance,
    fun k ↦ k + 1, fun _ _ hab ↦ Nat.add_lt_add_right hab 1, Nat.succ_pos,
    hasIPLim_fourier_haarAddCircle_bot_one⟩

end Sharpness

end MeasureTheory
