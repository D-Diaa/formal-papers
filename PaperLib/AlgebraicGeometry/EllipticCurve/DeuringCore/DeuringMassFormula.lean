module

public import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.IsogenyGramDeterminant
public import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.SupersingularCurveMass
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular

import PaperLib.AlgebraicGeometry.EllipticCurve.DeuringCore.HomModuleRank
import PaperLib.AlgebraicGeometry.SupersingularK3Unirationality.HasseInvariant
import PaperLib.Analysis.Matrix.UnitarySVD
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre

/-!
# Deuring's Supersingular Isogeny Connectedness Theorem and Mass Equality

This module establishes, under standard Lean axioms, the Eichler–Deuring mass equality,
Deuring's supersingular isogeny connectedness theorem, and an explicit characteristic-`11`
witness.

## Main results

1. `PaperLib.WeierstrassCurve.sum_inv_natCard_autGroup_isogenous_eq`: the Eichler–Deuring mass
   equality `∑ j ∈ E₀.isogenousSupersingularJSet hE₀, |Aut(E_j)|⁻¹ = (p - 1) / 24` in `ℚ` for
   any supersingular elliptic curve `E₀` over an algebraically closed field of prime
   characteristic `p ≥ 5`.
2. `PaperLib.WeierstrassCurve.deuring_supersingular_isogenous_core`: Deuring's connectedness
   theorem that any two supersingular elliptic curves `E, F` over an algebraically closed field
   of prime characteristic `p` are isogenous.
3. `PaperLib.WeierstrassCurve.sum_inv_natCard_autGroup_supersingular_eq`: the Eichler–Deuring mass
   formula summed over the full set `S` of all supersingular `j`-invariants (`p ≥ 5`).

## References

- M. Deuring, *Die Typen der Multiplikatorenringe elliptischer Funktionenkörper*,
  Abh. Math. Sem. Hansischen Univ. **14** (1941), 197–272.
- M. Eichler, *Über die Idealklassenzahl total definiter Quaternionenalgebren*,
  Math. Z. **43** (1938), 102–109.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed.,
  Graduate Texts in Mathematics, vol. 106, Springer, 2009.
-/

public section

open _root_.WeierstrassCurve

namespace PaperLib.WeierstrassCurve

open PaperLib.WeierstrassCurve TauCeti
open TauCeti.Isogeny (Hom)
open Filter MeasureTheory
open scoped ENNReal Matrix Pointwise Topology

universe u

noncomputable section

/-! ### Section 1: Elementary divisor-sum lower bound and `ζ(2)` asymptotic -/

private def sigmaSumNonDiv (p R : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n), ∑ d ∈ n.divisors, (d : ℝ)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma two_mul_sum_Icc (n : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
        Finset.sum_insert (by simp), mul_add, ih]
      ring

private lemma sum_Icc_filter_dvd_eq (p M : ℕ) (hp : 0 < p) :
    ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ p ∣ d), d = p * ∑ j ∈ Finset.Icc 1 (M / p), j := by
  rw [Finset.mul_sum]
  refine (Finset.sum_bij (fun j _ ↦ p * j) ?_ ?_ ?_ ?_).symm
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos hp hj.1,
      (mul_comm p j).trans_le ((Nat.le_div_iff_mul_le hp).mp hj.2)⟩, dvd_mul_right p j⟩
  · intro j₁ _ j₂ _ h
    exact Nat.mul_left_cancel hp h
  · intro d hd
    rw [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd.2 with ⟨j, rfl⟩
    refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra h0
      have hj0 : j = 0 := by omega
      subst hj0
      omega
    · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa [mul_comm] using hd.1.2)
  · intro _ _
    rfl

private lemma sum_Icc_filter_not_dvd_ge {p : ℕ} (hp : p.Prime) (M : ℕ) :
    ((p : ℝ) - 1) / (2 * (p : ℝ)) * (M : ℝ) ^ 2 ≤
      ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ ¬ p ∣ d), (d : ℝ) := by
  set T : ℕ := ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ ¬ p ∣ d), d
  set q : ℕ := M / p
  have hpart : (∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ p ∣ d), d) + T =
      ∑ d ∈ Finset.Icc 1 M, d :=
    Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 M) (fun d ↦ p ∣ d) id
  rw [sum_Icc_filter_dvd_eq p M hp.pos] at hpart
  have h2T : 2 * (T : ℤ) = (M : ℤ) * ((M : ℤ) + 1) - (p : ℤ) * (q : ℤ) * ((q : ℤ) + 1) := by
    have hM := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_Icc M)
    have hq := congrArg (Nat.cast (R := ℤ)) (two_mul_sum_Icc q)
    have hp_int := congrArg (Nat.cast (R := ℤ)) hpart
    rw [show M / p = q from rfl] at hp_int
    push_cast at hM hq hp_int
    linear_combination 2 * hp_int + hM - (p : ℤ) * hq
  have hdiff : 2 * (p : ℤ) * (T : ℤ) - ((p : ℤ) - 1) * (M : ℤ) ^ 2 =
      ((M : ℤ) - (p : ℤ) * (q : ℤ)) * ((M : ℤ) + (p : ℤ) * (q : ℤ) + (p : ℤ)) := by
    calc 2 * (p : ℤ) * (T : ℤ) - ((p : ℤ) - 1) * (M : ℤ) ^ 2
        = (p : ℤ) * (2 * (T : ℤ)) - ((p : ℤ) - 1) * (M : ℤ) ^ 2 := by ring
      _ = (p : ℤ) * ((M : ℤ) * ((M : ℤ) + 1) - (p : ℤ) * (q : ℤ) * ((q : ℤ) + 1)) -
            ((p : ℤ) - 1) * (M : ℤ) ^ 2 := by rw [h2T]
      _ = ((M : ℤ) - (p : ℤ) * (q : ℤ)) * ((M : ℤ) + (p : ℤ) * (q : ℤ) + (p : ℤ)) := by ring
  have hqp : (p : ℤ) * (q : ℤ) ≤ (M : ℤ) := by exact_mod_cast Nat.mul_div_le M p
  have hnonneg : 0 ≤ ((M : ℤ) - (p : ℤ) * (q : ℤ)) * ((M : ℤ) + (p : ℤ) * (q : ℤ) + (p : ℤ)) :=
    mul_nonneg (by linarith) (by positivity)
  have hineqZ : ((p : ℤ) - 1) * (M : ℤ) ^ 2 ≤ 2 * (p : ℤ) * (T : ℤ) := by linarith
  have hineqR : ((p : ℝ) - 1) * (M : ℝ) ^ 2 ≤ 2 * (p : ℝ) * (T : ℝ) := by
    exact_mod_cast hineqZ
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_pos : (0 : ℝ) < 2 * (p : ℝ) := by positivity
  have hT_eq : (T : ℝ) = ∑ d ∈ (Finset.Icc 1 M).filter (fun d ↦ ¬ p ∣ d), (d : ℝ) := by
    push_cast [T]
    rfl
  rw [← hT_eq, div_mul_eq_mul_div, div_le_iff₀ hp_pos]
  linarith

private lemma sigmaSumNonDiv_eq (p R : ℕ) (hp : p.Prime) :
    sigmaSumNonDiv p R =
      ∑ k ∈ (Finset.Icc 1 R).filter (fun k ↦ ¬ p ∣ k),
        ∑ d ∈ (Finset.Icc 1 (R / k)).filter (fun d ↦ ¬ p ∣ d), (d : ℝ) := by
  unfold sigmaSumNonDiv
  rw [← Finset.sum_sigma _ _ (fun x : Σ _ : ℕ, ℕ ↦ (x.2 : ℝ)),
    ← Finset.sum_sigma _ _ (fun x : Σ _ : ℕ, ℕ ↦ (x.2 : ℝ))]
  refine Finset.sum_bij' (fun ⟨n, d⟩ _ ↦ ⟨n / d, d⟩) (fun ⟨k, d⟩ _ ↦ ⟨k * d, d⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hnd
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hnd
    dsimp only at hnd
    rcases hnd with ⟨⟨⟨hn1, hnR⟩, hnp⟩, ⟨⟨k, hk⟩, hn0⟩⟩
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun hd0 ↦ by simp [hd0] at hk; omega
    have hk_eq : n / d = k := by rw [hk, mul_comm, Nat.mul_div_cancel _ hd1]
    have hk1 : 1 ≤ n / d := by
      rw [hk_eq]
      exact Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hk; omega
    have hkR : n / d ≤ R := (Nat.div_le_self n d).trans hnR
    have hkp : ¬ p ∣ n / d := fun hpk ↦ hnp (dvd_trans hpk ⟨d, hk_eq ▸ hk.trans (mul_comm d k)⟩)
    have hdp : ¬ p ∣ d := fun hpd ↦ hnp (dvd_trans hpd ⟨k, hk⟩)
    have hdR : d ≤ R / (n / d) := (Nat.le_div_iff_mul_le hk1).mpr (by
      rw [hk_eq]; exact hk.symm.le.trans hnR)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkR⟩, hkp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdR⟩, hdp⟩⟩
  · rintro ⟨k, d⟩ hkd
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_Icc] at hkd
    dsimp only at hkd
    rcases hkd with ⟨⟨⟨hk1, _⟩, hkp⟩, ⟨⟨hd1, hdR⟩, hdp⟩⟩
    have hkd1 : 1 ≤ k * d := Nat.mul_pos hk1 hd1
    have hkdR : k * d ≤ R := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hk1).mp hdR
    have hkdp : ¬ p ∣ k * d := fun h ↦ (hp.dvd_mul.mp h).elim hkp hdp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkd1, hkdR⟩, hkdp⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_left d k, Nat.ne_of_gt hkd1⟩⟩
  · rintro ⟨n, d⟩ hnd
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hnd
    dsimp only at hnd
    exact Sigma.ext (Nat.div_mul_cancel hnd.2.1) (heq_of_eq rfl)
  · rintro ⟨k, d⟩ hkd
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_Icc] at hkd
    dsimp only at hkd
    exact Sigma.ext (Nat.mul_div_cancel _ hkd.2.1.1) (heq_of_eq rfl)
  · intro _ _
    rfl

private lemma tendsto_natDiv_div_self (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun R : ℕ ↦ ((R / k : ℕ) : ℝ) / (R : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlow : Tendsto (fun R : ℕ ↦ 1 / (k : ℝ) - 1 / (R : ℝ)) atTop (𝓝 (1 / (k : ℝ))) := by
    simpa [one_div] using
      (tendsto_const_nhds (x := (1 : ℝ) / k)).sub (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR_pos : (0 : ℝ) < R := by positivity
    have hlt : (R : ℝ) - k < ((R / k : ℕ) : ℝ) * k := by
      have hnat : R < (R / k) * k + k := by
        have h1 := Nat.div_add_mod R k
        have h2 := Nat.mod_lt R hk
        rw [Nat.mul_comm (R / k) k]
        omega
      have hcast : (R : ℝ) < ((R / k : ℕ) : ℝ) * k + k := by exact_mod_cast hnat
      linarith
    have hsub : 1 / (k : ℝ) - 1 / (R : ℝ) = ((R : ℝ) - k) / (k * R) := by
      field_simp [hk_pos.ne', hR_pos.ne']
    rw [hsub, div_le_div_iff₀ (mul_pos hk_pos hR_pos) hR_pos]
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with R hR
    have hR_pos : (0 : ℝ) < R := by positivity
    have hle : ((R / k : ℕ) : ℝ) * k ≤ R := by exact_mod_cast Nat.div_mul_le_self R k
    rw [div_le_div_iff₀ hR_pos hk_pos, one_mul]
    exact hle

private lemma tendsto_sum_Icc_inv_sq :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := hasSum_zeta_two.tendsto_sum_nat
  have heq : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2) =
      fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (k : ℝ) ^ 2 := by
    ext N
    have hzero : (0 : ℝ) = (1 : ℝ) / ((0 : ℕ) : ℝ) ^ 2 := by simp
    rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by ext k; simp; omega,
      Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), ← hzero, zero_add]
  rw [heq]
  exact h.comp (tendsto_add_atTop_nat 1)

private lemma tendsto_sum_Icc_filter_not_dvd_inv_sq {p : ℕ} (hp : p.Prime) :
    Tendsto (fun K : ℕ ↦ ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k), (1 : ℝ) / (k : ℝ) ^ 2)
      atTop (𝓝 ((1 - 1 / (p : ℝ) ^ 2) * (Real.pi ^ 2 / 6))) := by
  have hsplit : ∀ K : ℕ,
      ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k), (1 : ℝ) / (k : ℝ) ^ 2 =
        (∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (k : ℝ) ^ 2) -
          (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 1 (K / p), (1 : ℝ) / (j : ℝ) ^ 2 := fun K ↦ by
    have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun k ↦ p ∣ k)
      (fun k ↦ (1 : ℝ) / (k : ℝ) ^ 2)
    have hdvd : ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ p ∣ k), (1 : ℝ) / (k : ℝ) ^ 2 =
        (1 / (p : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 1 (K / p), (1 : ℝ) / (j : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun j _ ↦ p * j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hp.pos hj.1,
          (mul_comm p j).trans_le ((Nat.le_div_iff_mul_le hp.pos).mp hj.2)⟩,
          dvd_mul_right p j⟩
      · intro j₁ _ j₂ _ h
        exact Nat.mul_left_cancel hp.pos h
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        rcases hk.2 with ⟨j, rfl⟩
        refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_ne_zero fun hj0 ↦ by subst hj0; simp at hk
        · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hk.1.2)
      · intro j _
        push_cast
        ring
    linarith
  simp_rw [hsplit]
  have hdiv : Tendsto (fun K : ℕ ↦ K / p) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * p, fun K hK ↦ (Nat.le_div_iff_mul_le hp.pos).mpr hK⟩
  have hlim := tendsto_sum_Icc_inv_sq.sub
    ((tendsto_const_nhds (x := 1 / (p : ℝ) ^ 2)).mul (tendsto_sum_Icc_inv_sq.comp hdiv))
  rwa [show Real.pi ^ 2 / 6 - 1 / (p : ℝ) ^ 2 * (Real.pi ^ 2 / 6) =
    (1 - 1 / (p : ℝ) ^ 2) * (Real.pi ^ 2 / 6) by ring] at hlim

private lemma sigmaSumNonDiv_ge_trunc {p : ℕ} (hp : p.Prime) (K R : ℕ) (hKR : K ≤ R) :
    ((p : ℝ) - 1) / (2 * (p : ℝ)) *
        (∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k),
          (((R / k : ℕ) : ℝ) / (R : ℝ)) ^ 2) * (R : ℝ) ^ 2 ≤
      sigmaSumNonDiv p R := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · have hK0 : K = 0 := by omega
    subst hK0
    simp [sigmaSumNonDiv]
  have hR_ne : (R : ℝ) ≠ 0 := by positivity
  rw [sigmaSumNonDiv_eq p R hp]
  have hsub : (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k) ⊆
      (Finset.Icc 1 R).filter (fun k ↦ ¬ p ∣ k) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    exact ⟨⟨hk.1.1, hk.1.2.trans hKR⟩, hk.2⟩
  calc ((p : ℝ) - 1) / (2 * (p : ℝ)) *
          (∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k),
            (((R / k : ℕ) : ℝ) / (R : ℝ)) ^ 2) * (R : ℝ) ^ 2
      = ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k),
          ((p : ℝ) - 1) / (2 * (p : ℝ)) * ((R / k : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        field_simp [hR_ne]
    _ ≤ ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k),
          ∑ d ∈ (Finset.Icc 1 (R / k)).filter (fun d ↦ ¬ p ∣ d), (d : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ sum_Icc_filter_not_dvd_ge hp (R / k)
    _ ≤ ∑ k ∈ (Finset.Icc 1 R).filter (fun k ↦ ¬ p ∣ k),
          ∑ d ∈ (Finset.Icc 1 (R / k)).filter (fun d ↦ ¬ p ∣ d), (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ by positivity

/-! ### Section 2: Lattice packing upper bound on `Hom(E₀, E₁)` -/

private lemma card_hom_le_of_isogenous {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ}
    [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω} [E₀.IsElliptic] [E₁.IsElliptic]
    (hE₀ : E₀.IsSupersingular p) (ψ₀ : Isogeny E₀.toAffine E₁.toAffine) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R →
      ((∑ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n),
          Nat.card { φ : Hom E₀.toAffine E₁.toAffine // φ.degree = n } : ℕ) : ℝ) / (R : ℝ) ^ 2 ≤
        (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
          (1 + (C / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4 := by
  classical
  let M := Hom E₀.toAffine E₁.toAffine
  let ΦM := relFrobPrecompRange E₀ E₁
  let N := ΦM.toIntSubmodule
  obtain ⟨_, _, _, hrank⟩ := hom_free_finrank_eq_four_of_isogenous_of_isSupersingular hE₀ ψ₀
  let b : Module.Basis (Fin 4) ℤ M := (Module.finBasis ℤ M).reindex (finCongr hrank)
  have _ := Module.Finite.of_basis b
  have _ := Module.Free.of_basis b
  have hrankN : Module.finrank ℤ N = Module.finrank ℤ M := le_antisymm (Submodule.finrank_le N)
    (LinearMap.finrank_le_finrank_of_injective
      (f := ⟨⟨fun x ↦ ⟨(p : ℤ) • x, by
        change (p : ℤ) • x ∈ ΦM
        exact (mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ _).mpr (by
          rw [Hom.degree_zsmul, Int.natAbs_natCast, sq, mul_assoc]
          exact dvd_mul_right _ _)⟩,
        fun _ _ ↦ Subtype.ext (smul_add _ _ _)⟩,
        fun _ _ ↦ Subtype.ext (smul_comm _ _ _)⟩)
      fun _ _ h ↦ smul_right_injective M
        (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        (by simpa using Subtype.ext_iff.mp h))
  let bN : Module.Basis (Fin 4) ℤ N := Submodule.smithNormalFormBotBasis b hrankN
  let G_R : Matrix (Fin 4) (Fin 4) ℝ := (homGramMatrix b).map (Int.castRingHom ℝ)
  have hG_pos : G_R.PosDef := homGramMatrix_posDef b
  let R_chol : Matrix (Fin 4) (Fin 4) ℝ := hG_pos.choleskyUpper
  have hR_gram : R_cholᵀ * R_chol = G_R := hG_pos.transpose_choleskyUpper_mul_self
  have hR_unit : IsUnit R_chol := hG_pos.isUnit_choleskyUpper
  let A_int : Matrix (Fin 4) (Fin 4) ℤ := b.toMatrix ((↑) ∘ bN)
  let A_R : Matrix (Fin 4) (Fin 4) ℝ := A_int.map (Int.castRingHom ℝ)
  have hdet_G : G_R.det = (p : ℝ) ^ 2 := by
    have h1 := det_homGramMatrix_of_isogenous hE₀ ψ₀ b
    have h2 : G_R.det = ((homGramMatrix b).det : ℝ) := by
      dsimp only [G_R]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h2, h1]
    push_cast
    rfl
  have hdet_R : |R_chol.det| = (p : ℝ) := by
    have hsq : R_chol.det ^ 2 = (p : ℝ) ^ 2 := by
      calc R_chol.det ^ 2 = R_cholᵀ.det * R_chol.det := by rw [Matrix.det_transpose, sq]
        _ = (R_cholᵀ * R_chol).det := (Matrix.det_mul _ _).symm
        _ = G_R.det := by rw [hR_gram]
        _ = (p : ℝ) ^ 2 := hdet_G
    rw [← sq_abs] at hsq
    exact (sq_eq_sq₀ (abs_nonneg _) (Nat.cast_nonneg p)).mp hsq
  have hcard_quot : Nat.card (M ⧸ ΦM) = p ^ 2 :=
    natCard_hom_quotient_relFrobPrecompRange hE₀ ψ₀
  have hcard_N : Nat.card (M ⧸ N) = p ^ 2 := by
    have heq : N.toAddSubgroup = ΦM := AddSubgroup.toIntSubmodule_toAddSubgroup ΦM
    rw [← hcard_quot]
    exact Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq heq).toEquiv
  have hdet_A_nat : A_int.det.natAbs = p ^ 2 := by
    have h1 := Submodule.natAbs_det_basis_change b N bN
    rw [Module.Basis.det_apply] at h1
    exact h1.trans hcard_N
  have hdet_A : |A_R.det| = (p : ℝ) ^ 2 := by
    have h2 : A_R.det = (A_int.det : ℝ) := by
      dsimp only [A_R]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rw [h2, ← Int.cast_abs, Int.abs_eq_natAbs, hdet_A_nat]
    push_cast
    rfl
  have hA_unit : IsUnit A_R := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr (by
      intro h0
      have : |A_R.det| = 0 := by simp [h0]
      rw [hdet_A] at this
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      exact hp0 (by simpa using sq_eq_zero_iff.mp this))
  let B_mat : Matrix (Fin 4) (Fin 4) ℝ := R_chol * A_R
  have hB_unit : IsUnit B_mat := hR_unit.mul hA_unit
  have hdet_B : |B_mat.det| = (p : ℝ) ^ 3 := by
    dsimp only [B_mat]
    rw [Matrix.det_mul, abs_mul, hdet_R, hdet_A]
    ring
  let eLp : (Fin 4 → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  let ι : M →+ EuclideanSpace ℝ (Fin 4) :=
    { toFun := fun φ ↦ eLp (R_chol *ᵥ fun i ↦ (b.repr φ i : ℝ))
      map_zero' := by
        have hz : (fun i : Fin 4 ↦ (b.repr (0 : M) i : ℝ)) = 0 := by ext i; simp
        change eLp (R_chol *ᵥ fun i ↦ (b.repr (0 : M) i : ℝ)) = 0
        rw [hz, Matrix.mulVec_zero, map_zero]
      map_add' := fun φ₁ φ₂ ↦ by
        have ha : (fun i : Fin 4 ↦ (b.repr (φ₁ + φ₂) i : ℝ)) =
            (fun i ↦ (b.repr φ₁ i : ℝ)) + (fun i ↦ (b.repr φ₂ i : ℝ)) := by
          ext i; simp [map_add]
        change eLp (R_chol *ᵥ fun i ↦ (b.repr (φ₁ + φ₂) i : ℝ)) =
          eLp (R_chol *ᵥ fun i ↦ (b.repr φ₁ i : ℝ)) +
            eLp (R_chol *ᵥ fun i ↦ (b.repr φ₂ i : ℝ))
        rw [ha, Matrix.mulVec_add, map_add] }
  have hι_norm : ∀ φ : M, ‖ι φ‖ ^ 2 = 2 * (φ.degree : ℝ) := fun φ ↦ by
    let x : Fin 4 → ℤ := fun i ↦ b.repr φ i
    let xR : Fin 4 → ℝ := fun i ↦ (x i : ℝ)
    have hnorm : ‖ι φ‖ ^ 2 = (R_chol *ᵥ xR) ⬝ᵥ (R_chol *ᵥ xR) := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [ι, eLp, xR, x, sq]
    have hdot : (R_chol *ᵥ xR) ⬝ᵥ (R_chol *ᵥ xR) = xR ⬝ᵥ (G_R *ᵥ xR) := by
      calc (R_chol *ᵥ xR) ⬝ᵥ (R_chol *ᵥ xR)
          = (xR ᵥ* R_cholᵀ) ⬝ᵥ (R_chol *ᵥ xR) := by rw [Matrix.vecMul_transpose]
        _ = xR ⬝ᵥ (R_cholᵀ *ᵥ (R_chol *ᵥ xR)) := (Matrix.dotProduct_mulVec xR R_cholᵀ _).symm
        _ = xR ⬝ᵥ ((R_cholᵀ * R_chol) *ᵥ xR) := by rw [Matrix.mulVec_mulVec]
        _ = xR ⬝ᵥ (G_R *ᵥ xR) := by rw [hR_gram]
    have hq := congrArg (Int.cast (R := ℝ)) (homGramMatrix_quadraticForm_eq_two_mul_degree b x)
    have hφ_eq : b.repr.symm (Finsupp.equivFunOnFinite.symm x) = φ := by
      apply b.repr.injective
      ext i
      simp [x]
    rw [hφ_eq] at hq
    push_cast at hq
    rw [hnorm, hdot, ← hq]
    simp only [dotProduct, Matrix.mulVec, G_R, Matrix.map_apply, Int.coe_castRingHom,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [xR]; ring
  have hι_inj : Function.Injective ι := fun φ₁ φ₂ h ↦ by
    have h0 : ‖ι (φ₁ - φ₂)‖ ^ 2 = 0 := by rw [map_sub, h, sub_self, norm_zero, sq, mul_zero]
    rw [hι_norm] at h0
    have hdeg0 : (φ₁ - φ₂).degree = 0 := by
      have : ((φ₁ - φ₂).degree : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp this
    exact sub_eq_zero.mp ((Hom.degree_eq_zero_iff (φ₁ - φ₂)).mp hdeg0)
  have hB_inv_det : B_mat.det ≠ 0 := by
    intro h0
    have : |B_mat.det| = 0 := by simp [h0]
    rw [hdet_B] at this
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    exact hp0 (eq_zero_of_pow_eq_zero this)
  let B_equiv : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    Matrix.toLin'OfInv (Matrix.nonsing_inv_mul B_mat (isUnit_iff_ne_zero.mpr hB_inv_det))
      (Matrix.mul_nonsing_inv B_mat (isUnit_iff_ne_zero.mpr hB_inv_det))
  let β₀ : Module.Basis (Fin 4) ℝ (Fin 4 → ℝ) := (Pi.basisFun ℝ (Fin 4)).map B_equiv
  let β' : Module.Basis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) := β₀.map eLp
  have hβ₀_apply : ∀ i : Fin 4, β₀ i = B_mat *ᵥ Pi.single i (1 : ℝ) := fun i ↦ by
    ext k
    simp [β₀, B_equiv, Matrix.toLin'OfInv_apply, Matrix.toLin'_apply]
  have hβ'_apply : ∀ i : Fin 4, β' i = ι (bN i : M) := fun i ↦ by
    simp only [β', Module.Basis.map_apply, hβ₀_apply]
    dsimp only [ι, B_mat]
    rw [← Matrix.mulVec_mulVec]
    have hcol : A_R *ᵥ Pi.single i (1 : ℝ) = fun j ↦ (b.repr (bN i : M) j : ℝ) := by
      ext j
      simp [A_R, A_int, Matrix.mulVec_single, Module.Basis.toMatrix_apply]
    rw [hcol]
    rfl
  have hι_span : ∀ ψ ∈ ΦM, ι ψ ∈ Submodule.span ℤ (Set.range β') := fun ψ hψ ↦ by
    let ψN : N := ⟨ψ, hψ⟩
    have hsum : ψ = ∑ i : Fin 4, bN.repr ψN i • (bN i : M) := by
      conv_lhs => rw [show ψ = (ψN : M) from rfl, ← bN.sum_repr ψN, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [SetLike.val_smul]
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_zsmul, ← hβ'_apply i]
    exact Submodule.smul_mem _ (bN.repr ψN i) (Submodule.subset_span (Set.mem_range_self i))
  let D : Set (EuclideanSpace ℝ (Fin 4)) := ZSpan.fundamentalDomain β'
  have hD_meas : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet β'
  have hD_bdd : Bornology.IsBounded D := ZSpan.fundamentalDomain_isBounded β'
  obtain ⟨C, hC_nonneg, hC_le⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D, ‖x‖ ≤ C := by
    rcases D.eq_empty_or_nonempty with hEmp | ⟨x₀, hx₀⟩
    · exact ⟨0, le_rfl, fun x hx ↦ by simp [hEmp] at hx⟩
    · obtain ⟨C₀, hC₀⟩ := Metric.isBounded_iff.mp hD_bdd
      refine ⟨max (C₀ + ‖x₀‖) 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have h1 : ‖x‖ ≤ dist x x₀ + ‖x₀‖ := by
        simpa [dist_eq_norm] using norm_add_le (x - x₀) x₀
      exact le_trans (h1.trans (add_le_add (hC₀ hx hx₀) le_rfl)) (le_max_left _ _)
  have hD_vol : volume D = ENNReal.ofReal ((p : ℝ) ^ 3) := by
    have hD_pre : D = (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm ⁻¹'
        (ZSpan.fundamentalDomain β₀) := by
      ext x
      simp only [D, Set.mem_preimage, ZSpan.mem_fundamentalDomain, β', Module.Basis.map_repr,
        LinearEquiv.trans_apply, eLp]
      rfl
    rw [hD_pre, MeasureTheory.MeasurePreserving.measure_preimage
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 4))
      (ZSpan.fundamentalDomain_measurableSet β₀).nullMeasurableSet, ZSpan.volume_fundamentalDomain]
    have hmat : Matrix.of β₀ = B_matᵀ := by
      ext i j
      simp [Matrix.of_apply, hβ₀_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmat, Matrix.det_transpose, hdet_B]
  refine ⟨C, hC_nonneg, fun R hR ↦ ?_⟩
  let R_inv : Matrix (Fin 4) (Fin 4) ℝ := R_chol⁻¹
  have hR_inv_det : R_chol.det ≠ 0 := by
    intro h0
    have : |R_chol.det| = 0 := by simp [h0]
    rw [hdet_R] at this
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) this
  have hR_inv_mul : R_inv * R_chol = 1 :=
    Matrix.nonsing_inv_mul R_chol (isUnit_iff_ne_zero.mpr hR_inv_det)
  let K_bnd : ℝ := ∑ i : Fin 4, ∑ j : Fin 4, |R_inv i j|
  let K_int : ℕ := Nat.ceil (K_bnd * Real.sqrt (2 * (R : ℝ)))
  let Box : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(K_int : ℤ)) (K_int : ℤ)
  let All_R : Finset M :=
    (Box.image fun x ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm x)).filter
      fun φ ↦ 1 ≤ φ.degree ∧ φ.degree ≤ R ∧ ¬ p ∣ φ.degree
  have hmem_All_R : ∀ φ : M, 1 ≤ φ.degree → φ.degree ≤ R → ¬ p ∣ φ.degree → φ ∈ All_R := by
    intro φ h1 hRdeg hp_ndvd
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨fun i ↦ b.repr φ i, ?_, b.repr.injective (by ext i; simp)⟩, h1, hRdeg, hp_ndvd⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hrepr_eq : (b.repr φ i : ℝ) = ∑ j : Fin 4, R_inv i j * (ι φ) j := by
      have hv : (fun k ↦ (b.repr φ k : ℝ)) = R_inv *ᵥ (R_chol *ᵥ fun k ↦ (b.repr φ k : ℝ)) := by
        rw [Matrix.mulVec_mulVec, hR_inv_mul, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct, ι, eLp] using congrFun hv i
    have habs : |(b.repr φ i : ℝ)| ≤ K_bnd * Real.sqrt (2 * (R : ℝ)) := by
      rw [hrepr_eq]
      have h1 : |∑ j : Fin 4, R_inv i j * (ι φ) j| ≤
          ∑ j : Fin 4, |R_inv i j| * |(ι φ) j| := by
        calc |∑ j : Fin 4, R_inv i j * (ι φ) j|
            ≤ ∑ j : Fin 4, |R_inv i j * (ι φ) j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin 4, |R_inv i j| * |(ι φ) j| := by simp [abs_mul]
      have hι_le : ‖ι φ‖ ≤ Real.sqrt (2 * (R : ℝ)) := by
        rw [← Real.sqrt_sq (norm_nonneg (ι φ)), hι_norm φ]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left 2 hRdeg)
      have hcoord : ∀ j : Fin 4, |(ι φ) j| ≤ Real.sqrt (2 * (R : ℝ)) := fun j ↦ by
        have hsq : |(ι φ) j| ^ 2 ≤ ‖ι φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(ι φ) k‖) (Finset.mem_univ j)
        exact (abs_le_of_sq_le_sq'
          (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hι_le 2)) (Real.sqrt_nonneg _)).2
      calc |∑ j : Fin 4, R_inv i j * (ι φ) j|
          ≤ ∑ j : Fin 4, |R_inv i j| * |(ι φ) j| := h1
        _ ≤ ∑ j : Fin 4, |R_inv i j| * Real.sqrt (2 * (R : ℝ)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)
        _ = (∑ j : Fin 4, |R_inv i j|) * Real.sqrt (2 * (R : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ K_bnd * Real.sqrt (2 * (R : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact Finset.single_le_sum (f := fun k ↦ ∑ j : Fin 4, |R_inv k j|)
              (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hleK : |(b.repr φ i : ℝ)| ≤ (K_int : ℝ) := habs.trans (Nat.le_ceil _)
    have hleZ : |b.repr φ i| ≤ (K_int : ℤ) := by exact_mod_cast hleK
    exact abs_le.mp hleZ
  have hsum_card : (∑ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n),
      Nat.card { φ : M // φ.degree = n }) = All_R.card := by
    have hfin_eq : ∀ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n),
        Nat.card { φ : M // φ.degree = n } = (All_R.filter fun φ ↦ φ.degree = n).card := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      let e : { φ : M // φ.degree = n } ≃ { φ : M // φ ∈ All_R.filter fun φ ↦ φ.degree = n } :=
        { toFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, Finset.mem_filter.mpr
            ⟨hmem_All_R φ (hφ ▸ hn.1.1) (hφ ▸ hn.1.2) (hφ ▸ hn.2), hφ⟩⟩
          invFun := fun ⟨φ, hφ⟩ ↦ ⟨φ, (Finset.mem_filter.mp hφ).2⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [Finset.sum_congr rfl hfin_eq, ← Finset.card_biUnion]
    · congr 1
      ext φ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨fun ⟨n, _, hφ, hn⟩ ↦ hφ, fun hφ ↦ ?_⟩
      have hprops := (Finset.mem_filter.mp hφ).2
      exact ⟨φ.degree, ⟨⟨hprops.1, hprops.2.1⟩, hprops.2.2⟩, hφ, rfl⟩
    · intro n₁ _ n₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro φ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have _ : Finite (M ⧸ ΦM) := Nat.finite_of_card_ne_zero (hcard_quot ▸ pow_ne_zero 2
    (Fact.out : p.Prime).ne_zero)
  let _ := Fintype.ofFinite (M ⧸ ΦM)
  let Cosets : Finset (M ⧸ ΦM) := Finset.univ.filter (· ≠ 0)
  have hCosets_card : Cosets.card = p ^ 2 - 1 := by
    have h0 : (0 : M ⧸ ΦM) ∈ (Finset.univ : Finset (M ⧸ ΦM)) := Finset.mem_univ 0
    have heq : Cosets = Finset.univ.erase (0 : M ⧸ ΦM) := by ext c; simp [Cosets]
    rw [heq, Finset.card_erase_of_mem h0, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_quot]
  have hcoset_part : All_R.card =
      ∑ c ∈ Cosets, (All_R.filter fun φ ↦ QuotientAddGroup.mk φ = c).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext φ
      rw [Finset.mem_biUnion]
      constructor
      · intro hφ
        refine ⟨QuotientAddGroup.mk φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ ?_⟩,
          Finset.mem_filter.mpr ⟨hφ, rfl⟩⟩
        rw [QuotientAddGroup.eq_zero_iff] at h0
        exact (Finset.mem_filter.mp hφ).2.2.2
          ((mem_relFrobPrecompRange_iff_prime_dvd_degree hE₀ φ).mp h0)
      · rintro ⟨_, _, hc⟩
        exact (Finset.mem_filter.mp hc).1
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro φ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hper_coset : ∀ c ∈ Cosets,
      ((All_R.filter fun φ ↦ QuotientAddGroup.mk φ = c).card : ℝ) * (p : ℝ) ^ 3 ≤
        2 * Real.pi ^ 2 * (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4 := by
    intro c _
    let F_c := All_R.filter fun φ ↦ QuotientAddGroup.mk φ = c
    let r : ℝ := Real.sqrt (2 * (R : ℝ)) + C
    have hr_nonneg : 0 ≤ r := add_nonneg (Real.sqrt_nonneg _) hC_nonneg
    have hdisj : (F_c : Set M).PairwiseDisjoint fun φ ↦ ι φ +ᵥ D := by
      intro φ₁ h1 φ₂ h2 hne
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨d₁, hd₁, rfl⟩ hx₂
      rcases hx₂ with ⟨d₂, hd₂, hd₂eq⟩
      have hsub : φ₂ - φ₁ ∈ ΦM := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub,
          (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, sub_self]
      have h1_mem : d₁ - 0 ∈ D := by rwa [sub_zero]
      have h2_mem : d₁ - ι (φ₂ - φ₁) ∈ D := by
        have hx : ι φ₁ + d₁ = ι φ₂ + d₂ := by
          simpa only [vadd_eq_add] using hd₂eq.symm
        have hdiff : d₁ - ι (φ₂ - φ₁) = d₂ := by
          rw [map_sub]
          have hadd : d₁ - (ι φ₂ - ι φ₁) = (ι φ₁ + d₁) - ι φ₂ := by abel
          rw [hadd, hx]
          abel
        rwa [hdiff]
      have heq_lat := ZSpan.eq_of_sub_mem_fundamentalDomain β' (Submodule.zero_mem _)
        (hι_span (φ₂ - φ₁) hsub) h1_mem h2_mem
      exact hne (hι_inj (sub_eq_zero.mp (map_sub ι φ₂ φ₁ ▸ heq_lat.symm)).symm)
    have hsub_ball : (⋃ φ ∈ F_c, ι φ +ᵥ D) ⊆ Metric.closedBall 0 r := by
      rintro x hx
      simp only [Set.mem_iUnion, Set.mem_vadd_set, exists_prop] at hx
      rcases hx with ⟨φ, hφ, d, hd, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdeg : φ.degree ≤ R := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2.2.1
      have hι_le : ‖ι φ‖ ≤ Real.sqrt (2 * (R : ℝ)) := by
        rw [← Real.sqrt_sq (norm_nonneg (ι φ)), hι_norm φ]
        exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.mul_le_mul_left 2 hdeg)
      exact (norm_add_le (ι φ) d).trans (add_le_add hι_le (hC_le d hd))
    have hmeas : ∀ φ ∈ F_c, MeasurableSet (ι φ +ᵥ D) := fun φ _ ↦
      hD_meas.const_vadd (ι φ)
    have hvol_eq : ∀ φ : M, volume (ι φ +ᵥ D) = ENNReal.ofReal ((p : ℝ) ^ 3) := fun φ ↦ by
      rw [show ι φ +ᵥ D = (fun y ↦ -(ι φ) + y) ⁻¹' D from by
        ext y
        rw [Set.mem_vadd_set]
        constructor
        · rintro ⟨d, hd, rfl⟩
          rw [Set.mem_preimage, vadd_eq_add, show -(ι φ) + (ι φ + d) = d from by abel]
          exact hd
        · intro hy
          exact ⟨-(ι φ) + y, hy, by rw [vadd_eq_add]; abel⟩,
        MeasureTheory.measure_preimage_add, hD_vol]
    have hvol_le : (F_c.card : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) ^ 3) ≤
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) := by
      calc (F_c.card : ℝ≥0∞) * ENNReal.ofReal ((p : ℝ) ^ 3)
          = ∑ _φ ∈ F_c, ENNReal.ofReal ((p : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ φ ∈ F_c, volume (ι φ +ᵥ D) := Finset.sum_congr rfl fun φ _ ↦ (hvol_eq φ).symm
        _ = volume (⋃ φ ∈ F_c, ι φ +ᵥ D) :=
            (MeasureTheory.measure_biUnion_finset hdisj hmeas).symm
        _ ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) :=
            measure_mono hsub_ball
    have hball : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) =
        ENNReal.ofReal (r ^ 4 * Real.pi ^ 2 / 2) := by
      have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 2 * 2 := by simp
      rw [InnerProductSpace.volume_closedBall_of_dim_even hfin 0 r, hfin]
      have hr4 : ENNReal.ofReal r ^ (2 * 2) = ENNReal.ofReal (r ^ 4) := by
        rw [← ENNReal.ofReal_pow hr_nonneg]
      rw [hr4, ← ENNReal.ofReal_mul (pow_nonneg hr_nonneg 4)]
      congr 1
      norm_num [Nat.factorial]
      ring
    rw [hball, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff
        (div_nonneg (mul_nonneg (pow_nonneg hr_nonneg 4) (sq_nonneg _)) (by norm_num))] at hvol_le
    have hr_fac : r = Real.sqrt 2 * (Real.sqrt (R : ℝ) + C / Real.sqrt 2) := by
      dsimp only [r]
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      rw [Real.sqrt_mul (by norm_num), mul_add, mul_div_cancel₀ _ h2ne]
    calc (F_c.card : ℝ) * (p : ℝ) ^ 3
        ≤ r ^ 4 * Real.pi ^ 2 / 2 := hvol_le
      _ = 2 * Real.pi ^ 2 * (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4 := by
          rw [hr_fac, mul_pow, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring,
            Real.sq_sqrt (by norm_num)]
          ring
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hAll_le : (All_R.card : ℝ) ≤
      (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
        (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4 := by
    have hmul : (All_R.card : ℝ) * (p : ℝ) ^ 3 ≤
        ((p : ℝ) ^ 2 - 1) * (2 * Real.pi ^ 2 * (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4) := by
      rw [hcoset_part, Nat.cast_sum, Finset.sum_mul]
      calc ∑ c ∈ Cosets, ((All_R.filter fun φ ↦ QuotientAddGroup.mk φ = c).card : ℝ) * (p : ℝ) ^ 3
          ≤ ∑ _c ∈ Cosets, 2 * Real.pi ^ 2 * (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4 :=
            Finset.sum_le_sum fun c hc ↦ hper_coset c hc
        _ = (Cosets.card : ℝ) * (2 * Real.pi ^ 2 * (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((p : ℝ) ^ 2 - 1) * (2 * Real.pi ^ 2 * (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4) := by
            have hp1 : 1 ≤ p ^ 2 := by
              have := (Fact.out : p.Prime).one_lt; nlinarith
            rw [hCosets_card, Nat.cast_sub hp1]
            push_cast
            rfl
    rw [← le_div_iff₀ (pow_pos hp_pos 3)] at hmul
    convert hmul using 1
    ring
  rw [hsum_card, div_le_iff₀ (pow_pos hR_pos 2)]
  calc (All_R.card : ℝ)
      ≤ (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
          (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4 := hAll_le
    _ = (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
          (1 + (C / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4 * (R : ℝ) ^ 2 := by
        have hsqrt_ne : Real.sqrt (R : ℝ) ≠ 0 := by positivity
        have hsq : Real.sqrt (R : ℝ) ^ 4 = (R : ℝ) ^ 2 := by
          rw [show Real.sqrt (R : ℝ) ^ 4 = (Real.sqrt (R : ℝ) ^ 2) ^ 2 by ring,
            Real.sq_sqrt (Nat.cast_nonneg R)]
        calc (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
              (Real.sqrt (R : ℝ) + C / Real.sqrt 2) ^ 4
            = (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
                (Real.sqrt (R : ℝ) * (1 + (C / Real.sqrt 2) / Real.sqrt (R : ℝ))) ^ 4 := by
              congr 2; field_simp [hsqrt_ne]
          _ = (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
                (Real.sqrt (R : ℝ) ^ 4 * (1 + (C / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4) := by
              rw [mul_pow]
          _ = (2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3) *
                (1 + (C / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4 * (R : ℝ) ^ 2 := by
              rw [hsq]; ring

/-! ### Section 3: Eichler–Deuring mass equality and Deuring connectedness -/

private lemma isogeny_of_mem_isogenousSupersingularJSet {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {p : ℕ} [Fact p.Prime] [CharP Ω p] {E₀ E₁ : WeierstrassCurve Ω}
    [E₁.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (hj₁ : E₁.j ∈ isogenousSupersingularJSet E₀ hE₀) :
    Nonempty (Isogeny E₀.toAffine E₁.toAffine) := by
  obtain ⟨F, _, hFj, ⟨φ⟩⟩ := (mem_isogenousSupersingularJSet_iff hE₀).mp hj₁
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq F E₁ hFj
  exact ⟨(Isogeny.variableChangeIsogeny C (congrArg toAffine hC)).comp φ⟩

/-- **Eichler–Deuring mass equality on the isogenous `j`-set (`p ≥ 5`)**: for any supersingular
elliptic curve `E₀` over an algebraically closed field `Ω` of prime characteristic `p ≥ 5`,
`∑ j ∈ isogenousSupersingularJSet E₀ hE₀, (Nat.card (E j).autGroup : ℚ)⁻¹ = (p - 1) / 24`. -/
theorem sum_inv_natCard_autGroup_isogenous_eq
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) [CharP Ω p]
    (E₀ : WeierstrassCurve Ω) [E₀.IsElliptic] (hE₀ : E₀.IsSupersingular p)
    (E : Ω → WeierstrassCurve Ω)
    (hEll : ∀ j ∈ isogenousSupersingularJSet E₀ hE₀, (E j).IsElliptic)
    (hj : ∀ j (hjS : j ∈ isogenousSupersingularJSet E₀ hE₀),
      let _ := hEll j hjS; (E j).j = j) :
    ∑ j ∈ isogenousSupersingularJSet E₀ hE₀, (Nat.card (E j).autGroup : ℚ)⁻¹ =
      ((p : ℚ) - 1) / 24 := by
  let S := isogenousSupersingularJSet E₀ hE₀
  have hss : ∀ j ∈ S, (E j).IsSupersingular p := fun j hjS ↦ by
    let _ := hEll j hjS
    obtain ⟨F, _, hFj, ⟨φ⟩⟩ := (mem_isogenousSupersingularJSet_iff hE₀).mp hjS
    obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq F (E j) (hFj.trans (hj j hjS).symm)
    have _ : ExpChar Ω p := ExpChar.prime Fact.out
    rw [← hC, isSupersingular_variableChange_iff]
    exact (Isogeny.isSupersingular_iff φ p).mp hE₀
  have hle : ∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹ ≤ ((p : ℚ) - 1) / 24 :=
    sum_inv_natCard_autGroup_isSupersingular_le p hp5 S E hEll hss hj
  refine le_antisymm hle ?_
  by_contra hlt
  push Not at hlt
  let M_mass : ℝ := ∑ j ∈ S, (Nat.card (E j).autGroup : ℝ)⁻¹
  have hltR : M_mass < ((p : ℝ) - 1) / 24 := by
    have hq : ((∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹ : ℚ) : ℝ) <
        ((((p : ℚ) - 1) / 24 : ℚ) : ℝ) := by exact_mod_cast hlt
    simpa [M_mass] using hq
  let L₀ : ℝ := 2 * Real.pi ^ 2 * ((p : ℝ) ^ 2 - 1) / (p : ℝ) ^ 3
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hL₀_pos : 0 < L₀ := by
    have : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  have hgap : M_mass * L₀ < (((p : ℝ) - 1) / 24) * L₀ := mul_lt_mul_of_pos_right hltR hL₀_pos
  let η : ℝ := ((((p : ℝ) - 1) / 24) * L₀ - M_mass * L₀) / 3
  have hη_pos : 0 < η := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hconst_eq : ((p : ℝ) - 1) / (2 * (p : ℝ)) * ((1 - 1 / (p : ℝ) ^ 2) * (Real.pi ^ 2 / 6)) =
      (((p : ℝ) - 1) / 24) * L₀ := by
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    dsimp only [L₀]
    field_simp [hp0]
    ring
  have hlim_K := (tendsto_const_nhds (x := ((p : ℝ) - 1) / (2 * (p : ℝ)))).mul
    (tendsto_sum_Icc_filter_not_dvd_inv_sq (Fact.out : p.Prime))
  rw [hconst_eq] at hlim_K
  obtain ⟨K, hK⟩ := ((tendsto_order.1 hlim_K).1 ((((p : ℝ) - 1) / 24) * L₀ - η)
    (sub_lt_self _ hη_pos)).exists
  have hC_ex : ∀ j ∈ S, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℕ, 1 ≤ R →
      ((∑ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n),
          Nat.card { φ : Hom E₀.toAffine (E j).toAffine // φ.degree = n } : ℕ) : ℝ) / (R : ℝ) ^ 2 ≤
        L₀ * (1 + (C / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4 := fun j hjS ↦ by
    let _ := hEll j hjS
    obtain ⟨ψ₀⟩ := isogeny_of_mem_isogenousSupersingularJSet hE₀
      ((hj j hjS).symm ▸ hjS : (E j).j ∈ isogenousSupersingularJSet E₀ hE₀)
    exact card_hom_le_of_isogenous hE₀ ψ₀
  choose C hC_nonneg hC_bound using hC_ex
  have hlim_R_low : Tendsto (fun R : ℕ ↦
      ((p : ℝ) - 1) / (2 * (p : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k), (((R / k : ℕ) : ℝ) / (R : ℝ)) ^ 2)
      atTop (𝓝 (((p : ℝ) - 1) / (2 * (p : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k), (1 : ℝ) / (k : ℝ) ^ 2)) := by
    refine tendsto_const_nhds.mul (tendsto_finset_sum_real _ fun k hk ↦ ?_)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    simpa [one_div, inv_pow] using (tendsto_natDiv_div_self k hk1).pow 2
  have hev_low : ∀ᶠ R : ℕ in atTop,
      (((p : ℝ) - 1) / 24) * L₀ - 2 * η <
        ((p : ℝ) - 1) / (2 * (p : ℝ)) *
          ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ ¬ p ∣ k), (((R / k : ℕ) : ℝ) / (R : ℝ)) ^ 2 :=
    (tendsto_order.1 hlim_R_low).1 _ (by linarith)
  have hlim_R_up : Tendsto (fun R : ℕ ↦
      ∑ j ∈ S.attach, (Nat.card (E j.1).autGroup : ℝ)⁻¹ *
        (L₀ * (1 + (C j.1 j.2 / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4))
      atTop (𝓝 (M_mass * L₀)) := by
    have hsqrt_atTop : Tendsto (fun R : ℕ ↦ Real.sqrt (R : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hlim_term : ∀ j : { j // j ∈ S }, Tendsto (fun R : ℕ ↦
        (Nat.card (E j.1).autGroup : ℝ)⁻¹ *
          (L₀ * (1 + (C j.1 j.2 / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4))
        atTop (𝓝 ((Nat.card (E j.1).autGroup : ℝ)⁻¹ * L₀)) := fun j ↦ by
      have hdiv : Tendsto (fun R : ℕ ↦ (C j.1 j.2 / Real.sqrt 2) / Real.sqrt (R : ℝ))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt_atTop
      have hpow : Tendsto (fun R : ℕ ↦ (1 + (C j.1 j.2 / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4)
          atTop (𝓝 (1 : ℝ)) := by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).pow 4
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hpow)
    have hsum := tendsto_finset_sum_real S.attach fun j _ ↦ hlim_term j
    rwa [Finset.sum_attach S (fun j ↦ (Nat.card (E j).autGroup : ℝ)⁻¹ * L₀),
      ← Finset.sum_mul] at hsum
  have hev_up : ∀ᶠ R : ℕ in atTop,
      ∑ j ∈ S.attach, (Nat.card (E j.1).autGroup : ℝ)⁻¹ *
        (L₀ * (1 + (C j.1 j.2 / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4) < M_mass * L₀ + η :=
    (tendsto_order.1 hlim_R_up).2 _ (lt_add_of_pos_right _ hη_pos)
  obtain ⟨R, hRK, hR1, hlowR, hupR⟩ :=
    ((eventually_ge_atTop K).and ((eventually_ge_atTop 1).and (hev_low.and hev_up))).exists
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hcount : sigmaSumNonDiv p R / (R : ℝ) ^ 2 =
      ∑ j ∈ S.attach, (Nat.card (E j.1).autGroup : ℝ)⁻¹ *
        ((∑ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n),
            Nat.card { φ : Hom E₀.toAffine (E j.1).toAffine // φ.degree = n } : ℕ) : ℝ) /
          (R : ℝ) ^ 2 := by
    have hsig : sigmaSumNonDiv p R =
        ∑ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n),
          ∑ j ∈ S, (Nat.card { φ : Hom E₀.toAffine (E j).toAffine // φ.degree = n } : ℝ) /
            (Nat.card (E j).autGroup : ℝ) := by
      unfold sigmaSumNonDiv
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have hchar : (n : Ω) ≠ 0 := by
        intro h0
        exact hn.2 ((CharP.cast_eq_zero_iff Ω p n).mp h0)
      have hq := congrArg (Rat.cast (K := ℝ))
        (sum_inv_natCard_hom_degree_eq_sigma E₀ hE₀ S Finset.Subset.rfl E hEll hj n hn.1.1 hchar)
      push_cast at hq
      exact hq.symm
    rw [hsig, Finset.sum_comm, ← Finset.sum_attach S, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hlow_bound : (((p : ℝ) - 1) / 24) * L₀ - 2 * η < sigmaSumNonDiv p R / (R : ℝ) ^ 2 := by
    have h1 := sigmaSumNonDiv_ge_trunc (Fact.out : p.Prime) K R hRK
    rw [← le_div_iff₀ (pow_pos hR_pos 2)] at h1
    exact lt_of_lt_of_le hlowR h1
  have hup_bound : sigmaSumNonDiv p R / (R : ℝ) ^ 2 ≤ M_mass * L₀ + η := by
    rw [hcount]
    calc ∑ j ∈ S.attach, (Nat.card (E j.1).autGroup : ℝ)⁻¹ *
          ((∑ n ∈ (Finset.Icc 1 R).filter (fun n ↦ ¬ p ∣ n),
              Nat.card { φ : Hom E₀.toAffine (E j.1).toAffine // φ.degree = n } : ℕ) : ℝ) /
            (R : ℝ) ^ 2
        ≤ ∑ j ∈ S.attach, (Nat.card (E j.1).autGroup : ℝ)⁻¹ *
            (L₀ * (1 + (C j.1 j.2 / Real.sqrt 2) / Real.sqrt (R : ℝ)) ^ 4) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (hC_bound j.1 j.2 R hR1) (by positivity)
      _ ≤ M_mass * L₀ + η := hupR.le
  dsimp only [η] at hlow_bound hup_bound
  linarith

/-- **Deuring's supersingular isogeny connectedness theorem**: over an algebraically closed field
`Ω` of prime characteristic `p`, any two supersingular elliptic curves `E` and `F` are
isogenous. -/
theorem deuring_supersingular_isogenous_core
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (E F : WeierstrassCurve Ω) [E.IsElliptic] [F.IsElliptic]
    (hE : E.IsSupersingular p) (hF : F.IsSupersingular p) :
    Nonempty (TauCeti.Isogeny E.toAffine F.toAffine) := by
  classical
  rcases Nat.lt_trichotomy p 3 with hp2 | rfl | hp3
  · have hp_eq2 : p = 2 := by have := (Fact.out : p.Prime).two_le; omega
    subst hp_eq2
    exact nonempty_isogeny_of_isSupersingular_of_char_two E F hE hF
  · exact nonempty_isogeny_of_isSupersingular_of_char_three E F hE hF
  · have hp5 : 5 ≤ p := by
      have hpr := (Fact.out : p.Prime)
      by_contra hlt
      have : p = 4 := by omega
      subst this
      exact absurd hpr (by decide)
    let S := isogenousSupersingularJSet E hE
    have hjF : F.j ∈ S := by
      by_contra hnot
      let S' := insert F.j S
      let fam : Ω → WeierstrassCurve Ω := fun j ↦
        if j = F.j then F
        else if hmem : j ∈ S then
          ((mem_isogenousSupersingularJSet_iff hE).mp hmem).choose
        else E
      have hEll_fam : ∀ j ∈ S', (fam j).IsElliptic := fun j hjS' ↦ by
        dsimp only [fam]
        by_cases h1 : j = F.j
        · rw [ite_eq_left h1]; infer_instance
        · rw [ite_eq_right h1]
          have hmem : j ∈ S := (Finset.mem_insert.mp hjS').resolve_left h1
          rw [dite_eq_left hmem]
          exact ((mem_isogenousSupersingularJSet_iff hE).mp hmem).choose_spec.choose
      have hss_fam : ∀ j ∈ S', (fam j).IsSupersingular p := fun j hjS' ↦ by
        dsimp only [fam]
        by_cases h1 : j = F.j
        · rw [ite_eq_left h1]; exact hF
        · rw [ite_eq_right h1]
          have hmem : j ∈ S := (Finset.mem_insert.mp hjS').resolve_left h1
          rw [dite_eq_left hmem]
          have _ : ((mem_isogenousSupersingularJSet_iff hE).mp hmem).choose.IsElliptic :=
            ((mem_isogenousSupersingularJSet_iff hE).mp hmem).choose_spec.choose
          obtain ⟨φ⟩ := ((mem_isogenousSupersingularJSet_iff hE).mp hmem).choose_spec.choose_spec.2
          have _ : ExpChar Ω p := ExpChar.prime Fact.out
          exact (Isogeny.isSupersingular_iff φ p).mp hE
      have hj_fam : ∀ j (hjS' : j ∈ S'), let _ := hEll_fam j hjS'; (fam j).j = j := by
        intro j hjS'
        dsimp only [fam]
        by_cases h1 : j = F.j
        · subst h1; simp
        · have hmem : j ∈ S := (Finset.mem_insert.mp hjS').resolve_left h1
          simp only [h1, ↓reduceIte, hmem, ↓reduceDIte]
          exact ((mem_isogenousSupersingularJSet_iff hE).mp hmem).choose_spec.choose_spec.1
      have hle' := sum_inv_natCard_autGroup_isSupersingular_le p hp5 S' fam hEll_fam hss_fam hj_fam
      have heq_S := sum_inv_natCard_autGroup_isogenous_eq hp5 E hE fam
        (fun j hjS ↦ hEll_fam j (Finset.mem_insert_of_mem hjS))
        (fun j hjS ↦ hj_fam j (Finset.mem_insert_of_mem hjS))
      rw [Finset.sum_insert hnot, heq_S] at hle'
      have hF_pos : (0 : ℚ) < (Nat.card (fam F.j).autGroup : ℚ)⁻¹ := by
        have hpos : 0 < Nat.card (fam F.j).autGroup := by
          have _ : (fam F.j).IsElliptic := hEll_fam F.j (Finset.mem_insert_self F.j S)
          rw [autGroup_natCard_of_isAlgClosed hp5 (fam F.j)]
          split_ifs <;> decide
        exact inv_pos.mpr (Nat.cast_pos.mpr hpos)
      linarith
    exact isogeny_of_mem_isogenousSupersingularJSet hE hjF

/-- **Eichler–Deuring mass equality on the full supersingular `j`-set (`p ≥ 5`)**: for any
prime `p ≥ 5` and an algebraically closed field `Ω` of characteristic `p`, if `S` is the finite
set of all supersingular `j`-invariants in `Ω`, then
`∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹ = (p - 1) / 24`. -/
theorem sum_inv_natCard_autGroup_supersingular_eq
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) [CharP Ω p]
    (S : Finset Ω)
    (hS : ∀ j, j ∈ S ↔ ∃ (E : WeierstrassCurve Ω) (_ : E.IsElliptic),
      E.IsSupersingular p ∧ E.j = j)
    (E : Ω → WeierstrassCurve Ω) (hEll : ∀ j ∈ S, (E j).IsElliptic)
    (hss : ∀ j ∈ S, (E j).IsSupersingular p)
    (hj : ∀ j (hjS : j ∈ S), let _ := hEll j hjS; (E j).j = j) :
    ∑ j ∈ S, (Nat.card (E j).autGroup : ℚ)⁻¹ = ((p : ℚ) - 1) / 24 := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨l, hEll_l, _, _, hss_l⟩ :=
    AlgebraicGeometry.SupersingularK3.exists_supersingular_freyCurve (k := Ω) p hp2
  let E₀ : WeierstrassCurve Ω := TauCeti.freyCurve (1 : Ω) (-l)
  have hS_eq : S = isogenousSupersingularJSet E₀ hss_l := by
    ext j
    rw [hS, mem_isogenousSupersingularJSet_iff]
    constructor
    · rintro ⟨F, hF, hFj, rfl⟩
      exact ⟨F, hF, rfl, deuring_supersingular_isogenous_core Ω p E₀ F hss_l hFj⟩
    · rintro ⟨F, hF, rfl, ⟨φ⟩⟩
      have _ : ExpChar Ω p := ExpChar.prime Fact.out
      exact ⟨F, hF, (Isogeny.isSupersingular_iff φ p).mp hss_l, rfl⟩
  subst hS_eq
  exact sum_inv_natCard_autGroup_isogenous_eq hp5 E₀ hss_l E hEll hj

/-! ### Section 4: Non-degenerate characteristic-`11` witness -/

section Witness

local instance instDeuringMassFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/- Non-degenerate witness at `p = 11`: over `Ω = AlgebraicClosure (ZMod 11)`, the curves
`E₀ : y² = x³ + 1` (`j = 0`) and `E₁ : y² = x³ + x` (`j = 1728`) are both elliptic and
supersingular, there exists an isogeny `E₀ → E₁`, and the supersingular mass equality holds over
`S = {0, 1728}`: `1 / 6 + 1 / 4 = 5 / 12 = (11 - 1) / 24`. -/
example :
    let Ω := AlgebraicClosure (ZMod 11)
    let E₀ : WeierstrassCurve Ω := shortCurve 0 1
    let E₁ : WeierstrassCurve Ω := shortCurve 1 0
    ∃ (_ : E₀.IsElliptic) (_ : E₁.IsElliptic),
      E₀.IsSupersingular 11 ∧
      E₁.IsSupersingular 11 ∧
      E₀.j = 0 ∧
      E₁.j = 1728 ∧
      (0 : Ω) ≠ 1728 ∧
      Nonempty (TauCeti.Isogeny E₀.toAffine E₁.toAffine) ∧
      (Nat.card E₀.autGroup : ℚ)⁻¹ + (Nat.card E₁.autGroup : ℚ)⁻¹ = ((11 : ℚ) - 1) / 24 := by
  classical
  let Ω := AlgebraicClosure (ZMod 11)
  let E₀ : WeierstrassCurve Ω := shortCurve 0 1
  let E₁ : WeierstrassCurve Ω := shortCurve 1 0
  have h2 : (2 : Ω) ≠ 0 := fun h ↦ by
    have := (CharP.cast_eq_zero_iff Ω 11 2).mp (by simpa using h); omega
  have h3 : (3 : Ω) ≠ 0 := fun h ↦ by
    have := (CharP.cast_eq_zero_iff Ω 11 3).mp (by simpa using h); omega
  have h11 : (11 : Ω) = 0 := by simpa using CharP.cast_eq_zero Ω 11
  have hΔ₀ : E₀.Δ ≠ 0 := by
    rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
    intro h432
    have hmod : (432 : Ω) = 3 := by
      rw [show (432 : Ω) = 39 * 11 + 3 by norm_num, h11]
      ring
    exact h3 (by linear_combination h432 - hmod)
  have hΔ₁ : E₁.Δ ≠ 0 := by
    rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
    intro h64
    have hmod : (64 : Ω) = -2 := by
      rw [show (64 : Ω) = 6 * 11 - 2 by norm_num, h11]
      ring
    exact h2 (by linear_combination -h64 + hmod)
  let hEll₀ : E₀.IsElliptic := (isElliptic_iff E₀).mpr (isUnit_iff_ne_zero.mpr hΔ₀)
  let hEll₁ : E₁.IsElliptic := (isElliptic_iff E₁).mpr (isUnit_iff_ne_zero.mpr hΔ₁)
  have hj₀ : E₀.j = 0 := by
    rw [j_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
  have hj₁ : E₁.j = 1728 := by
    rw [j_of_isShortNF, shortCurve_a₄, shortCurve_a₆]
    norm_num
    have h4 : (4 : Ω) ≠ 0 := by
      rw [show (4 : Ω) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    rw [show (6912 : Ω) = 4 * 1728 by norm_num, mul_div_cancel_left₀ _ h4]
  have h01728 : (0 : Ω) ≠ 1728 := by
    intro h
    have hfac : (1728 : Ω) = (2 : Ω) ^ 6 * (3 : Ω) ^ 3 := by norm_num
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3) (hfac ▸ h.symm)
  have hm1_0 : (-1 : Ω) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hm1_1 : (-1 : Ω) ≠ 1 := fun h ↦ h2 (by linear_combination -h)
  let _ : (TauCeti.freyCurve (1 : Ω) (-(-1 : Ω))).IsElliptic := by
    rw [TauCeti.isElliptic_freyCurve_one_neg_iff]
    exact (mul_ne_zero (mul_ne_zero h2 hm1_0) (sub_ne_zero.mpr hm1_1)).isUnit
  have hj_m1 : (TauCeti.freyCurve (1 : Ω) (-(-1 : Ω))).j = E₁.j := by
    rw [TauCeti.freyCurve_j, hj₁]
    simp only [neg_neg]
    have h4 : (4 : Ω) ≠ 0 := by rw [show (4 : Ω) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
    rw [show 256 * ((1 : Ω) ^ 2 + 1 * 1 + 1 ^ 2) ^ 3 / ((1 : Ω) ^ 2 * 1 ^ 2 * (1 + 1) ^ 2) =
      (4 * 1728) / 4 by norm_num, mul_div_cancel_left₀ _ h4]
  have hc0 : (5 : ℕ).choose 0 = 1 := by decide
  have hc1 : (5 : ℕ).choose 1 = 5 := by decide
  have hc2 : (5 : ℕ).choose 2 = 10 := by decide
  have hc3 : (5 : ℕ).choose 3 = 10 := by decide
  have hc4 : (5 : ℕ).choose 4 = 5 := by decide
  have hc5 : (5 : ℕ).choose 5 = 1 := by decide
  have hpoly11 : ∀ x : Ω, Polynomial.aeval x (hasseLegendrePoly 11) =
      1 + 25 * x + 100 * x ^ 2 + 100 * x ^ 3 + 25 * x ^ 4 + x ^ 5 := fun x ↦ by
    rw [hasseLegendrePoly_def 11 (by decide), show (11 - 1) / 2 + 1 = 6 by decide]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hc0, hc1, hc2, hc3, hc4, hc5, map_add, map_mul, map_pow, Polynomial.aeval_X]
    simp only [Polynomial.aeval_C]
    simp [eq_intCast]
    ring
  have haeval_m1 : Polynomial.aeval (-1 : Ω) (hasseLegendrePoly 11) = 0 := by
    rw [hpoly11]
    norm_num
  have hss_m1 : (TauCeti.freyCurve (1 : Ω) (-(-1 : Ω))).IsSupersingular 11 :=
    (isSupersingular_freyCurve_iff_aeval_hasseLegendrePoly_eq_zero 11 (by decide) (-1)).mpr
      haeval_m1
  obtain ⟨C₁, hC₁⟩ := exists_variableChange_of_j_eq E₁ (TauCeti.freyCurve (1 : Ω) (-(-1 : Ω)))
    hj_m1.symm
  have hss₁ : E₁.IsSupersingular 11 := by
    rw [← isSupersingular_variableChange_iff C₁, hC₁]
    exact hss_m1
  have hω_ex : ∃ ω : Ω, ω ^ 2 - ω + 1 = 0 := by
    have hdeg : (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial Ω).degree ≠ 0 := by
      have hn : (Polynomial.X ^ 2 - Polynomial.X + 1 : Polynomial Ω).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hn), hn]
      decide
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ω, by simpa using hω⟩
  obtain ⟨ω, hω⟩ := hω_ex
  have hω0 : ω ≠ 0 := fun h ↦ one_ne_zero (α := Ω) (by rw [h] at hω; linear_combination hω)
  have hω1 : ω ≠ 1 := fun h ↦ one_ne_zero (α := Ω) (by rw [h] at hω; linear_combination hω)
  let _ : (TauCeti.freyCurve (1 : Ω) (-ω)).IsElliptic := by
    rw [TauCeti.isElliptic_freyCurve_one_neg_iff]
    exact (mul_ne_zero (mul_ne_zero h2 hω0) (sub_ne_zero.mpr hω1)).isUnit
  have hj_ω : (TauCeti.freyCurve (1 : Ω) (-ω)).j = E₀.j := by
    rw [TauCeti.freyCurve_j, hj₀]
    have hquad : (1 : Ω) ^ 2 + 1 * (-ω) + (-ω) ^ 2 = 0 := by linear_combination hω
    rw [hquad, zero_pow (by decide), mul_zero, zero_div]
  have haeval_ω : Polynomial.aeval ω (hasseLegendrePoly 11) = 0 := by
    rw [hpoly11]
    linear_combination
      (ω ^ 3 + 4 * ω ^ 2 + 4 * ω + 1) * hω + (2 * ω + 9 * ω ^ 2 + 9 * ω ^ 3 + 2 * ω ^ 4) * h11
  have hss_ω : (TauCeti.freyCurve (1 : Ω) (-ω)).IsSupersingular 11 :=
    (isSupersingular_freyCurve_iff_aeval_hasseLegendrePoly_eq_zero 11 (by decide) ω).mpr haeval_ω
  obtain ⟨C₀, hC₀⟩ := exists_variableChange_of_j_eq E₀ (TauCeti.freyCurve (1 : Ω) (-ω)) hj_ω.symm
  have hss₀ : E₀.IsSupersingular 11 := by
    rw [← isSupersingular_variableChange_iff C₀, hC₀]
    exact hss_ω
  have haut₀ : Nat.card E₀.autGroup = 6 := by
    rw [autGroup_natCard_of_isAlgClosed (p := 11) (by decide) E₀,
      ite_eq_left_iff.mpr (fun h ↦ absurd hj₀ h)]
  have haut₁ : Nat.card E₁.autGroup = 4 := by
    have hj1_ne0 : E₁.j ≠ 0 := hj₁ ▸ h01728.symm
    rw [autGroup_natCard_of_isAlgClosed (p := 11) (by decide) E₁,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj1_ne0),
      ite_eq_left_iff.mpr (fun h ↦ absurd hj₁ h)]
  refine ⟨hEll₀, hEll₁, hss₀, hss₁, hj₀, hj₁, h01728,
    deuring_supersingular_isogenous_core Ω 11 E₀ E₁ hss₀ hss₁, ?_⟩
  rw [haut₀, haut₁]
  norm_num

end Witness

end

end PaperLib.WeierstrassCurve
