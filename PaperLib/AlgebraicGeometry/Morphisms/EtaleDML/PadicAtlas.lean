module

public import PaperLib.AlgebraicGeometry.Endomorphism.DynamicalMordellLang
public import PaperLib.AlgebraicGeometry.Morphisms.EtaleDML.PadicArc
public import PaperLib.AlgebraicGeometry.Morphisms.EtaleDML.SmoothChart
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Pure $p$-Adic Smooth Étale Atlas Dynamics

This module formalizes a self-contained $p$-adic smooth étale atlas (`PaperLib.EtaleDML.PadicAtlas`)
over `ℤ_[p]`, defines its deterministic chart-switching dynamical step `PadicAtlas.step`, and
proves that every simultaneous polynomial vanishing return-time set along a `PadicAtlas` orbit is
a finite union of arithmetic progressions (`PadicAtlas.isFiniteUnionArithProg_returnTime`).

## Main definitions

* `PaperLib.EtaleDML.PadicAtlas`: finite $p$-adic smooth étale atlas data over `ℤ_[p]`.
* `PaperLib.EtaleDML.PadicAtlas.step`: deterministic transition map on valid atlas states.

## Main results

* `PaperLib.EtaleDML.PadicAtlas.isFiniteUnionArithProg_returnTime`: return-time sets of polynomial
  vanishing along any `PadicAtlas` orbit are finite unions of arithmetic progressions.

## References

* J. P. Bell, D. Ghioca, and T. J. Tucker, *The dynamical Mordell-Lang problem for étale maps*,
  Amer. J. Math. **132** (2010), no. 6, 1655–1675, Theorem 1.3, `doi:10.1353/ajm.2010.a404144`.
* J. P. Bell, D. Ghioca, and T. J. Tucker, *The Dynamical Mordell–Lang Conjecture*,
  Mathematical Surveys and Monographs **210**, American Mathematical Society, Providence, RI,
  2016, `doi:10.1090/surv/210`.
-/

public section

open AlgebraicGeometry

namespace PaperLib.EtaleDML
open PaperLib.NumberTheory.Padics.ScaledSeries

open PaperLib.AlgebraicGeometry (implDeriv implDeriv_def jacNumPoly jacNumPoly_def
  homogEval aeval_homogEval)

/-! ### 1. `ℤ_[p]` congruence and unit helpers -/

private lemma padicInt_isUnit_iff_not_dvd {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ ¬ ((p : ℤ_[p]) ∣ x) := by
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_lt_one_iff_dvd]
  exact ⟨fun h hlt ↦ (ne_of_lt hlt) h,
    fun h ↦ le_antisymm (PadicInt.norm_le_one x) (not_lt.mp h)⟩

private lemma padicInt_toZModPow_eq_iff {p : ℕ} [Fact p.Prime] (k : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔ ((p : ℤ_[p]) ^ k) ∣ (x - y) := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

private lemma padicInt_isUnit_iff_toZModPow_one_ne_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    IsUnit x ↔ PadicInt.toZModPow 1 x ≠ 0 := by
  rw [padicInt_isUnit_iff_not_dvd, not_iff_not]
  have h := padicInt_toZModPow_eq_iff 1 x 0
  simpa using h.symm

private lemma padicInt_toZModPow_one_of_seven {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (h : PadicInt.toZModPow 7 x = PadicInt.toZModPow 7 y) :
    PadicInt.toZModPow 1 x = PadicInt.toZModPow 1 y := by
  rw [padicInt_toZModPow_eq_iff] at h ⊢
  rw [pow_one]
  exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (by decide : 7 ≠ 0)) h

private lemma padicInt_toZModPow_inv_eq {p : ℕ} [Fact p.Prime] (k : ℕ) (u₁ u₂ : ℤ_[p]ˣ)
    (h : PadicInt.toZModPow k (u₁ : ℤ_[p]) = PadicInt.toZModPow k (u₂ : ℤ_[p])) :
    PadicInt.toZModPow k ((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
      PadicInt.toZModPow k ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  have h1 : PadicInt.toZModPow k (((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) = 0 := by
    have heq : ((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) =
        ((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
          ((u₂ : ℤ_[p]) - (u₁ : ℤ_[p])) := by
      have h1' : ((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u₁ : ℤ_[p]) = 1 := Units.inv_mul u₁
      have h2' : ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u₂ : ℤ_[p]) = 1 := Units.inv_mul u₂
      calc ((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
          = ((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u₂ : ℤ_[p])) -
              (((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (u₁ : ℤ_[p])) * ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
            rw [h1', h2', mul_one, one_mul]
        _ = ((u₁⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u₂⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
              ((u₂ : ℤ_[p]) - (u₁ : ℤ_[p])) := by ring
    rw [heq, map_mul, map_sub, h, sub_self, mul_zero]
  rwa [map_sub, sub_eq_zero] at h1

/-! ### 2. `Fin d ⊕ Fin r` scaled series, linear chain rule, and single-step Jacobian -/

private lemma map_eval_eq_eval_map {R S τ : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (w : τ → R) (Q : MvPolynomial τ R) :
    φ (MvPolynomial.eval w Q) = MvPolynomial.eval (fun k ↦ φ (w k)) (MvPolynomial.map φ Q) := by
  rw [MvPolynomial.eval_map]
  have h := MvPolynomial.hom_eval₂ Q (RingHom.id R) φ w
  rw [RingHom.comp_id] at h
  exact h

private lemma isScaledSeries_aeval_sum {p : ℕ} [Fact p.Prime] {d d' r' s : ℕ}
    (Q : MvPolynomial (Fin d' ⊕ Fin r') ℤ_[p])
    (W : Fin d' ⊕ Fin r' → MvPowerSeries (Fin d) ℤ_[p])
    (hW : ∀ t, IsScaledSeries s (W t)) :
    IsScaledSeries s (MvPolynomial.aeval W Q) := by
  let e : Fin d' ⊕ Fin r' ≃ Fin (d' + r') := finSumFinEquiv
  have heq : MvPolynomial.aeval W Q =
      MvPolynomial.aeval (W ∘ e.symm) (MvPolynomial.rename e Q) := by
    rw [MvPolynomial.aeval_rename]
    congr 1
    congr 1
    funext t
    simp
  rw [heq]
  exact IsScaledSeries.aeval (MvPolynomial.rename e Q) (fun i ↦ hW (e.symm i))

private lemma evalScaled_aeval_sum {p : ℕ} [Fact p.Prime] {d d' r' s : ℕ} (hs : 1 ≤ s)
    (Q : MvPolynomial (Fin d' ⊕ Fin r') ℤ_[p])
    (W : Fin d' ⊕ Fin r' → MvPowerSeries (Fin d) ℤ_[p])
    (hW : ∀ t, IsScaledSeries s (W t)) (u : Fin d → ℤ_[p]) :
    evalScaled (MvPolynomial.aeval W Q) u =
      MvPolynomial.eval (fun t ↦ evalScaled (W t) u) Q := by
  let e : Fin d' ⊕ Fin r' ≃ Fin (d' + r') := finSumFinEquiv
  have heq : MvPolynomial.aeval W Q =
      MvPolynomial.aeval (fun i ↦ W (e.symm i)) (MvPolynomial.rename e Q) := by
    rw [MvPolynomial.aeval_rename]
    congr 1
    congr 1
    funext t
    simp
  rw [heq, evalScaled_aeval hs (MvPolynomial.rename e Q) (fun i ↦ hW (e.symm i)) u]
  rw [MvPolynomial.eval_rename]
  congr 1
  congr 1
  funext t
  simp

private lemma constantCoeff_aeval {R τ : Type*} [CommRing R] {d : ℕ}
    (W : τ → MvPowerSeries (Fin d) R) (Q : MvPolynomial τ R) :
    MvPowerSeries.constantCoeff (MvPolynomial.aeval W Q) =
      MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t)) Q := by
  rw [MvPolynomial.aeval_def]
  have halg : algebraMap R (MvPowerSeries (Fin d) R) = MvPowerSeries.C := rfl
  rw [halg, MvPolynomial.hom_eval₂]
  have hcomp : (MvPowerSeries.constantCoeff (σ := Fin d) (R := R)).comp MvPowerSeries.C =
      RingHom.id R := by
    ext r; simp
  rw [hcomp]
  rfl

private lemma coeff_single_one_mul {R : Type*} [CommRing R] {d : ℕ} (k : Fin d)
    (f g : MvPowerSeries (Fin d) R) :
    MvPowerSeries.coeff (Finsupp.single k 1) (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff (Finsupp.single k 1) g +
        MvPowerSeries.coeff (Finsupp.single k 1) f * MvPowerSeries.constantCoeff g := by
  classical
  rw [MvPowerSeries.coeff_mul]
  let p₁ : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) := (0, Finsupp.single k 1)
  let p₂ : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) := (Finsupp.single k 1, 0)
  have hne : p₁ ≠ p₂ := by
    intro h
    have h0 := congrArg (fun p : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) ↦ p.1 k) h
    simp [p₁, p₂] at h0
  have hant : Finset.antidiagonal (Finsupp.single k 1) = {p₁, p₂} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
      p₁, p₂]
    constructor
    · intro hab
      have hdeg : multiDeg a + multiDeg b = 1 := by
        rw [← multiDeg_add, hab, multiDeg_single]
      have ha0_or : multiDeg a = 0 ∨ multiDeg b = 0 := by omega
      rcases ha0_or with ha0 | hb0
      · left
        have ha : a = 0 := eq_zero_of_multiDeg_eq_zero ha0
        exact ⟨ha, by simpa [ha] using hab⟩
      · right
        have hb : b = 0 := eq_zero_of_multiDeg_eq_zero hb0
        exact ⟨by simpa [hb] using hab, hb⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hant, Finset.sum_pair hne]
  simp [p₁, p₂, MvPowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_single_one_pow {R : Type*} [CommRing R] {d : ℕ} (k : Fin d)
    (f : MvPowerSeries (Fin d) R) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single k 1) (f ^ m) =
      m • (MvPowerSeries.constantCoeff f ^ (m - 1) *
        MvPowerSeries.coeff (Finsupp.single k 1) f) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_smul, MvPowerSeries.coeff_one]
    simp [Finsupp.single_eq_zero]
  | succ m ih =>
    rw [pow_succ, coeff_single_one_mul, ih, map_pow]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      push_cast
      ring

private lemma coeff_single_one_aeval {R τ : Type*} [CommRing R] [Fintype τ] {d : ℕ}
    (k : Fin d) (W : τ → MvPowerSeries (Fin d) R) (Q : MvPolynomial τ R) :
    MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W Q) =
      ∑ x : τ, MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t))
        (MvPolynomial.pderiv x Q) * MvPowerSeries.coeff (Finsupp.single k 1) (W x) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.pderiv_C, map_zero, zero_mul,
      Finset.sum_const_zero]
    change MvPowerSeries.coeff (Finsupp.single k 1) (MvPowerSeries.C a) = 0
    rw [MvPowerSeries.coeff_C]
    simp [Finsupp.single_eq_zero]
  | add P Q hP hQ =>
    simp only [map_add, hP, hQ, add_mul, Finset.sum_add_distrib]
  | mul_X P y hP =>
    rw [map_mul, MvPolynomial.aeval_X, coeff_single_one_mul, constantCoeff_aeval, hP,
      Finset.sum_mul]
    have hrhs : ∀ x : τ,
        MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t))
          (MvPolynomial.pderiv x (P * MvPolynomial.X y)) *
          MvPowerSeries.coeff (Finsupp.single k 1) (W x) =
        (MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t)) P *
          (if x = y then 1 else 0)) * MvPowerSeries.coeff (Finsupp.single k 1) (W x) +
        (MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t))
          (MvPolynomial.pderiv x P) * MvPowerSeries.coeff (Finsupp.single k 1) (W x)) *
          MvPowerSeries.constantCoeff (W y) := by
      intro x
      simp only [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
        map_add, map_mul, MvPolynomial.eval_X]
      by_cases hxy : x = y
      · subst hxy; simp; ring
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]; ring
    simp_rw [hrhs, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy]
    · intro h; exact absurd (Finset.mem_univ y) h

/-- Along a submersive polynomial system `h(W) = 0` with inverse `z`-Jacobian `Hinv` at `w`,
the linear coefficient of `MvPolynomial.aeval W F` is given by `implDeriv h Hinv F` times `L`. -/
private lemma coeff_single_one_aeval_implDeriv {p : ℕ} [Fact p.Prime] {d₀ d r : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
    (W : Fin d ⊕ Fin r → MvPowerSeries (Fin d₀) ℤ_[p])
    (L : Matrix (Fin d) (Fin d₀) ℤ_[p])
    (hW_rel : ∀ i, MvPolynomial.aeval W (h i) = 0)
    (hHinv : ∀ i j : Fin r,
      ∑ l : Fin r, MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t)) (Hinv i l) *
        MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t))
          (MvPolynomial.pderiv (Sum.inr j) (h l)) = if i = j then 1 else 0)
    (hW_lin : ∀ (b : Fin d) (k : Fin d₀),
      MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inl b)) = (p : ℤ_[p]) ^ 4 * L b k)
    (F : MvPolynomial (Fin d ⊕ Fin r) ℤ_[p]) (k : Fin d₀) :
    MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W F) =
      (p : ℤ_[p]) ^ 4 *
        ∑ b : Fin d, MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t))
          (implDeriv h Hinv F b) * L b k := by
  let w : Fin d ⊕ Fin r → ℤ_[p] := fun t ↦ MvPowerSeries.constantCoeff (W t)
  -- First solve for `coeff (single k 1) (W (Sum.inr l))` from `h(W) = 0`.
  have hz_lin : ∀ l : Fin r,
      MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inr l)) =
        -(p : ℤ_[p]) ^ 4 * ∑ b : Fin d,
          (∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
            MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i))) * L b k := by
    intro l
    have h0 : ∀ i : Fin r,
        ∑ b : Fin d, MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i)) *
            ((p : ℤ_[p]) ^ 4 * L b k) +
          ∑ j : Fin r, MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr j) (h i)) *
            MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inr j)) = 0 := by
      intro i
      have hi := congrArg (MvPowerSeries.coeff (Finsupp.single k 1)) (hW_rel i)
      rw [map_zero, coeff_single_one_aeval, Fintype.sum_sum_type] at hi
      simpa only [w, hW_lin] using hi
    have hsum :
        ∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
          (∑ b : Fin d, MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i)) *
              ((p : ℤ_[p]) ^ 4 * L b k) +
            ∑ j : Fin r, MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr j) (h i)) *
              MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inr j))) = 0 := by
      simp [h0]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum] at hsum
    have hterm2 :
        ∑ i : Fin r, ∑ j : Fin r, MvPolynomial.eval w (Hinv l i) *
          (MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr j) (h i)) *
            MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inr j))) =
        MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inr l)) := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin r,
          ∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
            (MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr j) (h i)) *
              MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inr j))) =
          (if l = j then 1 else 0) * MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inr j)) := by
        intro j
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul, hHinv l j]
      simp_rw [hinner]
      rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hjl; simp [Ne.symm hjl]
      · intro h; exact absurd (Finset.mem_univ l) h
    have hterm1 :
        ∑ i : Fin r, ∑ b : Fin d, MvPolynomial.eval w (Hinv l i) *
          (MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i)) *
            ((p : ℤ_[p]) ^ 4 * L b k)) =
        (p : ℤ_[p]) ^ 4 * ∑ b : Fin d,
          (∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
            MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i))) * L b k := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hterm1, hterm2] at hsum
    exact eq_neg_of_add_eq_zero_right hsum |> fun heq ↦ by rw [heq]; ring
  -- Now substitute into `coeff_single_one_aeval` for `F`.
  rw [coeff_single_one_aeval, Fintype.sum_sum_type]
  rw [show (fun t ↦ MvPowerSeries.constantCoeff (W t)) = w from rfl]
  simp only [hW_lin, hz_lin, implDeriv_def, map_sub, map_sum, map_mul, sub_mul,
    Finset.sum_sub_distrib, mul_sub]
  rw [sub_eq_add_neg]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    calc ∑ l : Fin r, MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr l) F) *
          (-(p : ℤ_[p]) ^ 4 * ∑ b : Fin d,
            (∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
              MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i))) * L b k)
        = ∑ l : Fin r, ∑ b : Fin d,
            -((p : ℤ_[p]) ^ 4 *
              (MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr l) F) *
                (∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
                  MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i))) * L b k)) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ by ring
      _ = ∑ b : Fin d, ∑ l : Fin r,
            -((p : ℤ_[p]) ^ 4 *
              (MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr l) F) *
                (∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
                  MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i))) * L b k)) :=
          Finset.sum_comm
      _ = ∑ b : Fin d, -((p : ℤ_[p]) ^ 4 *
            ((∑ l : Fin r, MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inr l) F) *
              ∑ i : Fin r, MvPolynomial.eval w (Hinv l i) *
                MvPolynomial.eval w (MvPolynomial.pderiv (Sum.inl b) (h i))) * L b k)) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]

/-- Quotient-rule linear coefficient of `W' a = aeval W (P_y a) * gInv ^ m` via `jacNumPoly`. -/
private lemma coeff_single_one_transition {p : ℕ} [Fact p.Prime] {d₀ d r d' : ℕ}
    (h : Fin r → MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
    (Hinv : Fin r → Fin r → MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
    (P_y : Fin d' → MvPolynomial (Fin d ⊕ Fin r) ℤ_[p])
    (g : MvPolynomial (Fin d ⊕ Fin r) ℤ_[p]) (m : ℕ)
    (W : Fin d ⊕ Fin r → MvPowerSeries (Fin d₀) ℤ_[p])
    (L : Matrix (Fin d) (Fin d₀) ℤ_[p])
    (hW_rel : ∀ i, MvPolynomial.aeval W (h i) = 0)
    (hHinv : ∀ i j : Fin r,
      ∑ l : Fin r, MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t)) (Hinv i l) *
        MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t))
          (MvPolynomial.pderiv (Sum.inr j) (h l)) = if i = j then 1 else 0)
    (hW_lin : ∀ (b : Fin d) (k : Fin d₀),
      MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inl b)) = (p : ℤ_[p]) ^ 4 * L b k)
    (u : ℤ_[p]ˣ)
    (hu : MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t)) g = (u : ℤ_[p]))
    (gInv : MvPowerSeries (Fin d₀) ℤ_[p])
    (hgInv : MvPolynomial.aeval W g * gInv = 1)
    (a : Fin d') (k : Fin d₀) :
    MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W (P_y a) * gInv ^ m) =
      (p : ℤ_[p]) ^ 4 * ∑ b : Fin d,
        (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m + 1) *
          MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (W t))
            (jacNumPoly h Hinv P_y g m a b)) * L b k := by
  let w : Fin d ⊕ Fin r → ℤ_[p] := fun t ↦ MvPowerSeries.constantCoeff (W t)
  let Q : MvPowerSeries (Fin d₀) ℤ_[p] := MvPolynomial.aeval W (P_y a) * gInv ^ m
  have hQmul : Q * MvPolynomial.aeval W g ^ m = MvPolynomial.aeval W (P_y a) := by
    dsimp only [Q]
    rw [mul_assoc, ← mul_pow, mul_comm gInv, hgInv, one_pow, mul_one]
  have hc_g : MvPowerSeries.constantCoeff (MvPolynomial.aeval W g) = (u : ℤ_[p]) := by
    rw [constantCoeff_aeval]; exact hu
  have hc_gInv : MvPowerSeries.constantCoeff gInv = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
    have h1 := congrArg MvPowerSeries.constantCoeff hgInv
    rw [map_mul, map_one, hc_g] at h1
    calc MvPowerSeries.constantCoeff gInv
        = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((u : ℤ_[p]) * MvPowerSeries.constantCoeff gInv) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [h1, mul_one]
  have hc_Q : MvPowerSeries.constantCoeff Q =
      MvPolynomial.eval w (P_y a) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ m := by
    dsimp only [Q]
    rw [map_mul, map_pow, constantCoeff_aeval, hc_gInv]
  have hlin := congrArg (MvPowerSeries.coeff (Finsupp.single k 1)) hQmul
  rw [coeff_single_one_mul, coeff_single_one_pow, map_pow, hc_g, hc_Q] at hlin
  -- Multiply both sides by `(u : ℤ_[p])`.
  have hlin_u := congrArg ((u : ℤ_[p]) * ·) hlin
  have hterm1 :
      (u : ℤ_[p]) * ((MvPolynomial.eval w (P_y a) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ m) *
        m • ((u : ℤ_[p]) ^ (m - 1) *
          MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W g))) =
      m • (MvPolynomial.eval w (P_y a) *
        MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W g)) := by
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      have hinv_cancel :
          (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m' + 1) * (u : ℤ_[p]) ^ m' = 1 := by
        have hup : (u : ℤ_[p]) * (u : ℤ_[p]) ^ m' = (u : ℤ_[p]) ^ (m' + 1) := (pow_succ' _ _).symm
        calc (u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m' + 1) * (u : ℤ_[p]) ^ m'
            = ((u : ℤ_[p]) * (u : ℤ_[p]) ^ m') * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m' + 1) := by
              rw [mul_right_comm]
          _ = (u : ℤ_[p]) ^ (m' + 1) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m' + 1) := by rw [hup]
          _ = ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) ^ (m' + 1) := (mul_pow _ _ _).symm
          _ = 1 := by rw [Units.mul_inv, one_pow]
      calc (u : ℤ_[p]) * (MvPolynomial.eval w (P_y a) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m' + 1) *
            ((↑(m' + 1) : ℤ_[p]) * ((u : ℤ_[p]) ^ m' *
              MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W g))))
          = ((u : ℤ_[p]) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m' + 1) * (u : ℤ_[p]) ^ m') *
              ((↑(m' + 1) : ℤ_[p]) * (MvPolynomial.eval w (P_y a) *
                MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W g))) := by ring
        _ = (↑(m' + 1) : ℤ_[p]) * (MvPolynomial.eval w (P_y a) *
              MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W g)) := by
          rw [hinv_cancel, one_mul]
  rw [mul_add, hterm1] at hlin_u
  have hQ_eq :
      MvPowerSeries.coeff (Finsupp.single k 1) Q * (u : ℤ_[p]) ^ (m + 1) =
        (u : ℤ_[p]) * MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W (P_y a)) -
          m • (MvPolynomial.eval w (P_y a) *
            MvPowerSeries.coeff (Finsupp.single k 1) (MvPolynomial.aeval W g)) := by
    have hpow : (u : ℤ_[p]) * (MvPowerSeries.coeff (Finsupp.single k 1) Q * (u : ℤ_[p]) ^ m) =
        MvPowerSeries.coeff (Finsupp.single k 1) Q * (u : ℤ_[p]) ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [hpow] at hlin_u
    exact eq_sub_of_add_eq' hlin_u
  rw [coeff_single_one_aeval_implDeriv h Hinv W L hW_rel hHinv hW_lin (P_y a) k,
    coeff_single_one_aeval_implDeriv h Hinv W L hW_rel hHinv hW_lin g k] at hQ_eq
  have hrhs_eq :
      (u : ℤ_[p]) * ((p : ℤ_[p]) ^ 4 * ∑ b : Fin d,
          MvPolynomial.eval w (implDeriv h Hinv (P_y a) b) * L b k) -
        m • (MvPolynomial.eval w (P_y a) * ((p : ℤ_[p]) ^ 4 * ∑ b : Fin d,
          MvPolynomial.eval w (implDeriv h Hinv g b) * L b k)) =
      (p : ℤ_[p]) ^ 4 * ∑ b : Fin d,
        MvPolynomial.eval w (jacNumPoly h Hinv P_y g m a b) * L b k := by
    have hgu : MvPolynomial.eval w g = (u : ℤ_[p]) := hu
    simp only [jacNumPoly_def, map_sub, map_mul, hgu, sub_mul, Finset.sum_sub_distrib,
      mul_sub, Finset.mul_sum, nsmul_eq_mul, map_natCast]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ by ring
    · refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hrhs_eq] at hQ_eq
  have hmul_inv := congrArg (· * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m + 1)) hQ_eq
  have hlhs_simp :
      MvPowerSeries.coeff (Finsupp.single k 1) Q * (u : ℤ_[p]) ^ (m + 1) *
        ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m + 1) =
      MvPowerSeries.coeff (Finsupp.single k 1) Q := by
    rw [mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [hlhs_simp] at hmul_inv
  rw [hmul_inv, mul_comm _ (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m + 1)), ← mul_assoc,
    mul_comm (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (m + 1)) ((p : ℤ_[p]) ^ 4), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ by ring

/-! ### 3. Pure $p$-adic smooth étale atlas and return-time theorem -/

/-- A complete finite $p$-adic smooth étale atlas over `ℤ_[p]` with polynomial transitions and
ideal-membership witnesses for the submersive Jacobian, partition of unity, relation pullback,
and transition Jacobian invertibility identities. -/
structure PadicAtlas (p : ℕ) [Fact p.Prime] where
  /-- Number of charts in the finite $p$-adic atlas. -/
  M : ℕ
  /-- Relative dimension (number of free coordinates) on each chart `α`. -/
  d : Fin M → ℕ
  /-- Codimension (number of dependent coordinates and relations) on each chart `α`. -/
  r : Fin M → ℕ
  /-- Defining polynomial relations over `ℤ_[p]` for each chart `α`. -/
  h : ∀ α : Fin M, Fin (r α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p]
  /-- Polynomial matrix inverse to the `z`-Jacobian of `h α` modulo `(h α)`. -/
  Hinv : ∀ α : Fin M, Fin (r α) → Fin (r α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p]
  /-- Number of transition edges outgoing from each chart `α`. -/
  E : Fin M → ℕ
  /-- Target chart index for each transition edge `(α, e)`. -/
  β : ∀ α : Fin M, Fin (E α) → Fin M
  dEq : ∀ (α : Fin M) (e : Fin (E α)), d (β α e) = d α
  /-- Common denominator exponent in the rational transition formula `P / g ^ m`. -/
  m : ∀ (α : Fin M), Fin (E α) → ℕ
  /-- Transition denominator polynomial defining the basic open for edge `(α, e)`. -/
  g : ∀ (α : Fin M), Fin (E α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p]
  /-- Partition-of-unity coefficient polynomial witnessing `∑ c_e g_e ≡ 1` modulo `(h α)`. -/
  c : ∀ (α : Fin M), Fin (E α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p]
  /-- Transition numerator polynomials pulling back coordinates of `β α e` along `(α, e)`. -/
  P : ∀ (α : Fin M) (e : Fin (E α)),
    Fin (d (β α e)) ⊕ Fin (r (β α e)) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p]
  /-- Annihilating power of `g` clearing the homogenized pullback relations modulo `(h α)`. -/
  relN : ∀ (α : Fin M), Fin (E α) → ℕ
  /-- Denominator power of `g` in the cleared Jacobian-inverse identity. -/
  jacQ : ∀ (α : Fin M), Fin (E α) → ℕ
  /-- Annihilating power of `g` clearing the Jacobian-inverse identity modulo `(h α)`. -/
  jacN : ∀ (α : Fin M), Fin (E α) → ℕ
  /-- Polynomial numerator matrix inverse to the implicit Jacobian `jacNumPoly` along `(α, e)`. -/
  Mpoly : ∀ (α : Fin M), Fin (E α) →
    Fin (d α) → Fin (d α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p]
  Hinv_mul : ∀ (α : Fin M) (i j : Fin (r α)),
    ∃ q : Fin (r α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p],
      ∑ k : Fin (r α), Hinv α i k * MvPolynomial.pderiv (Sum.inr j) (h α k) -
        (if i = j then 1 else 0) = ∑ l : Fin (r α), q l * h α l
  part_unity : ∀ α : Fin M,
    ∃ q : Fin (r α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p],
      ∑ e : Fin (E α), c α e * g α e - 1 = ∑ l : Fin (r α), q l * h α l
  rel_eq : ∀ (α : Fin M) (e : Fin (E α)) (i : Fin (r (β α e))),
    ∃ q : Fin (r α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p],
      g α e ^ relN α e * homogEval (h (β α e) i) (P α e) (g α e) (m α e) =
        ∑ l : Fin (r α), q l * h α l
  jac_inv_eq : ∀ (α : Fin M) (e : Fin (E α)) (a k : Fin (d α)),
    ∃ q : Fin (r α) → MvPolynomial (Fin (d α) ⊕ Fin (r α)) ℤ_[p],
      g α e ^ jacN α e *
        (∑ b : Fin (d α), Mpoly α e a b *
          jacNumPoly (h α) (Hinv α) (fun j ↦ P α e (Sum.inl ((dEq α e).symm ▸ j)))
            (g α e) (m α e) b k -
          (if a = k then g α e ^ jacQ α e else 0)) =
        ∑ l : Fin (r α), q l * h α l

namespace PadicAtlas

variable {p : ℕ} [Fact p.Prime] (A : PadicAtlas p)

/-- A chart-and-coordinate state `(α, w)` of a `PadicAtlas`. -/
abbrev State : Type :=
  Σ α : Fin A.M, (Fin (A.d α) ⊕ Fin (A.r α) → ℤ_[p])

/-- A state `(α, w)` is valid if `w` satisfies the chart relations `h α i = 0`. -/
@[expose] def Valid (st : A.State) : Prop :=
  ∀ i : Fin (A.r st.1), MvPolynomial.eval st.2 (A.h st.1 i) = 0

/-- The subtype of valid chart-and-coordinate states of a `PadicAtlas`. -/
abbrev ValidState : Type := {st : A.State // A.Valid st}

private lemma exists_good_edge {α : Fin A.M} {w : Fin (A.d α) ⊕ Fin (A.r α) → ℤ_[p]}
    (hw : ∀ i, MvPolynomial.eval w (A.h α i) = 0) :
    ∃ e : Fin (A.E α),
      MvPolynomial.eval (fun k ↦ PadicInt.toZModPow 1 (w k))
        (MvPolynomial.map (PadicInt.toZModPow 1) (A.g α e)) ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨q, hq⟩ := A.part_unity α
  have hev := congrArg (MvPolynomial.eval w) hq
  simp only [map_sub, map_sum, map_mul, map_one, hw, mul_zero, Finset.sum_const_zero,
    sub_eq_zero] at hev
  have hmod := congrArg (PadicInt.toZModPow 1) hev
  rw [map_sum, map_one] at hmod
  have hzero : ∑ e : Fin (A.E α),
      PadicInt.toZModPow 1 (MvPolynomial.eval w (A.c α e) * MvPolynomial.eval w (A.g α e)) = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [map_mul]
    have hg : PadicInt.toZModPow 1 (MvPolynomial.eval w (A.g α e)) = 0 := by
      have hcomm : PadicInt.toZModPow 1 (MvPolynomial.eval w (A.g α e)) =
          MvPolynomial.eval (fun k ↦ PadicInt.toZModPow 1 (w k))
            (MvPolynomial.map (PadicInt.toZModPow 1) (A.g α e)) :=
        map_eval_eq_eval_map (PadicInt.toZModPow 1) w (A.g α e)
      rw [hcomm]; exact hno e
    rw [hg, mul_zero]
  rw [hzero] at hmod
  have hp1 : 1 < p ^ 1 := by simpa using (Fact.out : p.Prime).one_lt
  have : Nontrivial (ZMod (p ^ 1)) := ZMod.nontrivial_iff.mpr (ne_of_gt hp1)
  exact zero_ne_one hmod

private noncomputable def edgeOf (α : Fin A.M)
    (wbar : Fin (A.d α) ⊕ Fin (A.r α) → ZMod (p ^ 1))
    (h : ∃ e : Fin (A.E α),
      MvPolynomial.eval wbar (MvPolynomial.map (PadicInt.toZModPow 1) (A.g α e)) ≠ 0) :
    Fin (A.E α) :=
  Classical.choose h

/-- Canonical transition edge selected by `st` depending only on `st` modulo `p`. -/
noncomputable def edgeOfState (st : A.ValidState) : Fin (A.E st.1.1) :=
  A.edgeOf st.1.1 (fun k ↦ PadicInt.toZModPow 1 (st.1.2 k)) (A.exists_good_edge st.2)

/-- The transition denominator `g` along `edgeOfState st` evaluates to a unit in `ℤ_[p]`. -/
theorem isUnit_eval_g_edgeOfState (st : A.ValidState) :
    IsUnit (MvPolynomial.eval st.1.2 (A.g st.1.1 (A.edgeOfState st))) := by
  rw [padicInt_isUnit_iff_toZModPow_one_ne_zero]
  have hcomm : PadicInt.toZModPow 1 (MvPolynomial.eval st.1.2 (A.g st.1.1 (A.edgeOfState st))) =
      MvPolynomial.eval (fun k ↦ PadicInt.toZModPow 1 (st.1.2 k))
        (MvPolynomial.map (PadicInt.toZModPow 1) (A.g st.1.1 (A.edgeOfState st))) :=
    map_eval_eq_eval_map (PadicInt.toZModPow 1) st.1.2 (A.g st.1.1 (A.edgeOfState st))
  rw [hcomm]
  exact Classical.choose_spec (A.exists_good_edge st.2)

private lemma eval_h_step_eq_zero {α : Fin A.M} {w : Fin (A.d α) ⊕ Fin (A.r α) → ℤ_[p]}
    (hw : ∀ i, MvPolynomial.eval w (A.h α i) = 0)
    (e : Fin (A.E α)) (u : ℤ_[p]ˣ) (hu : MvPolynomial.eval w (A.g α e) = (u : ℤ_[p]))
    (i : Fin (A.r (A.β α e))) :
    MvPolynomial.eval
      (fun k ↦ MvPolynomial.eval w (A.P α e k) * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.m α e)
      (A.h (A.β α e) i) = 0 := by
  obtain ⟨q, hq⟩ := A.rel_eq α e i
  have hev := congrArg (MvPolynomial.eval w) hq
  simp only [map_mul, map_pow, map_sum, hw, mul_zero, Finset.sum_const_zero] at hev
  have hhom := aeval_homogEval (A.h (A.β α e) i) (A.P α e) (A.g α e) (A.m α e) w u
    (by simpa [MvPolynomial.aeval_eq_eval] using hu)
  simp only [MvPolynomial.aeval_eq_eval] at hhom
  rw [hu, hhom] at hev
  have hunit : IsUnit ((u : ℤ_[p]) ^ A.relN α e *
      (u : ℤ_[p]) ^ (A.m α e * (A.h (A.β α e) i).totalDegree)) :=
    (u.isUnit.pow _).mul (u.isUnit.pow _)
  rw [← mul_assoc] at hev
  exact hunit.mul_right_eq_zero.mp hev

/-- One step of the deterministic $p$-adic atlas endomorphism on `ValidState`. -/
noncomputable def step (st : A.ValidState) : A.ValidState :=
  let α := st.1.1
  let e := A.edgeOfState st
  let hu := A.isUnit_eval_g_edgeOfState st
  ⟨⟨A.β α e,
    fun k ↦ MvPolynomial.eval st.1.2 (A.P α e k) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.m α e⟩,
    fun i ↦ A.eval_h_step_eq_zero st.2 e hu.unit hu.unit_spec.symm i⟩


/-- Explicit formula for the chart and coordinates of `A.step st`. -/
theorem step_val (st : A.ValidState) :
    (A.step st).1 =
      ⟨A.β st.1.1 (A.edgeOfState st),
        fun k ↦ MvPolynomial.eval st.1.2 (A.P st.1.1 (A.edgeOfState st) k) *
          (((A.isUnit_eval_g_edgeOfState st).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^
            A.m st.1.1 (A.edgeOfState st)⟩ := by rfl

/-- The chart index of `A.step st` is `A.β st.1.1 (A.edgeOfState st)`. -/
@[simp]
theorem step_val_fst (st : A.ValidState) :
    (A.step st).1.1 = A.β st.1.1 (A.edgeOfState st) := by rfl

private def SameMod (k : ℕ) (s₁ s₂ : A.State) : Prop :=
  ∃ hα : s₁.1 = s₂.1,
    ∀ t : Fin (A.d s₁.1) ⊕ Fin (A.r s₁.1),
      PadicInt.toZModPow k (s₁.2 t) = PadicInt.toZModPow k (s₂.2 (hα ▸ t))

private lemma step_sameMod_seven {s₁ s₂ : A.ValidState}
    (h : A.SameMod 7 s₁.1 s₂.1) : A.SameMod 7 (A.step s₁).1 (A.step s₂).1 := by
  obtain ⟨⟨α₁, w₁⟩, hw₁⟩ := s₁
  obtain ⟨⟨α₂, w₂⟩, hw₂⟩ := s₂
  obtain ⟨hα, hmod⟩ := h
  dsimp only at hα hmod
  subst hα
  have hmod1 : (fun t ↦ PadicInt.toZModPow 1 (w₁ t)) = (fun t ↦ PadicInt.toZModPow 1 (w₂ t)) := by
    funext t
    exact padicInt_toZModPow_one_of_seven (hmod t)
  have he : A.edgeOfState ⟨⟨α₁, w₁⟩, hw₁⟩ = A.edgeOfState ⟨⟨α₁, w₂⟩, hw₂⟩ := by
    simp only [edgeOfState, hmod1]
  refine ⟨by simp [step, he], fun t ↦ ?_⟩
  simp only [step]
  -- Transport along `he`.
  let e := A.edgeOfState ⟨⟨α₁, w₁⟩, hw₁⟩
  have he2 : A.edgeOfState ⟨⟨α₁, w₂⟩, hw₂⟩ = e := he.symm
  have hpoly_mod : ∀ Q : MvPolynomial (Fin (A.d α₁) ⊕ Fin (A.r α₁)) ℤ_[p],
      PadicInt.toZModPow 7 (MvPolynomial.eval w₁ Q) =
        PadicInt.toZModPow 7 (MvPolynomial.eval w₂ Q) := by
    intro Q
    have h1 : PadicInt.toZModPow 7 (MvPolynomial.eval w₁ Q) =
        MvPolynomial.eval (fun x ↦ PadicInt.toZModPow 7 (w₁ x))
          (MvPolynomial.map (PadicInt.toZModPow 7) Q) :=
      map_eval_eq_eval_map (PadicInt.toZModPow 7) w₁ Q
    have h2 : PadicInt.toZModPow 7 (MvPolynomial.eval w₂ Q) =
        MvPolynomial.eval (fun x ↦ PadicInt.toZModPow 7 (w₂ x))
          (MvPolynomial.map (PadicInt.toZModPow 7) Q) :=
      map_eval_eq_eval_map (PadicInt.toZModPow 7) w₂ Q
    rw [h1, h2]
    congr 1
    congr 1
    funext x
    exact hmod x
  -- Rewrite `edgeOfState` on RHS to `e`.
  have hrhs_eq :
      ∀ (e' : Fin (A.E α₁)) (he' : e = e')
        (hβ : A.β α₁ e = A.β α₁ e')
        (hu' : IsUnit (MvPolynomial.eval w₂ (A.g α₁ e'))),
        PadicInt.toZModPow 7
          (MvPolynomial.eval w₁ (A.P α₁ e t) *
            (((A.isUnit_eval_g_edgeOfState ⟨⟨α₁, w₁⟩, hw₁⟩).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^
              A.m α₁ e) =
        PadicInt.toZModPow 7
          (MvPolynomial.eval w₂ (A.P α₁ e' (hβ ▸ t)) *
            ((hu'.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.m α₁ e') := by
    rintro _ rfl _ hu'
    rw [map_mul, map_mul, map_pow, map_pow, hpoly_mod (A.P α₁ e t)]
    congr 2
    apply padicInt_toZModPow_inv_eq 7
    rw [(A.isUnit_eval_g_edgeOfState ⟨⟨α₁, w₁⟩, hw₁⟩).unit_spec, hu'.unit_spec]
    exact hpoly_mod (A.g α₁ e)
  exact hrhs_eq (A.edgeOfState ⟨⟨α₁, w₂⟩, hw₂⟩) he2.symm (congrArg (A.β α₁) he2.symm)
    (A.isUnit_eval_g_edgeOfState ⟨⟨α₁, w₂⟩, hw₂⟩)

private lemma iterate_step_sameMod_seven (n : ℕ) {s₁ s₂ : A.ValidState}
    (h : A.SameMod 7 s₁.1 s₂.1) :
    A.SameMod 7 ((A.step^[n] s₁)).1 ((A.step^[n] s₂)).1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact A.step_sameMod_seven ih

/-- **Core $p$-adic atlas return-time theorem**: for any starting point `st₀ : A.ValidState`
and any finite polynomial test families `Z α : Fin (sZ α) → MvPolynomial _ ℤ_[p]`,
the set of times `n : ℕ` where `step^[n] st₀` vanishes on `Z` is a finite union of
arithmetic progressions. -/
theorem isFiniteUnionArithProg_returnTime
    (st₀ : A.ValidState)
    (sZ : Fin A.M → ℕ)
    (Z : ∀ α : Fin A.M, Fin (sZ α) → MvPolynomial (Fin (A.d α) ⊕ Fin (A.r α)) ℤ_[p]) :
    AlgebraicGeometry.IsFiniteUnionArithProg
      {n : ℕ | ∀ a : Fin (sZ ((A.step^[n] st₀).1.1)),
        MvPolynomial.eval ((A.step^[n] st₀).1.2) (Z ((A.step^[n] st₀).1.1) a) = 0} := by
  classical
  -- Step 1: Pigeonhole mod `p ^ 7` to find `n₀ < n₁` with `SameMod 7`.
  let ModState : Type :=
    Σ α : Fin A.M, (Fin (A.d α) ⊕ Fin (A.r α) → ZMod (p ^ 7))
  have : NeZero (p ^ 7) := ⟨pow_ne_zero 7 (Fact.out : p.Prime).ne_zero⟩
  have : Finite ModState := inferInstance
  let proj : ℕ → ModState := fun n ↦
    ⟨(A.step^[n] st₀).1.1, fun t ↦ PadicInt.toZModPow 7 ((A.step^[n] st₀).1.2 t)⟩
  obtain ⟨a₀, b₀, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite proj
  obtain ⟨n₀, n₁, hlt, heq'⟩ : ∃ n₀ n₁ : ℕ, n₀ < n₁ ∧ proj n₀ = proj n₁ := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a₀, b₀, h, heq⟩
    · exact ⟨b₀, a₀, h, heq.symm⟩
  let m : ℕ := n₁ - n₀
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hlt
  have hsame₀ : A.SameMod 7 (A.step^[n₀] st₀).1 (A.step^[n₀ + m] st₀).1 := by
    have hn₁ : n₀ + m = n₁ := Nat.add_sub_cancel' (le_of_lt hlt)
    rw [hn₁]
    have hα : (A.step^[n₀] st₀).1.1 = (A.step^[n₁] st₀).1.1 :=
      congrArg (fun x : ModState ↦ x.1) heq'
    refine ⟨hα, fun t ↦ ?_⟩
    have h2 := Sigma.ext_iff.mp heq' |>.2
    have hfn : ∀ (α₁ α₂ : Fin A.M) (h : α₁ = α₂)
        (f₁ : Fin (A.d α₁) ⊕ Fin (A.r α₁) → ZMod (p ^ 7))
        (f₂ : Fin (A.d α₂) ⊕ Fin (A.r α₂) → ZMod (p ^ 7))
        (x : Fin (A.d α₁) ⊕ Fin (A.r α₁)),
        HEq f₁ f₂ → f₁ x = f₂ (h ▸ x) := by
      rintro α _ rfl f₁ f₂ x hheq
      cases eq_of_heq hheq
      rfl
    exact hfn _ _ hα _ _ t h2
  -- Step 2: Reduce to showing each residue class `r < m` after `n₀` is a finite union of APs.
  let S : Set ℕ :=
    {n : ℕ | ∀ a : Fin (sZ ((A.step^[n] st₀).1.1)),
      MvPolynomial.eval ((A.step^[n] st₀).1.2) (Z ((A.step^[n] st₀).1.1) a) = 0}
  have hsplit : S = (S ∩ Set.Iio n₀) ∪ ((fun t ↦ 1 * t + n₀) '' {t : ℕ | t + n₀ ∈ S}) := by
    ext n
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_image, Set.mem_ofPred_eq,
      one_mul]
    constructor
    · intro hn
      by_cases hlt_n : n < n₀
      · exact Or.inl ⟨hn, hlt_n⟩
      · exact Or.inr ⟨n - n₀, by rwa [Nat.sub_add_cancel (not_lt.mp hlt_n)],
          Nat.sub_add_cancel (not_lt.mp hlt_n)⟩
    · rintro (⟨hn, _⟩ | ⟨t, ht, rfl⟩)
      · exact hn
      · exact ht
  change AlgebraicGeometry.IsFiniteUnionArithProg S
  rw [hsplit]
  refine AlgebraicGeometry.IsFiniteUnionArithProg.union
    (AlgebraicGeometry.IsFiniteUnionArithProg.of_finite
      ((Set.finite_Iio n₀).subset Set.inter_subset_right)) ?_
  refine AlgebraicGeometry.IsFiniteUnionArithProg.image_mul_add ?_ 1 n₀
  refine AlgebraicGeometry.IsFiniteUnionArithProg.of_forall_mod hm_pos fun r _ ↦ ?_
  -- Step 3: Fix `r < m`, let `st_* := step^[n₀ + r] st₀`, and build the `m`-step scaled arc.
  let stStar : A.ValidState := A.step^[n₀ + r] st₀
  have hsame_r : A.SameMod 7 stStar.1 (A.step^[m] stStar).1 := by
    have h1 : A.step^[m] stStar = A.step^[r] (A.step^[n₀ + m] st₀) := by
      change A.step^[m] (A.step^[n₀ + r] st₀) = A.step^[r] (A.step^[n₀ + m] st₀)
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
      congr 1; omega
    have h2 : stStar = A.step^[r] (A.step^[n₀] st₀) := by
      change A.step^[n₀ + r] st₀ = A.step^[r] (A.step^[n₀] st₀)
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [h1, h2]
    exact A.iterate_step_sameMod_seven r hsame₀
  let αStar : Fin A.M := stStar.1.1
  let dStar : ℕ := A.d αStar
  let rStar : ℕ := A.r αStar
  let wStar : Fin dStar ⊕ Fin rStar → ℤ_[p] := stStar.1.2
  let yStar : Fin dStar → ℤ_[p] := fun a ↦ wStar (Sum.inl a)
  let zStar : Fin rStar → ℤ_[p] := fun l ↦ wStar (Sum.inr l)
  have hwStar_eq : Sum.elim yStar zStar = wStar := by
    funext t; cases t <;> rfl
  -- Apply multivariate `p`-adic IFT at `(αStar, wStar)`.
  let JinvStar : Matrix (Fin rStar) (Fin rStar) ℤ_[p] :=
    Matrix.of fun i l ↦ MvPolynomial.eval wStar (A.Hinv αStar i l)
  have hJStar : JinvStar * Matrix.of (fun l j ↦
      MvPolynomial.eval (Sum.elim yStar zStar)
        (MvPolynomial.pderiv (Sum.inr j) (A.h αStar l))) = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [JinvStar, Matrix.of_apply, hwStar_eq]
    obtain ⟨q, hq⟩ := A.Hinv_mul αStar i j
    have hw_valid : ∀ l, MvPolynomial.eval wStar (A.h αStar l) = 0 := stStar.2
    have hev := congrArg (MvPolynomial.eval wStar) hq
    simp only [map_sub, map_sum, map_mul, hw_valid, mul_zero, Finset.sum_const_zero,
      sub_eq_zero] at hev
    rw [hev]
    split_ifs <;> simp
  obtain ⟨ZStar, hZStar_sc, hZStar_c, hZStar_rel, _, hZStar_uniq⟩ :=
    exists_implicit_scaledSeries 4 (by decide) (A.h αStar) yStar zStar
      (fun i ↦ by rw [hwStar_eq]; exact stStar.2 i) JinvStar hJStar
  -- Define the `j`-step orbit states recursively so `s (j + 1) = A.step (s j)` is definitional.
  let s : ℕ → A.ValidState := Nat.rec stStar (fun _ prev ↦ A.step prev)
  have hs_eq : ∀ j, s j = A.step^[j] stStar := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change A.step (s j) = A.step^[j + 1] stStar
      rw [ih, Function.iterate_succ_apply']
  -- Dimension equality along the path `s j`.
  have hd_path : ∀ j, A.d (s j).1.1 = dStar := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (A.dEq (s j).1.1 (A.edgeOfState (s j))).trans ih
  -- Bundle the inductive step data for `j = 0, 1, ..., m`.
  let StepData (j : ℕ) : Prop :=
    ∃ (W : Fin (A.d (s j).1.1) ⊕ Fin (A.r (s j).1.1) → MvPowerSeries (Fin dStar) ℤ_[p])
      (L Minv : Matrix (Fin dStar) (Fin dStar) ℤ_[p]),
      (∀ t, IsScaledSeries 4 (W t)) ∧
      (∀ t, MvPowerSeries.constantCoeff (W t) = (s j).1.2 t) ∧
      (∀ i, MvPolynomial.aeval W (A.h (s j).1.1 i) = 0) ∧
      Minv * L = 1 ∧
      (∀ a k : Fin dStar,
        MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inl ((hd_path j).symm ▸ a))) =
          (p : ℤ_[p]) ^ 4 * L a k) ∧
      (∀ u : Fin dStar → ℤ_[p],
        let W0 : Fin dStar ⊕ Fin rStar → MvPowerSeries (Fin dStar) ℤ_[p] :=
          Sum.elim (fun a ↦ MvPowerSeries.C (yStar a) +
            MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X a) ZStar
        let stU : A.ValidState :=
          ⟨⟨αStar, fun t ↦ evalScaled (W0 t) u⟩, fun i ↦ by
            have h0 := congrArg (fun F ↦ evalScaled F u) (hZStar_rel i)
            rw [evalScaled_zero, evalScaled_aeval_sum (by decide : 1 ≤ 4) (A.h αStar i) W0
              (fun t ↦ by
                cases t with
                | inl a =>
                  exact (isScaledSeries_C (yStar a)).add (isScaledSeries_pow_mul_X a)
                | inr l => exact hZStar_sc l) u] at h0
            exact h0⟩
        (⟨(s j).1.1, fun t ↦ evalScaled (W t) u⟩ : A.State) = (A.step^[j] stU).1)
  have hStepData : ∀ j : ℕ, StepData j := by
    intro j
    induction j with
    | zero =>
      let W0 : Fin dStar ⊕ Fin rStar → MvPowerSeries (Fin dStar) ℤ_[p] :=
        Sum.elim (fun a ↦ MvPowerSeries.C (yStar a) +
          MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X a) ZStar
      refine ⟨W0, 1, 1, ?_, ?_, hZStar_rel, one_mul 1, ?_, ?_⟩
      · intro t
        cases t with
        | inl a => exact (isScaledSeries_C (yStar a)).add (isScaledSeries_pow_mul_X a)
        | inr l => exact hZStar_sc l
      · intro t
        cases t with
        | inl a =>
          dsimp only [W0, Sum.elim_inl]
          rw [map_add, map_mul, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X,
            mul_zero, add_zero]
          rfl
        | inr l =>
          dsimp only [W0, Sum.elim_inr]
          exact hZStar_c l
      · intro a k
        have hcast : (hd_path 0).symm ▸ a = a := rfl
        rw [hcast]
        dsimp only [W0, Sum.elim_inl]
        rw [map_add, MvPowerSeries.coeff_C,
          ite_eq_right_iff.mpr (by simp [Finsupp.single_eq_zero]), zero_add,
          MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X, Matrix.one_apply]
        by_cases hak : a = k
        · subst hak; simp
        · have hne : Finsupp.single k 1 ≠ Finsupp.single a 1 := fun h ↦
            hak (by
              have := congrArg (fun f : Fin dStar →₀ ℕ ↦ f a) h
              simp [hak] at this)
          simp [hak, hne]
      · intro u
        rfl
    | succ j ih =>
      obtain ⟨Wj, Lj, Minvj, hWj_sc, hWj_c, hWj_rel, hMinvj, hWj_lin, hWj_ev⟩ := ih
      let αj := (s j).1.1
      let ej := A.edgeOfState (s j)
      let huj : IsUnit (MvPolynomial.eval (s j).1.2 (A.g αj ej)) :=
        A.isUnit_eval_g_edgeOfState (s j)
      let gSer : MvPowerSeries (Fin dStar) ℤ_[p] := MvPolynomial.aeval Wj (A.g αj ej)
      have hgSer_sc : IsScaledSeries 4 gSer := isScaledSeries_aeval_sum (A.g αj ej) Wj hWj_sc
      have hgSer_c : MvPowerSeries.constantCoeff gSer = (huj.unit : ℤ_[p]) := by
        rw [constantCoeff_aeval, huj.unit_spec,
          show (fun t ↦ MvPowerSeries.constantCoeff (Wj t)) = (s j).1.2 from funext hWj_c]
      have hgSer_u : IsUnit (MvPowerSeries.constantCoeff gSer) := by
        rw [hgSer_c]; exact huj.unit.isUnit
      obtain ⟨gInv, hgInv_mul, hgInv_sc⟩ := hgSer_sc.exists_inv hgSer_u
      let Wnext : Fin (A.d (A.β αj ej)) ⊕ Fin (A.r (A.β αj ej)) → MvPowerSeries (Fin dStar) ℤ_[p] :=
        fun t ↦ MvPolynomial.aeval Wj (A.P αj ej t) * gInv ^ A.m αj ej
      -- Build the Jacobian `Jmat` and its inverse `Mmat` in `Matrix (Fin dStar) (Fin dStar) ℤ_[p]`.
      let hdj : A.d αj = dStar := hd_path j
      let P_y : Fin (A.d αj) → MvPolynomial (Fin (A.d αj) ⊕ Fin (A.r αj)) ℤ_[p] :=
        fun a ↦ A.P αj ej (Sum.inl ((A.dEq αj ej).symm ▸ a))
      let Jmat : Matrix (Fin dStar) (Fin dStar) ℤ_[p] :=
        Matrix.of fun a b ↦
          ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (A.m αj ej + 1) *
            MvPolynomial.eval (s j).1.2
              (jacNumPoly (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej)
                (hdj.symm ▸ a) (hdj.symm ▸ b))
      let Mmat : Matrix (Fin dStar) (Fin dStar) ℤ_[p] :=
        Matrix.of fun a b ↦
          (huj.unit : ℤ_[p]) ^ (A.m αj ej + 1) *
            ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.jacQ αj ej *
            MvPolynomial.eval (s j).1.2 (A.Mpoly αj ej (hdj.symm ▸ a) (hdj.symm ▸ b))
      have hMmat_Jmat : Mmat * Jmat = 1 := by
        apply Matrix.ext; intro a k
        rw [Matrix.mul_apply, Matrix.one_apply]
        simp only [Mmat, Jmat, Matrix.of_apply]
        have hsum_eq :
            ∑ b : Fin dStar,
              ((huj.unit : ℤ_[p]) ^ (A.m αj ej + 1) *
                ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.jacQ αj ej *
                MvPolynomial.eval (s j).1.2 (A.Mpoly αj ej (hdj.symm ▸ a) (hdj.symm ▸ b))) *
              (((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (A.m αj ej + 1) *
                MvPolynomial.eval (s j).1.2
                  (jacNumPoly (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej)
                    (hdj.symm ▸ b) (hdj.symm ▸ k))) =
            ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.jacQ αj ej *
              ∑ b : Fin (A.d αj),
                MvPolynomial.eval (s j).1.2 (A.Mpoly αj ej (hdj.symm ▸ a) b) *
                MvPolynomial.eval (s j).1.2
                  (jacNumPoly (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej)
                    b (hdj.symm ▸ k)) := by
          have hpow1 : (huj.unit : ℤ_[p]) ^ (A.m αj ej + 1) *
              ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (A.m αj ej + 1) = 1 := by
            rw [← mul_pow, Units.mul_inv, one_pow]
          have hterm : ∀ b : Fin dStar,
              ((huj.unit : ℤ_[p]) ^ (A.m αj ej + 1) *
                ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.jacQ αj ej *
                MvPolynomial.eval (s j).1.2 (A.Mpoly αj ej (hdj.symm ▸ a) (hdj.symm ▸ b))) *
              (((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (A.m αj ej + 1) *
                MvPolynomial.eval (s j).1.2
                  (jacNumPoly (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej)
                    (hdj.symm ▸ b) (hdj.symm ▸ k))) =
              ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.jacQ αj ej *
                (MvPolynomial.eval (s j).1.2 (A.Mpoly αj ej (hdj.symm ▸ a) (hdj.symm ▸ b)) *
                  MvPolynomial.eval (s j).1.2
                    (jacNumPoly (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej)
                      (hdj.symm ▸ b) (hdj.symm ▸ k))) := by
            intro b
            calc _ = ((huj.unit : ℤ_[p]) ^ (A.m αj ej + 1) *
                  ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ (A.m αj ej + 1)) *
                  (((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.jacQ αj ej *
                    (MvPolynomial.eval (s j).1.2 (A.Mpoly αj ej (hdj.symm ▸ a) (hdj.symm ▸ b)) *
                      MvPolynomial.eval (s j).1.2
                        (jacNumPoly (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej)
                          (hdj.symm ▸ b) (hdj.symm ▸ k)))) := by ring
              _ = _ := by rw [hpow1, one_mul]
          simp_rw [hterm, ← Finset.mul_sum]
          congr 1
          have hsum_cast : ∀ (d₁ : ℕ) (hd : d₁ = dStar) (f : Fin d₁ → ℤ_[p]),
              ∑ b : Fin dStar, f (hd.symm ▸ b) = ∑ b : Fin d₁, f b := by
            rintro _ rfl f; rfl
          exact hsum_cast (A.d αj) hdj (fun b ↦
            MvPolynomial.eval (s j).1.2 (A.Mpoly αj ej (hdj.symm ▸ a) b) *
              MvPolynomial.eval (s j).1.2
                (jacNumPoly (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej) b (hdj.symm ▸ k)))
        rw [hsum_eq]
        obtain ⟨q, hq⟩ := A.jac_inv_eq αj ej (hdj.symm ▸ a) (hdj.symm ▸ k)
        have hsj_valid : ∀ l, MvPolynomial.eval (s j).1.2 (A.h αj l) = 0 := (s j).2
        have hev := congrArg (MvPolynomial.eval (s j).1.2) hq
        simp only [map_mul, map_pow, map_sub, map_sum, hsj_valid, mul_zero,
          Finset.sum_const_zero] at hev
        have hunitN : IsUnit (MvPolynomial.eval (s j).1.2 (A.g αj ej) ^ A.jacN αj ej) :=
          huj.pow _
        have hsub0 := hunitN.mul_right_eq_zero.mp hev
        rw [sub_eq_zero] at hsub0
        rw [hsub0]
        by_cases hak : a = k
        · subst hak
          simp only [↓reduceIte, map_pow]
          trans ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.jacQ αj ej *
              ((huj.unit : ℤ_[p]) ^ A.jacQ αj ej)
          · congr 2
          · rw [← mul_pow, Units.inv_mul, one_pow]
        · have hne : (hdj.symm ▸ a : Fin (A.d αj)) ≠ (hdj.symm ▸ k : Fin (A.d αj)) := by
            have haux : ∀ (d₁ : ℕ) (hd : d₁ = dStar),
                (hd.symm ▸ a : Fin d₁) ≠ (hd.symm ▸ k : Fin d₁) := by
              rintro _ rfl; exact hak
            exact haux (A.d αj) hdj
          simp [hak, hne]
      -- Transport `Wnext` across `hs_succ j : s (j + 1) = A.step (s j)` (which is defeq!).
      refine ⟨Wnext, Jmat * Lj, Minvj * Mmat, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t
        exact (isScaledSeries_aeval_sum (A.P αj ej t) Wj hWj_sc).mul (hgInv_sc.pow _)
      · intro t
        dsimp only [Wnext]
        rw [map_mul, map_pow, constantCoeff_aeval]
        have hc_inv : MvPowerSeries.constantCoeff gInv = ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
          have h1 := congrArg MvPowerSeries.constantCoeff hgInv_mul
          rw [map_mul, map_one, hgSer_c] at h1
          calc MvPowerSeries.constantCoeff gInv
              = ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
                  ((huj.unit : ℤ_[p]) * MvPowerSeries.constantCoeff gInv) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
            _ = ((huj.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [h1, mul_one]
        rw [hc_inv]
        have hfun : (fun x ↦ MvPowerSeries.constantCoeff (Wj x)) = (s j).1.2 := funext hWj_c
        rw [hfun]
        rfl
      · intro i
        obtain ⟨q, hq⟩ := A.rel_eq αj ej i
        have hWj_rel' : ∀ l, MvPolynomial.aeval Wj (A.h αj l) = 0 := hWj_rel
        have haev := congrArg (MvPolynomial.aeval Wj) hq
        simp only [map_mul, map_pow, map_sum, hWj_rel', mul_zero, Finset.sum_const_zero] at haev
        let uSer : (MvPowerSeries (Fin dStar) ℤ_[p])ˣ :=
          ⟨gSer, gInv, hgInv_mul, by rw [mul_comm]; exact hgInv_mul⟩
        have hhom := aeval_homogEval (A.h (A.β αj ej) i) (A.P αj ej) (A.g αj ej) (A.m αj ej)
          Wj uSer rfl
        rw [hhom] at haev
        have huPow : IsUnit ((uSer : MvPowerSeries (Fin dStar) ℤ_[p]) ^ A.relN αj ej *
            (uSer : MvPowerSeries (Fin dStar) ℤ_[p]) ^
              (A.m αj ej * (A.h (A.β αj ej) i).totalDegree)) :=
          (uSer.isUnit.pow _).mul (uSer.isUnit.pow _)
        rw [← mul_assoc] at haev
        exact huPow.mul_right_eq_zero.mp haev
      · calc (Minvj * Mmat) * (Jmat * Lj)
            = Minvj * (Mmat * Jmat) * Lj := by simp [Matrix.mul_assoc]
          _ = Minvj * Lj := by rw [hMmat_Jmat, Matrix.mul_one]
          _ = 1 := hMinvj
      · intro a k
        have hHinv_j : ∀ i l : Fin (A.r αj),
            ∑ x : Fin (A.r αj),
              MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (Wj t)) (A.Hinv αj i x) *
                MvPolynomial.eval (fun t ↦ MvPowerSeries.constantCoeff (Wj t))
                  (MvPolynomial.pderiv (Sum.inr l) (A.h αj x)) = if i = l then 1 else 0 := by
          intro i l
          have hfun : (fun t ↦ MvPowerSeries.constantCoeff (Wj t)) = (s j).1.2 := funext hWj_c
          rw [hfun]
          obtain ⟨q, hq⟩ := A.Hinv_mul αj i l
          have hsj_valid : ∀ x, MvPolynomial.eval (s j).1.2 (A.h αj x) = 0 := (s j).2
          have hev := congrArg (MvPolynomial.eval (s j).1.2) hq
          simp only [map_sub, map_sum, map_mul, hsj_valid, mul_zero, Finset.sum_const_zero,
            sub_eq_zero] at hev
          rw [hev]; split_ifs <;> simp
        let Lj' : Matrix (Fin (A.d αj)) (Fin dStar) ℤ_[p] :=
          Matrix.of fun b c ↦ Lj (hdj ▸ b) c
        have hWj_lin' : ∀ (b : Fin (A.d αj)) (c : Fin dStar),
            MvPowerSeries.coeff (Finsupp.single c 1) (Wj (Sum.inl b)) =
              (p : ℤ_[p]) ^ 4 * Lj' b c := by
          intro b c
          have hcast : (hd_path j).symm ▸ (hdj ▸ b) = b := by
            have h1 : ∀ (d₁ : ℕ) (hd : d₁ = dStar) (x : Fin d₁),
                (hd.symm ▸ (hd ▸ x) : Fin d₁) = x := by rintro _ rfl x; rfl
            exact h1 (A.d αj) hdj b
          simpa [Lj', hcast] using hWj_lin (hdj ▸ b) c
        have hcast_next : ((hd_path (j + 1)).symm ▸ a : Fin (A.d (A.β αj ej))) =
            ((A.dEq αj ej).symm ▸ (hdj.symm ▸ a)) := by
          have h1 : ∀ (d₁ d₂ : ℕ) (h₁ : d₁ = d₂) (h₂ : d₂ = dStar) (h₃ : d₁ = dStar),
              (h₃.symm ▸ a : Fin d₁) = (h₁.symm ▸ (h₂.symm ▸ a)) := by
            rintro d₁ _ rfl rfl _; rfl
          exact h1 _ _ (A.dEq αj ej) hdj (hd_path (j + 1))
        have hWnext_eq : Wnext (Sum.inl ((hd_path (j + 1)).symm ▸ a)) =
            MvPolynomial.aeval Wj (P_y (hdj.symm ▸ a)) * gInv ^ A.m αj ej := by
          dsimp only [Wnext, P_y]
          rw [hcast_next]
        change MvPowerSeries.coeff (Finsupp.single k 1)
            (Wnext (Sum.inl ((hd_path (j + 1)).symm ▸ a))) = (p : ℤ_[p]) ^ 4 * (Jmat * Lj) a k
        rw [hWnext_eq]
        rw [coeff_single_one_transition (A.h αj) (A.Hinv αj) P_y (A.g αj ej) (A.m αj ej)
          Wj Lj' hWj_rel hHinv_j hWj_lin' huj.unit
          (by rw [show (fun t ↦ MvPowerSeries.constantCoeff (Wj t)) = (s j).1.2 from funext hWj_c];
              exact huj.unit_spec.symm)
          gInv hgInv_mul (hdj.symm ▸ a) k]
        rw [Matrix.mul_apply]
        congr 1
        have hfun : (fun t ↦ MvPowerSeries.constantCoeff (Wj t)) = (s j).1.2 := funext hWj_c
        rw [hfun]
        have hsum_cast : ∀ (d₁ : ℕ) (hd : d₁ = dStar) (f : Fin d₁ → ℤ_[p]),
            ∑ b : Fin d₁, f b = ∑ b : Fin dStar, f (hd.symm ▸ b) := by
          rintro _ rfl f; rfl
        rw [hsum_cast (A.d αj) hdj]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hcast : hdj ▸ (hdj.symm ▸ b) = b := by
          have h1 : ∀ (d₁ : ℕ) (hd : d₁ = dStar), hd ▸ (hd.symm ▸ b) = b := by rintro _ rfl; rfl
          exact h1 (A.d αj) hdj
        simp [Jmat, Lj', hcast]
      · intro u
        have hprev := hWj_ev u
        let W0 : Fin dStar ⊕ Fin rStar → MvPowerSeries (Fin dStar) ℤ_[p] :=
          Sum.elim (fun a ↦ MvPowerSeries.C (yStar a) +
            MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X a) ZStar
        let stU : A.ValidState :=
          ⟨⟨αStar, fun t ↦ evalScaled (W0 t) u⟩, fun i ↦ by
            have h0 := congrArg (fun F ↦ evalScaled F u) (hZStar_rel i)
            rw [evalScaled_zero, evalScaled_aeval_sum (by decide : 1 ≤ 4) (A.h αStar i) W0
              (fun t ↦ by
                cases t with
                | inl a =>
                  exact (isScaledSeries_C (yStar a)).add (isScaledSeries_pow_mul_X a)
                | inr l => exact hZStar_sc l) u] at h0
            exact h0⟩
        let stUj : A.ValidState := A.step^[j] stU
        have hstUj_eq : (⟨αj, fun t ↦ evalScaled (Wj t) u⟩ : A.State) = stUj.1 := hprev
        -- Compare `evalScaled (Wj t) u` with `(s j).1.2 t` mod `p`.
        have hmod1_u : ∀ t,
            PadicInt.toZModPow 1 (evalScaled (Wj t) u) =
              PadicInt.toZModPow 1 ((s j).1.2 t) := by
          intro t
          rw [padicInt_toZModPow_eq_iff, pow_one, ← hWj_c t]
          exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (by decide : 4 ≠ 0))
            (dvd_evalScaled_sub_constantCoeff (by decide : 1 ≤ 4) (hWj_sc t) u)
        -- Rewrite `step^[j+1] stU` as `step stUj` and use `hstUj_eq`.
        dsimp only
        rw [Function.iterate_succ_apply']
        change (⟨A.β αj ej, fun t ↦ evalScaled (Wnext t) u⟩ : A.State) = (A.step stUj).1
        have hstep_eq : ∀ (st' : A.ValidState),
            (⟨αj, fun t ↦ evalScaled (Wj t) u⟩ : A.State) = st'.1 →
            (⟨A.β αj ej, fun t ↦ evalScaled (Wnext t) u⟩ : A.State) = (A.step st').1 := by
          rintro ⟨⟨α', w'⟩, hw'⟩ hst'
          have hα' : αj = α' := congrArg Sigma.fst hst'
          subst hα'
          have hw'_eq : (fun t ↦ evalScaled (Wj t) u) = w' := eq_of_heq (Sigma.ext_iff.mp hst').2
          subst hw'_eq
          have he_eq : A.edgeOfState ⟨⟨αj, fun t ↦ evalScaled (Wj t) u⟩, hw'⟩ = ej := by
            simp only [edgeOfState, ej, hmod1_u]; rfl
          have hstep_val : ∀ (e' : Fin (A.E αj)) (he' : e' = ej)
              (hu' : IsUnit (MvPolynomial.eval (fun t ↦ evalScaled (Wj t) u) (A.g αj e'))),
              (⟨A.β αj ej, fun t ↦ evalScaled (Wnext t) u⟩ : A.State) =
                ⟨A.β αj e', fun t ↦
                  MvPolynomial.eval (fun x ↦ evalScaled (Wj x) u) (A.P αj e' t) *
                    ((hu'.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ^ A.m αj e'⟩ := by
            rintro _ rfl hu'
            refine Sigma.ext rfl (heq_of_eq (funext fun t ↦ ?_))
            dsimp only [Wnext]
            rw [evalScaled_mul (by decide : 1 ≤ 4)
              (isScaledSeries_aeval_sum (A.P αj ej t) Wj hWj_sc) (hgInv_sc.pow _),
              evalScaled_aeval_sum (by decide : 1 ≤ 4) (A.P αj ej t) Wj hWj_sc,
              evalScaled_pow (by decide : 1 ≤ 4) hgInv_sc]
            congr 2
            -- `evalScaled gInv u = hu'.unit⁻¹` since `evalScaled gSer u * evalScaled gInv u = 1`.
            have h1 := congrArg (fun F ↦ evalScaled F u) hgInv_mul
            rw [evalScaled_mul (by decide : 1 ≤ 4) hgSer_sc hgInv_sc,
              evalScaled_aeval_sum (by decide : 1 ≤ 4) (A.g αj ej) Wj hWj_sc,
              evalScaled_one, ← hu'.unit_spec] at h1
            calc evalScaled gInv u
                = ((hu'.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
                    ((hu'.unit : ℤ_[p]) * evalScaled gInv u) := by
                  rw [← mul_assoc, Units.inv_mul, one_mul]
              _ = ((hu'.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by rw [h1, mul_one]
          exact hstep_val _ he_eq
            (A.isUnit_eval_g_edgeOfState ⟨⟨αj, fun t ↦ evalScaled (Wj t) u⟩, hw'⟩)
        exact hstep_eq stUj hstUj_eq
  -- Step 4: Specialize `StepData m` and extract the `4`-scaled endomorphism `G`.
  obtain ⟨Wm, Lm, Minvm, hWm_sc, hWm_c, hWm_rel, hMinvm, hWm_lin, hWm_ev⟩ := hStepData m
  have hsame_rm : A.SameMod 7 stStar.1 (s m).1 := by rwa [hs_eq m]
  obtain ⟨hαm_symm, hmod_m⟩ := hsame_rm
  have hαm : (s m).1.1 = αStar := hαm_symm.symm
  let Wm' : Fin dStar ⊕ Fin rStar → MvPowerSeries (Fin dStar) ℤ_[p] :=
    fun t ↦ Wm (hαm_symm ▸ t)
  have hWm'_sc : ∀ t, IsScaledSeries 4 (Wm' t) := fun t ↦ hWm_sc (hαm_symm ▸ t)
  have hWm'_rel : ∀ i, MvPolynomial.aeval Wm' (A.h αStar i) = 0 := by
    have haux : ∀ (α : Fin A.M) (h : αStar = α)
        (W : Fin (A.d α) ⊕ Fin (A.r α) → MvPowerSeries (Fin dStar) ℤ_[p]),
        (∀ i, MvPolynomial.aeval W (A.h α i) = 0) →
        ∀ i, MvPolynomial.aeval (fun t ↦ W (h ▸ t)) (A.h αStar i) = 0 := by
      rintro _ rfl W hW i; exact hW i
    exact haux _ hαm_symm Wm hWm_rel
  have hWm'_mod7 : ∀ t,
      PadicInt.toZModPow 7 (MvPowerSeries.constantCoeff (Wm' t)) =
        PadicInt.toZModPow 7 (wStar t) := fun t ↦ by
    dsimp only [Wm']
    rw [hWm_c (hαm_symm ▸ t)]
    exact (hmod_m t).symm
  have hWm'_lin : ∀ a k : Fin dStar,
      MvPowerSeries.coeff (Finsupp.single k 1) (Wm' (Sum.inl a)) = (p : ℤ_[p]) ^ 4 * Lm a k := by
    have haux : ∀ (α : Fin A.M) (h : αStar = α) (hd : A.d α = dStar)
        (W : Fin (A.d α) ⊕ Fin (A.r α) → MvPowerSeries (Fin dStar) ℤ_[p]),
        (∀ a k, MvPowerSeries.coeff (Finsupp.single k 1) (W (Sum.inl (hd.symm ▸ a))) =
          (p : ℤ_[p]) ^ 4 * Lm a k) →
        ∀ a k, MvPowerSeries.coeff (Finsupp.single k 1) (W (h ▸ Sum.inl a)) =
          (p : ℤ_[p]) ^ 4 * Lm a k := by
      rintro _ rfl hd W hW a k
      exact hW a k
    exact haux _ hαm_symm (hd_path m) Wm hWm_lin
  let G : Fin dStar → MvPowerSeries (Fin dStar) ℤ_[p] :=
    fun a ↦ Wm' (Sum.inl a) - MvPowerSeries.C (yStar a)
  have hG_sc : ∀ a, IsScaledSeries 4 (G a) :=
    fun a ↦ (hWm'_sc (Sum.inl a)).sub (isScaledSeries_C (yStar a))
  have hG0 : HasSmallConst G := (hasSmallConst_iff G).mpr fun a ↦ by
    dsimp only [G]
    rw [map_sub, MvPowerSeries.constantCoeff_C, ← padicInt_toZModPow_eq_iff]
    exact hWm'_mod7 (Sum.inl a)
  have hG0_4 : ∀ a, ((p : ℤ_[p]) ^ 4) ∣ MvPowerSeries.constantCoeff (G a) := fun a ↦
    dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by decide : 4 ≤ 7)) ((hasSmallConst_iff G).mp hG0 a)
  have hG_lin : ∀ a k,
      MvPowerSeries.coeff (Finsupp.single k 1) (G a) = (p : ℤ_[p]) ^ 4 * Lm a k := by
    intro a k
    dsimp only [G]
    rw [map_sub, MvPowerSeries.coeff_C, ite_eq_right_iff.mpr (by simp [Finsupp.single_eq_zero]),
      sub_zero]
    exact hWm'_lin a k
  -- Step 5: Intertwining `W0 (scaledMap 4 G u) = Wm' u` via uniqueness in IFT.
  let W0 : Fin dStar ⊕ Fin rStar → MvPowerSeries (Fin dStar) ℤ_[p] :=
    Sum.elim (fun a ↦ MvPowerSeries.C (yStar a) +
      MvPowerSeries.C ((p : ℤ_[p]) ^ 4) * MvPowerSeries.X a) ZStar
  have hW0_sc : ∀ t, IsScaledSeries 4 (W0 t) := fun t ↦ by
    cases t with
    | inl a => exact (isScaledSeries_C (yStar a)).add (isScaledSeries_pow_mul_X a)
    | inr l => exact hZStar_sc l
  have hW0_intertwine : ∀ u : Fin dStar → ℤ_[p],
      (fun t ↦ evalScaled (W0 t) (scaledMap 4 G u)) = (fun t ↦ evalScaled (Wm' t) u) := by
    intro u
    have hy_eq : ∀ a : Fin dStar,
        evalScaled (W0 (Sum.inl a)) (scaledMap 4 G u) = evalScaled (Wm' (Sum.inl a)) u := by
      intro a
      dsimp only [W0, Sum.elim_inl]
      rw [evalScaled_add (by decide : 1 ≤ 4) (isScaledSeries_C _) (isScaledSeries_pow_mul_X a),
        evalScaled_C, evalScaled_pow_mul_X, pow_mul_scaledMap (by decide : 1 ≤ 4) hG_sc hG0_4 u a]
      dsimp only [G]
      rw [evalScaled_sub (by decide : 1 ≤ 4) (hWm'_sc (Sum.inl a)) (isScaledSeries_C _),
        evalScaled_C]
      ring
    funext t
    cases t with
    | inl a => exact hy_eq a
    | inr l =>
      symm
      refine hZStar_uniq (scaledMap 4 G u) (fun j ↦ evalScaled (Wm' (Sum.inr j)) u) ?_ ?_ l
      · intro j
        have h1 : (p : ℤ_[p]) ∣
            (evalScaled (Wm' (Sum.inr j)) u - MvPowerSeries.constantCoeff (Wm' (Sum.inr j))) :=
          dvd_trans (dvd_pow_self (p : ℤ_[p]) (by decide : 4 ≠ 0))
            (dvd_evalScaled_sub_constantCoeff (by decide : 1 ≤ 4) (hWm'_sc (Sum.inr j)) u)
        have h2 : (p : ℤ_[p]) ∣ (MvPowerSeries.constantCoeff (Wm' (Sum.inr j)) - zStar j) := by
          have h7 := (padicInt_toZModPow_eq_iff 7 _ _).mp (hWm'_mod7 (Sum.inr j))
          exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (by decide : 7 ≠ 0)) h7
        have hsub : evalScaled (Wm' (Sum.inr j)) u - zStar j =
            (evalScaled (Wm' (Sum.inr j)) u - MvPowerSeries.constantCoeff (Wm' (Sum.inr j))) +
              (MvPowerSeries.constantCoeff (Wm' (Sum.inr j)) - zStar j) := by ring
        rw [hsub]
        exact dvd_add h1 h2
      · intro i
        have hrel := congrArg (fun F ↦ evalScaled F u) (hWm'_rel i)
        rw [evalScaled_zero, evalScaled_aeval_sum (by decide : 1 ≤ 4) (A.h αStar i) Wm' hWm'_sc]
          at hrel
        rw [← hrel]
        congr 1
        congr 1
        funext t
        cases t with
        | inl a =>
          rw [Sum.elim_inl, pow_mul_scaledMap (by decide : 1 ≤ 4) hG_sc hG0_4 u a]
          dsimp only [G]
          rw [evalScaled_sub (by decide : 1 ≤ 4) (hWm'_sc (Sum.inl a)) (isScaledSeries_C _),
            evalScaled_C]
          ring
        | inr j => rfl
  -- Step 6: Orbit correspondence `evalScaled W0 ((scaledMap 4 G)^[k] 0) = (step^[m*k] stStar).1`.
  have horbit : ∀ k : ℕ,
      (⟨αStar, fun t ↦ evalScaled (W0 t) ((scaledMap 4 G)^[k] 0)⟩ : A.State) =
        (A.step^[m * k] stStar).1 := by
    intro k
    induction k with
    | zero =>
      simp only [mul_zero, Function.iterate_zero_apply]
      refine Sigma.ext rfl (heq_of_eq (funext fun t ↦ ?_))
      dsimp only
      rw [evalScaled_zero_arg]
      cases t with
      | inl a =>
        dsimp only [W0, Sum.elim_inl]
        rw [map_add, map_mul, MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X,
          mul_zero, add_zero]
      | inr l =>
        dsimp only [W0, Sum.elim_inr]
        exact hZStar_c l
    | succ k ih =>
      rw [Function.iterate_succ_apply', mul_add, mul_one, Nat.add_comm (m * k) m,
        Function.iterate_add_apply]
      let u := (scaledMap 4 G)^[k] 0
      rw [hW0_intertwine u]
      have hWm_st : (⟨αStar, fun t ↦ evalScaled (Wm' t) u⟩ : A.State) =
          ⟨(s m).1.1, fun t ↦ evalScaled (Wm t) u⟩ := by
        have haux : ∀ (α : Fin A.M) (h : αStar = α)
            (W : Fin (A.d α) ⊕ Fin (A.r α) → MvPowerSeries (Fin dStar) ℤ_[p]),
            (⟨αStar, fun t ↦ evalScaled (W (h ▸ t)) u⟩ : A.State) =
              ⟨α, fun t ↦ evalScaled (W t) u⟩ := by
          rintro _ rfl W; rfl
        exact haux _ hαm_symm Wm
      rw [hWm_st, hWm_ev u]
      congr 2
      exact Subtype.ext ih
  -- Step 7: Apply `isFiniteUnionArithProg_of_scaled_endomorphism` to `φ a := aeval W0 (Z αStar a)`.
  let φ : Fin (sZ αStar) → MvPowerSeries (Fin dStar) ℤ_[p] :=
    fun a ↦ MvPolynomial.aeval W0 (Z αStar a)
  have hφ_sc : ∀ a, IsScaledSeries 4 (φ a) :=
    fun a ↦ isScaledSeries_aeval_sum (Z αStar a) W0 hW0_sc
  have hset_eq : {k : ℕ | m * k + r + n₀ ∈ S} =
      {k : ℕ | ∀ a : Fin (sZ αStar), evalScaled (φ a) ((scaledMap 4 G)^[k] 0) = 0} := by
    ext k
    simp only [Set.mem_ofPred_eq, S]
    have hst_eq : A.step^[m * k + r + n₀] st₀ = A.step^[m * k] stStar := by
      change A.step^[m * k + r + n₀] st₀ = A.step^[m * k] (A.step^[n₀ + r] st₀)
      rw [← Function.iterate_add_apply]
      congr 1; omega
    rw [hst_eq]
    have hst' := horbit k
    have haux : ∀ (st : A.State),
        (⟨αStar, fun t ↦ evalScaled (W0 t) ((scaledMap 4 G)^[k] 0)⟩ : A.State) = st →
        ((∀ a : Fin (sZ st.1), MvPolynomial.eval st.2 (Z st.1 a) = 0) ↔
          (∀ a : Fin (sZ αStar), evalScaled (φ a) ((scaledMap 4 G)^[k] 0) = 0)) := by
      rintro ⟨α, w⟩ hst
      cases hst
      refine forall_congr' fun a ↦ ?_
      dsimp only [φ]
      rw [evalScaled_aeval_sum (by decide : 1 ≤ 4) (Z αStar a) W0 hW0_sc]
    exact haux _ hst'
  change AlgebraicGeometry.IsFiniteUnionArithProg {k : ℕ | m * k + r + n₀ ∈ S}
  rw [hset_eq]
  exact isFiniteUnionArithProg_of_scaled_endomorphism G hG_sc hG0 Lm Minvm hMinvm hG_lin φ hφ_sc

end PadicAtlas

end PaperLib.EtaleDML
