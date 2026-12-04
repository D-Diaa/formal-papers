module

public import PaperLib.Dynamics.MoralesRamisIntegrability.AnalyticTaylorSeries
public import PaperLib.Dynamics.MoralesRamisIntegrability.SymplecticStabilizer
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import PaperLib.Dynamics.MoralesRamisIntegrability.AlgebraicDerivations
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Power-Series Algebraic Reduction for Ziglin's Lemma

Algebraic and formal power-series ingredients for Ziglin's leading-homogeneous-part reduction:

1. From $n$ algebraically independent rational functions $p_i/q_i$ on $\mathbb{C}^{2n}$, existence
   of a point $y_0 \in \mathbb{C}^{2n}$ where the cleared-denominator gradients
   $q_i \nabla p_i - p_i \nabla q_i$ are $\mathbb{C}$-linearly independent.
2. Existence of a minimal-total-degree weight-homogeneous annihilating polynomial $H$ for a
   dependent tuple of ratios of homogeneous polynomials $p_i/q_i$, with some nonvanishing partial
   derivative $\partial_j H(p/q) \neq 0$.
3. Order bounds, leading homogeneous parts, and Jacobian/Poisson-bracket update identities for
   cleared-denominator rational gradients of multivariate formal power series.

## Main declarations

- `Dynamics.exists_linearIndependent_polyRationalGrad`
- `Dynamics.exists_min_weightHomog_annihilator`
- `Dynamics.serRationalGrad`, `Dynamics.serRationalBracket`, `Dynamics.jacMinor`
- `Dynamics.homogPoly_serRationalGrad`, `Dynamics.serRationalGrad_linear_comb`
- `Dynamics.jacMinor_update_eq_mul`, `Dynamics.serRationalBracket_update_zero`
-/

@[expose] public section

namespace Dynamics

section AlgIndepToLinearIndep

private lemma mvPoly_eq_zero_of_aeval_eq_zero {σ : Type*} [Finite σ]
    {p : MvPolynomial σ ℂ} (hp : ∀ y : σ → ℂ, MvPolynomial.aeval y p = 0) : p = 0 := by
  have hmem : p ∈ MvPolynomial.vanishingIdeal ℂ
      (MvPolynomial.zeroLocus ℂ (⊥ : Ideal (MvPolynomial σ ℂ))) := by
    intro y _
    exact hp y
  rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ)
    (⊥ : Ideal (MvPolynomial σ ℂ))] at hmem
  exact Ideal.mem_bot.mp hmem

private lemma adjoin_X_eq_top {σ : Type*} [Fintype σ]
    [DecidableEq (FractionRing (MvPolynomial σ ℂ))] :
    IntermediateField.adjoin ℂ
      (((Finset.univ : Finset σ).image fun k ↦
        algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
          (MvPolynomial.X k) : Finset _) : Set (FractionRing (MvPolynomial σ ℂ))) = ⊤ := by
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let s : Finset K := Finset.univ.image fun k : σ ↦ ι (MvPolynomial.X k)
  rw [eq_top_iff]
  intro x _
  have hmem : ∀ f : R, ι f ∈ IntermediateField.adjoin ℂ (s : Set K) := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c =>
      change (algebraMap ℂ K) c ∈ _
      exact IntermediateField.algebraMap_mem _ c
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p k hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  obtain ⟨num, den, _, hx⟩ := IsFractionRing.div_surjective (A := R) x
  rw [← hx]
  exact div_mem (hmem num) (hmem den)

private lemma deriv_algHom_mvPoly {σ : Type*} [Fintype σ]
    (D : Derivation ℂ (FractionRing (MvPolynomial σ ℂ)) (FractionRing (MvPolynomial σ ℂ)))
    (f : MvPolynomial σ ℂ) :
    D (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) f) =
      ∑ k : σ, algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
        (MvPolynomial.pderiv k f) *
        D (algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (MvPolynomial.X k)) := by
  let ι := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
  induction f using MvPolynomial.induction_on with
  | C c =>
    have hC : ι (MvPolynomial.C c) = algebraMap ℂ _ c := rfl
    rw [hC, D.map_algebraMap]
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [map_mul, D.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    have hX : ∑ l : σ, ι (MvPolynomial.pderiv l (p * MvPolynomial.X k)) *
          D (ι (MvPolynomial.X l)) =
        (∑ l : σ, ι (MvPolynomial.pderiv l p) * D (ι (MvPolynomial.X l)) *
          ι (MvPolynomial.X k)) + ι p * D (ι (MvPolynomial.X k)) := by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      · rw [Finset.sum_eq_single k]
        · simp
        · intro l _ hlk
          simp [Ne.symm hlk]
        · intro h
          exact (h (Finset.mem_univ k)).elim
    rw [hX, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

/-- If $p_0/q_0, \dots, p_{n-1}/q_{n-1}$ are algebraically independent over $\mathbb{C}$, then
there exists a point $y_0 \in \mathbb{C}^{2n}$ where the cleared-denominator gradients
`polyRationalGrad (p i) (q i) y₀` are $\mathbb{C}$-linearly independent. -/
theorem exists_linearIndependent_polyRationalGrad {n : ℕ}
    {p q : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℂ} (hq : ∀ i, q i ≠ 0)
    (hind : AlgebraicIndependent ℂ (fun i : Fin n ↦
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℂ)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (p i) /
      algebraMap (MvPolynomial (Fin n ⊕ Fin n) ℂ)
        (FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℂ)) (q i))) :
    ∃ y₀ : Fin n ⊕ Fin n → ℂ,
      LinearIndependent ℂ (fun i : Fin n ↦ polyRationalGrad (p i) (q i) y₀) := by
  classical
  let σ := Fin n ⊕ Fin n
  let R := MvPolynomial σ ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  let r : Fin n → K := fun i ↦ ι (p i) / ι (q i)
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  have hq_ne : ∀ i : Fin n, ι (q i) ≠ 0 := fun i h0 ↦ hq i (hι_inj (by simpa using h0))
  let s : Finset K := Finset.univ.image fun k : σ ↦ ι (MvPolynomial.X k)
  have hgen : IntermediateField.adjoin ℂ (s : Set K) = ⊤ := adjoin_X_eq_top
  have hstep : ∀ j : Fin n, ∃ (Δ : R) (w : σ → R), Δ ≠ 0 ∧
      ∀ i : Fin n,
        ∑ k : σ, (q i * MvPolynomial.pderiv k (p i) - p i * MvPolynomial.pderiv k (q i)) * w k =
          if i = j then Δ * q i ^ 2 else 0 := by
    intro j
    obtain ⟨D, hD⟩ := exists_derivation_of_algIndep hind s hgen (Pi.single j (1 : K))
    have hfrac : ∀ k : σ, ∃ ab : R × R, ab.2 ≠ 0 ∧
        D (ι (MvPolynomial.X k)) = ι ab.1 / ι ab.2 := by
      intro k
      obtain ⟨num, den, hden, hdiv⟩ := IsFractionRing.div_surjective (A := R)
        (D (ι (MvPolynomial.X k)))
      exact ⟨(num, den), nonZeroDivisors.ne_zero hden, hdiv.symm⟩
    choose ab hab_ne hab_eq using hfrac
    let Δ : R := ∏ k : σ, (ab k).2
    have hΔ_ne : Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hab_ne k
    let w : σ → R := fun k ↦ (ab k).1 * ∏ l ∈ Finset.univ.erase k, (ab l).2
    have hclear : ∀ k : σ, ι Δ * D (ι (MvPolynomial.X k)) = ι (w k) := by
      intro k
      have hden_ne : ι (ab k).2 ≠ 0 := fun h0 ↦ hab_ne k (hι_inj (by simpa using h0))
      rw [hab_eq k]
      simp only [Δ, w, map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ ι (ab l).2) (Finset.mem_univ k)]
      field_simp [hden_ne]
    have hchain : ∀ f : R, ι Δ * D (ι f) = ι (∑ k : σ, MvPolynomial.pderiv k f * w k) := by
      intro f
      rw [deriv_algHom_mvPoly D f, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ← hclear k]
      ring
    refine ⟨Δ, w, hΔ_ne, fun i ↦ ?_⟩
    apply hι_inj
    have hqr : ι (q i) * r i = ι (p i) := mul_div_cancel₀ (ι (p i)) (hq_ne i)
    have hleib := congrArg D hqr
    rw [D.leibniz, smul_eq_mul, smul_eq_mul] at hleib
    have hkey : ι (q i) * (ι Δ * D (ι (p i))) - ι (p i) * (ι Δ * D (ι (q i))) =
        ι (Δ * q i ^ 2) * D (r i) := by
      rw [← hleib, ← hqr]
      simp only [map_mul, map_pow]
      ring
    rw [hchain (p i), hchain (q i), hD i] at hkey
    have hlhs : ι (q i) * ι (∑ k : σ, MvPolynomial.pderiv k (p i) * w k) -
        ι (p i) * ι (∑ k : σ, MvPolynomial.pderiv k (q i) * w k) =
        ι (∑ k : σ,
          (q i * MvPolynomial.pderiv k (p i) - p i * MvPolynomial.pderiv k (q i)) * w k) := by
      rw [← map_mul, ← map_mul, ← map_sub]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlhs] at hkey
    rw [hkey]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  choose Δ w hΔ_ne hrel using hstep
  let Pnz : R := ∏ j : Fin n, (Δ j * q j ^ 2)
  have hPnz_ne : Pnz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    mul_ne_zero (hΔ_ne j) (pow_ne_zero 2 (hq j))
  have hex : ∃ y₀ : σ → ℂ, MvPolynomial.aeval y₀ Pnz ≠ 0 := by
    by_contra h
    push Not at h
    exact hPnz_ne (mvPoly_eq_zero_of_aeval_eq_zero h)
  obtain ⟨y₀, hy₀⟩ := hex
  have hy₀_each : ∀ j : Fin n, MvPolynomial.aeval y₀ (Δ j * q j ^ 2) ≠ 0 := by
    intro j h0
    apply hy₀
    simp only [Pnz, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  refine ⟨y₀, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hdot : ∑ k : σ, (∑ i : Fin n, c i • polyRationalGrad (p i) (q i) y₀) k *
      MvPolynomial.aeval y₀ (w j k) = 0 := by
    rw [hc]
    simp
  have heval : ∑ k : σ, (∑ i : Fin n, c i • polyRationalGrad (p i) (q i) y₀) k *
      MvPolynomial.aeval y₀ (w j k) = c j * MvPolynomial.aeval y₀ (Δ j * q j ^ 2) := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin n,
        ∑ k : σ, c i * polyRationalGrad (p i) (q i) y₀ k * MvPolynomial.aeval y₀ (w j k) =
          c i * (if i = j then MvPolynomial.aeval y₀ (Δ j * q j ^ 2) else 0) := by
      intro i
      have hri := congrArg (MvPolynomial.aeval y₀) (hrel j i)
      simp only [map_sum, map_mul, map_sub] at hri
      have hpull : ∑ k : σ, c i * polyRationalGrad (p i) (q i) y₀ k *
          MvPolynomial.aeval y₀ (w j k) =
          c i * ∑ k : σ, polyRationalGrad (p i) (q i) y₀ k * MvPolynomial.aeval y₀ (w j k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hpull]
      congr 1
      have hterm :
          (∑ k : σ, polyRationalGrad (p i) (q i) y₀ k * MvPolynomial.aeval y₀ (w j k)) =
          ∑ k : σ,
            (MvPolynomial.aeval y₀ (q i) * MvPolynomial.aeval y₀ (MvPolynomial.pderiv k (p i)) -
              MvPolynomial.aeval y₀ (p i) * MvPolynomial.aeval y₀ (MvPolynomial.pderiv k (q i))) *
            MvPolynomial.aeval y₀ (w j k) := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [polyRationalGrad_apply]
      rw [hterm, hri]
      split_ifs with hij
      · subst hij; rfl
      · simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [heval] at hdot
  exact (mul_eq_zero.mp hdot).resolve_right (hy₀_each j)

end AlgIndepToLinearIndep

section WeightHomogeneousAnnihilator

/-- The weighted degree $\sum_i m_i \cdot \mathrm{wt}_i$ of an exponent multi-index $m$. -/
def monWeight {n : ℕ} (wt : Fin n → ℤ) (m : Fin n →₀ ℕ) : ℤ :=
  ∑ i : Fin n, (m i : ℤ) * wt i

@[simp]
lemma monWeight_apply {n : ℕ} (wt : Fin n → ℤ) (m : Fin n →₀ ℕ) :
    monWeight wt m = ∑ i : Fin n, (m i : ℤ) * wt i := rfl

private def IsWeightHomog {n : ℕ} (wt : Fin n → ℤ) (W : ℤ)
    (H : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ m ∈ H.support, monWeight wt m = W

/-- Clearing denominators in the evaluation of $H(p_0/q_0, \dots, p_{n-1}/q_{n-1})$. -/
lemma cleared_poly_aeval {σ : Type*} {n : ℕ}
    (p q : Fin n → MvPolynomial σ ℂ) (hq : ∀ i, q i ≠ 0)
    (H : MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ)
    (hd : ∀ m ∈ H.support, ∀ i, m i ≤ d i) :
    (∏ i : Fin n,
        algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q i) ^ d i) *
      MvPolynomial.aeval
        (fun i : Fin n ↦
          algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (p i) /
          algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q i)) H =
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
        (∑ m ∈ H.support,
          MvPolynomial.C (H.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (d i - m i)) := by
  let ι := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
  let r : Fin n → FractionRing (MvPolynomial σ ℂ) := fun i ↦ ι (p i) / ι (q i)
  change (∏ i : Fin n, ι (q i) ^ d i) * MvPolynomial.aeval r H =
    ι (∑ m ∈ H.support, MvPolynomial.C (H.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (d i - m i))
  have hι_inj : Function.Injective ι := IsFractionRing.injective (MvPolynomial σ ℂ) _
  have hq_ne : ∀ i : Fin n, ι (q i) ≠ 0 := fun i h0 ↦ hq i (hι_inj (by simpa using h0))
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [map_mul, map_prod]
  have hC : ι (MvPolynomial.C (H.coeff m)) = algebraMap ℂ _ (H.coeff m) := rfl
  rw [hC]
  have hprod_eq : (∏ i : Fin n, ι (q i) ^ d i) * (∏ i : Fin n, r i ^ m i) =
      ∏ i : Fin n, (ι (p i) ^ m i * ι (q i) ^ (d i - m i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hle : m i ≤ d i := hd m hm i
    have hsplit : d i = m i + (d i - m i) := (Nat.add_sub_of_le hle).symm
    dsimp [r]
    rw [div_pow]
    conv_lhs => rw [hsplit, pow_add]
    field_simp [pow_ne_zero (m i) (hq_ne i)]
  have hprod_map : (∏ i : Fin n, ι (p i ^ m i * q i ^ (d i - m i))) =
      ∏ i : Fin n, (ι (p i) ^ m i * ι (q i) ^ (d i - m i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ by simp
  rw [hprod_map, ← hprod_eq]
  ring

private lemma isHomogeneous_cleared_term {σ : Type*} {n : ℕ}
    {a b : Fin n → ℕ} {p q : Fin n → MvPolynomial σ ℂ}
    (hp : ∀ i, (p i).IsHomogeneous (a i)) (hq : ∀ i, (q i).IsHomogeneous (b i))
    (c : ℂ) (d : Fin n → ℕ) (m : Fin n →₀ ℕ) :
    (MvPolynomial.C c * ∏ i : Fin n, p i ^ m i * q i ^ (d i - m i)).IsHomogeneous
      (∑ i : Fin n, (m i * a i + (d i - m i) * b i)) := by
  have hC : (MvPolynomial.C c : MvPolynomial σ ℂ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C σ c
  have hprod : (∏ i : Fin n, p i ^ m i * q i ^ (d i - m i)).IsHomogeneous
      (∑ i : Fin n, (m i * a i + (d i - m i) * b i)) := by
    refine MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun i _ ↦ ?_
    simpa [mul_comm] using ((hp i).pow (m i)).mul ((hq i).pow (d i - m i))
  simpa using hC.mul hprod

/-- If ratios of homogeneous polynomials $p_i/q_i$ are algebraically dependent over $\mathbb{C}$,
there exists a nonzero polynomial $H$ homogeneous with respect to the weights $a_i - b_i$ that
annihilates $(p_i/q_i)$ and has a nonvanishing partial derivative $\partial_j H(p/q) \neq 0$. -/
theorem exists_min_weightHomog_annihilator {σ : Type*} {n : ℕ}
    {a b : Fin n → ℕ} {p q : Fin n → MvPolynomial σ ℂ}
    (hp : ∀ i, (p i).IsHomogeneous (a i)) (hq_hom : ∀ i, (q i).IsHomogeneous (b i))
    (hq : ∀ i, q i ≠ 0)
    (hdep : ¬ AlgebraicIndependent ℂ (fun i : Fin n ↦
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (p i) /
      algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ)) (q i))) :
    let wt : Fin n → ℤ := fun i ↦ (a i : ℤ) - (b i : ℤ)
    let ι := algebraMap (MvPolynomial σ ℂ) (FractionRing (MvPolynomial σ ℂ))
    let r : Fin n → FractionRing (MvPolynomial σ ℂ) := fun i ↦ ι (p i) / ι (q i)
    ∃ (W : ℤ) (H : MvPolynomial (Fin n) ℂ) (j : Fin n),
      H ≠ 0 ∧ (∀ m ∈ H.support, monWeight wt m = W) ∧ MvPolynomial.aeval r H = 0 ∧
      MvPolynomial.aeval r (MvPolynomial.pderiv j H) ≠ 0 := by
  intro wt ι r
  classical
  have hι_inj : Function.Injective ι := IsFractionRing.injective (MvPolynomial σ ℂ) _
  have hq_ne : ∀ i : Fin n, ι (q i) ≠ 0 := fun i h0 ↦ hq i (hι_inj (by simpa using h0))
  have hex_ann : ∃ H₀ : MvPolynomial (Fin n) ℂ, H₀ ≠ 0 ∧ MvPolynomial.aeval r H₀ = 0 := by
    by_contra hall
    push Not at hall
    apply hdep
    rw [algebraicIndependent_iff]
    intro H₀ hH₀
    by_contra hne
    exact hall H₀ hne hH₀
  obtain ⟨H₀, hH₀_ne, hH₀_zero⟩ := hex_ann
  have hsupp_ne : H₀.support.Nonempty := MvPolynomial.support_nonempty.mpr hH₀_ne
  obtain ⟨m₀, hm₀⟩ := hsupp_ne
  let W₀ : ℤ := monWeight wt m₀
  let S₁ : Finset (Fin n →₀ ℕ) := H₀.support.filter fun m ↦ monWeight wt m = W₀
  let H₁ : MvPolynomial (Fin n) ℂ := ∑ m ∈ S₁, MvPolynomial.monomial m (H₀.coeff m)
  have hH₁_coeff : ∀ m : Fin n →₀ ℕ, H₁.coeff m = if m ∈ S₁ then H₀.coeff m else 0 := by
    intro m
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hm : m ∈ S₁
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro hnot; exact (hnot hm).elim
    · simp only [hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k ≠ m := fun h ↦ hm (h ▸ hk)
      simp [hkm]
  have hH₁_ne : H₁ ≠ 0 := by
    intro h0
    have hm₀_mem : m₀ ∈ S₁ := Finset.mem_filter.mpr ⟨hm₀, rfl⟩
    have hc := congrArg (fun P : MvPolynomial (Fin n) ℂ ↦ P.coeff m₀) h0
    rw [hH₁_coeff, AddMonoidAlgebra.coeff_zero] at hc
    simp only [hm₀_mem, ↓reduceIte] at hc
    exact MvPolynomial.mem_support_iff.mp hm₀ hc
  have hH₁_wh : IsWeightHomog wt W₀ H₁ := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, hH₁_coeff] at hm
    split_ifs at hm with hmem
    · exact (Finset.mem_filter.mp hmem).2
    · exact (hm rfl).elim
  have hH₁_zero : MvPolynomial.aeval r H₁ = 0 := by
    let D : Fin n → ℕ := fun i ↦ H₀.support.sup fun m ↦ m i
    have hD : ∀ m ∈ H₀.support, ∀ i, m i ≤ D i := fun m hm i ↦
      Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m i) hm
    have hD₁ : ∀ m ∈ H₁.support, ∀ i, m i ≤ D i := fun m hm i ↦ by
      rw [MvPolynomial.mem_support_iff, hH₁_coeff] at hm
      split_ifs at hm with hmem
      · exact hD m (Finset.mem_filter.mp hmem).1 i
      · exact (hm rfl).elim
    have hcl₀ := cleared_poly_aeval p q hq H₀ D hD
    change (∏ i : Fin n, ι (q i) ^ D i) * MvPolynomial.aeval r H₀ =
      ι (∑ m ∈ H₀.support, MvPolynomial.C (H₀.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (D i - m i))
      at hcl₀
    rw [hH₀_zero, mul_zero] at hcl₀
    have hsum0 : ∑ m ∈ H₀.support,
        MvPolynomial.C (H₀.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (D i - m i) = 0 :=
      hι_inj (by simpa using hcl₀.symm)
    let d₀ : ℕ := ∑ i : Fin n, (m₀ i * a i + (D i - m₀ i) * b i)
    have hdeg_eq : ∀ m ∈ H₀.support,
        ((∑ i : Fin n, (m i * a i + (D i - m i) * b i) : ℕ) : ℤ) =
          (∑ i : Fin n, (D i : ℤ) * (b i : ℤ)) + monWeight wt m := by
      intro m hm
      simp only [monWeight, wt, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hle : m i ≤ D i := hD m hm i
      rw [Nat.cast_sub hle]
      ring
    have hcomp := congrArg (MvPolynomial.homogeneousComponent d₀) hsum0
    rw [map_zero, map_sum] at hcomp
    have hterm_comp : ∀ m ∈ H₀.support,
        MvPolynomial.homogeneousComponent d₀
          (MvPolynomial.C (H₀.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (D i - m i)) =
        if m ∈ S₁ then
          MvPolynomial.C (H₀.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (D i - m i) else 0 := by
      intro m hm
      have hhom := isHomogeneous_cleared_term hp hq_hom (H₀.coeff m) D m
      by_cases hmem : m ∈ S₁
      · simp only [hmem, ↓reduceIte]
        have heq_deg : ∑ i : Fin n, (m i * a i + (D i - m i) * b i) = d₀ := by
          apply Nat.cast_injective (R := ℤ)
          rw [hdeg_eq m hm, hdeg_eq m₀ hm₀, (Finset.mem_filter.mp hmem).2]
        rw [heq_deg] at hhom
        exact MvPolynomial.homogeneousComponent_eq_self hhom
      · simp only [hmem, ↓reduceIte]
        have hne_deg : ∑ i : Fin n, (m i * a i + (D i - m i) * b i) ≠ d₀ := by
          intro heq
          apply hmem
          refine Finset.mem_filter.mpr ⟨hm, ?_⟩
          have hz : ((∑ i : Fin n, (m i * a i + (D i - m i) * b i) : ℕ) : ℤ) = (d₀ : ℤ) :=
            congrArg Nat.cast heq
          rw [hdeg_eq m hm, hdeg_eq m₀ hm₀] at hz
          exact add_left_cancel hz
        exact MvPolynomial.homogeneousComponent_eq_zero' d₀ _ fun k hk ↦ by
          have hk_eq := hhom (MvPolynomial.mem_support_iff.mp hk)
          rw [Finsupp.degree_eq_weight_one, ← Pi.one_def, hk_eq]
          exact hne_deg
    rw [Finset.sum_congr rfl hterm_comp, ← Finset.sum_filter] at hcomp
    have hfilt_eq : H₀.support.filter (fun m ↦ m ∈ S₁) = H₁.support := by
      ext m
      simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, hH₁_coeff]
      constructor
      · rintro ⟨hm0, hm1⟩
        simpa [hm1] using hm0
      · intro hne
        split_ifs at hne with hm1
        · exact ⟨MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp hm1).1, hm1⟩
        · exact (hne rfl).elim
    rw [hfilt_eq] at hcomp
    have hsum1 : ∑ m ∈ H₁.support,
        MvPolynomial.C (H₁.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (D i - m i) = 0 := by
      rw [← hcomp]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← hfilt_eq] at hm
      have hm_s1 : m ∈ S₁ := (Finset.mem_filter.mp hm).2
      rw [hH₁_coeff]
      simp only [hm_s1, ↓reduceIte]
    have hcl₁ := cleared_poly_aeval p q hq H₁ D hD₁
    change (∏ i : Fin n, ι (q i) ^ D i) * MvPolynomial.aeval r H₁ =
      ι (∑ m ∈ H₁.support, MvPolynomial.C (H₁.coeff m) * ∏ i : Fin n, p i ^ m i * q i ^ (D i - m i))
      at hcl₁
    rw [hsum1, map_zero] at hcl₁
    have hprod_ne : (∏ i : Fin n, ι (q i) ^ D i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (D i) (hq_ne i)
    exact (mul_eq_zero.mp hcl₁).resolve_left hprod_ne
  let P : ℕ → Prop := fun deg ↦
    ∃ (W : ℤ) (H : MvPolynomial (Fin n) ℂ),
      H ≠ 0 ∧ IsWeightHomog wt W H ∧ MvPolynomial.aeval r H = 0 ∧ H.totalDegree = deg
  have hP_ex : ∃ deg, P deg := ⟨H₁.totalDegree, W₀, H₁, hH₁_ne, hH₁_wh, hH₁_zero, rfl⟩
  let deg_min := Nat.find hP_ex
  obtain ⟨W, H, hH_ne, hH_wh, hH_zero, hH_deg⟩ := Nat.find_spec hP_ex
  have hdeg_pos : 0 < H.totalDegree := by
    by_contra h0
    have htd0 : H.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
    have hconst : H = MvPolynomial.C (H.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    have hc0 : H.coeff 0 ≠ 0 := fun hc ↦ hH_ne (by rw [hconst, hc, map_zero])
    rw [hconst, MvPolynomial.aeval_C] at hH_zero
    exact hc0 (by simpa using hH_zero)
  have hex_pd : ∃ j : Fin n, MvPolynomial.pderiv j H ≠ 0 := by
    by_contra hall
    push Not at hall
    have htd0 : H.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ ?_)
      change ∑ j ∈ m.support, m j ≤ 0
      refine Nat.le_of_eq (Finset.sum_eq_zero fun j _ ↦ ?_)
      by_contra hmj
      have hmj_pos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr hmj
      let m' : Fin n →₀ ℕ := m - Finsupp.single j 1
      have hm'_add : m' + Finsupp.single j 1 = m := by
        ext i
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hi : j = i
        · subst hi; simp; omega
        · simp [hi]
      have hcoeff : (MvPolynomial.pderiv j H).coeff m' = H.coeff m * ((m' j : ℂ) + 1) := by
        rw [MvPolynomial.coeff_pderiv, hm'_add]
      rw [hall j, AddMonoidAlgebra.coeff_zero] at hcoeff
      have hm'_nat : ((m' j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m' j)
      exact MvPolynomial.mem_support_iff.mp hm ((mul_eq_zero.mp hcoeff.symm).resolve_right hm'_nat)
    omega
  obtain ⟨j, hj_ne⟩ := hex_pd
  refine ⟨W, H, j, hH_ne, hH_wh, hH_zero, ?_⟩
  intro hpd_zero
  have hpd_wh : IsWeightHomog wt (W - wt j) (MvPolynomial.pderiv j H) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm_supp : m + Finsupp.single j 1 ∈ H.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hW := hH_wh _ hm_supp
    have hshift : monWeight wt (m + Finsupp.single j 1) = monWeight wt m + wt j := by
      simp only [monWeight, Finsupp.add_apply, Finsupp.single_apply, Nat.cast_add, add_mul,
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Ne.symm hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    linarith
  have hpd_lt : (MvPolynomial.pderiv j H).totalDegree < deg_min := by
    dsimp [deg_min]
    rw [← hH_deg]
    rw [MvPolynomial.totalDegree]
    refine (Finset.sup_lt_iff hdeg_pos).mpr fun m hm ↦ ?_
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
    have hm_supp : m + Finsupp.single j 1 ∈ H.support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
    have hle := MvPolynomial.le_totalDegree hm_supp
    have hsum_add : (m + Finsupp.single j 1).sum (fun _ e ↦ e) = m.sum (fun _ e ↦ e) + 1 := by
      change (m + Finsupp.single j 1).degree = m.degree + 1
      rw [map_add, Finsupp.degree_single]
    omega
  exact Nat.find_min hP_ex hpd_lt ⟨W - wt j, MvPolynomial.pderiv j H, hj_ne, hpd_wh, hpd_zero, rfl⟩

end WeightHomogeneousAnnihilator

section PowerSeriesReduction

/-- The cleared-denominator partial derivative $v \partial_k u - u \partial_k v$ of a ratio $u/v$
of multivariate formal power series. -/
noncomputable def serRationalGrad {n : ℕ} (u v : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (k : Fin n ⊕ Fin n) : MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  v * MvPowerSeries.pderiv k u - u * MvPowerSeries.pderiv k v

@[simp]
lemma serRationalGrad_apply {n : ℕ} (u v : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (k : Fin n ⊕ Fin n) :
    serRationalGrad u v k = v * MvPowerSeries.pderiv k u - u * MvPowerSeries.pderiv k v := rfl

/-- The cleared-denominator Poisson bracket numerator of two ratios $u_1/v_1$ and $u_2/v_2$ of
multivariate formal power series. -/
noncomputable def serRationalBracket {n : ℕ}
    (u₁ v₁ u₂ v₂ : MvPowerSeries (Fin n ⊕ Fin n) ℂ) : MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  ∑ j : Fin n,
    (serRationalGrad u₁ v₁ (Sum.inr j) * serRationalGrad u₂ v₂ (Sum.inl j) -
      serRationalGrad u₁ v₁ (Sum.inl j) * serRationalGrad u₂ v₂ (Sum.inr j))

@[simp]
lemma serRationalBracket_apply {n : ℕ}
    (u₁ v₁ u₂ v₂ : MvPowerSeries (Fin n ⊕ Fin n) ℂ) :
    serRationalBracket u₁ v₁ u₂ v₂ =
      ∑ j : Fin n,
        (serRationalGrad u₁ v₁ (Sum.inr j) * serRationalGrad u₂ v₂ (Sum.inl j) -
          serRationalGrad u₁ v₁ (Sum.inl j) * serRationalGrad u₂ v₂ (Sum.inr j)) := rfl

/-- The $n \times n$ Jacobian minor formed from cleared-denominator gradients of $(f_i/g_i)$ along
coordinate columns $e_0, \dots, e_{n-1}$. -/
noncomputable def jacMinor {n : ℕ}
    (f g : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ) (e : Fin n → Fin n ⊕ Fin n) :
    MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  Matrix.det (Matrix.of fun i l : Fin n ↦ serRationalGrad (f i) (g i) (e l))

@[simp]
lemma jacMinor_apply {n : ℕ}
    (f g : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ) (e : Fin n → Fin n ⊕ Fin n) :
    jacMinor f g e =
      Matrix.det (Matrix.of fun i l : Fin n ↦ serRationalGrad (f i) (g i) (e l)) := rfl

lemma order_eq_coe_toNat {σ : Type*} {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) :
    f.order = (f.order.toNat : ℕ∞) :=
  (MvPowerSeries.ne_zero_iff_order_finite.mp hf).symm

lemma order_mul_toNat {σ : Type*} {f g : MvPowerSeries σ ℂ} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).order.toNat = f.order.toNat + g.order.toNat := by
  have h := MvPowerSeries.order_mul f g
  rw [order_eq_coe_toNat (mul_ne_zero hf hg), order_eq_coe_toNat hf, order_eq_coe_toNat hg,
    ← Nat.cast_add] at h
  exact Nat.cast_injective h

lemma order_pow_toNat {σ : Type*} {f : MvPowerSeries σ ℂ} (hf : f ≠ 0) (k : ℕ) :
    (f ^ k).order.toNat = k * f.order.toNat := by
  induction k with
  | zero =>
    have h1 : ((1 : MvPowerSeries σ ℂ)).order = 0 := by
      apply le_antisymm
      · have h0 : MvPowerSeries.coeff (0 : σ →₀ ℕ) (1 : MvPowerSeries σ ℂ) ≠ 0 := by simp
        simpa using MvPowerSeries.order_le h0
      · exact zero_le
    simp [h1]
  | succ k ih =>
    rw [pow_succ, order_mul_toNat (pow_ne_zero k hf) hf, ih, add_mul, one_mul]

lemma order_prod_toNat {σ ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ ℂ}
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).order.toNat = ∑ i ∈ s, (f i).order.toNat := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : ((1 : MvPowerSeries σ ℂ)).order = 0 := by
      apply le_antisymm
      · have h0 : MvPowerSeries.coeff (0 : σ →₀ ℕ) (1 : MvPowerSeries σ ℂ) ≠ 0 := by simp
        simpa using MvPowerSeries.order_le h0
      · exact zero_le
    simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [order_mul_toNat ha_ne (Finset.prod_ne_zero_iff.mpr hs_ne), ih hs_ne]

lemma le_order_sub {σ : Type*} {f g : MvPowerSeries σ ℂ} {d : ℕ∞}
    (hf : d ≤ f.order) (hg : d ≤ g.order) : d ≤ (f - g).order := by
  rw [sub_eq_add_neg]
  exact (le_min hf (by rwa [MvPowerSeries.order_neg])).trans MvPowerSeries.min_order_le_add

lemma le_order_sum {σ ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ ℂ} {d : ℕ∞}
    (hf : ∀ i ∈ s, d ≤ (f i).order) : d ≤ (∑ i ∈ s, f i).order := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (le_min (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans MvPowerSeries.min_order_le_add

lemma homogPoly_one {σ : Type*} [Fintype σ] [DecidableEq σ] :
    homogPoly 0 (1 : MvPowerSeries σ ℂ) = 1 := by
  ext m
  rw [coeff_homogPoly, MvPowerSeries.coeff_one, MvPolynomial.coeff_one]
  by_cases hm : m = 0
  · subst hm; simp
  · have hdeg : m.degree ≠ 0 := by
      intro h0
      apply hm
      ext i
      have hle : m i ≤ m.degree := by
        rw [Finsupp.degree]
        by_cases hi : i ∈ m.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    simp [hdeg, Ne.symm hm]

lemma homogPoly_pow_of_le_order {σ : Type*} [Fintype σ] [DecidableEq σ]
    {f : MvPowerSeries σ ℂ} {d : ℕ} (hf : (d : ℕ∞) ≤ f.order) (k : ℕ) :
    homogPoly (k * d) (f ^ k) = homogPoly d f ^ k := by
  induction k with
  | zero => simp [homogPoly_one]
  | succ k ih =>
    have hpow_le : ((k * d : ℕ) : ℕ∞) ≤ (f ^ k).order := by
      calc
        ((k * d : ℕ) : ℕ∞) = k • (d : ℕ∞) := by simp
        _ ≤ k • f.order := nsmul_le_nsmul_right hf k
        _ ≤ (f ^ k).order := MvPowerSeries.le_order_pow k
    rw [add_mul, one_mul, pow_succ, pow_succ, homogPoly_mul_of_le_order hpow_le hf, ih]

lemma homogPoly_prod_of_le_order {σ ι : Type*} [Fintype σ] [DecidableEq σ]
    (s : Finset ι) {f : ι → MvPowerSeries σ ℂ} {d : ι → ℕ}
    (hf : ∀ i ∈ s, (d i : ℕ∞) ≤ (f i).order) :
    homogPoly (∑ i ∈ s, d i) (∏ i ∈ s, f i) = ∏ i ∈ s, homogPoly (d i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homogPoly_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hs : ∀ i ∈ s, (d i : ℕ∞) ≤ (f i).order := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_le : ((∑ i ∈ s, d i : ℕ) : ℕ∞) ≤ (∏ i ∈ s, f i).order := by
      calc
        ((∑ i ∈ s, d i : ℕ) : ℕ∞) = ∑ i ∈ s, (d i : ℕ∞) := by simp
        _ ≤ ∑ i ∈ s, (f i).order := Finset.sum_le_sum fun i hi ↦ hs i hi
        _ ≤ (∏ i ∈ s, f i).order := MvPowerSeries.le_order_prod _ _
    rw [homogPoly_mul_of_le_order (hf a (Finset.mem_insert_self a s)) hprod_le, ih hs]

private lemma order_le_pderiv_add_one {σ : Type*}
    (u : MvPowerSeries σ ℂ) (k : σ) :
    u.order ≤ (MvPowerSeries.pderiv k u).order + 1 := by
  classical
  by_cases h0 : MvPowerSeries.pderiv k u = 0
  · simp [h0]
  · have hfin := MvPowerSeries.ne_zero_iff_order_finite.mp h0
    let d := (MvPowerSeries.pderiv k u).order.toNat
    have hne : MvPowerSeries.homogeneousComponent d (MvPowerSeries.pderiv k u) ≠ 0 :=
      MvPowerSeries.homogeneousComponent_of_order hfin
    have hex : ∃ m : σ →₀ ℕ, m.degree = d ∧
        MvPowerSeries.coeff m (MvPowerSeries.pderiv k u) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext m
      rw [MvPowerSeries.coeff_homogeneousComponent, MvPowerSeries.coeff_zero]
      split_ifs with hdeg
      · exact hall m hdeg
      · rfl
    obtain ⟨m, hm_deg, hm_ne⟩ := hex
    rw [MvPowerSeries.coeff_pderiv] at hm_ne
    have hu_ne : MvPowerSeries.coeff (m + Finsupp.single k 1) u ≠ 0 := left_ne_zero_of_mul hm_ne
    have hle := MvPowerSeries.order_le hu_ne
    have hdeg_add : (m + Finsupp.single k 1).degree = d + 1 := by
      rw [map_add, Finsupp.degree_single, hm_deg]
    rw [hdeg_add, Nat.cast_add, Nat.cast_one] at hle
    rwa [← order_eq_coe_toNat h0] at hle

private lemma order_le_serRationalGrad_add_one {n : ℕ}
    (u v : MvPowerSeries (Fin n ⊕ Fin n) ℂ) (k : Fin n ⊕ Fin n) :
    u.order + v.order ≤ (serRationalGrad u v k).order + 1 := by
  have h1 : u.order + v.order ≤ (v * MvPowerSeries.pderiv k u).order + 1 := by
    rw [MvPowerSeries.order_mul, add_assoc]
    calc
      u.order + v.order = v.order + u.order := add_comm _ _
      _ ≤ v.order + ((MvPowerSeries.pderiv k u).order + 1) :=
        add_le_add_right (order_le_pderiv_add_one u k) _
  have h2 : u.order + v.order ≤ (u * MvPowerSeries.pderiv k v).order + 1 := by
    rw [MvPowerSeries.order_mul, add_assoc]
    exact add_le_add_right (order_le_pderiv_add_one v k) _
  have hmin : min (v * MvPowerSeries.pderiv k u).order (u * MvPowerSeries.pderiv k v).order ≤
      (serRationalGrad u v k).order := le_order_sub (min_le_left _ _) (min_le_right _ _)
  calc
    u.order + v.order ≤ min ((v * MvPowerSeries.pderiv k u).order + 1)
        ((u * MvPowerSeries.pderiv k v).order + 1) := le_min h1 h2
    _ = min (v * MvPowerSeries.pderiv k u).order (u * MvPowerSeries.pderiv k v).order + 1 :=
        min_add_add_right _ _ 1
    _ ≤ (serRationalGrad u v k).order + 1 := add_le_add_left hmin 1

/-- Nonvanishing of a Jacobian minor forces every numerator and denominator power series to be
nonzero and bounds the sum of their vanishing orders by the order of the minor plus $n$. -/
theorem ne_zero_and_order_bound_of_jacMinor_ne_zero {n : ℕ}
    {f g : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ} {e : Fin n → Fin n ⊕ Fin n}
    (hJ : jacMinor f g e ≠ 0) :
    (∀ i : Fin n, f i ≠ 0 ∧ g i ≠ 0) ∧
      ∑ i : Fin n, ((f i).order.toNat + (g i).order.toNat) ≤
        (jacMinor f g e).order.toNat + n := by
  have hfg_ne : ∀ i : Fin n, f i ≠ 0 ∧ g i ≠ 0 := by
    intro i
    constructor
    · intro h0
      apply hJ
      rw [jacMinor]
      refine Matrix.det_eq_zero_of_row_eq_zero i fun l ↦ ?_
      simp [serRationalGrad, h0]
    · intro h0
      apply hJ
      rw [jacMinor]
      refine Matrix.det_eq_zero_of_row_eq_zero i fun l ↦ ?_
      simp [serRationalGrad, h0]
  refine ⟨hfg_ne, ?_⟩
  have hle_enat : (∑ i : Fin n, ((f i).order + (g i).order)) ≤ (jacMinor f g e).order + n := by
    rw [jacMinor, ← Matrix.det_transpose, Matrix.det_apply]
    have hterm : ∀ τ : Equiv.Perm (Fin n),
        (∑ i : Fin n, ((f i).order + (g i).order)) ≤
          (Equiv.Perm.sign τ •
            ∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i))).order + (n : ℕ∞) := by
      intro τ
      have hsign_ord :
          (∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i))).order ≤
            (Equiv.Perm.sign τ •
              ∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i))).order := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
        · simp [h1]
        · simp [h1, MvPowerSeries.order_neg]
      have hprod_le :
          (∑ i : Fin n, ((f i).order + (g i).order)) ≤
            (∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i))).order + (n : ℕ∞) := by
        calc
          (∑ i : Fin n, ((f i).order + (g i).order))
              ≤ ∑ i : Fin n, ((serRationalGrad (f i) (g i) (e (τ i))).order + 1) :=
                Finset.sum_le_sum fun i _ ↦ order_le_serRationalGrad_add_one (f i) (g i) (e (τ i))
          _ = (∑ i : Fin n, (serRationalGrad (f i) (g i) (e (τ i))).order) + (n : ℕ∞) := by
                rw [Finset.sum_add_distrib]
                simp
          _ ≤ (∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i))).order + (n : ℕ∞) :=
                add_le_add_left (MvPowerSeries.le_order_prod _ _) (n : ℕ∞)
      exact hprod_le.trans (add_le_add_left hsign_ord (n : ℕ∞))
    have hsum_le : ∀ s : Finset (Equiv.Perm (Fin n)),
        (∑ i : Fin n, ((f i).order + (g i).order)) ≤
          (∑ τ ∈ s, Equiv.Perm.sign τ •
            ∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i))).order + (n : ℕ∞) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert τ s hτ ih =>
        rw [Finset.sum_insert hτ]
        have hmin := MvPowerSeries.min_order_le_add
          (f := Equiv.Perm.sign τ • ∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i)))
          (g := ∑ σ ∈ s, Equiv.Perm.sign σ •
            ∏ i : Fin n, serRationalGrad (f i) (g i) (e (σ i)))
        calc
          (∑ i : Fin n, ((f i).order + (g i).order))
              ≤ min ((Equiv.Perm.sign τ •
                    ∏ i : Fin n, serRationalGrad (f i) (g i) (e (τ i))).order + (n : ℕ∞))
                  ((∑ σ ∈ s, Equiv.Perm.sign σ •
                    ∏ i : Fin n, serRationalGrad (f i) (g i) (e (σ i))).order + (n : ℕ∞)) :=
                le_min (hterm τ) ih
          _ = min _ _ + (n : ℕ∞) := min_add_add_right _ _ (n : ℕ∞)
          _ ≤ _ := add_le_add_left hmin (n : ℕ∞)
    simpa [Matrix.transpose_apply, Matrix.of_apply] using hsum_le Finset.univ
  have hlhs : (∑ i : Fin n, ((f i).order + (g i).order)) =
      ((∑ i : Fin n, ((f i).order.toNat + (g i).order.toNat) : ℕ) : ℕ∞) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_add]
    conv_lhs => rw [order_eq_coe_toNat (hfg_ne i).1, order_eq_coe_toNat (hfg_ne i).2]
  rw [hlhs, order_eq_coe_toNat hJ, ← Nat.cast_add] at hle_enat
  exact Nat.cast_le.mp hle_enat

/-- The degree $a + b - 1$ homogeneous part of `serRationalGrad u v k` equals the cleared
polynomial derivative of the leading homogeneous parts of $u$ and $v$. -/
theorem homogPoly_serRationalGrad {n : ℕ}
    {u v : MvPowerSeries (Fin n ⊕ Fin n) ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpos : 1 ≤ u.order.toNat + v.order.toNat) (k : Fin n ⊕ Fin n) :
    let a := u.order.toNat
    let b := v.order.toNat
    let d := a + b - 1
    (d : ℕ∞) ≤ (serRationalGrad u v k).order ∧
      homogPoly d (serRationalGrad u v k) =
        homogPoly b v * MvPolynomial.pderiv k (homogPoly a u) -
          homogPoly a u * MvPolynomial.pderiv k (homogPoly b v) := by
  intro a b d
  have hd_le : (d : ℕ∞) ≤ (serRationalGrad u v k).order := by
    have h1 := order_le_serRationalGrad_add_one u v k
    rw [order_eq_coe_toNat hu, order_eq_coe_toNat hv, ← Nat.cast_add] at h1
    by_cases h0 : serRationalGrad u v k = 0
    · rw [h0]
      simp
    · rw [order_eq_coe_toNat h0, ← Nat.cast_one, ← Nat.cast_add] at h1
      have hnat : a + b ≤ (serRationalGrad u v k).order.toNat + 1 := Nat.cast_le.mp h1
      rw [order_eq_coe_toNat h0]
      exact Nat.cast_le.mpr (by omega)
  refine ⟨hd_le, ?_⟩
  rw [serRationalGrad, homogPoly_sub]
  have hterm1 : homogPoly d (v * MvPowerSeries.pderiv k u) =
      homogPoly b v * MvPolynomial.pderiv k (homogPoly a u) := by
    by_cases ha : a = 0
    · have hhom0 : (homogPoly a u).IsHomogeneous 0 := ha ▸ isHomogeneous_homogPoly 0 u
      have hC : homogPoly a u = MvPolynomial.C ((homogPoly a u).coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          (MvPolynomial.IsHomogeneous.totalDegree_le hhom0 |> Nat.eq_zero_of_le_zero)
      rw [hC, MvPolynomial.pderiv_C, mul_zero]
      refine homogPoly_of_lt_order ?_
      have hlt : (d : ℕ∞) < (b : ℕ∞) := Nat.cast_lt.mpr (by omega)
      calc
        (d : ℕ∞) < (b : ℕ∞) := hlt
        _ = v.order := (order_eq_coe_toNat hv).symm
        _ ≤ v.order + (MvPowerSeries.pderiv k u).order := le_self_add
        _ = (v * MvPowerSeries.pderiv k u).order := (MvPowerSeries.order_mul _ _).symm
    · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha
      have hpd_le : ((a - 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.pderiv k u).order := by
        have h1 := order_le_pderiv_add_one u k
        by_cases h0 : MvPowerSeries.pderiv k u = 0
        · rw [h0]
          simp
        · rw [order_eq_coe_toNat hu, order_eq_coe_toNat h0, ← Nat.cast_one, ← Nat.cast_add] at h1
          have hnat : a ≤ (MvPowerSeries.pderiv k u).order.toNat + 1 := Nat.cast_le.mp h1
          rw [order_eq_coe_toNat h0]
          exact Nat.cast_le.mpr (by omega)
      have hd_eq : d = b + (a - 1) := by omega
      rw [hd_eq, homogPoly_mul_of_le_order (order_eq_coe_toNat hv).ge hpd_le,
        ← pderiv_homogPoly k (a - 1) u, Nat.sub_add_cancel ha1]
  have hterm2 : homogPoly d (u * MvPowerSeries.pderiv k v) =
      homogPoly a u * MvPolynomial.pderiv k (homogPoly b v) := by
    by_cases hb : b = 0
    · have hhom0 : (homogPoly b v).IsHomogeneous 0 := hb ▸ isHomogeneous_homogPoly 0 v
      have hC : homogPoly b v = MvPolynomial.C ((homogPoly b v).coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
          (MvPolynomial.IsHomogeneous.totalDegree_le hhom0 |> Nat.eq_zero_of_le_zero)
      rw [hC, MvPolynomial.pderiv_C, mul_zero]
      refine homogPoly_of_lt_order ?_
      have hlt : (d : ℕ∞) < (a : ℕ∞) := Nat.cast_lt.mpr (by omega)
      calc
        (d : ℕ∞) < (a : ℕ∞) := hlt
        _ = u.order := (order_eq_coe_toNat hu).symm
        _ ≤ u.order + (MvPowerSeries.pderiv k v).order := le_self_add
        _ = (u * MvPowerSeries.pderiv k v).order := (MvPowerSeries.order_mul _ _).symm
    · have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
      have hpd_le : ((b - 1 : ℕ) : ℕ∞) ≤ (MvPowerSeries.pderiv k v).order := by
        have h1 := order_le_pderiv_add_one v k
        by_cases h0 : MvPowerSeries.pderiv k v = 0
        · rw [h0]
          simp
        · rw [order_eq_coe_toNat hv, order_eq_coe_toNat h0, ← Nat.cast_one, ← Nat.cast_add] at h1
          have hnat : b ≤ (MvPowerSeries.pderiv k v).order.toNat + 1 := Nat.cast_le.mp h1
          rw [order_eq_coe_toNat h0]
          exact Nat.cast_le.mpr (by omega)
      have hd_eq : d = a + (b - 1) := by omega
      rw [hd_eq, homogPoly_mul_of_le_order (order_eq_coe_toNat hu).ge hpd_le,
        ← pderiv_homogPoly k (b - 1) v, Nat.sub_add_cancel hb1]
  rw [hterm1, hterm2]

private lemma pderiv_mul_mvPowerSeries {σ : Type*} (k : σ) (f g : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv k (f * g) =
      f * MvPowerSeries.pderiv k g + g * MvPowerSeries.pderiv k f := by
  simp [smul_eq_mul]

private lemma pderiv_prod_mvPowerSeries {σ ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → MvPowerSeries σ ℂ) (k : σ) :
    MvPowerSeries.pderiv k (∏ i ∈ s, f i) =
      ∑ i ∈ s, (∏ l ∈ s.erase i, f l) * MvPowerSeries.pderiv k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul_mvPowerSeries, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
    ring

private lemma serRationalGrad_single_monomial {n : ℕ}
    (f g : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ) (d : Fin n → ℕ)
    (m : Fin n →₀ ℕ) (hm : ∀ i, m i ≤ d i) (k : Fin n ⊕ Fin n) :
    serRationalGrad
      (∏ i : Fin n, f i ^ m i * g i ^ (d i - m i))
      (∏ i : Fin n, g i ^ d i) k =
    ∑ i : Fin n,
      (if d i = 0 then 0 else
        ((∏ l ∈ Finset.univ.erase i, g l ^ d l) * g i ^ (d i - 1)) *
          (MvPowerSeries.C (m i : ℂ) * (f i ^ (m i - 1) * g i ^ (d i - m i)) *
            ∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l))) *
      serRationalGrad (f i) (g i) k := by
  rw [serRationalGrad, pderiv_prod_mvPowerSeries, pderiv_prod_mvPowerSeries,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hdi : d i = 0
  · have hmi : m i = 0 := Nat.eq_zero_of_le_zero (hdi ▸ hm i)
    simp [hdi, hmi]
  · simp only [hdi, ↓reduceIte]
    have hdi1 : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr hdi
    have hgd : (∏ l : Fin n, g l ^ d l) = g i ^ d i * ∏ l ∈ Finset.univ.erase i, g l ^ d l :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ g l ^ d l) (Finset.mem_univ i)).symm
    have htm : (∏ l : Fin n, f l ^ m l * g l ^ (d l - m l)) =
        (f i ^ m i * g i ^ (d i - m i)) *
          ∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l) :=
      (Finset.mul_prod_erase Finset.univ (fun l ↦ f l ^ m l * g l ^ (d l - m l))
        (Finset.mem_univ i)).symm
    have h1d : g i ^ d i * MvPowerSeries.pderiv k (f i ^ m i * g i ^ (d i - m i)) -
        (f i ^ m i * g i ^ (d i - m i)) * MvPowerSeries.pderiv k (g i ^ d i) =
        g i ^ (d i - 1) * (MvPowerSeries.C (m i : ℂ) * (f i ^ (m i - 1) * g i ^ (d i - m i))) *
          serRationalGrad (f i) (g i) k := by
      have hpg : MvPowerSeries.pderiv k (g i ^ d i) =
          MvPowerSeries.C (d i : ℂ) * g i ^ (d i - 1) * MvPowerSeries.pderiv k (g i) := by
        rw [← Nat.sub_add_cancel hdi1, MvPowerSeries.pderiv_pow]
        simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
        rw [← map_natCast (MvPowerSeries.C (σ := Fin n ⊕ Fin n) (R := ℂ)), map_add, map_one]
      rw [pderiv_mul_mvPowerSeries, hpg, serRationalGrad]
      by_cases hmi : m i = 0
      · have hsub0 : d i - m i = d i := by omega
        rw [hsub0, hmi, pow_zero, MvPowerSeries.pderiv_one, hpg]
        simp
      · have hmi1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr hmi
        have hpf : MvPowerSeries.pderiv k (f i ^ m i) =
            MvPowerSeries.C (m i : ℂ) * f i ^ (m i - 1) * MvPowerSeries.pderiv k (f i) := by
          rw [← Nat.sub_add_cancel hmi1, MvPowerSeries.pderiv_pow]
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
          rw [← map_natCast (MvPowerSeries.C (σ := Fin n ⊕ Fin n) (R := ℂ)), map_add, map_one]
        have hfi_split : f i ^ m i = f i ^ (m i - 1) * f i := by
          conv_lhs => rw [← Nat.sub_add_cancel hmi1, pow_succ]
        have hgi_split : g i ^ d i = g i ^ (d i - 1) * g i := by
          conv_lhs => rw [← Nat.sub_add_cancel hdi1, pow_succ]
        by_cases hmeq : m i = d i
        · have hsub0 : d i - m i = 0 := by omega
          rw [hsub0, pow_zero, MvPowerSeries.pderiv_one, hpf, hfi_split, hgi_split, hmeq]
          ring
        · have hsub1 : 1 ≤ d i - m i := by have := hm i; omega
          have hpg2 : MvPowerSeries.pderiv k (g i ^ (d i - m i)) =
              MvPowerSeries.C ((d i - m i : ℕ) : ℂ) * g i ^ (d i - m i - 1) *
                MvPowerSeries.pderiv k (g i) := by
            rw [← Nat.sub_add_cancel hsub1, MvPowerSeries.pderiv_pow]
            simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
            rw [← map_natCast (MvPowerSeries.C (σ := Fin n ⊕ Fin n) (R := ℂ)), map_add, map_one]
          have hCsub :
              (MvPowerSeries.C ((d i - m i : ℕ) : ℂ) : MvPowerSeries (Fin n ⊕ Fin n) ℂ) =
                MvPowerSeries.C (d i : ℂ) - MvPowerSeries.C (m i : ℂ) := by
            rw [← map_sub, Nat.cast_sub (hm i)]
          have hgi_pow :
              g i ^ d i * g i ^ (d i - m i - 1) = g i ^ (d i - 1) * g i ^ (d i - m i) := by
            rw [← pow_add, ← pow_add]
            congr 1
            have := hm i
            omega
          rw [hpf, hpg2, hCsub]
          calc
            g i ^ d i * (f i ^ m i * ((MvPowerSeries.C (d i : ℂ) - MvPowerSeries.C (m i : ℂ)) *
                  g i ^ (d i - m i - 1) * MvPowerSeries.pderiv k (g i)) +
                g i ^ (d i - m i) * (MvPowerSeries.C (m i : ℂ) * f i ^ (m i - 1) *
                  MvPowerSeries.pderiv k (f i))) -
              f i ^ m i * g i ^ (d i - m i) *
                (MvPowerSeries.C (d i : ℂ) * g i ^ (d i - 1) * MvPowerSeries.pderiv k (g i))
                = (g i ^ d i) * (MvPowerSeries.C (m i : ℂ) * f i ^ (m i - 1) *
                    MvPowerSeries.pderiv k (f i) * g i ^ (d i - m i)) +
                  (g i ^ d i * g i ^ (d i - m i - 1)) * f i ^ m i *
                    (MvPowerSeries.C (d i : ℂ) - MvPowerSeries.C (m i : ℂ)) *
                    MvPowerSeries.pderiv k (g i) -
                  g i ^ (d i - 1) * g i ^ (d i - m i) * f i ^ m i *
                    MvPowerSeries.C (d i : ℂ) * MvPowerSeries.pderiv k (g i) := by ring
            _ = (g i ^ (d i - 1) * g i) * (MvPowerSeries.C (m i : ℂ) * f i ^ (m i - 1) *
                    MvPowerSeries.pderiv k (f i) * g i ^ (d i - m i)) +
                  (g i ^ (d i - 1) * g i ^ (d i - m i)) * (f i ^ (m i - 1) * f i) *
                    (MvPowerSeries.C (d i : ℂ) - MvPowerSeries.C (m i : ℂ)) *
                    MvPowerSeries.pderiv k (g i) -
                  g i ^ (d i - 1) * g i ^ (d i - m i) * (f i ^ (m i - 1) * f i) *
                    MvPowerSeries.C (d i : ℂ) * MvPowerSeries.pderiv k (g i) := by
                  rw [hgi_pow, ← hgi_split, ← hfi_split]
            _ = g i ^ (d i - 1) *
                  (MvPowerSeries.C (m i : ℂ) * (f i ^ (m i - 1) * g i ^ (d i - m i))) *
                  (g i * MvPowerSeries.pderiv k (f i) - f i * MvPowerSeries.pderiv k (g i)) := by
                  ring
    calc
      (∏ l : Fin n, g l ^ d l) *
          ((∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l)) *
            MvPowerSeries.pderiv k (f i ^ m i * g i ^ (d i - m i))) -
        (∏ l : Fin n, f l ^ m l * g l ^ (d l - m l)) *
          ((∏ l ∈ Finset.univ.erase i, g l ^ d l) * MvPowerSeries.pderiv k (g i ^ d i))
          = (∏ l ∈ Finset.univ.erase i, g l ^ d l) *
              (∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l)) *
              (g i ^ d i * MvPowerSeries.pderiv k (f i ^ m i * g i ^ (d i - m i)) -
                (f i ^ m i * g i ^ (d i - m i)) * MvPowerSeries.pderiv k (g i ^ d i)) := by
            conv_lhs => rw [hgd, htm]
            ring
      _ = (∏ l ∈ Finset.univ.erase i, g l ^ d l) *
              (∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l)) *
              (g i ^ (d i - 1) *
                (MvPowerSeries.C (m i : ℂ) * (f i ^ (m i - 1) * g i ^ (d i - m i))) *
                serRationalGrad (f i) (g i) k) := by rw [h1d]
      _ = (∏ l ∈ Finset.univ.erase i, g l ^ d l) * g i ^ (d i - 1) *
            (MvPowerSeries.C (m i : ℂ) * (f i ^ (m i - 1) * g i ^ (d i - m i)) *
              ∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l)) *
            serRationalGrad (f i) (g i) k := by ring

/-- Chain rule for the cleared-denominator rational gradient of a polynomial combination
$H(f_0/g_0, \dots, f_{n-1}/g_{n-1})$. -/
theorem serRationalGrad_linear_comb {n : ℕ}
    (f g : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (H : MvPolynomial (Fin n) ℂ) (d : Fin n → ℕ)
    (hd : ∀ m ∈ H.support, ∀ i, m i ≤ d i) (k : Fin n ⊕ Fin n) :
    let f' : MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
      ∑ m ∈ H.support, MvPowerSeries.C (H.coeff m) * ∏ i : Fin n, f i ^ m i * g i ^ (d i - m i)
    let g' : MvPowerSeries (Fin n ⊕ Fin n) ℂ := ∏ i : Fin n, g i ^ d i
    let V : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ := fun i ↦
      (∏ l ∈ Finset.univ.erase i, g l ^ d l) * g i ^ (d i - 1)
    let Cser : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ := fun i ↦
      ∑ m ∈ H.support,
        MvPowerSeries.C (H.coeff m * (m i : ℂ)) *
          (f i ^ (m i - 1) * g i ^ (d i - m i)) *
          ∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l)
    let A : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ := fun i ↦
      if d i = 0 then 0 else V i * Cser i
    serRationalGrad f' g' k = ∑ i : Fin n, A i * serRationalGrad (f i) (g i) k := by
  intro f' g' V Cser A
  have hlhs : serRationalGrad f' g' k =
      ∑ m ∈ H.support, MvPowerSeries.C (H.coeff m) *
        serRationalGrad (∏ i : Fin n, f i ^ m i * g i ^ (d i - m i)) g' k := by
    simp only [serRationalGrad, f', map_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [pderiv_mul_mvPowerSeries, MvPowerSeries.pderiv_C, mul_zero, add_zero]
    ring
  rw [hlhs]
  have hsub : ∀ m ∈ H.support,
      MvPowerSeries.C (H.coeff m) *
        serRationalGrad (∏ i : Fin n, f i ^ m i * g i ^ (d i - m i)) g' k =
      ∑ i : Fin n,
        (if d i = 0 then 0 else
          V i * (MvPowerSeries.C (H.coeff m * (m i : ℂ)) *
            (f i ^ (m i - 1) * g i ^ (d i - m i)) *
            ∏ l ∈ Finset.univ.erase i, f l ^ m l * g l ^ (d l - m l))) *
        serRationalGrad (f i) (g i) k := by
    intro m hm
    rw [serRationalGrad_single_monomial f g d m (hd m hm) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hdi : d i = 0
    · simp [hdi]
    · simp only [hdi, ↓reduceIte, V, map_mul]
      ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hdi : d i = 0
  · simp [A, hdi]
  · simp only [A, hdi, ↓reduceIte, Cser, Finset.mul_sum, Finset.sum_mul]

/-- Replacing row $j$ of the Jacobian matrix by a linear combination $\sum_i A_i \nabla (f_i/g_i)$
multiplies the Jacobian minor by $A_j$. -/
theorem jacMinor_update_eq_mul {n : ℕ}
    {f g : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ} {e : Fin n → Fin n ⊕ Fin n}
    (j : Fin n) (u' v' : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (A : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (hlin : ∀ k : Fin n ⊕ Fin n,
      serRationalGrad u' v' k = ∑ i : Fin n, A i * serRationalGrad (f i) (g i) k) :
    jacMinor (Function.update f j u') (Function.update g j v') e = A j * jacMinor f g e := by
  let M : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n ⊕ Fin n) ℂ) :=
    Matrix.of fun i l ↦ serRationalGrad (f i) (g i) (e l)
  let M' : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n ⊕ Fin n) ℂ) :=
    Matrix.of fun i l ↦
      serRationalGrad (Function.update f j u' i) (Function.update g j v' i) (e l)
  have hM' : M' = M.updateRow j (∑ i : Fin n, A i • M i) := by
    apply Matrix.ext
    intro i l
    by_cases hij : i = j
    · subst hij
      simp only [M', M, Matrix.of_apply, Matrix.updateRow_self, Function.update_self,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hlin (e l)
    · simp [M', M, Matrix.updateRow_ne hij, Function.update_of_ne hij]
  change M'.det = A j * M.det
  rw [hM', Matrix.det_updateRow_sum, smul_eq_mul]

/-- Replacing one member of a Poisson-commuting family of power-series ratios by a functional
combination preserves pairwise Poisson commutativity. -/
theorem serRationalBracket_update_zero {n : ℕ}
    {f g : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ}
    (hcomm : ∀ i₁ i₂ : Fin n, serRationalBracket (f i₁) (g i₁) (f i₂) (g i₂) = 0)
    (j : Fin n) (u' v' : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (A : Fin n → MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (hlin : ∀ k : Fin n ⊕ Fin n,
      serRationalGrad u' v' k = ∑ i : Fin n, A i * serRationalGrad (f i) (g i) k) :
    ∀ i₁ i₂ : Fin n,
      serRationalBracket (Function.update f j u' i₁) (Function.update g j v' i₁)
        (Function.update f j u' i₂) (Function.update g j v' i₂) = 0 := by
  have hleft : ∀ i₂ : Fin n, serRationalBracket u' v' (f i₂) (g i₂) = 0 := by
    intro i₂
    simp only [serRationalBracket, hlin, Finset.sum_mul, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfac : (∑ l : Fin n,
        (A i * serRationalGrad (f i) (g i) (Sum.inr l) *
            serRationalGrad (f i₂) (g i₂) (Sum.inl l) -
          A i * serRationalGrad (f i) (g i) (Sum.inl l) *
            serRationalGrad (f i₂) (g i₂) (Sum.inr l))) =
        A i * serRationalBracket (f i) (g i) (f i₂) (g i₂) := by
      rw [serRationalBracket, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfac, hcomm i i₂, mul_zero]
  have hanti : ∀ (a₁ b₁ a₂ b₂ : MvPowerSeries (Fin n ⊕ Fin n) ℂ),
      serRationalBracket a₁ b₁ a₂ b₂ = -serRationalBracket a₂ b₂ a₁ b₁ := by
    intro a₁ b₁ a₂ b₂
    simp only [serRationalBracket, ← Finset.sum_neg_distrib, neg_sub, mul_comm]
  intro i₁ i₂
  by_cases h1 : i₁ = j <;> by_cases h2 : i₂ = j
  · subst h1; subst h2
    simp only [Function.update_self, serRationalBracket]
    refine Finset.sum_eq_zero fun l _ ↦ by ring
  · subst h1
    simp only [Function.update_self, Function.update_of_ne h2]
    exact hleft i₂
  · subst h2
    simp only [Function.update_self, Function.update_of_ne h1]
    rw [hanti, hleft i₁, neg_zero]
  · simp only [Function.update_of_ne h1, Function.update_of_ne h2]
    exact hcomm i₁ i₂

end PowerSeriesReduction

end Dynamics
