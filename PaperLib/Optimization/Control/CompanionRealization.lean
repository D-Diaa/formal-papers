/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.LinearAlgebra.Charpoly.FaddeevLeVerrier
public import PaperLib.Optimization.Control.TransferFunction

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Companion SISO Realizations, Impulse Convolution, and Fraction-Free Routh Certificates

This module constructs controller-canonical SISO realizations on `(Matrix.companion n p)ᵀ`,
establishes a minimality-free impulse-response and causal Duhamel output-to-output convolution
identity for proper numerator ratios $P_1(s) / P_2(s)$ of arbitrary state-space triples, and
provides computable Faddeev–LeVerrier integer numerator extraction together with a verified
fraction-free continued-fraction Routh–Hurwitz certificate over $\mathbb{Z}$.

## Main declarations

- **Controller-canonical companion SISO realization (`namespace Matrix`)**:
  `Matrix.companionLastVec`, `Matrix.sisoNumerPoly_companion_transpose`,
  `Matrix.sisoNumerPoly_companion`, `Matrix.isHurwitzStable_companion_transpose_iff`.
- **Minimality-free proper numerator-ratio convolution (`namespace Matrix`)**:
  `Matrix.sisoNumerPoly_eq_zero_iff_forall_markovParam_eq_zero`,
  `Matrix.exists_companion_impulse_convolution`.
- **Computable Faddeev–LeVerrier numerators and fraction-free Routh certificate**:
  `Polynomial.intListPoly`, `Polynomial.intListPoly_stripIntPolyZeros`,
  `Polynomial.intRouthHurwitzCheck`, `Polynomial.eval_ne_zero_of_re_nonneg_of_intRouthHurwitzCheck`,
  `Matrix.intFaddeevStep`, `Matrix.intFaddeevStep_eq_faddeevMatrix`,
  `Matrix.intAdjugateNumerList`, `Matrix.intListPoly_intAdjugateNumerList`.
- **Non-vacuity and sharpness witnesses (under standard Lean axioms)**:
  `Polynomial.intRouthHurwitzCheck_witness_and_hopf_sharpness`,
  `Matrix.companion_transpose_hurwitz_and_non_hurwitz_fin_two`.
-/

@[expose] public section


open PaperLib PaperLib.Matrix
open Filter MeasureTheory Polynomial
open scoped Matrix Topology Matrix.Norms.L2Operator

namespace Matrix

/-! ### Section 1: Controller-Canonical Companion SISO Realization -/

section CompanionRealization
variable {R : Type*} [CommRing R]

/-- Final-coordinate unit vector on `Fin n` ($1$ at index $n - 1$, $0$ elsewhere; empty on
`Fin 0`). -/
def companionLastVec (n : ℕ) : Fin n → R :=
  fun i ↦ if i.1 + 1 < n then 0 else 1

theorem companionLastVec_def (n : ℕ) :
    companionLastVec (R := R) n = fun i ↦ if i.1 + 1 < n then 0 else 1 := rfl

@[simp, grind =]
theorem companionLastVec_apply (n : ℕ) (i : Fin n) :
    companionLastVec (R := R) n i = if i.1 + 1 < n then 0 else 1 := rfl

private lemma eq_of_monic_mul_eq {q f g : R[X]} (hq : q.Monic) (h : q * f = q * g) : f = g := by
  by_contra hne
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hlead_ne : (f - g).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hsub
  have hzero : q * (f - g) = 0 := by rw [mul_sub, h, sub_self]
  have hc := congrArg (fun u : R[X] ↦ u.coeff (q.natDegree + (f - g).natDegree)) hzero
  rw [Polynomial.coeff_mul_degree_add_degree, hq.leadingCoeff, one_mul, Polynomial.coeff_zero] at hc
  exact hlead_ne hc

private lemma charmatrix_companion_transpose_mulVec_pow (n : ℕ) (p : R[X]) :
    ((companion n p)ᵀ).charmatrix *ᵥ (fun j : Fin n ↦ (X : R[X]) ^ j.1) =
      ((companion n p)ᵀ).charpoly • (Polynomial.C ∘ companionLastVec (R := R) n) := by
  have hcm : ((companion n p)ᵀ).charmatrix =
      diagonal (fun _ : Fin n ↦ (X : R[X])) - ((companion n p)ᵀ).map C :=
    Matrix.ext fun r s ↦ by by_cases hrs : r = s <;> simp [charmatrix, hrs]
  funext i
  have hdiag : (diagonal (fun _ : Fin n ↦ (X : R[X])) *ᵥ fun j : Fin n ↦ (X : R[X]) ^ j.1) i =
      X ^ (i.1 + 1) := by
    rw [mulVec_diagonal, pow_succ']
  have hsub_i : (((companion n p)ᵀ).charmatrix *ᵥ fun j : Fin n ↦ (X : R[X]) ^ j.1) i =
      X ^ (i.1 + 1) - ∑ j : Fin n, C (companion n p j i) * (X : R[X]) ^ j.1 := by
    rw [hcm, sub_mulVec, Pi.sub_apply, hdiag]
    simp [mulVec, dotProduct]
  rw [hsub_i]
  simp only [Pi.smul_apply, Function.comp_apply, companionLastVec_apply, smul_eq_mul]
  by_cases hi : i.1 + 1 < n
  · let i' : Fin n := ⟨i.1 + 1, hi⟩
    have hsum : ∑ j : Fin n, C (companion n p j i) * (X : R[X]) ^ j.1 = X ^ (i.1 + 1) := by
      rw [Finset.sum_eq_single i']
      · simp [i', companion_apply, hi]
      · intro j _ hji
        have hval : j.1 ≠ i.1 + 1 := fun hv ↦ hji (Fin.ext hv)
        simp [companion_apply, hi, hval]
      · intro hmem
        exact absurd (Finset.mem_univ i') hmem
    rw [hsum, sub_self, ite_eq_left hi, map_zero, mul_zero]
  · have hi_eq : i.1 + 1 = n := by omega
    have hsum : ∑ j : Fin n, C (companion n p j i) * (X : R[X]) ^ j.1 =
        -∑ j : Fin n, C (p.coeff j.1) * X ^ j.1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [companion_apply, hi]
    rw [hsum, sub_neg_eq_add, ite_eq_right hi, hi_eq, map_one, mul_one, charpoly_transpose,
      charpoly_companion_eq]

private lemma adjugate_charmatrix_companion_transpose_mulVec (n : ℕ) (p : R[X]) :
    ((companion n p)ᵀ).charmatrix.adjugate *ᵥ (Polynomial.C ∘ companionLastVec (R := R) n) =
      fun j : Fin n ↦ (X : R[X]) ^ j.1 := by
  have hadj := congrArg (((companion n p)ᵀ).charmatrix.adjugate *ᵥ ·)
    (charmatrix_companion_transpose_mulVec_pow n p)
  rw [mulVec_mulVec, adjugate_mul, ← charpoly, smul_mulVec, one_mulVec, mulVec_smul] at hadj
  funext j
  exact (eq_of_monic_mul_eq ((companion n p)ᵀ).charpoly_monic (congrFun hadj j)).symm

/-- For every $n \in \mathbb{N}$, $p \in R[X]$, and readout $r : \mathrm{Fin}\,n \to R$, the
controller-canonical companion pair `((companion n p)ᵀ, companionLastVec n)` realizes the exact
numerator polynomial $\sum_{j < n} r_j X^j$. -/
@[simp]
theorem sisoNumerPoly_companion_transpose (n : ℕ) (p : R[X]) (r : Fin n → R) :
    sisoNumerPoly (companion n p)ᵀ (companionLastVec n) r =
      ∑ j : Fin n, C (r j) * X ^ j.1 := by
  rw [sisoNumerPoly_def, adjugate_charmatrix_companion_transpose_mulVec]
  simp [dotProduct]

/-- Dual observer-canonical companion numerator identity for `Matrix.companion n p`. -/
@[simp]
theorem sisoNumerPoly_companion (n : ℕ) (p : R[X]) (r : Fin n → R) :
    sisoNumerPoly (companion n p) r (companionLastVec n) =
      ∑ j : Fin n, C (r j) * X ^ j.1 := by
  let M : Matrix (Fin n) (Fin n) R[X] := ((companion n p)ᵀ).charmatrix.adjugate
  have hcm : ((companion n p)ᵀ).charmatrix = ((companion n p).charmatrix)ᵀ :=
    Matrix.ext fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp [charmatrix_apply_eq]
      · simp [charmatrix_apply_ne _ _ _ hij, charmatrix_apply_ne _ _ _ (Ne.symm hij)]
  have htr : ((companion n p).charmatrix).adjugate = Mᵀ := by
    dsimp [M]; rw [hcm, adjugate_transpose, transpose_transpose]
  have hexpand : sisoNumerPoly (companion n p) r (companionLastVec n) =
      ∑ i : Fin n, ∑ j : Fin n, C (companionLastVec n i) * (M j i * C (r j)) := by
    rw [sisoNumerPoly_def, htr]
    simp only [dotProduct, mulVec, Function.comp_apply, transpose_apply, Finset.mul_sum]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, C (companionLastVec n i) * (M j i * C (r j))) =
      ∑ j : Fin n, C (r j) * (M *ᵥ (Polynomial.C ∘ companionLastVec (R := R) n)) j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexpand, hswap]
  dsimp [M]
  rw [adjugate_charmatrix_companion_transpose_mulVec]

/-- For a monic real polynomial $p \in \mathbb{R}[X]$ of degree $n$, `(companion n p)ᵀ` is Hurwitz
stable if and only if $p(z) \neq 0$ on the closed right half-plane $\{z \in \mathbb{C} \mid
0 \le \mathrm{Re}\,z\}$. -/
theorem isHurwitzStable_companion_transpose_iff {n : ℕ} {p : ℝ[X]} (hp : p.Monic)
    (hdeg : p.natDegree = n) :
    IsHurwitzStable (companion n p)ᵀ ↔
      ∀ z : ℂ, 0 ≤ z.re → (p.map Complex.ofRealHom).eval z ≠ 0 := by
  have hchar : ((companion n p)ᵀ).charpoly = p := by
    rw [charpoly_transpose]
    refine charpoly_companion_of_coeff ?_ ?_
    · rw [← hdeg]; exact hp.leadingCoeff
    · exact p.degree_le_natDegree.trans_eq (by rw [hdeg])
  rw [isHurwitzStable_iff, hchar]
  have haeval : ∀ z : ℂ, aeval z p = (p.map Complex.ofRealHom).eval z :=
    fun z ↦ (Polynomial.eval_map_algebraMap p z).symm
  constructor
  · intro h z hz hev
    exact not_lt_of_ge hz (h z ((haeval z).trans hev))
  · intro h z haev
    by_contra hge
    exact h z (not_lt.mp hge) ((haeval z).symm.trans haev)

end CompanionRealization

/-! ### Section 2: Minimality-Free Proper Numerator-Ratio Convolution -/

section ImpulseConvolution

/-- Over any commutative ring, `sisoNumerPoly A b c = 0` if and only if all Markov parameters
$m_k(A, b, c)$ vanish. -/
theorem sisoNumerPoly_eq_zero_iff_forall_markovParam_eq_zero {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (A : Matrix V V R) (b c : V → R) :
    sisoNumerPoly A b c = 0 ↔ ∀ m : ℕ, markovParam A b c m = 0 := by
  classical
  constructor
  · intro hzero m
    by_contra hm_ne
    have hex : ∃ k : ℕ, markovParam A b c k ≠ 0 := ⟨m, hm_ne⟩
    let k₀ := Nat.find hex
    have hrel : HasRelativeDegree A b c (k₀ + 1) :=
      ⟨Nat.succ_pos k₀, fun j hj ↦ not_ne_iff.mp (Nat.find_min hex (by omega)),
        by simpa using Nat.find_spec hex⟩
    exact hrel.sisoNumerPoly_ne_zero hzero
  · intro hmarkov
    ext m
    by_cases hm : Fintype.card V ≤ m
    · simp [coeff_sisoNumerPoly_eq_zero_of_card_le A b c hm]
    · push Not at hm
      have hidx : Fintype.card V - 1 - (Fintype.card V - 1 - m) = m := by omega
      have hk : Fintype.card V - 1 - m < Fintype.card V := by omega
      rw [← hidx, coeff_sisoNumerPoly_card_sub_one_sub A b c hk]
      simp [hmarkov]

private lemma dotProduct_exp_smul_mulVec_eq_zero_of_sisoNumerPoly_eq_zero {W : Type*} [Fintype W]
    [DecidableEq W] {M : Matrix W W ℝ} {b c : W → ℝ} (hzero : sisoNumerPoly M b c = 0) (t : ℝ) :
    dotProduct c (NormedSpace.exp (t • M) *ᵥ b) = 0 := by
  have hmarkov := (sisoNumerPoly_eq_zero_iff_forall_markovParam_eq_zero M b c).mp hzero
  let φ : Matrix W W ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun N ↦ dotProduct c (N *ᵥ b)
      map_add' := fun N₁ N₂ ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun r N ↦ by simp [smul_mulVec, dotProduct_smul] }
  have hsumM : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • M) ^ n)
      (NormedSpace.exp (t • M)) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact ((NormedSpace.expSeries_summable (𝕂 := ℝ) (t • M)).congr
      fun n ↦ NormedSpace.expSeries_apply_eq (t • M) n).hasSum
  have hsumφ := hsumM.map φ.toAddMonoidHom φ.continuous_of_finiteDimensional
  have hterms : (φ.toAddMonoidHom ∘ fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • (t • M) ^ n) =
      fun _ ↦ 0 := by
    ext n
    change φ (((Nat.factorial n : ℝ)⁻¹) • (t • M) ^ n) = 0
    rw [smul_pow, smul_smul, map_smul]
    change _ • markovParam M b c n = 0
    rw [hmarkov n, smul_zero]
  rw [hterms] at hsumφ
  exact hsumφ.unique hasSum_zero

private lemma continuous_exp_smul_real {W : Type*} [Fintype W] [DecidableEq W] (M : Matrix W W ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const M t).continuousAt

private lemma companion_transfer_eq_div {k : ℕ} {P₁ P₂ p : ℝ[X]} {μ₂ d₀ : ℝ} {r : Fin k → ℝ}
    (hμ₂ : μ₂ ≠ 0) (hp_def : p = μ₂⁻¹ • P₂) (hA₂_char : ((companion k p)ᵀ).charpoly = p)
    (hr_poly : ∑ j : Fin k, C (r j) * X ^ j.1 = μ₂⁻¹ • (P₁ - d₀ • P₂))
    {z : ℂ} (hz : (P₂.map Complex.ofRealHom).eval z ≠ 0) :
    (d₀ : ℂ) + sisoTransferFun ((companion k p)ᵀ.map Complex.ofReal)
        (Complex.ofReal ∘ companionLastVec k) (Complex.ofReal ∘ r) z =
      (P₁.map Complex.ofRealHom).eval z / (P₂.map Complex.ofRealHom).eval z := by
  set A₂ : Matrix (Fin k) (Fin k) ℝ := (companion k p)ᵀ
  set b₂ : Fin k → ℝ := companionLastVec k
  have hμ₂c : (μ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₂
  have hinv_ne : (μ₂ : ℂ)⁻¹ ≠ 0 := inv_ne_zero hμ₂c
  have hA₂_map : A₂.map Complex.ofReal = A₂.map Complex.ofRealHom := rfl
  have hb₂_map : (Complex.ofReal ∘ b₂) = (Complex.ofRealHom ∘ b₂) := rfl
  have hr_map : (Complex.ofReal ∘ r) = (Complex.ofRealHom ∘ r) := rfl
  have hdenom_eq : (sisoDenomPoly (A₂.map Complex.ofReal)).eval z =
      (μ₂ : ℂ)⁻¹ * (P₂.map Complex.ofRealHom).eval z := by
    rw [hA₂_map, sisoDenomPoly_map, sisoDenomPoly_def, hA₂_char, hp_def]
    simp [Polynomial.smul_eq_C_mul]
  have hdenom_ne : (sisoDenomPoly (A₂.map Complex.ofReal)).eval z ≠ 0 := by
    rw [hdenom_eq]; exact mul_ne_zero hinv_ne hz
  have hnumer_eq : (sisoNumerPoly (A₂.map Complex.ofReal)
      (Complex.ofReal ∘ b₂) (Complex.ofReal ∘ r)).eval z =
      (μ₂ : ℂ)⁻¹ * ((P₁ - d₀ • P₂).map Complex.ofRealHom).eval z := by
    rw [hA₂_map, hb₂_map, hr_map, sisoNumerPoly_map, sisoNumerPoly_companion_transpose, hr_poly]
    simp [Polynomial.smul_eq_C_mul]
  have hR_eval : ((P₁ - d₀ • P₂).map Complex.ofRealHom).eval z =
      (P₁.map Complex.ofRealHom).eval z - (d₀ : ℂ) * (P₂.map Complex.ofRealHom).eval z := by
    simp [Polynomial.smul_eq_C_mul]
  rw [sisoTransferFun_eq_div _ _ _ hdenom_ne, hdenom_eq, hnumer_eq, hR_eval]
  field_simp [hz, hinv_ne]
  ring

private lemma fromBlocks_companion_mulVec {V : Type*} [Fintype V] {k : ℕ}
    (A : Matrix V V ℝ) (c₂ : V → ℝ) (A₂ : Matrix (Fin k) (Fin k) ℝ) (b₂ : Fin k → ℝ)
    (v₁ : V → ℝ) (v₂ : Fin k → ℝ) :
    fromBlocks A 0 (vecMulVec b₂ c₂) A₂ *ᵥ Sum.elim v₁ v₂ =
      Sum.elim (A *ᵥ v₁) ((dotProduct c₂ v₁) • b₂ + A₂ *ᵥ v₂) := by
  ext x
  rcases x with i | j
  · simp [mulVec, dotProduct]
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply,
      vecMulVec_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma block_companion_sisoNumerPoly_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {k : ℕ} (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) {μ₂ d₀ : ℝ} {p : ℝ[X]} {r : Fin k → ℝ}
    (hp_def : p = μ₂⁻¹ • sisoNumerPoly A b c₂) (hp_monic : p.Monic)
    (hA₂_char : ((companion k p)ᵀ).charpoly = p)
    (hr_poly : ∑ j : Fin k, C (r j) * X ^ j.1 =
      μ₂⁻¹ • (sisoNumerPoly A b c₁ - d₀ • sisoNumerPoly A b c₂)) :
    sisoNumerPoly (fromBlocks A 0 (vecMulVec (companionLastVec k) c₂) (companion k p)ᵀ)
      (Sum.elim b 0) (Sum.elim (c₁ - d₀ • c₂) (-r)) = 0 := by
  set P₁ : ℝ[X] := sisoNumerPoly A b c₁
  set P₂ : ℝ[X] := sisoNumerPoly A b c₂
  set Rpoly : ℝ[X] := P₁ - d₀ • P₂
  set A₂ : Matrix (Fin k) (Fin k) ℝ := (companion k p)ᵀ
  set b₂ : Fin k → ℝ := companionLastVec k
  let M : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ := fromBlocks A 0 (vecMulVec b₂ c₂) A₂
  let B₀ : V ⊕ Fin k → ℝ := Sum.elim b 0
  let CΔ : V ⊕ Fin k → ℝ := Sum.elim (c₁ - d₀ • c₂) (-r)
  have heval_prod_zero : ∀ s : ℝ, ((sisoDenomPoly A) * p * sisoNumerPoly M B₀ CΔ).eval s = 0 := by
    intro s
    let D₁ : ℝ := (sisoDenomPoly A).eval s
    let D₂ : ℝ := p.eval s
    let u₁ : V → ℝ := (s • (1 : Matrix V V ℝ) - A).adjugate *ᵥ b
    let w₁ : V → ℝ := D₂ • u₁
    let w₂ : Fin k → ℝ :=
      (s • (1 : Matrix (Fin k) (Fin k) ℝ) - A₂).adjugate *ᵥ ((dotProduct c₂ u₁) • b₂)
    have hresA : (s • (1 : Matrix V V ℝ) - A) *ᵥ u₁ = D₁ • b := by
      dsimp [u₁, D₁]
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, sisoDenomPoly_eval]
    have hresA₂ : (s • (1 : Matrix (Fin k) (Fin k) ℝ) - A₂) *ᵥ w₂ =
        D₂ • ((dotProduct c₂ u₁) • b₂) := by
      dsimp [w₂, D₂]
      rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, ← hA₂_char, ← sisoDenomPoly_def,
        sisoDenomPoly_eval]
    have hresM : (s • (1 : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) - M) *ᵥ Sum.elim w₁ w₂ =
        (D₁ * D₂) • B₀ := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, fromBlocks_companion_mulVec]
      ext x
      rcases x with i | j
      · have hi := congrFun hresA i
        simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hi
        simp only [B₀, w₁, Pi.sub_apply, Pi.smul_apply, Sum.elim_inl, mulVec_smul, smul_eq_mul]
        linear_combination D₂ * hi
      · have hj := congrFun hresA₂ j
        simp only [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul] at hj
        simp only [B₀, w₁, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Sum.elim_inr,
          dotProduct_smul, smul_eq_mul, Pi.zero_apply, mul_zero]
        linear_combination hj
    have hadjM :=
      congrArg ((s • (1 : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ) - M).adjugate *ᵥ ·) hresM
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at hadjM
    have hdotM := congrArg (dotProduct CΔ) hadjM
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← sisoNumerPoly_eval] at hdotM
    have hCΔ_zero : dotProduct CΔ (Sum.elim w₁ w₂) = 0 := by
      have hP₁s : dotProduct c₁ u₁ = P₁.eval s := (sisoNumerPoly_eval A b c₁ s).symm
      have hP₂s : dotProduct c₂ u₁ = P₂.eval s := (sisoNumerPoly_eval A b c₂ s).symm
      have hdot_inl : dotProduct (c₁ - d₀ • c₂) w₁ = D₂ * Rpoly.eval s := by
        dsimp [w₁]
        rw [dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, hP₁s, hP₂s]
        simp [Rpoly, Polynomial.smul_eq_C_mul]
      have hdot_inr : dotProduct (-r) w₂ = -(P₂.eval s * (μ₂⁻¹ * Rpoly.eval s)) := by
        dsimp [w₂]
        rw [neg_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, hP₂s]
        have hrs : dotProduct r ((s • (1 : Matrix (Fin k) (Fin k) ℝ) - A₂).adjugate *ᵥ b₂) =
            μ₂⁻¹ * Rpoly.eval s := by
          rw [← sisoNumerPoly_eval A₂ b₂ r s, sisoNumerPoly_companion_transpose, hr_poly]
          simp [Polynomial.smul_eq_C_mul]
        rw [hrs]
      have hsum_dot : dotProduct CΔ (Sum.elim w₁ w₂) =
          dotProduct (c₁ - d₀ • c₂) w₁ + dotProduct (-r) w₂ := by
        simp [CΔ, dotProduct, Fintype.sum_sum_type]
      have hD₂ : D₂ = μ₂⁻¹ * P₂.eval s := by simp [D₂, hp_def]
      rw [hsum_dot, hdot_inl, hdot_inr, hD₂]; ring
    rw [hCΔ_zero, mul_zero] at hdotM
    simpa [D₁, D₂, mul_assoc] using hdotM.symm
  have hprod_zero : (sisoDenomPoly A) * p * sisoNumerPoly M B₀ CΔ = 0 :=
    Polynomial.funext fun s ↦ by simpa using heval_prod_zero s
  exact (mul_eq_zero.mp hprod_zero).resolve_left
    (mul_ne_zero (sisoDenomPoly_monic A).ne_zero hp_monic.ne_zero)

private lemma companion_impulse_convolution_eq {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) (A₂ : Matrix (Fin k) (Fin k) ℝ)
    {d₀ : ℝ} {r : Fin k → ℝ}
    (hnumer : sisoNumerPoly (fromBlocks A 0 (vecMulVec (companionLastVec k) c₂) A₂)
      (Sum.elim b 0) (Sum.elim (c₁ - d₀ • c₂) (-r)) = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ b) =
      d₀ * dotProduct c₂ (NormedSpace.exp (t • A) *ᵥ b) +
        ∫ τ in (0 : ℝ)..t,
          dotProduct r (NormedSpace.exp ((t - τ) • A₂) *ᵥ companionLastVec k) *
            dotProduct c₂ (NormedSpace.exp (τ • A) *ᵥ b) := by
  set b₂ : Fin k → ℝ := companionLastVec k
  let M : Matrix (V ⊕ Fin k) (V ⊕ Fin k) ℝ := fromBlocks A 0 (vecMulVec b₂ c₂) A₂
  let B₀ : V ⊕ Fin k → ℝ := Sum.elim b 0
  let CΔ : V ⊕ Fin k → ℝ := Sum.elim (c₁ - d₀ • c₂) (-r)
  let z₁ : ℝ → V → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ b
  let f₂ : ℝ → Fin k → ℝ := fun τ ↦ (dotProduct c₂ (z₁ τ)) • b₂
  let z₂ : ℝ → Fin k → ℝ := linearVariationOfConstants A₂ f₂ 0 0
  let Z : ℝ → V ⊕ Fin k → ℝ := fun s ↦ Sum.elim (z₁ s) (z₂ s)
  have hz₁_cont : Continuous z₁ := by
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s : ℝ ↦ ∑ j : V, NormedSpace.exp (s • A) i j * b j
    have hexp := continuous_exp_smul_real A
    fun_prop
  have hf₂_cont : Continuous f₂ :=
    continuous_pi fun j ↦ (Continuous.dotProduct continuous_const hz₁_cont).mul continuous_const
  have hz₂_cont : ContinuousOn z₂ (Set.Icc 0 t) :=
    continuousOn_linearVariationOfConstants A₂ 0 ht (hf₂_cont.intervalIntegrable 0 t)
  have hZ_cont : ContinuousOn Z (Set.Icc 0 t) := by
    refine continuousOn_pi.mpr fun x ↦ ?_
    rcases x with i | j
    · exact ((continuous_apply i).comp hz₁_cont).continuousOn
    · exact (continuous_apply j).comp_continuousOn hz₂_cont
  have hZ_int : ∀ s ∈ Set.Icc 0 t, Z s = Z 0 + ∫ τ in (0 : ℝ)..s, M *ᵥ Z τ := by
    intro s hs
    have hz₁_eq : z₁ s = b + ∫ τ in (0 : ℝ)..s, A *ᵥ z₁ τ := by
      have h0_int : IntervalIntegrable (0 : ℝ → V → ℝ) volume 0 s :=
        Continuous.intervalIntegrable continuous_const 0 s
      simpa [z₁, linearVariationOfConstants_zero_forcing] using
        integralEq_linearVariationOfConstants A b hs.1 h0_int s ⟨hs.1, le_rfl⟩
    have hz₂_eq : z₂ s = ∫ τ in (0 : ℝ)..s, (f₂ τ + A₂ *ᵥ z₂ τ) := by
      simpa [z₂, add_comm] using integralEq_linearVariationOfConstants A₂ (0 : Fin k → ℝ) hs.1
        (hf₂_cont.intervalIntegrable 0 s) s ⟨hs.1, le_rfl⟩
    have hMZ_int : IntervalIntegrable (fun τ ↦ M *ᵥ Z τ) volume 0 s :=
      ContinuousOn.intervalIntegrable <| by
        rw [Set.uIcc_of_le hs.1]
        exact M.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
          (hZ_cont.mono (Set.Icc_subset_Icc_right hs.2))
    ext x
    rcases x with i | j
    · have hproj :=
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)).intervalIntegral_comp_comm hMZ_int
      have hAz₁_int : IntervalIntegrable (fun τ ↦ A *ᵥ z₁ τ) volume 0 s :=
        (A.mulVecLin.toContinuousLinearMap.continuous.comp hz₁_cont).intervalIntegrable 0 s
      have hprojA := (ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm hAz₁_int
      have hcongr : (∫ τ in (0 : ℝ)..s, (M *ᵥ Z τ) (Sum.inl i)) =
          ∫ τ in (0 : ℝ)..s, (A *ᵥ z₁ τ) i :=
        intervalIntegral.integral_congr fun τ _ ↦ by simp [M, Z, fromBlocks_companion_mulVec]
      change z₁ s i = z₁ 0 i + (∫ τ in (0 : ℝ)..s, M *ᵥ Z τ) (Sum.inl i)
      dsimp only [ContinuousLinearMap.proj_apply] at hproj hprojA
      rw [show z₁ 0 i = b i by simp [z₁], congrFun hz₁_eq i, Pi.add_apply, ← hproj, hcongr,
        hprojA]
    · have hproj :=
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inr j)).intervalIntegral_comp_comm hMZ_int
      have hfA_cont : ContinuousOn (fun τ ↦ f₂ τ + A₂ *ᵥ z₂ τ) (Set.uIcc 0 s) := by
        rw [Set.uIcc_of_le hs.1]
        exact hf₂_cont.continuousOn.add
          (A₂.mulVecLin.toContinuousLinearMap.continuous.comp_continuousOn
            (hz₂_cont.mono (Set.Icc_subset_Icc_right hs.2)))
      have hprojB :=
        (ContinuousLinearMap.proj (R := ℝ) j).intervalIntegral_comp_comm
          (hfA_cont.intervalIntegrable (μ := volume))
      have hcongr : (∫ τ in (0 : ℝ)..s, (M *ᵥ Z τ) (Sum.inr j)) =
          ∫ τ in (0 : ℝ)..s, (f₂ τ + A₂ *ᵥ z₂ τ) j :=
        intervalIntegral.integral_congr fun τ _ ↦ by simp [M, Z, f₂, fromBlocks_companion_mulVec]
      change z₂ s j = z₂ 0 j + (∫ τ in (0 : ℝ)..s, M *ᵥ Z τ) (Sum.inr j)
      dsimp only [ContinuousLinearMap.proj_apply] at hproj hprojB
      rw [show z₂ 0 j = 0 by simp [z₂], zero_add, congrFun hz₂_eq j, ← hproj, hcongr, hprojB]
  have hZ_exp : Z t = NormedSpace.exp (t • M) *ᵥ B₀ := by
    have hZ0 : Z 0 = B₀ := by ext x; rcases x with i | j <;> simp [Z, z₁, z₂, B₀]
    simpa [hZ0] using eq_exp_smul_mulVec_of_integralEq_zero ht hZ_cont hZ_int t ⟨ht, le_rfl⟩
  have hvan := dotProduct_exp_smul_mulVec_eq_zero_of_sisoNumerPoly_eq_zero hnumer t
  rw [← hZ_exp] at hvan
  have hdot_Z : dotProduct CΔ (Z t) =
      dotProduct c₁ (z₁ t) - d₀ * dotProduct c₂ (z₁ t) - dotProduct r (z₂ t) := by
    have hsum : dotProduct CΔ (Z t) =
        dotProduct (c₁ - d₀ • c₂) (z₁ t) + dotProduct (-r) (z₂ t) := by
      simp [CΔ, Z, dotProduct, Fintype.sum_sum_type]
    rw [hsum, sub_dotProduct, smul_dotProduct, neg_dotProduct, smul_eq_mul]
    ring
  have hr_z₂ : dotProduct r (z₂ t) =
      ∫ τ in (0 : ℝ)..t,
        dotProduct r (NormedSpace.exp ((t - τ) • A₂) *ᵥ b₂) * dotProduct c₂ (z₁ τ) := by
    dsimp [z₂]; rw [linearVariationOfConstants_def]; simp only [sub_zero, mulVec_zero, zero_add]
    let φr : (Fin k → ℝ) →L[ℝ] ℝ :=
      ({ toFun := fun x ↦ dotProduct r x
         map_add' := fun x y ↦ dotProduct_add r x y
         map_smul' := fun c x ↦ by simp [dotProduct_smul] } : (Fin k → ℝ) →ₗ[ℝ] ℝ)
        |>.toContinuousLinearMap
    have hint_inner : IntervalIntegrable (fun τ ↦ NormedSpace.exp ((t - τ) • A₂) *ᵥ f₂ τ)
        volume 0 t := by
      refine Continuous.intervalIntegrable (continuous_pi fun j ↦ ?_) 0 t
      change Continuous fun τ : ℝ ↦ ∑ l : Fin k, NormedSpace.exp ((t - τ) • A₂) j l * f₂ τ l
      have hexp₂ : Continuous fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • A₂) :=
        (continuous_exp_smul_real A₂).comp (continuous_const.sub continuous_id)
      fun_prop
    change φr (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • A₂) *ᵥ f₂ τ) = _
    rw [← φr.intervalIntegral_comp_comm hint_inner]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    change dotProduct r (NormedSpace.exp ((t - τ) • A₂) *ᵥ ((dotProduct c₂ (z₁ τ)) • b₂)) = _
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [hdot_Z, hr_z₂] at hvan
  dsimp [z₁] at hvan
  linarith

private lemma volterra_convolution_fubini_eq {g₂ hker u : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hg₂_cont : Continuous g₂) (hhker_cont : Continuous hker)
    (hu : IntervalIntegrable u volume 0 t) :
    (∫ s in (0 : ℝ)..t, (∫ τ in (0 : ℝ)..(t - s), hker (t - s - τ) * g₂ τ) * u s) =
      ∫ σ in (0 : ℝ)..t, hker (t - σ) * ∫ s in (0 : ℝ)..σ, g₂ (σ - s) * u s := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) t)
  let K : ℝ → ℝ → ℝ := fun s σ ↦ if s ≤ σ then hker (t - σ) * g₂ (σ - s) * u s else 0
  have hu_int : Integrable u μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hu
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    have hker_prod_cont : Continuous fun q : ℝ × ℝ ↦ hker (t - q.2) * g₂ (q.2 - q.1) :=
      (hhker_cont.comp (continuous_const.sub continuous_snd)).mul
        (hg₂_cont.comp (continuous_snd.sub continuous_fst))
    obtain ⟨C₀, hC₀⟩ := (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t)).exists_bound_of_continuousOn
      hker_prod_cont.continuousOn
    set C := max C₀ 0
    have hdom : Integrable (fun q : ℝ × ℝ ↦ C * ‖u q.1‖) (μ.prod μ) :=
      (Integrable.mul_prod hu_int.norm (integrable_const C)).congr
        (Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hmeas_le : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} :=
      isClosed_le continuous_fst continuous_snd |>.measurableSet
    have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
      (hker_prod_cont.aestronglyMeasurable.mul
        (hu_int.aestronglyMeasurable.comp_fst)).indicator hmeas_le
    refine hdom.mono' hK_meas ?_
    have hfst : ∀ᵐ q ∂(μ.prod μ), q.1 ∈ Set.Ioc 0 t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    have hsnd : ∀ᵐ q ∂(μ.prod μ), q.2 ∈ Set.Ioc 0 t :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hfst, hsnd] with q hq1 hq2
    by_cases hle : q.1 ≤ q.2
    · simp only [Function.uncurry, K, hle, ↓reduceIte]
      rw [norm_mul]
      have hb : ‖hker (t - q.2) * g₂ (q.2 - q.1)‖ ≤ C :=
        (hC₀ q ⟨Set.Ioc_subset_Icc_self hq1, Set.Ioc_subset_Icc_self hq2⟩).trans (le_max_left C₀ 0)
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    · simp only [Function.uncurry, K, hle, ↓reduceIte, norm_zero]
      exact mul_nonneg (le_max_right C₀ 0) (norm_nonneg _)
  have hlhs_swap : (∫ s, (∫ σ, K s σ ∂μ) ∂μ) =
      ∫ s in (0 : ℝ)..t, (∫ τ in (0 : ℝ)..(t - s), hker (t - s - τ) * g₂ τ) * u s := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hI : Set.Ici s ∩ Set.Ioc 0 t = Set.Icc s t := by
      ext σ; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans_le h1, h2⟩⟩
    have hstep : (∫ σ, K s σ ∂μ) = ∫ σ in Set.Ioc s t, (hker (t - σ) * g₂ (σ - s)) * u s := by
      change ∫ σ in Set.Ioc 0 t,
        Set.indicator (Set.Ici s) (fun σ ↦ hker (t - σ) * g₂ (σ - s) * u s) σ = _
      rw [setIntegral_indicator measurableSet_Ici, Set.inter_comm, hI,
        setIntegral_congr_set Ioc_ae_eq_Icc.symm]
    rw [hstep, ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_mul_const]
    congr 1
    have hshift := intervalIntegral.integral_comp_sub_right
      (fun τ ↦ hker (t - s - τ) * g₂ τ) s (a := s) (b := t)
    rw [sub_self] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun σ _ ↦ ?_
    congr 2; ring
  have hrhs_swap : (∫ σ, (∫ s, K s σ ∂μ) ∂μ) =
      ∫ σ in (0 : ℝ)..t, hker (t - σ) * ∫ s in (0 : ℝ)..σ, g₂ (σ - s) * u s := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun σ hσ ↦ ?_
    have hstep : (∫ s, K s σ ∂μ) = ∫ s in Set.Ioc 0 σ, hker (t - σ) * (g₂ (σ - s) * u s) := by
      change ∫ s in Set.Ioc 0 t,
        Set.indicator (Set.Iic σ) (fun s ↦ hker (t - σ) * g₂ (σ - s) * u s) s = _
      rw [setIntegral_indicator measurableSet_Iic, Set.inter_comm,
        Set.Iic_inter_Ioc_of_le hσ.2]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ mul_assoc _ _ _
    rw [hstep, ← intervalIntegral.integral_of_le hσ.1.le, intervalIntegral.integral_const_mul]
  rw [← hlhs_swap, MeasureTheory.integral_integral_swap hK_int, hrhs_swap]

private lemma companion_forced_convolution_eq {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) (A₂ : Matrix (Fin k) (Fin k) ℝ)
    {d₀ : ℝ} {r : Fin k → ℝ}
    (himpulse : ∀ {t : ℝ}, 0 ≤ t →
      dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ b) =
        d₀ * dotProduct c₂ (NormedSpace.exp (t • A) *ᵥ b) +
          ∫ τ in (0 : ℝ)..t,
            dotProduct r (NormedSpace.exp ((t - τ) • A₂) *ᵥ companionLastVec k) *
              dotProduct c₂ (NormedSpace.exp (τ • A) *ᵥ b))
    {t : ℝ} {u : ℝ → ℝ} (ht : 0 ≤ t) (hu : IntervalIntegrable u volume 0 t) :
    dotProduct c₁ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) =
      d₀ * dotProduct c₂ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) +
        ∫ σ in (0 : ℝ)..t,
          dotProduct r (NormedSpace.exp ((t - σ) • A₂) *ᵥ companionLastVec k) *
            dotProduct c₂ (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)) := by
  set b₂ : Fin k → ℝ := companionLastVec k
  let g₁ : ℝ → ℝ := fun w ↦ dotProduct c₁ (NormedSpace.exp (w • A) *ᵥ b)
  let g₂ : ℝ → ℝ := fun w ↦ dotProduct c₂ (NormedSpace.exp (w • A) *ᵥ b)
  let hker : ℝ → ℝ := fun w ↦ dotProduct r (NormedSpace.exp (w • A₂) *ᵥ b₂)
  have hg₁_cont : Continuous g₁ := by
    have hexp := continuous_exp_smul_real A
    refine Continuous.dotProduct continuous_const (continuous_pi fun i ↦ ?_)
    change Continuous fun w : ℝ ↦ ∑ j : V, NormedSpace.exp (w • A) i j * b j
    fun_prop
  have hg₂_cont : Continuous g₂ := by
    have hexp := continuous_exp_smul_real A
    refine Continuous.dotProduct continuous_const (continuous_pi fun i ↦ ?_)
    change Continuous fun w : ℝ ↦ ∑ j : V, NormedSpace.exp (w • A) i j * b j
    fun_prop
  have hhker_cont : Continuous hker := by
    have hexp := continuous_exp_smul_real A₂
    refine Continuous.dotProduct continuous_const (continuous_pi fun i ↦ ?_)
    change Continuous fun w : ℝ ↦ ∑ j : Fin k, NormedSpace.exp (w • A₂) i j * b₂ j
    fun_prop
  have hy_scalar : ∀ (c : V → ℝ) {σ : ℝ}, 0 ≤ σ → σ ≤ t →
      dotProduct c (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)) =
        ∫ s in (0 : ℝ)..σ, dotProduct c (NormedSpace.exp ((σ - s) • A) *ᵥ b) * u s := by
    intro c σ hσ0 hσt
    have huσ : IntervalIntegrable u volume 0 σ :=
      hu.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (by rw [Set.uIcc_of_le ht]; exact ⟨hσ0, hσt⟩))
    let φc : (V → ℝ) →L[ℝ] ℝ :=
      ({ toFun := fun x ↦ dotProduct c x
         map_add' := fun x y ↦ dotProduct_add c x y
         map_smul' := fun a x ↦ by simp [dotProduct_smul] } : (V → ℝ) →ₗ[ℝ] ℝ)
        |>.toContinuousLinearMap
    have hint_vec : IntervalIntegrable
        (fun s ↦ NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)) volume 0 σ := by
      have heq : (fun s ↦ NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)) =
          ∑ i : V,
            fun s ↦ (u s * (NormedSpace.exp ((σ - s) • A) *ᵥ b) i) • Pi.single i (1 : ℝ) := by
        ext s i; simp [mulVec_smul, Pi.single_apply]
      rw [heq]
      refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
      have hci : Continuous fun s : ℝ ↦ (NormedSpace.exp ((σ - s) • A) *ᵥ b) i := by
        change Continuous fun s : ℝ ↦ ∑ j : V, NormedSpace.exp ((σ - s) • A) i j * b j
        have hexp : Continuous fun s : ℝ ↦ NormedSpace.exp ((σ - s) • A) :=
          (continuous_exp_smul_real A).comp (continuous_const.sub continuous_id)
        fun_prop
      have hmul := huσ.mul_continuousOn hci.continuousOn
      let Li : ℝ →L[ℝ] (V → ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Pi.single i 1)
      exact ⟨Li.integrable_comp hmul.1, Li.integrable_comp hmul.2⟩
    change φc (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)) = _
    rw [← φc.intervalIntegral_comp_comm hint_vec]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change dotProduct c (NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)) = _
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [hy_scalar c₁ ht le_rfl, hy_scalar c₂ ht le_rfl]
  have hconv_eq_on : ∀ s ∈ Set.uIcc 0 t,
      (∫ τ in (0 : ℝ)..(t - s), hker (t - s - τ) * g₂ τ) = g₁ (t - s) - d₀ * g₂ (t - s) := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have himp := himpulse (sub_nonneg.mpr hs.2)
    change g₁ (t - s) = d₀ * g₂ (t - s) +
      ∫ τ in (0 : ℝ)..(t - s), hker (t - s - τ) * g₂ τ at himp
    linarith
  have hint_d : IntervalIntegrable (fun s ↦ (d₀ * g₂ (t - s)) * u s) volume 0 t :=
    hu.continuousOn_mul
      (continuous_const.mul (hg₂_cont.comp (continuous_const.sub continuous_id))).continuousOn
  have hint_c : IntervalIntegrable
      (fun s ↦ (∫ τ in (0 : ℝ)..(t - s), hker (t - s - τ) * g₂ τ) * u s) volume 0 t := by
    have hdiff_cont : Continuous fun s : ℝ ↦ g₁ (t - s) - d₀ * g₂ (t - s) := by fun_prop
    exact hu.continuousOn_mul (hdiff_cont.continuousOn.congr hconv_eq_on)
  have hsplit_g₁ : (∫ s in (0 : ℝ)..t, g₁ (t - s) * u s) =
      d₀ * (∫ s in (0 : ℝ)..t, g₂ (t - s) * u s) +
        ∫ s in (0 : ℝ)..t,
          (∫ τ in (0 : ℝ)..(t - s), hker (t - s - τ) * g₂ τ) * u s := by
    have hmul_const : d₀ * (∫ s in (0 : ℝ)..t, g₂ (t - s) * u s) =
        ∫ s in (0 : ℝ)..t, (d₀ * g₂ (t - s)) * u s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s _ ↦ (mul_assoc _ _ _).symm
    rw [hmul_const, ← intervalIntegral.integral_add hint_d hint_c]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [hconv_eq_on s hs]; ring
  have hrhs_congr : (∫ σ in (0 : ℝ)..t, hker (t - σ) * ∫ s in (0 : ℝ)..σ, g₂ (σ - s) * u s) =
      ∫ σ in (0 : ℝ)..t,
        hker (t - σ) *
          dotProduct c₂ (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b)) := by
    refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
    rw [Set.uIcc_of_le ht] at hσ
    rw [hy_scalar c₂ hσ.1 hσ.2]
  change (∫ s in (0 : ℝ)..t, g₁ (t - s) * u s) =
    d₀ * (∫ s in (0 : ℝ)..t, g₂ (t - s) * u s) + _
  rw [hsplit_g₁, volterra_convolution_fubini_eq ht hg₂_cont hhker_cont hu, hrhs_congr]

/-- **Minimality-free companion realization and causal Duhamel output-to-output convolution**:
given any state-space matrix $A \in M_V(\mathbb{R})$, input vector $b \in \mathbb{R}^V$, and
readouts $c_1, c_2 \in \mathbb{R}^V$ with $P_2 := N(A, b, c_2) \neq 0$ and
$\deg N(A, b, c_1) \le \deg P_2 =: k$, there exist a direct feedthrough $d_0 \in \mathbb{R}$, a
monic degree-$k$ polynomial $p \in \mathbb{R}[X]$, and a companion readout $r : \mathrm{Fin}\,k
\to \mathbb{R}$ for $(\tilde{A}, \tilde{b}) := ((\mathrm{companion}\,k\,p)^\top,
\mathrm{companionLastVec}\,k)$ such that:
1. $\tilde{A}$ is Hurwitz stable iff $P_2(z) \neq 0$ on $\{z \in \mathbb{C} \mid 0 \le
   \mathrm{Re}\,z\}$;
2. $d_0 + \tilde{G}(z) = P_1(z) / P_2(z)$ at every $z \in \mathbb{C}$ where $P_2(z) \neq 0$;
3. $c_1^\top e^{t A} b = d_0 (c_2^\top e^{t A} b) + \int_0^t (\tilde{c}^\top e^{(t-\tau)\tilde{A}}
   \tilde{b})(c_2^\top e^{\tau A} b)\,d\tau$ for all $t \ge 0$;
4. For every $t \ge 0$ and $u$ interval-integrable on $[0, t]$, the zero-initial-state outputs
   $y_i(s) = c_i^\top \int_0^s e^{(s-\tau)A}(u(\tau)b)\,d\tau$ satisfy
   $y_1(t) = d_0 y_2(t) + \int_0^t (\tilde{c}^\top e^{(t-\sigma)\tilde{A}} \tilde{b})
   y_2(\sigma)\,d\sigma$. -/
theorem exists_companion_impulse_convolution {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (b c₁ c₂ : V → ℝ) (hP₂ : sisoNumerPoly A b c₂ ≠ 0)
    (hdeg : (sisoNumerPoly A b c₁).natDegree ≤ (sisoNumerPoly A b c₂).natDegree) :
    let k := (sisoNumerPoly A b c₂).natDegree
    ∃ (d₀ : ℝ) (p : ℝ[X]) (r : Fin k → ℝ),
      p.Monic ∧ p.natDegree = k ∧
      (IsHurwitzStable (companion k p)ᵀ ↔
        ∀ z : ℂ, 0 ≤ z.re →
          ((sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z ≠ 0) ∧
      (∀ z : ℂ, ((sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z ≠ 0 →
        (d₀ : ℂ) + sisoTransferFun ((companion k p)ᵀ.map Complex.ofReal)
            (Complex.ofReal ∘ companionLastVec k) (Complex.ofReal ∘ r) z =
          ((sisoNumerPoly A b c₁).map Complex.ofRealHom).eval z /
            ((sisoNumerPoly A b c₂).map Complex.ofRealHom).eval z) ∧
      (∀ {t : ℝ}, 0 ≤ t →
        dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ b) =
          d₀ * dotProduct c₂ (NormedSpace.exp (t • A) *ᵥ b) +
            ∫ τ in (0 : ℝ)..t,
              dotProduct r (NormedSpace.exp ((t - τ) • (companion k p)ᵀ) *ᵥ companionLastVec k) *
                dotProduct c₂ (NormedSpace.exp (τ • A) *ᵥ b)) ∧
      (∀ {t : ℝ} {u : ℝ → ℝ}, 0 ≤ t → IntervalIntegrable u volume 0 t →
        dotProduct c₁ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) =
          d₀ * dotProduct c₂ (∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A) *ᵥ (u s • b)) +
            ∫ σ in (0 : ℝ)..t,
              dotProduct r (NormedSpace.exp ((t - σ) • (companion k p)ᵀ) *ᵥ companionLastVec k) *
                dotProduct c₂ (∫ s in (0 : ℝ)..σ, NormedSpace.exp ((σ - s) • A) *ᵥ (u s • b))) := by
  set P₁ : ℝ[X] := sisoNumerPoly A b c₁
  set P₂ : ℝ[X] := sisoNumerPoly A b c₂
  set k : ℕ := P₂.natDegree
  set μ₂ : ℝ := P₂.leadingCoeff
  have hμ₂ : μ₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₂
  set p : ℝ[X] := μ₂⁻¹ • P₂
  have hp_deg : p.natDegree = k := Polynomial.natDegree_smul_of_smul_regular _
    (fun x y hxy ↦ mul_left_cancel₀ (inv_ne_zero hμ₂) hxy)
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hp_deg]
    change (μ₂⁻¹ • P₂).coeff k = 1
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hμ₂
  set d₀ : ℝ := P₁.coeff k * μ₂⁻¹
  set Rpoly : ℝ[X] := P₁ - d₀ • P₂
  have hR_coeff_zero : ∀ m : ℕ, k ≤ m → Rpoly.coeff m = 0 := fun m hm ↦ by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · have hlead : P₂.coeff k = μ₂ := rfl
      simp [Rpoly, d₀, hlead, mul_assoc, inv_mul_cancel₀ hμ₂]
    · simp [Rpoly, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  set r : Fin k → ℝ := fun j ↦ μ₂⁻¹ * Rpoly.coeff j.1
  have hr_poly : ∑ j : Fin k, C (r j) * X ^ j.1 = μ₂⁻¹ • Rpoly := by
    ext m
    rw [coeff_sum_fin_C_mul_X_pow, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    split_ifs with hm
    · rfl
    · rw [hR_coeff_zero m (Nat.not_lt.mp hm), mul_zero]
  have hA₂_char : ((companion k p)ᵀ).charpoly = p := by
    rw [charpoly_transpose]
    refine charpoly_companion_of_coeff ?_ ?_
    · rw [← hp_deg]; exact hp_monic.leadingCoeff
    · exact p.degree_le_natDegree.trans_eq (by rw [hp_deg])
  have hhurwitz : IsHurwitzStable (companion k p)ᵀ ↔
      ∀ z : ℂ, 0 ≤ z.re → (P₂.map Complex.ofRealHom).eval z ≠ 0 := by
    rw [isHurwitzStable_companion_transpose_iff hp_monic hp_deg]
    have hp_eval : ∀ z : ℂ, (p.map Complex.ofRealHom).eval z =
        (μ₂ : ℂ)⁻¹ * (P₂.map Complex.ofRealHom).eval z := fun z ↦ by
      simp [p, Polynomial.smul_eq_C_mul]
    have hinv_ne : (μ₂ : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hμ₂)
    exact forall_congr' fun z ↦ imp_congr_right fun _ ↦ by
      rw [hp_eval z, mul_ne_zero_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hinv_ne, h⟩⟩
  have htf : ∀ z : ℂ, (P₂.map Complex.ofRealHom).eval z ≠ 0 →
      (d₀ : ℂ) + sisoTransferFun ((companion k p)ᵀ.map Complex.ofReal)
          (Complex.ofReal ∘ companionLastVec k) (Complex.ofReal ∘ r) z =
        (P₁.map Complex.ofRealHom).eval z / (P₂.map Complex.ofRealHom).eval z :=
    fun _ hz ↦ companion_transfer_eq_div hμ₂ rfl hA₂_char hr_poly hz
  have hnumer_M_zero :=
    block_companion_sisoNumerPoly_eq_zero A b c₁ c₂ rfl hp_monic hA₂_char hr_poly
  have himpulse : ∀ {t : ℝ}, 0 ≤ t →
      dotProduct c₁ (NormedSpace.exp (t • A) *ᵥ b) =
        d₀ * dotProduct c₂ (NormedSpace.exp (t • A) *ᵥ b) +
          ∫ τ in (0 : ℝ)..t,
            dotProduct r (NormedSpace.exp ((t - τ) • (companion k p)ᵀ) *ᵥ companionLastVec k) *
              dotProduct c₂ (NormedSpace.exp (τ • A) *ᵥ b) :=
    fun ht ↦ companion_impulse_convolution_eq A b c₁ c₂ (companion k p)ᵀ hnumer_M_zero ht
  have hforced := fun {t : ℝ} {u : ℝ → ℝ} ht hu ↦
    companion_forced_convolution_eq A b c₁ c₂ (companion k p)ᵀ himpulse (t := t) (u := u) ht hu
  exact ⟨d₀, p, r, hp_monic, hp_deg, hhurwitz, htf, himpulse, hforced⟩

end ImpulseConvolution

end Matrix

/-! ### Section 3: Computable Faddeev–LeVerrier Numerators and Fraction-Free Routh Certificate -/

namespace Polynomial

/-- Real polynomial assembled from an ascending list of integer coefficients
$[c_0, c_1, \dots, c_m] \mapsto \sum_{j=0}^m c_j X^j$. -/
noncomputable def intListPoly : List ℤ → ℝ[X]
  | [] => 0
  | c :: cs => C (c : ℝ) + X * intListPoly cs

@[simp, grind =]
theorem intListPoly_nil : intListPoly [] = 0 := rfl

@[simp, grind =]
theorem intListPoly_cons (c : ℤ) (cs : List ℤ) :
    intListPoly (c :: cs) = C (c : ℝ) + X * intListPoly cs := rfl

/-- Structural index lookup on `List ℤ` defaulting to `0` out of bounds. -/
def intListCoeff : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: xs, k =>
    match k with
    | 0 => x
    | m + 1 => intListCoeff xs m

@[simp, grind =]
theorem intListCoeff_nil (k : ℕ) : intListCoeff [] k = 0 := rfl

@[simp, grind =]
theorem intListCoeff_cons_zero (x : ℤ) (xs : List ℤ) :
    intListCoeff (x :: xs) 0 = x := rfl

@[simp, grind =]
theorem intListCoeff_cons_succ (x : ℤ) (xs : List ℤ) (m : ℕ) :
    intListCoeff (x :: xs) (m + 1) = intListCoeff xs m := rfl

/-- Structural final-element lookup on `List ℤ` defaulting to `0` on `[]`. -/
def intListLast : List ℤ → ℤ
  | [] => 0
  | x :: xs =>
    match xs with
    | [] => x
    | _ :: _ => intListLast xs

@[simp, grind =]
theorem intListLast_nil : intListLast [] = 0 := rfl

@[simp, grind =]
theorem intListLast_singleton (x : ℤ) : intListLast [x] = x := rfl

@[simp, grind =]
theorem intListLast_cons_cons (x y : ℤ) (xs : List ℤ) :
    intListLast (x :: y :: xs) = intListLast (y :: xs) := rfl

/-- Coefficient `k` of `intListPoly cs` equals `(intListCoeff cs k : ℝ)`. -/
theorem coeff_intListPoly (cs : List ℤ) (k : ℕ) :
    (intListPoly cs).coeff k = (intListCoeff cs k : ℝ) := by
  induction cs generalizing k with
  | nil => simp
  | cons c cs ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [intListPoly_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih m]
      rfl

private def evalIntListℂ : List ℤ → ℂ → ℂ
  | [], _ => 0
  | c :: cs, z => (c : ℂ) + z * evalIntListℂ cs z

private lemma eval_map_ofReal_intListPoly (cs : List ℤ) (z : ℂ) :
    ((intListPoly cs).map Complex.ofRealHom).eval z = evalIntListℂ cs z := by
  induction cs with
  | nil => simp [evalIntListℂ]
  | cons c cs ih => simp [evalIntListℂ, ← ih]

/-- Remove trailing zeros from an ascending integer coefficient list. -/
def stripIntPolyZeros : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    match stripIntPolyZeros xs with
    | [] => if decide (x = 0) then [] else [x]
    | ys => x :: ys

/-- Stripping trailing zeros from the empty coefficient list returns `[]`. -/
theorem stripIntPolyZeros_nil : stripIntPolyZeros [] = [] := rfl

/-- Definitional step of `stripIntPolyZeros` on a cons list. -/
theorem stripIntPolyZeros_cons (x : ℤ) (xs : List ℤ) :
    stripIntPolyZeros (x :: xs) =
      match stripIntPolyZeros xs with
      | [] => if decide (x = 0) then [] else [x]
      | ys => x :: ys := rfl

/-- Stripping trailing zeros leaves the represented real polynomial `intListPoly cs` unchanged. -/
@[simp, grind =]
theorem intListPoly_stripIntPolyZeros (cs : List ℤ) :
    intListPoly (stripIntPolyZeros cs) = intListPoly cs := by
  induction cs with
  | nil => rfl
  | cons x xs ih =>
    rw [stripIntPolyZeros_cons, intListPoly_cons]
    generalize h : stripIntPolyZeros xs = ys at ih
    cases ys with
    | nil =>
      rw [intListPoly_nil] at ih
      rw [← ih, mul_zero, add_zero]
      by_cases hx : x = 0 <;> simp [hx]
    | cons y ys' =>
      change intListPoly (x :: y :: ys') = _
      rw [intListPoly_cons, ih]

private lemma evalIntListℂ_stripIntPolyZeros (xs : List ℤ) (z : ℂ) :
    evalIntListℂ (stripIntPolyZeros xs) z = evalIntListℂ xs z := by
  rw [← eval_map_ofReal_intListPoly, intListPoly_stripIntPolyZeros, eval_map_ofReal_intListPoly]

/-- Structural negated scaling $(-b) \cdot ys$ on `List ℤ`. -/
def intPolyNegScale (b : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (-b * y) :: intPolyNegScale b ys

/-- Negated scaling of the empty coefficient list returns `[]`. -/
theorem intPolyNegScale_nil (b : ℤ) : intPolyNegScale b [] = [] := rfl

/-- Definitional step of `intPolyNegScale` on a cons list. -/
theorem intPolyNegScale_cons (b y : ℤ) (ys : List ℤ) :
    intPolyNegScale b (y :: ys) = (-b * y) :: intPolyNegScale b ys := rfl

/-- Structural entrywise integer linear combination $a \cdot xs - b \cdot ys$ on ascending
coefficient lists. -/
def intPolyZipSub (a : ℤ) : List ℤ → ℤ → List ℤ → List ℤ
  | [], b, ys => intPolyNegScale b ys
  | x :: xs, b, ys =>
    match ys with
    | [] => (a * x) :: intPolyZipSub a xs b []
    | y :: ys' => (a * x - b * y) :: intPolyZipSub a xs b ys'

/-- Empty-left base case of `intPolyZipSub`. -/
theorem intPolyZipSub_nil (a b : ℤ) (ys : List ℤ) :
    intPolyZipSub a [] b ys = intPolyNegScale b ys := rfl

/-- Empty-right cons case of `intPolyZipSub`. -/
theorem intPolyZipSub_cons_nil (a x b : ℤ) (xs : List ℤ) :
    intPolyZipSub a (x :: xs) b [] = (a * x) :: intPolyZipSub a xs b [] := rfl

/-- Double-cons case of `intPolyZipSub`. -/
theorem intPolyZipSub_cons_cons (a x b y : ℤ) (xs ys : List ℤ) :
    intPolyZipSub a (x :: xs) b (y :: ys) = (a * x - b * y) :: intPolyZipSub a xs b ys := rfl

private lemma evalIntListℂ_intPolyNegScale (b : ℤ) (ys : List ℤ) (z : ℂ) :
    evalIntListℂ (intPolyNegScale b ys) z = -(b : ℂ) * evalIntListℂ ys z := by
  induction ys with
  | nil => simp [intPolyNegScale, evalIntListℂ]
  | cons y ys ih =>
    simp only [intPolyNegScale, evalIntListℂ, ih, Int.cast_mul, Int.cast_neg]
    ring

private lemma evalIntListℂ_intPolyZipSub (a : ℤ) (xs : List ℤ) (b : ℤ) (ys : List ℤ) (z : ℂ) :
    evalIntListℂ (intPolyZipSub a xs b ys) z =
      (a : ℂ) * evalIntListℂ xs z - (b : ℂ) * evalIntListℂ ys z := by
  induction xs generalizing ys with
  | nil =>
    simp only [intPolyZipSub, evalIntListℂ, evalIntListℂ_intPolyNegScale]
    ring
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [intPolyZipSub, evalIntListℂ, ih, Int.cast_mul]
      ring
    | cons y ys' =>
      simp only [intPolyZipSub, evalIntListℂ, ih, Int.cast_sub, Int.cast_mul]
      ring

/-- Structural single-pass split of an ascending integer coefficient list into even-index and
odd-index sublists. -/
def intPolyEvenOddSplit : List ℤ → List ℤ × List ℤ
  | [] => ([], [])
  | c :: cs =>
    let p := intPolyEvenOddSplit cs
    (c :: p.2, p.1)

/-- Splitting the empty list yields `([], [])`. -/
theorem intPolyEvenOddSplit_nil : intPolyEvenOddSplit [] = ([], []) := rfl

/-- Definitional step of `intPolyEvenOddSplit` on a cons list. -/
theorem intPolyEvenOddSplit_cons (c : ℤ) (cs : List ℤ) :
    intPolyEvenOddSplit (c :: cs) =
      (c :: (intPolyEvenOddSplit cs).2, (intPolyEvenOddSplit cs).1) := rfl

private lemma evalIntListℂ_evenOddSplit (cs : List ℤ) (z : ℂ) :
    evalIntListℂ cs z =
      evalIntListℂ (intPolyEvenOddSplit cs).1 (z ^ 2) +
        z * evalIntListℂ (intPolyEvenOddSplit cs).2 (z ^ 2) := by
  induction cs with
  | nil => simp [intPolyEvenOddSplit, evalIntListℂ]
  | cons c cs ih =>
    dsimp [intPolyEvenOddSplit, evalIntListℂ]
    rw [ih]
    ring

/-- Structural recursive fraction-free continued-fraction Routh–Hurwitz check on parity-separated
polynomials in $w = z^2$. -/
def intRouthRec : ℕ → Bool → List ℤ → List ℤ → Bool
  | 0, parity, A, B =>
    match parity with
    | false => false
    | true =>
      match A with
      | [] => false
      | a₀ :: as =>
        match as with
        | _ :: _ => false
        | [] =>
          match B with
          | [] => false
          | b₀ :: bs =>
            match bs with
            | _ :: _ => false
            | [] => decide (0 < a₀) && decide (0 < b₀)
  | fuel + 1, parity, A, B =>
    let aTop := intListLast A
    let bTop := intListLast B
    decide (0 < aTop) && decide (0 < bTop) &&
      intRouthRec fuel (!parity) B
        (stripIntPolyZeros (intPolyZipSub bTop A aTop (if parity then B else 0 :: B)))

/-- Base case (`fuel = 0`) of `intRouthRec`. -/
theorem intRouthRec_zero (parity : Bool) (A B : List ℤ) :
    intRouthRec 0 parity A B =
      match parity with
      | false => false
      | true =>
        match A with
        | [a₀] =>
          match B with
          | [b₀] => decide (0 < a₀) && decide (0 < b₀)
          | _ => false
        | _ => false := by
  cases parity <;> rcases A with _ | ⟨a₀, _ | ⟨_, _⟩⟩ <;>
    rcases B with _ | ⟨b₀, _ | ⟨_, _⟩⟩ <;> rfl

/-- Recursive step (`fuel + 1`) of `intRouthRec`. -/
theorem intRouthRec_succ (fuel : ℕ) (parity : Bool) (A B : List ℤ) :
    intRouthRec (fuel + 1) parity A B =
      (decide (0 < intListLast A) && decide (0 < intListLast B) &&
        intRouthRec fuel (!parity) B
          (stripIntPolyZeros
            (intPolyZipSub (intListLast B) A (intListLast A) (if parity then B else 0 :: B)))) :=
  rfl

/-- Structural negation map on `List ℤ`. -/
def intPolyNeg : List ℤ → List ℤ
  | [] => []
  | x :: xs => (-x) :: intPolyNeg xs

@[simp, grind =]
theorem intPolyNeg_nil : intPolyNeg [] = [] := rfl

@[simp, grind =]
theorem intPolyNeg_cons (x : ℤ) (xs : List ℤ) : intPolyNeg (x :: xs) = (-x) :: intPolyNeg xs := rfl

/-- Structural length on `List ℤ`. -/
def intPolyLen : List ℤ → ℕ
  | [] => 0
  | _ :: xs => intPolyLen xs + 1

@[simp, grind =]
theorem intPolyLen_eq_length (cs : List ℤ) : intPolyLen cs = cs.length := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp [intPolyLen, ih]

/-- Computable fraction-free continued-fraction Routh–Hurwitz certificate for an ascending integer
coefficient list `cs` (certifying nonvanishing on $\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$,
invariant under global sign negation). -/
def intRouthHurwitzCheck (cs : List ℤ) : Bool :=
  let p := stripIntPolyZeros cs
  match p with
  | [] => false
  | _ :: _ =>
    let p₁ := if decide (intListLast p < 0) then intPolyNeg p else p
    match p₁ with
    | [] => false
    | c₀ :: rest =>
      match rest with
      | [] => decide (0 < c₀)
      | _ :: _ =>
        let deg := intPolyLen p₁ - 1
        let eo := intPolyEvenOddSplit p₁
        if decide (deg % 2 = 0) then
          intRouthRec (deg - 1) false eo.1 eo.2
        else
          intRouthRec (deg - 1) true eo.2 eo.1

/-- Definitional unfolding of `Polynomial.intRouthHurwitzCheck`. -/
theorem intRouthHurwitzCheck_def (cs : List ℤ) :
    intRouthHurwitzCheck cs =
      match stripIntPolyZeros cs with
      | [] => false
      | x₀ :: xs =>
        let p := x₀ :: xs
        let p₁ := if decide (intListLast p < 0) then intPolyNeg p else p
        match p₁ with
        | [] => false
        | c₀ :: rest =>
          match rest with
          | [] => decide (0 < c₀)
          | _ :: _ =>
            let deg := intPolyLen p₁ - 1
            let eo := intPolyEvenOddSplit p₁
            if decide (deg % 2 = 0) then
              intRouthRec (deg - 1) false eo.1 eo.2
            else
              intRouthRec (deg - 1) true eo.2 eo.1 := by
  cases h : stripIntPolyZeros cs <;> simp [intRouthHurwitzCheck, h]

private lemma routh_step_complex {aTop bTop : ℤ} {z AVal BVal CVal : ℂ}
    (ha : 0 < aTop) (hb : 0 < bTop) (hz : 0 ≤ z.re)
    (hC : CVal = (bTop : ℂ) * AVal - (aTop : ℂ) * z * BVal)
    (hre : 0 ≤ (starRingEnd ℂ CVal * BVal).re)
    (hnz : ¬ (BVal = 0 ∧ CVal = 0)) :
    0 ≤ (starRingEnd ℂ BVal * AVal).re ∧ ¬ (AVal = 0 ∧ BVal = 0) := by
  have haR : (0 : ℝ) < (aTop : ℝ) := Int.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (bTop : ℝ) := Int.cast_pos.mpr hb
  have hrel : (bTop : ℝ) * (starRingEnd ℂ BVal * AVal).re =
      (aTop : ℝ) * z.re * (BVal.re ^ 2 + BVal.im ^ 2) + (starRingEnd ℂ CVal * BVal).re := by
    have hmul : (starRingEnd ℂ BVal * ((bTop : ℂ) * AVal)).re =
        (starRingEnd ℂ BVal * ((aTop : ℂ) * z * BVal + CVal)).re := by
      congr 2
      linear_combination -hC
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
      Complex.conj_im, Complex.intCast_re, Complex.intCast_im] at hmul ⊢
    linarith
  have hterm1 : 0 ≤ (aTop : ℝ) * z.re * (BVal.re ^ 2 + BVal.im ^ 2) := by positivity
  have hprod_nn : 0 ≤ (bTop : ℝ) * (starRingEnd ℂ BVal * AVal).re := by linarith
  refine ⟨nonneg_of_mul_nonneg_right hprod_nn hbR, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact hnz ⟨rfl, by simp [hC]⟩

private lemma intRouthRec_sound (fuel : ℕ) (parity : Bool) (A B : List ℤ) {z : ℂ} (hz : 0 ≤ z.re)
    (hrec : intRouthRec fuel parity A B = true) :
    let Hcurr := if parity then z * evalIntListℂ A (z ^ 2) else evalIntListℂ A (z ^ 2)
    let Hprev := if parity then evalIntListℂ B (z ^ 2) else z * evalIntListℂ B (z ^ 2)
    0 ≤ (starRingEnd ℂ Hprev * Hcurr).re ∧ ¬ (Hcurr = 0 ∧ Hprev = 0) := by
  induction fuel generalizing parity A B with
  | zero =>
    cases parity with
    | false => simp [intRouthRec] at hrec
    | true =>
      rcases A with _ | ⟨a₀, _ | ⟨_, _⟩⟩
      · exact Bool.noConfusion hrec
      · rcases B with _ | ⟨b₀, _ | ⟨_, _⟩⟩
        · exact Bool.noConfusion hrec
        · simp only [intRouthRec, Bool.and_eq_true, decide_eq_true_eq] at hrec
          obtain ⟨ha₀, hb₀⟩ := hrec
          have haR : (0 : ℝ) < (a₀ : ℝ) := Int.cast_pos.mpr ha₀
          have hbR : (0 : ℝ) < (b₀ : ℝ) := Int.cast_pos.mpr hb₀
          dsimp [evalIntListℂ]
          simp only [mul_zero, add_zero]
          constructor
          · have hre_eq : (starRingEnd ℂ (b₀ : ℂ) * (z * (a₀ : ℂ))).re =
                (b₀ : ℝ) * (a₀ : ℝ) * z.re := by
              simp [Complex.mul_re]; ring
            rw [hre_eq]; positivity
          · rintro ⟨_, hb_zero⟩
            exact hbR.ne' (by exact_mod_cast hb_zero)
        · exact Bool.noConfusion hrec
      · exact Bool.noConfusion hrec
  | succ fuel ih =>
    simp only [intRouthRec, Bool.and_eq_true, decide_eq_true_eq] at hrec
    obtain ⟨⟨haTop, hbTop⟩, hnext⟩ := hrec
    set aTop := intListLast A
    set bTop := intListLast B
    cases parity with
    | false =>
      have hih := ih true B (stripIntPolyZeros (intPolyZipSub bTop A aTop (0 :: B))) hnext
      have hC_eval : evalIntListℂ (stripIntPolyZeros (intPolyZipSub bTop A aTop (0 :: B))) (z ^ 2) =
          (bTop : ℂ) * evalIntListℂ A (z ^ 2) -
            (aTop : ℂ) * z * (z * evalIntListℂ B (z ^ 2)) := by
        rw [evalIntListℂ_stripIntPolyZeros, evalIntListℂ_intPolyZipSub, evalIntListℂ]
        ring
      exact routh_step_complex haTop hbTop hz hC_eval hih.1 hih.2
    | true =>
      have hih := ih false B (stripIntPolyZeros (intPolyZipSub bTop A aTop B)) hnext
      have hC_eval : z * evalIntListℂ (stripIntPolyZeros (intPolyZipSub bTop A aTop B)) (z ^ 2) =
          (bTop : ℂ) * (z * evalIntListℂ A (z ^ 2)) -
            (aTop : ℂ) * z * evalIntListℂ B (z ^ 2) := by
        rw [evalIntListℂ_stripIntPolyZeros, evalIntListℂ_intPolyZipSub]
        ring
      exact routh_step_complex haTop hbTop hz hC_eval hih.1 hih.2

private lemma evalIntListℂ_intPolyNeg (xs : List ℤ) (z : ℂ) :
    evalIntListℂ (intPolyNeg xs) z = -evalIntListℂ xs z := by
  induction xs with
  | nil => simp [intPolyNeg, evalIntListℂ]
  | cons x xs ih =>
    simp only [intPolyNeg, evalIntListℂ, ih, Int.cast_neg]
    ring

/-- **Soundness of the fraction-free Routh–Hurwitz certificate**: whenever
`intRouthHurwitzCheck cs = true`, `intListPoly cs` has no roots in the closed right half-plane
$\{z \in \mathbb{C} \mid 0 \le \mathrm{Re}\,z\}$. -/
theorem eval_ne_zero_of_re_nonneg_of_intRouthHurwitzCheck {cs : List ℤ}
    (h : intRouthHurwitzCheck cs = true) {z : ℂ} (hz : 0 ≤ z.re) :
    ((intListPoly cs).map Complex.ofRealHom).eval z ≠ 0 := by
  rw [eval_map_ofReal_intListPoly, ← evalIntListℂ_stripIntPolyZeros]
  dsimp [intRouthHurwitzCheck] at h
  rcases hp : stripIntPolyZeros cs with _ | ⟨x₀, xs⟩
  · simp [hp] at h
  rw [hp] at h
  dsimp only at h
  set p₁ := if decide (intListLast (x₀ :: xs) < 0) then intPolyNeg (x₀ :: xs) else (x₀ :: xs)
  suffices hp₁_ne : evalIntListℂ p₁ z ≠ 0 by
    dsimp [p₁] at hp₁_ne
    by_cases hneg : intListLast (x₀ :: xs) < 0
    · simp only [decide_eq_true hneg, ↓reduceIte] at hp₁_ne
      rw [← intPolyNeg_cons, evalIntListℂ_intPolyNeg] at hp₁_ne
      exact neg_ne_zero.mp hp₁_ne
    · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte] at hp₁_ne
      exact hp₁_ne
  rcases hp₁ : p₁ with _ | ⟨c₀, _ | ⟨c₁, cs'⟩⟩
  · rw [hp₁] at h; exact Bool.noConfusion h
  · rw [hp₁] at h
    dsimp only at h
    have hc₀ : 0 < c₀ := of_decide_eq_true h
    have hc : (0 : ℝ) < (c₀ : ℝ) := Int.cast_pos.mpr hc₀
    simp only [evalIntListℂ, mul_zero, add_zero]
    exact fun hzero ↦ hc.ne' (by exact_mod_cast hzero)
  · rw [hp₁] at h
    dsimp only at h
    set q := c₀ :: c₁ :: cs'
    set deg := intPolyLen q - 1
    set eo := intPolyEvenOddSplit q
    have hsplit := evalIntListℂ_evenOddSplit q z
    have hsum_ne : ∀ {U V : ℂ}, 0 ≤ (starRingEnd ℂ V * U).re → ¬ (U = 0 ∧ V = 0) →
        U + V ≠ 0 := by
      intro U V hre hnz hzero
      have hsum_re : U.re + V.re = 0 := by simpa using congrArg Complex.re hzero
      have hsum_im : U.im + V.im = 0 := by simpa using congrArg Complex.im hzero
      have hid : (U.re + V.re) ^ 2 + (U.im + V.im) ^ 2 =
          (U.re ^ 2 + U.im ^ 2) + (V.re ^ 2 + V.im ^ 2) + 2 * (starRingEnd ℂ V * U).re := by
        simp [Complex.mul_re]
        ring
      rw [hsum_re, hsum_im] at hid
      have hU_re : U.re = 0 := by
        nlinarith [sq_nonneg U.re, sq_nonneg U.im, sq_nonneg V.re, sq_nonneg V.im]
      have hU_im : U.im = 0 := by
        nlinarith [sq_nonneg U.re, sq_nonneg U.im, sq_nonneg V.re, sq_nonneg V.im]
      have hV_re : V.re = 0 := by
        nlinarith [sq_nonneg U.re, sq_nonneg U.im, sq_nonneg V.re, sq_nonneg V.im]
      have hV_im : V.im = 0 := by
        nlinarith [sq_nonneg U.re, sq_nonneg U.im, sq_nonneg V.re, sq_nonneg V.im]
      exact hnz ⟨Complex.ext hU_re hU_im, Complex.ext hV_re hV_im⟩
    by_cases hpar : deg % 2 = 0
    · simp only [decide_eq_true hpar, ↓reduceIte] at h
      obtain ⟨hre, hnz⟩ := intRouthRec_sound (deg - 1) false eo.1 eo.2 hz h
      rw [hsplit]
      exact hsum_ne hre hnz
    · simp only [decide_eq_false hpar, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hre, hnz⟩ := intRouthRec_sound (deg - 1) true eo.2 eo.1 hz h
      rw [hsplit, add_comm]
      exact hsum_ne hre hnz

end Polynomial

namespace Matrix

/-- Computable Faddeev–LeVerrier integer matrix recurrence over $\mathbb{Z}$:
$B_0 = I$, $B_{m+1} = A B_m - \frac{\mathrm{tr}(A B_m)}{m + 1} I$. -/
def intFaddeevStep {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) :
    ℕ → Matrix V V ℤ
  | 0 => 1
  | m + 1 =>
    let Bm := intFaddeevStep A m
    A * Bm + (-(A * Bm).trace / ((m + 1 : ℕ) : ℤ)) • (1 : Matrix V V ℤ)

/-- Base case (`m = 0`) of `Matrix.intFaddeevStep`. -/
theorem intFaddeevStep_zero {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) :
    intFaddeevStep A 0 = 1 := rfl

/-- Recursive step (`m + 1`) of `Matrix.intFaddeevStep`. -/
theorem intFaddeevStep_succ {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) (m : ℕ) :
    intFaddeevStep A (m + 1) =
      A * intFaddeevStep A m +
        (-(A * intFaddeevStep A m).trace / ((m + 1 : ℕ) : ℤ)) • (1 : Matrix V V ℤ) := rfl

/-- Over $\mathbb{Z}$, the computable recurrence `Matrix.intFaddeevStep A m` coincides identically
with `A.faddeevMatrix m`. -/
theorem intFaddeevStep_eq_faddeevMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (m : ℕ) :
    intFaddeevStep A m = A.faddeevMatrix m := by
  induction m with
  | zero => simp [intFaddeevStep_zero]
  | succ m ih =>
    rw [intFaddeevStep_succ, ih]
    have htr := A.mul_coeff_charpolyRev_succ_eq_neg_trace_mul_faddeevMatrix m
    have hdiv : -(A * A.faddeevMatrix m).trace / ((m + 1 : ℕ) : ℤ) =
        A.charpolyRev.coeff (m + 1) := by
      rw [← htr]
      exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hdiv, faddeevMatrix_succ]

/-- Structural integer list builder `[f start, f (start + 1), ..., f (start + m - 1)]`. -/
def intNatRangeMap (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | m + 1, start => f start :: intNatRangeMap f m (start + 1)

/-- Empty range base case (`m = 0`) of `intNatRangeMap`. -/
theorem intNatRangeMap_zero (f : ℕ → ℤ) (start : ℕ) :
    intNatRangeMap f 0 start = [] := rfl

/-- Recursive step (`m + 1`) of `intNatRangeMap`. -/
theorem intNatRangeMap_succ (f : ℕ → ℤ) (m start : ℕ) :
    intNatRangeMap f (m + 1) start = f start :: intNatRangeMap f m (start + 1) := rfl

private lemma intListCoeff_intNatRangeMap (f : ℕ → ℤ) (m start k : ℕ) :
    Polynomial.intListCoeff (intNatRangeMap f m start) k =
      if k < m then f (start + k) else 0 := by
  induction m generalizing start k with
  | zero => simp [intNatRangeMap_zero]
  | succ m ih =>
    cases k with
    | zero => simp [intNatRangeMap_succ]
    | succ k' =>
      simp only [intNatRangeMap_succ, Polynomial.intListCoeff_cons_succ, ih (start + 1) k',
        Nat.succ_lt_succ_iff]
      congr 2; omega

/-- Computable ascending integer coefficient list of the SISO numerator polynomial
`sisoNumerPoly A (Pi.single va 1) (Pi.single vm 1)` for an integer matrix `A : Matrix V V ℤ`. -/
def intAdjugateNumerList {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ)
    (va vm : V) : List ℤ :=
  intNatRangeMap (fun d ↦ intFaddeevStep A (Fintype.card V - 1 - d) vm va) (Fintype.card V) 0

/-- Definitional unfolding of `Matrix.intAdjugateNumerList`. -/
theorem intAdjugateNumerList_def {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ)
    (va vm : V) :
    intAdjugateNumerList A va vm =
      intNatRangeMap (fun d ↦ intFaddeevStep A (Fintype.card V - 1 - d) vm va)
        (Fintype.card V) 0 := rfl

/-- `Polynomial.intListPoly (Matrix.intAdjugateNumerList A va vm)` coincides with the real SISO
numerator polynomial `sisoNumerPoly (A.map (Int.castRingHom ℝ)) (Pi.single va 1)
(Pi.single vm 1)`. -/
theorem intListPoly_intAdjugateNumerList {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) (va vm : V) :
    Polynomial.intListPoly (intAdjugateNumerList A va vm) =
      sisoNumerPoly (A.map (Int.castRingHom ℝ)) (Pi.single va 1) (Pi.single vm 1) := by
  have hsingle : ∀ v : V, (Pi.single v (1 : ℝ) : V → ℝ) =
      (Int.castRingHom ℝ) ∘ (Pi.single v (1 : ℤ) : V → ℤ) := fun v ↦ by
    ext x; by_cases hx : x = v <;> simp [hx]
  rw [hsingle va, hsingle vm, sisoNumerPoly_map]
  ext k
  rw [Polynomial.coeff_intListPoly, Polynomial.coeff_map, intAdjugateNumerList_def,
    intListCoeff_intNatRangeMap]
  by_cases hk : k < Fintype.card V
  · have hnumer_apply : sisoNumerPoly A (Pi.single va 1) (Pi.single vm 1) =
        A.charmatrix.adjugate vm va := by
      simp [sisoNumerPoly_def, dotProduct, mulVec, Pi.single_apply]
    simp only [hk, ↓reduceIte, zero_add, hnumer_apply, A.coeff_adjugate_charmatrix_apply hk vm va,
      intFaddeevStep_eq_faddeevMatrix, Int.coe_castRingHom]
  · have hge : Fintype.card V ≤ k := Nat.not_lt.mp hk
    simp [hk, coeff_sisoNumerPoly_eq_zero_of_card_le A _ _ hge]

end Matrix

/-! ### Section 4: Standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

namespace Polynomial

/-- Positive and Hopf-boundary sharpness witness for `Polynomial.intRouthHurwitzCheck`:
$(z + 1)(z + 2)(z + 3) = z^3 + 6 z^2 + 11 z + 6$ is certified strictly RHP-zero-free, whereas the
Hopf boundary polynomial $(z + 1)(z^2 + 1) = z^3 + z^2 + z + 1$ is rejected and vanishes at
$z = i$ ($\mathrm{Re}\,i = 0 \ge 0$). -/
theorem intRouthHurwitzCheck_witness_and_hopf_sharpness :
    intRouthHurwitzCheck [6, 11, 6, 1] = true ∧
      (∀ z : ℂ, 0 ≤ z.re → ((intListPoly [6, 11, 6, 1]).map Complex.ofRealHom).eval z ≠ 0) ∧
      intRouthHurwitzCheck [1, 1, 1, 1] = false ∧
      0 ≤ Complex.I.re ∧
      ((intListPoly [1, 1, 1, 1]).map Complex.ofRealHom).eval Complex.I = 0 := by
  have hpos : intRouthHurwitzCheck [6, 11, 6, 1] = true := by decide
  refine ⟨hpos, fun z hz ↦ eval_ne_zero_of_re_nonneg_of_intRouthHurwitzCheck hpos hz,
    by decide, by simp, ?_⟩
  simp only [intListPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_zero, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_zero, Complex.ofRealHom_eq_coe,
    Int.cast_one, Complex.ofReal_one]
  linear_combination (1 + Complex.I) * Complex.I_sq

end Polynomial

namespace Matrix

/-- Positive and negative `Fin 2` companion-realization stability witness:
`(companion 2 (X ^ 2 + C 3 * X + C 2))ᵀ` is Hurwitz stable and realizes arbitrary linear numerators
$r_0 + r_1 X$, whereas `(companion 2 (X ^ 2 + 1))ᵀ` fails to be Hurwitz stable. -/
theorem companion_transpose_hurwitz_and_non_hurwitz_fin_two :
    IsHurwitzStable (companion 2 (X ^ 2 + C (3 : ℝ) * X + C 2))ᵀ ∧
      (∀ r : Fin 2 → ℝ,
        sisoNumerPoly (companion 2 (X ^ 2 + C (3 : ℝ) * X + C 2))ᵀ (companionLastVec 2) r =
          C (r 0) + C (r 1) * X) ∧
      ¬ IsHurwitzStable (companion 2 ((X : ℝ[X]) ^ 2 + 1))ᵀ := by
  have hmon1 : ((X : ℝ[X]) ^ 2 + C (3 : ℝ) * X + C 2).Monic := by
    monicity!
  have hdeg1 : ((X : ℝ[X]) ^ 2 + C (3 : ℝ) * X + C 2).natDegree = 2 := by
    compute_degree!
  have hrouth : Polynomial.intRouthHurwitzCheck [2, 3, 1] = true := by decide
  have hpoly_eq : Polynomial.intListPoly [2, 3, 1] = (X : ℝ[X]) ^ 2 + C (3 : ℝ) * X + C 2 := by
    simp [Polynomial.intListPoly]; ring
  have hhurw : IsHurwitzStable (companion 2 (X ^ 2 + C (3 : ℝ) * X + C 2))ᵀ := by
    rw [isHurwitzStable_companion_transpose_iff hmon1 hdeg1, ← hpoly_eq]
    intro z hz
    exact Polynomial.eval_ne_zero_of_re_nonneg_of_intRouthHurwitzCheck hrouth hz
  have hmon2 : ((X : ℝ[X]) ^ 2 + 1).Monic := by monicity!
  have hdeg2 : ((X : ℝ[X]) ^ 2 + 1).natDegree = 2 := by compute_degree!
  refine ⟨hhurw, fun r ↦ ?_, ?_⟩
  · rw [sisoNumerPoly_companion_transpose, Fin.sum_univ_two]
    simp
  · rw [isHurwitzStable_companion_transpose_iff hmon2 hdeg2]
    intro hall
    exact hall Complex.I (by simp) (by simp)

end Matrix
