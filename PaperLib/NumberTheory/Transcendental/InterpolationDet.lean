module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.Schwarz
import TauCeti.NumberTheory.Height.House

/-!
# Exponential Interpolation Determinants on Low-Dimensional Subspaces

This module develops Laurent's one-variable exponential interpolation determinant method on
low-dimensional complex subspaces:

- **Vanishing-order lower bound** (`Complex.natCast_le_analyticOrderAt_det_exp_of_bilin`):
  if the exponent matrix $A_{r, c} = \sum_{j=1}^d u_{r, j} y_{c, j}$ factors through a
  $d$-dimensional space, then for every threshold $T \in \mathbb{N}$ the entire function
  $\Delta(z) = \det_{r, c} \exp(z A_{r, c})$ vanishes at $z = 0$ to order at least
  $(M - T^d) T$.
- **Vanishing polynomial construction**
  (`Complex.exists_mvPolynomial_eval_exp_eq_zero_of_subspace`):
  for $m \ge 2$, a complex subspace $V \subseteq \mathbb{C}^m$ of dimension at most $m - 1$, and
  vectors $v_1, \dots, v_N \in V$ whose coordinate exponentials are algebraic over $\mathbb{Q}$,
  combining the vanishing-order bound, Schwarz's lemma, and Liouville's inequality in
  $\mathbb{Q}(\{\exp(v_{k, i})\})$ shows that every $M_0 \times M_0$ interpolation minor at
  $z = 1$ vanishes for all sufficiently large parameters $L$, producing a nonzero polynomial
  $F_0 \in \mathbb{C}[x_1, \dots, x_m]$ of total degree at most
  $D = m L^{2 m^2 (m - 1) + m}$ vanishing on the exponential lattice box of side
  $(m + 1) L^{2 m^2}$.

## Main declarations

- `Complex.natCast_le_analyticOrderAt_det_exp_of_bilin`: order of vanishing at $0$ of
  $z \mapsto \det_{r, c} \exp(z \sum_j u_{r, j} y_{c, j})$ is at least $(M - T^d) T$.
- `Complex.exists_mvPolynomial_eval_exp_eq_zero_of_subspace`: existence of a nonzero
  vanishing multivariate polynomial on the exponential lattice box for vectors in a proper
  subspace $V \subseteq \mathbb{C}^m$ with algebraic exponentials.
-/

public section

open Metric

namespace Complex

/-! ### Part 1: Combinatorial and Analytic Vanishing-Order Helpers -/

section VanishingOrder

private lemma iteratedDeriv_cexp_const_mul (a : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ Complex.exp (a * w)) z = a ^ n * Complex.exp (a * z) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun w : ℂ ↦ Complex.exp (a * w)) =
        fun w : ℂ ↦ a * Complex.exp (a * w) := by
      funext w
      have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (a * w)) (Complex.exp (a * w) * a) w := by
        simpa using (hasDerivAt_id w |>.const_mul a).cexp
      rw [hd.deriv, mul_comm]
    rw [hderiv, iteratedDeriv_const_mul_field, ih]
    ring

private lemma iteratedDeriv_finset_sum_entire {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun w : ℂ ↦ ∑ i ∈ s, f i w) z =
      ∑ i ∈ s, iteratedDeriv n (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : Differentiable ℂ (f a) := hf a (Finset.mem_insert_self a s)
    have hf_s : Differentiable ℂ (fun w : ℂ ↦ ∑ i ∈ s, f i w) :=
      Differentiable.fun_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun w : ℂ ↦ ∑ i ∈ insert a s, f i w) =
        (fun w ↦ f a w + ∑ i ∈ s, f i w) := by
      funext w
      exact Finset.sum_insert ha
    rw [hfun, iteratedDeriv_fun_add
      ((hf_a.contDiff (n := ⊤)).contDiffAt.of_le le_top)
      ((hf_s.contDiff (n := ⊤)).contDiffAt.of_le le_top),
      Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma finset_sum_pow_eq_sum_pi {N : ℕ} (v : Fin N → ℂ) (k : ℕ) :
    (∑ i : Fin N, v i) ^ k =
      ∑ α : Fin k → Fin N,
        ∏ i : Fin N, v i ^ (Finset.univ.filter fun u : Fin k ↦ α u = i).card := by
  rw [Finset.sum_pow']
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← Finset.prod_fiberwise_of_maps_to (g := α) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2], Finset.prod_const]

private lemma det_pow_bilin_eq_zero_of_sum_lt {M d T : ℕ}
    (u y : Fin M → Fin d → ℂ) (t : Fin M → ℕ)
    (hsum : ∑ r : Fin M, t r < (M - T ^ d) * T) :
    (Matrix.of fun r c : Fin M ↦ (∑ j : Fin d, u r j * y c j) ^ t r).det = 0 := by
  classical
  by_contra hdet
  set B : Matrix (Fin M) (Fin M) ℂ :=
    Matrix.of fun r c ↦ (∑ j : Fin d, u r j * y c j) ^ t r
  have hli_rows : LinearIndependent ℂ (fun r : Fin M ↦ B r) := by
    rw [Fintype.linearIndependent_iff]
    intro v hv
    have hmul : Matrix.vecMul v B = 0 := by
      funext c
      have hc := congr_fun hv c
      simpa [Matrix.vecMul, dotProduct] using hc
    have hv0 : v = 0 := by
      by_contra hne
      exact hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hne, hmul⟩)
    intro r
    exact congr_fun hv0 r
  set S_small : Finset (Fin M) := Finset.univ.filter fun r : Fin M ↦ t r < T
  let basisVec : (Fin d → Fin T) → (Fin M → ℂ) :=
    fun γ c ↦ ∏ j : Fin d, y c j ^ (γ j : ℕ)
  set W : Submodule ℂ (Fin M → ℂ) := Submodule.span ℂ (Set.range basisVec)
  have hmem_W : ∀ r ∈ S_small, B r ∈ W := by
    intro r hr
    have htr : t r < T := (Finset.mem_filter.mp hr).2
    have hrow : B r = ∑ β : Fin (t r) → Fin d,
        (∏ j : Fin d, u r j ^ (Finset.univ.filter fun p : Fin (t r) ↦ β p = j).card) •
        basisVec (fun j ↦ ⟨(Finset.univ.filter fun p : Fin (t r) ↦ β p = j).card,
          lt_of_le_of_lt ((Finset.card_le_univ _).trans_eq (Fintype.card_fin (t r))) htr⟩) := by
      funext c
      simp only [B, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
      rw [finset_sum_pow_eq_sum_pi (fun j ↦ u r j * y c j) (t r)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [mul_pow, Finset.prod_mul_distrib]
    rw [hrow]
    exact Submodule.sum_mem W fun β _ ↦
      Submodule.smul_mem W _ (Submodule.subset_span ⟨_, rfl⟩)
  have hsmall_le : S_small.card ≤ T ^ d := by
    have hli_sub :
        LinearIndependent ℂ (fun r : ↥S_small ↦ (⟨B r.1, hmem_W r.1 r.2⟩ : W)) := by
      have hcomp : LinearIndependent ℂ (fun r : ↥S_small ↦ B r.1) :=
        hli_rows.comp Subtype.val Subtype.val_injective
      exact hcomp.of_comp W.subtype
    have hcard_le : Fintype.card ↥S_small ≤ Module.finrank ℂ W :=
      hli_sub.fintype_card_le_finrank
    have hW_le : Module.finrank ℂ W ≤ T ^ d := by
      calc Module.finrank ℂ W
          ≤ Fintype.card (Fin d → Fin T) := (finrank_span_le_card (Set.range basisVec)).trans
            (by
              simpa [Set.toFinset_range] using
                Finset.card_image_le (f := basisVec) (s := Finset.univ))
        _ = T ^ d := by
            simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simpa only [Fintype.card_coe] using hcard_le.trans hW_le
  set S_big : Finset (Fin M) := Finset.univ.filter fun r : Fin M ↦ T ≤ t r
  have hcard_add : S_small.card + S_big.card = M := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun r ↦ t r < T)
    simpa [S_small, S_big, not_lt] using h1
  have hbig_ge : M - T ^ d ≤ S_big.card := by omega
  have hsum_ge : (M - T ^ d) * T ≤ ∑ r : Fin M, t r := by
    calc (M - T ^ d) * T
        ≤ S_big.card * T := Nat.mul_le_mul_right T hbig_ge
      _ = ∑ _r ∈ S_big, T := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ r ∈ S_big, t r := Finset.sum_le_sum fun r hr ↦ (Finset.mem_filter.mp hr).2
      _ ≤ ∑ r : Fin M, t r := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  omega

/-- **Vanishing-order lower bound for exponential interpolation determinants**:
if the exponent matrix $A_{r, c} = \sum_{j=1}^d u_{r, j} y_{c, j}$ factors through a
$d$-dimensional bilinear pairing, then for every threshold $T \in \mathbb{N}$ the entire
determinant $z \mapsto \det_{r, c} \exp(z A_{r, c})$ vanishes at $z = 0$ to order at least
$(M - T^d) T$. -/
theorem natCast_le_analyticOrderAt_det_exp_of_bilin {M d : ℕ}
    (u y : Fin M → Fin d → ℂ) (T : ℕ) :
    (((M - T ^ d) * T : ℕ) : ℕ∞) ≤
      analyticOrderAt
        (fun z : ℂ ↦
          (Matrix.of fun r c : Fin M ↦
            Complex.exp (z * ∑ j : Fin d, u r j * y c j)).det) 0 := by
  classical
  let A : Fin M → Fin M → ℂ := fun r c ↦ ∑ j : Fin d, u r j * y c j
  let Aσ : Equiv.Perm (Fin M) → ℂ := fun σ ↦ ∑ r : Fin M, A r (σ r)
  let Δ : ℂ → ℂ := fun z ↦ (Matrix.of fun r c : Fin M ↦ Complex.exp (z * A r c)).det
  have hΔ_eq : ∀ z : ℂ, Δ z = ∑ σ : Equiv.Perm (Fin M),
      (Equiv.Perm.sign σ : ℂ) * Complex.exp (Aσ σ * z) := by
    intro z
    simp only [Δ]
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, Aσ, Units.smul_def, zsmul_eq_mul,
      ← Complex.exp_sum, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  have hΔ_diff : Differentiable ℂ Δ := by
    have heq : Δ = fun z ↦ ∑ σ : Equiv.Perm (Fin M),
        (Equiv.Perm.sign σ : ℂ) * Complex.exp (Aσ σ * z) := funext hΔ_eq
    rw [heq]
    exact Differentiable.fun_sum fun σ _ ↦
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (Aσ σ))).const_mul _
  change (((M - T ^ d) * T : ℕ) : ℕ∞) ≤ analyticOrderAt Δ 0
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hΔ_diff.analyticAt 0)]
  intro n hn
  have hderiv : iteratedDeriv n Δ 0 = ∑ σ : Equiv.Perm (Fin M),
      (Equiv.Perm.sign σ : ℂ) * Aσ σ ^ n := by
    have heq : Δ = fun z ↦ ∑ σ : Equiv.Perm (Fin M),
        (Equiv.Perm.sign σ : ℂ) * Complex.exp (Aσ σ * z) := funext hΔ_eq
    rw [heq, iteratedDeriv_finset_sum_entire Finset.univ
      (fun σ z ↦ (Equiv.Perm.sign σ : ℂ) * Complex.exp (Aσ σ * z))
      (fun σ _ ↦ (Complex.differentiable_exp.comp
        (differentiable_id.const_mul (Aσ σ))).const_mul _)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero,
      mul_one]
  rw [hderiv]
  have hexpand : ∑ σ : Equiv.Perm (Fin M), (Equiv.Perm.sign σ : ℂ) * Aσ σ ^ n =
      ∑ α : Fin n → Fin M,
        (Matrix.of fun r c : Fin M ↦
          A r c ^ (Finset.univ.filter fun p : Fin n ↦ α p = r).card).det := by
    have hterm : ∀ σ : Equiv.Perm (Fin M),
        (Equiv.Perm.sign σ : ℂ) * Aσ σ ^ n =
        ∑ α : Fin n → Fin M,
          (Equiv.Perm.sign σ : ℂ) *
            ∏ r : Fin M, A r (σ r) ^ (Finset.univ.filter fun p : Fin n ↦ α p = r).card := by
      intro σ
      rw [show Aσ σ ^ n = ∑ α : Fin n → Fin M,
          ∏ r : Fin M, A r (σ r) ^ (Finset.univ.filter fun p : Fin n ↦ α p = r).card from
        finset_sum_pow_eq_sum_pi (fun r ↦ A r (σ r)) n, Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hexpand]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  have hcard : ∑ r : Fin M, (Finset.univ.filter fun p : Fin n ↦ α p = r).card = n := by
    have h := Finset.card_eq_sum_card_fiberwise (f := α) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa using h.symm
  exact det_pow_bilin_eq_zero_of_sum_lt u y _ (by rwa [hcard])

end VanishingOrder

/-! ### Part 2: Algebraic and Analytic Bounds for Subspace Interpolation Determinants -/

section AuxiliaryPolynomial

private lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1)
      (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private lemma house_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    NumberField.house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← Int.cast_one, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (NumberField.house_nonneg _))

private lemma isIntegral_pow_mul_monomial {K : Type*} [Field K] {m N P : ℕ}
    {α : Fin N → Fin m → K} {q : ℤ} (hq : ∀ k i, IsIntegral ℤ ((q : K) * α k i))
    (μ : Fin m → ℕ) (u : Fin N → ℕ)
    (hP : ∑ i : Fin m, ∑ k : Fin N, μ i * u k ≤ P) :
    IsIntegral ℤ ((q : K) ^ P * ∏ i : Fin m, ∏ k : Fin N, α k i ^ (μ i * u k)) := by
  have hfac : (q : K) ^ P * ∏ i : Fin m, ∏ k : Fin N, α k i ^ (μ i * u k) =
      (q : K) ^ (P - ∑ i : Fin m, ∑ k : Fin N, μ i * u k) *
        ∏ i : Fin m, ∏ k : Fin N, ((q : K) * α k i) ^ (μ i * u k) := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hP]
  rw [hfac]
  exact ((isIntegral_intCast q).pow _).mul
    (IsIntegral.prod _ fun i _ ↦ IsIntegral.prod _ fun k _ ↦ (hq k i).pow _)

private lemma house_monomial_le {K : Type*} [Field K] [NumberField K] {m N P : ℕ}
    {α : Fin N → Fin m → K} {H₀ : ℝ} (hH₀ : 1 ≤ H₀)
    (hα : ∀ k i, NumberField.house (α k i) ≤ H₀)
    (μ : Fin m → ℕ) (u : Fin N → ℕ)
    (hP : ∑ i : Fin m, ∑ k : Fin N, μ i * u k ≤ P) :
    NumberField.house (∏ i : Fin m, ∏ k : Fin N, α k i ^ (μ i * u k)) ≤ H₀ ^ P := by
  calc NumberField.house (∏ i : Fin m, ∏ k : Fin N, α k i ^ (μ i * u k))
      ≤ ∏ i : Fin m, NumberField.house (∏ k : Fin N, α k i ^ (μ i * u k)) :=
        house_prod_le _ _
    _ ≤ ∏ i : Fin m, ∏ k : Fin N, NumberField.house (α k i ^ (μ i * u k)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _)
          fun _ _ ↦ house_prod_le _ _
    _ ≤ ∏ i : Fin m, ∏ k : Fin N, H₀ ^ (μ i * u k) :=
        Finset.prod_le_prod₀
          (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ NumberField.house_nonneg _)
          fun i _ ↦ Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun k _ ↦ by
            rw [NumberField.house_pow]
            exact pow_le_pow_left₀ (NumberField.house_nonneg _) (hα k i) _
    _ = H₀ ^ (∑ i : Fin m, ∑ k : Fin N, μ i * u k) := by
        simp only [Finset.prod_pow_eq_pow_sum]
    _ ≤ H₀ ^ P := pow_le_pow_right₀ hH₀ hP

private lemma exists_nonzero_ker_of_all_square_det_eq_zero {M : ℕ} {ι : Type*}
    (E : ι → Fin M → ℂ)
    (hdet : ∀ g : Fin M → ι, (Matrix.of fun r c : Fin M ↦ E (g c) r).det = 0) :
    ∃ coeff : Fin M → ℂ, coeff ≠ 0 ∧ ∀ x : ι, ∑ r : Fin M, coeff r * E x r = 0 := by
  classical
  set S : Submodule ℂ (Fin M → ℂ) := Submodule.span ℂ (Set.range E)
  by_cases hS : S = ⊤
  · exfalso
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℂ (Set.range E)
    have hs_top : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : s → Fin M → ℂ)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span]
      exact hS.ge
    let b := Module.Basis.mk hs_li hs_top
    have hfin_s : Finite s := Module.Finite.finite_basis b
    have : Fintype s := Fintype.ofFinite s
    have hcard_s : Fintype.card s = M := by
      have h1 := Module.finrank_eq_card_basis b
      rw [Module.finrank_fin_fun] at h1
      exact h1.symm
    let e : Fin M ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    have hchoose : ∀ c : Fin M, ∃ x : ι, E x = (e c : Fin M → ℂ) := fun c ↦
      hs_sub (e c).2
    let g : Fin M → ι := fun c ↦ (hchoose c).choose
    have hg : ∀ c : Fin M, E (g c) = (e c : Fin M → ℂ) := fun c ↦ (hchoose c).choose_spec
    have hli_g : LinearIndependent ℂ (fun c : Fin M ↦ E (g c)) := by
      have h1 : LinearIndependent ℂ (fun c : Fin M ↦ (e c : Fin M → ℂ)) :=
        hs_li.comp e e.injective
      simpa only [hg] using h1
    have hdet_ne : (Matrix.of fun r c : Fin M ↦ E (g c) r).det ≠ 0 := by
      intro h0
      obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hsum : ∑ c : Fin M, v c • E (g c) = 0 := by
        funext r
        have hr := congr_fun hv_mul r
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hr
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_comm] using hr
      have hv0 := Fintype.linearIndependent_iff.mp hli_g v hsum
      exact hv_ne (funext hv0)
    exact hdet_ne (hdet g)
  · obtain ⟨W, hSW⟩ := Submodule.exists_isCompl S
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have htop := hSW.sup_eq_top
      rw [hbot, sup_bot_eq] at htop
      exact hS htop
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    let projW : (Fin M → ℂ) →ₗ[ℂ] W := Submodule.projectionOnto W S hSW.symm
    have hproj_S : ∀ x ∈ S, projW x = 0 := fun x hx ↦
      Submodule.projectionOnto_apply_right hSW.symm ⟨x, hx⟩
    have hproj_w₀ : (projW w₀ : Fin M → ℂ) = w₀ := by
      have h1 : projW w₀ = ⟨w₀, hw₀_mem⟩ :=
        Submodule.projectionOnto_apply_left hSW.symm ⟨w₀, hw₀_mem⟩
      exact congrArg Subtype.val h1
    have hcoord : ∃ i₀ : Fin M, w₀ i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw₀_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hcoord
    let φ : (Fin M → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj i₀).comp (W.subtype.comp projW)
    refine ⟨fun r ↦ φ (Pi.single r 1), ?_, fun x ↦ ?_⟩
    · intro hzero
      have hφw₀ : φ w₀ = 0 := by
        have hdecomp : w₀ = ∑ r : Fin M, w₀ r • Pi.single r (1 : ℂ) := by
          funext j
          simp [Pi.single_apply]
        rw [hdecomp, map_sum]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hr : φ (Pi.single r 1) = 0 := congr_fun hzero r
        rw [map_smul, hr, smul_zero]
      have hφw₀' : φ w₀ = w₀ i₀ := by
        simp [φ, hproj_w₀]
      exact hi₀ (hφw₀'.symm.trans hφw₀)
    · have hdecomp : E x = ∑ r : Fin M, E x r • Pi.single r (1 : ℂ) := by
        funext j
        simp [Pi.single_apply]
      have hφx : φ (E x) = 0 := by
        simp [φ, hproj_S (E x) (Submodule.subset_span ⟨x, rfl⟩)]
      rw [hdecomp, map_sum] at hφx
      simpa only [map_smul, smul_eq_mul, mul_comm] using hφx

private lemma det_exp_eq_zero_of_params {m N M₀ D S T L : ℕ} (hm : 2 ≤ m)
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (V : Submodule ℂ (Fin m → ℂ)) (hV_dim : Module.finrank ℂ V ≤ m - 1)
    (v : Fin N → Fin m → ℂ) (hvV : ∀ k, v k ∈ V)
    (α : Fin N → Fin m → K) (hσα : ∀ k i, σ (α k i) = Complex.exp (v k i))
    {q : ℤ} (hq_ne : q ≠ 0) (hq_int : ∀ k i, IsIntegral ℤ ((q : K) * α k i))
    {H₀ : ℝ} (hH₀_ge1 : 1 ≤ H₀) (hαH₀ : ∀ k i, NumberField.house (α k i) ≤ H₀)
    (μ : Fin M₀ → Fin m → ℕ) (U₀ : Fin M₀ → Fin N → ℕ)
    (hμ_le : ∀ r, ∑ i : Fin m, μ r i ≤ D) (hU₀_lt : ∀ c k, U₀ c k < (m + 1) * S)
    (hL_pos : 0 < L) (hM₀_pos : 0 < M₀) (hD_pos : 1 ≤ D) (hS_pos : 1 ≤ S)
    (h2T_le : 2 * T ^ (m - 1) ≤ M₀) (hM₀_le : M₀ ≤ (2 * D) ^ m)
    (hT_eq : (T : ℝ) = (L : ℝ) * (D : ℝ) * (S : ℝ))
    (hL_gt :
      2 * (Real.log (max 1 |(q : ℝ)|) * ((N * (m + 1) : ℕ) : ℝ) +
        (2 * (m : ℝ) + 3 * ((m + 1 : ℕ) : ℝ) * (∑ i : Fin m, ∑ k : Fin N, ‖v k i‖)) +
        ((Module.finrank ℚ K - 1 : ℕ) : ℝ) *
          (Real.log (max 1 |(q : ℝ)|) * ((N * (m + 1) : ℕ) : ℝ) +
            (2 * (m : ℝ) + Real.log H₀ * ((N * (m + 1) : ℕ) : ℝ)))) < (L : ℝ)) :
    (Matrix.of fun r c : Fin M₀ ↦
      Complex.exp (∑ i : Fin m, (μ r i : ℂ) *
        ∑ k : Fin N, (U₀ c k : ℂ) * v k i)).det = 0 := by
  classical
  set δ : ℕ := Module.finrank ℚ K
  set C_v : ℝ := ∑ i : Fin m, ∑ k : Fin N, ‖v k i‖
  set Q_c : ℝ := max 1 |(q : ℝ)|
  have hQ_ge1 : 1 ≤ Q_c := le_max_left _ _
  have hq_le_Q : |(q : ℝ)| ≤ Q_c := le_max_right _ _
  set c_C : ℝ := Real.log Q_c * ((N * (m + 1) : ℕ) : ℝ)
  set c_B : ℝ := 2 * (m : ℝ) + Real.log H₀ * ((N * (m + 1) : ℕ) : ℝ)
  set c_A : ℝ := 2 * (m : ℝ) + 3 * ((m + 1 : ℕ) : ℝ) * C_v
  set K_tot : ℝ := c_C + c_A + ((δ - 1 : ℕ) : ℝ) * (c_C + c_B)
  have hL_gt_K : 2 * K_tot < (L : ℝ) := hL_gt
  set DS : ℝ := (D : ℝ) * (S : ℝ)
  have hD_posR : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hS_posR : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hDS_pos : 0 < DS := mul_pos hD_posR hS_posR
  have hlogM₀ : Real.log (M₀ : ℝ) ≤ 2 * (m : ℝ) * DS := by
    have hM₀_posR : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos
    have h2D_posR : (0 : ℝ) < 2 * (D : ℝ) := by linarith
    have hM₀_leR : (M₀ : ℝ) ≤ (2 * (D : ℝ)) ^ m := by exact_mod_cast hM₀_le
    have hlog1 : Real.log (M₀ : ℝ) ≤ (m : ℝ) * Real.log (2 * (D : ℝ)) := by
      calc Real.log (M₀ : ℝ)
          ≤ Real.log ((2 * (D : ℝ)) ^ m) := Real.log_le_log hM₀_posR hM₀_leR
        _ = (m : ℝ) * Real.log (2 * (D : ℝ)) := Real.log_pow _ _
    have hlog2 : Real.log (2 * (D : ℝ)) ≤ 2 * (D : ℝ) :=
      (Real.log_le_sub_one_of_pos h2D_posR).trans (by linarith)
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS_pos
    calc Real.log (M₀ : ℝ)
        ≤ (m : ℝ) * (2 * (D : ℝ)) :=
          hlog1.trans (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg m))
      _ = 2 * (m : ℝ) * (D : ℝ) := by ring
      _ ≤ 2 * (m : ℝ) * ((D : ℝ) * (S : ℝ)) := by
          have h1 : (D : ℝ) ≤ (D : ℝ) * (S : ℝ) := by nlinarith
          have h2 : (0 : ℝ) ≤ 2 * (m : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left h1 h2
  have hfac_exp : (M₀.factorial : ℝ) ≤ Real.exp (2 * (m : ℝ) * (M₀ : ℝ) * DS) := by
    have hM₀_posR : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos
    have h1 : (M₀.factorial : ℝ) ≤ (M₀ : ℝ) ^ M₀ :=
      by exact_mod_cast factorial_le_pow M₀
    have h2 : (M₀ : ℝ) ^ M₀ = Real.exp ((M₀ : ℝ) * Real.log (M₀ : ℝ)) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hM₀_posR M₀)]
    rw [h2] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    calc (M₀ : ℝ) * Real.log (M₀ : ℝ)
        ≤ (M₀ : ℝ) * (2 * (m : ℝ) * DS) :=
          mul_le_mul_of_nonneg_left hlogM₀ (Nat.cast_nonneg M₀)
      _ = 2 * (m : ℝ) * (M₀ : ℝ) * DS := by ring
  -- Step A: Matrix `E_K` in `K` lifting the interpolation matrix at `z = 1`.
  set P : ℕ := D * (N * ((m + 1) * S))
  have hP_eq : (P : ℝ) = ((N * (m + 1) : ℕ) : ℝ) * DS := by
    simp only [P, DS, Nat.cast_mul]
    ring
  have hsum_le_P : ∀ (r c : Fin M₀), ∑ i : Fin m, ∑ k : Fin N, μ r i * U₀ c k ≤ P := by
    intro r c
    have hu : ∑ k : Fin N, U₀ c k ≤ N * ((m + 1) * S) := by
      calc ∑ k : Fin N, U₀ c k
          ≤ ∑ _k : Fin N, ((m + 1) * S) := Finset.sum_le_sum fun k _ ↦ (hU₀_lt c k).le
        _ = N * ((m + 1) * S) := by simp
    calc ∑ i : Fin m, ∑ k : Fin N, μ r i * U₀ c k
        = (∑ i : Fin m, μ r i) * (∑ k : Fin N, U₀ c k) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ D * (N * ((m + 1) * S)) := Nat.mul_le_mul (hμ_le r) hu
  let E_K : Matrix (Fin M₀) (Fin M₀) K :=
    Matrix.of fun r c ↦ ∏ i : Fin m, ∏ k : Fin N, α k i ^ (μ r i * U₀ c k)
  let Δ_K : K := E_K.det
  have hσΔ : σ Δ_K =
      (Matrix.of fun r c : Fin M₀ ↦
        Complex.exp (∑ i : Fin m, (μ r i : ℂ) *
          ∑ k : Fin N, (U₀ c k : ℂ) * v k i)).det := by
    rw [RingHom.map_det σ E_K]
    congr 1
    ext r c
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, E_K,
      map_prod, map_pow, hσα, ← Complex.exp_nat_mul, ← Complex.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  -- Integrality of `q ^ (M₀ * P) * Δ_K`.
  have hΔ_int : IsIntegral ℤ ((q : K) ^ (M₀ * P) * Δ_K) := by
    have hsmul : (q : K) ^ (M₀ * P) * Δ_K = ((q : K) ^ P • E_K).det := by
      rw [Matrix.det_smul, Fintype.card_fin, ← pow_mul, mul_comm P M₀]
    rw [hsmul, Matrix.det_apply]
    refine IsIntegral.sum _ fun τ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine (isIntegral_intCast _).mul (IsIntegral.prod _ fun r _ ↦ ?_)
    simpa [E_K] using isIntegral_pow_mul_monomial hq_int (μ (τ r)) (U₀ r) (hsum_le_P (τ r) r)
  -- House bound on `Δ_K`.
  have hΔ_house : NumberField.house Δ_K ≤ Real.exp (c_B * (M₀ : ℝ) * DS) := by
    have hH₀_pos : 0 < H₀ := by linarith
    have hH₀_pow : H₀ ^ (M₀ * P) =
        Real.exp (Real.log H₀ * ((N * (m + 1) : ℕ) : ℝ) * (M₀ : ℝ) * DS) := by
      rw [← Real.exp_log (pow_pos hH₀_pos _), Real.log_pow, Nat.cast_mul, hP_eq]
      congr 1
      ring
    calc NumberField.house Δ_K
        ≤ ∑ τ : Equiv.Perm (Fin M₀),
            NumberField.house ((Equiv.Perm.sign τ : K) * ∏ r : Fin M₀, E_K (τ r) r) := by
          rw [show Δ_K = ∑ τ : Equiv.Perm (Fin M₀),
              (Equiv.Perm.sign τ : K) * ∏ r : Fin M₀, E_K (τ r) r by
            simp only [Δ_K, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
          exact NumberField.house_sum_le_sum_house _ _
      _ ≤ ∑ _τ : Equiv.Perm (Fin M₀), H₀ ^ (M₀ * P) := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          refine (NumberField.house_mul_le _ _).trans ?_
          have hsign : NumberField.house ((Equiv.Perm.sign τ : ℤ) : K) = 1 := by
            rw [NumberField.house_intCast]
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
          rw [hsign, one_mul]
          calc NumberField.house (∏ r : Fin M₀, E_K (τ r) r)
              ≤ ∏ r : Fin M₀, NumberField.house (E_K (τ r) r) := house_prod_le _ _
            _ ≤ ∏ _r : Fin M₀, H₀ ^ P :=
                Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun r _ ↦
                  house_monomial_le hH₀_ge1 hαH₀ (μ (τ r)) (U₀ r) (hsum_le_P (τ r) r)
            _ = H₀ ^ (M₀ * P) := by
                simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                  mul_comm]
      _ = (M₀.factorial : ℝ) * H₀ ^ (M₀ * P) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ Real.exp (2 * (m : ℝ) * (M₀ : ℝ) * DS) *
            Real.exp (Real.log H₀ * ((N * (m + 1) : ℕ) : ℝ) * (M₀ : ℝ) * DS) := by
          rw [hH₀_pow]
          exact mul_le_mul_of_nonneg_right hfac_exp (Real.exp_pos _).le
      _ = Real.exp (c_B * (M₀ : ℝ) * DS) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [c_B]
          ring
  -- Denominator bound on `|q| ^ (M₀ * P)`.
  have hq_pow : |(q : ℝ)| ^ (M₀ * P) ≤ Real.exp (c_C * (M₀ : ℝ) * DS) := by
    have hQ_pos : 0 < Q_c := by linarith
    have hpow_eq : ((M₀ * P : ℕ) : ℝ) * Real.log Q_c = c_C * (M₀ : ℝ) * DS := by
      rw [Nat.cast_mul, hP_eq]
      dsimp only [c_C]
      ring
    calc |(q : ℝ)| ^ (M₀ * P)
        ≤ Q_c ^ (M₀ * P) := pow_le_pow_left₀ (abs_nonneg _) hq_le_Q _
      _ = Real.exp (((M₀ * P : ℕ) : ℝ) * Real.log Q_c) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos hQ_pos _)]
      _ = Real.exp (c_C * (M₀ : ℝ) * DS) := by rw [hpow_eq]
  -- Step B: Schwarz bound on `‖σ Δ_K‖` using vanishing order on the subspace `V`.
  set d_V : ℕ := Module.finrank ℂ V
  let bV : Module.Basis (Fin d_V) ℂ V := Module.finBasis ℂ V
  let u_bilin : Fin M₀ → Fin d_V → ℂ := fun r j ↦
    ∑ i : Fin m, (μ r i : ℂ) * (bV j : Fin m → ℂ) i
  let y_bilin : Fin M₀ → Fin d_V → ℂ := fun c j ↦
    bV.repr ⟨∑ k : Fin N, (U₀ c k : ℂ) • v k,
      Submodule.sum_mem V fun k _ ↦ Submodule.smul_mem V _ (hvV k)⟩ j
  have hbilin_eq : ∀ (r c : Fin M₀),
      ∑ j : Fin d_V, u_bilin r j * y_bilin c j =
        ∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i := by
    intro r c
    set wV : V := ⟨∑ k : Fin N, (U₀ c k : ℂ) • v k,
      Submodule.sum_mem V fun k _ ↦ Submodule.smul_mem V _ (hvV k)⟩
    have hw_repr :
        (wV : Fin m → ℂ) = ∑ j : Fin d_V, bV.repr wV j • (bV j : Fin m → ℂ) := by
      have h1 : ∑ j : Fin d_V, bV.repr wV j • bV j = wV := bV.sum_repr wV
      have h2 := (congrArg Subtype.val h1).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h2
    calc ∑ j : Fin d_V, u_bilin r j * y_bilin c j
        = ∑ j : Fin d_V, ∑ i : Fin m,
            (μ r i : ℂ) * (bV.repr wV j * (bV j : Fin m → ℂ) i) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [u_bilin, y_bilin, wV, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin m, (μ r i : ℂ) *
            ∑ j : Fin d_V, bV.repr wV j * (bV j : Fin m → ℂ) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : Fin m, (μ r i : ℂ) * (wV : Fin m → ℂ) i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          have hi := (congr_fun hw_repr i).symm
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
      _ = ∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [wV]
  let Δ_fn : ℂ → ℂ := fun z ↦
    (Matrix.of fun r c : Fin M₀ ↦
      Complex.exp (z * ∑ j : Fin d_V, u_bilin r j * y_bilin c j)).det
  have hΔ_at_one : Δ_fn 1 = σ Δ_K := by
    rw [hσΔ]
    simp only [Δ_fn, one_mul, hbilin_eq]
  have hΔ_diff : Differentiable ℂ Δ_fn := by
    let Aσ : Equiv.Perm (Fin M₀) → ℂ :=
      fun τ ↦ ∑ r : Fin M₀, ∑ j : Fin d_V, u_bilin r j * y_bilin (τ r) j
    have heq : Δ_fn = fun z ↦ ∑ τ : Equiv.Perm (Fin M₀),
        (Equiv.Perm.sign τ : ℂ) * Complex.exp (Aσ τ * z) := by
      funext z
      simp only [Δ_fn]
      rw [← Matrix.det_transpose, Matrix.det_apply]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp only [Matrix.transpose_apply, Matrix.of_apply, Aσ, Units.smul_def, zsmul_eq_mul,
        ← Complex.exp_sum]
      congr 2
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [heq]
    exact Differentiable.fun_sum fun τ _ ↦
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (Aσ τ))).const_mul _
  set Θ : ℕ := (M₀ - T ^ (m - 1)) * T
  have hΘ_ord : (Θ : ℕ∞) ≤ analyticOrderAt Δ_fn 0 := by
    have hT_pos : 1 ≤ T := by
      have h1 : (0 : ℝ) < (L : ℝ) * (D : ℝ) * (S : ℝ) := by
        have hLR : (0 : ℝ) < L := by exact_mod_cast hL_pos
        exact mul_pos (mul_pos hLR hD_posR) hS_posR
      have hTR : (0 : ℝ) < (T : ℝ) := by linarith
      exact_mod_cast (show 0 < T by exact_mod_cast hTR)
    have hpow_le : T ^ d_V ≤ T ^ (m - 1) := Nat.pow_le_pow_right hT_pos hV_dim
    have hΘ_le : Θ ≤ (M₀ - T ^ d_V) * T :=
      Nat.mul_le_mul_right T (Nat.sub_le_sub_left hpow_le M₀)
    exact (Nat.cast_le.mpr hΘ_le).trans
      (natCast_le_analyticOrderAt_det_exp_of_bilin u_bilin y_bilin T)
  have hcircle : ∀ w ∈ sphere (0 : ℂ) (Real.exp 1),
      ‖Δ_fn w‖ ≤ Real.exp (c_A * (M₀ : ℝ) * DS) := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    have hw_le3 : ‖w‖ ≤ 3 := by
      rw [hw]
      linarith [Real.exp_one_lt_d9]
    have hentry : ∀ r c : Fin M₀,
        ‖Complex.exp (w * ∑ j : Fin d_V, u_bilin r j * y_bilin c j)‖ ≤
          Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * DS) := by
      intro r c
      rw [hbilin_eq r c, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hre :
          (w * ∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i).re ≤
          ‖w * ∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i‖ :=
        Complex.re_le_norm _
      have hnorm_sum :
          ‖∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i‖ ≤
          (D : ℝ) * (((m + 1) * S : ℕ) : ℝ) * C_v := by
        calc ‖∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i‖
            ≤ ∑ i : Fin m, ‖(μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i‖ :=
              norm_sum_le _ _
          _ ≤ ∑ i : Fin m,
              (D : ℝ) * ((((m + 1) * S : ℕ) : ℝ) * ∑ k : Fin N, ‖v k i‖) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_mul, Complex.norm_natCast]
              have hμ_i : (μ r i : ℝ) ≤ D := by
                have h1 : μ r i ≤ ∑ i' : Fin m, μ r i' :=
                  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                exact_mod_cast h1.trans (hμ_le r)
              have hinner : ‖∑ k : Fin N, (U₀ c k : ℂ) * v k i‖ ≤
                  (((m + 1) * S : ℕ) : ℝ) * ∑ k : Fin N, ‖v k i‖ := by
                calc ‖∑ k : Fin N, (U₀ c k : ℂ) * v k i‖
                    ≤ ∑ k : Fin N, ‖(U₀ c k : ℂ) * v k i‖ := norm_sum_le _ _
                  _ = ∑ k : Fin N, (U₀ c k : ℝ) * ‖v k i‖ := by
                      refine Finset.sum_congr rfl fun k _ ↦
                        by rw [norm_mul, Complex.norm_natCast]
                  _ ≤ ∑ k : Fin N, (((m + 1) * S : ℕ) : ℝ) * ‖v k i‖ :=
                      Finset.sum_le_sum fun k _ ↦
                        mul_le_mul_of_nonneg_right (by exact_mod_cast (hU₀_lt c k).le)
                          (norm_nonneg _)
                  _ = (((m + 1) * S : ℕ) : ℝ) * ∑ k : Fin N, ‖v k i‖ :=
                      (Finset.mul_sum _ _ _).symm
              exact mul_le_mul hμ_i hinner (norm_nonneg _) (Nat.cast_nonneg D)
          _ = (D : ℝ) * (((m + 1) * S : ℕ) : ℝ) * C_v := by
              simp only [C_v, ← mul_assoc, ← Finset.mul_sum]
      calc (w * ∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i).re
          ≤ ‖w‖ *
              ‖∑ i : Fin m, (μ r i : ℂ) * ∑ k : Fin N, (U₀ c k : ℂ) * v k i‖ :=
            hre.trans_eq (norm_mul _ _)
        _ ≤ 3 * ((D : ℝ) * (((m + 1) * S : ℕ) : ℝ) * C_v) :=
            mul_le_mul hw_le3 hnorm_sum (norm_nonneg _) (by norm_num)
        _ = 3 * ((m + 1 : ℕ) : ℝ) * C_v * DS := by
            simp only [DS, Nat.cast_mul]
            ring
    have hdet_le : ‖Δ_fn w‖ ≤
        (M₀.factorial : ℝ) *
          Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * (M₀ : ℝ) * DS) := by
      simp only [Δ_fn, Matrix.det_apply]
      calc ‖∑ τ : Equiv.Perm (Fin M₀), Equiv.Perm.sign τ •
              ∏ r : Fin M₀,
                Complex.exp (w * ∑ j : Fin d_V, u_bilin (τ r) j * y_bilin r j)‖
          ≤ ∑ τ : Equiv.Perm (Fin M₀), ‖Equiv.Perm.sign τ •
              ∏ r : Fin M₀,
                Complex.exp (w * ∑ j : Fin d_V, u_bilin (τ r) j * y_bilin r j)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _τ : Equiv.Perm (Fin M₀),
              Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * (M₀ : ℝ) * DS) := by
            refine Finset.sum_le_sum fun τ _ ↦ ?_
            rw [Units.smul_def, zsmul_eq_mul, norm_mul]
            have hsign : ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;> simp [h1]
            rw [hsign, one_mul, norm_prod]
            calc ∏ r : Fin M₀,
                    ‖Complex.exp (w * ∑ j : Fin d_V, u_bilin (τ r) j * y_bilin r j)‖
                ≤ ∏ _r : Fin M₀, Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * DS) :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun r _ ↦ hentry (τ r) r
              _ = Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * DS) ^ M₀ := by simp
              _ = Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * (M₀ : ℝ) * DS) := by
                  rw [← Real.exp_nat_mul]
                  congr 1
                  ring
        _ = (M₀.factorial : ℝ) *
              Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * (M₀ : ℝ) * DS) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]
    calc ‖Δ_fn w‖
        ≤ Real.exp (2 * (m : ℝ) * (M₀ : ℝ) * DS) *
            Real.exp (3 * ((m + 1 : ℕ) : ℝ) * C_v * (M₀ : ℝ) * DS) :=
          hdet_le.trans (mul_le_mul_of_nonneg_right hfac_exp (Real.exp_pos _).le)
      _ = Real.exp (c_A * (M₀ : ℝ) * DS) := by
          rw [← Real.exp_add]
          congr 1
          dsimp only [c_A]
          ring
  have hschwarz := TauCeti.norm_le_mul_prod_div_pow
    (f := Δ_fn) (c := 0) (T := Real.exp 1) (M := Real.exp (c_A * (M₀ : ℝ) * DS))
    (s := {0}) (k := fun _ ↦ Θ)
    (fun z _ ↦ hΔ_diff.analyticAt z)
    (fun z hz ↦ by simp only [Finset.mem_singleton] at hz; subst hz; exact hΘ_ord)
    (by
      intro z hz
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hz
      subst hz
      simpa [mem_ball_zero_iff] using Real.exp_pos (1 : ℝ))
    hcircle
    (z := 1) (by simp)
  have hΘ_ge : (L : ℝ) / 2 * (M₀ : ℝ) * DS ≤ (Θ : ℝ) := by
    have hsub_ge : (M₀ : ℝ) / 2 ≤ ((M₀ - T ^ (m - 1) : ℕ) : ℝ) := by
      have h1 : T ^ (m - 1) ≤ M₀ := by omega
      have h2 : (2 : ℝ) * ((T ^ (m - 1) : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast h2T_le
      rw [Nat.cast_sub h1]
      linarith
    calc (L : ℝ) / 2 * (M₀ : ℝ) * DS
        = (M₀ : ℝ) / 2 * ((L : ℝ) * (D : ℝ) * (S : ℝ)) := by dsimp only [DS]; ring
      _ ≤ ((M₀ - T ^ (m - 1) : ℕ) : ℝ) * (T : ℝ) := by
          rw [← hT_eq]
          exact mul_le_mul_of_nonneg_right hsub_ge (by positivity)
      _ = (Θ : ℝ) := by simp only [Θ, Nat.cast_mul]
  have hΔ_norm : ‖σ Δ_K‖ ≤ Real.exp ((c_A - (L : ℝ) / 2) * (M₀ : ℝ) * DS) := by
    rw [← hΔ_at_one]
    simp only [Finset.prod_singleton, sub_zero, norm_one, norm_zero, one_div] at hschwarz
    have hexp_inv : (Real.exp 1)⁻¹ ^ Θ = Real.exp (-(Θ : ℝ)) := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]
      ring_nf
    rw [hexp_inv, ← Real.exp_add] at hschwarz
    refine hschwarz.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hneg : c_C * (M₀ : ℝ) * DS + (c_A - (L : ℝ) / 2) * (M₀ : ℝ) * DS +
      ((Module.finrank ℚ K - 1 : ℕ) : ℝ) *
        (c_C * (M₀ : ℝ) * DS + c_B * (M₀ : ℝ) * DS) < 0 := by
    have hfac : c_C * (M₀ : ℝ) * DS + (c_A - (L : ℝ) / 2) * (M₀ : ℝ) * DS +
        ((δ - 1 : ℕ) : ℝ) * (c_C * (M₀ : ℝ) * DS + c_B * (M₀ : ℝ) * DS) =
        (K_tot - (L : ℝ) / 2) * ((M₀ : ℝ) * DS) := by
      dsimp only [K_tot]
      ring
    change c_C * (M₀ : ℝ) * DS + (c_A - (L : ℝ) / 2) * (M₀ : ℝ) * DS +
        ((δ - 1 : ℕ) : ℝ) * (c_C * (M₀ : ℝ) * DS + c_B * (M₀ : ℝ) * DS) < 0
    rw [hfac]
    have hM₀R : (0 : ℝ) < M₀ := by exact_mod_cast hM₀_pos
    exact mul_neg_of_neg_of_pos (by linarith) (mul_pos hM₀R hDS_pos)
  have hΔ_zero : Δ_K = 0 :=
    NumberField.eq_zero_of_norm_le_exp_of_house_le_exp
      σ hq_ne hΔ_int hΔ_norm hΔ_house hq_pow hneg
  rw [← hσΔ, hΔ_zero, map_zero]

private lemma det_exp_eq_zero_of_large_L {m N : ℕ} (hm : 2 ≤ m)
    {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
    (V : Submodule ℂ (Fin m → ℂ)) (hV_dim : Module.finrank ℂ V ≤ m - 1)
    (v : Fin N → Fin m → ℂ) (hvV : ∀ k, v k ∈ V)
    (α : Fin N → Fin m → K) (hσα : ∀ k i, σ (α k i) = Complex.exp (v k i)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let a := 2 * m ^ 2
      let b := 2 * m ^ 2 * (m - 1) + m
      let S := L ^ a
      let D := m * L ^ b
      let Mon : Finset (Fin m → Fin (D + 1)) :=
        Finset.univ.filter fun μ ↦ ∑ i : Fin m, (μ i : ℕ) ≤ D
      ∀ (eMon : Fin Mon.card ≃ ↥Mon) (U₀ : Fin Mon.card → Fin N → ℕ),
        (∀ c k, U₀ c k < (m + 1) * S) →
        (Matrix.of fun r c : Fin Mon.card ↦
          Complex.exp (∑ i : Fin m, (((eMon r).1 i : ℕ) : ℂ) *
            ∑ k : Fin N, (U₀ c k : ℂ) * v k i)).det = 0 := by
  classical
  obtain ⟨q, hq_ne, hq_int_set⟩ :=
    exists_integral_multiples ℤ ℚ (Finset.univ.image fun p : Fin N × Fin m ↦ α p.1 p.2)
  have hq_int : ∀ k i, IsIntegral ℤ ((q : K) * α k i) := fun k i ↦ by
    have hmem : α k i ∈ Finset.univ.image (fun p : Fin N × Fin m ↦ α p.1 p.2) :=
      Finset.mem_image.mpr ⟨(k, i), Finset.mem_univ _, rfl⟩
    simpa only [zsmul_eq_mul] using hq_int_set (α k i) hmem
  set H₀ : ℝ := 1 + ∑ k : Fin N, ∑ i : Fin m, NumberField.house (α k i)
  have hH₀_ge1 : 1 ≤ H₀ := by
    have hsum : 0 ≤ ∑ k : Fin N, ∑ i : Fin m, NumberField.house (α k i) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
    linarith
  have hαH₀ : ∀ k i, NumberField.house (α k i) ≤ H₀ := fun k i ↦ by
    have h1 : NumberField.house (α k i) ≤ ∑ i' : Fin m, NumberField.house (α k i') :=
      Finset.single_le_sum (fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ i' : Fin m, NumberField.house (α k i') ≤
        ∑ k' : Fin N, ∑ i' : Fin m, NumberField.house (α k' i') :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _)
        (Finset.mem_univ k)
    linarith
  set K_bound : ℝ :=
    Real.log (max 1 |(q : ℝ)|) * ((N * (m + 1) : ℕ) : ℝ) +
      (2 * (m : ℝ) + 3 * ((m + 1 : ℕ) : ℝ) * (∑ i : Fin m, ∑ k : Fin N, ‖v k i‖)) +
      ((Module.finrank ℚ K - 1 : ℕ) : ℝ) *
        (Real.log (max 1 |(q : ℝ)|) * ((N * (m + 1) : ℕ) : ℝ) +
          (2 * (m : ℝ) + Real.log H₀ * ((N * (m + 1) : ℕ) : ℝ)))
  refine ⟨max (2 * m ^ (m - 1)) (⌈2 * K_bound⌉₊ + 2), fun L hL ↦ ?_⟩
  dsimp only
  set a := 2 * m ^ 2
  set b := 2 * m ^ 2 * (m - 1) + m
  set S := L ^ a
  set D := m * L ^ b
  set Mon : Finset (Fin m → Fin (D + 1)) :=
    Finset.univ.filter fun μ ↦ ∑ i : Fin m, (μ i : ℕ) ≤ D
  intro eMon U₀ hU₀_lt
  have hL_ge_pow : 2 * m ^ (m - 1) ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 2 ≤ L := by
    have h1 : 1 ≤ m ^ (m - 1) := one_le_pow₀ (by omega)
    omega
  have hL_pos : 0 < L := by omega
  have hL_gt : 2 * K_bound < (L : ℝ) := by
    have h1 : ⌈2 * K_bound⌉₊ + 2 ≤ L := le_trans (le_max_right _ _) hL
    have h2 : 2 * K_bound ≤ (⌈2 * K_bound⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈2 * K_bound⌉₊ : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast h1
    linarith
  -- Lower bound `L ^ (m * b) ≤ Mon.card` from the sub-box `[0, L ^ b] ^ m`.
  have hMon_ge : L ^ (m * b) ≤ Mon.card := by
    have hleD : L ^ b + 1 ≤ D + 1 := by
      have h2 : L ^ b ≤ m * L ^ b := Nat.le_mul_of_pos_left _ (by omega)
      omega
    let emb : (Fin m → Fin (L ^ b + 1)) ↪ (Fin m → Fin (D + 1)) :=
      { toFun := fun μ i ↦ Fin.castLE hleD (μ i)
        inj' := fun μ₁ μ₂ h ↦ by
          funext i
          exact Fin.castLE_injective hleD (congr_fun h i) }
    have hsub : Finset.univ.map emb ⊆ Mon := by
      intro x hx
      obtain ⟨μ, -, rfl⟩ := Finset.mem_map.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc ∑ i : Fin m, (emb μ i : ℕ)
          ≤ ∑ _i : Fin m, L ^ b := Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (μ i).isLt
        _ = m * L ^ b := by simp
    have hcard_box : (L ^ b + 1) ^ m ≤ Mon.card := by
      simpa using Finset.card_le_card hsub
    calc L ^ (m * b)
        = (L ^ b) ^ m := by rw [← pow_mul, mul_comm]
      _ ≤ (L ^ b + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ _) m
      _ ≤ Mon.card := hcard_box
  set T : ℕ := L * D * S
  have hexp_id : (a + b + 1) * (m - 1) + 1 = m * b := by
    have hm1 : 1 ≤ m := by omega
    simp only [a, b]
    zify [hm1]
    ring
  have h2T_le : 2 * T ^ (m - 1) ≤ Mon.card := by
    have hT_eq_nat : T = m * L ^ (a + b + 1) := by
      simp only [T, D, S, pow_add, pow_one]
      ring
    calc 2 * T ^ (m - 1)
        = 2 * m ^ (m - 1) * L ^ ((a + b + 1) * (m - 1)) := by
          rw [hT_eq_nat, mul_pow, ← pow_mul, mul_assoc]
      _ ≤ L * L ^ ((a + b + 1) * (m - 1)) := Nat.mul_le_mul_right _ hL_ge_pow
      _ = L ^ ((a + b + 1) * (m - 1) + 1) := by rw [pow_succ']
      _ = L ^ (m * b) := by rw [hexp_id]
      _ ≤ Mon.card := hMon_ge
  have hS_pos : 1 ≤ S := one_le_pow₀ (by omega)
  have hD_pos : 1 ≤ D := by
    have : 1 ≤ L ^ b := one_le_pow₀ (by omega)
    dsimp only [D]
    nlinarith
  have hMon_le : Mon.card ≤ (2 * D) ^ m := by
    calc Mon.card ≤ Fintype.card (Fin m → Fin (D + 1)) := Finset.card_le_univ _
      _ = (D + 1) ^ m := by simp
      _ ≤ (2 * D) ^ m := Nat.pow_le_pow_left (by omega) m
  exact det_exp_eq_zero_of_params hm σ V hV_dim v hvV α hσα hq_ne hq_int hH₀_ge1 hαH₀
    (fun r i ↦ ((eMon r).1 i : ℕ)) U₀
    (fun r ↦ (Finset.mem_filter.mp (eMon r).2).2) hU₀_lt
    hL_pos (lt_of_lt_of_le (pow_pos hL_pos _) hMon_ge) hD_pos hS_pos h2T_le hMon_le
    (by simp only [T, Nat.cast_mul]) hL_gt

/-- **Subspace interpolation-determinant auxiliary polynomial**:
let $m \ge 2$, let $V \subseteq \mathbb{C}^m$ be a complex subspace with $\dim_{\mathbb{C}} V \le
m - 1$, and let $v_1, \dots, v_N \in V$ satisfy $\exp(v_{k, i}) \in \overline{\mathbb{Q}}$ for all
$k, i$. Then for all sufficiently large natural numbers $L$, setting $S = L^{2 m^2}$ and
$D = m L^{2 m^2 (m - 1) + m}$, there exists a nonzero polynomial
$F_0 \in \mathbb{C}[x_1, \dots, x_m]$ of total degree at most $D$ vanishing at every exponential
lattice point $(\exp(\sum_k u_k v_{k, i}))_{i}$ with $u_k < (m + 1) S$. -/
theorem exists_mvPolynomial_eval_exp_eq_zero_of_subspace {m N : ℕ} (hm : 2 ≤ m)
    (V : Submodule ℂ (Fin m → ℂ)) (hV_dim : Module.finrank ℂ V ≤ m - 1)
    (v : Fin N → Fin m → ℂ) (hvV : ∀ k, v k ∈ V)
    (hv_alg : ∀ k i, IsAlgebraic ℚ (Complex.exp (v k i))) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∃ F₀ : MvPolynomial (Fin m) ℂ,
        F₀ ≠ 0 ∧
        F₀.totalDegree ≤ m * L ^ (2 * m ^ 2 * (m - 1) + m) ∧
        ∀ u : Fin N → ℕ, (∀ k, u k < (m + 1) * L ^ (2 * m ^ 2)) →
          MvPolynomial.eval
            (fun i ↦ Complex.exp (∑ k : Fin N, (u k : ℂ) * v k i)) F₀ = 0 := by
  classical
  set Gen : Set ℂ := Set.range fun p : Fin N × Fin m ↦ Complex.exp (v p.1 p.2)
  set K := IntermediateField.adjoin ℚ Gen
  have hfin : FiniteDimensional ℚ K := by
    have hGen_fin : Gen.Finite := Set.finite_range _
    exact IntermediateField.finiteDimensional_adjoin fun z hz ↦ by
      rcases hz with ⟨⟨k, i⟩, rfl⟩
      exact (hv_alg k i).isIntegral
  have : NumberField K := {}
  let α : Fin N → Fin m → K := fun k i ↦
    ⟨Complex.exp (v k i), IntermediateField.subset_adjoin ℚ Gen ⟨(k, i), rfl⟩⟩
  obtain ⟨L₀, hL₀⟩ :=
    det_exp_eq_zero_of_large_L hm (algebraMap K ℂ) V hV_dim v hvV α (fun _ _ ↦ rfl)
  refine ⟨L₀, fun L hL ↦ ?_⟩
  set a := 2 * m ^ 2
  set b := 2 * m ^ 2 * (m - 1) + m
  set S := L ^ a
  set D := m * L ^ b
  set Mon : Finset (Fin m → Fin (D + 1)) :=
    Finset.univ.filter fun μ ↦ ∑ i : Fin m, (μ i : ℕ) ≤ D
  let eMon : Fin Mon.card ≃ ↥Mon := (Fintype.equivFinOfCardEq (Fintype.card_coe Mon)).symm
  let E : (Fin N → Fin ((m + 1) * S)) → Fin Mon.card → ℂ := fun u r ↦
    Complex.exp (∑ i : Fin m, (((eMon r).1 i : ℕ) : ℂ) *
      ∑ k : Fin N, ((u k : ℕ) : ℂ) * v k i)
  have hdet0 : ∀ g : Fin Mon.card → (Fin N → Fin ((m + 1) * S)),
      (Matrix.of fun r c : Fin Mon.card ↦ E (g c) r).det = 0 := fun g ↦
    hL₀ L hL eMon (fun c k ↦ (g c k : ℕ)) (fun c k ↦ (g c k).isLt)
  obtain ⟨coeff, hcoeff_ne, hcoeff_van⟩ :=
    exists_nonzero_ker_of_all_square_det_eq_zero E hdet0
  let expVec : Fin Mon.card → (Fin m →₀ ℕ) :=
    fun r ↦ Finsupp.equivFunOnFinite.symm fun i ↦ ((eMon r).1 i : ℕ)
  have hexpVec_inj : Function.Injective expVec := by
    intro r₁ r₂ h
    apply eMon.injective
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hi := congrArg (fun f : Fin m →₀ ℕ ↦ f i) h
    simpa [expVec] using hi
  let F₀ : MvPolynomial (Fin m) ℂ :=
    ∑ r : Fin Mon.card, MvPolynomial.monomial (expVec r) (coeff r)
  refine ⟨F₀, ?_, ?_, ?_⟩
  · have hex : ∃ r₀ : Fin Mon.card, coeff r₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hcoeff_ne (funext hall)
    obtain ⟨r₀, hr₀⟩ := hex
    intro hF₀
    have hc := congrArg (fun p : MvPolynomial (Fin m) ℂ ↦ p.coeff (expVec r₀)) hF₀
    rw [MvPolynomial.coeff_sum] at hc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
      hexpVec_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
    exact hr₀ hc
  · have hdeg_sum : ∀ s : Finset (Fin Mon.card),
        (∑ r ∈ s, MvPolynomial.monomial (expVec r) (coeff r)).totalDegree ≤ D := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert r s hrs ih =>
        rw [Finset.sum_insert hrs]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
        refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
        have hsum_eq : (expVec r).sum (fun _ ↦ id) = ∑ i : Fin m, ((eMon r).1 i : ℕ) := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
          rfl
        rw [hsum_eq]
        exact (Finset.mem_filter.mp (eMon r).2).2
    exact hdeg_sum Finset.univ
  · intro u hu
    let u' : Fin N → Fin ((m + 1) * S) := fun k ↦ ⟨u k, hu k⟩
    have heval : MvPolynomial.eval
        (fun i ↦ Complex.exp (∑ k : Fin N, (u k : ℂ) * v k i)) F₀ =
        ∑ r : Fin Mon.card, coeff r * E u' r := by
      simp only [F₀, map_sum, MvPolynomial.eval_monomial]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      congr 1
      simp only [E, u', expVec, Finsupp.coe_equivFunOnFinite_symm]
      rw [Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Complex.exp_nat_mul]
    rw [heval]
    exact hcoeff_van u'

end AuxiliaryPolynomial

end Complex

