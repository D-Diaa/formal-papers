/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackPieri

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted Jack Power Sums, Stabilized Cherednik Shift Calculus, and Frobenius Approximation

For $\theta > 0$, this module develops the finite-level Plancherel–Jack probability measures,
stabilized Cherednik shift calculus for shifted power sums $p_k^*(\lambda; \theta)$, and uniform
Frobenius–Thoma approximation needed for the Kerov–Okounkov–Olshanski classification theorem
(`PaperLib.Combinatorics.SymmetricFunction.Jack.KOO`).

## Main declarations

- `TauCeti.SymmetricFunction.sum_plancherel_stableJackQ_smul_stableJackP`:
  degree-$n$ Plancherel–Jack expansion $\sum_{\lambda \vdash n} Q_\lambda(\mathrm{Planch}(1/\theta))
  P_\lambda = (n!)^{-1} p_1^n$.
- `TauCeti.SymmetricFunction.planchWeight`:
  Plancherel–Jack probability weight $M_n(\lambda) = n!\, P_\lambda(\rho; \theta)
  Q_\lambda(\mathrm{Planch}(1/\theta); \theta)$.
- `TauCeti.SymmetricFunction.shiftedPartPow`:
  shifted power sum $p_k^*(\lambda; \theta) = \sum_i ((\lambda_i - \theta i)^k - (-\theta i)^k)$.
- `TauCeti.SymmetricFunction.tendsto_expectation_shiftedPartPow`,
  `TauCeti.SymmetricFunction.tendsto_expectation_shiftedPartPow_sq`:
  first- and second-moment limits of $n^{-k} p_k^*(\lambda; \theta)$ under $M_n$.
- `TauCeti.SymmetricFunction.frobThoma`,
  `TauCeti.SymmetricFunction.uniform_frobenius_approx`:
  normalized Frobenius Thoma point $\omega(\lambda)$ and the $O_{k,\theta}(n^{-1/2})$ uniform
  approximation of $n^{-k} p_k^*(\lambda; \theta)$ by $p_k(\rho_{\omega(\lambda)})$.
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial

namespace SymmetricFunction

open PaperLib.SymmetricFunction

/-! ### 1. Degree-$n$ Plancherel–Jack Expansion and Scaling Reduction -/

section PlancherelExpansion

private lemma zPart_ones (n : ℕ) : zPart (Nat.Partition.ones n) = n.factorial := by
  have hsub : (Nat.Partition.ones n).parts.toFinset ⊆ ({1} : Finset ℕ) := fun x hx ↦ by
    have hmem := Multiset.mem_toFinset.mp hx
    rw [Nat.Partition.ones_parts] at hmem; simp [Multiset.eq_of_mem_replicate hmem]
  rw [zPart_eq_prod_of_subset _ hsub, Finset.prod_singleton, Nat.Partition.ones_parts,
    Multiset.count_replicate_self, one_pow, one_mul]

private lemma of_stablePsumPart_ones (n : ℕ) :
    (DirectSum.of _ n (stablePsumPartBases ℝ (Nat.Partition.ones n)) : SymmetricFunction ℝ) =
      (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) ^ n := by
  rw [of_stablePsumPart_bases]
  let g : ℕ → SymmetricFunction ℝ := fun k ↦
    if hk : 0 < k then DirectSum.of _ k (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) else 1
  have hpmap : Multiset.pmap (fun k hk ↦ (DirectSum.of _ k
      (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ))
      (Nat.Partition.ones n).parts (fun _ hk ↦ (Nat.Partition.ones n).parts_pos hk) =
      (Nat.Partition.ones n).parts.map g := by
    rw [← Multiset.pmap_eq_map (fun k ↦ 0 < k) g _ fun _ hk ↦ (Nat.Partition.ones n).parts_pos hk]
    exact Multiset.pmap_congr (q := fun k ↦ 0 < k) _ (H₁ := _) (H₂ := _) fun _ _ hk _ ↦ by
      simp [g, hk]
  rw [hpmap, Nat.Partition.ones_parts, Multiset.map_replicate, Multiset.prod_replicate]; simp [g]

private lemma thomaSpec_plancherel_stablePsumPart {θ δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ}
    (μ : n.Partition) :
    thomaSpec θ (ThomaCone.plancherel δ hδ) (DirectSum.of _ n (stablePsumPartBases ℝ μ)) =
      if μ = Nat.Partition.ones n then δ ^ n else 0 := by
  rw [thomaSpec_def, psumLift_of_stablePsumPart]
  split_ifs with hμ
  · subst hμ; simp [Nat.Partition.ones_parts]
  · refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ?_)
    have hex : ∃ x ∈ μ.parts, x ≠ 1 := by
      by_contra hall; push Not at hall
      have hrep := Multiset.eq_replicate.mpr ⟨rfl, hall⟩
      have hcard : μ.parts.card = n := by
        have hs := μ.parts_sum; rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
        exact hs
      exact hμ (Nat.Partition.ext (by rw [Nat.Partition.ones_parts, hrep, hcard]))
    obtain ⟨x, hx, hx1⟩ := hex
    exact ⟨x, hx, by rw [ite_eq_right hx1]; simp [zero_pow (μ.parts_pos hx).ne']⟩

/-- **Degree-$n$ Plancherel–Jack expansion of $p_1^n / n!$**: for $\theta > 0$ and
$n \in \mathbb{N}$,
$$\sum_{\lambda \vdash n} Q_\lambda(\mathrm{Planch}(1/\theta); \theta) \, P_\lambda(\cdot; \theta)
  = \frac{1}{n!} p_1^n.$$ -/
theorem sum_plancherel_stableJackQ_smul_stableJackP {θ : ℝ} (hθ : 0 < θ) (n : ℕ) :
    ∑ lam : n.Partition,
        thomaSpec θ (ThomaCone.plancherel (1 / θ) (div_nonneg zero_le_one hθ.le))
          (SymmetricFunction.stableJackQ hθ lam) •
          SymmetricFunction.stableJackP hθ lam =
      ((n.factorial : ℝ)⁻¹) • (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) ^ n := by
  let pl : SymmetricFunction ℝ →ₐ[ℝ] ℝ :=
    thomaSpec θ (ThomaCone.plancherel (1 / θ) (div_nonneg zero_le_one hθ.le))
  have h := sum_spec_stableJackP_mul_stableJackQ hθ (AlgHom.id ℝ (SymmetricFunction ℝ))
    ((Algebra.ofId ℝ (SymmetricFunction ℝ)).comp pl) n
  have hLHS : ∑ lam : n.Partition,
        (AlgHom.id ℝ (SymmetricFunction ℝ)) (SymmetricFunction.stableJackP hθ lam) *
          ((Algebra.ofId ℝ (SymmetricFunction ℝ)).comp pl)
            (SymmetricFunction.stableJackQ hθ lam) =
      ∑ lam : n.Partition,
        pl (SymmetricFunction.stableJackQ hθ lam) • SymmetricFunction.stableJackP hθ lam :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.smul_def, mul_comm]
  rw [hLHS] at h
  rw [h, Finset.sum_eq_single (Nat.Partition.ones n)]
  · rw [AlgHom.id_apply, AlgHom.comp_apply, Algebra.ofId_apply]
    dsimp only [pl]
    rw [thomaSpec_plancherel_stablePsumPart (div_nonneg zero_le_one hθ.le), ite_eq_left rfl,
      zPart_ones, Nat.Partition.ones_parts, Multiset.card_replicate, of_stablePsumPart_ones,
      mul_comm _ (algebraMap ℝ (SymmetricFunction ℝ) _), ← Algebra.smul_def, smul_smul]
    congr 1; rw [one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hθ.ne'), mul_one]
  · intro μ _ hμ
    rw [AlgHom.id_apply, AlgHom.comp_apply]; dsimp only [pl]
    rw [thomaSpec_plancherel_stablePsumPart (div_nonneg zero_le_one hθ.le), ite_eq_right hμ,
      map_zero, mul_zero, smul_zero]
  · exact fun hnot ↦ absurd (mem_univ _) hnot

private lemma sum_spec_plancherel_mul_eq {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) (n : ℕ) :
    ∑ lam : n.Partition,
        (n.factorial : ℝ) * ρ (SymmetricFunction.stableJackP hθ lam) *
          thomaSpec θ (ThomaCone.plancherel (1 / θ) (div_nonneg zero_le_one hθ.le))
            (SymmetricFunction.stableJackQ hθ lam) =
      ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) ^ n := by
  have h := congrArg (fun x ↦ (n.factorial : ℝ) * ρ x)
    (sum_plancherel_stableJackQ_smul_stableJackP hθ n)
  simp only [map_sum, map_smul, map_pow, smul_eq_mul, Finset.mul_sum] at h
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h

/-- Nonnegativity of $\rho(p_1)$ for any Jack-positive specialization $\rho$. -/
lemma psum_one_nonneg_of_isJackPositive {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ) :
    0 ≤ ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) := by
  rw [← pow_one (ρ _), ← sum_spec_plancherel_mul_eq hθ ρ 1]
  exact Finset.sum_nonneg fun lam _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) ((isJackPositive_iff hθ ρ).mp hρ lam))
    (thomaSpec_plancherel_stableJackQ_pos hθ zero_lt_one lam).le

/-- A Jack-positive specialization satisfying $\rho(p_1) = 0$ is the zero Thoma specialization. -/
lemma eq_thomaSpec_zero_of_psum_one_eq_zero {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ)
    (h0 : ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 0) :
    ρ = thomaSpec θ ThomaCone.zero := by
  refine algHom_ext_psum.mpr fun k hk ↦ ?_
  have hzero_jack : ∀ lam : k.Partition, ρ (SymmetricFunction.stableJackP hθ lam) = 0 := by
    have hsum := sum_spec_plancherel_mul_eq hθ ρ k
    rw [h0, zero_pow hk] at hsum
    intro lam
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ mul_nonneg
      (mul_nonneg (Nat.cast_nonneg _) ((isJackPositive_iff hθ ρ).mp hρ μ))
      (thomaSpec_plancherel_stableJackQ_pos hθ zero_lt_one μ).le).mp hsum lam (mem_univ lam)
    rcases mul_eq_zero.mp hterm with h1 | h2
    · exact (mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    · exact absurd h2 (thomaSpec_plancherel_stableJackQ_pos hθ zero_lt_one lam).ne'
  have hexp : (DirectSum.of _ k (stablePsum ℝ hk) : SymmetricFunction ℝ) =
      ∑ lam : k.Partition, (stableJackPBasis hθ k).repr (stablePsum ℝ hk) lam •
        SymmetricFunction.stableJackP hθ lam := by
    conv_lhs =>
      rw [← (stableJackPBasis hθ k).sum_repr (stablePsum ℝ hk), ← DirectSum.lof_eq_of (R := ℝ)]
    simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackPBasis_apply,
      SymmetricFunction.stableJackP_def]
  conv_lhs => rw [hexp]
  rw [map_sum, Finset.sum_eq_zero fun lam _ ↦ by rw [map_smul, hzero_jack lam, smul_zero],
    thomaSpec_of_stablePsum]
  split_ifs <;> simp [zero_pow hk]

/-- Scaling endomorphism on `SymmetricFunction ℝ` sending $p_k \mapsto c^k p_k$. -/
@[expose] noncomputable def scaleHom (c : ℝ) :
    SymmetricFunction ℝ →ₐ[ℝ] SymmetricFunction ℝ :=
  psumLift fun k ↦
    if hk : k = 0 then 0 else (c ^ k) • DirectSum.of _ k (stablePsum ℝ hk)

/-- Action of `scaleHom c` on a stable power sum $p_k$. -/
lemma scaleHom_of_stablePsum (c : ℝ) {k : ℕ} (hk : k ≠ 0) :
    scaleHom c (DirectSum.of _ k (stablePsum ℝ hk)) =
      (c ^ k) • DirectSum.of _ k (stablePsum ℝ hk) := by
  rw [scaleHom, psumLift_of_stablePsum, dite_eq_right hk]

/-- Action of `scaleHom c` on homogeneous symmetric functions of degree $n$. -/
lemma scaleHom_of_deg (c : ℝ) {n : ℕ} (f : stableSymmetricSubmodule ℝ n) :
    scaleHom c (DirectSum.of _ n f) = (c ^ n) • DirectSum.of _ n f := by
  have hexp : (DirectSum.of _ n f : SymmetricFunction ℝ) =
      ∑ μ : n.Partition,
        (stablePsumBasis ℝ n).repr f μ • DirectSum.of _ n (stablePsumPartBases ℝ μ) := by
    conv_lhs => rw [← (stablePsumBasis ℝ n).sum_repr f, ← DirectSum.lof_eq_of (R := ℝ)]
    simp only [map_sum, map_smul, DirectSum.lof_eq_of, stablePsumBasis_apply]
  rw [hexp, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [map_smul, smul_comm]; congr 1; rw [of_stablePsumPart_bases]
  have hprod : ∀ (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k),
      scaleHom c (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k
          (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ)) s hs).prod =
        (c ^ s.sum) • (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k
          (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ)) s hs).prod := by
    intro s; induction s using Multiset.induction with
    | empty => intro _; simp
    | cons k s ih =>
      intro hs
      rw [Multiset.pmap_cons, Multiset.prod_cons, map_mul, scaleHom_of_stablePsum,
        ih (fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)), smul_mul_smul_comm,
        Multiset.sum_cons, pow_add]
  simpa only [μ.parts_sum] using hprod μ.parts fun _ hk ↦ μ.parts_pos hk

/-- Radial scaling of a point $\omega \in \Omega$ in the Thoma cone by $c \ge 0$. -/
@[expose] def scaleThomaCone {c : ℝ} (hc : 0 ≤ c) (ω : ThomaCone) : ThomaCone where
  alpha i := c * ω.alpha i
  beta i := c * ω.beta i
  alpha_nonneg i := mul_nonneg hc (ω.alpha_nonneg i)
  beta_nonneg i := mul_nonneg hc (ω.beta_nonneg i)
  alpha_antitone _ _ hij := mul_le_mul_of_nonneg_left (ω.alpha_antitone hij) hc
  beta_antitone _ _ hij := mul_le_mul_of_nonneg_left (ω.beta_antitone hij) hc
  delta := c * ω.delta
  delta_nonneg := mul_nonneg hc ω.delta_nonneg
  summable_alpha := ω.summable_alpha.mul_left c
  summable_beta := ω.summable_beta.mul_left c
  tsum_add_le_delta := by
    rw [show (fun i ↦ c * ω.alpha i + c * ω.beta i) = fun i ↦ c * (ω.alpha i + ω.beta i) from
      funext fun i ↦ by ring, tsum_mul_left]
    exact mul_le_mul_of_nonneg_left ω.tsum_add_le_delta hc

/-- Compatibility of `thomaSpec θ` with `scaleThomaCone` and `scaleHom`. -/
lemma thomaSpec_scaleThomaCone (θ : ℝ) {c : ℝ} (hc : 0 ≤ c) (ω : ThomaCone) :
    thomaSpec θ (scaleThomaCone hc ω) = (thomaSpec θ ω).comp (scaleHom c) := by
  refine algHom_ext_psum.mpr fun k hk ↦ ?_
  rw [AlgHom.comp_apply, scaleHom_of_stablePsum, map_smul, smul_eq_mul,
    thomaSpec_of_stablePsum, thomaSpec_of_stablePsum]
  split_ifs with hk1
  · subst hk1; simp [scaleThomaCone]
  · rw [← tsum_mul_left]
    exact tsum_congr fun i ↦ by dsimp [scaleThomaCone]; rw [mul_pow, mul_pow]; ring

end PlancherelExpansion

/-! ### 2. Stabilized Cherednik Shift Calculus and Exact Moment Limits -/

section CherednikShiftCalculus

private noncomputable def p1Poly (N : ℕ) : MvPolynomial (Fin N) ℝ := ∑ j : Fin N, X j

private lemma cherednikOp_p1Poly_mul {N : ℕ} (θ : ℝ) (i : Fin N) (g : MvPolynomial (Fin N) ℝ) :
    cherednikOp N θ i (p1Poly N * g) = p1Poly N * cherednikOp N θ i g + X i * g := by
  have hpderiv : pderiv i (p1Poly N) = 1 := by
    rw [p1Poly, map_sum, Finset.sum_eq_single i (fun _ _ h ↦ pderiv_X_of_ne h)
      (fun h ↦ absurd (mem_univ i) h), pderiv_X_self]
  have hswap : ∀ a b : Fin N, swapVar a b (p1Poly N) = p1Poly N := fun a b ↦ by
    rw [p1Poly, map_sum]
    exact Finset.sum_bij (fun k _ ↦ Equiv.swap a b k) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h)
      (fun k _ ↦ ⟨Equiv.swap a b k, mem_univ _, by simp⟩) (fun k _ ↦ swapVar_X a b k)
  rw [cherednikOp_apply, cherednikOp_apply, Derivation.leibniz, hpderiv, smul_eq_mul, smul_eq_mul]
  have hdiv : ∀ (s : Finset (Fin N)) (c : Fin N → MvPolynomial (Fin N) ℝ),
      ∑ j ∈ s, c j * divDiff i j (p1Poly N * g) = p1Poly N * ∑ j ∈ s, c j * divDiff i j g :=
    fun s c ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [divDiff_mul_of_swapVar_eq (hswap i j)]; ring
  rw [hdiv _ (fun _ ↦ X i), hdiv _ X]; ring

private noncomputable def p1DivFact (N m : ℕ) : MvPolynomial (Fin N) ℝ :=
  ((m.factorial : ℝ)⁻¹) • p1Poly N ^ m

private lemma cherednikOp_p1Poly_pow_mul {N : ℕ} (θ : ℝ) (i : Fin N) (m : ℕ)
    (g : MvPolynomial (Fin N) ℝ) :
    cherednikOp N θ i (p1Poly N ^ m * g) =
      p1Poly N ^ m * cherednikOp N θ i g + (m : ℝ) • (p1Poly N ^ (m - 1) * (X i * g)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, cherednikOp_p1Poly_mul, ih, mul_add, smul_eq_C_mul, smul_eq_C_mul]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      linear_combination (C (m' : ℝ) + 1) * (X i * g) * (pow_succ' (p1Poly N) m').symm

private lemma cherednikOp_p1DivFact_succ_mul {N : ℕ} (θ : ℝ) (i : Fin N) (m : ℕ)
    (g : MvPolynomial (Fin N) ℝ) :
    cherednikOp N θ i (p1DivFact N (m + 1) * g) =
      p1DivFact N (m + 1) * cherednikOp N θ i g + p1DivFact N m * (X i * g) := by
  rw [p1DivFact, p1DivFact, smul_mul_assoc, map_smul, cherednikOp_p1Poly_pow_mul, smul_add,
    ← smul_mul_assoc, smul_smul, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv,
    mul_assoc, mul_comm ((m.factorial : ℝ)⁻¹), ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_mul, ← smul_mul_assoc]

private noncomputable def iterCherednikShift (N : ℕ) (θ : ℝ) (i : Fin N) :
    ℕ → ℕ → MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ
  | 0, 0 => LinearMap.id
  | 0, _ + 1 => 0
  | r + 1, 0 => (cherednikOp N θ i).comp (iterCherednikShift N θ i r 0)
  | r + 1, a + 1 =>
      (cherednikOp N θ i).comp (iterCherednikShift N θ i r (a + 1)) +
        (LinearMap.mulLeft ℝ (X i)).comp (iterCherednikShift N θ i r a)

private lemma iterCherednikShift_eq_zero_of_lt {N : ℕ} (θ : ℝ) (i : Fin N) :
    ∀ {r a : ℕ}, r < a → iterCherednikShift N θ i r a = 0
  | 0, _ + 1, _ => rfl
  | r + 1, a + 1, h => by
    simp [iterCherednikShift, iterCherednikShift_eq_zero_of_lt θ i (show r < a + 1 by omega),
      iterCherednikShift_eq_zero_of_lt θ i (show r < a by omega)]

private lemma iterCherednikShift_zero_apply {N : ℕ} (θ : ℝ) (i : Fin N) (r : ℕ)
    (f : MvPolynomial (Fin N) ℝ) :
    iterCherednikShift N θ i r 0 f = ((cherednikOp N θ i) ^ r) f := by
  induction r with
  | zero => simp [iterCherednikShift]
  | succ r ih => simp [iterCherednikShift, ih, pow_succ']

private lemma iterCherednikShift_self_apply {N : ℕ} (θ : ℝ) (i : Fin N) (r : ℕ)
    (f : MvPolynomial (Fin N) ℝ) :
    iterCherednikShift N θ i r r f = X i ^ r * f := by
  induction r with
  | zero => simp [iterCherednikShift]
  | succ r ih =>
    simp [iterCherednikShift, iterCherednikShift_eq_zero_of_lt θ i (Nat.lt_succ_self r),
      ih, pow_succ', mul_assoc]

private lemma cherednikOp_pow_p1DivFact_mul {N : ℕ} (θ : ℝ) (i : Fin N) (r m : ℕ)
    (f : MvPolynomial (Fin N) ℝ) :
    ((cherednikOp N θ i) ^ r) (p1DivFact N m * f) =
      ∑ a ∈ Finset.range (m + 1), p1DivFact N (m - a) * iterCherednikShift N θ i r a f := by
  induction r with
  | zero =>
    rw [pow_zero, one_apply_eq_self, Finset.sum_eq_single 0
      (fun a _ ha ↦ by
        obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
        simp [iterCherednikShift])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h)]
    simp [iterCherednikShift]
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    have hstep : ∀ a ∈ Finset.range (m + 1),
        cherednikOp N θ i (p1DivFact N (m - a) * iterCherednikShift N θ i r a f) =
          p1DivFact N (m - a) * cherednikOp N θ i (iterCherednikShift N θ i r a f) +
            if a < m then
              p1DivFact N (m - (a + 1)) * (X i * iterCherednikShift N θ i r a f)
            else 0 := fun a ha ↦ by
      have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hlt : a < m
      · rw [ite_eq_left hlt, show m - a = (m - (a + 1)) + 1 by omega,
          cherednikOp_p1DivFact_succ_mul]
      · obtain rfl : a = m := by omega
        rw [ite_eq_right hlt, Nat.sub_self, show p1DivFact N 0 = 1 by simp [p1DivFact],
          one_mul, one_mul, add_zero]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hshift :
        ∑ a ∈ Finset.range (m + 1),
            (if a < m then p1DivFact N (m - (a + 1)) * (X i * iterCherednikShift N θ i r a f)
            else 0) =
          ∑ b ∈ Finset.range m,
            p1DivFact N (m - (b + 1)) * (X i * iterCherednikShift N θ i r b f) := by
      rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl m), add_zero]
      exact Finset.sum_congr rfl fun _ hb ↦ ite_eq_left (Finset.mem_range.mp hb)
    rw [hshift, Finset.sum_range_succ' (f := fun a ↦ p1DivFact N (m - a) *
      cherednikOp N θ i (iterCherednikShift N θ i r a f)),
      Finset.sum_range_succ' (f := fun a ↦ p1DivFact N (m - a) *
      iterCherednikShift N θ i (r + 1) a f), add_right_comm, ← Finset.sum_add_distrib]
    exact congrArg (· + _)
      (Finset.sum_congr rfl fun _ _ ↦ by simp [iterCherednikShift, mul_add])

/-- Shifted power sum $p_k^*(\lambda; \theta) = \sum_{i \ge 0} ((\lambda_i - \theta i)^k -
(-\theta i)^k)$ of a partition $\lambda \vdash n$. -/
@[expose] def shiftedPartPow (θ : ℝ) (k : ℕ) {n : ℕ} (lam : n.Partition) : ℝ :=
  ∑ i ∈ Finset.range n,
    (((((lam.parts.sort (· ≥ ·)).getD i 0 : ℕ) : ℝ) - θ * (i : ℝ)) ^ k -
      (-(θ * (i : ℝ))) ^ k)

private lemma shiftedPartPow_eq_sum_fin (N : ℕ) (θ : ℝ) (k : ℕ) {n : ℕ} (lam : n.Partition)
    (hcard : lam.parts.card ≤ N) :
    ∑ i : Fin N, (((partTuple N lam i : ℕ) : ℝ) - θ * (i.1 : ℝ)) ^ k -
        ∑ i : Fin N, (-(θ * (i.1 : ℝ))) ^ k =
      shiftedPartPow θ k lam := by
  simp_rw [partTuple_def]
  rw [← Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun i ↦
    ((((lam.parts.sort (· ≥ ·)).getD i 0 : ℕ) : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k),
    shiftedPartPow]
  have hzero : ∀ i : ℕ, lam.parts.card ≤ i →
      ((((lam.parts.sort (· ≥ ·)).getD i 0 : ℕ) : ℝ) - θ * (i : ℝ)) ^ k -
        (-(θ * (i : ℝ))) ^ k = 0 := fun i hi ↦ by
    rw [List.getD_eq_default _ _ (by rwa [Multiset.length_sort]), Nat.cast_zero, zero_sub, sub_self]
  rw [← Finset.sum_subset (Finset.range_mono hcard) fun i _ hi ↦
        hzero i (by simpa [Finset.mem_range] using hi),
      ← Finset.sum_subset (Finset.range_mono lam.card_parts_le) fun i _ hi ↦
        hzero i (by simpa [Finset.mem_range] using hi)]

private noncomputable def cherednikPsumShift (N : ℕ) (θ : ℝ) (k : ℕ) :
    Module.End ℝ (MvPolynomial (Fin N) ℝ) :=
  evalCherednik N θ (psum (Fin N) ℝ k) - (∑ i : Fin N, (-(θ * (i.1 : ℝ))) ^ k) • LinearMap.id

private lemma cherednikPsumShift_apply (N : ℕ) (θ : ℝ) (k : ℕ) (f : MvPolynomial (Fin N) ℝ) :
    cherednikPsumShift N θ k f =
      (∑ i : Fin N, ((cherednikOp N θ i) ^ k) f) -
        (∑ i : Fin N, (-(θ * (i.1 : ℝ))) ^ k) • f := by
  simp [cherednikPsumShift, psum, map_sum, map_pow, evalCherednik_X, LinearMap.sum_apply]

private lemma cherednikPsumShift_jackPolyPart {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (k : ℕ)
    {n : ℕ} (lam : n.Partition) :
    cherednikPsumShift N θ k (jackPolyPart N θ lam) =
      shiftedPartPow θ k lam • jackPolyPart N θ lam := by
  have hsym : (psum (Fin N) ℝ k).IsSymmetric := fun σ ↦ by
    rw [psum, map_sum]
    exact Finset.sum_bij (fun i _ ↦ σ i) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun i _ ↦ ⟨σ.symm i, mem_univ _, by simp⟩) (fun _ _ ↦ by simp)
  by_cases hcard : lam.parts.card ≤ N
  · rw [jackPolyPart_of_le θ hcard, cherednikPsumShift, LinearMap.sub_apply,
      evalCherednik_jackPoly hθ (antitone_partTuple N lam) hsym, LinearMap.smul_apply,
      LinearMap.id_apply, ← sub_smul]
    congr 1; simp only [psum, map_sum, map_pow, eval_X]
    exact shiftedPartPow_eq_sum_fin N θ k lam hcard
  · rw [jackPolyPart_of_lt θ (not_le.mp hcard), map_zero, smul_zero]

private noncomputable def stableCherednikOp {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    SymmetricFunction ℝ →ₗ[ℝ] SymmetricFunction ℝ :=
  DirectSum.toModule ℝ ℕ (SymmetricFunction ℝ) fun d ↦
    (DirectSum.lof ℝ ℕ (fun n ↦ ↥(stableSymmetricSubmodule ℝ n)) d).comp
      ((stableJackPBasis hθ d).constr ℝ
        fun lam ↦ shiftedPartPow θ k lam • TauCeti.stableJackP hθ lam)

private lemma stableCherednikOp_stableJackP {θ : ℝ} (hθ : 0 < θ) (k : ℕ) {n : ℕ}
    (lam : n.Partition) :
    stableCherednikOp hθ k (SymmetricFunction.stableJackP hθ lam) =
      shiftedPartPow θ k lam • SymmetricFunction.stableJackP hθ lam := by
  rw [SymmetricFunction.stableJackP_def, ← DirectSum.lof_eq_of (R := ℝ), stableCherednikOp,
    DirectSum.toModule_lof, LinearMap.comp_apply]
  conv_lhs => arg 2; rw [← stableJackPBasis_apply hθ lam]
  rw [Module.Basis.constr_basis, map_smul, DirectSum.lof_eq_of]

private lemma specialization_stableCherednikOp {θ : ℝ} (hθ : 0 < θ) (k N : ℕ)
    (f : SymmetricFunction ℝ) :
    SymmetricFunction.specialization ℝ N (stableCherednikOp hθ k f) =
      cherednikPsumShift N θ k (SymmetricFunction.specialization ℝ N f) := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | of d g =>
    conv_lhs => rw [← (stableJackPBasis hθ d).sum_repr g, ← DirectSum.lof_eq_of (R := ℝ)]
    conv_rhs => rw [← (stableJackPBasis hθ d).sum_repr g, ← DirectSum.lof_eq_of (R := ℝ)]
    simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackPBasis_apply,
      ← SymmetricFunction.stableJackP_def, stableCherednikOp_stableJackP,
      specialization_stableJackP, cherednikPsumShift_jackPolyPart hθ]
  | add _ _ hx hy => simp only [map_add, hx, hy]

private noncomputable def p1DivFactSym (m : ℕ) : SymmetricFunction ℝ :=
  ((m.factorial : ℝ)⁻¹) • (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) ^ m

private lemma specialization_p1DivFactSym (N m : ℕ) :
    SymmetricFunction.specialization ℝ N (p1DivFactSym m) = p1DivFact N m := by
  rw [p1DivFactSym, p1DivFact, map_smul, map_pow, specialization_of,
    coe_stableSymmetricProj_stablePsum,
    show psum (Fin N) ℝ 1 = p1Poly N by simp [p1Poly, psum]]

private noncomputable def stableShiftCoeff {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    ℕ → SymmetricFunction ℝ → SymmetricFunction ℝ
  | 0, f => stableCherednikOp hθ k f
  | m + 1, f =>
      stableCherednikOp hθ k (p1DivFactSym (m + 1) * f) -
        ∑ a : Fin (m + 1), p1DivFactSym (m + 1 - a.1) * stableShiftCoeff hθ k a.1 f

private lemma specialization_stableShiftCoeff {θ : ℝ} (hθ : 0 < θ) (k N m : ℕ)
    (f : SymmetricFunction ℝ) :
    let S := SymmetricFunction.specialization ℝ N f
    SymmetricFunction.specialization ℝ N (stableShiftCoeff hθ k m f) =
      (∑ i : Fin N, iterCherednikShift N θ i k m S) -
        if m = 0 then (∑ i : Fin N, (-(θ * (i.1 : ℝ))) ^ k) • S else 0 := by
  intro S
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [stableShiftCoeff, specialization_stableCherednikOp, cherednikPsumShift_apply,
        iterCherednikShift_zero_apply, ↓reduceIte, S]
    | succ m =>
      rw [stableShiftCoeff, map_sub, specialization_stableCherednikOp, map_mul,
        specialization_p1DivFactSym, cherednikPsumShift_apply, map_sum,
        ite_eq_right (Nat.succ_ne_zero m), sub_zero]
      simp_rw [cherednikOp_pow_p1DivFact_mul θ _ k (m + 1)]
      rw [Finset.sum_comm, Finset.sum_range_succ, Nat.sub_self,
        show p1DivFact N 0 = 1 by simp [p1DivFact], Finset.sum_congr rfl fun _ _ ↦ one_mul _]
      have hsum_fin : ∑ a : Fin (m + 1), SymmetricFunction.specialization ℝ N
            (p1DivFactSym (m + 1 - a.1) * stableShiftCoeff hθ k a.1 f) =
          (∑ a ∈ Finset.range (m + 1), p1DivFact N (m + 1 - a) *
            ∑ i : Fin N, iterCherednikShift N θ i k a S) -
          (∑ i : Fin N, (-(θ * (i.1 : ℝ))) ^ k) • (p1DivFact N (m + 1) * S) := by
        rw [Fin.sum_univ_eq_sum_range (fun a ↦ SymmetricFunction.specialization ℝ N
          (p1DivFactSym (m + 1 - a) * stableShiftCoeff hθ k a f))]
        have hrew : ∀ a ∈ Finset.range (m + 1), SymmetricFunction.specialization ℝ N
              (p1DivFactSym (m + 1 - a) * stableShiftCoeff hθ k a f) =
            p1DivFact N (m + 1 - a) * (∑ i : Fin N, iterCherednikShift N θ i k a S) -
              if a = 0 then (∑ i : Fin N, (-(θ * (i.1 : ℝ))) ^ k) • (p1DivFact N (m + 1) * S)
              else 0 := fun a ha ↦ by
          rw [map_mul, specialization_p1DivFactSym, ih a (Finset.mem_range.mp ha), mul_sub]
          congr 1; split_ifs with ha0
          · subst ha0; rw [Nat.sub_zero, mul_smul_comm]
          · rw [mul_zero]
        rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
      have hdist : ∑ a ∈ Finset.range (m + 1), ∑ i : Fin N,
          p1DivFact N (m + 1 - a) * iterCherednikShift N θ i k a S =
          ∑ a ∈ Finset.range (m + 1),
            p1DivFact N (m + 1 - a) * ∑ i : Fin N, iterCherednikShift N θ i k a S :=
        Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hdist, hsum_fin]; abel

private lemma stableShiftCoeff_eq_zero_of_lt {θ : ℝ} (hθ : 0 < θ) {k m : ℕ} (hkm : k < m)
    (f : SymmetricFunction ℝ) : stableShiftCoeff hθ k m f = 0 := by
  refine ext_specialization fun N ↦ ?_
  rw [specialization_stableShiftCoeff, map_zero, ite_eq_right (by omega), sub_zero]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [iterCherednikShift_eq_zero_of_lt θ i hkm]; rfl

private lemma stableShiftCoeff_self {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : k ≠ 0)
    (f : SymmetricFunction ℝ) :
    stableShiftCoeff hθ k k f = DirectSum.of _ k (stablePsum ℝ hk) * f := by
  refine ext_specialization fun N ↦ ?_
  rw [specialization_stableShiftCoeff, ite_eq_right hk, sub_zero, map_mul, specialization_of,
    coe_stableSymmetricProj_stablePsum, psum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ iterCherednikShift_self_apply θ i k _

private lemma stableCherednikOp_p1DivFactSym_mul {θ : ℝ} (hθ : 0 < θ) (k m : ℕ)
    (hkm : k ≤ m) (f : SymmetricFunction ℝ) :
    stableCherednikOp hθ k (p1DivFactSym m * f) =
      ∑ a ∈ Finset.range (k + 1), p1DivFactSym (m - a) * stableShiftCoeff hθ k a f := by
  have hfull : stableCherednikOp hθ k (p1DivFactSym m * f) =
      ∑ a ∈ Finset.range (m + 1), p1DivFactSym (m - a) * stableShiftCoeff hθ k a f := by
    cases m with
    | zero => simp [p1DivFactSym, stableShiftCoeff]
    | succ m =>
      rw [Finset.sum_range_succ, Nat.sub_self, show p1DivFactSym 0 = 1 by simp [p1DivFactSym],
        one_mul, stableShiftCoeff, Fin.sum_univ_eq_sum_range (fun a ↦
          p1DivFactSym (m + 1 - a) * stableShiftCoeff hθ k a f)]
      abel
  rw [hfull]; symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkm)) fun a _ ha ↦ ?_
  rw [stableShiftCoeff_eq_zero_of_lt hθ (by simp only [Finset.mem_range, not_lt] at ha; omega),
    mul_zero]

private lemma factorial_div_sub_div_pow_eq_prod (d : ℕ) :
    ∀ n : ℕ, d ≤ n →
      ((n.factorial : ℝ) / ((n - d).factorial : ℝ)) / (n : ℝ) ^ d =
        ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (n : ℝ)) := by
  induction d with
  | zero => intro n _; simp [Nat.factorial_ne_zero n]
  | succ d ih =>
    intro n hdn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfac_ne : ((n - (d + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub_ne : (n : ℝ) - (d : ℝ) ≠ 0 := sub_ne_zero.mpr (Nat.cast_lt.mpr (by omega)).ne'
    rw [Finset.prod_range_succ, ← ih n (Nat.le_of_succ_le hdn), pow_succ,
      show n - d = (n - (d + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show ((n - (d + 1) + 1 : ℕ) : ℝ) = (n : ℝ) - (d : ℝ) by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hdn, Nat.cast_add, Nat.cast_one]; ring]
    field_simp [hn_pos.ne', hfac_ne, hsub_ne]

private lemma factorial_div_sub_div_pow_tendsto (d D : ℕ) (hdD : d ≤ D) :
    Filter.Tendsto (fun n : ℕ ↦ ((n.factorial : ℝ) / ((n - d).factorial : ℝ)) / (n : ℝ) ^ D)
      Filter.atTop (nhds (if d = D then 1 else 0)) := by
  have hlim_d : Filter.Tendsto
      (fun n : ℕ ↦ ((n.factorial : ℝ) / ((n - d).factorial : ℝ)) / (n : ℝ) ^ d)
      Filter.atTop (nhds 1) := by
    have hprod_lim : Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.range d, (1 - (j : ℝ) / (n : ℝ)))
        Filter.atTop (nhds (∏ _j ∈ Finset.range d, (1 : ℝ))) :=
      tendsto_finsetProd (Finset.range d) fun _ _ ↦ by
        simpa using tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [Finset.prod_const_one] at hprod_lim
    exact hprod_lim.congr' (Filter.eventually_atTop.mpr ⟨d, fun n hn ↦
      (factorial_div_sub_div_pow_eq_prod d n hn).symm⟩)
  split_ifs with hEq
  · subst hEq; exact hlim_d
  · have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (D - d))⁻¹) Filter.atTop (nhds 0) :=
      Filter.Tendsto.inv_tendsto_atTop ((Filter.tendsto_pow_atTop (by omega : D - d ≠ 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hmul := hlim_d.mul hinv; rw [mul_zero] at hmul
    refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    dsimp only; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (n : ℝ) ^ D = (n : ℝ) ^ d * (n : ℝ) ^ (D - d) by
      rw [← pow_add, show d + (D - d) = D by omega]]
    field_simp [hn0]

/-- Plancherel–Jack weight $M_n(\lambda) = n!\, P_\lambda(\rho; \theta)
Q_\lambda(\mathrm{Planch}(1/\theta); \theta)$ on partitions $\lambda \vdash n$. -/
@[expose] noncomputable def planchWeight {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ) (n : ℕ) (lam : n.Partition) : ℝ :=
  (n.factorial : ℝ) * ρ (SymmetricFunction.stableJackP hθ lam) *
    thomaSpec θ (ThomaCone.plancherel (1 / θ) (div_nonneg zero_le_one hθ.le))
      (SymmetricFunction.stableJackQ hθ lam)

/-- Nonnegativity of `planchWeight` for a Jack-positive specialization $\rho$. -/
lemma planchWeight_nonneg {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ} (hρ : IsJackPositive hθ ρ)
    (n : ℕ) (lam : n.Partition) : 0 ≤ planchWeight hθ ρ n lam :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((isJackPositive_iff hθ ρ).mp hρ lam))
    (thomaSpec_plancherel_stableJackQ_pos hθ zero_lt_one lam).le

/-- Unit-mass identity $\sum_{\lambda \vdash n} M_n(\lambda) = 1$ when $\rho(p_1) = 1$. -/
lemma sum_planchWeight_eq_one {θ : ℝ} {hθ : 0 < θ}
    {ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ}
    (hp1 : ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 1) (n : ℕ) :
    ∑ lam : n.Partition, planchWeight hθ ρ n lam = 1 := by
  simpa [planchWeight, hp1] using sum_spec_plancherel_mul_eq hθ ρ n

private lemma stableCherednikOp_iter_p1DivFactSym {θ : ℝ} (hθ : 0 < θ) (k n m : ℕ) :
    ((stableCherednikOp hθ k) ^ m) (p1DivFactSym n) =
      ∑ lam : n.Partition,
        (thomaSpec θ (ThomaCone.plancherel (1 / θ) (div_nonneg zero_le_one hθ.le))
          (SymmetricFunction.stableJackQ hθ lam) * shiftedPartPow θ k lam ^ m) •
          SymmetricFunction.stableJackP hθ lam := by
  induction m with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, mul_one]
    exact (sum_plancherel_stableJackQ_smul_stableJackP hθ n).symm
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [map_smul, stableCherednikOp_stableJackP, smul_smul, pow_succ]; congr 1; ring

/-- First-moment limit $\sum_{\lambda \vdash n} M_n(\lambda)\, n^{-k} p_k^*(\lambda; \theta)
\to \rho(p_k)$ as $n \to \infty$ when $\rho(p_1) = 1$. -/
lemma tendsto_expectation_shiftedPartPow {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ)
    (hp1 : ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 1) {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ lam : n.Partition,
        planchWeight hθ ρ n lam * (shiftedPartPow θ k lam / (n : ℝ) ^ k))
      Filter.atTop (nhds (ρ (DirectSum.of _ k (stablePsum ℝ hk)))) := by
  have hlim := tendsto_finsetSum (Finset.range (k + 1)) fun a ha ↦
    (factorial_div_sub_div_pow_tendsto a k (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))).mul_const
      (ρ (stableShiftCoeff hθ k a 1))
  rw [Finset.sum_eq_single k (fun _ _ hak ↦ by rw [ite_eq_right hak, zero_mul])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h), ite_eq_left rfl, one_mul,
    stableShiftCoeff_self hθ hk, mul_one] at hlim
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨k, fun n hkn ↦ ?_⟩)
  have h1 : ((stableCherednikOp hθ k) ^ 1) (p1DivFactSym n) =
      ∑ a ∈ Finset.range (k + 1), p1DivFactSym (n - a) * stableShiftCoeff hθ k a 1 := by
    simpa [pow_one] using stableCherednikOp_p1DivFactSym_mul hθ k n hkn 1
  have heq := congrArg (fun x ↦ ((n.factorial : ℝ) / (n : ℝ) ^ k) * ρ x) h1
  rw [stableCherednikOp_iter_p1DivFactSym hθ k n 1, map_sum, map_sum, Finset.mul_sum,
    Finset.mul_sum] at heq
  symm
  exact (Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, smul_eq_mul, planchWeight, pow_one]; ring).trans
    (heq.trans (Finset.sum_congr rfl fun _ _ ↦ by
      rw [map_mul, p1DivFactSym, map_smul, map_pow, hp1, one_pow, smul_eq_mul, mul_one]; ring))

/-- Second-moment limit $\sum_{\lambda \vdash n} M_n(\lambda)\, (n^{-k} p_k^*(\lambda; \theta))^2
\to \rho(p_k)^2$ as $n \to \infty$ when $\rho(p_1) = 1$. -/
lemma tendsto_expectation_shiftedPartPow_sq {θ : ℝ} (hθ : 0 < θ)
    (ρ : SymmetricFunction ℝ →ₐ[ℝ] ℝ)
    (hp1 : ρ (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)) = 1) {k : ℕ} (hk : k ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ ∑ lam : n.Partition,
        planchWeight hθ ρ n lam * (shiftedPartPow θ k lam / (n : ℝ) ^ k) ^ 2)
      Filter.atTop (nhds (ρ (DirectSum.of _ k (stablePsum ℝ hk)) ^ 2)) := by
  have hlim := tendsto_finsetSum (Finset.range (k + 1)) fun a ha ↦
    tendsto_finsetSum (Finset.range (k + 1)) fun b hb ↦
      (factorial_div_sub_div_pow_tendsto (a + b) (2 * k) (by
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)).mul_const
        (ρ (stableShiftCoeff hθ k b (stableShiftCoeff hθ k a 1)))
  rw [Finset.sum_eq_single k
    (fun a ha hak ↦ Finset.sum_eq_zero fun b hb ↦ by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb
      rw [ite_eq_right (by omega), zero_mul])
    (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h),
    Finset.sum_eq_single k
      (fun b hb hbk ↦ by have := Finset.mem_range.mp hb; rw [ite_eq_right (by omega), zero_mul])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h),
    ite_eq_left (by omega), one_mul, stableShiftCoeff_self hθ hk,
    stableShiftCoeff_self hθ hk, mul_one, map_mul, ← sq] at hlim
  refine hlim.congr' (Filter.eventually_atTop.mpr ⟨2 * k, fun n h2kn ↦ ?_⟩)
  have h2 : ((stableCherednikOp hθ k) ^ 2) (p1DivFactSym n) =
      ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
        p1DivFactSym (n - a - b) * stableShiftCoeff hθ k b (stableShiftCoeff hθ k a 1) := by
    rw [pow_two, mul_apply_eq_comp,
      show stableCherednikOp hθ k (p1DivFactSym n) =
        ∑ a ∈ Finset.range (k + 1), p1DivFactSym (n - a) * stableShiftCoeff hθ k a 1 by
          simpa using stableCherednikOp_p1DivFactSym_mul hθ k n (by omega) 1, map_sum]
    exact Finset.sum_congr rfl fun a ha ↦ stableCherednikOp_p1DivFactSym_mul hθ k (n - a)
      (by have := Finset.mem_range.mp ha; omega) _
  have heq := congrArg (fun x ↦ ((n.factorial : ℝ) / (n : ℝ) ^ (2 * k)) * ρ x) h2
  rw [stableCherednikOp_iter_p1DivFactSym hθ k n 2, map_sum, map_sum, Finset.mul_sum,
    Finset.mul_sum] at heq
  symm
  refine (Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, smul_eq_mul, planchWeight, div_pow, ← pow_mul, mul_comm k 2]; ring).trans
    (heq.trans (Finset.sum_congr rfl fun _ _ ↦ ?_))
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_mul, p1DivFactSym, map_smul, map_pow, hp1, one_pow, smul_eq_mul, mul_one, Nat.sub_sub]
    ring

end CherednikShiftCalculus

/-! ### 3. Frobenius Coordinates and Uniform Shifted-Power-Sum Approximation -/

section FrobeniusApproximation

private lemma rowLen_ofPartition_eq_zero_of_le {n : ℕ} (lam : n.Partition) {i : ℕ} (hi : n ≤ i) :
    (YoungDiagram.ofPartition lam).rowLen i = 0 := by
  rw [YoungDiagram.rowLen_ofPartition, List.getD_eq_default _ _ (by
    rw [Multiset.length_sort]; exact lam.card_parts_le.trans hi)]

private lemma exists_rowLen_le {n : ℕ} (lam : n.Partition) :
    ∃ i : ℕ, (YoungDiagram.ofPartition lam).rowLen i ≤ i :=
  ⟨n, by rw [rowLen_ofPartition_eq_zero_of_le lam le_rfl]; exact Nat.zero_le n⟩

private noncomputable def durfee {n : ℕ} (lam : n.Partition) : ℕ := by
  classical exact Nat.find (exists_rowLen_le lam)

private lemma durfee_spec {n : ℕ} (lam : n.Partition) :
    (YoungDiagram.ofPartition lam).rowLen (durfee lam) ≤ durfee lam := by
  classical exact Nat.find_spec (exists_rowLen_le lam)

private lemma lt_rowLen_of_lt_durfee {n : ℕ} (lam : n.Partition) {i : ℕ} (hi : i < durfee lam) :
    i < (YoungDiagram.ofPartition lam).rowLen i := by
  classical exact not_le.mp (Nat.find_min (exists_rowLen_le lam) hi)

private lemma durfee_le_rowLen_of_lt {n : ℕ} (lam : n.Partition) {i : ℕ} (hi : i < durfee lam) :
    durfee lam ≤ (YoungDiagram.ofPartition lam).rowLen i := by
  have h1 := lt_rowLen_of_lt_durfee lam (show durfee lam - 1 < durfee lam by omega)
  have h2 := (YoungDiagram.ofPartition lam).rowLen_anti i (durfee lam - 1) (by omega)
  omega

private lemma durfee_le_colLen_of_lt {n : ℕ} (lam : n.Partition) {j : ℕ} (hj : j < durfee lam) :
    durfee lam ≤ (YoungDiagram.ofPartition lam).colLen j := by
  have h1 := durfee_le_rowLen_of_lt lam (show durfee lam - 1 < durfee lam by omega)
  have h2 : (durfee lam - 1, j) ∈ YoungDiagram.ofPartition lam :=
    YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
  have := YoungDiagram.mem_iff_lt_colLen.mp h2; omega

private lemma rowLen_le_durfee_of_ge {n : ℕ} (lam : n.Partition) {i : ℕ} (hi : durfee lam ≤ i) :
    (YoungDiagram.ofPartition lam).rowLen i ≤ durfee lam :=
  ((YoungDiagram.ofPartition lam).rowLen_anti (durfee lam) i hi).trans (durfee_spec lam)

private lemma colLen_le_durfee_of_ge {n : ℕ} (lam : n.Partition) {j : ℕ} (hj : durfee lam ≤ j) :
    (YoungDiagram.ofPartition lam).colLen j ≤ durfee lam := by
  have hcol_d : (YoungDiagram.ofPartition lam).colLen (durfee lam) ≤ durfee lam := by
    by_contra hlt; push Not at hlt
    exact (not_lt.mpr (durfee_spec lam))
      (YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt))
  exact ((YoungDiagram.ofPartition lam).colLen_anti (durfee lam) j hj).trans hcol_d

private lemma durfee_sq_le {n : ℕ} (lam : n.Partition) : durfee lam * durfee lam ≤ n := by
  have hsub : Finset.range (durfee lam) ×ˢ Finset.range (durfee lam) ⊆
      (YoungDiagram.ofPartition lam).cells := by
    rintro ⟨i, j⟩ hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    exact YoungDiagram.mem_iff_lt_rowLen.mpr
      (lt_of_lt_of_le hij.2 (durfee_le_rowLen_of_lt lam hij.1))
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hcard.trans_eq (YoungDiagram.card_ofPartition lam)

private lemma durfee_le_n {n : ℕ} (lam : n.Partition) : durfee lam ≤ n := by
  have := durfee_sq_le lam; nlinarith

private lemma card_biUnion_row (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    (s.biUnion fun i ↦ (f i).image (fun j ↦ (i, j))).card = ∑ i ∈ s, (f i).card := by
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hij (Prod.mk.inj h).1.symm)]
  exact Finset.sum_congr rfl fun _ _ ↦
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)

private lemma card_biUnion_col (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    (s.biUnion fun j ↦ (f j).image (fun i ↦ (i, j))).card = ∑ j ∈ s, (f j).card := by
  rw [Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact hij (Prod.mk.inj h).2.symm)]
  exact Finset.sum_congr rfl fun _ _ ↦
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)

private lemma sum_rowLen_eq {n : ℕ} (lam : n.Partition) :
    ∑ i ∈ Finset.range n, (YoungDiagram.ofPartition lam).rowLen i = n := by
  let Y := YoungDiagram.ofPartition lam
  have hbi : Y.cells = (Finset.range n).biUnion fun i ↦
      (Finset.range (Y.rowLen i)).image (fun j ↦ (i, j)) := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    refine ⟨fun hmem ↦ ?_, fun ⟨_, _, _, hj', hp⟩ ↦ ?_⟩
    · have hj := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      have hi : i < n := by
        by_contra hge; have := rowLen_ofPartition_eq_zero_of_le lam (not_lt.mp hge)
        dsimp only [Y] at hj; omega
      exact ⟨i, hi, j, hj, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact YoungDiagram.mem_iff_lt_rowLen.mpr hj'
  have hcard : Y.cells.card = ∑ i ∈ Finset.range n, Y.rowLen i := by
    rw [hbi, card_biUnion_row]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_range _
  exact hcard.symm.trans (YoungDiagram.card_ofPartition lam)

private lemma sum_colLen_eq {n : ℕ} (lam : n.Partition) :
    ∑ j ∈ Finset.range n, (YoungDiagram.ofPartition lam).colLen j = n := by
  simpa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose] using
    sum_rowLen_eq lam.conjugate

private lemma durfee_pos {n : ℕ} (hn : 0 < n) (lam : n.Partition) : 0 < durfee lam := by
  by_contra h0
  have hr0 : (YoungDiagram.ofPartition lam).rowLen 0 = 0 := by
    have := durfee_spec lam; rw [show durfee lam = 0 by omega] at this; omega
  have hsum := sum_rowLen_eq lam
  rw [Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero
    (((YoungDiagram.ofPartition lam).rowLen_anti 0 i (Nat.zero_le i)).trans_eq hr0)] at hsum
  omega

private lemma rowLen_le_n {n : ℕ} (lam : n.Partition) (i : ℕ) :
    (YoungDiagram.ofPartition lam).rowLen i ≤ n := by
  by_cases hi : i < n
  · exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hi)).trans_eq
      (sum_rowLen_eq lam)
  · rw [rowLen_ofPartition_eq_zero_of_le lam (not_lt.mp hi)]; exact Nat.zero_le n

private lemma colLen_le_n {n : ℕ} (lam : n.Partition) (j : ℕ) :
    (YoungDiagram.ofPartition lam).colLen j ≤ n := by
  simpa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose] using
    rowLen_le_n lam.conjugate j

private lemma sum_frobenius_hooks_eq {n : ℕ} (lam : n.Partition) :
    ∑ i ∈ Finset.range (durfee lam),
        (((YoungDiagram.ofPartition lam).rowLen i - i) +
          ((YoungDiagram.ofPartition lam).colLen i - i - 1)) = n := by
  let Y := YoungDiagram.ofPartition lam
  let d := durfee lam
  let A := Y.cells.filter fun p : ℕ × ℕ ↦ p.1 ≤ p.2
  let B := Y.cells.filter fun p : ℕ × ℕ ↦ p.2 < p.1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun p hA hB ↦ by
    have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp hB).2; omega
  have hunion : A ∪ B = Y.cells := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, A, B]
    exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦
      (le_or_gt p.1 p.2).imp (fun hle ↦ ⟨h, hle⟩) (fun hlt ↦ ⟨h, hlt⟩)⟩
  have hA : A.card = ∑ i ∈ Finset.range d, (Y.rowLen i - i) := by
    have hbi : A = (Finset.range d).biUnion fun i ↦
        (Finset.Ico i (Y.rowLen i)).image (fun j ↦ (i, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, Finset.mem_Ico, A]
      refine ⟨fun ⟨hm, hij⟩ ↦ ?_, fun ⟨_, _, _, ⟨hij', hj'⟩, hp⟩ ↦ ?_⟩
      · have hj := YoungDiagram.mem_iff_lt_rowLen.mp hm
        have hid : i < d := by
          by_contra hge
          have := rowLen_le_durfee_of_ge lam (not_lt.mp hge)
          dsimp [Y, d] at *; omega
        exact ⟨i, hid, j, ⟨hij, hj⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj', hij'⟩
    rw [hbi, card_biUnion_row]; exact Finset.sum_congr rfl fun _ _ ↦ Nat.card_Ico _ _
  have hB : B.card = ∑ j ∈ Finset.range d, (Y.colLen j - j - 1) := by
    have hbi : B = (Finset.range d).biUnion fun j ↦
        (Finset.Ico (j + 1) (Y.colLen j)).image (fun i ↦ (i, j)) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_image, Finset.mem_Ico, B]
      refine ⟨fun ⟨hm, hji⟩ ↦ ?_, fun ⟨_, _, _, ⟨hji', hi'⟩, hp⟩ ↦ ?_⟩
      · have hi := YoungDiagram.mem_iff_lt_colLen.mp hm
        have hjd : j < d := by
          by_contra hge
          have := colLen_le_durfee_of_ge lam (not_lt.mp hge)
          dsimp [Y, d] at *; omega
        exact ⟨j, hjd, i, ⟨by omega, hi⟩, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hi', by omega⟩
    rw [hbi, card_biUnion_col]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.card_Ico, Nat.sub_sub]
  rw [Finset.sum_add_distrib, ← hA, ← hB, ← Finset.card_union_of_disjoint hdisj, hunion]
  exact YoungDiagram.card_ofPartition lam

/-- Normalized Frobenius Thoma point $\omega(\lambda) = (\alpha(\lambda), \beta(\lambda), 1) \in
\Omega$ associated with a nonempty partition $\lambda \vdash n$ ($n > 0$). -/
noncomputable def frobThoma {n : ℕ} (hn : 0 < n) (lam : n.Partition) : ThomaCone where
  alpha i :=
    if i < durfee lam then
      (((YoungDiagram.ofPartition lam).rowLen i - i : ℕ) : ℝ) / (n : ℝ)
    else 0
  beta j :=
    if j < durfee lam then
      (((YoungDiagram.ofPartition lam).colLen j - j - 1 : ℕ) : ℝ) / (n : ℝ)
    else 0
  alpha_nonneg _ := by split_ifs <;> positivity
  beta_nonneg _ := by split_ifs <;> positivity
  alpha_antitone i j hij := by
    dsimp only; split_ifs with hi hj hj
    · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n)
      have := (YoungDiagram.ofPartition lam).rowLen_anti i j hij; omega
    · omega
    · positivity
    · exact le_rfl
  beta_antitone i j hij := by
    dsimp only; split_ifs with hi hj hj
    · refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg n)
      have := (YoungDiagram.ofPartition lam).colLen_anti i j hij; omega
    · omega
    · positivity
    · exact le_rfl
  delta := 1
  delta_nonneg := zero_le_one
  summable_alpha := summable_of_ne_finset_zero (s := Finset.range (durfee lam)) fun _ hi ↦
    ite_eq_right (by simpa [Finset.mem_range] using hi)
  summable_beta := summable_of_ne_finset_zero (s := Finset.range (durfee lam)) fun _ hi ↦
    ite_eq_right (by simpa [Finset.mem_range] using hi)
  tsum_add_le_delta := by
    rw [tsum_eq_sum (s := Finset.range (durfee lam)) fun i hi ↦ by
      have hge : ¬ i < durfee lam := by simpa [Finset.mem_range] using hi
      simp [hge]]
    have hsum : ∑ i ∈ Finset.range (durfee lam),
        ((if i < durfee lam then
            (((YoungDiagram.ofPartition lam).rowLen i - i : ℕ) : ℝ) / (n : ℝ) else 0) +
          (if i < durfee lam then
            (((YoungDiagram.ofPartition lam).colLen i - i - 1 : ℕ) : ℝ) / (n : ℝ) else 0)) =
        (((∑ i ∈ Finset.range (durfee lam),
          (((YoungDiagram.ofPartition lam).rowLen i - i) +
            ((YoungDiagram.ofPartition lam).colLen i - i - 1))) : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun _ hi ↦ by
        rw [ite_eq_left (Finset.mem_range.mp hi), ite_eq_left (Finset.mem_range.mp hi),
          Nat.cast_add, add_div]
    rw [hsum, sum_frobenius_hooks_eq lam, div_self (Nat.cast_ne_zero.mpr hn.ne')]

private lemma frobThoma_delta_aux {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    (frobThoma hn lam).delta = 1 := rfl

/-- The Frobenius Thoma point `frobThoma hn lam` has weight `delta = 1`. -/
@[simp] lemma frobThoma_delta {n : ℕ} (hn : 0 < n) (lam : n.Partition) :
    (frobThoma hn lam).delta = 1 :=
  frobThoma_delta_aux hn lam

private lemma thomaSpec_frobThoma_of_two_le (θ : ℝ) {n : ℕ} (hn : 0 < n) (lam : n.Partition)
    {k : ℕ} (hk : 2 ≤ k) :
    thomaSpec θ (frobThoma hn lam) (DirectSum.of _ k (stablePsum ℝ (by omega))) =
      ((∑ i ∈ Finset.range (durfee lam),
          (((YoungDiagram.ofPartition lam).rowLen i - i : ℕ) : ℝ) ^ k) +
        (-θ) ^ (k - 1) * ∑ j ∈ Finset.range (durfee lam),
          (((YoungDiagram.ofPartition lam).colLen j - j - 1 : ℕ) : ℝ) ^ k) / (n : ℝ) ^ k := by
  rw [thomaSpec_of_stablePsum_of_two_le θ (frobThoma hn lam) hk,
    tsum_eq_sum (s := Finset.range (durfee lam)) fun i hi ↦ by
      have hge : ¬ i < durfee lam := by simpa [Finset.mem_range] using hi
      dsimp [frobThoma]; rw [ite_eq_right hge, ite_eq_right hge, zero_pow (by omega),
        mul_zero, add_zero]]
  have hrew : ∑ i ∈ Finset.range (durfee lam),
      ((frobThoma hn lam).alpha i ^ k + (-θ) ^ (k - 1) * (frobThoma hn lam).beta i ^ k) =
      ∑ i ∈ Finset.range (durfee lam),
        ((((YoungDiagram.ofPartition lam).rowLen i - i : ℕ) : ℝ) / (n : ℝ)) ^ k +
      (-θ) ^ (k - 1) * ∑ j ∈ Finset.range (durfee lam),
        ((((YoungDiagram.ofPartition lam).colLen j - j - 1 : ℕ) : ℝ) / (n : ℝ)) ^ k := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    refine congrArg₂ (· + (-θ) ^ (k - 1) * ·) ?_ ?_ <;>
      refine Finset.sum_congr rfl fun i hi ↦ ?_
    · dsimp [frobThoma]; rw [ite_eq_left (Finset.mem_range.mp hi)]
    · dsimp [frobThoma]; rw [ite_eq_left (Finset.mem_range.mp hi)]
  rw [hrew]
  simp_rw [div_pow, ← Finset.sum_div]; ring

private lemma abs_pow_sub_pow_le {u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) (k : ℕ) :
    |u ^ k - v ^ k| ≤ (k : ℝ) * |u - v| * M ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hM : 0 ≤ M := le_trans (abs_nonneg u) hu
    rw [← geom_sum₂_mul u v (k + 1), abs_mul, Nat.add_sub_cancel]
    have hsum : |∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k - j)| ≤
        ((k + 1 : ℕ) : ℝ) * M ^ k := by
      calc |∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k - j)|
          ≤ ∑ j ∈ Finset.range (k + 1), |u ^ j * v ^ (k - j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (k + 1), M ^ k := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [abs_mul, abs_pow, abs_pow, show M ^ k = M ^ j * M ^ (k - j) by
              rw [← pow_add, Nat.add_sub_cancel' hjk]]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu j)
              (pow_le_pow_left₀ (abs_nonneg _) hv (k - j))
              (pow_nonneg (abs_nonneg _) _) (pow_nonneg hM _)
        _ = ((k + 1 : ℕ) : ℝ) * M ^ k := by simp
    calc |∑ j ∈ Finset.range (k + 1), u ^ j * v ^ (k - j)| * |u - v|
        ≤ (((k + 1 : ℕ) : ℝ) * M ^ k) * |u - v| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * |u - v| * M ^ k := by ring

private lemma abs_add_pow_sub_linear_tight_le {x y D M : ℝ} (hx : 0 ≤ x) (hxD : x ≤ D)
    (hDM : D ≤ M) (hyM : |y| ≤ M) {k : ℕ} (hk : 2 ≤ k) :
    |(x + y) ^ k - y ^ k - (k : ℝ) * y ^ (k - 1) * x| ≤ (2 : ℝ) ^ k * x * D * M ^ (k - 2) := by
  have hD : 0 ≤ D := le_trans hx hxD
  have hM : 0 ≤ M := le_trans hD hDM
  have h1 : (x + y) ^ k - y ^ k - (k : ℝ) * y ^ (k - 1) * x =
      ∑ s ∈ Finset.Ico 2 (k + 1), x ^ s * y ^ (k - s) * (k.choose s : ℝ) := by
    rw [add_pow, show Finset.range (k + 1) = insert 0 (insert 1 (Finset.Ico 2 (k + 1))) by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]; ring
  rw [h1]
  have hterm : ∀ s ∈ Finset.Ico 2 (k + 1),
      |x ^ s * y ^ (k - s) * (k.choose s : ℝ)| ≤ (k.choose s : ℝ) * x * D * M ^ (k - 2) := by
    intro s hs
    have hs2 := (Finset.mem_Ico.mp hs).1
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hx, Nat.abs_cast]
    have hx_split : x ^ s ≤ x * D * M ^ (s - 2) := by
      rw [show x ^ s = x * x * x ^ (s - 2) by
        rw [← pow_two, ← pow_add, show 2 + (s - 2) = s by omega]]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hxD hx)
        (pow_le_pow_left₀ hx (le_trans hxD hDM) _) (pow_nonneg hx _) (mul_nonneg hx hD)
    have hy_le : |y| ^ (k - s) ≤ M ^ (k - s) := pow_le_pow_left₀ (abs_nonneg _) hyM _
    calc x ^ s * |y| ^ (k - s) * (k.choose s : ℝ)
        ≤ (x * D * M ^ (s - 2)) * M ^ (k - s) * (k.choose s : ℝ) := by gcongr
      _ = (k.choose s : ℝ) * x * D * (M ^ (s - 2) * M ^ (k - s)) := by ring
      _ = (k.choose s : ℝ) * x * D * M ^ (k - 2) := by
          rw [← pow_add, show s - 2 + (k - s) = k - 2 by omega]
  have hchoose : ∑ s ∈ Finset.Ico 2 (k + 1), (k.choose s : ℝ) ≤ (2 : ℝ) ^ k := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)
      (fun _ _ _ ↦ Nat.cast_nonneg _)).trans_eq ?_
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  calc |∑ s ∈ Finset.Ico 2 (k + 1), x ^ s * y ^ (k - s) * (k.choose s : ℝ)|
      ≤ ∑ s ∈ Finset.Ico 2 (k + 1), (k.choose s : ℝ) * x * D * M ^ (k - 2) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = (∑ s ∈ Finset.Ico 2 (k + 1), (k.choose s : ℝ)) * x * D * M ^ (k - 2) := by
        simp_rw [← Finset.sum_mul]
    _ ≤ (2 : ℝ) ^ k * x * D * M ^ (k - 2) := by gcongr

private lemma pow_pred_le_mul_pow_sub_two {x n : ℝ} (hx : 0 ≤ x) (hxn : x ≤ n) {k : ℕ}
    (hk : 2 ≤ k) : x ^ (k - 1) ≤ x * n ^ (k - 2) := by
  rw [show x ^ (k - 1) = x * x ^ (k - 2) by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxn _) hx

private lemma durfee_pow_le_n_pow_pred {n : ℕ} (lam : n.Partition) {k : ℕ} (hk : 2 ≤ k) :
    ((durfee lam : ℝ)) ^ k ≤ (n : ℝ) ^ (k - 1) := by
  have hd2 : (durfee lam : ℝ) ^ 2 ≤ (n : ℝ) := by rw [sq]; exact_mod_cast durfee_sq_le lam
  rw [show (durfee lam : ℝ) ^ k = (durfee lam : ℝ) ^ 2 * (durfee lam : ℝ) ^ (k - 2) by
    rw [← pow_add, show 2 + (k - 2) = k by omega],
    show (n : ℝ) ^ (k - 1) = (n : ℝ) * (n : ℝ) ^ (k - 2) by
      rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]]
  exact mul_le_mul hd2 (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (durfee_le_n lam)) _) (by positivity) (Nat.cast_nonneg _)

private lemma sum_subset_rowLen_le {n : ℕ} (lam : n.Partition) {s : Finset ℕ}
    (hs : s ⊆ Finset.range n) :
    ∑ i ∈ s, ((YoungDiagram.ofPartition lam).rowLen i : ℝ) ≤ (n : ℝ) := by
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr ((Finset.sum_le_sum_of_subset_of_nonneg hs
    fun _ _ _ ↦ Nat.zero_le _).trans_eq (sum_rowLen_eq lam))

private lemma shiftedPartPow_head_error {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition)
    {k : ℕ} (hk : 2 ≤ k) :
    let Y := YoungDiagram.ofPartition lam
    let d := durfee lam
    |∑ i ∈ Finset.range d,
        ((((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) -
          ((Y.rowLen i - i : ℕ) : ℝ) ^ k)| ≤
      ((k : ℝ) * (1 + θ) ^ k + θ ^ k) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
  intro Y d
  have hterm : ∀ i ∈ Finset.range d,
      |(((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) -
        ((Y.rowLen i - i : ℕ) : ℝ) ^ k| ≤
      (k : ℝ) * (1 + θ) ^ k * (d : ℝ) * (Y.rowLen i : ℝ) * (n : ℝ) ^ (k - 2) +
        θ ^ k * (d : ℝ) ^ k := fun i hi ↦ by
    have hid : i < d := Finset.mem_range.mp hi
    have hir : i < Y.rowLen i := lt_rowLen_of_lt_durfee lam hid
    have hr_le : (Y.rowLen i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (rowLen_le_n lam i)
    rw [show (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) -
        ((Y.rowLen i - i : ℕ) : ℝ) ^ k =
        (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - ((Y.rowLen i : ℝ) - (i : ℝ)) ^ k) -
          (-(θ * (i : ℝ))) ^ k by rw [Nat.cast_sub hir.le]; ring]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · have hi_le_r : (i : ℝ) ≤ (Y.rowLen i : ℝ) := Nat.cast_le.mpr hir.le
      have hu : |(Y.rowLen i : ℝ) - θ * (i : ℝ)| ≤ (1 + θ) * (Y.rowLen i : ℝ) := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (mul_nonneg hθ.le (Nat.cast_nonneg _))]
        nlinarith
      have hv : |(Y.rowLen i : ℝ) - (i : ℝ)| ≤ (1 + θ) * (Y.rowLen i : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hi_le_r)]
        nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) (Y.rowLen i)]
      have hdiff :
          |((Y.rowLen i : ℝ) - θ * (i : ℝ)) - ((Y.rowLen i : ℝ) - (i : ℝ))| ≤
            (1 + θ) * (d : ℝ) := by
        rw [show ((Y.rowLen i : ℝ) - θ * (i : ℝ)) - ((Y.rowLen i : ℝ) - (i : ℝ)) =
            (1 - θ) * (i : ℝ) by ring, abs_mul,
          abs_of_nonneg (a := (i : ℝ)) (Nat.cast_nonneg i)]
        exact mul_le_mul ((abs_sub (1 : ℝ) θ).trans (by rw [abs_one, abs_of_pos hθ]))
          (Nat.cast_le.mpr hid.le) (Nat.cast_nonneg i) (by linarith)
      have hr_pow := pow_pred_le_mul_pow_sub_two (Nat.cast_nonneg (Y.rowLen i)) hr_le hk
      calc |((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - ((Y.rowLen i : ℝ) - (i : ℝ)) ^ k|
          ≤ (k : ℝ) *
              |((Y.rowLen i : ℝ) - θ * (i : ℝ)) - ((Y.rowLen i : ℝ) - (i : ℝ))| *
              ((1 + θ) * (Y.rowLen i : ℝ)) ^ (k - 1) := abs_pow_sub_pow_le hu hv k
        _ ≤ (k : ℝ) * ((1 + θ) * (d : ℝ)) *
              ((1 + θ) ^ (k - 1) * ((Y.rowLen i : ℝ) * (n : ℝ) ^ (k - 2))) := by
            rw [mul_pow]; gcongr
        _ = (k : ℝ) * ((1 + θ) * (1 + θ) ^ (k - 1)) * (d : ℝ) * (Y.rowLen i : ℝ) *
              (n : ℝ) ^ (k - 2) := by ring
        _ = (k : ℝ) * (1 + θ) ^ k * (d : ℝ) * (Y.rowLen i : ℝ) * (n : ℝ) ^ (k - 2) := by
            rw [← pow_succ', show k - 1 + 1 = k by omega]
    · rw [abs_pow, abs_neg, abs_mul, abs_of_pos hθ,
        abs_of_nonneg (a := (i : ℝ)) (Nat.cast_nonneg i), mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr hid.le) k) (pow_nonneg hθ.le k)
  have hsum_r := sum_subset_rowLen_le lam (Finset.range_mono (durfee_le_n lam))
  have hdk := durfee_pow_le_n_pow_pred lam hk
  have hnp : (n : ℝ) * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  calc |∑ i ∈ Finset.range d, _|
      ≤ ∑ i ∈ Finset.range d, ((k : ℝ) * (1 + θ) ^ k * (d : ℝ) * (Y.rowLen i : ℝ) *
          (n : ℝ) ^ (k - 2) + θ ^ k * (d : ℝ) ^ k) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = (k : ℝ) * (1 + θ) ^ k * (d : ℝ) * (∑ i ∈ Finset.range d, (Y.rowLen i : ℝ)) *
          (n : ℝ) ^ (k - 2) + θ ^ k * (d : ℝ) * (d : ℝ) ^ k := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (k : ℝ) * (1 + θ) ^ k * (d : ℝ) * (n : ℝ) * (n : ℝ) ^ (k - 2) +
          θ ^ k * (d : ℝ) * (n : ℝ) ^ (k - 1) := by gcongr
    _ = ((k : ℝ) * (1 + θ) ^ k + θ ^ k) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
        linear_combination (k : ℝ) * (1 + θ) ^ k * (d : ℝ) * hnp

private lemma tail_linear_sum_eq_col_sum {n : ℕ} (lam : n.Partition) (f : ℕ → ℝ) :
    let Y := YoungDiagram.ofPartition lam
    let d := durfee lam
    ∑ i ∈ Finset.Ico d n, f i * (Y.rowLen i : ℝ) =
      ∑ j ∈ Finset.range d, ∑ i ∈ Finset.Ico d (Y.colLen j), f i := by
  intro Y d
  have hrow : ∀ i ∈ Finset.Ico d n,
      (Y.rowLen i : ℝ) = ∑ j ∈ Finset.range d, if i < Y.colLen j then (1 : ℝ) else 0 := by
    intro i hi
    have hle : Y.rowLen i ≤ d := rowLen_le_durfee_of_ge lam (Finset.mem_Ico.mp hi).1
    have hfilt :
        (Finset.range d).filter (fun j ↦ i < Y.colLen j) = Finset.range (Y.rowLen i) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun ⟨_, hj⟩ ↦
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hj),
        fun hj ↦ ⟨lt_of_lt_of_le hj hle,
          YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)⟩⟩
    rw [Finset.sum_boole, hfilt, Finset.card_range]
  calc ∑ i ∈ Finset.Ico d n, f i * (Y.rowLen i : ℝ)
      = ∑ i ∈ Finset.Ico d n, ∑ j ∈ Finset.range d, if i < Y.colLen j then f i else 0 :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hrow i hi, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ j ∈ Finset.range d, ∑ i ∈ Finset.Ico d n, if i < Y.colLen j then f i else 0 :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range d, ∑ i ∈ Finset.Ico d (Y.colLen j), f i :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext i; simp only [Finset.mem_filter, Finset.mem_Ico]
          have : Y.colLen j ≤ n := colLen_le_n lam j
          omega

private lemma col_pow_approx {n : ℕ} (hn : 0 < n) (lam : n.Partition) {k : ℕ} (hk : 2 ≤ k)
    {j : ℕ} (hjd : j < durfee lam) :
    let Y := YoungDiagram.ofPartition lam
    let d := durfee lam
    |(∑ i ∈ Finset.Ico d (Y.colLen j), (k : ℝ) * (i : ℝ) ^ (k - 1)) -
        ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k| ≤
      (2 : ℝ) ^ k * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2) + (d : ℝ) ^ k +
        (k : ℝ) * (d : ℝ) * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2) := by
  intro Y d
  have hd_le_col : d ≤ Y.colLen j := durfee_le_colLen_of_lt lam hjd
  have hcol_le : Y.colLen j ≤ n := colLen_le_n lam j
  have htele := Finset.sum_Ico_sub (fun i ↦ (i : ℝ) ^ k) hd_le_col
  have hdiff1 : |(∑ i ∈ Finset.Ico d (Y.colLen j), (k : ℝ) * (i : ℝ) ^ (k - 1)) -
      ((Y.colLen j : ℝ) ^ k - (d : ℝ) ^ k)| ≤
      (2 : ℝ) ^ k * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2) := by
    rw [← htele, ← Finset.sum_sub_distrib, ← abs_neg, ← Finset.sum_neg_distrib]
    calc |∑ i ∈ Finset.Ico d (Y.colLen j), _|
        ≤ ∑ i ∈ Finset.Ico d (Y.colLen j),
            |((1 : ℝ) + (i : ℝ)) ^ k - (i : ℝ) ^ k - (k : ℝ) * (i : ℝ) ^ (k - 1) * 1| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ by
            congr 1; push_cast; ring))
      _ ≤ ∑ _i ∈ Finset.Ico d (Y.colLen j), (2 : ℝ) ^ k * 1 * 1 * (n : ℝ) ^ (k - 2) :=
          Finset.sum_le_sum fun i hi ↦ abs_add_pow_sub_linear_tight_le zero_le_one le_rfl
            (Nat.one_le_cast.mpr hn)
            (by rw [abs_of_nonneg (Nat.cast_nonneg i)]
                exact Nat.cast_le.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hcol_le).le) hk
      _ = ((Y.colLen j - d : ℕ) : ℝ) * ((2 : ℝ) ^ k * (n : ℝ) ^ (k - 2)) := by simp [Nat.card_Ico]
      _ ≤ (Y.colLen j : ℝ) * ((2 : ℝ) ^ k * (n : ℝ) ^ (k - 2)) := by
          gcongr; exact Nat.cast_le.mpr (Nat.sub_le _ _)
      _ = (2 : ℝ) ^ k * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2) := by ring
  have hdiff2 : |(Y.colLen j : ℝ) ^ k - ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k| ≤
      (k : ℝ) * (d : ℝ) * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2) := by
    have hj1 : j + 1 ≤ Y.colLen j := by omega
    rw [show ((Y.colLen j - j - 1 : ℕ) : ℝ) = (Y.colLen j : ℝ) - ((j + 1 : ℕ) : ℝ) by
      rw [Nat.sub_sub, Nat.cast_sub hj1]]
    have hu : |(Y.colLen j : ℝ)| ≤ (Y.colLen j : ℝ) := (abs_of_nonneg (Nat.cast_nonneg _)).le
    have hv : |(Y.colLen j : ℝ) - ((j + 1 : ℕ) : ℝ)| ≤ (Y.colLen j : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj1))]
      linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
    have hc_pow := pow_pred_le_mul_pow_sub_two (Nat.cast_nonneg (Y.colLen j))
      (Nat.cast_le.mpr hcol_le) hk
    calc |(Y.colLen j : ℝ) ^ k - ((Y.colLen j : ℝ) - ((j + 1 : ℕ) : ℝ)) ^ k|
        ≤ (k : ℝ) * |(Y.colLen j : ℝ) - ((Y.colLen j : ℝ) - ((j + 1 : ℕ) : ℝ))| *
            (Y.colLen j : ℝ) ^ (k - 1) := abs_pow_sub_pow_le hu hv k
      _ = (k : ℝ) * ((j + 1 : ℕ) : ℝ) * (Y.colLen j : ℝ) ^ (k - 1) := by
          rw [sub_sub_cancel, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (k : ℝ) * (d : ℝ) * ((Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2)) := by
          gcongr; exact Nat.cast_le.mpr (Nat.succ_le_of_lt hjd)
      _ = (k : ℝ) * (d : ℝ) * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2) := by ring
  have htri := (abs_sub
    (((∑ i ∈ Finset.Ico d (Y.colLen j), (k : ℝ) * (i : ℝ) ^ (k - 1)) -
        ((Y.colLen j : ℝ) ^ k - (d : ℝ) ^ k)) +
      ((Y.colLen j : ℝ) ^ k - ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k))
    ((d : ℝ) ^ k)).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_of_nonneg (a := (d : ℝ) ^ k) (pow_nonneg (Nat.cast_nonneg d) k)] at htri
  rw [show (∑ i ∈ Finset.Ico d (Y.colLen j), (k : ℝ) * (i : ℝ) ^ (k - 1)) -
      ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k =
      ((∑ i ∈ Finset.Ico d (Y.colLen j), (k : ℝ) * (i : ℝ) ^ (k - 1)) -
        ((Y.colLen j : ℝ) ^ k - (d : ℝ) ^ k)) +
      ((Y.colLen j : ℝ) ^ k - ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k) - (d : ℝ) ^ k by ring]
  linarith

private lemma shiftedPartPow_tail_error {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (hn : 0 < n)
    (lam : n.Partition) {k : ℕ} (hk : 2 ≤ k) :
    let Y := YoungDiagram.ofPartition lam
    let d := durfee lam
    let Mθ := max 1 θ
    |∑ i ∈ Finset.Ico d n,
        (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) -
      (-θ) ^ (k - 1) * ∑ j ∈ Finset.range d, ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k| ≤
      ((2 : ℝ) ^ k * Mθ ^ (k - 2) + θ ^ (k - 1) * ((2 : ℝ) ^ k + 1 + (k : ℝ))) *
        (d : ℝ) * (n : ℝ) ^ (k - 1) := by
  intro Y d Mθ
  have hM1 : 1 ≤ Mθ := le_max_left 1 θ; have hMθ : θ ≤ Mθ := le_max_right 1 θ
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (durfee_pos hn lam)
  have hd_le_n : (d : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (durfee_le_n lam)
  have hdk := durfee_pow_le_n_pow_pred lam hk
  have hnp : (n : ℝ) * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  let linSum : ℝ := ∑ i ∈ Finset.Ico d n, (k : ℝ) * (-(θ * (i : ℝ))) ^ (k - 1) * (Y.rowLen i : ℝ)
  have hstep1 : |∑ i ∈ Finset.Ico d n,
        (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) - linSum| ≤
      (2 : ℝ) ^ k * Mθ ^ (k - 2) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
    rw [show (∑ i ∈ Finset.Ico d n,
            (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k)) - linSum =
          ∑ i ∈ Finset.Ico d n,
            (((Y.rowLen i : ℝ) + (-(θ * (i : ℝ)))) ^ k - (-(θ * (i : ℝ))) ^ k -
              (k : ℝ) * (-(θ * (i : ℝ))) ^ (k - 1) * (Y.rowLen i : ℝ)) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hsum_r := sum_subset_rowLen_le lam (s := Finset.Ico d n)
      (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
    calc |∑ i ∈ Finset.Ico d n, _|
        ≤ ∑ i ∈ Finset.Ico d n,
            (2 : ℝ) ^ k * (Y.rowLen i : ℝ) * (d : ℝ) * (Mθ * (n : ℝ)) ^ (k - 2) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ by
            refine abs_add_pow_sub_linear_tight_le (Nat.cast_nonneg _)
              (Nat.cast_le.mpr (rowLen_le_durfee_of_ge lam (Finset.mem_Ico.mp hi).1)) ?_ ?_ hk
            · calc (d : ℝ) ≤ 1 * (n : ℝ) := by linarith
                _ ≤ Mθ * (n : ℝ) := mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg _)
            · rw [abs_neg, abs_mul, abs_of_pos hθ,
                abs_of_nonneg (a := (i : ℝ)) (Nat.cast_nonneg _)]
              exact mul_le_mul hMθ (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).2.le)
                (Nat.cast_nonneg _) (by positivity))
      _ = (2 : ℝ) ^ k * (∑ i ∈ Finset.Ico d n, (Y.rowLen i : ℝ)) * (d : ℝ) *
            (Mθ ^ (k - 2) * (n : ℝ) ^ (k - 2)) := by
          rw [mul_pow]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ k * (n : ℝ) * (d : ℝ) * (Mθ ^ (k - 2) * (n : ℝ) ^ (k - 2)) := by gcongr
      _ = (2 : ℝ) ^ k * Mθ ^ (k - 2) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
          linear_combination (2 : ℝ) ^ k * Mθ ^ (k - 2) * (d : ℝ) * hnp
  have hlin_eq : linSum = (-θ) ^ (k - 1) * ∑ j ∈ Finset.range d,
      ∑ i ∈ Finset.Ico d (Y.colLen j), (k : ℝ) * (i : ℝ) ^ (k - 1) := by
    rw [show linSum = (-θ) ^ (k - 1) * ∑ i ∈ Finset.Ico d n,
        ((k : ℝ) * (i : ℝ) ^ (k - 1)) * (Y.rowLen i : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [show -(θ * (i : ℝ)) = (-θ) * (i : ℝ) by ring, mul_pow]; ring,
      tail_linear_sum_eq_col_sum lam]
  have hsum_col : ∑ j ∈ Finset.range d, (Y.colLen j : ℝ) ≤ (n : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (durfee_le_n lam)) fun _ _ _ ↦ Nat.zero_le _).trans_eq (sum_colLen_eq lam))
  have hstep2 : |linSum - (-θ) ^ (k - 1) * ∑ j ∈ Finset.range d,
        ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k| ≤
      θ ^ (k - 1) * ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
    rw [hlin_eq, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_of_pos hθ, ← Finset.sum_sub_distrib]
    have hsb : ∑ j ∈ Finset.range d,
        ((2 : ℝ) ^ k * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2) +
          (d : ℝ) ^ k + (k : ℝ) * (d : ℝ) * (Y.colLen j : ℝ) * (n : ℝ) ^ (k - 2)) ≤
        ((2 : ℝ) ^ k + 1 + (k : ℝ)) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      have h1 :
          (2 : ℝ) ^ k * (∑ j ∈ Finset.range d, (Y.colLen j : ℝ)) * (n : ℝ) ^ (k - 2) ≤
            (2 : ℝ) ^ k * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
        calc _ ≤ (2 : ℝ) ^ k * (n : ℝ) * (n : ℝ) ^ (k - 2) := by gcongr
          _ = (2 : ℝ) ^ k * 1 * (n : ℝ) ^ (k - 1) := by linear_combination (2 : ℝ) ^ k * hnp
          _ ≤ (2 : ℝ) ^ k * (d : ℝ) * (n : ℝ) ^ (k - 1) := by gcongr
      have h2 : (d : ℝ) * (d : ℝ) ^ k ≤ (d : ℝ) * (n : ℝ) ^ (k - 1) := by gcongr
      have h3 :
          (k : ℝ) * (d : ℝ) * (∑ j ∈ Finset.range d, (Y.colLen j : ℝ)) * (n : ℝ) ^ (k - 2) ≤
            (k : ℝ) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
        calc _ ≤ (k : ℝ) * (d : ℝ) * (n : ℝ) * (n : ℝ) ^ (k - 2) := by gcongr
          _ = (k : ℝ) * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
              linear_combination (k : ℝ) * (d : ℝ) * hnp
      linarith
    calc θ ^ (k - 1) * |∑ j ∈ Finset.range d, _|
        ≤ θ ^ (k - 1) * (((2 : ℝ) ^ k + 1 + (k : ℝ)) * (d : ℝ) * (n : ℝ) ^ (k - 1)) :=
          mul_le_mul_of_nonneg_left (((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ hj ↦ col_pow_approx hn lam hk (Finset.mem_range.mp hj))).trans
            hsb) (pow_nonneg hθ.le _)
      _ = _ := by ring
  have htri := abs_add_le
    (∑ i ∈ Finset.Ico d n,
      (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) - linSum)
    (linSum - (-θ) ^ (k - 1) * ∑ j ∈ Finset.range d,
      ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k)
  rw [sub_add_sub_cancel] at htri; linarith

/-- Uniform $O_{k,\theta}(n^{-1/2})$ approximation of $n^{-k} p_k^*(\lambda; \theta)$ by
$p_k(\rho_{\omega(\lambda)})$ over all $n \ge 1$ and $\lambda \vdash n$, for $k \ge 2$. -/
lemma uniform_frobenius_approx {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0 < n) (lam : n.Partition),
      |shiftedPartPow θ k lam / (n : ℝ) ^ k -
        thomaSpec θ (frobThoma hn lam) (DirectSum.of _ k (stablePsum ℝ (by omega)))| ≤
      C / Real.sqrt (n : ℝ) := by
  let Mθ := max 1 θ
  let C : ℝ := ((k : ℝ) * (1 + θ) ^ k + θ ^ k) +
    ((2 : ℝ) ^ k * Mθ ^ (k - 2) + θ ^ (k - 1) * ((2 : ℝ) ^ k + 1 + (k : ℝ)))
  refine ⟨C, by positivity, fun {n} hn lam ↦ ?_⟩
  let Y := YoungDiagram.ofPartition lam; let d := durfee lam
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsplit : shiftedPartPow θ k lam =
      (∑ i ∈ Finset.range d,
        (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k)) +
      (∑ i ∈ Finset.Ico d n,
        (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k)) := by
    rw [shiftedPartPow, ← Finset.sum_range_add_sum_Ico _ (durfee_le_n lam)]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ ↦ by simp only [Y, YoungDiagram.rowLen_ofPartition])
      (Finset.sum_congr rfl fun _ _ ↦ by simp only [Y, YoungDiagram.rowLen_ofPartition])
  rw [thomaSpec_frobThoma_of_two_le θ hn lam hk, ← sub_div, abs_div, abs_of_pos (pow_pos hn_pos k)]
  have hnum : |shiftedPartPow θ k lam - ((∑ i ∈ Finset.range d, ((Y.rowLen i - i : ℕ) : ℝ) ^ k) +
        (-θ) ^ (k - 1) * ∑ j ∈ Finset.range d, ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k)| ≤
      C * (d : ℝ) * (n : ℝ) ^ (k - 1) := by
    rw [show shiftedPartPow θ k lam - ((∑ i ∈ Finset.range d, ((Y.rowLen i - i : ℕ) : ℝ) ^ k) +
          (-θ) ^ (k - 1) * ∑ j ∈ Finset.range d, ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k) =
        (∑ i ∈ Finset.range d,
          ((((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) -
            ((Y.rowLen i - i : ℕ) : ℝ) ^ k)) +
        (∑ i ∈ Finset.Ico d n,
          (((Y.rowLen i : ℝ) - θ * (i : ℝ)) ^ k - (-(θ * (i : ℝ))) ^ k) -
            (-θ) ^ (k - 1) * ∑ j ∈ Finset.range d, ((Y.colLen j - j - 1 : ℕ) : ℝ) ^ k) by
      conv_rhs => rw [Finset.sum_sub_distrib]
      rw [hsplit]; ring]
    have h1 := shiftedPartPow_head_error hθ lam hk
    have h2 := shiftedPartPow_tail_error hθ hn lam hk
    dsimp only [C, Mθ, Y, d] at h1 h2 ⊢
    exact (abs_add_le _ _).trans (by linarith)
  have hd_sqrt : (d : ℝ) / (n : ℝ) ≤ 1 / Real.sqrt (n : ℝ) := by
    have hd_le : (d : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast durfee_sq_le lam)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    rw [div_le_div_iff₀ hn_pos hsqrt_pos, one_mul]
    calc (d : ℝ) * Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hd_le hsqrt_pos.le
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  calc |shiftedPartPow θ k lam - _| / (n : ℝ) ^ k
      ≤ (C * (d : ℝ) * (n : ℝ) ^ (k - 1)) / (n : ℝ) ^ k :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hn_pos.le k)
    _ = C * ((d : ℝ) / (n : ℝ)) := by
        rw [show (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) by
          rw [← pow_succ, show k - 1 + 1 = k by omega]]
        field_simp [hn_pos.ne']
    _ ≤ C * (1 / Real.sqrt (n : ℝ)) := mul_le_mul_of_nonneg_left hd_sqrt (by positivity)
    _ = C / Real.sqrt (n : ℝ) := by ring

end FrobeniusApproximation

end SymmetricFunction
end TauCeti
