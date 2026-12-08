/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Crypto.Protocols.PIR.Basic
public import PaperLib.InformationTheory.MutualInformation.ChainDpiFano
public import Mathlib.Data.ZMod.Basic

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# The capacity of private information retrieval

For `K` independent uniformly random messages in a finite alphabet `M`, replicated on `N`
non-colluding servers, a one-round scheme `P : Cslib.Crypto.Protocols.PIR.Scheme (Fin K) (Fin N)
R Q A M` lets the user retrieve the message `θ` from the answers `Aₙ = P.answer n W Qₙ`. Its
*entropy download* is `D = ∑ₙ H(Aₙ ∣ Qₙ)` (natural logarithms). This module proves the Sun–Jafar
capacity theorem in both directions, under standard Lean axioms:

* **converse** [Sun–Jafar, Theorem 1]: every perfectly correct and perfectly private scheme has
  `log |M| · (1 + 1/N + ⋯ + 1/N^(K-1)) ≤ D`, i.e. rate `log |M| / D ≤ C(N, K)`, where
  `C(N, K) = (1 - 1/N) / (1 - (1/N)^K)`; for `L`-bit messages and Kraft-compliant (e.g.
  prefix-free) binary answer encodings the same bound holds for the expected number of bits;
* **achievability** [Tian–Sun–Chen, Theorem 1]: the scheme with `L = N - 1` symbols of `ZMod N`
  per message, uniform queries in `(ZMod N)^K` and one symbol (or nothing) per answer is correct
  and private, has `D = N (1 - N^{-K}) log N`, and therefore attains the capacity exactly.

The converse argument conditions throughout on the user's state `r` as well as on the queries
(the reconstruction `P.reconstruct θ r` may depend on `r`): given a block `W_S` of messages, the
answer `Aₙ` depends on `(r, Q)` only through `Qₙ` (`pir_condEntropy_answer_eq_given_serverQuery`),
so by privacy `H(Aₙ ∣ W_S, r, Q)` does not depend on the desired index
(`pir_condEntropy_answer_indep_theta`), which drives the induction step
`sunJafar_condEntropy_step` (Sun–Jafar, Lemma 2 in its conditional form).

## Main definitions

* `PaperLib.InformationTheory.Cryptography.PIR.pirCapacity`,
  `PaperLib.InformationTheory.Cryptography.PIR.pirInverseCapacity`: `C(N, K)` and the
  division-free geometric sum `1 + 1/N + ⋯ + 1/N^(K-1)`.
* `PaperLib.InformationTheory.Cryptography.PIR.pirJointPMF`,
  `PaperLib.InformationTheory.Cryptography.PIR.pirAnswerRV`,
  `PaperLib.InformationTheory.Cryptography.PIR.pirEntropyDownload`,
  `PaperLib.InformationTheory.Cryptography.PIR.pirExpectedBitDownload`: the joint law of
  database, state and queries, the answers, and the entropy and expected bit downloads.
* `PaperLib.InformationTheory.Cryptography.PIR.tscScheme`,
  `PaperLib.InformationTheory.Cryptography.PIR.tscExpectedSymbolDownload`: the Tian–Sun–Chen
  scheme and its expected symbol download.

## Main results

* `PaperLib.InformationTheory.Cryptography.PIR.sunJafar_converse_geomSum`,
  `sunJafar_converse_mul`, `sunJafar_converse_rate`: the converse in geometric-sum,
  division-free and rate forms; `sunJafar_converse_bitLength`,
  `sunJafar_converse_bitLength_rate`: its expected bit-length versions.
* `PaperLib.InformationTheory.Cryptography.PIR.pirEntropyDownload_indep_theta`: under privacy,
  the entropy download does not depend on the desired index.
* `PaperLib.InformationTheory.Cryptography.PIR.tscScheme_isCorrect`, `tscScheme_isPrivate`,
  `pirEntropyDownload_tscScheme`, `tscScheme_achieves_capacity`,
  `tscExpectedSymbolDownload_eq`, `tscScheme_symbolRate_eq_pirCapacity`: achievability.
* `PaperLib.InformationTheory.Cryptography.PIR.tscScheme_two_two_witness`: exact tightness for
  two servers and two one-bit messages (capacity `2/3`, download `3/2` symbols).
* Generic finite-`PMF` entropy tools: `discreteCondEntropy_prodPMF` (conditional entropy under
  an independent product), `discreteCondEntropy_pi_le_sum` (conditional subadditivity),
  `discreteCondEntropy_comp_left_le`, `discreteCondEntropy_eq_log_card_of_invariant` and
  `discreteCondEntropy_le_log_two_mul_expected_length` (conditional Kraft bound).

## Implementation notes

* The hypothesis `1 ≤ K` is implied by the index `θ : Fin K` and is omitted wherever such an
  index is present. Finiteness of the user state space is assumed as `[Finite R]` where it is
  only needed in proofs.
* `sunJafar_condEntropy_step` only needs `k ∉ S`; the second index `k'` is arbitrary.

## References

* H. Sun and S. A. Jafar, *The Capacity of Private Information Retrieval*, IEEE Transactions on
  Information Theory 63(7) (2017), 4075–4088, doi:10.1109/TIT.2017.2689028,
  OpenAlex:W2599749253.
* C. Tian, H. Sun and J. Chen, *Capacity-Achieving Private Information Retrieval Codes With
  Optimal Message Size and Upload Cost*, IEEE Transactions on Information Theory 65(11) (2019),
  7613–7627, doi:10.1109/TIT.2019.2918207, OpenAlex:W2961382438.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PIR

open Cslib Cslib.Crypto.Protocols.PIR PaperLib.InformationTheory.MutualInfoChain
open scoped BigOperators ENNReal

/-! ### The Sun–Jafar capacity functional -/

section CapacityFunctional

/-- The Sun–Jafar capacity of private information retrieval of one of `K` messages from `N`
replicated non-colluding servers, `(1 - 1/N) / (1 - (1/N)^K)`. -/
noncomputable def pirCapacity (N K : ℕ) : ℝ := (1 - (N : ℝ)⁻¹) / (1 - ((N : ℝ)⁻¹) ^ K)

/-- The inverse capacity as the zero-division-free geometric sum `1 + 1/N + ⋯ + 1/N^(K-1)`. -/
noncomputable def pirInverseCapacity (N K : ℕ) : ℝ := ∑ j : Fin K, ((N : ℝ)⁻¹) ^ (j : ℕ)

theorem pirCapacity_def (N K : ℕ) :
    pirCapacity N K = (1 - (N : ℝ)⁻¹) / (1 - ((N : ℝ)⁻¹) ^ K) := by
  rw [pirCapacity]

theorem pirInverseCapacity_eq_sum_range (N K : ℕ) :
    pirInverseCapacity N K = ∑ j ∈ Finset.range K, ((N : ℝ)⁻¹) ^ j := by
  rw [pirInverseCapacity, Fin.sum_univ_eq_sum_range (fun j => ((N : ℝ)⁻¹) ^ j)]

theorem pir_inv_natCast_lt_one {N : ℕ} (hN : 2 ≤ N) : (N : ℝ)⁻¹ < 1 :=
  inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)

theorem pir_one_sub_inv_pow_pos {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    0 < 1 - ((N : ℝ)⁻¹) ^ K := by
  have h0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have := pow_lt_one₀ h0 (pir_inv_natCast_lt_one hN) (by omega : K ≠ 0)
  linarith

theorem pirInverseCapacity_mul_one_sub (N K : ℕ) :
    pirInverseCapacity N K * (1 - (N : ℝ)⁻¹) = 1 - ((N : ℝ)⁻¹) ^ K := by
  rw [pirInverseCapacity_eq_sum_range, geom_sum_mul_neg]

theorem pirCapacity_mul_pirInverseCapacity {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    pirCapacity N K * pirInverseCapacity N K = 1 := by
  have h := pir_one_sub_inv_pow_pos hN hK
  rw [pirCapacity, div_mul_eq_mul_div, mul_comm, pirInverseCapacity_mul_one_sub,
    div_self h.ne']

theorem pirCapacity_pos {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) : 0 < pirCapacity N K :=
  div_pos (by linarith [pir_inv_natCast_lt_one hN]) (pir_one_sub_inv_pow_pos hN hK)

end CapacityFunctional

/-! ### Generic finite `PMF` toolkit -/

section PMFToolkit

variable {Ω Ω₁ Ω₂ α β γ : Type*}

open scoped Classical in
private lemma map_apply_fintype [Fintype Ω] (p : PMF Ω) (f : Ω → α) (a : α) :
    p.map f a = ∑ ω, if a = f ω then p ω else 0 := by
  rw [PMF.map_apply, tsum_fintype]

/-- Transfer of a finite weighted sum along a pushforward `PMF`. -/
theorem sum_map_toReal_mul [Fintype Ω] [Fintype α] (p : PMF Ω) (h : Ω → α) (G : α → ℝ) :
    ∑ a, (p.map h a).toReal * G a = ∑ ω, (p ω).toReal * G (h ω) := by
  classical
  simp_rw [map_apply_fintype]
  rw [Finset.sum_congr rfl fun a _ => by
    rw [ENNReal.toReal_sum (fun ω _ => by split_ifs <;> simp [PMF.apply_ne_top]),
      Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp [apply_ite ENNReal.toReal, ite_mul]

/-- The product of two `PMF`s, as the law of an independent pair. -/
noncomputable def prodPMF (μ : PMF Ω₁) (ν : PMF Ω₂) : PMF (Ω₁ × Ω₂) :=
  μ.bind fun a => ν.bind fun b => PMF.pure (a, b)

theorem prodPMF_apply (μ : PMF Ω₁) (ν : PMF Ω₂) (a : Ω₁) (b : Ω₂) :
    prodPMF μ ν (a, b) = μ a * ν b :=
  Cslib.Probability.PMF.bind_pair_apply μ (fun _ => ν) a b

open scoped Classical in
private lemma prodPMF_map_apply_eq [Fintype Ω₁] [Fintype Ω₂] (μ : PMF Ω₁) (ν : PMF Ω₂)
    (f : Ω₁ × Ω₂ → α) (a : α) :
    (prodPMF μ ν).map f a = ∑ w, ∑ g, if a = f (w, g) then μ w * ν g else 0 := by
  rw [map_apply_fintype, Fintype.sum_prod_type]
  simp_rw [prodPMF_apply]

theorem prodPMF_map_snd (μ : PMF Ω₁) (ν : PMF Ω₂) (V : Ω₂ → γ) :
    (prodPMF μ ν).map (fun ω => V ω.2) = ν.map V := by
  simp [prodPMF, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  rfl

theorem prodPMF_map_prodMap_fst (μ : PMF Ω₁) (ν : PMF Ω₂) (τ : Ω₁ → Ω₁) :
    (prodPMF μ ν).map (Prod.map τ id) = prodPMF (μ.map τ) ν := by
  simp [prodPMF, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]

private lemma prodPMF_map_joint_apply [Finite Ω₁] [Finite Ω₂] (μ : PMF Ω₁) (ν : PMF Ω₂)
    (X : Ω₁ → γ → α) (U : Ω₁ → β) (V : Ω₂ → γ) (x : α) (u : β) (c : γ) :
    (prodPMF μ ν).map (fun ω => (X ω.1 (V ω.2), (U ω.1, V ω.2))) (x, (u, c)) =
      μ.map (fun w => (X w c, U w)) (x, u) * ν.map V c := by
  classical
  have := Fintype.ofFinite Ω₁
  have := Fintype.ofFinite Ω₂
  rw [prodPMF_map_apply_eq, map_apply_fintype, map_apply_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases hc : c = V g
  · subst hc; simp [Prod.ext_iff]
  · simp [Prod.ext_iff, hc]

private lemma prodPMF_map_cond_apply [Finite Ω₁] [Finite Ω₂] (μ : PMF Ω₁) (ν : PMF Ω₂)
    (U : Ω₁ → β) (V : Ω₂ → γ) (u : β) (c : γ) :
    (prodPMF μ ν).map (fun ω => (U ω.1, V ω.2)) (u, c) = μ.map U u * ν.map V c := by
  classical
  have := Fintype.ofFinite Ω₁
  have := Fintype.ofFinite Ω₂
  rw [prodPMF_map_apply_eq, map_apply_fintype, map_apply_fintype, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun g _ => ?_
  by_cases hc : c = V g
  · subst hc; simp [Prod.ext_iff]
  · simp [Prod.ext_iff, hc]

private lemma mul_log_div_mul (a m b : ℝ) :
    a * b * Real.log (m * b / (a * b)) = b * (a * Real.log (m / a)) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [mul_div_mul_right _ _ hb]; ring

/-- **Conditional entropy under an independent product.** If `X` depends on the second
coordinate only through `V`, then conditioning on `(U, V)` averages the first-coordinate
conditional entropies over the law of `V`. -/
theorem discreteCondEntropy_prodPMF [Finite Ω₁] [Finite Ω₂] [Fintype α] [Fintype β]
    [Fintype γ] (μ : PMF Ω₁) (ν : PMF Ω₂) (X : Ω₁ → γ → α) (U : Ω₁ → β) (V : Ω₂ → γ) :
    discreteCondEntropy (prodPMF μ ν) (fun ω => X ω.1 (V ω.2)) (fun ω => (U ω.1, V ω.2)) =
      ∑ c, (ν.map V c).toReal * discreteCondEntropy μ (fun w => X w c) U := by
  rw [discreteCondEntropy_def, Fintype.sum_prod_type]
  simp_rw [prodPMF_map_joint_apply, prodPMF_map_cond_apply, ENNReal.toReal_mul,
    mul_log_div_mul, discreteCondEntropy_def, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Conditional entropy under an independent product, without first-coordinate side
information. -/
theorem discreteCondEntropy_prodPMF_snd [Finite Ω₁] [Finite Ω₂] [Fintype α] [Fintype γ]
    (μ : PMF Ω₁) (ν : PMF Ω₂) (X : Ω₁ → γ → α) (V : Ω₂ → γ) :
    discreteCondEntropy (prodPMF μ ν) (fun ω => X ω.1 (V ω.2)) (fun ω => V ω.2) =
      ∑ c, (ν.map V c).toReal * discreteEntropy μ (fun w => X w c) := by
  have h := discreteCondEntropy_prodPMF μ ν X (fun _ => ()) V
  have e := discreteCondEntropy_comp_equiv_right (prodPMF μ ν) (Equiv.punitProd γ)
    (fun ω => X ω.1 (V ω.2)) (fun ω => ((), V ω.2))
  rw [show (fun ω : Ω₁ × Ω₂ => V ω.2) =
    (Equiv.punitProd γ) ∘ (fun ω : Ω₁ × Ω₂ => ((), V ω.2)) from rfl, e, h]
  simp only [discreteCondEntropy_const_right]

end PMFToolkit

/-! ### Generic conditional-entropy inequalities -/

section EntropyToolkit

variable {Ω α β γ : Type*}

/-- Conditional entropy only depends on the conditioned variable on the support. -/
theorem discreteCondEntropy_congr_left [Fintype α] [Fintype β] {P : PMF Ω} {X X' : Ω → α}
    (Y : Ω → β) (h : ∀ ω ∈ P.support, X ω = X' ω) :
    discreteCondEntropy P X Y = discreteCondEntropy P X' Y := by
  have hmap : (P.map fun ω => (X ω, Y ω)) = P.map fun ω => (X' ω, Y ω) := by
    ext xy
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω => ?_
    by_cases hω : ω ∈ P.support
    · rw [h ω hω]
    · have : P ω = 0 := by simpa [PMF.mem_support_iff] using hω
      simp [this]
  rw [discreteCondEntropy_def, discreteCondEntropy_def, hmap]

/-- Deterministic post-processing of the conditioned variable cannot increase conditional
entropy: $H(g(X) \mid Z) \le H(X \mid Z)$. -/
theorem discreteCondEntropy_comp_left_le [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω)
    (g : α → β) (X : Ω → α) (Z : Ω → γ) :
    discreteCondEntropy P (g ∘ X) Z ≤ discreteCondEntropy P X Z := by
  have h1 := discreteCondEntropy_prod_left P X (g ∘ X) Z
  have h2 := discreteCondEntropy_prod_left P (g ∘ X) X Z
  have h3 : discreteCondEntropy P (g ∘ X) (fun ω => (X ω, Z ω)) = 0 :=
    discreteCondEntropy_comp_self P (fun p : α × γ => g p.1) (fun ω => (X ω, Z ω))
  have h4 : discreteCondEntropy P (fun ω => (X ω, (g ∘ X) ω)) Z =
      discreteCondEntropy P (fun ω => ((g ∘ X) ω, X ω)) Z :=
    discreteCondEntropy_comp_equiv_left P (Equiv.prodComm β α) (fun ω => ((g ∘ X) ω, X ω)) Z
  have h5 := discreteCondEntropy_nonneg P X (fun ω => ((g ∘ X) ω, Z ω))
  linarith

/-- **Conditional subadditivity**: $H(X_0, \dots, X_{n-1} \mid Z) \le \sum_k H(X_k \mid Z)$. -/
theorem discreteCondEntropy_pi_le_sum {n : ℕ} [Fintype α] [Fintype γ] (P : PMF Ω)
    (X : Fin n → Ω → α) (Z : Ω → γ) :
    discreteCondEntropy P (fun ω k => X k ω) Z ≤ ∑ k, discreteCondEntropy P (X k) Z := by
  rw [discreteCondEntropy_chainRule_fin (α := fun _ => α) P X Z]
  exact Finset.sum_le_sum fun k _ => discreteCondEntropy_prod_right_le P (X k) _ Z

/-- If a measure-preserving transformation fixing `Z` can move every value of `X` to every
other one, then `X` is uniform and independent of `Z`, so $H(X \mid Z) = \log |\alpha|$. -/
theorem discreteCondEntropy_eq_log_card_of_invariant [Finite Ω] [Fintype α] [Fintype γ]
    (P : PMF Ω) (X : Ω → α) (Z : Ω → γ)
    (h : ∀ x x' : α, ∃ T : Ω → Ω, P.map T = P ∧ ∀ ω, Z (T ω) = Z ω ∧ (X (T ω) = x ↔ X ω = x')) :
    discreteCondEntropy P X Z = Real.log (Fintype.card α) := by
  classical
  have := Fintype.ofFinite Ω
  have hsymm : ∀ x x' z, (P.map fun ω => (X ω, Z ω)) (x, z) =
      (P.map fun ω => (X ω, Z ω)) (x', z) := by
    intro x x' z
    obtain ⟨T, hT, hTZ⟩ := h x x'
    conv_lhs => rw [← hT, PMF.map_comp]
    rw [map_apply_fintype, map_apply_fintype]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Function.comp_apply, Prod.mk.injEq, (hTZ ω).1]
    rw [show (x = X (T ω)) ↔ (x' = X ω) by
      rw [eq_comm, (hTZ ω).2, eq_comm]]
  have hmarg : ∀ x z, (P.map Z z).toReal =
      (Fintype.card α : ℝ) * ((P.map fun ω => (X ω, Z ω)) (x, z)).toReal := by
    intro x z
    have hZ : P.map Z = (P.map fun ω => (X ω, Z ω)).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hZ, map_apply_fintype, Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
    rw [Finset.sum_congr rfl fun x' _ => congrArg ENNReal.toReal (hsymm x' x z)]
    simp
  rw [discreteCondEntropy_def]
  have hterm : ∀ z x, ((P.map fun ω => (X ω, Z ω)) (x, z)).toReal *
      Real.log ((P.map Z z).toReal / ((P.map fun ω => (X ω, Z ω)) (x, z)).toReal) =
      ((P.map fun ω => (X ω, Z ω)) (x, z)).toReal * Real.log (Fintype.card α) := by
    intro z x
    rw [hmarg x z]
    rcases eq_or_ne ((P.map fun ω => (X ω, Z ω)) (x, z)).toReal 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · rw [mul_div_cancel_right₀ _ h0]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : ∑ z, ∑ x, ((P.map fun ω => (X ω, Z ω)) (x, z)).toReal = 1 := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', PMF.sum_toReal_eq_one]
  rw [hsum, one_mul]

end EntropyToolkit

/-! ### The joint law of databases, queries and answers -/

section JointLaw

variable {K N : ℕ} {R Q A M : Type}

/-- The joint law of a uniformly random database of `K` independent messages in `M` and the
user's retained state and queries for the desired index `θ`. -/
noncomputable def pirJointPMF [Fintype M] [Nonempty M] (P : Scheme (Fin K) (Fin N) R Q A M)
    (θ : Fin K) : PMF ((Fin K → M) × (R × (Fin N → Q))) :=
  prodPMF (Cslib.Probability.PMF.uniformOfFintype (Fin K → M)) (ProbComp.eval (P.query θ))

/-- The answer returned by the server `n`, as a random variable on the joint sample space. -/
def pirAnswerRV (P : Scheme (Fin K) (Fin N) R Q A M) (n : Fin N)
    (ω : (Fin K → M) × (R × (Fin N → Q))) : A :=
  P.answer n ω.1 (ω.2.2 n)

/-- The entropy download cost `∑ₙ H(Aₙ ∣ Qₙ)` (in nats) of a scheme for the index `θ`. -/
noncomputable def pirEntropyDownload [Fintype Q] [Fintype A] [Fintype M] [Nonempty M]
    (P : Scheme (Fin K) (Fin N) R Q A M) (θ : Fin K) : ℝ :=
  ∑ n : Fin N, discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n) (fun ω => ω.2.2 n)

theorem pirEntropyDownload_def [Fintype Q] [Fintype A] [Fintype M] [Nonempty M]
    (P : Scheme (Fin K) (Fin N) R Q A M) (θ : Fin K) :
    pirEntropyDownload P θ =
      ∑ n : Fin N, discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n) (fun ω => ω.2.2 n) := by
  rw [pirEntropyDownload]

theorem pirJointPMF_eq [Fintype M] [Nonempty M] (P : Scheme (Fin K) (Fin N) R Q A M)
    (θ : Fin K) :
    pirJointPMF P θ =
      prodPMF (Cslib.Probability.PMF.uniformOfFintype (Fin K → M)) (ProbComp.eval (P.query θ)) := by
  rw [pirJointPMF]

theorem pirAnswerRV_eq (P : Scheme (Fin K) (Fin N) R Q A M) (n : Fin N) :
    pirAnswerRV P n = fun ω => P.answer n ω.1 (ω.2.2 n) := by
  funext ω; rw [pirAnswerRV]

theorem pirJointPMF_apply [Fintype M] [Nonempty M] (P : Scheme (Fin K) (Fin N) R Q A M)
    (θ : Fin K)
    (W : Fin K → M) (g : R × (Fin N → Q)) :
    pirJointPMF P θ (W, g) =
      (Fintype.card (Fin K → M) : ℝ≥0∞)⁻¹ * ProbComp.eval (P.query θ) g := by
  rw [pirJointPMF_eq, prodPMF_apply, Cslib.Probability.PMF.uniformOfFintype_apply]

theorem pirJointPMF_map_serverQuery [Fintype M] [Nonempty M]
    (P : Scheme (Fin K) (Fin N) R Q A M) (θ : Fin K)
    (n : Fin N) :
    (pirJointPMF P θ).map (fun ω => ω.2.2 n) = ProbComp.eval (P.serverQuery n θ) := by
  rw [Scheme.eval_serverQuery, pirJointPMF_eq]
  exact prodPMF_map_snd _ _ (fun g : R × (Fin N → Q) => g.2 n)

variable [Fintype Q] [Fintype A] [Fintype M] [Nonempty M]

/-- The conditional entropy of one answer given a block of messages and that server's query,
as an average over the server's query law. -/
theorem pir_condEntropy_answer_serverQuery_formula [Finite R] (P : Scheme (Fin K) (Fin N) R Q A M)
    (S : Finset (Fin K)) (n : Fin N) (θ : Fin K) :
    discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n)
        (fun ω => (fun k : S => ω.1 k, ω.2.2 n)) =
      ∑ t, (ProbComp.eval (P.serverQuery n θ) t).toReal *
        discreteCondEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin K → M))
          (fun W => P.answer n W t) (fun W (k : S) => W k) := by
  rw [Scheme.eval_serverQuery, pirJointPMF_eq, pirAnswerRV_eq]
  exact discreteCondEntropy_prodPMF _ _ (fun (W : Fin K → M) (t : Q) => P.answer n W t)
    (fun (W : Fin K → M) (k : S) => W k) (fun g : R × (Fin N → Q) => g.2 n)

/-- **Markov property of one server's answer.** Given a block of messages, a server's answer
depends on the user's state and all queries only through that server's own query. -/
theorem pir_condEntropy_answer_eq_given_serverQuery [Fintype R] (P : Scheme (Fin K) (Fin N) R Q A M)
    (S : Finset (Fin K)) (n : Fin N) (θ : Fin K) :
    discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n)
        (fun ω => (fun k : S => ω.1 k, ω.2)) =
      discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n)
        (fun ω => (fun k : S => ω.1 k, ω.2.2 n)) := by
  rw [pir_condEntropy_answer_serverQuery_formula, Scheme.eval_serverQuery,
    sum_map_toReal_mul]
  have h := discreteCondEntropy_prodPMF (Cslib.Probability.PMF.uniformOfFintype (Fin K → M))
    (ProbComp.eval (P.query θ)) (fun (W : Fin K → M) (g : R × (Fin N → Q)) => P.answer n W (g.2 n))
    (fun (W : Fin K → M) (k : S) => W k) (fun g : R × (Fin N → Q) => g)
  rw [sum_map_toReal_mul] at h
  rw [pirJointPMF_eq, pirAnswerRV_eq]
  exact h

/-- Under privacy, the conditional entropy of one answer given a block of messages, the user's
state and all queries does not depend on the desired index. -/
theorem pir_condEntropy_answer_indep_theta [Fintype R] (P : Scheme (Fin K) (Fin N) R Q A M)
    (hPriv : P.IsPrivate) (S : Finset (Fin K)) (n : Fin N) (θ θ' : Fin K) :
    discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n)
        (fun ω => (fun k : S => ω.1 k, ω.2)) =
      discreteCondEntropy (pirJointPMF P θ') (pirAnswerRV P n)
        (fun ω => (fun k : S => ω.1 k, ω.2)) := by
  rw [pir_condEntropy_answer_eq_given_serverQuery, pir_condEntropy_answer_eq_given_serverQuery,
    pir_condEntropy_answer_serverQuery_formula, pir_condEntropy_answer_serverQuery_formula,
    hPriv.eval_serverQuery_eq n θ θ']

/-- The per-server download term as an average of answer entropies over the query law. -/
theorem pir_condEntropy_answer_given_query_formula [Finite R] (P : Scheme (Fin K) (Fin N) R Q A M)
    (n : Fin N) (θ : Fin K) :
    discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n) (fun ω => ω.2.2 n) =
      ∑ t, (ProbComp.eval (P.serverQuery n θ) t).toReal *
        discreteEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin K → M))
          (fun W => P.answer n W t) := by
  rw [Scheme.eval_serverQuery, pirJointPMF_eq, pirAnswerRV_eq]
  exact discreteCondEntropy_prodPMF_snd _ _ (fun (W : Fin K → M) (t : Q) => P.answer n W t)
    (fun g : R × (Fin N → Q) => g.2 n)

/-- Under privacy, the entropy download cost does not depend on the desired index. -/
theorem pirEntropyDownload_indep_theta [Finite R] (P : Scheme (Fin K) (Fin N) R Q A M)
    (hPriv : P.IsPrivate) (θ θ' : Fin K) :
    pirEntropyDownload P θ = pirEntropyDownload P θ' := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [pir_condEntropy_answer_given_query_formula, pir_condEntropy_answer_given_query_formula,
    hPriv.eval_serverQuery_eq n θ θ']

end JointLaw

/-! ### The Sun–Jafar converse -/

section Converse

variable {K N : ℕ} {R Q A M : Type} [Fintype Q] [Fintype A] [Fintype M] [Nonempty M]

omit [Fintype Q] [Fintype A] in
private lemma uniform_map_update_swap [DecidableEq M] (k : Fin K) (x x' : M) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin K → M)).map
      (fun W => Function.update W k (Equiv.swap x x' (W k))) =
      Cslib.Probability.PMF.uniformOfFintype (Fin K → M) := by
  classical
  have hinv : Function.Involutive (fun W : Fin K → M =>
      Function.update W k (Equiv.swap x x' (W k))) := by
    intro W
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ hinv.bijective)

omit [Fintype A] in
/-- A message outside the conditioning block is uniform and independent of the block, the
user's state and the queries: $H(W_k \mid W_S, r, Q) = \log |M|$ for `k ∉ S`. -/
theorem pir_condEntropy_message_eq_log_card [Fintype R]
    (P : Scheme (Fin K) (Fin N) R Q A M) (θ : Fin K) (S : Finset (Fin K)) {k : Fin K}
    (hk : k ∉ S) :
    discreteCondEntropy (pirJointPMF P θ) (fun ω => ω.1 k)
        (fun ω => (fun j : S => ω.1 j, ω.2)) = Real.log (Fintype.card M) := by
  classical
  refine discreteCondEntropy_eq_log_card_of_invariant _ _ _ fun x x' => ?_
  have hne : ∀ j : S, (j : Fin K) ≠ k := fun j hj => hk (hj ▸ j.2)
  refine ⟨Prod.map (fun W => Function.update W k (Equiv.swap x x' (W k))) id, ?_,
    fun ω => ⟨?_, ?_⟩⟩
  · rw [pirJointPMF_eq, prodPMF_map_prodMap_fst, uniform_map_update_swap]
  · refine Prod.ext (funext fun j => ?_) rfl
    exact Function.update_of_ne (hne j) _ _
  · simp [Prod.map, Equiv.swap_apply_eq_iff]

/-- **Correctness.** Given all answers and the user's state, the desired message is
determined: $H(W_k \mid A_{1:N}, W_S, r, Q) = 0$ when the user asks for `k`. -/
theorem pir_condEntropy_message_given_answers_eq_zero [Fintype R]
    (P : Scheme (Fin K) (Fin N) R Q A M) (hCorr : P.IsCorrect) (k : Fin K) (S : Finset (Fin K)) :
    discreteCondEntropy (pirJointPMF P k) (fun ω => ω.1 k)
      (fun ω => ((fun n => pirAnswerRV P n ω), (fun j : S => ω.1 j, ω.2))) = 0 := by
  rw [discreteCondEntropy_congr_left
    (X' := fun ω => P.reconstruct k ω.2.1 (fun n => pirAnswerRV P n ω)) _ ?_]
  · exact discreteCondEntropy_comp_self _
      (fun p : (Fin N → A) × ((S → M) × (R × (Fin N → Q))) => P.reconstruct k p.2.2.1 p.1)
      (fun ω => ((fun n => pirAnswerRV P n ω), (fun j : S => ω.1 j, ω.2)))
  · rintro ⟨W, r, q⟩ hω
    have hrq : (r, q) ∈ (ProbComp.eval (P.query k)).support := by
      rw [PMF.mem_support_iff] at hω ⊢
      rw [pirJointPMF_apply] at hω
      exact right_ne_zero_of_mul hω
    exact (hCorr.reconstruct_eq W k hrq).symm

/-- **Sun–Jafar induction step.** For a block `S` of messages, a message `k ∉ S` and any other
index `k'`, under correctness and privacy,
$\log |M| + \tfrac1N H_{k'}(A_{1:N} \mid W_{S \cup \{k\}}, r, Q) \le
H_k(A_{1:N} \mid W_S, r, Q)$. -/
theorem sunJafar_condEntropy_step [Fintype R] (hN : 1 ≤ N) (P : Scheme (Fin K) (Fin N) R Q A M)
    (hCorr : P.IsCorrect) (hPriv : P.IsPrivate) (S : Finset (Fin K)) {k : Fin K} (hk : k ∉ S)
    (k' : Fin K) :
    Real.log (Fintype.card M) + (N : ℝ)⁻¹ * discreteCondEntropy (pirJointPMF P k')
        (fun ω n => pirAnswerRV P n ω)
        (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) ≤
      discreteCondEntropy (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
        (fun ω => (fun j : S => ω.1 j, ω.2)) := by
  classical
  have h1 := discreteCondEntropy_prod_left (pirJointPMF P k) (fun ω => ω.1 k)
    (fun ω n => pirAnswerRV P n ω) (fun ω => (fun j : S => ω.1 j, ω.2))
  have h2 := discreteCondEntropy_prod_left (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
    (fun ω => ω.1 k) (fun ω => (fun j : S => ω.1 j, ω.2))
  have h3 : discreteCondEntropy (pirJointPMF P k)
      (fun ω => (ω.1 k, fun n => pirAnswerRV P n ω)) (fun ω => (fun j : S => ω.1 j, ω.2)) =
      discreteCondEntropy (pirJointPMF P k)
      (fun ω => ((fun n => pirAnswerRV P n ω), ω.1 k)) (fun ω => (fun j : S => ω.1 j, ω.2)) :=
    discreteCondEntropy_comp_equiv_left _ (Equiv.prodComm _ _)
      (fun ω => ((fun n => pirAnswerRV P n ω), ω.1 k)) _
  have h4 := pir_condEntropy_message_eq_log_card P k S hk
  have h5 := discreteCondEntropy_le_comp_right (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
    (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2))
    (fun p : (↥(insert k S) → M) × (R × (Fin N → Q)) =>
      (p.1 (Subtype.mk k (Finset.mem_insert_self k S)),
        (fun j : S => p.1 (Subtype.mk j.1 (Finset.mem_insert_of_mem j.2)), p.2)))
  have e5 : ((fun p : (↥(insert k S) → M) × (R × (Fin N → Q)) =>
      (p.1 (Subtype.mk k (Finset.mem_insert_self k S)),
        (fun j : S => p.1 (Subtype.mk j.1 (Finset.mem_insert_of_mem j.2)), p.2))) ∘
      (fun ω : (Fin K → M) × (R × (Fin N → Q)) =>
        (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2))) =
      fun ω => (ω.1 k, (fun j : S => ω.1 j, ω.2)) := rfl
  rw [e5] at h5
  have h6 := pir_condEntropy_message_given_answers_eq_zero P hCorr k S
  have h7 : discreteCondEntropy (pirJointPMF P k') (fun ω n => pirAnswerRV P n ω)
      (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) ≤
      (N : ℝ) * discreteCondEntropy (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
      (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) := by
    calc _ ≤ ∑ n, discreteCondEntropy (pirJointPMF P k') (pirAnswerRV P n)
          (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) :=
          discreteCondEntropy_pi_le_sum _ (fun n => pirAnswerRV P n) _
      _ = ∑ n, discreteCondEntropy (pirJointPMF P k) (pirAnswerRV P n)
          (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) :=
          Finset.sum_congr rfl fun n _ =>
            pir_condEntropy_answer_indep_theta P hPriv (insert k S) n k' k
      _ ≤ ∑ _n : Fin N, discreteCondEntropy (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
          (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) :=
          Finset.sum_le_sum fun n _ => by
            have h := discreteCondEntropy_comp_left_le (pirJointPMF P k)
              (fun a : Fin N → A => a n) (fun ω n => pirAnswerRV P n ω)
              (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2))
            rwa [show ((fun a : Fin N → A => a n) ∘ fun ω n => pirAnswerRV P n ω) =
              pirAnswerRV P n from rfl] at h
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h8 : (N : ℝ)⁻¹ * discreteCondEntropy (pirJointPMF P k') (fun ω n => pirAnswerRV P n ω)
      (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) ≤
      discreteCondEntropy (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
      (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2)) := by
    rw [inv_mul_le_iff₀ hNpos]; exact h7
  linarith

private lemma geom_sum_range_succ_inv (x : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1 + 1), x ^ j = 1 + x * ∑ j ∈ Finset.range (m + 1), x ^ j := by
  rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp [pow_succ, mul_comm]

private lemma sunJafar_claim [Fintype R] (hN : 1 ≤ N) (P : Scheme (Fin K) (Fin N) R Q A M)
    (hCorr : P.IsCorrect) (hPriv : P.IsPrivate) (m : ℕ) :
    ∀ (S : Finset (Fin K)) (k : Fin K), k ∉ S → S.card + m + 1 = K →
      Real.log (Fintype.card M) * ∑ j ∈ Finset.range (m + 1), ((N : ℝ)⁻¹) ^ j ≤
        discreteCondEntropy (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
          (fun ω => (fun j : S => ω.1 j, ω.2)) := by
  classical
  have hinv : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  induction m with
  | zero =>
    intro S k hk _
    have hstep := sunJafar_condEntropy_step hN P hCorr hPriv S hk k
    have h0 := discreteCondEntropy_nonneg (pirJointPMF P k) (fun ω n => pirAnswerRV P n ω)
      (fun ω => (fun j : (insert k S : Finset (Fin K)) => ω.1 j, ω.2))
    simp only [zero_add, Finset.sum_range_one, pow_zero, mul_one]
    nlinarith [mul_nonneg hinv h0]
  | succ m ih =>
    intro S k hk hcard
    obtain ⟨k', hk'⟩ : ∃ k', k' ∉ insert k S := by
      by_contra hcon
      push Not at hcon
      have huniv : insert k S = Finset.univ := Finset.eq_univ_iff_forall.mpr hcon
      have := congrArg Finset.card huniv
      rw [Finset.card_insert_of_notMem hk, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hstep := sunJafar_condEntropy_step hN P hCorr hPriv S hk k'
    have hih := ih (insert k S) k' hk' (by rw [Finset.card_insert_of_notMem hk]; omega)
    rw [geom_sum_range_succ_inv]
    have := mul_le_mul_of_nonneg_left hih hinv
    nlinarith

/-- **Sun–Jafar converse (geometric-sum form).** Every correct and private `N`-server scheme
for `K` messages of `log |M|` nats has entropy download at least
$\log |M| \cdot (1 + 1/N + \dots + 1/N^{K-1})$. -/
theorem sunJafar_converse_geomSum [Finite R] (hN : 1 ≤ N) (P : Scheme (Fin K) (Fin N) R Q A M)
    (hCorr : P.IsCorrect) (hPriv : P.IsPrivate) (θ : Fin K) :
    Real.log (Fintype.card M) * pirInverseCapacity N K ≤ pirEntropyDownload P θ := by
  classical
  have := Fintype.ofFinite R
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Fin.pos θ).ne'
  have hclaim := sunJafar_claim hN P hCorr hPriv (K - 1) ∅ θ (Finset.notMem_empty θ)
    (by simp only [Finset.card_empty]; omega)
  rw [show K - 1 + 1 = K by omega] at hclaim
  rw [pirInverseCapacity_eq_sum_range]
  refine hclaim.trans ?_
  calc _ ≤ ∑ n, discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n)
        (fun ω => (fun j : (∅ : Finset (Fin K)) => ω.1 j, ω.2)) :=
        discreteCondEntropy_pi_le_sum _ (fun n => pirAnswerRV P n) _
    _ ≤ ∑ n, discreteCondEntropy (pirJointPMF P θ) (pirAnswerRV P n) (fun ω => ω.2.2 n) :=
        Finset.sum_le_sum fun n _ => by
          have h := discreteCondEntropy_le_comp_right (pirJointPMF P θ) (pirAnswerRV P n)
            (fun ω => (fun j : (∅ : Finset (Fin K)) => ω.1 j, ω.2))
            (fun p : (↥(∅ : Finset (Fin K)) → M) × (R × (Fin N → Q)) => p.2.2 n)
          rwa [show ((fun p : (↥(∅ : Finset (Fin K)) → M) × (R × (Fin N → Q)) => p.2.2 n) ∘
            fun ω : (Fin K → M) × (R × (Fin N → Q)) =>
              (fun j : (∅ : Finset (Fin K)) => ω.1 j, ω.2)) = fun ω => ω.2.2 n from rfl] at h
    _ = pirEntropyDownload P θ := by rw [pirEntropyDownload]

/-- **Sun–Jafar converse (division-free form)**:
$\log |M| \cdot (1 - N^{-K}) \le D \cdot (1 - N^{-1})$. -/
theorem sunJafar_converse_mul [Finite R] (hN : 2 ≤ N) (P : Scheme (Fin K) (Fin N) R Q A M)
    (hCorr : P.IsCorrect) (hPriv : P.IsPrivate) (θ : Fin K) :
    Real.log (Fintype.card M) * (1 - ((N : ℝ)⁻¹) ^ K) ≤
      pirEntropyDownload P θ * (1 - (N : ℝ)⁻¹) := by
  have h := sunJafar_converse_geomSum (by omega) P hCorr hPriv θ
  have h1 : 0 ≤ 1 - (N : ℝ)⁻¹ := by linarith [pir_inv_natCast_lt_one hN]
  rw [← pirInverseCapacity_mul_one_sub, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h h1

/-- **Sun–Jafar converse (rate form)**: the rate `log |M| / D` of every correct and private
scheme is at most the capacity `(1 - 1/N) / (1 - (1/N)^K)`. -/
theorem sunJafar_converse_rate [Finite R] (hN : 2 ≤ N) (P : Scheme (Fin K) (Fin N) R Q A M)
    (hCorr : P.IsCorrect) (hPriv : P.IsPrivate) (θ : Fin K) (hD : 0 < pirEntropyDownload P θ) :
    Real.log (Fintype.card M) / pirEntropyDownload P θ ≤ pirCapacity N K := by
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Fin.pos θ).ne'
  have h := sunJafar_converse_mul hN P hCorr hPriv θ
  rw [pirCapacity, div_le_div_iff₀ hD (pir_one_sub_inv_pow_pos hN hK)]
  linarith

end Converse

/-! ### Variable-length binary encodings of the answers -/

section BitLength

variable {Ω α γ : Type*}

private lemma map_snd_toReal_eq_sum [Fintype α] [Finite γ] (P : PMF Ω) (X : Ω → α) (Y : Ω → γ)
    (y : γ) :
    (P.map Y y).toReal = ∑ x, ((P.map fun ω => (X ω, Y ω)) (x, y)).toReal := by
  classical
  have := Fintype.ofFinite γ
  have hY : P.map Y = (P.map fun ω => (X ω, Y ω)).map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [hY, map_apply_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]

private lemma kraft_term (p q w : ℝ) (ℓ : ℕ) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hw : w = (2 : ℝ) ^ (-(ℓ : ℤ))) :
    p * Real.log (q / p) - p * (Real.log 2 * ℓ) ≤ q * w - p := by
  have hwpos : 0 < w := hw ▸ zpow_pos (by norm_num) _
  rcases hp.eq_or_lt with rfl | hp
  · have hq : 0 ≤ q := hpq
    simpa using mul_nonneg hq hwpos.le
  · have hq : 0 < q := lt_of_lt_of_le hp hpq
    have hlogw : Real.log w = -(ℓ : ℝ) * Real.log 2 := by
      rw [hw, Real.log_zpow]; push_cast; ring
    have ht : 0 < q * w / p := by positivity
    have h1 := Real.log_le_sub_one_of_pos ht
    have h2 : Real.log (q * w / p) = Real.log (q / p) + Real.log w := by
      rw [mul_div_right_comm, Real.log_mul (by positivity) hwpos.ne']
    calc p * Real.log (q / p) - p * (Real.log 2 * ℓ) = p * Real.log (q * w / p) := by
          rw [h2, hlogw]; ring
      _ ≤ p * (q * w / p - 1) := mul_le_mul_of_nonneg_left h1 hp.le
      _ = q * w - p := by field_simp

/-- **Conditional source-coding bound.** If, for each value `y` of the side information, the
codeword lengths `ℓ y x` satisfy Kraft's inequality, then
$H(X \mid Y) \le \log 2 \cdot \mathbb{E}[\ell(Y, X)]$. -/
theorem discreteCondEntropy_le_log_two_mul_expected_length [Fintype Ω] [Fintype α]
    [Fintype γ] (P : PMF Ω) (X : Ω → α) (Y : Ω → γ) (ℓ : γ → α → ℕ)
    (hkraft : ∀ y, ∑ x, (2 : ℝ) ^ (-(ℓ y x : ℤ)) ≤ 1) :
    discreteCondEntropy P X Y ≤ Real.log 2 * ∑ ω, (P ω).toReal * (ℓ (Y ω) (X ω) : ℝ) := by
  have hE : ∑ ω, (P ω).toReal * (ℓ (Y ω) (X ω) : ℝ) =
      ∑ y, ∑ x, ((P.map fun ω => (X ω, Y ω)) (x, y)).toReal * (ℓ y x : ℝ) := by
    rw [← sum_map_toReal_mul P (fun ω => (X ω, Y ω)) (fun p => (ℓ p.2 p.1 : ℝ)),
      Fintype.sum_prod_type, Finset.sum_comm]
  rw [hE, discreteCondEntropy_def, Finset.mul_sum, ← sub_nonpos, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonpos fun y _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hq := map_snd_toReal_eq_sum P X Y y
  calc _ ≤ ∑ x, ((P.map Y y).toReal * (2 : ℝ) ^ (-(ℓ y x : ℤ)) -
        ((P.map fun ω => (X ω, Y ω)) (x, y)).toReal) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_assoc, mul_comm (Real.log 2), mul_assoc]
        refine kraft_term _ _ _ _ ENNReal.toReal_nonneg ?_ rfl
        rw [hq]
        exact Finset.single_le_sum
          (f := fun x => ((P.map fun ω => (X ω, Y ω)) (x, y)).toReal)
          (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ x)
    _ = (P.map Y y).toReal * ∑ x, (2 : ℝ) ^ (-(ℓ y x : ℤ)) - (P.map Y y).toReal := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hq]
    _ ≤ 0 := by nlinarith [hkraft y, (ENNReal.toReal_nonneg : 0 ≤ (P.map Y y).toReal)]

variable {K N : ℕ} {R Q A M : Type} [Fintype R] [Fintype Q] [Fintype A]

/-- The expected number of downloaded bits when each server `n` encodes its answer to the query
`q` by the binary word `enc n q a`. -/
noncomputable def pirExpectedBitDownload [Fintype M] [Nonempty M]
    (P : Scheme (Fin K) (Fin N) R Q A M) (enc : Fin N → Q → A → List Bool) (θ : Fin K) : ℝ :=
  ∑ n : Fin N, ∑ ω, ((pirJointPMF P θ) ω).toReal *
    ((enc n (ω.2.2 n) (pirAnswerRV P n ω)).length : ℝ)

/-- For Kraft-compliant (e.g. prefix-free) answer encodings, the entropy download in nats is at
most `log 2` times the expected bit download. -/
theorem pirEntropyDownload_le_log_two_mul_bitDownload [Fintype M] [Nonempty M]
    (P : Scheme (Fin K) (Fin N) R Q A M) (enc : Fin N → Q → A → List Bool)
    (hkraft : ∀ n q, ∑ a : A, (2 : ℝ) ^ (-(enc n q a).length : ℤ) ≤ 1) (θ : Fin K) :
    pirEntropyDownload P θ ≤ Real.log 2 * pirExpectedBitDownload P enc θ := by
  rw [pirEntropyDownload, pirExpectedBitDownload, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ => discreteCondEntropy_le_log_two_mul_expected_length _ _ _
    (fun q a => (enc n q a).length) (hkraft n)

/-- **Sun–Jafar converse for bit-length download.** For `L`-bit messages and Kraft-compliant
answer encodings, the expected bit download is at least `L · (1 + 1/N + ⋯ + 1/N^(K-1))`. -/
theorem sunJafar_converse_bitLength {L : ℕ} (hN : 1 ≤ N)
    (P : Scheme (Fin K) (Fin N) R Q A (Fin L → Bool)) (hCorr : P.IsCorrect)
    (hPriv : P.IsPrivate) (enc : Fin N → Q → A → List Bool)
    (hkraft : ∀ n q, ∑ a : A, (2 : ℝ) ^ (-(enc n q a).length : ℤ) ≤ 1) (θ : Fin K) :
    (L : ℝ) * pirInverseCapacity N K ≤ pirExpectedBitDownload P enc θ := by
  have h1 := sunJafar_converse_geomSum hN P hCorr hPriv θ
  have h2 := pirEntropyDownload_le_log_two_mul_bitDownload P enc hkraft θ
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_of_mul_le_mul_left ?_ hlog
  push_cast at h1
  linarith

/-- **Sun–Jafar converse for bit-length download (rate form)**: `L / D_bits ≤ C`. -/
theorem sunJafar_converse_bitLength_rate {L : ℕ} (hN : 2 ≤ N)
    (P : Scheme (Fin K) (Fin N) R Q A (Fin L → Bool)) (hCorr : P.IsCorrect)
    (hPriv : P.IsPrivate) (enc : Fin N → Q → A → List Bool)
    (hkraft : ∀ n q, ∑ a : A, (2 : ℝ) ^ (-(enc n q a).length : ℤ) ≤ 1) (θ : Fin K)
    (hD : 0 < pirExpectedBitDownload P enc θ) :
    (L : ℝ) / pirExpectedBitDownload P enc θ ≤ pirCapacity N K := by
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Fin.pos θ).ne'
  have h := sunJafar_converse_bitLength (by omega) P hCorr hPriv enc hkraft θ
  have hC := pirCapacity_mul_pirInverseCapacity hN hK
  have hCpos := pirCapacity_pos hN hK
  rw [div_le_iff₀ hD]
  have := mul_le_mul_of_nonneg_right h hCpos.le
  nlinarith

end BitLength

/-! ### The Tian–Sun–Chen capacity-achieving scheme -/

section TianSunChen

variable {N K : ℕ} [NeZero N]

/-- The extension of the message `W k` of `N - 1` symbols of `ZMod N` to a function on
`ZMod N`, vanishing at `0` and reading the symbol `u - 1` at `u ≠ 0`. -/
def tscExt (W : Fin K → Fin (N - 1) → ZMod N) (k : Fin K) (u : ZMod N) : ZMod N :=
  if h : u.val = 0 then 0 else W k ⟨u.val - 1, by have := ZMod.val_lt u; omega⟩

/-- The Tian–Sun–Chen scheme with `N` servers, `K` messages and subpacketization `L = N - 1`:
the user draws `q` uniformly from `(ZMod N)^K` and sends to the server `n` the vector `q` with
its desired coordinate shifted by `n`; each server answers the sum of the extended messages at
its query (or nothing for the zero query). -/
noncomputable def tscScheme (N K : ℕ) [NeZero N] :
    Scheme (Fin K) (Fin N) (Fin K → ZMod N) (Fin K → ZMod N) (Option (ZMod N))
      (Fin (N - 1) → ZMod N) where
  query θ := (fun q : Fin K → ZMod N =>
    (q, fun n : Fin N => fun k => if k = θ then q k + ((n : ℕ) : ZMod N) else q k)) <$>
      ProbComp.uniform (Fin K → ZMod N)
  answer _ W qn := if qn = 0 then none else some (∑ k : Fin K, tscExt W k (qn k))
  reconstruct θ q a j :=
    let n₀ : Fin N := ⟨(- q θ).val, ZMod.val_lt _⟩
    let nj : Fin N := ⟨(((j.val + 1 : ℕ) : ZMod N) - q θ).val, ZMod.val_lt _⟩
    (a nj).getD 0 - (a n₀).getD 0

theorem tscExt_zero (W : Fin K → Fin (N - 1) → ZMod N) (k : Fin K) : tscExt W k 0 = 0 := by
  simp [tscExt]

theorem tscExt_natCast_succ (W : Fin K → Fin (N - 1) → ZMod N) (k : Fin K) (j : Fin (N - 1)) :
    tscExt W k ((j.val + 1 : ℕ) : ZMod N) = W k j := by
  have hj : j.val + 1 < N := by have := j.2; omega
  have hval : ((j.val + 1 : ℕ) : ZMod N).val = j.val + 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]
  have hne : ¬ ((j.val + 1 : ℕ) : ZMod N).val = 0 := by rw [hval]; omega
  unfold tscExt
  simp only [hne, ↓reduceDIte]
  exact congrArg (W k) (Fin.ext (by rw [Fin.val_mk, hval]; omega))

theorem tscScheme_answer_getD (n : Fin N) (W : Fin K → Fin (N - 1) → ZMod N)
    (qn : Fin K → ZMod N) :
    ((tscScheme N K).answer n W qn).getD 0 = ∑ k : Fin K, tscExt W k (qn k) := by
  change (if qn = 0 then none else some (∑ k : Fin K, tscExt W k (qn k))).getD 0 = _
  split_ifs with h
  · subst h; simp [tscExt_zero]
  · rfl

theorem tscScheme_answer_eq_none_iff (n : Fin N) (W : Fin K → Fin (N - 1) → ZMod N)
    (qn : Fin K → ZMod N) : (tscScheme N K).answer n W qn = none ↔ qn = 0 := by
  change (if qn = 0 then none else some (∑ k : Fin K, tscExt W k (qn k))) = none ↔ _
  split_ifs with h <;> simp [h]

theorem tscScheme_eval_query (θ : Fin K) :
    ProbComp.eval ((tscScheme N K).query θ) =
      (Cslib.Probability.PMF.uniformOfFintype (Fin K → ZMod N)).map (fun q =>
        (q, fun n : Fin N => fun k => if k = θ then q k + ((n : ℕ) : ZMod N) else q k)) := by
  change ProbComp.eval (_ <$> _) = _
  rw [ProbComp.eval_map, ProbComp.eval_uniform]

/-- Each server sees a uniformly random query, whatever the desired index. -/
theorem tscScheme_eval_serverQuery (n : Fin N) (θ : Fin K) :
    ProbComp.eval ((tscScheme N K).serverQuery n θ) =
      Cslib.Probability.PMF.uniformOfFintype (Fin K → ZMod N) := by
  classical
  rw [Scheme.eval_serverQuery, tscScheme_eval_query, PMF.map_comp]
  have hfun : ((fun rq : (Fin K → ZMod N) × (Fin N → Fin K → ZMod N) => rq.2 n) ∘
      fun q : Fin K → ZMod N =>
        (q, fun n : Fin N => fun k => if k = θ then q k + ((n : ℕ) : ZMod N) else q k)) =
      ⇑(Equiv.addRight (Pi.single θ ((n : ℕ) : ZMod N))) := by
    funext q k
    by_cases hk : k = θ
    · subst hk; simp
    · simp [hk]
  rw [hfun, Cslib.Probability.PMF.uniformOfFintype_map_equiv]

/-- **Privacy of the Tian–Sun–Chen scheme.** -/
theorem tscScheme_isPrivate (N K : ℕ) [NeZero N] : (tscScheme N K).IsPrivate := by
  rw [Scheme.isPrivate_iff]
  intro n θ θ'
  rw [tscScheme_eval_serverQuery, tscScheme_eval_serverQuery]

/-- **Correctness of the Tian–Sun–Chen scheme.** -/
theorem tscScheme_isCorrect (N K : ℕ) [NeZero N] : (tscScheme N K).IsCorrect := by
  classical
  rw [Scheme.isCorrect_iff]
  intro W θ r q hrq
  rw [tscScheme_eval_query, PMF.support_map] at hrq
  obtain ⟨q₀, -, hq₀⟩ := hrq
  simp only [Prod.mk.injEq] at hq₀
  obtain ⟨rfl, rfl⟩ := hq₀
  funext j
  change ((tscScheme N K).answer _ W _).getD 0 - ((tscScheme N K).answer _ W _).getD 0 = _
  rw [tscScheme_answer_getD, tscScheme_answer_getD, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single θ]
  · simp only [↓reduceIte, ZMod.natCast_zmod_val, add_sub_cancel, add_neg_cancel,
      tscExt_natCast_succ, tscExt_zero, sub_zero]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ θ) h

/-- At a nonzero query, the sum of the extended messages of a uniformly random database is
uniform on `ZMod N`, so its entropy is `log N`. -/
theorem tsc_entropy_sum_tscExt {t : Fin K → ZMod N} (ht : t ≠ 0) :
    discreteEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin K → Fin (N - 1) → ZMod N))
      (fun W => ∑ k : Fin K, tscExt W k (t k)) = Real.log N := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t k₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact ht (funext h)
  have hval : (t k₀).val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  set j₀ : Fin (N - 1) := ⟨(t k₀).val - 1, by have := ZMod.val_lt (t k₀); omega⟩ with hj₀
  have hshift : ∀ (c : ZMod N) (W : Fin K → Fin (N - 1) → ZMod N),
      ∑ k : Fin K, tscExt (W + Pi.single k₀ (Pi.single j₀ c)) k (t k) =
        ∑ k : Fin K, tscExt W k (t k) + c := by
    intro c W
    have hterm : ∀ k, tscExt (W + Pi.single k₀ (Pi.single j₀ c)) k (t k) =
        tscExt W k (t k) + if k = k₀ then c else 0 := by
      intro k
      by_cases hk : k = k₀
      · subst hk
        unfold tscExt
        simp only [hval, ↓reduceDIte]
        simp [hj₀]
      · unfold tscExt
        split_ifs <;> simp [hk]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have h := discreteCondEntropy_eq_log_card_of_invariant
    (Cslib.Probability.PMF.uniformOfFintype (Fin K → Fin (N - 1) → ZMod N))
    (fun W => ∑ k : Fin K, tscExt W k (t k)) (fun _ => ()) fun x x' => by
      refine ⟨fun W => W + Pi.single k₀ (Pi.single j₀ (x - x')), ?_, fun W => ⟨rfl, ?_⟩⟩
      · exact Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight _)
      · simp only [hshift]
        constructor <;> intro h <;> linear_combination h
  rwa [discreteCondEntropy_const_right, ZMod.card] at h

/-- The entropy of one server's answer to a fixed query, over a uniformly random database. -/
theorem tsc_entropy_answer (n : Fin N) (t : Fin K → ZMod N) :
    discreteEntropy (Cslib.Probability.PMF.uniformOfFintype (Fin K → Fin (N - 1) → ZMod N))
      (fun W => (tscScheme N K).answer n W t) = if t = 0 then 0 else Real.log N := by
  split_ifs with ht
  · subst ht
    have : (fun W => (tscScheme N K).answer n W 0) = fun _ => none :=
      funext fun W => (tscScheme_answer_eq_none_iff n W 0).mpr rfl
    rw [this, discreteEntropy_const]
  · have hfun : (fun W => (tscScheme N K).answer n W t) =
        some ∘ (fun W => ∑ k : Fin K, tscExt W k (t k)) := by
      funext W
      change (if t = 0 then none else some _) = _
      simp only [ht, ↓reduceIte, Function.comp_apply]
    rw [hfun]
    apply le_antisymm
    · rw [← tsc_entropy_sum_tscExt ht]
      exact discreteEntropy_comp_le _ _ _
    · have h := discreteEntropy_comp_le
        (Cslib.Probability.PMF.uniformOfFintype (Fin K → Fin (N - 1) → ZMod N))
        (fun o : Option (ZMod N) => o.getD 0) (some ∘ fun W => ∑ k : Fin K, tscExt W k (t k))
      rw [show ((fun o : Option (ZMod N) => o.getD 0) ∘
        (some ∘ fun W : Fin K → Fin (N - 1) → ZMod N => ∑ k : Fin K, tscExt W k (t k))) =
        (fun W => ∑ k : Fin K, tscExt W k (t k)) from rfl, tsc_entropy_sum_tscExt ht] at h
      exact h

private lemma tsc_uniform_toReal (t : Fin K → ZMod N) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin K → ZMod N) t).toReal = ((N : ℝ)⁻¹) ^ K := by
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_fun, ZMod.card, Fintype.card_fin]
  push_cast
  rw [inv_pow]

private lemma tsc_sum_ite_zero (c : ℝ) :
    ∑ t : Fin K → ZMod N, ((N : ℝ)⁻¹) ^ K * (if t = 0 then 0 else c) =
      (1 - ((N : ℝ)⁻¹) ^ K) * c := by
  classical
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsplit : ∀ t : Fin K → ZMod N, (if t = 0 then (0 : ℝ) else c) =
      c - if t = 0 then c else 0 := by
    intro t; split_ifs <;> ring
  rw [← Finset.mul_sum, Finset.sum_congr rfl fun t _ => hsplit t, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_ite_eq', Finset.card_univ,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  simp only [Finset.mem_univ, ↓reduceIte]
  push_cast
  rw [inv_pow]
  field_simp

/-- Each server's download term of the Tian–Sun–Chen scheme is `(1 - N^{-K}) log N`. -/
theorem tsc_condEntropy_answer_given_query (n : Fin N) (θ : Fin K) :
    discreteCondEntropy (pirJointPMF (tscScheme N K) θ) (pirAnswerRV (tscScheme N K) n)
      (fun ω => ω.2.2 n) = (1 - ((N : ℝ)⁻¹) ^ K) * Real.log N := by
  rw [pir_condEntropy_answer_given_query_formula, tscScheme_eval_serverQuery]
  simp_rw [tsc_entropy_answer, tsc_uniform_toReal]
  exact tsc_sum_ite_zero _

/-- **Exact entropy download** of the Tian–Sun–Chen scheme: `N (1 - N^{-K}) log N`. -/
theorem pirEntropyDownload_tscScheme (θ : Fin K) :
    pirEntropyDownload (tscScheme N K) θ = (N : ℝ) * (1 - ((N : ℝ)⁻¹) ^ K) * Real.log N := by
  rw [pirEntropyDownload_def]
  simp_rw [tsc_condEntropy_answer_given_query]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Capacity achievement** (Tian–Sun–Chen): the scheme with `L = N - 1` symbols per message
attains the Sun–Jafar capacity. -/
theorem tscScheme_achieves_capacity (hN : 2 ≤ N) (θ : Fin K) :
    Real.log (Fintype.card (Fin (N - 1) → ZMod N)) / pirEntropyDownload (tscScheme N K) θ =
      pirCapacity N K := by
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Fin.pos θ).ne'
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hden := pir_one_sub_inv_pow_pos hN hK
  have hNr : (N : ℝ) ≠ 0 := by positivity
  rw [pirEntropyDownload_tscScheme, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, pirCapacity_def]
  field_simp

/-- The expected number of `ZMod N` symbols downloaded by the Tian–Sun–Chen scheme: a server
sends nothing for the zero query and one symbol otherwise. -/
noncomputable def tscExpectedSymbolDownload (N K : ℕ) [NeZero N] (θ : Fin K) : ℝ :=
  ∑ n : Fin N, ∑ ω, ((pirJointPMF (tscScheme N K) θ) ω).toReal *
    (if pirAnswerRV (tscScheme N K) n ω = none then 0 else 1)

theorem tscExpectedSymbolDownload_eq (θ : Fin K) :
    tscExpectedSymbolDownload N K θ = (N : ℝ) * (1 - ((N : ℝ)⁻¹) ^ K) := by
  classical
  have hn : ∀ n : Fin N, ∑ ω, ((pirJointPMF (tscScheme N K) θ) ω).toReal *
      (if pirAnswerRV (tscScheme N K) n ω = none then (0 : ℝ) else 1) =
      1 - ((N : ℝ)⁻¹) ^ K := by
    intro n
    have h := sum_map_toReal_mul (pirJointPMF (tscScheme N K) θ) (fun ω => ω.2.2 n)
      (fun t => if t = 0 then (0 : ℝ) else 1)
    rw [pirJointPMF_map_serverQuery, tscScheme_eval_serverQuery] at h
    simp_rw [tsc_uniform_toReal, tsc_sum_ite_zero, mul_one] at h
    rw [h]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [pirAnswerRV_eq, tscScheme_answer_eq_none_iff]
  rw [tscExpectedSymbolDownload]
  simp_rw [hn]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The symbol rate `(N - 1) / D` of the Tian–Sun–Chen scheme equals the capacity. -/
theorem tscScheme_symbolRate_eq_pirCapacity (hN : 2 ≤ N) (θ : Fin K) :
    ((N : ℝ) - 1) / tscExpectedSymbolDownload N K θ = pirCapacity N K := by
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (Fin.pos θ).ne'
  have hden := pir_one_sub_inv_pow_pos hN hK
  have hNr : (N : ℝ) ≠ 0 := by positivity
  rw [tscExpectedSymbolDownload_eq, pirCapacity_def]
  field_simp

end TianSunChen

/-! ### Non-vacuity: two servers and two one-bit messages -/

/-- **Exact tightness witness** for `N = K = 2` (`L = 1` bit over `ZMod 2`): the Tian–Sun–Chen
scheme is correct and private, the capacity is `2/3`, the expected download is `3/2` symbols, and
the entropy rate `log 2 / D` equals the capacity, so `sunJafar_converse_rate` is attained. -/
theorem tscScheme_two_two_witness :
    (tscScheme 2 2).IsCorrect ∧ (tscScheme 2 2).IsPrivate ∧ pirCapacity 2 2 = 2 / 3 ∧
      tscExpectedSymbolDownload 2 2 0 = 3 / 2 ∧
      Real.log 2 / pirEntropyDownload (tscScheme 2 2) 0 = 2 / 3 := by
  have hC : pirCapacity 2 2 = 2 / 3 := by rw [pirCapacity_def]; norm_num
  refine ⟨tscScheme_isCorrect 2 2, tscScheme_isPrivate 2 2, hC, ?_, ?_⟩
  · rw [tscExpectedSymbolDownload_eq]; norm_num
  · have h := tscScheme_achieves_capacity (N := 2) (K := 2) le_rfl 0
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, hC] at h
    simpa using h

end PaperLib.InformationTheory.Cryptography.PIR
