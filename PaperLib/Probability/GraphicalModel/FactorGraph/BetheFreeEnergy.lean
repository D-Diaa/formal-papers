/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GraphicalModel.FactorGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Bethe Free Energy, Paramagnetic Fixed Point, and Acyclic Exactness

Message-difference Bethe free energy theory for binary spin factor graphs with arbitrary
variable biases $\theta : V \to \mathbb{R}$ and multi-body factor couplings
$\tau : F \to \mathbb{R}$ (in hyperbolic-tangent coordinates), together with its specialization
to binary parity-check factor graphs $(r : F \to \mathrm{ZMod}\ 2,\, w : \mathbb{R})$, proved
entirely under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.zmodSpin`: $\{+1, -1\}$-valued spin map on `ZMod 2`.
- `PaperLib.ProbabilityTheory.tauTanhFactorToVar`,
  `PaperLib.ProbabilityTheory.tauTanhVarToFactor`: hyperbolic-tangent belief propagation message
  updates for arbitrary factor couplings `τ` and variable biases `θ`.
- `PaperLib.ProbabilityTheory.factorBethePartition`,
  `PaperLib.ProbabilityTheory.varBethePartition`,
  `PaperLib.ProbabilityTheory.edgeBethePartition`,
  `PaperLib.ProbabilityTheory.betheFreeEnergy`: local factor, variable, and edge Bethe partition
  contributions and the message-difference Bethe free energy functional for `(θ, τ)` spin factor
  graphs.
- `PaperLib.ProbabilityTheory.tauPartition`: normalized spin factor-graph partition function
  $Z_\tau(G, \theta, \tau)$.
- `PaperLib.ProbabilityTheory.parityFactorBethePartition`,
  `PaperLib.ProbabilityTheory.parityBetheFreeEnergy`: binary parity-check specialization for
  syndrome `r : F → ZMod 2` and penalty weight `w : ℝ`.

## Main results

- `PaperLib.ProbabilityTheory.tauTanhVarToFactor_tauTanhFactorToVar_zero`,
  `PaperLib.ProbabilityTheory.betheFreeEnergy_zero`: paramagnetic zero-message fixed point and
  coupling-independent Bethe free energy at `θ = 0` whenever every factor has degree `≥ 2`.
- `PaperLib.ProbabilityTheory.tauTanhVarToFactor_tauTanhFactorToVar_zero_eq`,
  `PaperLib.ProbabilityTheory.not_tauFixedPoint_zero_of_factorNbrs_card_eq_one`: instability of
  the paramagnetic zero configuration in the presence of a nonzero degree-1 factor.
- `PaperLib.ProbabilityTheory.tauPartition_pos`,
  `PaperLib.ProbabilityTheory.tauPartition_mul_prod_edge_eq_of_isAcyclic`,
  `PaperLib.ProbabilityTheory.neg_betheFreeEnergy_eq_log_tauPartition_of_isAcyclic`,
  `PaperLib.ProbabilityTheory.exists_tauBPFixedPoint_of_isAcyclic`: positivity, multiplicative
  Bethe factorization, logarithmic exactness $-F_{\mathrm{Bethe}} = \log Z_\tau$, and existence
  of belief propagation fixed points on finite acyclic factor graphs for all `|θ v| < 1`,
  `|τ a| < 1`.
- `PaperLib.ProbabilityTheory.tanhVarToFactor_tanhFactorToVar_zero`,
  `PaperLib.ProbabilityTheory.parityBetheFreeEnergy_zero`,
  `PaperLib.ProbabilityTheory.exists_tanhVarToFactor_tanhFactorToVar_zero_ne_zero`,
  `PaperLib.ProbabilityTheory.not_fixedPoint_zero_of_factorNbrs_card_eq_one`,
  `PaperLib.ProbabilityTheory.neg_parityBetheFreeEnergy_eq_log_factorPartition_of_isAcyclic`,
  `PaperLib.ProbabilityTheory.exists_bpFixedPoint_of_isAcyclic`: parity-check specialization
  corollaries.

## References

- M. J. Wainwright and M. I. Jordan, *Graphical Models, Exponential Families, and Variational
  Inference*, Foundations and Trends in Machine Learning 1(1–2), 1–305 (2008),
  DOI:10.1561/2200000001.
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., De Gruyter (2011),
  DOI:10.1515/9783110250329.

## Tags

factor graph, Bethe free energy, belief propagation, Ising model, paramagnetic fixed point,
acyclic graphical model
-/

public section

open ProbabilityTheory
open scoped BigOperators

namespace PaperLib.ProbabilityTheory

/-! ### 1. Spin Representation and General `(θ, τ)` Bethe Functional -/

section SpinAndBetheDefs

variable {V F : Type*}

/-- Binary spin encoding $\sigma : \mathrm{ZMod}\ 2 \to \mathbb{R}$ mapping `0 ↦ 1` and
`1 ↦ -1`. -/
@[expose] def zmodSpin (b : ZMod 2) : ℝ :=
  if b = 0 then 1 else -1

/-- Spin value at `0 : ZMod 2`. -/
@[simp] lemma zmodSpin_zero : zmodSpin 0 = 1 := rfl

/-- Spin value at `1 : ZMod 2`. -/
@[simp] lemma zmodSpin_one : zmodSpin 1 = -1 := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmodSpin, h10]

private lemma zmodTwo_eq_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 :=
  match s with | ⟨0, _⟩ => .inl rfl | ⟨1, _⟩ => .inr rfl

private lemma sum_zmodTwo (g : ZMod 2 → ℝ) : (∑ b : ZMod 2, g b) = g 0 + g 1 := by
  have hz : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rw [hz, Finset.sum_pair h01]

/-- Multiplicativity of `zmodSpin` with respect to addition in `ZMod 2`. -/
lemma zmodSpin_add (x y : ZMod 2) : zmodSpin (x + y) = zmodSpin x * zmodSpin y := by
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one y with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11, zmodSpin_zero, zmodSpin_one]; norm_num

/-- `zmodSpin` converts a finite `ZMod 2`-sum into a product of spins. -/
lemma zmodSpin_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmodSpin (∑ i ∈ s, f i) = ∏ i ∈ s, zmodSpin (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodSpin_add, ih]

private lemma abs_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    calc |f i| * |∏ j ∈ s, f j|
        ≤ 1 * 1 := mul_le_mul (hf i (Finset.mem_insert_self i s))
          (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- General factor-to-variable hyperbolic-tangent belief propagation update for arbitrary factor
couplings `τ : F → ℝ`:
$\widehat{d}_{a \to v} = \tau_a \prod_{v' \in \partial a \setminus \{v\}} d_{v' \to a}$. -/
@[expose] noncomputable def tauTanhFactorToVar (G : FactorGraph V F) [DecidableEq V]
    (τ : F → ℝ) (dVar : V → F → ℝ) (a : F) (v : V) : ℝ :=
  τ a * ∏ v' ∈ (G.factorNbrs a).erase v, dVar v' a

/-- Definitional formula for `tauTanhFactorToVar`. -/
lemma tauTanhFactorToVar_def (G : FactorGraph V F) [DecidableEq V] (τ : F → ℝ)
    (dVar : V → F → ℝ) (a : F) (v : V) :
    tauTanhFactorToVar G τ dVar a v = τ a * ∏ v' ∈ (G.factorNbrs a).erase v, dVar v' a := rfl

/-- If `|τ a| < 1` and incoming variable messages satisfy `|dVar v' a| ≤ 1`, then
`|tauTanhFactorToVar G τ dVar a v| < 1`. -/
lemma abs_tauTanhFactorToVar_lt_one (G : FactorGraph V F) [DecidableEq V]
    (τ : F → ℝ) (dVar : V → F → ℝ) (a : F) (v : V) (hτ : |τ a| < 1)
    (hd : ∀ v' ∈ (G.factorNbrs a).erase v, |dVar v' a| ≤ 1) :
    |tauTanhFactorToVar G τ dVar a v| < 1 := by
  rw [tauTanhFactorToVar_def, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (abs_prod_le_one ((G.factorNbrs a).erase v) (fun v' ↦ dVar v' a) hd)).trans_lt hτ

/-- General variable-to-factor hyperbolic-tangent belief propagation update with variable biases
`θ : V → ℝ`:
$d_{v \to a} = \tanh\bigl(\mathrm{artanh}(\theta_v) +
\sum_{a' \in \partial v \setminus \{a\}} \mathrm{artanh}(\widehat{d}_{a' \to v})\bigr)$. -/
@[expose] noncomputable def tauTanhVarToFactor (G : FactorGraph V F) [DecidableEq F]
    (θ : V → ℝ) (dFac : F → V → ℝ) (v : V) (a : F) : ℝ :=
  Real.tanh (Real.artanh (θ v) + ∑ a' ∈ (G.varNbrs v).erase a, Real.artanh (dFac a' v))

/-- Definitional formula for `tauTanhVarToFactor`. -/
lemma tauTanhVarToFactor_def (G : FactorGraph V F) [DecidableEq F] (θ : V → ℝ)
    (dFac : F → V → ℝ) (v : V) (a : F) :
    tauTanhVarToFactor G θ dFac v a =
      Real.tanh (Real.artanh (θ v) +
        ∑ a' ∈ (G.varNbrs v).erase a, Real.artanh (dFac a' v)) := rfl

/-- Every `tauTanhVarToFactor` message lies strictly in `(-1, 1)`. -/
lemma abs_tauTanhVarToFactor_lt_one (G : FactorGraph V F) [DecidableEq F]
    (θ : V → ℝ) (dFac : F → V → ℝ) (v : V) (a : F) :
    |tauTanhVarToFactor G θ dFac v a| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩

/-- At zero variable bias `θ = 0`, `tauTanhVarToFactor` coincides with `tanhVarToFactor`. -/
lemma tauTanhVarToFactor_zero_eq_tanhVarToFactor (G : FactorGraph V F) [DecidableEq F]
    (dFac : F → V → ℝ) (v : V) (a : F) :
    tauTanhVarToFactor G 0 dFac v a = tanhVarToFactor G dFac v a := by
  simp [tauTanhVarToFactor_def, tanhVarToFactor_def]

/-- For `τ = tanhCoupling r w`, `tauTanhFactorToVar` coincides with `tanhFactorToVar`. -/
lemma tauTanhFactorToVar_tanhCoupling_eq (G : FactorGraph V F) [DecidableEq V]
    (r : F → ZMod 2) (w : ℝ) (dVar : V → F → ℝ) (a : F) (v : V) :
    tauTanhFactorToVar G (tanhCoupling r w) dVar a v = tanhFactorToVar G r w dVar a v := rfl

/-- Factor local Bethe partition contribution
$Z_a^\tau(d) = 1 + \tau_a \prod_{v \in \partial a} d_{v \to a}$ for arbitrary factor couplings
`τ : F → ℝ`. -/
@[expose] noncomputable def factorBethePartition (G : FactorGraph V F) (τ : F → ℝ)
    (dVar : V → F → ℝ) (a : F) : ℝ :=
  1 + τ a * ∏ v ∈ G.factorNbrs a, dVar v a

/-- Definitional formula for `factorBethePartition`. -/
lemma factorBethePartition_def (G : FactorGraph V F) (τ : F → ℝ)
    (dVar : V → F → ℝ) (a : F) :
    factorBethePartition G τ dVar a = 1 + τ a * ∏ v ∈ G.factorNbrs a, dVar v a := rfl

/-- Strict positivity of `factorBethePartition G τ dVar a` whenever `|τ a| < 1` and
`|dVar v a| ≤ 1` for all `v ∈ G.factorNbrs a`. -/
lemma factorBethePartition_pos (G : FactorGraph V F) (τ : F → ℝ) (dVar : V → F → ℝ) (a : F)
    (hτ : |τ a| < 1) (hd : ∀ v ∈ G.factorNbrs a, |dVar v a| ≤ 1) :
    0 < factorBethePartition G τ dVar a := by
  rw [factorBethePartition_def]
  have hlt : |τ a * ∏ v ∈ G.factorNbrs a, dVar v a| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (abs_prod_le_one (G.factorNbrs a) (fun v ↦ dVar v a) hd)).trans_lt hτ
  linarith [(abs_lt.mp hlt).1]

/-- Variable local Bethe partition contribution
$Z_v^\theta(\widehat{d}) = 2^{-|\partial v|}\big((1 + \theta_v)
\prod_{a \in \partial v} (1 + \widehat{d}_{a \to v}) +
(1 - \theta_v) \prod_{a \in \partial v} (1 - \widehat{d}_{a \to v})\big)$ for arbitrary
variable biases `θ : V → ℝ`. -/
@[expose] noncomputable def varBethePartition (G : FactorGraph V F) (θ : V → ℝ)
    (dFac : F → V → ℝ) (v : V) : ℝ :=
  ((1 + θ v) * (∏ a ∈ G.varNbrs v, (1 + dFac a v)) +
      (1 - θ v) * (∏ a ∈ G.varNbrs v, (1 - dFac a v))) /
    (2 : ℝ) ^ (G.varNbrs v).card

/-- Definitional formula for `varBethePartition`. -/
lemma varBethePartition_def (G : FactorGraph V F) (θ : V → ℝ) (dFac : F → V → ℝ) (v : V) :
    varBethePartition G θ dFac v =
      ((1 + θ v) * (∏ a ∈ G.varNbrs v, (1 + dFac a v)) +
          (1 - θ v) * (∏ a ∈ G.varNbrs v, (1 - dFac a v))) /
        (2 : ℝ) ^ (G.varNbrs v).card := rfl

/-- Edge local Bethe partition contribution
$Z_{va}(d, \widehat{d}) = \frac{1 + d_{v \to a} \widehat{d}_{a \to v}}{2}$. -/
@[expose] noncomputable def edgeBethePartition (dVar : V → F → ℝ) (dFac : F → V → ℝ)
    (v : V) (a : F) : ℝ :=
  (1 + dVar v a * dFac a v) / 2

/-- Definitional formula for `edgeBethePartition`. -/
lemma edgeBethePartition_def (dVar : V → F → ℝ) (dFac : F → V → ℝ) (v : V) (a : F) :
    edgeBethePartition dVar dFac v a = (1 + dVar v a * dFac a v) / 2 := rfl

/-- Message-difference Bethe free energy functional $F_{\mathrm{Bethe}}(G, \theta, \tau, d,
\widehat{d})$ for arbitrary variable biases `θ : V → ℝ` and factor couplings `τ : F → ℝ`. -/
@[expose] noncomputable def betheFreeEnergy [Fintype V] [Fintype F] (G : FactorGraph V F)
    (θ : V → ℝ) (τ : F → ℝ) (dVar : V → F → ℝ) (dFac : F → V → ℝ) : ℝ :=
  - (∑ a : F, Real.log (factorBethePartition G τ dVar a)) -
    (∑ v : V, Real.log (varBethePartition G θ dFac v)) +
    ∑ a : F, ∑ v ∈ G.factorNbrs a, Real.log (edgeBethePartition dVar dFac v a)

/-- Definitional formula for `betheFreeEnergy`. -/
lemma betheFreeEnergy_def [Fintype V] [Fintype F] (G : FactorGraph V F) (θ : V → ℝ)
    (τ : F → ℝ) (dVar : V → F → ℝ) (dFac : F → V → ℝ) :
    betheFreeEnergy G θ τ dVar dFac =
      - (∑ a : F, Real.log (factorBethePartition G τ dVar a)) -
        (∑ v : V, Real.log (varBethePartition G θ dFac v)) +
        ∑ a : F, ∑ v ∈ G.factorNbrs a, Real.log (edgeBethePartition dVar dFac v a) := rfl

/-- Normalized partition function of a binary spin factor graph with variable biases `θ : V → ℝ`
and multi-body factor couplings `τ : F → ℝ`:
$Z_\tau(G, \theta, \tau) = \sum_{u : V \to \mathrm{ZMod}\ 2}
\bigl(\prod_{v \in V} (1 + \theta_v \sigma(u_v))\bigr)
\bigl(\prod_{a \in F} (1 + \tau_a \prod_{v \in \partial a} \sigma(u_v))\bigr)$. -/
@[expose] noncomputable def tauPartition [Fintype V] [Fintype F] [DecidableEq V]
    (G : FactorGraph V F) (θ : V → ℝ) (τ : F → ℝ) : ℝ :=
  ∑ u : V → ZMod 2,
    (∏ v : V, (1 + θ v * zmodSpin (u v))) *
      (∏ a : F, (1 + τ a * ∏ v ∈ G.factorNbrs a, zmodSpin (u v)))

/-- Definitional formula for `tauPartition`. -/
lemma tauPartition_def [Fintype V] [Fintype F] [DecidableEq V] (G : FactorGraph V F)
    (θ : V → ℝ) (τ : F → ℝ) :
    tauPartition G θ τ =
      ∑ u : V → ZMod 2,
        (∏ v : V, (1 + θ v * zmodSpin (u v))) *
          (∏ a : F, (1 + τ a * ∏ v ∈ G.factorNbrs a, zmodSpin (u v))) := rfl

/-- Strict positivity of `tauPartition G θ τ` whenever `|θ v| < 1` for all `v` and
`|τ a| < 1` for all `a`. -/
theorem tauPartition_pos [Fintype V] [Fintype F] [DecidableEq V]
    (G : FactorGraph V F) {θ : V → ℝ} {τ : F → ℝ}
    (hθ : ∀ v, |θ v| < 1) (hτ : ∀ a, |τ a| < 1) :
    0 < tauPartition G θ τ := by
  rw [tauPartition_def]
  have hspin_abs : ∀ b : ZMod 2, |zmodSpin b| ≤ 1 := fun b ↦ by
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> simp
  refine Finset.sum_pos (fun u _ ↦ mul_pos
    (Finset.prod_pos fun v _ ↦ ?_) (Finset.prod_pos fun a _ ↦ ?_)) Finset.univ_nonempty
  · have hlt : |θ v * zmodSpin (u v)| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hspin_abs (u v))).trans_lt (hθ v)
    linarith [(abs_lt.mp hlt).1]
  · exact factorBethePartition_pos G τ (fun v _ ↦ zmodSpin (u v)) a (hτ a) fun v _ ↦ hspin_abs _

end SpinAndBetheDefs

/-! ### 2. Paramagnetic Fixed Point and Degree-1 Instability for General Couplings -/

section ParamagneticAndInstability

variable {V F : Type*}

private lemma tauTanhFactorToVar_zero_of_two_le [DecidableEq V] (G : FactorGraph V F)
    (τ : F → ℝ) {a : F} (hdeg : 2 ≤ (G.factorNbrs a).card) (v : V) :
    tauTanhFactorToVar G τ (fun _ _ ↦ 0) a v = 0 := by
  rw [tauTanhFactorToVar_def]
  have hne : ((G.factorNbrs a).erase v).Nonempty := by
    rw [← Finset.card_pos]
    by_cases hv : v ∈ G.factorNbrs a
    · rw [Finset.card_erase_of_mem hv]; omega
    · rw [Finset.erase_eq_of_notMem hv]; omega
  obtain ⟨v', hv'⟩ := hne
  rw [Finset.prod_eq_zero hv' rfl, mul_zero]

/-- **Paramagnetic fixed point (general couplings)**: at zero variable bias `θ = 0`, if every
factor has degree `≥ 2`, then for any couplings `τ : F → ℝ` the zero message configuration
`dVar ≡ 0` is a fixed point of `tauTanhVarToFactor G 0 (tauTanhFactorToVar G τ ·)`. -/
theorem tauTanhVarToFactor_tauTanhFactorToVar_zero [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (τ : F → ℝ)
    (hdeg : ∀ a : F, 2 ≤ (G.factorNbrs a).card) (v : V) (a : F) :
    tauTanhVarToFactor G 0 (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) v a = 0 := by
  have hdFac : ∀ a' : F, tauTanhFactorToVar G τ (fun _ _ ↦ 0) a' v = 0 :=
    fun a' ↦ tauTanhFactorToVar_zero_of_two_le G τ (hdeg a') v
  simp [tauTanhVarToFactor_def, hdFac]

/-- **Paramagnetic Bethe free energy (general couplings)**: at zero variable bias `θ = 0`, if
every factor has degree `≥ 2`, then for any couplings `τ : F → ℝ` every local factor Bethe
partition equals `1` and the Bethe free energy at `dVar ≡ 0` equals
`-(Fintype.card V : ℝ) * Real.log 2`, independent of `τ`. -/
theorem betheFreeEnergy_zero [Fintype V] [Fintype F] [DecidableEq V]
    (G : FactorGraph V F) (τ : F → ℝ)
    (hdeg : ∀ a : F, 2 ≤ (G.factorNbrs a).card) :
    (∀ a : F, factorBethePartition G τ (fun _ _ ↦ 0) a = 1) ∧
    betheFreeEnergy G 0 τ (fun _ _ ↦ 0) (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) =
      -(Fintype.card V : ℝ) * Real.log 2 := by
  have hterm : ∀ a : F, factorBethePartition G τ (fun _ _ ↦ 0) a = 1 := fun a ↦ by
    rw [factorBethePartition_def]
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := hdeg a; omega : 0 < (G.factorNbrs a).card)
    rw [Finset.prod_eq_zero hv rfl, mul_zero, add_zero]
  refine ⟨hterm, ?_⟩
  have hdFac : ∀ a v, tauTanhFactorToVar G τ (fun _ _ ↦ 0) a v = 0 :=
    fun a v ↦ tauTanhFactorToVar_zero_of_two_le G τ (hdeg a) v
  have hF : ∑ a : F, Real.log (factorBethePartition G τ (fun _ _ ↦ 0) a) = 0 := by
    simp [hterm]
  have hV : ∑ v : V, Real.log (varBethePartition G 0 (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) v) =
      (Fintype.card V : ℝ) * Real.log 2 -
        (∑ v : V, ((G.varNbrs v).card : ℝ)) * Real.log 2 := by
    have htermV : ∀ v : V,
        Real.log (varBethePartition G 0 (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) v) =
          Real.log 2 - ((G.varNbrs v).card : ℝ) * Real.log 2 := fun v ↦ by
      simp only [varBethePartition_def, Pi.zero_apply, hdFac, add_zero, sub_zero,
        Finset.prod_const_one, one_mul]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.log_div (by norm_num) (by positivity),
        Real.log_pow]
    simp_rw [htermV, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.sum_mul]
  have hE : (∑ a : F, ∑ v ∈ G.factorNbrs a,
        Real.log (edgeBethePartition (fun _ _ ↦ 0)
          (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) v a)) =
      -(∑ a : F, ((G.factorNbrs a).card : ℝ)) * Real.log 2 := by
    have htermE : ∀ v a, Real.log (edgeBethePartition (fun _ _ ↦ 0)
          (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) v a) = -Real.log 2 :=
      fun v a ↦ by simp [edgeBethePartition_def, hdFac]
    simp_rw [htermE, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    ring
  have hhand : (∑ v : V, ((G.varNbrs v).card : ℝ)) = ∑ a : F, ((G.factorNbrs a).card : ℝ) := by
    exact_mod_cast G.sum_card_varNbrs_eq_sum_card_factorNbrs
  rw [betheFreeEnergy_def, hF, hV, hE, hhand]
  ring

/-- **Degree-1 instability (exact update formula)**: if a factor `a` has unique neighbor `v₀` with
`|τ a| < 1`, and `v₀` has another neighbor `a₁ ≠ a` whose remaining incident factors
`a' ≠ a, a₁` all have degree `≥ 2`, then at zero bias `θ = 0` and zero messages `dVar ≡ 0`,
the updated message at `(v₀, a₁)` equals `τ a`. -/
theorem tauTanhVarToFactor_tauTanhFactorToVar_zero_eq [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (τ : F → ℝ) {a a₁ : F} {v₀ : V}
    (hτ : |τ a| < 1) (ha : G.factorNbrs a = {v₀}) (hne : a₁ ≠ a)
    (hdeg : ∀ a' ∈ G.varNbrs v₀, a' ≠ a → a' ≠ a₁ → 2 ≤ (G.factorNbrs a').card) :
    tauTanhVarToFactor G 0 (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) v₀ a₁ = τ a := by
  rw [tauTanhVarToFactor_def, Pi.zero_apply, Real.artanh_zero, zero_add]
  have ha_mem : a ∈ (G.varNbrs v₀).erase a₁ :=
    Finset.mem_erase.mpr
      ⟨hne.symm, (G.mem_varNbrs_iff v₀ a).mpr (ha ▸ Finset.mem_singleton_self v₀)⟩
  rw [← Finset.add_sum_erase _ _ ha_mem]
  have hrest : ∑ a' ∈ ((G.varNbrs v₀).erase a₁).erase a,
      Real.artanh (tauTanhFactorToVar G τ (fun _ _ ↦ 0) a' v₀) = 0 := by
    refine Finset.sum_eq_zero fun a' ha' ↦ ?_
    rcases Finset.mem_erase.mp ha' with ⟨ha'a, ha'1⟩
    rcases Finset.mem_erase.mp ha'1 with ⟨ha'a₁, ha'v₀⟩
    rw [tauTanhFactorToVar_zero_of_two_le G τ (hdeg a' ha'v₀ ha'a ha'a₁) v₀, Real.artanh_zero]
  have ha_val : tauTanhFactorToVar G τ (fun _ _ ↦ 0) a v₀ = τ a := by
    rw [tauTanhFactorToVar_def, ha, Finset.erase_singleton, Finset.prod_empty, mul_one]
  rw [hrest, add_zero, ha_val, Real.tanh_artanh (abs_lt.mp hτ)]

/-- Whenever a factor `a` has degree `1` (`G.factorNbrs a = {v₀}`) with `|τ a| < 1` and
`τ a ≠ 0`, and `v₀` has degree `≥ 2` with all other incident factors having degree `≥ 2`,
the zero configuration `dVar ≡ 0` is not a BP fixed point at `θ = 0`. -/
theorem not_tauFixedPoint_zero_of_factorNbrs_card_eq_one [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (τ : F → ℝ) {a : F} {v₀ : V}
    (hτ : |τ a| < 1) (hτ₀ : τ a ≠ 0) (ha : G.factorNbrs a = {v₀})
    (hv₀ : 2 ≤ (G.varNbrs v₀).card)
    (hdeg : ∀ a' ∈ G.varNbrs v₀, a' ≠ a → 2 ≤ (G.factorNbrs a').card) :
    (fun v' a' ↦ tauTanhVarToFactor G 0 (tauTanhFactorToVar G τ (fun _ _ ↦ 0)) v' a') ≠
      (fun _ _ ↦ 0) := by
  have ha_v₀ : a ∈ G.varNbrs v₀ :=
    (G.mem_varNbrs_iff v₀ a).mpr (ha ▸ Finset.mem_singleton_self v₀)
  obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha_v₀]; omega :
    0 < ((G.varNbrs v₀).erase a).card)
  rcases Finset.mem_erase.mp ha₁ with ⟨hne, _⟩
  intro heq
  have h0 := congrFun (congrFun heq v₀) a₁
  rw [tauTanhVarToFactor_tauTanhFactorToVar_zero_eq G τ hτ ha hne
    (fun a' ha' hne' _ ↦ hdeg a' ha' hne')] at h0
  exact hτ₀ h0

end ParamagneticAndInstability

/-! ### 3. Acyclic Factor Graph Exactness and Fixed-Point Existence -/

section TreeExactness

private lemma exists_degree_le_one_of_isAcyclic {W : Type*} [Fintype W] [Nonempty W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.IsAcyclic) :
    ∃ x : W, H.degree x ≤ 1 := by
  by_contra! hgt
  have hsum : 2 * Fintype.card W ≤ ∑ x : W, H.degree x := by
    calc 2 * Fintype.card W = ∑ _x : W, 2 := by simp [mul_comm]
      _ ≤ ∑ x : W, H.degree x := Finset.sum_le_sum fun x _ ↦ hgt x
  have hedge := H.sum_degrees_eq_twice_card_edges
  have hacyc := hH.ncard_edgeSet_add_one_le_card
  have heq : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← Set.ncard_coe_finset H.edgeFinset]; congr 1; ext e; exact SimpleGraph.mem_edgeFinset.symm
  rw [heq, Nat.card_eq_fintype_card] at hacyc
  omega

private lemma card_leviGraph_neighborFinset_inl {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) [DecidableRel G.leviGraph.Adj] (v₀ : V) :
    (G.leviGraph.neighborFinset (.inl v₀)).card = (G.varNbrs v₀).card :=
  Finset.card_bij (fun (y : V ⊕ F) hy ↦ match y with
    | .inl _ => False.elim ((G.leviGraph.mem_neighborFinset _ _).mp hy) | .inr a => a)
    (by rintro (v | a) hy
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp hy)
        · exact (G.mem_varNbrs_iff v₀ a).mpr ((G.leviGraph.mem_neighborFinset _ _).mp hy))
    (by rintro (v₁ | a₁) h₁ (v₂ | a₂) h₂ h
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp h₁)
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp h₁)
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp h₂)
        · exact congrArg Sum.inr h)
    (fun a ha ↦ ⟨.inr a, (G.leviGraph.mem_neighborFinset _ _).mpr ((G.mem_varNbrs_iff v₀ a).mp ha),
      rfl⟩)

private lemma card_leviGraph_neighborFinset_inr {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) [DecidableRel G.leviGraph.Adj] (a₀ : F) :
    (G.leviGraph.neighborFinset (.inr a₀)).card = (G.factorNbrs a₀).card :=
  Finset.card_bij (fun (y : V ⊕ F) hy ↦ match y with
    | .inl v => v | .inr _ => False.elim ((G.leviGraph.mem_neighborFinset _ _).mp hy))
    (by rintro (v | a) hy
        · exact (G.leviGraph.mem_neighborFinset _ _).mp hy
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp hy))
    (by rintro (v₁ | a₁) h₁ (v₂ | a₂) h₂ h
        · exact congrArg Sum.inl h
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp h₂)
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp h₁)
        · exact False.elim ((G.leviGraph.mem_neighborFinset _ _).mp h₁))
    (fun v hv ↦ ⟨.inl v, (G.leviGraph.mem_neighborFinset _ _).mpr hv, rfl⟩)

private abbrev removeVar {V F : Type*} [DecidableEq V] (G : FactorGraph V F) (v₀ : V) :
    FactorGraph {v : V // v ≠ v₀} F where
  varNbrs v := G.varNbrs v.val
  factorNbrs a := (G.factorNbrs a).subtype (· ≠ v₀)
  mem_varNbrs_iff v a := by rw [Finset.mem_subtype, G.mem_varNbrs_iff]

private lemma isAcyclic_removeVar {V F : Type*} [DecidableEq V] (G : FactorGraph V F)
    (hG : G.leviGraph.IsAcyclic) (v₀ : V) : (removeVar G v₀).leviGraph.IsAcyclic :=
  hG.comap ⟨Sum.map Subtype.val id, by
      rintro (v | a) (v' | a') h <;> first | exact False.elim h | exact Finset.mem_subtype.mp h⟩
    (Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩)

private abbrev removeFactor {V F : Type*} [DecidableEq F] (G : FactorGraph V F) (a₀ : F) :
    FactorGraph V {a : F // a ≠ a₀} where
  varNbrs v := (G.varNbrs v).subtype (· ≠ a₀)
  factorNbrs a := G.factorNbrs a.val
  mem_varNbrs_iff v a := by rw [Finset.mem_subtype, G.mem_varNbrs_iff]

private lemma isAcyclic_removeFactor {V F : Type*} [DecidableEq F] (G : FactorGraph V F)
    (hG : G.leviGraph.IsAcyclic) (a₀ : F) : (removeFactor G a₀).leviGraph.IsAcyclic :=
  hG.comap ⟨Sum.map id Subtype.val, by
      rintro (v | a) (v' | a') h <;> first | exact False.elim h | exact h⟩
    (Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩)

private lemma exists_low_degree_node_of_isAcyclic {V F : Type*} [Fintype V] [Fintype F]
    (G : FactorGraph V F) (hG : G.leviGraph.IsAcyclic)
    (hne : 0 < Fintype.card V + Fintype.card F) :
    (∃ v₀ : V, (G.varNbrs v₀).card ≤ 1) ∨ (∃ a₀ : F, (G.factorNbrs a₀).card ≤ 1) := by
  classical
  have hne_sum : Nonempty (V ⊕ F) := Fintype.card_pos_iff.mp (by rw [Fintype.card_sum]; omega)
  obtain ⟨x, hxdeg⟩ := exists_degree_le_one_of_isAcyclic G.leviGraph hG
  cases x with
  | inl v₀ => exact .inl ⟨v₀, by
      rw [← card_leviGraph_neighborFinset_inl G v₀, SimpleGraph.card_neighborFinset_eq_degree]
      exact hxdeg⟩
  | inr a₀ => exact .inr ⟨a₀, by
      rw [← card_leviGraph_neighborFinset_inr G a₀, SimpleGraph.card_neighborFinset_eq_degree]
      exact hxdeg⟩

private lemma abs_add_div_one_add_mul_lt_one {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    |(x + y) / (1 + x * y)| < 1 := by
  rcases abs_lt.mp hx with ⟨hx1, hx2⟩
  rcases abs_lt.mp hy with ⟨hy1, hy2⟩
  have h1 : 0 < (1 - x) * (1 - y) := mul_pos (by linarith) (by linarith)
  have h2 : 0 < (1 + x) * (1 + y) := mul_pos (by linarith) (by linarith)
  have hden : 0 < 1 + x * y := by nlinarith
  rw [abs_lt]
  exact ⟨by rw [lt_div_iff₀ hden]; nlinarith, by rw [div_lt_one hden]; nlinarith⟩

private lemma artanh_add_div_one_add_mul {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    Real.artanh ((x + y) / (1 + x * y)) = Real.artanh x + Real.artanh y := by
  have hz := abs_add_div_one_add_mul_lt_one hx hy
  rcases abs_lt.mp hx with ⟨hx1, hx2⟩
  rcases abs_lt.mp hy with ⟨hy1, hy2⟩
  rcases abs_lt.mp hz with ⟨hz1, hz2⟩
  have hden : 1 + x * y ≠ 0 := by nlinarith
  have hx_ne : 1 - x ≠ 0 := by linarith
  have hy_ne : 1 - y ≠ 0 := by linarith
  have hz_ne : 1 - (x + y) / (1 + x * y) ≠ 0 := by linarith
  have hdiv : (1 + (x + y) / (1 + x * y)) / (1 - (x + y) / (1 + x * y)) =
      ((1 + x) / (1 - x)) * ((1 + y) / (1 - y)) := by
    rw [div_mul_div_comm, div_eq_div_iff hz_ne (mul_ne_zero hx_ne hy_ne)]; field_simp; ring
  have hexp : Real.exp (2 * Real.artanh ((x + y) / (1 + x * y))) =
      Real.exp (2 * (Real.artanh x + Real.artanh y)) := by
    rw [mul_add, Real.exp_add, two_mul, Real.exp_add, Real.exp_artanh ⟨hz1, hz2⟩,
      ← sq, Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), hdiv,
      two_mul, Real.exp_add, Real.exp_artanh ⟨hx1, hx2⟩, ← sq,
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),
      two_mul, Real.exp_add, Real.exp_artanh ⟨hy1, hy2⟩, ← sq,
      Real.sq_sqrt (div_nonneg (by linarith) (by linarith))]
  linarith [Real.exp_injective hexp]

private lemma card_subtype_compl_add_one {W : Type*} [Fintype W] [DecidableEq W] (w₀ : W) :
    Fintype.card {w : W // w ≠ w₀} + 1 = Fintype.card W := by
  have h := Fintype.card_subtype_compl (fun w : W ↦ w = w₀)
  have heq : Fintype.card {w : W // ¬(fun w : W ↦ w = w₀) w} = Fintype.card {w : W // w ≠ w₀} :=
    Fintype.card_congr (Equiv.refl _)
  rw [heq, Fintype.card_subtype_eq w₀] at h
  have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w₀⟩
  omega

private lemma card_subtype_ne_of_notMem {W : Type*} [DecidableEq W] (s : Finset W)
    {w₀ : W} (hw₀ : w₀ ∉ s) : (s.subtype (· ≠ w₀)).card = s.card :=
  Finset.card_bij (fun a _ ↦ a.val) (fun _ ha ↦ Finset.mem_subtype.mp ha)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, fun h ↦ hw₀ (h ▸ ha)⟩, Finset.mem_subtype.mpr ha, rfl⟩)

private lemma prod_subtype_ne_of_notMem {W : Type*} [DecidableEq W]
    (s : Finset W) {w₀ : W} (hw₀ : w₀ ∉ s) (f : W → ℝ) :
    (∏ w ∈ s, f w) = ∏ w ∈ s.subtype (· ≠ w₀), f w.val :=
  Finset.prod_bij (fun w hw ↦ ⟨w, fun h ↦ hw₀ (h ▸ hw)⟩) (fun _ hw ↦ Finset.mem_subtype.mpr hw)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨w, _⟩ hw' ↦ ⟨w, Finset.mem_subtype.mp hw', rfl⟩) (fun _ _ ↦ rfl)

private lemma prod_subtype_ne_erase {W : Type*} [DecidableEq W]
    (s : Finset W) (w₀ : W) (f : W → ℝ) :
    (∏ w ∈ s.erase w₀, f w) = ∏ w ∈ s.subtype (· ≠ w₀), f w.val :=
  Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
    (fun _ hw ↦ Finset.mem_subtype.mpr (Finset.mem_erase.mp hw).2)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨w, hw⟩ hw' ↦ ⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_subtype.mp hw'⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prod_subtype_ne_erase_comm {W : Type*} [DecidableEq W]
    (s : Finset W) (w w₀ : W) (hw : w ≠ w₀) (f : W → ℝ) :
    (∏ x ∈ (s.erase w).erase w₀, f x) = ∏ x ∈ (s.subtype (· ≠ w₀)).erase ⟨w, hw⟩, f x.val :=
  Finset.prod_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
    (fun _ hx ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (congrArg Subtype.val h),
        Finset.mem_subtype.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨x, hx⟩ hx' ↦ ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_erase.mpr
      ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hx').1,
        Finset.mem_subtype.mp (Finset.mem_erase.mp hx').2⟩⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma prod_subtype_ne_erase_of_notMem {W : Type*} [DecidableEq W]
    (s : Finset W) (w w₀ : W) (hw : w ≠ w₀) (hw₀ : w₀ ∉ s) (f : W → ℝ) :
    (∏ x ∈ s.erase w, f x) = ∏ x ∈ (s.subtype (· ≠ w₀)).erase ⟨w, hw⟩, f x.val := by
  rw [← Finset.erase_eq_of_notMem (fun h ↦ hw₀ (Finset.mem_erase.mp h).2)]
  exact prod_subtype_ne_erase_comm s w w₀ hw f

private lemma sum_subtype_ne_erase_comm {W : Type*} [DecidableEq W]
    (s : Finset W) (w w₀ : W) (hw : w ≠ w₀) (f : W → ℝ) :
    (∑ x ∈ (s.erase w).erase w₀, f x) = ∑ x ∈ (s.subtype (· ≠ w₀)).erase ⟨w, hw⟩, f x.val :=
  Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
    (fun _ hx ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (congrArg Subtype.val h),
        Finset.mem_subtype.mpr (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
    (fun ⟨x, hx⟩ hx' ↦ ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_erase.mpr
      ⟨Subtype.coe_ne_coe.mpr (Finset.mem_erase.mp hx').1,
        Finset.mem_subtype.mp (Finset.mem_erase.mp hx').2⟩⟩, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_subtype_ne_erase_of_notMem {W : Type*} [DecidableEq W]
    (s : Finset W) (w w₀ : W) (hw : w ≠ w₀) (hw₀ : w₀ ∉ s) (f : W → ℝ) :
    (∑ x ∈ s.erase w, f x) = ∑ x ∈ (s.subtype (· ≠ w₀)).erase ⟨w, hw⟩, f x.val := by
  rw [← Finset.erase_eq_of_notMem (fun h ↦ hw₀ (Finset.mem_erase.mp h).2)]
  exact sum_subtype_ne_erase_comm s w w₀ hw f

private lemma prod_univ_subtype_compl {W : Type*} [Fintype W] [DecidableEq W]
    (w₀ : W) (f : W → ℝ) : (∏ w : W, f w) = f w₀ * ∏ w : {w : W // w ≠ w₀}, f w.val := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ w₀), ← Finset.prod_coe_sort]
  let e : {w : W // w ≠ w₀} ≃ {w : W // w ∈ (Finset.univ : Finset W).erase w₀} :=
    ⟨fun w ↦ ⟨w.val, Finset.mem_erase.mpr ⟨w.property, Finset.mem_univ w.val⟩⟩,
      fun w ↦ ⟨w.val, (Finset.mem_erase.mp w.property).1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact congrArg (f w₀ * ·) (Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl)

private lemma tauPartition_split_var {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V]
    (G : FactorGraph V F) (θ : V → ℝ) (τ : F → ℝ) (v₀ : V) :
    tauPartition G θ τ =
      ∑ u' : {v : V // v ≠ v₀} → ZMod 2,
        (∏ v : {v : V // v ≠ v₀}, (1 + θ v.val * zmodSpin (u' v))) *
          ∑ b : ZMod 2, (1 + θ v₀ * zmodSpin b) *
            ∏ a : F, (1 + τ a * ∏ v ∈ G.factorNbrs a,
              zmodSpin (if h : v = v₀ then b else u' ⟨v, h⟩)) := by
  let V' := {v : V // v ≠ v₀}
  let ePi : (V → ZMod 2) ≃ ZMod 2 × (V' → ZMod 2) :=
    { toFun := fun u ↦ (u v₀, fun v ↦ u v.val)
      invFun := fun q v ↦ if h : v = v₀ then q.fst else q.snd ⟨v, h⟩
      left_inv := fun u ↦ funext fun v ↦ by by_cases h : v = v₀ <;> simp [h]
      right_inv := fun ⟨b, u'⟩ ↦ Prod.ext (by simp) (funext fun ⟨v, hv⟩ ↦ by simp [hv]) }
  rw [tauPartition]
  refine (Fintype.sum_equiv ePi _
    (fun q : ZMod 2 × (V' → ZMod 2) ↦
      (∏ v : V, (1 + θ v * zmodSpin (ePi.symm q v))) *
        (∏ a : F, (1 + τ a * ∏ v ∈ G.factorNbrs a, zmodSpin (ePi.symm q v))))
    fun u ↦ by simp).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  have hVprod : ∀ b : ZMod 2,
      (∏ v : V, (1 + θ v * zmodSpin (ePi.symm (b, u') v))) =
      (1 + θ v₀ * zmodSpin b) * ∏ v : V', (1 + θ v.val * zmodSpin (u' v)) := fun b ↦ by
    rw [prod_univ_subtype_compl v₀]
    have h0 : ePi.symm (b, u') v₀ = b := dite_eq_left rfl
    have h1 : ∀ v : V', ePi.symm (b, u') v.val = u' v := fun v ↦ dite_eq_right v.property
    simp_rw [h0, h1]
    exact congrArg ((1 + θ v₀ * zmodSpin b) * ·) (Fintype.prod_congr _ _ fun _ ↦ rfl)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsymm : ∀ v, ePi.symm (b, u') v = if h : v = v₀ then b else u' ⟨v, h⟩ := fun _ ↦ rfl
  rw [hVprod b]; simp_rw [hsymm]; ring

private theorem tauPartition_mul_prod_edge_eq_of_isAcyclic_aux :
    ∀ (n : ℕ) {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F],
      Fintype.card V + Fintype.card F = n →
      ∀ (G : FactorGraph V F), G.leviGraph.IsAcyclic →
      ∀ (θ : V → ℝ) (τ : F → ℝ),
        (∀ v, |θ v| < 1) → (∀ a, |τ a| < 1) →
      ∀ (dVar : V → F → ℝ) (dFac : F → V → ℝ),
        (∀ v a, v ∈ G.factorNbrs a → dVar v a = tauTanhVarToFactor G θ dFac v a) →
        (∀ a v, v ∈ G.factorNbrs a → dFac a v = tauTanhFactorToVar G τ dVar a v) →
        tauPartition G θ τ *
            (∏ a : F, ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a) =
          (∏ a : F, factorBethePartition G τ dVar a) *
            (∏ v : V, varBethePartition G θ dFac v) := by
  intro n
  induction n with
  | zero =>
    intro V F _ _ _ _ hn G _ θ τ _ _ dVar dFac _ _
    have hV0 : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have hF0 : IsEmpty F := Fintype.card_eq_zero_iff.mp (by omega)
    simp [tauPartition, factorBethePartition, varBethePartition]
  | succ n ih =>
    intro V F _ _ _ _ hn G hG θ τ hθ hτ dVar dFac hdVar hdFac
    rcases exists_low_degree_node_of_isAcyclic G hG (by omega) with
      ⟨v₀, hcard_v₀⟩ | ⟨a₀, hcard_a₀⟩
    · let V' := {v : V // v ≠ v₀}
      have hn' : Fintype.card V' + Fintype.card F = n := by
        have hV' : Fintype.card V' + 1 = Fintype.card V := card_subtype_compl_add_one v₀; omega
      let G' : FactorGraph V' F := removeVar G v₀
      have hG' : G'.leviGraph.IsAcyclic := isAcyclic_removeVar G hG v₀
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_v₀ with hdeg0 | hdeg1
      · have hv₀_empty : G.varNbrs v₀ = ∅ := Finset.card_eq_zero.mp hdeg0
        have hv₀_not : ∀ a : F, v₀ ∉ G.factorNbrs a := fun a h ↦ by
          have ha_mem : a ∈ G.varNbrs v₀ := (G.mem_varNbrs_iff v₀ a).mpr h
          rw [hv₀_empty] at ha_mem; exact Finset.notMem_empty a ha_mem
        have hpart : tauPartition G θ τ = 2 * tauPartition G' (fun v ↦ θ v.val) τ := by
          rw [tauPartition_split_var G θ τ v₀, tauPartition, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          have hFprod : ∀ b : ZMod 2,
              (∏ a : F, (1 + τ a * ∏ v ∈ G.factorNbrs a,
                zmodSpin (if h : v = v₀ then b else u' ⟨v, h⟩))) =
              ∏ a : F, (1 + τ a * ∏ v ∈ G'.factorNbrs a, zmodSpin (u' v)) := fun b ↦
            Finset.prod_congr rfl fun a _ ↦ by
              congr 2; rw [prod_subtype_ne_of_notMem (G.factorNbrs a) (hv₀_not a)]
              exact Finset.prod_congr rfl fun v _ ↦ by simp [v.property]
          simp_rw [hFprod, ← Finset.sum_mul]
          have hsum_b : (∑ b : ZMod 2, (1 + θ v₀ * zmodSpin b)) = 2 := by
            rw [sum_zmodTwo]; simp; ring
          rw [hsum_b]; ring
        have hih := ih hn' G' hG' (fun v ↦ θ v.val) τ (fun v ↦ hθ v.val) hτ
          (fun v a ↦ dVar v.val a) (fun a v ↦ dFac a v.val)
          (fun v a hva ↦ hdVar v.val a (Finset.mem_subtype.mp hva))
          (fun a v hva ↦ by
            rw [hdFac a v.val (Finset.mem_subtype.mp hva), tauTanhFactorToVar_def,
              tauTanhFactorToVar_def]
            congr 1
            exact prod_subtype_ne_erase_of_notMem (G.factorNbrs a) v.val v₀ v.property
              (hv₀_not a) (fun x ↦ dVar x a))
        have hE : (∏ a : F, ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a) =
            ∏ a : F, ∏ v ∈ G'.factorNbrs a, edgeBethePartition (fun v a ↦ dVar v.val a)
              (fun a v ↦ dFac a v.val) v a :=
          Finset.prod_congr rfl fun a _ ↦ prod_subtype_ne_of_notMem (G.factorNbrs a) (hv₀_not a) _
        have hF : (∏ a : F, factorBethePartition G τ dVar a) =
            ∏ a : F, factorBethePartition G' τ (fun v a ↦ dVar v.val a) a :=
          Finset.prod_congr rfl fun a _ ↦ by
            dsimp only [factorBethePartition, G', removeVar]
            rw [prod_subtype_ne_of_notMem (G.factorNbrs a) (hv₀_not a) (fun x ↦ dVar x a)]
        have hV : (∏ v : V, varBethePartition G θ dFac v) =
            2 * ∏ v : V', varBethePartition G' (fun v ↦ θ v.val) (fun a v ↦ dFac a v.val) v := by
          rw [prod_univ_subtype_compl v₀]; congr 1; simp [varBethePartition, hv₀_empty]; ring
        rw [hpart, hE, hF, hV, mul_assoc, hih]; ring
      · obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hdeg1
        have hv₀a₀ : v₀ ∈ G.factorNbrs a₀ :=
          (G.mem_varNbrs_iff v₀ a₀).mp (ha₀ ▸ Finset.mem_singleton_self a₀)
        have hv₀_only : ∀ a : F, v₀ ∈ G.factorNbrs a → a = a₀ := fun a h ↦
          Finset.mem_singleton.mp (ha₀ ▸ (G.mem_varNbrs_iff v₀ a).mpr h)
        have hdVar_v₀ : dVar v₀ a₀ = θ v₀ := by
          rw [hdVar v₀ a₀ hv₀a₀, tauTanhVarToFactor_def, ha₀, Finset.erase_singleton,
            Finset.sum_empty, add_zero]
          exact Real.tanh_artanh (abs_lt.mp (hθ v₀))
        let τ' : F → ℝ := fun a ↦ if a = a₀ then θ v₀ * τ a₀ else τ a
        have hτ' : ∀ a, |τ' a| < 1 := fun a ↦ by
          by_cases ha : a = a₀
          · subst ha; simp only [τ', ↓reduceIte, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hτ a).le).trans_lt (hθ v₀)
          · simp [τ', ha, hτ a]
        have hpart : tauPartition G θ τ = 2 * tauPartition G' (fun v ↦ θ v.val) τ' := by
          rw [tauPartition_split_var G θ τ v₀, tauPartition, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u' _ ↦ ?_
          have hFprod : ∀ b : ZMod 2,
              (∏ a : F, (1 + τ a * ∏ v ∈ G.factorNbrs a,
                zmodSpin (if h : v = v₀ then b else u' ⟨v, h⟩))) =
              (1 + τ a₀ * zmodSpin b * ∏ v ∈ G'.factorNbrs a₀, zmodSpin (u' v)) *
                ∏ a ∈ Finset.univ.erase a₀,
                  (1 + τ' a * ∏ v ∈ G'.factorNbrs a, zmodSpin (u' v)) := fun b ↦ by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
            congr 1
            · rw [← Finset.mul_prod_erase (G.factorNbrs a₀) _ hv₀a₀,
                prod_subtype_ne_erase (G.factorNbrs a₀) v₀]
              have hpeq : (∏ v ∈ (G.factorNbrs a₀).subtype (· ≠ v₀),
                    zmodSpin (if h : v.val = v₀ then b else u' ⟨v.val, h⟩)) =
                  ∏ v ∈ G'.factorNbrs a₀, zmodSpin (u' v) :=
                Finset.prod_congr rfl fun v _ ↦ by simp [v.property]
              rw [hpeq]; simp only [↓reduceDIte]; ring
            · refine Finset.prod_congr rfl fun a ha ↦ ?_
              have hane : a ≠ a₀ := (Finset.mem_erase.mp ha).1
              rw [prod_subtype_ne_of_notMem (G.factorNbrs a) (fun h ↦ hane (hv₀_only a h))]
              have hpeq : (∏ v ∈ (G.factorNbrs a).subtype (· ≠ v₀),
                    zmodSpin (if h : v.val = v₀ then b else u' ⟨v.val, h⟩)) =
                  ∏ v ∈ G'.factorNbrs a, zmodSpin (u' v) :=
                Finset.prod_congr rfl fun v _ ↦ by simp [v.property]
              rw [hpeq]; simp [τ', hane]
          set P : ℝ := ∏ v ∈ G'.factorNbrs a₀, zmodSpin (u' v)
          have hsum_b :
              (∑ b : ZMod 2, (1 + θ v₀ * zmodSpin b) * (1 + τ a₀ * zmodSpin b * P)) =
              2 * (1 + τ' a₀ * P) := by
            rw [sum_zmodTwo]; simp only [zmodSpin_zero, zmodSpin_one, τ', ↓reduceIte]; ring
          simp_rw [hFprod, ← mul_assoc, ← Finset.sum_mul, hsum_b]
          rw [← Finset.mul_prod_erase Finset.univ
            (fun a ↦ 1 + τ' a * ∏ v ∈ G'.factorNbrs a, zmodSpin (u' v)) (Finset.mem_univ a₀)]
          ring
        have hih := ih hn' G' hG' (fun v ↦ θ v.val) τ' (fun v ↦ hθ v.val) hτ'
          (fun v a ↦ dVar v.val a) (fun a v ↦ dFac a v.val)
          (fun v a hva ↦ hdVar v.val a (Finset.mem_subtype.mp hva))
          (fun a v hva ↦ by
            rw [hdFac a v.val (Finset.mem_subtype.mp hva), tauTanhFactorToVar_def,
              tauTanhFactorToVar_def]
            by_cases ha : a = a₀
            · subst ha; simp only [τ', ↓reduceIte]
              have hv₀_mem : v₀ ∈ (G.factorNbrs a).erase v.val :=
                Finset.mem_erase.mpr ⟨v.property.symm, hv₀a₀⟩
              rw [← Finset.mul_prod_erase _ _ hv₀_mem, hdVar_v₀,
                prod_subtype_ne_erase_comm (G.factorNbrs a) v.val v₀ v.property (fun x ↦ dVar x a)]
              ring
            · simp only [τ', ha, ↓reduceIte]; congr 1
              exact prod_subtype_ne_erase_of_notMem (G.factorNbrs a) v.val v₀ v.property
                (fun h ↦ ha (hv₀_only a h)) (fun x ↦ dVar x a))
        have hF : (∏ a : F, factorBethePartition G τ dVar a) =
            ∏ a : F, factorBethePartition G' τ' (fun v a ↦ dVar v.val a) a := by
          refine Finset.prod_congr rfl fun a _ ↦ ?_
          by_cases ha : a = a₀
          · subst ha; simp only [factorBethePartition, τ', ↓reduceIte]
            rw [← Finset.mul_prod_erase (G.factorNbrs a) _ hv₀a₀, hdVar_v₀,
              prod_subtype_ne_erase (G.factorNbrs a) v₀]; ring
          · simp only [factorBethePartition, τ', ha, ↓reduceIte]; congr 2
            exact prod_subtype_ne_of_notMem (G.factorNbrs a) (fun h ↦ ha (hv₀_only a h)) _
        have hV : (∏ v : V, varBethePartition G θ dFac v) =
            (2 * edgeBethePartition dVar dFac v₀ a₀) *
              ∏ v : V', varBethePartition G' (fun v ↦ θ v.val) (fun a v ↦ dFac a v.val) v := by
          rw [prod_univ_subtype_compl v₀]; congr 1
          simp only [varBethePartition, edgeBethePartition, ha₀, Finset.prod_singleton,
            Finset.card_singleton, pow_one, hdVar_v₀]; ring
        have hE : (∏ a : F, ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a) =
            edgeBethePartition dVar dFac v₀ a₀ *
              ∏ a : F, ∏ v ∈ G'.factorNbrs a, edgeBethePartition (fun v a ↦ dVar v.val a)
                (fun a v ↦ dFac a v.val) v a := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a₀)]
          have ha₀_prod : (∏ v ∈ G.factorNbrs a₀, edgeBethePartition dVar dFac v a₀) =
              edgeBethePartition dVar dFac v₀ a₀ *
                ∏ v ∈ G'.factorNbrs a₀, edgeBethePartition (fun v a ↦ dVar v.val a)
                  (fun a v ↦ dFac a v.val) v a₀ := by
            rw [← Finset.mul_prod_erase (G.factorNbrs a₀) _ hv₀a₀,
              prod_subtype_ne_erase (G.factorNbrs a₀) v₀]; rfl
          have hrest_prod : (∏ a ∈ Finset.univ.erase a₀,
                ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a) =
              ∏ a ∈ Finset.univ.erase a₀,
                ∏ v ∈ G'.factorNbrs a, edgeBethePartition (fun v a ↦ dVar v.val a)
                  (fun a v ↦ dFac a v.val) v a :=
            Finset.prod_congr rfl fun a ha ↦
              prod_subtype_ne_of_notMem (G.factorNbrs a)
                (fun h ↦ (Finset.mem_erase.mp ha).1 (hv₀_only a h)) _
          rw [ha₀_prod, hrest_prod, ← Finset.mul_prod_erase Finset.univ
            (fun a ↦ ∏ v ∈ G'.factorNbrs a, edgeBethePartition (fun v a ↦ dVar v.val a)
              (fun a v ↦ dFac a v.val) v a) (Finset.mem_univ a₀)]
          ring
        rw [hpart, hE, hF, hV]
        linear_combination (2 * edgeBethePartition dVar dFac v₀ a₀) * hih
    · let F' := {a : F // a ≠ a₀}
      have hn' : Fintype.card V + Fintype.card F' = n := by
        have hF' : Fintype.card F' + 1 = Fintype.card F := card_subtype_compl_add_one a₀; omega
      let G' : FactorGraph V F' := removeFactor G a₀
      have hG' : G'.leviGraph.IsAcyclic := isAcyclic_removeFactor G hG a₀
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_a₀ with hdeg0 | hdeg1
      · have ha₀_empty : G.factorNbrs a₀ = ∅ := Finset.card_eq_zero.mp hdeg0
        have ha₀_not : ∀ v : V, a₀ ∉ G.varNbrs v := fun v h ↦ by
          have hv_mem : v ∈ G.factorNbrs a₀ := (G.mem_varNbrs_iff v a₀).mp h
          rw [ha₀_empty] at hv_mem; exact Finset.notMem_empty v hv_mem
        have hpart : tauPartition G θ τ = (1 + τ a₀) * tauPartition G' θ (fun a ↦ τ a.val) := by
          simp only [tauPartition, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [prod_univ_subtype_compl a₀ (fun a ↦ 1 + τ a * ∏ v ∈ G.factorNbrs a, zmodSpin (u v))]
          simp only [ha₀_empty, Finset.prod_empty]; ring
        have hih := ih hn' G' hG' θ (fun a ↦ τ a.val) hθ (fun a ↦ hτ a.val)
          (fun v a ↦ dVar v a.val) (fun a v ↦ dFac a.val v)
          (fun v a hva ↦ by
            rw [hdVar v a.val hva, tauTanhVarToFactor_def, tauTanhVarToFactor_def]; congr 2
            exact sum_subtype_ne_erase_of_notMem (G.varNbrs v) a.val a₀ a.property
              (ha₀_not v) (fun x ↦ Real.artanh (dFac x v)))
          (fun a v hva ↦ hdFac a.val v hva)
        have hF : (∏ a : F, factorBethePartition G τ dVar a) =
            (1 + τ a₀) * ∏ a : F', factorBethePartition G' (fun a ↦ τ a.val)
              (fun v a ↦ dVar v a.val) a := by
          rw [prod_univ_subtype_compl a₀]
          simp only [factorBethePartition, G', ha₀_empty, Finset.prod_empty, mul_one]
          exact congrArg ((1 + τ a₀) * ·) (Fintype.prod_congr _ _ fun _ ↦ rfl)
        have hV : (∏ v : V, varBethePartition G θ dFac v) =
            ∏ v : V, varBethePartition G' θ (fun a v ↦ dFac a.val v) v :=
          Finset.prod_congr rfl fun v _ ↦ by
            simp only [varBethePartition, G', card_subtype_ne_of_notMem (G.varNbrs v) (ha₀_not v),
              prod_subtype_ne_of_notMem (G.varNbrs v) (ha₀_not v) (fun a ↦ 1 + dFac a v),
              prod_subtype_ne_of_notMem (G.varNbrs v) (ha₀_not v) (fun a ↦ 1 - dFac a v)]
            rfl
        have hE : (∏ a : F, ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a) =
            ∏ a : F', ∏ v ∈ G'.factorNbrs a, edgeBethePartition (fun v a ↦ dVar v a.val)
              (fun a v ↦ dFac a.val v) v a := by
          rw [prod_univ_subtype_compl a₀]
          simp only [G', ha₀_empty, Finset.prod_empty, one_mul]
          exact Fintype.prod_congr _ _ fun _ ↦ rfl
        rw [hpart, hE, hF, hV, mul_assoc, hih]; ring
      · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hdeg1
        have hv₀a₀ : v₀ ∈ G.factorNbrs a₀ := hv₀ ▸ Finset.mem_singleton_self v₀
        have ha₀v₀ : a₀ ∈ G.varNbrs v₀ := (G.mem_varNbrs_iff v₀ a₀).mpr hv₀a₀
        have ha₀_only : ∀ v : V, a₀ ∈ G.varNbrs v → v = v₀ := fun v h ↦
          Finset.mem_singleton.mp (hv₀ ▸ (G.mem_varNbrs_iff v a₀).mp h)
        have hdFac_a₀ : dFac a₀ v₀ = τ a₀ := by
          rw [hdFac a₀ v₀ hv₀a₀, tauTanhFactorToVar_def, hv₀, Finset.erase_singleton,
            Finset.prod_empty, mul_one]
        let θ' : V → ℝ := fun v ↦ if v = v₀ then (θ v₀ + τ a₀) / (1 + θ v₀ * τ a₀) else θ v
        have hθ' : ∀ v, |θ' v| < 1 := fun v ↦ by
          by_cases hv : v = v₀
          · subst hv; simp only [θ', ↓reduceIte]
            exact abs_add_div_one_add_mul_lt_one (hθ v) (hτ a₀)
          · simp [θ', hv, hθ v]
        have hden : 1 + θ v₀ * τ a₀ ≠ 0 := by
          rcases abs_lt.mp (hθ v₀) with ⟨h1, h2⟩
          rcases abs_lt.mp (hτ a₀) with ⟨h3, h4⟩; nlinarith
        have hpart : tauPartition G θ τ =
            (1 + θ v₀ * τ a₀) * tauPartition G' θ' (fun a ↦ τ a.val) := by
          simp only [tauPartition, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ 1 + θ v * zmodSpin (u v))
            (Finset.mem_univ v₀),
            ← Finset.mul_prod_erase Finset.univ (fun v ↦ 1 + θ' v * zmodSpin (u v))
            (Finset.mem_univ v₀),
            prod_univ_subtype_compl a₀ (fun a ↦ 1 + τ a * ∏ v ∈ G.factorNbrs a, zmodSpin (u v))]
          have hV_rest : (∏ v ∈ Finset.univ.erase v₀, (1 + θ v * zmodSpin (u v))) =
              ∏ v ∈ Finset.univ.erase v₀, (1 + θ' v * zmodSpin (u v)) :=
            Finset.prod_congr rfl fun v hv ↦ by simp [θ', (Finset.mem_erase.mp hv).1]
          have ha₀_prod : (∏ v ∈ G.factorNbrs a₀, zmodSpin (u v)) = zmodSpin (u v₀) := by
            rw [hv₀, Finset.prod_singleton]
          have hpair : (1 + θ v₀ * zmodSpin (u v₀)) * (1 + τ a₀ * zmodSpin (u v₀)) =
              (1 + θ v₀ * τ a₀) * (1 + θ' v₀ * zmodSpin (u v₀)) := by
            simp only [θ', ↓reduceIte]
            rcases zmodTwo_eq_zero_or_one (u v₀) with huv | huv <;> rw [huv]
            · simp only [zmodSpin_zero, mul_one]; field_simp; ring
            · simp only [zmodSpin_one, mul_neg, mul_one]; field_simp; ring
          rw [hV_rest, ha₀_prod]
          linear_combination
            ((∏ v ∈ Finset.univ.erase v₀, (1 + θ' v * zmodSpin (u v))) *
              ∏ a : F', (1 + τ a.val * ∏ v ∈ G'.factorNbrs a, zmodSpin (u v))) * hpair
        have hih := ih hn' G' hG' θ' (fun a ↦ τ a.val) hθ' (fun a ↦ hτ a.val)
          (fun v a ↦ dVar v a.val) (fun a v ↦ dFac a.val v)
          (fun v a hva ↦ by
            rw [hdVar v a.val hva, tauTanhVarToFactor_def, tauTanhVarToFactor_def]
            by_cases hv : v = v₀
            · subst hv; simp only [θ', ↓reduceIte]
              have ha₀_mem : a₀ ∈ (G.varNbrs v).erase a.val :=
                Finset.mem_erase.mpr ⟨a.property.symm, ha₀v₀⟩
              rw [← Finset.add_sum_erase _ _ ha₀_mem, hdFac_a₀, ← add_assoc,
                artanh_add_div_one_add_mul (hθ v) (hτ a₀),
                sum_subtype_ne_erase_comm (G.varNbrs v) a.val a₀ a.property
                  (fun x ↦ Real.artanh (dFac x v))]
            · simp only [θ', hv, ↓reduceIte]; congr 2
              exact sum_subtype_ne_erase_of_notMem (G.varNbrs v) a.val a₀ a.property
                (fun h ↦ hv (ha₀_only v h)) (fun x ↦ Real.artanh (dFac x v)))
          (fun a v hva ↦ hdFac a.val v hva)
        have hF : (∏ a : F, factorBethePartition G τ dVar a) =
            (2 * edgeBethePartition dVar dFac v₀ a₀) *
              ∏ a : F', factorBethePartition G' (fun a ↦ τ a.val) (fun v a ↦ dVar v a.val) a := by
          rw [prod_univ_subtype_compl a₀]; congr 1
          simp only [factorBethePartition, edgeBethePartition, hv₀, Finset.prod_singleton, hdFac_a₀]
          ring
        have hV : (1 + θ v₀ * τ a₀) *
              (∏ v : V, varBethePartition G' θ' (fun a v ↦ dFac a.val v) v) =
            2 * ∏ v : V, varBethePartition G θ dFac v := by
          rw [← Finset.mul_prod_erase Finset.univ
              (fun v ↦ varBethePartition G' θ' (fun a v ↦ dFac a.val v) v) (Finset.mem_univ v₀),
            ← Finset.mul_prod_erase Finset.univ (fun v ↦ varBethePartition G θ dFac v)
              (Finset.mem_univ v₀)]
          have hV_rest :
              (∏ v ∈ Finset.univ.erase v₀, varBethePartition G' θ' (fun a v ↦ dFac a.val v) v) =
              ∏ v ∈ Finset.univ.erase v₀, varBethePartition G θ dFac v :=
            Finset.prod_congr rfl fun v hv ↦ by
              have hvne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
              have ha₀_not : a₀ ∉ G.varNbrs v := fun h ↦ hvne (ha₀_only v h)
              simp only [varBethePartition, G', θ', hvne, ↓reduceIte,
                card_subtype_ne_of_notMem (G.varNbrs v) ha₀_not,
                prod_subtype_ne_of_notMem (G.varNbrs v) ha₀_not (fun a ↦ 1 + dFac a v),
                prod_subtype_ne_of_notMem (G.varNbrs v) ha₀_not (fun a ↦ 1 - dFac a v)]
              rfl
          have hv₀_rel : (1 + θ v₀ * τ a₀) * varBethePartition G' θ' (fun a v ↦ dFac a.val v) v₀ =
              2 * varBethePartition G θ dFac v₀ := by
            simp only [varBethePartition, θ', ↓reduceIte]
            have hcard_eq : (G.varNbrs v₀).card = (G'.varNbrs v₀).card + 1 := by
              rw [← Finset.card_erase_add_one ha₀v₀]; congr 1
              exact Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_erase.mp ha).1⟩)
                (fun _ ha ↦ Finset.mem_subtype.mpr (Finset.mem_erase.mp ha).2)
                (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
                (fun ⟨a, ha⟩ ha' ↦ ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_subtype.mp ha'⟩, rfl⟩)
            have hp1 : (∏ a ∈ G.varNbrs v₀, (1 + dFac a v₀)) =
                (1 + τ a₀) * ∏ a ∈ G'.varNbrs v₀, (1 + dFac a.val v₀) := by
              rw [← Finset.mul_prod_erase _ _ ha₀v₀, hdFac_a₀,
                prod_subtype_ne_erase (G.varNbrs v₀) a₀]
            have hp2 : (∏ a ∈ G.varNbrs v₀, (1 - dFac a v₀)) =
                (1 - τ a₀) * ∏ a ∈ G'.varNbrs v₀, (1 - dFac a.val v₀) := by
              rw [← Finset.mul_prod_erase _ _ ha₀v₀, hdFac_a₀,
                prod_subtype_ne_erase (G.varNbrs v₀) a₀]
            rw [hcard_eq, hp1, hp2, pow_succ]
            have h2pow : (2 : ℝ) ^ (G'.varNbrs v₀).card ≠ 0 := by positivity
            field_simp; ring
          rw [hV_rest]
          linear_combination (∏ v ∈ Finset.univ.erase v₀, varBethePartition G θ dFac v) * hv₀_rel
        have hE : (∏ a : F, ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a) =
            edgeBethePartition dVar dFac v₀ a₀ *
              ∏ a : F', ∏ v ∈ G'.factorNbrs a, edgeBethePartition (fun v a ↦ dVar v a.val)
                (fun a v ↦ dFac a.val v) v a := by
          rw [prod_univ_subtype_compl a₀
            (fun a ↦ ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a),
            hv₀, Finset.prod_singleton]; rfl
        rw [hpart, hE, hF]
        linear_combination (edgeBethePartition dVar dFac v₀ a₀ * (1 + θ v₀ * τ a₀)) * hih +
          (edgeBethePartition dVar dFac v₀ a₀ *
            ∏ a : F', factorBethePartition G' (fun a ↦ τ a.val) (fun v a ↦ dVar v a.val) a) * hV

/-- **Multiplicative Bethe Partition Factorization on Acyclic Factor Graphs**: for any finite
acyclic factor graph `G`, variable biases `θ : V → ℝ` with `|θ v| < 1`, factor couplings
`τ : F → ℝ` with `|τ a| < 1`, and any BP fixed point `(dVar, dFac)` on incident edges,
$Z_\tau(G, \theta, \tau) \prod_{a, v \in \partial a} Z_{va} =
\bigl(\prod_a Z_a^\tau\bigr) \bigl(\prod_v Z_v^\theta\bigr)$. -/
theorem tauPartition_mul_prod_edge_eq_of_isAcyclic
    {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (hG : G.leviGraph.IsAcyclic)
    (θ : V → ℝ) (τ : F → ℝ) (hθ : ∀ v, |θ v| < 1) (hτ : ∀ a, |τ a| < 1)
    (dVar : V → F → ℝ) (dFac : F → V → ℝ)
    (hdVar : ∀ v a, v ∈ G.factorNbrs a → dVar v a = tauTanhVarToFactor G θ dFac v a)
    (hdFac : ∀ a v, v ∈ G.factorNbrs a → dFac a v = tauTanhFactorToVar G τ dVar a v) :
    tauPartition G θ τ *
        (∏ a : F, ∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a) =
      (∏ a : F, factorBethePartition G τ dVar a) *
        (∏ v : V, varBethePartition G θ dFac v) :=
  tauPartition_mul_prod_edge_eq_of_isAcyclic_aux (Fintype.card V + Fintype.card F) rfl
    G hG θ τ hθ hτ dVar dFac hdVar hdFac

/-- **Bethe Free Energy Exactness on Acyclic Factor Graphs (general `(θ, τ)` model)**: for any
finite acyclic factor graph `G`, variable biases `θ` with `|θ v| < 1`, factor couplings `τ` with
`|τ a| < 1`, and any BP fixed point `(dVar, dFac)` on incident edges,
`-betheFreeEnergy G θ τ dVar dFac = Real.log (tauPartition G θ τ)`. -/
theorem neg_betheFreeEnergy_eq_log_tauPartition_of_isAcyclic
    {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (hG : G.leviGraph.IsAcyclic)
    (θ : V → ℝ) (τ : F → ℝ) (hθ : ∀ v, |θ v| < 1) (hτ : ∀ a, |τ a| < 1)
    (dVar : V → F → ℝ) (dFac : F → V → ℝ)
    (hdVar : ∀ v a, v ∈ G.factorNbrs a → dVar v a = tauTanhVarToFactor G θ dFac v a)
    (hdFac : ∀ a v, v ∈ G.factorNbrs a → dFac a v = tauTanhFactorToVar G τ dVar a v) :
    -betheFreeEnergy G θ τ dVar dFac = Real.log (tauPartition G θ τ) := by
  have hmul := tauPartition_mul_prod_edge_eq_of_isAcyclic G hG θ τ hθ hτ dVar dFac hdVar hdFac
  have hdVar_bd : ∀ v a, v ∈ G.factorNbrs a → |dVar v a| < 1 := fun v a hva ↦ by
    rw [hdVar v a hva]; exact abs_tauTanhVarToFactor_lt_one G θ dFac v a
  have hdFac_bd : ∀ a v, v ∈ G.factorNbrs a → |dFac a v| < 1 := fun a v hva ↦ by
    rw [hdFac a v hva]
    exact abs_tauTanhFactorToVar_lt_one G τ dVar a v (hτ a) fun v' hv' ↦
      (hdVar_bd v' a (Finset.mem_erase.mp hv').2).le
  have hF_pos : ∀ a : F, 0 < factorBethePartition G τ dVar a := fun a ↦
    factorBethePartition_pos G τ dVar a (hτ a) fun v hv ↦ (hdVar_bd v a hv).le
  have hV_pos : ∀ v : V, 0 < varBethePartition G θ dFac v := fun v ↦ by
    rw [varBethePartition_def]
    refine div_pos (add_pos
      (mul_pos (by linarith [(abs_lt.mp (hθ v)).1]) (Finset.prod_pos fun a ha ↦ by
        linarith [(abs_lt.mp (hdFac_bd a v ((G.mem_varNbrs_iff v a).mp ha))).1]))
      (mul_pos (by linarith [(abs_lt.mp (hθ v)).2]) (Finset.prod_pos fun a ha ↦ by
        linarith [(abs_lt.mp (hdFac_bd a v ((G.mem_varNbrs_iff v a).mp ha))).2]))) (by positivity)
  have hE_pos : ∀ a : F, ∀ v ∈ G.factorNbrs a, 0 < edgeBethePartition dVar dFac v a :=
    fun a v hv ↦ by
      rw [edgeBethePartition_def]
      have hlt : |dVar v a * dFac a v| < 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hdFac_bd a v hv).le).trans_lt
          (hdVar_bd v a hv)
      linarith [(abs_lt.mp hlt).1]
  have hlog := congrArg Real.log hmul
  rw [Real.log_mul (tauPartition_pos G hθ hτ).ne'
      (Finset.prod_pos fun a _ ↦ Finset.prod_pos fun v hv ↦ hE_pos a v hv).ne',
    Real.log_mul (Finset.prod_pos fun a _ ↦ hF_pos a).ne' (Finset.prod_pos fun v _ ↦ hV_pos v).ne',
    Real.log_prod (fun a _ ↦ (hF_pos a).ne'), Real.log_prod (fun v _ ↦ (hV_pos v).ne'),
    Real.log_prod (fun a _ ↦ (Finset.prod_pos fun v hv ↦ hE_pos a v hv).ne')] at hlog
  have hlogE : (∑ a : F, Real.log (∏ v ∈ G.factorNbrs a, edgeBethePartition dVar dFac v a)) =
      ∑ a : F, ∑ v ∈ G.factorNbrs a, Real.log (edgeBethePartition dVar dFac v a) :=
    Finset.sum_congr rfl fun a _ ↦ Real.log_prod (fun v hv ↦ (hE_pos a v hv).ne')
  rw [hlogE] at hlog; rw [betheFreeEnergy_def]; linarith

private theorem exists_tauFixedPoint_of_isAcyclic_aux :
    ∀ (n : ℕ) {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F],
      Fintype.card V + Fintype.card F = n →
      ∀ (G : FactorGraph V F), G.leviGraph.IsAcyclic →
      ∀ (θ : V → ℝ) (τ : F → ℝ),
        (∀ v, |θ v| < 1) → (∀ a, |τ a| < 1) →
      ∃ (dVar : V → F → ℝ) (dFac : F → V → ℝ),
        (∀ v a, dVar v a = tauTanhVarToFactor G θ dFac v a) ∧
        (∀ a v, dFac a v = tauTanhFactorToVar G τ dVar a v) := by
  intro n
  induction n with
  | zero =>
    intro V F _ _ _ _ hn G _ _ _ _ _
    have hV0 : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have hF0 : IsEmpty F := Fintype.card_eq_zero_iff.mp (by omega)
    exact ⟨fun v ↦ isEmptyElim v, fun a ↦ isEmptyElim a,
      fun v ↦ isEmptyElim v, fun a ↦ isEmptyElim a⟩
  | succ n ih =>
    intro V F _ _ _ _ hn G hG θ τ hθ hτ
    rcases exists_low_degree_node_of_isAcyclic G hG (by omega) with
      ⟨v₀, hcard_v₀⟩ | ⟨a₀, hcard_a₀⟩
    · let V' := {v : V // v ≠ v₀}
      have hn' : Fintype.card V' + Fintype.card F = n := by
        have hV' : Fintype.card V' + 1 = Fintype.card V := card_subtype_compl_add_one v₀; omega
      let G' : FactorGraph V' F := removeVar G v₀
      have hG' : G'.leviGraph.IsAcyclic := isAcyclic_removeVar G hG v₀
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_v₀ with hdeg0 | hdeg1
      · have hv₀_empty : G.varNbrs v₀ = ∅ := Finset.card_eq_zero.mp hdeg0
        have hv₀_not : ∀ a : F, v₀ ∉ G.factorNbrs a := fun a h ↦ by
          have ha_mem : a ∈ G.varNbrs v₀ := (G.mem_varNbrs_iff v₀ a).mpr h
          rw [hv₀_empty] at ha_mem; exact Finset.notMem_empty a ha_mem
        obtain ⟨dV', dF', hdV', hdF'⟩ := ih hn' G' hG' (fun v ↦ θ v.val) τ (fun v ↦ hθ v.val) hτ
        let dVFull : V → F → ℝ := fun v a ↦ if h : v = v₀ then θ v₀ else dV' ⟨v, h⟩ a
        let dFFull : F → V → ℝ := fun a v ↦
          if h : v = v₀ then τ a * ∏ v' ∈ G.factorNbrs a, dVFull v' a else dF' a ⟨v, h⟩
        refine ⟨dVFull, dFFull, ?_, ?_⟩
        · intro v a; by_cases hv : v = v₀
          · subst hv
            simp [dVFull, tauTanhVarToFactor_def, hv₀_empty, Real.tanh_artanh (abs_lt.mp (hθ v))]
          · simp only [dVFull, hv, ↓reduceDIte]
            rw [hdV' ⟨v, hv⟩ a, tauTanhVarToFactor_def, tauTanhVarToFactor_def]; congr 2
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [dFFull, hv]
        · intro a v; by_cases hv : v = v₀
          · subst hv
            simp [dFFull, tauTanhFactorToVar_def, Finset.erase_eq_of_notMem (hv₀_not a)]
          · simp only [dFFull, hv, ↓reduceDIte]
            rw [hdF' a ⟨v, hv⟩, tauTanhFactorToVar_def, tauTanhFactorToVar_def]; congr 1
            rw [prod_subtype_ne_erase_of_notMem (G.factorNbrs a) v v₀ hv (hv₀_not a)
              (fun x ↦ dVFull x a)]
            exact Finset.prod_congr rfl fun w _ ↦ by simp [dVFull, w.property]
      · obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hdeg1
        have hv₀a₀ : v₀ ∈ G.factorNbrs a₀ :=
          (G.mem_varNbrs_iff v₀ a₀).mp (ha₀ ▸ Finset.mem_singleton_self a₀)
        have hv₀_only : ∀ a : F, v₀ ∈ G.factorNbrs a → a = a₀ := fun a h ↦
          Finset.mem_singleton.mp (ha₀ ▸ (G.mem_varNbrs_iff v₀ a).mpr h)
        let τ' : F → ℝ := fun a ↦ if a = a₀ then θ v₀ * τ a₀ else τ a
        have hτ' : ∀ a, |τ' a| < 1 := fun a ↦ by
          by_cases ha : a = a₀
          · subst ha; simp only [τ', ↓reduceIte, abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hτ a).le).trans_lt (hθ v₀)
          · simp [τ', ha, hτ a]
        obtain ⟨dV', dF', hdV', hdF'⟩ := ih hn' G' hG' (fun v ↦ θ v.val) τ' (fun v ↦ hθ v.val) hτ'
        let dFv₀ : F → ℝ := fun a ↦
          τ a * ∏ v' ∈ (G.factorNbrs a).erase v₀, if h : v' = v₀ then 0 else dV' ⟨v', h⟩ a
        let dVFull : V → F → ℝ := fun v a ↦
          if h : v = v₀ then Real.tanh (Real.artanh (θ v₀) +
            ∑ a' ∈ (G.varNbrs v₀).erase a, Real.artanh (dFv₀ a'))
          else dV' ⟨v, h⟩ a
        let dFFull : F → V → ℝ := fun a v ↦ if h : v = v₀ then dFv₀ a else dF' a ⟨v, h⟩
        refine ⟨dVFull, dFFull, ?_, ?_⟩
        · intro v a; by_cases hv : v = v₀
          · subst hv; simp [dVFull, dFFull, tauTanhVarToFactor_def]
          · simp only [dVFull, hv, ↓reduceDIte]
            rw [hdV' ⟨v, hv⟩ a, tauTanhVarToFactor_def, tauTanhVarToFactor_def]; congr 2
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [dFFull, hv]
        · intro a v; by_cases hv : v = v₀
          · rcases hv with rfl
            simp only [dFFull, ↓reduceDIte, dFv₀, tauTanhFactorToVar_def]; congr 1
            refine Finset.prod_congr rfl fun v' hv' ↦ ?_
            have hv'ne : v' ≠ v := (Finset.mem_erase.mp hv').1
            dsimp only [dVFull]
            rw [dite_eq_right_of_eq_false (eq_false hv'ne),
              dite_eq_right_of_eq_false (eq_false hv'ne)]
          · simp only [dFFull, hv, ↓reduceDIte]
            rw [hdF' a ⟨v, hv⟩, tauTanhFactorToVar_def, tauTanhFactorToVar_def]
            by_cases ha : a = a₀
            · rcases ha with rfl; simp only [τ', ↓reduceIte]
              have hv₀_mem : v₀ ∈ (G.factorNbrs a).erase v :=
                Finset.mem_erase.mpr ⟨Ne.symm hv, hv₀a₀⟩
              rw [← Finset.mul_prod_erase _ _ hv₀_mem]
              have hv₀_val : dVFull v₀ a = θ v₀ := by
                simp only [dVFull, ↓reduceDIte, ha₀, Finset.erase_singleton, Finset.sum_empty,
                  add_zero]
                exact Real.tanh_artanh (abs_lt.mp (hθ v₀))
              rw [hv₀_val,
                prod_subtype_ne_erase_comm (G.factorNbrs a) v v₀ hv (fun x ↦ dVFull x a)]
              have hpeq : (∏ x ∈ (G'.factorNbrs a).erase ⟨v, hv⟩, dVFull x.val a) =
                  ∏ x ∈ (G'.factorNbrs a).erase ⟨v, hv⟩, dV' x a :=
                Finset.prod_congr rfl fun x _ ↦ by simp [dVFull, x.property]
              rw [hpeq]; ring
            · simp only [τ', ha, ↓reduceIte]; congr 1
              rw [prod_subtype_ne_erase_of_notMem (G.factorNbrs a) v v₀ hv
                (fun h ↦ ha (hv₀_only a h)) (fun x ↦ dVFull x a)]
              exact Finset.prod_congr rfl fun x _ ↦ by simp [dVFull, x.property]
    · let F' := {a : F // a ≠ a₀}
      have hn' : Fintype.card V + Fintype.card F' = n := by
        have hF' : Fintype.card F' + 1 = Fintype.card F := card_subtype_compl_add_one a₀; omega
      let G' : FactorGraph V F' := removeFactor G a₀
      have hG' : G'.leviGraph.IsAcyclic := isAcyclic_removeFactor G hG a₀
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_a₀ with hdeg0 | hdeg1
      · have ha₀_empty : G.factorNbrs a₀ = ∅ := Finset.card_eq_zero.mp hdeg0
        have ha₀_not : ∀ v : V, a₀ ∉ G.varNbrs v := fun v h ↦ by
          have hv_mem : v ∈ G.factorNbrs a₀ := (G.mem_varNbrs_iff v a₀).mp h
          rw [ha₀_empty] at hv_mem; exact Finset.notMem_empty v hv_mem
        obtain ⟨dV', dF', hdV', hdF'⟩ := ih hn' G' hG' θ (fun a ↦ τ a.val) hθ (fun a ↦ hτ a.val)
        let dVFull : V → F → ℝ := fun v a ↦
          if h : a = a₀ then Real.tanh (Real.artanh (θ v) +
            ∑ a' ∈ G.varNbrs v, Real.artanh (if h' : a' = a₀ then 0 else dF' ⟨a', h'⟩ v))
          else dV' v ⟨a, h⟩
        let dFFull : F → V → ℝ := fun a v ↦
          if h : a = a₀ then τ a₀ * ∏ v' ∈ (G.factorNbrs a₀).erase v, dVFull v' a₀
          else dF' ⟨a, h⟩ v
        refine ⟨dVFull, dFFull, ?_, ?_⟩
        · intro v a; by_cases ha : a = a₀
          · rcases ha with rfl
            simp only [dVFull, ↓reduceDIte, tauTanhVarToFactor_def,
              Finset.erase_eq_of_notMem (ha₀_not v)]; congr 2
            refine Finset.sum_congr rfl fun a' ha' ↦ ?_
            have ha'ne : a' ≠ a := fun h ↦ ha₀_not v (h ▸ ha')
            dsimp only [dFFull]
            rw [dite_eq_right_of_eq_false (eq_false ha'ne),
              dite_eq_right_of_eq_false (eq_false ha'ne)]
          · simp only [dVFull, ha, ↓reduceDIte]
            rw [hdV' v ⟨a, ha⟩, tauTanhVarToFactor_def, tauTanhVarToFactor_def]; congr 2
            rw [sum_subtype_ne_erase_of_notMem (G.varNbrs v) a a₀ ha (ha₀_not v)
              (fun x ↦ Real.artanh (dFFull x v))]
            exact Finset.sum_congr rfl fun b _ ↦ by simp [dFFull, b.property]
        · intro a v; by_cases ha : a = a₀
          · rcases ha with rfl; simp only [dFFull, ↓reduceDIte, tauTanhFactorToVar_def]
          · simp only [dFFull, ha, ↓reduceDIte]
            rw [hdF' ⟨a, ha⟩ v, tauTanhFactorToVar_def, tauTanhFactorToVar_def]; congr 1
            exact Finset.prod_congr rfl fun v' _ ↦ by simp [dVFull, ha]
      · obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.mp hdeg1
        have hv₀a₀ : v₀ ∈ G.factorNbrs a₀ := hv₀ ▸ Finset.mem_singleton_self v₀
        have ha₀v₀ : a₀ ∈ G.varNbrs v₀ := (G.mem_varNbrs_iff v₀ a₀).mpr hv₀a₀
        have ha₀_only : ∀ v : V, a₀ ∈ G.varNbrs v → v = v₀ := fun v h ↦
          Finset.mem_singleton.mp (hv₀ ▸ (G.mem_varNbrs_iff v a₀).mp h)
        let θ' : V → ℝ := fun v ↦ if v = v₀ then (θ v₀ + τ a₀) / (1 + θ v₀ * τ a₀) else θ v
        have hθ' : ∀ v, |θ' v| < 1 := fun v ↦ by
          by_cases hv : v = v₀
          · subst hv; simp only [θ', ↓reduceIte]
            exact abs_add_div_one_add_mul_lt_one (hθ v) (hτ a₀)
          · simp [θ', hv, hθ v]
        obtain ⟨dV', dF', hdV', hdF'⟩ := ih hn' G' hG' θ' (fun a ↦ τ a.val) hθ' (fun a ↦ hτ a.val)
        let dVFull : V → F → ℝ := fun v a ↦
          if h : a = a₀ then Real.tanh (Real.artanh (θ v) +
            ∑ a' ∈ (G.varNbrs v).erase a₀,
              Real.artanh (if h' : a' = a₀ then 0 else dF' ⟨a', h'⟩ v))
          else dV' v ⟨a, h⟩
        let dFFull : F → V → ℝ := fun a v ↦
          if h : a = a₀ then τ a₀ * ∏ v' ∈ (G.factorNbrs a₀).erase v, dVFull v' a₀
          else dF' ⟨a, h⟩ v
        refine ⟨dVFull, dFFull, ?_, ?_⟩
        · intro v a; by_cases ha : a = a₀
          · rcases ha with rfl
            simp only [dVFull, ↓reduceDIte, tauTanhVarToFactor_def]; congr 2
            refine Finset.sum_congr rfl fun a' ha' ↦ ?_
            have ha'ne : a' ≠ a := (Finset.mem_erase.mp ha').1
            dsimp only [dFFull]
            rw [dite_eq_right_of_eq_false (eq_false ha'ne),
              dite_eq_right_of_eq_false (eq_false ha'ne)]
          · simp only [dVFull, ha, ↓reduceDIte]
            rw [hdV' v ⟨a, ha⟩, tauTanhVarToFactor_def, tauTanhVarToFactor_def]
            by_cases hv : v = v₀
            · subst hv; simp only [θ', ↓reduceIte]
              have ha₀_mem : a₀ ∈ (G.varNbrs v).erase a :=
                Finset.mem_erase.mpr ⟨Ne.symm ha, ha₀v₀⟩
              rw [← Finset.add_sum_erase _ _ ha₀_mem, ← add_assoc,
                artanh_add_div_one_add_mul (hθ v) (hτ a₀)]
              have ha₀_val : dFFull a₀ v = τ a₀ := by
                simp only [dFFull, ↓reduceDIte, hv₀, Finset.erase_singleton,
                  Finset.prod_empty, mul_one]
              rw [ha₀_val, sum_subtype_ne_erase_comm (G.varNbrs v) a a₀ ha
                (fun x ↦ Real.artanh (dFFull x v))]
              have hseq : (∑ x ∈ (G'.varNbrs v).erase ⟨a, ha⟩, Real.artanh (dFFull x.val v)) =
                  ∑ x ∈ (G'.varNbrs v).erase ⟨a, ha⟩, Real.artanh (dF' x v) :=
                Finset.sum_congr rfl fun x _ ↦ by simp [dFFull, x.property]
              rw [hseq]
            · simp only [θ', hv, ↓reduceIte]; congr 2
              rw [sum_subtype_ne_erase_of_notMem (G.varNbrs v) a a₀ ha
                (fun h ↦ hv (ha₀_only v h)) (fun x ↦ Real.artanh (dFFull x v))]
              exact Finset.sum_congr rfl fun x _ ↦ by simp [dFFull, x.property]
        · intro a v; by_cases ha : a = a₀
          · rcases ha with rfl; simp only [dFFull, ↓reduceDIte, tauTanhFactorToVar_def]
          · simp only [dFFull, ha, ↓reduceDIte]
            rw [hdF' ⟨a, ha⟩ v, tauTanhFactorToVar_def, tauTanhFactorToVar_def]; congr 1
            exact Finset.prod_congr rfl fun v' _ ↦ by simp [dVFull, ha]

/-- **Existence of BP fixed points on acyclic factor graphs (general `(θ, τ)` model)**: for every
finite acyclic factor graph `G`, variable biases `θ` with `|θ v| < 1`, and factor couplings `τ`
with `|τ a| < 1`, there exists a BP fixed point `(dVar, dFac)` satisfying both tanh equations
everywhere. -/
theorem exists_tauBPFixedPoint_of_isAcyclic
    {V F : Type*} [Finite V] [Finite F] [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (hG : G.leviGraph.IsAcyclic)
    (θ : V → ℝ) (τ : F → ℝ) (hθ : ∀ v, |θ v| < 1) (hτ : ∀ a, |τ a| < 1) :
    ∃ (dVar : V → F → ℝ) (dFac : F → V → ℝ),
      (∀ v a, dVar v a = tauTanhVarToFactor G θ dFac v a) ∧
      (∀ a v, dFac a v = tauTanhFactorToVar G τ dVar a v) := by
  have := Fintype.ofFinite V; have := Fintype.ofFinite F
  exact exists_tauFixedPoint_of_isAcyclic_aux (Fintype.card V + Fintype.card F) rfl
    G hG θ τ hθ hτ

end TreeExactness

/-! ### 4. Binary Parity-Check Specialization Corollaries -/

section ParityCheckSpecialization

variable {V F : Type*}

/-- Parity-check factor local Bethe partition contribution
$Z_a = \frac{1 + w}{2}(1 + \tau_a \prod_{v \in \partial a} d_{v \to a})$ with
$\tau_a = (-1)^{\mathrm{val}(r_a)} \frac{1 - w}{1 + w}$. -/
@[expose] noncomputable def parityFactorBethePartition (G : FactorGraph V F) (r : F → ZMod 2)
    (w : ℝ) (dVar : V → F → ℝ) (a : F) : ℝ :=
  ((1 + w) / 2) * factorBethePartition G (tanhCoupling r w) dVar a

/-- Definitional formula for `parityFactorBethePartition`. -/
lemma parityFactorBethePartition_def (G : FactorGraph V F) (r : F → ZMod 2) (w : ℝ)
    (dVar : V → F → ℝ) (a : F) :
    parityFactorBethePartition G r w dVar a =
      ((1 + w) / 2) * (1 + tanhCoupling r w a * ∏ v ∈ G.factorNbrs a, dVar v a) := rfl

/-- Binary parity-check Bethe free energy functional $F_{\mathrm{Bethe}}(G, r, w, d, \widehat{d})$
specialized from `betheFreeEnergy` at zero variable bias `θ = 0` and couplings
`τ = tanhCoupling r w`. -/
@[expose] noncomputable def parityBetheFreeEnergy [Fintype V] [Fintype F] (G : FactorGraph V F)
    (r : F → ZMod 2) (w : ℝ) (dVar : V → F → ℝ) (dFac : F → V → ℝ) : ℝ :=
  - (∑ a : F, Real.log (parityFactorBethePartition G r w dVar a)) -
    (∑ v : V, Real.log (varBethePartition G 0 dFac v)) +
    ∑ a : F, ∑ v ∈ G.factorNbrs a, Real.log (edgeBethePartition dVar dFac v a)

/-- Definitional formula for `parityBetheFreeEnergy`. -/
lemma parityBetheFreeEnergy_def [Fintype V] [Fintype F] (G : FactorGraph V F) (r : F → ZMod 2)
    (w : ℝ) (dVar : V → F → ℝ) (dFac : F → V → ℝ) :
    parityBetheFreeEnergy G r w dVar dFac =
      - (∑ a : F, Real.log (parityFactorBethePartition G r w dVar a)) -
        (∑ v : V, Real.log (varBethePartition G 0 dFac v)) +
        ∑ a : F, ∑ v ∈ G.factorNbrs a, Real.log (edgeBethePartition dVar dFac v a) := rfl

private lemma tauTanhFactorToVar_tanhCoupling_fun [DecidableEq V] (G : FactorGraph V F)
    (r : F → ZMod 2) (w : ℝ) (dVar : V → F → ℝ) :
    tauTanhFactorToVar G (tanhCoupling r w) dVar = tanhFactorToVar G r w dVar := rfl

private lemma parityFactor_eq_half_mul (G : FactorGraph V F) (r : F → ZMod 2)
    {w : ℝ} (hw : 1 + w ≠ 0) (a : F) (u : V → ZMod 2) :
    parityFactor G r w a u =
      ((1 + w) / 2) * (1 + tanhCoupling r w a * ∏ v ∈ G.factorNbrs a, zmodSpin (u v)) := by
  rw [parityFactor_def, tanhCoupling_def]
  have hspin : (if r a = 0 then (1 : ℝ) else -1) * ∏ v ∈ G.factorNbrs a, zmodSpin (u v) =
      zmodSpin (r a + ∑ v ∈ G.factorNbrs a, u v) := by
    rw [zmodSpin_add, zmodSpin_sum]; rfl
  have hrearr : ((1 + w) / 2) *
      (1 + ((if r a = 0 then (1 : ℝ) else -1) * ((1 - w) / (1 + w))) *
        ∏ v ∈ G.factorNbrs a, zmodSpin (u v)) =
      ((1 + w) / 2) *
        (1 + ((if r a = 0 then (1 : ℝ) else -1) * ∏ v ∈ G.factorNbrs a, zmodSpin (u v)) *
          ((1 - w) / (1 + w))) := by ring
  rw [hrearr, hspin]
  rcases zmodTwo_eq_zero_or_one (r a + ∑ v ∈ G.factorNbrs a, u v) with h | h <;> rw [h]
  · simp only [ZMod.val_zero, pow_zero, zmodSpin_zero, one_mul]; field_simp; ring
  · simp only [ZMod.val_one, pow_one, zmodSpin_one, neg_mul, one_mul]; field_simp; ring

/-- **Paramagnetic fixed point (parity-check corollary)**: when `0 < w` and every factor has
degree `≥ 2`, `tanhCoupling` lies strictly inside `(-1, 1)` and `dVar ≡ 0` is a fixed point of
`tanhVarToFactor G (tanhFactorToVar G r w ·)`. -/
theorem tanhVarToFactor_tanhFactorToVar_zero [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (r : F → ZMod 2) {w : ℝ} (hw : 0 < w)
    (hdeg : ∀ a : F, 2 ≤ (G.factorNbrs a).card) (v : V) (a : F) :
    |tanhCoupling r w a| < 1 ∧
      tanhVarToFactor G (tanhFactorToVar G r w (fun _ _ ↦ 0)) v a = 0 := by
  refine ⟨abs_tanhCoupling_lt_one r hw a, ?_⟩
  rw [← tauTanhVarToFactor_zero_eq_tanhVarToFactor, ← tauTanhFactorToVar_tanhCoupling_fun]
  exact tauTanhVarToFactor_tauTanhFactorToVar_zero G (tanhCoupling r w) hdeg v a

/-- **Paramagnetic Bethe free energy (parity-check corollary)**: when `-1 < w` and every factor
has degree `≥ 2`, each parity-check factor Bethe partition is strictly positive and
`parityBetheFreeEnergy` at `dVar ≡ 0` equals
`-(Fintype.card V : ℝ) * Real.log 2 - (Fintype.card F : ℝ) * Real.log ((1 + w) / 2)`,
independent of the syndrome `r : F → ZMod 2`. -/
theorem parityBetheFreeEnergy_zero [Fintype V] [Fintype F] [DecidableEq V]
    (G : FactorGraph V F) (r : F → ZMod 2) {w : ℝ} (hw : -1 < w)
    (hdeg : ∀ a : F, 2 ≤ (G.factorNbrs a).card) :
    (∀ a : F, 0 < parityFactorBethePartition G r w (fun _ _ ↦ 0) a) ∧
    parityBetheFreeEnergy G r w (fun _ _ ↦ 0) (tanhFactorToVar G r w (fun _ _ ↦ 0)) =
      -(Fintype.card V : ℝ) * Real.log 2 -
        (Fintype.card F : ℝ) * Real.log ((1 + w) / 2) := by
  obtain ⟨hfac1, hbethe0⟩ := betheFreeEnergy_zero G (tanhCoupling r w) hdeg
  have hterm : ∀ a : F, parityFactorBethePartition G r w (fun _ _ ↦ 0) a = (1 + w) / 2 := fun a ↦ by
    simp [parityFactorBethePartition, hfac1 a]
  refine ⟨fun a ↦ by rw [hterm a]; linarith, ?_⟩
  have hF0 : ∑ a : F, Real.log (factorBethePartition G (tanhCoupling r w) (fun _ _ ↦ 0) a) = 0 := by
    simp [hfac1]
  have hFp : ∑ a : F, Real.log (parityFactorBethePartition G r w (fun _ _ ↦ 0) a) =
      (Fintype.card F : ℝ) * Real.log ((1 + w) / 2) := by simp_rw [hterm]; simp
  rw [parityBetheFreeEnergy_def, hFp]
  rw [betheFreeEnergy_def, hF0, tauTanhFactorToVar_tanhCoupling_fun] at hbethe0
  linarith

/-- **Degree-1 instability (parity-check corollary)**: if a factor `a` has unique neighbor `v₀`
and `v₀` has another neighbor `a₁ ≠ a` whose remaining incident factors `a' ≠ a, a₁` all have
degree `≥ 2`, then for `0 < w` and `w ≠ 1`, the zero configuration `dVar ≡ 0` has nonzero
update at `(v₀, a₁)`. -/
theorem exists_tanhVarToFactor_tanhFactorToVar_zero_ne_zero [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (r : F → ZMod 2) {w : ℝ} (hw : 0 < w) (hw₁ : w ≠ 1)
    {a a₁ : F} {v₀ : V} (ha : G.factorNbrs a = {v₀}) (hne : a₁ ≠ a)
    (hdeg : ∀ a' ∈ G.varNbrs v₀, a' ≠ a → a' ≠ a₁ → 2 ≤ (G.factorNbrs a').card) :
    tanhVarToFactor G (tanhFactorToVar G r w (fun _ _ ↦ 0)) v₀ a₁ ≠ 0 := by
  rw [← tauTanhVarToFactor_zero_eq_tanhVarToFactor, ← tauTanhFactorToVar_tanhCoupling_fun,
    tauTanhVarToFactor_tauTanhFactorToVar_zero_eq G (tanhCoupling r w)
      (abs_tanhCoupling_lt_one r hw a) ha hne hdeg]
  exact tanhCoupling_ne_zero r hw hw₁ a

/-- Whenever a factor `a` has degree `1` (`G.factorNbrs a = {v₀}`) and `v₀` has degree `≥ 2` with
all other incident factors having degree `≥ 2`, `dVar ≡ 0` is not a BP fixed point for `0 < w`,
`w ≠ 1`. -/
theorem not_fixedPoint_zero_of_factorNbrs_card_eq_one [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (r : F → ZMod 2) {w : ℝ} (hw : 0 < w) (hw₁ : w ≠ 1)
    {a : F} {v₀ : V} (ha : G.factorNbrs a = {v₀})
    (hv₀ : 2 ≤ (G.varNbrs v₀).card)
    (hdeg : ∀ a' ∈ G.varNbrs v₀, a' ≠ a → 2 ≤ (G.factorNbrs a').card) :
    (fun v' a' ↦ tanhVarToFactor G (tanhFactorToVar G r w (fun _ _ ↦ 0)) v' a') ≠
      (fun _ _ ↦ 0) := by
  have hfun : (fun v' a' ↦ tanhVarToFactor G (tanhFactorToVar G r w (fun _ _ ↦ 0)) v' a') =
      (fun v' a' ↦ tauTanhVarToFactor G 0
        (tauTanhFactorToVar G (tanhCoupling r w) (fun _ _ ↦ 0)) v' a') :=
    funext fun v' ↦ funext fun a' ↦ (tauTanhVarToFactor_zero_eq_tanhVarToFactor G _ v' a').symm
  rw [hfun]
  exact not_tauFixedPoint_zero_of_factorNbrs_card_eq_one G (tanhCoupling r w)
    (abs_tanhCoupling_lt_one r hw a) (tanhCoupling_ne_zero r hw hw₁ a) ha hv₀ hdeg

/-- **Bethe Free Energy Exactness on Acyclic Factor Graphs (parity-check corollary)**: if
`G.leviGraph` is acyclic and `(dVar, dFac)` is a BP fixed point for `0 < w`, then
`-parityBetheFreeEnergy G r w dVar dFac` equals
`Real.log (factorPartition (fun _ ↦ ZMod 2) (parityFactor G r w))`. -/
theorem neg_parityBetheFreeEnergy_eq_log_factorPartition_of_isAcyclic
    [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (hG : G.leviGraph.IsAcyclic)
    (r : F → ZMod 2) {w : ℝ} (hw : 0 < w)
    (dVar : V → F → ℝ) (dFac : F → V → ℝ)
    (hdVar : ∀ v a, v ∈ G.factorNbrs a → dVar v a = tanhVarToFactor G dFac v a)
    (hdFac : ∀ a v, v ∈ G.factorNbrs a → dFac a v = tanhFactorToVar G r w dVar a v) :
    -parityBetheFreeEnergy G r w dVar dFac =
      Real.log (factorPartition (fun _ ↦ ZMod 2) (parityFactor G r w)) := by
  have h1w_pos : 0 < (1 + w) / 2 := by linarith
  have h1w : 1 + w ≠ 0 := by linarith
  have hdVar' : ∀ v a, v ∈ G.factorNbrs a → dVar v a = tauTanhVarToFactor G 0 dFac v a :=
    fun v a hva ↦ (hdVar v a hva).trans (tauTanhVarToFactor_zero_eq_tanhVarToFactor G dFac v a).symm
  have hgen := neg_betheFreeEnergy_eq_log_tauPartition_of_isAcyclic G hG 0 (tanhCoupling r w)
    (fun _ ↦ by norm_num) (abs_tanhCoupling_lt_one r hw) dVar dFac hdVar' hdFac
  have hpart_eq : factorPartition (fun _ ↦ ZMod 2) (parityFactor G r w) =
      ((1 + w) / 2) ^ Fintype.card F * tauPartition G 0 (tanhCoupling r w) := by
    rw [factorPartition_def, tauPartition_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [parityFactor_eq_half_mul G r h1w, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ]; simp
  have hF_pos : ∀ a : F, 0 < factorBethePartition G (tanhCoupling r w) dVar a := fun a ↦
    factorBethePartition_pos G (tanhCoupling r w) dVar a (abs_tanhCoupling_lt_one r hw a)
      fun v hv ↦ by rw [hdVar v a hv]; exact (abs_tanhVarToFactor_lt_one G dFac v a).le
  have hlogF : (∑ a : F, Real.log (parityFactorBethePartition G r w dVar a)) =
      (Fintype.card F : ℝ) * Real.log ((1 + w) / 2) +
        ∑ a : F, Real.log (factorBethePartition G (tanhCoupling r w) dVar a) := by
    have hterm : ∀ a : F, Real.log (parityFactorBethePartition G r w dVar a) =
        Real.log ((1 + w) / 2) +
          Real.log (factorBethePartition G (tanhCoupling r w) dVar a) := fun a ↦ by
      rw [parityFactorBethePartition, Real.log_mul h1w_pos.ne' (hF_pos a).ne']
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hZ_pos : 0 < tauPartition G 0 (tanhCoupling r w) :=
    tauPartition_pos G (fun _ ↦ by norm_num) (abs_tanhCoupling_lt_one r hw)
  rw [hpart_eq, Real.log_mul (pow_pos h1w_pos _).ne' hZ_pos.ne', Real.log_pow,
    parityBetheFreeEnergy_def, hlogF]
  rw [betheFreeEnergy_def] at hgen; linarith

/-- **Existence of BP fixed points on acyclic factor graphs (parity-check corollary)**: for every
finite acyclic factor graph `G` and `0 < w`, there exists a BP fixed point `(dVar, dFac)`
satisfying the tanh equations everywhere. -/
theorem exists_bpFixedPoint_of_isAcyclic
    [Finite V] [Finite F] [DecidableEq V] [DecidableEq F]
    (G : FactorGraph V F) (hG : G.leviGraph.IsAcyclic) (r : F → ZMod 2) (w : ℝ) (hw : 0 < w) :
    ∃ (dVar : V → F → ℝ) (dFac : F → V → ℝ),
      (∀ v a, dVar v a = tanhVarToFactor G dFac v a) ∧
      (∀ a v, dFac a v = tanhFactorToVar G r w dVar a v) := by
  obtain ⟨dV, dF, hdV, hdF⟩ := exists_tauBPFixedPoint_of_isAcyclic G hG 0 (tanhCoupling r w)
    (fun _ ↦ by norm_num) (abs_tanhCoupling_lt_one r hw)
  exact ⟨dV, dF,
    fun v a ↦ (hdV v a).trans (tauTanhVarToFactor_zero_eq_tanhVarToFactor G dF v a), hdF⟩

end ParityCheckSpecialization

section BetheWitnesses

private theorem exists_nontrivial_bethe_witnesses :
    (∃ (dVar : Fin 3 → Fin 2 → ℝ) (dFac : Fin 2 → Fin 3 → ℝ),
      -betheFreeEnergy treeParityFactorGraph (fun _ ↦ (1 / 3 : ℝ))
          (fun a ↦ if a = 0 then (1 / 2 : ℝ) else -(1 / 4 : ℝ)) dVar dFac =
        Real.log (tauPartition treeParityFactorGraph (fun _ ↦ (1 / 3 : ℝ))
          (fun a ↦ if a = 0 then (1 / 2 : ℝ) else -(1 / 4 : ℝ)))) ∧
    (∀ τ : Fin 3 → ℝ, betheFreeEnergy cycleParityFactorGraph 0 τ (fun _ _ ↦ 0)
        (tauTanhFactorToVar cycleParityFactorGraph τ (fun _ _ ↦ 0)) = -(3 : ℝ) * Real.log 2) ∧
    (∀ r : Fin 3 → ZMod 2, parityBetheFreeEnergy cycleParityFactorGraph r 2 (fun _ _ ↦ 0)
        (tanhFactorToVar cycleParityFactorGraph r 2 (fun _ _ ↦ 0)) =
        -(3 : ℝ) * Real.log 2 - (3 : ℝ) * Real.log ((1 + 2) / 2)) ∧
    ((fun v' a' ↦ tanhVarToFactor unaryCheckFactorGraph
        (tanhFactorToVar unaryCheckFactorGraph 0 2 (fun _ _ ↦ 0)) v' a') ≠ (fun _ _ ↦ 0)) ∧
    (∃ (dVar : Fin 3 → Fin 2 → ℝ) (dFac : Fin 2 → Fin 3 → ℝ),
      -parityBetheFreeEnergy treeParityFactorGraph 0 2 dVar dFac =
        Real.log (factorPartition (fun _ ↦ ZMod 2) (parityFactor treeParityFactorGraph 0 2))) := by
  let θ : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let τ : Fin 2 → ℝ := fun a ↦ if a = 0 then (1 / 2 : ℝ) else -(1 / 4 : ℝ)
  have hθ : ∀ v : Fin 3, |θ v| < 1 := fun _ ↦ by norm_num [θ]
  have hτ : ∀ a : Fin 2, |τ a| < 1 := fun a ↦ by fin_cases a <;> norm_num [τ]
  obtain ⟨dVg, dFg, hdVg, hdFg⟩ := exists_tauBPFixedPoint_of_isAcyclic
    treeParityFactorGraph treeParityFactorGraph_isAcyclic θ τ hθ hτ
  obtain ⟨dVp, dFp, hdVp, hdFp⟩ := exists_bpFixedPoint_of_isAcyclic
    treeParityFactorGraph treeParityFactorGraph_isAcyclic 0 2 (by norm_num)
  refine ⟨⟨dVg, dFg, neg_betheFreeEnergy_eq_log_tauPartition_of_isAcyclic
      treeParityFactorGraph treeParityFactorGraph_isAcyclic θ τ hθ hτ dVg dFg
      (fun v a _ ↦ hdVg v a) (fun a v _ ↦ hdFg a v)⟩,
    fun τ' ↦ by simpa using (betheFreeEnergy_zero cycleParityFactorGraph τ'
        cycleParityFactorGraph_deg_and_girth.1).2,
    fun r ↦ by simpa using (parityBetheFreeEnergy_zero cycleParityFactorGraph r
        (by norm_num : (-1 : ℝ) < 2) cycleParityFactorGraph_deg_and_girth.1).2,
    not_fixedPoint_zero_of_factorNbrs_card_eq_one unaryCheckFactorGraph 0 (by norm_num)
      (by norm_num) (a := 0) (v₀ := 0) rfl (by decide)
      (fun a' _ hne ↦ by fin_cases a' <;> simp_all),
    ⟨dVp, dFp, neg_parityBetheFreeEnergy_eq_log_factorPartition_of_isAcyclic
      treeParityFactorGraph treeParityFactorGraph_isAcyclic 0 (by norm_num) dVp dFp
      (fun v a _ ↦ hdVp v a) (fun a v _ ↦ hdFp a v)⟩⟩

end BetheWitnesses

end PaperLib.ProbabilityTheory
