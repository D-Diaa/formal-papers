module

public import PaperLib.LinearAlgebra.QuantumInformation.QuantumTangentKernel

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Cyclic Nearest-Neighbor Parameterized Circuits and Infinite-Width QNTK Limit

This module instantiates the parameterized-circuit and QNTK concentration framework on a canonical
depth-1 cyclic nearest-neighbor ansatz on `m` qubits with cyclic coordinate data encoding:

1. **Cyclic coordinate encoding and modular frequency approximation** (`CyclicCoordinateEncoding`):
   `QuantumInformation.cyclicCoordEncode`, modular residue counting bounds, and uniform `O(d / m)`
   approximation of coordinate-averaged functions over `Fin m` by `Fin d` averages.
2. **Depth-1 cyclic nearest-neighbor QNN circuit and light cones** (`CyclicNNCircuitConstruction`):
   `QuantumInformation.cyclicPrevQubit`, `QuantumInformation.cyclicNextQubit`,
   `QuantumInformation.cyclicEncodingBlock`, `QuantumInformation.cyclicRotLayerBlock`,
   `QuantumInformation.cyclicCZBlock`, `QuantumInformation.cyclicNNCircuit`,
   `QuantumInformation.cyclicNNObsSupp`, `QuantumInformation.cyclicNNOutput`,
   `QuantumInformation.cyclicNNLimitingQNTK`, parameter count `1`, past and future light-cone
   cardinality bounds `≤ 3`, exact single-qubit expectation
   `f_k(x; θ) = cos (2 * (θ_k + x_{k mod d}))`, exact empirical QNTK, and exact analytic QNTK
   `K^{(m)}(x, x') = (2 / m) ∑_k cos (2 * (x̃_k - x̃'_k))`.
3. **Analytic QNTK limit, output moments, and finite-width concentration** (`CyclicNNLimitAndTail`):
   uniform `O(d / m)` convergence `|K^{(m)}(x, x') - K̄(x, x')| ≤ 2 * d / m`, zero-mean and
   limiting covariance of QNN outputs under `qnnInitMeasure m`, and explicit `m = O(ε⁻² log(2B/δ)
   + d/ε)` threshold ensuring `P(|K̂_θ(x, x') - K̄(x, x')| ≥ ε) ≤ δ / max B 1`.

## Main declarations

- `QuantumInformation.cyclicCoordEncode`, `QuantumInformation.cyclicCoordEncode_def`,
  `QuantumInformation.cyclicCoordEncode_apply`.
- `QuantumInformation.cyclicPrevQubit`, `QuantumInformation.cyclicNextQubit`,
  `QuantumInformation.cyclicEncodingBlock`, `QuantumInformation.cyclicRotLayerBlock`,
  `QuantumInformation.cyclicCZBlock`, `QuantumInformation.cyclicNNCircuit`,
  `QuantumInformation.cyclicNNObsSupp`, `QuantumInformation.cyclicNNOutput`,
  `QuantumInformation.cyclicNNLimitingQNTK`.
- `QuantumInformation.circuitParamCount_cyclicNNCircuit`,
  `QuantumInformation.card_circuitPastLightCone_cyclicNNCircuit_le`,
  `QuantumInformation.card_circuitFutureLightCone_cyclicNNCircuit_le`.
- `QuantumInformation.circuitObsExpectation_cyclicNNCircuit`,
  `QuantumInformation.empiricalQNTK_cyclicNNCircuit`,
  `QuantumInformation.analyticQNTK_cyclicNNCircuit`,
  `QuantumInformation.abs_analyticQNTK_cyclicNNCircuit_sub_limiting_le`,
  `QuantumInformation.integral_cyclicNNOutput_eq_zero`,
  `QuantumInformation.integral_cyclicNNOutput_mul_eq`,
  `QuantumInformation.exists_cyclicNNCircuit_concentration_threshold`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace ENNReal NNReal

namespace QuantumInformation

section CyclicCoordinateEncoding

/-- Cyclic coordinate data encoding mapping `x : EuclideanSpace ℝ (Fin d)` to qubit
`k : Fin m` via `x_{k mod d}`. -/
def cyclicCoordEncode {d m : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) (k : Fin m) : ℝ :=
  x.ofLp ⟨k.val % d, Nat.mod_lt k.val hd⟩

/-- Definitional expansion of `cyclicCoordEncode`. -/
lemma cyclicCoordEncode_def {d m : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    cyclicCoordEncode (m := m) hd x = fun k ↦ x.ofLp ⟨k.val % d, Nat.mod_lt k.val hd⟩ := by rfl

/-- Pointwise evaluation of `cyclicCoordEncode`. -/
@[simp, grind =] lemma cyclicCoordEncode_apply {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    cyclicCoordEncode hd x k = x.ofLp ⟨k.val % d, Nat.mod_lt k.val hd⟩ := by rfl

private lemma card_filter_mod_ge_div {m : ℕ} (hm : 0 < m) {d : ℕ} (hd : 0 < d) (r : Fin d) :
    m / d ≤ (Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card := by
  let S := Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val
  let f : ℕ → Fin m := fun q ↦
    if hq : q < m / d then
      ⟨q * d + r.val, by
        have h1 : q * d + d ≤ (m / d) * d := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right d (Nat.succ_le_of_lt hq)
        have h2 : (m / d) * d ≤ m := Nat.div_mul_le_self m d
        omega⟩
    else ⟨0, hm⟩
  have hf_val : ∀ q (hq : q < m / d), (f q).val = q * d + r.val := fun q hq ↦ by
    dsimp only [f]
    split
    · rfl
    · contradiction
  have hinj : ∀ q₁ ∈ Finset.range (m / d), ∀ q₂ ∈ Finset.range (m / d),
      f q₁ = f q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_range] at hq₁ hq₂
    have hval := congrArg Fin.val heq
    rw [hf_val q₁ hq₁, hf_val q₂ hq₂] at hval
    have hmul : q₁ * d = q₂ * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  have himg : Finset.image f (Finset.range (m / d)) ⊆ S := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨q, hq, rfl⟩ := hk
    rw [Finset.mem_range] at hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hf_val q hq]
    simp only [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_eq_of_lt r.isLt]
  calc m / d = (Finset.range (m / d)).card := (Finset.card_range _).symm
    _ = (Finset.image f (Finset.range (m / d))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ S.card := Finset.card_le_card himg

private lemma card_filter_mod_le_div_succ (m : ℕ) {d : ℕ} (r : Fin d) :
    (Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card ≤ m / d + 1 := by
  let S := Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val
  let g : Fin m → ℕ := fun k ↦ k.val / d
  have hinj : ∀ k₁ ∈ S, ∀ k₂ ∈ S, g k₁ = g k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    ext
    have h1 := (Nat.div_add_mod k₁.val d).symm
    have h2 := (Nat.div_add_mod k₂.val d).symm
    dsimp only [g] at heq
    rw [heq, hk₁] at h1
    rw [hk₂] at h2
    omega
  have himg : Finset.image g S ⊆ Finset.range (m / d + 1) := by
    intro q hq
    rw [Finset.mem_image] at hq
    obtain ⟨k, _, rfl⟩ := hq
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right k.isLt.le)
  calc S.card = (Finset.image g S).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (m / d + 1)).card := Finset.card_le_card himg
    _ = m / d + 1 := Finset.card_range _

private lemma abs_card_mod_div_sub_inv_le {m d : ℕ} (hm : 0 < m) (hd : 0 < d) (r : Fin d) :
    |((Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card : ℝ) / (m : ℝ) -
        1 / (d : ℝ)| ≤ 1 / (m : ℝ) := by
  set c : ℕ := (Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card
  have hc_ge : m / d ≤ c := card_filter_mod_ge_div hm hd r
  have hc_le : c ≤ m / d + 1 := card_filter_mod_le_div_succ m r
  have hmul_le : (m / d) * d ≤ m := Nat.div_mul_le_self m d
  have hm_lt : m < (m / d + 1) * d := by
    rw [Nat.add_mul, one_mul, mul_comm (m / d) d]
    calc m = d * (m / d) + m % d := (Nat.div_add_mod m d).symm
      _ < d * (m / d) + d := Nat.add_lt_add_left (Nat.mod_lt m hd) _
  have hc1 : (m / d : ℕ) * d ≤ c * d := Nat.mul_le_mul_right d hc_ge
  have hc2 : c * d ≤ (m / d + 1) * d := Nat.mul_le_mul_right d hc_le
  have hlow : (m : ℝ) - (d : ℝ) ≤ (c : ℝ) * (d : ℝ) := by
    have h1 : ((m : ℕ) : ℝ) < (((m / d + 1) * d : ℕ) : ℝ) := Nat.cast_lt.mpr hm_lt
    have h2 : (((m / d) * d : ℕ) : ℝ) ≤ ((c * d : ℕ) : ℝ) := Nat.cast_le.mpr hc1
    push_cast at h1 h2
    linarith
  have hhigh : (c : ℝ) * (d : ℝ) ≤ (m : ℝ) + (d : ℝ) := by
    have h1 : (((m / d) * d : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_le.mpr hmul_le
    have h2 : ((c * d : ℕ) : ℝ) ≤ (((m / d + 1) * d : ℕ) : ℝ) := Nat.cast_le.mpr hc2
    push_cast at h1 h2
    linarith
  have hnum : |(c : ℝ) * (d : ℝ) - (m : ℝ)| ≤ (d : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have heq : (c : ℝ) / (m : ℝ) - 1 / (d : ℝ) =
      ((c : ℝ) * (d : ℝ) - (m : ℝ)) / ((m : ℝ) * (d : ℝ)) := by
    field_simp [hm_pos.ne', hd_pos.ne']
  rw [heq, abs_div, abs_of_pos (mul_pos hm_pos hd_pos)]
  calc |(c : ℝ) * (d : ℝ) - (m : ℝ)| / ((m : ℝ) * (d : ℝ))
      ≤ (d : ℝ) / ((m : ℝ) * (d : ℝ)) := div_le_div_of_nonneg_right hnum (mul_pos hm_pos hd_pos).le
    _ = 1 / (m : ℝ) := by field_simp [hm_pos.ne', hd_pos.ne']

private lemma abs_avg_mod_sub_avg_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {g : Fin d → ℝ} {B : ℝ} (hg : ∀ r : Fin d, |g r| ≤ B) :
    |(1 / (m : ℝ)) * ∑ k : Fin m, g ⟨k.val % d, Nat.mod_lt k.val hd⟩ -
        (1 / (d : ℝ)) * ∑ r : Fin d, g r| ≤ B * (d : ℝ) / (m : ℝ) := by
  have hB : 0 ≤ B := (abs_nonneg (g ⟨0, hd⟩)).trans (hg ⟨0, hd⟩)
  have hsplit : ∑ k : Fin m, g ⟨k.val % d, Nat.mod_lt k.val hd⟩ =
      ∑ r : Fin d,
        ((Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card : ℝ) * g r := by
    have hfib := Finset.sum_fiberwise (s := (Finset.univ : Finset (Fin m)))
      (g := fun k : Fin m ↦ (⟨k.val % d, Nat.mod_lt k.val hd⟩ : Fin d))
      (f := fun k : Fin m ↦ g ⟨k.val % d, Nat.mod_lt k.val hd⟩)
    rw [← hfib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hcongr : ∑ k ∈ Finset.univ.filter
          (fun k : Fin m ↦ (⟨k.val % d, Nat.mod_lt k.val hd⟩ : Fin d) = r),
          g ⟨k.val % d, Nat.mod_lt k.val hd⟩ =
        ∑ _k ∈ Finset.univ.filter (fun k : Fin m ↦ k.val % d = r.val), g r := by
      refine Finset.sum_congr ?_ fun k hk ↦ ?_
      · ext k; simp [Fin.ext_iff]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        congr 1; exact Fin.ext hk
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ r : Fin d,
          ((1 / (m : ℝ)) *
              (((Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card : ℝ) * g r) -
            (1 / (d : ℝ)) * g r)|
      ≤ ∑ r : Fin d,
          |(1 / (m : ℝ)) *
              (((Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card : ℝ) * g r) -
            (1 / (d : ℝ)) * g r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r : Fin d,
          |((Finset.univ.filter fun k : Fin m ↦ k.val % d = r.val).card : ℝ) / (m : ℝ) -
              1 / (d : ℝ)| * |g r| := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← abs_mul]
        congr 1; ring
    _ ≤ ∑ _r : Fin d, (1 / (m : ℝ)) * B :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul (abs_card_mod_div_sub_inv_le hm hd r) (hg r) (abs_nonneg _) (by positivity)
    _ = B * (d : ℝ) / (m : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end CyclicCoordinateEncoding

section CyclicNNCircuitConstruction

/-- Previous cyclic qubit index `(k + (m - 1)) mod m` in `Fin m`. -/
def cyclicPrevQubit {m : ℕ} (k : Fin m) : Fin m :=
  ⟨(k.val + (m - 1)) % m, Nat.mod_lt _ k.pos⟩

/-- Next cyclic qubit index `(k + 1) mod m` in `Fin m`. -/
def cyclicNextQubit {m : ℕ} (k : Fin m) : Fin m :=
  ⟨(k.val + 1) % m, Nat.mod_lt _ k.pos⟩

/-- Equivalence `cyclicNextQubit q = k ↔ q = cyclicPrevQubit k`. -/
lemma cyclicNextQubit_eq_iff {m : ℕ} (q k : Fin m) :
    cyclicNextQubit q = k ↔ q = cyclicPrevQubit k := by
  have hm : 0 < m := k.pos
  constructor <;> intro h <;> ext <;> have hval := congrArg Fin.val h <;>
    simp only [cyclicNextQubit, cyclicPrevQubit] at hval ⊢
  · by_cases hq : q.val + 1 < m
    · rw [Nat.mod_eq_of_lt hq] at hval
      have heq : k.val + (m - 1) = m + q.val := by omega
      rw [heq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt q.isLt]
    · have hqm : q.val + 1 = m := by omega
      rw [hqm, Nat.mod_self] at hval
      rw [← hval, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  · by_cases hk : k.val = 0
    · rw [hk, zero_add, Nat.mod_eq_of_lt (by omega)] at hval
      rw [hval, show m - 1 + 1 = m by omega, Nat.mod_self, hk]
    · have hk1 : k.val + (m - 1) = m + (k.val - 1) := by omega
      rw [hk1, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)] at hval
      rw [hval, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]

private lemma filter_map_eq_singleton_of_nodup {α β : Type*} (l : List α) (hl : l.Nodup)
    (f : α → β) (p : β → Bool) (x₀ : α) (hx₀ : x₀ ∈ l)
    (hp : ∀ x ∈ l, p (f x) = true ↔ x = x₀) :
    (l.map f).filter p = [f x₀] := by
  induction l with
  | nil => cases hx₀
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.filter_cons]
    by_cases hax : a = x₀
    · subst hax
      have hpa : p (f a) = true := (hp a List.mem_cons_self).mpr rfl
      have has_nil : (as.map f).filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        rw [List.mem_map] at hb
        obtain ⟨x, hx, rfl⟩ := hb
        have hne : x ≠ a := fun h ↦ hl.1 (h ▸ hx)
        by_contra hpt
        exact hne ((hp x (List.mem_cons_of_mem _ hx)).mp (by simpa using hpt))
      simp [hpa, has_nil]
    · have hpf : p (f a) = false :=
        Bool.eq_false_iff.mpr fun hpt ↦ hax ((hp a List.mem_cons_self).mp hpt)
      have hx_mem : x₀ ∈ as := (List.mem_cons.mp hx₀).resolve_left (Ne.symm hax)
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih hl.2 hx_mem fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)

private lemma pairwise_map_of_finRange {m : ℕ} {β : Type*} (f : Fin m → β) (R : β → β → Prop)
    (hR : ∀ i j : Fin m, i ≠ j → R (f i) (f j)) :
    ((List.finRange m).map f).Pairwise R := by
  rw [List.pairwise_map]
  exact (List.nodup_finRange m).imp_of_mem fun {i j} _ _ hij ↦ hR i j hij

/-- Encoding block applying `R_x(cyclicCoordEncode hd x q)` on every qubit `q : Fin m`. -/
noncomputable def cyclicEncodingBlock {d m : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    CircuitBlock m m where
  gates := (List.finRange m).map fun q ↦
    ParamGate.fixed
      { unitary := pauliRotLinearIsometryEquiv (pauliXOp q) (isSymmetric_pauliXOp q)
          (pauliXOp_comp_self q) (cyclicCoordEncode hd x q)
        supp := {q}
        hasQubitSupport := by
          rw [pauliRotLinearIsometryEquiv_toLinearMap]
          exact hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp q) _ }
  pairwiseComm := fun θ ↦ by
    rw [List.map_map]
    refine pairwise_map_of_finRange _ _ fun i j hij ↦ commute_of_hasQubitSupport_disjoint
      (S := {i}) (T := {j}) ?_ ?_ (Finset.disjoint_singleton.mpr hij)
    · dsimp only [Function.comp_def]
      rw [ParamGate.eval_unitary, ParamGate.unitary_fixed, pauliRotLinearIsometryEquiv_toLinearMap]
      exact hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp i) _
    · dsimp only [Function.comp_def]
      rw [ParamGate.eval_unitary, ParamGate.unitary_fixed, pauliRotLinearIsometryEquiv_toLinearMap]
      exact hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp j) _

/-- Trainable single-qubit rotation layer applying `R_x(θ_q)` on each qubit `q : Fin m`. -/
noncomputable def cyclicRotLayerBlock (m : ℕ) : CircuitBlock m m where
  gates := (List.finRange m).map fun q ↦
    ParamGate.rot q (pauliXOp q) (isSymmetric_pauliXOp q) (pauliXOp_comp_self q)
      {q} (hasQubitSupport_pauliXOp q)
  pairwiseComm := fun θ ↦ by
    rw [List.map_map]
    refine pairwise_map_of_finRange _ _ fun i j hij ↦ commute_of_hasQubitSupport_disjoint
      (S := {i}) (T := {j}) ?_ ?_ (Finset.disjoint_singleton.mpr hij)
    · dsimp only [Function.comp_def]
      rw [ParamGate.eval_unitary, ParamGate.unitary_rot, pauliRotLinearIsometryEquiv_toLinearMap]
      exact hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp i) _
    · dsimp only [Function.comp_def]
      rw [ParamGate.eval_unitary, ParamGate.unitary_rot, pauliRotLinearIsometryEquiv_toLinearMap]
      exact hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp j) _

/-- Cyclic nearest-neighbor entangler block applying `CZ(q, (q + 1) mod m)` across all
`q : Fin m` (including wrap-around). -/
noncomputable def cyclicCZBlock (m : ℕ) : CircuitBlock m m where
  gates := (List.finRange m).map fun q ↦
    ParamGate.fixed
      { unitary := czLinearIsometryEquiv q (cyclicNextQubit q)
        supp := {q, cyclicNextQubit q}
        hasQubitSupport := by
          rw [czLinearIsometryEquiv_toLinearMap]
          exact hasQubitSupport_czOp q (cyclicNextQubit q) }
  pairwiseComm := fun θ ↦ by
    rw [List.map_map]
    refine pairwise_map_of_finRange _ _ fun i j _ ↦ ?_
    dsimp only [Function.comp_def]
    simp_rw [ParamGate.eval_unitary, ParamGate.unitary_fixed, czLinearIsometryEquiv_toLinearMap]
    exact czOp_comm i (cyclicNextQubit i) j (cyclicNextQubit j)

/-- Depth-1 cyclic nearest-neighbor QNN circuit consisting of coordinate encoding, single-qubit
`R_x` rotations, and cyclic nearest-neighbor `CZ` entanglers. -/
noncomputable def cyclicNNCircuit {d m : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    List (CircuitBlock m m) :=
  [cyclicEncodingBlock hd x, cyclicRotLayerBlock m, cyclicCZBlock m]

/-- Single-qubit observable support `{k}` for the `k`-th local measurement `Z_k`. -/
def cyclicNNObsSupp (m : ℕ) (k : Fin m) : Finset (Fin m) := {k}

/-- Definitional expansion of `cyclicNNObsSupp`. -/
lemma cyclicNNObsSupp_def (m : ℕ) (k : Fin m) : cyclicNNObsSupp m k = {k} := by rfl

/-- Depth-1 cyclic nearest-neighbor QNN output normalized by `√m`:
`(1 / √m) ∑_{k=0}^{m-1} ⟨0^m | U(x; θ)† Z_k U(x; θ) | 0^m⟩`. -/
noncomputable def cyclicNNOutput {d m : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d))
    (θ : Fin m → ℝ) : ℝ :=
  qnnOutput (Real.sqrt m) (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x) pauliZOp θ

/-- Definitional expansion of `cyclicNNOutput`. -/
lemma cyclicNNOutput_def {d m : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    cyclicNNOutput (m := m) hd x =
      qnnOutput (Real.sqrt m) (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x) pauliZOp := by rfl

/-- Pointwise evaluation of `cyclicNNOutput`. -/
@[simp, grind =] lemma cyclicNNOutput_apply {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin m → ℝ) :
    cyclicNNOutput hd x θ =
      qnnOutput (Real.sqrt m) (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x) pauliZOp θ := by
  rfl

/-- Infinite-width limiting analytic QNTK of the cyclic nearest-neighbor circuit:
`K̄(x, x') = (2 / d) ∑_{r=0}^{d-1} cos (2 * (x_r - x'_r))`. -/
noncomputable def cyclicNNLimitingQNTK {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 / (d : ℝ)) * ∑ r : Fin d, Real.cos (2 * (x.ofLp r - x'.ofLp r))

/-- Definitional expansion of `cyclicNNLimitingQNTK`. -/
lemma cyclicNNLimitingQNTK_def {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) :
    cyclicNNLimitingQNTK x x' =
      (2 / (d : ℝ)) * ∑ r : Fin d, Real.cos (2 * (x.ofLp r - x'.ofLp r)) := by rfl

/-- Strictly positive diagonal of `cyclicNNLimitingQNTK` when `0 < d`. -/
lemma cyclicNNLimitingQNTK_self {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    cyclicNNLimitingQNTK x x = 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [cyclicNNLimitingQNTK_def]
  simp only [sub_self, mul_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hd0]

/-- Symmetry of `cyclicNNLimitingQNTK`. -/
lemma cyclicNNLimitingQNTK_symm {d : ℕ} (x x' : EuclideanSpace ℝ (Fin d)) :
    cyclicNNLimitingQNTK x x' = cyclicNNLimitingQNTK x' x := by
  rw [cyclicNNLimitingQNTK_def, cyclicNNLimitingQNTK_def]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Real.cos_neg]; congr 1; ring

/-- Every parameter `i : Fin m` occurs in exactly one parameterized gate of
`cyclicNNCircuit hd x`. -/
theorem circuitParamCount_cyclicNNCircuit {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    circuitParamCount (cyclicNNCircuit hd x) i = 1 := by
  have hc_enc : blockParamCount (cyclicEncodingBlock hd x) i = 0 := by
    rw [blockParamCount_def, cyclicEncodingBlock, List.countP_map, List.countP_eq_zero]
    intro q _
    dsimp only [Function.comp_def]
    simp [ParamGate.usesParam_fixed]
  have hc_cz : blockParamCount (cyclicCZBlock m) i = 0 := by
    rw [blockParamCount_def, cyclicCZBlock, List.countP_map, List.countP_eq_zero]
    intro q _
    dsimp only [Function.comp_def]
    simp [ParamGate.usesParam_fixed]
  have hc_rot : blockParamCount (cyclicRotLayerBlock m) i = 1 := by
    rw [blockParamCount_def, cyclicRotLayerBlock, List.countP_map]
    have hfn : ∀ q : Fin m, ParamGate.usesParam i (ParamGate.rot q (pauliXOp q)
          (isSymmetric_pauliXOp q) (pauliXOp_comp_self q) {q} (hasQubitSupport_pauliXOp q)) =
        decide (q = i) := fun q ↦ ParamGate.usesParam_rot i q _ _ _ _ _
    simp_rw [Function.comp_def, hfn]
    rw [List.countP_eq_length_filter]
    have hfilt : (List.finRange m).filter (fun q ↦ decide (q = i)) = [i] := by
      have h := filter_map_eq_singleton_of_nodup (List.finRange m) (List.nodup_finRange m)
        id (fun q ↦ decide (q = i)) i (List.mem_finRange i) fun q _ ↦ by simp
      simpa using h
    rw [hfilt, List.length_singleton]
  simp [cyclicNNCircuit, hc_enc, hc_cz, hc_rot]

private lemma mem_blockBackwardQubits_cyclicCZ_iff {m : ℕ} (k r : Fin m) :
    r ∈ blockBackwardQubits (cyclicCZBlock m) {k} ↔
      r = cyclicPrevQubit k ∨ r = k ∨ r = cyclicNextQubit k := by
  rw [mem_blockBackwardQubits]
  constructor
  · rintro (hr | ⟨g, hg, hnd, hrg⟩)
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp hr))
    · simp only [cyclicCZBlock, List.mem_map, List.mem_finRange, true_and] at hg
      obtain ⟨q, rfl⟩ := hg
      simp only [ParamGate.supp_fixed] at hnd hrg
      have hk_mem : k = q ∨ k = cyclicNextQubit q := by
        by_contra hnot; push Not at hnot
        exact hnd (Finset.disjoint_singleton_right.mpr (by simp [hnot.1, hnot.2]))
      rcases hk_mem with rfl | hkq
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hrg
        rcases hrg with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have hqp : q = cyclicPrevQubit k := (cyclicNextQubit_eq_iff q k).mp hkq.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hrg
        rcases hrg with rfl | rfl
        · exact Or.inl hqp
        · exact Or.inr (Or.inl hkq.symm)
  · rintro (rfl | rfl | rfl)
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨cyclicPrevQubit k, List.mem_finRange _, rfl⟩, ?_, ?_⟩
      · have hnp : cyclicNextQubit (cyclicPrevQubit k) = k :=
          (cyclicNextQubit_eq_iff (cyclicPrevQubit k) k).mpr rfl
        simp [Finset.disjoint_singleton_right, hnp]
      · simp
    · exact Or.inl (Finset.mem_singleton_self _)
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨k, List.mem_finRange _, rfl⟩, ?_, ?_⟩
      · simp [Finset.disjoint_singleton_right]
      · simp

/-- Past light cone of `cyclicNNCircuit hd x` for observable `Z_k` is contained in
`{k - 1, k, k + 1}` (mod `m`). -/
lemma circuitPastLightCone_cyclicNNCircuit_subset {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    circuitPastLightCone (cyclicNNCircuit hd x) (cyclicNNObsSupp m k) ⊆
      {cyclicPrevQubit k, k, cyclicNextQubit k} := by
  intro i hi
  simp only [cyclicNNCircuit, cyclicNNObsSupp_def, circuitPastLightCone_cons,
    circuitPastLightCone_nil, circuitBackwardQubits_cons, circuitBackwardQubits_nil,
    Finset.mem_union, Finset.notMem_empty, or_false] at hi
  rcases hi with hi_enc | hi_rot | hi_cz
  · rw [mem_blockPastLightCone] at hi_enc
    obtain ⟨g, hg, _, hopt⟩ := hi_enc
    simp only [cyclicEncodingBlock, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨_, rfl⟩ := hg
    simp at hopt
  · rw [mem_blockPastLightCone] at hi_rot
    obtain ⟨g, hg, hnd, hopt⟩ := hi_rot
    simp only [cyclicRotLayerBlock, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨q, rfl⟩ := hg
    simp only [ParamGate.paramOpt_rot, Option.some.injEq, ParamGate.supp_rot] at hopt hnd
    subst hopt
    have hmem : q ∈ blockBackwardQubits (cyclicCZBlock m) {k} := by
      by_contra hnot
      exact hnd (Finset.disjoint_singleton_left.mpr hnot)
    rw [mem_blockBackwardQubits_cyclicCZ_iff] at hmem
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  · rw [mem_blockPastLightCone] at hi_cz
    obtain ⟨g, hg, _, hopt⟩ := hi_cz
    simp only [cyclicCZBlock, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨_, rfl⟩ := hg
    simp at hopt

/-- Every past light cone of `cyclicNNCircuit hd x` has cardinality at most `3`. -/
theorem card_circuitPastLightCone_cyclicNNCircuit_le {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin m) :
    (circuitPastLightCone (cyclicNNCircuit hd x) (cyclicNNObsSupp m k)).card ≤ 3 :=
  (Finset.card_le_card (circuitPastLightCone_cyclicNNCircuit_subset hd x k)).trans
    (by
      refine (Finset.card_insert_le _ _).trans ?_
      have h2 : ({k, cyclicNextQubit k} : Finset (Fin m)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega)

/-- Future light cone of parameter `i` in `cyclicNNCircuit hd x` is contained in
`{i - 1, i, i + 1}` (mod `m`). -/
lemma circuitFutureLightCone_cyclicNNCircuit_subset {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    circuitFutureLightCone (cyclicNNCircuit hd x) (cyclicNNObsSupp m) i ⊆
      {cyclicPrevQubit i, i, cyclicNextQubit i} := by
  intro k hk
  rw [mem_circuitFutureLightCone_iff] at hk
  have hsub := circuitPastLightCone_cyclicNNCircuit_subset hd x k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
  rcases hsub with h | rfl | h
  · exact Or.inr (Or.inr ((cyclicNextQubit_eq_iff i k).mpr h).symm)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ((cyclicNextQubit_eq_iff k i).mp h.symm)

/-- Every future light cone of `cyclicNNCircuit hd x` has cardinality at most `3`. -/
theorem card_circuitFutureLightCone_cyclicNNCircuit_le {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (circuitFutureLightCone (cyclicNNCircuit hd x) (cyclicNNObsSupp m) i).card ≤ 3 :=
  (Finset.card_le_card (circuitFutureLightCone_cyclicNNCircuit_subset hd x i)).trans
    (by
      refine (Finset.card_insert_le _ _).trans ?_
      have h2 : ({i, cyclicNextQubit i} : Finset (Fin m)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega)

private lemma blockUnitary_singleton_conj {m : ℕ} (u : SupportedUnitary m)
    (O : QubitSpace m →ₗ[ℂ] QubitSpace m) :
    (blockUnitary [u]).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary [u]).toLinearMap =
      u.unitary.symm.toLinearMap ∘ₗ O ∘ₗ u.unitary.toLinearMap := by
  have hb : blockUnitary [u] = u.unitary := by
    rw [blockUnitary_cons, blockUnitary_nil]
    ext ψ; rfl
  rw [hb]

private lemma conj_blockUnitary_eq_self_of_comm {m : ℕ} (O : QubitSpace m →ₗ[ℂ] QubitSpace m) :
    ∀ gs : List (SupportedUnitary m),
      (∀ g ∈ gs, g.unitary.toLinearMap ∘ₗ O = O ∘ₗ g.unitary.toLinearMap) →
      (blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ (blockUnitary gs).toLinearMap = O
  | [], _ => by
    have hb : blockUnitary ([] : List (SupportedUnitary m)) =
        LinearIsometryEquiv.refl ℂ (QubitSpace m) := blockUnitary_nil
    rw [hb]; ext ψ; simp
  | g :: gs, hgs => by
    have hg := hgs g List.mem_cons_self
    have ih :=
      conj_blockUnitary_eq_self_of_comm O gs fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')
    have h1 : (blockUnitary (g :: gs)).toLinearMap =
        (blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap := by
      rw [blockUnitary_cons]; rfl
    have h2 : (blockUnitary (g :: gs)).symm.toLinearMap =
        g.unitary.symm.toLinearMap ∘ₗ (blockUnitary gs).symm.toLinearMap := by
      rw [blockUnitary_cons]; rfl
    have hinv_g : g.unitary.symm.toLinearMap ∘ₗ O ∘ₗ g.unitary.toLinearMap = O := by
      rw [← hg, ← LinearMap.comp_assoc]
      ext ψ; simp
    rw [h1, h2, show (g.unitary.symm.toLinearMap ∘ₗ (blockUnitary gs).symm.toLinearMap) ∘ₗ
        O ∘ₗ ((blockUnitary gs).toLinearMap ∘ₗ g.unitary.toLinearMap) =
        g.unitary.symm.toLinearMap ∘ₗ ((blockUnitary gs).symm.toLinearMap ∘ₗ O ∘ₗ
          (blockUnitary gs).toLinearMap) ∘ₗ g.unitary.toLinearMap by
        simp only [LinearMap.comp_assoc],
      ih, hinv_g]

/-- Exact single-qubit expectation of `Z_k` under the depth-1 cyclic nearest-neighbor circuit:
`⟨0^m | U(x; θ)† Z_k U(x; θ) | 0^m⟩ = cos (2 * (θ_k + x_{k mod d}))`. -/
theorem circuitObsExpectation_cyclicNNCircuit {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin m) (θ : Fin m → ℝ) :
    circuitObsExpectation (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x) (pauliZOp k) θ =
      Real.cos (2 * (θ k + cyclicCoordEncode hd x k)) := by
  have hcz_comm : ∀ g ∈ (cyclicCZBlock m).gates.map (·.eval θ),
      g.unitary.toLinearMap ∘ₗ pauliZOp k = pauliZOp k ∘ₗ g.unitary.toLinearMap := by
    intro g hg
    simp only [cyclicCZBlock, List.mem_map, List.mem_finRange, true_and] at hg
    obtain ⟨_, ⟨q, rfl⟩, rfl⟩ := hg
    rw [ParamGate.eval_unitary, ParamGate.unitary_fixed, czLinearIsometryEquiv_toLinearMap,
      ← czOp_self k]
    exact czOp_comm q (cyclicNextQubit q) k k
  have hcz_conj := conj_blockUnitary_eq_self_of_comm (pauliZOp k)
    ((cyclicCZBlock m).gates.map (·.eval θ)) hcz_comm
  have hrot_red := conj_blockUnitary_eq_filter_and_hasQubitSupport (hasQubitSupport_pauliZOp k)
    ((cyclicRotLayerBlock m).gates.map (·.eval θ)) ((cyclicRotLayerBlock m).pairwiseComm θ)
  let rotGate : Fin m → SupportedUnitary m := fun q ↦
    (ParamGate.rot q (pauliXOp q) (isSymmetric_pauliXOp q) (pauliXOp_comp_self q)
      {q} (hasQubitSupport_pauliXOp q)).eval θ
  have hrot_filt : ((cyclicRotLayerBlock m).gates.map (·.eval θ)).filter
        (fun g : SupportedUnitary m ↦ decide (¬ Disjoint g.supp {k})) = [rotGate k] := by
    rw [cyclicRotLayerBlock, List.map_map]
    refine filter_map_eq_singleton_of_nodup (List.finRange m) (List.nodup_finRange m) rotGate
      (fun g : SupportedUnitary m ↦ decide (¬ Disjoint g.supp {k})) k (List.mem_finRange k)
      fun q _ ↦ ?_
    simp [rotGate, ParamGate.eval_supp]
  have hrot_conj : (blockUnitary ((cyclicRotLayerBlock m).gates.map (·.eval θ))).symm.toLinearMap ∘ₗ
        pauliZOp k ∘ₗ (blockUnitary ((cyclicRotLayerBlock m).gates.map (·.eval θ))).toLinearMap =
      (pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k) (pauliXOp_comp_self k)
          (θ k)).symm.toLinearMap ∘ₗ
        pauliZOp k ∘ₗ
        (pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k) (pauliXOp_comp_self k)
          (θ k)).toLinearMap := by
    rw [hrot_red.1, hrot_filt, blockUnitary_singleton_conj]
    simp only [rotGate, ParamGate.eval_unitary, ParamGate.unitary_rot]
  have hrot_supp : HasQubitSupport {k}
      ((pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k) (pauliXOp_comp_self k)
          (θ k)).symm.toLinearMap ∘ₗ
        pauliZOp k ∘ₗ
        (pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k) (pauliXOp_comp_self k)
          (θ k)).toLinearMap) := by
    have hU := (pauliRotLinearIsometryEquiv_toLinearMap (pauliXOp k) (isSymmetric_pauliXOp k)
      (pauliXOp_comp_self k) (θ k)).symm ▸
      hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp k) (θ k)
    exact hasQubitSupport_comp (hasQubitSupport_linearIsometryEquiv_symm hU)
      (hasQubitSupport_comp (hasQubitSupport_pauliZOp k) hU)
  have henc_red := conj_blockUnitary_eq_filter_and_hasQubitSupport hrot_supp
    ((cyclicEncodingBlock hd x).gates.map (·.eval θ)) ((cyclicEncodingBlock hd x).pairwiseComm θ)
  let encUnit : Fin m → SupportedUnitary m := fun q ↦
    { unitary := pauliRotLinearIsometryEquiv (pauliXOp q) (isSymmetric_pauliXOp q)
        (pauliXOp_comp_self q) (cyclicCoordEncode hd x q)
      supp := {q}
      hasQubitSupport := (pauliRotLinearIsometryEquiv_toLinearMap (pauliXOp q)
        (isSymmetric_pauliXOp q) (pauliXOp_comp_self q) _).symm ▸
        hasQubitSupport_pauliRotOp (hasQubitSupport_pauliXOp q) _ }
  let encGate : Fin m → SupportedUnitary m := fun q ↦
    (ParamGate.fixed (encUnit q) : ParamGate m m).eval θ
  have henc_filt : ((cyclicEncodingBlock hd x).gates.map (·.eval θ)).filter
        (fun g : SupportedUnitary m ↦ decide (¬ Disjoint g.supp {k})) = [encGate k] := by
    rw [cyclicEncodingBlock, List.map_map]
    refine filter_map_eq_singleton_of_nodup (List.finRange m) (List.nodup_finRange m) encGate
      (fun g : SupportedUnitary m ↦ decide (¬ Disjoint g.supp {k})) k (List.mem_finRange k)
      fun q _ ↦ ?_
    simp [encGate, encUnit, ParamGate.eval_supp]
  have henc_conj :
      (blockUnitary ((cyclicEncodingBlock hd x).gates.map (·.eval θ))).symm.toLinearMap ∘ₗ
        ((pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k) (pauliXOp_comp_self k)
            (θ k)).symm.toLinearMap ∘ₗ
          pauliZOp k ∘ₗ
          (pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k) (pauliXOp_comp_self k)
            (θ k)).toLinearMap) ∘ₗ
        (blockUnitary ((cyclicEncodingBlock hd x).gates.map (·.eval θ))).toLinearMap =
      (pauliRotOp (pauliXOp k) (-(θ k + cyclicCoordEncode hd x k))) ∘ₗ
        pauliZOp k ∘ₗ
        (pauliRotOp (pauliXOp k) (θ k + cyclicCoordEncode hd x k)) := by
    rw [henc_red.1, henc_filt, blockUnitary_singleton_conj]
    simp only [encGate, ParamGate.eval_unitary, ParamGate.unitary_fixed]
    have hs1 : (encUnit k).unitary.toLinearMap =
        pauliRotOp (pauliXOp k) (cyclicCoordEncode hd x k) := by
      dsimp only [encUnit]; exact pauliRotLinearIsometryEquiv_toLinearMap _ _ _ _
    have hs2 : (pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k)
          (pauliXOp_comp_self k) (θ k)).toLinearMap = pauliRotOp (pauliXOp k) (θ k) :=
      pauliRotLinearIsometryEquiv_toLinearMap _ _ _ _
    have hs1' : (encUnit k).unitary.symm.toLinearMap =
        pauliRotOp (pauliXOp k) (-cyclicCoordEncode hd x k) := by
      dsimp only [encUnit]; rw [pauliRotLinearIsometryEquiv_symm]
      exact pauliRotLinearIsometryEquiv_toLinearMap _ _ _ _
    have hs2' : (pauliRotLinearIsometryEquiv (pauliXOp k) (isSymmetric_pauliXOp k)
          (pauliXOp_comp_self k) (θ k)).symm.toLinearMap = pauliRotOp (pauliXOp k) (-θ k) := by
      rw [pauliRotLinearIsometryEquiv_symm]; exact pauliRotLinearIsometryEquiv_toLinearMap _ _ _ _
    rw [hs1, hs2, hs1', hs2']
    have hr1 := pauliRotOp_add (pauliXOp_comp_self k) (-cyclicCoordEncode hd x k) (-θ k)
    have hr2 := pauliRotOp_add (pauliXOp_comp_self k) (θ k) (cyclicCoordEncode hd x k)
    rw [show -cyclicCoordEncode hd x k + -θ k = -(θ k + cyclicCoordEncode hd x k) by ring] at hr1
    rw [show pauliRotOp (pauliXOp k) (-cyclicCoordEncode hd x k) ∘ₗ
          (pauliRotOp (pauliXOp k) (-θ k) ∘ₗ pauliZOp k ∘ₗ pauliRotOp (pauliXOp k) (θ k)) ∘ₗ
          pauliRotOp (pauliXOp k) (cyclicCoordEncode hd x k) =
        (pauliRotOp (pauliXOp k) (-cyclicCoordEncode hd x k) ∘ₗ pauliRotOp (pauliXOp k) (-θ k)) ∘ₗ
          pauliZOp k ∘ₗ
          (pauliRotOp (pauliXOp k) (θ k) ∘ₗ pauliRotOp (pauliXOp k) (cyclicCoordEncode hd x k)) by
        simp only [LinearMap.comp_assoc],
      ← hr1, ← hr2]
  set ψ₀ : QubitSpace m := ket fun _ ↦ false
  set U := paramCircuitUnitary (cyclicNNCircuit hd x) θ
  have hU_expect : circuitObsExpectation ψ₀ (cyclicNNCircuit hd x) (pauliZOp k) θ =
      expectationValue (U.symm.toLinearMap ∘ₗ pauliZOp k ∘ₗ U.toLinearMap) ψ₀ := by
    simp only [circuitObsExpectation_apply, expectationValue_apply, LinearMap.comp_apply]
    change (⟪U ψ₀, pauliZOp k (U ψ₀)⟫_ℂ).re = (⟪ψ₀, U.symm (pauliZOp k (U ψ₀))⟫_ℂ).re
    rw [← U.symm.inner_map_map (U ψ₀) (pauliZOp k (U ψ₀)), U.symm_apply_apply]
  have hU_conj : U.symm.toLinearMap ∘ₗ pauliZOp k ∘ₗ U.toLinearMap =
      pauliRotOp (pauliXOp k) (-(θ k + cyclicCoordEncode hd x k)) ∘ₗ
        pauliZOp k ∘ₗ pauliRotOp (pauliXOp k) (θ k + cyclicCoordEncode hd x k) := by
    let U₁ := blockUnitary ((cyclicEncodingBlock hd x).gates.map (·.eval θ))
    let U₂ := blockUnitary ((cyclicRotLayerBlock m).gates.map (·.eval θ))
    let U₃ := blockUnitary ((cyclicCZBlock m).gates.map (·.eval θ))
    have hU_eq : U =
        U₁.trans (U₂.trans (U₃.trans (LinearIsometryEquiv.refl ℂ (QubitSpace m)))) := by
      dsimp only [U, cyclicNNCircuit, U₁, U₂, U₃]
      rw [paramCircuitUnitary_cons, paramCircuitUnitary_cons, paramCircuitUnitary_cons,
        paramCircuitUnitary_nil]
    have hU_to : U.toLinearMap = U₃.toLinearMap ∘ₗ U₂.toLinearMap ∘ₗ U₁.toLinearMap := by
      rw [hU_eq]; ext ψ; rfl
    have hU_symm : U.symm.toLinearMap =
        U₁.symm.toLinearMap ∘ₗ U₂.symm.toLinearMap ∘ₗ U₃.symm.toLinearMap := by
      rw [hU_eq]; ext ψ; rfl
    rw [hU_to, hU_symm]
    calc (U₁.symm.toLinearMap ∘ₗ U₂.symm.toLinearMap ∘ₗ U₃.symm.toLinearMap) ∘ₗ pauliZOp k ∘ₗ
            (U₃.toLinearMap ∘ₗ U₂.toLinearMap ∘ₗ U₁.toLinearMap)
        = U₁.symm.toLinearMap ∘ₗ (U₂.symm.toLinearMap ∘ₗ (U₃.symm.toLinearMap ∘ₗ pauliZOp k ∘ₗ
            U₃.toLinearMap) ∘ₗ U₂.toLinearMap) ∘ₗ U₁.toLinearMap := by
          simp only [LinearMap.comp_assoc]
      _ = U₁.symm.toLinearMap ∘ₗ (U₂.symm.toLinearMap ∘ₗ pauliZOp k ∘ₗ U₂.toLinearMap) ∘ₗ
            U₁.toLinearMap := by rw [hcz_conj]
      _ = U₁.symm.toLinearMap ∘ₗ _ ∘ₗ U₁.toLinearMap := by rw [hrot_conj]
      _ = pauliRotOp (pauliXOp k) (-(θ k + cyclicCoordEncode hd x k)) ∘ₗ pauliZOp k ∘ₗ
            pauliRotOp (pauliXOp k) (θ k + cyclicCoordEncode hd x k) := henc_conj
  rw [hU_expect, hU_conj]
  have hre : expectationValue (pauliRotOp (pauliXOp k) (-(θ k + cyclicCoordEncode hd x k)) ∘ₗ
        pauliZOp k ∘ₗ pauliRotOp (pauliXOp k) (θ k + cyclicCoordEncode hd x k)) ψ₀ =
      expectationValue (pauliZOp k)
        (pauliRotOp (pauliXOp k) (θ k + cyclicCoordEncode hd x k) ψ₀) := by
    simp only [expectationValue_apply, LinearMap.comp_apply]
    have hadj := inner_pauliRotOp_left (isSymmetric_pauliXOp k)
      (θ k + cyclicCoordEncode hd x k) ψ₀
      (pauliZOp k (pauliRotOp (pauliXOp k) (θ k + cyclicCoordEncode hd x k) ψ₀))
    rw [← hadj]
  rw [hre]
  exact expectationValue_pauliZOp_pauliRotOp_pauliXOp_ket_zero k (θ k + cyclicCoordEncode hd x k)

/-- Exact partial derivative of `cyclicNNOutput hd x` with respect to parameter `θ j`. -/
theorem qnnPartialDeriv_cyclicNNCircuit {d m : ℕ} (hd : 0 < d)
    (x : EuclideanSpace ℝ (Fin d)) (θ : Fin m → ℝ) (j : Fin m) :
    qnnPartialDeriv (Real.sqrt m) (ket fun _ : Fin m ↦ false) (cyclicNNCircuit hd x) pauliZOp
        θ j =
      -(2 / Real.sqrt m) * Real.sin (2 * (θ j + cyclicCoordEncode hd x j)) := by
  rw [qnnPartialDeriv_apply]
  have hsum : (∑ k : Fin m, deriv (fun t ↦ circuitObsExpectation (ket fun _ : Fin m ↦ false)
        (cyclicNNCircuit hd x) (pauliZOp k) (Function.update θ j t)) (θ j)) =
      deriv (fun t ↦ Real.cos (2 * (Function.update θ j t j + cyclicCoordEncode hd x j)))
        (θ j) := by
    rw [Finset.sum_eq_single j]
    · congr 1; funext t; exact circuitObsExpectation_cyclicNNCircuit hd x j (Function.update θ j t)
    · intro k _ hkj
      have hconst : (fun t ↦ circuitObsExpectation (ket fun _ : Fin m ↦ false)
            (cyclicNNCircuit hd x) (pauliZOp k) (Function.update θ j t)) =
          fun _ ↦ Real.cos (2 * (θ k + cyclicCoordEncode hd x k)) := funext fun t ↦ by
        rw [circuitObsExpectation_cyclicNNCircuit, Function.update_of_ne hkj]
      rw [hconst, deriv_const]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  have hfn : (fun t ↦ Real.cos (2 * (Function.update θ j t j + cyclicCoordEncode hd x j))) =
      fun t ↦ Real.cos (2 * (t + cyclicCoordEncode hd x j)) :=
    funext fun t ↦ by rw [Function.update_self]
  rw [hfn]
  have hi : HasDerivAt (fun t : ℝ ↦ 2 * (t + cyclicCoordEncode hd x j)) 2 (θ j) := by
    simpa using (((hasDerivAt_id (θ j)).add_const (cyclicCoordEncode hd x j)).const_mul 2)
  have hd_cos := (Real.hasDerivAt_cos (2 * (θ j + cyclicCoordEncode hd x j))).comp (θ j) hi
  simp only [Function.comp_def] at hd_cos
  rw [hd_cos.deriv]; ring

/-- Exact empirical QNTK for the depth-1 cyclic nearest-neighbor circuit. -/
theorem empiricalQNTK_cyclicNNCircuit {d m : ℕ} (hd : 0 < d)
    (x x' : EuclideanSpace ℝ (Fin d)) (θ : Fin m → ℝ) :
    empiricalQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
        (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp θ =
      (4 / (m : ℝ)) * ∑ k : Fin m,
        Real.sin (2 * (θ k + cyclicCoordEncode hd x k)) *
          Real.sin (2 * (θ k + cyclicCoordEncode hd x' k)) := by
  rw [empiricalQNTK_eq_sum]
  simp_rw [qnnPartialDeriv_cyclicNNCircuit]
  have hterm : ∀ k : Fin m,
      (-(2 / Real.sqrt m) * Real.sin (2 * (θ k + cyclicCoordEncode hd x k))) *
          (-(2 / Real.sqrt m) * Real.sin (2 * (θ k + cyclicCoordEncode hd x' k))) =
        (4 / (m : ℝ)) *
          (Real.sin (2 * (θ k + cyclicCoordEncode hd x k)) *
            Real.sin (2 * (θ k + cyclicCoordEncode hd x' k))) := fun k ↦ by
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
    calc (-(2 / Real.sqrt m) * Real.sin (2 * (θ k + cyclicCoordEncode hd x k))) *
          (-(2 / Real.sqrt m) * Real.sin (2 * (θ k + cyclicCoordEncode hd x' k)))
        = (4 / (Real.sqrt m * Real.sqrt m)) *
            (Real.sin (2 * (θ k + cyclicCoordEncode hd x k)) *
              Real.sin (2 * (θ k + cyclicCoordEncode hd x' k))) := by ring
      _ = _ := by rw [hsq]
  simp_rw [hterm, ← Finset.mul_sum, div_one, one_mul]

private lemma integral_cos_four_add_uniformMeasure (a : ℝ) :
    ∫ t, Real.cos (4 * t + a) ∂TauCeti.Probability.uniformMeasure 0 Real.pi = 0 := by
  rw [TauCeti.Probability.integral_uniformMeasure Real.pi_pos.le]
  have hderiv : ∀ t ∈ Set.uIcc 0 Real.pi,
      HasDerivAt (fun s ↦ (1 / 4 : ℝ) * Real.sin (4 * s + a)) (Real.cos (4 * t + a)) t :=
    fun t _ ↦ by
      have hi : HasDerivAt (fun s : ℝ ↦ 4 * s + a) 4 t := by
        simpa using ((hasDerivAt_id t).const_mul (4 : ℝ)).add_const a
      refine ((Real.hasDerivAt_sin (4 * t + a)).comp t hi |>.const_mul (1 / 4 : ℝ)).congr_deriv ?_
      ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 Real.pi)
  have hpi : 4 * Real.pi + a = a + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [hint, hpi, Real.sin_add_nat_mul_two_pi, mul_zero, zero_add, sub_self, smul_zero]

private lemma integral_cos_two_add_uniformMeasure (a : ℝ) :
    ∫ t, Real.cos (2 * t + a) ∂TauCeti.Probability.uniformMeasure 0 Real.pi = 0 := by
  rw [TauCeti.Probability.integral_uniformMeasure Real.pi_pos.le]
  have hderiv : ∀ t ∈ Set.uIcc 0 Real.pi,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * Real.sin (2 * s + a)) (Real.cos (2 * t + a)) t :=
    fun t _ ↦ by
      have hi : HasDerivAt (fun s : ℝ ↦ 2 * s + a) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const a
      refine ((Real.hasDerivAt_sin (2 * t + a)).comp t hi |>.const_mul (1 / 2 : ℝ)).congr_deriv ?_
      ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (by fun_prop)).intervalIntegrable 0 Real.pi)
  have hpi : 2 * Real.pi + a = a + ((1 : ℕ) : ℝ) * (2 * Real.pi) := by ring
  rw [hint, hpi, Real.sin_add_nat_mul_two_pi, mul_zero, zero_add, sub_self, smul_zero]

private lemma integral_sin_mul_sin_uniformMeasure (a b : ℝ) :
    ∫ t, Real.sin (2 * (t + a)) * Real.sin (2 * (t + b))
        ∂TauCeti.Probability.uniformMeasure 0 Real.pi =
      (1 / 2 : ℝ) * Real.cos (2 * (a - b)) := by
  have heq : (fun t : ℝ ↦ Real.sin (2 * (t + a)) * Real.sin (2 * (t + b))) =
      fun t ↦ (1 / 2 : ℝ) * Real.cos (2 * (a - b)) -
        (1 / 2 : ℝ) * Real.cos (4 * t + 2 * (a + b)) := by
    funext t
    have hsub := Real.cos_sub (2 * (t + a)) (2 * (t + b))
    have hadd := Real.cos_add (2 * (t + a)) (2 * (t + b))
    rw [show 2 * (t + a) - 2 * (t + b) = 2 * (a - b) by ring] at hsub
    rw [show 2 * (t + a) + 2 * (t + b) = 4 * t + 2 * (a + b) by ring] at hadd
    linarith
  have hint1 : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * (a - b)))
      (TauCeti.Probability.uniformMeasure 0 Real.pi) := integrable_const _
  have hint2 : Integrable (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (4 * t + 2 * (a + b)))
      (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.integrable_uniformMeasure
      (((Real.continuous_cos.comp (by fun_prop)).const_mul _).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self)
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  rw [heq, integral_sub hint1 hint2, integral_const, integral_const_mul,
    integral_cos_four_add_uniformMeasure, mul_zero, sub_zero, probReal_univ, one_smul]

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hmain : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun x ↦ ∑ i ∈ t, f i x) μ ∧
        (∫ x, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x, f i x ∂μ := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      have hsub := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have ha_int := ht a (Finset.mem_insert_self a t)
      have hadd : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
        funext fun x ↦ Finset.sum_insert ha
      refine ⟨?_, ?_⟩
      · rw [hadd]; exact ha_int.add hsub.1
      · rw [hadd, integral_add ha_int hsub.1, hsub.2, Finset.sum_insert ha]
  exact (hmain s hf).2

private lemma abs_mul_le_one_of_abs_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a * b| ≤ 1 := by
  rw [abs_mul]
  calc |a| * |b| ≤ 1 * |b| := mul_le_mul_of_nonneg_right ha (abs_nonneg b)
    _ = |b| := one_mul _
    _ ≤ 1 := hb

/-- Exact analytic QNTK for the depth-1 cyclic nearest-neighbor circuit:
`K^{(m)}(x, x') = (2 / m) ∑_{k=0}^{m-1} cos (2 * (x_{k mod d} - x'_{k mod d}))`. -/
theorem analyticQNTK_cyclicNNCircuit {d m : ℕ} (hd : 0 < d)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
        (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp =
      (2 / (m : ℝ)) * ∑ k : Fin m,
        Real.cos (2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k)) := by
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  rw [analyticQNTK_def]
  simp_rw [empiricalQNTK_cyclicNNCircuit, qnnInitMeasure_def]
  rw [integral_const_mul, integral_finset_sum_real]
  · have hterm : ∀ k : Fin m,
        (∫ θ : Fin m → ℝ,
            Real.sin (2 * (θ k + cyclicCoordEncode hd x k)) *
              Real.sin (2 * (θ k + cyclicCoordEncode hd x' k))
            ∂Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) =
          (1 / 2 : ℝ) *
            Real.cos (2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k)) := by
      intro k
      have hint : Integrable (fun θ : Fin m → ℝ ↦
            Real.sin (2 * (θ k + cyclicCoordEncode hd x k)) *
              Real.sin (2 * (θ k + cyclicCoordEncode hd x' k)))
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) := by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun θ ↦ ?_)
        · exact ((Real.continuous_sin.comp (by fun_prop)).mul
            (Real.continuous_sin.comp (by fun_prop))).aestronglyMeasurable
        · rw [Real.norm_eq_abs]
          exact abs_mul_le_one_of_abs_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
      rw [← TauCeti.integral_integral_update_pi
        (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) k hint]
      simp_rw [Function.update_self, integral_sin_mul_sin_uniformMeasure]
      rw [integral_const, probReal_univ, one_smul]
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  · intro k _
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun θ ↦ ?_)
    · exact ((Real.continuous_sin.comp (by fun_prop)).mul
        (Real.continuous_sin.comp (by fun_prop))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_mul_le_one_of_abs_le_one (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)

end CyclicNNCircuitConstruction

section CyclicNNLimitAndTail

/-- Explicit `O(d / m)` convergence bound of the analytic QNTK of `cyclicNNCircuit` to
`cyclicNNLimitingQNTK`: `|K^{(m)}(x, x') - K̄(x, x')| ≤ 2 * d / m`. -/
theorem abs_analyticQNTK_cyclicNNCircuit_sub_limiting_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    |analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
        (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp -
      cyclicNNLimitingQNTK x x'| ≤ 2 * (d : ℝ) / (m : ℝ) := by
  rw [analyticQNTK_cyclicNNCircuit, cyclicNNLimitingQNTK_def]
  let g : Fin d → ℝ := fun r ↦ Real.cos (2 * (x.ofLp r - x'.ofLp r))
  have hg : ∀ r : Fin d, |g r| ≤ 1 := fun r ↦ Real.abs_cos_le_one _
  have h1 := abs_avg_mod_sub_avg_le hd hm hg
  rw [one_mul] at h1
  have heq : (2 / (m : ℝ)) * ∑ k : Fin m,
          Real.cos (2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k)) -
        (2 / (d : ℝ)) * ∑ r : Fin d, Real.cos (2 * (x.ofLp r - x'.ofLp r)) =
      2 * ((1 / (m : ℝ)) * ∑ k : Fin m, g ⟨k.val % d, Nat.mod_lt k.val hd⟩ -
        (1 / (d : ℝ)) * ∑ r : Fin d, g r) := by
    simp only [g, cyclicCoordEncode_apply]; ring
  rw [heq, abs_mul, abs_of_pos zero_lt_two]
  calc 2 * |(1 / (m : ℝ)) * ∑ k : Fin m, g ⟨k.val % d, Nat.mod_lt k.val hd⟩ -
          (1 / (d : ℝ)) * ∑ r : Fin d, g r|
      ≤ 2 * ((d : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1 zero_le_two
    _ = 2 * (d : ℝ) / (m : ℝ) := by ring

/-- Uniform zero expectation of the depth-1 cyclic nearest-neighbor QNN output:
`𝔼[f(x; θ)] = 0`. -/
theorem integral_cyclicNNOutput_eq_zero {d m : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ θ : Fin m → ℝ, cyclicNNOutput hd x θ ∂qnnInitMeasure m = 0 := by
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  simp_rw [cyclicNNOutput_apply, qnnOutput_apply, circuitObsExpectation_cyclicNNCircuit,
    qnnInitMeasure_def]
  rw [integral_const_mul, integral_finset_sum_real]
  · have hterm : ∀ k : Fin m,
        (∫ θ : Fin m → ℝ, Real.cos (2 * (θ k + cyclicCoordEncode hd x k))
            ∂Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) = 0 := by
      intro k
      have hint : Integrable (fun θ : Fin m → ℝ ↦
            Real.cos (2 * (θ k + cyclicCoordEncode hd x k)))
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) :=
        (integrable_const (1 : ℝ)).mono'
          (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      rw [← TauCeti.integral_integral_update_pi
        (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) k hint]
      simp_rw [Function.update_self, show ∀ t : ℝ, 2 * (t + cyclicCoordEncode hd x k) =
        2 * t + 2 * cyclicCoordEncode hd x k by intro t; ring,
        integral_cos_two_add_uniformMeasure]
      simp
    simp_rw [hterm]
    simp
  · intro k _
    exact (integrable_const (1 : ℝ)).mono'
      (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)

/-- Exact finite-width covariance of `cyclicNNOutput` under `qnnInitMeasure m` (with `0 < m`):
`𝔼[f(x; θ) f(x'; θ)] = (1 / (2 m)) ∑_{k=0}^{m-1} cos (2 * (x_{k mod d} - x'_{k mod d}))`. -/
theorem integral_cyclicNNOutput_mul_eq {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ θ : Fin m → ℝ, cyclicNNOutput hd x θ * cyclicNNOutput hd x' θ ∂qnnInitMeasure m =
      (1 / (2 * (m : ℝ))) * ∑ k : Fin m,
        Real.cos (2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k)) := by
  let : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 Real.pi) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure Real.pi_pos
  have hint_prod : ∀ k₁ k₂ : Fin m,
      Integrable (fun θ : Fin m → ℝ ↦
          Real.cos (2 * (θ k₁ + cyclicCoordEncode hd x k₁)) *
            Real.cos (2 * (θ k₂ + cyclicCoordEncode hd x' k₂)))
        (qnnInitMeasure m) := fun k₁ k₂ ↦
    (integrable_const (1 : ℝ)).mono'
      (((Real.continuous_cos.comp (by fun_prop)).mul
        (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun θ ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_le_one_of_abs_le_one (Real.abs_cos_le_one _) (Real.abs_cos_le_one _))
  have heq : (fun θ : Fin m → ℝ ↦ cyclicNNOutput hd x θ * cyclicNNOutput hd x' θ) =
      fun θ ↦ (1 / (m : ℝ)) * ∑ p : Fin m × Fin m,
        Real.cos (2 * (θ p.1 + cyclicCoordEncode hd x p.1)) *
          Real.cos (2 * (θ p.2 + cyclicCoordEncode hd x' p.2)) := by
    funext θ
    simp only [cyclicNNOutput_apply, qnnOutput_apply, circuitObsExpectation_cyclicNNCircuit]
    have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [mul_mul_mul_comm, one_div_mul_one_div, Real.mul_self_sqrt hm_nonneg, Finset.sum_mul_sum,
      Fintype.sum_prod_type]
  rw [heq, integral_const_mul, integral_finset_sum_real _ _ fun p _ ↦ hint_prod p.1 p.2]
  have hdiag : ∀ k : Fin m,
      (∫ θ : Fin m → ℝ,
          Real.cos (2 * (θ k + cyclicCoordEncode hd x k)) *
            Real.cos (2 * (θ k + cyclicCoordEncode hd x' k)) ∂qnnInitMeasure m) =
        (1 / 2 : ℝ) * Real.cos (2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k)) := by
    intro k
    have hcos_eq : (fun θ : Fin m → ℝ ↦
          Real.cos (2 * (θ k + cyclicCoordEncode hd x k)) *
            Real.cos (2 * (θ k + cyclicCoordEncode hd x' k))) =
        fun θ ↦ (1 / 2 : ℝ) *
            Real.cos (2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k)) +
          (1 / 2 : ℝ) * Real.cos (4 * θ k +
            2 * (cyclicCoordEncode hd x k + cyclicCoordEncode hd x' k)) := by
      funext θ
      have hsub := Real.cos_sub (2 * (θ k + cyclicCoordEncode hd x k))
        (2 * (θ k + cyclicCoordEncode hd x' k))
      have hadd := Real.cos_add (2 * (θ k + cyclicCoordEncode hd x k))
        (2 * (θ k + cyclicCoordEncode hd x' k))
      rw [show 2 * (θ k + cyclicCoordEncode hd x k) - 2 * (θ k + cyclicCoordEncode hd x' k) =
        2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k) by ring] at hsub
      rw [show 2 * (θ k + cyclicCoordEncode hd x k) + 2 * (θ k + cyclicCoordEncode hd x' k) =
        4 * θ k + 2 * (cyclicCoordEncode hd x k + cyclicCoordEncode hd x' k) by ring] at hadd
      linarith
    have hint2 : Integrable (fun θ : Fin m → ℝ ↦
          (1 / 2 : ℝ) * Real.cos (4 * θ k +
            2 * (cyclicCoordEncode hd x k + cyclicCoordEncode hd x' k))) (qnnInitMeasure m) :=
      (integrable_const (1 / 2 : ℝ)).mono'
        ((continuous_const.mul (Real.continuous_cos.comp (by fun_prop))).aestronglyMeasurable)
        (ae_of_all _ fun θ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
    rw [hcos_eq, integral_add (integrable_const _) hint2, integral_const, probReal_univ, one_smul]
    have hzero : (∫ θ : Fin m → ℝ, (1 / 2 : ℝ) * Real.cos (4 * θ k +
        2 * (cyclicCoordEncode hd x k + cyclicCoordEncode hd x' k)) ∂qnnInitMeasure m) = 0 := by
      rw [integral_const_mul, qnnInitMeasure_def]
      have hint_cos : Integrable (fun θ : Fin m → ℝ ↦ Real.cos (4 * θ k +
          2 * (cyclicCoordEncode hd x k + cyclicCoordEncode hd x' k)))
          (Measure.pi fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) :=
        (integrable_const (1 : ℝ)).mono'
          (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
          (ae_of_all _ fun θ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      rw [← TauCeti.integral_integral_update_pi
        (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) k hint_cos]
      simp [Function.update_self, integral_cos_four_add_uniformMeasure]
    rw [hzero, add_zero]
  have hoff : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      (∫ θ : Fin m → ℝ,
          Real.cos (2 * (θ k₁ + cyclicCoordEncode hd x k₁)) *
            Real.cos (2 * (θ k₂ + cyclicCoordEncode hd x' k₂)) ∂qnnInitMeasure m) = 0 := by
    intro k₁ k₂ hne
    rw [qnnInitMeasure_def, ← TauCeti.integral_integral_update_pi
      (fun _ : Fin m ↦ TauCeti.Probability.uniformMeasure 0 Real.pi) k₁
      (by simpa [qnnInitMeasure_def] using hint_prod k₁ k₂)]
    simp_rw [Function.update_self, Function.update_of_ne hne.symm, integral_mul_const]
    have hz : (∫ t : ℝ, Real.cos (2 * (t + cyclicCoordEncode hd x k₁))
        ∂TauCeti.Probability.uniformMeasure 0 Real.pi) = 0 := by
      simp_rw [show ∀ t : ℝ, 2 * (t + cyclicCoordEncode hd x k₁) =
        2 * t + 2 * cyclicCoordEncode hd x k₁ by intro t; ring]
      exact integral_cos_two_add_uniformMeasure _
    simp_rw [hz, zero_mul]
    simp
  have hsum_diag : (∑ p : Fin m × Fin m,
        ∫ θ : Fin m → ℝ,
          Real.cos (2 * (θ p.1 + cyclicCoordEncode hd x p.1)) *
            Real.cos (2 * (θ p.2 + cyclicCoordEncode hd x' p.2)) ∂qnnInitMeasure m) =
      ∑ k : Fin m, (1 / 2 : ℝ) *
        Real.cos (2 * (cyclicCoordEncode hd x k - cyclicCoordEncode hd x' k)) := by
    calc (∑ p : Fin m × Fin m, _)
        = ∑ k₁ : Fin m, ∑ k₂ : Fin m,
            ∫ θ : Fin m → ℝ,
              Real.cos (2 * (θ k₁ + cyclicCoordEncode hd x k₁)) *
                Real.cos (2 * (θ k₂ + cyclicCoordEncode hd x' k₂)) ∂qnnInitMeasure m :=
          Fintype.sum_prod_type _
      _ = ∑ k₁ : Fin m,
            ∫ θ : Fin m → ℝ,
              Real.cos (2 * (θ k₁ + cyclicCoordEncode hd x k₁)) *
                Real.cos (2 * (θ k₁ + cyclicCoordEncode hd x' k₁)) ∂qnnInitMeasure m := by
          refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
          exact Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ hoff k₁ k₂ hne.symm)
            (fun h ↦ absurd (Finset.mem_univ _) h)
      _ = _ := Finset.sum_congr rfl fun k _ ↦ hdiag k
  rw [hsum_diag, ← Finset.mul_sum]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hm0]

/-- Explicit `m = Ω(ε⁻² log(2B / δ) + d / ε)` width threshold for the depth-1 cyclic
nearest-neighbor QNN circuit: for all `m ≥ M₀`, light-cone scaling holds, the analytic QNTK lies
within `ε / 2` of `cyclicNNLimitingQNTK`, and the empirical QNTK concentrates within `ε` of
`cyclicNNLimitingQNTK` with failure probability at most `δ / max B 1`. -/
theorem exists_cyclicNNCircuit_concentration_threshold {d : ℕ} (hd : 0 < d)
    {ε δ B : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) / (Real.sqrt m) ^ 4 ≤
          ε ^ 2 / (512 * max (Real.log (2 * max B 1 / δ)) 1) ∧
        (∀ x x' : EuclideanSpace ℝ (Fin d),
          |analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
              (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp -
            cyclicNNLimitingQNTK x x'| ≤ ε / 2) ∧
        (∀ x x' : EuclideanSpace ℝ (Fin d),
          (qnnInitMeasure m).real {θ | ε ≤
              |empiricalQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
                  (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp θ -
                cyclicNNLimitingQNTK x x'|} ≤
            δ / max B 1) := by
  let B' := max B 1
  have hB'_ge : 1 ≤ B' := le_max_right B 1
  have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one hB'_ge
  let Lval := max (Real.log (2 * B' / δ)) 1
  have hL_ge : 1 ≤ Lval := le_max_right _ 1
  have hL_pos : 0 < Lval := lt_of_lt_of_le zero_lt_one hL_ge
  let C₁ : ℝ := 512 * 729 * Lval / ε ^ 2
  let C₂ : ℝ := 4 * (d : ℝ) / ε
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max C₁ (max C₂ 0))
  have hM₀_pos : 0 < M₀ := by
    have : (0 : ℝ) < M₀ := lt_of_le_of_lt (le_trans (le_max_right C₂ 0) (le_max_right C₁ _)) hM₀
    exact Nat.cast_pos.mp this
  refine ⟨M₀, hM₀_pos, fun m hm ↦ ?_⟩
  have hm_pos_nat : 0 < m := lt_of_lt_of_le hM₀_pos hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos_nat
  have hm_gt : max C₁ (max C₂ 0) < m := lt_of_lt_of_le hM₀ (Nat.cast_le.mpr hm)
  have hC₁_lt : C₁ < m := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hC₂_lt : C₂ < m := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt
  have hsq : (Real.sqrt (m : ℝ)) ^ 4 = (m : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hm_pos.le]
  have hscale : (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) / (Real.sqrt m) ^ 4 ≤
      ε ^ 2 / (512 * Lval) := by
    rw [hsq]
    have hnum : (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) / (m : ℝ) ^ 2 = 729 / (m : ℝ) := by
      field_simp [hm_pos.ne']; ring
    rw [hnum, div_le_div_iff₀ hm_pos (by positivity : 0 < 512 * Lval)]
    have h1 : 512 * 729 * Lval < (m : ℝ) * ε ^ 2 :=
      (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp hC₁_lt
    linarith
  have hdet : ∀ x x' : EuclideanSpace ℝ (Fin d),
      |analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
          (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp -
        cyclicNNLimitingQNTK x x'| ≤ ε / 2 := fun x x' ↦ by
    refine (abs_analyticQNTK_cyclicNNCircuit_sub_limiting_le hd hm_pos_nat x x').trans ?_
    rw [div_le_div_iff₀ hm_pos zero_lt_two]
    have h1 : 4 * (d : ℝ) < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hC₂_lt
    linarith
  refine ⟨hscale, hdet, fun x x' ↦ ?_⟩
  let emp := empiricalQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
    (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp
  let ana := analyticQNTK (Real.sqrt m) 1 (ket fun _ : Fin m ↦ false)
    (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') pauliZOp
  let lim := cyclicNNLimitingQNTK x x'
  have hsub : {θ : Fin m → ℝ | ε ≤ |emp θ - lim|} ⊆ {θ : Fin m → ℝ | ε / 2 ≤ |emp θ - ana|} := by
    intro θ hθ
    have htri : |emp θ - lim| ≤ |emp θ - ana| + |ana - lim| := by
      calc |emp θ - lim| = |(emp θ - ana) + (ana - lim)| := by ring_nf
        _ ≤ |emp θ - ana| + |ana - lim| := abs_add_le _ _
    have hd_bound := hdet x x'
    change ε ≤ |emp θ - lim| at hθ
    change ε / 2 ≤ |emp θ - ana|
    linarith
  have hconc := measureReal_abs_empiricalQNTK_sub_analyticQNTK_ge_le (m := m) (p := m) (κ := m)
    (L := 1) (Real.sqrt m) 1 (isNormalizedState_ket (fun _ : Fin m ↦ false))
    (cyclicNNCircuit hd x) (cyclicNNCircuit hd x') (cyclicNNObsSupp m)
    (fun k ↦ hasQubitSupport_pauliZOp k) (fun k ↦ isSymmetric_pauliZOp k)
    (fun k ψ ↦ (norm_pauliZOp k ψ).le) (M_cone := 3) (N_cone := 3)
    (fun i ↦ (circuitParamCount_cyclicNNCircuit hd x i).le)
    (fun i ↦ (circuitParamCount_cyclicNNCircuit hd x' i).le)
    (fun k ↦ card_circuitPastLightCone_cyclicNNCircuit_le hd x k)
    (fun k ↦ card_circuitPastLightCone_cyclicNNCircuit_le hd x' k)
    (fun i ↦ card_circuitFutureLightCone_cyclicNNCircuit_le hd x i)
    (fun i ↦ card_circuitFutureLightCone_cyclicNNCircuit_le hd x' i)
    (by simp) (half_pos hε).le
  have hexp_le : 2 * Real.exp (-((1 / 128 : ℝ) * (ε / 2) ^ 2 * 1 ^ 2 * (Real.sqrt m) ^ 4 /
      ((1 : ℝ) * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2))) ≤ δ / B' := by
    have hdiv_pos : 0 < (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) / (Real.sqrt m) ^ 4 := by
      rw [hsq]; positivity
    have hinv : Real.log (2 * B' / δ) ≤
        ((ε / 2) ^ 2 / 128) * ((Real.sqrt m) ^ 4 / (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2)) := by
      have hL1 : Real.log (2 * B' / δ) ≤ Lval := le_max_left _ 1
      have hsc2 : (512 * Lval) / ε ^ 2 ≤
          (Real.sqrt m) ^ 4 / (1 * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2) := by
        rw [← one_div_div (ε ^ 2) (512 * Lval), ← one_div_div ((1 * (m : ℝ) * (3 : ℝ) ^ 4 *
          (3 : ℝ) ^ 2)) ((Real.sqrt m) ^ 4)]
        exact one_div_le_one_div_of_le hdiv_pos hscale
      calc Real.log (2 * B' / δ) ≤ Lval := hL1
        _ = ((ε / 2) ^ 2 / 128) * ((512 * Lval) / ε ^ 2) := by field_simp [hε.ne']; ring
        _ ≤ ((ε / 2) ^ 2 / 128) * ((Real.sqrt m) ^ 4 / (1 * (m : ℝ) * (3 : ℝ) ^ 4 *
            (3 : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hsc2 (by positivity)
    have hlog_eq : -Real.log (2 * B' / δ) = Real.log (δ / (2 * B')) := by
      rw [← Real.log_inv, inv_div]
    have hneg : -((1 / 128 : ℝ) * (ε / 2) ^ 2 * 1 ^ 2 * (Real.sqrt m) ^ 4 /
          ((1 : ℝ) * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2)) ≤ Real.log (δ / (2 * B')) := by
      rw [← hlog_eq, neg_le_neg_iff]
      refine hinv.trans_eq ?_
      ring
    calc 2 * Real.exp (-((1 / 128 : ℝ) * (ε / 2) ^ 2 * 1 ^ 2 * (Real.sqrt m) ^ 4 /
            ((1 : ℝ) * (m : ℝ) * (3 : ℝ) ^ 4 * (3 : ℝ) ^ 2)))
        ≤ 2 * Real.exp (Real.log (δ / (2 * B'))) := by gcongr
      _ = 2 * (δ / (2 * B')) := by rw [Real.exp_log (by positivity)]
      _ = δ / B' := by ring
  simp only [Nat.cast_one, Nat.cast_ofNat] at hconc
  dsimp only [B'] at hexp_le
  exact (measureReal_mono hsub).trans (hconc.trans hexp_le)

end CyclicNNLimitAndTail

end QuantumInformation

end
