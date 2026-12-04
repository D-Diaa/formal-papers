module

public import PaperLib.Computability.Quantum.UnitQuaternion

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

/-!
# Polynomial-Length Solovay–Kitaev Synthesis on `SU(2)`

This module establishes the general Solovay–Kitaev commutator perturbation inequality and
polynomial-length synthesis (`O((max 1 (1 / ε)) ^ 3)`) on `PaperLib.Quantum.UnitQuat` for any
dense symmetric generating family, together with a concrete two-generator instantiation
(`su2GenC`, `su2GenD`) with `cos(θ / 2) = 1 / 4`, under standard Lean axioms.

## Main definitions

* `PaperLib.Quantum.evalWord`, `PaperLib.Quantum.invWord`: word evaluation and formal word
  inversion over an arbitrary generating family `gen : ι → UnitQuat`.
* `PaperLib.Quantum.su2GenC`, `PaperLib.Quantum.su2GenD`: concrete `UnitQuat` generators with
  `x0 = 1 / 4` and axes `(-√3 / 4, ±√3 / 4, 3 / 4)`.
* `PaperLib.Quantum.su2GenStep`, `PaperLib.Quantum.evalSU2Word`, `PaperLib.Quantum.invSU2Word`:
  word evaluation and inversion over `{su2GenC, su2GenC⁻¹, su2GenD, su2GenD⁻¹}`.

## Main results

* `PaperLib.Quantum.qdist_commutator_le`, `PaperLib.Quantum.qdist_commutator_le_half`:
  quantitative commutator perturbation and error-halving bounds on `UnitQuat`.
* `PaperLib.Quantum.exists_word_net`, `PaperLib.Quantum.exists_word_level`,
  `PaperLib.Quantum.exists_word_approx`, `PaperLib.Quantum.exists_symm_word_approx`:
  uniform finite-length nets, level-`r` commutator boosting, and `O((max 1 (1 / ε)) ^ 3)`
  Solovay–Kitaev synthesis for any dense symmetric generating family or set.
* `PaperLib.Quantum.evalSU2Word_append`, `PaperLib.Quantum.evalSU2Word_invSU2Word`,
  `PaperLib.Quantum.exists_su2Word_approx`: instantiation to `{su2GenC, su2GenD}` at precision
  `1 / (k + 1)` with word length `≤ C₀ * (k + 1) ^ 3`.

## References

* A. Yu. Kitaev, *Quantum computations: algorithms and error correction*, Russian Mathematical
  Surveys 52(6) (1997), 1191–1249, doi:10.1070/RM1997v052n06ABEH002155.
* C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*, Quantum Information & Computation
  6(1) (2006), 81–95, doi:10.26421/QIC6.1-6.
-/

namespace PaperLib.Quantum

open UnitQuat

section Quat4Perturbation

private abbrev Quat4 := ℝ × ℝ × ℝ × ℝ

private def qadd4 (a b : Quat4) : Quat4 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)

private def qsub4 (a b : Quat4) : Quat4 :=
  (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

private def qmul4 (a b : Quat4) : Quat4 :=
  (a.1 * b.1 - (a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2),
   a.1 * b.2.1 + b.1 * a.2.1 - (a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1),
   a.1 * b.2.2.1 + b.1 * a.2.2.1 - (a.2.2.2 * b.2.1 - a.2.1 * b.2.2.2),
   a.1 * b.2.2.2 + b.1 * a.2.2.2 - (a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1))

private noncomputable def qnorm4 (a : Quat4) : ℝ :=
  Real.sqrt (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2.1 ^ 2 + a.2.2.2 ^ 2)

private def emb4 (q : UnitQuat) : Quat4 := (q.x0, q.x1, q.x2, q.x3)

private lemma emb4_one : emb4 1 = (1, 0, 0, 0) := by
  ext <;> simp [emb4]

private lemma emb4_mul (p q : UnitQuat) : emb4 (p * q) = qmul4 (emb4 p) (emb4 q) := by
  ext <;> simp [emb4, qmul4]

private lemma qmul4_assoc (a b c : Quat4) : qmul4 (qmul4 a b) c = qmul4 a (qmul4 b c) := by
  ext <;> dsimp [qmul4] <;> ring

private lemma qmul4_one_right (a : Quat4) : qmul4 a (emb4 1) = a := by
  rw [emb4_one]; ext <;> dsimp [qmul4] <;> ring

private lemma qmul4_one_left (a : Quat4) : qmul4 (emb4 1) a = a := by
  rw [emb4_one]; ext <;> dsimp [qmul4] <;> ring

private lemma qmul4_sub_left (a b c : Quat4) :
    qmul4 (qsub4 a b) c = qsub4 (qmul4 a c) (qmul4 b c) := by
  ext <;> dsimp [qmul4, qsub4] <;> ring

private lemma qnorm4_nonneg (a : Quat4) : 0 ≤ qnorm4 a := Real.sqrt_nonneg _

private lemma qnorm4_mul (a b : Quat4) : qnorm4 (qmul4 a b) = qnorm4 a * qnorm4 b := by
  unfold qnorm4 qmul4
  rw [← Real.sqrt_mul (by positivity)]
  congr 1; dsimp; ring

private lemma qnorm4_add_le (a b : Quat4) : qnorm4 (qadd4 a b) ≤ qnorm4 a + qnorm4 b := by
  have hnn : 0 ≤ qnorm4 a + qnorm4 b := add_nonneg (qnorm4_nonneg a) (qnorm4_nonneg b)
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  rw [add_sq]
  unfold qnorm4 qadd4
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  dsimp
  have hcs : a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2 ≤
      Real.sqrt (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2.1 ^ 2 + a.2.2.2 ^ 2) *
        Real.sqrt (b.1 ^ 2 + b.2.1 ^ 2 + b.2.2.1 ^ 2 + b.2.2.2 ^ 2) := by
    by_cases hneg : a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2 ≤ 0
    · exact hneg.trans (by positivity)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg.le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [sq_nonneg (a.1 * b.2.1 - a.2.1 * b.1), sq_nonneg (a.1 * b.2.2.1 - a.2.2.1 * b.1),
        sq_nonneg (a.1 * b.2.2.2 - a.2.2.2 * b.1), sq_nonneg (a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1),
        sq_nonneg (a.2.1 * b.2.2.2 - a.2.2.2 * b.2.1),
        sq_nonneg (a.2.2.1 * b.2.2.2 - a.2.2.2 * b.2.2.1)]
  linarith

private lemma qnorm4_sub_le (a b : Quat4) : qnorm4 (qsub4 a b) ≤ qnorm4 a + qnorm4 b := by
  have heq : qsub4 a b = qadd4 a (-b.1, -b.2.1, -b.2.2.1, -b.2.2.2) := by
    ext <;> dsimp [qsub4, qadd4] <;> ring
  rw [heq]
  refine (qnorm4_add_le _ _).trans_eq ?_
  congr 1; unfold qnorm4; congr 1; dsimp; ring

private lemma qnorm4_emb4 (q : UnitQuat) : qnorm4 (emb4 q) = 1 := by
  unfold qnorm4 emb4; dsimp; rw [q.norm_sq, Real.sqrt_one]

private lemma qnorm4_sub_emb4 (p q : UnitQuat) : qnorm4 (qsub4 (emb4 p) (emb4 q)) = p.qdist q := by
  rw [UnitQuat.qdist_eq_sqrt]; rfl

/-- Explicit **Solovay–Kitaev commutator perturbation bound** on `UnitQuat`: if `v, w` lie
within `δ` of `1` and `v', w'` approximate `v, w` within `ε`, then their group commutators
satisfy `qdist [v, w] [v', w'] ≤ 2 * ε * (2 * δ + ε + 2 * (δ + ε) ^ 2)`. -/
public theorem qdist_commutator_le {v w v' w' : UnitQuat} {δ ε : ℝ}
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hv : v.qdist 1 ≤ δ) (hw : w.qdist 1 ≤ δ)
    (hvv' : v.qdist v' ≤ ε) (hww' : w.qdist w' ≤ ε) :
    (v * w * v⁻¹ * w⁻¹).qdist (v' * w' * v'⁻¹ * w'⁻¹) ≤
      2 * ε * (2 * δ + ε + 2 * (δ + ε) ^ 2) := by
  let one4 : Quat4 := emb4 1
  let α := qsub4 (emb4 v) one4
  let β := qsub4 (emb4 w) one4
  let α' := qsub4 (emb4 v') one4
  let β' := qsub4 (emb4 w') one4
  let c := qsub4 (qmul4 α β) (qmul4 β α)
  let c' := qsub4 (qmul4 α' β') (qmul4 β' α')
  have hcomm_id : ∀ p q : UnitQuat,
      qsub4 (emb4 (p * q * p⁻¹ * q⁻¹)) one4 =
        qmul4 (qsub4 (qmul4 (qsub4 (emb4 p) one4) (qsub4 (emb4 q) one4))
          (qmul4 (qsub4 (emb4 q) one4) (qsub4 (emb4 p) one4))) (emb4 (p⁻¹ * q⁻¹)) := by
    intro p q
    have hmul_qp : qmul4 (qsub4 (emb4 (p * q * p⁻¹ * q⁻¹)) one4) (emb4 (q * p)) =
        qsub4 (qmul4 (qsub4 (emb4 p) one4) (qsub4 (emb4 q) one4))
          (qmul4 (qsub4 (emb4 q) one4) (qsub4 (emb4 p) one4)) := by
      rw [qmul4_sub_left, ← emb4_mul]
      have hgrp : p * q * p⁻¹ * q⁻¹ * (q * p) = p * q := by group
      rw [hgrp, show one4 = emb4 1 from rfl, qmul4_one_left, emb4_mul, emb4_mul, emb4_one]
      ext <;> dsimp [qsub4, qmul4] <;> ring
    rw [← hmul_qp, qmul4_assoc, ← emb4_mul]
    have hinv : (q * p) * (p⁻¹ * q⁻¹) = 1 := by group
    rw [hinv, qmul4_one_right]
  have hdiff_eq : qsub4 (emb4 (v * w * v⁻¹ * w⁻¹)) (emb4 (v' * w' * v'⁻¹ * w'⁻¹)) =
      qadd4 (qmul4 (qsub4 c c') (emb4 (v⁻¹ * w⁻¹)))
        (qmul4 c' (qsub4 (emb4 (v⁻¹ * w⁻¹)) (emb4 (v'⁻¹ * w'⁻¹)))) := by
    have h1 := hcomm_id v w
    have h2 := hcomm_id v' w'
    have hsub : qsub4 (emb4 (v * w * v⁻¹ * w⁻¹)) (emb4 (v' * w' * v'⁻¹ * w'⁻¹)) =
        qsub4 (qsub4 (emb4 (v * w * v⁻¹ * w⁻¹)) one4)
          (qsub4 (emb4 (v' * w' * v'⁻¹ * w'⁻¹)) one4) := by
      ext <;> dsimp [qsub4] <;> ring
    rw [hsub, h1, h2]
    change qsub4 (qmul4 c (emb4 (v⁻¹ * w⁻¹))) (qmul4 c' (emb4 (v'⁻¹ * w'⁻¹))) = _
    ext <;> dsimp [qsub4, qadd4, qmul4] <;> ring
  rw [← qnorm4_sub_emb4, hdiff_eq]
  have hα : qnorm4 α ≤ δ := by simpa [α, one4, qnorm4_sub_emb4] using hv
  have hβ : qnorm4 β ≤ δ := by simpa [β, one4, qnorm4_sub_emb4] using hw
  have hΔv : qnorm4 (qsub4 (emb4 v) (emb4 v')) ≤ ε := by simpa [qnorm4_sub_emb4] using hvv'
  have hΔw : qnorm4 (qsub4 (emb4 w) (emb4 w')) ≤ ε := by simpa [qnorm4_sub_emb4] using hww'
  have hα' : qnorm4 α' ≤ δ + ε := by
    rw [show qnorm4 α' = v'.qdist 1 from qnorm4_sub_emb4 v' 1, add_comm]
    exact (UnitQuat.qdist_triangle v' v 1).trans (add_le_add (UnitQuat.qdist_comm v' v ▸ hvv') hv)
  have hβ' : qnorm4 β' ≤ δ + ε := by
    rw [show qnorm4 β' = w'.qdist 1 from qnorm4_sub_emb4 w' 1, add_comm]
    exact (UnitQuat.qdist_triangle w' w 1).trans (add_le_add (UnitQuat.qdist_comm w' w ▸ hww') hw)
  have hc'_norm : qnorm4 c' ≤ 2 * (δ + ε) ^ 2 := by
    calc qnorm4 c' ≤ qnorm4 (qmul4 α' β') + qnorm4 (qmul4 β' α') := qnorm4_sub_le _ _
      _ = 2 * (qnorm4 α' * qnorm4 β') := by rw [qnorm4_mul, qnorm4_mul]; ring
      _ ≤ 2 * ((δ + ε) * (δ + ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hα' hβ' (qnorm4_nonneg _) (add_nonneg hδ0 hε0)) (by norm_num)
      _ = 2 * (δ + ε) ^ 2 := by ring
  have hprod_diff : ∀ (x y x' y' : Quat4),
      qnorm4 (qsub4 (qmul4 x y) (qmul4 x' y')) ≤
        qnorm4 (qsub4 x x') * qnorm4 y + qnorm4 x' * qnorm4 (qsub4 y y') := fun x y x' y' ↦ by
    have hid : qsub4 (qmul4 x y) (qmul4 x' y') =
        qadd4 (qmul4 (qsub4 x x') y) (qmul4 x' (qsub4 y y')) := by
      ext <;> dsimp [qsub4, qadd4, qmul4] <;> ring
    rw [hid]
    exact (qnorm4_add_le _ _).trans (by rw [qnorm4_mul, qnorm4_mul])
  have hcc'_norm : qnorm4 (qsub4 c c') ≤ 2 * (ε * δ + (δ + ε) * ε) := by
    have hsplit : qsub4 c c' =
        qsub4 (qsub4 (qmul4 α β) (qmul4 α' β')) (qsub4 (qmul4 β α) (qmul4 β' α')) := by
      ext <;> dsimp [c, c', qsub4] <;> ring
    have heq_α : qsub4 α α' = qsub4 (emb4 v) (emb4 v') := by ext <;> dsimp [α, α', qsub4] <;> ring
    have heq_β : qsub4 β β' = qsub4 (emb4 w) (emb4 w') := by ext <;> dsimp [β, β', qsub4] <;> ring
    rw [hsplit]
    have h1 := hprod_diff α β α' β'
    have h2 := hprod_diff β α β' α'
    rw [heq_α, heq_β] at h1 h2
    have h1' : qnorm4 (qsub4 (qmul4 α β) (qmul4 α' β')) ≤ ε * δ + (δ + ε) * ε :=
      h1.trans (add_le_add (mul_le_mul hΔv hβ (qnorm4_nonneg _) hε0)
        (mul_le_mul hα' hΔw (qnorm4_nonneg _) (add_nonneg hδ0 hε0)))
    have h2' : qnorm4 (qsub4 (qmul4 β α) (qmul4 β' α')) ≤ ε * δ + (δ + ε) * ε :=
      h2.trans (by
        have ha := mul_le_mul hΔw hα (qnorm4_nonneg _) hε0
        have hb := mul_le_mul hβ' hΔv (qnorm4_nonneg _) (add_nonneg hδ0 hε0)
        linarith)
    exact (qnorm4_sub_le _ _).trans (by linarith)
  have hrr'_norm : qnorm4 (qsub4 (emb4 (v⁻¹ * w⁻¹)) (emb4 (v'⁻¹ * w'⁻¹))) ≤ 2 * ε := by
    rw [qnorm4_sub_emb4]
    calc (v⁻¹ * w⁻¹).qdist (v'⁻¹ * w'⁻¹) ≤ v⁻¹.qdist v'⁻¹ + w⁻¹.qdist w'⁻¹ :=
          UnitQuat.qdist_mul_le _ _ _ _
      _ = v.qdist v' + w.qdist w' := by rw [UnitQuat.qdist_inv, UnitQuat.qdist_inv]
      _ ≤ 2 * ε := by linarith
  calc qnorm4 (qadd4 (qmul4 (qsub4 c c') (emb4 (v⁻¹ * w⁻¹)))
          (qmul4 c' (qsub4 (emb4 (v⁻¹ * w⁻¹)) (emb4 (v'⁻¹ * w'⁻¹)))))
      ≤ qnorm4 (qmul4 (qsub4 c c') (emb4 (v⁻¹ * w⁻¹))) +
          qnorm4 (qmul4 c' (qsub4 (emb4 (v⁻¹ * w⁻¹)) (emb4 (v'⁻¹ * w'⁻¹)))) := qnorm4_add_le _ _
    _ = qnorm4 (qsub4 c c') * 1 +
          qnorm4 c' * qnorm4 (qsub4 (emb4 (v⁻¹ * w⁻¹)) (emb4 (v'⁻¹ * w'⁻¹))) := by
        rw [qnorm4_mul, qnorm4_mul, qnorm4_emb4]
    _ ≤ 2 * (ε * δ + (δ + ε) * ε) + (2 * (δ + ε) ^ 2) * (2 * ε) := by
        have hm := mul_le_mul hc'_norm hrr'_norm (qnorm4_nonneg _) (by positivity)
        linarith
    _ = 2 * ε * (2 * δ + ε + 2 * (δ + ε) ^ 2) := by ring

/-- **Solovay–Kitaev commutator error halving** on `UnitQuat`: if `v, w` lie within `√ε` of `1`
and `v', w'` approximate `v, w` within `ε ≤ 1 / 400`, then their group commutators agree within
`ε / 2`. -/
public theorem qdist_commutator_le_half {v w v' w' : UnitQuat} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_max : ε ≤ 1 / 400)
    (hv : v.qdist 1 ≤ Real.sqrt ε) (hw : w.qdist 1 ≤ Real.sqrt ε)
    (hvv' : v.qdist v' ≤ ε) (hww' : w.qdist w' ≤ ε) :
    (v * w * v⁻¹ * w⁻¹).qdist (v' * w' * v'⁻¹ * w'⁻¹) ≤ ε / 2 := by
  have hsqrt_le : Real.sqrt ε ≤ 1 / 20 := by
    calc Real.sqrt ε ≤ Real.sqrt (1 / 400) := Real.sqrt_le_sqrt hε_max
      _ = 1 / 20 := by
          rw [show (1 / 400 : ℝ) = (1 / 20 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum_le : Real.sqrt ε + ε ≤ 1 / 16 := by linarith
  have hsq_le : (Real.sqrt ε + ε) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _) hε0) hsum_le 2
  have hfac : 2 * Real.sqrt ε + ε + 2 * (Real.sqrt ε + ε) ^ 2 ≤ 1 / 4 := by linarith
  calc (v * w * v⁻¹ * w⁻¹).qdist (v' * w' * v'⁻¹ * w'⁻¹)
      ≤ 2 * ε * (2 * Real.sqrt ε + ε + 2 * (Real.sqrt ε + ε) ^ 2) :=
        qdist_commutator_le (Real.sqrt_nonneg _) hε0 hv hw hvv' hww'
    _ ≤ 2 * ε * (1 / 4) := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = ε / 2 := by ring

end Quat4Perturbation

section GeneralSynthesis

/-- Evaluate a word `w : List ι` over an arbitrary generating family `gen : ι → UnitQuat` as a
left-to-right product in `UnitQuat`. -/
@[expose]
public noncomputable def evalWord {ι : Type*} (gen : ι → UnitQuat) : List ι → UnitQuat
  | [] => 1
  | g :: gs => gen g * evalWord gen gs

/-- `evalWord gen [] = 1`. -/
@[simp]
public theorem evalWord_nil {ι : Type*} (gen : ι → UnitQuat) : evalWord gen [] = 1 := rfl

/-- `evalWord gen (g :: gs) = gen g * evalWord gen gs`. -/
@[simp]
public theorem evalWord_cons {ι : Type*} (gen : ι → UnitQuat) (g : ι) (gs : List ι) :
    evalWord gen (g :: gs) = gen g * evalWord gen gs := rfl

/-- `evalWord gen` is multiplicative under list concatenation. -/
public theorem evalWord_append {ι : Type*} (gen : ι → UnitQuat) (w₁ w₂ : List ι) :
    evalWord gen (w₁ ++ w₂) = evalWord gen w₁ * evalWord gen w₂ := by
  induction w₁ with
  | nil => simp
  | cons g gs ih => simp [ih, mul_assoc]

/-- Formal word inversion reversing a word and applying an alphabet involution `inv : ι → ι`. -/
@[expose]
public def invWord {ι : Type*} (inv : ι → ι) (w : List ι) : List ι :=
  w.reverse.map inv

/-- Length of `invWord inv w` equals `w.length`. -/
@[simp]
public theorem length_invWord {ι : Type*} (inv : ι → ι) (w : List ι) :
    (invWord inv w).length = w.length := by
  simp [invWord]

/-- If `inv` realizes group inversion on `gen`, then `evalWord gen (invWord inv w)` is the
inverse of `evalWord gen w`. -/
public theorem evalWord_invWord {ι : Type*} (gen : ι → UnitQuat) (inv : ι → ι)
    (hinv : ∀ i, gen (inv i) = (gen i)⁻¹) (w : List ι) :
    evalWord gen (invWord inv w) = (evalWord gen w)⁻¹ := by
  induction w with
  | nil => simp [invWord]
  | cons g gs ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_singleton,
      evalWord_append, evalWord_cons, evalWord_nil, mul_one]
    rw [show List.map inv gs.reverse = invWord inv gs from rfl, ih, mul_inv_rev, hinv]

/-- **Uniform finite-length `δ`-net on `UnitQuat`**: if words over `gen : ι → UnitQuat` are dense
in `UnitQuat`, then for every `0 < δ` there is a uniform word-length bound `L₀` achieving a
`δ`-net on all of `UnitQuat`. -/
public theorem exists_word_net {ι : Type*} (gen : ι → UnitQuat)
    (hdense : ∀ (u : UnitQuat) {ε : ℝ}, 0 < ε → ∃ w : List ι, u.qdist (evalWord gen w) ≤ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℕ, ∀ u : UnitQuat, ∃ w : List ι,
      w.length ≤ L₀ ∧ u.qdist (evalWord gen w) ≤ δ := by
  classical
  let N : ℕ := ⌈8 / δ⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 8 / δ < (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil (8 / δ)]
  let idxOf (x : ℝ) : Fin N :=
    ⟨min (N - 1) ⌊(x + 1) * (N : ℝ) / 2⌋₊, Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  let cellOf (u : UnitQuat) : Fin 4 → Fin N
    | 0 => idxOf u.x0
    | 1 => idxOf u.x1
    | 2 => idxOf u.x2
    | 3 => idxOf u.x3
  have hδ2 : 0 < δ / 2 := half_pos hδ
  let wordForCell (c : Fin 4 → Fin N) : List ι :=
    if h : ∃ u : UnitQuat, cellOf u = c then
      (hdense h.choose hδ2).choose
    else []
  obtain ⟨L₀, hL₀⟩ := (Set.finite_range fun c : Fin 4 → Fin N ↦ (wordForCell c).length).bddAbove
  refine ⟨L₀, fun u ↦ ?_⟩
  let c := cellOf u
  have hex : ∃ u' : UnitQuat, cellOf u' = c := ⟨u, rfl⟩
  let u_c := hex.choose
  have hu_c_cell : cellOf u_c = cellOf u := hex.choose_spec
  let w := wordForCell c
  have hw_len : w.length ≤ L₀ := hL₀ ⟨c, rfl⟩
  have hw_dist : u_c.qdist (evalWord gen w) ≤ δ / 2 := by
    dsimp [w, wordForCell]
    rw [dite_eq_left hex]
    exact (hdense hex.choose hδ2).choose_spec
  have hcoord : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → idxOf x = idxOf y →
      |x - y| ≤ 2 / (N : ℝ) := by
    intro x y hx hy hidx
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    obtain ⟨hy1, hy2⟩ := abs_le.mp hy
    have hval := congrArg Fin.val hidx
    dsimp [idxOf] at hval
    have hbd : ∀ {z : ℝ}, -1 ≤ z → z ≤ 1 →
        ((min (N - 1) ⌊(z + 1) * (N : ℝ) / 2⌋₊ : ℕ) : ℝ) ≤ (z + 1) * (N : ℝ) / 2 ∧
        (z + 1) * (N : ℝ) / 2 ≤ ((min (N - 1) ⌊(z + 1) * (N : ℝ) / 2⌋₊ : ℕ) : ℝ) + 1 := by
      intro z hz1 hz2
      have hz0 : 0 ≤ z + 1 := by linarith
      have h0 : 0 ≤ (z + 1) * (N : ℝ) / 2 := by positivity
      have htop : (z + 1) * (N : ℝ) / 2 ≤ (N : ℝ) := by
        have : z + 1 ≤ 2 := by linarith
        calc (z + 1) * (N : ℝ) / 2 ≤ 2 * (N : ℝ) / 2 := by gcongr
          _ = (N : ℝ) := by ring
      by_cases hlt : ⌊(z + 1) * (N : ℝ) / 2⌋₊ ≤ N - 1
      · rw [min_eq_right hlt]
        exact ⟨Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
      · rw [min_eq_left (by omega)]
        have hge : N ≤ ⌊(z + 1) * (N : ℝ) / 2⌋₊ := by omega
        have hN_le : (N : ℝ) ≤ (z + 1) * (N : ℝ) / 2 :=
          (show (N : ℝ) ≤ (⌊(z + 1) * (N : ℝ) / 2⌋₊ : ℝ) by exact_mod_cast hge).trans
            (Nat.floor_le h0)
        have hEq : (z + 1) * (N : ℝ) / 2 = (N : ℝ) := le_antisymm htop hN_le
        rw [Nat.cast_sub hN_pos, Nat.cast_one, hEq]
        exact ⟨by linarith, by linarith⟩
    have hbx := hbd hx1 hx2
    have hby := hbd hy1 hy2
    rw [hval] at hbx
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← neg_div]
      exact (div_le_iff₀ hN0).mpr (by linarith)
    · exact (le_div_iff₀ hN0).mpr (by linarith)
  have hbu := u.abs_coords_le_one
  have hbuc := u_c.abs_coords_le_one
  have hd0 := hcoord hbu.1 hbuc.1 (congrFun hu_c_cell 0).symm
  have hd1 := hcoord hbu.2.1 hbuc.2.1 (congrFun hu_c_cell 1).symm
  have hd2 := hcoord hbu.2.2.1 hbuc.2.2.1 (congrFun hu_c_cell 2).symm
  have hd3 := hcoord hbu.2.2.2 hbuc.2.2.2 (congrFun hu_c_cell 3).symm
  have hu_uc : u.qdist u_c ≤ 4 / (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 4 / (N : ℝ)), UnitQuat.qdist_eq_sqrt]
    refine Real.sqrt_le_sqrt ?_
    have hs0 : (u.x0 - u_c.x0) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd0 2
    have hs1 : (u.x1 - u_c.x1) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have hs2 : (u.x2 - u_c.x2) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
    have hs3 : (u.x3 - u_c.x3) ^ 2 ≤ (2 / (N : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd3 2
    calc _ ≤ 4 * (2 / (N : ℝ)) ^ 2 := by linarith
      _ = (4 / (N : ℝ)) ^ 2 := by ring
  have h4N_le : 4 / (N : ℝ) ≤ δ / 2 := by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_le_div_iff₀ hN0 (by norm_num)]
    have := (div_lt_iff₀ hδ).mp hN_gt
    linarith
  refine ⟨w, hw_len, ?_⟩
  calc u.qdist (evalWord gen w) ≤ u.qdist u_c + u_c.qdist (evalWord gen w) :=
        UnitQuat.qdist_triangle _ _ _
    _ ≤ 4 / (N : ℝ) + δ / 2 := add_le_add hu_uc hw_dist
    _ ≤ δ := by linarith

/-- **Solovay–Kitaev commutator boosting** on `UnitQuat`: given a symmetric generating family
`(gen, inv)` and a `(1 / 400)`-net of word length `L₀`, level-`r` recursion achieves precision
`(1 / 400) / 2 ^ r` in word length `5 ^ r * L₀`. -/
public theorem exists_word_level {ι : Type*} (gen : ι → UnitQuat) (inv : ι → ι)
    (hinv : ∀ i, gen (inv i) = (gen i)⁻¹) {L₀ : ℕ}
    (hbase : ∀ u : UnitQuat, ∃ w : List ι,
      w.length ≤ L₀ ∧ u.qdist (evalWord gen w) ≤ 1 / 400) :
    ∀ (r : ℕ) (u : UnitQuat), ∃ w : List ι,
      w.length ≤ 5 ^ r * L₀ ∧ u.qdist (evalWord gen w) ≤ (1 / 400 : ℝ) / (2 : ℝ) ^ r := by
  intro r
  induction r with
  | zero =>
    intro u
    obtain ⟨w, hlen, hdist⟩ := hbase u
    exact ⟨w, by simpa using hlen, by simpa using hdist⟩
  | succ r ih =>
    intro u
    let ε_r : ℝ := (1 / 400 : ℝ) / (2 : ℝ) ^ r
    have hε_nn : 0 ≤ ε_r := by positivity
    have hε_le : ε_r ≤ 1 / 400 := by
      dsimp [ε_r]
      exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    obtain ⟨w₀, hw₀_len, hw₀_dist⟩ := ih u
    let u₀ := evalWord gen w₀
    let Δ := u * u₀⁻¹
    have hΔ_dist : Δ.qdist 1 ≤ ε_r := by
      dsimp [Δ]
      calc (u * u₀⁻¹).qdist 1 = (u * u₀⁻¹).qdist (u₀ * u₀⁻¹) := by rw [mul_inv_cancel]
        _ = u.qdist u₀ := UnitQuat.qdist_mul_right u u₀ u₀⁻¹
        _ ≤ ε_r := hw₀_dist
    obtain ⟨v, w, hΔ_eq, hv_1, hw_1⟩ := UnitQuat.exists_commutator Δ (hΔ_dist.trans (by linarith))
    obtain ⟨wv, hwv_len, hwv_dist⟩ := ih v
    obtain ⟨ww, hww_len, hww_dist⟩ := ih w
    let w_tot := wv ++ ww ++ invWord inv wv ++ invWord inv ww ++ w₀
    refine ⟨w_tot, ?_, ?_⟩
    · dsimp [w_tot]
      simp only [List.length_append, length_invWord]
      rw [pow_succ', mul_assoc]
      linarith
    · dsimp [w_tot]
      simp only [evalWord_append, evalWord_invWord gen inv hinv]
      let v' := evalWord gen wv
      let w' := evalWord gen ww
      have hu_eq : u = (v * w * v⁻¹ * w⁻¹) * u₀ := by
        rw [← hΔ_eq]; dsimp [Δ]; group
      calc u.qdist (v' * w' * v'⁻¹ * w'⁻¹ * u₀)
          = ((v * w * v⁻¹ * w⁻¹) * u₀).qdist ((v' * w' * v'⁻¹ * w'⁻¹) * u₀) := by rw [← hu_eq]
        _ = (v * w * v⁻¹ * w⁻¹).qdist (v' * w' * v'⁻¹ * w'⁻¹) :=
            UnitQuat.qdist_mul_right _ _ u₀
        _ ≤ ε_r / 2 := qdist_commutator_le_half hε_nn hε_le
            (hv_1.trans (Real.sqrt_le_sqrt hΔ_dist))
            (hw_1.trans (Real.sqrt_le_sqrt hΔ_dist))
            hwv_dist hww_dist
        _ = (1 / 400 : ℝ) / (2 : ℝ) ^ (r + 1) := by dsimp [ε_r]; rw [pow_succ]; ring

private lemma exists_pow_two_ge_le_two_mul_real_aux :
    ∀ (n : ℕ) {x : ℝ}, 1 ≤ x → x ≤ (2 : ℝ) ^ n →
      ∃ r : ℕ, x ≤ (2 : ℝ) ^ r ∧ (2 : ℝ) ^ r ≤ 2 * x
  | 0, _, hx1, hx2 => ⟨0, hx2, by simp; linarith⟩
  | n + 1, x, hx1, hx2 => by
    by_cases h : x ≤ (2 : ℝ) ^ n
    · exact exists_pow_two_ge_le_two_mul_real_aux n hx1 h
    · push Not at h
      refine ⟨n + 1, hx2, ?_⟩
      rw [pow_succ]
      linarith

private lemma exists_pow_two_ge_le_two_mul_real {x : ℝ} (hx : 1 ≤ x) :
    ∃ r : ℕ, x ≤ (2 : ℝ) ^ r ∧ (2 : ℝ) ^ r ≤ 2 * x := by
  have hpow : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => norm_num
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      push_cast; rw [pow_succ]; linarith
  exact exists_pow_two_ge_le_two_mul_real_aux ⌈x⌉₊ hx ((Nat.le_ceil x).trans (hpow ⌈x⌉₊))

/-- **General Polynomial-Length Solovay–Kitaev Synthesis** on `UnitQuat`: for any symmetric
generating family `(gen, inv)` whose words are dense in `UnitQuat`, there exists `C₀ : ℕ` such
that every `u : UnitQuat` and `0 < ε` admit a word `w : List ι` of length at most
`C₀ * (max 1 (1 / ε)) ^ 3` satisfying `u.qdist (evalWord gen w) ≤ ε`. -/
public theorem exists_word_approx {ι : Type*} (gen : ι → UnitQuat) (inv : ι → ι)
    (hinv : ∀ i, gen (inv i) = (gen i)⁻¹)
    (hdense : ∀ (u : UnitQuat) {ε : ℝ}, 0 < ε → ∃ w : List ι, u.qdist (evalWord gen w) ≤ ε) :
    ∃ C₀ : ℕ, ∀ (u : UnitQuat) {ε : ℝ}, 0 < ε → ∃ w : List ι,
      (w.length : ℝ) ≤ (C₀ : ℝ) * (max 1 (1 / ε)) ^ 3 ∧
        u.qdist (evalWord gen w) ≤ ε := by
  obtain ⟨L₀, hbase⟩ := exists_word_net gen hdense (δ := 1 / 400) (by norm_num)
  have hlevel := exists_word_level gen inv hinv hbase
  refine ⟨8 * L₀, fun u {ε} hε ↦ ?_⟩
  let M : ℝ := max 1 (1 / ε)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_ge_inv : 1 / ε ≤ M := le_max_right _ _
  obtain ⟨r, hr_ge, hr_le⟩ := exists_pow_two_ge_le_two_mul_real hM_ge1
  obtain ⟨w, hw_len, hw_dist⟩ := hlevel r u
  refine ⟨w, ?_, ?_⟩
  · have h5_le : (5 : ℝ) ^ r ≤ 8 * M ^ 3 := by
      calc (5 : ℝ) ^ r ≤ (8 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
        _ = ((2 : ℝ) ^ r) ^ 3 := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, Nat.mul_comm 3 r, pow_mul]
        _ ≤ (2 * M) ^ 3 := pow_le_pow_left₀ (by positivity) hr_le 3
        _ = 8 * M ^ 3 := by ring
    have hw_len_r : (w.length : ℝ) ≤ (5 : ℝ) ^ r * (L₀ : ℝ) := by exact_mod_cast hw_len
    calc (w.length : ℝ) ≤ (5 : ℝ) ^ r * (L₀ : ℝ) := hw_len_r
      _ ≤ (8 * M ^ 3) * (L₀ : ℝ) := mul_le_mul_of_nonneg_right h5_le (Nat.cast_nonneg L₀)
      _ = ((8 * L₀ : ℕ) : ℝ) * M ^ 3 := by push_cast; ring
  · have hinv_pos : (0 : ℝ) < 1 / ε := by positivity
    have hpow_ge : 1 / ε ≤ (2 : ℝ) ^ r := hM_ge_inv.trans hr_ge
    calc u.qdist (evalWord gen w) ≤ (1 / 400 : ℝ) / (2 : ℝ) ^ r := hw_dist
      _ ≤ 1 / (2 : ℝ) ^ r := by gcongr; norm_num
      _ ≤ 1 / (1 / ε) := one_div_le_one_div_of_le hinv_pos hpow_ge
      _ = ε := one_div_one_div ε

/-- **Set-based Solovay–Kitaev Synthesis** on `UnitQuat`: for any symmetric generating set
`S : UnitQuat → Prop` whose words are dense in `UnitQuat`, there exists `C₀ : ℕ` such that every
`u : UnitQuat` and `0 < ε` admit a word `w : List UnitQuat` of elements in `S` with length at most
`C₀ * (max 1 (1 / ε)) ^ 3` satisfying `u.qdist (evalWord id w) ≤ ε`. -/
public theorem exists_symm_word_approx (S : UnitQuat → Prop)
    (hS_symm : ∀ g, S g → S g⁻¹)
    (hdense : ∀ (u : UnitQuat) {ε : ℝ}, 0 < ε →
      ∃ w : List UnitQuat, (∀ g ∈ w, S g) ∧ u.qdist (evalWord id w) ≤ ε) :
    ∃ C₀ : ℕ, ∀ (u : UnitQuat) {ε : ℝ}, 0 < ε →
      ∃ w : List UnitQuat, (∀ g ∈ w, S g) ∧
        (w.length : ℝ) ≤ (C₀ : ℝ) * (max 1 (1 / ε)) ^ 3 ∧
        u.qdist (evalWord id w) ≤ ε := by
  have heval_map : ∀ w : List {g : UnitQuat // S g},
      evalWord Subtype.val w = evalWord id (w.map Subtype.val) := fun w ↦ by
    induction w with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hlift : ∀ w : List UnitQuat, (∀ g ∈ w, S g) →
      ∃ w' : List {g : UnitQuat // S g}, w'.map Subtype.val = w := fun w hw ↦ by
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons g gs ih =>
      obtain ⟨w', hw'⟩ := ih (fun x hx ↦ hw x (by simp [hx]))
      exact ⟨⟨g, hw g (by simp)⟩ :: w', by simp [hw']⟩
  have hdense' : ∀ (u : UnitQuat) {ε : ℝ}, 0 < ε →
      ∃ w' : List {g : UnitQuat // S g}, u.qdist (evalWord Subtype.val w') ≤ ε := by
    intro u ε hε
    obtain ⟨w, hwS, hw_dist⟩ := hdense u hε
    obtain ⟨w', hw'⟩ := hlift w hwS
    refine ⟨w', ?_⟩
    rw [heval_map, hw']
    exact hw_dist
  obtain ⟨C₀, happrox⟩ := exists_word_approx (Subtype.val : {g : UnitQuat // S g} → UnitQuat)
    (fun g ↦ ⟨g.1⁻¹, hS_symm g.1 g.2⟩) (fun _ ↦ rfl) hdense'
  refine ⟨C₀, fun u {ε} hε ↦ ?_⟩
  obtain ⟨w', hw'_len, hw'_dist⟩ := happrox u hε
  refine ⟨w'.map Subtype.val, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg
    exact x.2
  · simpa using hw'_len
  · rwa [← heval_map]

end GeneralSynthesis

/-- First `SU(2)` generator `su2GenC` with scalar `1 / 4` and axis `(-√3 / 4, √3 / 4, 3 / 4)`. -/
public noncomputable def su2GenC : UnitQuat where
  x0 := 1 / 4
  x1 := -Real.sqrt 3 / 4
  x2 := Real.sqrt 3 / 4
  x3 := 3 / 4
  norm_sq := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- Coordinates of `su2GenC`. -/
public theorem su2GenC_coords :
    su2GenC.x0 = 1 / 4 ∧ su2GenC.x1 = -Real.sqrt 3 / 4 ∧
      su2GenC.x2 = Real.sqrt 3 / 4 ∧ su2GenC.x3 = 3 / 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Second `SU(2)` generator `su2GenD` with scalar `1 / 4` and axis `(-√3 / 4, -√3 / 4, 3 / 4)`. -/
public noncomputable def su2GenD : UnitQuat where
  x0 := 1 / 4
  x1 := -Real.sqrt 3 / 4
  x2 := -Real.sqrt 3 / 4
  x3 := 3 / 4
  norm_sq := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith

/-- Coordinates of `su2GenD`. -/
public theorem su2GenD_coords :
    su2GenD.x0 = 1 / 4 ∧ su2GenD.x1 = -Real.sqrt 3 / 4 ∧
      su2GenD.x2 = -Real.sqrt 3 / 4 ∧ su2GenD.x3 = 3 / 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Generator lookup on `Fin 4`: `0 ↦ C`, `1 ↦ C⁻¹`, `2 ↦ D`, `3 ↦ D⁻¹`. -/
public noncomputable def su2GenStep : Fin 4 → UnitQuat
  | 0 => su2GenC
  | 1 => su2GenC⁻¹
  | 2 => su2GenD
  | 3 => su2GenD⁻¹

/-- Evaluation of `su2GenStep` on the four indices `0, 1, 2, 3`. -/
public theorem su2GenStep_eval :
    su2GenStep 0 = su2GenC ∧ su2GenStep 1 = su2GenC⁻¹ ∧
      su2GenStep 2 = su2GenD ∧ su2GenStep 3 = su2GenD⁻¹ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Evaluate a word `w : List (Fin 4)` in `{C, C⁻¹, D, D⁻¹}` (left-to-right product). -/
@[expose]
public noncomputable def evalSU2Word : List (Fin 4) → UnitQuat
  | [] => 1
  | g :: gs => su2GenStep g * evalSU2Word gs

/-- `evalSU2Word [] = 1`. -/
@[simp]
public theorem evalSU2Word_nil : evalSU2Word [] = 1 := rfl

/-- `evalSU2Word (g :: gs) = su2GenStep g * evalSU2Word gs`. -/
@[simp]
public theorem evalSU2Word_cons (g : Fin 4) (gs : List (Fin 4)) :
    evalSU2Word (g :: gs) = su2GenStep g * evalSU2Word gs := rfl

/-- `evalSU2Word` is multiplicative under list concatenation. -/
public theorem evalSU2Word_append (w₁ w₂ : List (Fin 4)) :
    evalSU2Word (w₁ ++ w₂) = evalSU2Word w₁ * evalSU2Word w₂ := by
  induction w₁ with
  | nil => simp
  | cons g gs ih => simp [ih, mul_assoc]

/-- Word inversion map reversing the list and flipping `0 ↔ 1`, `2 ↔ 3`. -/
public def invSU2Word (w : List (Fin 4)) : List (Fin 4) :=
  w.reverse.map fun
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2

/-- Length of `invSU2Word w` equals `w.length`. -/
@[simp]
public theorem length_invSU2Word (w : List (Fin 4)) : (invSU2Word w).length = w.length := by
  simp [invSU2Word]

/-- `evalSU2Word (invSU2Word w) = (evalSU2Word w)⁻¹`. -/
public theorem evalSU2Word_invSU2Word (w : List (Fin 4)) :
    evalSU2Word (invSU2Word w) = (evalSU2Word w)⁻¹ := by
  induction w with
  | nil => simp [invSU2Word]
  | cons g gs ih =>
    simp only [invSU2Word, List.reverse_cons, List.map_append, List.map_singleton,
      evalSU2Word_append, evalSU2Word_cons, evalSU2Word_nil, mul_one]
    rw [show (List.map _ gs.reverse) = invSU2Word gs from rfl, ih, mul_inv_rev]
    congr 1
    fin_cases g <;> simp [su2GenStep]

private def su2GenInv : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2

private lemma su2GenStep_inv (g : Fin 4) : su2GenStep (su2GenInv g) = (su2GenStep g)⁻¹ := by
  fin_cases g <;> simp [su2GenStep, su2GenInv]

private lemma evalSU2Word_eq_evalWord (w : List (Fin 4)) :
    evalSU2Word w = evalWord su2GenStep w := by
  induction w with
  | nil => rfl
  | cons g gs ih => simp [ih]

section DensityAndBoost

private def circleMul (z w : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)

private def circlePow (z : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | m + 1 => circleMul z (circlePow z m)

private lemma circlePow_norm {z : ℝ × ℝ} (hz : z.1 ^ 2 + z.2 ^ 2 = 1) (m : ℕ) :
    (circlePow z m).1 ^ 2 + (circlePow z m).2 ^ 2 = 1 := by
  induction m with
  | zero => simp [circlePow]
  | succ m ih =>
    dsimp [circlePow, circleMul]
    linear_combination (z.1 ^ 2 + z.2 ^ 2) * ih + hz

private lemma circlePow_add (z : ℝ × ℝ) (a b : ℕ) :
    circlePow z (a + b) = circleMul (circlePow z a) (circlePow z b) := by
  induction a with
  | zero => ext <;> simp [circlePow, circleMul]
  | succ a ih =>
    rw [Nat.succ_add, circlePow, ih, circlePow]
    ext <;> dsimp [circleMul] <;> ring

private lemma circlePow_cos_sin (θ : ℝ) (m : ℕ) :
    circlePow (Real.cos θ, Real.sin θ) m = (Real.cos (m * θ), Real.sin (m * θ)) := by
  induction m with
  | zero => simp [circlePow]
  | succ m ih =>
    rw [circlePow, ih]
    dsimp [circleMul]
    push_cast
    rw [show ((m : ℝ) + 1) * θ = θ + (m : ℝ) * θ by ring, Real.cos_add, Real.sin_add]
    exact Prod.ext rfl (add_comm _ _)

private def chebSeq : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | m + 2 => chebSeq (m + 1) - 4 * chebSeq m

private lemma chebSeq_mod_four : ∀ m : ℕ, 1 ≤ m → chebSeq m % 4 = 1
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | m + 3, _ => by
    have ih := chebSeq_mod_four (m + 2) (by omega)
    rw [chebSeq, Int.sub_emod, Int.mul_emod_right, sub_zero, Int.emod_emod, ih]

private noncomputable def zQuarter : ℝ × ℝ := (1 / 4, Real.sqrt 15 / 4)

private lemma zQuarter_norm : zQuarter.1 ^ 2 + zQuarter.2 ^ 2 = 1 := by
  dsimp [zQuarter]
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma two_pow_mul_circlePow_zQuarter_fst :
    ∀ m : ℕ, (2 : ℝ) ^ (m + 1) * (circlePow zQuarter m).1 = (chebSeq m : ℝ)
  | 0 => by simp [circlePow, chebSeq]
  | 1 => by simp [circlePow, circleMul, zQuarter, chebSeq]; norm_num
  | m + 2 => by
    have ih1 := two_pow_mul_circlePow_zQuarter_fst (m + 1)
    have ih0 := two_pow_mul_circlePow_zQuarter_fst m
    have hrec : (circlePow zQuarter (m + 2)).1 =
        (1 / 2 : ℝ) * (circlePow zQuarter (m + 1)).1 - (circlePow zQuarter m).1 := by
      have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
      dsimp [circlePow, circleMul, zQuarter]
      ring_nf
      rw [h15]
      ring
    rw [chebSeq, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, hrec]
    calc (2 : ℝ) ^ (m + 3) * ((1 / 2 : ℝ) * (circlePow zQuarter (m + 1)).1 -
            (circlePow zQuarter m).1)
        = (2 : ℝ) ^ (m + 2) * (circlePow zQuarter (m + 1)).1 -
            4 * ((2 : ℝ) ^ (m + 1) * (circlePow zQuarter m).1) := by ring
      _ = (chebSeq (m + 1) : ℝ) - 4 * (chebSeq m : ℝ) := by rw [ih1, ih0]

private lemma circlePow_zQuarter_fst_ne_one {m : ℕ} (hm : 1 ≤ m) :
    (circlePow zQuarter m).1 ≠ 1 := by
  intro h1
  have heq := two_pow_mul_circlePow_zQuarter_fst m
  rw [h1, mul_one] at heq
  have hint : (((2 : ℤ) ^ (m + 1) : ℤ) : ℝ) = (chebSeq m : ℝ) := by push_cast; exact heq
  have hz : (2 : ℤ) ^ (m + 1) = chebSeq m := Int.cast_injective hint
  have hmod4 : ((2 : ℤ) ^ (m + 1)) % 4 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 1 + k + 1 = k + 2 by omega, pow_add]
    norm_num
  have h1mod := chebSeq_mod_four m hm
  omega

private lemma exists_circlePow_zQuarter_approx {a b ε : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (hε : 0 < ε) :
    ∃ m : ℕ, Real.sqrt (((circlePow zQuarter m).1 - a) ^ 2 +
      ((circlePow zQuarter m).2 - b) ^ 2) ≤ ε := by
  let δ := min ε (1 / 2)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  let G : ℕ := ⌈4 / δ⌉₊ + 1
  have hG_pos : 0 < G := Nat.succ_pos _
  have hG_gt : 4 / δ < (G : ℝ) := by
    dsimp [G]; push_cast; linarith [Nat.le_ceil (4 / δ)]
  let cellCoord (x : ℝ) : Fin G :=
    ⟨min (G - 1) ⌊(x + 1) * (G : ℝ) / 2⌋₊, Nat.lt_of_le_of_lt (min_le_left _ _) (by omega)⟩
  let cell (i : Fin (G * G + 1)) : Fin G × Fin G :=
    (cellCoord (circlePow zQuarter i.val).1, cellCoord (circlePow zQuarter i.val).2)
  obtain ⟨i, j, hij_ne, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cell (by simp)
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hcell_eq.symm (lt_of_le_of_ne (not_lt.mp hij)
      (fun h ↦ hij_ne (Fin.ext h.symm)))
  have hcoord_close : ∀ {x y : ℝ}, -1 ≤ x → x ≤ 1 → -1 ≤ y → y ≤ 1 →
      cellCoord x = cellCoord y → |x - y| ≤ 2 / (G : ℝ) := by
    intro x y hx1 hx2 hy1 hy2 hc
    have hval := congrArg Fin.val hc
    dsimp [cellCoord] at hval
    have hbound : ∀ {u : ℝ}, -1 ≤ u → u ≤ 1 →
        ((min (G - 1) ⌊(u + 1) * (G : ℝ) / 2⌋₊ : ℕ) : ℝ) ≤ (u + 1) * (G : ℝ) / 2 ∧
        (u + 1) * (G : ℝ) / 2 ≤ ((min (G - 1) ⌊(u + 1) * (G : ℝ) / 2⌋₊ : ℕ) : ℝ) + 1 := by
      intro u hu1 hu2
      have hu0 : 0 ≤ u + 1 := by linarith
      have h0 : 0 ≤ (u + 1) * (G : ℝ) / 2 := by positivity
      have htop : (u + 1) * (G : ℝ) / 2 ≤ G := by
        have : u + 1 ≤ 2 := by linarith
        calc (u + 1) * (G : ℝ) / 2 ≤ 2 * (G : ℝ) / 2 := by gcongr
          _ = G := by ring
      by_cases hlt : ⌊(u + 1) * (G : ℝ) / 2⌋₊ ≤ G - 1
      · rw [min_eq_right hlt]
        exact ⟨Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
      · rw [min_eq_left (by omega)]
        have hge : G ≤ ⌊(u + 1) * (G : ℝ) / 2⌋₊ := by omega
        have hG_le : (G : ℝ) ≤ (u + 1) * (G : ℝ) / 2 :=
          (show (G : ℝ) ≤ (⌊(u + 1) * (G : ℝ) / 2⌋₊ : ℝ) by exact_mod_cast hge).trans
            (Nat.floor_le h0)
        have hEq : (u + 1) * (G : ℝ) / 2 = G := le_antisymm htop hG_le
        rw [Nat.cast_sub hG_pos, Nat.cast_one, hEq]
        exact ⟨by linarith, by linarith⟩
    have hbx := hbound hx1 hx2
    have hby := hbound hy1 hy2
    rw [hval] at hbx
    have hG0 : (0 : ℝ) < G := Nat.cast_pos.mpr hG_pos
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [← neg_div]
      exact (div_le_iff₀ hG0).mpr (by linarith)
    · exact (le_div_iff₀ hG0).mpr (by linarith)
  have hnorm_bds : ∀ k : ℕ, -1 ≤ (circlePow zQuarter k).1 ∧ (circlePow zQuarter k).1 ≤ 1 ∧
      -1 ≤ (circlePow zQuarter k).2 ∧ (circlePow zQuarter k).2 ≤ 1 := fun k ↦ by
    have hk := circlePow_norm zQuarter_norm k
    exact ⟨by nlinarith [sq_nonneg (circlePow zQuarter k).2],
      by nlinarith [sq_nonneg (circlePow zQuarter k).2],
      by nlinarith [sq_nonneg (circlePow zQuarter k).1],
      by nlinarith [sq_nonneg (circlePow zQuarter k).1]⟩
  have hd1 := hcoord_close (hnorm_bds i.val).1 (hnorm_bds i.val).2.1
    (hnorm_bds j.val).1 (hnorm_bds j.val).2.1 (congrArg Prod.fst hcell_eq)
  have hd2 := hcoord_close (hnorm_bds i.val).2.2.1 (hnorm_bds i.val).2.2.2
    (hnorm_bds j.val).2.2.1 (hnorm_bds j.val).2.2.2 (congrArg Prod.snd hcell_eq)
  let m₀ := j.val - i.val
  have hm₀_pos : 1 ≤ m₀ := by omega
  let ζ := circlePow zQuarter m₀
  have hζ_norm : ζ.1 ^ 2 + ζ.2 ^ 2 = 1 := circlePow_norm zQuarter_norm m₀
  have hζ_dist_sq : (ζ.1 - 1) ^ 2 + ζ.2 ^ 2 ≤ δ ^ 2 := by
    have hj_eq : circlePow zQuarter j.val = circleMul ζ (circlePow zQuarter i.val) := by
      have : j.val = m₀ + i.val := by omega
      rw [this, circlePow_add]
    have hiso : (ζ.1 - 1) ^ 2 + ζ.2 ^ 2 =
        ((circlePow zQuarter j.val).1 - (circlePow zQuarter i.val).1) ^ 2 +
          ((circlePow zQuarter j.val).2 - (circlePow zQuarter i.val).2) ^ 2 := by
      rw [hj_eq]
      dsimp [circleMul]
      have hi_n := circlePow_norm zQuarter_norm i.val
      calc (ζ.1 - 1) ^ 2 + ζ.2 ^ 2
          = ((ζ.1 - 1) ^ 2 + ζ.2 ^ 2) *
              ((circlePow zQuarter i.val).1 ^ 2 + (circlePow zQuarter i.val).2 ^ 2) := by
            rw [hi_n, mul_one]
        _ = _ := by ring
    rw [hiso]
    have hsq1 : ((circlePow zQuarter j.val).1 - (circlePow zQuarter i.val).1) ^ 2 ≤
        (2 / (G : ℝ)) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have hsq2 : ((circlePow zQuarter j.val).2 - (circlePow zQuarter i.val).2) ^ 2 ≤
        (2 / (G : ℝ)) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
    have h2G_lt : 2 / (G : ℝ) ≤ δ / 2 := by
      have hG0 : (0 : ℝ) < G := Nat.cast_pos.mpr hG_pos
      rw [div_le_div_iff₀ hG0 (by norm_num)]
      have := (div_lt_iff₀ hδ_pos).mp hG_gt
      linarith
    calc _ ≤ (2 / (G : ℝ)) ^ 2 + (2 / (G : ℝ)) ^ 2 := add_le_add hsq1 hsq2
      _ ≤ (δ / 2) ^ 2 + (δ / 2) ^ 2 := add_le_add
          (pow_le_pow_left₀ (by positivity) h2G_lt 2) (pow_le_pow_left₀ (by positivity) h2G_lt 2)
      _ ≤ δ ^ 2 := by nlinarith
  have hζ1_lt : ζ.1 < 1 := lt_of_le_of_ne (hnorm_bds m₀).2.1 (circlePow_zQuarter_fst_ne_one hm₀_pos)
  have hζ1_gt : 1 / 2 < ζ.1 := by
    have : 2 * (1 - ζ.1) = (ζ.1 - 1) ^ 2 + ζ.2 ^ 2 := by linear_combination -hζ_norm
    nlinarith [hδ_le_half]
  let θ := Real.arccos ζ.1
  have hθ_pos : 0 < θ := Real.arccos_pos.mpr hζ1_lt
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi ζ.1
  have hcos_θ : Real.cos θ = ζ.1 := Real.cos_arccos (by linarith) hζ1_lt.le
  have hsin_θ_sq : Real.sin θ ^ 2 = ζ.2 ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith [hζ_norm, sq_nonneg ζ.2])]
    linear_combination -hζ_norm
  have hsin_θ_nn : 0 ≤ Real.sin θ := Real.sin_arccos ζ.1 ▸ Real.sqrt_nonneg _
  have ha_le1 : -1 ≤ a ∧ a ≤ 1 :=
    ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
  let α : ℝ := if 0 ≤ b then Real.arccos a else 2 * Real.pi - Real.arccos a
  have hα_range : 0 ≤ α ∧ α ≤ 2 * Real.pi := by
    have h0 := Real.arccos_nonneg a
    have hpi := Real.arccos_le_pi a
    dsimp [α]; split_ifs <;> constructor <;> linarith
  have hcos_α : Real.cos α = a := by
    dsimp [α]; split_ifs
    · exact Real.cos_arccos ha_le1.1 ha_le1.2
    · rw [Real.cos_two_pi_sub, Real.cos_arccos ha_le1.1 ha_le1.2]
  have hsin_α : Real.sin α = b := by
    have hsin_arc : Real.sin (Real.arccos a) = |b| := by
      rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linear_combination -hab, Real.sqrt_sq_eq_abs]
    dsimp [α]; split_ifs with hb0
    · rw [hsin_arc, abs_of_nonneg hb0]
    · rw [show 2 * Real.pi - Real.arccos a = -(Real.arccos a) + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_neg, hsin_arc, abs_of_neg (not_le.mp hb0), neg_neg]
  by_cases hζ2 : 0 ≤ ζ.2
  · have hsin_θ : Real.sin θ = ζ.2 := (sq_eq_sq₀ hsin_θ_nn hζ2).mp hsin_θ_sq
    let t := ⌊α / θ⌋₊
    refine ⟨t * m₀, ?_⟩
    have hpow_t : circlePow zQuarter (t * m₀) = (Real.cos (t * θ), Real.sin (t * θ)) := by
      have hmul_pow : ∀ k : ℕ, circlePow zQuarter (k * m₀) = circlePow ζ k := fun k ↦ by
        induction k with
        | zero => simp [circlePow]
        | succ k ih => rw [Nat.succ_mul, add_comm, circlePow_add, ih]; rfl
      rw [hmul_pow, show ζ = (Real.cos θ, Real.sin θ) from Prod.ext hcos_θ.symm hsin_θ.symm,
        circlePow_cos_sin]
    rw [hpow_t, ← hcos_α, ← hsin_α]
    have ht_le : (t : ℝ) * θ ≤ α := by
      calc (t : ℝ) * θ ≤ (α / θ) * θ :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hα_range.1 hθ_pos.le)) hθ_pos.le
        _ = α := div_mul_cancel₀ α hθ_pos.ne'
    have ht_gt : α - (t : ℝ) * θ ≤ θ := by
      have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (α / θ)).le hθ_pos.le
      rw [div_mul_cancel₀ α hθ_pos.ne', add_mul, one_mul] at this
      linarith
    have hcos_ge : Real.cos θ ≤ Real.cos (α - (t : ℝ) * θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hθ_le_pi ht_gt
    have hdist_id : (Real.cos ((t : ℝ) * θ) - Real.cos α) ^ 2 +
        (Real.sin ((t : ℝ) * θ) - Real.sin α) ^ 2 = 2 * (1 - Real.cos (α - (t : ℝ) * θ)) := by
      rw [Real.cos_sub]
      linear_combination Real.cos_sq_add_sin_sq ((t : ℝ) * θ) + Real.cos_sq_add_sin_sq α
    have h2_id : 2 * (1 - ζ.1) = (ζ.1 - 1) ^ 2 + ζ.2 ^ 2 := by linear_combination -hζ_norm
    rw [← Real.sqrt_sq hε.le]
    refine Real.sqrt_le_sqrt ?_
    rw [hdist_id]
    calc 2 * (1 - Real.cos (α - (t : ℝ) * θ))
        ≤ 2 * (1 - Real.cos θ) := by linarith
      _ = (ζ.1 - 1) ^ 2 + ζ.2 ^ 2 := by rw [hcos_θ, h2_id]
      _ ≤ δ ^ 2 := hζ_dist_sq
      _ ≤ ε ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le_ε 2
  · push Not at hζ2
    have hsin_θ : Real.sin (-θ) = ζ.2 := by
      rw [Real.sin_neg]
      have : Real.sin θ = -ζ.2 :=
        (sq_eq_sq₀ hsin_θ_nn (by linarith)).mp (by rw [neg_sq]; exact hsin_θ_sq)
      linarith
    let β := 2 * Real.pi - α
    have hβ_nn : 0 ≤ β := by dsimp [β]; linarith
    let t := ⌊β / θ⌋₊
    refine ⟨t * m₀, ?_⟩
    have hpow_t : circlePow zQuarter (t * m₀) = (Real.cos (t * (-θ)), Real.sin (t * (-θ))) := by
      have hmul_pow : ∀ k : ℕ, circlePow zQuarter (k * m₀) = circlePow ζ k := fun k ↦ by
        induction k with
        | zero => simp [circlePow]
        | succ k ih => rw [Nat.succ_mul, add_comm, circlePow_add, ih]; rfl
      rw [hmul_pow, show ζ = (Real.cos (-θ), Real.sin (-θ)) from
          Prod.ext (by rw [Real.cos_neg, hcos_θ]) hsin_θ.symm,
        circlePow_cos_sin]
    rw [hpow_t, ← hcos_α, ← hsin_α]
    have ht_le : (t : ℝ) * θ ≤ β := by
      calc (t : ℝ) * θ ≤ (β / θ) * θ :=
            mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hβ_nn hθ_pos.le)) hθ_pos.le
        _ = β := div_mul_cancel₀ β hθ_pos.ne'
    have ht_gt : β - (t : ℝ) * θ ≤ θ := by
      have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one (β / θ)).le hθ_pos.le
      rw [div_mul_cancel₀ β hθ_pos.ne', add_mul, one_mul] at this
      linarith
    have hcos_ge : Real.cos θ ≤ Real.cos (β - (t : ℝ) * θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hθ_le_pi ht_gt
    have hcos_eq : Real.cos (β - (t : ℝ) * θ) = Real.cos ((t : ℝ) * (-θ) - α) := by
      dsimp [β]
      rw [show 2 * Real.pi - α - (t : ℝ) * θ = ((t : ℝ) * (-θ) - α) + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    have hdist_id : (Real.cos ((t : ℝ) * (-θ)) - Real.cos α) ^ 2 +
        (Real.sin ((t : ℝ) * (-θ)) - Real.sin α) ^ 2 =
        2 * (1 - Real.cos ((t : ℝ) * (-θ) - α)) := by
      rw [Real.cos_sub]
      linear_combination Real.cos_sq_add_sin_sq ((t : ℝ) * (-θ)) + Real.cos_sq_add_sin_sq α
    have h2_id : 2 * (1 - ζ.1) = (ζ.1 - 1) ^ 2 + ζ.2 ^ 2 := by linear_combination -hζ_norm
    rw [← Real.sqrt_sq hε.le]
    refine Real.sqrt_le_sqrt ?_
    rw [hdist_id, ← hcos_eq]
    calc 2 * (1 - Real.cos (β - (t : ℝ) * θ))
        ≤ 2 * (1 - Real.cos θ) := by linarith
      _ = (ζ.1 - 1) ^ 2 + ζ.2 ^ 2 := by rw [hcos_θ, h2_id]
      _ ≤ δ ^ 2 := hζ_dist_sq
      _ ≤ ε ^ 2 := pow_le_pow_left₀ hδ_pos.le hδ_le_ε 2

private noncomputable def axisC : ℝ × ℝ × ℝ :=
  (-Real.sqrt 3 / Real.sqrt 15, Real.sqrt 3 / Real.sqrt 15, 3 / Real.sqrt 15)

private noncomputable def axisD : ℝ × ℝ × ℝ :=
  (-Real.sqrt 3 / Real.sqrt 15, -Real.sqrt 3 / Real.sqrt 15, 3 / Real.sqrt 15)

private lemma normSq3_axisC : normSq3 axisC = 1 := by
  unfold normSq3 axisC; dsimp
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h15_0 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h15_0]; nlinarith

private lemma normSq3_axisD : normSq3 axisD = 1 := by
  unfold normSq3 axisD; dsimp
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h15_0 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [h15_0]; nlinarith

private lemma su2GenC_eq_rotAxis :
    su2GenC = rotAxis axisC normSq3_axisC zQuarter.1 zQuarter.2 zQuarter_norm := by
  have h15_0 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext <;> simp only [rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3] <;>
    dsimp [su2GenC, axisC, zQuarter]
  · field_simp [h15_0]
  · field_simp [h15_0]
  · field_simp [h15_0]

private lemma su2GenD_eq_rotAxis :
    su2GenD = rotAxis axisD normSq3_axisD zQuarter.1 zQuarter.2 zQuarter_norm := by
  have h15_0 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext <;> simp only [rotAxis_x0, rotAxis_x1, rotAxis_x2, rotAxis_x3] <;>
    dsimp [su2GenD, axisD, zQuarter]
  · field_simp [h15_0]
  · field_simp [h15_0]
  · field_simp [h15_0]

private lemma evalSU2Word_replicate_C (m : ℕ) :
    evalSU2Word (List.replicate m 0) =
      rotAxis axisC normSq3_axisC (circlePow zQuarter m).1 (circlePow zQuarter m).2
        (circlePow_norm zQuarter_norm m) := by
  induction m with
  | zero =>
    ext <;> simp [circlePow]
  | succ m ih =>
    rw [List.replicate_succ, evalSU2Word_cons, ih]
    change su2GenC * _ = _
    rw [su2GenC_eq_rotAxis, rotAxis_mul]
    rfl

private lemma evalSU2Word_replicate_D (m : ℕ) :
    evalSU2Word (List.replicate m 2) =
      rotAxis axisD normSq3_axisD (circlePow zQuarter m).1 (circlePow zQuarter m).2
        (circlePow_norm zQuarter_norm m) := by
  induction m with
  | zero =>
    ext <;> simp [circlePow]
  | succ m ih =>
    rw [List.replicate_succ, evalSU2Word_cons, ih]
    change su2GenD * _ = _
    rw [su2GenD_eq_rotAxis, rotAxis_mul]
    rfl

private lemma exists_su2Word_dense (u : UnitQuat) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List (Fin 4), u.qdist (evalSU2Word w) ≤ ε := by
  let aψ : ℝ := Real.sqrt 7 / Real.sqrt 32
  let bψ : ℝ := 5 / Real.sqrt 32
  have hψ : aψ ^ 2 + bψ ^ 2 = 1 := by
    dsimp [aψ, bψ]
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h32 : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)
    have h32_0 : Real.sqrt 32 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h32_0]; linarith
  let qψ := rotAxis axisC normSq3_axisC aψ bψ hψ
  let axisD' := conjVec qψ axisD
  have hD'_norm : normSq3 axisD' = 1 := by dsimp [axisD']; rw [normSq3_conjVec, normSq3_axisD]
  have hDD'_orth : dot3 axisD axisD' = 0 := by
    dsimp [axisD', qψ]
    rw [dot3_axis_conjVec]
    have hdot_DD : dot3 axisD axisD = 1 := by
      unfold dot3
      simpa [normSq3, sq] using normSq3_axisD
    have hdot_CD : dot3 axisC axisD = 3 / 5 := by
      unfold dot3 axisC axisD; dsimp
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have h15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
      have h15_0 : Real.sqrt 15 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      field_simp [h15_0]; nlinarith
    have hcross_zero : axisD.1 * (axisC.2.2 * axisD.2.1 - axisC.2.1 * axisD.2.2) +
        axisD.2.1 * (axisC.1 * axisD.2.2 - axisC.2.2 * axisD.1) +
        axisD.2.2 * (axisC.2.1 * axisD.1 - axisC.1 * axisD.2.1) = 0 := by ring
    rw [hdot_DD, hdot_CD, hcross_zero]
    dsimp [aψ, bψ]
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have h32 : Real.sqrt 32 ^ 2 = 32 := Real.sq_sqrt (by norm_num)
    have h32_0 : Real.sqrt 32 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h32_0]; linarith
  have h001 : normSq3 (0, 0, 1) = 1 := by unfold normSq3; norm_num
  have h100 : normSq3 (1, 0, 0) = 1 := by unfold normSq3; norm_num
  obtain ⟨Q, hQ_z, hQ_x⟩ := exists_conjVec_ortho_pair normSq3_axisD hD'_norm hDD'_orth
  obtain ⟨a₁, b₁, a₂, b₂, a₃, b₃, h₁, h₂, h₃, heuler⟩ := exists_euler_zxz (Q⁻¹ * u * Q)
  have hu_fact : u =
      rotAxis axisD normSq3_axisD a₁ b₁ h₁ * qψ *
        rotAxis axisD normSq3_axisD a₂ b₂ h₂ * qψ⁻¹ *
        rotAxis axisD normSq3_axisD a₃ b₃ h₃ := by
    have hconj : Q * (Q⁻¹ * u * Q) * Q⁻¹ = u := by group
    rw [← hconj, heuler]
    have hmul_conj : ∀ x y z : UnitQuat,
        Q * (x * y * z) * Q⁻¹ = (Q * x * Q⁻¹) * (Q * y * Q⁻¹) * (Q * z * Q⁻¹) := fun _ _ _ ↦ by
      group
    rw [hmul_conj, conj_rotAxis, conj_rotAxis, conj_rotAxis]
    have h1_eq : rotAxis (conjVec Q (0, 0, 1)) (by rw [normSq3_conjVec]; exact h001)
        a₁ b₁ h₁ = rotAxis axisD normSq3_axisD a₁ b₁ h₁ := by
      ext <;> simp [hQ_z]
    have h3_eq : rotAxis (conjVec Q (0, 0, 1)) (by rw [normSq3_conjVec]; exact h001)
        a₃ b₃ h₃ = rotAxis axisD normSq3_axisD a₃ b₃ h₃ := by
      ext <;> simp [hQ_z]
    have h2_eq : rotAxis (conjVec Q (1, 0, 0)) (by rw [normSq3_conjVec]; exact h100)
        a₂ b₂ h₂ = qψ * rotAxis axisD normSq3_axisD a₂ b₂ h₂ * qψ⁻¹ := by
      rw [conj_rotAxis]
      ext <;> simp [hQ_x, axisD']
    rw [h1_eq, h2_eq, h3_eq]
    group
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨m₁, hm₁⟩ := exists_circlePow_zQuarter_approx h₁ hε5
  obtain ⟨m₂, hm₂⟩ := exists_circlePow_zQuarter_approx hψ hε5
  obtain ⟨m₃, hm₃⟩ := exists_circlePow_zQuarter_approx h₂ hε5
  obtain ⟨m₅, hm₅⟩ := exists_circlePow_zQuarter_approx h₃ hε5
  let w₁ := List.replicate m₁ (2 : Fin 4)
  let w₂ := List.replicate m₂ (0 : Fin 4)
  let w₃ := List.replicate m₃ (2 : Fin 4)
  let w₄ := invSU2Word w₂
  let w₅ := List.replicate m₅ (2 : Fin 4)
  refine ⟨w₁ ++ w₂ ++ w₃ ++ w₄ ++ w₅, ?_⟩
  simp only [evalSU2Word_append]
  rw [hu_fact]
  have hd1 : (rotAxis axisD normSq3_axisD a₁ b₁ h₁).qdist (evalSU2Word w₁) ≤ ε / 5 := by
    rw [evalSU2Word_replicate_D, UnitQuat.qdist_comm, qdist_rotAxis]; exact hm₁
  have hd2 : qψ.qdist (evalSU2Word w₂) ≤ ε / 5 := by
    dsimp [qψ]; rw [evalSU2Word_replicate_C, UnitQuat.qdist_comm, qdist_rotAxis]; exact hm₂
  have hd3 : (rotAxis axisD normSq3_axisD a₂ b₂ h₂).qdist (evalSU2Word w₃) ≤ ε / 5 := by
    rw [evalSU2Word_replicate_D, UnitQuat.qdist_comm, qdist_rotAxis]; exact hm₃
  have hd4 : (qψ⁻¹).qdist (evalSU2Word w₄) ≤ ε / 5 := by
    dsimp [w₄]; rw [evalSU2Word_invSU2Word, UnitQuat.qdist_inv]; exact hd2
  have hd5 : (rotAxis axisD normSq3_axisD a₃ b₃ h₃).qdist (evalSU2Word w₅) ≤ ε / 5 := by
    rw [evalSU2Word_replicate_D, UnitQuat.qdist_comm, qdist_rotAxis]; exact hm₅
  calc _ ≤ ((rotAxis axisD normSq3_axisD a₁ b₁ h₁ * qψ *
            rotAxis axisD normSq3_axisD a₂ b₂ h₂ * qψ⁻¹).qdist
            (evalSU2Word w₁ * evalSU2Word w₂ * evalSU2Word w₃ * evalSU2Word w₄)) +
          (rotAxis axisD normSq3_axisD a₃ b₃ h₃).qdist (evalSU2Word w₅) :=
        UnitQuat.qdist_mul_le _ _ _ _
    _ ≤ ((rotAxis axisD normSq3_axisD a₁ b₁ h₁ * qψ *
          rotAxis axisD normSq3_axisD a₂ b₂ h₂).qdist
          (evalSU2Word w₁ * evalSU2Word w₂ * evalSU2Word w₃)) +
        (qψ⁻¹).qdist (evalSU2Word w₄) +
        (rotAxis axisD normSq3_axisD a₃ b₃ h₃).qdist (evalSU2Word w₅) := by
        linarith [UnitQuat.qdist_mul_le (rotAxis axisD normSq3_axisD a₁ b₁ h₁ * qψ *
          rotAxis axisD normSq3_axisD a₂ b₂ h₂) qψ⁻¹
          (evalSU2Word w₁ * evalSU2Word w₂ * evalSU2Word w₃) (evalSU2Word w₄)]
    _ ≤ ((rotAxis axisD normSq3_axisD a₁ b₁ h₁ * qψ).qdist (evalSU2Word w₁ * evalSU2Word w₂)) +
        (rotAxis axisD normSq3_axisD a₂ b₂ h₂).qdist (evalSU2Word w₃) +
        (qψ⁻¹).qdist (evalSU2Word w₄) +
        (rotAxis axisD normSq3_axisD a₃ b₃ h₃).qdist (evalSU2Word w₅) := by
        linarith [UnitQuat.qdist_mul_le (rotAxis axisD normSq3_axisD a₁ b₁ h₁ * qψ)
          (rotAxis axisD normSq3_axisD a₂ b₂ h₂)
          (evalSU2Word w₁ * evalSU2Word w₂) (evalSU2Word w₃)]
    _ ≤ (rotAxis axisD normSq3_axisD a₁ b₁ h₁).qdist (evalSU2Word w₁) +
        qψ.qdist (evalSU2Word w₂) +
        (rotAxis axisD normSq3_axisD a₂ b₂ h₂).qdist (evalSU2Word w₃) +
        (qψ⁻¹).qdist (evalSU2Word w₄) +
        (rotAxis axisD normSq3_axisD a₃ b₃ h₃).qdist (evalSU2Word w₅) := by
        linarith [UnitQuat.qdist_mul_le (rotAxis axisD normSq3_axisD a₁ b₁ h₁) qψ
          (evalSU2Word w₁) (evalSU2Word w₂)]
    _ ≤ ε := by linarith

end DensityAndBoost

/-- **Polynomial-Length `SU(2)` Solovay–Kitaev Synthesis**: there exists `C₀ : ℕ` such that for
every `u : UnitQuat` and `k : ℕ`, some word `w : List (Fin 4)` over `{su2GenC, su2GenC⁻¹, su2GenD,
su2GenD⁻¹}` of length `≤ C₀ * (k + 1) ^ 3` satisfies `qdist u (evalSU2Word w) ≤ 1 / (k + 1)`. -/
public theorem exists_su2Word_approx :
    ∃ C₀ : ℕ, ∀ (u : UnitQuat) (k : ℕ), ∃ w : List (Fin 4),
      w.length ≤ C₀ * (k + 1) ^ 3 ∧ u.qdist (evalSU2Word w) ≤ 1 / ((k : ℝ) + 1) := by
  have hdense : ∀ (u : UnitQuat) {ε : ℝ}, 0 < ε →
      ∃ w : List (Fin 4), u.qdist (evalWord su2GenStep w) ≤ ε := by
    intro u ε hε
    obtain ⟨w, hw⟩ := exists_su2Word_dense u hε
    exact ⟨w, by rwa [← evalSU2Word_eq_evalWord]⟩
  obtain ⟨C₀, happrox⟩ := exists_word_approx su2GenStep su2GenInv su2GenStep_inv hdense
  refine ⟨C₀, fun u k ↦ ?_⟩
  obtain ⟨w, hw_len, hw_dist⟩ := happrox u (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  have hmax : max (1 : ℝ) (1 / (1 / ((k : ℝ) + 1))) = (k : ℝ) + 1 := by
    rw [one_div_one_div, max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  rw [hmax] at hw_len
  refine ⟨w, ?_, ?_⟩
  · exact_mod_cast hw_len
  · rwa [evalSU2Word_eq_evalWord]

end PaperLib.Quantum
