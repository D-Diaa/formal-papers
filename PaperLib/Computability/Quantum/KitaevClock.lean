module

public import PaperLib.Computability.Quantum.LocalHamiltonian

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Kitaev's Unary-Clock Circuit-to-Hamiltonian Construction

This module formalizes Kitaev's unary-clock circuit-to-Hamiltonian reduction for two-local quantum
circuits (`PaperLib.Quantum.TwoLocalCircuit`) into `(5, 4)`-local Hamiltonians
(`PaperLib.Quantum.LocalHamiltonian.IsKLInteraction 5 4`), together with the normalized history
state (`PaperLib.Quantum.historyState`) under standard Lean axioms.

## Main definitions

* `PaperLib.Quantum.unaryClock`, `PaperLib.Quantum.IsUnaryClock`: unary clock bitstrings
  `1^t 0^{m-t}` and their `01`-free characterization.
* `PaperLib.Quantum.TwoLocalGate`, `PaperLib.Quantum.TwoLocalCircuit`: 2-local unitary gates (with
  optional initial `|0⟩`-ancilla check on an identity step) and bounded-degree quantum circuits.
* `PaperLib.Quantum.kitaevHamiltonian`: Kitaev's `(5, 4)`-local unary-clock Hamiltonian with
  adjacent `01` clock penalties and optional `|1⟩` input penalties folded into step terms.
* `PaperLib.Quantum.historyState`: normalized history state
  `(m + 1)^{-1/2} ∑_{t=0}^m (U_t ⋯ U_1 |ψ⟩) ⊗ |1^t 0^{m-t}⟩`.

## Main results

* `PaperLib.Quantum.isUnaryClock_iff_exists_unaryClock`: `IsUnaryClock b ↔ ∃ t, b = unaryClock m t`.
* `PaperLib.Quantum.kitaevHamiltonian_isKLocal`: every term of `kitaevHamiltonian` is `5`-local.
* `PaperLib.Quantum.kitaevHamiltonian_isKLInteraction`: bounded per-qubit circuit degree (`≤ 3` on
  wire `0` and `≤ 4` on wires `q ≠ 0`) implies `IsKLInteraction 5 4`.
* `PaperLib.Quantum.norm_historyState`: `historyState C ψ` has unit norm for every unit vector `ψ`.

## References

* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation*, Graduate
  Studies in Mathematics 47, American Mathematical Society, 2002, ISBN 978-0-8218-3229-5.
* J. Kempe, A. Kitaev, and O. Regev, *The complexity of the local Hamiltonian problem*, SIAM
  Journal on Computing 35(5) (2006), 1070–1097, doi:10.1137/S0097539704445226.
-/

public section

open Cslib.Quantum
open PaperLib.QuantumInformation
open QuantumInformation (expectationValue expectationValue_apply expectationValue_add
  expectationValue_real_smul bitFlip bitFlip_ne bitFlip_same bitFlip_bitFlip diagBasisOp
  diagBasisOp_apply diagBasisOp_comp isSymmetric_diagBasisOp)
open scoped InnerProductSpace

namespace PaperLib.Quantum

section HelpersAndUnaryClock

private lemma ket_sum_repr {k : ℕ} (v : Qubits k) :
    ∑ x : Fin k → Bool, v.ofLp x • ket x = v := sum_smul_ket v

private lemma inner_ket_left {k : ℕ} (x : Fin k → Bool) (v : Qubits k) :
    ⟪ket x, v⟫_ℂ = v.ofLp x := QuantumInformation.inner_ket_left x v

private lemma inner_ket_ket {n : ℕ} (x y : Fin n → Bool) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := QuantumInformation.inner_ket_ket x y

private lemma diagBasisOp_ket {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    diagBasisOp f (ket x) = (f x : ℂ) • ket x := QuantumInformation.diagBasisOp_ket f x

private lemma linearMap_ext_ket {k : ℕ} {A B : Qubits k →ₗ[ℂ] Qubits k}
    (h : ∀ x : Fin k → Bool, A (ket x) = B (ket x)) : A = B := by
  ext ψ z
  conv_lhs => rw [← ket_sum_repr ψ]
  conv_rhs => rw [← ket_sum_repr ψ]
  simp only [map_sum, map_smul, h]

private lemma linearMap_ext_tensorKet {n m : ℕ}
    {A B : Qubits (n + m) →ₗ[ℂ] Qubits (n + m)}
    (h : ∀ (x : Fin n → Bool) (b : Fin m → Bool),
      A (tensorState (ket x) (ket b)) = B (tensorState (ket x) (ket b))) : A = B :=
  linearMap_ext_ket fun z ↦ by
    rw [← appendBits_splitLeft_splitRight z, ← tensorState_ket]
    exact h _ _

private lemma list_sum_map_finRange {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin m → α) :
    ((List.finRange m).map f).sum = ∑ t : Fin m, f t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (f 0 + ·) (ih fun t ↦ f t.succ)

private lemma length_filter_finRange_le_card {m : ℕ} (p : Fin m → Bool)
    {S : Finset (Fin m)} (hS : ∀ t : Fin m, p t = true → t ∈ S) :
    ((List.finRange m).filter p).length ≤ S.card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)]
  exact Finset.card_le_card fun t ht ↦ hS t (List.mem_filter.mp (List.mem_toFinset.mp ht)).2

private noncomputable def extSupportBits {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    Fin n → Bool :=
  patchBits (S.orderEmbOfFin rfl).toEmbedding (fun _ ↦ false)
    (x ∘ (S.orderEmbOfFin rfl).toEmbedding)

private lemma extSupportBits_mem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) {r : Fin n}
    (hr : r ∈ S) : extSupportBits S x r = x r := by
  let j := (S.orderIsoOfFin rfl).symm ⟨r, hr⟩
  have hj : (S.orderEmbOfFin rfl).toEmbedding j = r := by
    change S.orderEmbOfFin rfl j = r
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨r, hr⟩)
  change patchBits (S.orderEmbOfFin rfl).toEmbedding (fun _ ↦ false)
    (x ∘ (S.orderEmbOfFin rfl).toEmbedding) r = x r
  rw [← hj, patchBits_apply_emb, Function.comp_apply]

private lemma extSupportBits_notMem {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) {r : Fin n}
    (hr : r ∉ S) : extSupportBits S x r = false :=
  patchBits_apply_of_notMem_range _ _ _ fun ⟨j, hj⟩ ↦ hr (hj ▸ S.orderEmbOfFin_mem rfl j)

private lemma actsOn_of_matrix {n : ℕ} (S : Finset (Fin n)) (A : Qubits n →ₗ[ℂ] Qubits n)
    (hmat : ∀ x z : Fin n → Bool, ⟪ket x, A (ket z)⟫_ℂ =
      if ∀ r ∉ S, x r = z r then ⟪ket (extSupportBits S x), A (ket (extSupportBits S z))⟫_ℂ
      else 0) : ActsOn S A := by
  let ι : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
  let extB : (Fin S.card → Bool) → (Fin n → Bool) := patchBits ι (fun _ ↦ false)
  let L : Qubits S.card →ₗ[ℂ] Qubits S.card :=
    { toFun := fun ψ ↦ WithLp.toLp 2 fun u' ↦
        ∑ u : Fin S.card → Bool, ⟪ket (extB u'), A (ket (extB u))⟫_ℂ * ψ.ofLp u
      map_add' := fun _ _ ↦ by ext; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  refine ⟨S.card, ι, L, fun r hr ↦ ?_, linearMap_ext_ket fun z ↦ ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact S.orderEmbOfFin_mem rfl j
  · ext x
    rw [← inner_ket_left, ← inner_ket_left, hmat x z]
    change _ = ⟪QuantumInformation.ket x, liftLocalOp ι L (QuantumInformation.ket z)⟫_ℂ
    rw [inner_ket_liftLocalOp_ket]
    have hL : ⟪QuantumInformation.ket (x ∘ ι), L (QuantumInformation.ket (z ∘ ι))⟫_ℂ =
        ⟪ket (extSupportBits S x), A (ket (extSupportBits S z))⟫_ℂ := by
      rw [QuantumInformation.inner_ket_left]
      change ∑ u, ⟪ket (extB (x ∘ ι)), A (ket (extB u))⟫_ℂ * (ket (z ∘ ι)).ofLp u = _
      simp [ket_apply, extSupportBits, extB, ι]
    have hp_iff : patchBits ι x (z ∘ ι) = z ↔ ∀ r ∉ S, x r = z r := by
      have hrange : ∀ r, r ∈ Set.range ι ↔ r ∈ S := fun r ↦
        ⟨fun ⟨j, hj⟩ ↦ hj ▸ S.orderEmbOfFin_mem rfl j,
         fun hr ↦ ⟨(S.orderIsoOfFin rfl).symm ⟨r, hr⟩, by
           change S.orderEmbOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨r, hr⟩) = r
           rw [← Finset.coe_orderIsoOfFin_apply]
           exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply ⟨r, hr⟩)⟩⟩
      refine ⟨fun h r hr ↦ ?_, fun h ↦ ?_⟩
      · rw [← patchBits_apply_of_notMem_range ι x (z ∘ ι) (fun hp ↦ hr ((hrange r).mp hp)), h]
      · rw [patchBits_eq_of_eq_outside ι (z ∘ ι) (fun r hr ↦ h r (fun hs ↦ hr ((hrange r).mpr hs))),
          patchBits_self]
    by_cases h : ∀ r ∉ S, x r = z r
    · simp only [hp_iff.mpr h, ↓reduceIte, hL]
      split_ifs; rfl
    · simp only [mt hp_iff.mp h, ↓reduceIte]
      split_ifs; rfl

/-- Any symmetric idempotent linear operator on a complex inner product space is positive. -/
theorem isPositive_of_isSymmetric_idem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : H →ₗ[ℂ] H} (hSym : P.IsSymmetric)
    (hidem : P ∘ₗ P = P) : P.IsPositive := by
  rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
  refine ⟨hSym, fun ψ ↦ ?_⟩
  have hid : ⟪ψ, P ψ⟫_ℂ = ⟪P ψ, P ψ⟫_ℂ := by
    calc ⟪ψ, P ψ⟫_ℂ = ⟪ψ, (P ∘ₗ P) ψ⟫_ℂ := by rw [hidem]
      _ = ⟪P ψ, P ψ⟫_ℂ := (hSym ψ (P ψ)).symm
  rw [expectationValue_apply, hid, inner_self_eq_norm_sq_to_K]
  change 0 ≤ (((‖P ψ‖ : ℂ) ^ 2)).re; norm_cast; exact sq_nonneg _

private lemma opNorm_le_one_of_isSymmetric_idem {n : ℕ} {P : Qubits n →ₗ[ℂ] Qubits n}
    (hSym : P.IsSymmetric) (hidem : P ∘ₗ P = P) : P.IsPositive ∧ opNorm P ≤ 1 := by
  have hpos := isPositive_of_isSymmetric_idem hSym hidem
  have hsub_idem : (LinearMap.id - P) ∘ₗ (LinearMap.id - P) = LinearMap.id - P := by
    have hpp : ∀ ψ, P (P ψ) = P ψ := DFunLike.congr_fun hidem
    ext ψ i
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
      hpp, PiLp.sub_apply]
    ring
  exact ⟨hpos, opNorm_le_one_of_isPositive_of_sub_isPositive hpos
    (isPositive_of_isSymmetric_idem (LinearMap.IsSymmetric.id.sub hSym) hsub_idem)⟩

private lemma adjoint_eq_self_of_isSymmetric {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {A : H →ₗ[ℂ] H}
    (hA : A.IsSymmetric) : A.adjoint = A :=
  LinearMap.isSelfAdjoint_iff'.mp ((LinearMap.isSymmetric_iff_isSelfAdjoint A).mp hA)

private lemma isSymmetric_of_adjoint_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {A : H →ₗ[ℂ] H}
    (hA : A.adjoint = A) : A.IsSymmetric :=
  (LinearMap.isSymmetric_iff_isSelfAdjoint A).mpr (LinearMap.isSelfAdjoint_iff'.mpr hA)

/-- One-wire embedding `Fin 1 ↪ Fin n` selecting wire `q`. -/
def oneWireEmb {n : ℕ} (q : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ q, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Two-wire embedding `Fin 2 ↪ Fin n` selecting distinct wires `q₁ ≠ q₂`. -/
def twoWireEmb {n : ℕ} (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then q₁ else q₂, fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hne | exact absurd h.symm hne⟩

/-- Evaluating `twoWireEmb` on wire `0`. -/
@[simp] theorem twoWireEmb_zero {n : ℕ} (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂) :
    twoWireEmb q₁ q₂ hne 0 = q₁ := by unfold twoWireEmb; rfl

/-- Evaluating `twoWireEmb` on wire `1`. -/
@[simp] theorem twoWireEmb_one {n : ℕ} (q₁ q₂ : Fin n) (hne : q₁ ≠ q₂) :
    twoWireEmb q₁ q₂ hne 1 = q₂ := by unfold twoWireEmb; rfl

/-- The `m`-qubit unary clock bitstring `1^t 0^{m-t}` representing clock step `t : Fin (m + 1)`. -/
def unaryClock (m : ℕ) (t : Fin (m + 1)) : Fin m → Bool := fun c ↦ decide (c.val < t.val)

/-- Coordinate evaluation of `unaryClock m t`. -/
@[simp] theorem unaryClock_apply (m : ℕ) (t : Fin (m + 1)) (c : Fin m) :
    unaryClock m t c = decide (c.val < t.val) := by unfold unaryClock; rfl

/-- Initial unary clock bitstring `0^m`. -/
@[simp] theorem unaryClock_zero (m : ℕ) : unaryClock m 0 = fun _ ↦ false := by ext c; simp

/-- Final unary clock bitstring `1^m`. -/
@[simp] theorem unaryClock_last (m : ℕ) : unaryClock m (Fin.last m) = fun _ ↦ true := by
  ext c; simp [c.isLt]

/-- The unary clock encoding `t ↦ unaryClock m t` is injective. -/
theorem unaryClock_injective (m : ℕ) : Function.Injective (unaryClock m) := by
  intro t₁ t₂ h
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := congrFun h ⟨t₁.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ t₂.isLt)⟩
    simp [hlt] at hc
  · have hc := congrFun h ⟨t₂.val, Nat.lt_of_lt_of_le hgt (Nat.le_of_lt_succ t₁.isLt)⟩
    simp [hgt] at hc

/-- Injectivity equality rewrite for `unaryClock`. -/
@[simp]
theorem unaryClock_inj {m : ℕ} {t₁ t₂ : Fin (m + 1)} :
    unaryClock m t₁ = unaryClock m t₂ ↔ t₁ = t₂ :=
  (unaryClock_injective m).eq_iff

/-- Flipping clock bit `t` advances `unaryClock m t.castSucc` to `unaryClock m t.succ`. -/
theorem bitFlip_unaryClock_castSucc {m : ℕ} (t : Fin m) :
    bitFlip t (unaryClock m t.castSucc) = unaryClock m t.succ := by
  ext c
  by_cases hct : c = t
  · subst hct
    simp
  · rw [bitFlip_ne _ hct, unaryClock_apply, unaryClock_apply, Fin.val_castSucc, Fin.val_succ]
    have hval : c.val ≠ t.val := fun h ↦ hct (Fin.ext h)
    simp [show c.val < t.val ↔ c.val < t.val + 1 by omega]

/-- Flipping clock bit `t` returns `unaryClock m t.succ` to `unaryClock m t.castSucc`. -/
theorem bitFlip_unaryClock_succ {m : ℕ} (t : Fin m) :
    bitFlip t (unaryClock m t.succ) = unaryClock m t.castSucc := by
  rw [← bitFlip_unaryClock_castSucc t, bitFlip_bitFlip]

/-- Predicate asserting that `b : Fin m → Bool` contains no `01` transition (`false` followed by
`true`), characterizing unary clock bitstrings. -/
def IsUnaryClock {m : ℕ} (b : Fin m → Bool) : Prop :=
  ∀ (c : ℕ) (hc : c + 1 < m), b ⟨c, Nat.lt_of_succ_lt hc⟩ = false → b ⟨c + 1, hc⟩ = false

/-- Characterization of `IsUnaryClock` by absence of `01` transitions. -/
theorem isUnaryClock_iff {m : ℕ} (b : Fin m → Bool) :
    IsUnaryClock b ↔
      ∀ (c : ℕ) (hc : c + 1 < m), b ⟨c, Nat.lt_of_succ_lt hc⟩ = false → b ⟨c + 1, hc⟩ = false :=
  Iff.rfl

/-- Every unary clock bitstring satisfies `IsUnaryClock`. -/
theorem isUnaryClock_unaryClock (m : ℕ) (t : Fin (m + 1)) : IsUnaryClock (unaryClock m t) := by
  intro c hc hfalse
  simp only [unaryClock_apply, decide_eq_false_iff_not, not_lt] at hfalse ⊢
  omega

/-- A bitstring `b : Fin m → Bool` satisfies `IsUnaryClock b` iff `b = unaryClock m t`. -/
theorem isUnaryClock_iff_exists_unaryClock {m : ℕ} (b : Fin m → Bool) :
    IsUnaryClock b ↔ ∃ t : Fin (m + 1), b = unaryClock m t := by
  refine ⟨fun hb ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ isUnaryClock_unaryClock m t⟩
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun c ↦ b c = false
  by_cases hS : S.Nonempty
  · let c₀ : Fin m := S.min' hS
    have hc₀_false : b c₀ = false := (Finset.mem_filter.mp (S.min'_mem hS)).2
    have hge : ∀ k : ℕ, ∀ hk : c₀.val + k < m, b ⟨c₀.val + k, hk⟩ = false := by
      intro k
      induction k with
      | zero => intro hk; simpa using hc₀_false
      | succ k ih => intro hk; exact hb (c₀.val + k) hk (ih (Nat.lt_of_succ_lt hk))
    refine ⟨⟨c₀.val, Nat.lt_succ_of_lt c₀.isLt⟩, funext fun j ↦ ?_⟩
    rw [unaryClock_apply]
    by_cases hlt : j.val < c₀.val
    · have hj_not : j ∉ S := fun hj ↦ (Finset.min'_le S j hj).not_gt (Fin.mk_lt_mk.mpr hlt)
      have hj_true : b j = true := by
        cases hbj : b j
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩) hj_not
        · rfl
      simp [hlt, hj_true]
    · have hsub : c₀.val + (j.val - c₀.val) = j.val := Nat.add_sub_cancel' (Nat.not_lt.mp hlt)
      have hbf : b j = false := by
        rw [show j = ⟨c₀.val + (j.val - c₀.val), hsub.symm ▸ j.isLt⟩ from Fin.ext hsub.symm]
        exact hge _ _
      simp [hlt, hbf]
  · refine ⟨Fin.last m, funext fun j ↦ ?_⟩
    rw [unaryClock_last]
    cases hbj : b j
    · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hbj⟩⟩ hS
    · rfl

end HelpersAndUnaryClock

section TwoLocalCircuit

/-- Single-qubit projector `|1⟩⟨1|_q` penalizing wire `q` being `true`. -/
def oneBitProj {n : ℕ} (q : Fin n) : Qubits n →ₗ[ℂ] Qubits n :=
  diagBasisOp fun x ↦ if x q then 1 else 0

/-- Action of `oneBitProj q` on a computational basis ket `|x⟩`. -/
@[simp]
theorem oneBitProj_ket {n : ℕ} (q : Fin n) (x : Fin n → Bool) :
    oneBitProj q (ket x) = if x q then ket x else 0 := by
  rw [oneBitProj, diagBasisOp_ket]
  split_ifs <;> simp

/-- `oneBitProj q` acts on `{q}`. -/
theorem actsOn_oneBitProj {n : ℕ} (q : Fin n) : ActsOn {q} (oneBitProj q) := by
  refine ⟨1, oneWireEmb q, diagBasisOp fun y : Fin 1 → Bool ↦ if y 0 then 1 else 0, ?_, ?_⟩
  · intro r hr; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_singleton_self q
  · rw [liftLocalOp_diagBasisOp]; rfl

/-- Idempotence of `oneBitProj q`. -/
theorem oneBitProj_comp_self {n : ℕ} (q : Fin n) :
    oneBitProj q ∘ₗ oneBitProj q = oneBitProj q := by
  rw [oneBitProj, diagBasisOp_comp]
  congr 1
  ext x
  simp only [Pi.mul_apply]
  split_ifs <;> ring

/-- Positivity and norm bound of `oneBitProj q`. -/
theorem oneBitProj_isPositive_and_opNorm_le_one {n : ℕ} (q : Fin n) :
    (oneBitProj q).IsPositive ∧ opNorm (oneBitProj q) ≤ 1 :=
  opNorm_le_one_of_isSymmetric_idem (isSymmetric_diagBasisOp _) (oneBitProj_comp_self q)

/-- Coordinate action of `oneBitProj q`. -/
theorem oneBitProj_apply {n : ℕ} (q : Fin n) (ψ : Qubits n) (x : Fin n → Bool) :
    (oneBitProj q ψ).ofLp x = (if x q then (1 : ℂ) else 0) * ψ.ofLp x := by
  unfold oneBitProj
  rw [diagBasisOp_apply]
  cases x q <;> simp

/-- Symmetry of `oneBitProj q`. -/
theorem isSymmetric_oneBitProj {n : ℕ} (q : Fin n) : (oneBitProj q).IsSymmetric :=
  isSymmetric_diagBasisOp _

/-- Acceptance projector `Π₁ = |1⟩⟨1|_0` on qubit `0`. -/
def acceptProj (n : ℕ) (hn : 0 < n) : Qubits n →ₗ[ℂ] Qubits n :=
  oneBitProj ⟨0, hn⟩

/-- Coordinate action of `acceptProj`. -/
theorem acceptProj_apply (n : ℕ) (hn : 0 < n) (ψ : Qubits n) (x : Fin n → Bool) :
    (acceptProj n hn ψ).ofLp x = (if x ⟨0, hn⟩ then (1 : ℂ) else 0) * ψ.ofLp x := by
  unfold acceptProj
  exact oneBitProj_apply ⟨0, hn⟩ ψ x

/-- Symmetry of `acceptProj`. -/
theorem isSymmetric_acceptProj (n : ℕ) (hn : 0 < n) : (acceptProj n hn).IsSymmetric :=
  isSymmetric_diagBasisOp _

/-- Idempotence of `acceptProj`. -/
theorem acceptProj_comp_self (n : ℕ) (hn : 0 < n) :
    acceptProj n hn ∘ₗ acceptProj n hn = acceptProj n hn :=
  oneBitProj_comp_self ⟨0, hn⟩

/-- A `2`-local unitary gate step on `n` qubits, optionally carrying an initial `|0⟩`-ancilla check
on wire `q ∈ support` when `op = LinearMap.id`. -/
@[ext]
structure TwoLocalGate (n : ℕ) where
  /-- Underlying `n`-qubit unitary operator. -/
  op : Qubits n →ₗ[ℂ] Qubits n
  /-- Support subset of at most `2` qubits. -/
  support : Finset (Fin n)
  /-- Locality bound `support.card ≤ 2`. -/
  support_card_le_two : support.card ≤ 2
  /-- Proof that `op` acts within `support`. -/
  actsOn : ActsOn support op
  /-- Unitarity of `op`. -/
  isUnitaryOp : IsUnitaryOp op
  /-- Optional wire checked to be `|0⟩` at this step. -/
  checkZero : Option (Fin n)
  /-- Any checked wire lies in `support` and uses an identity gate step. -/
  checkZero_spec : ∀ q ∈ checkZero, q ∈ support ∧ op = LinearMap.id

namespace TwoLocalGate

/-- Every `TwoLocalGate` operator is a `2`-local unitary. -/
theorem isLocalUnitary {n : ℕ} (g : TwoLocalGate n) : IsLocalUnitary 2 g.op :=
  ⟨g.isUnitaryOp, ⟨g.support, g.support_card_le_two, g.actsOn⟩⟩

/-- Construct a propagation `TwoLocalGate` without a `|0⟩` check. -/
def ofUnitary {n : ℕ} (op : Qubits n →ₗ[ℂ] Qubits n) (support : Finset (Fin n))
    (hcard : support.card ≤ 2) (hacts : ActsOn support op) (hunit : IsUnitaryOp op) :
    TwoLocalGate n where
  op := op
  support := support
  support_card_le_two := hcard
  actsOn := hacts
  isUnitaryOp := hunit
  checkZero := none
  checkZero_spec := fun _ h ↦ by simp at h

/-- Operator of `TwoLocalGate.ofUnitary`. -/
@[simp] theorem ofUnitary_op {n : ℕ} (op : Qubits n →ₗ[ℂ] Qubits n) (support : Finset (Fin n))
    (hcard : support.card ≤ 2) (hacts : ActsOn support op) (hunit : IsUnitaryOp op) :
    (ofUnitary op support hcard hacts hunit).op = op := by unfold ofUnitary; rfl

/-- Support of `TwoLocalGate.ofUnitary`. -/
@[simp] theorem ofUnitary_support {n : ℕ} (op : Qubits n →ₗ[ℂ] Qubits n) (support : Finset (Fin n))
    (hcard : support.card ≤ 2) (hacts : ActsOn support op) (hunit : IsUnitaryOp op) :
    (ofUnitary op support hcard hacts hunit).support = support := by unfold ofUnitary; rfl

/-- Check-zero field of `TwoLocalGate.ofUnitary`. -/
@[simp] theorem ofUnitary_checkZero {n : ℕ} (op : Qubits n →ₗ[ℂ] Qubits n)
    (support : Finset (Fin n)) (hcard : support.card ≤ 2) (hacts : ActsOn support op)
    (hunit : IsUnitaryOp op) :
    (ofUnitary op support hcard hacts hunit).checkZero = none := by unfold ofUnitary; rfl

/-- Construct an identity `TwoLocalGate` on empty support (contributing `0` to every qubit's
degree). -/
def idGate (n : ℕ) : TwoLocalGate n where
  op := LinearMap.id
  support := ∅
  support_card_le_two := by simp
  actsOn := actsOn_id ∅
  isUnitaryOp := IsUnitaryOp.id
  checkZero := none
  checkZero_spec := fun _ h ↦ by simp at h

/-- Operator of `TwoLocalGate.idGate`. -/
@[simp] theorem idGate_op (n : ℕ) : (idGate n).op = LinearMap.id := by unfold idGate; rfl

/-- Support of `TwoLocalGate.idGate`. -/
@[simp] theorem idGate_support (n : ℕ) : (idGate n).support = ∅ := by unfold idGate; rfl

/-- Check-zero field of `TwoLocalGate.idGate`. -/
@[simp] theorem idGate_checkZero (n : ℕ) : (idGate n).checkZero = none := by unfold idGate; rfl

/-- Construct a `|0⟩`-ancilla check step on wire `q : Fin n` with `op = LinearMap.id` and
`support = {q}`. -/
def zeroCheck {n : ℕ} (q : Fin n) : TwoLocalGate n where
  op := LinearMap.id
  support := {q}
  support_card_le_two := by simp
  actsOn := actsOn_id {q}
  isUnitaryOp := IsUnitaryOp.id
  checkZero := some q
  checkZero_spec := fun _ h ↦ ⟨Finset.mem_singleton.mpr (Option.some.inj h).symm, rfl⟩

/-- Operator of `TwoLocalGate.zeroCheck`. -/
@[simp] theorem zeroCheck_op {n : ℕ} (q : Fin n) : (zeroCheck q).op = LinearMap.id := by
  unfold zeroCheck; rfl

/-- Support of `TwoLocalGate.zeroCheck`. -/
@[simp] theorem zeroCheck_support {n : ℕ} (q : Fin n) : (zeroCheck q).support = {q} := by
  unfold zeroCheck; rfl

/-- Check-zero field of `TwoLocalGate.zeroCheck`. -/
@[simp] theorem zeroCheck_checkZero {n : ℕ} (q : Fin n) : (zeroCheck q).checkZero = some q := by
  unfold zeroCheck; rfl

end TwoLocalGate

/-- A sequence of `TwoLocalGate`s on `numQubits` data qubits. -/
@[ext]
structure TwoLocalCircuit where
  /-- Number of data qubits. -/
  numQubits : ℕ
  /-- Ordered list of 2-local gate steps. -/
  gates : List (TwoLocalGate numQubits)

namespace TwoLocalCircuit

/-- Operator of step `t : Fin C.gates.length`. -/
@[expose] def gateOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    Qubits C.numQubits →ₗ[ℂ] Qubits C.numQubits :=
  (C.gates.get t).op

/-- Unitarity of `C.gateOp t`. -/
theorem isUnitaryOp_gateOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    IsUnitaryOp (C.gateOp t) :=
  (C.gates.get t).isUnitaryOp

/-- Support locality of `C.gateOp t`. -/
theorem actsOn_gateOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    ActsOn (C.gates.get t).support (C.gateOp t) :=
  (C.gates.get t).actsOn

/-- Number of gate steps in `C` whose `support` contains qubit `q`. -/
@[expose] def qubitDegree (C : TwoLocalCircuit) (q : Fin C.numQubits) : ℕ :=
  (C.gates.filter fun g ↦ decide (q ∈ g.support)).length

/-- Filter-length formula for `C.qubitDegree q`. -/
theorem qubitDegree_eq (C : TwoLocalCircuit) (q : Fin C.numQubits) :
    C.qubitDegree q = (C.gates.filter fun g ↦ decide (q ∈ g.support)).length := rfl

/-- Bounded per-qubit gate degree `∀ q, C.qubitDegree q ≤ d`. -/
def HasBoundedDegree (d : ℕ) (C : TwoLocalCircuit) : Prop :=
  ∀ q : Fin C.numQubits, C.qubitDegree q ≤ d

/-- Characterization of `HasBoundedDegree`. -/
theorem hasBoundedDegree_iff (d : ℕ) (C : TwoLocalCircuit) :
    C.HasBoundedDegree d ↔ ∀ q : Fin C.numQubits, C.qubitDegree q ≤ d :=
  Iff.rfl

/-- Composed circuit operator `U_{m-1} ∘ₗ ⋯ ∘ₗ U_0`. -/
noncomputable def evalOp (C : TwoLocalCircuit) : Qubits C.numQubits →ₗ[ℂ] Qubits C.numQubits :=
  compSeq C.gateOp

/-- Unitarity of `C.evalOp`. -/
theorem isUnitaryOp_evalOp (C : TwoLocalCircuit) : IsUnitaryOp C.evalOp := by
  intro ψ φ
  have hnorm : ∀ t, IsUnitaryOp (C.gateOp t) := fun t ↦ (C.gates.get t).isUnitaryOp
  suffices h : ∀ i : Fin (C.gates.length + 1),
      ⟪applySeq C.gateOp ψ i, applySeq C.gateOp φ i⟫_ℂ = ⟪ψ, φ⟫_ℂ by
    simpa [evalOp] using h (Fin.last C.gates.length)
  intro i
  refine Fin.induction ?_ ?_ i
  · simp
  · intro j ih
    rw [applySeq_succ, applySeq_succ, hnorm j, ih]

/-- Acceptance probability `‖acceptProj (C.evalOp ψ)‖ ^ 2` of `C` on state `ψ`. -/
noncomputable def acceptProbState (C : TwoLocalCircuit) (hn : 0 < C.numQubits)
    (ψ : Qubits C.numQubits) : ℝ :=
  ‖acceptProj C.numQubits hn (C.evalOp ψ)‖ ^ 2

/-- Norm-squared formula for `C.acceptProbState hn ψ`. -/
theorem acceptProbState_eq_norm_sq (C : TwoLocalCircuit) (hn : 0 < C.numQubits)
    (ψ : Qubits C.numQubits) :
    C.acceptProbState hn ψ = ‖acceptProj C.numQubits hn (C.evalOp ψ)‖ ^ 2 := by
  unfold acceptProbState
  rfl

end TwoLocalCircuit

end TwoLocalCircuit

section KitaevHamiltonian

/-- Two-qubit penalty projector `|01⟩⟨01|_{c, c+1}` on adjacent clock qubits `c` and `c + 1`. -/
def badClockProj (m c : ℕ) (hc : c + 1 < m) : Qubits m →ₗ[ℂ] Qubits m :=
  diagBasisOp fun b ↦ if !b ⟨c, Nat.lt_of_succ_lt hc⟩ && b ⟨c + 1, hc⟩ then 1 else 0

/-- Action of `badClockProj m c hc` on a computational basis ket `|b⟩`. -/
theorem badClockProj_ket (m c : ℕ) (hc : c + 1 < m) (b : Fin m → Bool) :
    badClockProj m c hc (ket b) =
      if b ⟨c, Nat.lt_of_succ_lt hc⟩ = false ∧ b ⟨c + 1, hc⟩ = true then ket b else 0 := by
  rw [badClockProj, diagBasisOp_ket]
  cases b ⟨c, Nat.lt_of_succ_lt hc⟩ <;> cases b ⟨c + 1, hc⟩ <;> simp

/-- Every valid unary clock ket is annihilated by `badClockProj`. -/
theorem badClockProj_unaryClock (m c : ℕ) (hc : c + 1 < m) (t : Fin (m + 1)) :
    badClockProj m c hc (ket (unaryClock m t)) = 0 := by
  rw [badClockProj_ket]
  split_ifs with h
  · exact absurd (h.2 ▸ isUnaryClock_unaryClock m t c hc h.1) (by decide)
  · rfl

private lemma badClockProj_comp_self (m c : ℕ) (hc : c + 1 < m) :
    badClockProj m c hc ∘ₗ badClockProj m c hc = badClockProj m c hc := by
  rw [badClockProj, diagBasisOp_comp]; congr 1; ext b; simp only [Pi.mul_apply]
  split_ifs <;> ring

private lemma actsOn_badClockProj (m c : ℕ) (hc : c + 1 < m) :
    ActsOn {⟨c, Nat.lt_of_succ_lt hc⟩, ⟨c + 1, hc⟩} (badClockProj m c hc) := by
  let emb := twoWireEmb ⟨c, Nat.lt_of_succ_lt hc⟩ ⟨c + 1, hc⟩ (by simp [Fin.ext_iff])
  refine ⟨2, emb, diagBasisOp fun y : Fin 2 → Bool ↦ if !y 0 && y 1 then 1 else 0, ?_, ?_⟩
  · intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    fin_cases j
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · rw [liftLocalOp_diagBasisOp]
    rfl

/-- Boolean active-window mask on clock register `b` for transition `t ↔ t + 1`. -/
@[expose] def clockMaskBool (m : ℕ) (t : Fin m) (b : Fin m → Bool) : Bool :=
  (if ht0 : 0 < t.val then b ⟨t.val - 1, by omega⟩ else true) &&
  (if ht1 : t.val + 1 < m then !b ⟨t.val + 1, ht1⟩ else true)

/-- Explicit evaluation formula for `clockMaskBool`. -/
theorem clockMaskBool_apply (m : ℕ) (t : Fin m) (b : Fin m → Bool) :
    clockMaskBool m t b =
      ((if ht0 : 0 < t.val then b ⟨t.val - 1, by omega⟩ else true) &&
        (if ht1 : t.val + 1 < m then !b ⟨t.val + 1, ht1⟩ else true)) := rfl

/-- Clock-qubit support `{t - 1, t, t + 1} ∩ Fin m` of transition step `t : Fin m`. -/
@[expose] def clockSupport (m : ℕ) (t : Fin m) : Finset (Fin m) :=
  insert t ((if ht0 : 0 < t.val then {⟨t.val - 1, by omega⟩} else ∅) ∪
            (if ht1 : t.val + 1 < m then {⟨t.val + 1, ht1⟩} else ∅))

/-- Membership characterization for `clockSupport m t`. -/
theorem mem_clockSupport_iff (m : ℕ) (t c : Fin m) :
    c ∈ clockSupport m t ↔ c.val = t.val ∨ c.val + 1 = t.val ∨ t.val + 1 = c.val := by
  simp only [clockSupport, Finset.mem_insert, Finset.mem_union]
  refine ⟨?_, ?_⟩
  · rintro (rfl | h | h)
    · exact Or.inl rfl
    · split_ifs at h with ht0
      · have := congrArg Fin.val (Finset.mem_singleton.mp h); have := t.isLt; dsimp at *; omega
      · simp at h
    · split_ifs at h with ht1
      · have := congrArg Fin.val (Finset.mem_singleton.mp h); have := c.isLt; dsimp at *; omega
      · simp at h
  · rintro (h | h | h)
    · exact Or.inl (Fin.ext h)
    · right; left; have ht0 : 0 < t.val := by omega
      simp only [ht0, ↓reduceDIte, Finset.mem_singleton]; exact Fin.ext (by dsimp; omega)
    · right; right; have ht1 : t.val + 1 < m := by have := c.isLt; omega
      simp only [ht1, ↓reduceDIte, Finset.mem_singleton]; exact Fin.ext (by dsimp; omega)

private lemma clockSupport_comm (m : ℕ) (t c : Fin m) :
    c ∈ clockSupport m t ↔ t ∈ clockSupport m c := by
  rw [mem_clockSupport_iff, mem_clockSupport_iff]
  omega

private lemma clockSupport_card_le_three (m : ℕ) (t : Fin m) : (clockSupport m t).card ≤ 3 := by
  refine (Finset.card_insert_le _ _).trans ?_
  have h1 : (if ht0 : 0 < t.val then
      ({⟨t.val - 1, by omega⟩} : Finset (Fin m)) else ∅).card ≤ 1 := by split_ifs <;> simp
  have h2 : (if ht1 : t.val + 1 < m then
      ({⟨t.val + 1, ht1⟩} : Finset (Fin m)) else ∅).card ≤ 1 := by split_ifs <;> simp
  exact Nat.succ_le_succ ((Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2))

private lemma clockSupport_card_le_two_of_last {m : ℕ} {c : Fin m} (hc : ¬ c.val + 1 < m) :
    (clockSupport m c).card ≤ 2 := by
  have hdisj : (if ht1 : c.val + 1 < m then ({⟨c.val + 1, ht1⟩} : Finset (Fin m)) else ∅) = ∅ := by
    simp [hc]
  refine (Finset.card_insert_le _ _).trans ?_
  rw [hdisj, Finset.union_empty]
  split_ifs <;> simp

private lemma clockMaskBool_eq_of_eq_on_support {m : ℕ} {t : Fin m} {b₁ b₂ : Fin m → Bool}
    (h : ∀ c ∈ clockSupport m t, b₁ c = b₂ c) : clockMaskBool m t b₁ = clockMaskBool m t b₂ := by
  simp only [clockMaskBool]
  congr 1
  · split_ifs with ht0
    · exact h ⟨t.val - 1, by have := t.isLt; omega⟩
        ((mem_clockSupport_iff m t _).mpr (.inr (.inl (by dsimp; omega))))
    · rfl
  · split_ifs with ht1
    · congr 1
      exact h ⟨t.val + 1, ht1⟩ ((mem_clockSupport_iff m t _).mpr (.inr (.inr rfl)))
    · rfl

/-- Invariance of `clockMaskBool m t` under flipping bit `t`. -/
theorem clockMaskBool_bitFlip (m : ℕ) (t : Fin m) (b : Fin m → Bool) :
    clockMaskBool m t (bitFlip t b) = clockMaskBool m t b := by
  simp only [clockMaskBool]
  congr 1
  · split_ifs with ht0
    · exact bitFlip_ne b (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    · rfl
  · split_ifs with ht1
    · congr 1
      exact bitFlip_ne b (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    · rfl

/-- On unary clock kets, `clockMaskBool m t (unaryClock m s)` holds iff `s ∈ {t, t + 1}`. -/
theorem clockMaskBool_unaryClock_iff (m : ℕ) (t : Fin m) (s : Fin (m + 1)) :
    clockMaskBool m t (unaryClock m s) = true ↔ s = t.castSucc ∨ s = t.succ := by
  simp only [clockMaskBool, Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    have hlow : t.val ≤ s.val := by
      by_cases ht0 : 0 < t.val
      · simp only [ht0, ↓reduceDIte, unaryClock_apply, decide_eq_true_eq] at h1
        omega
      · omega
    have hhigh : s.val ≤ t.val + 1 := by
      by_cases ht1 : t.val + 1 < m
      · simp only [ht1, ↓reduceDIte, Bool.not_eq_true', unaryClock_apply,
          decide_eq_false_iff_not, not_lt] at h2
        omega
      · have _hs := s.isLt
        omega
    rcases Nat.eq_or_lt_of_le hlow with heq | hgt
    · left
      exact Fin.ext heq.symm
    · right
      have hsucc : t.succ.val = t.val + 1 := Fin.val_succ t
      exact Fin.ext (by omega)
  · rintro (rfl | rfl) <;> constructor <;> split_ifs with h <;>
      simp only [unaryClock_apply, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not, not_lt, Fin.val_castSucc, Fin.val_succ] <;> omega

/-- Diagonal clock-window projector onto `{b | clockMaskBool m t b ∧ b t = want}`. -/
def clockDiagMask (m : ℕ) (t : Fin m) (want : Bool) : Qubits m →ₗ[ℂ] Qubits m :=
  diagBasisOp fun b ↦ if clockMaskBool m t b && (b t == want) then 1 else 0

/-- Transition operator on the clock register flipping bit `t` from `fromBit` to `!fromBit`. -/
def clockFlipMask (m : ℕ) (t : Fin m) (fromBit : Bool) : Qubits m →ₗ[ℂ] Qubits m where
  toFun ψ := WithLp.toLp 2 fun b ↦
    if clockMaskBool m t b && (b t == !fromBit) then ψ.ofLp (bitFlip t b) else 0
  map_add' _ _ := by ext; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Action of `clockDiagMask m t want` on a computational basis ket `|b⟩`. -/
theorem clockDiagMask_ket (m : ℕ) (t : Fin m) (want : Bool) (b : Fin m → Bool) :
    clockDiagMask m t want (ket b) =
      if clockMaskBool m t b && (b t == want) then ket b else 0 := by
  rw [clockDiagMask, diagBasisOp_ket]
  split_ifs <;> simp

private lemma clockDiagMask_comp_self (m : ℕ) (t : Fin m) (want : Bool) :
    clockDiagMask m t want ∘ₗ clockDiagMask m t want = clockDiagMask m t want := by
  rw [clockDiagMask, diagBasisOp_comp]; congr 1; ext b; simp only [Pi.mul_apply]
  split_ifs <;> ring

private lemma clockFlipMask_ket (m : ℕ) (t : Fin m) (fromBit : Bool) (b : Fin m → Bool) :
    clockFlipMask m t fromBit (ket b) =
      if clockMaskBool m t b && (b t == fromBit) then ket (bitFlip t b) else 0 := by
  ext c
  change (if clockMaskBool m t c && (c t == !fromBit) then (ket b).ofLp (bitFlip t c) else 0) = _
  by_cases hcb : c = bitFlip t b
  · subst hcb
    rw [bitFlip_bitFlip, bitFlip_same, clockMaskBool_bitFlip]
    cases b t <;> cases fromBit <;> cases clockMaskBool m t b <;> simp
  · have hne : bitFlip t c ≠ b := fun h ↦ hcb (by rw [← h, bitFlip_bitFlip])
    simp only [ket_apply, hne, ↓reduceIte]
    split_ifs <;> simp [hcb]

private lemma clockFlipMask_adjoint (m : ℕ) (t : Fin m) (fromBit : Bool) :
    (clockFlipMask m t fromBit).adjoint = clockFlipMask m t (!fromBit) := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro φ ψ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Fintype.sum_bijective (bitFlip t) (Function.Involutive.bijective (bitFlip_bitFlip t)) _ _
    fun b ↦ ?_
  simp only [clockFlipMask, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  rw [clockMaskBool_bitFlip, bitFlip_same, bitFlip_bitFlip, Bool.not_not]
  cases b t <;> cases fromBit <;> cases clockMaskBool m t b <;> simp

private lemma actsOn_clockDiagMask (m : ℕ) (t : Fin m) (want : Bool) :
    ActsOn (clockSupport m t) (clockDiagMask m t want) := by
  refine actsOn_of_matrix (clockSupport m t) (clockDiagMask m t want) fun x z ↦ ?_
  have ht_mem : t ∈ clockSupport m t := (mem_clockSupport_iff m t t).mpr (.inl rfl)
  have hm : clockMaskBool m t (extSupportBits (clockSupport m t) z) = clockMaskBool m t z :=
    clockMaskBool_eq_of_eq_on_support fun c hc ↦ extSupportBits_mem _ z hc
  have ht : extSupportBits (clockSupport m t) z t = z t := extSupportBits_mem _ z ht_mem
  rw [clockDiagMask_ket, clockDiagMask_ket, hm, ht]
  by_cases hz : (clockMaskBool m t z && (z t == want)) = true
  · simp only [hz, ↓reduceIte, inner_ket_ket]
    by_cases hxz : ∀ r ∉ clockSupport m t, x r = z r
    · have heq : extSupportBits (clockSupport m t) x = extSupportBits (clockSupport m t) z ↔
          x = z :=
        ⟨fun h ↦ funext fun r ↦ by
          by_cases hr : r ∈ clockSupport m t
          · rw [← extSupportBits_mem _ x hr, ← extSupportBits_mem _ z hr, h]
          · exact hxz r hr, fun h ↦ by subst h; rfl⟩
      simp only [eq_true hxz, ↓reduceIte, heq]
    · have hne : x ≠ z := fun h ↦ hxz fun r _ ↦ congrFun h r
      simp only [hxz, ↓reduceIte, hne]
  · simp [hz]

private lemma actsOn_clockFlipMask (m : ℕ) (t : Fin m) (fromBit : Bool) :
    ActsOn (clockSupport m t) (clockFlipMask m t fromBit) := by
  refine actsOn_of_matrix (clockSupport m t) (clockFlipMask m t fromBit) fun x z ↦ ?_
  have ht_mem : t ∈ clockSupport m t := (mem_clockSupport_iff m t t).mpr (.inl rfl)
  have hm : clockMaskBool m t (extSupportBits (clockSupport m t) z) = clockMaskBool m t z :=
    clockMaskBool_eq_of_eq_on_support fun c hc ↦ extSupportBits_mem _ z hc
  have ht : extSupportBits (clockSupport m t) z t = z t := extSupportBits_mem _ z ht_mem
  rw [clockFlipMask_ket, clockFlipMask_ket, hm, ht]
  by_cases hz : (clockMaskBool m t z && (z t == fromBit)) = true
  · simp only [hz, ↓reduceIte, inner_ket_ket]
    by_cases hxz : ∀ r ∉ clockSupport m t, x r = z r
    · have heq : extSupportBits (clockSupport m t) x =
          bitFlip t (extSupportBits (clockSupport m t) z) ↔ x = bitFlip t z :=
        ⟨fun h ↦ funext fun r ↦ by
          by_cases hr : r ∈ clockSupport m t
          · by_cases hrt : r = t
            · subst hrt
              have := congrFun h r
              rw [bitFlip_same, extSupportBits_mem _ x hr, extSupportBits_mem _ z hr] at this
              rw [this, bitFlip_same]
            · have := congrFun h r
              rw [bitFlip_ne _ hrt, extSupportBits_mem _ x hr, extSupportBits_mem _ z hr] at this
              rw [this, bitFlip_ne _ hrt]
          · rw [bitFlip_ne _ (fun hrt ↦ by rw [hrt] at hr; exact hr ht_mem)]
            exact hxz r hr,
        fun h ↦ funext fun r ↦ by
          by_cases hr : r ∈ clockSupport m t
          · rw [extSupportBits_mem _ x hr, h]
            by_cases hrt : r = t
            · subst hrt
              rw [bitFlip_same, bitFlip_same, extSupportBits_mem _ z hr]
            · rw [bitFlip_ne _ hrt, bitFlip_ne _ hrt, extSupportBits_mem _ z hr]
          · have hrt : r ≠ t := fun h0 ↦ hr (h0.symm ▸ ht_mem)
            rw [extSupportBits_notMem _ x hr, bitFlip_ne _ hrt, extSupportBits_notMem _ z hr]⟩
      simp only [eq_true hxz, ↓reduceIte, heq]
    · have hne : x ≠ bitFlip t z := fun h ↦ hxz fun r hr ↦ by
        have hrt : r ≠ t := fun h0 ↦ hr (h0.symm ▸ ht_mem)
        rw [h, bitFlip_ne _ hrt]
      simp only [hxz, ↓reduceIte, hne]
  · simp [hz]

/-- Kitaev propagation operator `H_{prop, t}` for step `t : Fin C.gates.length`. -/
noncomputable def propTermOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    Qubits (C.numQubits + C.gates.length) →ₗ[ℂ]
      Qubits (C.numQubits + C.gates.length) :=
  let m := C.gates.length
  let U := C.gateOp t
  ((1 / 2 : ℝ) : ℂ) •
    (tensorOp LinearMap.id (clockDiagMask m t false) +
     tensorOp LinearMap.id (clockDiagMask m t true) -
     tensorOp U (clockFlipMask m t false) -
     tensorOp U.adjoint (clockFlipMask m t true))

/-- Action of `propTermOp C t` on a product state `ψ ⊗ |b⟩`. -/
theorem propTermOp_tensorState_ket (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (ψ : Qubits C.numQubits) (b : Fin C.gates.length → Bool) :
    propTermOp C t (tensorState ψ (ket b)) =
      if clockMaskBool C.gates.length t b then
        ((1 / 2 : ℝ) : ℂ) • (tensorState ψ (ket b) -
          tensorState (if b t then (C.gateOp t).adjoint ψ else C.gateOp t ψ) (ket (bitFlip t b)))
      else 0 := by
  rw [propTermOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.add_apply, tensorOp_tensorState, tensorOp_tensorState, tensorOp_tensorState,
    tensorOp_tensorState, LinearMap.id_apply, clockDiagMask_ket, clockDiagMask_ket,
    clockFlipMask_ket, clockFlipMask_ket]
  by_cases hm : clockMaskBool C.gates.length t b
  · cases b t <;> simp [hm, tensorState_zero_right]
  · simp [hm, tensorState_zero_right]

/-- Qubit support of step `t : Fin C.gates.length`, containing at most `5` qubits. -/
@[expose] def propSupport (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    Finset (Fin (C.numQubits + C.gates.length)) :=
  (C.gates.get t).support.map (Fin.castAddEmb C.gates.length) ∪
    (clockSupport C.gates.length t).map (Fin.natAddEmb C.numQubits)

private lemma propSupport_card_le_five (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    (propSupport C t).card ≤ 5 := by
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_map, Finset.card_map]
  exact Nat.add_le_add (C.gates.get t).support_card_le_two
    (clockSupport_card_le_three C.gates.length t)

/-- Data-wire membership in `propSupport C t`. -/
theorem mem_propSupport_castAdd (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (q : Fin C.numQubits) :
    Fin.castAdd C.gates.length q ∈ propSupport C t ↔ q ∈ (C.gates.get t).support := by
  simp only [propSupport, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  refine ⟨?_, fun hq ↦ Or.inl ⟨q, hq, rfl⟩⟩
  rintro (⟨q', hq', hv⟩ | ⟨_, _, hv⟩)
  · exact (Fin.ext hv) ▸ hq'
  · omega

/-- Clock-wire membership in `propSupport C t`. -/
theorem mem_propSupport_natAdd (C : TwoLocalCircuit) (t c : Fin C.gates.length) :
    Fin.natAdd C.numQubits c ∈ propSupport C t ↔ c ∈ clockSupport C.gates.length t := by
  simp only [propSupport, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  refine ⟨?_, fun hc ↦ Or.inr ⟨c, hc, rfl⟩⟩
  rintro (⟨_, _, hv⟩ | ⟨c', hc', hv⟩)
  · omega
  · exact (Fin.ext (by omega) : c = c') ▸ hc'

private lemma actsOn_propTermOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    ActsOn (propSupport C t) (propTermOp C t) := by
  let m := C.gates.length
  let n := C.numQubits
  let S_d := (C.gates.get t).support
  let S_c := clockSupport m t
  have hsub_c : S_c.image (Fin.natAddEmb n) ⊆ propSupport C t := by
    rw [← Finset.map_eq_image]
    exact Finset.subset_union_right
  have hsub_dc : S_d.image (Fin.castAddEmb m) ∪ S_c.image (Fin.natAddEmb n) ⊆ propSupport C t := by
    rw [← Finset.map_eq_image, ← Finset.map_eq_image]
    exact Finset.Subset.rfl
  have hU : ActsOn S_d (C.gateOp t) := (C.gates.get t).actsOn
  exact actsOn_smul _ (actsOn_sub (actsOn_sub (actsOn_add
    (actsOn_mono (by simpa using hsub_c)
      (actsOn_tensorOp (actsOn_id ∅) (actsOn_clockDiagMask m t false)))
    (actsOn_mono (by simpa using hsub_c)
      (actsOn_tensorOp (actsOn_id ∅) (actsOn_clockDiagMask m t true))))
    (actsOn_mono hsub_dc (actsOn_tensorOp hU (actsOn_clockFlipMask m t false))))
    (actsOn_mono hsub_dc (actsOn_tensorOp (actsOn_adjoint hU) (actsOn_clockFlipMask m t true))))

/-- Symmetry of `propTermOp C t`. -/
theorem propTermOp_isSymmetric (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    (propTermOp C t).IsSymmetric := by
  refine isSymmetric_of_adjoint_eq_self ?_
  have hd : ∀ w, (clockDiagMask C.gates.length t w).adjoint = clockDiagMask C.gates.length t w :=
    fun w ↦ by rw [clockDiagMask]; exact adjoint_eq_self_of_isSymmetric (isSymmetric_diagBasisOp _)
  rw [propTermOp, map_smulₛₗ, Complex.conj_ofReal, map_sub, map_sub, map_add, tensorOp_adjoint,
    tensorOp_adjoint, tensorOp_adjoint, tensorOp_adjoint, LinearMap.adjoint_id,
    LinearMap.adjoint_adjoint, hd, hd, clockFlipMask_adjoint, clockFlipMask_adjoint,
    Bool.not_false, Bool.not_true]
  abel_nf

/-- Idempotence of `propTermOp C t`. -/
theorem propTermOp_comp_self (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    propTermOp C t ∘ₗ propTermOp C t = propTermOp C t := by
  refine linearMap_ext_tensorKet fun x b ↦ ?_
  have hU : IsUnitaryOp (C.gateOp t) := (C.gates.get t).isUnitaryOp
  have hhalf : ((1 / 2 : ℝ) : ℂ) ^ 2 * 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [LinearMap.comp_apply, propTermOp_tensorState_ket]
  by_cases hm : clockMaskBool C.gates.length t b
  · simp only [hm, ↓reduceIte, map_smul, map_sub, propTermOp_tensorState_ket,
      clockMaskBool_bitFlip, bitFlip_same, bitFlip_bitFlip]
    cases b t <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
    · have hinv : (C.gateOp t).adjoint (C.gateOp t (ket x)) = ket x := by
        rw [← LinearMap.comp_apply, hU.adjoint_comp_self, LinearMap.id_apply]
      rw [hinv]
      ext z
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * _ - ((1 / 2 : ℝ) : ℂ) * _)
          = ((1 / 2 : ℝ) : ℂ) ^ 2 * 2 * (tensorState (ket x) (ket b)).ofLp z -
              ((1 / 2 : ℝ) : ℂ) ^ 2 * 2 *
                (tensorState (C.gateOp t (ket x)) (ket (bitFlip t b))).ofLp z := by ring
        _ = _ := by rw [hhalf]; ring
    · have hinv : C.gateOp t ((C.gateOp t).adjoint (ket x)) = ket x := by
        rw [← LinearMap.comp_apply, hU.self_comp_adjoint, LinearMap.id_apply]
      rw [hinv]
      ext z
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      calc ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * _ - ((1 / 2 : ℝ) : ℂ) * _)
          = ((1 / 2 : ℝ) : ℂ) ^ 2 * 2 * (tensorState (ket x) (ket b)).ofLp z -
              ((1 / 2 : ℝ) : ℂ) ^ 2 * 2 *
                (tensorState ((C.gateOp t).adjoint (ket x)) (ket (bitFlip t b))).ofLp z := by ring
        _ = _ := by rw [hhalf]; ring
  · simp [hm]

private lemma propTermOp_comp_badClockProj (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (ht : t.val + 1 < C.gates.length) :
    propTermOp C t ∘ₗ tensorOp LinearMap.id (badClockProj C.gates.length t.val ht) = 0 := by
  refine linearMap_ext_tensorKet fun x b ↦ ?_
  rw [LinearMap.comp_apply, tensorOp_tensorState, LinearMap.id_apply, badClockProj_ket,
    LinearMap.zero_apply]
  split_ifs with hb
  · rw [propTermOp_tensorState_ket]
    simp [show clockMaskBool C.gates.length t b = false by simp [clockMaskBool, ht, hb.2]]
  · rw [tensorState_zero_right, map_zero]

private lemma badClockProj_comp_propTermOp (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (ht : t.val + 1 < C.gates.length) :
    tensorOp LinearMap.id (badClockProj C.gates.length t.val ht) ∘ₗ propTermOp C t = 0 := by
  have hadj := congrArg LinearMap.adjoint (propTermOp_comp_badClockProj C t ht)
  have hbad_adj : (badClockProj C.gates.length t.val ht).adjoint =
      badClockProj C.gates.length t.val ht := by
    rw [badClockProj]
    exact adjoint_eq_self_of_isSymmetric (isSymmetric_diagBasisOp _)
  rw [LinearMap.adjoint_comp, tensorOp_adjoint, LinearMap.adjoint_id, hbad_adj,
    adjoint_eq_self_of_isSymmetric (propTermOp_isSymmetric C t), map_zero] at hadj
  exact hadj

/-- Propagation term merged with its adjacent `|01⟩⟨01|_{t, t+1}` clock-penalty projector. -/
@[expose] noncomputable def mergedPropOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    Qubits (C.numQubits + C.gates.length) →ₗ[ℂ]
      Qubits (C.numQubits + C.gates.length) :=
  propTermOp C t +
    if ht : t.val + 1 < C.gates.length then
      tensorOp LinearMap.id (badClockProj C.gates.length t.val ht)
    else 0

/-- Expansion of `mergedPropOp C t` into propagation and adjacent clock-penalty terms. -/
theorem mergedPropOp_eq (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    mergedPropOp C t = propTermOp C t +
      (if ht : t.val + 1 < C.gates.length then
        tensorOp LinearMap.id (badClockProj C.gates.length t.val ht) else 0) := rfl

private lemma actsOn_mergedPropOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    ActsOn (propSupport C t) (mergedPropOp C t) := by
  refine actsOn_add (actsOn_propTermOp C t) ?_
  split_ifs with ht
  · refine actsOn_mono ?_ (actsOn_tensorOp (actsOn_id ∅) (actsOn_badClockProj _ t.val ht))
    rw [Finset.image_empty, Finset.empty_union]
    intro r hr
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr
    rw [Fin.natAddEmb_apply, mem_propSupport_natAdd, mem_clockSupport_iff]
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Or.inl rfl
    · rw [Finset.mem_singleton.mp hc']
      exact Or.inr (Or.inr rfl)
  · exact actsOn_zero _

private lemma mergedPropOp_isPositive_and_opNorm_le_one (C : TwoLocalCircuit)
    (t : Fin C.gates.length) :
    (mergedPropOp C t).IsPositive ∧ opNorm (mergedPropOp C t) ≤ 1 := by
  refine opNorm_le_one_of_isSymmetric_idem ?_ ?_
  · rw [mergedPropOp]
    refine (propTermOp_isSymmetric C t).add ?_
    split_ifs
    · exact tensorOp_isSymmetric LinearMap.IsSymmetric.id (isSymmetric_diagBasisOp _)
    · exact fun _ _ ↦ by simp
  · rw [mergedPropOp]
    split_ifs with ht
    · simp only [LinearMap.add_comp, LinearMap.comp_add, propTermOp_comp_self,
        propTermOp_comp_badClockProj, badClockProj_comp_propTermOp,
        ← tensorOp_comp, LinearMap.id_comp, badClockProj_comp_self, add_zero, zero_add]
    · simp [propTermOp_comp_self]

/-- Input-check operator `|1⟩⟨1|_q ⊗ clockDiagMask m t false` for `checkZero` at step `t`. -/
@[expose] noncomputable def inputCheckOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    Qubits (C.numQubits + C.gates.length) →ₗ[ℂ]
      Qubits (C.numQubits + C.gates.length) :=
  match (C.gates.get t).checkZero with
  | none => 0
  | some q => tensorOp (oneBitProj q) (clockDiagMask C.gates.length t false)

/-- When `(C.gates.get t).checkZero = none`, `inputCheckOp C t` vanishes. -/
theorem inputCheckOp_of_none {C : TwoLocalCircuit} {t : Fin C.gates.length}
    (h : (C.gates.get t).checkZero = none) : inputCheckOp C t = 0 := by
  unfold inputCheckOp
  rw [h]

/-- When `(C.gates.get t).checkZero = some q`, `inputCheckOp C t` projects onto `|1⟩_q` at step `t`.
-/
theorem inputCheckOp_of_some {C : TwoLocalCircuit} {t : Fin C.gates.length} {q : Fin C.numQubits}
    (h : (C.gates.get t).checkZero = some q) :
    inputCheckOp C t = tensorOp (oneBitProj q) (clockDiagMask C.gates.length t false) := by
  unfold inputCheckOp
  rw [h]

private lemma actsOn_inputCheckOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    ActsOn (propSupport C t) (inputCheckOp C t) := by
  unfold inputCheckOp
  cases hcz : (C.gates.get t).checkZero with
  | none => exact actsOn_zero _
  | some q =>
    have hq : q ∈ (C.gates.get t).support :=
      ((C.gates.get t).checkZero_spec q (Option.mem_def.mpr hcz)).1
    refine actsOn_mono ?_
      (actsOn_tensorOp (actsOn_oneBitProj q) (actsOn_clockDiagMask C.gates.length t false))
    intro r hr
    rcases Finset.mem_union.mp hr with hr₁ | hr₂
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hr₁
      rw [Finset.mem_singleton.mp hq', Fin.castAddEmb_apply, mem_propSupport_castAdd]
      exact hq
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hr₂
      rw [Fin.natAddEmb_apply, mem_propSupport_natAdd]
      exact hc

/-- Positivity and operator-norm bound of `inputCheckOp C t`. -/
theorem inputCheckOp_isPositive_and_opNorm_le_one (C : TwoLocalCircuit)
    (t : Fin C.gates.length) :
    (inputCheckOp C t).IsPositive ∧ opNorm (inputCheckOp C t) ≤ 1 := by
  unfold inputCheckOp
  cases (C.gates.get t).checkZero with
  | none =>
    refine ⟨?_, by simp⟩
    rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
    exact ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  | some q =>
    refine opNorm_le_one_of_isSymmetric_idem
      (tensorOp_isSymmetric (isSymmetric_diagBasisOp _) (isSymmetric_diagBasisOp _)) ?_
    rw [← tensorOp_comp, oneBitProj_comp_self, clockDiagMask_comp_self]

/-- Step operator for `t : Fin C.gates.length`, averaging `mergedPropOp` with `inputCheckOp`
whenever `(C.gates.get t).checkZero` is active. -/
@[expose] noncomputable def mergedStepOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    Qubits (C.numQubits + C.gates.length) →ₗ[ℂ]
      Qubits (C.numQubits + C.gates.length) :=
  ((1 / 2 : ℝ) : ℂ) • (mergedPropOp C t + inputCheckOp C t)

/-- Expansion of `mergedStepOp C t` as the average of `mergedPropOp` and `inputCheckOp`. -/
theorem mergedStepOp_eq (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    mergedStepOp C t = ((1 / 2 : ℝ) : ℂ) • (mergedPropOp C t + inputCheckOp C t) := rfl

private lemma mergedStepOp_isPositive_and_opNorm_le_one (C : TwoLocalCircuit)
    (t : Fin C.gates.length) :
    (mergedStepOp C t).IsPositive ∧ opNorm (mergedStepOp C t) ≤ 1 := by
  have hp := mergedPropOp_isPositive_and_opNorm_le_one C t
  have hi := inputCheckOp_isPositive_and_opNorm_le_one C t
  refine ⟨?_, ?_⟩
  · rw [isPositive_iff_isSymmetric_and_expectationValue_nonneg]
    refine ⟨(hp.1.isSymmetric.add hi.1.isSymmetric).smul (Complex.conj_ofReal _), fun ψ ↦ ?_⟩
    rw [mergedStepOp, expectationValue_real_smul, expectationValue_add]
    exact mul_nonneg (by norm_num) (add_nonneg (expectationValue_nonneg_of_isPositive hp.1 ψ)
      (expectationValue_nonneg_of_isPositive hi.1 ψ))
  · rw [mergedStepOp, opNorm_smul, Complex.norm_real]
    have hhalf : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    linarith [opNorm_add_le (mergedPropOp C t) (inputCheckOp C t), hp.2, hi.2]

/-- Merged step `LocalTerm` for circuit step `t : Fin C.gates.length`. -/
noncomputable def mergedStepTerm (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    LocalTerm (C.numQubits + C.gates.length) where
  op := mergedStepOp C t
  support := propSupport C t
  actsOn := actsOn_smul _ (actsOn_add (actsOn_mergedPropOp C t) (actsOn_inputCheckOp C t))
  isPositive := (mergedStepOp_isPositive_and_opNorm_le_one C t).1
  opNorm_le_one := (mergedStepOp_isPositive_and_opNorm_le_one C t).2

/-- Operator field of `mergedStepTerm`. -/
@[simp] theorem mergedStepTerm_op (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    (mergedStepTerm C t).op = mergedStepOp C t := by unfold mergedStepTerm; rfl

/-- Support field of `mergedStepTerm`. -/
@[simp] theorem mergedStepTerm_support (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    (mergedStepTerm C t).support = propSupport C t := by unfold mergedStepTerm; rfl

/-- Rejection projector `I - Π₁` onto output qubit `0` being `false`. -/
def rejectProj (n : ℕ) (hn : 0 < n) : Qubits n →ₗ[ℂ] Qubits n :=
  LinearMap.id - acceptProj n hn

/-- Diagonal basis representation of `rejectProj n hn`. -/
theorem rejectProj_eq_diagBasisOp (n : ℕ) (hn : 0 < n) :
    rejectProj n hn = diagBasisOp fun x ↦ if x ⟨0, hn⟩ then 0 else 1 := by
  ext ψ x
  change (ψ - acceptProj n hn ψ).ofLp x = _
  rw [PiLp.sub_apply, acceptProj_apply, diagBasisOp_apply]
  cases x ⟨0, hn⟩ <;> simp

/-- Idempotence of `rejectProj n hn`. -/
theorem rejectProj_comp_self (n : ℕ) (hn : 0 < n) :
    rejectProj n hn ∘ₗ rejectProj n hn = rejectProj n hn := by
  rw [rejectProj_eq_diagBasisOp, diagBasisOp_comp]; congr 1; ext x; simp only [Pi.mul_apply]
  split_ifs <;> ring

/-- Symmetry of `rejectProj n hn`. -/
theorem isSymmetric_rejectProj (n : ℕ) (hn : 0 < n) : (rejectProj n hn).IsSymmetric :=
  LinearMap.IsSymmetric.id.sub (isSymmetric_acceptProj n hn)

/-- Pythagorean norm-squared identity `‖rejectProj φ‖ ^ 2 + ‖acceptProj φ‖ ^ 2 = ‖φ‖ ^ 2`. -/
theorem norm_sq_rejectProj_add_acceptProj {n : ℕ} (hn : 0 < n) (φ : Qubits n) :
    ‖rejectProj n hn φ‖ ^ 2 + ‖acceptProj n hn φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  have hsplit : rejectProj n hn φ + acceptProj n hn φ = φ := sub_add_cancel _ _
  have horth : ⟪rejectProj n hn φ, acceptProj n hn φ⟫_ℂ = 0 := by
    calc ⟪rejectProj n hn φ, acceptProj n hn φ⟫_ℂ
        = ⟪φ - acceptProj n hn φ, acceptProj n hn φ⟫_ℂ := rfl
      _ = ⟪φ, acceptProj n hn φ⟫_ℂ - ⟪acceptProj n hn φ, acceptProj n hn φ⟫_ℂ :=
          inner_sub_left _ _ _
      _ = ⟪φ, acceptProj n hn φ⟫_ℂ - ⟪φ, (acceptProj n hn ∘ₗ acceptProj n hn) φ⟫_ℂ := by
          rw [LinearMap.comp_apply, (isSymmetric_acceptProj n hn) φ _]
      _ = 0 := by rw [acceptProj_comp_self, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsplit] at hpyth
  simpa only [sq] using hpyth.symm

private lemma actsOn_rejectProj (n : ℕ) (hn : 0 < n) : ActsOn {⟨0, hn⟩} (rejectProj n hn) := by
  rw [rejectProj_eq_diagBasisOp]
  refine ⟨1, oneWireEmb ⟨0, hn⟩,
    diagBasisOp fun y : Fin 1 → Bool ↦ if y 0 then 0 else 1, ?_, ?_⟩
  · intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_singleton_self _
  · rw [liftLocalOp_diagBasisOp]
    rfl

/-- Final-step clock projector `|m⟩⟨m|` checking the last unary clock qubit `m - 1`. -/
@[expose] def outClockProj (m : ℕ) : Qubits m →ₗ[ℂ] Qubits m :=
  if hm : 0 < m then diagBasisOp fun b ↦ if b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 1 else 0
  else LinearMap.id

/-- Action of `outClockProj m` on an arbitrary basis ket `|b⟩`. -/
theorem outClockProj_ket (m : ℕ) (b : Fin m → Bool) :
    outClockProj m (ket b) =
      if hm : 0 < m then (if b ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then ket b else 0)
      else ket b := by
  rw [outClockProj]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte, diagBasisOp_ket]
    split_ifs <;> simp
  · simp [hm]

/-- Action of `outClockProj m` on unary clock kets `|u_m(t)⟩`. -/
theorem outClockProj_unaryClock (m : ℕ) (t : Fin (m + 1)) :
    outClockProj m (ket (unaryClock m t)) =
      if t = Fin.last m then ket (unaryClock m t) else 0 := by
  rw [outClockProj]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte, diagBasisOp_ket, unaryClock_apply]
    by_cases ht : t = Fin.last m
    · subst ht
      simp [hm]
    · have hnlt : ¬ m - 1 < t.val := fun h ↦ ht (Fin.ext (by have := t.isLt; dsimp; omega))
      simp [ht, hnlt]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst hm0
    have ht0 : t = Fin.last 0 := Fin.ext (by have := t.isLt; change t.val = 0; omega)
    rw [ht0]
    simp

/-- Output penalty operator `(I - Π₁) ⊗ |m⟩⟨m|` checking acceptance at the end of the circuit. -/
noncomputable def outTermOp (n : ℕ) (hn : 0 < n) (m : ℕ) :
    Qubits (n + m) →ₗ[ℂ] Qubits (n + m) :=
  tensorOp (rejectProj n hn) (outClockProj m)

/-- Action of `outTermOp n hn m` on a tensor product state `ψ ⊗ φ`. -/
theorem outTermOp_tensorState (n : ℕ) (hn : 0 < n) (m : ℕ) (ψ : Qubits n) (φ : Qubits m) :
    outTermOp n hn m (tensorState ψ φ) = tensorState (rejectProj n hn ψ) (outClockProj m φ) :=
  tensorOp_tensorState _ _ ψ φ

/-- Diagonal basis representation of `outTermOp n hn m`. -/
theorem outTermOp_eq_diagBasisOp (n : ℕ) (hn : 0 < n) (m : ℕ) :
    outTermOp n hn m = diagBasisOp fun z : Fin (n + m) → Bool ↦
      (if splitLeft z ⟨0, hn⟩ then 0 else 1) *
      (if hm : 0 < m then if splitRight z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ then 1 else 0
       else 1) := by
  refine linearMap_ext_ket fun z ↦ ?_
  conv_lhs => rw [← appendBits_splitLeft_splitRight z, ← tensorState_ket, outTermOp,
    tensorOp_tensorState, rejectProj_eq_diagBasisOp, diagBasisOp_ket, outClockProj]
  rw [diagBasisOp_ket]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte, diagBasisOp_ket]
    cases h0 : splitLeft z ⟨0, hn⟩ <;>
      cases h1 : splitRight z ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ <;>
      simp [tensorState_ket, tensorState_zero_left, tensorState_zero_right]
  · simp only [hm, ↓reduceDIte, LinearMap.id_apply]
    cases h0 : splitLeft z ⟨0, hn⟩ <;> simp [tensorState_ket, tensorState_zero_left]

/-- Qubit support of `outTermOp n hn m`, containing at most `2` qubits. -/
@[expose] def outSupport (n : ℕ) (hn : 0 < n) (m : ℕ) : Finset (Fin (n + m)) :=
  insert (Fin.castAdd m ⟨0, hn⟩)
    (if hm : 0 < m then {Fin.natAdd n ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩} else ∅)

/-- Membership characterization for `outSupport n hn m`. -/
theorem mem_outSupport_iff (n : ℕ) (hn : 0 < n) (m : ℕ) (q : Fin (n + m)) :
    q ∈ outSupport n hn m ↔
      q.val = 0 ∨ (0 < m ∧ q.val = n + (m - 1)) := by
  unfold outSupport
  by_cases hm : 0 < m <;> simp [hm, Fin.ext_iff]

private lemma actsOn_outTermOp (n : ℕ) (hn : 0 < n) (m : ℕ) :
    ActsOn (outSupport n hn m) (outTermOp n hn m) := by
  rw [outTermOp]
  have hclock : ActsOn
      (if hm : 0 < m then ({⟨m - 1, Nat.sub_lt hm zero_lt_one⟩} : Finset (Fin m)) else ∅)
      (outClockProj m) := by
    rw [outClockProj]
    split_ifs with hm
    · let c := (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m)
      refine ⟨1, oneWireEmb c, diagBasisOp fun y : Fin 1 → Bool ↦ if y 0 then 1 else 0, ?_, ?_⟩
      · intro r hr
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        exact Finset.mem_singleton_self c
      · rw [liftLocalOp_diagBasisOp]
        rfl
    · exact actsOn_id ∅
  refine actsOn_mono ?_ (actsOn_tensorOp (actsOn_rejectProj n hn) hclock)
  rw [Finset.image_singleton, Fin.castAddEmb_apply]
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte, Finset.image_singleton, Fin.natAddEmb_apply, outSupport]
    intro r hr
    rcases Finset.mem_union.mp hr with h | h <;> simp [Finset.mem_singleton.mp h]
  · simp only [hm, ↓reduceDIte, Finset.image_empty, Finset.union_empty, outSupport]
    intro r hr
    simp [Finset.mem_singleton.mp hr]

/-- Positivity and operator-norm bound of `outTermOp n hn m`. -/
theorem outTermOp_isPositive_and_opNorm_le_one (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (outTermOp n hn m).IsPositive ∧ opNorm (outTermOp n hn m) ≤ 1 := by
  refine opNorm_le_one_of_isSymmetric_idem ?_ ?_
  · refine tensorOp_isSymmetric (LinearMap.IsSymmetric.id.sub (isSymmetric_acceptProj n hn)) ?_
    rw [outClockProj]
    split_ifs
    · exact isSymmetric_diagBasisOp _
    · exact LinearMap.IsSymmetric.id
  · have hclk : outClockProj m ∘ₗ outClockProj m = outClockProj m := by
      rw [outClockProj]
      split_ifs
      · rw [diagBasisOp_comp]
        congr 1
        ext b
        simp only [Pi.mul_apply]
        split_ifs <;> ring
      · exact LinearMap.id_comp _
    rw [outTermOp, ← tensorOp_comp, rejectProj_comp_self, hclk]

/-- Output penalty `LocalTerm` for Kitaev's Hamiltonian. -/
noncomputable def outLocalTerm (n : ℕ) (hn : 0 < n) (m : ℕ) : LocalTerm (n + m) where
  op := outTermOp n hn m
  support := outSupport n hn m
  actsOn := actsOn_outTermOp n hn m
  isPositive := (outTermOp_isPositive_and_opNorm_le_one n hn m).1
  opNorm_le_one := (outTermOp_isPositive_and_opNorm_le_one n hn m).2

/-- Operator field of `outLocalTerm`. -/
@[simp] theorem outLocalTerm_op (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (outLocalTerm n hn m).op = outTermOp n hn m := by unfold outLocalTerm; rfl

/-- Support field of `outLocalTerm`. -/
@[simp] theorem outLocalTerm_support (n : ℕ) (hn : 0 < n) (m : ℕ) :
    (outLocalTerm n hn m).support = outSupport n hn m := by unfold outLocalTerm; rfl

/-- Kitaev's unary-clock `(5, 4)`-local Hamiltonian on `C.numQubits + C.gates.length` qubits. -/
@[expose] noncomputable def kitaevHamiltonian (C : TwoLocalCircuit) (hn : 0 < C.numQubits) :
    LocalHamiltonian (C.numQubits + C.gates.length) where
  terms := (List.finRange C.gates.length).map (mergedStepTerm C) ++
    [outLocalTerm C.numQubits hn C.gates.length]

/-- Number of terms in `kitaevHamiltonian C hn` equals `C.gates.length + 1`. -/
@[simp]
theorem kitaevHamiltonian_terms_length (C : TwoLocalCircuit) (hn : 0 < C.numQubits) :
    (kitaevHamiltonian C hn).terms.length = C.gates.length + 1 := by
  simp [kitaevHamiltonian]

/-- Explicit term list of `kitaevHamiltonian C hn`. -/
theorem kitaevHamiltonian_terms (C : TwoLocalCircuit) (hn : 0 < C.numQubits) :
    (kitaevHamiltonian C hn).terms =
      (List.finRange C.gates.length).map (mergedStepTerm C) ++
        [outLocalTerm C.numQubits hn C.gates.length] := rfl

/-- Decomposition of `(kitaevHamiltonian C hn).op` into propagation, clock, input-check, and
output sums. -/
theorem kitaevHamiltonian_op_eq_sum (C : TwoLocalCircuit) (hn : 0 < C.numQubits) :
    (kitaevHamiltonian C hn).op =
      ((1 / 2 : ℝ) : ℂ) •
        ((∑ t : Fin C.gates.length, propTermOp C t) +
          (∑ t : Fin C.gates.length,
            if ht : t.val + 1 < C.gates.length then
              tensorOp LinearMap.id (badClockProj C.gates.length t.val ht)
            else 0) +
          (∑ t : Fin C.gates.length, inputCheckOp C t)) +
        outTermOp C.numQubits hn C.gates.length := by
  rw [LocalHamiltonian.op_eq_sum_map, kitaevHamiltonian, List.map_append, List.sum_append,
    List.map_map, List.map_singleton, List.sum_singleton]
  change (List.map (mergedStepOp C) (List.finRange C.gates.length)).sum +
    outTermOp C.numQubits hn C.gates.length = _
  rw [list_sum_map_finRange]
  simp only [mergedStepOp, mergedPropOp, ← Finset.smul_sum, Finset.sum_add_distrib]

/-- Every term in `kitaevHamiltonian C hn` acts on at most `5` qubits. -/
theorem kitaevHamiltonian_isKLocal (C : TwoLocalCircuit) (hn : 0 < C.numQubits) :
    (kitaevHamiltonian C hn).IsKLocal 5 := by
  intro term hterm
  change term ∈ (List.finRange C.gates.length).map (mergedStepTerm C) ++
    [outLocalTerm C.numQubits hn C.gates.length] at hterm
  rw [List.mem_append, List.mem_map, List.mem_singleton] at hterm
  rcases hterm with ⟨t, _, rfl⟩ | rfl
  · exact propSupport_card_le_five C t
  · refine (Finset.card_insert_le _ _).trans ?_
    split_ifs <;> simp

/-- If qubit `0` has degree at most `3` and every qubit `q ≠ 0` has degree at most `4` in `C`,
then `kitaevHamiltonian C hn` is `(5, 4)`-local (`IsKLInteraction 5 4`). -/
theorem kitaevHamiltonian_isKLInteraction (C : TwoLocalCircuit) (hn : 0 < C.numQubits)
    (hdeg0 : C.qubitDegree ⟨0, hn⟩ ≤ 3)
    (hdeg : ∀ q : Fin C.numQubits, q.val ≠ 0 → C.qubitDegree q ≤ 4) :
    (kitaevHamiltonian C hn).IsKLInteraction 5 4 := by
  refine ⟨kitaevHamiltonian_isKLocal C hn, fun j ↦ ?_⟩
  change (((List.finRange C.gates.length).map (mergedStepTerm C) ++
    [outLocalTerm C.numQubits hn C.gates.length]).filter fun term ↦
      decide (j ∈ term.support)).length ≤ 4
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
  have hout_le : ∀ x : Fin (C.numQubits + C.gates.length),
      ([outLocalTerm C.numQubits hn C.gates.length].filter
        fun term ↦ decide (x ∈ term.support)).length ≤ 1 := fun x ↦
    (List.length_filter_le _ _).trans (by simp)
  refine Fin.addCases (fun q ↦ ?_) (fun c ↦ ?_) j
  · have hfilt : ((List.finRange C.gates.length).filter
        ((fun term : LocalTerm (C.numQubits + C.gates.length) ↦
          decide (Fin.castAdd C.gates.length q ∈ term.support)) ∘ mergedStepTerm C)).length =
        C.qubitDegree q := by
      have hmap_get : (List.finRange C.gates.length).map C.gates.get = C.gates :=
        List.ext_getElem (by simp) fun _ _ _ ↦ by simp
      rw [TwoLocalCircuit.qubitDegree]
      conv_rhs => rw [← hmap_get, List.filter_map, List.length_map]
      congr 1
      refine List.filter_congr fun t _ ↦ ?_
      change decide (Fin.castAdd C.gates.length q ∈ propSupport C t) =
        decide (q ∈ (C.gates.get t).support)
      simp only [mem_propSupport_castAdd]
    rw [hfilt]
    by_cases hq0 : q.val = 0
    · have hqe : q = ⟨0, hn⟩ := Fin.ext hq0
      rw [hqe]
      have ho := hout_le (Fin.castAdd C.gates.length ⟨0, hn⟩)
      omega
    · have hnot : Fin.castAdd C.gates.length q ∉ outSupport C.numQubits hn C.gates.length := by
        rw [mem_outSupport_iff]; simp only [Fin.val_castAdd]; omega
      have hout0 : ([outLocalTerm C.numQubits hn C.gates.length].filter
          fun term ↦ decide (Fin.castAdd C.gates.length q ∈ term.support)).length = 0 := by
        rw [List.filter_cons_of_neg (by simp [hnot]), List.filter_nil, List.length_nil]
      rw [hout0, add_zero]
      exact hdeg q hq0
  · have hprop_filt : ((List.finRange C.gates.length).filter
        ((fun term : LocalTerm (C.numQubits + C.gates.length) ↦
          decide (Fin.natAdd C.numQubits c ∈ term.support)) ∘ mergedStepTerm C)).length ≤
        (clockSupport C.gates.length c).card := by
      refine length_filter_finRange_le_card _ fun t ht ↦ ?_
      simp only [Function.comp_apply, decide_eq_true_eq] at ht
      change Fin.natAdd C.numQubits c ∈ propSupport C t at ht
      rwa [mem_propSupport_natAdd, clockSupport_comm] at ht
    by_cases hlast : c.val + 1 < C.gates.length
    · have hnot : Fin.natAdd C.numQubits c ∉ outSupport C.numQubits hn C.gates.length := by
        rw [mem_outSupport_iff]; simp only [Fin.val_natAdd]; omega
      have hout0 : ([outLocalTerm C.numQubits hn C.gates.length].filter
          fun term ↦ decide (Fin.natAdd C.numQubits c ∈ term.support)).length = 0 := by
        rw [List.filter_cons_of_neg (by simp [hnot]), List.filter_nil, List.length_nil]
      have hcard := clockSupport_card_le_three C.gates.length c
      omega
    · have hcard := clockSupport_card_le_two_of_last hlast
      have ho := hout_le (Fin.natAdd C.numQubits c)
      omega

end KitaevHamiltonian

section HistoryState

/-- Partial circuit evaluation operator `U_{t-1} ⋯ U_0` after `t` gates. -/
noncomputable def circuitPrefixOp (C : TwoLocalCircuit) :
    Fin (C.gates.length + 1) → (Qubits C.numQubits →ₗ[ℂ] Qubits C.numQubits) :=
  Fin.induction LinearMap.id fun t ih ↦ C.gateOp t ∘ₗ ih

/-- Initial prefix operator is `LinearMap.id`. -/
@[simp]
theorem circuitPrefixOp_zero (C : TwoLocalCircuit) :
    circuitPrefixOp C 0 = LinearMap.id := Fin.induction_zero _ _

/-- Step recurrence for `circuitPrefixOp`. -/
@[simp]
theorem circuitPrefixOp_succ (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    circuitPrefixOp C t.succ = C.gateOp t ∘ₗ circuitPrefixOp C t.castSucc :=
  Fin.induction_succ _ _ t

/-- Unitarity of `circuitPrefixOp C t`. -/
theorem isUnitaryOp_circuitPrefixOp (C : TwoLocalCircuit) (t : Fin (C.gates.length + 1)) :
    IsUnitaryOp (circuitPrefixOp C t) :=
  Fin.induction IsUnitaryOp.id (fun j ih ↦ by
    rw [circuitPrefixOp_succ]; exact (C.gates.get j).isUnitaryOp.comp ih) t

/-- At the final step, `circuitPrefixOp C (Fin.last m)` equals `C.evalOp`. -/
theorem circuitPrefixOp_last (C : TwoLocalCircuit) :
    circuitPrefixOp C (Fin.last C.gates.length) = C.evalOp := by
  ext ψ z
  suffices h : ∀ i : Fin (C.gates.length + 1),
      circuitPrefixOp C i ψ = applySeq C.gateOp ψ i by
    rw [h (Fin.last C.gates.length), TwoLocalCircuit.evalOp, compSeq_apply]
  refine Fin.induction (by simp) fun j ih ↦ ?_
  rw [circuitPrefixOp_succ, LinearMap.comp_apply, ih, applySeq_succ]

/-- Kitaev's history state `(m + 1)^{-1/2} ∑_{t=0}^m (U_t ⋯ U_1 |ψ⟩) ⊗ |1^t 0^{m-t}⟩`. -/
noncomputable def historyState (C : TwoLocalCircuit) (ψ : Qubits C.numQubits) :
    Qubits (C.numQubits + C.gates.length) :=
  ((1 / √((C.gates.length : ℝ) + 1) : ℝ) : ℂ) •
    ∑ t : Fin (C.gates.length + 1),
      tensorState (circuitPrefixOp C t ψ) (ket (unaryClock C.gates.length t))

/-- Expansion of `historyState C ψ` as a normalized sum over unary clock steps. -/
theorem historyState_eq_smul_sum (C : TwoLocalCircuit) (ψ : Qubits C.numQubits) :
    historyState C ψ =
      ((1 / √((C.gates.length : ℝ) + 1) : ℝ) : ℂ) •
        ∑ t : Fin (C.gates.length + 1),
          tensorState (circuitPrefixOp C t ψ) (ket (unaryClock C.gates.length t)) := by
  rw [historyState]

/-- Squared norm of an orthogonal unary-clock superposition `∑ t, u_t ⊗ |u_m(t)⟩`. -/
theorem norm_sq_sum_tensorState_unaryClock {n m : ℕ}
    (u : Fin (m + 1) → Qubits n) :
    ‖∑ t : Fin (m + 1), tensorState (u t) (ket (unaryClock m t))‖ ^ 2 =
      ∑ t : Fin (m + 1), ‖u t‖ ^ 2 := by
  rw [← Complex.ofReal_inj]
  have hinner : ((‖∑ t : Fin (m + 1), tensorState (u t) (ket (unaryClock m t))‖ ^ 2 : ℝ) : ℂ) =
      ⟪∑ s : Fin (m + 1), tensorState (u s) (ket (unaryClock m s)),
        ∑ t : Fin (m + 1), tensorState (u t) (ket (unaryClock m t))⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hinner, sum_inner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_sum]
  have horth : ∀ t : Fin (m + 1),
      ⟪tensorState (u s) (ket (unaryClock m s)), tensorState (u t) (ket (unaryClock m t))⟫_ℂ =
        if t = s then ((‖u s‖ ^ 2 : ℝ) : ℂ) else 0 := fun t ↦ by
    rw [inner_tensorState, inner_ket_ket]
    by_cases hts : t = s
    · subst hts; simp [inner_self_eq_norm_sq_to_K]
    · simp [hts, Ne.symm hts]
  simp_rw [horth]
  rw [Finset.sum_ite_eq']; simp

/-- For any unit input state `ψ`, `historyState C ψ` has unit norm. -/
theorem norm_historyState {C : TwoLocalCircuit} {ψ : Qubits C.numQubits}
    (hψ : ‖ψ‖ = 1) : ‖historyState C ψ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, historyState,
    norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_sq_sum_tensorState_unaryClock]
  have hnorm : ∀ t : Fin (C.gates.length + 1), ‖circuitPrefixOp C t ψ‖ ^ 2 = 1 := fun t ↦ by
    rw [(isUnitaryOp_circuitPrefixOp C t).norm_map, hψ, one_pow]
  simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (C.gates.length : ℝ) + 1 := by positivity
  rw [one_div, inv_pow, Real.sq_sqrt hpos.le]; push_cast
  exact inv_mul_cancel₀ hpos.ne'

end HistoryState

end PaperLib.Quantum
