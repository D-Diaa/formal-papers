module

public import PaperLib.Computability.Quantum.KitaevClock

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup

/-!
# Two-Local Unitary Preparation of Kitaev's Unary-Clock History State

This module proves that Kitaev's unary-clock history state (`PaperLib.Quantum.historyState`) is
preparable from the all-zero state `|0^{n+m}⟩` by `p + m + K * m` two-local unitaries whenever the
initial `n`-qubit state is `p`-preparable and each clock-controlled circuit step decomposes into
`K` two-local unitaries under standard Lean axioms.

## Main definitions

* `PaperLib.Quantum.ctrlStepOp`: clock-controlled circuit gate step on
  `Qubits (C.numQubits + C.gates.length)`.

## Main results

* `PaperLib.Quantum.ctrlStepOp_tensorState_ket`: action of `ctrlStepOp C t` on `ψ ⊗ |b⟩`.
* `PaperLib.Quantum.exists_applySeq_historyState`: `historyState C ψ₀` is preparable from `|0⟩` by
  `p + m + K * m` two-local unitaries.

## References

* A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and Quantum Computation*, Graduate
  Studies in Mathematics 47, American Mathematical Society, 2002, ISBN 978-0-8218-3229-5.
* S. Gharibian and J. Sikora, *Ground state connectivity of local Hamiltonians*, SIAM Journal on
  Computing 47(3) (2018), 950–972, doi:10.1137/16M105732X.
-/

public section

open Cslib.Quantum
open PaperLib.QuantumInformation
open QuantumInformation (diagBasisOp diagBasisOp_apply)
open scoped InnerProductSpace

namespace PaperLib.Quantum

private lemma inner_ket_left {k : ℕ} (x : Fin k → Bool) (v : Qubits k) :
    ⟪ket x, v⟫_ℂ = v.ofLp x := QuantumInformation.inner_ket_left x v

private lemma inner_ket_ket {n : ℕ} (x y : Fin n → Bool) :
    ⟪ket x, ket y⟫_ℂ = if x = y then 1 else 0 := QuantumInformation.inner_ket_ket x y

private lemma diagBasisOp_ket {n : ℕ} (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    diagBasisOp f (ket x) = (f x : ℂ) • ket x := QuantumInformation.diagBasisOp_ket f x

private lemma liftLocalOp_ket_cslib {n k : ℕ} (ι : Fin k ↪ Fin n)
    (L : Qubits k →ₗ[ℂ] Qubits k) (z : Fin n → Bool) :
    liftLocalOp ι L (ket z) =
      ∑ y : Fin k → Bool, ⟪ket y, L (ket (z ∘ ι))⟫_ℂ • ket (patchBits ι z y) :=
  PaperLib.QuantumInformation.liftLocalOp_ket ι L z

/-- Clock-controlled step operator on `Qubits (n + m)` applying `C.gateOp t` when clock bit `t` is
`true` and `LinearMap.id` when clock bit `t` is `false`. -/
noncomputable def ctrlStepOp (C : TwoLocalCircuit) (t : Fin C.gates.length) :
    Qubits (C.numQubits + C.gates.length) →ₗ[ℂ] Qubits (C.numQubits + C.gates.length) :=
  tensorOp LinearMap.id
      (diagBasisOp fun b : Fin C.gates.length → Bool ↦ if b t then 0 else 1) +
    tensorOp (C.gateOp t)
      (diagBasisOp fun b : Fin C.gates.length → Bool ↦ if b t then 1 else 0)

/-- Action of `ctrlStepOp C t` on a tensor state `ψ ⊗ |b⟩`. -/
@[simp]
theorem ctrlStepOp_tensorState_ket (C : TwoLocalCircuit) (t : Fin C.gates.length)
    (ψ : Qubits C.numQubits) (b : Fin C.gates.length → Bool) :
    ctrlStepOp C t (tensorState ψ (ket b)) =
      tensorState (if b t then C.gateOp t ψ else ψ) (ket b) := by
  rw [ctrlStepOp, LinearMap.add_apply, tensorOp_tensorState, tensorOp_tensorState,
    LinearMap.id_apply, diagBasisOp_ket, diagBasisOp_ket]
  cases b t <;> simp

private noncomputable def singleRotOp (c s : ℝ) : Qubits 1 →ₗ[ℂ] Qubits 1 where
  toFun ψ := WithLp.toLp 2 fun y ↦
    if y 0 then (s : ℂ) * ψ.ofLp (fun _ ↦ false) + (c : ℂ) * ψ.ofLp (fun _ ↦ true)
    else (c : ℂ) * ψ.ofLp (fun _ ↦ false) - (s : ℂ) * ψ.ofLp (fun _ ↦ true)
  map_add' _ _ := by ext y; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma singleRotOp_isUnitaryOp {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsUnitaryOp (singleRotOp c s) := by
  intro ψ φ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have h1 : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext y
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hy : y 0
    · left; ext j; rw [Subsingleton.elim j 0, hy]
    · right; ext j; rw [Subsingleton.elim j 0, hy]
  have hne : (fun _ : Fin 1 ↦ false) ≠ (fun _ : Fin 1 ↦ true) := fun h ↦ by
    simpa using congrFun h 0
  rw [h1, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
  simp only [singleRotOp, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, map_add, map_sub,
    map_mul, Complex.conj_ofReal, Bool.false_eq_true, ↓reduceIte]
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  linear_combination (starRingEnd ℂ (ψ.ofLp fun _ ↦ false) * φ.ofLp (fun _ ↦ false) +
    starRingEnd ℂ (ψ.ofLp fun _ ↦ true) * φ.ofLp (fun _ ↦ true)) * hcsC

private noncomputable def ctrlRotOp (c s : ℝ) : Qubits 2 →ₗ[ℂ] Qubits 2 where
  toFun ψ := WithLp.toLp 2 fun y ↦
    if y 0 then
      if y 1 then (s : ℂ) * ψ.ofLp (Function.update y 1 false) +
          (c : ℂ) * ψ.ofLp (Function.update y 1 true)
      else (c : ℂ) * ψ.ofLp (Function.update y 1 false) -
          (s : ℂ) * ψ.ofLp (Function.update y 1 true)
    else ψ.ofLp y
  map_add' _ _ := by ext y; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

private lemma ctrlRotOp_isUnitaryOp {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    IsUnitaryOp (ctrlRotOp c s) := by
  intro ψ φ
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun y ↦ (y 0, y 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun y ↦ funext fun i ↦ by fin_cases i <;> rfl }
  rw [PiLp.inner_apply, PiLp.inner_apply, ← e.sum_comp, ← e.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hupd : ∀ (b₀ b₁ : Bool), Function.update (e (b₀, b₁)) 1 false = e (b₀, false) ∧
      Function.update (e (b₀, b₁)) 1 true = e (b₀, true) := fun b₀ b₁ ↦ by
    constructor <;> (ext i; fin_cases i <;> rfl)
  simp only [ctrlRotOp, LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply,
    show ∀ b, e (true, b) 0 = true from fun _ ↦ rfl,
    show ∀ b, e (false, b) 0 = false from fun _ ↦ rfl,
    show e (true, true) 1 = true from rfl,
    show e (true, false) 1 = false from rfl,
    (hupd true true).1, (hupd true true).2, (hupd true false).1, (hupd true false).2,
    ↓reduceIte, Bool.false_eq_true, map_add, map_sub, map_mul, Complex.conj_ofReal]
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  linear_combination (starRingEnd ℂ (ψ.ofLp (e (true, false))) * φ.ofLp (e (true, false)) +
    starRingEnd ℂ (ψ.ofLp (e (true, true))) * φ.ofLp (e (true, true))) * hcsC

private def clockTwoEmb {m : ℕ} (k : Fin m) (hk0 : 0 < k.val) : Fin 2 ↪ Fin m :=
  ⟨![⟨k.val - 1, by omega⟩, k], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij; omega)⟩

private def clockOneEmb {m : ℕ} (k : Fin m) : Fin 1 ↪ Fin m :=
  ⟨![k], fun i j _ ↦ Subsingleton.elim i j⟩

private noncomputable def clockLadderStep (m : ℕ) (k : Fin m) : Qubits m →ₗ[ℂ] Qubits m :=
  let c : ℝ := √(1 / ((m - k.val : ℕ) + 1 : ℝ))
  let s : ℝ := √(((m - k.val : ℕ) : ℝ) / ((m - k.val : ℕ) + 1 : ℝ))
  if hk0 : 0 < k.val then
    liftLocalOp (clockTwoEmb k hk0) (ctrlRotOp c s)
  else
    liftLocalOp (clockOneEmb k) (singleRotOp c s)

private lemma clockLadderStep_isLocalUnitary (m : ℕ) (k : Fin m) :
    IsLocalUnitary 2 (clockLadderStep m k) := by
  let denom : ℝ := ((m - k.val : ℕ) : ℝ) + 1
  have hdenom_pos : 0 < denom := by positivity
  have hcs : √(1 / denom) ^ 2 + √(((m - k.val : ℕ) : ℝ) / denom) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div, add_comm,
      div_self hdenom_pos.ne']
  unfold clockLadderStep
  split_ifs with hk0
  · exact ⟨liftLocalOp_isUnitaryOp _ (ctrlRotOp_isUnitaryOp hcs), isLocalOp_liftLocalOp _ _⟩
  · exact ⟨liftLocalOp_isUnitaryOp _ (singleRotOp_isUnitaryOp hcs),
      (isLocalOp_liftLocalOp _ _).mono (by omega)⟩

private noncomputable def clockStage (m k : ℕ) (hk : k ≤ m) : Qubits m :=
  ((1 / √((m : ℝ) + 1) : ℝ) : ℂ) •
      (∑ s : Fin k, ket (unaryClock m ⟨s.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le s.isLt hk)⟩)) +
    ((√(((m - k : ℕ) : ℝ) + 1) / √((m : ℝ) + 1) : ℝ) : ℂ) •
      ket (unaryClock m ⟨k, Nat.lt_succ_of_le hk⟩)

private lemma clockStage_zero (m : ℕ) :
    clockStage m 0 (Nat.zero_le m) = ket (fun _ ↦ false) := by
  rw [clockStage]
  have hpos : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  simp [div_self hpos.ne']

private lemma clockStage_last (m : ℕ) :
    clockStage m m le_rfl =
      ((1 / √((m : ℝ) + 1) : ℝ) : ℂ) • ∑ s : Fin (m + 1), ket (unaryClock m s) := by
  rw [clockStage]
  simp only [Nat.sub_self, CharP.cast_eq_zero, zero_add, Real.sqrt_one]
  rw [Fin.sum_univ_castSucc, smul_add]
  rfl

private lemma clockLadderStep_clockStage (m : ℕ) (k : Fin m) :
    clockLadderStep m k (clockStage m k.val (Nat.le_of_lt k.isLt)) =
      clockStage m (k.val + 1) k.isLt := by
  have hk_lt : k.val < m := k.isLt
  let denom : ℝ := ((m - k.val : ℕ) : ℝ) + 1
  have hdenom_pos : 0 < denom := by positivity
  let c : ℝ := √(1 / denom)
  let s : ℝ := √(((m - k.val : ℕ) : ℝ) / denom)
  have hact_lt : ∀ j : Fin k.val,
      clockLadderStep m k (ket (unaryClock m ⟨j.val, by omega⟩)) =
        ket (unaryClock m ⟨j.val, by omega⟩) := fun j ↦ by
    have hj_lt : j.val < k.val := j.isLt
    have hk0 : 0 < k.val := by omega
    unfold clockLadderStep
    simp only [hk0, ↓reduceDIte]
    let emb := clockTwoEmb k hk0
    rw [liftLocalOp_ket_cslib]
    have hz0 : unaryClock m ⟨j.val, by omega⟩ (emb 0) = false := by
      change unaryClock m ⟨j.val, by omega⟩ ⟨k.val - 1, by omega⟩ = false
      simp [unaryClock_apply]
      omega
    have hrot : ctrlRotOp c s (ket (unaryClock m ⟨j.val, by omega⟩ ∘ emb)) =
        ket (unaryClock m ⟨j.val, by omega⟩ ∘ emb) := by
      ext y
      simp only [ctrlRotOp, LinearMap.coe_mk, AddHom.coe_mk, ket_apply]
      by_cases hy0 : y 0 = true
      · have hne1 : Function.update y 1 false ≠ unaryClock m ⟨j.val, by omega⟩ ∘ emb := fun h ↦ by
          have h0 := congrFun h 0
          rw [Function.update_of_ne (by decide), hy0, Function.comp_apply, hz0] at h0
          exact Bool.noConfusion h0
        have hne2 : Function.update y 1 true ≠ unaryClock m ⟨j.val, by omega⟩ ∘ emb := fun h ↦ by
          have h0 := congrFun h 0
          rw [Function.update_of_ne (by decide), hy0, Function.comp_apply, hz0] at h0
          exact Bool.noConfusion h0
        have hne3 : y ≠ unaryClock m ⟨j.val, by omega⟩ ∘ emb := fun h ↦ by
          have h0 := congrFun h 0
          rw [hy0, Function.comp_apply, hz0] at h0
          exact Bool.noConfusion h0
        simp [hy0, hne1, hne2, hne3]
      · simp [hy0]
    rw [hrot]
    simp only [inner_ket_ket, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact congrArg ket (patchBits_self emb (unaryClock m ⟨j.val, by omega⟩))
  have hact_eq : clockLadderStep m k (ket (unaryClock m k.castSucc)) =
      (c : ℂ) • ket (unaryClock m k.castSucc) + (s : ℂ) • ket (unaryClock m k.succ) := by
    unfold clockLadderStep
    by_cases hk0 : 0 < k.val
    · simp only [hk0, ↓reduceDIte]
      let emb := clockTwoEmb k hk0
      rw [liftLocalOp_ket_cslib]
      let z10 : Fin 2 → Bool := fun i ↦ i == 0
      have he0 : emb 0 = ⟨k.val - 1, by omega⟩ := rfl
      have he1 : emb 1 = k := rfl
      have hemb_z : unaryClock m k.castSucc ∘ emb = z10 := by
        ext i
        fin_cases i
        · change unaryClock m k.castSucc (emb 0) = z10 0
          rw [he0]
          simp [z10, unaryClock_apply]
          omega
        · change unaryClock m k.castSucc (emb 1) = z10 1
          rw [he1]
          simp [z10, unaryClock_apply]
      have hrot : ∀ y : Fin 2 → Bool,
          ⟪ket y, ctrlRotOp c s (ket z10)⟫_ℂ =
            if y 0 = true then (if y 1 = true then (s : ℂ) else (c : ℂ)) else 0 := fun y ↦ by
        rw [inner_ket_left]
        simp only [ctrlRotOp, LinearMap.coe_mk, AddHom.coe_mk, ket_apply]
        by_cases hy0 : y 0 = true
        · have hf : Function.update y 1 false = z10 := by
            ext i; fin_cases i <;> simp [z10, hy0]
          have ht : Function.update y 1 true ≠ z10 := fun h ↦ by
            simpa [z10] using congrFun h 1
          by_cases hy1 : y 1 = true <;> simp [hy0, hy1, hf, ht]
        · have hne : y ≠ z10 := fun h ↦ hy0 (by simpa [z10] using congrFun h 0)
          simp [hy0, hne]
      rw [hemb_z, show (∑ y : Fin 2 → Bool,
            ⟪ket y, ctrlRotOp c s (ket z10)⟫_ℂ • ket (patchBits emb (unaryClock m k.castSucc) y)) =
          ∑ y : Fin 2 → Bool,
            (if y 0 = true then (if y 1 = true then (s : ℂ) else (c : ℂ)) else 0) •
              ket (patchBits emb (unaryClock m k.castSucc) y) from
        Finset.sum_congr rfl fun y _ ↦ by rw [hrot y]]
      let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
        { toFun := fun p i ↦ if i = 0 then p.1 else p.2
          invFun := fun y ↦ (y 0, y 1)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun y ↦ funext fun i ↦ by fin_cases i <;> rfl }
      rw [← e.sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp only [show ∀ b, e (true, b) 0 = true from fun _ ↦ rfl,
        show ∀ b, e (false, b) 0 = false from fun _ ↦ rfl,
        show e (true, true) 1 = true from rfl, show e (true, false) 1 = false from rfl,
        ↓reduceIte, Bool.false_eq_true, zero_smul, add_zero]
      have hp_false : patchBits emb (unaryClock m k.castSucc) (e (true, false)) =
          unaryClock m k.castSucc := by
        have heq : e (true, false) = unaryClock m k.castSucc ∘ emb := by
          rw [hemb_z]; ext i; fin_cases i <;> rfl
        rw [heq, patchBits_self]
      have hp_true : patchBits emb (unaryClock m k.castSucc) (e (true, true)) =
          unaryClock m k.succ := by
        ext r
        by_cases hr1 : r = ⟨k.val - 1, by omega⟩
        · subst r
          change patchBits emb (unaryClock m k.castSucc) (e (true, true)) (emb 0) = _
          rw [patchBits_apply_emb]
          simp [e, unaryClock_apply, Fin.val_succ]
        · by_cases hr2 : r = k
          · subst r
            change patchBits emb (unaryClock m k.castSucc) (e (true, true)) (emb 1) = _
            rw [patchBits_apply_emb]
            simp [e, unaryClock_apply, Fin.val_succ]
          · have hnot : r ∉ Set.range emb := by
              rintro ⟨i, rfl⟩
              fin_cases i
              · exact hr1 rfl
              · exact hr2 rfl
            rw [patchBits_apply_of_notMem_range _ _ _ hnot, unaryClock_apply, unaryClock_apply,
              Fin.val_castSucc, Fin.val_succ]
            have hne_val : r.val ≠ k.val := fun h ↦ hr2 (Fin.ext h)
            simp [show r.val < k.val ↔ r.val < k.val + 1 by omega]
      rw [hp_true, hp_false, add_comm]
    · simp only [hk0, ↓reduceDIte]
      have hk_eq0 : k.val = 0 := Nat.eq_zero_of_not_pos hk0
      let emb := clockOneEmb k
      rw [liftLocalOp_ket_cslib]
      have hemb_z : unaryClock m k.castSucc ∘ emb = fun _ ↦ false := by
        ext i
        rw [Subsingleton.elim i 0]
        change unaryClock m k.castSucc k = false
        simp [unaryClock_apply, Fin.val_castSucc, hk_eq0]
      rw [hemb_z]
      have hsum1 : ∀ f : (Fin 1 → Bool) → Qubits m,
          ∑ y : Fin 1 → Bool, f y = f (fun _ ↦ true) + f (fun _ ↦ false) := fun f ↦ by
        rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
        rfl
      rw [hsum1]
      have htf : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦ by
        simpa using congrFun h 0
      have hket_t : ⟪ket (fun _ : Fin 1 ↦ true), singleRotOp c s (ket fun _ ↦ false)⟫_ℂ = s := by
        rw [inner_ket_left]
        simp [singleRotOp, ket_apply, htf]
      have hket_f : ⟪ket (fun _ : Fin 1 ↦ false), singleRotOp c s (ket fun _ ↦ false)⟫_ℂ = c := by
        rw [inner_ket_left]
        simp [singleRotOp, ket_apply, htf]
      have hp_f : patchBits emb (unaryClock m k.castSucc) (fun _ ↦ false) =
          unaryClock m k.castSucc := by
        rw [← hemb_z, patchBits_self]
      have hp_t : patchBits emb (unaryClock m k.castSucc) (fun _ ↦ true) =
          unaryClock m k.succ := by
        ext r
        by_cases hr : r = k
        · subst r
          change patchBits emb (unaryClock m k.castSucc) (fun _ ↦ true) (emb 0) = _
          rw [patchBits_apply_emb]
          simp [unaryClock_apply, Fin.val_succ]
        · have hnot : r ∉ Set.range emb := by
            rintro ⟨i, rfl⟩
            rw [Subsingleton.elim i 0] at hr
            exact hr rfl
          rw [patchBits_apply_of_notMem_range _ _ _ hnot, unaryClock_apply, unaryClock_apply,
            Fin.val_castSucc, Fin.val_succ, hk_eq0]
          have hne0 : r.val ≠ 0 := fun h ↦ hr (Fin.ext (h.trans hk_eq0.symm))
          simp [show ¬ r.val < 1 by omega]
      rw [hket_t, hket_f, hp_t, hp_f, add_comm]
  rw [clockStage, map_add, map_smul, map_sum]
  have hsum_eq : (∑ s : Fin k.val,
        clockLadderStep m k (ket (unaryClock m ⟨s.val, by omega⟩))) =
      ∑ s : Fin k.val, ket (unaryClock m ⟨s.val, by omega⟩) :=
    Finset.sum_congr rfl fun j _ ↦ hact_lt j
  rw [hsum_eq, map_smul, show (⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt k.isLt)⟩ : Fin (m + 1)) =
      k.castSucc from rfl, hact_eq, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  have hmul_c : (√(((m - k.val : ℕ) : ℝ) + 1) / √((m : ℝ) + 1)) * c =
      1 / √((m : ℝ) + 1) := by
    dsimp only [c, denom]
    rw [one_div, Real.sqrt_inv, div_mul_eq_mul_div,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hdenom_pos).ne']
  have hmul_s : (√(((m - k.val : ℕ) : ℝ) + 1) / √((m : ℝ) + 1)) * s =
      √(((m - (k.val + 1) : ℕ) : ℝ) + 1) / √((m : ℝ) + 1) := by
    dsimp only [s, denom]
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_div_comm,
      mul_comm (√(((m - k.val : ℕ) : ℝ) + 1)) (√((m - k.val : ℕ) : ℝ)),
      mul_div_mul_right _ _ (Real.sqrt_pos.mpr hdenom_pos).ne']
    congr 2
    exact_mod_cast (by omega : m - k.val = (m - (k.val + 1)) + 1)
  rw [hmul_c, hmul_s, clockStage, Fin.sum_univ_castSucc, smul_add, add_assoc]
  rfl

private lemma applySeq_castLE {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {p q : ℕ}
    (U : Fin p → (H →ₗ[ℂ] H)) (V : Fin q → (H →ₗ[ℂ] H)) (ψ₀ : H)
    (i : Fin (p + 1)) :
    applySeq (Fin.addCases U V) ψ₀ (Fin.castLE (Nat.add_le_add_right (Nat.le_add_right p q) 1) i) =
      applySeq U ψ₀ i := by
  refine Fin.induction ?_ ?_ i
  · simp only [Fin.castLE_zero, applySeq_zero]
  · intro j ih
    have hsucc : Fin.castLE (Nat.add_le_add_right (Nat.le_add_right p q) 1) j.succ =
        (Fin.castAdd q j).succ := Fin.ext rfl
    have hcast : (Fin.castAdd q j).castSucc =
        Fin.castLE (Nat.add_le_add_right (Nat.le_add_right p q) 1) j.castSucc := Fin.ext rfl
    rw [hsucc, applySeq_succ, Fin.addCases_left, hcast, ih, applySeq_succ]

private lemma applySeq_addCases_last {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p q : ℕ} (U : Fin p → (H →ₗ[ℂ] H)) (V : Fin q → (H →ₗ[ℂ] H)) (ψ₀ : H) :
    applySeq (Fin.addCases U V) ψ₀ (Fin.last (p + q)) =
      applySeq V (applySeq U ψ₀ (Fin.last p)) (Fin.last q) := by
  suffices h : ∀ j : Fin (q + 1),
      applySeq (Fin.addCases U V) ψ₀ (Fin.natAdd p j) =
        applySeq V (applySeq U ψ₀ (Fin.last p)) j by
    have hlast : (Fin.natAdd p (Fin.last q) : Fin (p + q + 1)) = Fin.last (p + q) :=
      Fin.ext (by simp)
    rw [← hlast]
    exact h (Fin.last q)
  intro j
  refine Fin.induction ?_ ?_ j
  · have h0 : (Fin.natAdd p (0 : Fin (q + 1)) : Fin (p + q + 1)) =
        Fin.castLE (Nat.add_le_add_right (Nat.le_add_right p q) 1) (Fin.last p) :=
      Fin.ext (by simp)
    rw [h0, applySeq_castLE, applySeq_zero]
  · intro j₀ ih
    have hsucc : (Fin.natAdd p j₀.succ : Fin (p + q + 1)) =
        (Fin.natAdd p j₀ : Fin (p + q)).succ := Fin.ext (by simp [Fin.val_succ, Nat.add_assoc])
    have hcast : ((Fin.natAdd p j₀ : Fin (p + q)).castSucc : Fin (p + q + 1)) =
        Fin.natAdd p j₀.castSucc := Fin.ext rfl
    rw [hsucc, applySeq_succ, Fin.addCases_right, hcast, ih, applySeq_succ]

private def concatBlocks {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (K : ℕ) :
    ∀ {r : ℕ}, (Fin r → Fin K → (H →ₗ[ℂ] H)) → Fin (K * r) → (H →ₗ[ℂ] H)
  | 0, _ => fun i ↦ Fin.elim0 i
  | _ + 1, B => Fin.addCases (concatBlocks K fun t ↦ B t.castSucc) (B (Fin.last _))

private lemma concatBlocks_prop {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : (H →ₗ[ℂ] H) → Prop} (K : ℕ) :
    ∀ {r : ℕ} (B : Fin r → Fin K → (H →ₗ[ℂ] H)),
      (∀ t j, P (B t j)) → ∀ i : Fin (K * r), P (concatBlocks K B i)
  | 0, _, _, i => Fin.elim0 i
  | r + 1, B, hB, i => by
    unfold concatBlocks
    refine Fin.addCases (motive := fun j : Fin (K * r + K) ↦
        P (Fin.addCases (concatBlocks K fun t ↦ B t.castSucc) (B (Fin.last r)) j))
      (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · rw [Fin.addCases_left]
      exact concatBlocks_prop K (fun t ↦ B t.castSucc) (fun t j ↦ hB t.castSucc j) i₁
    · rw [Fin.addCases_right]
      exact hB (Fin.last r) i₂

private lemma applySeq_concatBlocks_last {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K : ℕ) :
    ∀ {r : ℕ} (B : Fin r → Fin K → (H →ₗ[ℂ] H)) (Φ : Fin (r + 1) → H),
      (∀ t : Fin r, compSeq (B t) (Φ t.castSucc) = Φ t.succ) →
      applySeq (concatBlocks K B) (Φ 0) (Fin.last (K * r)) = Φ (Fin.last r)
  | 0, _, Φ, _ => by
    have h0 : Fin.last (K * 0) = (0 : Fin (K * 0 + 1)) := Fin.ext (by simp)
    rw [h0, applySeq_zero]
    exact congrArg Φ (Fin.ext (by simp))
  | r + 1, B, Φ, hΦ => by
    unfold concatBlocks
    change applySeq (Fin.addCases (concatBlocks K fun t ↦ B t.castSucc) (B (Fin.last r)))
      (Φ 0) (Fin.last (K * r + K)) = Φ (Fin.last (r + 1))
    rw [applySeq_addCases_last]
    have h0 : ((0 : Fin (r + 1)).castSucc : Fin (r + 2)) = 0 := Fin.ext rfl
    have ih := applySeq_concatBlocks_last K (fun t : Fin r ↦ B t.castSucc)
      (fun s : Fin (r + 1) ↦ Φ s.castSucc) (fun t ↦ by
        have hsc : t.castSucc.succ = t.succ.castSucc := Fin.ext rfl
        rw [← hsc]
        exact hΦ t.castSucc)
    rw [h0] at ih
    rw [ih, ← compSeq_apply]
    have h2 : (Fin.last r).succ = Fin.last (r + 1) := Fin.ext rfl
    rw [← h2]
    exact hΦ (Fin.last r)

private lemma tensorState_sum_right {n m : ℕ} {ι : Type*} (S : Finset ι)
    (ψ : Qubits n) (f : ι → Qubits m) :
    tensorState ψ (∑ s ∈ S, f s) = ∑ s ∈ S, tensorState ψ (f s) := by
  ext z
  simp [WithLp.ofLp_sum, Finset.mul_sum]

private noncomputable def historyStage (C : TwoLocalCircuit) (ψ₀ : Qubits C.numQubits)
    (r : ℕ) (hr : r ≤ C.gates.length) : Qubits (C.numQubits + C.gates.length) :=
  ((1 / √((C.gates.length : ℝ) + 1) : ℝ) : ℂ) •
    ∑ s : Fin (C.gates.length + 1),
      tensorState (circuitPrefixOp C ⟨min s.val r, by omega⟩ ψ₀)
        (ket (unaryClock C.gates.length s))

private lemma ctrlStepOp_historyStage (C : TwoLocalCircuit) (ψ₀ : Qubits C.numQubits)
    (t : Fin C.gates.length) :
    ctrlStepOp C t (historyStage C ψ₀ t.val (Nat.le_of_lt t.isLt)) =
      historyStage C ψ₀ (t.val + 1) t.isLt := by
  rw [historyStage, historyStage, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ctrlStepOp_tensorState_ket, unaryClock_apply]
  by_cases hlt : t.val < s.val
  · simp only [hlt, decide_true, ↓reduceIte]
    have hmin0 : (⟨min s.val t.val, by omega⟩ : Fin (C.gates.length + 1)) = t.castSucc :=
      Fin.ext (Nat.min_eq_right (Nat.le_of_lt hlt))
    have hmin1 : (⟨min s.val (t.val + 1), by omega⟩ : Fin (C.gates.length + 1)) = t.succ :=
      Fin.ext (Nat.min_eq_right hlt)
    rw [hmin0, hmin1, circuitPrefixOp_succ, LinearMap.comp_apply]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hs_le : s.val ≤ t.val := Nat.not_lt.mp hlt
    have hmin : (⟨min s.val t.val, by omega⟩ : Fin (C.gates.length + 1)) =
        ⟨min s.val (t.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; rw [Nat.min_eq_left hs_le, Nat.min_eq_left (Nat.le_succ_of_le hs_le)])
    rw [hmin]

/-- **2-Local History-State Preparation**: if `ψ₀` is preparable from `|0^n⟩` by `p` two-local
unitaries and each clock-controlled circuit step `ctrlStepOp C t` decomposes into `K` two-local
unitaries, then `historyState C ψ₀` is preparable from `|0^{n+m}⟩` by `p + m + K * m` two-local
unitaries. -/
theorem exists_applySeq_historyState (C : TwoLocalCircuit) (ψ₀ : Qubits C.numQubits)
    {p K : ℕ} (U_init : Fin p → (Qubits C.numQubits →ₗ[ℂ] Qubits C.numQubits))
    (hU_init : ∀ i, IsLocalUnitary 2 (U_init i))
    (hψ₀ : applySeq U_init (ket fun _ ↦ false) (Fin.last p) = ψ₀)
    (V_step : Fin C.gates.length → Fin K →
      (Qubits (C.numQubits + C.gates.length) →ₗ[ℂ] Qubits (C.numQubits + C.gates.length)))
    (hV_local : ∀ t j, IsLocalUnitary 2 (V_step t j))
    (hV_comp : ∀ t, compSeq (V_step t) = ctrlStepOp C t) :
    ∃ W : Fin (p + C.gates.length + K * C.gates.length) →
        (Qubits (C.numQubits + C.gates.length) →ₗ[ℂ] Qubits (C.numQubits + C.gates.length)),
      (∀ i, IsLocalUnitary 2 (W i)) ∧
      applySeq W (ket fun _ ↦ false)
        (Fin.last (p + C.gates.length + K * C.gates.length)) = historyState C ψ₀ := by
  let n := C.numQubits
  let m := C.gates.length
  let W₁ : Fin p → (Qubits (n + m) →ₗ[ℂ] Qubits (n + m)) :=
    fun i ↦ tensorOp (U_init i) LinearMap.id
  let W₂ : Fin m → (Qubits (n + m) →ₗ[ℂ] Qubits (n + m)) :=
    fun k ↦ tensorOp LinearMap.id (clockLadderStep m k)
  let W₃ : Fin (K * m) → (Qubits (n + m) →ₗ[ℂ] Qubits (n + m)) :=
    concatBlocks K V_step
  refine ⟨Fin.addCases (Fin.addCases W₁ W₂) W₃, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i₁₂ ↦ ?_) (fun i₃ ↦ ?_) i
    · dsimp only
      rw [Fin.addCases_left]
      refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i₁₂
      · rw [Fin.addCases_left]
        exact isLocalUnitary_tensorOp_left (hU_init i₁)
      · rw [Fin.addCases_right]
        exact isLocalUnitary_tensorOp_right (clockLadderStep_isLocalUnitary m i₂)
    · dsimp only
      rw [Fin.addCases_right]
      exact concatBlocks_prop K V_step hV_local i₃
  · rw [applySeq_addCases_last, applySeq_addCases_last]
    have hket0 : (ket (fun _ : Fin (n + m) ↦ false) : Qubits (n + m)) =
        tensorState (ket fun _ ↦ false) (ket fun _ ↦ false) := by
      rw [tensorState_ket]
      congr 1
      ext r
      exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) r
    have hstage1 : ∀ i : Fin (p + 1),
        applySeq W₁ (tensorState (ket fun _ ↦ false) (ket fun _ ↦ false)) i =
          tensorState (applySeq U_init (ket fun _ ↦ false) i) (ket fun _ ↦ false) := by
      intro i
      refine Fin.induction ?_ ?_ i
      · rw [applySeq_zero, applySeq_zero]
      · intro j ih
        rw [applySeq_succ, ih, tensorOp_tensorState, LinearMap.id_apply, applySeq_succ]
    have hstage2 : ∀ i : Fin (m + 1),
        applySeq W₂ (tensorState ψ₀ (ket fun _ ↦ false)) i =
          tensorState ψ₀ (clockStage m i.val (Nat.le_of_lt_succ i.isLt)) := by
      intro i
      refine Fin.induction ?_ ?_ i
      · simp [clockStage_zero]
      · intro j ih
        rw [applySeq_succ, ih, tensorOp_tensorState, LinearMap.id_apply]
        exact congrArg (tensorState ψ₀) (clockLadderStep_clockStage m j)
    rw [hket0, hstage1 (Fin.last p), hψ₀, hstage2 (Fin.last m)]
    have h2_out : tensorState ψ₀
          (clockStage m (Fin.last m).val (Nat.le_of_lt_succ (Fin.last m).isLt)) =
        historyStage C ψ₀ 0 (Nat.zero_le m) := by
      change tensorState ψ₀ (clockStage m m le_rfl) = _
      rw [clockStage_last, tensorState_smul_right, tensorState_sum_right, historyStage]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have h0 : (⟨min s.val 0, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (Nat.min_zero s.val)
      rw [h0, circuitPrefixOp_zero, LinearMap.id_apply]
    rw [h2_out]
    have hstage3 := applySeq_concatBlocks_last K V_step
      (fun r : Fin (m + 1) ↦ historyStage C ψ₀ r.val (Nat.le_of_lt_succ r.isLt))
      (fun t ↦ by
        rw [hV_comp t]
        exact ctrlStepOp_historyStage C ψ₀ t)
    have h0_eq : historyStage C ψ₀ (0 : Fin (m + 1)).val
        (Nat.le_of_lt_succ (0 : Fin (m + 1)).isLt) = historyStage C ψ₀ 0 (Nat.zero_le m) := rfl
    rw [← h0_eq, hstage3]
    change historyStage C ψ₀ m le_rfl = historyState C ψ₀
    rw [historyStage, historyState_eq_smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs_eq : (⟨min s.val m, by omega⟩ : Fin (m + 1)) = s :=
      Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ s.isLt))
    rw [hs_eq]

end PaperLib.Quantum
