module

public import PaperLib.Algebra.TemperleyLieb.SpinPlanarProjection

/-!
# Spin Cap-Contractions, Choi Composition, and Haar Moment Positivity

Planar Frobenius-reciprocity cap-contractions, flat identity boxes, Choi composition, right-box
product intertwining, and truncated Haar moment positivity for spin planar subalgebras
`Q : SpinPlanarSubalgebra N`:

1. **Cyclic shifts and middle cap-contractions (`spinCapContract`, `iterMidCap`)**:
   - Arbitrary cyclic index shifts via powers of `ElemSpinTangle.rotate`, elementary cap-contraction
     `spinCapContract`, interior cap-contraction, and iterated middle contraction `iterMidCap`.
2. **Flat units, Choi composition, and box-product intertwining (`spinFlatUnit`, `spinChoiComp`)**:
   - Flat `2k`-box units `spinFlatUnit N k ∈ Q.space (k + k)`, Choi composition closure
     `spinChoiComp_mem`, right-box product intertwining `spinProj_boxProduct_right`, and the
     fixed-point Haar moment identity `sum_spinHaarKernel_append_of_mem`.
3. **Choi–Haar moment positivity (`re_sum_spinHaarKernel_append_nonneg`)**:
   - Realization of degree-bounded planar intertwiners as a finite-dimensional matrix
     $*$-subalgebra and nonnegativity of the truncated Haar square pairing via
     `re_quad_matCondExpect_conjTranspose_mul_self_nonneg`.

## Main declarations

* `PlanarAlgebra.spinCapContract`, `PlanarAlgebra.eval_spinCapContract_apply`
* `PlanarAlgebra.iterMidCap`, `PlanarAlgebra.iterMidCap_mem`
* `PlanarAlgebra.spinFlatUnit`, `PlanarAlgebra.spinFlatUnit_mem`
* `PlanarAlgebra.spinChoiComp`, `PlanarAlgebra.spinChoiComp_mem`
* `PlanarAlgebra.spinProj_boxProduct_right`, `PlanarAlgebra.sum_spinHaarKernel_append_of_mem`
* `PlanarAlgebra.re_sum_spinHaarKernel_append_nonneg`
-/

public section

open Finset PaperLib.PlanarAlgebra
open scoped Matrix

namespace PlanarAlgebra

private theorem ite_true_of {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_false_of {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := by
  simp [h]

private theorem dite_true_of {α : Sort*} {p : Prop} [Decidable p] (h : p)
    {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = a h := by
  simp [h]

private theorem dite_false_of {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p)
    {a : p → α} {b : ¬ p → α} :
    (if hp : p then a hp else b hp) = b h := by
  simp [h]

section CapContractionsAndChoiPositivity

private def castSpinBox {N m₁ m₂ : ℕ} (h : m₁ = m₂) (x : SpinBox N m₂) : SpinBox N m₁ :=
  fun i ↦ x (i ∘ Fin.cast h.symm)

private theorem castSpinBox_mem {N m₁ m₂ : ℕ} (Q : SpinPlanarSubalgebra N) (h : m₁ = m₂)
    {x : SpinBox N m₂} (hx : x ∈ Q.space m₂) :
    castSpinBox h x ∈ Q.space m₁ := by
  subst h
  exact hx

private noncomputable def rotatePow (k : ℕ) : ℕ → ElemSpinTangle k k
  | 0 => .id k
  | t + 1 => .comp (.rotate k) (rotatePow k t)

private def cycIdx {n : ℕ} (hn : 0 < n) (s : ℕ) (r : Fin n) : Fin n :=
  ⟨(r.1 + s) % n, Nat.mod_lt _ hn⟩

private theorem cycShift_mem {N n : ℕ} (Q : SpinPlanarSubalgebra N) (hn : 0 < n) (s : ℕ)
    {x : SpinBox N n} (hx : x ∈ Q.space n) :
    (fun j : Fin n → Fin N ↦ x (j ∘ cycIdx hn s)) ∈ Q.space n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hshift1 : ∀ (r : Fin (m + 1)) (j : Fin (m + 1) → Fin N),
      Fin.cons (α := fun _ ↦ Fin N) (j (Fin.last m)) (Fin.init j) r =
        j (cycIdx hn m r) := by
    intro r j
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨c, rfl⟩
    · simp only [Fin.cons_zero (α := fun _ ↦ Fin N), cycIdx, Fin.val_zero, zero_add,
        Nat.mod_eq_of_lt (by omega : m < m + 1)]
      rfl
    · simp only [Fin.cons_succ, Fin.init, cycIdx]
      have hmod : (c.1 + 1 + m) % (m + 1) = c.1 := by
        have heq : c.1 + 1 + m = c.1 + (m + 1) := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : c.1 < m + 1)]
      congr 1
      exact Fin.ext hmod.symm
  have hpow : ∀ (t : ℕ) (y : SpinBox N (m + 1)),
      (rotatePow (m + 1) t).eval N y =
        fun j ↦ y (j ∘ cycIdx hn (t * m)) := by
    intro t
    induction t with
    | zero =>
      intro y
      ext j
      simp only [rotatePow, ElemSpinTangle.eval_id, LinearMap.id_apply, zero_mul]
      congr 1
      funext r
      dsimp only [Function.comp_apply, cycIdx]
      congr 1
      exact Fin.ext (by simp [Nat.mod_eq_of_lt r.2])
    | succ t ih =>
      intro y
      ext j
      rw [rotatePow, ElemSpinTangle.eval_comp, LinearMap.comp_apply,
        ElemSpinTangle.eval_rotate, spinRotate_succ_apply, ih]
      dsimp only
      congr 1
      funext r
      dsimp only [Function.comp_apply]
      rw [hshift1 (cycIdx hn (t * m) r) j]
      dsimp only [cycIdx]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod]
      congr 1
      ring
  have hmem := Q.tangle_mem (rotatePow (m + 1) (s * m)) hx
  rw [hpow] at hmem
  have heq : (fun j : Fin (m + 1) → Fin N ↦ x (j ∘ cycIdx hn (s * m * m))) =
      fun j ↦ x (j ∘ cycIdx hn s) := by
    ext j
    congr 1
    funext r
    dsimp only [Function.comp_apply, cycIdx]
    congr 1
    apply Fin.ext
    dsimp only
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · rw [Nat.mod_one, Nat.mod_one]
    · have hmm : m * m = (m - 1) * (m + 1) + 1 := by
        zify [hm_pos]
        ring
      have hmul : r.1 + s * m * m = (r.1 + s) + s * (m - 1) * (m + 1) := by
        calc r.1 + s * m * m = r.1 + s * (m * m) := by ring
          _ = r.1 + s * ((m - 1) * (m + 1) + 1) := by rw [hmm]
          _ = (r.1 + s) + s * (m - 1) * (m + 1) := by ring
      rw [hmul, Nat.add_mul_mod_self_right]
  rwa [← heq]

/-- Elementary spin cap-contraction tangle `spinCapContract m : ElemSpinTangle (m + 2) m`
composing `diagContract m` with `sumContract m`. -/
def spinCapContract (m : ℕ) : ElemSpinTangle (m + 2) m :=
  .comp (.sumContract m) (.diagContract m)

/-- Pointwise evaluation formula for `PlanarAlgebra.spinCapContract`. -/
@[simp]
theorem eval_spinCapContract_apply (N m : ℕ) (w : SpinBox N (m + 2)) (u : Fin m → Fin N) :
    (spinCapContract m).eval N w u = ∑ s : Fin N, w (Fin.snoc (Fin.snoc u s) s) := by
  rw [spinCapContract, ElemSpinTangle.eval_comp, LinearMap.comp_apply,
    ElemSpinTangle.eval_sumContract, spinSumContract_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ElemSpinTangle.eval_diagContract, spinDiagContract_apply,
    Fin.snoc_last (α := fun _ ↦ Fin N)]

private def midInsert {N : ℕ} (p q : ℕ) (u : Fin (p + q) → Fin N) (a b : Fin N)
    (t : Fin (p + 2 + q)) : Fin N :=
  if _ : t.1 < p then u ⟨t.1, by omega⟩
  else if _ : t.1 = p then a
  else if _ : t.1 = p + 1 then b
  else u ⟨t.1 - 2, by omega⟩

private noncomputable def spinMidCap {N : ℕ} (p q : ℕ) (w : SpinBox N (p + 2 + q)) :
    SpinBox N (p + q) :=
  fun u ↦ ∑ s : Fin N, w (midInsert p q u s s)

private theorem snoc_snoc_val {N m : ℕ} (v : Fin m → Fin N) (a b : Fin N) (idx : Fin (m + 2)) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.snoc (α := fun _ ↦ Fin N) v a) b idx =
      if h₁ : idx.1 < m then v ⟨idx.1, h₁⟩
      else if idx.1 = m then a else b := by
  by_cases h₁ : idx.1 < m
  · rw [dite_true_of h₁]
    have hidx : idx = Fin.castSucc (Fin.castSucc ⟨idx.1, h₁⟩) := Fin.ext rfl
    conv_lhs =>
      rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ Fin N), Fin.snoc_castSucc (α := fun _ ↦ Fin N)]
  · rw [dite_false_of h₁]
    by_cases h₂ : idx.1 = m
    · rw [ite_true_of h₂]
      have hidx : idx = Fin.castSucc (Fin.last m) := Fin.ext h₂
      rw [hidx, Fin.snoc_castSucc (α := fun _ ↦ Fin N), Fin.snoc_last (α := fun _ ↦ Fin N)]
    · rw [ite_false_of h₂]
      have hidx : idx = Fin.last (m + 1) := by
        apply Fin.ext
        dsimp only [Fin.last]
        omega
      rw [hidx, Fin.snoc_last (α := fun _ ↦ Fin N)]

private theorem spinMidCap_mem {N : ℕ} (Q : SpinPlanarSubalgebra N) (p q : ℕ)
    {w : SpinBox N (p + 2 + q)} (hw : w ∈ Q.space (p + 2 + q)) :
    spinMidCap p q w ∈ Q.space (p + q) := by
  have hn : 0 < p + 2 + q := by omega
  have hw₁ : (fun j : Fin (p + 2 + q) → Fin N ↦ w (j ∘ cycIdx hn q)) ∈
      Q.space (p + 2 + q) := cycShift_mem Q hn q hw
  have hw₂ : (spinCapContract (q + p)).eval N
      (castSpinBox (by omega : (q + p) + 2 = p + 2 + q)
        (fun j ↦ w (j ∘ cycIdx hn q))) ∈ Q.space (q + p) :=
    Q.tangle_mem (spinCapContract (q + p)) (castSpinBox_mem Q _ hw₁)
  rcases Nat.eq_zero_or_pos (q + p) with hqp0 | hqp_pos
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0
    subst hq0
    have heq : spinMidCap 0 0 w =
        (spinCapContract 0).eval N
          (castSpinBox rfl (fun j : Fin 2 → Fin N ↦ w (j ∘ cycIdx hn 0))) := by
      ext u
      rw [spinMidCap, eval_spinCapContract_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      funext t
      dsimp only [midInsert, castSpinBox, Function.comp_apply, cycIdx, Fin.cast]
      rw [snoc_snoc_val]
      dsimp only
      by_cases ht0 : t.1 = 0
      · simp [ht0]
      · have ht1 : t.1 = 1 := by omega
        simp [ht1]
    rwa [heq]
  · have hw₃ := castSpinBox_mem Q (by omega : p + q = q + p) (cycShift_mem Q hqp_pos p hw₂)
    have heq : spinMidCap p q w =
        castSpinBox (by omega : p + q = q + p)
          (fun u ↦ (spinCapContract (q + p)).eval N
            (castSpinBox (by omega : (q + p) + 2 = p + 2 + q)
              (fun j ↦ w (j ∘ cycIdx hn q))) (u ∘ cycIdx hqp_pos p)) := by
      ext u
      dsimp only [spinMidCap, castSpinBox, Function.comp_apply]
      rw [eval_spinCapContract_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      funext t
      dsimp only [midInsert, castSpinBox, cycIdx, Fin.cast, Function.comp_apply]
      rw [snoc_snoc_val]
      dsimp only
      by_cases h₁ : t.1 < p
      · have hm1 : (t.1 + q) % (p + 2 + q) = q + t.1 := by
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hlt_qp : (t.1 + q) % (p + 2 + q) < q + p := by omega
        rw [dite_true_of h₁, dite_true_of hlt_qp]
        dsimp only [Function.comp_apply]
        congr 1
        apply Fin.ext
        dsimp only [cycIdx, Fin.cast]
        rw [hm1]
        have hm2 : q + t.1 + p = t.1 + (q + p) := by omega
        rw [hm2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [dite_false_of h₁]
        by_cases h₂ : t.1 = p
        · have hm1 : (t.1 + q) % (p + 2 + q) = q + p := by
            rw [Nat.mod_eq_of_lt (by omega)]
            omega
          have hnot : ¬ (t.1 + q) % (p + 2 + q) < q + p := by omega
          rw [dite_true_of h₂, dite_false_of hnot, ite_true_of hm1]
        · rw [dite_false_of h₂]
          by_cases h₃ : t.1 = p + 1
          · have hm1 : (t.1 + q) % (p + 2 + q) = q + p + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)]
              omega
            have hnot : ¬ (t.1 + q) % (p + 2 + q) < q + p := by omega
            have hne : (t.1 + q) % (p + 2 + q) ≠ q + p := by omega
            rw [dite_true_of h₃, dite_false_of hnot, ite_false_of hne]
          · have hm1 : (t.1 + q) % (p + 2 + q) = t.1 - p - 2 := by
              have hval : t.1 + q = (t.1 - p - 2) + (p + 2 + q) := by omega
              rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hlt_qp : (t.1 + q) % (p + 2 + q) < q + p := by omega
            rw [dite_false_of h₃, dite_true_of hlt_qp]
            dsimp only [Function.comp_apply]
            congr 1
            apply Fin.ext
            dsimp only [cycIdx, Fin.cast]
            rw [hm1, Nat.mod_eq_of_lt (by omega)]
            omega
    rwa [heq]

/-- Iterated `m`-fold middle cap-contraction sending `SpinBox N ((p + m) + (m + q))` to
`SpinBox N (p + q)`. -/
noncomputable def iterMidCap {N : ℕ} (p q : ℕ) :
    ∀ m : ℕ, SpinBox N ((p + m) + (m + q)) → SpinBox N (p + q)
  | 0, w => castSpinBox (by omega) w
  | m + 1, w =>
    iterMidCap p q m
      (castSpinBox (by omega : (p + m) + (m + q) = (p + m) + (m + q))
        (spinMidCap (p + m) (m + q)
          (castSpinBox (by omega : (p + m) + 2 + (m + q) = (p + (m + 1)) + ((m + 1) + q)) w)))

/-- `iterMidCap p q m` maps `Q.space ((p + m) + (m + q))` into `Q.space (p + q)`. -/
theorem iterMidCap_mem {N : ℕ} (Q : SpinPlanarSubalgebra N) (p q : ℕ) :
    ∀ (m : ℕ) {w : SpinBox N ((p + m) + (m + q))},
      w ∈ Q.space ((p + m) + (m + q)) → iterMidCap p q m w ∈ Q.space (p + q)
  | 0, _, hw => castSpinBox_mem Q _ hw
  | m + 1, _, hw =>
    iterMidCap_mem Q p q m
      (castSpinBox_mem Q _ (spinMidCap_mem Q (p + m) (m + q) (castSpinBox_mem Q _ hw)))

private def fourWayTuple {N p m q : ℕ} (uL : Fin p → Fin N) (b : Fin m → Fin N)
    (uR : Fin q → Fin N) (t : Fin ((p + m) + (m + q))) : Fin N :=
  if h₁ : t.1 < p then uL ⟨t.1, h₁⟩
  else if _ : t.1 < p + m then b ⟨p + m - 1 - t.1, by omega⟩
  else if _ : t.1 < p + m + m then b ⟨t.1 - (p + m), by omega⟩
  else uR ⟨t.1 - (p + m + m), by omega⟩

private theorem iterMidCap_apply_append {N p q : ℕ} :
    ∀ (m : ℕ) (w : SpinBox N ((p + m) + (m + q))) (uL : Fin p → Fin N) (uR : Fin q → Fin N),
      iterMidCap p q m w (Fin.append uL uR) =
        ∑ b : Fin m → Fin N, w (fourWayTuple uL b uR)
  | 0, w, uL, uR => by
    dsimp only [iterMidCap, castSpinBox]
    rw [Fintype.sum_eq_single Fin.elim0]
    · congr 1
      funext t
      dsimp only [Function.comp_apply, Fin.cast, fourWayTuple]
      by_cases h₁ : t.1 < p
      · rw [dite_true_of h₁]
        change Fin.append uL uR (Fin.castAdd q ⟨t.1, h₁⟩) = uL ⟨t.1, h₁⟩
        exact Fin.append_left uL uR ⟨t.1, h₁⟩
      · have hnot2 : ¬ t.1 < p + 0 := h₁
        have hnot3 : ¬ t.1 < p + 0 + 0 := h₁
        rw [dite_false_of h₁, dite_false_of hnot2, dite_false_of hnot3]
        have hidx : (⟨t.1, by omega⟩ : Fin (p + q)) = Fin.natAdd p ⟨t.1 - p, by omega⟩ := by
          apply Fin.ext
          simp only [Fin.val_natAdd]
          omega
        change Fin.append uL uR ⟨t.1, _⟩ = uR ⟨t.1 - (p + 0 + 0), _⟩
        rw [hidx, Fin.append_right]
        congr 1
    · intro b hb
      exact (hb (Subsingleton.elim b Fin.elim0)).elim
  | m + 1, w, uL, uR => by
    dsimp only [iterMidCap]
    rw [iterMidCap_apply_append m]
    dsimp only [castSpinBox, spinMidCap, Function.comp_apply, Fin.cast]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    let e : (Fin N × (Fin m → Fin N)) ≃ (Fin (m + 1) → Fin N) :=
      { toFun := fun pair ↦ Fin.cons pair.1 pair.2
        invFun := fun b ↦ (b 0, Fin.tail b)
        left_inv := fun ⟨s, b'⟩ ↦
          Prod.ext (Fin.cons_zero (α := fun _ ↦ Fin N) s b')
            (Fin.tail_cons (α := fun _ ↦ Fin N) s b')
        right_inv := fun b ↦ Fin.cons_self_tail b }
    refine Fintype.sum_equiv e _ _ fun ⟨s, b'⟩ ↦ ?_
    congr 1
    funext t
    dsimp only [midInsert, fourWayTuple, e, Equiv.coe_fn_mk, Function.comp_apply, Fin.cast]
    by_cases h₁ : t.1 < p + m
    · rw [dite_true_of h₁]
      by_cases hp : t.1 < p
      · rw [dite_true_of hp, dite_true_of hp]
      · have hpm1 : t.1 < p + (m + 1) := by omega
        rw [dite_false_of hp, dite_true_of h₁, dite_false_of hp, dite_true_of hpm1]
        have hpos : 0 < p + (m + 1) - 1 - t.1 := by omega
        rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨c, hc⟩
        have hfin : (⟨p + (m + 1) - 1 - t.1, by omega⟩ : Fin (m + 1)) =
            Fin.succ ⟨c, by omega⟩ := Fin.ext hc
        rw [hfin, Fin.cons_succ]
        congr 1
        apply Fin.ext
        dsimp only
        omega
    · rw [dite_false_of h₁]
      by_cases h₂ : t.1 = p + m
      · have hnotp : ¬ t.1 < p := by omega
        have hpm1 : t.1 < p + (m + 1) := by omega
        rw [dite_true_of h₂, dite_false_of hnotp, dite_true_of hpm1]
        have hfin : (⟨p + (m + 1) - 1 - t.1, by omega⟩ : Fin (m + 1)) = 0 := by
          apply Fin.ext
          dsimp only [Fin.val_zero]
          omega
        rw [hfin, Fin.cons_zero (α := fun _ ↦ Fin N)]
      · rw [dite_false_of h₂]
        by_cases h₃ : t.1 = p + m + 1
        · have hnotp : ¬ t.1 < p := by omega
          have hnotpm1 : ¬ t.1 < p + (m + 1) := by omega
          have hpm2 : t.1 < p + (m + 1) + (m + 1) := by omega
          rw [dite_true_of h₃, dite_false_of hnotp, dite_false_of hnotpm1, dite_true_of hpm2]
          have hfin : (⟨t.1 - (p + (m + 1)), by omega⟩ : Fin (m + 1)) = 0 := by
            apply Fin.ext
            dsimp only [Fin.val_zero]
            omega
          rw [hfin, Fin.cons_zero (α := fun _ ↦ Fin N)]
        · rw [dite_false_of h₃]
          have hnotp : ¬ t.1 - 2 < p := by omega
          have hnotpm : ¬ t.1 - 2 < p + m := by omega
          have hnotp' : ¬ t.1 < p := by omega
          have hnotpm1 : ¬ t.1 < p + (m + 1) := by omega
          rw [dite_false_of hnotp, dite_false_of hnotpm, dite_false_of hnotp',
            dite_false_of hnotpm1]
          by_cases h₄ : t.1 - 2 < p + m + m
          · have hpm2 : t.1 < p + (m + 1) + (m + 1) := by omega
            rw [dite_true_of h₄, dite_true_of hpm2]
            have hfin : (⟨t.1 - (p + (m + 1)), by omega⟩ : Fin (m + 1)) =
                Fin.succ ⟨t.1 - 2 - (p + m), by omega⟩ := by
              apply Fin.ext
              dsimp only [Fin.val_succ]
              omega
            rw [hfin, Fin.cons_succ]
          · have hnotpm2 : ¬ t.1 < p + (m + 1) + (m + 1) := by omega
            rw [dite_false_of h₄, dite_false_of hnotpm2]
            congr 1
            apply Fin.ext
            dsimp only
            omega

/-- Flat `2k`-box identity element `spinFlatUnit N k : SpinBox N (k + k)` equal to `1` on
`Fin.append (a ∘ Fin.rev) b` iff `a = b`. -/
def spinFlatUnit (N k : ℕ) : SpinBox N (k + k) :=
  fun w ↦
    if ∀ r : Fin k, w ⟨k - 1 - r.1, by omega⟩ = w ⟨k + r.1, by omega⟩
    then 1 else 0

private theorem spinUnit_two_eq_ite {N : ℕ} (j : Fin 2 → Fin N) :
    spinUnit N 2 j = if j 0 = j 1 then 1 else 0 := by
  have hiff : (∀ c : Fin 2, spinPortMatrix j 0 c = spinPortMatrix j 1 c) ↔ j 0 = j 1 := by
    rw [Fin.forall_fin_two]
    simp only [spinPortMatrix_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩
  rw [spinUnit_apply]
  by_cases h : j 0 = j 1
  · rw [ite_true_of (hiff.mpr h), ite_true_of h]
  · rw [ite_false_of (mt hiff.mp h), ite_false_of h]

/-- `spinFlatUnit N k` belongs to `Q.space (k + k)` for every `Q : SpinPlanarSubalgebra N`. -/
theorem spinFlatUnit_mem {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    ∀ k : ℕ, spinFlatUnit N k ∈ Q.space (k + k)
  | 0 => by
    have heq : spinFlatUnit N 0 = spinUnit N 0 := by
      ext w
      dsimp only [spinFlatUnit]
      rw [spinUnit_apply, ite_true_of (fun r ↦ Fin.elim0 r),
        ite_true_of (fun c ↦ Fin.elim0 c)]
    rw [heq]
    exact Q.unit0_mem
  | m + 1 => by
    have hprod := castSpinBox_mem Q (by omega : (m + m) + 2 = 2 + (m + m))
      (Q.boxProduct_mem Q.unit2_mem (spinFlatUnit_mem Q m))
    have hrot := Q.tangle_mem (.rotate ((m + m) + 2)) hprod
    have hcast := castSpinBox_mem Q (by omega : (m + 1) + (m + 1) = (m + m) + 2) hrot
    have heq : spinFlatUnit N (m + 1) =
        castSpinBox (by omega : (m + 1) + (m + 1) = (m + m) + 2)
          ((ElemSpinTangle.rotate ((m + m) + 2)).eval N
            (castSpinBox (by omega : (m + m) + 2 = 2 + (m + m))
              (spinBoxProduct N 2 (m + m) (spinUnit N 2) (spinFlatUnit N m)))) := by
      ext w
      dsimp only [spinFlatUnit, castSpinBox, Function.comp_apply]
      rw [ElemSpinTangle.eval_rotate, spinRotate_succ_apply]
      dsimp only [castSpinBox, Function.comp_apply]
      rw [spinBoxProduct_apply, spinUnit_two_eq_ite]
      let w0 : Fin ((m + m) + 2) → Fin N :=
        w ∘ Fin.cast (by omega : (m + m) + 2 = (m + 1) + (m + 1))
      let w' : Fin (2 + (m + m)) → Fin N :=
        Fin.cons (w0 (Fin.last ((m + m) + 1))) (Fin.init w0) ∘
          Fin.cast (by omega : 2 + (m + m) = (m + m) + 2)
      have hw'0 : w' (Fin.castAdd (m + m) 0) = w ⟨2 * m + 1, by omega⟩ := by
        dsimp only [w', w0, Function.comp_apply, Fin.cast]
        have h0 : (⟨(Fin.castAdd (m + m) (0 : Fin 2)).1, by omega⟩ : Fin ((m + m) + 2)) = 0 :=
          Fin.ext rfl
        rw [h0, Fin.cons_zero (α := fun _ ↦ Fin N)]
        congr 1
        apply Fin.ext
        dsimp only [Fin.last]
        omega
      have hw'1 : w' (Fin.castAdd (m + m) 1) = w ⟨0, by omega⟩ := by
        dsimp only [w', w0, Function.comp_apply, Fin.cast]
        have h1 : (⟨(Fin.castAdd (m + m) (1 : Fin 2)).1, by omega⟩ : Fin ((m + m) + 2)) =
            Fin.succ 0 := Fin.ext rfl
        rw [h1, Fin.cons_succ]
        rfl
      have hw'nat : ∀ t : Fin (m + m), w' (Fin.natAdd 2 t) = w ⟨t.1 + 1, by omega⟩ := by
        intro t
        dsimp only [w', w0, Function.comp_apply, Fin.cast]
        have hidx : (⟨(Fin.natAdd 2 t).1, by omega⟩ : Fin ((m + m) + 2)) =
            Fin.succ ⟨t.1 + 1, by omega⟩ := by
          apply Fin.ext
          simp only [Fin.val_natAdd, Fin.val_succ]
          omega
        rw [hidx, Fin.cons_succ]
        rfl
      change _ = (if w' (Fin.castAdd (m + m) 0) = w' (Fin.castAdd (m + m) 1) then (1 : ℂ) else 0) *
        (if ∀ r : Fin m, w' (Fin.natAdd 2 ⟨m - 1 - r.1, by omega⟩) =
            w' (Fin.natAdd 2 ⟨m + r.1, by omega⟩) then 1 else 0)
      rw [hw'0, hw'1]
      simp_rw [hw'nat]
      have hiff :
          (∀ r : Fin (m + 1),
            w ⟨m + 1 - 1 - r.1, by omega⟩ = w ⟨m + 1 + r.1, by omega⟩) ↔
          (w ⟨2 * m + 1, by omega⟩ = w ⟨0, by omega⟩ ∧
            ∀ r : Fin m,
              w ⟨m - 1 - r.1 + 1, by omega⟩ = w ⟨m + r.1 + 1, by omega⟩) := by
        refine ⟨fun h ↦ ⟨?_, fun r ↦ ?_⟩, fun ⟨hlast, hmid⟩ r ↦ ?_⟩
        · have hm := h (Fin.last m)
          have e1 : (⟨m + 1 - 1 - (Fin.last m).1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
              ⟨0, by omega⟩ := by
            apply Fin.ext
            dsimp only [Fin.last]
            omega
          have e2 : (⟨m + 1 + (Fin.last m).1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
              ⟨2 * m + 1, by omega⟩ := by
            apply Fin.ext
            dsimp only [Fin.last]
            omega
          rw [e1, e2] at hm
          exact hm.symm
        · have hm := h ⟨r.1, by omega⟩
          have e1 : (⟨m + 1 - 1 - r.1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
              ⟨m - 1 - r.1 + 1, by omega⟩ := by
            apply Fin.ext
            dsimp only
            omega
          have e2 : (⟨m + 1 + r.1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
              ⟨m + r.1 + 1, by omega⟩ := by
            apply Fin.ext
            dsimp only
            omega
          rwa [e1, e2] at hm
        · by_cases hlt : r.1 < m
          · have hm := hmid ⟨r.1, hlt⟩
            have e1 : (⟨m + 1 - 1 - r.1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
                ⟨m - 1 - r.1 + 1, by omega⟩ := by
              apply Fin.ext
              dsimp only
              omega
            have e2 : (⟨m + 1 + r.1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
                ⟨m + r.1 + 1, by omega⟩ := by
              apply Fin.ext
              dsimp only
              omega
            rwa [e1, e2]
          · have e1 : (⟨m + 1 - 1 - r.1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
                ⟨0, by omega⟩ := by
              apply Fin.ext
              dsimp only
              omega
            have e2 : (⟨m + 1 + r.1, by omega⟩ : Fin ((m + 1) + (m + 1))) =
                ⟨2 * m + 1, by omega⟩ := by
              apply Fin.ext
              dsimp only
              omega
            rw [e1, e2]
            exact hlast.symm
      by_cases hall : ∀ r : Fin (m + 1),
          w ⟨m + 1 - 1 - r.1, by omega⟩ = w ⟨m + 1 + r.1, by omega⟩
      · rcases hiff.mp hall with ⟨h1, h2⟩
        rw [ite_true_of hall, ite_true_of h1, ite_true_of h2, mul_one]
      · rw [ite_false_of hall]
        by_cases h1 : w ⟨2 * m + 1, by omega⟩ = w ⟨0, by omega⟩
        · have hnot2 : ¬ ∀ r : Fin m,
              w ⟨m - 1 - r.1 + 1, by omega⟩ = w ⟨m + r.1 + 1, by omega⟩ :=
            fun h2 ↦ hall (hiff.mpr ⟨h1, h2⟩)
          rw [ite_true_of h1, ite_false_of hnot2, mul_zero]
        · rw [ite_false_of h1, zero_mul]
    rwa [heq]

/-- Choi composition `spinChoiComp y₁ y₂ : SpinBox N (k₁ + k₃)` contracting the middle `k₂` spins
of `y₁ ∈ SpinBox N (k₁ + k₂)` and `y₂ ∈ SpinBox N (k₂ + k₃)`. -/
noncomputable def spinChoiComp {N k₁ k₂ k₃ : ℕ} (y₁ : SpinBox N (k₁ + k₂))
    (y₂ : SpinBox N (k₂ + k₃)) : SpinBox N (k₁ + k₃) :=
  iterMidCap k₁ k₃ k₂ (spinBoxProduct N (k₁ + k₂) (k₂ + k₃) y₁ y₂)

/-- `spinChoiComp` preserves membership in `Q`. -/
theorem spinChoiComp_mem {N k₁ k₂ k₃ : ℕ} (Q : SpinPlanarSubalgebra N)
    {y₁ : SpinBox N (k₁ + k₂)} {y₂ : SpinBox N (k₂ + k₃)}
    (hy₁ : y₁ ∈ Q.space (k₁ + k₂)) (hy₂ : y₂ ∈ Q.space (k₂ + k₃)) :
    spinChoiComp y₁ y₂ ∈ Q.space (k₁ + k₃) :=
  iterMidCap_mem Q k₁ k₃ k₂ (Q.boxProduct_mem hy₁ hy₂)

private theorem spinChoiComp_apply_append {N k₁ k₂ k₃ : ℕ}
    (y₁ : SpinBox N (k₁ + k₂)) (y₂ : SpinBox N (k₂ + k₃))
    (a : Fin k₁ → Fin N) (c : Fin k₃ → Fin N) :
    spinChoiComp y₁ y₂ (Fin.append (a ∘ Fin.rev) c) =
      ∑ b : Fin k₂ → Fin N,
        y₁ (Fin.append (a ∘ Fin.rev) b) * y₂ (Fin.append (b ∘ Fin.rev) c) := by
  rw [spinChoiComp, iterMidCap_apply_append]
  let revEquiv : (Fin k₂ → Fin N) ≃ (Fin k₂ → Fin N) :=
    { toFun := fun b ↦ b ∘ Fin.rev
      invFun := fun b ↦ b ∘ Fin.rev
      left_inv := fun b ↦ by
        funext r
        simp
      right_inv := fun b ↦ by
        funext r
        simp }
  refine Fintype.sum_equiv revEquiv _ _ fun b ↦ ?_
  rw [spinBoxProduct_apply]
  congr 1
  · congr 1
    funext t
    have ht := t.2
    dsimp only [fourWayTuple, revEquiv, Fin.val_castAdd]
    by_cases h₁ : t.1 < k₁
    · rw [dite_true_of h₁]
      have hidx : t = Fin.castAdd k₂ ⟨t.1, h₁⟩ := Fin.ext rfl
      conv_rhs =>
        rw [hidx, Fin.append_left]
    · rw [dite_false_of h₁, dite_true_of ht]
      have hidx : t = Fin.natAdd k₁ ⟨t.1 - k₁, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      conv_rhs =>
        rw [hidx, Fin.append_right]
      change b ⟨k₁ + k₂ - 1 - t.1, _⟩ = b (Fin.rev ⟨t.1 - k₁, _⟩)
      congr 1
      apply Fin.ext
      dsimp only [Fin.rev]
      omega
  · congr 1
    funext s
    dsimp only [fourWayTuple, revEquiv, Fin.val_natAdd]
    have hnot1 : ¬ k₁ + k₂ + s.1 < k₁ := by omega
    have hnot2 : ¬ k₁ + k₂ + s.1 < k₁ + k₂ := by omega
    rw [dite_false_of hnot1, dite_false_of hnot2]
    by_cases h₃ : s.1 < k₂
    · have hlt3 : k₁ + k₂ + s.1 < k₁ + k₂ + k₂ := by omega
      rw [dite_true_of hlt3]
      have hidx : s = Fin.castAdd k₃ ⟨s.1, h₃⟩ := Fin.ext rfl
      conv_rhs =>
        rw [hidx, Fin.append_left]
      change b ⟨k₁ + k₂ + s.1 - (k₁ + k₂), _⟩ = b (Fin.rev (Fin.rev ⟨s.1, h₃⟩))
      rw [Fin.rev_rev]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have hnot3 : ¬ k₁ + k₂ + s.1 < k₁ + k₂ + k₂ := by omega
      rw [dite_false_of hnot3]
      have hidx : s = Fin.natAdd k₂ ⟨s.1 - k₂, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      conv_rhs =>
        rw [hidx, Fin.append_right]
      congr 1
      apply Fin.ext
      dsimp only
      omega

private noncomputable def boxRightAdjointFun {N m k : ℕ} (x : SpinBox N k)
    (z : SpinBox N (m + k)) : SpinBox N m :=
  castSpinBox (Nat.add_zero m).symm
    (spinChoiComp z (castSpinBox (Nat.add_zero k) (spinStar N k x)))

private theorem boxRightAdjointFun_apply {N m k : ℕ} (x : SpinBox N k)
    (z : SpinBox N (m + k)) (a : Fin m → Fin N) :
    boxRightAdjointFun x z a = ∑ i : Fin k → Fin N, z (Fin.append a i) * star (x i) := by
  have hrev_a : ((a ∘ Fin.rev) ∘ Fin.rev) = a := by
    funext t
    simp
  have ha_eq : (a ∘ Fin.cast ((Nat.add_zero m).symm).symm) =
      Fin.append ((a ∘ Fin.rev) ∘ Fin.rev) Fin.elim0 := by
    funext r
    rw [hrev_a]
    have hr : Fin.cast ((Nat.add_zero m).symm).symm r = Fin.castAdd 0 r := Fin.ext rfl
    change a (Fin.cast ((Nat.add_zero m).symm).symm r) = Fin.append a Fin.elim0 r
    rw [← Fin.append_left a Fin.elim0 (Fin.cast ((Nat.add_zero m).symm).symm r), hr]
    congr 1
  dsimp only [boxRightAdjointFun, castSpinBox]
  rw [ha_eq, spinChoiComp_apply_append, hrev_a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  dsimp only [castSpinBox]
  rw [spinStar_apply]
  congr 1
  congr 1
  funext r
  dsimp only [Function.comp_apply]
  have hcast : Fin.cast (Nat.add_zero k).symm (Fin.rev r) =
      Fin.castAdd 0 (Fin.rev r) := Fin.ext rfl
  change (Fin.append (i ∘ Fin.rev) Fin.elim0)
    (Fin.cast (Nat.add_zero k).symm (Fin.rev r)) = i r
  rw [hcast, Fin.append_left]
  simp

/-- **Right-box product intertwining theorem**: for every `x ∈ Q.space k` and `y : SpinBox N m`,
`spinProj Q (m + k) (y boxtimes x) = (spinProj Q m y) boxtimes x`. -/
theorem spinProj_boxProduct_right {N m k : ℕ} (Q : SpinPlanarSubalgebra N)
    {x : SpinBox N k} (hx : x ∈ Q.space k) (y : SpinBox N m) :
    spinProj Q (m + k) (spinBoxProduct N m k y x) =
      spinBoxProduct N m k (spinProj Q m y) x := by
  let S : SpinBox N m →ₗ[ℂ] SpinBox N (m + k) :=
    { toFun := fun u ↦ spinBoxProduct N m k u x
      map_add' := fun u₁ u₂ ↦ by
        ext j
        simp [spinBoxProduct_apply, add_mul]
      map_smul' := fun c u ↦ by
        ext j
        simp [spinBoxProduct_apply, mul_assoc] }
  let T : SpinBox N (m + k) →ₗ[ℂ] SpinBox N m :=
    { toFun := boxRightAdjointFun x
      map_add' := fun z₁ z₂ ↦ by
        ext a
        rw [boxRightAdjointFun_apply, Pi.add_apply, boxRightAdjointFun_apply,
          boxRightAdjointFun_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ add_mul _ _ _
      map_smul' := fun c z ↦ by
        ext a
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [boxRightAdjointFun_apply, boxRightAdjointFun_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_assoc c _ _ }
  have hadj : ∀ (z : SpinBox N (m + k)) (u : SpinBox N m),
      (∑ l : Fin (m + k) → Fin N, star (z l) * S u l) =
        ∑ a : Fin m → Fin N, star (T z a) * u a := by
    intro z u
    let appEquiv : ((Fin m → Fin N) × (Fin k → Fin N)) ≃ (Fin (m + k) → Fin N) :=
      { toFun := fun p ↦ Fin.append p.1 p.2
        invFun := fun l ↦ (fun r ↦ l (Fin.castAdd k r), fun s ↦ l (Fin.natAdd m s))
        left_inv := fun ⟨a, i⟩ ↦
          Prod.ext (funext fun r ↦ Fin.append_left a i r)
            (funext fun s ↦ Fin.append_right a i s)
        right_inv := fun l ↦ by
          funext t
          dsimp only
          by_cases hlt : t.1 < m
          · have ht' : t = Fin.castAdd k ⟨t.1, hlt⟩ := Fin.ext rfl
            rw [ht', Fin.append_left]
          · have ht' : t = Fin.natAdd m ⟨t.1 - m, by omega⟩ := by
              apply Fin.ext
              simp only [Fin.val_natAdd]
              omega
            rw [ht', Fin.append_right] }
    rw [← Fintype.sum_equiv appEquiv _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change _ = star (boxRightAdjointFun x z a) * u a
    rw [boxRightAdjointFun_apply, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [S, LinearMap.coe_mk, AddHom.coe_mk, appEquiv, Equiv.coe_fn_mk]
    rw [spinBoxProduct_apply]
    have hL : (fun r ↦ Fin.append a i (Fin.castAdd k r)) = a :=
      funext fun r ↦ Fin.append_left a i r
    have hR : (fun s ↦ Fin.append a i (Fin.natAdd m s)) = i :=
      funext fun s ↦ Fin.append_right a i s
    rw [hL, hR, star_mul, star_star]
    ring
  have hT_mem : ∀ z ∈ Q.space (m + k), T z ∈ Q.space m := by
    intro z hz
    change boxRightAdjointFun x z ∈ Q.space m
    exact castSpinBox_mem Q _
      (spinChoiComp_mem Q hz (castSpinBox_mem Q _ (Q.star_mem hx)))
  have hcomm := spinProj_comp_of_adjoint_pair Q S T hadj
    (fun u hu ↦ Q.boxProduct_mem hu hx) hT_mem
  exact LinearMap.congr_fun hcomm y

/-- **Fixed-point Haar moment identity**: for every `x ∈ Q.space k`, `a, b : Fin m → Fin N`, and
`j : Fin k → Fin N`, `∑ i, x i * H_{m+k}(append a j, append b i) = x j * H_m(a, b)`. -/
theorem sum_spinHaarKernel_append_of_mem {N m k : ℕ} (Q : SpinPlanarSubalgebra N)
    {x : SpinBox N k} (hx : x ∈ Q.space k) (a b : Fin m → Fin N) (j : Fin k → Fin N) :
    (∑ i : Fin k → Fin N,
      x i * spinHaarKernel Q (m + k) (Fin.append a j) (Fin.append b i)) =
      x j * spinHaarKernel Q m a b := by
  have hbox_eq : spinBoxProduct N m k (spinDelta N m b) x =
      ∑ i : Fin k → Fin N, x i • spinDelta N (m + k) (Fin.append b i) := by
    ext l
    rw [spinBoxProduct_apply, Finset.sum_apply]
    let lL : Fin m → Fin N := fun r ↦ l (Fin.castAdd k r)
    let lR : Fin k → Fin N := fun s ↦ l (Fin.natAdd m s)
    have hl_app : l = Fin.append lL lR := by
      funext t
      by_cases hlt : t.1 < m
      · have ht' : t = Fin.castAdd k ⟨t.1, hlt⟩ := Fin.ext rfl
        rw [ht', Fin.append_left]
      · have ht' : t = Fin.natAdd m ⟨t.1 - m, by omega⟩ := by
          apply Fin.ext
          simp only [Fin.val_natAdd]
          omega
        rw [ht', Fin.append_right]
    rw [Fintype.sum_eq_single lR]
    · simp only [Pi.smul_apply, smul_eq_mul, spinDelta_apply]
      by_cases hb : lL = b
      · have happ_eq : l = Fin.append b lR := by rw [← hb, ← hl_app]
        rw [ite_true_of hb, ite_true_of happ_eq, one_mul, mul_one]
      · have happ_ne : l ≠ Fin.append b lR := fun h ↦ hb (by
          funext r
          change l (Fin.castAdd k r) = b r
          rw [h, Fin.append_left])
        rw [ite_false_of hb, ite_false_of happ_ne, zero_mul, mul_zero]
    · intro i hi
      simp only [Pi.smul_apply, smul_eq_mul, spinDelta_apply]
      have happ_ne : l ≠ Fin.append b i := fun h ↦ hi (by
        funext s
        change i s = l (Fin.natAdd m s)
        rw [h, Fin.append_right])
      rw [ite_false_of happ_ne, mul_zero]
  have hinter := congrFun (spinProj_boxProduct_right Q hx (spinDelta N m b)) (Fin.append a j)
  rw [hbox_eq, map_sum, Finset.sum_apply] at hinter
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, ← spinHaarKernel_def] at hinter
  rw [hinter, spinBoxProduct_apply]
  have hL : (fun r ↦ Fin.append a j (Fin.castAdd k r)) = a :=
    funext fun r ↦ Fin.append_left a j r
  have hR : (fun s ↦ Fin.append a j (Fin.natAdd m s)) = j :=
    funext fun s ↦ Fin.append_right a j s
  rw [hL, hR, spinHaarKernel_def, mul_comm]

private theorem flat_append_pair {N k : ℕ} (j₁ j₂ : Fin k → Fin N) (r : Fin k) :
    Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k - 1 - r.1, by omega⟩ = j₁ r ∧
      Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k + r.1, by omega⟩ = j₂ r := by
  have e1 : (⟨k - 1 - r.1, by omega⟩ : Fin (k + k)) =
      Fin.castAdd k (Fin.rev r) := by
    apply Fin.ext
    simp only [Fin.val_castAdd, Fin.rev]
    omega
  have e2 : (⟨k + r.1, by omega⟩ : Fin (k + k)) =
      Fin.natAdd k r := by
    apply Fin.ext
    simp only [Fin.val_natAdd]
  rw [e1, e2, Fin.append_left, Fin.append_right]
  simp

private noncomputable def truncIntertwinerSubalgebra {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (M : ℕ) :
    StarSubalgebra ℂ (Matrix (Σ k : Fin (M + 1), Fin k.1 → Fin N)
      (Σ k : Fin (M + 1), Fin k.1 → Fin N) ℂ) where
  carrier := {A | ∀ k₁ k₂ : Fin (M + 1), ∃ y ∈ Q.space (k₁.1 + k₂.1),
    ∀ (j₂ : Fin k₂.1 → Fin N) (j₁ : Fin k₁.1 → Fin N),
      A ⟨k₂, j₂⟩ ⟨k₁, j₁⟩ = y (Fin.append (j₁ ∘ Fin.rev) j₂)}
  one_mem' k₁ k₂ := by
    by_cases hk : k₁ = k₂
    · subst hk
      refine ⟨spinFlatUnit N k₁.1, spinFlatUnit_mem Q k₁.1, fun j₂ j₁ ↦ ?_⟩
      dsimp only [spinFlatUnit]
      have hiff : (Sigma.mk k₁ j₂ : Σ k : Fin (M + 1), Fin k.1 → Fin N) = ⟨k₁, j₁⟩ ↔
          ∀ r : Fin k₁.1,
            Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k₁.1 - 1 - r.1, by omega⟩ =
              Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k₁.1 + r.1, by omega⟩ := by
        simp only [Sigma.mk.inj_iff, true_and, heq_eq_eq]
        refine ⟨fun h r ↦ ?_, fun h ↦ funext fun r ↦ ?_⟩
        · rw [(flat_append_pair j₁ j₂ r).1, (flat_append_pair j₁ j₂ r).2, h]
        · exact ((flat_append_pair j₁ j₂ r).2.symm.trans (h r).symm).trans
            (flat_append_pair j₁ j₂ r).1
      rw [Matrix.one_apply]
      by_cases heq : (Sigma.mk k₁ j₂ : Σ k : Fin (M + 1), Fin k.1 → Fin N) = ⟨k₁, j₁⟩
      · rw [ite_true_of heq, ite_true_of (hiff.mp heq)]
      · rw [ite_false_of heq, ite_false_of (mt hiff.mpr heq)]
    · refine ⟨0, (Q.space (k₁.1 + k₂.1)).zero_mem, fun j₂ j₁ ↦ ?_⟩
      have hne : (Sigma.mk k₂ j₂ : Σ k : Fin (M + 1), Fin k.1 → Fin N) ≠ ⟨k₁, j₁⟩ :=
        fun h ↦ hk (congrArg Sigma.fst h).symm
      rw [Matrix.one_apply, ite_false_of hne]
      rfl
  mul_mem' {A₂ A₁} h₂ h₁ k₁ k₃ := by
    choose y₁ hy₁ hA₁ using fun k₂ ↦ h₁ k₁ k₂
    choose y₂ hy₂ hA₂ using fun k₂ ↦ h₂ k₂ k₃
    refine ⟨∑ k₂ : Fin (M + 1), spinChoiComp (y₁ k₂) (y₂ k₂),
      (Q.space (k₁.1 + k₃.1)).sum_mem fun k₂ _ ↦ spinChoiComp_mem Q (hy₁ k₂) (hy₂ k₂),
      fun j₃ j₁ ↦ ?_⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [spinChoiComp_apply_append]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hA₂ k₂ j₃ b, hA₁ k₂ b j₁, mul_comm]
  zero_mem' k₁ k₂ := ⟨0, (Q.space _).zero_mem, fun _ _ ↦ rfl⟩
  add_mem' {A₁ A₂} h₁ h₂ k₁ k₂ := by
    rcases h₁ k₁ k₂ with ⟨y₁, hy₁, hA₁⟩
    rcases h₂ k₁ k₂ with ⟨y₂, hy₂, hA₂⟩
    exact ⟨y₁ + y₂, (Q.space _).add_mem hy₁ hy₂, fun j₂ j₁ ↦ by
      rw [Matrix.add_apply, hA₁ j₂ j₁, hA₂ j₂ j₁, Pi.add_apply]⟩
  algebraMap_mem' c k₁ k₂ := by
    rw [Algebra.algebraMap_eq_smul_one]
    by_cases hk : k₁ = k₂
    · subst hk
      refine ⟨c • spinFlatUnit N k₁.1, (Q.space _).smul_mem c (spinFlatUnit_mem Q k₁.1),
        fun j₂ j₁ ↦ ?_⟩
      simp only [Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, smul_eq_mul, spinFlatUnit]
      by_cases hj : j₂ = j₁
      · subst hj
        have hall : ∀ r : Fin k₁.1,
            Fin.append (j₂ ∘ Fin.rev) j₂ ⟨k₁.1 - 1 - r.1, by omega⟩ =
              Fin.append (j₂ ∘ Fin.rev) j₂ ⟨k₁.1 + r.1, by omega⟩ :=
          fun r ↦ by rw [(flat_append_pair j₂ j₂ r).1, (flat_append_pair j₂ j₂ r).2]
        rw [ite_true_of rfl, ite_true_of hall]
      · have hne : (Sigma.mk k₁ j₂ : Σ k : Fin (M + 1), Fin k.1 → Fin N) ≠ ⟨k₁, j₁⟩ :=
          fun h ↦ hj (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        have hnall : ¬ ∀ r : Fin k₁.1,
            Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k₁.1 - 1 - r.1, by omega⟩ =
              Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k₁.1 + r.1, by omega⟩ :=
          fun hall ↦ hj (funext fun r ↦
            ((flat_append_pair j₁ j₂ r).2.symm.trans (hall r).symm).trans
              (flat_append_pair j₁ j₂ r).1)
        rw [ite_false_of hne, ite_false_of hnall, mul_zero]
    · refine ⟨0, (Q.space _).zero_mem, fun j₂ j₁ ↦ ?_⟩
      have hne : (Sigma.mk k₂ j₂ : Σ k : Fin (M + 1), Fin k.1 → Fin N) ≠ ⟨k₁, j₁⟩ :=
        fun h ↦ hk (congrArg Sigma.fst h).symm
      simp [hne]
  star_mem' {A} hA k₁ k₂ := by
    rcases hA k₂ k₁ with ⟨y, hy, hAy⟩
    refine ⟨castSpinBox (Nat.add_comm k₁.1 k₂.1) (spinStar N (k₂.1 + k₁.1) y),
      castSpinBox_mem Q _ (Q.star_mem hy), fun j₂ j₁ ↦ ?_⟩
    change star (A ⟨k₁, j₁⟩ ⟨k₂, j₂⟩) = _
    rw [hAy j₁ j₂]
    dsimp only [castSpinBox]
    rw [spinStar_apply]
    congr 1
    congr 1
    funext t
    dsimp only [Function.comp_apply, Fin.cast, Fin.rev]
    by_cases h₁ : t.1 < k₂.1
    · have ht1 : t = Fin.castAdd k₁.1 ⟨t.1, h₁⟩ := Fin.ext rfl
      have ht2 : (⟨k₂.1 + k₁.1 - (t.1 + 1), by omega⟩ : Fin (k₁.1 + k₂.1)) =
          Fin.natAdd k₁.1 ⟨k₂.1 - 1 - t.1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      conv_lhs =>
        rw [ht1, Fin.append_left]
      change _ = Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k₂.1 + k₁.1 - (t.1 + 1), by omega⟩
      rw [ht2, Fin.append_right]
      dsimp only [Function.comp_apply, Fin.rev]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have ht1 : t = Fin.natAdd k₂.1 ⟨t.1 - k₂.1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      have ht2 : (⟨k₂.1 + k₁.1 - (t.1 + 1), by omega⟩ : Fin (k₁.1 + k₂.1)) =
          Fin.castAdd k₂.1 ⟨k₂.1 + k₁.1 - 1 - t.1, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_castAdd]
        omega
      conv_lhs =>
        rw [ht1, Fin.append_right]
      change _ = Fin.append (j₁ ∘ Fin.rev) j₂ ⟨k₂.1 + k₁.1 - (t.1 + 1), by omega⟩
      rw [ht2, Fin.append_left]
      dsimp only [Function.comp_apply, Fin.rev]
      congr 1
      apply Fin.ext
      dsimp only
      omega

private theorem trace_conjTranspose_mul_eq_sum_inter {I : Type*} [Fintype I]
    (A B : Matrix I I ℂ) :
    Matrix.trace (Aᴴ * B) = ∑ p : I, ∑ q : I, star (A p q) * B p q := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

private theorem matCondExpect_truncIntertwinerSubalgebra {N M : ℕ}
    (Q : SpinPlanarSubalgebra N)
    (X : Matrix (Σ k : Fin (M + 1), Fin k.1 → Fin N)
      (Σ k : Fin (M + 1), Fin k.1 → Fin N) ℂ)
    (k₁ k₂ : Fin (M + 1)) (j₂ : Fin k₂.1 → Fin N) (j₁ : Fin k₁.1 → Fin N) :
    matCondExpect (truncIntertwinerSubalgebra Q M) X ⟨k₂, j₂⟩ ⟨k₁, j₁⟩ =
      spinProj Q (k₁.1 + k₂.1)
        (fun w ↦ X ⟨k₂, fun s ↦ w (Fin.natAdd k₁.1 s)⟩
          ⟨k₁, fun r ↦ w (Fin.castAdd k₂.1 (Fin.rev r))⟩)
        (Fin.append (j₁ ∘ Fin.rev) j₂) := by
  let Y : Matrix (Σ k : Fin (M + 1), Fin k.1 → Fin N)
      (Σ k : Fin (M + 1), Fin k.1 → Fin N) ℂ :=
    Matrix.of fun p₂ p₁ ↦
      spinProj Q (p₁.1.1 + p₂.1.1)
        (fun w ↦ X ⟨p₂.1, fun s ↦ w (Fin.natAdd p₁.1.1 s)⟩
          ⟨p₁.1, fun r ↦ w (Fin.castAdd p₂.1.1 (Fin.rev r))⟩)
        (Fin.append (p₁.2 ∘ Fin.rev) p₂.2)
  suffices hEq : matCondExpect (truncIntertwinerSubalgebra Q M) X = Y by
    rw [hEq]
    rfl
  refine eq_matCondExpect_of_mem_of_ortho ?_ fun B hB ↦ ?_
  · intro p₁ p₂
    exact ⟨spinProj Q (p₁.1 + p₂.1)
      (fun w ↦ X ⟨p₂, fun s ↦ w (Fin.natAdd p₁.1 s)⟩
        ⟨p₁, fun r ↦ w (Fin.castAdd p₂.1 (Fin.rev r))⟩),
      spinProj_mem Q (p₁.1 + p₂.1) _, fun _ _ ↦ rfl⟩
  · rw [trace_conjTranspose_mul_eq_sum_inter]
    simp_rw [Fintype.sum_sigma]
    conv_lhs =>
      enter [2, p₂]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, p₁, 2, p₂]
      rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p₁ _ ↦ Finset.sum_eq_zero fun p₂ _ ↦ ?_
    rcases hB p₁ p₂ with ⟨y, hy, hBy⟩
    let xBlock : SpinBox N (p₁.1 + p₂.1) :=
      fun w ↦ X ⟨p₂, fun s ↦ w (Fin.natAdd p₁.1 s)⟩
        ⟨p₁, fun r ↦ w (Fin.castAdd p₂.1 (Fin.rev r))⟩
    let pairEquiv : ((Fin p₁.1 → Fin N) × (Fin p₂.1 → Fin N)) ≃
        (Fin (p₁.1 + p₂.1) → Fin N) :=
      { toFun := fun pr ↦ Fin.append (pr.1 ∘ Fin.rev) pr.2
        invFun := fun w ↦
          (fun r ↦ w (Fin.castAdd p₂.1 (Fin.rev r)), fun s ↦ w (Fin.natAdd p₁.1 s))
        left_inv := fun ⟨a, b⟩ ↦ by
          apply Prod.ext
          · funext r
            dsimp only
            rw [Fin.append_left]
            simp
          · funext s
            dsimp only
            exact Fin.append_right (a ∘ Fin.rev) b s
        right_inv := fun w ↦ by
          funext t
          dsimp only
          by_cases hlt : t.1 < p₁.1
          · have ht' : t = Fin.castAdd p₂.1 ⟨t.1, hlt⟩ := Fin.ext rfl
            rw [ht', Fin.append_left]
            dsimp only [Function.comp_apply]
            rw [Fin.rev_rev]
          · have ht' : t = Fin.natAdd p₁.1 ⟨t.1 - p₁.1, by omega⟩ := by
              apply Fin.ext
              simp only [Fin.val_natAdd]
              omega
            rw [ht', Fin.append_right] }
    have hsum_eq :
        (∑ j₁ : Fin p₁.1 → Fin N, ∑ j₂ : Fin p₂.1 → Fin N,
          star (B ⟨p₂, j₂⟩ ⟨p₁, j₁⟩) * (X - Y) ⟨p₂, j₂⟩ ⟨p₁, j₁⟩) =
        ∑ w : Fin (p₁.1 + p₂.1) → Fin N,
          star (y w) * (xBlock w - spinProj Q (p₁.1 + p₂.1) xBlock w) := by
      simp_rw [Matrix.sub_apply]
      have hB_rw : ∀ (j₁ : Fin p₁.1 → Fin N) (j₂ : Fin p₂.1 → Fin N),
          B ⟨p₂, j₂⟩ ⟨p₁, j₁⟩ = y (Fin.append (j₁ ∘ Fin.rev) j₂) :=
        fun j₁ j₂ ↦ hBy j₂ j₁
      simp_rw [hB_rw]
      dsimp only [Y, Matrix.of_apply, xBlock]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv pairEquiv _ _ fun ⟨j₁, j₂⟩ ↦ ?_
      dsimp only [pairEquiv, Equiv.coe_fn_mk]
      congr 2
      have h1 : (fun s ↦ Fin.append (j₁ ∘ Fin.rev) j₂ (Fin.natAdd p₁.1 s)) = j₂ :=
        funext fun s ↦ Fin.append_right (j₁ ∘ Fin.rev) j₂ s
      have h2 : (fun r ↦ Fin.append (j₁ ∘ Fin.rev) j₂ (Fin.castAdd p₂.1 (Fin.rev r))) = j₁ := by
        funext r
        rw [Fin.append_left]
        simp
      rw [h1, h2]
    rw [hsum_eq]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← sum_star_spinProj_mul Q (p₁.1 + p₂.1) y xBlock,
      (spinProj_eq_self_iff Q (p₁.1 + p₂.1) y).mpr hy, sub_self]

/-- **Choi–Haar moment positivity theorem**: for every degree bound `M : ℕ` and every coefficient
family `α : ∀ k : Fin (M + 1), (Fin k.1 → Fin N) → (Fin k.1 → Fin N) → ℂ`, the truncated Haar
square pairing has nonnegative real part. -/
theorem re_sum_spinHaarKernel_append_nonneg {N : ℕ} (Q : SpinPlanarSubalgebra N) (M : ℕ)
    (α : ∀ k : Fin (M + 1), (Fin k.1 → Fin N) → (Fin k.1 → Fin N) → ℂ) :
    0 ≤ (∑ k₁ : Fin (M + 1), ∑ k₂ : Fin (M + 1),
      ∑ j₁ : Fin k₁.1 → Fin N, ∑ i₁ : Fin k₁.1 → Fin N,
      ∑ j₂ : Fin k₂.1 → Fin N, ∑ i₂ : Fin k₂.1 → Fin N,
        star (α k₁ j₁ i₁) * α k₂ j₂ i₂ *
          spinHaarKernel Q (k₁.1 + k₂.1)
            (Fin.append (j₁ ∘ Fin.rev) j₂) (Fin.append (i₁ ∘ Fin.rev) i₂)).re := by
  let S := truncIntertwinerSubalgebra Q M
  let p₀ : Σ k : Fin (M + 1), Fin k.1 → Fin N := ⟨0, Fin.elim0⟩
  let β : (Σ k : Fin (M + 1), Fin k.1 → Fin N) →
      (Σ k : Fin (M + 1), Fin k.1 → Fin N) → ℂ := fun p q ↦
    if h : p.1 = q.1 then α p.1 p.2 (q.2 ∘ Fin.cast (congrArg Fin.val h)) else 0
  let X : Matrix ((Σ k : Fin (M + 1), Fin k.1 → Fin N) × (Σ k : Fin (M + 1), Fin k.1 → Fin N))
      ((Σ k : Fin (M + 1), Fin k.1 → Fin N) × (Σ k : Fin (M + 1), Fin k.1 → Fin N)) ℂ :=
    Matrix.of fun uw bd ↦ if uw = (p₀, p₀) then star (β bd.1 bd.2) else 0
  let v : (Σ k : Fin (M + 1), Fin k.1 → Fin N) × (Σ k : Fin (M + 1), Fin k.1 → Fin N) → ℂ :=
    fun ac ↦ if ac.1 = ac.2 then 1 else 0
  have hnonneg := re_quad_matCondExpect_conjTranspose_mul_self_nonneg
    (blockStarSubalgebra (Σ k : Fin (M + 1), Fin k.1 → Fin N) S) X v
  have hXX : ∀ a c b d : Σ k : Fin (M + 1), Fin k.1 → Fin N,
      (Xᴴ * X) (a, c) (b, d) = β a c * star (β b d) := by
    intro a c b d
    rw [Matrix.mul_apply, Fintype.sum_eq_single (p₀, p₀)]
    · simp [X, Matrix.conjTranspose_apply]
    · intro uw huw
      simp [X, Matrix.conjTranspose_apply, huw]
  have hquad :
      (∑ ac : (Σ k : Fin (M + 1), Fin k.1 → Fin N) × (Σ k : Fin (M + 1), Fin k.1 → Fin N),
        ∑ bd : (Σ k : Fin (M + 1), Fin k.1 → Fin N) × (Σ k : Fin (M + 1), Fin k.1 → Fin N),
          star (v ac) *
            matCondExpect (blockStarSubalgebra (Σ k : Fin (M + 1), Fin k.1 → Fin N) S)
              (Xᴴ * X) ac bd * v bd) =
      ∑ k₁ : Fin (M + 1), ∑ k₂ : Fin (M + 1),
        ∑ j₁ : Fin k₁.1 → Fin N, ∑ i₁ : Fin k₁.1 → Fin N,
        ∑ j₂ : Fin k₂.1 → Fin N, ∑ i₂ : Fin k₂.1 → Fin N,
          star (α k₁ j₁ i₁) * α k₂ j₂ i₂ *
            spinHaarKernel Q (k₁.1 + k₂.1)
              (Fin.append (j₁ ∘ Fin.rev) j₂) (Fin.append (i₁ ∘ Fin.rev) i₂) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hdiag_v : ∀ a : Σ k : Fin (M + 1), Fin k.1 → Fin N,
        (∑ c : Σ k : Fin (M + 1), Fin k.1 → Fin N,
          ∑ b : Σ k : Fin (M + 1), Fin k.1 → Fin N,
          ∑ d : Σ k : Fin (M + 1), Fin k.1 → Fin N,
            star (v (a, c)) *
              matCondExpect (blockStarSubalgebra (Σ k : Fin (M + 1), Fin k.1 → Fin N) S)
                (Xᴴ * X) (a, c) (b, d) * v (b, d)) =
        ∑ b : Σ k : Fin (M + 1), Fin k.1 → Fin N,
          matCondExpect S (Matrix.of fun a' b' ↦ (Xᴴ * X) (a, a') (b, b')) a b := by
      intro a
      rw [Fintype.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Fintype.sum_eq_single b]
        · dsimp only [v]
          rw [ite_true_of rfl, ite_true_of rfl, star_one, one_mul, mul_one,
            matCondExpect_blockStarSubalgebra_apply]
        · intro d hd
          dsimp only [v]
          rw [ite_false_of (Ne.symm hd), mul_zero]
      · intro c hc
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
        dsimp only [v]
        rw [ite_false_of (Ne.symm hc), star_zero, zero_mul, zero_mul]
    have hterm :
        ∀ (k₂ : Fin (M + 1)) (j₂ : Fin k₂.1 → Fin N)
          (k₁ : Fin (M + 1)) (j₁ : Fin k₁.1 → Fin N),
          matCondExpect S
              (Matrix.of fun a' b' : Σ k : Fin (M + 1), Fin k.1 → Fin N ↦
                (Xᴴ * X) (⟨k₂, j₂⟩, a') (⟨k₁, j₁⟩, b'))
              ⟨k₂, j₂⟩ ⟨k₁, j₁⟩ =
            ∑ i₁ : Fin k₁.1 → Fin N, ∑ i₂ : Fin k₂.1 → Fin N,
              star (α k₁ j₁ i₁) * α k₂ j₂ i₂ *
                spinHaarKernel Q (k₁.1 + k₂.1)
                  (Fin.append (j₁ ∘ Fin.rev) j₂) (Fin.append (i₁ ∘ Fin.rev) i₂) := by
      intro k₂ j₂ k₁ j₁
      rw [matCondExpect_truncIntertwinerSubalgebra]
      have hblock_fun :
          (fun w : Fin (k₁.1 + k₂.1) → Fin N ↦
            (Matrix.of fun a' b' : Σ k : Fin (M + 1), Fin k.1 → Fin N ↦
              (Xᴴ * X) (⟨k₂, j₂⟩, a') (⟨k₁, j₁⟩, b'))
              ⟨k₂, fun s ↦ w (Fin.natAdd k₁.1 s)⟩
              ⟨k₁, fun r ↦ w (Fin.castAdd k₂.1 (Fin.rev r))⟩) =
          ∑ i₁ : Fin k₁.1 → Fin N, ∑ i₂ : Fin k₂.1 → Fin N,
            (star (α k₁ j₁ i₁) * α k₂ j₂ i₂) •
              spinDelta N (k₁.1 + k₂.1) (Fin.append (i₁ ∘ Fin.rev) i₂) := by
        ext w
        simp only [Matrix.of_apply, hXX, β, ↓reduceDIte, Fin.cast_refl, Function.comp_id,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, spinDelta_apply]
        let i₁₀ : Fin k₁.1 → Fin N := fun r ↦ w (Fin.castAdd k₂.1 (Fin.rev r))
        let i₂₀ : Fin k₂.1 → Fin N := fun s ↦ w (Fin.natAdd k₁.1 s)
        rw [Fintype.sum_eq_single i₁₀]
        · rw [Fintype.sum_eq_single i₂₀]
          · have hw_eq : w = Fin.append (i₁₀ ∘ Fin.rev) i₂₀ := by
              funext t
              by_cases hlt : t.1 < k₁.1
              · have ht' : t = Fin.castAdd k₂.1 ⟨t.1, hlt⟩ := Fin.ext rfl
                rw [ht', Fin.append_left]
                dsimp only [i₁₀, Function.comp_apply]
                rw [Fin.rev_rev]
              · have ht' : t = Fin.natAdd k₁.1 ⟨t.1 - k₁.1, by omega⟩ := by
                  apply Fin.ext
                  simp only [Fin.val_natAdd]
                  omega
                rw [ht', Fin.append_right]
            rw [ite_true_of hw_eq, mul_one, mul_comm]
          · intro i₂ hi₂
            have hne : w ≠ Fin.append (i₁₀ ∘ Fin.rev) i₂ := fun h ↦ hi₂ (by
              funext s
              change i₂ s = w (Fin.natAdd k₁.1 s)
              rw [h, Fin.append_right])
            rw [ite_false_of hne, mul_zero]
        · intro i₁ hi₁
          refine Finset.sum_eq_zero fun i₂ _ ↦ ?_
          have hne : w ≠ Fin.append (i₁ ∘ Fin.rev) i₂ := fun h ↦ hi₁ (by
            funext r
            change i₁ r = w (Fin.castAdd k₂.1 (Fin.rev r))
            rw [h, Fin.append_left]
            simp)
          rw [ite_false_of hne, mul_zero]
      rw [hblock_fun, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, spinHaarKernel_def]
    simp_rw [hdiag_v, Fintype.sum_sigma, hterm]
    conv_lhs =>
      enter [2, k₂]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    exact Finset.sum_comm
  rwa [← hquad]

end CapContractionsAndChoiPositivity

end PlanarAlgebra
