module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenPlanarMap

import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation

/-!
# Cyclic Permutation Order and Planar-Map Rotation Lifting

Develops forward cyclic-order and linear-arc predicates along permutations together with monotone
rotation-cycle lifting across vertex deletion and facial chord splitting for `PlanarMap`:

* `permCyclicOrder`, `permIntervalLt`: strict forward cyclic order and linear arc order along
  finite cycles of a permutation `σ : Equiv.Perm α`.
* `permIntervalLt_of_mono_index`, `permCyclicOrder_of_mono_index`, `exists_minimalPeriod_rot`:
  lifting along strictly increasing cycle embeddings and minimal rotation periods in `PlanarMap`.
* `deleteVertex_rot_lift_cycle`, `deleteVertex_permCyclicOrder_lift`,
  `deleteVertex_permIntervalLt_lift`: rotation-cycle and arc lifting from `M.deleteVertex h2 v₀`
  to `M`.
* `chordSplit_rot_eq_away₁`, `chordSplit_rot_join₁`, `chordSplit_permCyclicOrder_lift₁`,
  `chordSplit_permIntervalLt_lift₁`, `chordSplitSwap`: facial rotation-cycle and arc lifting
  across `PlanarMap.ChordSplit`.
-/

public section

namespace PaperLib.Order.Dimension

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Cyclic Order and Arc Order Along a Permutation -/

section PermOrder

/-- `permCyclicOrder σ a b c` holds when `a, b, c` lie in a finite cycle of `σ` in strict forward
cyclic order `a → ... → b → ... → c → ... → a`. -/
@[expose] def permCyclicOrder {α : Type*} (σ : Perm α) (a b c : α) : Prop :=
  ∃ m n p : ℕ, 0 < m ∧ m < n ∧ n < p ∧
    (σ ^ m) a = b ∧ (σ ^ n) a = c ∧ (σ ^ p) a = a ∧
    ∀ k : ℕ, 0 < k → k < p → (σ ^ k) a ≠ a

/-- `permIntervalLt σ start a b` holds when `start` lies in a finite cycle of `σ` of minimal
positive period `p` and `a, b` appear at steps `0 ≤ i < j < p` from `start`. -/
@[expose] def permIntervalLt {α : Type*} (σ : Perm α) (start a b : α) : Prop :=
  ∃ i j p : ℕ, i < j ∧ j < p ∧
    (σ ^ i) start = a ∧ (σ ^ j) start = b ∧ (σ ^ p) start = start ∧
    ∀ k : ℕ, 0 < k → k < p → (σ ^ k) start ≠ start

/-- Equality of minimal positive periods of `σ` at `s`. -/
theorem minimalPeriod_eq_of_eq {α : Type*} {σ : Perm α} {s : α} {p₁ p₂ : ℕ}
    (hp₁ : 0 < p₁) (h₁ : (σ ^ p₁) s = s) (hm₁ : ∀ k, 0 < k → k < p₁ → (σ ^ k) s ≠ s)
    (hp₂ : 0 < p₂) (h₂ : (σ ^ p₂) s = s) (hm₂ : ∀ k, 0 < k → k < p₂ → (σ ^ k) s ≠ s) :
    p₁ = p₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hm₂ p₁ hp₁ hlt h₁
  · exact hm₁ p₂ hp₂ hgt h₂

/-- Injectivity of `i ↦ (σ ^ i) s` below a minimal period `p`. -/
theorem pow_inj_of_minimalPeriod {α : Type*} {σ : Perm α} {s : α} {p i j : ℕ}
    (hi : i < p) (hj : j < p) (hm : ∀ k, 0 < k → k < p → (σ ^ k) s ≠ s)
    (hEq : (σ ^ i) s = (σ ^ j) s) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply hm (j - i) (by omega) (by omega)
    apply (σ ^ i).injective
    rw [← Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
    exact hEq.symm
  · apply hm (i - j) (by omega) (by omega)
    apply (σ ^ j).injective
    rw [← Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
    exact hEq

theorem permCyclicOrder.rotate {α : Type*} {σ : Perm α} {a b c : α}
    (h : permCyclicOrder σ a b c) : permCyclicOrder σ b c a := by
  obtain ⟨m, n, p, hm, hmn, hnp, rfl, rfl, hp, hmin⟩ := h
  refine ⟨n - m, p - m, p, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [← Perm.mul_apply, ← pow_add, show n - m + m = n by omega]
  · rw [← Perm.mul_apply, ← pow_add, show p - m + m = p by omega]; exact hp
  · rw [← Perm.mul_apply, ← pow_add, add_comm p m, pow_add, Perm.mul_apply, hp]
  · intro k hk1 hk2 hEq
    apply hmin k hk1 hk2
    apply (σ ^ m).injective
    rwa [← Perm.mul_apply, ← pow_add, add_comm m k, pow_add, Perm.mul_apply]

theorem permCyclicOrder.of_rotate {α : Type*} {σ : Perm α} {a b c : α}
    (h : permCyclicOrder σ b c a) : permCyclicOrder σ a b c :=
  h.rotate.rotate

theorem permCyclicOrder_of_lt {α : Type*} {σ : Perm α} {start a b c : α} {i j k p : ℕ}
    (hij : i < j) (hjk : j < k) (hkp : k < p)
    (hi : (σ ^ i) start = a) (hj : (σ ^ j) start = b) (hk : (σ ^ k) start = c)
    (hp : (σ ^ p) start = start) (hmin : ∀ t : ℕ, 0 < t → t < p → (σ ^ t) start ≠ start) :
    permCyclicOrder σ a b c := by
  subst hi; subst hj; subst hk
  refine ⟨j - i, k - i, p, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [← Perm.mul_apply, ← pow_add, show j - i + i = j by omega]
  · rw [← Perm.mul_apply, ← pow_add, show k - i + i = k by omega]
  · rw [← Perm.mul_apply, ← pow_add, add_comm p i, pow_add, Perm.mul_apply, hp]
  · intro t ht1 ht2 hEq
    apply hmin t ht1 ht2
    apply (σ ^ i).injective
    rwa [← Perm.mul_apply, ← pow_add, add_comm i t, pow_add, Perm.mul_apply]

theorem permIntervalLt_of_minimalPeriod {α : Type*} {σ : Perm α} {start a b : α} {i j p : ℕ}
    (hij : i < j) (hjp : j < p) (hi : (σ ^ i) start = a) (hj : (σ ^ j) start = b)
    (hp : (σ ^ p) start = start) (hmin : ∀ k : ℕ, 0 < k → k < p → (σ ^ k) start ≠ start) :
    permIntervalLt σ start a b :=
  ⟨i, j, p, hij, hjp, hi, hj, hp, hmin⟩

theorem permIntervalLt.trans {α : Type*} {σ : Perm α} {start a b c : α}
    (hab : permIntervalLt σ start a b) (hbc : permIntervalLt σ start b c) :
    permIntervalLt σ start a c := by
  obtain ⟨i₁, j₁, p₁, hij₁, hjp₁, rfl, hjb, hp₁, hm₁⟩ := hab
  obtain ⟨i₂, j₂, p₂, hij₂, hjp₂, hib, hjc, hp₂, hm₂⟩ := hbc
  obtain rfl : p₁ = p₂ :=
    minimalPeriod_eq_of_eq (by omega) hp₁ hm₁ (by omega) hp₂ hm₂
  have hj_eq : j₁ = i₂ :=
    pow_inj_of_minimalPeriod hjp₁ (by omega) hm₁ (hjb.trans hib.symm)
  exact ⟨i₁, j₂, p₁, by omega, hjp₂, rfl, hjc, hp₁, hm₁⟩

theorem permIntervalLt.ne {α : Type*} {σ : Perm α} {start a b : α}
    (hab : permIntervalLt σ start a b) : a ≠ b := by
  obtain ⟨i, j, p, hij, hjp, rfl, rfl, _, hm⟩ := hab
  intro hEq
  exact absurd (pow_inj_of_minimalPeriod (by omega) hjp hm hEq) (by omega)

/-- Two consecutive `permIntervalLt` relations along the same cycle imply `permCyclicOrder`. -/
theorem permIntervalLt.cyclicOrder {α : Type*} {σ : Perm α} {start a b c : α}
    (hab : permIntervalLt σ start a b) (hbc : permIntervalLt σ start b c) :
    permCyclicOrder σ a b c := by
  obtain ⟨ia, ib₁, p₁, hiab, hibq₁, rfl, hbb, hp₁, hm₁⟩ := hab
  obtain ⟨ib₂, ic, p₂, hibc, hicq₂, hbb₂, rfl, hp₂, hm₂⟩ := hbc
  obtain rfl : p₁ = p₂ :=
    minimalPeriod_eq_of_eq (by omega) hp₁ hm₁ (by omega) hp₂ hm₂
  have hib_eq : ib₁ = ib₂ :=
    pow_inj_of_minimalPeriod hibq₁ (by omega) hm₁ (hbb.trans hbb₂.symm)
  exact permCyclicOrder_of_lt hiab (by omega) hicq₂ rfl hbb rfl hp₁ hm₁

/-- Lifts `permIntervalLt` along a strictly order-preserving cycle embedding `ι`. -/
theorem permIntervalLt_of_mono_index {α β : Type*} {σ' : Perm β} {σ : Perm α}
    {start' : β} {start : α} {f : β → α} {p' p : ℕ} (ι : ℕ → ℕ)
    (hp'_pos : 0 < p')
    (hp' : (σ' ^ p') start' = start') (hm' : ∀ k, 0 < k → k < p' → (σ' ^ k) start' ≠ start')
    (hp : (σ ^ p) start = start) (hm : ∀ k, 0 < k → k < p → (σ ^ k) start ≠ start)
    (hmono : ∀ i j, i < j → j < p' → ι i < ι j) (hbd : ∀ i, i < p' → ι i < p)
    (hpow : ∀ i, i < p' → (σ ^ (ι i)) start = f ((σ' ^ i) start'))
    {a b : β} (hab : permIntervalLt σ' start' a b) :
    permIntervalLt σ start (f a) (f b) := by
  obtain ⟨i, j, q, hij, hjq, ha, hb, hq, hmq⟩ := hab
  obtain rfl : q = p' :=
    minimalPeriod_eq_of_eq (by omega) hq hmq hp'_pos hp' hm'
  exact ⟨ι i, ι j, p, hmono i j hij hjq, hbd j hjq,
    (hpow i (by omega)).trans (congrArg f ha),
    (hpow j hjq).trans (congrArg f hb), hp, hm⟩

/-- Lifts `permCyclicOrder` along a strictly order-preserving cycle embedding `ι`. -/
theorem permCyclicOrder_of_mono_index {α β : Type*} {σ' : Perm β} {σ : Perm α}
    {start' : β} {start : α} {f : β → α} {p' p : ℕ} (ι : ℕ → ℕ)
    (hp'_pos : 0 < p')
    (hp' : (σ' ^ p') start' = start') (hm' : ∀ k, 0 < k → k < p' → (σ' ^ k) start' ≠ start')
    (hp : (σ ^ p) start = start) (hm : ∀ k, 0 < k → k < p → (σ ^ k) start ≠ start)
    (hmono : ∀ i j, i < j → j < p' → ι i < ι j) (hbd : ∀ i, i < p' → ι i < p)
    (hpow : ∀ i, i < p' → (σ ^ (ι i)) start = f ((σ' ^ i) start'))
    {a b c : β}
    (ha_cyc : ∃ i < p', (σ' ^ i) start' = a)
    (hb_cyc : ∃ j < p', (σ' ^ j) start' = b)
    (hc_cyc : ∃ k < p', (σ' ^ k) start' = c)
    (habc : permCyclicOrder σ' a b c) :
    permCyclicOrder σ (f a) (f b) (f c) := by
  obtain ⟨i, hi, rfl⟩ := ha_cyc
  obtain ⟨j, hj, rfl⟩ := hb_cyc
  obtain ⟨k, hk, rfl⟩ := hc_cyc
  have hord : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) := by
    obtain ⟨m, n, q, hm_pos, hmn, hnq, hmb, hnc, hq, hmq⟩ := habc
    have hqp : q = p' := by
      refine minimalPeriod_eq_of_eq (by omega) hq hmq hp'_pos ?_ ?_
      · rw [← Perm.mul_apply, ← pow_add, add_comm p' i, pow_add, Perm.mul_apply, hp']
      · intro t ht1 ht2 hEq
        apply hm' t ht1 ht2
        apply (σ' ^ i).injective
        rwa [← Perm.mul_apply, ← pow_add, add_comm i t, pow_add, Perm.mul_apply]
    subst q
    have hpow_mod : ∀ u : ℕ, (σ' ^ (i + u)) start' = (σ' ^ ((i + u) % p')) start' := fun u ↦ by
      have hdiv : ∀ d r : ℕ, (σ' ^ (p' * d + r)) start' = (σ' ^ r) start' := fun d r ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show p' * (d + 1) + r = p' + (p' * d + r) by ring, pow_add, Perm.mul_apply, ih,
            ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hp']
      have h0 := hdiv ((i + u) / p') ((i + u) % p')
      rwa [Nat.div_add_mod] at h0
    have hm'1 : (i + m) % p' = j := by
      refine pow_inj_of_minimalPeriod (Nat.mod_lt _ hp'_pos) hj hm' ?_
      rw [← hpow_mod m, add_comm i m, pow_add, Perm.mul_apply]; exact hmb
    have hn'1 : (i + n) % p' = k := by
      refine pow_inj_of_minimalPeriod (Nat.mod_lt _ hp'_pos) hk hm' ?_
      rw [← hpow_mod n, add_comm i n, pow_add, Perm.mul_apply]; exact hnc
    by_cases him : i + m < p'
    · rw [Nat.mod_eq_of_lt him] at hm'1
      by_cases hin : i + n < p'
      · rw [Nat.mod_eq_of_lt hin] at hn'1; left; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hn'1
        right; right; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm'1
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hn'1
      right; left; omega
  rcases hord with ⟨hij, hjk⟩ | ⟨hjk, hki⟩ | ⟨hki, hij⟩
  · exact permCyclicOrder_of_lt (hmono i j hij hj) (hmono j k hjk hk) (hbd k hk)
      (hpow i hi) (hpow j hj) (hpow k hk) hp hm
  · exact (permCyclicOrder_of_lt (hmono j k hjk hk) (hmono k i hki hi) (hbd i hi)
      (hpow j hj) (hpow k hk) (hpow i hi) hp hm).rotate.rotate
  · exact (permCyclicOrder_of_lt (hmono k i hki hi) (hmono i j hij hj) (hbd j hj)
      (hpow k hk) (hpow i hi) (hpow j hj) hp hm).rotate

/-- Minimal period and cyclic surjectivity of `M.rot` at any dart `d`. -/
theorem exists_minimalPeriod_rot {V : Type*} [Finite V] {G : SimpleGraph V}
    (M : PlanarMap G) (d : G.Dart) :
    ∃ p : ℕ, 0 < p ∧ (M.rot ^ p) d = d ∧
      (∀ k : ℕ, 0 < k → k < p → (M.rot ^ k) d ≠ d) ∧
      (∀ e : G.Dart, e.fst = d.fst → ∃ i < p, (M.rot ^ i) d = e) := by
  let _ : Finite G.Dart := M.finite_dart
  let p := Function.minimalPeriod M.rot d
  have hper_pt : d ∈ Function.periodicPts M.rot := M.rot.injective.mem_periodicPts d
  have hp_pos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hper : (M.rot ^ p) d = d := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hmin : ∀ k : ℕ, 0 < k → k < p → (M.rot ^ k) d ≠ d := fun k hk1 hk2 hEq ↦ by
    have hpk : Function.IsPeriodicPt M.rot k d := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hEq
    have hle : p ≤ k := hpk.minimalPeriod_le hk1
    omega
  refine ⟨p, hp_pos, hper, hmin, fun e he ↦ ?_⟩
  obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d e he.symm).exists_nat_pow_eq
  have hmod : ∀ q r : ℕ, (M.rot ^ (p * q + r)) d = (M.rot ^ r) d := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show p * (q + 1) + r = p + (p * q + r) by ring, pow_add, Perm.mul_apply, ih,
        ← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper]
  refine ⟨n % p, Nat.mod_lt n hp_pos, ?_⟩
  have hdiv := hmod (n / p) (n % p)
  rw [Nat.div_add_mod] at hdiv
  rw [← hdiv, hn]

end PermOrder

/-! ### 2. Rotation Lifting Across Vertex Deletion -/

section DeleteVertexLift

/-- Monotone cycle embedding of `M'.rot` into `M.rot` at a vertex `v ≠ v₂` where
`M' = M.deleteVertex h2 v₂`. -/
theorem deleteVertex_rot_lift_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (v₂ : V)
    (d_start' : (G.induce ({v₂}ᶜ : Set V)).Dart) :
    let M' := M.deleteVertex h2 v₂
    ∃ (p' p : ℕ) (ι : ℕ → ℕ),
      0 < p' ∧ 0 < p ∧
      (M'.rot ^ p') d_start' = d_start' ∧
      (∀ k : ℕ, 0 < k → k < p' → (M'.rot ^ k) d_start' ≠ d_start') ∧
      (∀ e : (G.induce ({v₂}ᶜ : Set V)).Dart, e.fst = d_start'.fst →
        ∃ i < p', (M'.rot ^ i) d_start' = e) ∧
      (M.rot ^ p) (dartInclCompl v₂ d_start') = dartInclCompl v₂ d_start' ∧
      (∀ k : ℕ, 0 < k → k < p →
        (M.rot ^ k) (dartInclCompl v₂ d_start') ≠ dartInclCompl v₂ d_start') ∧
      (∀ i j, i < j → j < p' → ι i < ι j) ∧
      (∀ i, i < p' → ι i < p) ∧
      (∀ i, i < p' → (M.rot ^ (ι i)) (dartInclCompl v₂ d_start') =
        dartInclCompl v₂ ((M'.rot ^ i) d_start')) := by
  classical
  let M' := M.deleteVertex h2 v₂
  obtain ⟨p', hp'_pos, hper', hmin', hsurj'⟩ := exists_minimalPeriod_rot M' d_start'
  let d_start := dartInclCompl v₂ d_start'
  obtain ⟨p, hp_pos, hper, hmin, _⟩ := exists_minimalPeriod_rot M d_start
  let step : ℕ → ℕ := fun i ↦
    if (M.rot (dartInclCompl v₂ ((M'.rot ^ i) d_start'))).snd = v₂ then 2 else 1
  let ι : ℕ → ℕ := Nat.rec 0 fun i acc ↦ acc + step i
  have hι_succ : ∀ i : ℕ, ι (i + 1) = ι i + step i := fun _ ↦ rfl
  have hι_mono_all : ∀ i j, i < j → ι i < ι j := fun i j hij ↦ by
    have hstep_pos : ∀ k : ℕ, ι k < ι (k + 1) := fun k ↦ by
      rw [hι_succ]; dsimp only [step]; split_ifs <;> omega
    induction hij with
    | refl => exact hstep_pos i
    | step _ ih => exact lt_trans ih (hstep_pos _)
  have hι_pow : ∀ i : ℕ,
      (M.rot ^ (ι i)) d_start = dartInclCompl v₂ ((M'.rot ^ i) d_start') := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [hι_succ, add_comm, pow_add, Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
      dsimp only [step]
      split_ifs with hsnd
      · rw [pow_two, Perm.mul_apply]
        have hrot : M'.rot ((M'.rot ^ i) d_start') =
            deleteVertexRot M v₂ ((M'.rot ^ i) d_start') := by rw [M.deleteVertex_rot]
        rw [hrot]
        exact (dartInclCompl_deleteVertexRot_of_snd_eq M hsnd).symm
      · rw [pow_one]
        have hrot : M'.rot ((M'.rot ^ i) d_start') =
            deleteVertexRot M v₂ ((M'.rot ^ i) d_start') := by rw [M.deleteVertex_rot]
        rw [hrot]
        exact (dartInclCompl_deleteVertexRot_of_snd_ne M hsnd).symm
  have hι_no_wrap : ∀ j : ℕ, j ≤ p' → (∀ k : ℕ, 0 < k → k ≤ ι j →
      (M.rot ^ k) d_start ≠ d_start ∨ (k = ι j ∧ j = p')) := by
    intro j hj
    induction j with
    | zero => intro k hk1 hk2; change k ≤ 0 at hk2; omega
    | succ j ih =>
      intro k hk1 hk2
      rcases le_or_gt k (ι j) with hkj | hkj
      · rcases ih (by omega) k hk1 hkj with hne | ⟨_, hjp⟩
        · exact Or.inl hne
        · omega
      · have hstep_k : k ≤ ι j + step j := by rw [← hι_succ]; exact hk2
        dsimp only [step] at hstep_k
        split_ifs at hstep_k with hsnd
        · rcases (by omega : k = ι j + 1 ∨ k = ι j + 2) with rfl | rfl
          · left; intro hEq
            have h_rot_eq : M.rot (dartInclCompl v₂ ((M'.rot ^ j) d_start')) = d_start := by
              rw [pow_succ', Perm.mul_apply, hι_pow j] at hEq; exact hEq
            exact d_start'.snd.2 (by change d_start.snd = v₂; rw [← h_rot_eq]; exact hsnd)
          · have hk_eq : ι j + 2 = ι (j + 1) := by
              rw [hι_succ]; dsimp only [step]; split_ifs; rfl
            by_cases hj1 : j + 1 = p'
            · exact Or.inr ⟨hk_eq, hj1⟩
            · left; intro hEq
              have hpow_eq : (M'.rot ^ (j + 1)) d_start' = d_start' := by
                apply dartInclCompl_injective v₂
                rw [← hι_pow (j + 1), ← hk_eq, hEq]
              exact hmin' (j + 1) (by omega) (by omega) hpow_eq
        · obtain rfl : k = ι j + 1 := by omega
          have hk_eq : ι j + 1 = ι (j + 1) := by
            rw [hι_succ]; dsimp only [step]; split_ifs; rfl
          by_cases hj1 : j + 1 = p'
          · exact Or.inr ⟨hk_eq, hj1⟩
          · left; intro hEq
            have hpow_eq : (M'.rot ^ (j + 1)) d_start' = d_start' := by
              apply dartInclCompl_injective v₂
              rw [← hι_pow (j + 1), ← hk_eq, hEq]
            exact hmin' (j + 1) (by omega) (by omega) hpow_eq
  have hp_eq_ι : ι p' = p := by
    have hp'_eq : (M.rot ^ (ι p')) d_start = d_start := by rw [hι_pow p', hper']
    have hιp'_pos : 0 < ι p' := hι_mono_all 0 p' hp'_pos
    have hι_min : ∀ k : ℕ, 0 < k → k < ι p' → (M.rot ^ k) d_start ≠ d_start := fun k hk1 hk2 ↦ by
      rcases hι_no_wrap p' le_rfl k hk1 (le_of_lt hk2) with hne | ⟨rfl, _⟩
      · exact hne
      · omega
    exact minimalPeriod_eq_of_eq hιp'_pos hp'_eq hι_min hp_pos hper hmin
  have hι_lt_p : ∀ i, i < p' → ι i < p := fun i hi ↦ by rw [← hp_eq_ι]; exact hι_mono_all i p' hi
  exact ⟨p', p, ι, hp'_pos, hp_pos, hper', hmin', hsurj', hper, hmin,
    fun i j hij _ ↦ hι_mono_all i j hij, hι_lt_p, fun i _ ↦ hι_pow i⟩

/-- Lifts `permCyclicOrder` around a vertex `v ≠ v₂` from `M.deleteVertex h2 v₂` to `M`. -/
theorem deleteVertex_permCyclicOrder_lift {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (v₂ : V) (v : V) (hv : v ≠ v₂)
    {a b c : (G.induce ({v₂}ᶜ : Set V)).Dart}
    (ha : a.fst = ⟨v, hv⟩) (hb : b.fst = ⟨v, hv⟩) (hc : c.fst = ⟨v, hv⟩)
    (habc : permCyclicOrder (M.deleteVertex h2 v₂).rot a b c) :
    permCyclicOrder M.rot (dartInclCompl v₂ a) (dartInclCompl v₂ b) (dartInclCompl v₂ c) := by
  obtain ⟨p', p, ι, hp'_pos, _, hper', hmin', hsurj', hper, hmin, hmono, hlt, hpow⟩ :=
    deleteVertex_rot_lift_cycle h2 M v₂ a
  obtain ⟨ia, hia, ha_eq⟩ := hsurj' a rfl
  obtain ⟨ib, hib, hb_eq⟩ := hsurj' b (hb.trans ha.symm)
  obtain ⟨ic, hic, hc_eq⟩ := hsurj' c (hc.trans ha.symm)
  exact permCyclicOrder_of_mono_index ι hp'_pos hper' hmin' hper hmin hmono hlt hpow
    ⟨ia, hia, ha_eq⟩ ⟨ib, hib, hb_eq⟩ ⟨ic, hic, hc_eq⟩ habc

/-- Lifts `permIntervalLt` around a vertex `v ≠ v₂` from `M.deleteVertex h2 v₂` to `M`. -/
theorem deleteVertex_permIntervalLt_lift {V : Type*} [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (v₂ : V)
    (d_v' : (G.induce ({v₂}ᶜ : Set V)).Dart)
    {a b : (G.induce ({v₂}ᶜ : Set V)).Dart}
    (hab : permIntervalLt (M.deleteVertex h2 v₂).rot d_v' a b) :
    permIntervalLt M.rot (dartInclCompl v₂ d_v') (dartInclCompl v₂ a) (dartInclCompl v₂ b) := by
  obtain ⟨p', p, ι, hp'_pos, _, hper', hmin', _, hper, hmin, hmono, hlt, hpow⟩ :=
    deleteVertex_rot_lift_cycle h2 M v₂ d_v'
  exact permIntervalLt_of_mono_index ι hp'_pos hper' hmin' hper hmin hmono hlt hpow hab

end DeleteVertexLift

/-! ### 3. Rotation Lifting Across Facial Chord Splitting -/

section ChordSplitLift

/-- Swaps the two sides of a `PlanarMap.ChordSplit`. -/
@[expose] def chordSplitSwap {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {b_u b_w e : G.Dart} (hface : M.SameFace b_u b_w) (cs : M.ChordSplit b_u b_w e) :
    M.ChordSplit b_w b_u e.symm where
  V₁ := cs.V₂
  V₂ := cs.V₁
  M₁ := cs.M₂
  M₂ := cs.M₁
  union_eq := Set.union_comm cs.V₁ cs.V₂ ▸ cs.union_eq
  inter_eq := by rw [Set.inter_comm, cs.inter_eq, Set.pair_comm]; rfl
  bu_snd_mem := cs.bw_snd_mem
  bw_snd_mem := cs.bu_snd_mem
  adj_subset := fun _ _ h ↦ (cs.adj_subset h).symm
  conn₁ := cs.conn₂
  conn₂ := cs.conn₁
  e_fst_mem₁ := cs.e_snd_mem₂
  e_snd_mem₁ := cs.e_fst_mem₂
  e_fst_mem₂ := cs.e_snd_mem₁
  e_snd_mem₂ := cs.e_fst_mem₁
  outer_mem_or := fun d₀ hd₀ ↦ (cs.outer_mem_or d₀ (hd₀.trans hface.symm)).symm
  inner₁_pow_eq := fun d hd ↦
    have h := cs.inner₂_pow_eq d hd
    ⟨fun hs ↦ h.1 (hs.trans hface.symm), h.2⟩
  inner₂_pow_eq := fun d hd ↦
    have h := cs.inner₁_pow_eq d hd
    ⟨fun hs ↦ h.1 (hs.trans hface.symm), h.2⟩

@[simp]
theorem chordSplitSwap_V₁ {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {b_u b_w e : G.Dart} (hface : M.SameFace b_u b_w) (cs : M.ChordSplit b_u b_w e) :
    (chordSplitSwap hface cs).V₁ = cs.V₂ := rfl

@[simp]
theorem chordSplitSwap_V₂ {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {b_u b_w e : G.Dart} (hface : M.SameFace b_u b_w) (cs : M.ChordSplit b_u b_w e) :
    (chordSplitSwap hface cs).V₂ = cs.V₁ := rfl

private lemma chordSplit_bu_lift {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart} (hu : b_u.fst = e.fst)
    (cs : M.ChordSplit b_u b_w e) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    ∃ d_bu : (G.induce cs.V₁).Dart, dartIncl G cs.V₁ d_bu = b_u ∧
      cs.M₁.SameFace e₁ d_bu ∧ cs.M₁.facePerm e₁ = d_bu := by
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  intro e₁
  obtain ⟨d_bu, hd_bu_eq, hd_bu_sf⟩ | ⟨d₂, hd₂, _⟩ :=
    cs.outer_mem_or b_u (M.sameFace_refl b_u)
  · have hfst : (cs.M₁.facePerm e₁).fst = d_bu.fst := by
      rw [cs.M₁.facePerm_fst]
      apply Subtype.ext; change e.fst = (dartIncl G cs.V₁ d_bu).fst; rw [hd_bu_eq, hu]
    have hfp : cs.M₁.facePerm e₁ = d_bu :=
      cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
        ((cs.M₁.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hd_bu_sf.symm) hfst
    exact ⟨d_bu, hd_bu_eq, hd_bu_sf.symm, hfp⟩
  · exfalso
    have hsnd : b_u.snd = d₂.snd.1 := congrArg (fun d : G.Dart ↦ d.snd) hd₂.symm
    exact cs.bu_snd_mem.2 (hsnd ▸ d₂.snd.2)

private lemma chordSplit_facePerm_eq₁ {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart} (hu : b_u.fst = e.fst)
    (cs : M.ChordSplit b_u b_w e) (d : (G.induce cs.V₁).Dart) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    d ≠ e₁ → cs.M₁.facePerm d ≠ e₁ →
    dartIncl G cs.V₁ (cs.M₁.facePerm d) = M.facePerm (dartIncl G cs.V₁ d) := by
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  intro e₁ hne hfp_ne
  by_cases hsf : cs.M₁.SameFace d e₁
  · obtain ⟨d_bu, hd_bu_eq, _, hfp_e1⟩ := chordSplit_bu_lift hu cs
    obtain ⟨n, hn⟩ := hsf.symm.exists_nat_pow_eq
    have hwalk : ∀ k : ℕ, (cs.M₁.facePerm ^ k) e₁ = e₁ ∨
        (M.SameFace (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ k) e₁)) b_u ∧
         (cs.M₁.facePerm ((cs.M₁.facePerm ^ k) e₁) ≠ e₁ →
           dartIncl G cs.V₁ (cs.M₁.facePerm ((cs.M₁.facePerm ^ k) e₁)) =
             M.facePerm (dartIncl G cs.V₁ ((cs.M₁.facePerm ^ k) e₁)))) := by
      intro k
      induction k with
      | zero => left; rfl
      | succ k ih =>
        set dk := (cs.M₁.facePerm ^ k) e₁
        set dk1 := cs.M₁.facePerm dk
        have hdk1_sf : cs.M₁.SameFace e₁ dk1 :=
          ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]⟩
        have hstep_of_sf : dk1 ≠ e₁ → M.SameFace (dartIncl G cs.V₁ dk1) b_u →
            cs.M₁.facePerm dk1 ≠ e₁ →
            dartIncl G cs.V₁ (cs.M₁.facePerm dk1) = M.facePerm (dartIncl G cs.V₁ dk1) := by
          intro hdk1_ne hsf1 hne_next
          set d₀' := M.facePerm (dartIncl G cs.V₁ dk1)
          have hd₀'_sf : M.SameFace d₀' b_u :=
            (M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hsf1
          have hfst_d₀' : d₀'.fst = (cs.M₁.facePerm dk1).fst.1 := by
            dsimp only [d₀']; rw [M.facePerm_fst, cs.M₁.facePerm_fst]; rfl
          rcases cs.outer_mem_or d₀' hd₀'_sf with
              ⟨d₁', hd₁'_eq, hd₁'_sf⟩ | ⟨d₂', hd₂'_eq, _⟩
          · have hfst_eq : cs.M₁.facePerm dk1 = d₁' := by
              refine cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁ ?_ (Subtype.ext ?_)
              · exact (cs.M₁.sameFace_symm ⟨((k + 2 : ℕ) : ℤ), by
                  rw [zpow_natCast, show k + 2 = k + 1 + 1 by omega, pow_succ', pow_succ',
                    Perm.mul_apply, Perm.mul_apply]⟩).trans hd₁'_sf.symm
              · rw [← hfst_d₀', ← hd₁'_eq]; rfl
            rw [hfst_eq, hd₁'_eq]
          · exfalso
            have hmem₂ : (cs.M₁.facePerm dk1).fst.1 ∈ cs.V₂ := by
              rw [← hfst_d₀', ← hd₂'_eq]; exact d₂'.fst.2
            have hinter : (cs.M₁.facePerm dk1).fst.1 ∈ cs.V₁ ∩ cs.V₂ :=
              ⟨(cs.M₁.facePerm dk1).fst.2, hmem₂⟩
            rw [cs.inter_eq] at hinter
            rcases hinter with hfst_ef | hfst_es
            · have hfst_dbu : (cs.M₁.facePerm dk1).fst = d_bu.fst := by
                apply Subtype.ext; change _ = (dartIncl G cs.V₁ d_bu).fst
                rw [hd_bu_eq, hu]; exact hfst_ef
              have hsf_e1_dbu : cs.M₁.SameFace e₁ d_bu :=
                ⟨(1 : ℤ), by rw [zpow_one]; exact hfp_e1⟩
              have hdk1_next : cs.M₁.facePerm dk1 = d_bu :=
                cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
                  ((cs.M₁.sameFace_symm ⟨((k + 2 : ℕ) : ℤ), by
                    rw [zpow_natCast, show k + 2 = k + 1 + 1 by omega, pow_succ', pow_succ',
                      Perm.mul_apply, Perm.mul_apply]⟩).trans hsf_e1_dbu) hfst_dbu
              exact hdk1_ne (cs.M₁.facePerm.injective (hdk1_next.trans hfp_e1.symm))
            · exact hne_next (cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
                (cs.M₁.sameFace_symm ⟨((k + 2 : ℕ) : ℤ), by
                  rw [zpow_natCast, show k + 2 = k + 1 + 1 by omega, pow_succ', pow_succ',
                    Perm.mul_apply, Perm.mul_apply]⟩) (Subtype.ext hfst_es))
        rw [pow_succ', Perm.mul_apply]
        change dk1 = e₁ ∨ (M.SameFace (dartIncl G cs.V₁ dk1) b_u ∧
          (cs.M₁.facePerm dk1 ≠ e₁ →
            dartIncl G cs.V₁ (cs.M₁.facePerm dk1) = M.facePerm (dartIncl G cs.V₁ dk1)))
        rcases ih with hEq | ⟨hsf_k, hfp_k⟩
        · right
          have hdk1_dbu : dk1 = d_bu := by dsimp only [dk1]; rw [hEq, hfp_e1]
          have hdk1_ne : dk1 ≠ e₁ := fun h ↦ by
            have h1 := congrArg (fun x : (G.induce cs.V₁).Dart ↦ x.fst.1) (hdk1_dbu.symm.trans h)
            change (dartIncl G cs.V₁ d_bu).fst = e.snd at h1
            rw [hd_bu_eq, hu] at h1
            exact e.adj.ne h1
          have hsf1 : M.SameFace (dartIncl G cs.V₁ dk1) b_u := by
            rw [hdk1_dbu, hd_bu_eq]; exact M.sameFace_refl b_u
          exact ⟨hsf1, hstep_of_sf hdk1_ne hsf1⟩
        · by_cases hdk1_e1 : dk1 = e₁
          · exact Or.inl hdk1_e1
          · right
            have heq_fp : dartIncl G cs.V₁ dk1 = M.facePerm (dartIncl G cs.V₁ dk) := hfp_k hdk1_e1
            have hsf1 : M.SameFace (dartIncl G cs.V₁ dk1) b_u := by
              rw [heq_fp]; exact (M.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hsf_k
            exact ⟨hsf1, hstep_of_sf hdk1_e1 hsf1⟩
    rcases hwalk n with hEq | ⟨_, hfp_n⟩
    · exact absurd (hn.symm.trans hEq) hne
    · rw [← hn]; exact hfp_n (hn ▸ hfp_ne)
  · simpa only [pow_one] using (cs.inner₁_pow_eq d hsf).2 1

/-- Away from `{e.fst, e.snd}`, `cs.M₁.rot` agrees identically with `M.rot` via `dartIncl`. -/
theorem chordSplit_rot_eq_away₁ {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart} (hu : b_u.fst = e.fst)
    (cs : M.ChordSplit b_u b_w e) (d : (G.induce cs.V₁).Dart)
    (h1 : d.fst.1 ≠ e.fst) (h2 : d.fst.1 ≠ e.snd) :
    dartIncl G cs.V₁ (cs.M₁.rot d) = M.rot (dartIncl G cs.V₁ d) := by
  let e₁ : (G.induce cs.V₁).Dart :=
    ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
  have hne1 : d.symm ≠ e₁ := fun h ↦ h1 (congrArg (fun x : (G.induce cs.V₁).Dart ↦ x.snd.1) h)
  have hne2 : cs.M₁.facePerm d.symm ≠ e₁ := fun h ↦
    h2 (by
      have := congrArg (fun x : (G.induce cs.V₁).Dart ↦ x.fst.1) h
      rw [cs.M₁.facePerm_fst] at this; exact this)
  simpa [PlanarMap.facePerm_apply] using chordSplit_facePerm_eq₁ hu cs d.symm hne1 hne2

/-- Lifts `permCyclicOrder` around a vertex `v ∈ cs.V₁ \ {e.fst, e.snd}` from `cs.M₁` to `M`. -/
theorem chordSplit_permCyclicOrder_lift₁ {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart} (hu : b_u.fst = e.fst)
    (cs : M.ChordSplit b_u b_w e) (v : V) (hv1 : v ∈ cs.V₁)
    (hne_f : v ≠ e.fst) (hne_s : v ≠ e.snd)
    {a b c : (G.induce cs.V₁).Dart}
    (ha : a.fst = ⟨v, hv1⟩) (hb : b.fst = ⟨v, hv1⟩) (hc : c.fst = ⟨v, hv1⟩)
    (habc : permCyclicOrder cs.M₁.rot a b c) :
    permCyclicOrder M.rot (dartIncl G cs.V₁ a) (dartIncl G cs.V₁ b) (dartIncl G cs.V₁ c) := by
  obtain ⟨p₁, hp₁_pos, hper₁, hmin₁, hsurj₁⟩ := exists_minimalPeriod_rot cs.M₁ a
  obtain ⟨p, hp_pos, hper, hmin, _⟩ := exists_minimalPeriod_rot M (dartIncl G cs.V₁ a)
  have hpow : ∀ i : ℕ,
      (M.rot ^ i) (dartIncl G cs.V₁ a) = dartIncl G cs.V₁ ((cs.M₁.rot ^ i) a) := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hfst_i : ((cs.M₁.rot ^ i) a).fst.1 = v := by
        have h : ∀ t : ℕ, ((cs.M₁.rot ^ t) a).fst = a.fst := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', Perm.mul_apply, cs.M₁.rot_fst, iht]
        rw [h i, ha]
      exact (chordSplit_rot_eq_away₁ hu cs _ (hfst_i.symm ▸ hne_f) (hfst_i.symm ▸ hne_s)).symm
  have hp_eq : p₁ = p := by
    have hp₁_M : (M.rot ^ p₁) (dartIncl G cs.V₁ a) = dartIncl G cs.V₁ a := by
      rw [hpow p₁, hper₁]
    have hm₁_M : ∀ k, 0 < k → k < p₁ →
        (M.rot ^ k) (dartIncl G cs.V₁ a) ≠ dartIncl G cs.V₁ a := fun k hk1 hk2 hEq ↦
      hmin₁ k hk1 hk2 (dartIncl_injective G cs.V₁ ((hpow k).symm.trans hEq))
    exact minimalPeriod_eq_of_eq hp₁_pos hp₁_M hm₁_M hp_pos hper hmin
  subst hp_eq
  obtain ⟨ia, hia, ha_eq⟩ := hsurj₁ a rfl
  obtain ⟨ib, hib, hb_eq⟩ := hsurj₁ b (hb.trans ha.symm)
  obtain ⟨ic, hic, hc_eq⟩ := hsurj₁ c (hc.trans ha.symm)
  exact permCyclicOrder_of_mono_index id hp₁_pos hper₁ hmin₁ hper hmin
    (fun _ _ hij _ ↦ hij) (fun _ hi ↦ hi) (fun i _ ↦ hpow i)
    ⟨ia, hia, ha_eq⟩ ⟨ib, hib, hb_eq⟩ ⟨ic, hic, hc_eq⟩ habc

/-- Lifts `permIntervalLt` around a vertex `v ∈ cs.V₁ \ {e.fst, e.snd}` from `cs.M₁` to `M`. -/
theorem chordSplit_permIntervalLt_lift₁ {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart} (hu : b_u.fst = e.fst)
    (cs : M.ChordSplit b_u b_w e) (v : V) (hv1 : v ∈ cs.V₁)
    (hne_f : v ≠ e.fst) (hne_s : v ≠ e.snd)
    (d_v : (G.induce cs.V₁).Dart) (hdv : d_v.fst = ⟨v, hv1⟩)
    {a b : (G.induce cs.V₁).Dart}
    (hab : permIntervalLt cs.M₁.rot d_v a b) :
    permIntervalLt M.rot (dartIncl G cs.V₁ d_v) (dartIncl G cs.V₁ a) (dartIncl G cs.V₁ b) := by
  obtain ⟨p₁, hp₁_pos, hper₁, hmin₁, _⟩ := exists_minimalPeriod_rot cs.M₁ d_v
  obtain ⟨p, hp_pos, hper, hmin, _⟩ := exists_minimalPeriod_rot M (dartIncl G cs.V₁ d_v)
  have hpow : ∀ i : ℕ,
      (M.rot ^ i) (dartIncl G cs.V₁ d_v) = dartIncl G cs.V₁ ((cs.M₁.rot ^ i) d_v) := fun i ↦ by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      have hfst_i : ((cs.M₁.rot ^ i) d_v).fst.1 = v := by
        have h : ∀ t : ℕ, ((cs.M₁.rot ^ t) d_v).fst = d_v.fst := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', Perm.mul_apply, cs.M₁.rot_fst, iht]
        rw [h i, hdv]
      exact (chordSplit_rot_eq_away₁ hu cs _ (hfst_i.symm ▸ hne_f) (hfst_i.symm ▸ hne_s)).symm
  have hp_eq : p₁ = p := by
    have hp₁_M : (M.rot ^ p₁) (dartIncl G cs.V₁ d_v) = dartIncl G cs.V₁ d_v := by
      rw [hpow p₁, hper₁]
    have hm₁_M : ∀ k, 0 < k → k < p₁ →
        (M.rot ^ k) (dartIncl G cs.V₁ d_v) ≠ dartIncl G cs.V₁ d_v := fun k hk1 hk2 hEq ↦
      hmin₁ k hk1 hk2 (dartIncl_injective G cs.V₁ ((hpow k).symm.trans hEq))
    exact minimalPeriod_eq_of_eq hp₁_pos hp₁_M hm₁_M hp_pos hper hmin
  subst hp_eq
  exact permIntervalLt_of_mono_index id hp₁_pos hper₁ hmin₁ hper hmin
    (fun _ _ hij _ ↦ hij) (fun _ hi ↦ hi) (fun i _ ↦ hpow i) hab

/-- Exact cyclic join of `cs.M₁.rot` (starting at `d_bu`, ending at `e₁.symm`) and `cs.M₂.rot`
(starting at `e₂`, ending at `M.rot⁻¹ b_u`) along `M.rot` around `e.fst`. -/
theorem chordSplit_rot_join₁ {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hu : b_u.fst = e.fst) (hn2 : ¬ M.SameFace b_u e.symm)
    (cs : M.ChordSplit b_u b_w e) :
    let e₁ : (G.induce cs.V₁).Dart :=
      ⟨(⟨e.snd, cs.e_snd_mem₁⟩, ⟨e.fst, cs.e_fst_mem₁⟩), e.adj.symm⟩
    let e₂ : (G.induce cs.V₂).Dart :=
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩
    ∃ (d_bu : (G.induce cs.V₁).Dart) (p₁ p₂ : ℕ),
      dartIncl G cs.V₁ d_bu = b_u ∧ cs.M₁.SameFace e₁ d_bu ∧ 2 ≤ p₁ ∧ 2 ≤ p₂ ∧
      let p := p₁ + p₂ - 1
      (M.rot ^ p) b_u = b_u ∧
      (∀ k : ℕ, 0 < k → k < p → (M.rot ^ k) b_u ≠ b_u) ∧
      (cs.M₁.rot ^ p₁) d_bu = d_bu ∧
      (∀ k : ℕ, 0 < k → k < p₁ → (cs.M₁.rot ^ k) d_bu ≠ d_bu) ∧
      (∀ d : (G.induce cs.V₁).Dart, d.fst = ⟨e.fst, cs.e_fst_mem₁⟩ →
        ∃ i < p₁, (cs.M₁.rot ^ i) d_bu = d) ∧
      (∀ i < p₁, (M.rot ^ i) b_u = dartIncl G cs.V₁ ((cs.M₁.rot ^ i) d_bu)) ∧
      (cs.M₁.rot ^ (p₁ - 1)) d_bu = e₁.symm ∧
      (cs.M₂.rot ^ p₂) e₂ = e₂ ∧
      (∀ k : ℕ, 0 < k → k < p₂ → (cs.M₂.rot ^ k) e₂ ≠ e₂) ∧
      (∀ d : (G.induce cs.V₂).Dart, d.fst = ⟨e.fst, cs.e_fst_mem₂⟩ →
        ∃ j < p₂, (cs.M₂.rot ^ j) e₂ = d) ∧
      (∀ j < p₂, (M.rot ^ (p₁ - 1 + j)) b_u = dartIncl G cs.V₂ ((cs.M₂.rot ^ j) e₂)) := by
  let _ : Finite G.Dart := M.finite_dart
  let _ : Finite (G.induce cs.V₁).Dart := cs.M₁.finite_dart
  let _ : Finite (G.induce cs.V₂).Dart := cs.M₂.finite_dart
  intro e₁ e₂
  obtain ⟨d_bu, hd_bu_eq, hd_bu_sf, hfp_e1⟩ := chordSplit_bu_lift hu cs
  have hd_bu_fst : d_bu.fst = ⟨e.fst, cs.e_fst_mem₁⟩ := by
    apply Subtype.ext; change (dartIncl G cs.V₁ d_bu).fst = e.fst; rw [hd_bu_eq, hu]
  have hrot1_e1s : cs.M₁.rot e₁.symm = d_bu := by
    simpa [PlanarMap.facePerm_apply] using hfp_e1
  have hrot1_away : ∀ d : (G.induce cs.V₁).Dart, d.fst = ⟨e.fst, cs.e_fst_mem₁⟩ → d ≠ e₁.symm →
      dartIncl G cs.V₁ (cs.M₁.rot d) = M.rot (dartIncl G cs.V₁ d) := fun d hd hne ↦ by
    have hne1 : d.symm ≠ e₁ := fun h ↦ hne (Dart.symm_symm d ▸ congrArg Dart.symm h)
    have hne2 : cs.M₁.facePerm d.symm ≠ e₁ := fun h ↦ by
      have hfst := congrArg (fun x : (G.induce cs.V₁).Dart ↦ x.fst.1) h
      rw [cs.M₁.facePerm_fst] at hfst
      exact e.adj.ne ((congrArg Subtype.val hd).symm.trans hfst)
    simpa [PlanarMap.facePerm_apply] using chordSplit_facePerm_eq₁ hu cs d.symm hne1 hne2
  obtain ⟨p₁, hp₁_pos, hper₁, hmin₁, hsurj₁⟩ := exists_minimalPeriod_rot cs.M₁ d_bu
  have hp₁_ge2 : 2 ≤ p₁ := by
    by_contra hlt
    have hp1 : p₁ = 1 := by omega
    have hfix : cs.M₁.rot d_bu = d_bu := by simpa [hp1] using hper₁
    have heq : e₁.symm = d_bu := cs.M₁.rot.injective (hrot1_e1s.trans hfix.symm)
    have hsnd : e.snd = b_u.snd := by
      have := congrArg (fun d : (G.induce cs.V₁).Dart ↦ d.snd.1) heq
      simpa [e₁] using this.trans (congrArg (fun d : G.Dart ↦ d.snd) hd_bu_eq)
    exact cs.bu_snd_mem.2 (hsnd ▸ cs.e_snd_mem₂)
  have hrot1_last : (cs.M₁.rot ^ (p₁ - 1)) d_bu = e₁.symm := by
    apply cs.M₁.rot.injective
    rw [← Perm.mul_apply, ← pow_succ', show p₁ - 1 + 1 = p₁ by omega, hper₁, hrot1_e1s]
  have hpow₁ : ∀ i : ℕ, i < p₁ →
      (M.rot ^ i) b_u = dartIncl G cs.V₁ ((cs.M₁.rot ^ i) d_bu) := fun i hi ↦ by
    induction i with
    | zero => simpa using hd_bu_eq.symm
    | succ i ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih (by omega)]
      have hfst_i : ((cs.M₁.rot ^ i) d_bu).fst = ⟨e.fst, cs.e_fst_mem₁⟩ := by
        have h : ∀ t : ℕ, ((cs.M₁.rot ^ t) d_bu).fst = d_bu.fst := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', Perm.mul_apply, cs.M₁.rot_fst, iht]
        rw [h i, hd_bu_fst]
      have hne_i : (cs.M₁.rot ^ i) d_bu ≠ e₁.symm := fun heq ↦ by
        have hi_eq := pow_inj_of_minimalPeriod (by omega) (by omega) hmin₁
          (heq.trans hrot1_last.symm)
        omega
      exact (hrot1_away _ hfst_i hne_i).symm
  -- Side 2: `a_u = M.facePerm⁻¹ b_u` lifts to `cs.M₂`
  let a_u : G.Dart := M.facePerm⁻¹ b_u
  have hfp_au : M.facePerm a_u = b_u := Equiv.apply_symm_apply M.facePerm b_u
  have hau_sf : M.SameFace a_u b_u := ⟨1, by rw [zpow_one]; exact hfp_au⟩
  have hau_snd : a_u.snd = e.fst := by rw [← M.facePerm_fst a_u, hfp_au, hu]
  have hau_lift : ∃ a₂ : (G.induce cs.V₂).Dart, dartIncl G cs.V₂ a₂ = a_u ∧
      cs.M₂.SameFace a₂ e₂ ∧ cs.M₂.facePerm a₂ = e₂ := by
    rcases cs.outer_mem_or a_u hau_sf with ⟨a₁, ha₁_eq, ha₁_sf⟩ | ⟨a₂, ha₂_eq, ha₂_sf⟩
    · exfalso
      have hfp_a1 : cs.M₁.facePerm a₁ = d_bu := by
        refine cs.M₁.eq_of_sameFace_of_fst_eq cs.conn₁
          ((cs.M₁.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans (ha₁_sf.trans hd_bu_sf)) ?_
        rw [cs.M₁.facePerm_fst]; apply Subtype.ext
        change (dartIncl G cs.V₁ a₁).snd = _; rw [ha₁_eq, hau_snd, hd_bu_fst]
      have ha1_e1 : a₁ = e₁ := cs.M₁.facePerm.injective (hfp_a1.trans hfp_e1.symm)
      have h_es : e.symm = a_u := by rw [← ha₁_eq, ha1_e1]; rfl
      exact hn2 (M.sameFace_symm (h_es ▸ hau_sf))
    · have hfp_a2 : cs.M₂.facePerm a₂ = e₂ := by
        refine cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
          ((cs.M₂.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans ha₂_sf) ?_
        rw [cs.M₂.facePerm_fst]; apply Subtype.ext
        change (dartIncl G cs.V₂ a₂).snd = _; rw [ha₂_eq, hau_snd]
      exact ⟨a₂, ha₂_eq, ha₂_sf, hfp_a2⟩
  obtain ⟨a₂, ha₂_eq, _, hfp_a2⟩ := hau_lift
  have hrot2_a2s : cs.M₂.rot a₂.symm = e₂ := by
    simpa [PlanarMap.facePerm_apply] using hfp_a2
  have hrot_au_s : M.rot a_u.symm = b_u := by
    simpa [PlanarMap.facePerm_apply] using hfp_au
  have hrot2_away : ∀ d : (G.induce cs.V₂).Dart, d.fst = ⟨e.fst, cs.e_fst_mem₂⟩ → d ≠ a₂.symm →
      dartIncl G cs.V₂ (cs.M₂.rot d) = M.rot (dartIncl G cs.V₂ d) := fun d hd hne ↦ by
    have hns : ¬ cs.M₂.SameFace d.symm e₂ := fun hsf ↦ by
      have hfp_eq : cs.M₂.facePerm d.symm = e₂ := by
        refine cs.M₂.eq_of_sameFace_of_fst_eq cs.conn₂
          ((cs.M₂.sameFace_symm ⟨1, by rw [zpow_one]⟩).trans hsf) ?_
        rw [cs.M₂.facePerm_fst]; exact hd
      have hds_a2 : d.symm = a₂ := cs.M₂.facePerm.injective (hfp_eq.trans hfp_a2.symm)
      exact hne (Dart.symm_symm d ▸ congrArg Dart.symm hds_a2)
    simpa [PlanarMap.facePerm_apply, pow_one] using (cs.inner₂_pow_eq d.symm hns).2 1
  obtain ⟨p₂, hp₂_pos, hper₂, hmin₂, hsurj₂⟩ := exists_minimalPeriod_rot cs.M₂ e₂
  have hp₂_ge2 : 2 ≤ p₂ := by
    by_contra hlt
    have hp2 : p₂ = 1 := by omega
    have hfix : cs.M₂.rot e₂ = e₂ := by simpa [hp2] using hper₂
    have heq : a₂.symm = e₂ := cs.M₂.rot.injective (hrot2_a2s.trans hfix.symm)
    have h_au_es : a_u = e.symm := by
      have h1 := congrArg (fun d : (G.induce cs.V₂).Dart ↦ dartIncl G cs.V₂ d.symm) heq
      rw [Dart.symm_symm, ha₂_eq] at h1
      exact h1
    exact hn2 (M.sameFace_symm (h_au_es ▸ hau_sf))
  have hrot2_last : (cs.M₂.rot ^ (p₂ - 1)) e₂ = a₂.symm := by
    apply cs.M₂.rot.injective
    rw [← Perm.mul_apply, ← pow_succ', show p₂ - 1 + 1 = p₂ by omega, hper₂, hrot2_a2s]
  have hpow₂ : ∀ j : ℕ, j < p₂ →
      (M.rot ^ (p₁ - 1 + j)) b_u = dartIncl G cs.V₂ ((cs.M₂.rot ^ j) e₂) := fun j hj ↦ by
    induction j with
    | zero =>
      rw [add_zero, hpow₁ (p₁ - 1) (by omega), hrot1_last, pow_zero, Perm.one_apply]
      rfl
    | succ j ih =>
      rw [show p₁ - 1 + (j + 1) = (p₁ - 1 + j) + 1 by omega, pow_succ', pow_succ',
        Perm.mul_apply, Perm.mul_apply, ih (by omega)]
      have hfst_j : ((cs.M₂.rot ^ j) e₂).fst = ⟨e.fst, cs.e_fst_mem₂⟩ := by
        have h : ∀ t : ℕ, ((cs.M₂.rot ^ t) e₂).fst = e₂.fst := fun t ↦ by
          induction t with
          | zero => rfl
          | succ t iht => rw [pow_succ', Perm.mul_apply, cs.M₂.rot_fst, iht]
        exact h j
      have hne_j : (cs.M₂.rot ^ j) e₂ ≠ a₂.symm := fun heq ↦ by
        have hj_eq := pow_inj_of_minimalPeriod (by omega) (by omega) hmin₂
          (heq.trans hrot2_last.symm)
        omega
      exact (hrot2_away _ hfst_j hne_j).symm
  -- Total period `p = p₁ + p₂ - 1`
  let p := p₁ + p₂ - 1
  have hp_per : (M.rot ^ p) b_u = b_u := by
    rw [show p = (p₁ - 1 + (p₂ - 1)) + 1 by omega, pow_succ', Perm.mul_apply,
      hpow₂ (p₂ - 1) (by omega), hrot2_last]
    have h_incl : dartIncl G cs.V₂ a₂.symm = a_u.symm := by rw [← dartIncl_symm, ha₂_eq]
    rw [h_incl, hrot_au_s]
  have hp_min : ∀ k : ℕ, 0 < k → k < p → (M.rot ^ k) b_u ≠ b_u := fun k hk1 hk2 hEq ↦ by
    by_cases hkp₁ : k < p₁
    · rw [hpow₁ k hkp₁] at hEq
      exact hmin₁ k hk1 hkp₁ (dartIncl_injective G cs.V₁ (hEq.trans hd_bu_eq.symm))
    · have hk_ge : p₁ - 1 < k := by omega
      have hj_lt : k - (p₁ - 1) < p₂ := by omega
      have h1 := hpow₂ (k - (p₁ - 1)) hj_lt
      rw [show p₁ - 1 + (k - (p₁ - 1)) = k by omega] at h1
      rw [h1] at hEq
      have hsnd_bu : (dartIncl G cs.V₂ ((cs.M₂.rot ^ (k - (p₁ - 1))) e₂)).snd = b_u.snd :=
        congrArg (fun d : G.Dart ↦ d.snd) hEq
      exact cs.bu_snd_mem.2 (hsnd_bu ▸ ((cs.M₂.rot ^ (k - (p₁ - 1))) e₂).snd.2)
  exact ⟨d_bu, p₁, p₂, hd_bu_eq, hd_bu_sf, hp₁_ge2, hp₂_ge2, hp_per, hp_min,
    hper₁, hmin₁, fun d hd ↦ hsurj₁ d (hd.trans hd_bu_fst.symm), hpow₁, hrot1_last,
    hper₂, hmin₂, fun d hd ↦ hsurj₂ d hd, hpow₂⟩

/-- Lifts `permIntervalLt` from `cs.M₁.rot` (starting at `d_bu`) to `M.rot` (starting at `b_u`). -/
theorem chordSplit_permIntervalLt_join₁_left {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hu : b_u.fst = e.fst) (hn2 : ¬ M.SameFace b_u e.symm)
    (cs : M.ChordSplit b_u b_w e)
    {d_bu : (G.induce cs.V₁).Dart} (hd_bu : dartIncl G cs.V₁ d_bu = b_u)
    {a b : (G.induce cs.V₁).Dart} (hab : permIntervalLt cs.M₁.rot d_bu a b) :
    permIntervalLt M.rot b_u (dartIncl G cs.V₁ a) (dartIncl G cs.V₁ b) := by
  obtain ⟨d_bu', p₁, p₂, hd_bu', _, _, hp₂_ge2, hp_per, hp_min, hper₁, hmin₁, _, hpow₁,
    _, _, _, _, _⟩ := chordSplit_rot_join₁ hu hn2 cs
  obtain rfl : d_bu' = d_bu := dartIncl_injective G cs.V₁ (hd_bu'.trans hd_bu.symm)
  obtain ⟨i, j, q₁, hij, hjq, rfl, rfl, hq₁, hmq₁⟩ := hab
  have hqp : q₁ = p₁ := minimalPeriod_eq_of_eq (by omega) hq₁ hmq₁ (by omega) hper₁ hmin₁
  subst q₁
  exact ⟨i, j, p₁ + p₂ - 1, hij, by omega, hpow₁ i (by omega), hpow₁ j hjq, hp_per, hp_min⟩

/-- Lifts `permIntervalLt` from `cs.M₂.rot` (starting at `e₂`) to `M.rot` (starting at `b_u`). -/
theorem chordSplit_permIntervalLt_join₁_right {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hu : b_u.fst = e.fst) (hn2 : ¬ M.SameFace b_u e.symm)
    (cs : M.ChordSplit b_u b_w e)
    {a b : (G.induce cs.V₂).Dart}
    (hab : permIntervalLt cs.M₂.rot
      ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩ a b) :
    permIntervalLt M.rot b_u (dartIncl G cs.V₂ a) (dartIncl G cs.V₂ b) := by
  obtain ⟨_, p₁, p₂, _, _, hp₁_ge2, _, hp_per, hp_min, _, _, _, _, _,
    hper₂, hmin₂, _, hpow₂⟩ := chordSplit_rot_join₁ hu hn2 cs
  obtain ⟨i, j, q₂, hij, hjq, rfl, rfl, hq₂, hmq₂⟩ := hab
  have hqp : q₂ = p₂ := minimalPeriod_eq_of_eq (by omega) hq₂ hmq₂ (by omega) hper₂ hmin₂
  subst q₂
  exact ⟨p₁ - 1 + i, p₁ - 1 + j, p₁ + p₂ - 1, by omega, by omega,
    hpow₂ i (by omega), hpow₂ j hjq, hp_per, hp_min⟩

/-- Around `e.fst`, every `cs.M₁` dart precedes every `cs.M₂` dart along `M.rot` from `b_u`,
provided at least one of them is not the chord `e`. -/
theorem chordSplit_permIntervalLt_join₁_cross {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} {b_u b_w e : G.Dart}
    (hu : b_u.fst = e.fst) (hn2 : ¬ M.SameFace b_u e.symm)
    (cs : M.ChordSplit b_u b_w e)
    {a : (G.induce cs.V₁).Dart} {b : (G.induce cs.V₂).Dart}
    (ha : a.fst = ⟨e.fst, cs.e_fst_mem₁⟩) (hb : b.fst = ⟨e.fst, cs.e_fst_mem₂⟩)
    (hne : a ≠ ⟨(⟨e.fst, cs.e_fst_mem₁⟩, ⟨e.snd, cs.e_snd_mem₁⟩), e.adj⟩ ∨
      b ≠ ⟨(⟨e.fst, cs.e_fst_mem₂⟩, ⟨e.snd, cs.e_snd_mem₂⟩), e.adj⟩) :
    permIntervalLt M.rot b_u (dartIncl G cs.V₁ a) (dartIncl G cs.V₂ b) := by
  obtain ⟨d_bu, p₁, p₂, _, _, hp₁_ge2, hp₂_ge2, hp_per, hp_min, _, _, hsurj₁, hpow₁,
    hlast₁, _, _, hsurj₂, hpow₂⟩ := chordSplit_rot_join₁ hu hn2 cs
  obtain ⟨i, hi, rfl⟩ := hsurj₁ a ha
  obtain ⟨j, hj, rfl⟩ := hsurj₂ b hb
  have hij : i < p₁ - 1 + j := by
    rcases hne with hne₁ | hne₂
    · have hi_ne : i ≠ p₁ - 1 := fun hi_eq ↦ hne₁ (by subst hi_eq; exact hlast₁)
      omega
    · have hj_ne : j ≠ 0 := fun hj_eq ↦ hne₂ (by subst hj_eq; rfl)
      omega
  exact ⟨i, p₁ - 1 + j, p₁ + p₂ - 1, hij, by omega, hpow₁ i hi, hpow₂ j hj, hp_per, hp_min⟩

end ChordSplitLift

end PaperLib.Order.Dimension
