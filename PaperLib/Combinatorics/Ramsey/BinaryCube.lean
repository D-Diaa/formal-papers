module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Heterogeneous Binary Cube Lemma and Cube Coloring Thresholds

This module develops monochromatic binary subcubes in finite product grids `Fin r → Fin (m + 1)`:

1. **Binary cube solvability**: `Combinatorics.IsBinaryCubeSolvableOn` (for an arbitrary palette
   type `C : Type*`) and `Combinatorics.IsBinaryCubeSolvable r c m`, equivalence across arbitrary
   palettes of cardinality `c` (`Combinatorics.isBinaryCubeSolvable_iff_forall_card`), and upward
   dimension monotonicity (`Combinatorics.IsBinaryCubeSolvable.mono_dim`).
2. **Heterogeneous binary cube lemma**: `Combinatorics.exists_binaryCube_of_hetero`, proving that
   whenever `|C| ≤ m_{r-1}` and `m_{i+1}^3 ≤ m_i` for `i + 1 < r`, every `C`-coloring of
   `∀ i : Fin r, Fin (m i + 1)` admits a monochromatic full binary subcube `∏ i, {k i, l i}` with
   `k i < l i`.
3. **Binary cube thresholds**: `Combinatorics.binaryCubeThreshold`, attainment, threshold
   equivalence, the explicit bound `binaryCubeThreshold r c ≤ c ^ (3 ^ (r - 1))`, and exact
   small-dimension evaluations (`r = 0` and `r = 1`).

## Main declarations

- `Combinatorics.IsBinaryCubeSolvableOn`, `Combinatorics.IsBinaryCubeSolvable`,
  `Combinatorics.isBinaryCubeSolvable_iff_fin`,
  `Combinatorics.isBinaryCubeSolvable_iff_forall_card`,
  `Combinatorics.IsBinaryCubeSolvable.exists_mono_cube_of_card`,
  `Combinatorics.IsBinaryCubeSolvable.mono_dim`
- `Combinatorics.exists_binaryCube_of_hetero`, `Combinatorics.exists_isBinaryCubeSolvable`
- `Combinatorics.binaryCubeThreshold`, `Combinatorics.isBinaryCubeSolvable_binaryCubeThreshold`,
  `Combinatorics.binaryCubeThreshold_le`, `Combinatorics.binaryCubeThreshold_le_iff`,
  `Combinatorics.binaryCubeThreshold_le_pow_three_pow`,
  `Combinatorics.binaryCubeThreshold_zero_left`, `Combinatorics.binaryCubeThreshold_one_left`
-/

public section

open scoped Finset

namespace Combinatorics

section BinaryCube

universe v

/-- `IsBinaryCubeSolvableOn r m C` holds when every `C`-coloring of `(Fin (m + 1)) ^ r` is
constant on a full binary subcube `∏ i, {k i, l i}` with `k i < l i`. -/
def IsBinaryCubeSolvableOn (r m : ℕ) (C : Type v) : Prop :=
  ∀ f : (Fin r → Fin (m + 1)) → C,
    ∃ k l : Fin r → Fin (m + 1), (∀ i, k i < l i) ∧
      ∀ a b : Fin r → Fin (m + 1),
        (∀ i, a i = k i ∨ a i = l i) → (∀ i, b i = k i ∨ b i = l i) → f a = f b

/-- Definitional equality for `Combinatorics.IsBinaryCubeSolvableOn`. -/
theorem isBinaryCubeSolvableOn_def (r m : ℕ) (C : Type v) :
    IsBinaryCubeSolvableOn r m C =
      (∀ f : (Fin r → Fin (m + 1)) → C,
        ∃ k l : Fin r → Fin (m + 1), (∀ i, k i < l i) ∧
          ∀ a b : Fin r → Fin (m + 1),
            (∀ i, a i = k i ∨ a i = l i) → (∀ i, b i = k i ∨ b i = l i) → f a = f b) := by
  rfl

/-- Characterization of `Combinatorics.IsBinaryCubeSolvableOn`. -/
theorem isBinaryCubeSolvableOn_iff {r m : ℕ} {C : Type v} :
    IsBinaryCubeSolvableOn r m C ↔
      ∀ f : (Fin r → Fin (m + 1)) → C,
        ∃ k l : Fin r → Fin (m + 1), (∀ i, k i < l i) ∧
          ∀ a b : Fin r → Fin (m + 1),
            (∀ i, a i = k i ∨ a i = l i) → (∀ i, b i = k i ∨ b i = l i) → f a = f b := by
  rfl

/-- Upward persistence of `Combinatorics.IsBinaryCubeSolvableOn` in the grid size `m`. -/
theorem IsBinaryCubeSolvableOn.mono_dim {r m₁ m₂ : ℕ} {C : Type v} (hm : m₁ ≤ m₂)
    (h : IsBinaryCubeSolvableOn r m₁ C) : IsBinaryCubeSolvableOn r m₂ C := by
  intro f
  let cast : Fin (m₁ + 1) → Fin (m₂ + 1) := Fin.castLE (Nat.succ_le_succ hm)
  obtain ⟨k, l, hkl, hconst⟩ := h fun v ↦ f (cast ∘ v)
  refine ⟨cast ∘ k, cast ∘ l, fun i ↦ hkl i, fun a b ha hb ↦ ?_⟩
  let mk : (Fin r → Fin (m₂ + 1)) → (Fin r → Fin (m₁ + 1)) := fun v i ↦
    if hlt : (v i).1 ≤ m₁ then ⟨(v i).1, Nat.lt_succ_of_le hlt⟩ else k i
  have hmk : ∀ v : Fin r → Fin (m₂ + 1), (∀ i, v i = cast (k i) ∨ v i = cast (l i)) →
      cast ∘ mk v = v ∧ ∀ i, mk v i = k i ∨ mk v i = l i := by
    intro v hv
    refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases hv i with hvi | hvi
      · simp [mk, hvi, Fin.is_le (k i), cast]
      · simp [mk, hvi, Fin.is_le (l i), cast]
    · rcases hv i with hvi | hvi
      · left; apply Fin.ext; simp [mk, hvi, Fin.is_le (k i), cast]
      · right; apply Fin.ext; simp [mk, hvi, Fin.is_le (l i), cast]
  obtain ⟨ha₁, ha₂⟩ := hmk a ha
  obtain ⟨hb₁, hb₂⟩ := hmk b hb
  simpa [Function.comp_apply, ha₁, hb₁] using hconst (mk a) (mk b) ha₂ hb₂

/-- `IsBinaryCubeSolvable r c m` holds when every `Fin c`-coloring of `(Fin (m + 1)) ^ r` is
constant on a full binary subcube `∏ i, {k i, l i}` with `k i < l i`. -/
def IsBinaryCubeSolvable (r c m : ℕ) : Prop :=
  IsBinaryCubeSolvableOn r m (Fin c)

/-- Definitional equality for `Combinatorics.IsBinaryCubeSolvable`. -/
theorem isBinaryCubeSolvable_def (r c m : ℕ) :
    IsBinaryCubeSolvable r c m = IsBinaryCubeSolvableOn r m (Fin c) := by
  rfl

/-- Characterization of `Combinatorics.IsBinaryCubeSolvable` on the canonical finite palette
`Fin c`. -/
theorem isBinaryCubeSolvable_iff_fin {r c m : ℕ} :
    IsBinaryCubeSolvable r c m ↔
      ∀ f : (Fin r → Fin (m + 1)) → Fin c,
        ∃ k l : Fin r → Fin (m + 1), (∀ i, k i < l i) ∧
          ∀ a b : Fin r → Fin (m + 1),
            (∀ i, a i = k i ∨ a i = l i) → (∀ i, b i = k i ∨ b i = l i) → f a = f b := by
  rfl

/-- Elimination of `Combinatorics.IsBinaryCubeSolvable` onto any finite palette `C : Type*` of
cardinality `c`. -/
theorem IsBinaryCubeSolvable.exists_mono_cube_of_card {C : Type*} [Fintype C]
    {r c m : ℕ} (h : IsBinaryCubeSolvable r c m) (hC : Fintype.card C = c)
    (f : (Fin r → Fin (m + 1)) → C) :
    ∃ k l : Fin r → Fin (m + 1), (∀ i, k i < l i) ∧
      ∀ a b : Fin r → Fin (m + 1),
        (∀ i, a i = k i ∨ a i = l i) → (∀ i, b i = k i ∨ b i = l i) → f a = f b := by
  let eC : C ≃ Fin c := Fintype.equivFinOfCardEq hC
  obtain ⟨k, l, hkl, hconst⟩ := isBinaryCubeSolvable_iff_fin.mp h fun v ↦ eC (f v)
  exact ⟨k, l, hkl, fun a b ha hb ↦ eC.injective (hconst a b ha hb)⟩

/-- Universe-polymorphic characterization of `Combinatorics.IsBinaryCubeSolvable` over all finite
palettes `C : Type v` of cardinality `c`. -/
theorem isBinaryCubeSolvable_iff_forall_card {r c m : ℕ} :
    IsBinaryCubeSolvable r c m ↔
      ∀ (C : Type v) [Fintype C], Fintype.card C = c → IsBinaryCubeSolvableOn r m C := by
  constructor
  · intro h C _ hC f
    exact h.exists_mono_cube_of_card hC f
  · intro h
    let eC : Fin c ≃ ULift.{v} (Fin c) := Equiv.ulift.symm
    have hcard : Fintype.card (ULift.{v} (Fin c)) = c := by simp
    intro f
    obtain ⟨k, l, hkl, hconst⟩ := h (ULift.{v} (Fin c)) hcard fun v ↦ eC (f v)
    exact ⟨k, l, hkl, fun a b ha hb ↦ eC.injective (hconst a b ha hb)⟩

/-- Upward persistence of `Combinatorics.IsBinaryCubeSolvable` in the grid size `m`. -/
theorem IsBinaryCubeSolvable.mono_dim {r c m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : IsBinaryCubeSolvable r c m₁) : IsBinaryCubeSolvable r c m₂ :=
  IsBinaryCubeSolvableOn.mono_dim hm h

private lemma card_lt_pairs_le (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 } ≤ n ^ 2 := by
  let P := { p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2 }
  change Fintype.card P ≤ n ^ 2
  let e : (P ⊕ P) ⊕ Fin (n + 1) ≃ Fin (n + 1) × Fin (n + 1) :=
    { toFun := fun
        | Sum.inl (Sum.inl ⟨p, _⟩) => p
        | Sum.inl (Sum.inr ⟨(a, b), _⟩) => (b, a)
        | Sum.inr a => (a, a)
      invFun := fun (a, b) ↦
        if h₁ : a < b then Sum.inl (Sum.inl ⟨(a, b), h₁⟩)
        else if h₂ : b < a then Sum.inl (Sum.inr ⟨(b, a), h₂⟩)
        else Sum.inr a
      left_inv := by
        rintro ((⟨⟨a, b⟩, h⟩ | ⟨⟨a, b⟩, h⟩) | a)
        · simp [h]
        · simp [h, not_lt.mpr h.le]
        · simp
      right_inv := by
        rintro ⟨a, b⟩
        rcases lt_trichotomy a b with h | rfl | h
        · simp [h]
        · simp
        · simp [h, not_lt.mpr h.le] }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hmul : n * (n + 1) ≤ 2 * n ^ 2 := by
    calc n * (n + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n (by omega)
      _ = 2 * n ^ 2 := by ring
  have hsq : (n + 1) * (n + 1) = n * (n + 1) + (n + 1) := by ring
  omega

private lemma exists_binaryCube_hetero_aux {C : Type*} [Fintype C] [Nonempty C] :
    ∀ (r' : ℕ) (m : Fin (r' + 1) → ℕ),
      Fintype.card C ≤ m (Fin.last r') →
      (∀ i : Fin r', (m i.succ) ^ 3 ≤ m i.castSucc) →
      1 ≤ m 0 ∧
      Fintype.card
        ((∀ i : Fin (r' + 1), { p : Fin (m i + 1) × Fin (m i + 1) // p.1 < p.2 }) × C) ≤
        (m 0) ^ 3 ∧
      ∀ f : (∀ i : Fin (r' + 1), Fin (m i + 1)) → C,
        ∃ (p : ∀ i : Fin (r' + 1), { q : Fin (m i + 1) × Fin (m i + 1) // q.1 < q.2 })
          (col : C), ∀ a : ∀ i : Fin (r' + 1), Fin (m i + 1),
            (∀ i, a i = (p i).1.1 ∨ a i = (p i).1.2) → f a = col := by
  intro r'
  induction r' with
  | zero =>
    intro m hm_last _
    have hm0 : 1 ≤ m 0 := le_trans Fintype.card_pos (by simpa using hm_last)
    refine ⟨hm0, ?_, fun f ↦ ?_⟩
    · have hpi : Fintype.card
          (∀ i : Fin 1, { p : Fin (m i + 1) × Fin (m i + 1) // p.1 < p.2 }) =
          Fintype.card { p : Fin (m 0 + 1) × Fin (m 0 + 1) // p.1 < p.2 } := by
        calc Fintype.card (∀ i : Fin 1, _) =
            ∏ i : Fin 1, Fintype.card { p : Fin (m i + 1) × Fin (m i + 1) // p.1 < p.2 } :=
              Fintype.card_pi
          _ = Fintype.card { p : Fin (m 0 + 1) × Fin (m 0 + 1) // p.1 < p.2 } :=
              Fin.prod_univ_one _
      rw [Fintype.card_prod, hpi]
      have hp := card_lt_pairs_le (m 0) hm0
      calc Fintype.card { p : Fin (m 0 + 1) × Fin (m 0 + 1) // p.1 < p.2 } * Fintype.card C
          ≤ (m 0) ^ 2 * m 0 := Nat.mul_le_mul hp (by simpa using hm_last)
        _ = (m 0) ^ 3 := by ring
    · let φ (t : Fin (m 0 + 1)) : ∀ i : Fin 1, Fin (m i + 1) := fun i ↦
        Fin.cast (by rw [Fin.eq_zero i]) t
      have hcard : Fintype.card C < Fintype.card (Fin (m 0 + 1)) := by
        simpa [Fintype.card_fin] using Nat.lt_succ_of_le hm_last
      obtain ⟨t₁, t₂, htne, hteq⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (m 0 + 1) ↦ f (φ t)) hcard
      wlog hlt : t₁ < t₂ generalizing t₁ t₂
      · exact this t₂ t₁ htne.symm hteq.symm (lt_of_le_of_ne (not_lt.mp hlt) htne.symm)
      refine ⟨fun i ↦ ⟨(φ t₁ i, φ t₂ i), by simpa [φ] using hlt⟩, f (φ t₁), fun a ha ↦ ?_⟩
      rcases ha 0 with ha0 | ha0
      · have : a = φ t₁ := funext fun i ↦ by rw [Fin.eq_zero i]; exact ha0
        rw [this]
      · have : a = φ t₂ := funext fun i ↦ by rw [Fin.eq_zero i]; exact ha0
        rw [this]; exact hteq.symm
  | succ r' ih =>
    intro m hm_last hm_step
    let mT : Fin (r' + 1) → ℕ := fun i ↦ m i.succ
    have hmT_last : Fintype.card C ≤ mT (Fin.last r') := hm_last
    have hmT_step : ∀ i : Fin r', (mT i.succ) ^ 3 ≤ mT i.castSucc := fun i ↦ hm_step i.succ
    obtain ⟨hmT0, hcardT, hsolT⟩ := ih mT hmT_last hmT_step
    have hle0 : (m 1) ^ 3 ≤ m 0 := hm_step 0
    have hcard_le : Fintype.card ((∀ i : Fin (r' + 1),
        { q : Fin (mT i + 1) × Fin (mT i + 1) // q.1 < q.2 }) × C) ≤ m 0 :=
      hcardT.trans hle0
    have hm0 : 1 ≤ m 0 := le_trans (Nat.one_le_pow 3 (m 1) hmT0) hle0
    refine ⟨hm0, ?_, fun f ↦ ?_⟩
    · have hprod : Fintype.card (∀ i : Fin (r' + 2),
          { p : Fin (m i + 1) × Fin (m i + 1) // p.1 < p.2 }) =
          Fintype.card { p : Fin (m 0 + 1) × Fin (m 0 + 1) // p.1 < p.2 } *
            Fintype.card (∀ i : Fin (r' + 1),
              { q : Fin (mT i + 1) × Fin (mT i + 1) // q.1 < q.2 }) := by
        simp only [Fintype.card_pi, Fin.prod_univ_succ, mT]
      rw [Fintype.card_prod, hprod, mul_assoc, ← Fintype.card_prod]
      calc Fintype.card { p : Fin (m 0 + 1) × Fin (m 0 + 1) // p.1 < p.2 } *
            Fintype.card ((∀ i : Fin (r' + 1),
              { q : Fin (mT i + 1) × Fin (mT i + 1) // q.1 < q.2 }) × C)
          ≤ (m 0) ^ 2 * m 0 := Nat.mul_le_mul (card_lt_pairs_le (m 0) hm0) hcard_le
        _ = (m 0) ^ 3 := by ring
    · let choice (x : Fin (m 0 + 1)) := hsolT (fun ν ↦ f (Fin.cons x ν))
      let G : Fin (m 0 + 1) → (∀ i : Fin (r' + 1),
          { q : Fin (mT i + 1) × Fin (mT i + 1) // q.1 < q.2 }) × C :=
        fun x ↦ ((choice x).choose, (choice x).choose_spec.choose)
      have hcard : Fintype.card ((∀ i : Fin (r' + 1),
          { q : Fin (mT i + 1) × Fin (mT i + 1) // q.1 < q.2 }) × C) <
          Fintype.card (Fin (m 0 + 1)) := by
        simpa [Fintype.card_fin] using Nat.lt_succ_of_le hcard_le
      obtain ⟨x₁, x₂, hxne, hxeq⟩ := Fintype.exists_ne_map_eq_of_card_lt G hcard
      wlog hlt : x₁ < x₂ generalizing x₁ x₂
      · exact this x₂ x₁ hxne.symm hxeq.symm (lt_of_le_of_ne (not_lt.mp hlt) hxne.symm)
      have hp_eq : (choice x₁).choose = (choice x₂).choose := (Prod.ext_iff.mp hxeq).1
      have hcol_eq : (choice x₁).choose_spec.choose = (choice x₂).choose_spec.choose :=
        (Prod.ext_iff.mp hxeq).2
      let p : ∀ i : Fin (r' + 2), { q : Fin (m i + 1) × Fin (m i + 1) // q.1 < q.2 } :=
        Fin.cons (α := fun i ↦ { q : Fin (m i + 1) × Fin (m i + 1) // q.1 < q.2 })
          ⟨(x₁, x₂), hlt⟩ (choice x₁).choose
      refine ⟨p, (choice x₁).choose_spec.choose, fun a ha ↦ ?_⟩
      have ha_tail : ∀ i : Fin (r' + 1), a i.succ = ((choice x₁).choose i).1.1 ∨
          a i.succ = ((choice x₁).choose i).1.2 := fun i ↦ by simpa [p] using ha i.succ
      have ha0 : a 0 = x₁ ∨ a 0 = x₂ := by simpa [p] using ha 0
      have ha_cons : a = Fin.cons (a 0) (fun i ↦ a i.succ) := (Fin.cons_self_tail a).symm
      rw [ha_cons]
      rcases ha0 with h0 | h0
      · rw [h0]; exact (choice x₁).choose_spec.choose_spec _ ha_tail
      · rw [h0]
        have ha_tail₂ : ∀ i : Fin (r' + 1), a i.succ = ((choice x₂).choose i).1.1 ∨
            a i.succ = ((choice x₂).choose i).1.2 := by simpa [hp_eq] using ha_tail
        exact ((choice x₂).choose_spec.choose_spec _ ha_tail₂).trans hcol_eq.symm

/-- Heterogeneous binary cube lemma: whenever `|C| ≤ m_{r-1}` and `m_{i+1}^3 ≤ m_i` for
`i + 1 < r`, every coloring of `∀ i, Fin (m i + 1)` into `C` is constant on a full binary
subcube `∏ i, {k i, l i}` with `k i < l i`. -/
theorem exists_binaryCube_of_hetero {C : Type*} [Fintype C] [Nonempty C]
    {r : ℕ} (hr : 1 ≤ r) (m : Fin r → ℕ)
    (hm_last : Fintype.card C ≤ m ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)
    (hm_step : ∀ i : Fin (r - 1), (m ⟨i.1 + 1, by omega⟩) ^ 3 ≤ m ⟨i.1, by omega⟩)
    (f : (∀ i : Fin r, Fin (m i + 1)) → C) :
    ∃ k l : ∀ i : Fin r, Fin (m i + 1), (∀ i, k i < l i) ∧
      ∀ a b : ∀ i : Fin r, Fin (m i + 1),
        (∀ i, a i = k i ∨ a i = l i) → (∀ i, b i = k i ∨ b i = l i) → f a = f b := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨p, col, hcol⟩ := (exists_binaryCube_hetero_aux r' m hm_last hm_step).2.2 f
  exact ⟨fun i ↦ (p i).1.1, fun i ↦ (p i).1.2, fun i ↦ (p i).2,
    fun a b ha hb ↦ (hcol a ha).trans (hcol b hb).symm⟩

private lemma isBinaryCubeSolvable_pow_three_pow {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    IsBinaryCubeSolvable r c (c ^ (3 ^ (r - 1))) := by
  intro f
  let m : Fin r → ℕ := fun i ↦ c ^ (3 ^ (r - 1 - i.1))
  have hm_last : Fintype.card (Fin c) ≤ m ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by
    simp [m]
  have hm_step : ∀ i : Fin (r - 1), (m ⟨i.1 + 1, by omega⟩) ^ 3 ≤ m ⟨i.1, by omega⟩ := by
    intro i; simp only [m]; rw [← pow_mul, ← pow_succ]
    have hexp : r - 1 - (i.1 + 1) + 1 = r - 1 - i.1 := by omega
    rw [hexp]
  have hle : ∀ i : Fin r, m i ≤ c ^ (3 ^ (r - 1)) := fun i ↦
    Nat.pow_le_pow_right hc (Nat.pow_le_pow_right (by decide) (by omega))
  let cast : ∀ i : Fin r, Fin (m i + 1) → Fin (c ^ (3 ^ (r - 1)) + 1) :=
    fun i ↦ Fin.castLE (Nat.succ_le_succ (hle i))
  have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
  obtain ⟨k, l, hkl, hconst⟩ :=
    exists_binaryCube_of_hetero hr m hm_last hm_step fun x ↦ f fun i ↦ cast i (x i)
  refine ⟨fun i ↦ cast i (k i), fun i ↦ cast i (l i), fun i ↦ hkl i, fun a b ha hb ↦ ?_⟩
  let mk : (Fin r → Fin (c ^ (3 ^ (r - 1)) + 1)) → ∀ i : Fin r, Fin (m i + 1) := fun v i ↦
    if hlt : (v i).1 ≤ m i then ⟨(v i).1, Nat.lt_succ_of_le hlt⟩ else k i
  have hmk : ∀ v : Fin r → Fin (c ^ (3 ^ (r - 1)) + 1),
      (∀ i, v i = cast i (k i) ∨ v i = cast i (l i)) →
      (fun i ↦ cast i (mk v i)) = v ∧ ∀ i, mk v i = k i ∨ mk v i = l i := by
    intro v hv
    refine ⟨funext fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases hv i with hvi | hvi
      · simp [mk, hvi, Fin.is_le (k i), cast]
      · simp [mk, hvi, Fin.is_le (l i), cast]
    · rcases hv i with hvi | hvi
      · left; apply Fin.ext; simp [mk, hvi, Fin.is_le (k i), cast]
      · right; apply Fin.ext; simp [mk, hvi, Fin.is_le (l i), cast]
  obtain ⟨ha₁, ha₂⟩ := hmk a ha
  obtain ⟨hb₁, hb₂⟩ := hmk b hb
  simpa [ha₁, hb₁] using hconst (mk a) (mk b) ha₂ hb₂

/-- Finiteness of the binary cube threshold for all `r, c : ℕ`. -/
theorem exists_isBinaryCubeSolvable (r c : ℕ) : ∃ m : ℕ, IsBinaryCubeSolvable r c m := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, fun f ↦ ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun a b _ _ ↦ ?_⟩⟩
    congr 1; funext i; exact Fin.elim0 i
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · exact ⟨0, fun f ↦ Fin.elim0 (f fun _ ↦ 0)⟩
  exact ⟨c ^ (3 ^ (r - 1)), isBinaryCubeSolvable_pow_three_pow hr hc⟩

/-- Minimum grid parameter `m` such that every `c`-coloring of `(Fin (m + 1)) ^ r` contains a
monochromatic binary subcube (`k i < l i`). -/
noncomputable def binaryCubeThreshold (r c : ℕ) : ℕ :=
  sInf {m : ℕ | IsBinaryCubeSolvable r c m}

/-- Definitional equality for `Combinatorics.binaryCubeThreshold`. -/
theorem binaryCubeThreshold_def (r c : ℕ) :
    binaryCubeThreshold r c = sInf {m : ℕ | IsBinaryCubeSolvable r c m} := by
  rfl

/-- Attainment of the binary cube threshold. -/
theorem isBinaryCubeSolvable_binaryCubeThreshold (r c : ℕ) :
    IsBinaryCubeSolvable r c (binaryCubeThreshold r c) := by
  have hne : {m : ℕ | IsBinaryCubeSolvable r c m}.Nonempty := exists_isBinaryCubeSolvable r c
  exact Nat.sInf_mem hne

/-- Any threshold witnessing `IsBinaryCubeSolvable r c m` upper-bounds `binaryCubeThreshold r c`. -/
theorem binaryCubeThreshold_le {r c m : ℕ} (h : IsBinaryCubeSolvable r c m) :
    binaryCubeThreshold r c ≤ m :=
  Nat.sInf_le h

/-- Threshold equivalence for `Combinatorics.binaryCubeThreshold`. -/
@[simp, grind =] theorem binaryCubeThreshold_le_iff {r c m : ℕ} :
    binaryCubeThreshold r c ≤ m ↔ IsBinaryCubeSolvable r c m :=
  ⟨fun h ↦ (isBinaryCubeSolvable_binaryCubeThreshold r c).mono_dim h, binaryCubeThreshold_le⟩

/-- Single-exponential-of-exponential upper bound on the binary cube threshold:
`binaryCubeThreshold r c ≤ c ^ (3 ^ (r - 1))` for all `1 ≤ r` and `1 ≤ c`. -/
theorem binaryCubeThreshold_le_pow_three_pow {r c : ℕ} (hr : 1 ≤ r) (hc : 1 ≤ c) :
    binaryCubeThreshold r c ≤ c ^ (3 ^ (r - 1)) :=
  binaryCubeThreshold_le (isBinaryCubeSolvable_pow_three_pow hr hc)

/-- Zero-dimension boundary for `Combinatorics.binaryCubeThreshold`. -/
@[simp] theorem binaryCubeThreshold_zero_left (c : ℕ) : binaryCubeThreshold 0 c = 0 := by
  refine Nat.eq_zero_of_le_zero (binaryCubeThreshold_le fun f ↦
    ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun a b _ _ ↦ by
      congr 1; funext i; exact Fin.elim0 i⟩)

/-- One-dimensional exact evaluation: `binaryCubeThreshold 1 c = c` whenever `1 ≤ c`. -/
theorem binaryCubeThreshold_one_left {c : ℕ} (hc : 1 ≤ c) : binaryCubeThreshold 1 c = c := by
  refine le_antisymm ?_ ?_
  · simpa using binaryCubeThreshold_le_pow_three_pow le_rfl hc
  · by_contra! hlt
    set m := binaryCubeThreshold 1 c
    let f : (Fin 1 → Fin (m + 1)) → Fin c := fun v ↦ ⟨(v 0).1, by have := (v 0).2; omega⟩
    obtain ⟨k, l, hkl, hconst⟩ :=
      isBinaryCubeSolvable_binaryCubeThreshold 1 c f
    have hdiff := congrArg Fin.val (hconst (fun _ ↦ k 0) (fun _ ↦ l 0)
      (fun i ↦ by rw [Fin.eq_zero i]; left; rfl)
      (fun i ↦ by rw [Fin.eq_zero i]; right; rfl))
    have hlt0 : (k 0).1 < (l 0).1 := hkl 0
    simp only [f] at hdiff
    omega

end BinaryCube

end Combinatorics
