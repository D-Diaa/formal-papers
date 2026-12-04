module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.Interval

/-!
# Galois Connections Between Finite Subsets of `ℤ`

This module develops the order-theoretic and arithmetic theory of Galois connections between
nonempty finite linear orders and finite subsets or integer intervals `Finset.Icc (0 : ℤ) (k : ℤ)`.
It provides scoped bounded-order structure on nonempty finite subsets of a linear order,
characterization identities and fiber cardinalities for Galois connections, and a general
construction of Galois connections from a pair of maps hitting the extremal values.

## Main declarations

- `Finset.coeBoundedOrder`, `Finset.coe_bot_coeBoundedOrder`, `Finset.coe_top_coeBoundedOrder`,
  `Finset.instFactNonemptyIccZeroNat`, `Finset.coe_bot_iccZeroNat`, `Finset.coe_top_iccZeroNat`:
  scoped bounded-order instances on nonempty finite subsets of a linear order and integer intervals
  `Finset.Icc (0 : ℤ) (k : ℤ)`.
- `GaloisConnection.intApply`, `GaloisConnection.intApply_def`, `GaloisConnection.intApply_of_mem`,
  `GaloisConnection.intApply_coe`, `GaloisConnection.intApply_of_notMem`,
  `GaloisConnection.intApply_mem`: `ℤ`-valued extension of maps between finite subsets of `ℤ`.
- `GaloisConnection.apply_eq_min'_filter`, `GaloisConnection.symm_apply_eq_max'_filter`,
  `GaloisConnection.apply_eq_bot_iff`, `GaloisConnection.apply_eq_iff_of_ne_bot`,
  `GaloisConnection.apply_eq_iff_of_ne_min'`, `GaloisConnection.apply_icc_eq_iff`,
  `GaloisConnection.card_filter_apply_eq_sub`,
  `GaloisConnection.card_filter_apply_eq_toNat_sub`: characterization and fiber cardinality
  identities for Galois connections.
- `GaloisConnection.galoisLeft`, `GaloisConnection.galoisRight`,
  `GaloisConnection.galoisConnection_of_range_top_bot`, `GaloisConnection.galoisLeftInt`,
  `GaloisConnection.galoisRightInt`, `GaloisConnection.galoisConnection_int_of_range_max'_min'`:
  construction of Galois connections from arbitrary (possibly infinite) source types `X`.
- `GaloisConnection.exists_icc_halving_double`, `GaloisConnection.exists_int_of_finset_card`:
  concrete non-vacuity witnesses for integer-interval fiber cardinalities and range-pair Galois
  connections.
-/

@[expose] public section

namespace Finset

/-- Any nonempty finite subset `P` of a linear order `α` is a bounded order with bottom
`P.min'` and top `P.max'`. -/
scoped instance coeBoundedOrder {α : Type*} [LinearOrder α] (P : Finset α) [Fact P.Nonempty] :
    BoundedOrder ↥P where
  bot := ⟨P.min' Fact.out, P.min'_mem _⟩
  bot_le x := P.min'_le _ x.2
  top := ⟨P.max' Fact.out, P.max'_mem _⟩
  le_top x := P.le_max' _ x.2

/-- Coercion of `⊥ : ↥P` to `α` equals `P.min'`. -/
@[scoped simp]
lemma coe_bot_coeBoundedOrder {α : Type*} [LinearOrder α] (P : Finset α) [hP : Fact P.Nonempty] :
    ((⊥ : ↥P) : α) = P.min' hP.out := rfl

/-- Coercion of `⊤ : ↥P` to `α` equals `P.max'`. -/
@[scoped simp]
lemma coe_top_coeBoundedOrder {α : Type*} [LinearOrder α] (P : Finset α) [hP : Fact P.Nonempty] :
    ((⊤ : ↥P) : α) = P.max' hP.out := rfl

/-- Every integer interval `Finset.Icc (0 : ℤ) (k : ℤ)` for `k : ℕ` is nonempty. -/
scoped instance instFactNonemptyIccZeroNat (k : ℕ) : Fact (Finset.Icc (0 : ℤ) (k : ℤ)).Nonempty :=
  ⟨⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg k⟩⟩⟩

/-- Coercion of `⊥ : ↥(Finset.Icc (0 : ℤ) (k : ℤ))` to `ℤ` equals `0`. -/
lemma coe_bot_iccZeroNat (k : ℕ) : ((⊥ : ↥(Finset.Icc (0 : ℤ) (k : ℤ))) : ℤ) = 0 := by
  change (Finset.Icc (0 : ℤ) (k : ℤ)).min' Fact.out = 0
  rw [Finset.min'_eq_iff]
  exact ⟨Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg k⟩, fun b hb ↦ (Finset.mem_Icc.mp hb).1⟩

/-- Coercion of `⊤ : ↥(Finset.Icc (0 : ℤ) (k : ℤ))` to `ℤ` equals `k`. -/
lemma coe_top_iccZeroNat (k : ℕ) : ((⊤ : ↥(Finset.Icc (0 : ℤ) (k : ℤ))) : ℤ) = k := by
  change (Finset.Icc (0 : ℤ) (k : ℤ)).max' Fact.out = k
  rw [Finset.max'_eq_iff]
  exact ⟨Finset.mem_Icc.mpr ⟨Int.natCast_nonneg k, le_rfl⟩, fun b hb ↦ (Finset.mem_Icc.mp hb).2⟩

end Finset

namespace GaloisConnection

open scoped Finset

/-! ### 1. `ℤ`-Valued Extension of Subtype Maps -/

section IntApply

/-- Extend a map `f : ↥P → ↥Q` between finite subsets of `ℤ` to `ℤ → ℤ` by `0` outside `P`. -/
def intApply {P Q : Finset ℤ} (f : ↥P → ↥Q) (x : ℤ) : ℤ :=
  if hx : x ∈ P then (f ⟨x, hx⟩ : ℤ) else 0

/-- Definitional unfolding of `GaloisConnection.intApply`. -/
lemma intApply_def {P Q : Finset ℤ} (f : ↥P → ↥Q) (x : ℤ) :
    intApply f x = if hx : x ∈ P then (f ⟨x, hx⟩ : ℤ) else 0 := rfl

/-- Evaluation of `GaloisConnection.intApply` at a member `x ∈ P`. -/
@[simp, grind =]
lemma intApply_of_mem {P Q : Finset ℤ} (f : ↥P → ↥Q) {x : ℤ} (hx : x ∈ P) :
    intApply f x = f ⟨x, hx⟩ := by
  simp [intApply_def, hx]

/-- Evaluation of `GaloisConnection.intApply` at a subtype element `x : ↥P`. -/
lemma intApply_coe {P Q : Finset ℤ} (f : ↥P → ↥Q) (x : ↥P) :
    intApply f x = f x := by
  simp [x.2]

/-- Evaluation of `GaloisConnection.intApply` outside `P` returns `0`. -/
lemma intApply_of_notMem {P Q : Finset ℤ} (f : ↥P → ↥Q) {x : ℤ} (hx : x ∉ P) :
    intApply f x = 0 := by
  simp [intApply_def, hx]

/-- For `x ∈ P`, `GaloisConnection.intApply f x` belongs to `Q`. -/
lemma intApply_mem {P Q : Finset ℤ} (f : ↥P → ↥Q) {x : ℤ} (hx : x ∈ P) :
    intApply f x ∈ Q := by
  rw [intApply_of_mem f hx]
  exact (f ⟨x, hx⟩).2

/-- On `Finset.Icc (0 : ℤ) (k : ℤ)`, `intApply f 0` equals `(f ⊥ : ℤ)`. -/
lemma intApply_icc_bot {k : ℕ} {Q : Finset ℤ} (f : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) → ↥Q) :
    intApply f 0 = f ⊥ := by
  rw [intApply_of_mem f (Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg k⟩)]
  congr 2
  exact Subtype.ext (Finset.coe_bot_iccZeroNat k).symm

/-- On `Finset.Icc (0 : ℤ) (k : ℤ)`, `intApply f k` equals `(f ⊤ : ℤ)`. -/
lemma intApply_icc_top {k : ℕ} {Q : Finset ℤ} (f : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) → ↥Q) :
    intApply f k = f ⊤ := by
  rw [intApply_of_mem f (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg k, le_rfl⟩)]
  congr 2
  exact Subtype.ext (Finset.coe_top_iccZeroNat k).symm

/-- For `f : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) → ↥(Finset.Icc (0 : ℤ) (m : ℤ))` and `0 ≤ x ≤ k`,
`intApply f x` lies in `[0, m]`. -/
lemma intApply_icc_bounds {k m : ℕ}
    (f : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) → ↥(Finset.Icc (0 : ℤ) (m : ℤ)))
    {x : ℤ} (hx0 : 0 ≤ x) (hxk : x ≤ k) :
    0 ≤ intApply f x ∧ intApply f x ≤ m := by
  simpa [Finset.mem_Icc] using intApply_mem f (Finset.mem_Icc.mpr ⟨hx0, hxk⟩)

/-- Monotonicity of `f : ↥P → ↥Q` lifts to `intApply f` on `P`. -/
lemma intApply_le_intApply_of_monotone {P Q : Finset ℤ} {f : ↥P → ↥Q} (hf : Monotone f)
    {x y : ℤ} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≤ y) :
    intApply f x ≤ intApply f y := by
  rw [intApply_of_mem f hx, intApply_of_mem f hy]
  exact hf (show (⟨x, hx⟩ : ↥P) ≤ ⟨y, hy⟩ from hxy)

end IntApply

/-! ### 2. Characterization Identities and Fiber Cardinalities -/

section Characterization

/-- For a Galois connection `φ ⊣ ψ` into a finite linear order `β`, `φ a` is the minimum of
`{b : β | a ≤ ψ b}`. -/
theorem apply_eq_min'_filter {α β : Type*} [Preorder α] [DecidableLE α] [LinearOrder β] [Fintype β]
    {φ : α → β} {ψ : β → α} (gc : GaloisConnection φ ψ) (a : α) :
    φ a = (Finset.univ.filter (fun b : β ↦ a ≤ ψ b)).min'
      ⟨φ a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, gc.le_u_l a⟩⟩ :=
  le_antisymm
    (Finset.le_min' _ _ _ fun _ hb ↦ gc.l_le (Finset.mem_filter.mp hb).2)
    (Finset.min'_le _ (φ a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gc.le_u_l a⟩))

/-- For a Galois connection `φ ⊣ ψ` from a finite linear order `α`, `ψ b` is the maximum of
`{a : α | φ a ≤ b}`. -/
theorem symm_apply_eq_max'_filter {α β : Type*} [LinearOrder α] [Fintype α] [Preorder β]
    [DecidableLE β] {φ : α → β} {ψ : β → α} (gc : GaloisConnection φ ψ) (b : β) :
    ψ b = (Finset.univ.filter (fun a : α ↦ φ a ≤ b)).max'
      ⟨ψ b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, gc.l_u_le b⟩⟩ :=
  le_antisymm
    (Finset.le_max' _ (ψ b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, gc.l_u_le b⟩))
    (Finset.max'_le _ _ _ fun _ ha ↦ gc.le_u (Finset.mem_filter.mp ha).2)

/-- For a Galois connection `φ ⊣ ψ` into a partial order with bottom, `φ a = ⊥ ↔ a ≤ ψ ⊥`. -/
theorem apply_eq_bot_iff {α β : Type*} [Preorder α] [PartialOrder β] [OrderBot β]
    {φ : α → β} {ψ : β → α} (gc : GaloisConnection φ ψ) (a : α) :
    φ a = ⊥ ↔ a ≤ ψ ⊥ := by
  rw [← le_bot_iff, gc]

/-- For a Galois connection `φ ⊣ ψ` between linear orders with `β` finite and having `⊥`, for any
`d ≠ ⊥` with immediate predecessor `v = max {b : β | b < d}`, `φ a = d ↔ ψ v < a ∧ a ≤ ψ d`. -/
theorem apply_eq_iff_of_ne_bot {α β : Type*} [LinearOrder α] [LinearOrder β] [Fintype β]
    [OrderBot β] {φ : α → β} {ψ : β → α} (gc : GaloisConnection φ ψ) {d : β} (hd : d ≠ ⊥)
    (a : α) :
    let v := (Finset.univ.filter (fun b : β ↦ b < d)).max'
      ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hd⟩⟩
    φ a = d ↔ ψ v < a ∧ a ≤ ψ d := by
  intro v
  have hv_lt : v < d := (Finset.mem_filter.mp
    (Finset.max'_mem (Finset.univ.filter (fun b : β ↦ b < d))
      ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hd⟩⟩)).2
  have hv_max : ∀ b : β, b < d ↔ b ≤ v := fun b ↦
    ⟨fun hb ↦ Finset.le_max' _ b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩),
      fun hb ↦ hb.trans_lt hv_lt⟩
  constructor
  · intro h
    refine ⟨?_, gc.le_u h.le⟩
    rw [← not_le, ← gc, h]
    exact hv_lt.not_ge
  · rintro ⟨hva, had⟩
    have h1 : φ a ≤ d := gc.l_le had
    have h2 : ¬ φ a ≤ v := by rw [gc]; exact hva.not_ge
    exact (lt_or_eq_of_le h1).resolve_left fun hlt ↦ h2 ((hv_max _).mp hlt)

/-- Specialization of `apply_eq_iff_of_ne_bot` to nonempty finite subsets `P, Q : Finset ℤ`:
for `d : ↥Q` with `(d : ℤ) ≠ Q.min' hQ` and `v = max {b ∈ Q | b ≤ d - 1}`,
`(φ a : ℤ) = (d : ℤ) ↔ (ψ v : ℤ) + 1 ≤ (a : ℤ) ∧ (a : ℤ) ≤ (ψ d : ℤ)`. -/
theorem apply_eq_iff_of_ne_min' {P Q : Finset ℤ} (hP : P.Nonempty) (hQ : Q.Nonempty)
    {φ : ↥P → ↥Q} {ψ : ↥Q → ↥P} (gc : GaloisConnection φ ψ) {d : ↥Q}
    (hd : (d : ℤ) ≠ Q.min' hQ) (a : ↥P) :
    have hv_ne : (Q.filter (fun b : ℤ ↦ b ≤ (d : ℤ) - 1)).Nonempty := by
      refine ⟨Q.min' hQ, Finset.mem_filter.mpr ⟨Q.min'_mem hQ, ?_⟩⟩
      have hlt : Q.min' hQ < (d : ℤ) := lt_of_le_of_ne (Q.min'_le _ d.2) hd.symm
      omega
    let v : ↥Q := ⟨(Q.filter (fun b : ℤ ↦ b ≤ (d : ℤ) - 1)).max' hv_ne,
      (Finset.mem_filter.mp (Finset.max'_mem _ hv_ne)).1⟩
    (φ a : ℤ) = (d : ℤ) ↔ (ψ v : ℤ) + 1 ≤ (a : ℤ) ∧ (a : ℤ) ≤ (ψ d : ℤ) := by
  intro hv_ne v
  have : Fact P.Nonempty := ⟨hP⟩
  have : Fact Q.Nonempty := ⟨hQ⟩
  have hd_bot : d ≠ ⊥ := fun h ↦ hd (by rw [h, Finset.coe_bot_coeBoundedOrder])
  have hchar := gc.apply_eq_iff_of_ne_bot hd_bot a
  dsimp only at hchar
  set v' := (Finset.univ.filter (fun b : ↥Q ↦ b < d)).max'
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hd_bot⟩⟩
  have hv_eq : v = v' := Subtype.ext <| le_antisymm
    (Finset.le_max' _ v <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change (v : ℤ) < (d : ℤ)
      have hvle : (v : ℤ) ≤ (d : ℤ) - 1 :=
        (Finset.mem_filter.mp (Finset.max'_mem (Q.filter (fun b : ℤ ↦ b ≤ (d : ℤ) - 1)) hv_ne)).2
      omega⟩)
    (Finset.le_max' _ (v' : ℤ) <| Finset.mem_filter.mpr ⟨v'.2, by
      have hlt : v' < d := (Finset.mem_filter.mp
        (Finset.max'_mem (Finset.univ.filter (fun b : ↥Q ↦ b < d)) _)).2
      change (v' : ℤ) < (d : ℤ) at hlt
      omega⟩)
  rw [Subtype.coe_inj, hchar, hv_eq]
  change (ψ v' : ℤ) < (a : ℤ) ∧ (a : ℤ) ≤ (ψ d : ℤ) ↔
    (ψ v' : ℤ) + 1 ≤ (a : ℤ) ∧ (a : ℤ) ≤ (ψ d : ℤ)
  omega

/-- On integer intervals `Finset.Icc (0 : ℤ) (k : ℤ)` and `Finset.Icc (0 : ℤ) (m : ℤ)`, for
`d ∈ Finset.Icc (1 : ℤ) m`, `(φ a : ℤ) = d ↔ intApply ψ (d - 1) + 1 ≤ (a : ℤ) ≤ intApply ψ d`. -/
theorem apply_icc_eq_iff {k m : ℕ}
    {φ : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) → ↥(Finset.Icc (0 : ℤ) (m : ℤ))}
    {ψ : ↥(Finset.Icc (0 : ℤ) (m : ℤ)) → ↥(Finset.Icc (0 : ℤ) (k : ℤ))}
    (gc : GaloisConnection φ ψ) {d : ℤ} (hd : d ∈ Finset.Icc (1 : ℤ) (m : ℤ))
    (a : ↥(Finset.Icc (0 : ℤ) (k : ℤ))) :
    (φ a : ℤ) = d ↔ intApply ψ (d - 1) + 1 ≤ (a : ℤ) ∧ (a : ℤ) ≤ intApply ψ d := by
  obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
  have hd_mem : d ∈ Finset.Icc (0 : ℤ) (m : ℤ) := Finset.mem_Icc.mpr ⟨by omega, hdm⟩
  have hd1_mem : d - 1 ∈ Finset.Icc (0 : ℤ) (m : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let d' : ↥(Finset.Icc (0 : ℤ) (m : ℤ)) := ⟨d, hd_mem⟩
  let d1' : ↥(Finset.Icc (0 : ℤ) (m : ℤ)) := ⟨d - 1, hd1_mem⟩
  have hd_ne : d' ≠ ⊥ := fun h ↦ by
    have hc : (d' : ℤ) = ((⊥ : ↥(Finset.Icc (0 : ℤ) (m : ℤ))) : ℤ) := congrArg Subtype.val h
    rw [Finset.coe_bot_iccZeroNat] at hc
    change d = 0 at hc
    omega
  have hchar := gc.apply_eq_iff_of_ne_bot hd_ne a
  dsimp only at hchar
  set v := (Finset.univ.filter (fun b : ↥(Finset.Icc (0 : ℤ) (m : ℤ)) ↦ b < d')).max'
    ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_lt_iff_ne_bot.mpr hd_ne⟩⟩
  have hv_eq : v = d1' := Subtype.ext <| le_antisymm
    (by have hlt : v < d' := (Finset.mem_filter.mp
          (Finset.max'_mem (Finset.univ.filter (fun b : ↥(Finset.Icc (0 : ℤ) (m : ℤ)) ↦ b < d'))
            _)).2
        change (v : ℤ) < d at hlt
        change (v : ℤ) ≤ d - 1; omega)
    (Finset.le_max' _ d1' <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change d - 1 < d; omega⟩)
  have hsub : (φ a : ℤ) = d ↔ φ a = d' := ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
  rw [hsub, hchar, hv_eq, intApply_of_mem ψ hd1_mem, intApply_of_mem ψ hd_mem]
  change (ψ d1' : ℤ) < (a : ℤ) ∧ (a : ℤ) ≤ (ψ d' : ℤ) ↔
    (ψ d1' : ℤ) + 1 ≤ (a : ℤ) ∧ (a : ℤ) ≤ (ψ d' : ℤ)
  omega

/-- On `Finset.Icc (0 : ℤ) k` and `Finset.Icc (0 : ℤ) m`, for `d ∈ Finset.Icc (1 : ℤ) m`, the
fiber cardinality of `{a | (φ a : ℤ) = d}` in `ℤ` equals `intApply ψ d - intApply ψ (d - 1)`. -/
theorem card_filter_apply_eq_sub {k m : ℕ}
    {φ : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) → ↥(Finset.Icc (0 : ℤ) (m : ℤ))}
    {ψ : ↥(Finset.Icc (0 : ℤ) (m : ℤ)) → ↥(Finset.Icc (0 : ℤ) (k : ℤ))}
    (gc : GaloisConnection φ ψ) {d : ℤ} (hd : d ∈ Finset.Icc (1 : ℤ) (m : ℤ)) :
    ((Finset.univ.filter (fun a : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) ↦
        (φ a : ℤ) = d)).card : ℤ) =
      intApply ψ d - intApply ψ (d - 1) := by
  obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
  have hle : intApply ψ (d - 1) ≤ intApply ψ d :=
    intApply_le_intApply_of_monotone gc.monotone_u
      (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, hdm⟩) (by omega)
  have hbounds_d := intApply_icc_bounds ψ (x := d) (by omega) hdm
  have hcard : (Finset.univ.filter (fun a : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) ↦
      (φ a : ℤ) = d)).card = (Finset.Icc (intApply ψ (d - 1) + 1) (intApply ψ d)).card := by
    refine Finset.card_bij (fun a _ ↦ (a : ℤ)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    · intro a ha
      exact Finset.mem_Icc.mpr ((gc.apply_icc_eq_iff hd a).mp (Finset.mem_filter.mp ha).2)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
      have h0 := (intApply_icc_bounds ψ (x := d - 1) (by omega) (by omega)).1
      have hx_mem : x ∈ Finset.Icc (0 : ℤ) (k : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, hx2.trans hbounds_d.2⟩
      exact ⟨⟨x, hx_mem⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (gc.apply_icc_eq_iff hd ⟨x, hx_mem⟩).mpr ⟨hx1, hx2⟩⟩, rfl⟩
  rw [hcard, Int.card_Icc]
  omega

/-- On `Finset.Icc (0 : ℤ) k` and `Finset.Icc (0 : ℤ) m`, for `d ∈ Finset.Icc (1 : ℤ) m`, the
fiber cardinality of `{a | (φ a : ℤ) = d}` in `ℕ` equals
`Int.toNat (intApply ψ d - intApply ψ (d - 1))`. -/
theorem card_filter_apply_eq_toNat_sub {k m : ℕ}
    {φ : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) → ↥(Finset.Icc (0 : ℤ) (m : ℤ))}
    {ψ : ↥(Finset.Icc (0 : ℤ) (m : ℤ)) → ↥(Finset.Icc (0 : ℤ) (k : ℤ))}
    (gc : GaloisConnection φ ψ) {d : ℤ} (hd : d ∈ Finset.Icc (1 : ℤ) (m : ℤ)) :
    (Finset.univ.filter (fun a : ↥(Finset.Icc (0 : ℤ) (k : ℤ)) ↦ (φ a : ℤ) = d)).card =
      Int.toNat (intApply ψ d - intApply ψ (d - 1)) := by
  have h := gc.card_filter_apply_eq_sub hd
  omega

end Characterization

/-! ### 3. Construction of Galois Connections from Value Pairs -/

section Constructor

/-- Left adjoint constructed from a map pair `(f : X → α, g : X → β)` on a possibly infinite
type `X` with `⊤ ∈ Set.range f`: `galoisLeft f g hf a = min {g u | u : X, a ≤ f u}`. -/
noncomputable def galoisLeft {X α β : Type*} [Preorder α] [LinearOrder β] [Fintype β]
    [OrderTop α] (f : X → α) (g : X → β) (hf : ⊤ ∈ Set.range f) (a : α) : β :=
  by classical
     exact (Finset.univ.filter (fun b : β ↦ ∃ u : X, a ≤ f u ∧ g u = b)).min' <| by
       obtain ⟨u₀, hu₀⟩ := hf
       exact ⟨g u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀ ▸ le_top, rfl⟩⟩

/-- Definitional unfolding of `GaloisConnection.galoisLeft`. -/
lemma galoisLeft_def {X α β : Type*} [Preorder α] [LinearOrder β] [Fintype β]
    [OrderTop α] (f : X → α) (g : X → β) (hf : ⊤ ∈ Set.range f) (a : α) :
    galoisLeft f g hf a = by
      classical
      exact (Finset.univ.filter (fun b : β ↦ ∃ u : X, a ≤ f u ∧ g u = b)).min' <| by
        obtain ⟨u₀, hu₀⟩ := hf
        exact ⟨g u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀ ▸ le_top, rfl⟩⟩ := rfl

/-- Right adjoint constructed from a map pair `(f : X → α, g : X → β)` on a possibly infinite
type `X` with `⊥ ∈ Set.range g`: `galoisRight f g hg b = max {f u | u : X, g u ≤ b}`. -/
noncomputable def galoisRight {X α β : Type*} [LinearOrder α] [Fintype α] [Preorder β]
    [OrderBot β] (f : X → α) (g : X → β) (hg : ⊥ ∈ Set.range g) (b : β) : α :=
  by classical
     exact (Finset.univ.filter (fun a : α ↦ ∃ u : X, g u ≤ b ∧ f u = a)).max' <| by
       obtain ⟨u₀, hu₀⟩ := hg
       exact ⟨f u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀ ▸ bot_le, rfl⟩⟩

/-- Definitional unfolding of `GaloisConnection.galoisRight`. -/
lemma galoisRight_def {X α β : Type*} [LinearOrder α] [Fintype α] [Preorder β]
    [OrderBot β] (f : X → α) (g : X → β) (hg : ⊥ ∈ Set.range g) (b : β) :
    galoisRight f g hg b = by
      classical
      exact (Finset.univ.filter (fun a : α ↦ ∃ u : X, g u ≤ b ∧ f u = a)).max' <| by
        obtain ⟨u₀, hu₀⟩ := hg
        exact ⟨f u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀ ▸ bot_le, rfl⟩⟩ := rfl

/-- Witness membership property for `GaloisConnection.galoisLeft`: there exists `u : X` with
`a ≤ f u` and `g u = galoisLeft f g hf a`. -/
lemma galoisLeft_mem_exists {X α β : Type*} [Preorder α] [LinearOrder β] [Fintype β]
    [OrderTop α] (f : X → α) (g : X → β) (hf : ⊤ ∈ Set.range f) (a : α) :
    ∃ u : X, a ≤ f u ∧ g u = galoisLeft f g hf a := by
  classical
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun b : β ↦ ∃ u : X, a ≤ f u ∧ g u = b))
    (by obtain ⟨u₀, hu₀⟩ := hf
        exact ⟨g u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀ ▸ le_top, rfl⟩⟩)
  simpa [galoisLeft_def] using (Finset.mem_filter.mp hmem).2

/-- Upper bound property for `GaloisConnection.galoisLeft`. -/
lemma galoisLeft_le_of_le {X α β : Type*} [Preorder α] [LinearOrder β] [Fintype β]
    [OrderTop α] (f : X → α) (g : X → β) (hf : ⊤ ∈ Set.range f) {a : α} {u : X}
    (hu : a ≤ f u) : galoisLeft f g hf a ≤ g u := by
  classical
  rw [galoisLeft_def]
  exact Finset.min'_le _ (g u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩)

/-- Characterization of `galoisLeft f g hf a ≤ b`. -/
@[simp, grind =]
lemma galoisLeft_le_iff {X α β : Type*} [Preorder α] [LinearOrder β] [Fintype β]
    [OrderTop α] (f : X → α) (g : X → β) (hf : ⊤ ∈ Set.range f) {a : α} {b : β} :
    galoisLeft f g hf a ≤ b ↔ ∃ u : X, a ≤ f u ∧ g u ≤ b :=
  ⟨fun h ↦ by obtain ⟨u, hau, hgu⟩ := galoisLeft_mem_exists f g hf a; exact ⟨u, hau, hgu ▸ h⟩,
   fun ⟨u, hau, hub⟩ ↦ (galoisLeft_le_of_le f g hf hau).trans hub⟩

/-- Witness membership property for `GaloisConnection.galoisRight`: there exists `u : X` with
`g u ≤ b` and `f u = galoisRight f g hg b`. -/
lemma galoisRight_mem_exists {X α β : Type*} [LinearOrder α] [Fintype α] [Preorder β]
    [OrderBot β] (f : X → α) (g : X → β) (hg : ⊥ ∈ Set.range g) (b : β) :
    ∃ u : X, g u ≤ b ∧ f u = galoisRight f g hg b := by
  classical
  have hmem := Finset.max'_mem
    (Finset.univ.filter (fun a : α ↦ ∃ u : X, g u ≤ b ∧ f u = a))
    (by obtain ⟨u₀, hu₀⟩ := hg
        exact ⟨f u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀ ▸ bot_le, rfl⟩⟩)
  simpa [galoisRight_def] using (Finset.mem_filter.mp hmem).2

/-- Lower bound property for `GaloisConnection.galoisRight`. -/
lemma le_galoisRight_of_le {X α β : Type*} [LinearOrder α] [Fintype α] [Preorder β]
    [OrderBot β] (f : X → α) (g : X → β) (hg : ⊥ ∈ Set.range g) {b : β} {u : X}
    (hu : g u ≤ b) : f u ≤ galoisRight f g hg b := by
  classical
  rw [galoisRight_def]
  exact Finset.le_max' _ (f u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, rfl⟩)

/-- Characterization of `a ≤ galoisRight f g hg b`. -/
@[simp, grind =]
lemma le_galoisRight_iff {X α β : Type*} [LinearOrder α] [Fintype α] [Preorder β]
    [OrderBot β] (f : X → α) (g : X → β) (hg : ⊥ ∈ Set.range g) {a : α} {b : β} :
    a ≤ galoisRight f g hg b ↔ ∃ u : X, a ≤ f u ∧ g u ≤ b :=
  ⟨fun h ↦ by obtain ⟨u, hgu, hfu⟩ := galoisRight_mem_exists f g hg b
              exact ⟨u, h.trans hfu.symm.le, hgu⟩,
   fun ⟨u, hau, hub⟩ ↦ hau.trans (le_galoisRight_of_le f g hg hub)⟩

/-- Galois connection constructor: for any type `X` and maps `f : X → α`, `g : X → β` with
`⊤ ∈ Set.range f` and `⊥ ∈ Set.range g`, `galoisLeft f g hf` and `galoisRight f g hg` form a
Galois connection. -/
theorem galoisConnection_of_range_top_bot {X α β : Type*} [LinearOrder α] [Fintype α]
    [OrderTop α] [LinearOrder β] [Fintype β] [OrderBot β] (f : X → α) (g : X → β)
    (hf : ⊤ ∈ Set.range f) (hg : ⊥ ∈ Set.range g) :
    GaloisConnection (galoisLeft f g hf) (galoisRight f g hg) := fun _ _ ↦ by
  rw [galoisLeft_le_iff, le_galoisRight_iff]

/-- Left adjoint `galoisLeftInt` for `ℤ`-valued maps `f g : X → ℤ` landing in nonempty finite
subsets `P Q : Finset ℤ` with `P.max' hP ∈ Set.range f`. -/
noncomputable def galoisLeftInt {X : Type*} {P Q : Finset ℤ} (hP : P.Nonempty)
    (f g : X → ℤ) (hgQ : ∀ u : X, g u ∈ Q)
    (hf_max : P.max' hP ∈ Set.range f) (a : ↥P) : ↥Q :=
  by classical
     exact ⟨(Q.filter (fun b : ℤ ↦ ∃ u : X, (a : ℤ) ≤ f u ∧ g u = b)).min' <| by
       obtain ⟨u₀, hu₀⟩ := hf_max
       exact ⟨g u₀, Finset.mem_filter.mpr ⟨hgQ u₀, u₀, hu₀ ▸ P.le_max' _ a.2, rfl⟩⟩,
       (Finset.mem_filter.mp (Finset.min'_mem _ _)).1⟩

/-- Definitional evaluation formula for `GaloisConnection.galoisLeftInt`. -/
lemma coe_galoisLeftInt {X : Type*} {P Q : Finset ℤ} (hP : P.Nonempty)
    (f g : X → ℤ) (hgQ : ∀ u : X, g u ∈ Q)
    (hf_max : P.max' hP ∈ Set.range f) (a : ↥P) :
    (galoisLeftInt hP f g hgQ hf_max a : ℤ) = by
      classical
      exact (Q.filter (fun b : ℤ ↦ ∃ u : X, (a : ℤ) ≤ f u ∧ g u = b)).min' <| by
        obtain ⟨u₀, hu₀⟩ := hf_max
        exact ⟨g u₀, Finset.mem_filter.mpr ⟨hgQ u₀, u₀, hu₀ ▸ P.le_max' _ a.2, rfl⟩⟩ := rfl

/-- Right adjoint `galoisRightInt` for `ℤ`-valued maps `f g : X → ℤ` landing in nonempty finite
subsets `P Q : Finset ℤ` with `Q.min' hQ ∈ Set.range g`. -/
noncomputable def galoisRightInt {X : Type*} {P Q : Finset ℤ} (hQ : Q.Nonempty)
    (f g : X → ℤ) (hfP : ∀ u : X, f u ∈ P)
    (hg_min : Q.min' hQ ∈ Set.range g) (b : ↥Q) : ↥P :=
  by classical
     exact ⟨(P.filter (fun a : ℤ ↦ ∃ u : X, g u ≤ (b : ℤ) ∧ f u = a)).max' <| by
       obtain ⟨u₀, hu₀⟩ := hg_min
       exact ⟨f u₀, Finset.mem_filter.mpr ⟨hfP u₀, u₀, hu₀ ▸ Q.min'_le _ b.2, rfl⟩⟩,
       (Finset.mem_filter.mp (Finset.max'_mem _ _)).1⟩

/-- Definitional evaluation formula for `GaloisConnection.galoisRightInt`. -/
lemma coe_galoisRightInt {X : Type*} {P Q : Finset ℤ} (hQ : Q.Nonempty)
    (f g : X → ℤ) (hfP : ∀ u : X, f u ∈ P)
    (hg_min : Q.min' hQ ∈ Set.range g) (b : ↥Q) :
    (galoisRightInt hQ f g hfP hg_min b : ℤ) = by
      classical
      exact (P.filter (fun a : ℤ ↦ ∃ u : X, g u ≤ (b : ℤ) ∧ f u = a)).max' <| by
        obtain ⟨u₀, hu₀⟩ := hg_min
        exact ⟨f u₀, Finset.mem_filter.mpr ⟨hfP u₀, u₀, hu₀ ▸ Q.min'_le _ b.2, rfl⟩⟩ := rfl

/-- Integer-subset Galois connection constructor for `ℤ`-valued maps `f g : X → ℤ` into nonempty
finite subsets `P Q : Finset ℤ` hitting `P.max' hP` and `Q.min' hQ`. -/
theorem galoisConnection_int_of_range_max'_min' {X : Type*} {P Q : Finset ℤ}
    (hP : P.Nonempty) (hQ : Q.Nonempty) (f g : X → ℤ) (hfP : ∀ u : X, f u ∈ P)
    (hgQ : ∀ u : X, g u ∈ Q) (hf_max : P.max' hP ∈ Set.range f)
    (hg_min : Q.min' hQ ∈ Set.range g) :
    GaloisConnection (galoisLeftInt hP f g hgQ hf_max)
      (galoisRightInt hQ f g hfP hg_min) := by
  classical
  intro a b
  change (galoisLeftInt hP f g hgQ hf_max a : ℤ) ≤ (b : ℤ) ↔
    (a : ℤ) ≤ (galoisRightInt hQ f g hfP hg_min b : ℤ)
  rw [coe_galoisLeftInt, coe_galoisRightInt]
  constructor
  · intro hle
    obtain ⟨u₀, hu₀⟩ := hf_max
    have hmem := Finset.mem_filter.mp (Finset.min'_mem
      (Q.filter (fun b' : ℤ ↦ ∃ u : X, (a : ℤ) ≤ f u ∧ g u = b'))
      ⟨g u₀, Finset.mem_filter.mpr ⟨hgQ u₀, u₀, hu₀ ▸ P.le_max' _ a.2, rfl⟩⟩)
    obtain ⟨_, u, hau, hgu⟩ := hmem
    have hmem2 : f u ∈ P.filter (fun a' : ℤ ↦ ∃ u : X, g u ≤ (b : ℤ) ∧ f u = a') :=
      Finset.mem_filter.mpr ⟨hfP u, u, hgu ▸ hle, rfl⟩
    exact hau.trans (Finset.le_max' _ _ hmem2)
  · intro hle
    obtain ⟨u₀, hu₀⟩ := hg_min
    have hmem := Finset.mem_filter.mp (Finset.max'_mem
      (P.filter (fun a' : ℤ ↦ ∃ u : X, g u ≤ (b : ℤ) ∧ f u = a'))
      ⟨f u₀, Finset.mem_filter.mpr ⟨hfP u₀, u₀, hu₀ ▸ Q.min'_le _ b.2, rfl⟩⟩)
    obtain ⟨_, u, hgu, hfu⟩ := hmem
    have hmem2 : g u ∈ Q.filter (fun b' : ℤ ↦ ∃ u : X, (a : ℤ) ≤ f u ∧ g u = b') :=
      Finset.mem_filter.mpr ⟨hgQ u, u, hfu ▸ hle, rfl⟩
    exact (Finset.min'_le _ _ hmem2).trans hgu

end Constructor

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Concrete witness on `[0, 4]` and `[0, 2]`: the ceiling-halving map `a ↦ (a + 1) / 2` and
doubling map `b ↦ 2 * b` form a Galois connection whose positive fibers at `1` and `2` each have
cardinality `2`. -/
theorem exists_icc_halving_double :
    ∃ (φ : ↥(Finset.Icc (0 : ℤ) (4 : ℕ)) → ↥(Finset.Icc (0 : ℤ) (2 : ℕ)))
      (ψ : ↥(Finset.Icc (0 : ℤ) (2 : ℕ)) → ↥(Finset.Icc (0 : ℤ) (4 : ℕ))),
      GaloisConnection φ ψ ∧ intApply ψ 0 = 0 ∧
      (∀ d ∈ Finset.Icc (1 : ℤ) (2 : ℕ),
        (Finset.univ.filter (fun a : ↥(Finset.Icc (0 : ℤ) (4 : ℕ)) ↦
          (φ a : ℤ) = d)).card = 2) := by
  let φ : ↥(Finset.Icc (0 : ℤ) (4 : ℕ)) → ↥(Finset.Icc (0 : ℤ) (2 : ℕ)) := fun a ↦
    ⟨((a : ℤ) + 1) / 2, by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp a.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let ψ : ↥(Finset.Icc (0 : ℤ) (2 : ℕ)) → ↥(Finset.Icc (0 : ℤ) (4 : ℕ)) := fun b ↦
    ⟨2 * (b : ℤ), by
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp b.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hgc : GaloisConnection φ ψ := fun a b ↦ by
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp a.2
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp b.2
    change ((a : ℤ) + 1) / 2 ≤ (b : ℤ) ↔ (a : ℤ) ≤ 2 * (b : ℤ)
    omega
  refine ⟨φ, ψ, hgc, ?_, fun d hd ↦ ?_⟩
  · rw [intApply_of_mem ψ (by decide)]
    rfl
  · obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd
    rw [hgc.card_filter_apply_eq_toNat_sub hd,
      intApply_of_mem ψ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      intApply_of_mem ψ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    dsimp only [ψ]
    omega

/-- Concrete witness for `galoisConnection_int_of_range_max'_min'` from subset-indicator and
cardinality maps on `Finset (Fin 2)` into `[0, 1]` and `[0, 2]`. -/
theorem exists_int_of_finset_card :
    let P := Finset.Icc (0 : ℤ) (1 : ℕ)
    let Q := Finset.Icc (0 : ℤ) (2 : ℕ)
    ∃ (f g : Finset (Fin 2) → ℤ) (hfP : ∀ u, f u ∈ P) (hgQ : ∀ u, g u ∈ Q)
      (hf_max : P.max' (Finset.instFactNonemptyIccZeroNat 1).out ∈ Set.range f)
      (hg_min : Q.min' (Finset.instFactNonemptyIccZeroNat 2).out ∈ Set.range g),
      GaloisConnection (galoisLeftInt (Finset.instFactNonemptyIccZeroNat 1).out f g hgQ hf_max)
        (galoisRightInt (Finset.instFactNonemptyIccZeroNat 2).out f g hfP hg_min) ∧
      intApply (galoisLeftInt (Finset.instFactNonemptyIccZeroNat 1).out f g hgQ hf_max) 1 = 1 ∧
      intApply (galoisRightInt (Finset.instFactNonemptyIccZeroNat 2).out f g hfP hg_min) 2 = 1 := by
  classical
  let P := Finset.Icc (0 : ℤ) (1 : ℕ)
  let Q := Finset.Icc (0 : ℤ) (2 : ℕ)
  let f : Finset (Fin 2) → ℤ := fun S ↦ if (0 : Fin 2) ∈ S then 1 else 0
  let g : Finset (Fin 2) → ℤ := fun S ↦ (S.card : ℤ)
  have hfP : ∀ u, f u ∈ P := fun u ↦ by dsimp only [f, P]; split_ifs <;> decide
  have hgQ : ∀ u, g u ∈ Q := fun u ↦ by
    have hle : u.card ≤ 2 := by simpa using Finset.card_le_univ u
    dsimp only [g, Q]
    exact Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by omega⟩
  have hf_max : P.max' (Finset.instFactNonemptyIccZeroNat 1).out ∈ Set.range f := by
    refine ⟨Finset.univ, ?_⟩
    have htop : P.max' (Finset.instFactNonemptyIccZeroNat 1).out = 1 :=
      Finset.coe_top_iccZeroNat 1
    rw [htop]
    simp [f]
  have hg_min : Q.min' (Finset.instFactNonemptyIccZeroNat 2).out ∈ Set.range g := by
    refine ⟨∅, ?_⟩
    have hbot : Q.min' (Finset.instFactNonemptyIccZeroNat 2).out = 0 :=
      Finset.coe_bot_iccZeroNat 2
    rw [hbot]
    simp [g]
  refine ⟨f, g, hfP, hgQ, hf_max, hg_min,
    galoisConnection_int_of_range_max'_min' _ _ f g hfP hgQ hf_max hg_min, ?_, ?_⟩
  · rw [intApply_of_mem _ (by decide), coe_galoisLeftInt]
    refine le_antisymm ?_ ?_
    · exact Finset.min'_le _ (g {(0 : Fin 2)}) (Finset.mem_filter.mpr
        ⟨hgQ {(0 : Fin 2)}, {(0 : Fin 2)}, by simp [f], rfl⟩)
    · refine Finset.le_min' _ _ _ fun b hb ↦ ?_
      obtain ⟨_, u, hu, rfl⟩ := Finset.mem_filter.mp hb
      have h0 : (0 : Fin 2) ∈ u := by dsimp only [f] at hu; split_ifs at hu <;> omega
      have hpos : 1 ≤ u.card := Finset.one_le_card.mpr ⟨0, h0⟩
      dsimp only [g]
      exact_mod_cast hpos
  · rw [intApply_of_mem _ (by decide), coe_galoisRightInt]
    refine le_antisymm ?_ ?_
    · refine Finset.max'_le _ _ _ fun a ha ↦ ?_
      obtain ⟨_, u, _, rfl⟩ := Finset.mem_filter.mp ha
      dsimp only [f]
      split_ifs <;> omega
    · exact Finset.le_max' _ (f Finset.univ) (Finset.mem_filter.mpr
        ⟨hfP Finset.univ, Finset.univ, by simp [g], rfl⟩)

end Witnesses

end GaloisConnection
