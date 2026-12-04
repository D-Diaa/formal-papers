/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.SetTheory.Cardinal.ErdosRado

import Mathlib.Order.PiLex
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Erdős–Rado Partition Calculus and Sierpiński's Continuum Counterexample

This module develops cardinal partition relations on the canonical carrier
`Cardinal.CardPartitionArrow` (and finite-color `Cardinal.PartitionArrow`), proving the
regular-cardinal pigeonhole principle $\theta \to (\theta)^1_\kappa$ for arbitrary regular
$\theta > \kappa$, the Erdős–Rado partition theorem $(2^\kappa)^+ \to (\kappa^+)^2_\kappa$
for every infinite cardinal $\kappa \ge \aleph_0$, and Sierpiński's negative partition relation
$2^{\aleph_0} \not\to (\aleph_1)^2_2$ via lexicographic versus well-order comparison. All results
are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.SetTheory.Combinatorics.cardinalPartitionArrow_pigeonhole`: regular-cardinal
  pigeonhole relation $\theta \to (\theta)^1_\kappa$ for any regular cardinal $\theta$ and
  $\kappa < \theta$.
- `PaperLib.SetTheory.Combinatorics.erdosRado_succExp_partitionRelation`: for every infinite
  cardinal $\kappa \ge \aleph_0$, $(2^\kappa)^+ \to (\kappa^+)^2_\kappa$.
- `PaperLib.SetTheory.Combinatorics.sierpinski_not_partitionRelation_continuum` and
  `PaperLib.SetTheory.Combinatorics.sierpinski_not_partitionArrow_continuum`: Sierpiński's
  negative partition relation $2^{\aleph_0} \not\to (\aleph_1)^2_2$ in both
  `Cardinal.CardPartitionArrow` and finite-color `Cardinal.PartitionArrow` form.

## References

* P. Erdős and R. Rado, *A partition calculus in set theory*, Bull. Amer. Math. Soc. **62** (1956),
  427–489.
* W. Sierpiński, *Cardinal and Ordinal Numbers*, Państwowe Wydawnictwo Naukowe, 1958.
* T. Jech, *Set Theory* (2003), 3rd Millennium ed., Springer Monographs in Mathematics,
  Springer-Verlag, Berlin, Chapter 9, ISBN 978-3-540-44085-7.

## Tags

partition calculus, Erdos-Rado theorem, Sierpinski counterexample, regular cardinal, set theory
-/

public section

open Cardinal Ordinal Set

namespace PaperLib.SetTheory.Combinatorics

universe u

/-! ### Erdős–Rado Partition Calculus and Sierpiński's Counterexample -/

section ErdosRadoPartitionCalculus

/-- Regular-cardinal pigeonhole (`n = 1` partition relation): for any regular cardinal `θ` and
`κ < θ`, `θ → (θ)^1_κ` on canonical `Cardinal.CardPartitionArrow`. -/
theorem cardinalPartitionArrow_pigeonhole {θ κ : Cardinal.{u}}
    (hθ : θ.IsRegular) (hκ : κ < θ) : Cardinal.CardPartitionArrow θ θ 1 κ := by
  rw [Cardinal.cardPartitionArrow_iff]
  intro X hX C hC c
  let f : X → C := fun x ↦ c ⟨{x}, Finset.card_singleton x⟩
  have hXinf : ℵ₀ ≤ #X := hX ▸ hθ.aleph0_le
  have hf_lt : #C < (#X).ord.cof := by
    rw [hX, hC, hθ.cof_ord]
    exact hκ
  obtain ⟨i, hi⟩ := Cardinal.infinite_pigeonhole f hXinf hf_lt
  refine ⟨f ⁻¹' {i}, hi.trans hX, Set.isMonochromatic_iff.mpr ⟨i, fun s hs ↦ ?_⟩⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.2
  have hx_mem : f x = i := hs (Finset.mem_coe.mpr (hx ▸ Finset.mem_singleton_self x))
  have hs_eq : s = ⟨{x}, Finset.card_singleton x⟩ := Subtype.ext hx
  rw [hs_eq]
  exact hx_mem

/-- **Erdős–Rado Partition Theorem**: for every infinite cardinal `κ ≥ ℵ₀`,
`(2 ^ κ)⁺ → (κ⁺)²_κ` on canonical `Cardinal.CardPartitionArrow`. -/
theorem erdosRado_succExp_partitionRelation {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    Cardinal.CardPartitionArrow (Order.succ ((2 : Cardinal.{u}) ^ κ)) (Order.succ κ) 2 κ := by
  have h := Cardinal.cardPartitionArrow_bethFrom_succ hκ 1
  have hb : Cardinal.bethFrom κ ((1 : ℕ) : Ordinal.{u}) = (2 : Cardinal.{u}) ^ κ := by
    rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
      Cardinal.bethFrom_add_one, Cardinal.bethFrom_zero]
  rwa [hb] at h

private lemma exists_stabilizing_prefix
    (φ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → (ℕ → Bool))
    (hφ : StrictMono (fun α ↦ toLex (φ α))) (n : ℕ) :
    ∃ α₀ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType,
      ∀ α, α₀ ≤ α → ∀ k < n, φ α k = φ α₀ k := by
  induction n with
  | zero =>
    obtain ⟨α₀⟩ := Cardinal.mk_ne_zero_iff.mp
      (by rw [Cardinal.mk_ord_toType]; exact Cardinal.isRegular_aleph_one.ne_zero)
    exact ⟨α₀, fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | @succ n ih =>
    obtain ⟨α₀, hα₀⟩ := ih
    by_cases hex : ∃ α₁, α₀ ≤ α₁ ∧ φ α₁ n = true
    · obtain ⟨α₁, hα₀₁, htrue⟩ := hex
      refine ⟨α₁, fun α hα₁ k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
      · exact (hα₀ α (hα₀₁.trans hα₁) k hkn).trans (hα₀ α₁ hα₀₁ k hkn).symm
      · have hpref : ∀ j < k, φ α₁ j = φ α j := fun j hj ↦
          (hα₀ α₁ hα₀₁ j hj).trans (hα₀ α (hα₀₁.trans hα₁) j hj).symm
        have hle : φ α₁ k ≤ φ α k := Pi.apply_le_of_toLex (hφ.monotone hα₁) hpref
        have hval : φ α k = true := le_antisymm le_top (htrue ▸ hle)
        exact hval.trans htrue.symm
    · push Not at hex
      refine ⟨α₀, fun α hα k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkn | rfl
      · exact hα₀ α hα k hkn
      · exact (Bool.eq_false_iff.mpr (hex α hα)).trans
          (Bool.eq_false_iff.mpr (hex α₀ le_rfl)).symm

private lemma not_strictMono_lex_nat_bool :
    ¬ ∃ φ : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → (ℕ → Bool),
      StrictMono (fun α ↦ toLex (φ α)) := by
  rintro ⟨φ, hφ⟩
  have hstep := exists_stabilizing_prefix φ hφ
  let α_seq : ℕ → (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := fun n ↦ (hstep n).choose
  -- Step 1: Bound `α_seq` strictly below `ω₁` using regularity of `ℵ₁`.
  have hrange_lt : #(Set.range α_seq) <
      Order.cof (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := by
    rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord]
    have hle : #(Set.range α_seq) ≤ ℵ₀ := by
      calc #(Set.range α_seq)
          ≤ #(ULift.{u, 0} ℕ) :=
            Cardinal.mk_le_of_surjective
              (f := fun n : ULift.{u, 0} ℕ ↦ ⟨α_seq n.down, n.down, rfl⟩)
              fun ⟨_, n, rfl⟩ ↦ ⟨ULift.up n, rfl⟩
        _ = ℵ₀ := by simp only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hle.trans_lt Cardinal.aleph0_lt_aleph_one
  have hbound : ∃ α_top : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType,
      ∀ n : ℕ, α_seq n < α_top := by
    by_contra! hcof
    exact hrange_lt.not_ge
      (Order.cof_le fun a ↦ let ⟨n, hn⟩ := hcof a; ⟨α_seq n, ⟨n, rfl⟩, hn⟩)
  obtain ⟨α_top, hα_top⟩ := hbound
  -- Step 2: Pick `β > α_top`; stabilization forces `φ β = φ α_top`, contradicting `StrictMono`.
  have hnoMax : NoMaxOrder (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact (Cardinal.isSuccLimit_ord Cardinal.aleph0_lt_aleph_one.le).isSuccPrelimit
  obtain ⟨β, hβ⟩ := exists_gt α_top
  have hEq : φ β = φ α_top := by
    ext k
    exact ((hstep (k + 1)).choose_spec β ((hα_top (k + 1)).trans hβ).le k
      (Nat.lt_succ_self k)).trans
      ((hstep (k + 1)).choose_spec α_top (hα_top (k + 1)).le k (Nat.lt_succ_self k)).symm
  have hlt : toLex (φ α_top) < toLex (φ β) := hφ hβ
  rw [hEq] at hlt
  exact lt_irrefl _ hlt

private lemma toLex_not_lt_toLex_not {f g : ℕ → Bool} (hne : f ≠ g)
    (hnot : ¬ toLex f < toLex g) :
    toLex (fun n ↦ !f n) < toLex (fun n ↦ !g n) := by
  have hba : toLex g < toLex f :=
    lt_of_le_of_ne (not_lt.mp hnot) fun hEq ↦ hne (toLex.injective hEq).symm
  obtain ⟨m, hm_eq, hm_lt⟩ := hba
  dsimp only [Pi.toLex_apply] at hm_eq hm_lt
  obtain ⟨hg, hf⟩ := Bool.lt_iff.mp hm_lt
  refine ⟨m, fun j hj ↦ congrArg (!·) (hm_eq j hj).symm, ?_⟩
  change (!f m) < (!g m)
  rw [hf, hg]
  decide

/-- **Sierpiński's Negative Partition Relation**: $2^{\aleph_0} \not\to (\aleph_1)^2_2$ on
canonical `Cardinal.CardPartitionArrow`. Comparing a well-order on `ULift.{u} (ℕ → Bool)` with
the lexicographic order produces a 2-coloring of pairs with no homogeneous subset of cardinality
`ℵ₁`. -/
theorem sierpinski_not_partitionRelation_continuum :
    ¬ Cardinal.CardPartitionArrow.{u} ((2 : Cardinal.{u}) ^ ℵ₀) (Cardinal.aleph 1) 2 2 := by
  classical
  intro hpart
  rw [Cardinal.cardPartitionArrow_iff] at hpart
  -- Step 1: Equip `X = ULift (ℕ → Bool)` with a well-order `e` and Sierpiński's pair coloring `c`.
  let X := ULift.{u} (ℕ → Bool)
  have hX : #X = (2 : Cardinal.{u}) ^ ℵ₀ := by
    simp only [X, Cardinal.mk_uLift, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat,
      Cardinal.lift_power, Cardinal.lift_ofNat, Cardinal.lift_aleph0]
  let C := ULift.{u} Bool
  have hC : #C = 2 := by simp only [C, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_ofNat]
  obtain ⟨e⟩ := Cardinal.eq.mp (hX.trans (Cardinal.mk_ord_toType ((2 : Cardinal.{u}) ^ ℵ₀)).symm)
  let c : {s : Finset X // s.card = 2} → C := fun s ↦
    if ∃ x ∈ s.1, ∃ y ∈ s.1, e x < e y ∧ toLex x.down < toLex y.down then
      ULift.up true
    else
      ULift.up false
  -- Step 2: Enumerate an `ω₁`-segment of a putative monochromatic `H` of size `ℵ₁`.
  obtain ⟨H, hHmk, hmono⟩ := hpart X hX C hC c
  obtain ⟨i₀, hi₀⟩ := Set.isMonochromatic_iff.mp hmono
  let W : Set ((2 : Cardinal.{u}) ^ ℵ₀).ord.ToType := e '' H
  have hWmk : #W = Cardinal.aleph 1 := by
    rw [Cardinal.mk_image_eq e.injective]
    exact hHmk
  have hord_le : (Cardinal.aleph 1 : Cardinal.{u}).ord ≤ Ordinal.type ((· < ·) : W → W → Prop) :=
    Cardinal.ord_le.mpr (by rw [Ordinal.card_type, hWmk])
  let h : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → X := fun α ↦
    e.symm (Ordinal.enum ((· < ·) : W → W → Prop)
      ⟨Ordinal.typein ((· < ·) : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → _ → Prop) α,
        (Ordinal.typein_lt_self α).trans_le hord_le⟩).1
  have hh_mem : ∀ α, h α ∈ H := fun α ↦ by
    obtain ⟨x, hxH, hxEq⟩ := (Ordinal.enum ((· < ·) : W → W → Prop)
      ⟨Ordinal.typein ((· < ·) : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → _ → Prop) α,
        (Ordinal.typein_lt_self α).trans_le hord_le⟩).2
    change e.symm _ ∈ H
    rw [← hxEq, Equiv.symm_apply_apply]
    exact hxH
  have hh_strict : ∀ {α β}, α < β → e (h α) < e (h β) := by
    intro α β hαβ
    simp only [h, Equiv.apply_symm_apply]
    exact (Ordinal.enum_lt_enum (r := ((· < ·) : W → W → Prop))).mpr
      ((Ordinal.typein_lt_typein
        ((· < ·) : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → _ → Prop)).mpr hαβ)
  -- Step 3: Monochromaticity of `H` forces a strictly lex-increasing `ω₁`-sequence, contradiction.
  have hcol_pair : ∀ {α β} (hαβ : α < β),
      c ⟨{h α, h β}, Finset.card_pair fun hEq ↦ (hh_strict hαβ).ne (congrArg e hEq)⟩ = i₀ := by
    intro α β hαβ
    refine hi₀ _ fun x hx ↦ ?_
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hh_mem α
    · exact hh_mem β
  have hpair_iff : ∀ {α β} (hαβ : α < β),
      (c ⟨{h α, h β}, Finset.card_pair fun hEq ↦ (hh_strict hαβ).ne (congrArg e hEq)⟩ =
        ULift.up true) ↔ toLex (h α).down < toLex (h β).down := by
    intro α β hαβ
    simp only [c, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with hex
    · simp only [true_iff]
      obtain ⟨x, rfl | rfl, y, rfl | rfl, hexy, hlex⟩ := hex
      · exact absurd rfl hexy.ne
      · exact hlex
      · exact absurd (hexy.trans (hh_strict hαβ)) (lt_irrefl _)
      · exact absurd rfl hexy.ne
    · constructor
      · intro heq; exact absurd (congrArg ULift.down heq) (by decide)
      · intro hlex; exact absurd ⟨h α, Or.inl rfl, h β, Or.inr rfl, hh_strict hαβ, hlex⟩ hex
  cases hi₀_val : i₀.down with
  | true =>
    have hi₀_eq : i₀ = ULift.up true := ULift.ext hi₀_val
    refine not_strictMono_lex_nat_bool ⟨fun α ↦ (h α).down, fun α β hαβ ↦ ?_⟩
    exact (hpair_iff hαβ).mp ((hcol_pair hαβ).trans hi₀_eq)
  | false =>
    have hi₀_eq : i₀ = ULift.up false := ULift.ext hi₀_val
    refine not_strictMono_lex_nat_bool ⟨fun α n ↦ !((h α).down n), fun α β hαβ ↦ ?_⟩
    have hnot : ¬ (toLex (h α).down < toLex (h β).down) := fun hlex ↦ by
      have heq := (hpair_iff hαβ).mpr hlex
      rw [hcol_pair hαβ, hi₀_eq] at heq
      exact absurd (congrArg ULift.down heq) (by decide)
    have hne_down : (h α).down ≠ (h β).down := fun hEq ↦
      (hh_strict hαβ).ne (congrArg e (ULift.ext hEq))
    exact toLex_not_lt_toLex_not hne_down hnot

/-- Finite-color form of Sierpiński's negative partition relation on canonical
`Cardinal.PartitionArrow`: $2^{\aleph_0} \not\to (\aleph_1)^2_2$. -/
theorem sierpinski_not_partitionArrow_continuum :
    ¬ Cardinal.PartitionArrow.{u} ((2 : Cardinal.{u}) ^ ℵ₀) (Cardinal.aleph 1) 2 2 := by
  intro h
  have h' :=
    (Cardinal.cardPartitionArrow_natCast_iff ((2 : Cardinal.{u}) ^ ℵ₀) (Cardinal.aleph 1) 2 2).mpr h
  rw [Nat.cast_ofNat] at h'
  exact sierpinski_not_partitionRelation_continuum.{u} h'

-- Joint non-vacuity and sharpness sanity check for `Cardinal.CardPartitionArrow`:
-- `(2^ℵ₀)⁺ → (ℵ₁)²_{ℵ₀}` and `ℵ₁ → (ℵ₁)^1_{ℵ₀}` hold alongside `2^ℵ₀ ↛ (ℵ₁)²_2`.
example :
    Cardinal.CardPartitionArrow.{u} (Order.succ ((2 : Cardinal.{u}) ^ ℵ₀))
        (Cardinal.aleph 1) 2 ℵ₀ ∧
      Cardinal.CardPartitionArrow.{u} (Cardinal.aleph 1) (Cardinal.aleph 1) 1 ℵ₀ ∧
      ¬ Cardinal.CardPartitionArrow.{u} ((2 : Cardinal.{u}) ^ ℵ₀) (Cardinal.aleph 1) 2 2 := by
  have h1_eq : (Cardinal.aleph 1 : Cardinal.{u}) = Order.succ ℵ₀ := Cardinal.succ_aleph0.symm
  refine ⟨?_, ?_, sierpinski_not_partitionRelation_continuum⟩
  · rw [h1_eq]
    exact erdosRado_succExp_partitionRelation (κ := (ℵ₀ : Cardinal.{u})) le_rfl
  · rw [h1_eq]
    exact cardinalPartitionArrow_pigeonhole (Cardinal.isRegular_succ le_rfl)
      (Order.lt_succ (ℵ₀ : Cardinal.{u}))

end ErdosRadoPartitionCalculus

end PaperLib.SetTheory.Combinatorics
