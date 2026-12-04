/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Rotate
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith

/-!
# 2D Cyclic Lemma and Generalized Łukasiewicz Excursions

General two-dimensional Cyclic Lemma (Dvoretzky–Motzkin / Spitzer / Raney) for finite lattice
walks in `ℤ × ℤ` whose steps lie in an open half-plane and whose total displacement has coprime
coordinates, together with its specialization to generalized Łukasiewicz walks ending at `(n, -1)`.

## Main declarations

* `Combinatorics.walkTotalSum`, `Combinatorics.walkPartialSum`, `Combinatorics.latticeCross`,
  `Combinatorics.IsStrictlyAboveEndpoint`: total displacement, prefix sums, 2D cross product
  `y * n_x - x * n_y`, and strict half-plane positivity relative to the endpoint ray.
* `Combinatorics.existsUnique_rotate_isStrictlyAboveEndpoint`: the 2D Cyclic Lemma giving a unique
  cyclic rotation strictly above its endpoint vector.
* `Combinatorics.rotate_injective_of_coprime`, `Combinatorics.rotate_injective_of_map_coprime`:
  pairwise distinctness of all cyclic shifts of a walk (and of any list projecting to one).
* `Combinatorics.cycShiftIdx`, `Combinatorics.cycWalk`, `Combinatorics.cycList`,
  `Combinatorics.isStrictlyAboveEndpoint_cycWalk`, `Combinatorics.cycWalk_rotate`,
  `Combinatorics.cycList_rotate`, `Combinatorics.cycList_eq_self_of_isStrictlyAboveEndpoint`,
  `Combinatorics.card_cyclicFiber_eq_length`: canonical cyclic representative and fiber
  cardinality `t.length`.
* `Combinatorics.isCoprime_natCast_neg_one`,
  `Combinatorics.isStrictlyAboveEndpoint_iff_partialSum_snd_nonneg`,
  `Combinatorics.existsUnique_rotate_lukasiewiczExcursion`: specialization to generalized
  Łukasiewicz walks ending at `(n, -1)`.
* Sharpness witnesses:
  `Combinatorics.not_isStrictlyAboveEndpoint_rotate_of_not_coprime`,
  `Combinatorics.not_isStrictlyAboveEndpoint_rotate_of_not_halfPlane`.
-/

namespace Combinatorics

/-! ### 1. Total displacement, partial sums, cross product, and strict half-plane -/

section BasicWalks

/-- Total displacement `(∑ u.1, ∑ u.2)` of a lattice walk `w : List (ℤ × ℤ)`. -/
@[expose]
public def walkTotalSum (w : List (ℤ × ℤ)) : ℤ × ℤ :=
  ((w.map Prod.fst).sum, (w.map Prod.snd).sum)

/-- Definitional expansion of `Combinatorics.walkTotalSum`. -/
public theorem walkTotalSum_def (w : List (ℤ × ℤ)) :
    walkTotalSum w = ((w.map Prod.fst).sum, (w.map Prod.snd).sum) := rfl

@[simp, grind =]
public theorem walkTotalSum_nil : walkTotalSum [] = (0, 0) := rfl

@[simp, grind =]
public theorem walkTotalSum_cons (u : ℤ × ℤ) (w : List (ℤ × ℤ)) :
    walkTotalSum (u :: w) = (u.1 + (walkTotalSum w).1, u.2 + (walkTotalSum w).2) := by
  simp [walkTotalSum]

@[simp, grind =]
public theorem walkTotalSum_append (w₁ w₂ : List (ℤ × ℤ)) :
    walkTotalSum (w₁ ++ w₂) =
      ((walkTotalSum w₁).1 + (walkTotalSum w₂).1, (walkTotalSum w₁).2 + (walkTotalSum w₂).2) := by
  simp [walkTotalSum]

@[simp]
public theorem walkTotalSum_rotate (w : List (ℤ × ℤ)) (k : ℕ) :
    walkTotalSum (w.rotate k) = walkTotalSum w := by
  have hperm := List.rotate_perm w k
  ext <;> simp only [walkTotalSum]
  · exact (hperm.map Prod.fst).sum_eq
  · exact (hperm.map Prod.snd).sum_eq

/-- Partial displacement after the first `r` steps of `w : List (ℤ × ℤ)`. -/
@[expose]
public def walkPartialSum (w : List (ℤ × ℤ)) (r : ℕ) : ℤ × ℤ :=
  walkTotalSum (w.take r)

/-- Definitional expansion of `Combinatorics.walkPartialSum`. -/
public theorem walkPartialSum_def (w : List (ℤ × ℤ)) (r : ℕ) :
    walkPartialSum w r = walkTotalSum (w.take r) := rfl

@[simp, grind =]
public theorem walkPartialSum_zero (w : List (ℤ × ℤ)) : walkPartialSum w 0 = (0, 0) := by
  simp [walkPartialSum]

@[simp, grind =]
public theorem walkPartialSum_length (w : List (ℤ × ℤ)) :
    walkPartialSum w w.length = walkTotalSum w := by
  simp [walkPartialSum]

/-- Two-dimensional determinant / cross product `p.2 * q.1 - p.1 * q.2`, positive when `p` lies
strictly to the left of (above) the ray from `(0, 0)` through `q`. -/
@[expose]
public def latticeCross (p q : ℤ × ℤ) : ℤ :=
  p.2 * q.1 - p.1 * q.2

/-- Definitional expansion of `Combinatorics.latticeCross`. -/
public theorem latticeCross_def (p q : ℤ × ℤ) :
    latticeCross p q = p.2 * q.1 - p.1 * q.2 := rfl

@[simp, grind =]
public theorem latticeCross_zero_left (q : ℤ × ℤ) : latticeCross (0, 0) q = 0 := by
  simp [latticeCross]

@[simp, grind =]
public theorem latticeCross_self (p : ℤ × ℤ) : latticeCross p p = 0 := by
  simp [latticeCross]; ring

/-- Every nontrivial proper prefix of `w` lies strictly above the endpoint ray `walkTotalSum w`. -/
@[expose]
public def IsStrictlyAboveEndpoint (w : List (ℤ × ℤ)) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r < w.length → 0 < latticeCross (walkPartialSum w r) (walkTotalSum w)

/-- Definitional expansion of `Combinatorics.IsStrictlyAboveEndpoint`. -/
public theorem isStrictlyAboveEndpoint_def (w : List (ℤ × ℤ)) :
    IsStrictlyAboveEndpoint w ↔
      ∀ r : ℕ, 1 ≤ r → r < w.length →
        0 < latticeCross (walkPartialSum w r) (walkTotalSum w) := Iff.rfl

public theorem isStrictlyAboveEndpoint_iff (w : List (ℤ × ℤ)) :
    IsStrictlyAboveEndpoint w ↔
      ∀ r : ℕ, 1 ≤ r → r < w.length →
        0 < latticeCross (walkPartialSum w r) (walkTotalSum w) := Iff.rfl

end BasicWalks

/-! ### 2. The 2D Cyclic Lemma and canonical cyclic representative -/

section CyclicLemma

private lemma halfPlane_totalSum_pos {a b : ℤ} :
    ∀ {l : List (ℤ × ℤ)}, l ≠ [] → (∀ u ∈ l, 0 < a * u.1 + b * u.2) →
      0 < a * (walkTotalSum l).1 + b * (walkTotalSum l).2
  | [], hl, _ => absurd rfl hl
  | [u], _, h => by
    have hu := h u (by simp)
    simpa [walkTotalSum] using hu
  | u :: v :: l', _, h => by
    have hu := h u (by simp)
    have htail := halfPlane_totalSum_pos (List.cons_ne_nil v l')
      (fun x hx ↦ h x (List.mem_cons_of_mem u hx))
    simp only [walkTotalSum_cons] at htail ⊢
    linarith

private lemma walkPartialSum_rotate_add {w : List (ℤ × ℤ)} {j r : ℕ}
    (hj : j < w.length) (hr : r < w.length) :
    latticeCross (walkPartialSum (w.rotate j) r) (walkTotalSum (w.rotate j)) =
      latticeCross (walkPartialSum w ((j + r) % w.length)) (walkTotalSum w) -
        latticeCross (walkPartialSum w j) (walkTotalSum w) := by
  rw [walkTotalSum_rotate, walkPartialSum_def, List.rotate_eq_drop_append_take hj.le]
  by_cases hjr : j + r ≤ w.length
  · have hr_drop : r ≤ (w.drop j).length := by rw [List.length_drop]; omega
    rw [List.take_append_of_le_length hr_drop]
    have htake : w.take (j + r) = w.take j ++ (w.drop j).take r := List.take_add
    have hsum : walkTotalSum (w.take (j + r)) =
        ((walkTotalSum (w.take j)).1 + (walkTotalSum ((w.drop j).take r)).1,
          (walkTotalSum (w.take j)).2 + (walkTotalSum ((w.drop j).take r)).2) := by
      rw [htake, walkTotalSum_append]
    have hcross_sub :
        latticeCross (walkTotalSum ((w.drop j).take r)) (walkTotalSum w) =
          latticeCross (walkPartialSum w (j + r)) (walkTotalSum w) -
            latticeCross (walkPartialSum w j) (walkTotalSum w) := by
      rw [walkPartialSum_def, walkPartialSum_def, hsum]
      simp only [latticeCross_def]
      ring
    rw [hcross_sub]
    rcases lt_or_eq_of_le hjr with hlt | heq
    · rw [Nat.mod_eq_of_lt hlt]
    · rw [heq, Nat.mod_self, walkPartialSum_length, walkPartialSum_zero,
        latticeCross_self, latticeCross_zero_left]
  · have hlt_w : w.length < j + r := lt_of_not_ge hjr
    have hdrop_le : (w.drop j).length ≤ r := by rw [List.length_drop]; omega
    rw [List.take_append, List.take_of_length_le hdrop_le]
    set r' := j + r - w.length
    have hr'_eq : r - (w.drop j).length = r' := by rw [List.length_drop]; omega
    have hr'_lt_j : r' < j := by omega
    have hmod_eq : (j + r) % w.length = r' := by
      have h1 : j + r = w.length + r' := by omega
      have h2 : r' < w.length := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
    rw [hr'_eq, List.take_take, min_eq_left hr'_lt_j.le, walkTotalSum_append, hmod_eq]
    have hsplit : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
    have hdrop_sum : walkTotalSum w =
        ((walkTotalSum (w.take j)).1 + (walkTotalSum (w.drop j)).1,
          (walkTotalSum (w.take j)).2 + (walkTotalSum (w.drop j)).2) := by
      conv_lhs => rw [hsplit, walkTotalSum_append]
    have hd1 : (walkTotalSum (w.drop j)).1 =
        (walkTotalSum w).1 - (walkTotalSum (w.take j)).1 := by
      have := congrArg Prod.fst hdrop_sum; dsimp at this; omega
    have hd2 : (walkTotalSum (w.drop j)).2 =
        (walkTotalSum w).2 - (walkTotalSum (w.take j)).2 := by
      have := congrArg Prod.snd hdrop_sum; dsimp at this; omega
    simp only [latticeCross_def, walkPartialSum_def, hd1, hd2]
    ring

private lemma cyclicHeight_eq_imp_false {w : List (ℤ × ℤ)}
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2)
    {k₁ k₂ : Fin w.length} (hlt : k₁.1 < k₂.1)
    (heq : latticeCross (walkPartialSum w k₁.1) (walkTotalSum w) =
      latticeCross (walkPartialSum w k₂.1) (walkTotalSum w)) : False := by
  obtain ⟨a, b, hab⟩ := hhalf
  obtain ⟨s, t, hst⟩ := hcop
  let sub := (w.drop k₁.1).take (k₂.1 - k₁.1)
  let rest := w.take k₁.1 ++ w.drop k₂.1
  have hsub_ne : sub ≠ [] := by
    intro hnil
    have hlen : sub.length = k₂.1 - k₁.1 := by
      dsimp [sub]
      rw [List.length_take, List.length_drop]
      omega
    rw [hnil, List.length_nil] at hlen
    omega
  have hrest_ne : rest ≠ [] := by
    intro hnil
    have hlen : rest.length = k₁.1 + (w.length - k₂.1) := by
      dsimp [rest]
      rw [List.length_append, List.length_take, List.length_drop]
      omega
    rw [hnil, List.length_nil] at hlen
    omega
  have hsub_mem : ∀ u ∈ sub, u ∈ w := fun u hu ↦
    List.mem_of_mem_drop (List.mem_of_mem_take hu)
  have hrest_mem : ∀ u ∈ rest, u ∈ w := fun u hu ↦ by
    rcases List.mem_append.mp hu with h1 | h2
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop h2
  have hpos_sub : 0 < a * (walkTotalSum sub).1 + b * (walkTotalSum sub).2 :=
    halfPlane_totalSum_pos hsub_ne (fun u hu ↦ hab u (hsub_mem u hu))
  have hpos_rest : 0 < a * (walkTotalSum rest).1 + b * (walkTotalSum rest).2 :=
    halfPlane_totalSum_pos hrest_ne (fun u hu ↦ hab u (hrest_mem u hu))
  have htake2 : w.take k₂.1 = w.take k₁.1 ++ sub := by
    have hadd : k₁.1 + (k₂.1 - k₁.1) = k₂.1 := by omega
    conv_lhs => rw [← hadd, List.take_add]
  have hsub_sum :
      ((walkPartialSum w k₂.1).1 = (walkPartialSum w k₁.1).1 + (walkTotalSum sub).1) ∧
      ((walkPartialSum w k₂.1).2 = (walkPartialSum w k₁.1).2 + (walkTotalSum sub).2) := by
    simp only [walkPartialSum_def, htake2, walkTotalSum_append, true_and]
  have hw_split : walkTotalSum w =
      ((walkTotalSum sub).1 + (walkTotalSum rest).1,
        (walkTotalSum sub).2 + (walkTotalSum rest).2) := by
    have hw_eq : w = w.take k₁.1 ++ sub ++ w.drop k₂.1 := by
      rw [← htake2, List.take_append_drop]
    conv_lhs => rw [hw_eq, walkTotalSum_append, walkTotalSum_append]
    dsimp [rest]
    rw [walkTotalSum_append]
    ext <;> dsimp <;> ring
  have hcross0 : latticeCross (walkTotalSum sub) (walkTotalSum w) = 0 := by
    have heq' : latticeCross (walkPartialSum w k₂.1) (walkTotalSum w) -
        latticeCross (walkPartialSum w k₁.1) (walkTotalSum w) = 0 := sub_eq_zero.mpr heq.symm
    have hsub1 : (walkTotalSum sub).1 = (walkPartialSum w k₂.1).1 - (walkPartialSum w k₁.1).1 := by
      omega
    have hsub2 : (walkTotalSum sub).2 = (walkPartialSum w k₂.1).2 - (walkPartialSum w k₁.1).2 := by
      omega
    simp only [latticeCross_def] at heq' ⊢
    rw [hsub1, hsub2]
    linarith
  have hmul_eq : (walkTotalSum sub).2 * (walkTotalSum w).1 =
      (walkTotalSum sub).1 * (walkTotalSum w).2 := by
    simp only [latticeCross_def] at hcross0
    linarith
  set v₁ := (walkTotalSum sub).1
  set v₂ := (walkTotalSum sub).2
  set n₁ := (walkTotalSum w).1
  set n₂ := (walkTotalSum w).2
  set c : ℤ := s * v₁ + t * v₂
  have hv1 : v₁ = c * n₁ := by
    calc v₁ = (s * n₁ + t * n₂) * v₁ := by rw [hst, one_mul]
      _ = s * v₁ * n₁ + t * (v₁ * n₂) := by ring
      _ = s * v₁ * n₁ + t * (v₂ * n₁) := by rw [hmul_eq]
      _ = c * n₁ := by dsimp [c]; ring
  have hv2 : v₂ = c * n₂ := by
    calc v₂ = (s * n₁ + t * n₂) * v₂ := by rw [hst, one_mul]
      _ = s * (v₂ * n₁) + t * v₂ * n₂ := by ring
      _ = s * (v₁ * n₂) + t * v₂ * n₂ := by rw [hmul_eq]
      _ = c * n₂ := by dsimp [c]; ring
  have hr1 : (walkTotalSum rest).1 = (1 - c) * n₁ := by
    have hn1 : n₁ = v₁ + (walkTotalSum rest).1 := congrArg Prod.fst hw_split
    rw [hv1] at hn1
    linarith
  have hr2 : (walkTotalSum rest).2 = (1 - c) * n₂ := by
    have hn2 : n₂ = v₂ + (walkTotalSum rest).2 := congrArg Prod.snd hw_split
    rw [hv2] at hn2
    linarith
  have hD : 0 < a * n₁ + b * n₂ := by
    have hn1 : n₁ = v₁ + (walkTotalSum rest).1 := congrArg Prod.fst hw_split
    have hn2 : n₂ = v₂ + (walkTotalSum rest).2 := congrArg Prod.snd hw_split
    rw [hn1, hn2]
    linarith
  have hc1 : 0 < c * (a * n₁ + b * n₂) := by
    have heq_sub : c * (a * n₁ + b * n₂) = a * v₁ + b * v₂ := by rw [hv1, hv2]; ring
    linarith
  have hc2 : 0 < (1 - c) * (a * n₁ + b * n₂) := by
    have heq_rest : (1 - c) * (a * n₁ + b * n₂) =
        a * (walkTotalSum rest).1 + b * (walkTotalSum rest).2 := by
      rw [hr1, hr2]; ring
    linarith
  have hc_pos : 0 < c := pos_of_mul_pos_left hc1 hD.le
  have h1c_pos : 0 < 1 - c := pos_of_mul_pos_left hc2 hD.le
  omega

private lemma cyclicHeight_injective {w : List (ℤ × ℤ)}
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) :
    Function.Injective (fun k : Fin w.length ↦
      latticeCross (walkPartialSum w k.1) (walkTotalSum w)) := by
  intro k₁ k₂ heq
  rcases lt_trichotomy k₁.1 k₂.1 with hlt | hval | hgt
  · exact absurd heq (fun h ↦ cyclicHeight_eq_imp_false hhalf hcop hlt h)
  · exact Fin.ext hval
  · exact absurd heq.symm (fun h ↦ cyclicHeight_eq_imp_false hhalf hcop hgt h)

/-- **2D Cyclic Lemma**: if `w : List (ℤ × ℤ)` is nonempty, every step lies in an open half-plane
`0 < a * u.1 + b * u.2`, and `walkTotalSum w` has coprime coordinates, then there is a unique
cyclic shift `j : Fin w.length` such that `w.rotate j.1` lies strictly above its endpoint ray. -/
public theorem existsUnique_rotate_isStrictlyAboveEndpoint {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) :
    ∃! j : Fin w.length, IsStrictlyAboveEndpoint (w.rotate j.1) := by
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
  let _ : Nonempty (Fin w.length) := ⟨⟨0, hw_pos⟩⟩
  let h : Fin w.length → ℤ := fun k ↦ latticeCross (walkPartialSum w k.1) (walkTotalSum w)
  have hinj : Function.Injective h := cyclicHeight_injective hhalf hcop
  obtain ⟨j₀, _, hj₀_min⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  refine ⟨j₀, ?_, ?_⟩
  · dsimp only
    rw [isStrictlyAboveEndpoint_iff, List.length_rotate]
    intro r hr1 hrm
    rw [walkPartialSum_rotate_add j₀.2 hrm]
    let k : Fin w.length := ⟨(j₀.1 + r) % w.length, Nat.mod_lt _ hw_pos⟩
    have hkj : k ≠ j₀ := by
      intro heq
      have hmod : (j₀.1 + r) % w.length = j₀.1 := congrArg Fin.val heq
      rcases lt_or_ge (j₀.1 + r) w.length with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hmod
        omega
      · have hsub : j₀.1 + r - w.length < w.length := by omega
        have heq_add : j₀.1 + r = w.length + (j₀.1 + r - w.length) := by omega
        rw [heq_add, Nat.add_mod_left, Nat.mod_eq_of_lt hsub] at hmod
        omega
    have hle := hj₀_min k (Finset.mem_univ k)
    have hne : h k ≠ h j₀ := fun heq ↦ hkj (hinj heq)
    change h j₀ ≤ h k at hle
    change 0 < h k - h j₀
    omega
  · intro j' hj'
    by_contra hne
    have hpos : 0 < latticeCross (walkPartialSum (w.rotate j'.1)
        ((j₀.1 + w.length - j'.1) % w.length)) (walkTotalSum (w.rotate j'.1)) := by
      rw [isStrictlyAboveEndpoint_iff, List.length_rotate] at hj'
      have hr1 : 1 ≤ (j₀.1 + w.length - j'.1) % w.length := by
        have hlt_or : j'.1 < j₀.1 ∨ j₀.1 < j'.1 := by
          have : j'.1 ≠ j₀.1 := fun hval ↦ hne (Fin.ext hval)
          omega
        rcases hlt_or with hlt | _
        · have heq : j₀.1 + w.length - j'.1 = w.length + (j₀.1 - j'.1) := by omega
          rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)]
          omega
      exact hj' _ hr1 (Nat.mod_lt _ hw_pos)
    have hmod_lt : (j₀.1 + w.length - j'.1) % w.length < w.length := Nat.mod_lt _ hw_pos
    rw [walkPartialSum_rotate_add j'.2 hmod_lt] at hpos
    have hsum_mod : (j'.1 + (j₀.1 + w.length - j'.1) % w.length) % w.length = j₀.1 := by
      have h1 : j'.1 + (j₀.1 + w.length - j'.1) % w.length ≡
          j'.1 + (j₀.1 + w.length - j'.1) [MOD w.length] :=
        Nat.ModEq.add_left j'.1 (Nat.mod_modEq _ w.length)
      have h2 : j'.1 + (j₀.1 + w.length - j'.1) = j₀.1 + w.length := by omega
      rw [h2] at h1
      change (j'.1 + (j₀.1 + w.length - j'.1) % w.length) % w.length =
        (j₀.1 + w.length) % w.length at h1
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
    rw [hsum_mod] at hpos
    have hle := hj₀_min j' (Finset.mem_univ j')
    change h j₀ ≤ h j' at hle
    change 0 < h j₀ - h j' at hpos
    omega

/-- All `w.length` cyclic shifts of a walk satisfying the 2D Cyclic Lemma hypotheses are
pairwise distinct. -/
theorem rotate_injective_of_coprime {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) :
    Function.Injective (fun j : Fin w.length ↦ w.rotate j.1) := by
  obtain ⟨j₀, hj₀, huniq⟩ := existsUnique_rotate_isStrictlyAboveEndpoint hw hhalf hcop
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
  intro j₁ j₂ heq
  dsimp only at heq
  let d : ℕ := (j₀.1 + w.length - j₁.1) % w.length
  have h1 : w.rotate (j₁.1 + d) = w.rotate (j₂.1 + d) := by
    rw [← List.rotate_rotate, ← List.rotate_rotate, heq]
  have hmod1 : (j₁.1 + d) % w.length = j₀.1 := by
    have hm : j₁.1 + d ≡ j₁.1 + (j₀.1 + w.length - j₁.1) [MOD w.length] :=
      Nat.ModEq.add_left j₁.1 (Nat.mod_modEq _ w.length)
    have h2 : j₁.1 + (j₀.1 + w.length - j₁.1) = j₀.1 + w.length := by omega
    rw [h2] at hm
    change (j₁.1 + d) % w.length = (j₀.1 + w.length) % w.length at hm
    rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
  have hrot1 : w.rotate (j₁.1 + d) = w.rotate j₀.1 := by
    rw [← List.rotate_mod, hmod1]
  have hrot2 : w.rotate (j₂.1 + d) = w.rotate ((j₂.1 + d) % w.length) :=
    (List.rotate_mod w (j₂.1 + d)).symm
  have hstrict2 : IsStrictlyAboveEndpoint (w.rotate ((j₂.1 + d) % w.length)) := by
    rw [← hrot2, ← h1, hrot1]
    exact hj₀
  have huniq2 : (⟨(j₂.1 + d) % w.length, Nat.mod_lt _ hw_pos⟩ : Fin w.length) = j₀ :=
    huniq ⟨(j₂.1 + d) % w.length, Nat.mod_lt _ hw_pos⟩ hstrict2
  have hmod2 : (j₂.1 + d) % w.length = j₀.1 := congrArg Fin.val huniq2
  have hmod_eq : (j₁.1 + d) % w.length = (j₂.1 + d) % w.length := hmod1.trans hmod2.symm
  have hadd_mod : (j₁.1 + d) ≡ (j₂.1 + d) [MOD w.length] := hmod_eq
  have hj_mod : j₁.1 ≡ j₂.1 [MOD w.length] := Nat.ModEq.add_right_cancel' d hadd_mod
  change j₁.1 % w.length = j₂.1 % w.length at hj_mod
  rw [Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hj_mod
  exact Fin.ext hj_mod

private lemma list_map_rotate {α β : Type*} (f : α → β) (t : List α) (k : ℕ) :
    (t.rotate k).map f = (t.map f).rotate k := by
  rw [List.rotate_eq_drop_append_take_mod, List.rotate_eq_drop_append_take_mod,
    List.length_map, List.map_append, List.map_drop, List.map_take]

/-- Lifted pairwise distinctness of cyclic shifts: for any list `t : List α` and projection
`step : α → ℤ × ℤ` whose projected walk `t.map step` satisfies the 2D Cyclic Lemma hypotheses,
all `t.length` cyclic shifts `t.rotate j.1` are pairwise distinct. -/
theorem rotate_injective_of_map_coprime {α : Type*} (step : α → ℤ × ℤ) {t : List α}
    (ht : t ≠ []) (hhalf : ∃ a b : ℤ, ∀ u ∈ t.map step, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum (t.map step)).1 (walkTotalSum (t.map step)).2) :
    Function.Injective (fun j : Fin t.length ↦ t.rotate j.1) := by
  have hw : t.map step ≠ [] := mt List.map_eq_nil_iff.mp ht
  have hinj := rotate_injective_of_coprime hw hhalf hcop
  intro j₁ j₂ heq
  dsimp only at heq
  have hmap : (t.map step).rotate j₁.1 = (t.map step).rotate j₂.1 := by
    rw [← list_map_rotate, ← list_map_rotate, heq]
  have hlen1 : j₁.1 < (t.map step).length := by simp
  have hlen2 : j₂.1 < (t.map step).length := by simp
  have heq' : (⟨j₁.1, hlen1⟩ : Fin (t.map step).length) = ⟨j₂.1, hlen2⟩ := hinj hmap
  exact Fin.ext (congrArg (Fin.val : Fin (t.map step).length → ℕ) heq')

/-- The unique cyclic shift index `< w.length` putting `w` strictly above its endpoint ray when
the 2D Cyclic Lemma hypotheses hold, and `0` otherwise. -/
noncomputable def cycShiftIdx (w : List (ℤ × ℤ)) : ℕ := by
  classical
  exact if h : w ≠ [] ∧ (∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2) ∧
      IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 then
    (existsUnique_rotate_isStrictlyAboveEndpoint h.1 h.2.1 h.2.2).choose.1
  else 0

/-- Definitional expansion of `Combinatorics.cycShiftIdx`. -/
theorem cycShiftIdx_def (w : List (ℤ × ℤ)) :
    cycShiftIdx w = by
      classical
      exact if h : w ≠ [] ∧ (∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2) ∧
          IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 then
        (existsUnique_rotate_isStrictlyAboveEndpoint h.1 h.2.1 h.2.2).choose.1
      else 0 := rfl

/-- Under the 2D Cyclic Lemma hypotheses, `cycShiftIdx w < w.length`. -/
theorem cycShiftIdx_lt {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) :
    cycShiftIdx w < w.length := by
  classical
  have h : w ≠ [] ∧ (∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2) ∧
      IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 := ⟨hw, hhalf, hcop⟩
  rw [cycShiftIdx_def, dite_eq_left h]
  exact (existsUnique_rotate_isStrictlyAboveEndpoint h.1 h.2.1 h.2.2).choose.2

/-- Under the 2D Cyclic Lemma hypotheses, rotating `w` by `cycShiftIdx w` produces a walk
strictly above its endpoint ray. -/
theorem cycShiftIdx_spec {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) :
    IsStrictlyAboveEndpoint (w.rotate (cycShiftIdx w)) := by
  classical
  have h : w ≠ [] ∧ (∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2) ∧
      IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 := ⟨hw, hhalf, hcop⟩
  rw [cycShiftIdx_def, dite_eq_left h]
  exact (existsUnique_rotate_isStrictlyAboveEndpoint h.1 h.2.1 h.2.2).choose_spec.1

/-- Uniqueness characterization of `cycShiftIdx w`: any `j : Fin w.length` with
`IsStrictlyAboveEndpoint (w.rotate j.1)` equals `cycShiftIdx w`. -/
theorem cycShiftIdx_eq {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2)
    {j : Fin w.length} (hj : IsStrictlyAboveEndpoint (w.rotate j.1)) :
    cycShiftIdx w = j.1 := by
  classical
  have h : w ≠ [] ∧ (∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2) ∧
      IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 := ⟨hw, hhalf, hcop⟩
  rw [cycShiftIdx_def, dite_eq_left h]
  have huniq := (existsUnique_rotate_isStrictlyAboveEndpoint h.1 h.2.1 h.2.2).choose_spec.2
  exact congrArg Fin.val (huniq j hj).symm

/-- Canonical cyclic rotation `w.rotate (cycShiftIdx w)` of a lattice walk `w`. -/
noncomputable def cycWalk (w : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  w.rotate (cycShiftIdx w)

/-- Definitional expansion of `Combinatorics.cycWalk`. -/
theorem cycWalk_def (w : List (ℤ × ℤ)) :
    cycWalk w = w.rotate (cycShiftIdx w) := rfl

/-- Lifted canonical cyclic rotation `t.rotate (cycShiftIdx (t.map step))` of a list `t`. -/
noncomputable def cycList {α : Type*} (step : α → ℤ × ℤ) (t : List α) : List α :=
  t.rotate (cycShiftIdx (t.map step))

/-- Definitional expansion of `Combinatorics.cycList`. -/
theorem cycList_def {α : Type*} (step : α → ℤ × ℤ) (t : List α) :
    cycList step t = t.rotate (cycShiftIdx (t.map step)) := rfl

/-- Under the 2D Cyclic Lemma hypotheses, `cycWalk w` is strictly above its endpoint ray. -/
theorem isStrictlyAboveEndpoint_cycWalk {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) :
    IsStrictlyAboveEndpoint (cycWalk w) :=
  cycShiftIdx_spec hw hhalf hcop

private lemma add_cycShiftIdx_rotate_mod {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) (j : ℕ) :
    (j + cycShiftIdx (w.rotate j)) % w.length = cycShiftIdx w := by
  have hw' : w.rotate j ≠ [] := mt List.rotate_eq_nil_iff.mp hw
  have hhalf' : ∃ a b : ℤ, ∀ u ∈ w.rotate j, 0 < a * u.1 + b * u.2 := by
    obtain ⟨a, b, hab⟩ := hhalf
    exact ⟨a, b, fun u hu ↦ hab u (List.mem_rotate.mp hu)⟩
  have hcop' : IsCoprime (walkTotalSum (w.rotate j)).1 (walkTotalSum (w.rotate j)).2 := by
    simpa [walkTotalSum_rotate] using hcop
  have hstrict' : IsStrictlyAboveEndpoint ((w.rotate j).rotate (cycShiftIdx (w.rotate j))) :=
    cycShiftIdx_spec hw' hhalf' hcop'
  rw [List.rotate_rotate, ← List.rotate_mod] at hstrict'
  have hw_pos : 0 < w.length := List.length_pos_iff.mpr hw
  let k : Fin w.length := ⟨(j + cycShiftIdx (w.rotate j)) % w.length, Nat.mod_lt _ hw_pos⟩
  exact (cycShiftIdx_eq hw hhalf hcop (j := k) hstrict').symm

/-- Cyclic-shift invariance of `cycWalk`: `cycWalk (w.rotate j) = cycWalk w`. -/
theorem cycWalk_rotate {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2) (j : ℕ) :
    cycWalk (w.rotate j) = cycWalk w := by
  rw [cycWalk_def, cycWalk_def, List.rotate_rotate, ← List.rotate_mod,
    add_cycShiftIdx_rotate_mod hw hhalf hcop j]

/-- Cyclic-shift invariance of `cycList`: `cycList step (t.rotate j) = cycList step t`. -/
theorem cycList_rotate {α : Type*} (step : α → ℤ × ℤ) {t : List α} (ht : t ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ t.map step, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum (t.map step)).1 (walkTotalSum (t.map step)).2) (j : ℕ) :
    cycList step (t.rotate j) = cycList step t := by
  have hw : t.map step ≠ [] := mt List.map_eq_nil_iff.mp ht
  rw [cycList_def, cycList_def, list_map_rotate, List.rotate_rotate, ← List.rotate_mod]
  have hmod := add_cycShiftIdx_rotate_mod hw hhalf hcop j
  rw [List.length_map] at hmod
  rw [hmod]

/-- If `t.map step` already lies strictly above its endpoint ray, `cycList step t = t`. -/
theorem cycList_eq_self_of_isStrictlyAboveEndpoint {α : Type*} (step : α → ℤ × ℤ)
    {t : List α} (ht : t ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ t.map step, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum (t.map step)).1 (walkTotalSum (t.map step)).2)
    (hstrict : IsStrictlyAboveEndpoint (t.map step)) :
    cycList step t = t := by
  have hw : t.map step ≠ [] := mt List.map_eq_nil_iff.mp ht
  have hw_pos : 0 < (t.map step).length := List.length_pos_iff.mpr hw
  have h0 : cycShiftIdx (t.map step) = 0 :=
    cycShiftIdx_eq hw hhalf hcop (j := ⟨0, hw_pos⟩) (by simpa using hstrict)
  rw [cycList_def, h0, List.rotate_zero]

/-- For any `t : List α` satisfying the 2D Cyclic Lemma hypotheses and
`IsStrictlyAboveEndpoint (t.map step)`, its cyclic orbit has cardinality `t.length` and every
shift `t'` in it satisfies `cycList step t' = t`. -/
theorem card_cyclicFiber_eq_length {α : Type*} [DecidableEq α] (step : α → ℤ × ℤ)
    {t : List α} (ht : t ≠ [])
    (hhalf : ∃ a b : ℤ, ∀ u ∈ t.map step, 0 < a * u.1 + b * u.2)
    (hcop : IsCoprime (walkTotalSum (t.map step)).1 (walkTotalSum (t.map step)).2)
    (hstrict : IsStrictlyAboveEndpoint (t.map step)) :
    ((Finset.univ : Finset (Fin t.length)).image (fun j ↦ t.rotate j.1)).card = t.length ∧
      ∀ t' ∈ (Finset.univ : Finset (Fin t.length)).image (fun j ↦ t.rotate j.1),
        cycList step t' = t := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective Finset.univ
      (rotate_injective_of_map_coprime step ht hhalf hcop), Finset.card_univ, Fintype.card_fin]
  · intro t' ht'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht'
    rw [cycList_rotate step ht hhalf hcop j.1,
      cycList_eq_self_of_isStrictlyAboveEndpoint step ht hhalf hcop hstrict]

end CyclicLemma

/-! ### 3. Specialization to generalized Łukasiewicz walks ending at `(n, -1)` -/

section Lukasiewicz

/-- Every natural number `n : ℕ` (cast to `ℤ`) is coprime to `-1`. -/
theorem isCoprime_natCast_neg_one (n : ℕ) : IsCoprime (n : ℤ) (-1) :=
  ⟨0, -1, by ring⟩

private lemma fst_walkTotalSum_nonneg {l : List (ℤ × ℤ)} (hx : ∀ u ∈ l, 0 ≤ u.1) :
    0 ≤ (walkTotalSum l).1 := by
  induction l with
  | nil => simp
  | cons u l' ih =>
    simp only [walkTotalSum_cons]
    have hu := hx u (by simp)
    have hl := ih (fun v hv ↦ hx v (List.mem_cons_of_mem u hv))
    linarith

private lemma fst_walkPartialSum_bounds {w : List (ℤ × ℤ)} (hx : ∀ u ∈ w, 0 ≤ u.1)
    {n : ℕ} (htot : walkTotalSum w = ((n : ℤ), -1)) (r : ℕ) :
    0 ≤ (walkPartialSum w r).1 ∧ (walkPartialSum w r).1 ≤ (n : ℤ) := by
  have h1 : 0 ≤ (walkPartialSum w r).1 :=
    fst_walkTotalSum_nonneg (fun u hu ↦ hx u (List.mem_of_mem_take hu))
  have h2 : 0 ≤ (walkTotalSum (w.drop r)).1 :=
    fst_walkTotalSum_nonneg (fun u hu ↦ hx u (List.mem_of_mem_drop hu))
  have hsplit : walkTotalSum w =
      ((walkPartialSum w r).1 + (walkTotalSum (w.drop r)).1,
        (walkPartialSum w r).2 + (walkTotalSum (w.drop r)).2) := by
    conv_lhs => rw [← List.take_append_drop r w, walkTotalSum_append]
    rfl
  have hfst : (n : ℤ) = (walkPartialSum w r).1 + (walkTotalSum (w.drop r)).1 := by
    have := congrArg Prod.fst (htot.symm.trans hsplit)
    simpa using this
  exact ⟨h1, by omega⟩

/-- For a walk `w` with nonnegative first-coordinate steps lying in an open half-plane and ending
at `(n, -1)`, `IsStrictlyAboveEndpoint w` is equivalent to nonnegativity of all proper nontrivial
partial heights `(walkPartialSum w r).2`. -/
theorem isStrictlyAboveEndpoint_iff_partialSum_snd_nonneg {w : List (ℤ × ℤ)}
    (hx : ∀ u ∈ w, 0 ≤ u.1) (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    {n : ℕ} (htot : walkTotalSum w = ((n : ℤ), -1)) :
    IsStrictlyAboveEndpoint w ↔
      ∀ r : ℕ, 1 ≤ r → r < w.length → 0 ≤ (walkPartialSum w r).2 := by
  obtain ⟨a, b, hab⟩ := hhalf
  rcases le_or_gt w.length 1 with hw1 | hw2
  · constructor <;> intro _ r hr1 hrm <;> omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hall0 : ∀ u ∈ w, u.1 = 0 := fun u hu ↦ by
        by_contra hne
        have hpos : 0 < u.1 := lt_of_le_of_ne (hx u hu) (Ne.symm hne)
        have hsum_pos : 0 < (walkTotalSum w).1 := by
          obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hu
          have hl₁ : 0 ≤ (walkTotalSum l₁).1 :=
            fst_walkTotalSum_nonneg (fun v hv ↦ hx v (hl ▸ List.mem_append_left _ hv))
          have hl₂ : 0 ≤ (walkTotalSum l₂).1 :=
            fst_walkTotalSum_nonneg (fun v hv ↦
              hx v (hl ▸ List.mem_append_right l₁ (List.mem_cons_of_mem u hv)))
          have heq : walkTotalSum w = walkTotalSum (l₁ ++ u :: l₂) := by rw [hl]
          rw [heq, walkTotalSum_append, walkTotalSum_cons]
          dsimp
          linarith
        rw [htot] at hsum_pos
        simp at hsum_pos
      have h0_fst : (walkPartialSum w 1).1 = 0 := by
        have hsum_eq : (walkTotalSum (w.take 1)).1 = ((w.take 1).map Prod.fst).sum := rfl
        have hzero : ((w.take 1).map Prod.fst) = List.replicate (w.take 1).length 0 :=
          List.eq_replicate_iff.mpr ⟨by simp, fun x hx' ↦ by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx'
            exact hall0 u (List.mem_of_mem_take hu)⟩
        rw [walkPartialSum_def, hsum_eq, hzero, List.sum_replicate, nsmul_zero]
      have hnot1 : ¬ IsStrictlyAboveEndpoint w := by
        intro hstrict
        have hcross := hstrict 1 le_rfl (by omega)
        rw [htot, latticeCross_def, h0_fst] at hcross
        simp at hcross
      have hb_neg : b < 0 := by
        have htot2 : (walkTotalSum w).2 = -1 := by rw [htot]
        have hex_neg : ∃ u ∈ w, u.2 < 0 := by
          by_contra hno
          push Not at hno
          have hnonneg : ∀ {l : List (ℤ × ℤ)}, (∀ u ∈ l, 0 ≤ u.2) → 0 ≤ (walkTotalSum l).2 := by
            intro l hl
            induction l with
            | nil => simp
            | cons v l' ih =>
              simp only [walkTotalSum_cons]
              linarith [hl v (by simp), ih (fun x hx' ↦ hl x (List.mem_cons_of_mem v hx'))]
          have h0 := hnonneg hno
          omega
        obtain ⟨u, hu, hu2⟩ := hex_neg
        have hhu := hab u hu
        rw [hall0 u hu, mul_zero, zero_add] at hhu
        nlinarith
      have hnot2 : ¬ ∀ r : ℕ, 1 ≤ r → r < w.length → 0 ≤ (walkPartialSum w r).2 := by
        intro hy
        have hy1 := hy 1 le_rfl (by omega)
        obtain ⟨u₀, l', hl'⟩ := List.exists_cons_of_ne_nil (by
          intro hnil; rw [hnil, List.length_nil] at hw2; omega : w ≠ [])
        have hu₀_mem : u₀ ∈ w := hl' ▸ List.mem_cons_self
        have hpos_u₀ : 0 < b * u₀.2 := by
          have := hab u₀ hu₀_mem
          rwa [hall0 u₀ hu₀_mem, mul_zero, zero_add] at this
        have htake1 : w.take 1 = [u₀] := by rw [hl']; rfl
        have hy1_eq : (walkPartialSum w 1).2 = u₀.2 := by
          rw [walkPartialSum_def, htake1, walkTotalSum_cons, walkTotalSum_nil]
          simp
        rw [hy1_eq] at hy1
        nlinarith
      exact ⟨fun h ↦ absurd h hnot1, fun h ↦ absurd h hnot2⟩
    · constructor <;> intro h r hr1 hrm
      · have hcross := h r hr1 hrm
        rw [htot, latticeCross_def] at hcross
        dsimp at hcross
        have hbounds := fst_walkPartialSum_bounds hx htot r
        by_contra hy_neg
        push Not at hy_neg
        have hy_le : (walkPartialSum w r).2 ≤ -1 := by omega
        nlinarith
      · have hy := h r hr1 hrm
        have hbounds := fst_walkPartialSum_bounds hx htot r
        have htake_ne : w.take r ≠ [] := by
          intro hnil
          have hlen : (w.take r).length = r := by rw [List.length_take]; omega
          rw [hnil, List.length_nil] at hlen
          omega
        have hpos_pref : 0 < a * (walkPartialSum w r).1 + b * (walkPartialSum w r).2 :=
          halfPlane_totalSum_pos htake_ne (fun u hu ↦ hab u (List.mem_of_mem_take hu))
        rw [htot, latticeCross_def]
        dsimp
        rcases eq_or_lt_of_le hy with hy0 | hy_pos
        · rw [← hy0] at hpos_pref ⊢
          have hne0 : (walkPartialSum w r).1 ≠ 0 := fun h0 ↦ by
            rw [h0, mul_zero, mul_zero, add_zero] at hpos_pref
            exact lt_irrefl 0 hpos_pref
          have hpos_x : 0 < (walkPartialSum w r).1 := lt_of_le_of_ne hbounds.1 (Ne.symm hne0)
          nlinarith
        · nlinarith

/-- **Łukasiewicz Cyclic Lemma**: if `w : List (ℤ × ℤ)` is nonempty with nonnegative
first-coordinate steps lying in an open half-plane and `walkTotalSum w = (n, -1)`, then there
exists a unique cyclic shift `j : Fin w.length` such that all proper nontrivial partial heights
of `w.rotate j.1` are nonnegative. -/
theorem existsUnique_rotate_lukasiewiczExcursion {w : List (ℤ × ℤ)} (hw : w ≠ [])
    (hx : ∀ u ∈ w, 0 ≤ u.1) (hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2)
    {n : ℕ} (htot : walkTotalSum w = ((n : ℤ), -1)) :
    ∃! j : Fin w.length,
      ∀ r : ℕ, 1 ≤ r → r < w.length → 0 ≤ (walkPartialSum (w.rotate j.1) r).2 := by
  have hcop : IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 := by
    rw [htot]
    exact isCoprime_natCast_neg_one n
  obtain ⟨j₀, hj₀, huniq⟩ := existsUnique_rotate_isStrictlyAboveEndpoint hw hhalf hcop
  have hiff (j : Fin w.length) :
      IsStrictlyAboveEndpoint (w.rotate j.1) ↔
        ∀ r : ℕ, 1 ≤ r → r < w.length → 0 ≤ (walkPartialSum (w.rotate j.1) r).2 := by
    have hx' : ∀ u ∈ w.rotate j.1, 0 ≤ u.1 := fun u hu ↦ hx u (List.mem_rotate.mp hu)
    have hhalf' : ∃ a b : ℤ, ∀ u ∈ w.rotate j.1, 0 < a * u.1 + b * u.2 := by
      obtain ⟨a, b, hab⟩ := hhalf
      exact ⟨a, b, fun u hu ↦ hab u (List.mem_rotate.mp hu)⟩
    have htot' : walkTotalSum (w.rotate j.1) = ((n : ℤ), -1) := by
      rw [walkTotalSum_rotate, htot]
    have h := isStrictlyAboveEndpoint_iff_partialSum_snd_nonneg hx' hhalf' htot'
    rwa [List.length_rotate] at h
  exact ⟨j₀, (hiff j₀).mp hj₀, fun j hj ↦ huniq j ((hiff j).mpr hj)⟩

end Lukasiewicz

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete Łukasiewicz non-vacuity witness: for `w = [(1, -1), (1, 0), (1, 0)]`, the unique
cyclic shift making all proper nontrivial partial heights nonnegative is `j = 1`, producing
`[(1, 0), (1, 0), (1, -1)]`. -/
theorem exists_unique_rotate_lukasiewicz_witness :
    let w : List (ℤ × ℤ) := [(1, -1), (1, 0), (1, 0)]
    (∃! j : Fin w.length,
      ∀ r : ℕ, 1 ≤ r → r < w.length → 0 ≤ (walkPartialSum (w.rotate j.1) r).2) ∧
    (∀ j : Fin w.length,
      (∀ r : ℕ, 1 ≤ r → r < w.length → 0 ≤ (walkPartialSum (w.rotate j.1) r).2) →
      j = ⟨1, by decide⟩ ∧ w.rotate j.1 = [(1, 0), (1, 0), (1, -1)]) := by
  intro w
  have hx : ∀ u ∈ w, 0 ≤ u.1 := by decide
  have hhalf : ∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2 := ⟨1, 0, by decide⟩
  have htot : walkTotalSum w = (((3 : ℕ) : ℤ), -1) := by decide
  have huniq := existsUnique_rotate_lukasiewiczExcursion (by decide) hx hhalf htot
  refine ⟨huniq, fun j hj ↦ ?_⟩
  have h1 : ∀ r : ℕ, 1 ≤ r → r < w.length →
      0 ≤ (walkPartialSum (w.rotate (⟨1, by decide⟩ : Fin w.length).1) r).2 := by
    intro r hr1 hrm
    have hr_cases : r = 1 ∨ r = 2 := by change r < 3 at hrm; omega
    rcases hr_cases with rfl | rfl <;> decide
  obtain ⟨j₀, _, huniq_j⟩ := huniq
  have hj_eq : j = ⟨1, by decide⟩ := (huniq_j j hj).trans (huniq_j ⟨1, by decide⟩ h1).symm
  exact ⟨hj_eq, by rw [hj_eq]; decide⟩

/-- Sharpness witness when coprimality fails: `w = [(1, 0), (1, 0)]` is nonempty with steps in
the open half-plane `x > 0`, yet `¬ IsCoprime 2 0` and no cyclic shift satisfies
`IsStrictlyAboveEndpoint`. -/
theorem not_isStrictlyAboveEndpoint_rotate_of_not_coprime :
    let w : List (ℤ × ℤ) := [(1, 0), (1, 0)]
    w ≠ [] ∧ (∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2) ∧
      ¬ IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 ∧
      ∀ j : Fin w.length, ¬ IsStrictlyAboveEndpoint (w.rotate j.1) := by
  intro w
  refine ⟨by decide, ⟨1, 0, by decide⟩, ?_, ?_⟩
  · rintro ⟨a, b, hab⟩
    have hsum : walkTotalSum w = (2, 0) := by decide
    rw [hsum] at hab
    dsimp at hab
    omega
  · intro j hj
    rw [isStrictlyAboveEndpoint_iff] at hj
    have hlt : j.1 = 0 ∨ j.1 = 1 := by have := j.2; change j.1 < 2 at this; omega
    rcases hlt with hj0 | hj1
    · have hj' : j = ⟨0, by decide⟩ := Fin.ext hj0
      subst hj'
      have h := hj 1 le_rfl (by decide)
      revert h; decide
    · have hj' : j = ⟨1, by decide⟩ := Fin.ext hj1
      subst hj'
      have h := hj 1 le_rfl (by decide)
      revert h; decide

/-- Sharpness witness when the open half-plane hypothesis fails: `w = [(1, 0), (-1, 0), (1, 0)]`
has coprime total sum `(1, 0)` yet fails the open half-plane hypothesis and has no cyclic shift
satisfying `IsStrictlyAboveEndpoint`. -/
theorem not_isStrictlyAboveEndpoint_rotate_of_not_halfPlane :
    let w : List (ℤ × ℤ) := [(1, 0), (-1, 0), (1, 0)]
    w ≠ [] ∧ ¬ (∃ a b : ℤ, ∀ u ∈ w, 0 < a * u.1 + b * u.2) ∧
      IsCoprime (walkTotalSum w).1 (walkTotalSum w).2 ∧
      ∀ j : Fin w.length, ¬ IsStrictlyAboveEndpoint (w.rotate j.1) := by
  intro w
  refine ⟨by decide, ?_, ?_, ?_⟩
  · rintro ⟨a, b, hab⟩
    have h1 := hab (1, 0) (by decide)
    have h2 := hab (-1, 0) (by decide)
    linarith
  · have hsum : walkTotalSum w = (1, 0) := by decide
    rw [hsum]
    exact ⟨1, 0, by ring⟩
  · intro j hj
    rw [isStrictlyAboveEndpoint_iff] at hj
    have hlt : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by have := j.2; change j.1 < 3 at this; omega
    rcases hlt with hj0 | hj1 | hj2
    · have hj' : j = ⟨0, by decide⟩ := Fin.ext hj0
      subst hj'
      have h := hj 1 le_rfl (by decide)
      revert h; decide
    · have hj' : j = ⟨1, by decide⟩ := Fin.ext hj1
      subst hj'
      have h := hj 1 le_rfl (by decide)
      revert h; decide
    · have hj' : j = ⟨2, by decide⟩ := Fin.ext hj2
      subst hj'
      have h := hj 1 le_rfl (by decide)
      revert h; decide

end Witnesses

end Combinatorics
