module

public import PaperLib.Dynamics.SoficMeanDimension.Quasitiling
public import PaperLib.GroupTheory.Sofic.Defs
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.Foelner

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Chain
import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Reduced-Word Fixed-Point Counting and Elek–Szabó Approximate Conjugacy for Amenable Groups

This module establishes two core tools in the theory of sofic group approximations:

1. **Random permutation reduced-word fixed-point counting**: for a nonempty reduced signed word
   $w$ of length $L < N$ in $m$ generators, double counting via explicit transposition twists
   bounds the number of $m$-tuples $\tau \in \mathrm{Sym}(N)^m$ fixing any basepoint $x_0$ under
   $w(\tau)$ by $\frac{L^2}{N - L} (N!)^m$, yielding an explicit upper bound on the sum of
   normalized permutation traces $\sum_\tau \mathrm{Tr}(w(\tau))$.
2. **Tile-lift approximate commutation and Elek–Szabó approximate conjugacy**: given a multiscale
   sofic quasitiling $\mathcal{Q}$, lifting independent fiber permutations on each tile produces a
   permutation `Equiv.Perm.tileLift` that almost commutes with the amplified sofic approximation;
   moreover, any two sufficiently good sofic approximations of a group admitting Følner sets (in
   particular, any discrete amenable group) become arbitrarily close in normalized Hamming distance
   after tensor amplification and conjugation (Elek–Szabó, 2011, Theorem 2).

## Main declarations

- `Equiv.Perm.evalSignedWord`, `Equiv.Perm.evalSignedWord_def`, `Equiv.Perm.evalSignedWord_nil`,
  `Equiv.Perm.evalSignedWord_cons`, `Equiv.Perm.evalSignedWord_append`: evaluation of signed words
  on permutation tuples.
- `Equiv.Perm.IsReducedSignedWord`, `Equiv.Perm.isReducedSignedWord_def`,
  `Equiv.Perm.isReducedSignedWord_iff`, `Equiv.Perm.isReducedSignedWord_nil`,
  `Equiv.Perm.isReducedSignedWord_singleton`, `Equiv.Perm.isReducedSignedWord_cons_cons`,
  `Equiv.Perm.isReducedSignedWord_reverse`: reduced signed words and closure under reversal.
- `Equiv.Perm.card_fixedPoint_evalSignedWord_le`, `Equiv.Perm.sum_permTrace_evalSignedWord_le`:
  fixed-point counting and normalized trace-sum bounds for reduced signed words in random
  permutations.
- `Equiv.Perm.tileLift`, `Equiv.Perm.tileLift_apply_tile`, `Equiv.Perm.tileLift_apply_notMem`,
  `Equiv.Perm.tileLift_one`, `Equiv.Perm.tileLift_mul`, `Equiv.Perm.tileLift_inv`,
  `Equiv.Perm.normHammingDist_conj_tileLift_le`: fiberwise tile-lift permutations and their
  approximate commutation with amplified sofic models.
- `Group.exists_isSoficApprox_card_sdiff_soficGoodSet_le`: uniform bad-center fraction bound for
  single $(F', \eta)$-sofic approximations.
- `Group.exists_conj_normHammingDist_lt_of_hasFoelnerSets`,
  `Group.exists_conj_normHammingDist_lt_of_amenable`: Elek–Szabó approximate conjugacy for groups
  admitting Følner sets and discrete amenable groups.
-/

public section

open scoped BigOperators Pointwise

namespace Equiv.Perm

/-! ### 1. Random permutation reduced-word fixed-point counting -/

section ReducedWordCounting

/-- Evaluate a signed word `w : List (Fin m × Bool)` on a tuple of permutations
`τ : Fin m → Equiv.Perm (Fin N)` by right-to-left composition, interpreting `(i, true)` as `τ i`
and `(i, false)` as `(τ i)⁻¹`. -/
def evalSignedWord {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (w : List (Fin m × Bool)) :
    Equiv.Perm (Fin N) :=
  w.foldr (fun l acc ↦ (if l.2 then τ l.1 else (τ l.1)⁻¹) * acc) 1

/-- Definitional unfolding of `Equiv.Perm.evalSignedWord`. -/
theorem evalSignedWord_def {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (w : List (Fin m × Bool)) :
    evalSignedWord τ w =
      w.foldr (fun l acc ↦ (if l.2 then τ l.1 else (τ l.1)⁻¹) * acc) 1 := by rfl

/-- Evaluating the empty signed word yields the identity permutation. -/
@[simp]
theorem evalSignedWord_nil {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) :
    evalSignedWord τ [] = 1 := by rfl

/-- Evaluating a cons signed word composes the head signed letter on the left. -/
@[simp]
theorem evalSignedWord_cons {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (l : Fin m × Bool)
    (w : List (Fin m × Bool)) :
    evalSignedWord τ (l :: w) =
      (if l.2 then τ l.1 else (τ l.1)⁻¹) * evalSignedWord τ w := by rfl

/-- Evaluating a concatenated signed word multiplies the evaluated factors. -/
@[simp]
theorem evalSignedWord_append {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N))
    (w₁ w₂ : List (Fin m × Bool)) :
    evalSignedWord τ (w₁ ++ w₂) = evalSignedWord τ w₁ * evalSignedWord τ w₂ := by
  induction w₁ with
  | nil => simp
  | cons l w₁ ih => simp [ih, mul_assoc]

/-- A signed word `w : List (Fin m × Bool)` is reduced if no two adjacent letters have the same
generator index and opposite signs. -/
def IsReducedSignedWord {m : ℕ} (w : List (Fin m × Bool)) : Prop :=
  w.IsChain fun a b ↦ ¬(a.1 = b.1 ∧ a.2 = !b.2)

/-- Definitional unfolding of `Equiv.Perm.IsReducedSignedWord`. -/
theorem isReducedSignedWord_def {m : ℕ} (w : List (Fin m × Bool)) :
    IsReducedSignedWord w = (w.IsChain fun a b ↦ ¬(a.1 = b.1 ∧ a.2 = !b.2)) := by rfl

/-- Logical characterization of `Equiv.Perm.IsReducedSignedWord`. -/
theorem isReducedSignedWord_iff {m : ℕ} (w : List (Fin m × Bool)) :
    IsReducedSignedWord w ↔ w.IsChain fun a b ↦ ¬(a.1 = b.1 ∧ a.2 = !b.2) := by rfl

/-- The empty signed word is reduced. -/
@[simp]
theorem isReducedSignedWord_nil {m : ℕ} : IsReducedSignedWord ([] : List (Fin m × Bool)) := by
  simp [isReducedSignedWord_iff]

/-- Every single-letter signed word is reduced. -/
@[simp]
theorem isReducedSignedWord_singleton {m : ℕ} (l : Fin m × Bool) :
    IsReducedSignedWord [l] := by
  simp [isReducedSignedWord_iff]

/-- Adjacent-letter characterization of `Equiv.Perm.IsReducedSignedWord` on two or more letters. -/
@[simp]
theorem isReducedSignedWord_cons_cons {m : ℕ} (a b : Fin m × Bool) (w : List (Fin m × Bool)) :
    IsReducedSignedWord (a :: b :: w) ↔
      ¬(a.1 = b.1 ∧ a.2 = !b.2) ∧ IsReducedSignedWord (b :: w) := by
  simp [isReducedSignedWord_iff]

/-- Reversing a reduced signed word yields a reduced signed word. -/
theorem isReducedSignedWord_reverse {m : ℕ} {w : List (Fin m × Bool)}
    (hw : IsReducedSignedWord w) : IsReducedSignedWord w.reverse := by
  rw [isReducedSignedWord_iff, List.isChain_reverse]
  refine List.IsChain.imp (fun a b hab hba ↦ hab ?_) hw
  exact ⟨hba.1.symm, by cases ha : a.2 <;> cases hb : b.2 <;> simp_all⟩

private def stepPerm {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (l : Fin m × Bool) :
    Equiv.Perm (Fin N) :=
  if l.2 then τ l.1 else (τ l.1)⁻¹

private def traj {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (u : List (Fin m × Bool))
    (x₀ : Fin N) : ℕ → Fin N
  | 0 => x₀
  | k + 1 => if hk : k < u.length then stepPerm τ u[k] (traj τ u x₀ k) else traj τ u x₀ k

private lemma traj_append_of_le {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N))
    (u v : List (Fin m × Bool)) (x₀ : Fin N) :
    ∀ k ≤ u.length, traj τ (u ++ v) x₀ k = traj τ u x₀ k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk' : k < u.length := Nat.lt_of_succ_le hk
    have hk'' : k < (u ++ v).length := by simp; omega
    simp only [traj, hk', hk'', ↓reduceDIte, List.getElem_append_left hk',
      traj_append_of_le τ u v x₀ k hk'.le]

private lemma traj_reverse_length {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (x₀ : Fin N)
    (w : List (Fin m × Bool)) : traj τ w.reverse x₀ w.length = evalSignedWord τ w x₀ := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    have hlen : w.length < (w.reverse ++ [l]).length := by simp
    simp only [List.reverse_cons, List.length_cons, traj, hlen, ↓reduceDIte]
    rw [show (w.reverse ++ [l])[w.length] = l by simp [List.getElem_append_right],
      traj_append_of_le τ w.reverse [l] x₀ w.length (by simp), ih]
    rfl

private def twist {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (l : Fin m × Bool)
    (q y : Fin N) : Fin m → Equiv.Perm (Fin N) :=
  Function.update τ l.1 (if l.2 then Equiv.swap q y * τ l.1 else τ l.1 * Equiv.swap q y)

private lemma twist_invol {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (l : Fin m × Bool)
    (q y : Fin N) : twist (twist τ l q y) l q y = τ := by
  ext idx x
  by_cases h : idx = l.1
  · subst h; cases hs : l.2 <;> simp [twist, hs, mul_assoc]
  · simp [twist, h]

private lemma stepPerm_twist_ne {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (l l' : Fin m × Bool)
    (q y : Fin N) (h : l'.1 ≠ l.1) : stepPerm (twist τ l q y) l' = stepPerm τ l' := by
  simp [stepPerm, twist, h]

private lemma stepPerm_twist_eq {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (l l' : Fin m × Bool)
    (q y : Fin N) (h1 : l'.1 = l.1) (h2 : l'.2 = l.2) :
    stepPerm (twist τ l q y) l' = Equiv.swap q y * stepPerm τ l' := by
  cases hl : l.2 <;> simp [stepPerm, twist, h1, h2, hl, mul_inv_rev]

private lemma stepPerm_twist_opp {m N : ℕ} (τ : Fin m → Equiv.Perm (Fin N)) (l l' : Fin m × Bool)
    (q y : Fin N) (h1 : l'.1 = l.1) (h2 : l'.2 ≠ l.2) :
    stepPerm (twist τ l q y) l' = stepPerm τ l' * Equiv.swap q y := by
  cases hl : l.2 <;> cases hl' : l'.2 <;> simp_all [stepPerm, twist, mul_inv_rev]

private lemma sdiff_subset_biUnion_steps {α : Type*} [Fintype α] [DecidableEq α]
    (E : ℕ → Finset α) (hE0 : E 0 = Finset.univ) :
    ∀ L : ℕ, Finset.univ \ E L ⊆ (Finset.range L).biUnion fun j ↦ E j \ E (j + 1)
  | 0 => by simp [hE0]
  | L + 1 => fun x hx ↦ by
    have hxnot : x ∉ E (L + 1) := (Finset.mem_sdiff.mp hx).2
    by_cases hxL : x ∈ E L
    · exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_range.mpr (Nat.lt_succ_self L),
        Finset.mem_sdiff.mpr ⟨hxL, hxnot⟩⟩
    · rcases Finset.mem_biUnion.mp (sdiff_subset_biUnion_steps E hE0 L
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩)) with ⟨j, hj, hxj⟩
      exact Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hxj⟩

/-- **Reduced-word fixed-point counting bound**: for any nonempty reduced signed word `w`
on `Fin m` and any basepoint `x₀ : Fin N`, the number of permutation tuples
`τ : Fin m → Equiv.Perm (Fin N)` fixing `x₀` under `evalSignedWord τ w` satisfies
`(N - w.length) * #{τ | evalSignedWord τ w x₀ = x₀} ≤ w.length ^ 2 * (N!) ^ m`. -/
theorem card_fixedPoint_evalSignedWord_le {m N : ℕ} {w : List (Fin m × Bool)}
    (hw : IsReducedSignedWord w) (hne : w ≠ []) (x₀ : Fin N) :
    (N - w.length) *
        (Finset.univ.filter fun τ : Fin m → Equiv.Perm (Fin N) ↦ evalSignedWord τ w x₀ = x₀).card ≤
      w.length * w.length * (Nat.factorial N) ^ m := by
  classical
  let u : List (Fin m × Bool) := w.reverse
  have hu_len : u.length = w.length := List.length_reverse
  have hu_chain : ∀ (i : ℕ) (hi : i + 1 < u.length),
      ¬(u[i].1 = u[i + 1].1 ∧ u[i].2 = !u[i + 1].2) :=
    List.isChain_iff_getElem.mp ((isReducedSignedWord_iff u).mp (isReducedSignedWord_reverse hw))
  let E : ℕ → Finset (Fin m → Equiv.Perm (Fin N)) := fun j ↦
    Finset.univ.filter fun τ ↦ Function.Injective fun k : Fin (j + 1) ↦ traj τ u x₀ k.1
  let S : ℕ → (Fin m → Equiv.Perm (Fin N)) → Finset (Fin N) := fun j τ ↦
    Finset.univ.image fun k : Fin (j + 1) ↦ traj τ u x₀ k.1
  have hE0 : E 0 = Finset.univ := by
    ext τ; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact fun a b _ ↦ Fin.ext (by omega)
  have hE_anti : ∀ j, E (j + 1) ⊆ E j := fun j τ hτ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ τ,
      fun a b hab ↦ Fin.castSucc_injective _ ((Finset.mem_filter.mp hτ).2 hab)⟩
  have hS_card : ∀ j τ, τ ∈ E j → (S j τ).card = j + 1 := fun j τ hτ ↦ by
    rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hτ).2, Finset.card_univ,
      Fintype.card_fin]
  have hstep_bound : ∀ j < w.length,
      (N - (j + 1)) * (E j \ E (j + 1)).card ≤ (j + 1) * (E (j + 1)).card := by
    intro j hj
    have hj_u : j < u.length := hu_len ▸ hj
    let l : Fin m × Bool := u[j]
    let A : Finset (Σ _ : Fin m → Equiv.Perm (Fin N), Fin N) :=
      (E j \ E (j + 1)).sigma fun τ ↦ Finset.univ \ S j τ
    let B : Finset (Σ _ : Fin m → Equiv.Perm (Fin N), Fin N) :=
      (E (j + 1)).sigma fun τ' ↦ S j τ'
    let f : (Σ _ : Fin m → Equiv.Perm (Fin N), Fin N) →
        (Σ _ : Fin m → Equiv.Perm (Fin N), Fin N) :=
      fun p ↦ ⟨twist p.1 l (traj p.1 u x₀ (j + 1)) p.2, traj p.1 u x₀ (j + 1)⟩
    have htraj_eq : ∀ p ∈ A, ∀ k ≤ j, traj (f p).1 u x₀ k = traj p.1 u x₀ k := by
      intro ⟨τ, y⟩ hp
      have hp_mem := Finset.mem_sigma.mp hp
      have hinj : Function.Injective fun k : Fin (j + 1) ↦ traj τ u x₀ k.1 :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_mem.1).1).2
      have hy_not : y ∉ S j τ := (Finset.mem_sdiff.mp hp_mem.2).2
      let q : Fin N := traj τ u x₀ (j + 1)
      have hq_def : q = stepPerm τ l (traj τ u x₀ j) := by simp [q, traj, hj_u, l]
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk_le
        have hk_lt : k < j := Nat.lt_of_succ_le hk_le
        have hk_u : k < u.length := hk_lt.trans hj_u
        have hstep : traj (f ⟨τ, y⟩).1 u x₀ (k + 1) =
            stepPerm (twist τ l q y) u[k] (traj (f ⟨τ, y⟩).1 u x₀ k) := by
          simp only [traj, hk_u, ↓reduceDIte]; rfl
        have hstep0 : traj τ u x₀ (k + 1) = stepPerm τ u[k] (traj τ u x₀ k) := by
          simp only [traj, hk_u, ↓reduceDIte]
        rw [hstep, hstep0, ih hk_lt.le]
        by_cases h1 : u[k].1 = l.1
        · by_cases h2 : u[k].2 = l.2
          · rw [stepPerm_twist_eq τ l u[k] q y h1 h2, Equiv.Perm.mul_apply]
            have hz_ne_y : stepPerm τ u[k] (traj τ u x₀ k) ≠ y := fun hzy ↦
              hy_not (Finset.mem_image.mpr ⟨⟨k + 1, Nat.lt_succ_of_le hk_le⟩, Finset.mem_univ _,
                hstep0.trans hzy⟩)
            have hz_ne_q : stepPerm τ u[k] (traj τ u x₀ k) ≠ q := fun hzq ↦ by
              have hstep_eq : stepPerm τ u[k] = stepPerm τ l := by simp only [stepPerm, h1, h2]
              rw [hstep_eq, hq_def] at hzq
              exact Nat.ne_of_lt hk_lt (congrArg Fin.val (hinj (a₁ := ⟨k, Nat.lt_succ_of_lt hk_lt⟩)
                (a₂ := ⟨j, Nat.lt_succ_self j⟩) ((stepPerm τ l).injective hzq)))
            exact Equiv.swap_apply_of_ne_of_ne hz_ne_q hz_ne_y
          · rw [stepPerm_twist_opp τ l u[k] q y h1 h2, Equiv.Perm.mul_apply]
            have hp_ne_y : traj τ u x₀ k ≠ y := fun hpy ↦
              hy_not (Finset.mem_image.mpr ⟨⟨k, Nat.lt_succ_of_lt hk_lt⟩, Finset.mem_univ _, hpy⟩)
            have hp_ne_q : traj τ u x₀ k ≠ q := fun hpq ↦ by
              have hstep_inv : stepPerm τ u[k] = (stepPerm τ l)⁻¹ := by
                cases hl2 : l.2 <;> cases huk2 : u[k].2 <;> simp_all [stepPerm]
              have hnext : traj τ u x₀ (k + 1) = traj τ u x₀ j := by
                rw [hstep0, hpq, hq_def, hstep_inv, ← Equiv.Perm.mul_apply, inv_mul_cancel,
                  Equiv.Perm.one_apply]
              have hj_eq : k + 1 = j :=
                congrArg Fin.val (hinj (a₁ := ⟨k + 1, Nat.lt_succ_of_le hk_le⟩)
                  (a₂ := ⟨j, Nat.lt_succ_self j⟩) hnext)
              refine hu_chain k (hj_eq.symm ▸ hj_u) ?_
              have hget : u[k + 1] = l := by simp [l, hj_eq]
              rw [hget]
              exact ⟨h1, by cases hl2 : l.2 <;> cases huk2 : u[k].2 <;> simp_all⟩
            rw [Equiv.swap_apply_of_ne_of_ne hp_ne_q hp_ne_y]
        · rw [stepPerm_twist_ne τ l u[k] q y h1]
    have htraj_next : ∀ p ∈ A, traj (f p).1 u x₀ (j + 1) = p.2 := by
      intro ⟨τ, y⟩ hp
      have hq_def : traj τ u x₀ (j + 1) = stepPerm τ l (traj τ u x₀ j) := by simp [traj, hj_u, l]
      have h1 : traj (f ⟨τ, y⟩).1 u x₀ (j + 1) =
          stepPerm (twist τ l (traj τ u x₀ (j + 1)) y) l (traj (f ⟨τ, y⟩).1 u x₀ j) := by
        simp only [f, traj, hj_u, ↓reduceDIte, l]
      rw [h1, htraj_eq ⟨τ, y⟩ hp j le_rfl, stepPerm_twist_eq τ l l _ y rfl rfl,
        Equiv.Perm.mul_apply, ← hq_def, Equiv.swap_apply_left]
    have hf_maps : Set.MapsTo f (A : Set _) (B : Set _) := by
      intro ⟨τ, y⟩ hp
      have hp' : (⟨τ, y⟩ : Σ _ : Fin m → Equiv.Perm (Fin N), Fin N) ∈ A := hp
      have hp_mem := Finset.mem_sigma.mp hp'
      have hτnot : τ ∉ E (j + 1) := (Finset.mem_sdiff.mp hp_mem.1).2
      have hinj : Function.Injective fun k : Fin (j + 1) ↦ traj τ u x₀ k.1 :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp_mem.1).1).2
      have hy_not : y ∉ S j τ := (Finset.mem_sdiff.mp hp_mem.2).2
      have hS_eq : S j (f ⟨τ, y⟩).1 = S j τ := by
        ext z; simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, (htraj_eq ⟨τ, y⟩ hp' k.1 (Nat.lt_succ_iff.mp k.2)).symm.trans hk⟩,
          fun ⟨k, hk⟩ ↦ ⟨k, (htraj_eq ⟨τ, y⟩ hp' k.1 (Nat.lt_succ_iff.mp k.2)).trans hk⟩⟩
      have hq_mem : traj τ u x₀ (j + 1) ∈ S j τ := by
        have hnot_inj : ¬ Function.Injective fun k : Fin (j + 2) ↦ traj τ u x₀ k.1 :=
          fun h ↦ hτnot (Finset.mem_filter.mpr ⟨Finset.mem_univ τ, h⟩)
        simp only [Function.Injective, not_forall] at hnot_inj
        rcases hnot_inj with ⟨a, b, hab, hne_ab⟩
        by_cases ha : a.1 = j + 1
        · exact Finset.mem_image.mpr ⟨⟨b.1, by omega⟩, Finset.mem_univ _,
            hab.symm.trans (by rw [ha])⟩
        · by_cases hb : b.1 = j + 1
          · exact Finset.mem_image.mpr ⟨⟨a.1, by omega⟩, Finset.mem_univ _,
              hab.trans (by rw [hb])⟩
          · have hab' : (⟨a.1, by omega⟩ : Fin (j + 1)) = ⟨b.1, by omega⟩ := hinj hab
            exact False.elim (hne_ab (Fin.ext (congrArg (Fin.val : Fin (j + 1) → ℕ) hab')))
      have hf_mem : (f ⟨τ, y⟩).1 ∈ E (j + 1) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab ↦ ?_⟩
        dsimp only at hab
        by_cases ha : a.1 = j + 1
        · by_cases hb : b.1 = j + 1
          · exact Fin.ext (ha.trans hb.symm)
          · have hb' : b.1 < j + 1 := by omega
            have h1 : traj (f ⟨τ, y⟩).1 u x₀ a.1 = y := by rw [ha]; exact htraj_next ⟨τ, y⟩ hp'
            have h2 := htraj_eq ⟨τ, y⟩ hp' b.1 (Nat.lt_succ_iff.mp hb')
            exact absurd (Finset.mem_image.mpr ⟨⟨b.1, hb'⟩, Finset.mem_univ _,
              h2.symm.trans (hab.symm.trans h1)⟩) hy_not
        · by_cases hb : b.1 = j + 1
          · have ha' : a.1 < j + 1 := by omega
            have h1 : traj (f ⟨τ, y⟩).1 u x₀ b.1 = y := by rw [hb]; exact htraj_next ⟨τ, y⟩ hp'
            have h2 := htraj_eq ⟨τ, y⟩ hp' a.1 (Nat.lt_succ_iff.mp ha')
            exact absurd (Finset.mem_image.mpr ⟨⟨a.1, ha'⟩, Finset.mem_univ _,
              h2.symm.trans (hab.trans h1)⟩) hy_not
          · have ha' : a.1 < j + 1 := by omega
            have hb' : b.1 < j + 1 := by omega
            rw [htraj_eq ⟨τ, y⟩ hp' a.1 (Nat.lt_succ_iff.mp ha'),
              htraj_eq ⟨τ, y⟩ hp' b.1 (Nat.lt_succ_iff.mp hb')] at hab
            have hab' : (⟨a.1, ha'⟩ : Fin (j + 1)) = ⟨b.1, hb'⟩ := hinj hab
            exact Fin.ext (congrArg (Fin.val : Fin (j + 1) → ℕ) hab')
      exact Finset.mem_sigma.mpr ⟨hf_mem, hS_eq.symm ▸ hq_mem⟩
    have hf_inj : Set.InjOn f (A : Set _) := by
      intro ⟨τ₁, y₁⟩ h₁ ⟨τ₂, y₂⟩ h₂ hfeq
      have h1_eq : twist τ₁ l (traj τ₁ u x₀ (j + 1)) y₁ =
          twist τ₂ l (traj τ₂ u x₀ (j + 1)) y₂ := congrArg Sigma.fst hfeq
      have hq_eq : traj τ₁ u x₀ (j + 1) = traj τ₂ u x₀ (j + 1) := congrArg Sigma.snd hfeq
      have hy_eq : y₁ = y₂ := calc
        y₁ = traj (f ⟨τ₁, y₁⟩).1 u x₀ (j + 1) := (htraj_next ⟨τ₁, y₁⟩ h₁).symm
        _ = traj (f ⟨τ₂, y₂⟩).1 u x₀ (j + 1) := by rw [congrArg Sigma.fst hfeq]
        _ = y₂ := htraj_next ⟨τ₂, y₂⟩ h₂
      have hτ_eq : τ₁ = τ₂ := calc
        τ₁ = twist (twist τ₁ l (traj τ₁ u x₀ (j + 1)) y₁) l (traj τ₁ u x₀ (j + 1)) y₁ :=
          (twist_invol τ₁ l _ y₁).symm
        _ = twist (twist τ₂ l (traj τ₂ u x₀ (j + 1)) y₂) l (traj τ₂ u x₀ (j + 1)) y₂ := by
          rw [h1_eq, hq_eq, hy_eq]
        _ = τ₂ := twist_invol τ₂ l _ y₂
      subst hτ_eq; subst hy_eq; rfl
    have hcard_le := Finset.card_le_card_of_injOn f hf_maps hf_inj
    have hA_card : A.card = (E j \ E (j + 1)).card * (N - (j + 1)) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun τ hτ ↦ by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hS_card j τ (Finset.mem_sdiff.mp hτ).1], Finset.sum_const, smul_eq_mul]
    have hB_card : B.card = (E (j + 1)).card * (j + 1) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun τ' hτ' ↦ hS_card j τ' (hE_anti j hτ'),
        Finset.sum_const, smul_eq_mul]
    rw [hA_card, hB_card] at hcard_le; linarith
  have hfix_sub : (Finset.univ.filter fun τ : Fin m → Equiv.Perm (Fin N) ↦
      evalSignedWord τ w x₀ = x₀) ⊆ Finset.univ \ E w.length := fun τ hτ ↦ by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ τ, fun hmem ↦ ?_⟩
    have heq : traj τ u x₀ w.length = traj τ u x₀ 0 :=
      (traj_reverse_length τ x₀ w).trans (Finset.mem_filter.mp hτ).2
    have h0w := (Finset.mem_filter.mp hmem).2
      (a₁ := ⟨w.length, Nat.lt_succ_self w.length⟩) (a₂ := ⟨0, Nat.zero_lt_succ w.length⟩) heq
    exact (List.length_pos_iff.mpr hne).ne' (congrArg Fin.val h0w)
  have hE_le : ∀ j, (E (j + 1)).card ≤ (Nat.factorial N) ^ m := fun j ↦
    (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_perm])
  calc (N - w.length) *
        (Finset.univ.filter fun τ : Fin m → Equiv.Perm (Fin N) ↦ evalSignedWord τ w x₀ = x₀).card
      ≤ (N - w.length) * (Finset.univ \ E w.length).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card hfix_sub)
    _ ≤ (N - w.length) * ((Finset.range w.length).biUnion fun j ↦ E j \ E (j + 1)).card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card (sdiff_subset_biUnion_steps E hE0 w.length))
    _ ≤ (N - w.length) * ∑ j ∈ Finset.range w.length, (E j \ E (j + 1)).card :=
        Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range w.length, (N - w.length) * (E j \ E (j + 1)).card := Finset.mul_sum ..
    _ ≤ ∑ j ∈ Finset.range w.length, (N - (j + 1)) * (E j \ E (j + 1)).card :=
        Finset.sum_le_sum fun j hj ↦
          Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Finset.mem_range.mp hj) N)
    _ ≤ ∑ j ∈ Finset.range w.length, (j + 1) * (E (j + 1)).card :=
        Finset.sum_le_sum fun j hj ↦ hstep_bound j (Finset.mem_range.mp hj)
    _ ≤ ∑ _j ∈ Finset.range w.length, w.length * (Nat.factorial N) ^ m :=
        Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul (Finset.mem_range.mp hj) (hE_le j)
    _ = w.length * w.length * (Nat.factorial N) ^ m := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]

/-- **Random permutation reduced-word trace-sum bound**: for any nonempty reduced signed word `w`
of length `w.length < N` on `Fin m`, the sum of normalized permutation traces of
`evalSignedWord τ w` over all `τ : Fin m → Equiv.Perm (Fin N)` is at most
`(w.length ^ 2 / (N - w.length)) * (N!) ^ m`. -/
theorem sum_permTrace_evalSignedWord_le {m N : ℕ} {w : List (Fin m × Bool)}
    (hw : IsReducedSignedWord w) (hne : w ≠ []) (hLN : w.length < N) :
    (∑ τ : Fin m → Equiv.Perm (Fin N), (evalSignedWord τ w).permTrace) ≤
      ((w.length : ℝ) ^ 2 / ((N - w.length : ℕ) : ℝ)) * ((Nat.factorial N : ℝ) ^ m) := by
  classical
  have hN_pos : 0 < N := (List.length_pos_iff.mpr hne).trans hLN
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hdiff_pos : (0 : ℝ) < ((N - w.length : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hLN)
  have hswap : (∑ τ : Fin m → Equiv.Perm (Fin N),
      (Finset.univ.filter fun x : Fin N ↦ evalSignedWord τ w x = x).card) =
      ∑ x : Fin N,
        (Finset.univ.filter fun τ : Fin m → Equiv.Perm (Fin N) ↦
          evalSignedWord τ w x = x).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hnat : (N - w.length) * (∑ τ : Fin m → Equiv.Perm (Fin N),
      (Finset.univ.filter fun x : Fin N ↦ evalSignedWord τ w x = x).card) ≤
      N * (w.length * w.length * (Nat.factorial N) ^ m) := by
    rw [hswap, Finset.mul_sum]
    exact (Finset.sum_le_sum fun x _ ↦ card_fixedPoint_evalSignedWord_le hw hne x).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  have hreal : ((N - w.length : ℕ) : ℝ) * (∑ τ : Fin m → Equiv.Perm (Fin N),
      ((Finset.univ.filter fun x : Fin N ↦ evalSignedWord τ w x = x).card : ℝ)) ≤
      (N : ℝ) * ((w.length : ℝ) ^ 2 * ((Nat.factorial N : ℝ) ^ m)) := by
    have hcast : (((N - w.length) * (∑ τ : Fin m → Equiv.Perm (Fin N),
        (Finset.univ.filter fun x : Fin N ↦ evalSignedWord τ w x = x).card) : ℕ) : ℝ) ≤
        ((N * (w.length * w.length * (Nat.factorial N) ^ m) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast; simpa only [sq] using hcast
  have hsum_eq : (∑ τ : Fin m → Equiv.Perm (Fin N), (evalSignedWord τ w).permTrace) =
      (∑ τ : Fin m → Equiv.Perm (Fin N),
        ((Finset.univ.filter fun x : Fin N ↦ evalSignedWord τ w x = x).card : ℝ)) / (N : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun τ _ ↦ permTrace_fin_eq_card_fixed_div hN_pos _
  rw [hsum_eq, div_le_iff₀ hN_posR,
    show ((w.length : ℝ) ^ 2 / ((N - w.length : ℕ) : ℝ)) * ((Nat.factorial N : ℝ) ^ m) * (N : ℝ) =
      ((N : ℝ) * ((w.length : ℝ) ^ 2 * ((Nat.factorial N : ℝ) ^ m))) /
        ((N - w.length : ℕ) : ℝ) by ring,
    le_div_iff₀ hdiff_pos]
  linarith

end ReducedWordCounting

/-! ### 2. Fibered permutations and tile-lift approximate commutation -/

section TileLift

private def fiberPerm {d N : ℕ} (ψ : Fin d → Equiv.Perm (Fin N)) : Equiv.Perm (Fin (d * N)) :=
  let e : Equiv.Perm (Fin d × Fin N) :=
    { toFun := fun p ↦ (p.1, ψ p.1 p.2)
      invFun := fun p ↦ (p.1, (ψ p.1)⁻¹ p.2)
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }
  finProdFinEquiv.symm.trans (e.trans finProdFinEquiv)

private lemma fiberPerm_apply_finProdFinEquiv {d N : ℕ} (ψ : Fin d → Equiv.Perm (Fin N))
    (v : Fin d) (i : Fin N) :
    fiberPerm ψ (finProdFinEquiv (v, i)) = finProdFinEquiv (v, ψ v i) := by
  simp [fiberPerm]

private lemma fiberPerm_inv {d N : ℕ} (ψ : Fin d → Equiv.Perm (Fin N)) :
    (fiberPerm ψ)⁻¹ = fiberPerm (fun v ↦ (ψ v)⁻¹) := by
  refine Equiv.ext fun k ↦ ?_
  obtain ⟨⟨v, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  apply (fiberPerm ψ).injective
  simp [fiberPerm_apply_finProdFinEquiv]

private lemma fiberPerm_conj_finTensor_apply {d N : ℕ} (ψ : Fin d → Equiv.Perm (Fin N))
    (α : Equiv.Perm (Fin d)) (β : Equiv.Perm (Fin N)) (v : Fin d) (i : Fin N) :
    (fiberPerm ψ * finTensor α β * (fiberPerm ψ)⁻¹) (finProdFinEquiv (v, i)) =
      finProdFinEquiv (α v, (ψ (α v) * β * (ψ v)⁻¹) i) := by
  simp only [Equiv.Perm.mul_apply, fiberPerm_inv, fiberPerm_apply_finProdFinEquiv,
    finTensor_apply_finProdFinEquiv]

private lemma normHammingDist_conj_fiberPerm {d N : ℕ} (_hd : 0 < d)
    (ψ : Fin d → Equiv.Perm (Fin N)) (α : Equiv.Perm (Fin d)) (β γ : Equiv.Perm (Fin N)) :
    (fiberPerm ψ * finTensor α β * (fiberPerm ψ)⁻¹).normHammingDist (finTensor α γ) =
      (∑ v : Fin d, (ψ (α v) * β * (ψ v)⁻¹).normHammingDist γ) / (d : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty (Fin (d * 0)) := by simp
    simp [normHammingDist_of_isEmpty]
  · rw [normHammingDist_eq_filter_card_div, Fintype.card_fin]
    have hbij : (Finset.univ.filter fun k : Fin (d * N) ↦
          (fiberPerm ψ * finTensor α β * (fiberPerm ψ)⁻¹) k ≠ finTensor α γ k).card =
        (Finset.univ.filter fun p : Fin d × Fin N ↦
          (ψ (α p.1) * β * (ψ p.1)⁻¹) p.2 ≠ γ p.2).card := by
      refine Finset.card_bij (fun k _ ↦ finProdFinEquiv.symm k) (fun k hk ↦ ?_)
        (fun _ _ _ _ h ↦ finProdFinEquiv.symm.injective h)
        (fun p hp ↦ ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩)
      · obtain ⟨⟨v, i⟩, rfl⟩ := finProdFinEquiv.surjective k
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
          fiberPerm_conj_finTensor_apply, finTensor_apply_finProdFinEquiv, ne_eq,
          EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, true_and] using hk
      · rcases p with ⟨v, i⟩
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, fiberPerm_conj_finTensor_apply,
          finTensor_apply_finProdFinEquiv, ne_eq, EmbeddingLike.apply_eq_iff_eq,
          Prod.mk.injEq, true_and] using hp
    have hsplit : (Finset.univ.filter fun p : Fin d × Fin N ↦
          (ψ (α p.1) * β * (ψ p.1)⁻¹) p.2 ≠ γ p.2).card =
        ∑ v : Fin d, (Finset.univ.filter fun i : Fin N ↦
          (ψ (α v) * β * (ψ v)⁻¹) i ≠ γ i).card := by
      simp only [Finset.card_filter]; exact Fintype.sum_prod_type _
    rw [hbij, hsplit, Nat.cast_sum, Nat.cast_mul, mul_comm (d : ℝ), ← div_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [normHammingDist_eq_filter_card_div, Fintype.card_fin]

section QuasitilingLift

variable {d N m k : ℕ} {H : Type*} [Group H] {E : Fin k → Finset H} {F : Finset H} {δ : ℝ}
  {σ : H → Equiv.Perm (Fin d)} {idx : Fin m → Fin k} {c : Fin m → Fin d} {D' : Fin m → Finset H}

private def goodTileStep [DecidableEq H] (_hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (h : H) : Finset (Fin d) :=
  Finset.univ.biUnion fun t : Fin m ↦
    ((D' t).filter fun s ↦ h * s ∈ D' t).image fun s ↦ σ s (c t)

private lemma card_sdiff_goodTileStep_le [DecidableEq H]
    (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 1 / 2) {θ : ℝ} (hθ₀ : 0 ≤ θ) {h : H}
    (hbdy : ∀ r : Fin k, (((h • E r) \ E r).card : ℝ) ≤ θ * ((E r).card : ℝ)) :
    ((Finset.univ \ goodTileStep hQ h).card : ℝ) ≤
      ((Finset.univ \ hQ.coveredFinset).card : ℝ) + 2 * (δ + θ) * (d : ℝ) := by
  have hbad_tile : ∀ t : Fin m,
      (((D' t).filter fun s ↦ h * s ∉ D' t).card : ℝ) ≤ (δ + θ) * ((E (idx t)).card : ℝ) := by
    intro t
    have hmap_sub : ((D' t).filter fun s ↦ h * s ∉ D' t).map ⟨(h * ·), mul_right_injective h⟩ ⊆
        (E (idx t) \ D' t) ∪ ((h • E (idx t)) \ E (idx t)) := fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨s, hs, rfl⟩
      rcases Finset.mem_filter.mp hs with ⟨hsD, hhsnot⟩
      by_cases hmemE : h * s ∈ E (idx t)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hmemE, hhsnot⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
          ⟨Finset.mem_smul_finset.mpr ⟨s, hQ.2.2.1 t hsD, rfl⟩, hmemE⟩)
    have hnat : ((D' t).filter fun s ↦ h * s ∉ D' t).card ≤
        (E (idx t) \ D' t).card + ((h • E (idx t)) \ E (idx t)).card := by
      rw [← Finset.card_map ⟨(h * ·), mul_right_injective h⟩]
      exact (Finset.card_le_card hmap_sub).trans (Finset.card_union_le _ _)
    have hsdiff_E : ((E (idx t) \ D' t).card : ℝ) ≤ δ * ((E (idx t)).card : ℝ) := by
      have hsp : ((E (idx t) \ D' t).card : ℝ) + ((D' t).card : ℝ) = ((E (idx t)).card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card (hQ.2.2.1 t)
      linarith [hQ.2.2.2.1 t]
    have hreal : (((D' t).filter fun s ↦ h * s ∉ D' t).card : ℝ) ≤
        ((E (idx t) \ D' t).card : ℝ) + (((h • E (idx t)) \ E (idx t)).card : ℝ) := by
      exact_mod_cast hnat
    linarith [hbdy (idx t)]
  have hsum_E_le : ∑ t : Fin m, ((E (idx t)).card : ℝ) ≤ 2 * (d : ℝ) := by
    have h1 : (1 - δ) * ∑ t : Fin m, ((E (idx t)).card : ℝ) ≤ (hQ.coveredFinset.card : ℝ) := by
      rw [Finset.mul_sum, hQ.card_coveredFinset, Nat.cast_sum]
      exact Finset.sum_le_sum fun t _ ↦ hQ.2.2.2.1 t
    have h2 : (hQ.coveredFinset.card : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
    have hnn : 0 ≤ ∑ t : Fin m, ((E (idx t)).card : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  have hcompl_sub : Finset.univ \ goodTileStep hQ h ⊆ (Finset.univ \ hQ.coveredFinset) ∪
      Finset.univ.biUnion (fun t : Fin m ↦
        ((D' t).filter fun s ↦ h * s ∉ D' t).image fun s ↦ σ s (c t)) := fun v hv ↦ by
    have hvG := (Finset.mem_sdiff.mp hv).2
    by_cases hvW : v ∈ hQ.coveredFinset
    · rcases Finset.mem_biUnion.mp hvW with ⟨t, _, himg⟩
      rcases Finset.mem_image.mp himg with ⟨s, hsD, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hsD, fun hhs ↦ hvG
          (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t,
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hsD, hhs⟩)⟩)⟩)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvW⟩)
  have hreal : ((Finset.univ \ goodTileStep hQ h).card : ℝ) ≤
      ((Finset.univ \ hQ.coveredFinset).card : ℝ) +
      ∑ t : Fin m, (((D' t).filter fun s ↦ h * s ∉ D' t).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcompl_sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le)) _))
  have hsum_bad : ∑ t : Fin m, (((D' t).filter fun s ↦ h * s ∉ D' t).card : ℝ) ≤
      2 * (δ + θ) * (d : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ hbad_tile t).trans (by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hsum_E_le (by linarith)).trans_eq (by ring))
  linarith

private noncomputable def tileFiberFun (_hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) (v : Fin d) : Equiv.Perm (Fin N) :=
  let := Classical.propDecidable
  if hv : ∃ (t : Fin m) (s : H), s ∈ D' t ∧ σ s (c t) = v then τ hv.choose else 1

private lemma tileFiberFun_apply_tile (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) {t : Fin m} {s : H} (hs : s ∈ D' t) :
    tileFiberFun hQ τ (σ s (c t)) = τ t := by
  have hv : ∃ (t' : Fin m) (s' : H), s' ∈ D' t' ∧ σ s' (c t') = σ s (c t) := ⟨t, s, hs, rfl⟩
  rw [show tileFiberFun hQ τ (σ s (c t)) = τ hv.choose from dite_eq_left_of_eq_true (eq_true hv)]
  rw [(hQ.eq_and_eq_of_tile_eq hv.choose_spec.choose_spec.1 hs hv.choose_spec.choose_spec.2).1]

private lemma tileFiberFun_apply_notMem (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) {v : Fin d} (hv : v ∉ hQ.coveredFinset) :
    tileFiberFun hQ τ v = 1 := by
  have hnot : ¬ ∃ (t : Fin m) (s : H), s ∈ D' t ∧ σ s (c t) = v := by
    rintro ⟨t, s, hs, rfl⟩
    exact hv (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ hs⟩)
  exact dite_eq_right_of_eq_false (eq_false hnot)

/-- Given a multiscale quasitiling `hQ` of `Fin d` under `σ` and a family of fiber permutations
`τ : Fin m → Equiv.Perm (Fin N)`, `tileLift hQ τ` is the permutation of `Fin (d * N)` acting via
`finProdFinEquiv` as `(v, i) ↦ (v, τ t i)` on each tile `v = σ s (c t)` (`s ∈ D' t`) and as the
identity `(v, i) ↦ (v, i)` outside `hQ.coveredFinset`. -/
noncomputable def tileLift (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) : Equiv.Perm (Fin (d * N)) :=
  fiberPerm (tileFiberFun hQ τ)

/-- Action of `Equiv.Perm.tileLift` on a covered tile vertex `v = σ s (c t)` with `s ∈ D' t`. -/
theorem tileLift_apply_tile (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) {t : Fin m} {s : H} (hs : s ∈ D' t) (i : Fin N) :
    tileLift hQ τ (finProdFinEquiv (σ s (c t), i)) = finProdFinEquiv (σ s (c t), τ t i) := by
  simp only [tileLift, fiberPerm_apply_finProdFinEquiv, tileFiberFun_apply_tile hQ τ hs]

/-- Action of `Equiv.Perm.tileLift` on an uncovered vertex `v ∉ hQ.coveredFinset`. -/
theorem tileLift_apply_notMem (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) {v : Fin d} (hv : v ∉ hQ.coveredFinset) (i : Fin N) :
    tileLift hQ τ (finProdFinEquiv (v, i)) = finProdFinEquiv (v, i) := by
  simp only [tileLift, fiberPerm_apply_finProdFinEquiv, tileFiberFun_apply_notMem hQ τ hv,
    Equiv.Perm.coe_one, id_eq]

/-- Lifting the trivial fiber permutation on every tile yields the identity permutation. -/
@[simp]
theorem tileLift_one (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D') :
    tileLift hQ (fun _ : Fin m ↦ (1 : Equiv.Perm (Fin N))) = 1 := by
  ext x; obtain ⟨⟨v, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  by_cases hv : v ∈ hQ.coveredFinset
  · rcases Finset.mem_biUnion.mp hv with ⟨t, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
    simp [tileLift_apply_tile hQ _ hs]
  · simp [tileLift_apply_notMem hQ _ hv]

/-- `Equiv.Perm.tileLift` is multiplicative in the tile-permutation tuple `τ`. -/
@[simp]
theorem tileLift_mul (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ₁ τ₂ : Fin m → Equiv.Perm (Fin N)) :
    tileLift hQ (fun t ↦ τ₁ t * τ₂ t) = tileLift hQ τ₁ * tileLift hQ τ₂ := by
  ext x; obtain ⟨⟨v, i⟩, rfl⟩ := finProdFinEquiv.surjective x
  by_cases hv : v ∈ hQ.coveredFinset
  · rcases Finset.mem_biUnion.mp hv with ⟨t, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨s, hs, rfl⟩
    simp [Equiv.Perm.mul_apply, tileLift_apply_tile hQ _ hs]
  · simp [Equiv.Perm.mul_apply, tileLift_apply_notMem hQ _ hv]

/-- Inversion compatibility of `Equiv.Perm.tileLift`. -/
@[simp]
theorem tileLift_inv (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (τ : Fin m → Equiv.Perm (Fin N)) :
    (tileLift hQ τ)⁻¹ = tileLift hQ (fun t ↦ (τ t)⁻¹) :=
  (eq_inv_of_mul_eq_one_right (by rw [← tileLift_mul]; simp [tileLift_one (N := N) hQ])).symm

/-- **Tile-lift approximate commutation**: if `h ∈ F`, `0 < d`, `0 ≤ δ ≤ 1 / 2`, `0 ≤ θ`, the
uncovered fraction is at most `γ`, and each shape `E r` satisfies
`#((h • E r) \ E r) ≤ θ * #(E r)`, then `tileLift hQ τ` commutes with `(σ h).finAmplify N` up to
normalized Hamming distance `γ + 2 * (δ + θ)`. -/
theorem normHammingDist_conj_tileLift_le [DecidableEq H]
    (hQ : Dynamics.IsSoficQuasitiling E F δ σ idx c D')
    (hd : 0 < d) (hδ₀ : 0 ≤ δ) (hδ₂ : δ ≤ 1 / 2) {θ γ : ℝ} (hθ₀ : 0 ≤ θ)
    (hcov : ((Finset.univ \ hQ.coveredFinset).card : ℝ) ≤ γ * (d : ℝ))
    {h : H} (hh : h ∈ F)
    (hbdy : ∀ r : Fin k, (((h • E r) \ E r).card : ℝ) ≤ θ * ((E r).card : ℝ))
    (τ : Fin m → Equiv.Perm (Fin N)) :
    (tileLift hQ τ * (σ h).finAmplify N * (tileLift hQ τ)⁻¹).normHammingDist
        ((σ h).finAmplify N) ≤ γ + 2 * (δ + θ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hamp : (σ h).finAmplify N = finTensor (σ h) (1 : Equiv.Perm (Fin N)) := rfl
  rw [hamp, tileLift, normHammingDist_conj_fiberPerm hd]
  let G_set : Finset (Fin d) := goodTileStep hQ h
  have hzero : ∀ v ∈ G_set,
      (tileFiberFun hQ τ (σ h v) * 1 * (tileFiberFun hQ τ v)⁻¹).normHammingDist 1 = 0 := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨t, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨s, hsf, rfl⟩
    rcases Finset.mem_filter.mp hsf with ⟨hsD, hhsD⟩
    have hc_good := (Dynamics.mem_soficGoodSet_iff.mp (hQ.1 t)).2.2 (idx t) h hh s (hQ.2.2.1 t hsD)
    rw [hc_good, tileFiberFun_apply_tile hQ τ hhsD, tileFiberFun_apply_tile hQ τ hsD,
      mul_one, mul_inv_cancel, normHammingDist_self]
  have hsum_le : ∑ v : Fin d,
      (tileFiberFun hQ τ (σ h v) * 1 * (tileFiberFun hQ τ v)⁻¹).normHammingDist 1 ≤
      ((Finset.univ \ G_set).card : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ G_set), Finset.sum_eq_zero hzero, add_zero]
    exact (Finset.sum_le_sum fun _ _ ↦ normHammingDist_le_one _ _).trans_eq (by simp)
  have hbad := card_sdiff_goodTileStep_le hQ hδ₀ hδ₂ hθ₀ hbdy
  rw [div_le_iff₀ hd_pos]; linarith

end QuasitilingLift

end TileLift

end Equiv.Perm

/-! ### 3. Good-set lower bound and Elek–Szabó approximate conjugacy -/

namespace Group

section GoodSetAndConjugacy

/-- **Uniform good-center lower bound**: for any finite family of shapes `E : Fin k → Finset H`,
finite set `F : Finset H`, and `δ > 0`, there exist `F' : Finset H` and `η > 0` such that every
`(F', η)`-sofic approximation `σ : H → Equiv.Perm (Fin d)` has at most `δ * d` bad centers outside
`Dynamics.soficGoodSet E F σ`. -/
theorem exists_isSoficApprox_card_sdiff_soficGoodSet_le {H : Type*} [Group H]
    {k : ℕ} (E : Fin k → Finset H) (F : Finset H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (F' : Finset H) (η : ℝ), 0 < η ∧
      ∀ {d : ℕ} {σ : H → Equiv.Perm (Fin d)}, Group.IsSoficApprox F' η σ →
        ((Finset.univ \ Dynamics.soficGoodSet E F σ).card : ℝ) ≤ δ * (d : ℝ) := by
  classical
  let E_all : Finset H := Finset.univ.biUnion E
  let F' : Finset H := F ∪ E_all ∪ E_all.biUnion fun a ↦ E_all.image fun b ↦ a⁻¹ * b
  let P₁ : Finset (Fin k × (H × H)) :=
    Finset.univ.biUnion fun r ↦ (E r).offDiag.map ⟨fun p ↦ (r, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let P₂ : Finset ((Fin k × Fin k) × (H × H)) :=
    ((Finset.univ ×ˢ Finset.univ).filter fun q : Fin k × Fin k ↦ q.2 < q.1).biUnion fun q ↦
      (E q.2 ×ˢ E q.1).map ⟨fun p ↦ (q, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let P₃ : Finset (Fin k × (H × H)) :=
    Finset.univ.biUnion fun r ↦ (F ×ˢ E r).map ⟨fun p ↦ (r, p), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let M : ℝ := (2 * P₁.card + P₂.card + P₃.card + 1 : ℕ)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let η : ℝ := δ / M
  refine ⟨F', η, div_pos hδ hM_pos, fun {d} {σ} hσ ↦ ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hσ.1
  have hmem_E : ∀ r (s : H), s ∈ E r → s ∈ F' := fun r s hs ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, hs⟩))
  have hmem_im : ∀ r₁ r₂ (a b : H), a ∈ E r₁ → b ∈ E r₂ → a⁻¹ * b ∈ F' := fun r₁ r₂ a b ha hb ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨a, Finset.mem_biUnion.mpr ⟨r₁, Finset.mem_univ r₁, ha⟩,
        Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨r₂, Finset.mem_univ r₂, hb⟩)⟩)
  have hsub : Finset.univ \ Dynamics.soficGoodSet E F σ ⊆
      (P₁.biUnion fun x ↦ Finset.univ.filter fun c ↦ σ x.2.1 c = σ x.2.2 c) ∪
      (P₂.biUnion fun x ↦ Finset.univ.filter fun c ↦
        σ (x.2.1 * (x.2.1⁻¹ * x.2.2)) c ≠ (σ x.2.1 * σ (x.2.1⁻¹ * x.2.2)) c) ∪
      (P₃.biUnion fun x ↦ Finset.univ.filter fun c ↦
        σ (x.2.1 * x.2.2) c ≠ (σ x.2.1 * σ x.2.2) c) := fun c hc ↦ by
    have hnot : c ∉ Dynamics.soficGoodSet E F σ := (Finset.mem_sdiff.mp hc).2
    rw [Dynamics.mem_soficGoodSet_iff] at hnot
    by_contra hall; simp only [Finset.mem_union, not_or] at hall
    rcases hall with ⟨⟨h1, h2⟩, h3⟩
    refine hnot ⟨fun r s hs t ht heq ↦ by_contra fun hne ↦ h1
      (Finset.mem_biUnion.mpr ⟨(r, (s, t)), Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
        Finset.mem_map.mpr ⟨(s, t), Finset.mem_offDiag.mpr ⟨hs, ht, hne⟩, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, heq⟩⟩),
      fun r j hjr e₁ he₁ e₂ he₂ ↦ ?_, fun r f hf s hs ↦ ?_⟩
    · have hgood : σ (e₁ * (e₁⁻¹ * e₂)) c = (σ e₁ * σ (e₁⁻¹ * e₂)) c := by_contra fun hbad ↦ h2
        (Finset.mem_biUnion.mpr ⟨((r, j), (e₁, e₂)), Finset.mem_biUnion.mpr ⟨(r, j),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hjr⟩, Finset.mem_map.mpr ⟨(e₁, e₂), Finset.mem_product.mpr ⟨he₁, he₂⟩, rfl⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbad⟩⟩)
      rw [mul_inv_cancel_left] at hgood
      exact (Equiv.symm_apply_eq (σ e₁)).mpr hgood
    · exact (by_contra fun hbad ↦ h3 (Finset.mem_biUnion.mpr ⟨(r, (f, s)),
        Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_map.mpr ⟨(f, s), Finset.mem_product.mpr ⟨hf, hs⟩, rfl⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, hbad⟩⟩) :
        σ (f * s) c = (σ f * σ s) c).symm
  have hmul_lt : ∀ {a b : H}, a ∈ F' → b ∈ F' →
      ((Finset.univ.filter fun c : Fin d ↦ σ (a * b) c ≠ (σ a * σ b) c).card : ℝ) <
        η * (d : ℝ) := fun ha hb ↦ by
    have hdist := hσ.normHammingDist_lt ha hb
    rwa [Equiv.Perm.normHammingDist_comm, Equiv.Perm.normHammingDist_eq_filter_card_div,
      Fintype.card_fin, div_lt_iff₀ hd_pos] at hdist
  have hsum1 : ∑ x ∈ P₁, ((Finset.univ.filter fun c : Fin d ↦ σ x.2.1 c = σ x.2.2 c).card : ℝ) ≤
      (2 * P₁.card : ℕ) * (η * (d : ℝ)) := by
    refine (Finset.sum_le_sum (g := fun _ ↦ 2 * (η * (d : ℝ))) fun x hx ↦ ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring)
    rcases Finset.mem_biUnion.mp hx with ⟨r, _, hmap⟩
    rcases Finset.mem_map.mp hmap with ⟨⟨s, t⟩, hst, rfl⟩
    rcases Finset.mem_offDiag.mp hst with ⟨hs, ht, hne⟩
    change ((Finset.univ.filter fun c : Fin d ↦ σ s c = σ t c).card : ℝ) ≤ 2 * (η * (d : ℝ))
    have hsub1 : (Finset.univ.filter fun c : Fin d ↦ σ s c = σ t c) ⊆
        (Finset.univ.filter fun c : Fin d ↦ σ (s * (s⁻¹ * t)) c ≠ (σ s * σ (s⁻¹ * t)) c) ∪
        (Finset.univ.filter fun c : Fin d ↦ σ (s⁻¹ * t) c = c) := fun c hc ↦ by
      by_cases hmul : σ (s * (s⁻¹ * t)) c = (σ s * σ (s⁻¹ * t)) c
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩)
        rw [mul_inv_cancel_left] at hmul
        exact ((σ s).injective ((Finset.mem_filter.mp hc).2.trans hmul)).symm
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hmul⟩)
    have hcard_le : ((Finset.univ.filter fun c : Fin d ↦ σ s c = σ t c).card : ℝ) ≤
        ((Finset.univ.filter fun c : Fin d ↦
          σ (s * (s⁻¹ * t)) c ≠ (σ s * σ (s⁻¹ * t)) c).card : ℝ) +
        ((Finset.univ.filter fun c : Fin d ↦ σ (s⁻¹ * t) c = c).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
    have h1 := hmul_lt (hmem_E r s hs) (hmem_im r r s t hs ht)
    have h2 := hσ.2.2.2 (s⁻¹ * t) (hmem_im r r s t hs ht) (fun h0 ↦ hne (inv_mul_eq_one.mp h0))
    rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hσ.1, div_lt_iff₀ hd_pos] at h2
    linarith
  have hsum2 : ∑ x ∈ P₂, ((Finset.univ.filter fun c : Fin d ↦
      σ (x.2.1 * (x.2.1⁻¹ * x.2.2)) c ≠ (σ x.2.1 * σ (x.2.1⁻¹ * x.2.2)) c).card : ℝ) ≤
      (P₂.card : ℝ) * (η * (d : ℝ)) := by
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases Finset.mem_biUnion.mp hx with ⟨⟨r, j⟩, _, hmap⟩
    rcases Finset.mem_map.mp hmap with ⟨⟨e₁, e₂⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨he₁, he₂⟩
    exact (hmul_lt (hmem_E j e₁ he₁) (hmem_im j r e₁ e₂ he₁ he₂)).le
  have hsum3 : ∑ x ∈ P₃, ((Finset.univ.filter fun c : Fin d ↦
      σ (x.2.1 * x.2.2) c ≠ (σ x.2.1 * σ x.2.2) c).card : ℝ) ≤
      (P₃.card : ℝ) * (η * (d : ℝ)) := by
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    rcases Finset.mem_biUnion.mp hx with ⟨r, _, hmap⟩
    rcases Finset.mem_map.mp hmap with ⟨⟨f, s⟩, hp, rfl⟩
    rcases Finset.mem_product.mp hp with ⟨hf, hs⟩
    exact (hmul_lt (Finset.mem_union_left _ (Finset.mem_union_left _ hf)) (hmem_E r s hs)).le
  have hcard_real : ((Finset.univ \ Dynamics.soficGoodSet E F σ).card : ℝ) ≤
      (2 * P₁.card + P₂.card + P₃.card : ℕ) * (η * (d : ℝ)) := by
    have hcast : ((Finset.univ \ Dynamics.soficGoodSet E F σ).card : ℝ) ≤
        (∑ x ∈ P₁, ((Finset.univ.filter fun c ↦ σ x.2.1 c = σ x.2.2 c).card : ℝ)) +
        (∑ x ∈ P₂, ((Finset.univ.filter fun c ↦
          σ (x.2.1 * (x.2.1⁻¹ * x.2.2)) c ≠ (σ x.2.1 * σ (x.2.1⁻¹ * x.2.2)) c).card : ℝ)) +
        (∑ x ∈ P₃, ((Finset.univ.filter fun c ↦
          σ (x.2.1 * x.2.2) c ≠ (σ x.2.1 * σ x.2.2) c).card : ℝ)) := by
      exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
        ((Nat.add_le_add_right (Finset.card_union_le _ _) _).trans
          (Nat.add_le_add (Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le)
            Finset.card_biUnion_le)))
    push_cast at hsum1 ⊢; linarith
  have hcoeff : ((2 * P₁.card + P₂.card + P₃.card : ℕ) : ℝ) ≤ M := by
    dsimp [M]; push_cast; linarith
  calc ((Finset.univ \ Dynamics.soficGoodSet E F σ).card : ℝ)
      ≤ ((2 * P₁.card + P₂.card + P₃.card : ℕ) : ℝ) * (η * (d : ℝ)) := hcard_real
    _ ≤ M * (η * (d : ℝ)) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = δ * (d : ℝ) := by dsimp [η]; field_simp [hM_pos.ne']

private lemma isSoficApprox_mono {H : Type*} [Group H] {F₀ F : Finset H} {η η₀ : ℝ} {d : ℕ}
    {σ : H → Equiv.Perm (Fin d)} (hσ : Group.IsSoficApprox F η σ) (hF : F₀ ⊆ F) (hη : η ≤ η₀) :
    Group.IsSoficApprox F₀ η₀ σ :=
  ⟨hσ.1, hσ.2.1, fun g hg h hh ↦ (hσ.2.2.1 g (hF hg) h (hF hh)).trans_le hη,
    fun g hg hne ↦ (hσ.2.2.2 g (hF hg) hne).trans_le hη⟩

private lemma sum_geom_inv_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8) (k : ℕ) :
    (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) ≤ 2 / δ := by
  have hr_gt : 1 < 1 + 3 * δ / 4 := by linarith
  have ha_pos : 0 < (1 + 3 * δ / 4)⁻¹ := inv_pos.mpr (zero_lt_one.trans hr_gt)
  have ha_lt : (1 + 3 * δ / 4)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt
  have hsum : ∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s =
      ∑ s ∈ Finset.range k, ((1 + 3 * δ / 4)⁻¹) ^ s :=
    Finset.sum_congr rfl fun s _ ↦ by rw [one_div, inv_pow]
  rw [hsum, geom_sum_eq ha_lt.ne]
  have hden_pos : 0 < 1 - (1 + 3 * δ / 4)⁻¹ := sub_pos.mpr ha_lt
  have hrew : (((1 + 3 * δ / 4)⁻¹) ^ k - 1) / ((1 + 3 * δ / 4)⁻¹ - 1) =
      (1 - ((1 + 3 * δ / 4)⁻¹) ^ k) / (1 - (1 + 3 * δ / 4)⁻¹) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hrew]
  have hnum : 1 - ((1 + 3 * δ / 4)⁻¹) ^ k ≤ 1 := by linarith [pow_nonneg ha_pos.le k]
  refine (div_le_div_of_nonneg_right hnum hden_pos.le).trans ?_
  rw [div_le_div_iff₀ hden_pos hδ₀]
  have hinv_eq : (1 + 3 * δ / 4) * (1 - (1 + 3 * δ / 4)⁻¹) = 3 * δ / 4 := by
    field_simp [(zero_lt_one.trans hr_gt).ne']; ring
  nlinarith

private noncomputable def orbitFiberFun {d₁ d₂ m k : ℕ} {H : Type*} [Group H]
    {E : Fin k → Finset H} {F : Finset H} {δ : ℝ} {σ₁ : H → Equiv.Perm (Fin d₁)}
    {idx : Fin m → Fin k} {c : Fin m → Fin d₁} {D' : Fin m → Finset H}
    (_hQ : Dynamics.IsSoficQuasitiling E F δ σ₁ idx c D')
    (σ₂ : H → Equiv.Perm (Fin d₂)) (v : Fin d₁) : Equiv.Perm (Fin d₂) :=
  let := Classical.propDecidable
  if hv : ∃ (t : Fin m) (s : H), s ∈ D' t ∧ σ₁ s (c t) = v then σ₂ hv.choose_spec.choose else 1

private lemma orbitFiberFun_apply_tile {d₁ d₂ m k : ℕ} {H : Type*} [Group H]
    {E : Fin k → Finset H} {F : Finset H} {δ : ℝ} {σ₁ : H → Equiv.Perm (Fin d₁)}
    {idx : Fin m → Fin k} {c : Fin m → Fin d₁} {D' : Fin m → Finset H}
    (hQ : Dynamics.IsSoficQuasitiling E F δ σ₁ idx c D')
    (σ₂ : H → Equiv.Perm (Fin d₂)) {t : Fin m} {s : H} (hs : s ∈ D' t) :
    orbitFiberFun hQ σ₂ (σ₁ s (c t)) = σ₂ s := by
  have hv : ∃ (t' : Fin m) (s' : H), s' ∈ D' t' ∧ σ₁ s' (c t') = σ₁ s (c t) := ⟨t, s, hs, rfl⟩
  rw [show orbitFiberFun hQ σ₂ (σ₁ s (c t)) = σ₂ hv.choose_spec.choose from
    dite_eq_left_of_eq_true (eq_true hv)]
  rw [(hQ.eq_and_eq_of_tile_eq hv.choose_spec.choose_spec.1 hs hv.choose_spec.choose_spec.2).2]

private lemma exists_conj_to_finTensor_lt {H : Type*} [Group H] [DecidableEq H]
    {K : Finset H} {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₈ : δ ≤ 1 / 8) (hδε : δ ≤ ε / 25)
    {k : ℕ} (hk : 1 / (1 + 3 * δ / 4) ^ k < δ)
    {E : Fin k → Finset H} (hE_ne : ∀ r, (E r).Nonempty)
    (hE_K : ∀ r, ∀ f ∈ K, (((f • E r) \ E r).card : ℝ) ≤ δ * ((E r).card : ℝ))
    (hE_nest : ∀ r j : Fin k, j < r →
      ((((E j)⁻¹ * E r) \ E r).card : ℝ) ≤ (δ ^ 2 / 2) * ((E r).card : ℝ))
    {F : Finset H} (hKF : K ⊆ F) (hEF : ∀ r, E r ⊆ F) {η : ℝ} (hηδ : η ≤ δ)
    {d₁ d₂ : ℕ} {σ₁ : H → Equiv.Perm (Fin d₁)} {σ₂ : H → Equiv.Perm (Fin d₂)}
    (hσ₁ : Group.IsSoficApprox F η σ₁) (hσ₂ : Group.IsSoficApprox F η σ₂)
    (hgood₁ : ((Finset.univ \ Dynamics.soficGoodSet E K σ₁).card : ℝ) ≤ δ ^ 2 * (d₁ : ℝ)) :
    ∃ Φ : Equiv.Perm (Fin (d₁ * d₂)),
      ∀ h ∈ K,
        (Φ * Equiv.Perm.finTensor (σ₁ h) (1 : Equiv.Perm (Fin d₂)) * Φ⁻¹).normHammingDist
          (Equiv.Perm.finTensor (σ₁ h) (σ₂ h)) < ε / 2 := by
  obtain ⟨W, m, idx, c, D', hQ, hWD, _, hW_bound⟩ :=
    Dynamics.exists_isSoficQuasitiling E K hδ₀ hδ₈ hE_ne hE_nest σ₁
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := Nat.cast_pos.mpr hσ₁.1
  have huncov : ((Finset.univ \ hQ.coveredFinset).card : ℝ) ≤ 5 * δ * (d₁ : ℝ) := by
    rw [show hQ.coveredFinset = W from hWD.symm]
    have h1 : (d₁ : ℝ) / (1 + 3 * δ / 4) ^ k ≤ δ * (d₁ : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hk.le hd₁_pos.le
    have h2 : (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) *
        (δ ^ 2 * (d₁ : ℝ) + ((Finset.univ \ Dynamics.soficGoodSet E K σ₁).card : ℝ)) ≤
        4 * δ * (d₁ : ℝ) := by
      have hsum_nn : 0 ≤ ∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      calc (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) *
            (δ ^ 2 * (d₁ : ℝ) + ((Finset.univ \ Dynamics.soficGoodSet E K σ₁).card : ℝ))
          ≤ (∑ s ∈ Finset.range k, 1 / (1 + 3 * δ / 4) ^ s) * (2 * δ ^ 2 * (d₁ : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hsum_nn
        _ ≤ (2 / δ) * (2 * δ ^ 2 * (d₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right (sum_geom_inv_le hδ₀ hδ₈ k) (by positivity)
        _ = 4 * δ * (d₁ : ℝ) := by field_simp [hδ₀.ne']; ring
    linarith
  let ψ : Fin d₁ → Equiv.Perm (Fin d₂) := orbitFiberFun hQ σ₂
  refine ⟨Equiv.Perm.fiberPerm ψ, fun h hh ↦ ?_⟩
  rw [Equiv.Perm.normHammingDist_conj_fiberPerm hσ₁.1]
  let G_set : Finset (Fin d₁) := Equiv.Perm.goodTileStep hQ h
  have hgood_term : ∀ v ∈ G_set,
      (ψ (σ₁ h v) * 1 * (ψ v)⁻¹).normHammingDist (σ₂ h) ≤ η := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨t, _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨s, hsf, rfl⟩
    rcases Finset.mem_filter.mp hsf with ⟨hsD, hhsD⟩
    have hc_good := (Dynamics.mem_soficGoodSet_iff.mp (hQ.1 t)).2.2 (idx t) h hh s (hQ.2.2.1 t hsD)
    dsimp only [ψ]
    rw [hc_good, orbitFiberFun_apply_tile hQ σ₂ hhsD, orbitFiberFun_apply_tile hQ σ₂ hsD, mul_one,
      ← Equiv.Perm.normHammingDist_mul_right _ _ (σ₂ s), mul_assoc, inv_mul_cancel, mul_one,
      Equiv.Perm.normHammingDist_comm]
    exact (hσ₂.normHammingDist_lt (hKF hh) (hEF (idx t) (hQ.2.2.1 t hsD))).le
  have hsum_le : ∑ v : Fin d₁, (ψ (σ₁ h v) * 1 * (ψ v)⁻¹).normHammingDist (σ₂ h) ≤
      (d₁ : ℝ) * η + ((Finset.univ \ G_set).card : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ G_set)]
    have hη_nn : 0 ≤ η := (Equiv.Perm.normHammingDist_nonneg _ _).trans_lt
      (hσ₂.normHammingDist_lt (hKF hh) (hKF hh)) |>.le
    have h1 : ∑ v ∈ G_set, (ψ (σ₁ h v) * 1 * (ψ v)⁻¹).normHammingDist (σ₂ h) ≤ (d₁ : ℝ) * η :=
      (Finset.sum_le_sum hgood_term).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_univ G_set).trans_eq (Fintype.card_fin d₁)) hη_nn)
    have h2 : ∑ v ∈ Finset.univ \ G_set,
        (ψ (σ₁ h v) * 1 * (ψ v)⁻¹).normHammingDist (σ₂ h) ≤ ((Finset.univ \ G_set).card : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ Equiv.Perm.normHammingDist_le_one _ _).trans_eq (by simp)
    linarith
  have hbad := Equiv.Perm.card_sdiff_goodTileStep_le hQ hδ₀.le (by linarith) hδ₀.le
    (fun r ↦ hE_K r h hh)
  rw [div_lt_iff₀ hd₁_pos]; nlinarith

private def swapFinProd (d₁ d₂ : ℕ) : Fin (d₁ * d₂) ≃ Fin (d₂ * d₁) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin d₁) (Fin d₂)).trans finProdFinEquiv)

private lemma permCongr_swapFinProd_symm_finTensor {d₁ d₂ : ℕ}
    (β : Equiv.Perm (Fin d₂)) (α : Equiv.Perm (Fin d₁)) :
    (swapFinProd d₁ d₂).symm.permCongr (Equiv.Perm.finTensor β α) =
      Equiv.Perm.finTensor α β := by
  ext x; obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective x
  simp [swapFinProd, Equiv.permCongr_apply]

/-- **Elek–Szabó approximate conjugacy theorem (2011, Theorem 2)**: if a group `H` admits Følner
sets (`TauCeti.HasFoelnerSets H`), then for every finite `K : Finset H` and `ε > 0`, there exist
`F : Finset H` and `η > 0` such that any two `(F, η)`-sofic approximations
`σ₁ : H → Equiv.Perm (Fin d₁)` and `σ₂ : H → Equiv.Perm (Fin d₂)` admit a conjugating permutation
`u : Equiv.Perm (Fin (d₁ * d₂))` with
`d_H(u * (1 ⊗ σ₂ h) * u⁻¹, σ₁ h ⊗ 1) < ε` for all `h ∈ K`. -/
theorem exists_conj_normHammingDist_lt_of_hasFoelnerSets {H : Type*} [Group H]
    (hH : TauCeti.HasFoelnerSets H) (K : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset H) (η : ℝ), 0 < η ∧
      ∀ {d₁ d₂ : ℕ} {σ₁ : H → Equiv.Perm (Fin d₁)} {σ₂ : H → Equiv.Perm (Fin d₂)},
        Group.IsSoficApprox F η σ₁ → Group.IsSoficApprox F η σ₂ →
        ∃ u : Equiv.Perm (Fin (d₁ * d₂)),
          ∀ h ∈ K,
            (u * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) * u⁻¹).normHammingDist
              (Equiv.Perm.finTensor (σ₁ h) (1 : Equiv.Perm (Fin d₂))) < ε := by
  classical
  let δ : ℝ := min (ε / 25) (1 / 8)
  have hδ₀ : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨k, hk_pow⟩ := exists_pow_lt_of_lt_one hδ₀
    (inv_lt_one_of_one_lt₀ (by linarith : 1 < 1 + 3 * δ / 4))
  have hk : 1 / (1 + 3 * δ / 4) ^ k < δ := by rwa [one_div, ← inv_pow]
  obtain ⟨E, hE_inv, hE_K, hE_nest⟩ :=
    Group.exists_nested_isFolnerInvariant hH K K hδ₀ (by positivity : 0 < δ ^ 2 / 2) k
  obtain ⟨F₀, η₀, hη₀_pos, hgood⟩ :=
    exists_isSoficApprox_card_sdiff_soficGoodSet_le E K (δ := δ ^ 2) (sq_pos_of_pos hδ₀)
  let F : Finset H := F₀ ∪ K ∪ Finset.univ.biUnion E
  let η : ℝ := min η₀ δ
  refine ⟨F, η, lt_min hη₀_pos hδ₀, fun {d₁ d₂} {σ₁ σ₂} hσ₁ hσ₂ ↦ ?_⟩
  have hF₀F : F₀ ⊆ F := Finset.subset_union_left.trans Finset.subset_union_left
  have hKF : K ⊆ F := Finset.subset_union_right.trans Finset.subset_union_left
  have hEF : ∀ r, E r ⊆ F := fun r ↦
    (Finset.subset_biUnion_of_mem E (Finset.mem_univ r)).trans Finset.subset_union_right
  have hE_ne : ∀ r, (E r).Nonempty := fun r ↦ (hE_inv r).nonempty
  obtain ⟨Φ₁, hΦ₁⟩ := exists_conj_to_finTensor_lt hε hδ₀ (min_le_right _ _) (min_le_left _ _) hk
    hE_ne hE_K hE_nest hKF hEF (min_le_right _ _) hσ₁ hσ₂
    (hgood (isSoficApprox_mono hσ₁ hF₀F (min_le_left _ _)))
  obtain ⟨Φ₂', hΦ₂'⟩ := exists_conj_to_finTensor_lt hε hδ₀ (min_le_right _ _) (min_le_left _ _) hk
    hE_ne hE_K hE_nest hKF hEF (min_le_right _ _) hσ₂ hσ₁
    (hgood (isSoficApprox_mono hσ₂ hF₀F (min_le_left _ _)))
  let Φ₂ : Equiv.Perm (Fin (d₁ * d₂)) := (swapFinProd d₁ d₂).symm.permCongr Φ₂'
  have hΦ₂ : ∀ h ∈ K,
      (Φ₂ * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) * Φ₂⁻¹).normHammingDist
        (Equiv.Perm.finTensor (σ₁ h) (σ₂ h)) < ε / 2 := by
    intro h hh
    have hconj : Φ₂ * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) * Φ₂⁻¹ =
        (swapFinProd d₁ d₂).symm.permCongr
          (Φ₂' * Equiv.Perm.finTensor (σ₂ h) (1 : Equiv.Perm (Fin d₁)) * Φ₂'⁻¹) := by
      dsimp only [Φ₂]
      have hinv : ((swapFinProd d₁ d₂).symm.permCongr Φ₂')⁻¹ =
          (swapFinProd d₁ d₂).symm.permCongr Φ₂'⁻¹ := by
        ext x; simp [Equiv.permCongr_def, Equiv.Perm.inv_def]
      rw [← permCongr_swapFinProd_symm_finTensor (σ₂ h) 1,
        ← Equiv.permCongr_mul, hinv, ← Equiv.permCongr_mul]
    rw [hconj, ← permCongr_swapFinProd_symm_finTensor (σ₂ h) (σ₁ h),
      Equiv.Perm.normHammingDist_permCongr]
    exact hΦ₂' h hh
  refine ⟨Φ₁⁻¹ * Φ₂, fun h hh ↦ ?_⟩
  have hrew : (Φ₁⁻¹ * Φ₂ * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) *
        (Φ₁⁻¹ * Φ₂)⁻¹).normHammingDist
        (Equiv.Perm.finTensor (σ₁ h) (1 : Equiv.Perm (Fin d₂))) =
      (Φ₂ * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) * Φ₂⁻¹).normHammingDist
        (Φ₁ * Equiv.Perm.finTensor (σ₁ h) (1 : Equiv.Perm (Fin d₂)) * Φ₁⁻¹) := by
    rw [← Equiv.Perm.normHammingDist_conj Φ₁]; congr 1; group
  rw [hrew]
  have htri := Equiv.Perm.normHammingDist_triangle
    (Φ₂ * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) * Φ₂⁻¹)
    (Equiv.Perm.finTensor (σ₁ h) (σ₂ h))
    (Φ₁ * Equiv.Perm.finTensor (σ₁ h) (1 : Equiv.Perm (Fin d₂)) * Φ₁⁻¹)
  rw [Equiv.Perm.normHammingDist_comm (Equiv.Perm.finTensor (σ₁ h) (σ₂ h))] at htri
  linarith [hΦ₁ h hh, hΦ₂ h hh]

/-- **Elek–Szabó approximate conjugacy theorem for discrete amenable groups**: any two sufficiently
good sofic approximations of a discrete amenable group `H` become arbitrarily close in normalized
Hamming distance after tensor amplification and conjugation. -/
theorem exists_conj_normHammingDist_lt_of_amenable {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [DiscreteTopology H] [TauCeti.Amenable H]
    (K : Finset H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset H) (η : ℝ), 0 < η ∧
      ∀ {d₁ d₂ : ℕ} {σ₁ : H → Equiv.Perm (Fin d₁)} {σ₂ : H → Equiv.Perm (Fin d₂)},
        Group.IsSoficApprox F η σ₁ → Group.IsSoficApprox F η σ₂ →
        ∃ u : Equiv.Perm (Fin (d₁ * d₂)),
          ∀ h ∈ K,
            (u * Equiv.Perm.finTensor (1 : Equiv.Perm (Fin d₁)) (σ₂ h) * u⁻¹).normHammingDist
              (Equiv.Perm.finTensor (σ₁ h) (1 : Equiv.Perm (Fin d₂))) < ε :=
  exists_conj_normHammingDist_lt_of_hasFoelnerSets TauCeti.Amenable.hasFoelnerSets K hε

end GoodSetAndConjugacy

end Group
