module

public import PaperLib.Combinatorics.Hypergraph.KneserColoring.BarycentricChain

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Ring

/-!
# Simplicial $\mathbb{Z}/p\mathbb{Z}$-Join Non-Existence Theorem

This module proves Dold's combinatorial $\mathbb{Z}/p\mathbb{Z}$-join obstruction (under standard
Lean axioms) on the second barycentric subdivision of $(\mathbb{Z}/p\mathbb{Z})^{* \iota}$, built
on the chain pushforward `ZpJoin.sd2OrderedPushforward` from
`PaperLib.Combinatorics.Hypergraph.KneserColoring.BarycentricChain`:

1. **Exactness of $\Delta$ and $N$ on free $\mathbb{Z}/p\mathbb{Z}$-orbits**:
   explicit partial-sum and indicator preimages showing $\ker(\Delta) \subseteq \mathrm{im}(N)$ and
   $\ker(N) \subseteq \mathrm{im}(\Delta)$ on `ZpJoin.OrderedJoinSimplex p m k → ZMod p`, yielding
   the downward zig-zag contradiction `ojs_zig_zag_contradiction`.
2. **Explicit equivariant cone resolution in $(\mathbb{Z}/p\mathbb{Z})^{* (m + 1)}$**:
   inductive cone chains `canonicalJoinChains` with augmentation $1$ and alternating $\Delta$/$N$
   boundaries.
3. **Simplicial $\mathbb{Z}/p\mathbb{Z}$-join non-existence and equal-dimension sharpness**:
   `ZpJoin.no_equivariant_map_sd2_join` (`Fin (m + 1)` to `Fin m`),
   `ZpJoin.no_equivariant_map_sd2_join_of_card_lt` (`Fintype.card κ < Fintype.card ι`), and
   `ZpJoin.exists_equivariant_map_sd2_join_self` (sharpness at `κ = ι = Fin n`).

## Main declarations

- `ZpJoin.no_equivariant_map_sd2_join`
- `ZpJoin.no_equivariant_map_sd2_join_of_card_lt`
- `ZpJoin.exists_equivariant_map_sd2_join_self`
-/

public section

namespace ZpJoin

/-! ### 1. Exactness of $\Delta$ and $N$ on `OrderedJoinSimplex` Chains -/

section Exactness

private def deltaOJS {p m k : ℕ}
    (c : OrderedJoinSimplex p m k → ZMod p) : OrderedJoinSimplex p m k → ZMod p :=
  fun s ↦ c (shiftOrderedJoinSimplex (-1) s) - c s

private def normOJS {p m k : ℕ} [NeZero p]
    (c : OrderedJoinSimplex p m k → ZMod p) : OrderedJoinSimplex p m k → ZMod p :=
  ∑ g : ZMod p, fun s ↦ c (shiftOrderedJoinSimplex (-g) s)

private lemma orderedJoinBoundary_deltaOJS {p m k : ℕ} [NeZero p]
    (c : OrderedJoinSimplex p m (k + 1) → ZMod p) :
    orderedJoinBoundary (deltaOJS c) = deltaOJS (orderedJoinBoundary c) := by
  have hsub : deltaOJS c = (fun s ↦ c (shiftOrderedJoinSimplex (-1) s)) - c := rfl
  rw [hsub, orderedJoinBoundary_sub, orderedJoinBoundary_shift 1 c]
  rfl

private lemma orderedJoinBoundary_normOJS {p m k : ℕ} [NeZero p]
    (c : OrderedJoinSimplex p m (k + 1) → ZMod p) :
    orderedJoinBoundary (normOJS c) = normOJS (orderedJoinBoundary c) := by
  dsimp only [normOJS]
  rw [orderedJoinBoundary_sum]
  exact Finset.sum_congr rfl fun g _ ↦ orderedJoinBoundary_shift g c

private lemma exists_normOJS_eq_of_deltaOJS_eq_zero {p m k : ℕ} [NeZero p]
    {c : OrderedJoinSimplex p m k → ZMod p} (hc : deltaOJS c = 0) :
    ∃ w : OrderedJoinSimplex p m k → ZMod p, normOJS w = c := by
  have hstep : ∀ s : OrderedJoinSimplex p m k, c (shiftOrderedJoinSimplex (-1) s) = c s :=
    fun s ↦ sub_eq_zero.mp (congrFun hc s)
  have hinv_nat : ∀ (n : ℕ) (s : OrderedJoinSimplex p m k),
      c (shiftOrderedJoinSimplex (-(n : ZMod p)) s) = c s := by
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [Nat.cast_succ, neg_add, shiftOrderedJoinSimplex_add, ih, hstep]
  have hinv : ∀ (g : ZMod p) (s : OrderedJoinSimplex p m k),
      c (shiftOrderedJoinSimplex (-g) s) = c s := fun g s ↦ by
    have hg : (g.val : ZMod p) = g := ZMod.natCast_zmod_val g
    rw [← hg]
    exact hinv_nat g.val s
  refine ⟨fun s ↦ if (s.tuple 0).2 = 0 then c s else 0, ?_⟩
  ext s
  simp only [normOJS, Finset.sum_apply]
  rw [Finset.sum_eq_single (s.tuple 0).2]
  · have hcond : ((shiftOrderedJoinSimplex (-(s.tuple 0).2) s).tuple 0).2 = 0 := by simp
    rw [ite_eq_left hcond, hinv]
  · intro g _ hne
    have hcond : ((shiftOrderedJoinSimplex (-g) s).tuple 0).2 ≠ 0 := by
      simp only [shiftOrderedJoinSimplex_tuple, shiftJoinVertex_snd]
      intro h0
      exact hne (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0)).symm
    exact ite_eq_right hcond
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma exists_deltaOJS_eq_of_normOJS_eq_zero {p m k : ℕ} [NeZero p]
    {c : OrderedJoinSimplex p m k → ZMod p} (hc : normOJS c = 0) :
    ∃ w : OrderedJoinSimplex p m k → ZMod p, deltaOJS w = c := by
  let base (s : OrderedJoinSimplex p m k) : OrderedJoinSimplex p m k :=
    shiftOrderedJoinSimplex (-(s.tuple 0).2) s
  have hbase_shift (g : ZMod p) (s : OrderedJoinSimplex p m k) :
      base (shiftOrderedJoinSimplex g s) = base s := by
    dsimp only [base]
    simp only [shiftOrderedJoinSimplex_tuple, shiftJoinVertex_snd, ← shiftOrderedJoinSimplex_add]
    congr 1; ring
  have hself (s : OrderedJoinSimplex p m k) :
      shiftOrderedJoinSimplex (s.tuple 0).2 (base s) = s := by
    dsimp only [base]
    rw [← shiftOrderedJoinSimplex_add, add_neg_cancel, shiftOrderedJoinSimplex_zero]
  let w : OrderedJoinSimplex p m k → ZMod p := fun s ↦
    - ∑ i ∈ Finset.range (s.tuple 0).2.val,
        c (shiftOrderedJoinSimplex (((i + 1 : ℕ) : ZMod p)) (base s))
  refine ⟨w, ?_⟩
  ext s
  let s₀ := base s
  let g := (s.tuple 0).2
  have hs_eq : s = shiftOrderedJoinSimplex g s₀ := (hself s).symm
  have hs0_zero : (s₀.tuple 0).2 = 0 := by simp [s₀, base]
  have hbase_s0 (a : ZMod p) : base (shiftOrderedJoinSimplex a s₀) = s₀ := by
    rw [hbase_shift]
    dsimp only [base]
    rw [hs0_zero, neg_zero, shiftOrderedJoinSimplex_zero]
  have hsnd_s0 (a : ZMod p) : ((shiftOrderedJoinSimplex a s₀).tuple 0).2 = a := by
    simp [hs0_zero]
  let f : ZMod p → ZMod p := fun a ↦ c (shiftOrderedJoinSimplex a s₀)
  have hf_sum : ∑ a : ZMod p, f a = 0 := by
    have h0 := congrFun hc s₀
    simp only [normOJS, Finset.sum_apply] at h0
    rw [← Equiv.sum_comp (Equiv.neg (ZMod p))]
    exact h0
  let x := g - 1
  have hg_x : g = x + 1 := (sub_add_cancel g 1).symm
  change w (shiftOrderedJoinSimplex (-1) s) - w s = c s
  rw [hs_eq, ← shiftOrderedJoinSimplex_add, show -1 + g = x by dsimp [x]; ring]
  dsimp only [w]
  rw [hbase_s0 x, hbase_s0 g, hsnd_s0 x, hsnd_s0 g, hg_x]
  change (- ∑ i ∈ Finset.range x.val, f ((i + 1 : ℕ) : ZMod p)) -
      (- ∑ i ∈ Finset.range (x + 1).val, f ((i + 1 : ℕ) : ZMod p)) = f (x + 1)
  have hx_lt : x.val < p := x.val_lt
  by_cases hlt : x.val + 1 < p
  · have hval1 : (x + 1).val = x.val + 1 := by
      have hx_eq : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
      have hcast : x + 1 = ((x.val + 1 : ℕ) : ZMod p) := by
        rw [Nat.cast_add, Nat.cast_one, hx_eq]
      rw [hcast, ZMod.val_natCast_of_lt hlt]
    rw [hval1, Finset.sum_range_succ]
    have hx1 : (((x.val + 1 : ℕ) : ZMod p)) = x + 1 := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hx1]; ring
  · have hxp : x.val + 1 = p := by omega
    have hx1_zero : x + 1 = 0 := by
      have hx_eq : ((x.val : ℕ) : ZMod p) = x := ZMod.natCast_zmod_val x
      calc x + 1 = ((x.val + 1 : ℕ) : ZMod p) := by rw [Nat.cast_add, Nat.cast_one, hx_eq]
        _ = (p : ZMod p) := by rw [hxp]
        _ = 0 := ZMod.natCast_self p
    rw [hx1_zero, ZMod.val_zero, Finset.sum_range_zero]
    have hrange_sum : ∑ j ∈ Finset.range p, f (j : ZMod p) = 0 := by
      have heq : ∑ j ∈ Finset.range p, f (j : ZMod p) = ∑ a : ZMod p, f a := by
        refine Finset.sum_bij (fun j _ ↦ (j : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun a _ ↦ ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩)
          (fun _ _ ↦ rfl)
        have hv1 : ((j₁ : ZMod p)).val = j₁ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁)
        have hv2 : ((j₂ : ZMod p)).val = j₂ := ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)
        rw [← hv1, ← hv2, h]
      exact heq.trans hf_sum
    have hrange_eq : Finset.range p = Finset.range ((p - 1) + 1) :=
      congrArg Finset.range (by omega : p = (p - 1) + 1)
    rw [hrange_eq, Finset.sum_range_succ'] at hrange_sum
    have hx_pred : x.val = p - 1 := by omega
    rw [hx_pred]
    simp only [Nat.cast_zero] at hrange_sum
    have htail : ∑ i ∈ Finset.range (p - 1), f ((i + 1 : ℕ) : ZMod p) = -f 0 :=
      eq_neg_of_add_eq_zero_left hrange_sum
    rw [htail]; ring

private lemma isEmpty_orderedJoinSimplex_self (p m : ℕ) : IsEmpty (OrderedJoinSimplex p m m) :=
  ⟨fun s ↦ by
    have hle := Fintype.card_le_of_injective (Prod.fst ∘ s.tuple) s.strictMono.injective
    simp only [Fintype.card_fin] at hle
    omega⟩

private def stepOpOJS {p m k : ℕ} [NeZero p] (step : ℕ)
    (c : OrderedJoinSimplex p m k → ZMod p) : OrderedJoinSimplex p m k → ZMod p :=
  if step % 2 = 1 then deltaOJS c else normOJS c

private lemma exists_preimage_stepOpOJS {p m k : ℕ} [NeZero p] (step : ℕ)
    {c : OrderedJoinSimplex p m k → ZMod p} (hc : stepOpOJS (step + 1) c = 0) :
    ∃ w : OrderedJoinSimplex p m k → ZMod p, stepOpOJS step w = c := by
  by_cases hodd : step % 2 = 1
  · have heven : (step + 1) % 2 ≠ 1 := by omega
    have hc' : normOJS c = 0 := by simpa [stepOpOJS, heven] using hc
    simpa [stepOpOJS, hodd] using exists_deltaOJS_eq_of_normOJS_eq_zero hc'
  · have hodd1 : (step + 1) % 2 = 1 := by omega
    have hc' : deltaOJS c = 0 := by simpa [stepOpOJS, hodd1] using hc
    simpa [stepOpOJS, hodd] using exists_normOJS_eq_of_deltaOJS_eq_zero hc'

private lemma ojs_zig_zag_contradiction {p m : ℕ} (hp : 2 ≤ p) [NeZero p] :
    ∀ (r : ℕ) (u : ∀ j, j ≤ r → OrderedJoinSimplex p m j → ZMod p),
      orderedJoinAug (u 0 (Nat.zero_le r)) = 1 →
      (∀ j (hj : j + 1 ≤ r), orderedJoinBoundary (u (j + 1) hj) =
        stepOpOJS (j + 1) (u j (Nat.le_of_succ_le hj))) →
      stepOpOJS (r + 1) (u r le_rfl) = 0 →
      False := by
  intro r
  induction r with
  | zero =>
    intro u haug _ htop
    have hdelta : deltaOJS (u 0 le_rfl) = 0 := htop
    obtain ⟨w, hw⟩ := exists_normOJS_eq_of_deltaOJS_eq_zero hdelta
    have haug_norm : orderedJoinAug (normOJS w) = 0 := by
      rw [orderedJoinAug_def]
      simp only [normOJS, Finset.sum_apply]
      rw [Finset.sum_comm]
      have hterm (g : ZMod p) :
          ∑ s : OrderedJoinSimplex p m 0, w (shiftOrderedJoinSimplex (-g) s) =
            ∑ s : OrderedJoinSimplex p m 0, w s := by
        let e : OrderedJoinSimplex p m 0 ≃ OrderedJoinSimplex p m 0 :=
          { toFun := shiftOrderedJoinSimplex (-g)
            invFun := shiftOrderedJoinSimplex g
            left_inv := fun s ↦ by simp [← shiftOrderedJoinSimplex_add]
            right_inv := fun s ↦ by simp [← shiftOrderedJoinSimplex_add] }
        exact Equiv.sum_comp e w
      simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        ZMod.natCast_self, zero_mul]
    rw [hw, haug] at haug_norm
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
    exact one_ne_zero haug_norm
  | succ r ih =>
    intro u haug hbd htop
    obtain ⟨w, hw⟩ := exists_preimage_stepOpOJS (r + 1) htop
    let u' : ∀ j, j ≤ r → OrderedJoinSimplex p m j → ZMod p := fun j hj ↦
      if hjeq : j = r then hjeq ▸ (u r (Nat.le_succ r) - orderedJoinBoundary w)
      else u j (hj.trans (Nat.le_succ r))
    refine ih u' ?_ ?_ ?_
    · by_cases hr0 : r = 0
      · subst hr0
        dsimp only [u']
        rw [dite_eq_left rfl, orderedJoinAug_sub, haug, orderedJoinAug_orderedJoinBoundary,
          sub_zero]
      · dsimp only [u']
        rw [dite_eq_right (Ne.symm hr0)]
        exact haug
    · intro j hj
      by_cases hjr : j + 1 = r
      · subst hjr
        have hj_ne : j ≠ j + 1 := by omega
        dsimp only [u']
        rw [dite_eq_left rfl, dite_eq_right hj_ne, orderedJoinBoundary_sub,
          orderedJoinBoundary_orderedJoinBoundary, sub_zero]
        exact hbd j (Nat.le_succ (j + 1))
      · have hj_ne : j ≠ r := by omega
        dsimp only [u']
        rw [dite_eq_right hjr, dite_eq_right hj_ne]
        exact hbd j (hj.trans (Nat.le_succ r))
    · dsimp only [u']
      rw [dite_eq_left rfl]
      have hcomm : stepOpOJS (r + 1) (orderedJoinBoundary w) =
          orderedJoinBoundary (stepOpOJS (r + 1) w) := by
        dsimp only [stepOpOJS]
        split_ifs
        · exact (orderedJoinBoundary_deltaOJS w).symm
        · exact (orderedJoinBoundary_normOJS w).symm
      have hlin : stepOpOJS (r + 1) (u r (Nat.le_succ r) - orderedJoinBoundary w) =
          stepOpOJS (r + 1) (u r (Nat.le_succ r)) - stepOpOJS (r + 1) (orderedJoinBoundary w) := by
        dsimp only [stepOpOJS]
        split_ifs
        · ext s; simp [deltaOJS]; ring
        · ext s; simp [normOJS, Finset.sum_sub_distrib]
      rw [hlin, hcomm, hw, hbd r le_rfl, sub_self]

end Exactness

/-! ### 2. Canonical Join Cone Chains and Main Obstruction Theorems -/

section JoinConesAndObstruction

private def stepOpValidJoin {n p k : ℕ} [NeZero p] (step : ℕ)
    (c : ValidJoinTuple p n k → ZMod p) : ValidJoinTuple p n k → ZMod p :=
  if step % 2 = 1 then
    (fun v ↦ c (shiftValidJoinTuple (-1) v)) - c
  else
    ∑ g : ZMod p, fun v ↦ c (shiftValidJoinTuple (-g) v)

private lemma stepOpValidJoin_comp_eq_zero {n p k : ℕ} [NeZero p] (step : ℕ)
    (c : ValidJoinTuple p n k → ZMod p) :
    stepOpValidJoin (step + 1) (stepOpValidJoin step c) = 0 := by
  let e : ZMod p ≃ ZMod p :=
    { toFun := (· - 1)
      invFun := (· + 1)
      left_inv := fun g ↦ sub_add_cancel g 1
      right_inv := fun g ↦ add_sub_cancel_right g 1 }
  by_cases hodd : step % 2 = 1
  · have heven : (step + 1) % 2 ≠ 1 := by omega
    ext v
    simp only [stepOpValidJoin, hodd, ↓reduceIte, heven, Finset.sum_apply, Pi.sub_apply,
      Pi.zero_apply]
    rw [Finset.sum_sub_distrib, sub_eq_zero, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change c (shiftValidJoinTuple (-1) (shiftValidJoinTuple (-(g - 1)) v)) =
      c (shiftValidJoinTuple (-g) v)
    rw [← shiftValidJoinTuple_add]
    congr 2; ring
  · have hodd1 : (step + 1) % 2 = 1 := by omega
    ext v
    simp only [stepOpValidJoin, hodd, ↓reduceIte, hodd1, Pi.sub_apply, Finset.sum_apply,
      Pi.zero_apply]
    rw [sub_eq_zero, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change c (shiftValidJoinTuple (-(g - 1)) (shiftValidJoinTuple (-1) v)) =
      c (shiftValidJoinTuple (-g) v)
    rw [← shiftValidJoinTuple_add]
    congr 2; ring

private lemma validJoinBoundary_stepOpValidJoin {n p k : ℕ} [NeZero p] (step : ℕ)
    (c : ValidJoinTuple p n (k + 1) → ZMod p) :
    validJoinBoundary (stepOpValidJoin step c) =
      stepOpValidJoin step (validJoinBoundary c) := by
  dsimp only [stepOpValidJoin]
  split_ifs
  · rw [validJoinBoundary_sub, validJoinBoundary_shift 1 c]
  · rw [validJoinBoundary_sum]
    exact Finset.sum_congr rfl fun g _ ↦ validJoinBoundary_shift g c

private def coneJoinTuple {n p k : ℕ} (a : Fin n) (v : ValidJoinTuple p n k)
    (hv : ∀ r : Fin (k + 1), (v.tuple r).1 < a) : ValidJoinTuple p n (k + 1) where
  tuple := Fin.cons (a, 0) v.tuple
  valid := by
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hu₂
    cases i₁ using Fin.cases with
    | zero =>
      cases i₂ using Fin.cases with
      | zero => rfl
      | succ r₂ =>
        simp only [Fin.cons_zero, Fin.cons_succ] at heq
        exact absurd heq.symm (hv r₂).ne
    | succ r₁ =>
      cases i₂ using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ] at heq
        exact absurd heq (hv r₁).ne
      | succ r₂ =>
        simp only [Fin.cons_succ] at heq ⊢
        exact v.valid (v.tuple r₁) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (v.tuple r₂) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) heq

private def coneJoinChain {n p k : ℕ} [NeZero p] (a : Fin n)
    (c : ValidJoinTuple p n k → ZMod p) : ValidJoinTuple p n (k + 1) → ZMod p :=
  ∑ v : ValidJoinTuple p n k,
    if hv : ∀ r : Fin (k + 1), (v.tuple r).1 < a then
      c v • Pi.single (coneJoinTuple a v hv) 1
    else 0

private lemma supp_coneJoinChain {n p k : ℕ} [NeZero p] (a : Fin n)
    (c : ValidJoinTuple p n k → ZMod p)
    {w : ValidJoinTuple p n (k + 1)} (hw : coneJoinChain a c w ≠ 0) :
    ∀ i : Fin (k + 2), (w.tuple i).1 ≤ a := by
  simp only [coneJoinChain, Finset.sum_apply] at hw
  obtain ⟨v, _, hvw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  by_cases hv : ∀ r : Fin (k + 1), (v.tuple r).1 < a
  · rw [dite_eq_left hv] at hvw
    by_cases hweq : coneJoinTuple a v hv = w
    · subst hweq
      intro i
      cases i using Fin.cases with
      | zero => exact le_rfl
      | succ r => exact (hv r).le
    · rw [Pi.smul_apply, Pi.single_eq_of_ne' hweq, smul_zero] at hvw
      exact absurd rfl hvw
  · rw [dite_eq_right hv, Pi.zero_apply] at hvw
    exact absurd rfl hvw

private lemma validJoinBoundary_coneJoinChain_zero {n p : ℕ} [NeZero p] (a : Fin n)
    (c : ValidJoinTuple p n 0 → ZMod p)
    (hsupp : ∀ v, c v ≠ 0 → ∀ r : Fin 1, (v.tuple r).1 < a)
    (haug : validJoinAug c = 0) :
    validJoinBoundary (coneJoinChain a c) = c := by
  let vApex : ValidJoinTuple p n 0 :=
    ⟨fun _ ↦ (a, 0), by
      intro u₁ hu₁ u₂ hu₂ _
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hu₂
      rfl⟩
  have hzsmul {α : Type} (f : α → ZMod p) : (0 : ZMod p) • f = 0 := by ext; simp
  dsimp only [coneJoinChain]
  rw [validJoinBoundary_sum]
  have hterm (v : ValidJoinTuple p n 0) :
      validJoinBoundary (if hv : ∀ r : Fin 1, (v.tuple r).1 < a then
          c v • Pi.single (coneJoinTuple a v hv) 1 else 0) =
        c v • Pi.single v 1 - c v • Pi.single vApex 1 := by
    by_cases hcv : c v = 0
    · split_ifs <;> simp [hcv, hzsmul, validJoinBoundary_zero]
    · have hv := hsupp v hcv
      rw [dite_eq_left hv, validJoinBoundary_smul, validJoinBoundary_single]
      have hf0 : validJoinFace 0 (coneJoinTuple a v hv) = v :=
        ChainSimplex.ext (funext fun r ↦ by
          have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
          subst hr0; rfl)
      have hf1 : validJoinFace 1 (coneJoinTuple a v hv) = vApex :=
        ChainSimplex.ext (funext fun r ↦ by
          have hr0 : r = 0 := Fin.ext (by have := r.isLt; omega)
          subst hr0; rfl)
      ext u
      simp [Fin.sum_univ_two, hf0, hf1, sub_eq_add_neg, mul_add]
  simp only [hterm, Finset.sum_sub_distrib]
  have hsum_c : (∑ x : ValidJoinTuple p n 0, c x) = 0 := by rwa [← validJoinAug_def]
  ext u
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, hsum_c, zero_mul, sub_zero]
  rw [Finset.sum_eq_single u (fun v _ hvu ↦ by rw [Pi.single_eq_of_ne' hvu, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ u) h), Pi.single_eq_same, mul_one]

private lemma validJoinBoundary_coneJoinChain_succ {n p k : ℕ} [NeZero p] (a : Fin n)
    (c : ValidJoinTuple p n (k + 1) → ZMod p)
    (hsupp : ∀ v, c v ≠ 0 → ∀ r : Fin (k + 2), (v.tuple r).1 < a)
    (hbd : validJoinBoundary c = 0) :
    validJoinBoundary (coneJoinChain a c) = c := by
  have hzsmul {α : Type} (f : α → ZMod p) : (0 : ZMod p) • f = 0 := by ext; simp
  have hcone_zero : coneJoinChain a (0 : ValidJoinTuple p n k → ZMod p) = 0 := by
    ext w; simp [coneJoinChain, hzsmul]
  have hident : validJoinBoundary (coneJoinChain a c) =
      c - coneJoinChain a (validJoinBoundary c) := by
    have hc_sum : c = ∑ v : ValidJoinTuple p n (k + 1), c v • Pi.single v 1 := by
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ by rw [Pi.single_eq_of_ne' hvu, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ u) h), Pi.single_eq_same, mul_one]
    have hcone_lin : ∀ d₁ d₂ : ValidJoinTuple p n k → ZMod p,
        coneJoinChain a (d₁ + d₂) = coneJoinChain a d₁ + coneJoinChain a d₂ := by
      intro d₁ d₂; ext w
      simp only [coneJoinChain, Finset.sum_apply, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp [add_mul]
    have hcone_sum : ∀ {ι : Type} (s : Finset ι) (F : ι → ValidJoinTuple p n k → ZMod p),
        coneJoinChain a (∑ i ∈ s, F i) = ∑ i ∈ s, coneJoinChain a (F i) := by
      intro ι s F; classical
      induction s using Finset.induction_on with
      | empty => simpa using hcone_zero
      | insert x s hx ih => rw [Finset.sum_insert hx, hcone_lin, ih, Finset.sum_insert hx]
    have hcone_single : ∀ (u : ValidJoinTuple p n k) (r : ZMod p),
        coneJoinChain a (r • Pi.single u 1) =
          if hu : ∀ i : Fin (k + 1), (u.tuple i).1 < a then
            r • Pi.single (coneJoinTuple a u hu) 1
          else 0 := by
      intro u r; ext w
      simp only [coneJoinChain, Finset.sum_apply]
      rw [Finset.sum_eq_single u]
      · split_ifs <;> simp
      · intro v _ hvu; split_ifs <;> simp [Pi.single_eq_of_ne hvu]
      · intro h; exact absurd (Finset.mem_univ u) h
    nth_rw 2 [hc_sum]
    nth_rw 3 [hc_sum]
    rw [validJoinBoundary_sum, hcone_sum]
    conv_lhs => dsimp only [coneJoinChain]
    rw [validJoinBoundary_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hcv : c v = 0
    · split_ifs <;> simp [hcv, hzsmul, validJoinBoundary_zero, hcone_zero]
    · have hv := hsupp v hcv
      have hsmul_sum1 : c v • (∑ i : Fin (k + 2),
          ((-1 : ZMod p) ^ (i : ℕ)) • Pi.single (validJoinFace i v) 1) =
          ∑ i : Fin (k + 2), c v •
            ((-1 : ZMod p) ^ (i : ℕ)) • Pi.single (validJoinFace i v) 1 := by
        ext u; simp [Finset.mul_sum]
      rw [dite_eq_left hv, validJoinBoundary_smul, validJoinBoundary_single,
        validJoinBoundary_smul, validJoinBoundary_single, hsmul_sum1, hcone_sum]
      have hfaces (j : Fin (k + 2)) (r : Fin (k + 1)) :
          ((validJoinFace j v).tuple r).1 < a := hv (j.succAbove r)
      have hf0 : validJoinFace 0 (coneJoinTuple a v hv) = v := by ext r <;> rfl
      have hfs (j : Fin (k + 2)) : validJoinFace j.succ (coneJoinTuple a v hv) =
          coneJoinTuple a (validJoinFace j v) (hfaces j) :=
        ChainSimplex.ext (funext fun i ↦ by cases i using Fin.cases <;> simp [coneJoinTuple])
      have hsmul_add_sum : c v • (Pi.single v 1 + ∑ j : Fin (k + 2),
          ((-1 : ZMod p) ^ (j.succ : ℕ)) •
            Pi.single (validJoinFace j.succ (coneJoinTuple a v hv)) 1) =
          c v • Pi.single v 1 + ∑ j : Fin (k + 2), c v • ((-1 : ZMod p) ^ (j.succ : ℕ)) •
            Pi.single (validJoinFace j.succ (coneJoinTuple a v hv)) 1 := by
        ext u; simp [mul_add, Finset.mul_sum]
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul, hf0, hsmul_add_sum]
      have htail_eq : (∑ j : Fin (k + 2),
          c v • ((-1 : ZMod p) ^ (j.succ : ℕ)) •
            Pi.single (validJoinFace j.succ (coneJoinTuple a v hv)) 1) =
          - ∑ j : Fin (k + 2),
            coneJoinChain a (c v • ((-1 : ZMod p) ^ (j : ℕ)) •
              Pi.single (validJoinFace j v) 1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, smul_smul, hcone_single, dite_eq_left (hfaces j), hfs j, Fin.val_succ,
          pow_succ]
        ext w; simp
      rw [htail_eq, sub_eq_add_neg]
  rw [hident, hbd, hcone_zero, sub_zero]

private def baseZeroJoinTuple (p m : ℕ) : ValidJoinTuple p (m + 1) 0 where
  tuple _ := (0, 0)
  valid u₁ hu₁ u₂ hu₂ _ := by
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hu₁
    obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp hu₂
    rfl

private def canonicalJoinChains (p m : ℕ) [NeZero p] :
    (k : ℕ) → k ≤ m → ValidJoinTuple p (m + 1) k → ZMod p
  | 0, _ => Pi.single (baseZeroJoinTuple p m) 1
  | k + 1, hk =>
    coneJoinChain ⟨k + 1, Nat.lt_succ_of_le hk⟩
      (stepOpValidJoin (k + 1) (canonicalJoinChains p m k (Nat.le_of_succ_le hk)))

private lemma supp_stepOpValidJoin {n p k : ℕ} [NeZero p] (step : ℕ) (a : Fin n)
    {c : ValidJoinTuple p n k → ZMod p}
    (hsupp : ∀ v, c v ≠ 0 → ∀ r : Fin (k + 1), (v.tuple r).1 ≤ a)
    {w : ValidJoinTuple p n k}
    (hw : stepOpValidJoin step c w ≠ 0) :
    ∀ r : Fin (k + 1), (w.tuple r).1 ≤ a := by
  dsimp only [stepOpValidJoin] at hw
  split_ifs at hw
  · simp only [Pi.sub_apply] at hw
    by_cases h1 : c (shiftValidJoinTuple (-1) w) ≠ 0
    · exact hsupp (shiftValidJoinTuple (-1) w) h1
    · push Not at h1
      rw [h1, zero_sub, neg_ne_zero] at hw
      exact hsupp w hw
  · simp only [Finset.sum_apply] at hw
    obtain ⟨g, _, hgw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    exact hsupp (shiftValidJoinTuple (-g) w) hgw

private lemma supp_canonicalJoinChains (p m : ℕ) [NeZero p] :
    ∀ (k : ℕ) (hk : k ≤ m) (v : ValidJoinTuple p (m + 1) k),
      canonicalJoinChains p m k hk v ≠ 0 →
        ∀ r : Fin (k + 1), (v.tuple r).1 ≤ ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _, v, hv => by
    dsimp only [canonicalJoinChains] at hv
    by_cases heq : v = baseZeroJoinTuple p m
    · subst heq
      intro r
      exact le_rfl
    · rw [Pi.single_eq_of_ne heq] at hv
      exact absurd rfl hv
  | k + 1, hk, v, hv =>
    supp_coneJoinChain ⟨k + 1, Nat.lt_succ_of_le hk⟩ _ hv

private lemma boundary_canonicalJoinChains (p m : ℕ) [NeZero p] :
    ∀ (k : ℕ) (hk : k + 1 ≤ m),
      validJoinBoundary (canonicalJoinChains p m (k + 1) hk) =
        stepOpValidJoin (k + 1) (canonicalJoinChains p m k (Nat.le_of_succ_le hk))
  | 0, hk => by
    dsimp only [canonicalJoinChains]
    refine validJoinBoundary_coneJoinChain_zero ⟨1, Nat.lt_succ_of_le hk⟩ _ ?_ ?_
    · intro v hv r
      have hle := supp_stepOpValidJoin 1 ⟨0, Nat.zero_lt_succ m⟩
        (supp_canonicalJoinChains p m 0 (Nat.zero_le m)) hv r
      exact lt_of_le_of_lt hle (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    · dsimp only [stepOpValidJoin]
      simp only [Nat.mod_succ, ↓reduceIte, validJoinAug_sub]
      rw [validJoinAug_def, validJoinAug_def, sub_eq_zero]
      let e : ValidJoinTuple p (m + 1) 0 ≃ ValidJoinTuple p (m + 1) 0 :=
        { toFun := shiftValidJoinTuple (-1)
          invFun := shiftValidJoinTuple 1
          left_inv := fun v ↦ by simp [← shiftValidJoinTuple_add]
          right_inv := fun v ↦ by simp [← shiftValidJoinTuple_add] }
      exact Equiv.sum_comp e _
  | k + 1, hk => by
    have ih := boundary_canonicalJoinChains p m k (Nat.le_of_succ_le hk)
    rw [canonicalJoinChains]
    refine validJoinBoundary_coneJoinChain_succ ⟨k + 2, Nat.lt_succ_of_le hk⟩ _ ?_ ?_
    · intro v hv r
      have hle := supp_stepOpValidJoin (k + 2) ⟨k + 1, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩
        (supp_canonicalJoinChains p m (k + 1) (Nat.le_of_succ_le hk)) hv r
      exact lt_of_le_of_lt hle (Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))
    · rw [validJoinBoundary_stepOpValidJoin, ih, stepOpValidJoin_comp_eq_zero]

/-- **Simplicial $\mathbb{Z}/p\mathbb{Z}$-Join Non-Existence Theorem (Second Barycentric
Subdivision)**: for `2 ≤ p` and any `m : ℕ`, there exists no `ZMod p`-equivariant simplicial map
from the second barycentric subdivision of `(ZMod p)^{* (m + 1)}` into `(ZMod p)^{* m}`. -/
theorem no_equivariant_map_sd2_join {p m : ℕ} (hp : 2 ≤ p)
    (f : BarySimplex (IsInclusionChain (V := Fin (m + 1) × ZMod p) (P := IsJoinFace)) →
      Fin m × ZMod p)
    (hequiv : ∀ (g : ZMod p) (x), f (shiftSd2 g x) = shiftJoinVertex g (f x))
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2) :
    False := by
  let _ : NeZero p := ⟨by omega⟩
  have hΦ_step (k : ℕ) (step : ℕ) (c : ValidJoinTuple p (m + 1) k → ZMod p) :
      sd2OrderedPushforward f hsimp (stepOpValidJoin step c) =
        stepOpOJS step (sd2OrderedPushforward f hsimp c) := by
    dsimp only [stepOpValidJoin, stepOpOJS]
    split_ifs
    · rw [sd2OrderedPushforward_sub, sd2OrderedPushforward_shift f hequiv hsimp 1 c]
      rfl
    · rw [sd2OrderedPushforward_sum]
      exact Finset.sum_congr rfl fun g _ ↦ sd2OrderedPushforward_shift f hequiv hsimp g c
  let u (j : ℕ) (hj : j ≤ m) : OrderedJoinSimplex p m j → ZMod p :=
    sd2OrderedPushforward f hsimp (canonicalJoinChains p m j hj)
  have hu_top_zero : u m le_rfl = 0 := by
    ext s
    exact ((isEmpty_orderedJoinSimplex_self p m).false s).elim
  refine ojs_zig_zag_contradiction hp m u ?_ ?_ ?_
  · dsimp only [u]
    rw [orderedJoinAug_sd2OrderedPushforward]
    exact validJoinAug_single _ 1
  · intro j hj
    dsimp only [u]
    rw [orderedJoinBoundary_sd2OrderedPushforward, boundary_canonicalJoinChains, hΦ_step]
  · rw [hu_top_zero]
    dsimp only [stepOpOJS]
    split_ifs
    · ext s; exact ((isEmpty_orderedJoinSimplex_self p m).false s).elim
    · ext s; exact ((isEmpty_orderedJoinSimplex_self p m).false s).elim

private def mapBaryJoinEquiv {ι ι' : Type*} [DecidableEq ι'] {p : ℕ}
    (e : ι ≃ ι') (s : BarySimplex (IsJoinFace (ι := ι) (p := p))) :
    BarySimplex (IsJoinFace (ι := ι') (p := p)) where
  carrier := s.carrier.image (fun u ↦ (e u.1, u.2))
  nonempty := s.nonempty.image _
  valid := by
    intro u hu v hv huv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    exact s.valid u₀ hu₀ v₀ hv₀ (e.injective huv)

/-- **Universe-Polymorphic Simplicial $\mathbb{Z}/p\mathbb{Z}$-Join Non-Existence Theorem**: for
`2 ≤ p` and any finite index types `ι, κ` with `Fintype.card κ < Fintype.card ι`, there exists no
`ZMod p`-equivariant simplicial map from the second barycentric subdivision of `(ZMod p)^{* ι}`
into `(ZMod p)^{* κ}`. -/
theorem no_equivariant_map_sd2_join_of_card_lt {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] {p : ℕ} (hp : 2 ≤ p)
    (hcard : Fintype.card κ < Fintype.card ι)
    (f : BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace)) → κ × ZMod p)
    (hequiv : ∀ (g : ZMod p) (x), f (shiftSd2 g x) = shiftJoinVertex g (f x))
    (hsimp : ∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2) :
    False := by
  classical
  let m := Fintype.card κ
  let d := Fintype.card ι - (m + 1)
  have hcard_ι : Fintype.card (Fin (m + 1) ⊕ Fin d) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let eι : Fin (m + 1) ⊕ Fin d ≃ ι := Fintype.equivOfCardEq hcard_ι
  let eκ : κ ≃ Fin m := Fintype.equivFin κ
  let embSd1 (s : BarySimplex (IsJoinFace (ι := Fin (m + 1)) (p := p))) :
      BarySimplex (IsJoinFace (ι := ι) (p := p)) :=
    mapBaryJoinEquiv eι
      { carrier := s.carrier.image (fun u ↦ (Sum.inl u.1, u.2))
        nonempty := s.nonempty.image _
        valid := by
          intro u hu v hv huv
          obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
          exact s.valid u₀ hu₀ v₀ hv₀ (Sum.inl.inj huv) }
  have hembSd1_sub {s t} : (embSd1 s).carrier ⊆ (embSd1 t).carrier ↔ s.carrier ⊆ t.carrier := by
    have hinj1 : Function.Injective (fun u : (Fin (m + 1) ⊕ Fin d) × ZMod p ↦ (eι u.1, u.2)) :=
      fun u v huv ↦ Prod.ext (eι.injective (Prod.ext_iff.mp huv).1) (Prod.ext_iff.mp huv).2
    have hinj2 : Function.Injective (fun u : Fin (m + 1) × ZMod p ↦
        ((Sum.inl u.1 : Fin (m + 1) ⊕ Fin d), u.2)) :=
      fun u v huv ↦ Prod.ext (Sum.inl.inj (Prod.ext_iff.mp huv).1) (Prod.ext_iff.mp huv).2
    change ((s.carrier.image _).image _) ⊆ ((t.carrier.image _).image _) ↔ _
    rw [Finset.image_subset_image_iff hinj1, Finset.image_subset_image_iff hinj2]
  have hembSd1_shift (g : ZMod p) (s) : embSd1 (shiftSd1 g s) = shiftSd1 g (embSd1 s) := by
    ext v
    simp only [embSd1, mapBaryJoinEquiv, shiftSd1_carrier, Finset.image_image, Function.comp_def,
      shiftJoinVertex_def]
  let embSd2 (S : BarySimplex (IsInclusionChain (V := Fin (m + 1) × ZMod p) (P := IsJoinFace))) :
      BarySimplex (IsInclusionChain (V := ι × ZMod p) (P := IsJoinFace)) :=
    { carrier := S.carrier.image embSd1
      nonempty := S.nonempty.image _
      valid := by
        intro a ha b hb
        obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
        simp only [hembSd1_sub]
        exact S.valid a₀ ha₀ b₀ hb₀ }
  have hembSd2_shift (g : ZMod p) (S) : embSd2 (shiftSd2 g S) = shiftSd2 g (embSd2 S) := by
    ext a
    simp [embSd2, Finset.image_image, Function.comp_def, hembSd1_shift]
  let f' (S : BarySimplex (IsInclusionChain (V := Fin (m + 1) × ZMod p) (P := IsJoinFace))) :
      Fin m × ZMod p :=
    (eκ (f (embSd2 S)).1, (f (embSd2 S)).2)
  refine no_equivariant_map_sd2_join hp f' (fun g S ↦ ?_) (fun S T hST h1 ↦ ?_)
  · simp only [f', hembSd2_shift, hequiv, shiftJoinVertex_def]
  · have hsub : (embSd2 S).carrier ⊆ (embSd2 T).carrier := Finset.image_subset_image hST
    exact hsimp (embSd2 S) (embSd2 T) hsub (eκ.injective h1)

/-- **Equal-Dimension Sharpness Witness**: for every `n, p : ℕ`, there exists an explicit
`ZMod p`-equivariant simplicial map from the second barycentric subdivision of
`(ZMod p)^{* (Fin n)}` to `(ZMod p)^{* (Fin n)}`, showing `Fintype.card κ < Fintype.card ι` cannot
be relaxed to `≤` in `ZpJoin.no_equivariant_map_sd2_join_of_card_lt`. -/
theorem exists_equivariant_map_sd2_join_self (n p : ℕ) :
    ∃ f : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace)) →
        Fin n × ZMod p,
      (∀ (g : ZMod p) (x), f (shiftSd2 g x) = shiftJoinVertex g (f x)) ∧
      (∀ x y, x.carrier ⊆ y.carrier → (f x).1 = (f y).1 → (f x).2 = (f y).2) := by
  classical
  let minIdx1 (s : BarySimplex (IsJoinFace (ι := Fin n) (p := p))) : Fin n :=
    (s.carrier.image Prod.fst).min' (s.nonempty.image _)
  have hmem1 (s : BarySimplex (IsJoinFace (ι := Fin n) (p := p))) :
      ∃ a : ZMod p, (minIdx1 s, a) ∈ s.carrier := by
    have hm := Finset.min'_mem (s.carrier.image Prod.fst) (s.nonempty.image _)
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hm
    refine ⟨u.2, ?_⟩
    dsimp only [minIdx1]
    rwa [← heq]
  let proj1 (s : BarySimplex (IsJoinFace (ι := Fin n) (p := p))) : Fin n × ZMod p :=
    (minIdx1 s, (hmem1 s).choose)
  have hproj1_mem (s) : proj1 s ∈ s.carrier := (hmem1 s).choose_spec
  have hproj1_sub {s t} (hst : s.carrier ⊆ t.carrier) (h1 : (proj1 s).1 = (proj1 t).1) :
      (proj1 s).2 = (proj1 t).2 :=
    t.valid (proj1 s) (hst (hproj1_mem s)) (proj1 t) (hproj1_mem t) h1
  have hproj1_shift (g : ZMod p) (s) : proj1 (shiftSd1 g s) = shiftJoinVertex g (proj1 s) := by
    have hidx : minIdx1 (shiftSd1 g s) = minIdx1 s := by
      dsimp only [minIdx1]
      congr 1; ext i; simp [shiftJoinVertex_def]
    have hmem_sh : (minIdx1 s, g + (proj1 s).2) ∈ (shiftSd1 g s).carrier :=
      Finset.mem_image.mpr ⟨proj1 s, hproj1_mem s, rfl⟩
    have h2 : (proj1 (shiftSd1 g s)).2 = g + (proj1 s).2 :=
      (shiftSd1 g s).valid (proj1 (shiftSd1 g s)) (hproj1_mem _)
        (minIdx1 s, g + (proj1 s).2) hmem_sh hidx
    exact Prod.ext hidx h2
  let minIdx2 (S : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace))) :
      Fin n :=
    (S.carrier.image (Prod.fst ∘ proj1)).min' (S.nonempty.image _)
  have hmem2 (S : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace))) :
      ∃ s ∈ S.carrier, (proj1 s).1 = minIdx2 S := by
    have hm := Finset.min'_mem (S.carrier.image (Prod.fst ∘ proj1)) (S.nonempty.image _)
    obtain ⟨s, hs, heq⟩ := Finset.mem_image.mp hm
    exact ⟨s, hs, heq⟩
  let f (S : BarySimplex (IsInclusionChain (V := Fin n × ZMod p) (P := IsJoinFace))) :
      Fin n × ZMod p :=
    proj1 (hmem2 S).choose
  have hf_fst (S) : (f S).1 = minIdx2 S := (hmem2 S).choose_spec.2
  have hf_agree (S) {s} (hs : s ∈ S.carrier) (h1 : (proj1 s).1 = minIdx2 S) :
      proj1 s = f S := by
    let s₀ := (hmem2 S).choose
    have hs₀ : s₀ ∈ S.carrier := (hmem2 S).choose_spec.1
    have h10 : (proj1 s).1 = (proj1 s₀).1 := h1.trans (hmem2 S).choose_spec.2.symm
    rcases S.valid s hs s₀ hs₀ with hsub | hsub
    · exact Prod.ext h10 (hproj1_sub hsub h10)
    · exact Prod.ext h10 (hproj1_sub hsub h10.symm).symm
  refine ⟨f, fun g S ↦ ?_, fun S T hST h1 ↦ ?_⟩
  · have hidx2 : minIdx2 (shiftSd2 g S) = minIdx2 S := by
      dsimp only [minIdx2]
      congr 1; ext i; simp [Function.comp_apply, hproj1_shift]
    let s₀ := (hmem2 S).choose
    have hs₀_sh : shiftSd1 g s₀ ∈ (shiftSd2 g S).carrier :=
      Finset.mem_image.mpr ⟨s₀, (hmem2 S).choose_spec.1, rfl⟩
    have hfst_sh : (proj1 (shiftSd1 g s₀)).1 = minIdx2 (shiftSd2 g S) := by
      rw [hproj1_shift, shiftJoinVertex_fst, hidx2]
      exact (hmem2 S).choose_spec.2
    rw [← hf_agree (shiftSd2 g S) hs₀_sh hfst_sh, hproj1_shift]
  · let s₀ := (hmem2 S).choose
    have hs₀T : s₀ ∈ T.carrier := hST (hmem2 S).choose_spec.1
    have hfstT : (proj1 s₀).1 = minIdx2 T := by
      rw [(hmem2 S).choose_spec.2, ← hf_fst S, h1, hf_fst T]
    exact congrArg Prod.snd (hf_agree T hs₀T hfstT)

end JoinConesAndObstruction

end ZpJoin
