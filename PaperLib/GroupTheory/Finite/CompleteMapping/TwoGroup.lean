module

public import PaperLib.GroupTheory.Finite.CompleteMapping.Basic
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.Frattini
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.PGroup

/-!
# Complete Mappings on Finite Non-Cyclic $2$-Groups

This module proves the Hall–Paige theorem for finite non-cyclic $2$-groups: every finite non-cyclic
$2$-group admits a complete mapping (`PaperLib.IsPGroup.hasCompleteMapping_of_not_isCyclic`),
completely in standard Lean axioms without external axioms or megatheorems.

## Proof overview

1. **Explicit constructions on the five Suzuki maximal-cyclic families and $C_2^3$**:
   - Dihedral groups $D_{2r}$ ($r \ge 1$) and generalized quaternion groups $Q_r$ ($r \ge 2$ even)
     via a uniform 4-branch complete mapping on
     $\mathbb{Z}/2r\mathbb{Z} \oplus \mathbb{Z}/2r\mathbb{Z}$ parameterized by the even twist
     $d \in \{0, r\}$.
   - Direct products $C_2 \times C_{2r}$ ($r \ge 1$), modular maximal-cyclic $2$-groups
     $\mathrm{Mod}_{2, k}$ ($k \ge 1$, $r = 2^{k+1}$, $u = 1 + r$), and semidihedral $2$-groups
     $SD_k = M(2^{k+3}, 2, 2^{k+2} - 1)$ ($k \ge 0$, $r = 2^{k+2}$) via a single unified 4-branch
     complete-mapping lemma on `SplitMetacyclicGroup (2 * r) 2 u hu`, while
     $\mathrm{Mod}_{2, 0} \simeq* D_4$.
   - Elementary abelian $2$-group $C_2^3$ (`Fin 3 → Multiplicative (ZMod 2)`) via the explicit
     automorphism $(a, b, c) \mapsto (c, a + c, b)$.
2. **Strong induction on $|G|$ via Suzuki's classification and Burnside's basis theorem**:
   - If $G$ has a cyclic subgroup of index $2$, Suzuki's classification
     (`IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two`) reduces $G$ to one of the five
     explicit families above.
   - Otherwise, let $r = \mathrm{rank}(G) \ge 2$ (`Group.isCyclic_iff_rank_le_one`) and analyze
     $\Phi(G)$ and $G / \Phi(G) \simeq* (\mathbb{Z}/2\mathbb{Z})^r$:
     - If $\Phi(G)$ is non-cyclic or $r \ge 4$, projecting $G / \Phi(G)$ onto two coordinates gives
       $N \trianglelefteq G$ with $G / N \simeq* C_2 \times C_2$ and $N$ non-cyclic, closing by
       `PaperLib.Group.HasCompleteMapping.of_normal` and the induction hypothesis.
     - If $\Phi(G)$ is cyclic and $r = 2$, then $\Phi(G) = 1$ gives $G \simeq* C_2 \times C_2$,
       while $\Phi(G) \neq 1$ yields a cyclic subgroup of index $2$, a contradiction.
     - If $\Phi(G)$ is cyclic and $r = 3$, then $\Phi(G) = 1$ gives $G \simeq* C_2^3$, while
       $\Phi(G) \neq 1$ yields $g \in G \setminus \Phi(G)$ with $g^2 \in \mho_1(2, \Phi(G))$ via
       commutator bimultiplicativity on $G / \mho_1(2, \Phi(G))$. Projecting $G / \Phi(G)$ with
       kernel $\langle g \Phi(G) \rangle$ produces a non-cyclic $N \trianglelefteq G$ of index $4$,
       closing by `PaperLib.Group.HasCompleteMapping.of_normal` and the induction hypothesis.

## Main results

* `PaperLib.Group.hasCompleteMapping_dihedralGroup_two_mul`: explicit complete mapping on
  `DihedralGroup (2 * r)` ($r \ge 1$).
* `PaperLib.Group.hasCompleteMapping_quaternionGroup_of_even`: explicit complete mapping on
  `QuaternionGroup r` ($r \ge 2$ even).
* `PaperLib.Group.hasCompleteMapping_zmod_two_prod_two_mul`: explicit complete mapping on
  `Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * r))` ($r \ge 1$).
* `PaperLib.Group.hasCompleteMapping_modularMaximalCyclicGroup_two`: explicit complete mapping on
  `ModularMaximalCyclicGroup 2 k` ($k \in \mathbb{N}$).
* `PaperLib.Group.hasCompleteMapping_semidihedralGroup`: explicit complete mapping on
  `SemidihedralGroup k` ($k \in \mathbb{N}$).
* `PaperLib.Group.hasCompleteMapping_fin_three_zmod_two`: explicit complete mapping on
  `Fin 3 → Multiplicative (ZMod 2)`.
* `PaperLib.IsPGroup.hasCompleteMapping_of_not_isCyclic`: every finite non-cyclic $2$-group admits
  a complete mapping.
* `PaperLib.Group.hasCompleteMapping_kleinFour`,
  `PaperLib.Group.hasCompleteMapping_dihedralGroup_four`,
  `PaperLib.Group.hasCompleteMapping_quaternionGroup_two`: concrete `[Nontrivial]` witnesses.

## References

- M. Hall and L. J. Paige, *Complete mappings of finite groups*, Pacific J. Math. 5 (1955),
  541–549, doi:10.2140/pjm.1955.5.541.
- A. B. Evans, *Orthomorphism Graphs of Groups*, Lecture Notes in Mathematics 1535, Springer,
  1992, doi:10.1007/bfb0092363.
- A. B. Evans, *Orthogonal Latin Squares Based on Groups*, Developments in Mathematics 57,
  Springer, 2018, doi:10.1007/978-3-319-94430-2.
- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007 (orig. 1968),
  ISBN 978-0-8218-4342-0.
-/

public section

open scoped commutatorElement

namespace PaperLib

/-! ### 1. Arithmetic Helpers on `ZMod (2 * r)` -/

section ZModHelpers

private lemma neZero_two_mul {r : ℕ} (hr : 1 ≤ r) : NeZero (2 * r) := ⟨by omega⟩

private lemma zmod_val_two_mul_parity {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r)) :
    (2 * i).val % 2 = 0 := by
  have : NeZero (2 * r) := neZero_two_mul hr
  rw [show (2 : ZMod (2 * r)) * i = ((2 * i.val : ℕ) : ZMod (2 * r)) by simp [Nat.cast_mul]]
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd (2 * i.val) (⟨r, rfl⟩ : 2 ∣ 2 * r)]
  omega

private lemma zmod_val_two_mul_add_odd {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r)) {c : ℕ}
    (hc : Odd c) : ((2 * i + (c : ZMod (2 * r))).val) % 2 = 1 := by
  have : NeZero (2 * r) := neZero_two_mul hr
  rw [show (2 : ZMod (2 * r)) * i + (c : ZMod (2 * r)) =
      ((2 * i.val + c : ℕ) : ZMod (2 * r)) by simp [Nat.cast_add, Nat.cast_mul]]
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd (2 * i.val + c) (⟨r, rfl⟩ : 2 ∣ 2 * r)]
  obtain ⟨k, rfl⟩ := hc; omega

private lemma zmod_val_two_mul_sub_odd {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r)) {c : ℕ}
    (hc : Odd c) : ((2 * i - (c : ZMod (2 * r))).val) % 2 = 1 := by
  have hsub : (2 : ZMod (2 * r)) * i - (c : ZMod (2 * r)) =
      2 * (i - (c : ZMod (2 * r))) + (c : ZMod (2 * r)) := by ring
  rw [hsub]
  exact zmod_val_two_mul_add_odd hr (i - (c : ZMod (2 * r))) hc

private lemma zmod_two_mul_eq_imp_mod_r {r : ℕ} (hr : 1 ≤ r) {k : ℕ}
    (hcop : Nat.Coprime k r) {i j : ZMod (2 * r)}
    (heq : (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j) :
    i.val % r = j.val % r := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have h0 : ((2 * k * i.val : ℕ) : ZMod (2 * r)) = ((2 * k * j.val : ℕ) : ZMod (2 * r)) := by
    simpa [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc] using heq
  have hmod : 2 * k * i.val ≡ 2 * k * j.val [MOD 2 * r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp h0
  have hmod1 : k * i.val ≡ k * j.val [MOD r] := by
    rw [Nat.ModEq] at hmod ⊢
    rw [mul_assoc, mul_assoc, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hmod
    omega
  exact hmod1.cancel_left_of_coprime hcop.symm

private lemma zmod_two_mul_eq_of_lt_r {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hcop : Nat.Coprime k r)
    {i j : ZMod (2 * r)} (hi : i.val < r) (hj : j.val < r)
    (heq : (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j) : i = j := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hm := zmod_two_mul_eq_imp_mod_r hr hcop heq
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hm
  exact ZMod.val_injective (2 * r) hm

private lemma zmod_two_mul_eq_of_ge_r {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hcop : Nat.Coprime k r)
    {i j : ZMod (2 * r)} (hi : r ≤ i.val) (hj : r ≤ j.val)
    (heq : (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j) : i = j := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hm := zmod_two_mul_eq_imp_mod_r hr hcop heq
  have hilt := i.val_lt; have hjlt := j.val_lt
  have hmi : i.val % r = i.val - r := by
    rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]
  have hmj : j.val % r = j.val - r := by
    rw [Nat.mod_eq_sub_mod hj, Nat.mod_eq_of_lt (by omega)]
  rw [hmi, hmj] at hm
  exact ZMod.val_injective (2 * r) (by omega)

private lemma zmod_two_mul_eq_of_one_le_le_r {r : ℕ} (hr : 1 ≤ r) {k : ℕ} (hcop : Nat.Coprime k r)
    {i j : ZMod (2 * r)} (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ r) (hj1 : 1 ≤ j.val) (hj2 : j.val ≤ r)
    (heq : (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j) : i = j := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hm := zmod_two_mul_eq_imp_mod_r hr hcop heq
  have hmod : ∀ x : ℕ, 1 ≤ x → x ≤ r → x % r = if x = r then 0 else x := fun x _ hx2 ↦ by
    split_ifs with hxr
    · simp [hxr]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hmod i.val hi1 hi2, hmod j.val hj1 hj2] at hm
  split_ifs at hm with hir hjr
  · exact ZMod.val_injective (2 * r) (by omega)
  · omega
  · omega
  · exact ZMod.val_injective (2 * r) hm

private lemma zmod_two_mul_eq_of_zero_or_gt_r {r : ℕ} (hr : 1 ≤ r) {k : ℕ}
    (hcop : Nat.Coprime k r) {i j : ZMod (2 * r)}
    (hi : i.val = 0 ∨ r < i.val) (hj : j.val = 0 ∨ r < j.val)
    (heq : (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j) : i = j := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hm := zmod_two_mul_eq_imp_mod_r hr hcop heq
  have hilt := i.val_lt; have hjlt := j.val_lt
  have hmod : ∀ x : ℕ, x < 2 * r → (x = 0 ∨ r < x) → x % r = if x = 0 then 0 else x - r := by
    intro x hxlt hx
    split_ifs with hx0
    · simp [hx0]
    · have hxr : r < x := hx.resolve_left hx0
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod i.val hilt hi, hmod j.val hjlt hj] at hm
  split_ifs at hm with hi0 hj0 hj0
  · exact ZMod.val_injective (2 * r) (by omega)
  · have : r < j.val := hj.resolve_left hj0; omega
  · have : r < i.val := hi.resolve_left hi0; omega
  · have : r < i.val := hi.resolve_left hi0
    have : r < j.val := hj.resolve_left hj0
    exact ZMod.val_injective (2 * r) (by omega)

private lemma zmod_val_sub_one {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r)) :
    (i - 1).val = if i.val = 0 then 2 * r - 1 else i.val - 1 := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hi := i.val_lt
  split_ifs with h0
  · have hi0 : i = 0 := ZMod.val_injective (2 * r) (by simpa using h0)
    rw [hi0, zero_sub]
    have hneg : (-1 : ZMod (2 * r)) = ((2 * r - 1 : ℕ) : ZMod (2 * r)) := by
      rw [eq_comm, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self, zero_sub]
    rw [hneg, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · have hsub : i - 1 = ((i.val - 1 : ℕ) : ZMod (2 * r)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
    rw [hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_val_neg_sub_one {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r)) :
    ((-1 : ZMod (2 * r)) - i).val = 2 * r - 1 - i.val := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hi := i.val_lt
  have heq : (-1 : ZMod (2 * r)) - i = ((2 * r - 1 - i.val : ℕ) : ZMod (2 * r)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      Nat.cast_one, ZMod.natCast_zmod_val, zero_sub]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_val_r_sub_one_sub {r : ℕ} (hr : 1 ≤ r) (i : ZMod (2 * r)) :
    (((r - 1 : ℕ) : ZMod (2 * r)) - i).val =
      if i.val < r then r - 1 - i.val else 3 * r - 1 - i.val := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hi := i.val_lt
  split_ifs with hlt
  · have heq : ((r - 1 : ℕ) : ZMod (2 * r)) - i = ((r - 1 - i.val : ℕ) : ZMod (2 * r)) := by
      rw [eq_comm, Nat.cast_sub (by omega), ZMod.natCast_zmod_val]
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · have h3r : (3 * r - 1 - i.val : ℕ) + i.val = 2 * r + (r - 1) := by omega
    have hcast : ((3 * r - 1 - i.val : ℕ) : ZMod (2 * r)) + ((i.val : ℕ) : ZMod (2 * r)) =
        ((2 * r + (r - 1) : ℕ) : ZMod (2 * r)) := by
      rw [← Nat.cast_add, h3r]
    rw [ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_self, zero_add] at hcast
    have heq : ((r - 1 : ℕ) : ZMod (2 * r)) - i = ((3 * r - 1 - i.val : ℕ) : ZMod (2 * r)) :=
      (eq_sub_of_add_eq hcast).symm
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

private lemma zmod_coprime_two_pow {a m : ℕ} (hodd : ¬ 2 ∣ a) :
    Nat.Coprime a (2 ^ m) :=
  (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd).symm).pow_right m

end ZModHelpers

/-! ### 2. Explicit Complete Mappings on Base $2$-Group Families -/

namespace Group

section BaseFamilies

/-- Unified 4-branch complete mapping for dihedral ($d = 0$) and generalized quaternion ($d = r$
even) multiplication laws on $G \simeq \mathbb{Z}/2r\mathbb{Z} \oplus \mathbb{Z}/2r\mathbb{Z}$. -/
private theorem hasCompleteMapping_dihedral_quaternion_core {G : Type*} [Mul G] [Finite G]
    {r d : ℕ} (hr : 1 ≤ r) (hd : Even d)
    (mk0 mk1 : ZMod (2 * r) → G)
    (hcases : ∀ g : G, (∃ i, g = mk0 i) ∨ (∃ i, g = mk1 i))
    (h0_ne_1 : ∀ i j, mk0 i ≠ mk1 j)
    (hmk0_inj : Function.Injective mk0) (hmk1_inj : Function.Injective mk1)
    (hmul00 : ∀ i j, mk0 i * mk0 j = mk0 (i + j))
    (hmul01 : ∀ i j, mk0 i * mk1 j = mk1 (j - i))
    (hmul10 : ∀ i j, mk1 i * mk0 j = mk1 (i + j))
    (hmul11 : ∀ i j, mk1 i * mk1 j = mk0 ((d : ZMod (2 * r)) + j - i)) :
    HasCompleteMapping G := by
  classical
  have : NeZero (2 * r) := neZero_two_mul hr
  let θ : G → G := fun g ↦
    if h : ∃ i, g = mk0 i then
      let i := h.choose
      if i.val < r then mk0 i else mk1 (-1 - i)
    else
      let i := ((hcases g).resolve_left h).choose
      if i.val < r then mk1 (-1 - i) else mk0 i
  have hθ0 : ∀ i, θ (mk0 i) = if i.val < r then mk0 i else mk1 (-1 - i) := fun i ↦ by
    have hex : ∃ j, mk0 i = mk0 j := ⟨i, rfl⟩
    have hc : hex.choose = i := hmk0_inj hex.choose_spec.symm
    simp only [θ, dite_eq_left_of_eq_true (eq_true hex), hc]
  have hθ1 : ∀ i, θ (mk1 i) = if i.val < r then mk1 (-1 - i) else mk0 i := fun i ↦ by
    have hnot : ¬ ∃ j, mk1 i = mk0 j := fun ⟨j, hj⟩ ↦ h0_ne_1 j i hj.symm
    have hc : ((hcases (mk1 i)).resolve_left hnot).choose = i :=
      hmk1_inj ((hcases (mk1 i)).resolve_left hnot).choose_spec.symm
    simp only [θ, dite_eq_right_of_eq_false (eq_false hnot), hc]
  have hθ_inj : Function.Injective θ := by
    intro g₁ g₂ heq
    rcases hcases g₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcases g₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hθ0, hθ0] at heq; split_ifs at heq with hi hj hj
      · exact congrArg mk0 (hmk0_inj heq)
      · exact absurd heq (h0_ne_1 _ _)
      · exact absurd heq.symm (h0_ne_1 _ _)
      · exact congrArg mk0 (sub_right_inj.mp (hmk1_inj heq))
    · rw [hθ0, hθ1] at heq; split_ifs at heq with hi hj hj
      · exact absurd heq (h0_ne_1 _ _)
      · have hij := hmk0_inj heq; subst hij; omega
      · have hval := congrArg ZMod.val (hmk1_inj heq)
        rw [zmod_val_neg_sub_one hr i, zmod_val_neg_sub_one hr j] at hval
        have := i.val_lt; have := j.val_lt; omega
      · exact absurd heq.symm (h0_ne_1 _ _)
    · rw [hθ1, hθ0] at heq; split_ifs at heq with hi hj hj
      · exact absurd heq.symm (h0_ne_1 _ _)
      · have hval := congrArg ZMod.val (hmk1_inj heq)
        rw [zmod_val_neg_sub_one hr i, zmod_val_neg_sub_one hr j] at hval
        have := i.val_lt; have := j.val_lt; omega
      · have hij := hmk0_inj heq; subst hij; omega
      · exact absurd heq (h0_ne_1 _ _)
    · rw [hθ1, hθ1] at heq; split_ifs at heq with hi hj hj
      · exact congrArg mk1 (sub_right_inj.mp (hmk1_inj heq))
      · exact absurd heq.symm (h0_ne_1 _ _)
      · exact absurd heq (h0_ne_1 _ _)
      · exact congrArg mk1 (hmk0_inj heq)
  have hodd1 : Odd 1 := ⟨0, rfl⟩
  have hmul_inj : Function.Injective (fun g : G ↦ g * θ g) := by
    intro g₁ g₂ heq
    rcases hcases g₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcases g₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only at heq; rw [hθ0, hθ0] at heq; split_ifs at heq with hi hj hj
      · rw [hmul00, hmul00] at heq
        have h2 : (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * i =
            (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * j := by
          simpa [two_mul] using hmk0_inj heq
        exact congrArg mk0 (zmod_two_mul_eq_of_lt_r hr (Nat.coprime_one_left r) hi hj h2)
      · rw [hmul00, hmul01] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul01, hmul00] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul01, hmul01] at heq
        have hij := hmk1_inj heq
        have h2 : (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * i =
            (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * j := by
          have hneg : -(2 * i) = -(2 * j) := by linear_combination hij
          simpa using neg_inj.mp hneg
        exact congrArg mk0 (zmod_two_mul_eq_of_ge_r hr (Nat.coprime_one_left r)
          (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj) h2)
    · dsimp only at heq; rw [hθ0, hθ1] at heq; split_ifs at heq with hi hj hj
      · rw [hmul00, hmul11] at heq
        have hij := hmk0_inj heq; obtain ⟨m, rfl⟩ := hd
        have hrhs : (↑(m + m) : ZMod (2 * r)) + (-1 - j) - j =
            2 * ((m : ZMod (2 * r)) - j) - ((1 : ℕ) : ZMod (2 * r)) := by push_cast; ring
        rw [← two_mul, hrhs] at hij
        have hpar1 := zmod_val_two_mul_parity hr i
        have hpar2 := zmod_val_two_mul_sub_odd hr ((m : ZMod (2 * r)) - j) hodd1
        rw [← hij] at hpar2; omega
      · rw [hmul00, hmul10] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul01, hmul11] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul01, hmul10] at heq
        have hij := hmk1_inj heq
        have hlhs : (-1 - i) - i = 2 * (-i) - ((1 : ℕ) : ZMod (2 * r)) := by push_cast; ring
        rw [hlhs, ← two_mul] at hij
        have hpar1 := zmod_val_two_mul_sub_odd hr (-i) hodd1
        have hpar2 := zmod_val_two_mul_parity hr j
        rw [hij] at hpar1; omega
    · dsimp only at heq; rw [hθ1, hθ0] at heq; split_ifs at heq with hi hj hj
      · rw [hmul11, hmul00] at heq
        have hij := hmk0_inj heq; obtain ⟨m, rfl⟩ := hd
        have hlhs : (↑(m + m) : ZMod (2 * r)) + (-1 - i) - i =
            2 * ((m : ZMod (2 * r)) - i) - ((1 : ℕ) : ZMod (2 * r)) := by push_cast; ring
        rw [hlhs, ← two_mul] at hij
        have hpar1 := zmod_val_two_mul_sub_odd hr ((m : ZMod (2 * r)) - i) hodd1
        have hpar2 := zmod_val_two_mul_parity hr j
        rw [hij] at hpar1; omega
      · rw [hmul11, hmul01] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul10, hmul00] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul10, hmul01] at heq
        have hij := hmk1_inj heq
        have hrhs : (-1 - j) - j = 2 * (-j) - ((1 : ℕ) : ZMod (2 * r)) := by push_cast; ring
        rw [← two_mul, hrhs] at hij
        have hpar1 := zmod_val_two_mul_parity hr i
        have hpar2 := zmod_val_two_mul_sub_odd hr (-j) hodd1
        rw [← hij] at hpar2; omega
    · dsimp only at heq; rw [hθ1, hθ1] at heq; split_ifs at heq with hi hj hj
      · rw [hmul11, hmul11] at heq
        have hij := hmk0_inj heq
        have h2 : (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * i =
            (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * j := by
          have hneg : -(2 * i) = -(2 * j) := by linear_combination hij
          simpa using neg_inj.mp hneg
        exact congrArg mk1 (zmod_two_mul_eq_of_lt_r hr (Nat.coprime_one_left r) hi hj h2)
      · rw [hmul11, hmul10] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul10, hmul11] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul10, hmul10] at heq
        have h2 : (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * i =
            (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * j := by
          simpa [two_mul] using hmk1_inj heq
        exact congrArg mk1 (zmod_two_mul_eq_of_ge_r hr (Nat.coprime_one_left r)
          (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj) h2)
  exact hasCompleteMapping_iff.mpr ⟨θ, isCompleteMapping_iff.mpr
    ⟨Finite.injective_iff_bijective.mp hθ_inj, Finite.injective_iff_bijective.mp hmul_inj⟩⟩

/-- Every dihedral group $D_{2r}$ of order $4r$ ($r \ge 1$) admits a complete mapping. -/
theorem hasCompleteMapping_dihedralGroup_two_mul {r : ℕ} (hr : 1 ≤ r) :
    HasCompleteMapping (DihedralGroup (2 * r)) := by
  have : NeZero (2 * r) := neZero_two_mul hr
  refine hasCompleteMapping_dihedral_quaternion_core hr ⟨0, rfl⟩
    DihedralGroup.r DihedralGroup.sr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i | i)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · intro i j h; cases h
  · intro i j h; cases h; rfl
  · intro i j h; cases h; rfl
  · intro i j; rfl
  · intro i j; rfl
  · intro i j; rfl
  · intro i j; simp [DihedralGroup.sr_mul_sr]

/-- Every generalized quaternion group $Q_r$ with $r \ge 2$ even admits a complete mapping. -/
theorem hasCompleteMapping_quaternionGroup_of_even {r : ℕ} (hr : 2 ≤ r) (heven : Even r) :
    HasCompleteMapping (QuaternionGroup r) := by
  have hr1 : 1 ≤ r := by omega
  have : NeZero (2 * r) := neZero_two_mul hr1
  have : NeZero r := ⟨by omega⟩
  have : Finite (QuaternionGroup r) := Finite.of_fintype (QuaternionGroup r)
  refine hasCompleteMapping_dihedral_quaternion_core hr1 heven
    QuaternionGroup.a QuaternionGroup.xa ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i | i)
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  · intro i j h; cases h
  · intro i j h; cases h; rfl
  · intro i j h; cases h; rfl
  · intro i j; rfl
  · intro i j; rfl
  · intro i j; rfl
  · intro i j; simp [QuaternionGroup.xa_mul_xa, add_sub_assoc]

/-- Unified 4-branch complete mapping for `SplitMetacyclicGroup (2 * r) 2 u hu`: given a predicate
`P : ZMod (2 * r) → Prop` and bijection `ψ : ZMod (2 * r) → ZMod (2 * r)` mapping `P` into
`val < r` and `¬P` into `r ≤ val` such that `i + u * ψ i = 2 * k * i + c` with `c` odd and
`i ↦ 2 * k * i` injective on `P` and on `¬P`, the group admits a complete mapping. -/
private theorem hasCompleteMapping_splitMetacyclic_core {r : ℕ} (hr : 1 ≤ r)
    (u : (ZMod (2 * r))ˣ) (hu : u ^ 2 = 1)
    (P : ZMod (2 * r) → Prop) (ψ : ZMod (2 * r) → ZMod (2 * r))
    (hψ_inj : Function.Injective ψ)
    (hψ_lt : ∀ i, P i → (ψ i).val < r) (hψ_ge : ∀ i, ¬ P i → r ≤ (ψ i).val)
    (k : ℕ) (hodd_par : ∀ i, (i + (u : ZMod (2 * r)) * ψ i).val % 2 = 1)
    (hlin_eq : ∀ i j, i + (u : ZMod (2 * r)) * ψ i = j + (u : ZMod (2 * r)) * ψ j →
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
        (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j)
    (hinj_P : ∀ i j, P i → P j →
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
        (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j → i = j)
    (hinj_nP : ∀ i j, ¬ P i → ¬ P j →
      (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * i =
        (2 : ZMod (2 * r)) * (k : ZMod (2 * r)) * j → i = j) :
    HasCompleteMapping (SplitMetacyclicGroup (2 * r) 2 u hu) := by
  classical
  have : NeZero (2 * r) := neZero_two_mul hr
  let G := SplitMetacyclicGroup (2 * r) 2 u hu
  let mk0 (i : ZMod (2 * r)) : G := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 0⟩
  let mk1 (i : ZMod (2 * r)) : G := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
  have hcases : ∀ g : G, (∃ i, g = mk0 i) ∨ (∃ i, g = mk1 i) := fun ⟨x, y⟩ ↦ by
    have hy : Multiplicative.toAdd y = 0 ∨ Multiplicative.toAdd y = 1 := by
      generalize h : Multiplicative.toAdd y = z; fin_cases z
      · left; rfl
      · right; rfl
    rcases hy with h0 | h1
    · left; exact ⟨Multiplicative.toAdd x, by ext <;> simp [mk0, ← h0]⟩
    · right; exact ⟨Multiplicative.toAdd x, by ext <;> simp [mk1, ← h1]⟩
  have hmul00 : ∀ i j, mk0 i * mk0 j = mk0 (i + j) := fun i j ↦ by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd i *
        SplitMetacyclicGroup.action (2 * r) 2 u hu 1 (Multiplicative.ofAdd j) =
        Multiplicative.ofAdd (i + j)
      rw [map_one, MulAut.one_apply, ← ofAdd_add]
    · change (1 : Multiplicative (ZMod 2)) * 1 = 1; simp
  have hmul01 : ∀ i j, mk0 i * mk1 j = mk1 (i + j) := fun i j ↦ by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd i *
        SplitMetacyclicGroup.action (2 * r) 2 u hu 1 (Multiplicative.ofAdd j) =
        Multiplicative.ofAdd (i + j)
      rw [map_one, MulAut.one_apply, ← ofAdd_add]
    · change (1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 1
      simp
  have hmul10 : ∀ i j, mk1 i * mk0 j = mk1 (i + (u : ZMod (2 * r)) * j) := fun i j ↦ by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd i *
        SplitMetacyclicGroup.action (2 * r) 2 u hu (Multiplicative.ofAdd 1)
          (Multiplicative.ofAdd j) = Multiplicative.ofAdd (i + (u : ZMod (2 * r)) * j)
      rw [SplitMetacyclicGroup.action_ofAdd_one]; rfl
    · change Multiplicative.ofAdd (1 : ZMod 2) * 1 = Multiplicative.ofAdd 1; simp
  have hmul11 : ∀ i j, mk1 i * mk1 j = mk0 (i + (u : ZMod (2 * r)) * j) := fun i j ↦ by
    apply SemidirectProduct.ext
    · change Multiplicative.ofAdd i *
        SplitMetacyclicGroup.action (2 * r) 2 u hu (Multiplicative.ofAdd 1)
          (Multiplicative.ofAdd j) = Multiplicative.ofAdd (i + (u : ZMod (2 * r)) * j)
      rw [SplitMetacyclicGroup.action_ofAdd_one]; rfl
    · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = Multiplicative.ofAdd 0
      rw [← ofAdd_add, show (1 : ZMod 2) + 1 = 0 by decide]
  let θ : G → G := fun g ↦
    let i := Multiplicative.toAdd g.left
    if Multiplicative.toAdd g.right = 0 then
      if i.val < r then mk0 i else mk1 i
    else
      if P i then mk1 (ψ i) else mk0 (ψ i)
  have hθ0 : ∀ i, θ (mk0 i) = if i.val < r then mk0 i else mk1 i := fun i ↦ by
    dsimp only [θ, mk0]; simp
  have hθ1 : ∀ i, θ (mk1 i) = if P i then mk1 (ψ i) else mk0 (ψ i) := fun i ↦ by
    dsimp only [θ, mk1]; simp
  have h0_ne_1 : ∀ i j, mk0 i ≠ mk1 j := fun i j h ↦ by
    have h2 : (0 : ZMod 2) = 1 := by
      simpa [mk0, mk1] using congrArg (fun g : G ↦ Multiplicative.toAdd g.right) h
    exact absurd h2 (by decide)
  have hmk0_inj : Function.Injective mk0 := fun i j h ↦ by
    simpa [mk0] using congrArg (fun g : G ↦ Multiplicative.toAdd g.left) h
  have hmk1_inj : Function.Injective mk1 := fun i j h ↦ by
    simpa [mk1] using congrArg (fun g : G ↦ Multiplicative.toAdd g.left) h
  have hθ_inj : Function.Injective θ := by
    intro g₁ g₂ heq
    rcases hcases g₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcases g₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hθ0, hθ0] at heq; split_ifs at heq with hi hj hj
      · exact congrArg mk0 (hmk0_inj heq)
      · exact absurd heq (h0_ne_1 _ _)
      · exact absurd heq.symm (h0_ne_1 _ _)
      · exact congrArg mk0 (hmk1_inj heq)
    · rw [hθ0, hθ1] at heq; split_ifs at heq with hi hj hj
      · exact absurd heq (h0_ne_1 _ _)
      · have hval := congrArg ZMod.val (hmk0_inj heq); have := hψ_ge j hj; omega
      · have hval := congrArg ZMod.val (hmk1_inj heq); have := hψ_lt j hj; omega
      · exact absurd heq.symm (h0_ne_1 _ _)
    · rw [hθ1, hθ0] at heq; split_ifs at heq with hi hj hj
      · exact absurd heq.symm (h0_ne_1 _ _)
      · have hval := congrArg ZMod.val (hmk1_inj heq); have := hψ_lt i hi; omega
      · have hval := congrArg ZMod.val (hmk0_inj heq); have := hψ_ge i hi; omega
      · exact absurd heq (h0_ne_1 _ _)
    · rw [hθ1, hθ1] at heq; split_ifs at heq with hi hj hj
      · exact congrArg mk1 (hψ_inj (hmk1_inj heq))
      · exact absurd heq.symm (h0_ne_1 _ _)
      · exact absurd heq (h0_ne_1 _ _)
      · exact congrArg mk1 (hψ_inj (hmk0_inj heq))
  have hmul_inj : Function.Injective (fun g : G ↦ g * θ g) := by
    intro g₁ g₂ heq
    rcases hcases g₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hcases g₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · dsimp only at heq; rw [hθ0, hθ0] at heq; split_ifs at heq with hi hj hj
      · rw [hmul00, hmul00] at heq
        have h2 : (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * i =
            (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * j := by
          simpa [two_mul] using hmk0_inj heq
        exact congrArg mk0 (zmod_two_mul_eq_of_lt_r hr (Nat.coprime_one_left r) hi hj h2)
      · rw [hmul00, hmul01] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul01, hmul00] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul01, hmul01] at heq
        have h2 : (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * i =
            (2 : ZMod (2 * r)) * ((1 : ℕ) : ZMod (2 * r)) * j := by
          simpa [two_mul] using hmk1_inj heq
        exact congrArg mk0 (zmod_two_mul_eq_of_ge_r hr (Nat.coprime_one_left r)
          (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj) h2)
    · dsimp only at heq; rw [hθ0, hθ1] at heq; split_ifs at heq with hi hj hj
      · rw [hmul00, hmul11] at heq
        have hij := hmk0_inj heq; rw [← two_mul] at hij
        have h1 := zmod_val_two_mul_parity hr i; have h2 := hodd_par j; rw [← hij] at h2; omega
      · rw [hmul00, hmul10] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul01, hmul11] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul01, hmul10] at heq
        have hij := hmk1_inj heq; rw [← two_mul] at hij
        have h1 := zmod_val_two_mul_parity hr i; have h2 := hodd_par j; rw [← hij] at h2; omega
    · dsimp only at heq; rw [hθ1, hθ0] at heq; split_ifs at heq with hi hj hj
      · rw [hmul11, hmul00] at heq
        have hij := hmk0_inj heq; rw [← two_mul] at hij
        have h1 := zmod_val_two_mul_parity hr j; have h2 := hodd_par i; rw [hij] at h2; omega
      · rw [hmul11, hmul01] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul10, hmul00] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul10, hmul01] at heq
        have hij := hmk1_inj heq; rw [← two_mul] at hij
        have h1 := zmod_val_two_mul_parity hr j; have h2 := hodd_par i; rw [hij] at h2; omega
    · dsimp only at heq; rw [hθ1, hθ1] at heq; split_ifs at heq with hi hj hj
      · rw [hmul11, hmul11] at heq
        exact congrArg mk1 (hinj_P i j hi hj (hlin_eq i j (hmk0_inj heq)))
      · rw [hmul11, hmul10] at heq; exact absurd heq (h0_ne_1 _ _)
      · rw [hmul10, hmul11] at heq; exact absurd heq.symm (h0_ne_1 _ _)
      · rw [hmul10, hmul10] at heq
        exact congrArg mk1 (hinj_nP i j hi hj (hlin_eq i j (hmk1_inj heq)))
  let eFin : G ≃ ZMod (2 * r) × ZMod 2 :=
    { toFun := fun g ↦ (Multiplicative.toAdd g.left, Multiplicative.toAdd g.right)
      invFun := fun p ↦ ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have : Finite G := Finite.of_equiv _ eFin.symm
  exact hasCompleteMapping_iff.mpr ⟨θ, isCompleteMapping_iff.mpr
    ⟨Finite.injective_iff_bijective.mp hθ_inj, Finite.injective_iff_bijective.mp hmul_inj⟩⟩

private theorem hasCompleteMapping_splitMetacyclic_pos {r c : ℕ} (hr : 1 ≤ r)
    (hcop : Nat.Coprime (c + 1) r) (u : (ZMod (2 * r))ˣ) (hu : u ^ 2 = 1)
    (hu_val : (u : ZMod (2 * r)) = ((2 * c + 1 : ℕ) : ZMod (2 * r))) :
    HasCompleteMapping (SplitMetacyclicGroup (2 * r) 2 u hu) := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have hlin : ∀ i : ZMod (2 * r), i + (u : ZMod (2 * r)) * (i - 1) =
      2 * ((c + 1 : ℕ) : ZMod (2 * r)) * i - ((2 * c + 1 : ℕ) : ZMod (2 * r)) := fun i ↦ by
    rw [hu_val]; push_cast; ring
  refine hasCompleteMapping_splitMetacyclic_core hr u hu
    (fun i ↦ 1 ≤ i.val ∧ i.val ≤ r) (fun i ↦ i - 1) (fun _ _ h ↦ sub_left_inj.mp h)
    (fun i hi ↦ by rw [zmod_val_sub_one hr i]; split_ifs <;> omega)
    (fun i hi ↦ by rw [zmod_val_sub_one hr i]; split_ifs <;> omega)
    (c + 1)
    (fun i ↦ by
      rw [hlin, mul_assoc]
      exact zmod_val_two_mul_sub_odd hr (((c + 1 : ℕ) : ZMod (2 * r)) * i) ⟨c, rfl⟩)
    (fun i j h ↦ by rw [hlin, hlin, sub_left_inj] at h; exact h)
    (fun i j hi hj h ↦ zmod_two_mul_eq_of_one_le_le_r hr hcop hi.1 hi.2 hj.1 hj.2 h)
    (fun i j hi hj h ↦ zmod_two_mul_eq_of_zero_or_gt_r hr hcop (by omega) (by omega) h)

private lemma hasCompleteMapping_splitMetacyclic_congr {m n d : ℕ} (hmn : m = n)
    (u : (ZMod m)ˣ) (hu : u ^ d = 1)
    (h : HasCompleteMapping (SplitMetacyclicGroup n d
      (Units.map (ZMod.ringEquivCongr hmn).toMonoidHom u)
      (by rw [← map_pow, hu, map_one]))) :
    HasCompleteMapping (SplitMetacyclicGroup m d u hu) := by
  subst hmn
  have hu_eq : Units.map (ZMod.ringEquivCongr rfl).toMonoidHom u = u := by
    rw [ZMod.ringEquivCongr_refl]; ext; rfl
  convert h <;> exact hu_eq.symm

/-- Every direct product $C_2 \times C_{2r}$ ($r \ge 1$) admits a complete mapping. -/
theorem hasCompleteMapping_zmod_two_prod_two_mul {r : ℕ} (hr : 1 ≤ r) :
    HasCompleteMapping (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * r))) := by
  have : NeZero (2 * r) := neZero_two_mul hr
  have h1 : ((1 : (ZMod (2 * r))ˣ) : ZMod (2 * r)) = ((2 * 0 + 1 : ℕ) : ZMod (2 * r)) := by simp
  have hS := hasCompleteMapping_splitMetacyclic_pos hr (Nat.coprime_one_left r) 1 (one_pow 2) h1
  let e : Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * r)) ≃*
      SplitMetacyclicGroup (2 * r) 2 1 (one_pow 2) :=
    { toFun := fun p ↦ ⟨p.2, p.1⟩
      invFun := fun g ↦ (g.right, g.left)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun p q ↦ by
        ext
        · simp [SemidirectProduct.mul_left, SplitMetacyclicGroup.action_apply_toAdd]
        · simp [SemidirectProduct.mul_right] }
  exact (MulEquiv.hasCompleteMapping_iff e).mpr hS

/-- Every modular maximal-cyclic $2$-group $\mathrm{Mod}_{2, k}$ ($k \in \mathbb{N}$) admits a
complete mapping. -/
theorem hasCompleteMapping_modularMaximalCyclicGroup_two (k : ℕ) :
    HasCompleteMapping (ModularMaximalCyclicGroup 2 k) := by
  cases k with
  | zero =>
    exact (MulEquiv.hasCompleteMapping_iff ModularMaximalCyclicGroup.mulEquivDihedralFour).mpr
      (hasCompleteMapping_dihedralGroup_two_mul (r := 2) (by omega))
  | succ m =>
    let r : ℕ := 2 ^ (m + 2)
    have hr : 1 ≤ r := Nat.one_le_pow _ _ (by omega)
    have hr_eq : 2 ^ (m + 1 + 2) = 2 * r := by
      change 2 ^ (m + 3) = 2 * 2 ^ (m + 2); rw [pow_succ']
    let c : ℕ := 2 ^ (m + 1)
    have hcop : Nat.Coprime (c + 1) r := zmod_coprime_two_pow (by
      have h2c : 2 ∣ c := ⟨2 ^ m, by dsimp [c]; rw [pow_succ']⟩; omega)
    let eR : ZMod (2 ^ (m + 1 + 2)) ≃+* ZMod (2 * r) := ZMod.ringEquivCongr hr_eq
    let u : (ZMod (2 * r))ˣ := Units.map eR.toMonoidHom
      (ModularMaximalCyclicGroup.scaleUnit 2 (m + 1))
    have hu : u ^ 2 = 1 := by
      rw [← map_pow, ModularMaximalCyclicGroup.scaleUnit_pow, map_one]
    have hu_val : (u : ZMod (2 * r)) = ((2 * c + 1 : ℕ) : ZMod (2 * r)) := by
      have hs : (ModularMaximalCyclicGroup.scaleUnit 2 (m + 1) : ZMod (2 ^ (m + 1 + 2))) =
          ((2 * c + 1 : ℕ) : ZMod (2 ^ (m + 1 + 2))) := by
        change 1 + (2 : ZMod (2 ^ (m + 1 + 2))) ^ (m + 1 + 1) = _
        have h2c : 2 * c = 2 ^ (m + 1 + 1) := by dsimp [c]; rw [← pow_succ']
        rw [h2c]; push_cast; ring
      change eR (ModularMaximalCyclicGroup.scaleUnit 2 (m + 1) : ZMod (2 ^ (m + 1 + 2))) = _
      rw [hs, map_natCast]
    exact hasCompleteMapping_splitMetacyclic_congr hr_eq _ _
      (hasCompleteMapping_splitMetacyclic_pos hr hcop u hu hu_val)

/-- Every semidihedral $2$-group $SD_k$ ($k \in \mathbb{N}$) admits a complete mapping. -/
theorem hasCompleteMapping_semidihedralGroup (k : ℕ) :
    HasCompleteMapping (SemidihedralGroup k) := by
  let r : ℕ := 2 ^ (k + 2)
  have hr : 1 ≤ r := Nat.one_le_pow _ _ (by omega)
  have hr_eq : 2 ^ (k + 3) = 2 * r := by rw [pow_succ']
  let eR : ZMod (2 ^ (k + 3)) ≃+* ZMod (2 * r) := ZMod.ringEquivCongr hr_eq
  let u : (ZMod (2 * r))ˣ := Units.map eR.toMonoidHom (SemidihedralGroup.scaleUnit k)
  have hu : u ^ 2 = 1 := by rw [← map_pow, SemidihedralGroup.scaleUnit_sq, map_one]
  have hu_val : (u : ZMod (2 * r)) = (r : ZMod (2 * r)) - 1 := by
    change eR (SemidihedralGroup.scaleUnit k : ZMod (2 ^ (k + 3))) = _
    rw [SemidihedralGroup.val_scaleUnit, map_sub, map_pow, map_ofNat, map_one]; simp [r]
  let q : ℕ := 2 ^ (k + 1) + 1
  have hq_cop : Nat.Coprime q r := zmod_coprime_two_pow (by
    have : 2 ∣ 2 ^ (k + 1) := ⟨2 ^ k, by rw [pow_succ']⟩; dsimp [q]; omega)
  have h2r0 : (2 : ZMod (2 * r)) * (r : ZMod (2 * r)) = 0 := by
    rw [show (2 : ZMod (2 * r)) * (r : ZMod (2 * r)) = ((2 * r : ℕ) : ZMod (2 * r)) by
      push_cast; rfl]
    exact ZMod.natCast_self (2 * r)
  have hr2_0 : (r : ZMod (2 * r)) * (r : ZMod (2 * r)) = 0 := by
    have hdvd : 2 * r ∣ r * r := ⟨2 ^ (k + 1), by dsimp [r]; ring⟩
    rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have h2q : (2 : ZMod (2 * r)) * (q : ZMod (2 * r)) = (r : ZMod (2 * r)) + 2 := by
    have hnat : 2 * q = r + 2 := by dsimp [q, r]; ring
    have hcast : ((2 * q : ℕ) : ZMod (2 * r)) = ((r + 2 : ℕ) : ZMod (2 * r)) := by rw [hnat]
    simpa [Nat.cast_mul, Nat.cast_add] using hcast
  have hlin : ∀ i : ZMod (2 * r),
      i + (u : ZMod (2 * r)) * (((r - 1 : ℕ) : ZMod (2 * r)) - i) =
        (2 : ZMod (2 * r)) * (q : ZMod (2 * r)) * i + ((1 : ℕ) : ZMod (2 * r)) := fun i ↦ by
    rw [hu_val, Nat.cast_sub hr, Nat.cast_one, h2q]
    linear_combination hr2_0 - h2r0 - i * h2r0
  have hS : HasCompleteMapping (SplitMetacyclicGroup (2 * r) 2 u hu) :=
    hasCompleteMapping_splitMetacyclic_core hr u hu
      (fun i ↦ i.val < r) (fun i ↦ ((r - 1 : ℕ) : ZMod (2 * r)) - i)
      (fun _ _ h ↦ sub_right_inj.mp h)
      (fun i hi ↦ by rw [zmod_val_r_sub_one_sub hr i]; split_ifs; omega)
      (fun i hi ↦ by have := i.val_lt; rw [zmod_val_r_sub_one_sub hr i]; split_ifs; omega)
      q
      (fun i ↦ by
        rw [hlin, mul_assoc]
        exact zmod_val_two_mul_add_odd hr ((q : ZMod (2 * r)) * i) ⟨0, rfl⟩)
      (fun i j h ↦ by rw [hlin, hlin, add_left_inj] at h; exact h)
      (fun i j hi hj h ↦ zmod_two_mul_eq_of_lt_r hr hq_cop hi hj h)
      (fun i j hi hj h ↦
        zmod_two_mul_eq_of_ge_r hr hq_cop (Nat.le_of_not_lt hi) (Nat.le_of_not_lt hj) h)
  exact hasCompleteMapping_splitMetacyclic_congr hr_eq _ _ hS

/-- The elementary abelian $2$-group $(\mathbb{Z}/2\mathbb{Z})^3$ admits a complete mapping,
realized by the explicit automorphism $(a, b, c) \mapsto (c, a + c, b)$. -/
theorem hasCompleteMapping_fin_three_zmod_two :
    HasCompleteMapping (Fin 3 → Multiplicative (ZMod 2)) := by
  let θ : (Fin 3 → Multiplicative (ZMod 2)) → (Fin 3 → Multiplicative (ZMod 2)) := fun v i ↦
    match i with
    | ⟨0, _⟩ => v 2
    | ⟨1, _⟩ => v 0 * v 2
    | ⟨2, _⟩ => v 1
  have hθ_inj : Function.Injective θ := by
    intro u v h
    have h0 : u 2 = v 2 := congrFun h 0
    have h2 : u 1 = v 1 := congrFun h 2
    have h1 : u 0 * u 2 = v 0 * v 2 := congrFun h 1
    rw [h0] at h1
    have h0' : u 0 = v 0 := mul_right_cancel h1
    funext i; fin_cases i
    · exact h0'
    · exact h2
    · exact h0
  have hmul_inj : Function.Injective (fun v ↦ v * θ v) := by
    intro u v h
    have h0 : u 0 * u 2 = v 0 * v 2 := congrFun h 0
    have h1 : u 1 * (u 0 * u 2) = v 1 * (v 0 * v 2) := congrFun h 1
    have h2 : u 2 * u 1 = v 2 * v 1 := congrFun h 2
    rw [h0] at h1
    have hu1 : u 1 = v 1 := mul_right_cancel h1
    rw [hu1] at h2
    have hu2 : u 2 = v 2 := mul_right_cancel h2
    rw [hu2] at h0
    have hu0 : u 0 = v 0 := mul_right_cancel h0
    funext i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
  exact hasCompleteMapping_iff.mpr ⟨θ, isCompleteMapping_iff.mpr
    ⟨Finite.injective_iff_bijective.mp hθ_inj, Finite.injective_iff_bijective.mp hmul_inj⟩⟩

end BaseFamilies

end Group

/-! ### 3. Hall–Paige Theorem for Finite Non-Cyclic $2$-Groups -/

namespace IsPGroup

section HallPaigeTwoGroup

private lemma mul_comm_of_forall_sq_eq_one {G : Type*} [Group G]
    (hsq : ∀ x : G, x ^ 2 = 1) (a b : G) : a * b = b * a := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦ by
    rw [inv_eq_iff_mul_eq_one, ← sq]; exact hsq x
  calc a * b = (a * b)⁻¹ := (hinv _).symm
    _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
    _ = b * a := by rw [hinv, hinv]

private def mulEquivElemAbelianTwoProd :
    Multiplicative (Fin 2 → ZMod 2) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) where
  toFun v := (Multiplicative.ofAdd (Multiplicative.toAdd v 0),
    Multiplicative.ofAdd (Multiplicative.toAdd v 1))
  invFun p := Multiplicative.ofAdd fun i ↦
    if i = 0 then Multiplicative.toAdd p.1 else Multiplicative.toAdd p.2
  left_inv v := by
    apply Multiplicative.toAdd.injective
    funext i; fin_cases i <;> simp
  right_inv p := by ext <;> simp
  map_mul' u v := by ext <;> simp

private def mulEquivElemAbelianThree :
    Multiplicative (Fin 3 → ZMod 2) ≃* (Fin 3 → Multiplicative (ZMod 2)) where
  toFun v i := Multiplicative.ofAdd (Multiplicative.toAdd v i)
  invFun f := Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma hasCompleteMapping_kleinFour_elem :
    Group.HasCompleteMapping (Multiplicative (Fin 2 → ZMod 2)) :=
  (MulEquiv.hasCompleteMapping_iff mulEquivElemAbelianTwoProd).mpr
    (Group.hasCompleteMapping_zmod_two_prod_two_mul (r := 1) le_rfl)

private lemma exists_surjective_hom_killing_nonzero_fin_three (v : Fin 3 → ZMod 2) (hv : v ≠ 0) :
    ∃ f : Multiplicative (Fin 3 → ZMod 2) →* Multiplicative (Fin 2 → ZMod 2),
      Function.Surjective f ∧ f (Multiplicative.ofAdd v) = 1 := by
  have hex : ∃ i₀ : Fin 3, v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hv1 : v i₀ = 1 := by
    generalize h : v i₀ = c at hi₀ ⊢
    fin_cases c
    · exact absurd rfl hi₀
    · rfl
  let i₁ : Fin 3 := if i₀ = 0 then 1 else 0
  let i₂ : Fin 3 := if i₀ = 2 then 1 else 2
  have h10 : i₁ ≠ i₀ := by fin_cases i₀ <;> decide
  have h20 : i₂ ≠ i₀ := by fin_cases i₀ <;> decide
  have h12 : i₁ ≠ i₂ := by fin_cases i₀ <;> decide
  let φ : (Fin 3 → ZMod 2) →+ (Fin 2 → ZMod 2) :=
    { toFun := fun w j ↦
        if j = 0 then w i₁ + v i₁ * w i₀ else w i₂ + v i₂ * w i₀
      map_zero' := by funext j; split_ifs <;> simp
      map_add' := fun w₁ w₂ ↦ by
        funext j; dsimp only [Pi.add_apply]
        split_ifs <;> ring }
  refine ⟨φ.toMultiplicative, ?_, ?_⟩
  · intro y
    let u := Multiplicative.toAdd y
    let w : Fin 3 → ZMod 2 := fun k ↦ if k = i₁ then u 0 else if k = i₂ then u 1 else 0
    refine ⟨Multiplicative.ofAdd w, ?_⟩
    apply Multiplicative.toAdd.injective
    funext j; fin_cases j
    · simp [φ, w, h10.symm, h20.symm, u]
    · simp [φ, w, h10.symm, h20.symm, h12.symm, u]
  · apply Multiplicative.toAdd.injective
    funext j
    have hadd : ∀ a : ZMod 2, a + a = 0 := by decide
    fin_cases j <;> simp [φ, hv1, hadd]

private lemma exists_sq_eq_one_notMem_of_card_two_center {H : Type*} [Group H] [Finite H]
    (Z : Subgroup H) [Z.Normal]
    (hZ_card : Nat.card Z = 2)
    (hZ_le_center : Z ≤ Subgroup.center H)
    (hcomm_le_Z : commutator H ≤ Z)
    (hQ_equiv : Nonempty ((H ⧸ Z) ≃* Multiplicative (Fin 3 → ZMod 2))) :
    ∃ x : H, x ∉ Z ∧ x ^ 2 = 1 := by
  classical
  obtain ⟨eQ⟩ := hQ_equiv
  by_contra hall; push Not at hall
  have hZ_nontriv : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z0, hz0_ne⟩ := exists_ne (1 : Z)
  let _ := Fintype.ofFinite Z
  have hz0_sq : (z0 : H) ^ 2 = 1 := by
    have : z0 ^ 2 = 1 := hZ_card ▸ pow_card_eq_one' (x := z0)
    exact_mod_cast this
  have hZ_mem_eq : ∀ {z : H}, z ∈ Z → z ≠ 1 → z = (z0 : H) := fun {z} hz hz1 ↦ by
    have hcardZ : Fintype.card Z = 2 := by rw [← Nat.card_eq_fintype_card, hZ_card]
    have huniv : ({1, z0} : Finset Z) = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_pair hz0_ne.symm, Finset.card_univ, hcardZ]
    have hmem : (⟨z, hz⟩ : Z) ∈ ({1, z0} : Finset Z) := huniv.symm ▸ Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact absurd (congrArg Subtype.val h1) hz1
    · exact congrArg Subtype.val h2
  have hsq_mem_Z : ∀ x : H, x ^ 2 ∈ Z := fun x ↦ by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' Z) (x ^ 2) = 1
    rw [map_pow]; apply eQ.injective; rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective; funext i
    simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply]
    simp [nsmul_eq_mul, show (2 : ZMod 2) = 0 by decide]
  have hsq_eq_z0 : ∀ {x : H}, x ∉ Z → x ^ 2 = (z0 : H) := fun {x} hx ↦
    hZ_mem_eq (hsq_mem_Z x) (hall x hx)
  have hz0_cent : ∀ w : H, w * (z0 : H) = (z0 : H) * w :=
    Subgroup.mem_center_iff.mp (hZ_le_center z0.2)
  have hcomm_eq_z0 : ∀ {x y : H}, x ∉ Z → y ∉ Z → x * y ∉ Z → ⁅x, y⁆ = (z0 : H) := by
    intro x y hx hy hxy
    have hx_inv : x⁻¹ = (z0 : H) * x := by
      have h1 : x * ((z0 : H) * x) = 1 := by
        calc x * ((z0 : H) * x) = (z0 : H) * (x * x) := by rw [← mul_assoc, hz0_cent, mul_assoc]
          _ = (z0 : H) * (z0 : H) := by rw [← sq, hsq_eq_z0 hx]
          _ = 1 := by rw [← sq, hz0_sq]
      exact inv_eq_of_mul_eq_one_right h1
    have hy_inv : y⁻¹ = (z0 : H) * y := by
      have h1 : y * ((z0 : H) * y) = 1 := by
        calc y * ((z0 : H) * y) = (z0 : H) * (y * y) := by rw [← mul_assoc, hz0_cent, mul_assoc]
          _ = (z0 : H) * (z0 : H) := by rw [← sq, hsq_eq_z0 hy]
          _ = 1 := by rw [← sq, hz0_sq]
      exact inv_eq_of_mul_eq_one_right h1
    calc ⁅x, y⁆ = x * y * ((z0 : H) * x) * ((z0 : H) * y) := by
          rw [commutatorElement_def, hx_inv, hy_inv]
      _ = (z0 : H) * ((x * y * x) * (z0 : H)) * y := by
          rw [← mul_assoc (x * y), hz0_cent (x * y)]; group
      _ = (z0 : H) * ((z0 : H) * (x * y * x)) * y := by rw [hz0_cent]
      _ = (z0 : H) ^ 2 * ((x * y) ^ 2) := by rw [sq, sq]; group
      _ = (z0 : H) := by rw [hz0_sq, one_mul, hsq_eq_z0 hxy]
  have hcomm_mul : ∀ a b c : H, ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := fun a b c ↦ by
    have hc_mem : ⁅a, c⁆ ∈ Z := hcomm_le_Z (Subgroup.commutator_mem_commutator (Subgroup.mem_top a)
      (Subgroup.mem_top c))
    calc ⁅a, b * c⁆ = a * (b * c) * a⁻¹ * (b * c)⁻¹ := commutatorElement_def a (b * c)
      _ = a * b * a⁻¹ * ⁅a, c⁆ * b⁻¹ := by rw [commutatorElement_def]; group
      _ = a * b * a⁻¹ * (b⁻¹ * ⁅a, c⁆) := by
          rw [mul_assoc, (Subgroup.mem_center_iff.mp (hZ_le_center hc_mem) b⁻¹).symm]
      _ = ⁅a, b⁆ * ⁅a, c⁆ := by rw [commutatorElement_def]; group
  let basis (k : Fin 3) : Multiplicative (Fin 3 → ZMod 2) :=
    Multiplicative.ofAdd (fun i ↦ if i = k then 1 else 0)
  have hlift : ∀ k : Fin 3, ∃ x : H, eQ (QuotientGroup.mk' Z x) = basis k := fun k ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective Z (eQ.symm (basis k))
    exact ⟨x, by rw [hx, eQ.apply_symm_apply]⟩
  obtain ⟨x1, hx1⟩ := hlift 0
  obtain ⟨x2, hx2⟩ := hlift 1
  obtain ⟨x3, hx3⟩ := hlift 2
  have hnotZ : ∀ {x : H}, eQ (QuotientGroup.mk' Z x) ≠ 1 → x ∉ Z := fun {x} hne hxZ ↦
    hne (by rw [show QuotientGroup.mk' Z x = 1 from (QuotientGroup.eq_one_iff x).mpr hxZ, map_one])
  have hx1_notZ : x1 ∉ Z := hnotZ (by
    rw [hx1]; intro h; have h0 := congrFun (congrArg Multiplicative.toAdd h) 0; simp [basis] at h0)
  have hx2_notZ : x2 ∉ Z := hnotZ (by
    rw [hx2]; intro h; have h0 := congrFun (congrArg Multiplicative.toAdd h) 1; simp [basis] at h0)
  have hx3_notZ : x3 ∉ Z := hnotZ (by
    rw [hx3]; intro h; have h0 := congrFun (congrArg Multiplicative.toAdd h) 2; simp [basis] at h0)
  have hx12_notZ : x1 * x2 ∉ Z := hnotZ (by
    rw [map_mul, map_mul, hx1, hx2]; intro h
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0; simp [basis] at h0)
  have hx13_notZ : x1 * x3 ∉ Z := hnotZ (by
    rw [map_mul, map_mul, hx1, hx3]; intro h
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0; simp [basis] at h0)
  have hx23_notZ : x2 * x3 ∉ Z := hnotZ (by
    rw [map_mul, map_mul, hx2, hx3]; intro h
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 1; simp [basis] at h0)
  have hx123_notZ : x1 * (x2 * x3) ∉ Z := hnotZ (by
    rw [map_mul, map_mul, map_mul, map_mul, hx1, hx2, hx3]; intro h
    have h0 := congrFun (congrArg Multiplicative.toAdd h) 0; simp [basis] at h0)
  have h1 := hcomm_eq_z0 hx1_notZ hx2_notZ hx12_notZ
  have h2 := hcomm_eq_z0 hx1_notZ hx3_notZ hx13_notZ
  have h3 := hcomm_eq_z0 hx1_notZ hx23_notZ hx123_notZ
  rw [hcomm_mul, h1, h2, ← sq, hz0_sq] at h3
  exact hz0_ne (Subtype.ext h3.symm)

private lemma hasCompleteMapping_of_not_isCyclic_aux :
    ∀ n : ℕ, ∀ {G : Type*} [Group G] [Finite G],
      Nat.card G = n → IsPGroup 2 G → ¬ IsCyclic G → Group.HasCompleteMapping G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hcardG hP hnc
    classical
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨m, hm_card⟩ := hP.exists_card_eq
    have hm_ge2 : 2 ≤ m := _root_.IsPGroup.two_le_of_card_two_pow_not_isCyclic hm_card hnc
    by_cases hmax : ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2
    · obtain ⟨A, hAcyc, hAidx⟩ := hmax
      rcases _root_.IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
          hm_card hnc hAidx with
        he | ⟨_, ⟨e⟩⟩ | ⟨hm3, he⟩ | ⟨hm3, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
      · have hpos : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by rw [← pow_succ']; congr 1; omega
        rw [hpos] at he
        obtain ⟨e⟩ := he
        exact (MulEquiv.hasCompleteMapping_iff e).mpr
          (Group.hasCompleteMapping_zmod_two_prod_two_mul (Nat.one_le_pow _ _ (by omega)))
      · exact (MulEquiv.hasCompleteMapping_iff e).mpr
          (Group.hasCompleteMapping_modularMaximalCyclicGroup_two (m - 3))
      · have hpos : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by rw [← pow_succ']; congr 1; omega
        rw [hpos] at he
        obtain ⟨e⟩ := he
        exact (MulEquiv.hasCompleteMapping_iff e).mpr
          (Group.hasCompleteMapping_dihedralGroup_two_mul (Nat.one_le_pow _ _ (by omega)))
      · have h2 : 2 ≤ 2 ^ (m - 2) := by
          have : 2 ^ 1 ≤ 2 ^ (m - 2) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        have heven : Even (2 ^ (m - 2)) :=
          ⟨2 ^ (m - 3), by rw [← two_mul, ← pow_succ']; congr 1; omega⟩
        exact (MulEquiv.hasCompleteMapping_iff e).mpr
          (Group.hasCompleteMapping_quaternionGroup_of_even h2 heven)
      · exact (MulEquiv.hasCompleteMapping_iff e).mpr
          (Group.hasCompleteMapping_semidihedralGroup (m - 4))
    · push Not at hmax
      set r : ℕ := _root_.Group.rank G with hr_def
      have hr_ge2 : 2 ≤ r := by
        have h1 : ¬ r ≤ 1 := fun h ↦ hnc (_root_.Group.isCyclic_iff_rank_le_one.mpr h)
        omega
      obtain ⟨eQ⟩ := hP.nonempty_quotient_frattini_mulEquiv
      change (G ⧸ frattini G) ≃* Multiplicative (Fin r → ZMod 2) at eQ
      have hcard_lt_of_index_four : ∀ {N : Subgroup G}, N.index = 4 → Nat.card N < n := by
        intro N hNidx
        have hmul := N.card_mul_index
        rw [hNidx, hcardG] at hmul
        have hpos : 0 < Nat.card N := Nat.card_pos
        omega
      have hclose_of_proj : ∀ (f : Multiplicative (Fin r → ZMod 2) →*
          Multiplicative (Fin 2 → ZMod 2)), Function.Surjective f →
          let π : G →* Multiplicative (Fin 2 → ZMod 2) :=
            f.comp (eQ.toMonoidHom.comp (QuotientGroup.mk' (frattini G)))
          ¬ IsCyclic π.ker → Group.HasCompleteMapping G := by
        intro f hf π hker_nc
        have hπ_surj : Function.Surjective π :=
          hf.comp (eQ.surjective.comp (QuotientGroup.mk'_surjective (frattini G)))
        have hQ_equiv : (G ⧸ π.ker) ≃* Multiplicative (Fin 2 → ZMod 2) :=
          QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
        have hidx : π.ker.index = 4 := by
          rw [Subgroup.index_eq_card, Nat.card_congr hQ_equiv.toEquiv, Nat.card_eq_fintype_card]
          decide
        have hN_cm : Group.HasCompleteMapping π.ker :=
          ih (Nat.card π.ker) (hcard_lt_of_index_four hidx) rfl (hP.to_subgroup π.ker) hker_nc
        have hQ_cm : Group.HasCompleteMapping (G ⧸ π.ker) :=
          (MulEquiv.hasCompleteMapping_iff hQ_equiv).mpr hasCompleteMapping_kleinFour_elem
        exact Group.HasCompleteMapping.of_normal π.ker hN_cm hQ_cm
      let proj2 : Multiplicative (Fin r → ZMod 2) →* Multiplicative (Fin 2 → ZMod 2) :=
        { toFun := fun v ↦ Multiplicative.ofAdd fun j ↦
            Multiplicative.toAdd v ⟨j.val, lt_of_lt_of_le j.isLt hr_ge2⟩
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hproj2_surj : Function.Surjective proj2 := by
        intro y
        let u := Multiplicative.toAdd y
        refine ⟨Multiplicative.ofAdd fun i ↦ if h : i.val < 2 then u ⟨i.val, h⟩ else 0, ?_⟩
        apply Multiplicative.toAdd.injective; funext j
        have hj : j.val < 2 := j.isLt
        dsimp only [proj2, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
        rw [dite_eq_left_of_eq_true (eq_true hj)]
      by_cases hPhi_cyc : IsCyclic (frattini G)
      · by_cases hr4 : 4 ≤ r
        · apply hclose_of_proj proj2 hproj2_surj
          intro hker_cyc
          let π : G →* Multiplicative (Fin 2 → ZMod 2) :=
            proj2.comp (eQ.toMonoidHom.comp (QuotientGroup.mk' (frattini G)))
          let ψ : π.ker →* Multiplicative (Fin 2 → ZMod 2) :=
            { toFun := fun g ↦ Multiplicative.ofAdd fun j ↦
                Multiplicative.toAdd (eQ (QuotientGroup.mk' (frattini G) g.1))
                  ⟨j.val + 2, by have := j.isLt; omega⟩
              map_one' := by simp; rfl
              map_mul' := fun a b ↦ by apply Multiplicative.toAdd.injective; funext j; simp }
          have hψ_surj : Function.Surjective ψ := by
            intro y
            let u := Multiplicative.toAdd y
            let w : Fin r → ZMod 2 := fun i ↦
              if h : 2 ≤ i.val ∧ i.val < 4 then u ⟨i.val - 2, by omega⟩ else 0
            obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (frattini G)
              (eQ.symm (Multiplicative.ofAdd w))
            have hgw : eQ (QuotientGroup.mk' (frattini G) g) = Multiplicative.ofAdd w := by
              rw [hg, eQ.apply_symm_apply]
            have hg_ker : g ∈ π.ker := by
              change proj2 (eQ (QuotientGroup.mk' (frattini G) g)) = 1
              rw [hgw]; apply Multiplicative.toAdd.injective
              funext j; have hj := j.isLt
              dsimp only [proj2, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, toAdd_one,
                Pi.zero_apply, w]
              rw [dite_eq_right_of_eq_false (eq_false (by omega))]
            refine ⟨⟨g, hg_ker⟩, ?_⟩
            apply Multiplicative.toAdd.injective
            funext j; have hj := j.isLt
            dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
            rw [hgw, toAdd_ofAdd]
            dsimp only [w]
            rw [dite_eq_left_of_eq_true (eq_true (by omega))]
            exact congrArg u (Fin.ext (by simp))
          have hK4_cyc : IsCyclic (Multiplicative (Fin 2 → ZMod 2)) :=
            isCyclic_of_surjective ψ hψ_surj
          obtain ⟨g, hg⟩ := hK4_cyc
          have hsq : g ^ 2 = 1 := by
            apply Multiplicative.toAdd.injective; funext i
            simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply]
            have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
            simp [nsmul_eq_mul, h20]
          have hord : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by omega) hsq
          have hcard : Nat.card (Multiplicative (Fin 2 → ZMod 2)) = orderOf g := by
            rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from
              eq_top_iff.mpr fun x _ ↦ hg x, Subgroup.card_top]
          have h4 : Nat.card (Multiplicative (Fin 2 → ZMod 2)) = 4 := by
            rw [Nat.card_eq_fintype_card]; decide
          omega
        · have hr23 : r = 2 ∨ r = 3 := by omega
          by_cases hPhi_bot : frattini G = ⊥
          · have eG : G ≃* Multiplicative (Fin r → ZMod 2) :=
              (QuotientGroup.quotientBot.symm.trans
                (QuotientGroup.quotientMulEquivOfEq hPhi_bot.symm)).trans eQ
            rcases hr23 with hr2 | hr3
            · have eG2 : G ≃* Multiplicative (Fin 2 → ZMod 2) := by rwa [hr2] at eG
              exact (MulEquiv.hasCompleteMapping_iff eG2).mpr hasCompleteMapping_kleinFour_elem
            · have eG3 : G ≃* Multiplicative (Fin 3 → ZMod 2) := by rwa [hr3] at eG
              exact (MulEquiv.hasCompleteMapping_iff (eG3.trans mulEquivElemAbelianThree)).mpr
                Group.hasCompleteMapping_fin_three_zmod_two
          · let K : Subgroup G := (frattini G).agemo 2 1
            have hK_le : K ≤ frattini G := Subgroup.agemo_le_self
            have hK_norm : K.Normal := Subgroup.agemo_normal
            have hPhi_P : IsPGroup 2 (frattini G) := hP.to_subgroup (frattini G)
            obtain ⟨a₀, ha₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hPhi_cyc
            let a : G := a₀.1
            have hPhi_eq : frattini G = Subgroup.zpowers a := by
              ext g
              refine ⟨fun hg ↦ ?_, fun hg ↦ Subgroup.zpowers_le.mpr a₀.2 hg⟩
              obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
                (ha₀.symm ▸ Subgroup.mem_top (⟨g, hg⟩ : frattini G))
              exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
            have hcard_Phi_ge2 : 2 ≤ Nat.card (frattini G) := by
              have hne1 : Nat.card (frattini G) ≠ 1 := by
                intro h1
                have hsub : Subsingleton (frattini G) := (Nat.card_eq_one_iff_unique.mp h1).1
                apply hPhi_bot; ext x
                exact ⟨fun hx ↦ congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : frattini G) 1),
                  fun hx ↦ hx ▸ (frattini G).one_mem⟩
              have hpos : 0 < Nat.card (frattini G) := Nat.card_pos
              omega
            obtain ⟨t, ht_card⟩ := hPhi_P.exists_card_eq
            have ht_pos : 1 ≤ t := by
              by_contra ht0
              have ht_eq0 : t = 0 := by omega
              rw [ht_eq0, pow_zero] at ht_card
              omega
            have ha_ord : orderOf a = 2 ^ t := by rw [← Nat.card_zpowers, ← hPhi_eq, ht_card]
            have hK_eq_zpowers : K = Subgroup.zpowers (a ^ 2) := by
              apply le_antisymm
              · rw [Subgroup.agemo_le_iff]
                intro x hx; rw [hPhi_eq, Subgroup.mem_zpowers_iff] at hx
                obtain ⟨k, rfl⟩ := hx
                rw [pow_one, show (a ^ k) ^ 2 = (a ^ 2) ^ k by
                  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]]
                exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
              · rw [Subgroup.zpowers_le, show a ^ 2 = a ^ (2 ^ 1) by simp]
                exact Subgroup.pow_mem_agemo a₀.2
            have hcard_K : Nat.card K = 2 ^ (t - 1) := by
              rw [hK_eq_zpowers, Nat.card_zpowers, orderOf_pow, ha_ord,
                Nat.gcd_eq_right (dvd_pow_self 2 (by omega : t ≠ 0))]
              exact Nat.pow_div ht_pos (by omega)
            have hK_lt_Phi : K < frattini G := by
              refine lt_of_le_of_ne hK_le fun heq ↦ ?_
              have h1 : Nat.card K = Nat.card (frattini G) := by rw [heq]
              rw [hcard_K, ht_card] at h1
              have h2 : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
              omega
            have hPhi_mem_K_iff : ∀ {x : G}, x ∈ frattini G → x ∉ K →
                Subgroup.zpowers x = frattini G := by
              intro x hx hxK
              rw [hPhi_eq, Subgroup.mem_zpowers_iff] at hx
              obtain ⟨k, rfl⟩ := hx
              have hk_odd : ¬ (2 : ℤ) ∣ k := by
                intro h2k; obtain ⟨j, hj⟩ := h2k; apply hxK
                rw [hj, hK_eq_zpowers, show a ^ (2 * j) = (a ^ 2) ^ j by
                  rw [zpow_mul, zpow_two, sq]]
                exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) j
              have hcop : IsCoprime k ((2 ^ t : ℕ) : ℤ) := by
                have h2cop : IsCoprime (2 : ℤ) k :=
                  (Int.prime_two.coprime_iff_not_dvd).mpr hk_odd
                have hpow := (h2cop.pow_left (m := t)).symm
                simpa using hpow
              obtain ⟨u, v, huv⟩ := hcop
              have ha_mem : a ∈ Subgroup.zpowers (a ^ k) := by
                have h1 : a = (a ^ k) ^ u * (a ^ (2 ^ t : ℕ)) ^ v := by
                  rw [← zpow_mul, ← zpow_natCast a (2 ^ t), ← zpow_mul, ← zpow_add,
                    mul_comm k u, mul_comm ((2 ^ t : ℕ) : ℤ) v, huv, zpow_one]
                have h2 : a ^ (2 ^ t : ℕ) = 1 := ha_ord ▸ pow_orderOf_eq_one a
                rw [h2, one_zpow, mul_one] at h1
                have hmem : (a ^ k) ^ u ∈ Subgroup.zpowers (a ^ k) :=
                  Subgroup.zpow_mem _ (Subgroup.mem_zpowers (a ^ k)) u
                rwa [← h1] at hmem
              exact le_antisymm (Subgroup.zpowers_le.mpr (hPhi_eq ▸ Subgroup.zpow_mem _
                (Subgroup.mem_zpowers a) k)) (hPhi_eq ▸ Subgroup.zpowers_le.mpr ha_mem)
            rcases hr23 with hr2 | hr3
            · exfalso
              have hex_sq : ∃ g : G, g ^ 2 ∉ K := by
                by_contra hall; push Not at hall
                have hq_sq : ∀ q : G ⧸ K, q ^ 2 = 1 := fun q ↦ by
                  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
                  change ((g ^ 2 : G) : G ⧸ K) = 1
                  exact (QuotientGroup.eq_one_iff _).mpr (hall g)
                have hq_comm : IsMulCommutative (G ⧸ K) :=
                  ⟨⟨mul_comm_of_forall_sq_eq_one hq_sq⟩⟩
                exact not_le_of_gt hK_lt_Phi ((hP.frattini_le_iff).mpr ⟨hq_comm, hq_sq⟩)
              obtain ⟨g, hg2K⟩ := hex_sq
              have hg2Phi : g ^ 2 ∈ frattini G := hP.top_agemo_one_le_frattini
                (by simpa using Subgroup.pow_mem_agemo (p := 2) (k := 1) (Subgroup.mem_top g))
              have hzp_sq : Subgroup.zpowers (g ^ 2) = frattini G := hPhi_mem_K_iff hg2Phi hg2K
              have hg_notPhi : g ∉ frattini G := fun hgPhi ↦
                hg2K (by simpa using Subgroup.pow_mem_agemo (p := 2) (k := 1) hgPhi)
              have hcard_zp : Nat.card (Subgroup.zpowers g) = 2 * Nat.card (frattini G) := by
                rw [Nat.card_zpowers]
                have hord_sq : orderOf (g ^ 2) = Nat.card (frattini G) := by
                  rw [← Nat.card_zpowers, hzp_sq]
                have hdiv : orderOf g = 2 * orderOf (g ^ 2) ∨ orderOf g = orderOf (g ^ 2) := by
                  rw [orderOf_pow]
                  have hle : (orderOf g).gcd 2 ≤ 2 :=
                    Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
                  have hpos : 0 < (orderOf g).gcd 2 := Nat.gcd_pos_of_pos_right _ (by omega)
                  have hg_gcd : (orderOf g).gcd 2 = 1 ∨ (orderOf g).gcd 2 = 2 := by omega
                  rcases hg_gcd with h1 | h2
                  · right; rw [h1, Nat.div_one]
                  · left
                    have h2dvd : 2 ∣ orderOf g := h2 ▸ Nat.gcd_dvd_left _ _
                    rw [h2, Nat.mul_div_cancel' h2dvd]
                rcases hdiv with h2 | h1
                · rw [h2, hord_sq]
                · exfalso
                  have hsub : Subgroup.zpowers (g ^ 2) ≤ Subgroup.zpowers g :=
                    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers g) 2)
                  have heq : Subgroup.zpowers (g ^ 2) = Subgroup.zpowers g :=
                    Subgroup.eq_of_le_of_card_ge hsub (by
                      rw [Nat.card_zpowers, Nat.card_zpowers, h1])
                  exact hg_notPhi (hzp_sq ▸ heq ▸ Subgroup.mem_zpowers g)
              have hidx_zp : (Subgroup.zpowers g).index = 2 := by
                have h1 := (Subgroup.zpowers g).card_mul_index
                have h2 := (frattini G).card_mul_index
                rw [hP.index_frattini_eq_pow_rank, ← hr_def, hr2] at h2
                rw [hcard_zp] at h1
                have hpos : 0 < Nat.card (frattini G) := Nat.card_pos
                have hmul : Nat.card (frattini G) * (2 * (Subgroup.zpowers g).index) =
                    Nat.card (frattini G) * 4 := by
                  calc Nat.card (frattini G) * (2 * (Subgroup.zpowers g).index)
                      = 2 * Nat.card (frattini G) * (Subgroup.zpowers g).index := by ring
                    _ = Nat.card G := h1
                    _ = Nat.card (frattini G) * 4 := by rw [← h2]; norm_num
                have h4 := Nat.eq_of_mul_eq_mul_left hpos hmul
                omega
              exact hmax (Subgroup.zpowers g) inferInstance hidx_zp
            · let G' := G ⧸ K
              let Z' : Subgroup G' := (frattini G).map (QuotientGroup.mk' K)
              have hZ'_norm : Z'.Normal :=
                Subgroup.Normal.map (inferInstance : (frattini G).Normal) (QuotientGroup.mk' K)
                  (QuotientGroup.mk'_surjective K)
              have hZ'_card : Nat.card Z' = 2 := by
                let πK : frattini G →* G' := (QuotientGroup.mk' K).comp (frattini G).subtype
                have hker_card : Nat.card πK.ker = Nat.card K := by
                  let eK : πK.ker ≃ K :=
                    { toFun := fun ⟨⟨x, _⟩, hx⟩ ↦
                        ⟨x, (QuotientGroup.eq_one_iff x).mp (MonoidHom.mem_ker.mp hx)⟩
                      invFun := fun ⟨x, hx⟩ ↦
                        ⟨⟨x, hK_le hx⟩, MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff x).mpr hx)⟩
                      left_inv := fun _ ↦ rfl
                      right_inv := fun _ ↦ rfl }
                  exact Nat.card_congr eK
                have hrange_eq : πK.range = Z' := by
                  ext y
                  simp only [MonoidHom.mem_range, πK, MonoidHom.comp_apply, Subgroup.coe_subtype,
                    Subtype.exists, Z', Subgroup.mem_map, exists_prop]
                have hmul := πK.ker.card_mul_index
                rw [Subgroup.index_ker, hker_card, hrange_eq, hcard_K, ht_card] at hmul
                have hpow : 2 ^ t = 2 ^ (t - 1) * 2 := by rw [← pow_succ]; congr 1; omega
                rw [hpow] at hmul
                exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (t - 1)) hmul
              have hZ'_le_center : Z' ≤ Subgroup.center G' := by
                intro z hz; rw [Subgroup.mem_center_iff]; intro y
                have hconj : y * z * y⁻¹ ∈ Z' := hZ'_norm.conj_mem z hz y
                by_cases hz1 : z = 1
                · simp [hz1]
                · have hconj_ne1 : y * z * y⁻¹ ≠ 1 := fun h ↦
                    hz1 (by calc z = y⁻¹ * (y * z * y⁻¹) * y := by group
                              _ = 1 := by rw [h]; group)
                  let _ := Fintype.ofFinite Z'
                  have hcardZ : Fintype.card Z' = 2 := by rw [← Nat.card_eq_fintype_card, hZ'_card]
                  let zSub : Z' := ⟨z, hz⟩
                  have hzSub_ne : (1 : Z') ≠ zSub := fun h ↦ hz1 (congrArg Subtype.val h.symm)
                  have huniv : ({(1 : Z'), zSub} : Finset Z') = Finset.univ := by
                    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
                    rw [Finset.card_pair hzSub_ne, Finset.card_univ, hcardZ]
                  have hmem : (⟨y * z * y⁻¹, hconj⟩ : Z') ∈ ({(1 : Z'), zSub} : Finset Z') :=
                    huniv.symm ▸ Finset.mem_univ _
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                  have heq : y * z * y⁻¹ = z := by
                    rcases hmem with h1 | h2
                    · exact absurd (congrArg Subtype.val h1) hconj_ne1
                    · exact congrArg Subtype.val h2
                  calc y * z = (y * z * y⁻¹) * y := by group
                    _ = z * y := by rw [heq]
              let e3 : (G' ⧸ Z') ≃* (G ⧸ frattini G) :=
                QuotientGroup.quotientQuotientEquivQuotient K (frattini G) hK_le
              have hcomm_le_Z' : commutator G' ≤ Z' := by
                rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
                exact ⟨⟨fun a b ↦ e3.injective (by
                  rw [map_mul, map_mul,
                    hP.isMulCommutative_quotient_frattini.is_comm.comm])⟩⟩
              let eFin : Multiplicative (Fin r → ZMod 2) ≃* Multiplicative (Fin 3 → ZMod 2) :=
                hr3 ▸ MulEquiv.refl _
              let e3Q : (G ⧸ frattini G) ≃* Multiplicative (Fin 3 → ZMod 2) := eQ.trans eFin
              have hQ'_equiv : Nonempty ((G' ⧸ Z') ≃* Multiplicative (Fin 3 → ZMod 2)) :=
                ⟨e3.trans e3Q⟩
              obtain ⟨x', hx'_notZ', hx'_sq⟩ :=
                exists_sq_eq_one_notMem_of_card_two_center Z' hZ'_card hZ'_le_center
                  hcomm_le_Z' hQ'_equiv
              obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x'
              have hg_notPhi : g ∉ frattini G := fun hg ↦
                hx'_notZ' (Subgroup.mem_map_of_mem _ hg)
              have hg2_K : g ^ 2 ∈ K := by
                rw [← QuotientGroup.eq_one_iff]; simpa using hx'_sq
              let v : Fin 3 → ZMod 2 :=
                Multiplicative.toAdd (e3Q (QuotientGroup.mk' (frattini G) g))
              have hv_ne0 : v ≠ 0 := by
                intro hv0
                have h1 : e3Q (QuotientGroup.mk' (frattini G) g) = 1 :=
                  Multiplicative.toAdd.injective hv0
                have h2 : QuotientGroup.mk' (frattini G) g = 1 :=
                  e3Q.injective (by simpa using h1)
                exact hg_notPhi ((QuotientGroup.eq_one_iff g).mp h2)
              obtain ⟨f3, hf3_surj, hf3_kill⟩ :=
                exists_surjective_hom_killing_nonzero_fin_three v hv_ne0
              let f : Multiplicative (Fin r → ZMod 2) →* Multiplicative (Fin 2 → ZMod 2) :=
                f3.comp eFin.toMonoidHom
              have hf_surj : Function.Surjective f := hf3_surj.comp eFin.surjective
              apply hclose_of_proj f hf_surj
              intro hker_cyc
              let π : G →* Multiplicative (Fin 2 → ZMod 2) :=
                f.comp (eQ.toMonoidHom.comp (QuotientGroup.mk' (frattini G)))
              have hg_ker : g ∈ π.ker := by
                change f3 (e3Q (QuotientGroup.mk' (frattini G) g)) = 1
                exact hf3_kill
              have hker_card : Nat.card π.ker = 2 * Nat.card (frattini G) := by
                have hπ_surj : Function.Surjective π :=
                  hf_surj.comp (eQ.surjective.comp (QuotientGroup.mk'_surjective (frattini G)))
                have hQ_equiv : (G ⧸ π.ker) ≃* Multiplicative (Fin 2 → ZMod 2) :=
                  QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
                have hidx : π.ker.index = 4 := by
                  rw [Subgroup.index_eq_card, Nat.card_congr hQ_equiv.toEquiv,
                    Nat.card_eq_fintype_card]; decide
                have h1 := π.ker.card_mul_index
                have h2 := (frattini G).card_mul_index
                rw [hidx] at h1; rw [hP.index_frattini_eq_pow_rank, ← hr_def, hr3] at h2
                have : Nat.card π.ker * 4 = Nat.card (frattini G) * 8 := by rw [h1, ← h2]; norm_num
                omega
              obtain ⟨c₀, hc₀⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hker_cyc
              let c : G := c₀.1
              have hker_eq_zp : π.ker = Subgroup.zpowers c := by
                ext y
                refine ⟨fun hy ↦ ?_, fun hy ↦ Subgroup.zpowers_le.mpr c₀.2 hy⟩
                obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
                  (hc₀.symm ▸ Subgroup.mem_top (⟨y, hy⟩ : π.ker))
                exact Subgroup.mem_zpowers_iff.mpr ⟨k, congrArg Subtype.val hk⟩
              have hc_ord : orderOf c = 2 ^ (t + 1) := by
                rw [← Nat.card_zpowers, ← hker_eq_zp, hker_card, ht_card, pow_succ']
              have hPhi_eq_c2 : frattini G = Subgroup.zpowers (c ^ 2) := by
                have hle : Subgroup.zpowers (c ^ 2) ≤ frattini G := by
                  rw [Subgroup.zpowers_le]
                  exact hP.top_agemo_one_le_frattini
                    (by simpa using Subgroup.pow_mem_agemo (p := 2) (k := 1) (Subgroup.mem_top c))
                have hcard_c2 : Nat.card (Subgroup.zpowers (c ^ 2)) = 2 ^ t := by
                  rw [Nat.card_zpowers, orderOf_pow, hc_ord,
                    Nat.gcd_eq_right (dvd_pow_self 2 (by omega)),
                    pow_succ', Nat.mul_div_cancel_left _ (by omega)]
                exact (Subgroup.eq_of_le_of_card_ge hle (by rw [ht_card, hcard_c2])).symm
              rw [hker_eq_zp, Subgroup.mem_zpowers_iff] at hg_ker
              obtain ⟨k, rfl⟩ := hg_ker
              have hk_odd : ¬ (2 : ℤ) ∣ k := by
                intro h2k; obtain ⟨j, hj⟩ := h2k; apply hg_notPhi
                rw [hj, hPhi_eq_c2, show c ^ (2 * j) = (c ^ 2) ^ j by
                  rw [zpow_mul, zpow_two, sq]]
                exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) j
              have hcop : IsCoprime k ((2 ^ (t + 1) : ℕ) : ℤ) := by
                have h2cop : IsCoprime (2 : ℤ) k :=
                  (Int.prime_two.coprime_iff_not_dvd).mpr hk_odd
                have hpow := (h2cop.pow_left (m := t + 1)).symm
                simpa using hpow
              obtain ⟨u, v, huv⟩ := hcop
              have hc_in : c ∈ Subgroup.zpowers (c ^ k) := by
                have h1 : c = (c ^ k) ^ u * (c ^ (2 ^ (t + 1) : ℕ)) ^ v := by
                  rw [← zpow_mul, ← zpow_natCast c (2 ^ (t + 1)), ← zpow_mul, ← zpow_add,
                    mul_comm k u, mul_comm ((2 ^ (t + 1) : ℕ) : ℤ) v, huv, zpow_one]
                have h2 : c ^ (2 ^ (t + 1) : ℕ) = 1 := hc_ord ▸ pow_orderOf_eq_one c
                rw [h2, one_zpow, mul_one] at h1
                have hmem : (c ^ k) ^ u ∈ Subgroup.zpowers (c ^ k) :=
                  Subgroup.zpow_mem _ (Subgroup.mem_zpowers (c ^ k)) u
                rwa [← h1] at hmem
              have hc2_in_K : c ^ 2 ∈ K := by
                obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hc_in
                have hsq : c ^ 2 = ((c ^ k) ^ 2) ^ j := by
                  calc c ^ 2 = ((c ^ k) ^ j) ^ (2 : ℕ) := by rw [hj]
                    _ = (c ^ k) ^ (j * (2 : ℕ)) := by rw [← zpow_natCast, ← zpow_mul]
                    _ = (c ^ k) ^ ((2 : ℕ) * j) := by rw [mul_comm]
                    _ = ((c ^ k) ^ 2) ^ j := by rw [zpow_mul, zpow_natCast]
                exact hsq ▸ K.zpow_mem hg2_K j
              have hPhi_le_K : frattini G ≤ K := by
                rw [hPhi_eq_c2, Subgroup.zpowers_le]; exact hc2_in_K
              exact not_le_of_gt hK_lt_Phi hPhi_le_K
      · apply hclose_of_proj proj2 hproj2_surj
        intro hker_cyc
        let π : G →* Multiplicative (Fin 2 → ZMod 2) :=
          proj2.comp (eQ.toMonoidHom.comp (QuotientGroup.mk' (frattini G)))
        have hΦ_le : frattini G ≤ π.ker := fun x hx ↦ by
          simp [π, (QuotientGroup.eq_one_iff x).mpr hx]
        let e_sub : frattini G ≃* (frattini G).subgroupOf π.ker :=
          { toFun := fun x ↦ ⟨⟨x.1, hΦ_le x.2⟩, x.2⟩
            invFun := fun y ↦ ⟨y.1.1, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        exact hPhi_cyc (isCyclic_of_surjective e_sub.symm.toMonoidHom e_sub.symm.surjective)

/-- **Hall–Paige theorem for finite non-cyclic $2$-groups**: every finite non-cyclic $2$-group
admits a complete mapping. -/
theorem hasCompleteMapping_of_not_isCyclic {G : Type*} [Group G] [Finite G]
    (hP : IsPGroup 2 G) (hnc : ¬ IsCyclic G) : Group.HasCompleteMapping G :=
  hasCompleteMapping_of_not_isCyclic_aux (Nat.card G) rfl hP hnc

end HallPaigeTwoGroup

end IsPGroup

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

namespace Group

/-- Witness: the Klein four-group $C_2 \times C_2$ admits a complete mapping. -/
theorem hasCompleteMapping_kleinFour :
    HasCompleteMapping (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  hasCompleteMapping_zmod_two_prod_two_mul (r := 1) le_rfl

/-- Witness: the dihedral group $D_4$ of order $8$ admits a complete mapping. -/
theorem hasCompleteMapping_dihedralGroup_four :
    HasCompleteMapping (DihedralGroup 4) :=
  hasCompleteMapping_dihedralGroup_two_mul (r := 2) (by omega)

/-- Witness: the quaternion group $Q_8 = Q_2$ of order $8$ admits a complete mapping. -/
theorem hasCompleteMapping_quaternionGroup_two :
    HasCompleteMapping (QuaternionGroup 2) :=
  hasCompleteMapping_quaternionGroup_of_even (r := 2) le_rfl ⟨1, rfl⟩

end Group

end PaperLib
