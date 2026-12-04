module

public import PaperLib.Dynamics.SymbolicDynamics.Marker
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Fintype.Pi

/-!
# Self-Synchronizing Return-Word Codebooks on Primitive Directed Graphs

Given a finite nontrivial directed graph `(V, R)` whose indicator transition matrix
`Matrix.transitionMatrix ℝ R` is primitive, this module constructs a self-synchronizing,
covering, exact length-preserving injective codebook encoding all return words of lengths
`g ∈ [N, 2 * N - 1]` for any subexponential-complexity two-sided subshift `S : Subshift B ℤ`:

1. **Primitive graph walk extraction (`Dynamics.exists_sync_blocks_of_isPrimitive`)**: every
   finite nontrivial primitive directed graph `(V, R)` admits a base vertex `v₀`, a mixing
   threshold `K ≥ 1`, a covering closed walk `Γ_cov` visiting every vertex of `V`, a distinguished
   vertex `v_out`, and two equal-length closed walks `C₀, C₁` of length `L ≥ 1` at `v₀` such that
   `v_out ∉ C₀` and `v_out ∈ C₁` (in particular `¬ (C₁ <:+: C₀ ++ C₀)`).
2. **Self-synchronizing codeword family (`Dynamics.syncCodeword`)**: setting `R_sync` strictly
   above the maximum possible `v_out`-free run inside the non-header portion of any codeword
   (`Γ_cov ++ C₁ ++ payload ++ bridge`), the header `syncWord := C₀^{R_sync} ++ C₁` occurs as a
   leftmost-anchorable marker inside any bi-infinite concatenation of codewords at a unique
   fixed offset from every codeword boundary:
   - every codeword has `v_out`-free prefix `C₀^{R_sync}` followed by `C₁` (containing `v_out`);
   - inside `Γ_cov ++ C₁ ++ payload ++ bridge`, every `C₀` payload bit is bracketed by `C₁`
     separators, so no `v_out`-free contiguous subword can reach length `R_sync * L`;
   - consequently, in any bi-infinite concatenation of codewords, a coordinate `j` is the start
     of a codeword if and only if the `v_out`-free run ends at a fixed offset `j + R_sync * L + p₀`
     and extends at least `R_sync * L` steps to the left (`Dynamics.sync_cluster_iff_start`).
3. **Subexponential return-word encoding (`Dynamics.exists_sync_codebook_of_subexponential`)**:
   for any subexponential-complexity two-sided subshift `S` over a finite alphabet, for all
   sufficiently large `N` the exponentially abundant self-synchronizing codewords of each length
   `g ∈ [N, 2 * N - 1]` strictly outnumber `S.biComplexity g`, yielding an injective, exact
   length-preserving, covering, self-synchronizing codebook encoding every `S`-word of length
   `g ∈ [N, 2 * N - 1]`.

## Main declarations

- `Dynamics.IsGraphWalk`: `R`-admissible walk `w : List V` from `u` to `v`.
- `Dynamics.exists_isGraphWalk_length_iff_pow_pos`: walk-length characterization via matrix powers.
- `Dynamics.exists_sync_blocks_of_isPrimitive`: extracts `v₀`, `K`, `L`, `v_out`, `Γ_cov`, `C₀`,
  `C₁` with `v_out ∉ C₀`, `v_out ∈ C₁`, and `¬ (C₁ <:+: C₀ ++ C₀)`.
- `Dynamics.exists_sync_codebook_of_subexponential`: constructs the self-synchronizing, covering,
  length-preserving injective return-word codebook for any subexponential-complexity subshift `S`.
-/

@[expose] public section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped Matrix Topology

namespace Dynamics

/-! ### 1. Directed-Graph Walks on `(V, R)` -/

section GraphWalks

variable {V : Type*}

/-- A list `w : List V` is an `R`-walk from `u` to `v` (recording the sequence of target vertices
after `u`): if `w = []` then `u = v`, and if `w = a :: ws` then `R u a` and `ws` is an `R`-walk
from `a` to `v`. -/
def IsGraphWalk (R : V → V → Prop) : V → V → List V → Prop
  | u, v, [] => u = v
  | u, v, a :: ws => R u a ∧ IsGraphWalk R a v ws

/-- Simplification lemma for `Dynamics.IsGraphWalk` on the empty list. -/
@[simp]
lemma isGraphWalk_nil_iff {R : V → V → Prop} {u v : V} :
    IsGraphWalk R u v [] ↔ u = v :=
  Iff.rfl

/-- Simplification lemma for `Dynamics.IsGraphWalk` on a cons list. -/
@[simp]
lemma isGraphWalk_cons_iff {R : V → V → Prop} {u v a : V} {ws : List V} :
    IsGraphWalk R u v (a :: ws) ↔ R u a ∧ IsGraphWalk R a v ws :=
  Iff.rfl

/-- Concatenation of compatible `R`-walks is an `R`-walk. -/
theorem isGraphWalk_append {R : V → V → Prop} {u v w : V} {s₁ s₂ : List V}
    (h₁ : IsGraphWalk R u v s₁) (h₂ : IsGraphWalk R v w s₂) :
    IsGraphWalk R u w (s₁ ++ s₂) := by
  induction s₁ generalizing u with
  | nil =>
    obtain rfl : u = v := h₁
    exact h₂
  | cons a rest ih =>
    exact ⟨h₁.1, ih h₁.2⟩

/-- Repeating a closed `R`-walk at `v₀` produces a closed `R`-walk at `v₀`. -/
theorem isGraphWalk_replicate {R : V → V → Prop} {v₀ : V} {s : List V}
    (hs : IsGraphWalk R v₀ v₀ s) :
    ∀ k : ℕ, IsGraphWalk R v₀ v₀ (List.replicate k s).flatten
  | 0 => rfl
  | k + 1 => by
    rw [List.replicate_succ, List.flatten_cons]
    exact isGraphWalk_append hs (isGraphWalk_replicate hs k)

/-- Every adjacent pair in `u :: w` satisfies `R` when `IsGraphWalk R u v w`. -/
theorem isGraphWalk_step {R : V → V → Prop} {u v : V} {w : List V}
    (hw : IsGraphWalk R u v w) :
    ∀ i : ℕ, (hi : i < w.length) →
      R (if i = 0 then u else w[i - 1]'(by omega)) w[i] := by
  induction w generalizing u with
  | nil => intro i hi; simp at hi
  | cons a rest ih =>
    intro i hi
    cases i with
    | zero => simpa using hw.1
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hrec := ih hw.2 j hj
      cases j with
      | zero => simpa using hrec
      | succ m => simpa using hrec

/-- The last vertex of a nonempty `R`-walk from `u` to `v` is `v`. -/
theorem isGraphWalk_getLast {R : V → V → Prop} {u v : V} {w : List V}
    (hw : IsGraphWalk R u v w) (hne : w ≠ []) :
    w.getLast hne = v := by
  induction w generalizing u with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => exact hw.2
    | cons b bs =>
      simpa using ih hw.2 (List.cons_ne_nil b bs)

/-- Every step inside a positive-length closed `R`-walk `w` (including the wrap-around from the
last vertex back to the first vertex) satisfies `R`. -/
theorem isGraphWalk_closed_wrap {R : V → V → Prop} {v₀ : V} {w : List V}
    (hw : IsGraphWalk R v₀ v₀ w) (hpos : 0 < w.length) :
    R v₀ (w[0]'hpos) ∧ w[w.length - 1]'(by omega) = v₀ ∧
      ∀ i : ℕ, (hi : i + 1 < w.length) → R (w[i]'(by omega)) (w[i + 1]'hi) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using isGraphWalk_step hw 0 hpos
  · have hne : w ≠ [] := List.ne_nil_of_length_pos hpos
    rw [← List.getLast_eq_getElem hne]
    exact isGraphWalk_getLast hw hne
  · intro i hi
    simpa using isGraphWalk_step hw (i + 1) hi

/-- Existence of an `R`-walk of length `k` from `u` to `v` is equivalent to positivity of
`((Matrix.transitionMatrix ℝ R) ^ k) u v`. -/
theorem exists_isGraphWalk_length_iff_pow_pos [Fintype V] [DecidableEq V]
    {R : V → V → Prop} {u v : V} {k : ℕ} :
    (∃ w : List V, w.length = k ∧ IsGraphWalk R u v w) ↔
      0 < ((Matrix.transitionMatrix ℝ R) ^ k) u v := by
  set M := Matrix.transitionMatrix ℝ R
  have hM_nn : ∀ a b : V, 0 ≤ M a b := Matrix.transitionMatrix_nonneg ℝ R
  induction k generalizing u with
  | zero =>
    simp only [List.length_eq_zero_iff, exists_eq_left, isGraphWalk_nil_iff, pow_zero,
      Matrix.one_apply]
    split_ifs with h <;> simp [h, zero_lt_one]
  | succ k ih =>
    constructor
    · rintro ⟨w, hlen, hw⟩
      cases w with
      | nil => simp at hlen
      | cons a rest =>
        have hrest_len : rest.length = k := by simpa using hlen
        have hpos_rest : 0 < (M ^ k) a v := (ih (u := a)).mp ⟨rest, hrest_len, hw.2⟩
        have hpos_step : 0 < M u a := (Matrix.transitionMatrix_pos_iff ℝ).mpr hw.1
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_pos'
          (fun x _ ↦ mul_nonneg (hM_nn u x) (Matrix.pow_apply_nonneg hM_nn k x v))
          ⟨a, Finset.mem_univ a, mul_pos hpos_step hpos_rest⟩
    · intro hpos
      rw [pow_succ', Matrix.mul_apply] at hpos
      have hex_a : ∃ a ∈ (Finset.univ : Finset V), 0 < M u a * (M ^ k) a v := by
        by_contra hall
        push Not at hall
        have hle : ∑ x : V, M u x * (M ^ k) x v ≤ 0 :=
          Finset.sum_nonpos fun x hx ↦ hall x hx
        exact not_le_of_gt hpos hle
      obtain ⟨a, -, ha_pos⟩ := hex_a
      have hua : 0 < M u a := by
        by_contra hle
        have h0 : M u a = 0 := le_antisymm (not_lt.mp hle) (hM_nn u a)
        rw [h0, zero_mul] at ha_pos
        exact lt_irrefl 0 ha_pos
      have hav : 0 < (M ^ k) a v := by
        by_contra hle
        have h0 : (M ^ k) a v = 0 :=
          le_antisymm (not_lt.mp hle) (Matrix.pow_apply_nonneg hM_nn k a v)
        rw [h0, mul_zero] at ha_pos
        exact lt_irrefl 0 ha_pos
      obtain ⟨rest, hrest_len, hrest_walk⟩ := (ih (u := a)).mpr hav
      exact ⟨a :: rest, by simp [hrest_len], (Matrix.transitionMatrix_pos_iff ℝ).mp hua, hrest_walk⟩

end GraphWalks

/-! ### 2. Primitive Mixing, Covering Cycles, and Non-Overlapping Sync Blocks -/

section SyncBlocks

variable {V : Type*}

private lemma exists_mixing_time_of_isPrimitive [Fintype V] [DecidableEq V]
    {R : V → V → Prop} (hprim : (Matrix.transitionMatrix ℝ R).IsPrimitive) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ (u v : V) (k : ℕ), K ≤ k →
      ∃ w : List V, w.length = k ∧ IsGraphWalk R u v w := by
  set M := Matrix.transitionMatrix ℝ R
  have hM_nn : ∀ a b : V, 0 ≤ M a b := Matrix.transitionMatrix_nonneg ℝ R
  obtain ⟨_, K, hK_pos, hK_all⟩ := hprim
  have hstep_ex : ∀ u : V, ∃ a : V, 0 < M u a := by
    intro u
    have hK_u : 0 < (M ^ K) u u := hK_all u u
    obtain ⟨w, hlen, hw⟩ := exists_isGraphWalk_length_iff_pow_pos.mpr hK_u
    cases w with
    | nil => simp at hlen; omega
    | cons a _ => exact ⟨a, (Matrix.transitionMatrix_pos_iff ℝ).mpr hw.1⟩
  have hall_ge : ∀ m : ℕ, ∀ u v : V, 0 < (M ^ (K + m)) u v := by
    intro m
    induction m with
    | zero => simpa using hK_all
    | succ m ih =>
      intro u v
      obtain ⟨a, hua⟩ := hstep_ex u
      rw [show K + (m + 1) = (K + m) + 1 by omega, pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos'
        (fun x _ ↦ mul_nonneg (hM_nn u x) (Matrix.pow_apply_nonneg hM_nn (K + m) x v))
        ⟨a, Finset.mem_univ a, mul_pos hua (ih a v)⟩
  refine ⟨K, hK_pos, fun u v k hk ↦ ?_⟩
  have hpos : 0 < (M ^ k) u v := by
    rw [show k = K + (k - K) by omega]
    exact hall_ge (k - K) u v
  exact exists_isGraphWalk_length_iff_pow_pos.mpr hpos

private lemma exists_covering_closed_walk [Finite V] {R : V → V → Prop} (v₀ : V)
    (hconn : ∀ u v : V, ∃ w : List V, 1 ≤ w.length ∧ IsGraphWalk R u v w) :
    ∃ Γ : List V, 1 ≤ Γ.length ∧ IsGraphWalk R v₀ v₀ Γ ∧ ∀ u : V, u ∈ Γ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hlist : ∀ l : List V, ∃ Γ : List V, IsGraphWalk R v₀ v₀ Γ ∧ ∀ u ∈ l, u ∈ Γ := by
    intro l
    induction l with
    | nil => exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons a rest ih =>
      obtain ⟨Γ₁, hΓ₁, hcov₁⟩ := ih
      obtain ⟨s₁, hs₁_pos, hs₁⟩ := hconn v₀ a
      obtain ⟨s₂, -, hs₂⟩ := hconn a v₀
      have ha_in : a ∈ s₁ := by
        have hne : s₁ ≠ [] := List.ne_nil_of_length_pos hs₁_pos
        rw [← isGraphWalk_getLast hs₁ hne]
        exact List.getLast_mem hne
      refine ⟨Γ₁ ++ (s₁ ++ s₂), isGraphWalk_append hΓ₁ (isGraphWalk_append hs₁ hs₂), fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact List.mem_append_right _ (List.mem_append_left _ ha_in)
      · exact List.mem_append_left _ (hcov₁ u hrest)
  obtain ⟨Γ₀, hΓ₀, hcov₀⟩ := hlist (Finset.univ : Finset V).toList
  obtain ⟨s₀, hs₀_pos, hs₀⟩ := hconn v₀ v₀
  refine ⟨Γ₀ ++ s₀, by simp; omega, isGraphWalk_append hΓ₀ hs₀, fun u ↦ ?_⟩
  exact List.mem_append_left _ (hcov₀ u (Finset.mem_toList.mpr (Finset.mem_univ u)))

private lemma not_infix_of_contains_unique_letter {w₀ w₁ : List V} {v₁ : V}
    (h₀ : v₁ ∉ w₀) (h₁ : v₁ ∈ w₁) : ¬ (w₁ <:+: w₀ ++ w₀) := by
  rintro ⟨p, q, hpq⟩
  have hmem : v₁ ∈ w₀ ++ w₀ := by
    rw [← hpq]
    exact List.mem_append_left _ (List.mem_append_right _ h₁)
  rcases List.mem_append.mp hmem with h | h <;> exact h₀ h

/-- **Primitive synchronization block extraction**: on any finite nontrivial primitive directed
graph `(V, R)`, there exist a base vertex `v₀`, a mixing threshold `K ≥ 1`, a covering closed walk
`Γ_cov` at `v₀`, a distinguished vertex `v_out`, and two equal-length closed walks `C₀, C₁` of
length `L ≥ 1` at `v₀` such that `v_out ∉ C₀`, `v_out ∈ C₁`, and `¬ (C₁ <:+: C₀ ++ C₀)`. -/
theorem exists_sync_blocks_of_isPrimitive [Fintype V] [DecidableEq V] [Nontrivial V]
    {R : V → V → Prop} (hprim : (Matrix.transitionMatrix ℝ R).IsPrimitive) :
    ∃ (v₀ v_out : V) (K L : ℕ) (Γ_cov C₀ C₁ : List V),
      1 ≤ K ∧ 1 ≤ L ∧ 1 ≤ Γ_cov.length ∧
      (∀ (u v : V) (k : ℕ), K ≤ k → ∃ w : List V, w.length = k ∧ IsGraphWalk R u v w) ∧
      IsGraphWalk R v₀ v₀ Γ_cov ∧ (∀ u : V, u ∈ Γ_cov) ∧
      IsGraphWalk R v₀ v₀ C₀ ∧ C₀.length = L ∧
      IsGraphWalk R v₀ v₀ C₁ ∧ C₁.length = L ∧
      v_out ∉ C₀ ∧ v_out ∈ C₁ ∧ ¬ (C₁ <:+: C₀ ++ C₀) := by
  classical
  obtain ⟨K, hK1, hmix⟩ := exists_mixing_time_of_isPrimitive hprim
  obtain ⟨v₀, -, -⟩ := exists_pair_ne V
  have hex_short : ∃ (u₀ : V) (S : List V), 1 ≤ S.length ∧ S.length < Fintype.card V ∧
      IsGraphWalk R u₀ u₀ S := by
    have hex_any : ∃ m : ℕ, 1 ≤ m ∧ ∃ u : V, ∃ S : List V, S.length = m ∧ IsGraphWalk R u u S := by
      obtain ⟨w, hlen, hw⟩ := hmix v₀ v₀ K le_rfl
      exact ⟨K, hK1, v₀, w, hlen, hw⟩
    let m : ℕ := Nat.find hex_any
    have hm_spec : 1 ≤ m ∧ ∃ u : V, ∃ S : List V, S.length = m ∧ IsGraphWalk R u u S :=
      Nat.find_spec hex_any
    have hm_min : ∀ k : ℕ, 1 ≤ k → k < m → ¬ ∃ u : V, ∃ S : List V, S.length = k ∧
        IsGraphWalk R u u S := fun k hk1 hkm h ↦ Nat.find_min hex_any hkm ⟨hk1, h⟩
    obtain ⟨u₀, S, hSlen, hSwalk⟩ := hm_spec.2
    by_cases hlt : m < Fintype.card V
    · exact ⟨u₀, S, by omega, by omega, hSwalk⟩
    · exfalso
      have hS_nodup : S.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro i j hij
        by_contra hne
        wlog hlt_ij : i.1 < j.1 generalizing i j
        · exact this hij.symm (Ne.symm hne) (by omega)
        let mid : List V := (S.drop (i.1 + 1)).take (j.1 - i.1)
        have hmid_len : mid.length = j.1 - i.1 := by
          simp only [mid, List.length_take, List.length_drop]
          omega
        have hmid_walk : IsGraphWalk R (S[i.1]'i.2) (S[j.1]'j.2) mid := by
          have hgen : ∀ (d : ℕ) (start : ℕ) (hbound : start + d < S.length),
              IsGraphWalk R (S[start]'(by omega)) (S[start + d]'hbound)
                ((S.drop (start + 1)).take d) := by
            intro d
            induction d with
            | zero => intro start _; simp [isGraphWalk_nil_iff]
            | succ d ihd =>
              intro start hbound
              have hstep := (isGraphWalk_closed_wrap hSwalk (by omega)).2.2 start (by omega)
              have hcons : (S.drop (start + 1)).take (d + 1) =
                  S[start + 1]'(by omega) :: (S.drop (start + 2)).take d := by
                rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]
              rw [hcons, isGraphWalk_cons_iff]
              refine ⟨hstep, ?_⟩
              simpa only [show start + 1 + d = start + (d + 1) by omega] using
                ihd (start + 1) (by omega)
          simpa only [mid, show i.1 + (j.1 - i.1) = j.1 by omega] using
            hgen (j.1 - i.1) i.1 (by omega)
        have hij_val : S[i.1]'i.2 = S[j.1]'j.2 := hij
        rw [← hij_val] at hmid_walk
        exact hm_min (j.1 - i.1) (by omega) (by omega) ⟨S[i.1]'i.2, mid, hmid_len, hmid_walk⟩
      have hS_le_card : S.length ≤ Fintype.card V := by
        calc S.length = S.toFinset.card := (List.toFinset_card_of_nodup hS_nodup).symm
          _ ≤ (Finset.univ : Finset V).card := Finset.card_le_univ _
          _ = Fintype.card V := Finset.card_univ
      have hm_eq : m = Fintype.card V := by omega
      have hS_cov : ∀ x : V, x ∈ S := by
        intro x
        have hfin : S.toFinset = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hS_nodup, hSlen, hm_eq])
        exact List.mem_toFinset.mp (hfin.symm ▸ Finset.mem_univ x)
      have hcard_ge2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
      let nextS : V → V := fun x ↦
        let i := S.idxOf x
        S[(i + 1) % S.length]'(Nat.mod_lt _ (by omega))
      have hnextS_idx : ∀ i : Fin S.length,
          nextS (S[i.1]'i.2) = S[(i.1 + 1) % S.length]'(Nat.mod_lt _ (by omega)) := by
        intro i
        dsimp [nextS]
        have hidx : S.idxOf (S[i.1]'i.2) = i.1 := by
          have hlt_idx : S.idxOf (S[i.1]'i.2) < S.length :=
            List.idxOf_lt_length_of_mem (List.getElem_mem i.2)
          have hget_idx : S[S.idxOf (S[i.1]'i.2)]'hlt_idx = S[i.1]'i.2 :=
            List.getElem_idxOf hlt_idx
          exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hS_nodup) hget_idx)
        simp only [hidx]
      have hedge_unique : ∀ x y : V, R x y → y = nextS x := by
        intro x y hxy
        by_contra hne_y
        obtain ⟨ix, hix_lt, hix_eq⟩ := List.mem_iff_getElem.mp (hS_cov x)
        obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.mem_iff_getElem.mp (hS_cov y)
        have hiy_ne : iy ≠ (ix + 1) % S.length := by
          intro h
          apply hne_y
          rw [← hiy_eq, ← hix_eq, hnextS_idx ⟨ix, hix_lt⟩]
          congr 1
        let d : ℕ := (ix + S.length - iy) % S.length
        have hd_lt : d < S.length - 1 := by
          have hd_mod : d < S.length := Nat.mod_lt _ (by omega)
          have hne_last : d ≠ S.length - 1 := by
            intro heq
            apply hiy_ne
            have h1 : (iy + d) % S.length = ix := by
              rw [show iy + d = iy + (ix + S.length - iy) % S.length from rfl,
                Nat.add_mod_mod, show iy + (ix + S.length - iy) = ix + S.length by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hix_lt]
            rw [heq] at h1
            have h2 : (ix + 1) % S.length = (iy + (S.length - 1) + 1) % S.length := by
              rw [← h1, Nat.mod_add_mod]
            rw [show iy + (S.length - 1) + 1 = iy + S.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hiy_lt] at h2
            exact h2.symm
          omega
        have hstepS : ∀ r : ℕ, (hr : r < S.length) →
            R (S[r]'hr) (S[(r + 1) % S.length]'(Nat.mod_lt _ (by omega))) := by
          intro r hr
          by_cases hlast : r + 1 < S.length
          · simp only [Nat.mod_eq_of_lt hlast]
            exact (isGraphWalk_closed_wrap hSwalk (by omega)).2.2 r hlast
          · have hr_eq : r = S.length - 1 := by omega
            have hmod0 : (r + 1) % S.length = 0 := by
              rw [show r + 1 = S.length by omega, Nat.mod_self]
            have hwrap := isGraphWalk_closed_wrap hSwalk (by omega)
            have h1 : S[r]'hr = u₀ := by simp only [hr_eq, hwrap.2.1]
            have h2 : S[(r + 1) % S.length]'(Nat.mod_lt _ (by omega)) = S[0]'(by omega) := by
              simp only [hmod0]
            rw [h1, h2]
            exact hwrap.1
        have hwalkS : ∀ t : ℕ, ∀ r : ℕ, (hr : r < S.length) →
            ∃ p : List V, p.length = t ∧
              IsGraphWalk R (S[r]'hr) (S[(r + t) % S.length]'(Nat.mod_lt _ (by omega))) p := by
          intro t
          induction t with
          | zero =>
            intro r hr
            refine ⟨[], rfl, ?_⟩
            rw [isGraphWalk_nil_iff]
            simp only [add_zero, Nat.mod_eq_of_lt hr]
          | succ t iht =>
            intro r hr
            have hr1 : (r + 1) % S.length < S.length := Nat.mod_lt _ (by omega)
            obtain ⟨p, hplen, hp⟩ := iht ((r + 1) % S.length) hr1
            refine ⟨S[(r + 1) % S.length]'hr1 :: p, by simp [hplen], hstepS r hr, ?_⟩
            have hmod : ((r + 1) % S.length + t) % S.length = (r + (t + 1)) % S.length := by
              rw [Nat.mod_add_mod, add_assoc, add_comm 1 t]
            simpa only [hmod] using hp
        obtain ⟨p, hplen, hp⟩ := hwalkS d iy hiy_lt
        have hend : (iy + d) % S.length = ix := by
          rw [show iy + d = iy + (ix + S.length - iy) % S.length from rfl,
            Nat.add_mod_mod, show iy + (ix + S.length - iy) = ix + S.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hix_lt]
        have hclosed : IsGraphWalk R x x (y :: p) := by
          refine ⟨hxy, ?_⟩
          rw [← hiy_eq, ← hix_eq]
          simpa only [hend] using hp
        exact hm_min (1 + d) (by omega) (by omega) ⟨x, y :: p, by simp [hplen]; omega, hclosed⟩
      have hdet : ∀ (k : ℕ) (u v : V) (w : List V),
          w.length = k → IsGraphWalk R u v w → v = nextS^[k] u := by
        intro k
        induction k with
        | zero =>
          intro u v w hlen hw
          cases w with
          | nil => exact hw.symm
          | cons _ _ => simp at hlen
        | succ k ihk =>
          intro u v w hlen hw
          cases w with
          | nil => simp at hlen
          | cons a rest =>
            have ha : a = nextS u := hedge_unique u a hw.1
            have hrec := ihk a v rest (by simpa using hlen) hw.2
            rw [hrec, ha, ← Function.iterate_succ_apply]
      obtain ⟨wK, hwK_len, hwK⟩ := hmix u₀ u₀ K le_rfl
      obtain ⟨wK1, hwK1_len, hwK1⟩ := hmix u₀ u₀ (K + 1) (by omega)
      have h1 : u₀ = nextS^[K] u₀ := hdet K u₀ u₀ wK hwK_len hwK
      have h2 : u₀ = nextS^[K + 1] u₀ := hdet (K + 1) u₀ u₀ wK1 hwK1_len hwK1
      have hfix : nextS u₀ = u₀ := by
        rw [Function.iterate_succ_apply', ← h1] at h2
        exact h2.symm
      obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.mem_iff_getElem.mp (hS_cov u₀)
      rw [← hi₀_eq, hnextS_idx ⟨i₀, hi₀_lt⟩] at hfix
      have hinj := (List.nodup_iff_injective_get.mp hS_nodup) hfix
      have hmod_eq : (i₀ + 1) % S.length = i₀ := congrArg Fin.val hinj
      by_cases hlt' : i₀ + 1 < S.length
      · rw [Nat.mod_eq_of_lt hlt'] at hmod_eq; omega
      · have hzero : (i₀ + 1) % S.length = 0 := by
          rw [show i₀ + 1 = S.length by omega, Nat.mod_self]
        rw [hzero] at hmod_eq; omega
  obtain ⟨u₀, S, hS_pos, hS_lt, hS_walk⟩ := hex_short
  have hv_out_ex : ∃ v_out : V, v_out ∉ S := by
    by_contra hall
    push Not at hall
    have hcard : Fintype.card V ≤ S.length := by
      calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
        _ ≤ S.toFinset.card := Finset.card_le_card fun x _ ↦ List.mem_toFinset.mpr (hall x)
        _ ≤ S.length := List.toFinset_card_le S
    omega
  obtain ⟨v_out, hv_out⟩ := hv_out_ex
  obtain ⟨Γ_cov', hΓ'_pos, hΓ'_walk, hΓ'_cov⟩ :=
    exists_covering_closed_walk u₀ fun u v ↦ by
      obtain ⟨w, hlen, hw⟩ := hmix u v K le_rfl
      exact ⟨w, by omega, hw⟩
  obtain ⟨d₁, hd₁_len, hd₁⟩ := hmix u₀ v_out K le_rfl
  obtain ⟨d₂, hd₂_len, hd₂⟩ := hmix v_out u₀ K le_rfl
  let D : List V := d₁ ++ d₂
  have hD_walk : IsGraphWalk R u₀ u₀ D := isGraphWalk_append hd₁ hd₂
  have hD_len : D.length = 2 * K := by simp [D, hd₁_len, hd₂_len]; omega
  have hv_out_D : v_out ∈ D := by
    have hne : d₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmem : v_out ∈ d₁ := by
      rw [← isGraphWalk_getLast hd₁ hne]
      exact List.getLast_mem hne
    exact List.mem_append_left _ hmem
  let L : ℕ := 2 * K * S.length
  let C₀ : List V := (List.replicate (2 * K) S).flatten
  let C₁ : List V := (List.replicate S.length D).flatten
  have hC₀_len : C₀.length = L := by
    simp [C₀, L, List.length_flatten, List.map_replicate, List.sum_replicate]
  have hC₁_len : C₁.length = L := by
    simp [C₁, L, List.length_flatten, List.map_replicate, List.sum_replicate, hD_len, mul_comm]
  have hv_out_not_C₀ : v_out ∉ C₀ := by
    intro hmem
    rw [List.mem_flatten] at hmem
    obtain ⟨l, hl, hvl⟩ := hmem
    rw [List.eq_of_mem_replicate hl] at hvl
    exact hv_out hvl
  have hv_out_C₁ : v_out ∈ C₁ := by
    rw [List.mem_flatten]
    exact ⟨D, List.mem_replicate.mpr ⟨by omega, rfl⟩, hv_out_D⟩
  exact ⟨u₀, v_out, K, L, Γ_cov', C₀, C₁, hK1, Nat.mul_pos (by omega) hS_pos, hΓ'_pos,
    hmix, hΓ'_walk, hΓ'_cov,
    isGraphWalk_replicate hS_walk (2 * K), hC₀_len,
    isGraphWalk_replicate hD_walk S.length, hC₁_len,
    hv_out_not_C₀, hv_out_C₁,
    not_infix_of_contains_unique_letter hv_out_not_C₀ hv_out_C₁⟩

end SyncBlocks

/-! ### 3. Self-Synchronizing Codewords and Subexponential Counting -/

section SyncCodebook

variable {V : Type*}

/-- Encodes a bit vector `bits : Fin m → Bool` as a separated payload walk of length `2 * m * L`:
each bit `b` emits `C₀` (for `false`) or `C₁` (for `true`), immediately followed by a `C₁`
separator so that `v_out` appears in every consecutive window of length `2 * L`. -/
private def payloadWalk (C₀ C₁ : List V) {m : ℕ} (bits : Fin m → Bool) : List V :=
  (List.ofFn fun i : Fin m ↦ (if bits i then C₁ else C₀) ++ C₁).flatten

private lemma length_payloadWalk (C₀ C₁ : List V) {L m : ℕ}
    (hC₀ : C₀.length = L) (hC₁ : C₁.length = L) (bits : Fin m → Bool) :
    (payloadWalk C₀ C₁ bits).length = 2 * m * L := by
  have hmap : List.map List.length
      (List.ofFn fun i : Fin m ↦ (if bits i then C₁ else C₀) ++ C₁) =
      List.replicate m (2 * L) := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_replicate, List.length_append]
    split_ifs <;> omega
  rw [payloadWalk, List.length_flatten, hmap, List.sum_replicate, smul_eq_mul]
  ring

private lemma isGraphWalk_payloadWalk {R : V → V → Prop} {v₀ : V} {C₀ C₁ : List V}
    (hC₀ : IsGraphWalk R v₀ v₀ C₀) (hC₁ : IsGraphWalk R v₀ v₀ C₁)
    {m : ℕ} (bits : Fin m → Bool) :
    IsGraphWalk R v₀ v₀ (payloadWalk C₀ C₁ bits) := by
  have hgen : ∀ l : List (List V), (∀ w ∈ l, IsGraphWalk R v₀ v₀ w) →
      IsGraphWalk R v₀ v₀ l.flatten := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a rest ih =>
      rw [List.flatten_cons]
      exact isGraphWalk_append (hl a (List.mem_cons_self ..))
        (ih fun w hw ↦ hl w (List.mem_cons_of_mem _ hw))
  refine hgen _ fun w hw ↦ ?_
  rw [List.mem_ofFn] at hw
  obtain ⟨i, rfl⟩ := hw
  refine isGraphWalk_append ?_ hC₁
  split_ifs <;> assumption

private lemma flatten_drop_take_uniform {k L : ℕ} (l : List (List V))
    (hl : ∀ w ∈ l, w.length = 2 * L) (hk : k < l.length) :
    (l.flatten.drop (2 * k * L)).take (2 * L) = l[k] := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons a rest =>
      simp only [Nat.mul_zero, zero_mul, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      have ha : a.length = 2 * L := hl a (List.mem_cons_self ..)
      rw [List.take_append_of_le_length (by omega), ← ha, List.take_length]
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons a rest =>
      have ha : a.length = 2 * L := hl a (List.mem_cons_self ..)
      rw [List.flatten_cons, show 2 * (k + 1) * L = 2 * L + 2 * k * L by ring,
        ← List.drop_drop, List.drop_append_of_le_length (by omega),
        show 2 * L = a.length from ha.symm, List.drop_length, List.nil_append,
        show a.length = 2 * L from ha]
      exact ih rest (fun w hw ↦ hl w (List.mem_cons_of_mem _ hw)) (by simpa using hk)

private lemma getElem_payloadWalk_slice (C₀ C₁ : List V) {L m : ℕ}
    (hC₀ : C₀.length = L) (hC₁ : C₁.length = L) (bits : Fin m → Bool) (i : Fin m) :
    ((payloadWalk C₀ C₁ bits).drop (2 * i.1 * L)).take L = if bits i then C₁ else C₀ := by
  let f : Fin m → List V := fun j ↦ (if bits j then C₁ else C₀) ++ C₁
  have hf_len : ∀ j : Fin m, (f j).length = 2 * L := fun j ↦ by
    dsimp [f]; rw [List.length_append]; split_ifs <;> omega
  have hblock := flatten_drop_take_uniform (k := i.1) (L := L) (List.ofFn f)
    (fun w hw ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw; exact hf_len j)
    (by rw [List.length_ofFn]; exact i.2)
  have htake : ((payloadWalk C₀ C₁ bits).drop (2 * i.1 * L)).take L =
      (((payloadWalk C₀ C₁ bits).drop (2 * i.1 * L)).take (2 * L)).take L := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  rw [htake, payloadWalk, hblock, List.getElem_ofFn]
  dsimp [f]
  have hlen_bit : (if bits i then C₁ else C₀).length = L := by split_ifs <;> assumption
  rw [List.take_append_of_le_length (by omega), ← hlen_bit, List.take_length]

private lemma payloadWalk_injective {C₀ C₁ : List V} {L m : ℕ}
    (hC₀ : C₀.length = L) (hC₁ : C₁.length = L) (hne : C₀ ≠ C₁) :
    Function.Injective (payloadWalk C₀ C₁ (m := m)) := by
  intro b₁ b₂ heq
  funext i
  have h1 := getElem_payloadWalk_slice C₀ C₁ hC₀ hC₁ b₁ i
  have h2 := getElem_payloadWalk_slice C₀ C₁ hC₀ hC₁ b₂ i
  rw [heq] at h1
  have h3 : (if b₁ i then C₁ else C₀) = (if b₂ i then C₁ else C₀) := h1.symm.trans h2
  cases hb₁ : b₁ i <;> cases hb₂ : b₂ i
  · rfl
  · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at h3
    exact absurd h3 hne
  · simp only [hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at h3
    exact absurd h3.symm hne
  · rfl

private lemma exists_v_out_in_payloadWalk_window {C₀ C₁ : List V} {v_out : V} {L m : ℕ}
    (hC₀ : C₀.length = L) (hC₁ : C₁.length = L) (hv₁ : v_out ∈ C₁)
    (bits : Fin m → Bool) (a : ℕ) (ha : a + 3 * L ≤ (payloadWalk C₀ C₁ bits).length) :
    ∃ r : ℕ, ∃ hr : r < 3 * L,
      (payloadWalk C₀ C₁ bits)[a + r]'(by omega) = v_out := by
  obtain ⟨p, hp_lt, hp_eq⟩ := List.mem_iff_getElem.mp hv₁
  have hp_lt_L : p < L := by omega
  have hlen := length_payloadWalk C₀ C₁ hC₀ hC₁ bits
  have hL_pos : 0 < L := by omega
  let q : ℕ := a / (2 * L)
  have hq_mul_le : 2 * q * L ≤ a := by
    have h1 : q * (2 * L) ≤ a := Nat.div_mul_le_self a (2 * L)
    have h2 : 2 * q * L = q * (2 * L) := by ring
    omega
  have hq_gt : a < 2 * (q + 1) * L := by
    have hmod := Nat.mod_lt a (show 0 < 2 * L by omega)
    have hdiv : 2 * L * q + a % (2 * L) = a := Nat.div_add_mod a (2 * L)
    have h1 : 2 * L * q = 2 * q * L := by ring
    have h2 : 2 * (q + 1) * L = 2 * q * L + 2 * L := by ring
    omega
  have hq_lt : q < m := by nlinarith
  have hsep_val : ∀ j : Fin m,
      (payloadWalk C₀ C₁ bits)[2 * j.1 * L + L + p]'(by rw [hlen]; nlinarith [j.2, hp_lt_L]) =
        v_out := by
    intro j
    let f : Fin m → List V := fun k ↦ (if bits k then C₁ else C₀) ++ C₁
    have hf_len : ∀ k : Fin m, (f k).length = 2 * L := fun k ↦ by
      dsimp [f]; rw [List.length_append]; split_ifs <;> omega
    have hblock := flatten_drop_take_uniform (k := j.1) (L := L) (List.ofFn f)
      (fun w hw ↦ by obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw; exact hf_len k)
      (by rw [List.length_ofFn]; exact j.2)
    have hrem_ge : 2 * L ≤ 2 * m * L - 2 * j.1 * L := by
      have hj1 : j.1 + 1 ≤ m := j.2
      have hmul : 2 * (j.1 + 1) * L ≤ 2 * m * L := Nat.mul_le_mul_right L (by omega)
      have hexp : 2 * (j.1 + 1) * L = 2 * j.1 * L + 2 * L := by ring
      omega
    have hget := congrArg (fun l : List V ↦ l[L + p]?) hblock
    rw [List.getElem_ofFn] at hget
    rw [List.getElem?_eq_getElem (by
          rw [List.length_take, List.length_drop, ← payloadWalk, hlen,
            Nat.min_eq_left hrem_ge]; omega),
      List.getElem_take, List.getElem_drop,
      List.getElem?_eq_getElem (by rw [hf_len j]; omega)] at hget
    have hlt_pw : 2 * j.1 * L + (L + p) < (payloadWalk C₀ C₁ bits).length := by
      rw [hlen]; nlinarith [j.2, hp_lt_L]
    have hlt_pw' : 2 * j.1 * L + L + p < (payloadWalk C₀ C₁ bits).length := by
      rw [hlen]; nlinarith [j.2, hp_lt_L]
    have heq : (payloadWalk C₀ C₁ bits)[2 * j.1 * L + (L + p)]'hlt_pw =
        (f ⟨j.1, j.2⟩)[L + p]'(by rw [hf_len j]; omega) := Option.some.inj hget
    have heq2 : (payloadWalk C₀ C₁ bits)[2 * j.1 * L + L + p]'hlt_pw' =
        (payloadWalk C₀ C₁ bits)[2 * j.1 * L + (L + p)]'hlt_pw := by
      congr 1; omega
    rw [heq2, heq]
    dsimp [f]
    have hlen_bit : (if bits j then C₁ else C₀).length = L := by split_ifs <;> assumption
    rw [List.getElem_append_right (by omega)]
    simpa only [hlen_bit, Nat.add_sub_cancel_left] using hp_eq
  by_cases hcase : a ≤ 2 * q * L + L + p
  · have hstep_lt : 2 * q * L + L + p - a < 3 * L := by omega
    refine ⟨2 * q * L + L + p - a, hstep_lt, ?_⟩
    have hidx : a + (2 * q * L + L + p - a) = 2 * q * L + L + p := by omega
    simpa only [hidx] using hsep_val ⟨q, hq_lt⟩
  · have hq1_lt : q + 1 < m := by nlinarith
    have h2q1 : 2 * (q + 1) * L = 2 * q * L + 2 * L := by ring
    have hstep_lt : 2 * (q + 1) * L + L + p - a < 3 * L := by omega
    refine ⟨2 * (q + 1) * L + L + p - a, hstep_lt, ?_⟩
    have hidx : a + (2 * (q + 1) * L + L + p - a) = 2 * (q + 1) * L + L + p := by omega
    simpa only [hidx] using hsep_val ⟨q + 1, hq1_lt⟩

/-- **Self-synchronizing return-word codebook theorem**:
Given a finite nontrivial primitive directed graph `(V, R)`, a finite alphabet `B`, and a
subexponential-complexity two-sided subshift `S : Subshift B ℤ`, there exist a base vertex `v₀`,
a distinguished vertex `v_out`, a threshold `N₀ ≥ 1`, a synchronization run length `H ≥ 1`, and a
fixed anchor offset `off` such that for every `N ≥ N₀` (`H + off + 1 ≤ N`) there is an injective
encoding `code : List B → List V` of `S`-words of length in `[N, 2 * N - 1]` satisfying exact
length preservation, closed `R`-walk admissibility at `v₀`, full vertex coverage, injectivity, and
exact self-synchronization via `v_out`-free runs. -/
theorem exists_sync_codebook_of_subexponential [Fintype V] [DecidableEq V] [Nontrivial V]
    {R : V → V → Prop} (hprim : (Matrix.transitionMatrix ℝ R).IsPrimitive)
    {B : Type*} [TopologicalSpace B] [Finite B] (S : Subshift B ℤ)
    (hsubexp : Tendsto (fun n : ℕ ↦ Real.log (S.biComplexity n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∃ (v₀ v_out : V) (N₀ H off : ℕ),
      1 ≤ N₀ ∧ 1 ≤ H ∧
      ∀ N : ℕ, N₀ ≤ N →
        H + off + 1 ≤ N ∧
        ∃ code : List B → List V,
          (∀ w ∈ S.biLanguage, N ≤ w.length → w.length ≤ 2 * N - 1 →
            (code w).length = w.length ∧
            IsGraphWalk R v₀ v₀ (code w) ∧
            (∀ u : V, u ∈ code w) ∧
            (∀ r : ℕ, (hr : r < H + off) → (code w)[r]? ≠ some v_out) ∧
            (code w)[H + off]? = some v_out ∧
            (∀ a : ℕ, H + off ≤ a → a + H ≤ (code w).length →
              ∃ r : ℕ, r < H ∧ (code w)[a + r]? = some v_out) ∧
            (∃ r : ℕ, r < H ∧ (code w)[(code w).length - 1 - r]? = some v_out)) ∧
          (∀ w₁ ∈ S.biLanguage, ∀ w₂ ∈ S.biLanguage,
            N ≤ w₁.length → w₁.length ≤ 2 * N - 1 →
            N ≤ w₂.length → w₂.length ≤ 2 * N - 1 →
            code w₁ = code w₂ → w₁ = w₂) := by
  classical
  obtain ⟨v₀, v_out, K, L, Γ_cov, C₀, C₁, hK1, hL1, hΓ_pos, hmix, hΓ_walk, hΓ_cov,
    hC₀_walk, hC₀_len, hC₁_walk, hC₁_len, hv₀_not, hv₁_in, _⟩ :=
    exists_sync_blocks_of_isPrimitive hprim
  have hC_ne : C₀ ≠ C₁ := fun h ↦ hv₀_not (h ▸ hv₁_in)
  have hex_off : ∃ i : ℕ, i < L ∧ C₁[i]? = some v_out := by
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hv₁_in
    exact ⟨i, by omega, by rw [List.getElem?_eq_getElem hi, heq]⟩
  let off : ℕ := Nat.find hex_off
  have hoff_lt : off < L := (Nat.find_spec hex_off).1
  have hoff_eq : C₁[off]'(by omega) = v_out := by
    have h := (Nat.find_spec hex_off).2
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have hoff_min : ∀ r : ℕ, (hr : r < off) → C₁[r]'(by omega) ≠ v_out := fun r hr heq ↦
    Nat.find_min hex_off hr ⟨by omega, by rw [List.getElem?_eq_getElem (by omega), heq]⟩
  let R_sync : ℕ := Γ_cov.length + K + 6
  let H : ℕ := R_sync * L
  let F₀ : ℕ := H + Γ_cov.length + K + 3 * L
  have hH_ge : Γ_cov.length + K + 6 * L ≤ H := by
    dsimp [H, R_sync]
    nlinarith
  have hH1 : 1 ≤ H := by omega
  let ε : ℝ := Real.log 2 / (4 * (L : ℝ))
  have hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hε_pos : 0 < ε := by positivity
  have hev := Metric.tendsto_atTop.mp hsubexp ε hε_pos
  obtain ⟨N₁, hN₁⟩ := hev
  let N₀ : ℕ := max (max N₁ (2 * F₀ + 4 * L + 2)) (H + off + 1)
  have hN₀_ge1 : 1 ≤ N₀ := by omega
  refine ⟨v₀, v_out, N₀, H, off, hN₀_ge1, hH1, fun N hN ↦ ?_⟩
  refine ⟨by omega, ?_⟩
  let mLen : ℕ → ℕ := fun g ↦ (g - F₀) / (2 * L)
  let remLen : ℕ → ℕ := fun g ↦ (g - F₀) % (2 * L)
  have hmLen_pos : ∀ g : ℕ, N₀ ≤ g → 1 ≤ mLen g := fun g hg ↦ by
    have hsub : 2 * L ≤ g - F₀ := by omega
    exact Nat.div_pos hsub (by omega)
  have hbridge_ex : ∀ g : ℕ, ∃ br : List V, br.length = K + remLen g ∧ IsGraphWalk R v₀ v₀ br :=
    fun g ↦ hmix v₀ v₀ (K + remLen g) (by omega)
  choose bridge hbridge_len hbridge_walk using hbridge_ex
  let header : List V := (List.replicate R_sync C₀).flatten
  have hheader_len : header.length = H := by
    simp [header, H, List.length_flatten, List.map_replicate, List.sum_replicate, hC₀_len]
  have hheader_walk : IsGraphWalk R v₀ v₀ header := isGraphWalk_replicate hC₀_walk R_sync
  have hheader_not : v_out ∉ header := by
    intro hm
    rw [List.mem_flatten] at hm
    obtain ⟨l, hl, hvl⟩ := hm
    rw [List.eq_of_mem_replicate hl] at hvl
    exact hv₀_not hvl
  let mkWord : ∀ (g : ℕ), (Fin (mLen g) → Bool) → List V := fun g bits ↦
    header ++ C₁ ++ Γ_cov ++ C₁ ++ payloadWalk C₀ C₁ bits ++ bridge g ++ C₁
  have hmkWord_len : ∀ g : ℕ, N₀ ≤ g → ∀ bits : Fin (mLen g) → Bool,
      (mkWord g bits).length = g := by
    intro g hg bits
    have hdiv : 2 * L * mLen g + remLen g = g - F₀ := Nat.div_add_mod (g - F₀) (2 * L)
    simp only [mkWord, List.length_append, hheader_len, hC₁_len, hbridge_len,
      length_payloadWalk C₀ C₁ hC₀_len hC₁_len]
    have hmul : 2 * mLen g * L = 2 * L * mLen g := by ring
    dsimp [F₀] at hdiv ⊢
    omega
  have hmkWord_walk : ∀ (g : ℕ) (bits : Fin (mLen g) → Bool),
      IsGraphWalk R v₀ v₀ (mkWord g bits) := fun g bits ↦
    isGraphWalk_append
      (isGraphWalk_append
        (isGraphWalk_append
          (isGraphWalk_append
            (isGraphWalk_append
              (isGraphWalk_append hheader_walk hC₁_walk) hΓ_walk) hC₁_walk)
            (isGraphWalk_payloadWalk hC₀_walk hC₁_walk bits))
          (hbridge_walk g))
      hC₁_walk
  have hmkWord_cov : ∀ (g : ℕ) (bits : Fin (mLen g) → Bool) (u : V), u ∈ mkWord g bits := by
    intro g bits u
    simp only [mkWord, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hΓ_cov u)))))
  have hmkWord_inj : ∀ (g : ℕ), Function.Injective (mkWord g) := by
    intro g b₁ b₂ heq
    dsimp [mkWord] at heq
    have h1 : payloadWalk C₀ C₁ b₁ ++ bridge g ++ C₁ =
        payloadWalk C₀ C₁ b₂ ++ bridge g ++ C₁ := by
      have hassoc : ∀ p : List V,
          header ++ C₁ ++ Γ_cov ++ C₁ ++ p ++ bridge g ++ C₁ =
            (header ++ C₁ ++ Γ_cov ++ C₁) ++ (p ++ bridge g ++ C₁) := fun p ↦ by
        simp [List.append_assoc]
      rw [hassoc, hassoc] at heq
      exact List.append_cancel_left heq
    have h2 : payloadWalk C₀ C₁ b₁ = payloadWalk C₀ C₁ b₂ :=
      List.append_cancel_right (List.append_cancel_right h1)
    exact payloadWalk_injective hC₀_len hC₁_len hC_ne h2
  have hmkWord_prefix_ne : ∀ (g : ℕ) (hg : N₀ ≤ g) (bits : Fin (mLen g) → Bool) (r : ℕ)
      (hr : r < H + off), (mkWord g bits)[r]? ≠ some v_out := by
    intro g hg bits r hr
    have hlen_g := hmkWord_len g hg bits
    rw [List.getElem?_eq_getElem (by omega)]
    intro hsome
    have hval := Option.some.inj hsome
    have hrew : mkWord g bits = (header ++ C₁) ++ (Γ_cov ++ C₁ ++ payloadWalk C₀ C₁ bits ++
        bridge g ++ C₁) := by
      simp [mkWord, List.append_assoc]
    have hlt_hc : r < (header ++ C₁).length := by
      rw [List.length_append, hheader_len, hC₁_len]; omega
    have hget : (mkWord g bits)[r]'(by omega) = (header ++ C₁)[r]'hlt_hc := by
      simp only [hrew]
      exact List.getElem_append_left hlt_hc
    rw [hget] at hval
    by_cases hrH : r < H
    · rw [List.getElem_append_left (by rw [hheader_len]; exact hrH)] at hval
      exact hheader_not (hval ▸ List.getElem_mem _)
    · rw [List.getElem_append_right (by rw [hheader_len]; omega)] at hval
      simp only [hheader_len] at hval
      exact hoff_min (r - H) (by omega) hval
  have hmkWord_off_eq : ∀ (g : ℕ) (hg : N₀ ≤ g) (bits : Fin (mLen g) → Bool),
      (mkWord g bits)[H + off]? = some v_out := by
    intro g hg bits
    have hlen_g := hmkWord_len g hg bits
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have hrew : mkWord g bits = (header ++ C₁) ++ (Γ_cov ++ C₁ ++ payloadWalk C₀ C₁ bits ++
        bridge g ++ C₁) := by
      simp [mkWord, List.append_assoc]
    have hlt_hc : H + off < (header ++ C₁).length := by
      rw [List.length_append, hheader_len, hC₁_len]; omega
    have hget : (mkWord g bits)[H + off]'(by omega) = (header ++ C₁)[H + off]'hlt_hc := by
      simp only [hrew]
      exact List.getElem_append_left hlt_hc
    rw [hget, List.getElem_append_right (by rw [hheader_len]; omega)]
    simpa only [hheader_len, Nat.add_sub_cancel_left] using hoff_eq
  have hmkWord_tail_hit : ∀ (g : ℕ) (hg : N₀ ≤ g) (bits : Fin (mLen g) → Bool),
      ∃ r : ℕ, r < H ∧ (mkWord g bits)[(mkWord g bits).length - 1 - r]? = some v_out := by
    intro g hg bits
    have hlen_g := hmkWord_len g hg bits
    refine ⟨L - 1 - off, by omega, ?_⟩
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have hpre_len : (header ++ C₁ ++ Γ_cov ++ C₁ ++ payloadWalk C₀ C₁ bits ++ bridge g).length =
        g - L := by
      have h := hlen_g
      simp only [mkWord, List.length_append, hC₁_len] at h ⊢
      omega
    have hge : (header ++ C₁ ++ Γ_cov ++ C₁ ++ payloadWalk C₀ C₁ bits ++ bridge g).length ≤
        (mkWord g bits).length - 1 - (L - 1 - off) := by omega
    dsimp only [mkWord]
    rw [List.getElem_append_right hge]
    have hsub : (mkWord g bits).length - 1 - (L - 1 - off) -
        (header ++ C₁ ++ Γ_cov ++ C₁ ++ payloadWalk C₀ C₁ bits ++ bridge g).length = off := by omega
    simpa only [hsub] using hoff_eq
  have hmkWord_interior : ∀ (g : ℕ) (hg : N₀ ≤ g) (bits : Fin (mLen g) → Bool)
      (a : ℕ) (ha1 : H + off ≤ a) (ha2 : a + H ≤ (mkWord g bits).length),
      ∃ r : ℕ, r < H ∧ (mkWord g bits)[a + r]? = some v_out := by
    intro g hg bits a ha1 ha2
    have hlen_g := hmkWord_len g hg bits
    let P₀ : ℕ := H + 2 * L + Γ_cov.length
    let P₁ : ℕ := P₀ + 2 * mLen g * L
    have hP₁_le : P₁ ≤ g - L := by
      have hdiv : 2 * L * mLen g + remLen g = g - F₀ := Nat.div_add_mod (g - F₀) (2 * L)
      dsimp [P₁, P₀, F₀]
      have hmul : 2 * mLen g * L = 2 * L * mLen g := by ring
      omega
    have hrem_lt : remLen g < 2 * L := Nat.mod_lt _ (by omega)
    have hp₂_val : (mkWord g bits)[H + L + Γ_cov.length + off]'(by omega) = v_out := by
      have hrew : mkWord g bits =
          ((header ++ C₁ ++ Γ_cov) ++ C₁) ++ (payloadWalk C₀ C₁ bits ++ bridge g ++ C₁) := by
        simp [mkWord, List.append_assoc]
      have hpre : (header ++ C₁ ++ Γ_cov).length = H + L + Γ_cov.length := by
        simp [hheader_len, hC₁_len]; omega
      have hlt : H + L + Γ_cov.length + off < ((header ++ C₁ ++ Γ_cov) ++ C₁).length := by
        rw [List.length_append, hpre, hC₁_len]; omega
      have hget : (mkWord g bits)[H + L + Γ_cov.length + off]'(by omega) =
          ((header ++ C₁ ++ Γ_cov) ++ C₁)[H + L + Γ_cov.length + off]'hlt := by
        simp only [hrew]
        exact List.getElem_append_left hlt
      rw [hget, List.getElem_append_right (by omega)]
      simpa only [hpre, Nat.add_sub_cancel_left] using hoff_eq
    have hp₃_val : (mkWord g bits)[g - L + off]'(by omega) = v_out := by
      have hpre_len : (header ++ C₁ ++ Γ_cov ++ C₁ ++ payloadWalk C₀ C₁ bits ++ bridge g).length =
          g - L := by
        have h := hlen_g
        simp only [mkWord, List.length_append, hC₁_len] at h ⊢
        omega
      dsimp only [mkWord]
      rw [List.getElem_append_right (by omega)]
      simpa only [hpre_len, Nat.add_sub_cancel_left] using hoff_eq
    by_cases hc1 : a ≤ H + L + Γ_cov.length + off
    · refine ⟨H + L + Γ_cov.length + off - a, by omega, ?_⟩
      rw [List.getElem?_eq_getElem (by omega)]
      congr 1
      have hidx : a + (H + L + Γ_cov.length + off - a) = H + L + Γ_cov.length + off := by omega
      simpa only [hidx] using hp₂_val
    · by_cases hc2 : max a P₀ + 3 * L ≤ P₁
      · let a' : ℕ := max a P₀
        have ha'_ge : P₀ ≤ a' := le_max_right a P₀
        have ha'_lt : a' - P₀ + 3 * L ≤ (payloadWalk C₀ C₁ bits).length := by
          rw [length_payloadWalk C₀ C₁ hC₀_len hC₁_len]
          dsimp [a', P₁, P₀] at ha'_ge hc2 ⊢
          omega
        obtain ⟨r', hr'_lt, hr'_eq⟩ :=
          exists_v_out_in_payloadWalk_window hC₀_len hC₁_len hv₁_in bits (a' - P₀) ha'_lt
        have hstep_gap : a' - a ≤ L := by dsimp [a', P₀]; omega
        refine ⟨(a' - a) + r', by omega, ?_⟩
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        have hidx : a + ((a' - a) + r') = P₀ + (a' - P₀ + r') := by omega
        have hrew : mkWord g bits =
            ((header ++ C₁ ++ Γ_cov ++ C₁) ++ payloadWalk C₀ C₁ bits) ++ (bridge g ++ C₁) := by
          simp [mkWord, List.append_assoc]
        have hpre : (header ++ C₁ ++ Γ_cov ++ C₁).length = P₀ := by
          simp [P₀, hheader_len, hC₁_len]; omega
        have hlt_left : P₀ + (a' - P₀ + r') <
            ((header ++ C₁ ++ Γ_cov ++ C₁) ++ payloadWalk C₀ C₁ bits).length := by
          rw [List.length_append, hpre]
          omega
        have hget : (mkWord g bits)[a + ((a' - a) + r')]'(by omega) =
            ((header ++ C₁ ++ Γ_cov ++ C₁) ++
              payloadWalk C₀ C₁ bits)[P₀ + (a' - P₀ + r')]'hlt_left := by
          simp only [hidx, hrew]
          exact List.getElem_append_left hlt_left
        rw [hget, List.getElem_append_right (by omega)]
        simpa only [hpre, Nat.add_sub_cancel_left] using hr'_eq
      · have hgap : g - L + off < a + H := by
          have hdiv : 2 * L * mLen g + remLen g = g - F₀ := Nat.div_add_mod (g - F₀) (2 * L)
          have hmul : 2 * mLen g * L = 2 * L * mLen g := by ring
          have hmax_le : max a P₀ ≤ a + L := by dsimp [P₀]; omega
          dsimp [P₁, P₀, F₀] at *
          omega
        refine ⟨g - L + off - a, by omega, ?_⟩
        rw [List.getElem?_eq_getElem (by omega)]
        congr 1
        have hidx : a + (g - L + off - a) = g - L + off := by omega
        simpa only [hidx] using hp₃_val
  have hcard_le : ∀ g : ℕ, N₀ ≤ g → S.biComplexity g ≤ Fintype.card (Fin (mLen g) → Bool) := by
    intro g hg
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    by_cases hc0 : S.biComplexity g = 0
    · rw [hc0]; exact Nat.zero_le _
    · have hc_pos : (0 : ℝ) < (S.biComplexity g : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have hdist := hN₁ g (by omega)
      rw [Real.dist_eq, sub_zero] at hdist
      have hlt_eps : Real.log (S.biComplexity g : ℝ) / (g : ℝ) < ε :=
        lt_of_le_of_lt (le_abs_self _) hdist
      have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_lt : Real.log (S.biComplexity g : ℝ) < ε * (g : ℝ) :=
        (div_lt_iff₀ hg_pos).mp hlt_eps
      have hm_ge : (g : ℝ) / (4 * (L : ℝ)) ≤ (mLen g : ℝ) := by
        have hdiv : 2 * L * mLen g + remLen g = g - F₀ := Nat.div_add_mod (g - F₀) (2 * L)
        have hrem : remLen g < 2 * L := Nat.mod_lt _ (by omega)
        have hnat : g ≤ 4 * L * mLen g := by
          have h1 : g + 2 * F₀ + 4 * L ≤ 2 * g := by omega
          have h2 : g + 4 * L ≤ 2 * (g - F₀) := by omega
          have h3 : 2 * (g - F₀) = 4 * L * mLen g + 2 * remLen g := by
            have := congrArg (2 * ·) hdiv
            linarith
          omega
        have hreal : (g : ℝ) ≤ 4 * (L : ℝ) * (mLen g : ℝ) := by exact_mod_cast hnat
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hlog_le_pow : Real.log (S.biComplexity g : ℝ) < Real.log (((2 ^ mLen g : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        calc Real.log (S.biComplexity g : ℝ)
            < ε * (g : ℝ) := hlog_lt
          _ = Real.log 2 * ((g : ℝ) / (4 * (L : ℝ))) := by dsimp [ε]; ring
          _ ≤ Real.log 2 * (mLen g : ℝ) := mul_le_mul_of_nonneg_left hm_ge hlog2_pos.le
          _ = (mLen g : ℝ) * Real.log 2 := mul_comm _ _
      have hreal_lt : (S.biComplexity g : ℝ) < ((2 ^ mLen g : ℕ) : ℝ) := by
        have hpow_pos : (0 : ℝ) < ((2 ^ mLen g : ℕ) : ℝ) := by positivity
        exact (Real.log_lt_log_iff hc_pos hpow_pos).mp hlog_le_pow
      exact le_of_lt (by exact_mod_cast hreal_lt)
  have hinj_g : ∀ g : ℕ, N ≤ g →
      ∃ f : List B → (Fin (mLen g) → Bool),
        Set.InjOn f (S.biLanguageOfLength g) := by
    intro g hg
    have hfin : (S.biLanguageOfLength g).Finite := S.biLanguageOfLength_finite g
    let _ : Fintype ↥(S.biLanguageOfLength g) := hfin.fintype
    have hle : Fintype.card ↥(S.biLanguageOfLength g) ≤ Fintype.card (Fin (mLen g) → Bool) := by
      have hnc : Fintype.card ↥(S.biLanguageOfLength g) = S.biComplexity g := by
        rw [Subshift.biComplexity_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [hnc]
      exact hcard_le g (by omega)
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
    refine ⟨fun w ↦ if hw : w ∈ S.biLanguageOfLength g then e ⟨w, hw⟩ else fun _ ↦ false,
      fun w₁ hw₁ w₂ hw₂ heq ↦ ?_⟩
    simp only [dite_eq_left hw₁, dite_eq_left hw₂] at heq
    exact congrArg Subtype.val (e.injective heq)
  choose bitsOf hbitsOf_inj using hinj_g
  let code : List B → List V := fun w ↦
    if hw : N ≤ w.length then mkWord w.length (bitsOf w.length hw w) else []
  refine ⟨code, ?_, ?_⟩
  · intro w hw hN1 hN2
    have hcw : code w = mkWord w.length (bitsOf w.length hN1 w) := dite_eq_left hN1
    rw [hcw]
    exact ⟨hmkWord_len w.length (by omega) _,
      hmkWord_walk w.length _,
      hmkWord_cov w.length _,
      hmkWord_prefix_ne w.length (by omega) _,
      hmkWord_off_eq w.length (by omega) _,
      hmkWord_interior w.length (by omega) _,
      hmkWord_tail_hit w.length (by omega) _⟩
  · intro w₁ hw₁ w₂ hw₂ h1a h1b h2a h2b heq
    have hcw₁ : code w₁ = mkWord w₁.length (bitsOf w₁.length h1a w₁) := dite_eq_left h1a
    have hcw₂ : code w₂ = mkWord w₂.length (bitsOf w₂.length h2a w₂) := dite_eq_left h2a
    rw [hcw₁, hcw₂] at heq
    have hlen_eq : w₁.length = w₂.length := by
      have h1 := hmkWord_len w₁.length (by omega) (bitsOf w₁.length h1a w₁)
      have h2 := hmkWord_len w₂.length (by omega) (bitsOf w₂.length h2a w₂)
      have h3 := congrArg List.length heq
      omega
    have hstep : ∀ {g₁ g₂ : ℕ} (hg : g₁ = g₂) (hg₁ : N ≤ g₁) (hg₂ : N ≤ g₂),
        mkWord g₁ (bitsOf g₁ hg₁ w₁) = mkWord g₂ (bitsOf g₂ hg₂ w₂) →
        bitsOf g₁ hg₁ w₁ = bitsOf g₁ hg₁ w₂ := by
      rintro g₁ g₂ rfl hg₁ hg₂ h
      exact hmkWord_inj g₁ h
    have hbits_eq : bitsOf w₁.length h1a w₁ = bitsOf w₁.length h1a w₂ :=
      hstep hlen_eq h1a h2a heq
    have hw₁' : w₁ ∈ S.biLanguageOfLength w₁.length :=
      Subshift.mem_biLanguage_iff_mem_biLanguageOfLength.mp hw₁
    have hw₂' : w₂ ∈ S.biLanguageOfLength w₁.length := by
      rw [hlen_eq]
      exact Subshift.mem_biLanguage_iff_mem_biLanguageOfLength.mp hw₂
    exact hbitsOf_inj w₁.length h1a hw₁' hw₂' hbits_eq

end SyncCodebook

end Dynamics
