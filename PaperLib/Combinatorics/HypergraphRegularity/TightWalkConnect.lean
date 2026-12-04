module

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Walks and Local Absorber Counting

Tight-walk calculus on lists, codegree-neighborhood intersection bounds, and the local absorber
counting lemma for `TauCeti.UniformHypergraph.dirac_tight_hamilton_cycle`.
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

section TightWalkCalculus

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- A list `L : List V` is a tight walk in `H` if every `k` consecutive entries form an edge. -/
def IsTightWalk (H : UniformHypergraph k V) (L : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + k ≤ L.length),
    (univ : Finset (Fin k)).image (fun j : Fin k ↦ L[i + j.val]'(by omega)) ∈ H.edges

/-- Definitional unfolding of `IsTightWalk`. -/
lemma isTightWalk_def (H : UniformHypergraph k V) (L : List V) :
    H.IsTightWalk L =
      ∀ (i : ℕ) (hi : i + k ≤ L.length),
        (univ : Finset (Fin k)).image (fun j : Fin k ↦ L[i + j.val]'(by omega)) ∈ H.edges := by
  rfl

/-- Characterization of `IsTightWalk`. -/
@[simp] theorem isTightWalk_iff {H : UniformHypergraph k V} {L : List V} :
    H.IsTightWalk L ↔
      ∀ (i : ℕ) (hi : i + k ≤ L.length),
        (univ : Finset (Fin k)).image (fun j : Fin k ↦ L[i + j.val]'(by omega)) ∈ H.edges :=
  Iff.rfl

/-- Every suffix of a tight walk is a tight walk. -/
theorem IsTightWalk.drop {H : UniformHypergraph k V} {L : List V}
    (hL : H.IsTightWalk L) (d : ℕ) : H.IsTightWalk (L.drop d) := fun i hi ↦ by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using hL 0 (by omega)
  · rw [List.length_drop] at hi
    convert hL (d + i) (by omega) using 1
    exact image_congr fun j _ ↦ by rw [List.getElem_drop]; congr 1; omega

/-- Every prefix of a tight walk is a tight walk. -/
theorem IsTightWalk.take {H : UniformHypergraph k V} {L : List V}
    (hL : H.IsTightWalk L) (m : ℕ) : H.IsTightWalk (L.take m) := fun i hi ↦ by
  rw [List.length_take] at hi
  convert hL i (by omega) using 1
  exact image_congr fun _ _ ↦ List.getElem_take

/-- Reversing a tight walk yields a tight walk. -/
theorem IsTightWalk.reverse {H : UniformHypergraph k V} {L : List V}
    (hL : H.IsTightWalk L) : H.IsTightWalk L.reverse := fun i hi ↦ by
  rw [List.length_reverse] at hi
  convert hL (L.length - (i + k)) (by omega) using 1
  ext x; simp only [mem_image, mem_univ, true_and]
  constructor <;> rintro ⟨j, rfl⟩ <;>
    exact ⟨j.rev, by rw [List.getElem_reverse]; congr 1; simp; omega⟩

/-- Gluing two tight walks along a shared overlap `M` of length at least `k - 1`. -/
theorem IsTightWalk.append_mid {H : UniformHypergraph k V} {L₁ M L₂ : List V}
    (h₁ : H.IsTightWalk (L₁ ++ M)) (h₂ : H.IsTightWalk (M ++ L₂)) (hM : k - 1 ≤ M.length) :
    H.IsTightWalk (L₁ ++ M ++ L₂) := fun i hi ↦ by
  simp only [List.length_append] at hi
  by_cases h : i + k ≤ (L₁ ++ M).length
  · convert h₁ i h using 1; exact image_congr fun _ _ ↦ List.getElem_append_left (by omega)
  · simp only [List.length_append] at h
    convert h₂ (i - L₁.length) (by rw [List.length_append]; omega) using 1
    refine image_congr fun j _ ↦ ?_
    simp only [List.getElem_append, List.length_append]
    split_ifs <;> first | omega | (congr 1; omega)

/-- Appending `L₂` to `L₁` when the `(k - 1)`-suffix of `L₁` followed by `L₂` is a tight walk. -/
theorem IsTightWalk.append_of_suffix {H : UniformHypergraph k V} {L₁ L₂ : List V}
    (h₁ : H.IsTightWalk L₁) (h₂ : H.IsTightWalk (L₁.drop (L₁.length - (k - 1)) ++ L₂))
    (hL₁ : k - 1 ≤ L₁.length) : H.IsTightWalk (L₁ ++ L₂) := by
  have h := (List.take_append_drop (L₁.length - (k - 1)) L₁).symm
  rw [h]; exact (h ▸ h₁).append_mid h₂ (by rw [List.length_drop]; omega)

/-- Converting a cyclic tight-walk decomposition `P₁ ++ P₂` into a tight Hamilton cycle. -/
theorem exists_tight_hamilton_cycle_of_lists [Fintype V] {H : UniformHypergraph k V}
    (hk : 2 ≤ k) {P₁ P₂ : List V}
    (hnd₁ : P₁.Nodup) (hnd₂ : P₂.Nodup) (hdisj : Disjoint P₁.toFinset P₂.toFinset)
    (hlen : P₁.length + P₂.length = Fintype.card V)
    (hP₁_len : 2 * (k - 1) ≤ P₁.length) (hP₂_len : k - 1 ≤ P₂.length)
    (hW₁ : H.IsTightWalk P₁)
    (hW₂ : H.IsTightWalk (P₁.drop (P₁.length - (k - 1)) ++ P₂ ++ P₁.take (k - 1))) :
    ∃ ψ : ZMod (Fintype.card V) ≃ V, ∀ t : ZMod (Fintype.card V),
      (univ : Finset (Fin k)).image (fun j : Fin k ↦ ψ (t + (j.val : ZMod (Fintype.card V))))
        ∈ H.edges := by
  let L := P₁ ++ P₂
  have hL : L.length = Fintype.card V := by simp [L, hlen]
  have hnd : L.Nodup := List.nodup_append.mpr ⟨hnd₁, hnd₂, fun a ha _ hb h ↦
    disjoint_left.mp hdisj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr (h ▸ hb))⟩
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let ψ : ZMod (Fintype.card V) ≃ V := Equiv.ofBijective
    (fun t ↦ L[t.val]'(by rw [hL]; exact ZMod.val_lt t))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ ZMod.val_injective _ ((List.Nodup.getElem_inj_iff hnd).mp h), ZMod.card _⟩)
  refine ⟨ψ, fun t ↦ ?_⟩
  have ht : t.val < P₁.length + P₂.length := by rw [hlen]; exact ZMod.val_lt t
  have hget (j : Fin k) : ψ (t + (j.val : ZMod (Fintype.card V))) =
      L[(t.val + j.val) % (P₁.length + P₂.length)]'(by
        have := Nat.mod_lt (t.val + j.val) (show 0 < P₁.length + P₂.length by omega); omega) := by
    change L[(t + (j.val : ZMod (Fintype.card V))).val]'_ = _
    congr 1; rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega), hlen]
  by_cases hs : t.val + k ≤ P₁.length
  · convert hW₁ t.val hs using 1
    refine image_congr fun j _ ↦ ?_
    rw [hget j]
    simp only [L, Nat.mod_eq_of_lt (show t.val + j.val < P₁.length + P₂.length by omega)]
    exact List.getElem_append_left (by omega)
  · let u := t.val - (P₁.length - (k - 1))
    convert hW₂ u (by simp [u]; omega) using 1
    refine image_congr fun j _ ↦ ?_
    rw [hget j]
    by_cases h : t.val + j.val < P₁.length + P₂.length <;>
      [simp only [L, Nat.mod_eq_of_lt h];
       simp only [L, show (t.val + j.val) % (P₁.length + P₂.length) =
         t.val + j.val - (P₁.length + P₂.length) by
           rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]]]
    all_goals
      simp only [List.getElem_append, List.getElem_drop, List.getElem_take,
        List.length_append, List.length_drop]
      split_ifs <;> first | omega | (congr 1; omega)

end TightWalkCalculus

section CodegreeNeighbors

variable {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices `v ∉ σ` such that `insert v σ ∈ H.edges`. -/
def codegNeighbors (H : UniformHypergraph k V) (σ : Finset V) : Finset V :=
  univ.filter fun v ↦ v ∉ σ ∧ insert v σ ∈ H.edges

/-- Definitional unfolding of `codegNeighbors`. -/
lemma codegNeighbors_def (H : UniformHypergraph k V) (σ : Finset V) :
    H.codegNeighbors σ = univ.filter fun v ↦ v ∉ σ ∧ insert v σ ∈ H.edges := by rfl

/-- Membership characterization for `codegNeighbors`. -/
@[simp] theorem mem_codegNeighbors_iff {H : UniformHypergraph k V} {σ : Finset V} {v : V} :
    v ∈ H.codegNeighbors σ ↔ v ∉ σ ∧ insert v σ ∈ H.edges := by
  simp [codegNeighbors_def]

/-- For a `(k - 1)`-subset `σ`, `#(H.codegNeighbors σ) = H.codegree σ`. -/
theorem card_codegNeighbors_eq_codegree (H : UniformHypergraph k V) (hk : 1 ≤ k)
    {σ : Finset V} (hσ : #σ = k - 1) :
    #(H.codegNeighbors σ) = H.codegree σ := by
  rw [codegNeighbors_def, codegree_def]
  refine card_bij (fun v _ ↦ insert v σ)
    (fun v hv ↦ mem_filter.mpr ⟨(mem_filter.mp hv).2.2, subset_insert v σ⟩)
    (fun v₁ hv₁ _ _ h ↦ (mem_insert.mp (h ▸ mem_insert_self v₁ σ)).resolve_right
      (mem_filter.mp hv₁).2.1)
    fun e he ↦ ?_
  rcases mem_filter.mp he with ⟨heH, hσe⟩
  obtain ⟨v, hv⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset hσe, H.edge_card e heH, hσ]; omega)
  have hve : insert v σ = e := by rw [← union_sdiff_of_subset hσe, hv, union_comm, singleton_union]
  exact ⟨v, mem_filter.mpr ⟨mem_univ _, (mem_sdiff.mp (hv ▸ mem_singleton_self v)).2,
    hve.symm ▸ heH⟩, hve⟩

/-- Common codegree neighborhood bound under minimum `(k - 1)`-codegree `(1 / 2 + γ) * |V|`. -/
theorem card_inter_codegNeighbors_ge {H : UniformHypergraph k V} (hk : 1 ≤ k) {γ : ℝ}
    (hdeg : ∀ σ : Finset V, #σ = k - 1 →
      (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ))
    {σ₁ σ₂ : Finset V} (hσ₁ : #σ₁ = k - 1) (hσ₂ : #σ₂ = k - 1) :
    2 * γ * (Fintype.card V : ℝ) ≤ (#(H.codegNeighbors σ₁ ∩ H.codegNeighbors σ₂) : ℝ) := by
  let A := H.codegNeighbors σ₁; let B := H.codegNeighbors σ₂
  have h1 := H.card_codegNeighbors_eq_codegree hk hσ₁ ▸ hdeg σ₁ hσ₁
  have h2 := H.card_codegNeighbors_eq_codegree hk hσ₂ ▸ hdeg σ₂ hσ₂
  have hu : (#(A ∪ B) : ℝ) ≤ Fintype.card V := by exact_mod_cast (card_le_univ _).trans_eq card_univ
  have hiu : (#(A ∪ B) : ℝ) + #(A ∩ B) = #A + #B := by exact_mod_cast card_union_add_card_inter A B
  linarith

end CodegreeNeighbors

section LocalAbsorber

/-- An injective `2 * (k - 1)`-tuple `T` is a local absorber for `v` in `H`. -/
def IsAbsorber {k : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    (T : Fin (2 * (k - 1)) → V) : Prop :=
  Function.Injective T ∧
  v ∉ univ.image T ∧
  H.IsTightWalk (List.ofFn T) ∧
  H.IsTightWalk ((List.ofFn T).take (k - 1) ++ [v] ++ (List.ofFn T).drop (k - 1))

/-- Definitional unfolding of `IsAbsorber`. -/
lemma isAbsorber_def {k : ℕ} {V : Type*} [DecidableEq V] (H : UniformHypergraph k V) (v : V)
    (T : Fin (2 * (k - 1)) → V) :
    H.IsAbsorber v T =
      (Function.Injective T ∧
        v ∉ univ.image T ∧
        H.IsTightWalk (List.ofFn T) ∧
        H.IsTightWalk ((List.ofFn T).take (k - 1) ++ [v] ++ (List.ofFn T).drop (k - 1))) := by
  rfl

/-- Characterization of `IsAbsorber`. -/
@[simp] theorem isAbsorber_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} {v : V} {T : Fin (2 * (k - 1)) → V} :
    H.IsAbsorber v T ↔
      Function.Injective T ∧
      v ∉ univ.image T ∧
      H.IsTightWalk (List.ofFn T) ∧
      H.IsTightWalk ((List.ofFn T).take (k - 1) ++ [v] ++ (List.ofFn T).drop (k - 1)) :=
  Iff.rfl

/-- The finite set of all local absorbers for `v` in `H`. -/
noncomputable def absorbers {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph k V) (v : V) : Finset (Fin (2 * (k - 1)) → V) :=
  (Set.toFinite {T : Fin (2 * (k - 1)) → V | H.IsAbsorber v T}).toFinset

/-- Membership characterization for `absorbers`. -/
@[simp] theorem mem_absorbers_iff {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} {v : V} {T : Fin (2 * (k - 1)) → V} :
    T ∈ H.absorbers v ↔ H.IsAbsorber v T :=
  Set.Finite.mem_toFinset _

/-- Local Absorber Counting Lemma under minimum `(k - 1)`-codegree `(1 / 2 + γ) * |V|`. -/
theorem card_absorbers_ge {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph k V} (hk : 3 ≤ k) {γ : ℝ} (hγ : 0 < γ) (hγ_le : γ ≤ 1 / 2)
    (hdeg : ∀ σ : Finset V, #σ = k - 1 →
      (1 / 2 + γ) * (Fintype.card V : ℝ) ≤ (H.codegree σ : ℝ))
    (hn : (4 * k : ℝ) / γ ≤ (Fintype.card V : ℝ)) (v : V) :
    ((γ / 4) ^ (k - 1) : ℝ) * (Fintype.card V : ℝ) ^ (2 * (k - 1)) ≤
      (#(H.absorbers v) : ℝ) := by
  classical
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  let N : ℝ := (Fintype.card V : ℝ)
  have hn_mul : (4 * (d + 2 : ℕ) : ℝ) ≤ N * γ := by simpa [N] using (div_le_iff₀ hγ).mp hn
  have hn_4k : (4 * (d + 2 : ℕ) : ℝ) ≤ N := by nlinarith
  have hofFn {n} (f : Fin n → V) (a : V) : List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
    rw [List.ofFn_succ']; simp
  have htoF {n} (f : Fin n → V) : (List.ofFn f).toFinset = univ.image f := by
    ext x; simp [List.mem_ofFn]
  have himg {n} (f : Fin n → V) (a : V) : univ.image (Fin.snoc f a) = insert a (univ.image f) := by
    rw [← htoF, hofFn]; simp [htoF]
  have hinj {n} {f : Fin n → V} {a : V} (hf : Function.Injective f) (ha : a ∉ univ.image f) :
      Function.Injective (Fin.snoc f a) := by
    rw [← List.nodup_ofFn, hofFn, List.nodup_append]
    exact ⟨List.nodup_ofFn.mpr hf, List.nodup_singleton a, fun x hx y hy h ↦
      ha (htoF f ▸ List.mem_toFinset.mpr ((List.mem_singleton.mp hy ▸ h) ▸ hx))⟩
  have hwalk {L : List V} (hL : L.length = d + 2) (hE : L.toFinset ∈ H.edges) :
      H.IsTightWalk L := fun i hi ↦ by
    obtain rfl : i = 0 := by omega
    convert hE using 1; ext x
    simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem, Nat.zero_add]
    exact ⟨fun ⟨j, h⟩ ↦ ⟨j.val, by omega, h⟩, fun ⟨r, hr, h⟩ ↦ ⟨⟨r, by omega⟩, h⟩⟩
  have hsnoc {r} {P : (Fin r → V) → Prop} {Q : (Fin (r + 1) → V) → Prop}
      [DecidablePred P] [DecidablePred Q] {x : ℝ}
      (hs : ∀ f, P f → x ≤ (#{a : V | Q (Fin.snoc f a)} : ℝ)) :
      (#{f : Fin r → V | P f} : ℝ) * x ≤ #{g : Fin (r + 1) → V | Q g} := by
    have hnat : #{f : Fin r → V | P f} * ⌈x⌉₊ ≤ #{g : Fin (r + 1) → V | Q g} :=
      calc #{f : Fin r → V | P f} * ⌈x⌉₊ = ∑ _ ∈ univ.filter P, ⌈x⌉₊ := by
            rw [sum_const, smul_eq_mul]
        _ ≤ ∑ f ∈ univ.filter P, #{g ∈ univ.filter Q | (fun i ↦ g i.castSucc) = f} :=
            sum_le_sum fun f hf ↦ (Nat.ceil_le.mpr (hs f (mem_filter.mp hf).2)).trans <|
              card_le_card_of_injOn (fun a ↦ Fin.snoc f a)
                (fun a ha ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
                  ⟨mem_univ _, (mem_filter.mp (mem_coe.mp ha)).2⟩, funext fun _ ↦ by simp⟩))
                fun _ _ _ _ hE ↦ by simpa using congrFun hE (Fin.last r)
        _ ≤ ∑ f : Fin r → V, #{g ∈ univ.filter Q | (fun i ↦ g i.castSucc) = f} :=
            sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        _ = #{g : Fin (r + 1) → V | Q g} := by
            rw [← card_eq_sum_card_fiberwise (f := fun g (i : Fin r) ↦ g i.castSucc)
              (s := univ.filter Q) (t := univ) fun _ _ ↦ mem_univ _]
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg _)).trans
      (by exact_mod_cast hnat)
  let P₁ (r : ℕ) (f : Fin r → V) : Prop := Function.Injective f ∧ v ∉ univ.image f
  let P₂ (r : ℕ) (g : Fin r → V) : Prop :=
    Function.Injective g ∧ v ∉ univ.image g ∧ H.IsTightWalk (List.ofFn g) ∧
      H.IsTightWalk ((List.ofFn g).take (d + 1) ++ [v] ++ (List.ofFn g).drop (d + 1))
  have hc1 : ∀ r ≤ d, (N / 2) ^ r ≤ (#(univ.filter (P₁ r)) : ℝ) := by
    intro r hr
    induction r with
    | zero =>
      have : (1 : ℝ) ≤ (#(univ.filter (P₁ 0)) : ℝ) := by
        exact_mod_cast card_pos.mpr (show (univ.filter (P₁ 0)).Nonempty from
          ⟨Fin.elim0, mem_filter.mpr ⟨mem_univ _, Function.injective_of_subsingleton _, by simp⟩⟩)
      simpa using this
    | succ r ih =>
      rw [pow_succ]
      refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans
        (hsnoc fun f ⟨hi, hv⟩ ↦ ?_)
      have hsub : univ \ insert v (univ.image f) ⊆ univ.filter fun a ↦ P₁ (r + 1) (Fin.snoc f a) :=
        fun a ha ↦ by
          have h := (mem_sdiff.mp ha).2; rw [mem_insert, not_or] at h
          exact mem_filter.mpr ⟨mem_univ _, hinj hi h.2, by
            rw [himg, mem_insert, not_or]; exact ⟨Ne.symm h.1, hv⟩⟩
      have hcard : #(univ \ insert v (univ.image f)) = Fintype.card V - (r + 1) := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, card_insert_of_notMem hv,
          card_image_of_injective _ hi, card_univ, Fintype.card_fin]
      have hle : ((r + 1 : ℕ) : ℝ) ≤ (4 * (d + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : r + 1 ≤ 4 * (d + 2))
      have hle' : r + 1 ≤ Fintype.card V := by
        exact_mod_cast (hle.trans hn_4k : ((r + 1 : ℕ) : ℝ) ≤ Fintype.card V)
      have h1 : N / 2 ≤ ((Fintype.card V - (r + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hle']; have : ((r + 1 : ℕ) : ℝ) ≤ (d + 2 : ℕ) := by
          exact_mod_cast (by omega : r + 1 ≤ d + 2)
        linarith
      exact h1.trans (hcard ▸ Nat.cast_le.mpr (card_le_card hsub))
  have hc_m : (N / 2) ^ (d + 1) ≤ (#(univ.filter (P₂ (d + 1))) : ℝ) := by
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right (hc1 d le_rfl) (by positivity)).trans
      (hsnoc fun f ⟨hi, hv⟩ ↦ ?_)
    let σ := insert v (univ.image f)
    have hσ : #σ = d + 1 := by
      rw [card_insert_of_notMem hv, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    have hcg : N / 2 ≤ (#(H.codegNeighbors σ) : ℝ) := by
      rw [H.card_codegNeighbors_eq_codegree (by omega) hσ]
      have := hdeg σ hσ; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
    refine hcg.trans (Nat.cast_le.mpr <| card_le_card fun a ha ↦ ?_)
    rcases mem_codegNeighbors_iff.mp ha with ⟨haσ, haE⟩
    rw [mem_insert, not_or] at haσ
    refine mem_filter.mpr ⟨mem_univ _, hinj hi haσ.2,
      by rw [himg, mem_insert, not_or]; exact ⟨Ne.symm haσ.1, hv⟩,
      fun _ h ↦ by rw [List.length_ofFn] at h; omega, hwalk (by simp) ?_⟩
    rw [List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp), List.append_nil,
      List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      htoF, himg, union_comm, singleton_union, insert_comm]
    exact haE
  have hc2 : ∀ s ≤ d + 1, (N / 2) ^ (d + 1) * (γ * N) ^ s ≤
      (#(univ.filter (P₂ (d + 1 + s))) : ℝ) := by
    intro s hs
    induction s with
    | zero => simpa using hc_m
    | succ s ih =>
      rw [pow_succ (γ * N), ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right (ih (by omega)) (by positivity)).trans
        (hsnoc fun g ⟨hi, hv, hW1, hW2⟩ ↦ ?_)
      let L₁ := List.ofFn g
      let L₂ := L₁.take (d + 1) ++ [v] ++ L₁.drop (d + 1)
      have hL₁ : L₁.length = d + 1 + s := List.length_ofFn
      have hL₂ : L₂.length = d + 1 + s + 1 := by simp [L₂, hL₁]; omega
      have hnd₁ : L₁.Nodup := List.nodup_ofFn.mpr hi
      have hnd₂ : L₂.Nodup := by
        rw [show L₂ = L₁.take (d + 1) ++ v :: L₁.drop (d + 1) by simp [L₂],
          List.perm_middle.nodup_iff, List.take_append_drop, List.nodup_cons]
        exact ⟨fun h ↦ hv (htoF g ▸ List.mem_toFinset.mpr h), hnd₁⟩
      let σ₁ := (L₁.drop s).toFinset; let σ₂ := (L₂.drop (s + 1)).toFinset
      have hσ₁ : #σ₁ = d + 1 := by
        rw [List.toFinset_card_of_nodup (hnd₁.sublist (List.drop_sublist _ _)),
          List.length_drop, hL₁]; omega
      have hσ₂ : #σ₂ = d + 1 := by
        rw [List.toFinset_card_of_nodup (hnd₂.sublist (List.drop_sublist _ _)),
          List.length_drop, hL₂]; omega
      let F := insert v (univ.image g)
      let I := H.codegNeighbors σ₁ ∩ H.codegNeighbors σ₂
      have hF : (#F : ℝ) ≤ γ * N := by
        have hFc : #F = d + 1 + s + 1 := by
          rw [card_insert_of_notMem hv, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
        have : (#F : ℝ) ≤ (4 * (d + 2 : ℕ) : ℝ) := by
          rw [hFc]; exact_mod_cast (by omega : d + 1 + s + 1 ≤ 4 * (d + 2))
        linarith
      have hi_lb : 2 * γ * N ≤ #I := H.card_inter_codegNeighbors_ge (by omega) hdeg hσ₁ hσ₂
      have hsd : (#I : ℝ) ≤ #(I \ F) + #F := by
        have := card_sdiff_add_card_inter I F
        have := card_le_card (inter_subset_right (s₁ := I) (s₂ := F))
        exact_mod_cast (by omega : #I ≤ #(I \ F) + #F)
      refine (show γ * N ≤ #(I \ F) by linarith).trans
        (Nat.cast_le.mpr <| card_le_card fun a ha ↦ ?_)
      rcases mem_sdiff.mp ha with ⟨h12, haF⟩
      rcases mem_inter.mp h12 with ⟨ha₁, ha₂⟩
      rw [mem_insert, not_or] at haF
      refine mem_filter.mpr ⟨mem_univ _, hinj hi haF.2,
        by rw [himg, mem_insert, not_or]; exact ⟨Ne.symm haF.1, hv⟩, ?_, ?_⟩
      · rw [hofFn]; change H.IsTightWalk (L₁ ++ [a])
        refine hW1.append_of_suffix (hwalk (by simp) ?_) (by simp)
        have hsub : L₁.length - (d + 1) = s := by omega
        simpa [hsub, σ₁, union_comm] using (mem_codegNeighbors_iff.mp ha₁).2
      · rw [hofFn, List.take_append_of_le_length (by simp), List.drop_append_of_le_length (by simp),
          show L₁.take (d + 1) ++ [v] ++ (L₁.drop (d + 1) ++ [a]) = L₂ ++ [a] by
            simp [L₂, List.append_assoc]]
        refine hW2.append_of_suffix (hwalk (by simp) ?_) (by simp)
        have hsub : L₂.length - (d + 1) = s + 1 := by omega
        simpa [hsub, σ₂, L₂, union_comm] using (mem_codegNeighbors_iff.mp ha₂).2
  have hbij : #{T : Fin (d + 1 + (d + 1)) → V | P₂ (d + 1 + (d + 1)) T} = #(H.absorbers v) :=
    (congrArg (fun n ↦ #{T : Fin n → V | P₂ n T}) (by omega : d + 1 + (d + 1) = 2 * (d + 1))).trans
      (congrArg Finset.card (by
        ext T; rw [mem_filter, mem_absorbers_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ _, h⟩⟩))
  rw [← hbij]
  refine le_trans ?_ (hc2 (d + 1) le_rfl)
  rw [show (N / 2) ^ (d + 1) * (γ * N) ^ (d + 1) = (γ / 2) ^ (d + 1) * N ^ (2 * (d + 1)) by
    rw [div_pow, div_pow, mul_pow, two_mul, pow_add]; ring]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)

end LocalAbsorber

end TauCeti.UniformHypergraph
