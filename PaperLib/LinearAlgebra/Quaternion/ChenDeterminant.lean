module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.List

/-!
# Chen's Normal-Form Cycle Determinant over Non-Commutative Rings

Following L. Chen (*Acta Math. Sinica (N.S.)* 7 (1991), 171–180; *Sci. China Ser. A* 34 (1991),
528–540), each permutation $\sigma$ on a finite linearly ordered type $\alpha$ admits a unique
*normal-form* disjoint cycle decomposition (`Equiv.Perm.normalCycles`): each cycle starts at its
maximum element $m$, traverses $(m, \sigma(m), \dots, \sigma^{s-1}(m))$, and cycles are ordered by
strictly decreasing maxima. Chen's determinant (`Matrix.chenDet`) sums the signed ordered cycle
products over $\mathrm{Perm}(\alpha)$, agrees with `Matrix.det` when entries commute, is invariant
under order-isomorphic reindexing, expands along the cycle of the maximum index $m$, is left
$R$-linear in row $m$, and satisfies block reduction along row $m$.

## Main declarations

* `Equiv.Perm.normalCycles`, `Equiv.Perm.mem_normalCycles_head_max`,
  `Equiv.Perm.pairwise_normalCycles_head`, `Equiv.Perm.nodup_flatten_normalCycles`,
  `Equiv.Perm.mem_flatten_normalCycles`, and
  `Equiv.Perm.sign_eq_neg_one_pow_card_sub_normalCycles_length`.
* `Matrix.chenDet`, `Matrix.chenDet_def`, `Matrix.chenDet_eq_sum_sign`,
  `Matrix.chenDet_eq_sum_flatten`, `Matrix.chenDet_submatrix_orderIso`, `Matrix.map_chenDet`,
  `Matrix.chenDet_eq_of_commute`, `Matrix.chenDet_eq_det_of_commRing`,
  `Matrix.chenDet_eq_max_expansion`, `Matrix.chenDet_updateRow_max_add`,
  `Matrix.chenDet_updateRow_max_smul`, `Matrix.chenDet_of_row_max_eq_zero_of_ne`, and
  `Matrix.exists_quat_chenDet_not_mul_and_transpose`.
-/

public section

open scoped Matrix Quaternion

namespace Equiv.Perm

section NormalCycles
private noncomputable def orbitCycle {α : Type*} (σ : Equiv.Perm α) (m : α) : List α :=
  List.ofFn fun k : Fin (Function.minimalPeriod σ m) ↦ (σ^[k.1]) m

private lemma minimalPeriod_perm_pos {α : Type*} [Finite α] (σ : Equiv.Perm α) (m : α) :
    0 < Function.minimalPeriod σ m := by
  refine Function.minimalPeriod_pos_of_mem_periodicPts ?_
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ ↦ (σ^[n]) m
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  refine ⟨j - i, Nat.sub_pos_of_lt hlt, σ.injective.iterate i ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le, heq]

private lemma head_orbitCycle {α : Type*} [Finite α] (σ : Equiv.Perm α) (m : α) :
    (orbitCycle σ m).head? = some m := by
  rcases Nat.exists_eq_succ_of_ne_zero (minimalPeriod_perm_pos σ m).ne' with ⟨k, hk⟩
  simp [orbitCycle, hk]

private lemma mem_orbitCycle_self {α : Type*} [Finite α] (σ : Equiv.Perm α) (m : α) :
    m ∈ orbitCycle σ m := List.mem_of_head? (head_orbitCycle σ m)

private lemma nodup_orbitCycle {α : Type*} (σ : Equiv.Perm α) (m : α) :
    (orbitCycle σ m).Nodup := by
  rw [orbitCycle, List.nodup_ofFn]; intro ⟨i, hi⟩ ⟨j, hj⟩ hij; by_contra hne
  have hne' : i ≠ j := fun h ↦ hne (Fin.ext h)
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm (Ne.symm hne) (Ne.symm hne')
      (lt_of_le_of_ne (not_lt.mp hlt) hne'.symm)
  have hper : Function.IsPeriodicPt σ (j - i) m := σ.injective.iterate i (by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]; exact hij.symm)
  exact absurd (hper.minimalPeriod_le (Nat.sub_pos_of_lt hlt)) (by omega)

private lemma iterate_mod_minimalPeriod {α : Type*} (σ : Equiv.Perm α) (m : α) (n : ℕ) :
    (σ^[n % Function.minimalPeriod σ m]) m = (σ^[n]) m := by
  conv_rhs => rw [← Nat.div_add_mod n (Function.minimalPeriod σ m), add_comm,
    Function.iterate_add_apply]
  rw [((Function.isPeriodicPt_minimalPeriod σ m).mul_const (n / Function.minimalPeriod σ m))]

private lemma mem_orbitCycle_iff {α : Type*} [Finite α] (σ : Equiv.Perm α) (m x : α) :
    x ∈ orbitCycle σ m ↔ ∃ n : ℕ, (σ^[n]) m = x := by
  simp only [orbitCycle, List.mem_ofFn]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, hk⟩, fun ⟨n, hn⟩ ↦
    ⟨⟨n % Function.minimalPeriod σ m, Nat.mod_lt _ (minimalPeriod_perm_pos σ m)⟩,
      (iterate_mod_minimalPeriod σ m n).trans hn⟩⟩

private lemma orbitCycle_subset_of_mapsTo {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {S : Finset α} (hS : ∀ x ∈ S, σ x ∈ S) {m : α} (hm : m ∈ S) :
    (orbitCycle σ m).toFinset ⊆ S := by
  suffices ∀ n : ℕ, (σ^[n]) m ∈ S by
    intro x hx; rcases (mem_orbitCycle_iff σ m x).mp (List.mem_toFinset.mp hx) with ⟨n, rfl⟩
    exact this n
  intro n; induction n with
  | zero => exact hm
  | succ n ih => rw [Function.iterate_succ_apply' σ]; exact hS _ ih

private lemma sdiff_orbitCycle_mapsTo {α : Type*} [Finite α] [DecidableEq α]
    {σ : Equiv.Perm α} {S : Finset α} (hS : ∀ x ∈ S, σ x ∈ S) (m : α) :
    ∀ x ∈ S \ (orbitCycle σ m).toFinset, σ x ∈ S \ (orbitCycle σ m).toFinset := by
  intro x hx; rw [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
  refine ⟨hS x hx.1, fun hmem ↦ hx.2 ?_⟩; rcases (mem_orbitCycle_iff σ m _).mp hmem with ⟨n, hn⟩
  have hs := minimalPeriod_perm_pos σ m
  refine (mem_orbitCycle_iff σ m x).mpr ⟨n + (Function.minimalPeriod σ m - 1), σ.injective ?_⟩
  rw [← Function.iterate_succ_apply' σ, ← hn,
    show (n + (Function.minimalPeriod σ m - 1)).succ = n + Function.minimalPeriod σ m by omega,
    Function.iterate_add_apply, (Function.isPeriodicPt_minimalPeriod σ m).eq]

private lemma formPerm_orbitCycle_apply_of_mem {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (m x : α) (hx : x ∈ orbitCycle σ m) :
    (orbitCycle σ m).formPerm x = σ x := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  rw [List.formPerm_apply_getElem _ (nodup_orbitCycle σ m) i hi]
  simp only [orbitCycle, List.length_ofFn, List.getElem_ofFn]
  rw [iterate_mod_minimalPeriod σ m (i + 1), Function.iterate_succ_apply' σ]

private noncomputable def normalCyclesAux {α : Type*} [Finite α] [LinearOrder α]
    (σ : Equiv.Perm α) (S : Finset α) : List (List α) :=
  if hS : S.Nonempty then
    let c := orbitCycle σ (S.max' hS)
    c :: normalCyclesAux σ (S \ c.toFinset)
  else []
termination_by S.card
decreasing_by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩)
  have hm : S.max' hS ∈ S \ (orbitCycle σ (S.max' hS)).toFinset := heq.symm ▸ S.max'_mem hS
  exact (Finset.mem_sdiff.mp hm).2 (List.mem_toFinset.mpr (mem_orbitCycle_self σ _))

private lemma normalCyclesAux_empty {α : Type*} [Finite α] [LinearOrder α] (σ : Equiv.Perm α) :
    normalCyclesAux σ ∅ = [] := by rw [normalCyclesAux]; simp

private lemma normalCyclesAux_nonempty {α : Type*} [Finite α] [LinearOrder α]
    (σ : Equiv.Perm α) {S : Finset α} (hS : S.Nonempty) :
    normalCyclesAux σ S = orbitCycle σ (S.max' hS) ::
      normalCyclesAux σ (S \ (orbitCycle σ (S.max' hS)).toFinset) := by
  rw [normalCyclesAux]; simp [hS]

/-- Normal-form disjoint cycle decomposition of `σ` ordered by decreasing cycle maxima. -/
noncomputable def normalCycles {α : Type*} [Fintype α] [LinearOrder α] (σ : Equiv.Perm α) :
    List (List α) := normalCyclesAux σ Finset.univ

/-- Defining formula for `Equiv.Perm.normalCycles` on an empty carrier. -/
theorem normalCycles_eq_nil_of_isEmpty {α : Type*} [Fintype α] [LinearOrder α] [IsEmpty α]
    (σ : Equiv.Perm α) : σ.normalCycles = [] := by
  simp [normalCycles, Finset.univ_eq_empty, normalCyclesAux_empty]

private lemma normalCyclesAux_props {α : Type*} [Finite α] [LinearOrder α] (σ : Equiv.Perm α) :
    ∀ (S : Finset α), (∀ x ∈ S, σ x ∈ S) →
      (∀ c ∈ normalCyclesAux σ S, c ≠ [] ∧ c.Nodup ∧
        ∃ m ∈ S, c = orbitCycle σ m ∧ c.head? = some m ∧ ∀ x ∈ c, x ≤ m) ∧
      ((normalCyclesAux σ S).filterMap List.head?).Pairwise (· > ·) ∧
      (normalCyclesAux σ S).flatten.Nodup ∧
      (∀ x, x ∈ (normalCyclesAux σ S).flatten ↔ x ∈ S) ∧
      (∀ x, ((normalCyclesAux σ S).map List.formPerm).prod x = if x ∈ S then σ x else x) := by
  intro S; induction S using normalCyclesAux.induct σ with
  | case1 S hS c ih =>
    intro hS_inv; dsimp only [c] at ih
    have hm : S.max' hS ∈ S := S.max'_mem hS
    have hc_sub : (orbitCycle σ (S.max' hS)).toFinset ⊆ S := orbitCycle_subset_of_mapsTo hS_inv hm
    have hS'_inv := sdiff_orbitCycle_mapsTo hS_inv (S.max' hS)
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih hS'_inv
    rw [normalCyclesAux_nonempty σ hS]
    have hc_head := head_orbitCycle σ (S.max' hS)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d hd; rcases List.mem_cons.mp hd with rfl | hd'
      · exact ⟨fun hnil ↦ by simp [hnil] at hc_head, nodup_orbitCycle σ _, S.max' hS, hm, rfl,
          hc_head, fun x hx ↦ S.le_max' x (hc_sub (List.mem_toFinset.mpr hx))⟩
      · obtain ⟨hne, hnd, m', hm', rfl, hhd, hmx⟩ := h1 d hd'
        exact ⟨hne, hnd, m', Finset.sdiff_subset hm', rfl, hhd, hmx⟩
    · rw [List.filterMap_cons_some hc_head, List.pairwise_cons]; refine ⟨fun y hy ↦ ?_, h2⟩
      obtain ⟨d, hd, hdy⟩ := List.mem_filterMap.mp hy
      obtain ⟨_, _, m', hm', _, hm'_head, _⟩ := h1 d hd
      rw [hm'_head, Option.some.injEq] at hdy; subst hdy
      refine lt_of_le_of_ne (S.le_max' m' (Finset.sdiff_subset hm')) fun heq ↦ ?_
      exact (Finset.mem_sdiff.mp (heq ▸ hm')).2 (List.mem_toFinset.mpr (mem_orbitCycle_self σ _))
    · rw [List.flatten_cons, List.nodup_append]
      refine ⟨nodup_orbitCycle σ _, h3, fun x hxc y hyf hxy ↦ ?_⟩; subst hxy
      exact (Finset.mem_sdiff.mp ((h4 x).mp hyf)).2 (List.mem_toFinset.mpr hxc)
    · intro x; rw [List.flatten_cons, List.mem_append, h4, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨fun h ↦ h.elim (fun hx ↦ hc_sub (List.mem_toFinset.mpr hx)) And.left,
        fun hxS ↦ if hxc : x ∈ orbitCycle σ (S.max' hS) then Or.inl hxc else Or.inr ⟨hxS, hxc⟩⟩
    · intro x; rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, h5]
      by_cases hxS' : x ∈ S \ (orbitCycle σ (S.max' hS)).toFinset
      · simp only [hxS', Finset.sdiff_subset hxS', ↓reduceIte]
        exact List.formPerm_apply_of_notMem
          (List.mem_toFinset.not.mp (Finset.mem_sdiff.mp (hS'_inv x hxS')).2)
      · by_cases hxc : x ∈ orbitCycle σ (S.max' hS)
        · simp only [hxS', hc_sub (List.mem_toFinset.mpr hxc), ↓reduceIte]
          exact formPerm_orbitCycle_apply_of_mem σ (S.max' hS) x hxc
        · have hx_not_S : x ∉ S := fun hxS ↦
            hxS' (Finset.mem_sdiff.mpr ⟨hxS, List.mem_toFinset.not.mpr hxc⟩)
          simp only [hxS', hx_not_S, ↓reduceIte]; exact List.formPerm_apply_of_notMem hxc
  | case2 S hS =>
    intro _; rw [Finset.not_nonempty_iff_eq_empty.mp hS, normalCyclesAux_empty]; simp

/-- Every cycle in `σ.normalCycles` is nonempty, duplicate-free, and starts at its maximum. -/
theorem mem_normalCycles_head_max {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) {c : List α} (hc : c ∈ σ.normalCycles) :
    c ≠ [] ∧ c.Nodup ∧ ∃ m : α,
      c = List.ofFn (fun k : Fin (Function.minimalPeriod σ m) ↦ (σ^[k.1]) m) ∧
      c.head? = some m ∧ ∀ x ∈ c, x ≤ m := by
  obtain ⟨hne, hnd, m, _, rfl, hhead, hmax⟩ :=
    (normalCyclesAux_props σ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).1 c hc
  exact ⟨hne, hnd, m, rfl, hhead, hmax⟩

/-- The cycle maxima (heads) of `σ.normalCycles` are strictly decreasing. -/
theorem pairwise_normalCycles_head {α : Type*} [Fintype α] [LinearOrder α] (σ : Equiv.Perm α) :
    (σ.normalCycles.filterMap List.head?).Pairwise (· > ·) :=
  (normalCyclesAux_props σ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).2.1

/-- Flattening `σ.normalCycles` produces a duplicate-free list. -/
theorem nodup_flatten_normalCycles {α : Type*} [Fintype α] [LinearOrder α] (σ : Equiv.Perm α) :
    σ.normalCycles.flatten.Nodup :=
  (normalCyclesAux_props σ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).2.2.1

/-- Every element of `α` appears in `σ.normalCycles.flatten`. -/
theorem mem_flatten_normalCycles {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) (x : α) : x ∈ σ.normalCycles.flatten :=
  ((normalCyclesAux_props σ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).2.2.2.1 x).mpr
    (Finset.mem_univ x)

/-- Multiplying the cycle permutations of `σ.normalCycles` recovers `σ`. -/
theorem prod_map_formPerm_normalCycles {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) : (σ.normalCycles.map List.formPerm).prod = σ := by
  ext x; simpa [normalCycles] using
    (normalCyclesAux_props σ Finset.univ (fun _ _ ↦ Finset.mem_univ _)).2.2.2.2 x

private lemma sign_formPerm_of_nodup {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {c : List α}, c ≠ [] → c.Nodup →
      (Equiv.Perm.sign c.formPerm : ℤ) = (-1 : ℤ) ^ (c.length - 1)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp
  | x :: y :: l, _, hnd => by
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
    rw [List.formPerm_cons_cons, map_mul, Units.val_mul, Equiv.Perm.sign_swap hxy,
      sign_formPerm_of_nodup (List.cons_ne_nil y l) hnd.of_cons]; simp [pow_succ']

private lemma sign_prod_formPerm {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {L : List (List α)}, (∀ c ∈ L, c ≠ [] ∧ c.Nodup) → L.length ≤ (L.map List.length).sum ∧
        (Equiv.Perm.sign (L.map List.formPerm).prod : ℤ) =
          (-1 : ℤ) ^ ((L.map List.length).sum - L.length)
  | [], _ => ⟨le_rfl, by simp⟩
  | c :: cs, hL => by
    obtain ⟨hc1, hc2⟩ := hL c List.mem_cons_self
    obtain ⟨hlen, hsign⟩ := sign_prod_formPerm fun d hd ↦ hL d (List.mem_cons_of_mem _ hd)
    have hcl : 1 ≤ c.length := List.length_pos_iff_ne_nil.mpr hc1
    simp only [List.map_cons, List.prod_cons, List.length_cons, List.sum_cons, map_mul,
      Units.val_mul, sign_formPerm_of_nodup hc1 hc2, hsign, ← pow_add]
    exact ⟨by omega, congrArg ((-1 : ℤ) ^ ·) (by omega)⟩

private lemma perm_flatten_normalCycles_univ {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) : σ.normalCycles.flatten.Perm Finset.univ.toList := by
  rw [List.perm_ext_iff_of_nodup (nodup_flatten_normalCycles σ) (Finset.nodup_toList _)]
  exact fun x ↦ ⟨fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ x),
    fun _ ↦ mem_flatten_normalCycles σ x⟩

private lemma sum_length_normalCycles {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) : (σ.normalCycles.map List.length).sum = Fintype.card α := by
  rw [← List.length_flatten, (perm_flatten_normalCycles_univ σ).length_eq, Finset.length_toList,
    Finset.card_univ]

/-- The length of `σ.normalCycles` never exceeds `Fintype.card α`. -/
theorem normalCycles_length_le_card {α : Type*} [Fintype α] [LinearOrder α] (σ : Equiv.Perm α) :
    σ.normalCycles.length ≤ Fintype.card α := by
  have h := (sign_prod_formPerm fun c hc ↦
    ⟨(mem_normalCycles_head_max σ hc).1, (mem_normalCycles_head_max σ hc).2.1⟩).1
  rwa [sum_length_normalCycles σ] at h

/-- The sign of `σ` equals `(-1) ^ (Fintype.card α - σ.normalCycles.length)`. -/
theorem sign_eq_neg_one_pow_card_sub_normalCycles_length {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) :
    (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (Fintype.card α - σ.normalCycles.length) := by
  have h := (sign_prod_formPerm fun c hc ↦
    ⟨(mem_normalCycles_head_max σ hc).1, (mem_normalCycles_head_max σ hc).2.1⟩).2
  rwa [prod_map_formPerm_normalCycles σ, sum_length_normalCycles σ] at h

private lemma orbitCycle_map_injective {α β : Type*} [Finite α] [Finite β] (g : β ↪ α)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (hστ : ∀ y : β, σ (g y) = g (τ y)) (y : β) :
    orbitCycle σ (g y) = (orbitCycle τ y).map g := by
  have hiter (n : ℕ) : (σ^[n]) (g y) = g ((τ^[n]) y) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hστ]
  have hper : Function.minimalPeriod σ (g y) = Function.minimalPeriod τ y := le_antisymm
    (Function.IsPeriodicPt.minimalPeriod_le (minimalPeriod_perm_pos τ y) (by
      change (σ^[Function.minimalPeriod τ y]) (g y) = g y
      rw [hiter, (Function.isPeriodicPt_minimalPeriod τ y).eq]))
    (Function.IsPeriodicPt.minimalPeriod_le (minimalPeriod_perm_pos σ (g y)) (by
      change (τ^[Function.minimalPeriod σ (g y)]) y = y
      exact g.injective ((hiter _).symm.trans (Function.isPeriodicPt_minimalPeriod σ (g y)).eq)))
  simp [orbitCycle, List.map_ofFn, Function.comp_def, hiter, hper]

private lemma normalCyclesAux_map_strictMono {α β : Type*} [Finite α] [LinearOrder α]
    [Finite β] [LinearOrder β] (g : β ↪ α) (hg : StrictMono g)
    (σ : Equiv.Perm α) (τ : Equiv.Perm β) (hστ : ∀ y : β, σ (g y) = g (τ y)) (T : Finset β) :
    normalCyclesAux σ (T.map g) = (normalCyclesAux τ T).map (List.map g) := by
  induction T using normalCyclesAux.induct τ with
  | case1 T hT _ ih =>
    have hTm : (T.map g).Nonempty := hT.map; let y₀ := T.max' hT
    have hmax : (T.map g).max' hTm = g y₀ := le_antisymm
      (Finset.max'_le _ _ _ fun a ha ↦ by
        rcases Finset.mem_map.mp ha with ⟨y, hy, rfl⟩; exact hg.monotone (T.le_max' y hy))
      ((T.map g).le_max' (g y₀) (Finset.mem_map_of_mem g (T.max'_mem hT)))
    have hsdiff : T.map g \ ((orbitCycle τ y₀).map g).toFinset =
        (T \ (orbitCycle τ y₀).toFinset).map g := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_map, List.mem_toFinset, List.mem_map]
      exact ⟨fun ⟨⟨y, hy, ha⟩, hn⟩ ↦ ⟨y, ⟨hy, fun hm ↦ hn ⟨y, hm, ha⟩⟩, ha⟩,
        fun ⟨y, ⟨hy, hn⟩, ha⟩ ↦ ⟨⟨y, hy, ha⟩,
          fun ⟨y', hy', h'⟩ ↦ hn (g.injective (h'.trans ha.symm) ▸ hy')⟩⟩
    rw [normalCyclesAux_nonempty σ hTm, normalCyclesAux_nonempty τ hT, List.map_cons, hmax,
      orbitCycle_map_injective g σ τ hστ y₀, hsdiff, ih]
  | case2 T hT => rw [Finset.not_nonempty_iff_eq_empty.mp hT]; simp [normalCyclesAux_empty]

end NormalCycles
end Equiv.Perm

namespace Matrix

/-- Chen's normal-form cycle determinant of `A : Matrix α α R`. -/
noncomputable def chenDet {α : Type*} [Fintype α] [LinearOrder α] {R : Type*} [Ring R]
    (A : Matrix α α R) : R :=
  ∑ σ : Equiv.Perm α, ((-1 : ℤ) ^ (Fintype.card α - σ.normalCycles.length)) •
    (σ.normalCycles.map fun c ↦ (c.map fun x ↦ A x (σ x)).prod).prod

theorem chenDet_def {α : Type*} [Fintype α] [LinearOrder α] {R : Type*} [Ring R]
    (A : Matrix α α R) : A.chenDet = ∑ σ : Equiv.Perm α,
      ((-1 : ℤ) ^ (Fintype.card α - σ.normalCycles.length)) •
        (σ.normalCycles.map fun c ↦ (c.map fun x ↦ A x (σ x)).prod).prod := by rfl

/-- Chen's determinant written with the standard permutation sign `Equiv.Perm.sign σ`. -/
theorem chenDet_eq_sum_sign {α : Type*} [Fintype α] [LinearOrder α] {R : Type*} [Ring R]
    (A : Matrix α α R) : A.chenDet = ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) •
      (σ.normalCycles.map fun c ↦ (c.map fun x ↦ A x (σ x)).prod).prod := by
  simp_rw [chenDet_def, Equiv.Perm.sign_eq_neg_one_pow_card_sub_normalCycles_length]

/-- Associativity collapses the cycle products in `Matrix.chenDet` along `normalCycles.flatten`. -/
theorem chenDet_eq_sum_flatten {α : Type*} [Fintype α] [LinearOrder α] {R : Type*} [Ring R]
    (A : Matrix α α R) : A.chenDet = ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) •
      (σ.normalCycles.flatten.map fun x ↦ A x (σ x)).prod := by
  rw [chenDet_eq_sum_sign]; refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  induction σ.normalCycles with
  | nil => simp
  | cons c cs ih => simp [ih]

/-- Chen's determinant on an empty index type equals `1`. -/
theorem chenDet_isEmpty {α : Type*} [Fintype α] [LinearOrder α] [IsEmpty α]
    {R : Type*} [Ring R] (A : Matrix α α R) : A.chenDet = 1 := by
  rw [chenDet_def, Finset.univ_unique, Finset.sum_singleton,
    Equiv.Perm.normalCycles_eq_nil_of_isEmpty]; simp [Fintype.card_eq_zero]

@[simp] theorem chenDet_fin_zero {R : Type*} [Ring R] (A : Matrix (Fin 0) (Fin 0) R) :
    A.chenDet = 1 := chenDet_isEmpty A

/-- Chen's determinant on a one-element index type equals the unique entry. -/
theorem chenDet_unique {α : Type*} [Fintype α] [LinearOrder α] [Unique α]
    {R : Type*} [Ring R] (A : Matrix α α R) : A.chenDet = A default default := by
  rw [chenDet_def, Finset.univ_unique, Finset.sum_singleton]
  have horb : Equiv.Perm.orbitCycle (1 : Equiv.Perm α) default = [default] := by
    simp [Equiv.Perm.orbitCycle]
  have hnc : (1 : Equiv.Perm α).normalCycles = [[default]] := by
    rw [Equiv.Perm.normalCycles, Finset.univ_unique,
      Equiv.Perm.normalCyclesAux_nonempty _ (by simp)]
    simp [horb, Equiv.Perm.normalCyclesAux_empty]
  simp [hnc, Fintype.card_unique]

@[simp] theorem chenDet_fin_one {R : Type*} [Ring R] (A : Matrix (Fin 1) (Fin 1) R) :
    A.chenDet = A 0 0 := chenDet_unique A

/-- Order-isomorphic simultaneous reindexing preserves `Matrix.chenDet`. -/
theorem chenDet_submatrix_orderIso {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β] {R : Type*} [Ring R] (e : β ≃o α) (A : Matrix α α R) :
    (A.submatrix e e).chenDet = A.chenDet := by
  rw [chenDet_def, chenDet_def, ← (Equiv.permCongr e.toEquiv).sum_comp]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have huniv : (Finset.univ : Finset β).map e.toEquiv.toEmbedding = Finset.univ := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      iff_true]; exact ⟨e.symm x, e.apply_symm_apply x⟩
  have hnc : (Equiv.permCongr e.toEquiv τ).normalCycles = τ.normalCycles.map (List.map e) := by
    simpa [Equiv.Perm.normalCycles, huniv] using
      Equiv.Perm.normalCyclesAux_map_strictMono e.toEquiv.toEmbedding e.strictMono
        (Equiv.permCongr e.toEquiv τ) τ (fun y ↦ by simp) Finset.univ
  rw [hnc, List.length_map, Fintype.card_congr e.toEquiv]
  exact congrArg _ (by simp [List.map_map, Function.comp_def])

/-- Any ring homomorphism commutes with `Matrix.chenDet`. -/
theorem map_chenDet {α : Type*} [Fintype α] [LinearOrder α] {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (A : Matrix α α R) : (A.map f).chenDet = f A.chenDet := by
  rw [chenDet_def, chenDet_def, map_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_zsmul, map_list_prod]
  exact congrArg _ (by simp [List.map_map, Function.comp_def, map_list_prod])

/-- Pairwise commuting entries collapse `Matrix.chenDet` to products along any listing `L`. -/
theorem chenDet_eq_of_commute {α : Type*} [Fintype α] [LinearOrder α] {R : Type*} [Ring R]
    (A : Matrix α α R) (hcomm : ∀ i j k l, Commute (A i j) (A k l))
    {L : List α} (hL : L.Perm Finset.univ.toList) :
    A.chenDet = ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℤ) • (L.map fun i ↦ A i (σ i)).prod := by
  rw [chenDet_eq_sum_flatten]; refine Finset.sum_congr rfl fun σ _ ↦ congrArg _ ?_
  exact (((Equiv.Perm.perm_flatten_normalCycles_univ σ).trans hL.symm).map _).prod_eq'
    (List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ hcomm _ _ _ _))

/-- Over a commutative ring, `Matrix.chenDet` coincides with `Matrix.det`. -/
@[simp] theorem chenDet_eq_det_of_commRing {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    {S : Type*} [CommRing S] (A : Matrix α α S) : A.chenDet = A.det := by
  obtain rfl := Subsingleton.elim ‹DecidableEq α› LinearOrder.toDecidableEq
  rw [chenDet_eq_of_commute A (fun _ _ _ _ ↦ Commute.all _ _) (List.Perm.refl _),
    Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm α)) _ _ fun σ ↦ ?_
  rw [Finset.prod_map_toList, Equiv.inv_apply, Equiv.Perm.sign_inv, zsmul_eq_mul]
  exact congrArg _ (Fintype.prod_equiv σ _ _ fun i ↦ by simp)

/-- Applying a ring homomorphism into a commutative ring turns `Matrix.chenDet` into `det`. -/
theorem chenDet_map_commRing {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    {R S : Type*} [Ring R] [CommRing S] (f : R →+* S) (A : Matrix α α R) :
    f A.chenDet = (A.map f).det := by rw [← map_chenDet, chenDet_eq_det_of_commRing]

private noncomputable def maxTailProd {α : Type*} [Fintype α] [LinearOrder α] {R : Type*} [Ring R]
    (A : Matrix α α R) (m : α) (σ : Equiv.Perm α) : R :=
  ((Equiv.Perm.orbitCycle σ m).tail.map fun x ↦ A x (σ x)).prod *
    (σ.normalCycles.tail.map fun c ↦ (c.map fun x ↦ A x (σ x)).prod).prod

private lemma normalCycles_eq_cons_of_max {α : Type*} [Fintype α] [LinearOrder α]
    {m : α} (hm : ∀ x : α, x ≤ m) (σ : Equiv.Perm α) :
    σ.normalCycles = Equiv.Perm.orbitCycle σ m ::
      Equiv.Perm.normalCyclesAux σ (Finset.univ \ (Equiv.Perm.orbitCycle σ m).toFinset) := by
  have hα : (Finset.univ : Finset α).Nonempty := ⟨m, Finset.mem_univ m⟩
  have hmax : Finset.univ.max' hα = m :=
    le_antisymm (Finset.max'_le _ _ _ fun x _ ↦ hm x) (Finset.le_max' _ m (Finset.mem_univ m))
  rw [Equiv.Perm.normalCycles, Equiv.Perm.normalCyclesAux_nonempty σ hα, hmax]

private lemma orbitCycle_eq_cons_tail {α : Type*} [Finite α] (σ : Equiv.Perm α) (m : α) :
    Equiv.Perm.orbitCycle σ m = m :: (Equiv.Perm.orbitCycle σ m).tail := by
  have hhead := Equiv.Perm.head_orbitCycle σ m
  rcases horb : Equiv.Perm.orbitCycle σ m with _ | ⟨x, xs⟩
  · simp [horb] at hhead
  · rw [horb, List.head?_cons, Option.some.injEq] at hhead; simp [hhead]

private lemma prod_normalCycles_eq_mul_maxTailProd {α : Type*} [Fintype α] [LinearOrder α]
    {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m) (A : Matrix α α R) (σ : Equiv.Perm α) :
    (σ.normalCycles.map fun c ↦ (c.map fun x ↦ A x (σ x)).prod).prod =
      A m (σ m) * maxTailProd A m σ := by
  have hcons : σ.normalCycles = Equiv.Perm.orbitCycle σ m :: σ.normalCycles.tail := by
    rw [normalCycles_eq_cons_of_max hm σ]; rfl
  conv_lhs => rw [hcons, orbitCycle_eq_cons_tail σ m]
  simp [maxTailProd, mul_assoc]

private lemma maxTailProd_updateRow {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m) (A : Matrix α α R) (u : α → R)
    (σ : Equiv.Perm α) : maxTailProd (A.updateRow m u) m σ = maxTailProd A m σ := by
  have hnd := Equiv.Perm.nodup_flatten_normalCycles σ
  have hcons : σ.normalCycles = Equiv.Perm.orbitCycle σ m :: σ.normalCycles.tail := by
    rw [normalCycles_eq_cons_of_max hm σ]; rfl
  conv at hnd =>
    arg 1; rw [hcons, List.flatten_cons, orbitCycle_eq_cons_tail σ m, List.cons_append]
  rw [List.nodup_cons, List.mem_append] at hnd
  obtain ⟨hnot, _⟩ := hnd; push Not at hnot; dsimp [maxTailProd]; congr 1
  · exact congrArg List.prod (List.map_congr_left fun i hi ↦
      congrFun (Matrix.updateRow_ne (fun h : i = m ↦ hnot.1 (h ▸ hi))) (σ i))
  · refine congrArg List.prod (List.map_congr_left fun c hc ↦ congrArg List.prod ?_)
    exact List.map_congr_left fun i hi ↦ congrFun
      (Matrix.updateRow_ne (fun h : i = m ↦ hnot.2 (List.mem_flatten.mpr ⟨c, hc, h ▸ hi⟩))) (σ i)

/-- `Matrix.chenDet` is additive in the row indexed by the maximum element `m` of `α`. -/
theorem chenDet_updateRow_max_add {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m) (A : Matrix α α R) (u v : α → R) :
    (A.updateRow m (u + v)).chenDet = (A.updateRow m u).chenDet + (A.updateRow m v).chenDet := by
  simp_rw [chenDet_def, prod_normalCycles_eq_mul_maxTailProd hm, maxTailProd_updateRow hm,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.updateRow_self, Matrix.updateRow_self, Matrix.updateRow_self, Pi.add_apply, add_mul,
    zsmul_add]

/-- `Matrix.chenDet` is left `R`-homogeneous in the row indexed by the maximum element `m`. -/
theorem chenDet_updateRow_max_smul {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m) (A : Matrix α α R) (r : R) (u : α → R) :
    (A.updateRow m (r • u)).chenDet = r * (A.updateRow m u).chenDet := by
  simp_rw [chenDet_def, prod_normalCycles_eq_mul_maxTailProd hm, maxTailProd_updateRow hm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.updateRow_self, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, mul_assoc,
    ← mul_smul_comm]

/-- `Matrix.chenDet` vanishes when the row indexed by the maximum element `m` is zero. -/
theorem chenDet_of_row_max_zero {α : Type*} [Fintype α] [LinearOrder α]
    {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m) (A : Matrix α α R) (h0 : A m = 0) :
    A.chenDet = 0 := by
  simp_rw [chenDet_def, prod_normalCycles_eq_mul_maxTailProd hm]
  exact Finset.sum_eq_zero fun σ _ ↦ by simp [congrFun h0 (σ m)]

private lemma map_formPerm_cons_eq_zipWith {α R : Type*} [DecidableEq α]
    (A : Matrix α α R) (m : α) (l : List α) (hnd : (m :: l).Nodup) :
    ((m :: l).map fun x ↦ A x ((m :: l).formPerm x)) =
      List.zipWith (fun i j ↦ A i j) (m :: l) (l ++ [m]) := by
  refine List.ext_getElem (by simp) fun j hj1 hj2 ↦ ?_
  simp only [List.length_map, List.length_cons] at hj1
  simp only [List.getElem_map, List.getElem_zipWith]
  rw [List.formPerm_apply_getElem (m :: l) hnd j hj1]
  by_cases hj : j < l.length
  · simp [Nat.mod_eq_of_lt (Nat.succ_lt_succ hj), List.getElem_append_left hj]
  · obtain rfl : j = l.length := by omega
    simp

private abbrev maxCycleTuple (α : Type*) [Fintype α] (m : α) :=
  Σ (k : Fin (Fintype.card α)),
    Σ (f : {f : Fin k.1 → {x : α // x ≠ m} // Function.Injective f}),
      Equiv.Perm {x : α // x ≠ m ∧ ∀ i : Fin k.1, x ≠ (f.1 i).1}

private def maxCycleList {α : Type*} {m : α} {n : ℕ}
    (f : {f : Fin n → {x : α // x ≠ m} // Function.Injective f}) : List α :=
  m :: List.ofFn fun i ↦ (f.1 i).1

private lemma nodup_maxCycleList {α : Type*} {m : α} {n : ℕ}
    (f : {f : Fin n → {x : α // x ≠ m} // Function.Injective f}) : (maxCycleList f).Nodup :=
  List.nodup_cons.mpr ⟨fun hm_in ↦ by
      rcases List.mem_ofFn.mp hm_in with ⟨i, hi⟩; exact (f.1 i).2 hi,
    List.nodup_ofFn.mpr (Subtype.val_injective.comp f.2)⟩

private lemma not_mem_maxCycleList_iff {α : Type*} {m : α} {n : ℕ}
    (f : {f : Fin n → {x : α // x ≠ m} // Function.Injective f}) (x : α) :
    x ∉ maxCycleList f ↔ x ≠ m ∧ ∀ i : Fin n, x ≠ (f.1 i).1 := by simp [maxCycleList, eq_comm]

private def maxCyclePerm {α : Type*} [Fintype α] [DecidableEq α] {m : α}
    (w : maxCycleTuple α m) : Equiv.Perm α :=
  (maxCycleList w.2.1).formPerm * Equiv.Perm.ofSubtype w.2.2

private lemma maxCyclePerm_apply_mem {α : Type*} [Fintype α] [DecidableEq α] {m : α}
    (w : maxCycleTuple α m) {x : α} (hx : x ∈ maxCycleList w.2.1) :
    maxCyclePerm w x = (maxCycleList w.2.1).formPerm x :=
  have hnp : ¬ (x ≠ m ∧ ∀ i : Fin w.1.1, x ≠ (w.2.1.1 i).1) :=
    fun hp ↦ (not_mem_maxCycleList_iff w.2.1 x).mpr hp hx
  by simp [maxCyclePerm, Equiv.Perm.ofSubtype_apply_of_not_mem w.2.2 hnp]

private lemma maxCyclePerm_apply_compl {α : Type*} [Fintype α] [DecidableEq α] {m : α}
    (w : maxCycleTuple α m) (y : {x : α // x ≠ m ∧ ∀ i : Fin w.1.1, x ≠ (w.2.1.1 i).1}) :
    maxCyclePerm w y.1 = (w.2.2 y).1 := by
  have hnot := (not_mem_maxCycleList_iff w.2.1 (w.2.2 y).1).mpr (w.2.2 y).2
  simp [maxCyclePerm, Equiv.Perm.ofSubtype_apply_of_mem w.2.2 y.2,
    List.formPerm_apply_of_notMem hnot]

private lemma maxCyclePerm_orbit {α : Type*} [Fintype α] [DecidableEq α] {m : α}
    (w : maxCycleTuple α m) :
    Function.minimalPeriod (maxCyclePerm w) m = w.1.1 + 1 ∧
      Equiv.Perm.orbitCycle (maxCyclePerm w) m = maxCycleList w.2.1 := by
  have hiter (j : ℕ) (hj : j < (maxCycleList w.2.1).length) :
      ((maxCyclePerm w)^[j]) m = (maxCycleList w.2.1)[j] := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj0 : j < (maxCycleList w.2.1).length := Nat.lt_of_succ_lt hj
      rw [Function.iterate_succ_apply', ih hj0, maxCyclePerm_apply_mem w (List.getElem_mem hj0),
        List.formPerm_apply_getElem _ (nodup_maxCycleList w.2.1) j hj0]; simp [Nat.mod_eq_of_lt hj]
  have hlen : (maxCycleList w.2.1).length = w.1.1 + 1 := by simp [maxCycleList]
  have hper : Function.minimalPeriod (maxCyclePerm w) m = w.1.1 + 1 := by
    have hk0 : w.1.1 < (maxCycleList w.2.1).length := by omega
    have hisPer : Function.IsPeriodicPt (maxCyclePerm w) (w.1.1 + 1) m := by
      change ((maxCyclePerm w)^[w.1.1 + 1]) m = m
      rw [Function.iterate_succ_apply', hiter w.1.1 hk0,
        maxCyclePerm_apply_mem w (List.getElem_mem hk0),
        List.formPerm_apply_getElem _ (nodup_maxCycleList w.2.1) w.1.1 hk0]; simp [maxCycleList]
    apply le_antisymm (hisPer.minimalPeriod_le (Nat.succ_pos _)); by_contra! hlt
    have hs_pos := Equiv.Perm.minimalPeriod_perm_pos (maxCyclePerm w) m
    have hs_lt : Function.minimalPeriod (maxCyclePerm w) m < (maxCycleList w.2.1).length := by omega
    have heq : (maxCycleList w.2.1)[Function.minimalPeriod (maxCyclePerm w) m] =
        (maxCycleList w.2.1)[0] := by
      rw [← hiter _ hs_lt, (Function.isPeriodicPt_minimalPeriod _ m).eq]; rfl
    exact hs_pos.ne' (((nodup_maxCycleList w.2.1).getElem_inj_iff).mp heq)
  exact ⟨hper, List.ext_getElem (by simp [Equiv.Perm.orbitCycle, hper, hlen])
    fun j _ hj2 ↦ by simp only [Equiv.Perm.orbitCycle, List.getElem_ofFn]; exact hiter j hj2⟩

private lemma bijective_maxCyclePerm {α : Type*} [Fintype α] [DecidableEq α] (m : α) :
    Function.Bijective (maxCyclePerm (α := α) (m := m)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k₁, f₁, τ₁⟩ ⟨k₂, f₂, τ₂⟩ hσ
    have hk : k₁ = k₂ := by
      have h1 := (maxCyclePerm_orbit ⟨k₁, f₁, τ₁⟩).1; have h2 := (maxCyclePerm_orbit ⟨k₂, f₂, τ₂⟩).1
      rw [hσ] at h1; dsimp at h1 h2; exact Fin.ext (by omega)
    subst hk
    have hf : f₁ = f₂ := by
      have hc := (maxCyclePerm_orbit ⟨k₁, f₁, τ₁⟩).2
      rw [hσ, (maxCyclePerm_orbit ⟨k₁, f₂, τ₂⟩).2] at hc
      simp only [maxCycleList, List.cons.injEq, true_and] at hc
      ext i : 3; simpa using congrArg (fun l : List α ↦ l[i.1]?) hc.symm
    subst hf; suffices τ₁ = τ₂ by rw [this]
    ext y : 2; have hy := maxCyclePerm_apply_compl ⟨k₁, f₁, τ₁⟩ y
    rw [hσ, maxCyclePerm_apply_compl] at hy; exact hy.symm
  · intro σ
    have hs_pos := Equiv.Perm.minimalPeriod_perm_pos σ m
    have hs_le : Function.minimalPeriod σ m ≤ Fintype.card α := by
      simpa [Equiv.Perm.orbitCycle] using (Equiv.Perm.nodup_orbitCycle σ m).length_le_card
    let k : Fin (Fintype.card α) := ⟨Function.minimalPeriod σ m - 1, by omega⟩
    have hk_succ : k.1 + 1 = Function.minimalPeriod σ m := by dsimp [k]; omega
    have hnd_fn := List.nodup_ofFn.mp (Equiv.Perm.nodup_orbitCycle σ m)
    have hne_m : ∀ i : Fin k.1, (σ^[i.1 + 1]) m ≠ m := fun i heq ↦
      Nat.succ_ne_zero i.1 (Fin.ext_iff.mp (@hnd_fn ⟨i.1 + 1, by omega⟩ ⟨0, hs_pos⟩ heq))
    let f : {f : Fin k.1 → {x : α // x ≠ m} // Function.Injective f} :=
      ⟨fun i ↦ ⟨(σ^[i.1 + 1]) m, hne_m i⟩, fun i₁ i₂ heq ↦ Fin.ext (Nat.succ.inj (Fin.ext_iff.mp
        (@hnd_fn ⟨i₁.1 + 1, by omega⟩ ⟨i₂.1 + 1, by omega⟩ (congrArg Subtype.val heq))))⟩
    have hcyc_orb : maxCycleList f = Equiv.Perm.orbitCycle σ m :=
      List.ext_getElem (by simp [maxCycleList, Equiv.Perm.orbitCycle, hk_succ]) fun j _ _ ↦
        by cases j <;> simp [maxCycleList, f, Equiv.Perm.orbitCycle]
    have hinv : ∀ x : α, (σ x ≠ m ∧ ∀ i : Fin k.1, σ x ≠ (f.1 i).1) ↔
        (x ≠ m ∧ ∀ i : Fin k.1, x ≠ (f.1 i).1) := fun x ↦ by
      rw [← not_mem_maxCycleList_iff, ← not_mem_maxCycleList_iff, hcyc_orb]
      refine ⟨fun hnot hx ↦ hnot ?_, fun hnot hσx ↦ hnot ?_⟩
      · rcases (Equiv.Perm.mem_orbitCycle_iff σ m x).mp hx with ⟨n, rfl⟩
        exact (Equiv.Perm.mem_orbitCycle_iff σ m _).mpr ⟨n + 1, Function.iterate_succ_apply' σ n m⟩
      · have hsdiff := Equiv.Perm.sdiff_orbitCycle_mapsTo (S := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _) m x
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, List.mem_toFinset.not.mpr hnot⟩)
        exact False.elim ((Finset.mem_sdiff.mp hsdiff).2 (List.mem_toFinset.mpr hσx))
    refine ⟨⟨k, f, σ.subtypePerm hinv⟩, Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ maxCycleList f
    · rw [maxCyclePerm_apply_mem _ hx, hcyc_orb]
      exact Equiv.Perm.formPerm_orbitCycle_apply_of_mem σ m x (hcyc_orb ▸ hx)
    · exact maxCyclePerm_apply_compl ⟨k, f, σ.subtypePerm hinv⟩
        ⟨x, (not_mem_maxCycleList_iff f x).mp hx⟩

/-- Explicit expansion of `Matrix.chenDet` along the normal cycle starting at the maximum `m`. -/
theorem chenDet_eq_max_expansion {α : Type*} [Fintype α] [LinearOrder α] [DecidableEq α]
    {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m) (A : Matrix α α R) :
    A.chenDet = ∑ k : Fin (Fintype.card α),
      ∑ f : {f : Fin k.1 → {x : α // x ≠ m} // Function.Injective f},
        ((-1 : ℤ) ^ k.1) • ((List.zipWith (fun i j ↦ A i j) (m :: List.ofFn fun i ↦ (f.1 i).1)
          ((List.ofFn fun i ↦ (f.1 i).1) ++ [m])).prod *
            (A.submatrix (Subtype.val : {x : α // x ≠ m ∧ ∀ i, x ≠ (f.1 i).1} → α)
              Subtype.val).chenDet) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq α› LinearOrder.toDecidableEq
  rw [chenDet_def, ← Fintype.sum_bijective (maxCyclePerm (α := α) (m := m))
    (bijective_maxCyclePerm m)
    (fun w ↦ ((-1 : ℤ) ^ (Fintype.card α - (maxCyclePerm w).normalCycles.length)) •
      ((maxCyclePerm w).normalCycles.map fun c ↦ (c.map fun x ↦ A x (maxCyclePerm w x)).prod).prod)
    _ (fun _ ↦ rfl), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [chenDet_def, Subsingleton.elim
    (@LinearOrder.toDecidableEq {x : α // x ≠ m ∧ ∀ i : Fin k.1, x ≠ (f.1 i).1} _)
    Subtype.instDecidableEq, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  let w : maxCycleTuple α m := ⟨k, f, τ⟩
  let g : {x : α // x ≠ m ∧ ∀ i : Fin k.1, x ≠ (f.1 i).1} ↪ α := Function.Embedding.subtype _
  have hsdiff_map : Finset.univ \ (maxCycleList f).toFinset = Finset.univ.map g := by
    ext x; simp [g, not_mem_maxCycleList_iff]
  have hnc : (maxCyclePerm w).normalCycles =
      maxCycleList f :: τ.normalCycles.map (List.map Subtype.val) := by
    rw [normalCycles_eq_cons_of_max hm, (maxCyclePerm_orbit w).2, hsdiff_map]
    exact congrArg _ (Equiv.Perm.normalCyclesAux_map_strictMono g (fun _ _ h ↦ h)
      (maxCyclePerm w) τ (maxCyclePerm_apply_compl w) Finset.univ)
  have hcard : Fintype.card α =
      (k.1 + 1) + Fintype.card {x : α // x ≠ m ∧ ∀ i : Fin k.1, x ≠ (f.1 i).1} := by
    have hdisj : Disjoint (maxCycleList f).toFinset (Finset.univ.map g) :=
      hsdiff_map ▸ disjoint_sdiff_self_right
    have hunion : (maxCycleList f).toFinset ∪ Finset.univ.map g = Finset.univ :=
      hsdiff_map ▸ Finset.union_sdiff_of_subset (Finset.subset_univ _)
    conv_lhs =>
      rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj,
        List.toFinset_card_of_nodup (nodup_maxCycleList f), Finset.card_map, Finset.card_univ]
    simp [maxCycleList]
  have hlen_le := Equiv.Perm.normalCycles_length_le_card τ
  have hexp : Fintype.card α - (maxCyclePerm w).normalCycles.length =
      k.1 + (Fintype.card {x : α // x ≠ m ∧ ∀ i : Fin k.1, x ≠ (f.1 i).1} -
        τ.normalCycles.length) := by rw [hnc, List.length_cons, List.length_map]; omega
  have hhead_prod : ((maxCycleList f).map fun x ↦ A x (maxCyclePerm w x)).prod =
      (List.zipWith (fun i j ↦ A i j) (m :: List.ofFn fun i ↦ (f.1 i).1)
        ((List.ofFn fun i ↦ (f.1 i).1) ++ [m])).prod := by
    have hm1 : ((maxCycleList f).map fun x ↦ A x (maxCyclePerm w x)) =
        (maxCycleList f).map fun x ↦ A x ((maxCycleList f).formPerm x) :=
      List.map_congr_left fun x hx ↦ by rw [maxCyclePerm_apply_mem w hx]
    rw [hm1, maxCycleList, map_formPerm_cons_eq_zipWith A m _ (nodup_maxCycleList f)]
  have htail_prod : ((τ.normalCycles.map (List.map Subtype.val)).map
      fun c ↦ (c.map fun x ↦ A x (maxCyclePerm w x)).prod).prod =
      (τ.normalCycles.map fun c ↦
        (c.map fun y ↦ (A.submatrix Subtype.val Subtype.val) y (τ y)).prod).prod := by
    simp only [List.map_map, Function.comp_def, Matrix.submatrix_apply]
    refine congrArg List.prod (List.map_congr_left fun c _ ↦ congrArg List.prod ?_)
    exact List.map_congr_left fun y _ ↦ by rw [maxCyclePerm_apply_compl w]
  change ((-1 : ℤ) ^ (Fintype.card α - (maxCyclePerm w).normalCycles.length)) •
    ((maxCyclePerm w).normalCycles.map fun c ↦ (c.map fun x ↦ A x (maxCyclePerm w x)).prod).prod = _
  rw [hexp, pow_add, hnc, List.map_cons, List.prod_cons, hhead_prod, htail_prod,
    mul_zsmul, ← mul_smul_comm]

/-- Block reduction of `Matrix.chenDet` when all off-diagonal entries of row `m` vanish. -/
theorem chenDet_of_row_max_eq_zero_of_ne {α : Type*} [Fintype α] [LinearOrder α]
    [DecidableEq α] {R : Type*} [Ring R] {m : α} (hm : ∀ x : α, x ≤ m)
    (A : Matrix α α R) (h0 : ∀ j ≠ m, A m j = 0) : A.chenDet =
      A m m * (A.submatrix (Subtype.val : {x : α // x ≠ m} → α) Subtype.val).chenDet := by
  obtain rfl := Subsingleton.elim ‹DecidableEq α› LinearOrder.toDecidableEq
  rw [chenDet_eq_max_expansion hm A]
  let k0 : Fin (Fintype.card α) := ⟨0, Fintype.card_pos_iff.mpr ⟨m⟩⟩
  rw [Finset.sum_eq_single k0]
  · let f0 : {f : Fin 0 → {x : α // x ≠ m} // Function.Injective f} :=
      ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
    rw [Finset.sum_eq_single f0 (fun g _ hg ↦ absurd (Subtype.ext (funext fun i ↦ Fin.elim0 i)) hg)
      (by simp)]
    let e : {x : α // x ≠ m} ≃o {x : α // x ≠ m ∧ ∀ i : Fin 0, x ≠ (f0.1 i).1} :=
      { toFun := fun x ↦ ⟨x.1, x.2, fun i ↦ Fin.elim0 i⟩, invFun := fun x ↦ ⟨x.1, x.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    have hsub := chenDet_submatrix_orderIso e
      (A.submatrix (Subtype.val : {x : α // x ≠ m ∧ ∀ i : Fin 0, x ≠ (f0.1 i).1} → α) Subtype.val)
    simp only [k0, List.ofFn_zero, List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left,
      List.prod_cons, List.prod_nil, mul_one, pow_zero, one_smul]
    exact congrArg (A m m * ·) hsub.symm
  · rintro ⟨_ | d, hk⟩ _ hk0
    · exact absurd rfl hk0
    · exact Finset.sum_eq_zero fun f _ ↦ by simp [List.ofFn_succ, h0 _ (f.1 0).2]
  · simp

/-- `Matrix.chenDet` on `Fin (n + 1)` is additive in the last row `Fin.last n`. -/
theorem chenDet_updateRow_last_add {n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (u v : Fin (n + 1) → R) :
    (A.updateRow (Fin.last n) (u + v)).chenDet =
      (A.updateRow (Fin.last n) u).chenDet + (A.updateRow (Fin.last n) v).chenDet :=
  chenDet_updateRow_max_add Fin.le_last A u v

/-- `Matrix.chenDet` on `Fin (n + 1)` is left `R`-homogeneous in the last row `Fin.last n`. -/
theorem chenDet_updateRow_last_smul {n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (r : R) (u : Fin (n + 1) → R) :
    (A.updateRow (Fin.last n) (r • u)).chenDet = r * (A.updateRow (Fin.last n) u).chenDet :=
  chenDet_updateRow_max_smul Fin.le_last A r u

/-- `Matrix.chenDet` on `Fin (n + 1)` vanishes when the last row is zero. -/
theorem chenDet_of_row_last_zero {n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (h0 : A (Fin.last n) = 0) : A.chenDet = 0 :=
  chenDet_of_row_max_zero Fin.le_last A h0

/-- Block reduction of `Matrix.chenDet` on `Fin (n + 1)` along the last row `Fin.last n`. -/
theorem chenDet_of_row_last_eq_zero_of_ne {n : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h0 : ∀ j : Fin n, A (Fin.last n) j.castSucc = 0) :
    A.chenDet = A (Fin.last n) (Fin.last n) * (A.submatrix Fin.castSucc Fin.castSucc).chenDet := by
  have h0' : ∀ j : Fin (n + 1), j ≠ Fin.last n → A (Fin.last n) j = 0 := fun j hj ↦ by
    rw [← Fin.castSucc_castPred j hj]; exact h0 _
  let e : Fin n ≃o {x : Fin (n + 1) // x ≠ Fin.last n} :=
    { toFun := fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩, invFun := fun x ↦ x.1.castPred x.2
      left_inv := fun _ ↦ Fin.castPred_castSucc
      right_inv := fun x ↦ Subtype.ext (Fin.castSucc_castPred x.1 x.2)
      map_rel_iff' := Fin.castSucc_le_castSucc_iff }
  rw [chenDet_of_row_max_eq_zero_of_ne Fin.le_last A h0', ← chenDet_submatrix_orderIso e]; rfl

/-- Explicit formula for `Matrix.chenDet` on `2 × 2` matrices (`1 > 0` in `Fin 2`). -/
theorem chenDet_fin_two {R : Type*} [Ring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.chenDet = A 1 1 * A 0 0 - A 1 0 * A 0 1 := by
  rw [chenDet_def, ← Equiv.Perm.decomposeFin.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton]
  have hnc1 : (1 : Equiv.Perm (Fin 2)).normalCycles = [[1], [0]] := by
    have hs1 : (Finset.univ : Finset (Fin 2)) \ ([1] : List (Fin 2)).toFinset = {0} := by decide
    rw [normalCycles_eq_cons_of_max (m := (1 : Fin 2)) Fin.le_last,
      show Equiv.Perm.orbitCycle (1 : Equiv.Perm (Fin 2)) 1 = [1] by simp [Equiv.Perm.orbitCycle],
      hs1, Equiv.Perm.normalCyclesAux_nonempty _ (by simp)]
    simp [Equiv.Perm.orbitCycle, Equiv.Perm.normalCyclesAux_empty]
  have hpers : Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 1 = 2 := by
    have hp2 : Function.IsPeriodicPt (Equiv.swap (0 : Fin 2) 1) 2 1 := by decide
    have hle := hp2.minimalPeriod_le (by decide)
    have hpos := Equiv.Perm.minimalPeriod_perm_pos (Equiv.swap (0 : Fin 2) 1) 1
    have hne1 : Function.minimalPeriod (Equiv.swap (0 : Fin 2) 1) 1 ≠ 1 := fun h ↦
      absurd (h ▸ Function.isPeriodicPt_minimalPeriod (Equiv.swap (0 : Fin 2) 1) 1) (by decide)
    omega
  have hncs : (Equiv.swap (0 : Fin 2) 1).normalCycles = [[1, 0]] := by
    have hss : (Finset.univ : Finset (Fin 2)) \ ([1, 0] : List (Fin 2)).toFinset = ∅ := by decide
    rw [normalCycles_eq_cons_of_max (m := (1 : Fin 2)) Fin.le_last, show Equiv.Perm.orbitCycle
      (Equiv.swap (0 : Fin 2) 1) 1 = [1, 0] by simp [Equiv.Perm.orbitCycle, hpers, List.ofFn_succ],
      hss, Equiv.Perm.normalCyclesAux_empty]
  rw [Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1, Equiv.Perm.decomposeFin_symm_of_one,
    Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self,
    show Equiv.refl (Fin (1 + 1)) = (1 : Equiv.Perm (Fin 2)) from rfl, hnc1, hncs]
  simp [sub_eq_add_neg]

/-- Over `ℍ[ℝ]`, `Matrix.chenDet` is neither multiplicative nor transpose-invariant on `Fin 2`. -/
theorem exists_quat_chenDet_not_mul_and_transpose :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ], (A * B).chenDet ≠ A.chenDet * B.chenDet) ∧
      (∃ A : Matrix (Fin 2) (Fin 2) ℍ[ℝ], Aᵀ.chenDet ≠ A.chenDet) := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  refine ⟨⟨Matrix.diagonal ![qi, 1], Matrix.diagonal ![1, qj], fun h ↦ ?_⟩,
    ⟨Matrix.of ![![0, qj], ![qi, 0]], fun h ↦ ?_⟩⟩
  · rw [Matrix.diagonal_mul_diagonal, chenDet_fin_two, chenDet_fin_two, chenDet_fin_two] at h
    have hk := congrArg QuaternionAlgebra.imK h; norm_num [qi, qj, Matrix.diagonal] at hk
  · rw [chenDet_fin_two, chenDet_fin_two] at h
    have hk := congrArg QuaternionAlgebra.imK h; norm_num [qi, qj] at hk

end Matrix
