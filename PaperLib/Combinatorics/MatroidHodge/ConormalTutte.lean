module

public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension

import Mathlib.Tactic.Ring

/-!
# Tutte Polynomial `T_N(X, 0)` Coefficient Identities

Establishes the univariate specialization coefficients `Matroid.tutteXCoeff N k = [X^k] T_N(X, 0)`
used in the inductive evaluation of conormal mixed intersection numbers:

- deletion–contraction, loop vanishing, coloop shift, and isomorphism invariance;
- vanishing for `k > N.rank`, zero-coefficient vanishing on nonempty matroids, top-coefficient
  unity on loopless matroids, and all-`1` coefficients on dual-rank-`1` matroids;
- series-class factorization
  `T_{N ＼ {e}}(X, 0) = X^{|N✶.closure {e}| - 1} · T_{N ＼ N✶.closure {e}}(X, 0)`
  and parallel-class contraction vanishing.

## Main declarations
- `Matroid.tutteXCoeff`, `Matroid.tutteXCoeff_eq_zero_of_rank_lt`,
  `Matroid.tutteXCoeff_zero_of_nonempty`, `Matroid.tutteXCoeff_rank_eq_one`,
  `Matroid.tutteXCoeff_of_dual_rank_one`, `Matroid.tutteXCoeff_delete_closure_dual`,
  `Matroid.tutteXCoeff_delete_closure_dual_eq_zero`,
  `Matroid.tutteXCoeff_contractElem_eq_zero_of_closure_ne_singleton`.
-/

@[expose] public section

namespace Matroid

variable {β : Type*}

/-- Coefficient of `X^k` in the univariate specialization `T_N(X, 0)` of the Tutte polynomial. -/
noncomputable def tutteXCoeff (N : Matroid β) (k : ℕ) : ℤ :=
  (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] N.tuttePoly).coeff k

lemma tutteXCoeff_def (N : Matroid β) (k : ℕ) :
    tutteXCoeff N k =
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] N.tuttePoly).coeff k := rfl

@[simp] lemma tutteXCoeff_emptyOn (k : ℕ) :
    tutteXCoeff (emptyOn β) k = if k = 0 then 1 else 0 := by
  rw [tutteXCoeff_def, emptyOn_tuttePoly, map_one, Polynomial.coeff_one]

lemma tutteXCoeff_iso {γ : Type*} {N₁ : Matroid β} {N₂ : Matroid γ} (f : N₁.Iso N₂) (k : ℕ) :
    tutteXCoeff N₁ k = tutteXCoeff N₂ k := by
  rw [tutteXCoeff_def, tutteXCoeff_def, f.tuttePoly_eq]

lemma tutteXCoeff_eq_zero_of_isLoop {N : Matroid β} [N.Finite] {e : β} (he : N.IsLoop e) (k : ℕ) :
    tutteXCoeff N k = 0 := by
  rw [tutteXCoeff_def, he.tuttePoly_eq, map_mul, MvPolynomial.aeval_X]
  simp

lemma tutteXCoeff_zero_of_isColoop {N : Matroid β} [N.Finite] {e : β} (he : N.IsColoop e) :
    tutteXCoeff N 0 = 0 := by
  rw [tutteXCoeff_def, he.tuttePoly_eq_deleteElem, map_mul, MvPolynomial.aeval_X]
  simp

lemma tutteXCoeff_succ_of_isColoop {N : Matroid β} [N.Finite] {e : β} (he : N.IsColoop e)
    (k : ℕ) :
    tutteXCoeff N (k + 1) = tutteXCoeff (N ＼ {e}) k := by
  rw [tutteXCoeff_def, tutteXCoeff_def, he.tuttePoly_eq_deleteElem, map_mul, MvPolynomial.aeval_X]
  simp

lemma tutteXCoeff_eq_add_of_not_isLoop_of_not_isColoop {N : Matroid β} [N.Finite] {e : β}
    (he : e ∈ N.E) (hl : ¬ N.IsLoop e) (hc : ¬ N.IsColoop e) (k : ℕ) :
    tutteXCoeff N k = tutteXCoeff (N ＼ {e}) k + tutteXCoeff (N ／ {e}) k := by
  rw [tutteXCoeff_def, tuttePoly_eq_add_of_not_isLoop_of_not_isColoop he hl hc, map_add,
    Polynomial.coeff_add]
  rfl

/-- For any finite nonempty matroid `N`, `[X^0] T_N(X, 0) = T_N(0, 0) = 0`. -/
lemma tutteXCoeff_zero_of_nonempty (N : Matroid β) [N.Finite] [N.Nonempty] :
    tutteXCoeff N 0 = 0 := by
  have heval : ∀ p : MvPolynomial (Fin 2) ℤ,
      (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] p).eval 0 =
        MvPolynomial.eval ![0, 0] p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp [hp]
  rw [tutteXCoeff_def, Polynomial.coeff_zero_eq_eval_zero, heval,
    eval_zero_zero_tuttePoly_of_nonempty]

private lemma ncard_deleteElem_lt {N : Matroid β} [N.Finite] {e : β} (he : e ∈ N.E) :
    (N ＼ {e}).E.ncard < N.E.ncard := by
  rw [delete_ground]
  exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr he) N.ground_finite

private lemma ncard_contractElem_lt {N : Matroid β} [N.Finite] {e : β} (he : e ∈ N.E) :
    (N ／ {e}).E.ncard < N.E.ncard := by
  rw [contract_ground]
  exact Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.mpr he) N.ground_finite

private lemma delete_loopless {N : Matroid β} [N.Loopless] (D : Set β) :
    (N ＼ D).Loopless := by
  rw [loopless_iff_forall_not_isLoop]
  intro x _ hx
  exact N.not_isLoop x ((delete_isLoop_iff.mp hx).1)

/-- For any finite matroid `N`, `[X^k] T_N(X, 0) = 0` whenever `N.rank < k`. -/
theorem tutteXCoeff_eq_zero_of_rank_lt {N : Matroid β} [N.Finite] {k : ℕ} (hk : N.rank < k) :
    tutteXCoeff N k = 0 := by
  suffices h : ∀ (n : ℕ) (M : Matroid β) [M.Finite], M.E.ncard = n →
      ∀ (k : ℕ), M.rank < k → tutteXCoeff M k = 0 from h N.E.ncard N rfl k hk
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ hcard k hk
    by_cases hE : M.E = ∅
    · have hM : M = emptyOn β := ground_eq_empty_iff.mp hE
      subst hM
      rw [tutteXCoeff_emptyOn]
      have hr : (emptyOn β).rank = 0 := by rw [← rk_ground, emptyOn_ground, rk_empty]
      have hk0 : k ≠ 0 := by omega
      simp [hk0]
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hE
      by_cases hl : M.IsLoop e
      · exact tutteXCoeff_eq_zero_of_isLoop hl k
      · by_cases hc : M.IsColoop e
        · cases k with
          | zero => exact tutteXCoeff_zero_of_isColoop hc
          | succ k' =>
            rw [tutteXCoeff_succ_of_isColoop hc]
            have hr := hc.deleteElem_rank_add_one_eq
            exact ih (M ＼ {e}).E.ncard (hcard ▸ ncard_deleteElem_lt he) (M ＼ {e}) rfl k'
              (by omega)
        · rw [tutteXCoeff_eq_add_of_not_isLoop_of_not_isColoop he hl hc]
          have hnl : M.IsNonloop e := (M.isNonloop_iff e).mpr ⟨hl, he⟩
          have hr_del : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hc
          have hr_con : (M ／ {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
          rw [ih (M ＼ {e}).E.ncard (hcard ▸ ncard_deleteElem_lt he) (M ＼ {e}) rfl k (by omega),
            ih (M ／ {e}).E.ncard (hcard ▸ ncard_contractElem_lt he) (M ／ {e}) rfl k (by omega),
            add_zero]

/-- For any finite loopless matroid `N`, `[X^{N.rank}] T_N(X, 0) = 1`. -/
theorem tutteXCoeff_rank_eq_one (N : Matroid β) [N.Finite] [N.Loopless] :
    tutteXCoeff N N.rank = 1 := by
  suffices h : ∀ (n : ℕ) (M : Matroid β) [M.Finite] [M.Loopless], M.E.ncard = n →
      tutteXCoeff M M.rank = 1 from h N.E.ncard N rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ hcard
    by_cases hE : M.E = ∅
    · have hM : M = emptyOn β := ground_eq_empty_iff.mp hE
      subst hM
      have hr : (emptyOn β).rank = 0 := by rw [← rk_ground, emptyOn_ground, rk_empty]
      simp [tutteXCoeff_emptyOn, hr]
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hE
      have hl : ¬ M.IsLoop e := M.not_isLoop e
      have hnl : M.IsNonloop e := (M.isNonloop_iff e).mpr ⟨hl, he⟩
      let _ : (M ＼ {e}).Loopless := delete_loopless {e}
      by_cases hc : M.IsColoop e
      · have hr := hc.deleteElem_rank_add_one_eq
        rw [← hr, tutteXCoeff_succ_of_isColoop hc]
        exact ih (M ＼ {e}).E.ncard (hcard ▸ ncard_deleteElem_lt he) (M ＼ {e}) rfl
      · rw [tutteXCoeff_eq_add_of_not_isLoop_of_not_isColoop he hl hc]
        have hr_del : (M ＼ {e}).rank = M.rank := deleteElem_rank_eq_of_not_isColoop hc
        have hr_con : (M ／ {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
        rw [← hr_del, ih (M ＼ {e}).E.ncard (hcard ▸ ncard_deleteElem_lt he) (M ＼ {e}) rfl,
          hr_del, tutteXCoeff_eq_zero_of_rank_lt (by omega), add_zero]

/-- For a finite nonempty loopless coloopless matroid `N` with `N✶.rank = 1`,
`[X^k] T_N(X, 0) = 1` for every `1 ≤ k ≤ N.rank`. -/
theorem tutteXCoeff_of_dual_rank_one (N : Matroid β) [N.Finite] [N.Nonempty] [N.Loopless]
    [N✶.Loopless] (hrd : N✶.rank = 1) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ N.rank) :
    tutteXCoeff N k = 1 := by
  suffices h : ∀ (n : ℕ) (M : Matroid β) [M.Finite] [M.Nonempty] [M.Loopless] [M✶.Loopless],
      M.E.ncard = n → M✶.rank = 1 → ∀ (k : ℕ), 1 ≤ k → k ≤ M.rank → tutteXCoeff M k = 1 from
    h N.E.ncard N rfl hrd k hk1 hk2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M _ _ _ _ hcard hM_dual k hk1 hk2
    by_cases hk_top : k = M.rank
    · rw [hk_top]; exact tutteXCoeff_rank_eq_one M
    · have hk_lt : k < M.rank := lt_of_le_of_ne hk2 hk_top
      obtain ⟨e, he⟩ := M.ground_nonempty
      have hl : ¬ M.IsLoop e := M.not_isLoop e
      have hnl : M.IsNonloop e := (M.isNonloop_iff e).mpr ⟨hl, he⟩
      have hc : ¬ M.IsColoop e := fun hcol ↦ M✶.not_isLoop e hcol.dual_isLoop
      have hnl_d : M✶.IsNonloop e :=
        (M✶.isNonloop_iff e).mpr ⟨M✶.not_isLoop e, by simpa using he⟩
      rw [tutteXCoeff_eq_add_of_not_isLoop_of_not_isColoop he hl hc]
      -- `M ＼ {e}` is free (dual rank `0`), so `T_{M ＼ {e}}(X, 0) = X^{M.rank}`, vanishing at `k`.
      have hdel_dual_rk : (M ＼ {e})✶.rank = 0 := by
        rw [dual_delete]
        have := hnl_d.contractElem_rank_add_one_eq
        omega
      have hdel_free : M ＼ {e} = freeOn (M.E \ {e}) := by
        refine ext_indep (by rw [delete_ground, freeOn_ground]) fun I hI ↦ ?_
        rw [freeOn_indep_iff]
        refine ⟨fun _ ↦ hI, fun hIs ↦ ?_⟩
        rw [delete_ground] at hI
        have hI_fin : I.Finite := M.ground_finite.subset (hI.trans Set.sdiff_subset)
        have hcor : (M ＼ {e})✶.corank ((M ＼ {e}).E \ I) = 0 := by
          rw [corank_def, hdel_dual_rk]; omega
        have hnull : (M ＼ {e}).nullity I = 0 := by
          have h := (M ＼ {e}).dual_corank_eq_nullity_compl
            (X := (M ＼ {e}).E \ I) Set.sdiff_subset
          rw [Set.sdiff_sdiff_cancel_left (by rwa [delete_ground])] at h
          omega
        exact ((M ＼ {e}).nullity_eq_zero_iff_indep (by rwa [delete_ground]) hI_fin).mp hnull
      have hdel_zero : tutteXCoeff (M ＼ {e}) k = 0 := by
        have hdel_ncard : (M.E \ {e}).ncard = M.rank := by
          have h1 := M.rank_add_dual_rank
          have h2 : (M.E \ {e}).ncard + 1 = M.E.ncard := by
            rw [← Set.ncard_insert_of_notMem (a := e) (s := M.E \ {e}) (by simp)
              M.ground_finite.sdiff, Set.insert_sdiff_singleton, Set.insert_eq_of_mem he]
          omega
        rw [tutteXCoeff_def, hdel_free, tuttePoly_freeOn M.ground_finite.sdiff, map_pow,
          MvPolynomial.aeval_X, Matrix.cons_val_zero, hdel_ncard, Polynomial.coeff_X_pow]
        simp [hk_lt.ne]
      -- `M ／ {e}` is loopless, coloopless, nonempty, with dual rank `1`.
      have hcon_rk : (M ／ {e}).rank + 1 = M.rank := hnl.contractElem_rank_add_one_eq
      have hcon_dual_rk : (M ／ {e})✶.rank = 1 := by
        rw [dual_contract]
        have hnc_d : ¬ M✶.IsColoop e := fun hcol ↦ by
          have : M.IsLoop e := by simpa using hcol.dual_isLoop
          exact hl this
        rw [deleteElem_rank_eq_of_not_isColoop hnc_d, hM_dual]
      have hcon_dual_ll : (M ／ {e})✶.Loopless := by
        rw [dual_contract]; exact delete_loopless {e}
      have hcon_ne : (M ／ {e}).Nonempty := by
        refine ⟨?_⟩
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hr0 : (M ／ {e}).rank = 0 := by
          rw [ground_eq_empty_iff.mp hemp, ← rk_ground, emptyOn_ground, rk_empty]
        omega
      have hcon_ll : (M ／ {e}).Loopless := by
        rw [loopless_iff_forall_not_isLoop]
        intro x _ hx
        rw [contract_isLoop_iff_mem_closure] at hx
        have hxE : x ∈ M.E := M.closure_subset_ground _ hx.1
        have hxe : x ≠ e := hx.2
        have hrk_e : M.rk {e} = 1 := by rw [hnl.indep.rk_eq_ncard, Set.ncard_singleton]
        have hrk_pair : M.rk ({e, x} : Set β) = 1 := by
          have hsub : ({e, x} : Set β) ⊆ M.closure {e} := by
            intro z hz
            rcases Set.mem_insert_iff.mp hz with hze | hzx
            · rw [hze]; exact M.mem_closure_self e he
            · rw [Set.mem_singleton_iff.mp hzx]; exact hx.1
          have hle : M.rk ({e, x} : Set β) ≤ 1 := by
            calc M.rk ({e, x} : Set β) ≤ M.rk (M.closure {e}) := M.rk_mono hsub
              _ = M.rk {e} := M.rk_closure_eq {e}
              _ = 1 := hrk_e
          have hge : 1 ≤ M.rk ({e, x} : Set β) := by
            calc 1 = M.rk {e} := hrk_e.symm
              _ ≤ M.rk ({e, x} : Set β) := M.rk_mono (by simp)
          omega
        have hpair_sub : ({e, x} : Set β) ⊆ M.E := Set.pair_subset he hxE
        have hpair_ncard : ({e, x} : Set β).ncard = 2 := Set.ncard_pair hxe.symm
        have hnull_pair : M.nullity ({e, x} : Set β) = 1 := by
          rw [nullity_def, Set.inter_eq_self_of_subset_left hpair_sub, hpair_ncard, hrk_pair]
        have hcor_compl : M✶.corank (M.E \ {e, x}) = 1 := by
          have h := M.dual_corank_eq_nullity_compl (X := M.E \ {e, x}) Set.sdiff_subset
          rw [Set.sdiff_sdiff_cancel_left hpair_sub] at h
          omega
        have hrk_compl : M✶.rk (M.E \ {e, x}) = 0 := by
          have := M✶.rk_add_corank (M.E \ {e, x})
          omega
        have hcompl_empty : M.E \ {e, x} = ∅ := by
          by_contra hne
          obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
          have hynl : M✶.IsNonloop y := (M✶.isNonloop_iff y).mpr ⟨M✶.not_isLoop y, hy.1⟩
          have hrk_y : M✶.rk {y} = 1 := by rw [hynl.indep.rk_eq_ncard, Set.ncard_singleton]
          have h1 : 1 ≤ M✶.rk (M.E \ {e, x}) := by
            calc 1 = M✶.rk {y} := hrk_y.symm
              _ ≤ M✶.rk (M.E \ {e, x}) := M✶.rk_mono (Set.singleton_subset_iff.mpr hy)
          omega
        have hE_eq : M.E = {e, x} :=
          Set.Subset.antisymm (fun z hz ↦ by_contra fun hz' ↦
            Set.notMem_empty z (hcompl_empty ▸ ⟨hz, hz'⟩)) hpair_sub
        have h1 := M.rank_add_dual_rank
        rw [hE_eq, hpair_ncard] at h1
        omega
      rw [hdel_zero, zero_add]
      exact ih (M ／ {e}).E.ncard (hcard ▸ ncard_contractElem_lt he) (M ／ {e}) rfl hcon_dual_rk k
        hk1 (by omega)

/-- Series-class factorization of `T_{N ＼ {e}}(X, 0)`: every element of `N✶.closure {e} \ {e}`
is a coloop of `N ＼ {e}`, yielding `X^{|G| - 1} · T_{N ＼ G}(X, 0)`. -/
theorem aeval_X_zero_tuttePoly_delete_closure_dual {N : Matroid β} [N.Finite]
    {e : β} (he : e ∈ N.E) :
    MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] (N ＼ {e}).tuttePoly =
      Polynomial.X ^ ((N✶.closure {e}).ncard - 1) *
        MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)]
          (N ＼ N✶.closure {e}).tuttePoly := by
  let G : Set β := N✶.closure {e}
  have heG : e ∈ G := N✶.mem_closure_self e (by simpa using he)
  have hG_fin : G.Finite := N.ground_finite.subset (N✶.closure_subset_ground _)
  have hT_fin : (G \ {e}).Finite := hG_fin.sdiff
  have haux : ∀ (T : Set β), T.Finite → T ⊆ G \ {e} →
      MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)] (N ＼ {e}).tuttePoly =
        Polynomial.X ^ T.ncard *
          MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℤ)]
            (N ＼ (insert e T)).tuttePoly := by
    intro T hTfin
    induction T, hTfin using Set.Finite.induction_on with
    | empty =>
      intro _
      rw [show insert e (∅ : Set β) = {e} by ext; simp]
      simp only [Set.ncard_empty, pow_zero, one_mul]
    | @insert a S haS hSfin ih =>
      intro hsub
      have hSsub : S ⊆ G \ {e} := (Set.subset_insert a S).trans hsub
      have haG : a ∈ G := (hsub (Set.mem_insert a S)).1
      have hae : a ≠ e := (hsub (Set.mem_insert a S)).2
      have hcol : (N ＼ insert e S).IsColoop a := by
        rw [← dual_isLoop_iff_isColoop, dual_delete, contract_isLoop_iff_mem_closure]
        refine ⟨?_, by simp [hae, haS]⟩
        exact N✶.closure_subset_closure (Set.singleton_subset_iff.mpr (Set.mem_insert e S)) haG
      have hdel_eq : N ＼ insert e S ＼ {a} = N ＼ insert e (insert a S) := by
        rw [delete_delete]
        congr 1
        ext z
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [ih hSsub, hcol.tuttePoly_eq_deleteElem, hdel_eq, map_mul, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Set.ncard_insert_of_notMem haS hSfin, pow_succ]
      ring
  have hmain := haux (G \ {e}) hT_fin Set.Subset.rfl
  have hins : insert e (G \ {e}) = G := by
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem heG]
  have hcard : (G \ {e}).ncard = G.ncard - 1 := by
    have h1 := Set.ncard_insert_of_notMem (a := e) (s := G \ {e}) (by simp) hT_fin
    rw [hins] at h1
    omega
  rw [hins, hcard] at hmain
  exact hmain

lemma tutteXCoeff_delete_closure_dual_eq_zero {N : Matroid β} [N.Finite]
    {e : β} (he : e ∈ N.E) {k : ℕ} (hk : k < (N✶.closure {e}).ncard - 1) :
    tutteXCoeff (N ＼ {e}) k = 0 := by
  rw [tutteXCoeff_def, aeval_X_zero_tuttePoly_delete_closure_dual he, Polynomial.coeff_X_pow_mul']
  simp [not_le.mpr hk]

lemma tutteXCoeff_delete_closure_dual {N : Matroid β} [N.Finite]
    {e : β} (he : e ∈ N.E) {k : ℕ} (hk : (N✶.closure {e}).ncard - 1 ≤ k) :
    tutteXCoeff (N ＼ {e}) k =
      tutteXCoeff (N ＼ N✶.closure {e}) (k - ((N✶.closure {e}).ncard - 1)) := by
  rw [tutteXCoeff_def, tutteXCoeff_def, aeval_X_zero_tuttePoly_delete_closure_dual he,
    Polynomial.coeff_X_pow_mul']
  simp [hk]

lemma tutteXCoeff_contractElem_eq_zero_of_closure_ne_singleton {N : Matroid β} [N.Finite]
    {e : β} (he : e ∈ N.E) (hne : N.closure {e} ≠ {e}) (k : ℕ) :
    tutteXCoeff (N ／ {e}) k = 0 := by
  have hex : ∃ x ∈ N.closure {e}, x ≠ e := by
    by_contra hall
    push Not at hall
    apply hne
    exact Set.Subset.antisymm (fun x hx ↦ hall x hx)
      (Set.singleton_subset_iff.mpr (N.mem_closure_self e he))
  obtain ⟨x, hx, hxe⟩ := hex
  have hloop : (N ／ {e}).IsLoop x := contract_isLoop_iff_mem_closure.mpr ⟨hx, hxe⟩
  exact tutteXCoeff_eq_zero_of_isLoop hloop k

end Matroid
