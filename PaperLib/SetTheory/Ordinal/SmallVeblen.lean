module

public import PaperLib.SetTheory.Ordinal.MultivariateVeblen

import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases

/-!
# Tuple Comparison for Multivariate Veblen Functions and the Small Veblen Ordinal

This module establishes the minimal-$\omega^\gamma$ characterization, complete tuple comparison
criteria, cardinality bounds, and closure theory of the finite-arity Veblen hierarchy and the small
Veblen ordinal in `namespace Ordinal` under standard Lean axioms:

1. **Minimal-$\omega^\gamma$ characterization and monotonicity**:
   We prove that `Ordinal.mvVeblen v` is the least power of $\omega$ closing all lower-prefix tuple
   evaluations (`Ordinal.isLeast_mvVeblen`), deduce `v i ≤ mvVeblen v` (`Ordinal.le_mvVeblen`),
   and establish coordinatewise monotonicity (`Ordinal.mvVeblen_mono`).

2. **Complete tuple comparison trichotomy**:
   We characterize strict inequality (`Ordinal.mvVeblen_lt_mvVeblen_iff`), weak inequality
   (`Ordinal.mvVeblen_le_mvVeblen_iff`), and equality (`Ordinal.mvVeblen_eq_mvVeblen_iff`) between
   arbitrary $n$-tuples `v, w : Fin n → Ordinal`.

3. **Cardinality bounds and the small Veblen ordinal (`Ordinal.smallVeblen`)**:
   We bound `(mvVeblen v).card` (`Ordinal.card_mvVeblen_le`), define the small Veblen ordinal
   `Ordinal.smallVeblen` as $\sup_{n \in \mathbb{N}} \varphi(1, 0, \dots, 0)$, introduce
   multivariate Veblen closure `Ordinal.IsMvVeblenClosed`, and prove that `smallVeblen` is
   countable (`Ordinal.card_smallVeblen`, `Ordinal.smallVeblen_lt_omega_one`) and is the least
   ordinal closed under `Ordinal.mvVeblen` (`Ordinal.isLeast_isMvVeblenClosed_smallVeblen`).

## Main declarations

- `Ordinal.mvVeblen_lt_of_prefix_lt`, `Ordinal.mvVeblen_le_of_opow_forall_lt`,
  `Ordinal.isLeast_mvVeblen`: minimal-$\omega^\gamma$ characterization of `Ordinal.mvVeblen`.
- `Ordinal.le_mvVeblen`, `Ordinal.mvVeblen_mono`, `Ordinal.mvVeblen_lt_mvVeblen_iff`,
  `Ordinal.mvVeblen_le_mvVeblen_iff`, `Ordinal.mvVeblen_eq_mvVeblen_iff`: coordinate bounds,
  monotonicity, and exact tuple comparison criteria.
- `Ordinal.card_mvVeblen_le`, `Ordinal.mvVeblen_lt_omega_one`, `Ordinal.mvVeblen_lt_omega1`:
  cardinality and $\omega_1$ closure bounds for `Ordinal.mvVeblen`.
- `Ordinal.smallVeblen`, `Ordinal.IsMvVeblenClosed`,
  `Ordinal.isLeast_isMvVeblenClosed_smallVeblen`, `Ordinal.gamma0_lt_smallVeblen`,
  `Ordinal.iSup_veblen_nat_zero_lt_smallVeblen`, `Ordinal.card_smallVeblen`,
  `Ordinal.smallVeblen_lt_omega_one`: the small Veblen ordinal, least multivariate Veblen closure,
  strict separation above $\Gamma_0$, and countability.
-/

public section

noncomputable section

open Order Set
open scoped Cardinal Ordinal

universe u

namespace Ordinal

section SmallVeblen

/-! ### 1. Minimal-$\omega^\gamma$ characterization of `mvVeblen` -/

/-- Upper bound for `mvVeblen` when decreasing a single prefix coordinate `k : Fin n` (holding all
coordinates `< k` fixed and placing ordinals `< mvVeblen v` in coordinates `> k`). -/
theorem mvVeblen_lt_of_prefix_lt {n : ℕ} (v w : Fin n → Ordinal.{u}) (k : Fin n)
    (hpref : ∀ i : Fin n, i < k → w i = v i) (hk : w k < v k)
    (hsuff : ∀ j : Fin n, k < j → w j < mvVeblen v) :
    mvVeblen w < mvVeblen v := by
  suffices ∀ (n : ℕ) (q : Lex (Fin n → Ordinal.{u})) (w : Fin n → Ordinal.{u}) (k : Fin n),
      (∀ i < k, w i = ofLex q i) → w k < ofLex q k →
      (∀ j, k < j → w j < mvVeblen (ofLex q)) →
      mvVeblen w < mvVeblen (ofLex q) from
    this n (toLex v) w k hpref hk hsuff
  intro n q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro w k hpref hk hsuff
    let v := ofLex q
    cases n with
    | zero => exact k.elim0
    | succ m =>
      rcases lt_or_eq_of_le (Fin.le_last k) with hk_lt | rfl
      · let k' : Fin m := ⟨k.val, Fin.val_lt_last hk_lt.ne⟩
        have hk'_cast : k'.castSucc = k := by ext; rfl
        have hk_lt_succ : k < k'.succ := by
          rw [← hk'_cast]; exact Fin.castSucc_lt_succ (i := k')
        have hinit_pos : ∃ i : Fin m, Fin.init v i ≠ 0 := by
          refine ⟨k', ?_⟩
          rw [Fin.init_def]
          change v k'.castSucc ≠ 0
          rw [hk'_cast]
          exact (bot_le.trans_lt hk).ne'
        obtain ⟨l, hl₀, hlmax⟩ := exists_last_ne_zero hinit_pos
        have hk'le : k' ≤ l := by
          by_contra hlt
          rw [not_le] at hlt
          have hv0 : Fin.init v k' = 0 := hlmax k' hlt
          rw [Fin.init_def] at hv0
          change v k'.castSucc = 0 at hv0
          rw [hk'_cast] at hv0
          exact (bot_le.trans_lt hk).ne' hv0
        rcases eq_or_lt_of_le hk'le with rfl | hkl
        · have hvk : w k < Fin.init v k' := by
            rw [Fin.init_def]
            change w k < v k'.castSucc
            rwa [hk'_cast]
          let v₂ : Fin (m + 1) → Ordinal.{u} :=
            Function.update
              (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) 0)
                k'.castSucc (w k))
              k'.succ (mvVeblen v)
          have hv₂_eq : mvVeblen v₂ = mvVeblen v := by
            dsimp only [v₂]
            rw [mvVeblen_def v]
            exact mvVeblen_branch_mvVeblenFam_eq (Fin.init v) k' hl₀ hlmax hvk (v (Fin.last m))
          have hv₂_lt : toLex v₂ < toLex v := by
            refine ⟨k, fun j hj ↦ ?_, ?_⟩
            · have hj_ne1 : j ≠ k'.succ := Fin.ne_of_lt (hj.trans hk_lt_succ)
              have hj_ne2 : j ≠ k'.castSucc := (hj.trans_eq hk'_cast.symm).ne
              have hj_lt : j.val < m := lt_trans hj (Fin.val_lt_last hk_lt.ne)
              have hj_eq : j = (⟨j.val, hj_lt⟩ : Fin m).castSucc := by ext; rfl
              change v₂ j = v j
              dsimp only [v₂]
              rw [Function.update_of_ne hj_ne1, Function.update_of_ne hj_ne2, hj_eq,
                Fin.snoc_castSucc, Fin.init_def]
            · change v₂ k < v k
              dsimp only [v₂]
              have hk_ne : k ≠ k'.succ := Fin.ne_of_lt hk_lt_succ
              rw [Function.update_of_ne hk_ne, ← hk'_cast, Function.update_self]
              exact hk
          have hpref₂ : ∀ i < k'.succ, w i = v₂ i := by
            intro i hi
            rcases lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hi) with hilt | rfl
            · have hilt' : i < k := hk'_cast ▸ hilt
              have hi_ne1 : i ≠ k'.succ := hi.ne
              have hi_ne2 : i ≠ k'.castSucc := hilt.ne
              have hi_lt : i.val < m := lt_trans hilt' (Fin.val_lt_last hk_lt.ne)
              have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin m).castSucc := by ext; rfl
              dsimp only [v₂]
              rw [hpref i hilt', Function.update_of_ne hi_ne1, Function.update_of_ne hi_ne2,
                hi_eq, Fin.snoc_castSucc, Fin.init_def]
            · dsimp only [v₂]
              rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := k'))),
                Function.update_self, hk'_cast]
          have hsucc₂ : w k'.succ < v₂ k'.succ := by
            dsimp only [v₂]
            rw [Function.update_self]
            exact hsuff k'.succ hk_lt_succ
          have hsuff₂ : ∀ j, k'.succ < j → w j < mvVeblen v₂ := by
            intro j hj
            rw [hv₂_eq]
            exact hsuff j (hk_lt_succ.trans hj)
          rw [← hv₂_eq]
          exact ih (toLex v₂) hv₂_lt w k'.succ hpref₂ hsucc₂ hsuff₂
        · let v₁ : Fin (m + 1) → Ordinal.{u} :=
            Function.update
              (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) 0)
                l.castSucc 0)
              l.succ (mvVeblen v)
          have hl_pos : 0 < Fin.init v l := pos_iff_ne_zero.mpr hl₀
          have hl_lt_succ : l.castSucc < l.succ := Fin.castSucc_lt_succ (i := l)
          have hv₁_eq : mvVeblen v₁ = mvVeblen v := by
            dsimp only [v₁]
            rw [mvVeblen_def v]
            exact mvVeblen_branch_mvVeblenFam_eq (Fin.init v) l hl₀ hlmax hl_pos (v (Fin.last m))
          have hv₁_lt : toLex v₁ < toLex v := by
            refine ⟨l.castSucc, fun j hj ↦ ?_, ?_⟩
            · have hj_ne1 : j ≠ l.succ := Fin.ne_of_lt (hj.trans hl_lt_succ)
              have hj_ne2 : j ≠ l.castSucc := hj.ne
              have hj_lt : j.val < m := lt_trans hj (Fin.castSucc_lt_last l)
              have hj_eq : j = (⟨j.val, hj_lt⟩ : Fin m).castSucc := by ext; rfl
              change v₁ j = v j
              dsimp only [v₁]
              rw [Function.update_of_ne hj_ne1, Function.update_of_ne hj_ne2, hj_eq,
                Fin.snoc_castSucc, Fin.init_def]
            · change v₁ l.castSucc < v l.castSucc
              dsimp only [v₁]
              have hl_ne : l.castSucc ≠ l.succ := Fin.ne_of_lt hl_lt_succ
              rw [Function.update_of_ne hl_ne, Function.update_self]
              exact hl_pos
          have hkl_cast : k < l.castSucc := hk'_cast ▸ Fin.castSucc_lt_castSucc_iff.mpr hkl
          have hpref₁ : ∀ i < k, w i = v₁ i := by
            intro i hi
            have hil : i < l.castSucc := hi.trans hkl_cast
            have hi_ne1 : i ≠ l.succ := Fin.ne_of_lt (hil.trans hl_lt_succ)
            have hi_ne2 : i ≠ l.castSucc := hil.ne
            have hi_lt : i.val < m := lt_trans hil (Fin.castSucc_lt_last l)
            have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin m).castSucc := by ext; rfl
            dsimp only [v₁]
            rw [hpref i hi, Function.update_of_ne hi_ne1, Function.update_of_ne hi_ne2,
              hi_eq, Fin.snoc_castSucc, Fin.init_def]
          have hk₁ : w k < v₁ k := by
            have hk_ne1 : k ≠ l.succ := Fin.ne_of_lt (hkl_cast.trans hl_lt_succ)
            have hk_ne2 : k ≠ l.castSucc := hkl_cast.ne
            dsimp only [v₁]
            rw [Function.update_of_ne hk_ne1, Function.update_of_ne hk_ne2, ← hk'_cast,
              Fin.snoc_castSucc, Fin.init_def]
            exact hk
          have hsuff₁ : ∀ j, k < j → w j < mvVeblen v₁ := by
            intro j hj
            rw [hv₁_eq]
            exact hsuff j hj
          rw [← hv₁_eq]
          exact ih (toLex v₁) hv₁_lt w k hpref₁ hk₁ hsuff₁
      · have hinit : Fin.init w = Fin.init v := by
          ext i
          exact hpref i.castSucc (Fin.castSucc_lt_last i)
        rw [mvVeblen_def, mvVeblen_def, hinit]
        exact (strictMono_mvVeblenFam (Fin.init v)) hk

/-- Every power `ω ^ γ` closing all lower-tuple values below `v` is an upper bound for
`mvVeblen v`. -/
theorem mvVeblen_le_of_opow_forall_lt {n : ℕ} (v : Fin n → Ordinal.{u}) {β : Ordinal.{u}}
    (hβ_opow : β ∈ Set.range (ω ^ · : Ordinal.{u} → Ordinal.{u}))
    (hclosed : ∀ (k : Fin n) (w : Fin n → Ordinal.{u}),
      (∀ i : Fin n, i < k → w i = v i) → w k < v k →
      (∀ j : Fin n, k < j → w j < β) → mvVeblen w < β) :
    mvVeblen v ≤ β := by
  cases n with
  | zero =>
    obtain ⟨γ, hγ⟩ := hβ_opow
    dsimp only at hγ
    subst hγ
    rw [mvVeblen_fin_zero]
    exact one_le_iff_pos.mpr (opow_pos γ omega0_pos)
  | succ m =>
    by_cases h : ∃ i : Fin m, Fin.init v i ≠ 0
    · obtain ⟨k, hk₀, hkmax⟩ := exists_last_ne_zero h
      obtain ⟨γ₀, hγ₀_eq⟩ := hβ_opow
      dsimp only at hγ₀_eq
      subst hγ₀_eq
      have hβpos : 0 < ω ^ γ₀ := opow_pos γ₀ omega0_pos
      have h1lt : (1 : Ordinal.{u}) < ω ^ γ₀ := by
        let w₁ : Fin (m + 1) → Ordinal.{u} :=
          Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) 0) k.castSucc 0
        have hw₁lt : mvVeblen w₁ < ω ^ γ₀ := by
          refine hclosed k.castSucc w₁ (fun i hi ↦ ?_) ?_ (fun j hj ↦ ?_)
          · obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last
              (Fin.ne_of_lt (hi.trans (Fin.castSucc_lt_last k)))
            dsimp only [w₁]
            rw [Function.update_of_ne hi.ne, Fin.snoc_castSucc, Fin.init_def]
          · dsimp only [w₁]
            rw [Function.update_self]
            exact pos_iff_ne_zero.mpr hk₀
          · dsimp only [w₁]
            rw [Function.update_of_ne hj.ne']
            rcases lt_or_eq_of_le (Fin.le_last j) with hjlast | rfl
            · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hjlast)
              rw [Fin.snoc_castSucc, hkmax j' (Fin.castSucc_lt_castSucc_iff.mp hj)]
              exact hβpos
            · rw [Fin.snoc_last]
              exact hβpos
        have hw₁_pos : 1 ≤ mvVeblen w₁ := one_le_iff_pos.mpr (mvVeblen_pos w₁)
        exact hw₁_pos.trans_lt hw₁lt
      have hγ₀ : γ₀ ≠ 0 := by
        rintro rfl
        simp at h1lt
      have hβlim : IsSuccLimit (ω ^ γ₀) :=
        isSuccLimit_opow_left isSuccLimit_omega0 hγ₀
      have hfp : ∀ b < Fin.init v k,
          mvVeblen (Function.update
            (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) 0)
              k.castSucc b) k.succ (ω ^ γ₀)) = ω ^ γ₀ := by
        intro b hb
        have hbranch : IsNormal (fun γ ↦ mvVeblen (Function.update
            (Function.update (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) 0)
              k.castSucc b) k.succ γ)) :=
          isNormal_mvVeblen_branch (Fin.init v) k hkmax b
        apply le_antisymm _ (hbranch.strictMono.id_le (ω ^ γ₀))
        rw [hbranch.apply_of_isSuccLimit hβlim, Ordinal.iSup_le_iff]
        rintro ⟨γ, hγ⟩
        refine (hclosed k.castSucc _ (fun i hi ↦ ?_) ?_ (fun j hj ↦ ?_)).le
        · have hik : i ≠ k.succ := Fin.ne_of_lt (hi.trans (Fin.castSucc_lt_succ (i := k)))
          obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last
            (Fin.ne_of_lt (hi.trans (Fin.castSucc_lt_last k)))
          rw [Function.update_of_ne hik, Function.update_of_ne hi.ne, Fin.snoc_castSucc,
            Fin.init_def]
        · rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := k))),
            Function.update_self]
          exact hb
        · by_cases hjk : j = k.succ
          · subst hjk
            rw [Function.update_self]
            exact hγ
          · rw [Function.update_of_ne hjk, Function.update_of_ne hj.ne']
            rcases lt_or_eq_of_le (Fin.le_last j) with hjlast | rfl
            · obtain ⟨j', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hjlast)
              rw [Fin.snoc_castSucc, hkmax j' (Fin.castSucc_lt_castSucc_iff.mp hj)]
              exact hβpos
            · rw [Fin.snoc_last]
              exact hβpos
      obtain ⟨δ, hδ⟩ := (mem_range_mvVeblenFam (Fin.init v) k hk₀ hkmax).mpr hfp
      have hv_le : v (Fin.last m) ≤ δ := by
        refine le_of_forall_lt fun c hc ↦ ?_
        have hlt : mvVeblen (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) c) < ω ^ γ₀ := by
          refine hclosed (Fin.last m) (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) c)
            (fun i hi ↦ ?_) (by simpa using hc)
            (fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j)))
          obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hi)
          simp [Fin.init_def]
        rw [mvVeblen_snoc, ← hδ, mvVeblenFam_lt_mvVeblenFam_iff] at hlt
        exact hlt
      rw [mvVeblen_def, ← hδ]
      exact (monotone_mvVeblenFam (Fin.init v)) hv_le
    · push Not at h
      rw [mvVeblen_def, mvVeblenFam_of_forall_eq_zero h]
      obtain ⟨γ, hγ⟩ := hβ_opow
      dsimp only at hγ
      subst hγ
      rw [opow_le_opow_iff_right one_lt_omega0]
      refine le_of_forall_lt fun c hc ↦ ?_
      have hlt : mvVeblen (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) c) < ω ^ γ := by
        refine hclosed (Fin.last m) (Fin.snoc (α := fun _ ↦ Ordinal.{u}) (Fin.init v) c)
          (fun i hi ↦ ?_) (by simpa using hc) (fun j hj ↦ absurd hj (not_lt_of_ge (Fin.le_last j)))
        obtain ⟨i', rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_of_lt hi)
        simp [Fin.init_def]
      rw [mvVeblen_snoc, mvVeblenFam_of_forall_eq_zero h] at hlt
      rwa [opow_lt_opow_iff_right one_lt_omega0] at hlt

/-- Equivalence with the minimal-$\omega^\gamma$ definition: `mvVeblen v` is the least ordinal `β`
in `Set.range (ω ^ ·)` such that for every index `k : Fin n` and tuple `w : Fin n → Ordinal`
agreeing with `v` before `k`, satisfying `w k < v k`, and satisfying `w j < β` for all `j > k`,
we have `mvVeblen w < β`. -/
theorem isLeast_mvVeblen {n : ℕ} (v : Fin n → Ordinal.{u}) :
    IsLeast
      {β : Ordinal.{u} |
        β ∈ Set.range (ω ^ · : Ordinal.{u} → Ordinal.{u}) ∧
          ∀ (k : Fin n) (w : Fin n → Ordinal.{u}),
            (∀ i : Fin n, i < k → w i = v i) → w k < v k →
            (∀ j : Fin n, k < j → w j < β) → mvVeblen w < β}
      (mvVeblen v) :=
  ⟨⟨mvVeblen_mem_range_opow v, fun k w hpref hk hsuff ↦
      mvVeblen_lt_of_prefix_lt v w k hpref hk hsuff⟩,
    fun _ ⟨hβ, hclosed⟩ ↦ mvVeblen_le_of_opow_forall_lt v hβ hclosed⟩

/-! ### 2. Coordinate bounds, monotonicity, and tuple comparison trichotomy -/

/-- Every coordinate of `v` is bounded above by `mvVeblen v`. -/
theorem le_mvVeblen {n : ℕ} (v : Fin n → Ordinal.{u}) (i : Fin n) :
    v i ≤ mvVeblen v := by
  suffices ∀ (n : ℕ) (q : Lex (Fin n → Ordinal.{u})) (i : Fin n),
      ofLex q i ≤ mvVeblen (ofLex q) from
    this n (toLex v) i
  intro n q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro i
    let v := ofLex q
    cases n with
    | zero => exact i.elim0
    | succ m =>
      by_contra hlt
      rw [not_le] at hlt
      let w : Fin (m + 1) → Ordinal.{u} :=
        fun j ↦ if j < i then v j else if j = i then mvVeblen v else 0
      have hw_lt : toLex w < toLex v := by
        refine ⟨i, fun j hj ↦ ?_, ?_⟩
        · simp [w, hj]
        · change w i < v i
          simp only [w, lt_irrefl, ↓reduceIte]
          exact hlt
      have hwi_le : mvVeblen v ≤ mvVeblen w := by
        have := ih (toLex w) hw_lt i
        simpa [w] using this
      have hmv_lt : mvVeblen w < mvVeblen v := by
        refine mvVeblen_lt_of_prefix_lt v w i (fun j hj ↦ by simp [w, hj])
          (by simp only [w, lt_irrefl, ↓reduceIte]; exact hlt) (fun j hj ↦ ?_)
        have h1 : ¬ (j < i) := hj.not_gt
        have h2 : j ≠ i := hj.ne'
        simp [w, h1, h2, mvVeblen_pos v]
      exact (hwi_le.trans_lt hmv_lt).false

/-- Coordinatewise monotonicity of `mvVeblen`: if `∀ i, v i ≤ w i`, then
`mvVeblen v ≤ mvVeblen w`. -/
theorem mvVeblen_mono {n : ℕ} {v w : Fin n → Ordinal.{u}} (h : ∀ i : Fin n, v i ≤ w i) :
    mvVeblen v ≤ mvVeblen w := by
  by_contra hlt
  rw [not_le] at hlt
  have hnot : ¬ (∀ (k : Fin n) (u : Fin n → Ordinal.{u}),
      (∀ i : Fin n, i < k → u i = v i) → u k < v k →
      (∀ j : Fin n, k < j → u j < mvVeblen w) → mvVeblen u < mvVeblen w) := by
    intro hclosed
    exact hlt.not_ge (mvVeblen_le_of_opow_forall_lt v (mvVeblen_mem_range_opow w) hclosed)
  push Not at hnot
  obtain ⟨k, u, hpref, hk, hsuff, hge⟩ := hnot
  have hk_w : u k < w k := hk.trans_le (h k)
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ u i < w i
  have hs : s.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_w⟩⟩
  let m₀ : Fin n := s.min' hs
  have hm₀_lt : u m₀ < w m₀ := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hm₀_le_k : m₀ ≤ k := Finset.min'_le s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_w⟩)
  have hm₀_pref : ∀ i : Fin n, i < m₀ → u i = w i := by
    intro i hi
    have hik : i < k := hi.trans_le hm₀_le_k
    have hnot_lt : ¬ (u i < w i) := fun hlt' ↦
      hi.not_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩))
    exact le_antisymm ((hpref i hik).le.trans (h i)) (not_lt.mp hnot_lt)
  have hm₀_suff : ∀ j : Fin n, m₀ < j → u j < mvVeblen w := by
    intro j hj
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hle : u j ≤ mvVeblen w := (hpref j hjk).le.trans ((h j).trans (le_mvVeblen w j))
      refine lt_of_le_of_ne hle fun hEq ↦ ?_
      have hwj : w j = mvVeblen w :=
        le_antisymm (le_mvVeblen w j) (hEq ▸ (hpref j hjk).le.trans (h j))
      let w' : Fin n → Ordinal.{u} := fun r ↦ if r < k then w r else 0
      have hwk_pos : 0 < w k := bot_le.trans_lt hk_w
      have hw'_lt : mvVeblen w' < mvVeblen w :=
        mvVeblen_lt_of_prefix_lt w w' k (fun r hr ↦ by simp [w', hr])
          (by simp [w', hwk_pos])
          (fun r hr ↦ by simp [w', hr.not_gt, mvVeblen_pos w])
      have hw'j : w' j = mvVeblen w := by simp [w', hjk, hwj]
      exact (hw'j ▸ le_mvVeblen w' j).trans_lt hw'_lt |>.false
    · exact hk_w.trans_le (le_mvVeblen w j)
    · exact hsuff j hkj
  have hu_lt : mvVeblen u < mvVeblen w :=
    mvVeblen_lt_of_prefix_lt w u m₀ hm₀_pref hm₀_lt hm₀_suff
  exact (hge.trans_lt hu_lt).false

/-- When `v` is strictly less than `w` in the lexicographic order on `Fin n → Ordinal` (with
first differing coordinate `k`), `mvVeblen v < mvVeblen w` holds if and only if every coordinate
of `v` strictly after `k` is strictly smaller than `mvVeblen w`. -/
theorem mvVeblen_lt_mvVeblen_iff_of_lt {n : ℕ} {v w : Fin n → Ordinal.{u}} {k : Fin n}
    (hpref : ∀ i : Fin n, i < k → v i = w i) (hk : v k < w k) :
    mvVeblen v < mvVeblen w ↔ ∀ j : Fin n, k < j → v j < mvVeblen w := by
  refine ⟨fun hlt j hj ↦ (le_mvVeblen v j).trans_lt hlt, fun hsuff ↦
    mvVeblen_lt_of_prefix_lt w v k hpref hk hsuff⟩

/-- Strict monotonicity of `mvVeblen` in any single coordinate when all later entries are zero. -/
theorem mvVeblen_strictMono_update_zero {n : ℕ} (p : Fin n → Ordinal.{u}) (k : Fin n)
    (hp : ∀ j : Fin n, k < j → p j = 0) :
    StrictMono (fun γ ↦ mvVeblen (Function.update p k γ)) := by
  intro a b hab
  refine mvVeblen_lt_of_prefix_lt (Function.update p k b) (Function.update p k a) k
    (fun i hi ↦ by simp [Function.update_of_ne hi.ne])
    (by simp [hab])
    (fun j hj ↦ ?_)
  rw [Function.update_of_ne hj.ne', hp j hj]
  exact mvVeblen_pos _

/-- When `w` has a coordinate `j` greater than or equal to `mvVeblen w`, every later coordinate
`r > j` of `w` must vanish. -/
theorem eq_zero_of_le_mvVeblen_of_lt {n : ℕ} {w : Fin n → Ordinal.{u}} {j r : Fin n}
    (hj : mvVeblen w ≤ w j) (hjr : j < r) : w r = 0 := by
  by_contra hr₀
  have hrpos : 0 < w r := pos_iff_ne_zero.mpr hr₀
  let w' : Fin n → Ordinal.{u} := fun i ↦ if i < r then w i else 0
  have hw'_lt : mvVeblen w' < mvVeblen w :=
    mvVeblen_lt_of_prefix_lt w w' r (fun i hi ↦ by simp [w', hi])
      (by simp [w', hrpos])
      (fun i hi ↦ by simp [w', hi.not_gt, mvVeblen_pos w])
  have hw'j : w' j = w j := by simp [w', hjr]
  exact ((hj.trans_eq hw'j.symm).trans (le_mvVeblen w' j)).trans_lt hw'_lt |>.false

private lemma exists_first_ne {n : ℕ} {v w : Fin n → Ordinal.{u}} (hne : v ≠ w) :
    ∃ k : Fin n, (∀ i : Fin n, i < k → v i = w i) ∧ v k ≠ w k := by
  classical
  have hex : ∃ i : Fin n, v i ≠ w i := by
    by_contra hcon; push Not at hcon; exact hne (funext hcon)
  obtain ⟨i₀, hi₀⟩ := hex
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ v i ≠ w i
  have hs : s.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨s.min' hs, fun i hi ↦ ?_, (Finset.mem_filter.mp (Finset.min'_mem s hs)).2⟩
  by_contra hne'
  exact hi.not_ge (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne'⟩))

/-- Full comparison criterion for `mvVeblen`: `mvVeblen v < mvVeblen w` holds if and only if
either `v <ₗₑₓ w` at first difference `k` with `∀ j > k, v j < mvVeblen w`, or `w <ₗₑₓ v` at
first difference `k` and there is `j > k` such that either `mvVeblen v < w j` or `w j = mvVeblen v`
with a nonzero entry `w r > 0` for some `r > j`. -/
theorem mvVeblen_lt_mvVeblen_iff {n : ℕ} (v w : Fin n → Ordinal.{u}) :
    mvVeblen v < mvVeblen w ↔
      (∃ k : Fin n, (∀ i : Fin n, i < k → v i = w i) ∧ v k < w k ∧
        ∀ j : Fin n, k < j → v j < mvVeblen w) ∨
      (∃ k : Fin n, (∀ i : Fin n, i < k → v i = w i) ∧ w k < v k ∧
        ∃ j : Fin n, k < j ∧
          (mvVeblen v < w j ∨ (w j = mvVeblen v ∧ ∃ r : Fin n, j < r ∧ 0 < w r))) := by
  constructor
  · intro hlt
    obtain ⟨k, hpref, hkne⟩ := exists_first_ne (fun hEq : v = w ↦ (hEq ▸ hlt).false)
    rcases lt_trichotomy (v k) (w k) with hklt | hkeq | hkgt
    · exact Or.inl ⟨k, hpref, hklt, (mvVeblen_lt_mvVeblen_iff_of_lt hpref hklt).mp hlt⟩
    · exact absurd hkeq hkne
    · refine Or.inr ⟨k, hpref, hkgt, ?_⟩
      have hnot : ¬ (∀ j : Fin n, k < j → w j < mvVeblen v) := by
        intro hsmall
        have hrev : mvVeblen w < mvVeblen v :=
          mvVeblen_lt_of_prefix_lt v w k (fun i hi ↦ (hpref i hi).symm) hkgt hsmall
        exact (hlt.trans hrev).false
      push Not at hnot
      obtain ⟨j₀, hkj₀, _⟩ := hnot
      by_cases hgt : ∃ j : Fin n, k < j ∧ mvVeblen v < w j
      · obtain ⟨j, hkj, hjlt⟩ := hgt
        exact ⟨j, hkj, Or.inl hjlt⟩
      · push Not at hgt
        by_cases hother : ∃ j : Fin n, k < j ∧ w j = mvVeblen v ∧ ∃ r : Fin n, j < r ∧ 0 < w r
        · obtain ⟨j, hkj, hjEq, r, hjr, hrpos⟩ := hother
          exact ⟨j, hkj, Or.inr ⟨hjEq, r, hjr, hrpos⟩⟩
        · exfalso
          have hle_all : ∀ j : Fin n, k < j → w j ≤ mvVeblen v := hgt
          have hzero : ∀ j : Fin n, k < j → w j = mvVeblen v → ∀ r : Fin n, j < r → w r = 0 := by
            intro j hkj hjEq r hjr
            by_contra hr₀
            exact hother ⟨j, hkj, hjEq, r, hjr, pos_iff_ne_zero.mpr hr₀⟩
          have hw_le : mvVeblen w ≤ mvVeblen v := by
            refine mvVeblen_le_of_opow_forall_lt w (mvVeblen_mem_range_opow v)
              fun m u hup hum hur ↦ ?_
            rcases lt_trichotomy m k with hmk | rfl | hkm
            · exact mvVeblen_lt_of_prefix_lt v u m
                (fun i hi ↦ (hup i hi).trans (hpref i (hi.trans hmk)).symm)
                (hum.trans_eq (hpref m hmk).symm) hur
            · exact mvVeblen_lt_of_prefix_lt v u m
                (fun i hi ↦ (hup i hi).trans (hpref i hi).symm)
                (hum.trans hkgt) hur
            · refine mvVeblen_lt_of_prefix_lt v u k
                (fun i hi ↦ (hup i (hi.trans hkm)).trans (hpref i hi).symm)
                ((hup k hkm).trans_lt hkgt) fun r hr ↦ ?_
              rcases lt_trichotomy r m with hrm | rfl | hmr
              · rw [hup r hrm]
                refine lt_of_le_of_ne (hle_all r hr) fun hEq ↦ ?_
                have hwm_zero := hzero r hr hEq m hrm
                rw [hwm_zero] at hum
                exact (not_lt_of_ge zero_le) hum
              · exact hum.trans_le (hle_all r hkm)
              · exact hur r hmr
          exact (hlt.trans_le hw_le).false
  · rintro (⟨k, hpref, hk, hsuff⟩ | ⟨k, hpref, hk, j, hkj, hj⟩)
    · exact mvVeblen_lt_of_prefix_lt w v k hpref hk hsuff
    · rcases hj with hjlt | ⟨hjEq, r, hjr, hrpos⟩
      · exact hjlt.trans_le (le_mvVeblen w j)
      · rw [← hjEq]
        by_contra hle
        rw [not_lt] at hle
        exact hrpos.ne' (eq_zero_of_le_mvVeblen_of_lt hle hjr)

/-- Weak inequality criterion for `mvVeblen`: `mvVeblen v ≤ mvVeblen w` holds if and only if
either `v = w`, or `v <ₗₑₓ w` at first difference `k` with every `j > k` satisfying either
`v j < mvVeblen w` or (`v j = mvVeblen w` and `v r = 0` for all `r > j`), or `w <ₗₑₓ v` at first
difference `k` with `∃ j > k, mvVeblen v ≤ w j`. -/
theorem mvVeblen_le_mvVeblen_iff {n : ℕ} (v w : Fin n → Ordinal.{u}) :
    mvVeblen v ≤ mvVeblen w ↔
      v = w ∨
      (∃ k : Fin n, (∀ i : Fin n, i < k → v i = w i) ∧ v k < w k ∧
        ∀ j : Fin n, k < j →
          v j < mvVeblen w ∨ (v j = mvVeblen w ∧ ∀ r : Fin n, j < r → v r = 0)) ∨
      (∃ k : Fin n, (∀ i : Fin n, i < k → v i = w i) ∧ w k < v k ∧
        ∃ j : Fin n, k < j ∧ mvVeblen v ≤ w j) := by
  rw [← not_lt, mvVeblen_lt_mvVeblen_iff w v]
  push Not
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hEq : v = w
    · exact Or.inl hEq
    · obtain ⟨k, hpref, hkne⟩ := exists_first_ne hEq
      rcases lt_trichotomy (v k) (w k) with hklt | hkeq | hkgt
      · refine Or.inr (Or.inl ⟨k, hpref, hklt, fun j hkj ↦ ?_⟩)
        have hnot := h2 k (fun i hi ↦ (hpref i hi).symm) hklt j hkj
        rcases lt_or_eq_of_le hnot.1 with hjlt | hjEq
        · exact Or.inl hjlt
        · exact Or.inr ⟨hjEq, fun r hjr ↦ nonpos_iff_eq_zero.mp (hnot.2 hjEq r hjr)⟩
      · exact absurd hkeq hkne
      · obtain ⟨j, hkj, hjle⟩ := h1 k (fun i hi ↦ (hpref i hi).symm) hkgt
        exact Or.inr (Or.inr ⟨k, hpref, hkgt, j, hkj, hjle⟩)
  · rintro (rfl | ⟨k, hpref, hk, hj_cond⟩ | ⟨k, hpref, hk, j, hkj, hjle⟩)
    · refine ⟨fun _ _ hk ↦ absurd hk (lt_irrefl _), fun _ _ hk ↦ absurd hk (lt_irrefl _)⟩
    · refine ⟨fun k' hpref' hk' ↦ ?_, fun k' hpref' hk' j hkj ↦ ?_⟩
      · exfalso
        rcases lt_trichotomy k' k with hlt | rfl | hgt
        · exact hk'.ne' (hpref k' hlt)
        · exact (hk.trans hk').false
        · exact hk.ne' (hpref' k hgt)
      · have hkEq : k' = k := by
          rcases lt_trichotomy k' k with hlt | rfl | hgt
          · exact absurd (hpref k' hlt) hk'.ne
          · rfl
          · exact absurd (hpref' k hgt) hk.ne'
        subst hkEq
        rcases hj_cond j hkj with hjlt | ⟨hjEq, hzero⟩
        · exact ⟨hjlt.le, fun hEq _ _ ↦ absurd hEq hjlt.ne⟩
        · refine ⟨hjEq.le, fun _ r hjr ↦ ?_⟩
          rw [hzero r hjr]
    · refine ⟨fun k' hpref' hk' ↦ ?_, fun k' hpref' hk' ↦ ?_⟩
      · have hkEq : k' = k := by
          rcases lt_trichotomy k' k with hlt | rfl | hgt
          · exact absurd (hpref k' hlt) hk'.ne'
          · rfl
          · exact absurd (hpref' k hgt) hk.ne
        subst hkEq
        exact ⟨j, hkj, hjle⟩
      · exfalso
        rcases lt_trichotomy k' k with hlt | rfl | hgt
        · exact hk'.ne (hpref k' hlt)
        · exact (hk.trans hk').false
        · exact hk.ne (hpref' k hgt)

/-- Fixed-point equality rule for `mvVeblen`: if `v` agrees with `w` before `k`, satisfies
`v k < w k`, has a coordinate `j > k` with `v j = mvVeblen w`, satisfies `v i < mvVeblen w` for
`k < i < j`, and vanishes on all coordinates `r > j`, then `mvVeblen v = mvVeblen w`. -/
theorem mvVeblen_eq_of_prefix_lt_eq {n : ℕ} {v w : Fin n → Ordinal.{u}} {k j : Fin n}
    (hkj : k < j) (hpref : ∀ i : Fin n, i < k → v i = w i) (hk : v k < w k)
    (hmid : ∀ i : Fin n, k < i → i < j → v i < mvVeblen w) (hvj : v j = mvVeblen w)
    (hzero : ∀ r : Fin n, j < r → v r = 0) :
    mvVeblen v = mvVeblen w := by
  apply le_antisymm
  · rw [mvVeblen_le_mvVeblen_iff]
    refine Or.inr (Or.inl ⟨k, hpref, hk, fun m hkm ↦ ?_⟩)
    rcases lt_trichotomy m j with hmj | rfl | hjm
    · exact Or.inl (hmid m hkm hmj)
    · exact Or.inr ⟨hvj, hzero⟩
    · exact Or.inl ((hzero m hjm).trans_lt (mvVeblen_pos w))
  · exact hvj ▸ le_mvVeblen v j

private lemma exists_coord_eq_of_mvVeblen_eq_of_lt {n : ℕ} {v w : Fin n → Ordinal.{u}} {k : Fin n}
    (hEq : mvVeblen v = mvVeblen w) (hpref : ∀ i : Fin n, i < k → v i = w i) (hk : v k < w k) :
    ∃ j : Fin n, k < j ∧ (∀ i : Fin n, k < i → i < j → v i < mvVeblen w) ∧
      v j = mvVeblen w ∧ ∀ r : Fin n, j < r → v r = 0 := by
  have hnot : ¬ (∀ j : Fin n, k < j → v j < mvVeblen w) :=
    fun hall ↦ (hEq.symm.trans_lt ((mvVeblen_lt_mvVeblen_iff_of_lt hpref hk).mpr hall)).false
  push Not at hnot
  obtain ⟨j, hkj, hjge⟩ := hnot
  have hvj_mv : mvVeblen v ≤ v j := hEq.le.trans hjge
  have hvj : v j = mvVeblen w := le_antisymm (hEq ▸ le_mvVeblen v j) hjge
  refine ⟨j, hkj, fun i _ hij ↦ ?_, hvj, fun r hjr ↦ eq_zero_of_le_mvVeblen_of_lt hvj_mv hjr⟩
  by_contra hige
  have hvj_zero : v j = 0 :=
    eq_zero_of_le_mvVeblen_of_lt (hEq.le.trans (not_lt.mp hige)) hij
  exact (mvVeblen_pos w).ne' (hvj.symm.trans hvj_zero)

/-- Exact equality criterion for `mvVeblen`: `mvVeblen v = mvVeblen w` holds if and only if
`v = w`, or one of `v, w` is lexicographically smaller at first differing coordinate `k` and has a
unique coordinate `j > k` equal to the other's `mvVeblen` value with intermediate entries strictly
smaller and all trailing entries `r > j` equal to `0`. -/
theorem mvVeblen_eq_mvVeblen_iff {n : ℕ} (v w : Fin n → Ordinal.{u}) :
    mvVeblen v = mvVeblen w ↔
      v = w ∨
      (∃ k j : Fin n, k < j ∧ (∀ i : Fin n, i < k → v i = w i) ∧ v k < w k ∧
        (∀ i : Fin n, k < i → i < j → v i < mvVeblen w) ∧
        v j = mvVeblen w ∧ ∀ r : Fin n, j < r → v r = 0) ∨
      (∃ k j : Fin n, k < j ∧ (∀ i : Fin n, i < k → v i = w i) ∧ w k < v k ∧
        (∀ i : Fin n, k < i → i < j → w i < mvVeblen v) ∧
        w j = mvVeblen v ∧ ∀ r : Fin n, j < r → w r = 0) := by
  constructor
  · intro hEq
    by_cases hv : v = w
    · exact Or.inl hv
    · obtain ⟨k, hpref, hkne⟩ := exists_first_ne hv
      rcases lt_trichotomy (v k) (w k) with hklt | hkeq | hkgt
      · obtain ⟨j, hkj, hmid, hvj, hzero⟩ :=
          exists_coord_eq_of_mvVeblen_eq_of_lt hEq hpref hklt
        exact Or.inr (Or.inl ⟨k, j, hkj, hpref, hklt, hmid, hvj, hzero⟩)
      · exact absurd hkeq hkne
      · obtain ⟨j, hkj, hmid, hwj, hzero⟩ :=
          exists_coord_eq_of_mvVeblen_eq_of_lt hEq.symm (fun i hi ↦ (hpref i hi).symm) hkgt
        exact Or.inr (Or.inr ⟨k, j, hkj, hpref, hkgt, hmid, hwj, hzero⟩)
  · rintro (rfl | ⟨k, j, hkj, hpref, hk, hmid, hvj, hzero⟩ |
      ⟨k, j, hkj, hpref, hk, hmid, hwj, hzero⟩)
    · rfl
    · exact mvVeblen_eq_of_prefix_lt_eq hkj hpref hk hmid hvj hzero
    · exact (mvVeblen_eq_of_prefix_lt_eq hkj (fun i hi ↦ (hpref i hi).symm) hk hmid hwj hzero).symm

/-! ### 3. Cardinality bounds for `mvVeblenFam` and `mvVeblen` -/

/-- Upper bound on the cardinality of `mvVeblenFam init β`. -/
theorem card_mvVeblenFam_le {n : ℕ} (init : Fin n → Ordinal.{u}) (β : Ordinal.{u}) :
    (mvVeblenFam init β).card ≤ max ℵ₀ (max (⨆ i : Fin n, (init i).card) β.card) := by
  suffices ∀ (q : Lex (Fin n → Ordinal.{u})) (b : Ordinal.{u}),
      (mvVeblenFam (ofLex q) b).card ≤
        max ℵ₀ (max (⨆ i : Fin n, (ofLex q i).card) b.card) from
    this (toLex init) β
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro b
    let u := ofLex q
    let c : Cardinal.{u} := max ℵ₀ (max (⨆ i : Fin n, (u i).card) b.card)
    have hc_inf : ℵ₀ ≤ c := le_max_left _ _
    have hci : ∀ i : Fin n, (u i).card ≤ c := by
      intro i
      rcases eq_or_ne n 0 with rfl | hn
      · exact i.elim0
      · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        exact (le_ciSup (f := fun j : Fin n ↦ (u j).card) (Set.finite_range _).bddAbove i).trans
          ((le_max_left _ b.card).trans (le_max_right _ _))
    have hcb : b.card ≤ c := (le_max_right _ b.card).trans (le_max_right _ _)
    by_cases h : ∃ i : Fin n, u i ≠ 0
    · obtain ⟨k, hk₀, hkmax⟩ := exists_last_ne_zero h
      by_cases hk : k.val + 1 < n
      · rw [mvVeblenFam_of_lt_ne_zero u k hk₀ hkmax hk]
        refine (card_derivFamily_le hc_inf ?_ ?_ b).trans ?_
        · rw [cardinalMk_Iio, Cardinal.lift_lift, Cardinal.lift_le]
          exact hci k
        · intro x γ
          let u' := Function.update (Function.update u k x.1) ⟨k.val + 1, hk⟩ γ
          have hlt' : toLex u' < toLex u := toLex_update_update_lt u k hk x.2 γ
          have hih := ih (toLex u') hlt' 0
          have hu'card : ∀ i : Fin n, (u' i).card ≤ max c γ.card := by
            intro i
            rcases eq_or_ne i ⟨k.val + 1, hk⟩ with rfl | hi1
            · simp [u']
            · rcases eq_or_ne i k with rfl | hi2
              · simp only [u', Function.update_of_ne hi1, Function.update_self]
                exact (card_le_card x.2.le).trans ((hci i).trans (le_max_left _ _))
              · simp only [u', Function.update_of_ne hi1, Function.update_of_ne hi2]
                exact (hci i).trans (le_max_left _ _)
          refine hih.trans (max_le (hc_inf.trans (le_max_left _ _)) ?_)
          simp only [card_zero, max_le_iff]
          refine ⟨?_, zero_le⟩
          rcases eq_or_ne n 0 with rfl | hn
          · exact k.elim0
          · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
            exact ciSup_le hu'card
        · exact max_le le_rfl hcb
      · rw [mvVeblenFam_of_isMax_ne_zero u k hk₀ hkmax hk]
        refine (card_derivFamily_le hc_inf ?_ ?_ b).trans ?_
        · rw [cardinalMk_Iio, Cardinal.lift_lift, Cardinal.lift_le]
          exact hci k
        · intro x γ
          let u' := Function.update u k x.1
          have hlt' : toLex u' < toLex u := Pi.toLex_update_lt_self_iff.mpr x.2
          have hih := ih (toLex u') hlt' γ
          have hu'card : ∀ i : Fin n, (u' i).card ≤ c := by
            intro i
            rcases eq_or_ne i k with rfl | hi
            · simp only [u', Function.update_self]
              exact (card_le_card x.2.le).trans (hci i)
            · simp only [u', Function.update_of_ne hi]
              exact hci i
          refine hih.trans (max_le (hc_inf.trans (le_max_left _ _)) (max_le ?_ (le_max_right _ _)))
          rcases eq_or_ne n 0 with rfl | hn
          · exact k.elim0
          · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
            exact (ciSup_le hu'card).trans (le_max_left _ _)
        · exact max_le le_rfl hcb
    · push Not at h
      rw [mvVeblenFam_of_forall_eq_zero h]
      refine (card_opow_le ω b).trans ?_
      refine max_le (le_max_left _ _) (max_le ?_ hcb)
      simp

/-- Cardinality bound for `mvVeblen`: `(mvVeblen v).card ≤ max ℵ₀ (⨆ i : Fin n, (v i).card)`. -/
theorem card_mvVeblen_le {n : ℕ} (v : Fin n → Ordinal.{u}) :
    (mvVeblen v).card ≤ max ℵ₀ (⨆ i : Fin n, (v i).card) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [mvVeblen_def]
    refine (card_mvVeblenFam_le (Fin.init v) (v (Fin.last m))).trans ?_
    refine max_le (le_max_left _ _) (max_le ?_ ?_)
    · rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
        refine le_trans (ciSup_le fun i ↦ ?_) (le_max_right _ _)
        rw [Fin.init_def]
        exact le_ciSup (f := fun j : Fin (m + 1) ↦ (v j).card)
          (Set.finite_range _).bddAbove i.castSucc
    · exact (le_ciSup (f := fun j : Fin (m + 1) ↦ (v j).card) (Set.finite_range _).bddAbove
        (Fin.last m)).trans (le_max_right _ _)

/-- In particular, if all coordinates of `v : Fin n → Ordinal` are countable, then `mvVeblen v`
is countable (`(mvVeblen v).card ≤ ℵ₀`). -/
theorem card_mvVeblen_le_aleph0 {n : ℕ} {v : Fin n → Ordinal.{u}}
    (hv : ∀ i : Fin n, (v i).card ≤ ℵ₀) :
    (mvVeblen v).card ≤ ℵ₀ := by
  refine (card_mvVeblen_le v).trans (max_le (le_refl _) ?_)
  cases n with
  | zero => simp
  | succ m => exact ciSup_le hv

/-- If all coordinates of `v : Fin n → Ordinal` are strictly less than `ω₁`, then
`mvVeblen v < ω₁`. -/
theorem mvVeblen_lt_omega_one {n : ℕ} {v : Fin n → Ordinal.{u}}
    (hv : ∀ i : Fin n, v i < ω₁) :
    mvVeblen v < ω₁ := by
  rw [Cardinal.lt_omega_iff_card_lt, Cardinal.lt_aleph_one_iff]
  exact card_mvVeblen_le_aleph0 fun i ↦
    Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp (hv i))

/-- Countability bound for `mvVeblen` stated with `(ℵ_ 1).ord`. -/
theorem mvVeblen_lt_omega1 {n : ℕ} {v : Fin n → Ordinal.{u}}
    (hv : ∀ i : Fin n, v i < (ℵ_ (1 : Ordinal.{u})).ord) :
    mvVeblen v < (ℵ_ (1 : Ordinal.{u})).ord := by
  rw [Cardinal.ord_aleph]
  exact mvVeblen_lt_omega_one fun i ↦ by simpa only [Cardinal.ord_aleph] using hv i

/-! ### 4. The small Veblen ordinal (`Ordinal.smallVeblen`) and closure -/

/-- The small Veblen ordinal `Ordinal.smallVeblen` (`ϑ(Ω^ω)` / `sup_{n : ℕ} φ(1, 0, ..., 0)`),
defined as the supremum over all finite arities `n : ℕ` of the `n`-ary Veblen ordinal at the
indicator tuple `(1, 0, ..., 0)` of length `n + 1`. -/
@[pp_nodot]
noncomputable def smallVeblen : Ordinal.{u} :=
  ⨆ n : ℕ, mvVeblen (Fin.cons 1 (fun _ : Fin n ↦ (0 : Ordinal.{u})))

/-- Definitional unfolding of `Ordinal.smallVeblen`. -/
theorem smallVeblen_def :
    smallVeblen.{u} = ⨆ n : ℕ, mvVeblen (Fin.cons 1 (fun _ : Fin n ↦ (0 : Ordinal.{u}))) := by
  rfl

/-- Strict monotonicity in arity `n` of the indicator Veblen ordinals `mvVeblen (Fin.cons 1 0)`. -/
theorem mvVeblen_cons_one_zero_strictMono :
    StrictMono (fun n : ℕ ↦ mvVeblen (Fin.cons 1 (fun _ : Fin n ↦ (0 : Ordinal.{u})))) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [← mvVeblen_cons_zero]
  refine mvVeblen_lt_of_prefix_lt _ _ 0 (fun i hi ↦ absurd hi (Fin.not_lt_zero _))
    (by simp) (fun j hj ↦ ?_)
  cases j using Fin.cases with
  | zero => exact absurd hj (lt_irrefl _)
  | succ r =>
    cases r using Fin.cases with
    | zero =>
      simp only [Fin.cons_succ, Fin.cons_zero]
      let z : Fin (n + 2) → Ordinal.{u} := 0
      have hz : mvVeblen z = 1 := mvVeblen_zero_tuple
      rw [← hz]
      refine mvVeblen_lt_of_prefix_lt _ _ 0 (fun i hi ↦ absurd hi (Fin.not_lt_zero _))
        (by simp [z]) (fun i _ ↦ by simp [z, mvVeblen_pos])
    | succ s =>
      simp only [Fin.cons_succ]
      exact mvVeblen_pos _

/-- Every finite-arity indicator Veblen ordinal `mvVeblen (Fin.cons 1 0)` is strictly bounded below
by `smallVeblen`. -/
theorem mvVeblen_cons_one_zero_lt_smallVeblen (n : ℕ) :
    mvVeblen (Fin.cons 1 (fun _ : Fin n ↦ (0 : Ordinal.{u}))) < smallVeblen.{u} :=
  (mvVeblen_cons_one_zero_strictMono (Nat.lt_succ_self n)).trans_le
    (Ordinal.le_iSup (fun m : ℕ ↦ mvVeblen (Fin.cons 1 (fun _ : Fin m ↦ (0 : Ordinal.{u}))))
      (n + 1))

/-- Strict lower bound `Γ₀ < smallVeblen`. -/
theorem gamma0_lt_smallVeblen : Γ₀ < smallVeblen.{u} := by
  have hΓ : (Γ₀ : Ordinal.{u}) = mvVeblen (Fin.cons 1 (fun _ : Fin 2 ↦ (0 : Ordinal.{u}))) := by
    rw [← mvVeblen_one_zero_zero]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hΓ]
  exact mvVeblen_cons_one_zero_lt_smallVeblen 2

/-- The binary finite-level Veblen limit `⨆ n : ℕ, veblen n 0` is strictly below `smallVeblen`. -/
theorem iSup_veblen_nat_zero_lt_smallVeblen :
    (⨆ n : ℕ, veblen (n : Ordinal.{u}) 0) < smallVeblen.{u} := by
  refine (Ordinal.iSup_le fun n ↦ ?_).trans_lt gamma0_lt_smallVeblen
  calc veblen (n : Ordinal.{u}) 0
      ≤ veblen Γ₀ 0 :=
        veblen_zero_strictMono.monotone ((natCast_lt_omega0 n).le.trans (omega0_lt_gamma 0).le)
    _ = Γ₀ := veblen_gamma_zero 0

/-- Closure of `smallVeblen` under every finite-arity Veblen function `mvVeblen`: if every
coordinate of `v : Fin m → Ordinal` satisfies `v i < smallVeblen`, then
`mvVeblen v < smallVeblen`. -/
theorem mvVeblen_lt_smallVeblen {m : ℕ} {v : Fin m → Ordinal.{u}}
    (hv : ∀ i : Fin m, v i < smallVeblen.{u}) :
    mvVeblen v < smallVeblen.{u} := by
  have hbound : ∃ n : ℕ, ∀ i : Fin m,
      v i < mvVeblen (Fin.cons 1 (fun _ : Fin n ↦ (0 : Ordinal.{u}))) := by
    have hfin : ∀ i : Fin m, ∃ n : ℕ,
        v i < mvVeblen (Fin.cons 1 (fun _ : Fin n ↦ (0 : Ordinal.{u}))) := fun i ↦ by
      have hi := hv i
      rw [smallVeblen_def] at hi
      exact (Ordinal.lt_iSup_iff).mp hi
    choose f hf using hfin
    refine ⟨Finset.univ.sup f, fun i ↦ ?_⟩
    exact (hf i).trans_le (mvVeblen_cons_one_zero_strictMono.monotone
      (Finset.le_sup (f := f) (Finset.mem_univ i)))
  obtain ⟨n, hn⟩ := hbound
  let k := max m (n + 1)
  have hpad : (k - m) + m = k := Nat.sub_add_cancel (le_max_left m (n + 1))
  let v' : Fin k → Ordinal.{u} :=
    (Fin.append (fun _ : Fin (k - m) ↦ (0 : Ordinal.{u})) v) ∘ Fin.cast hpad.symm
  have hv'_eq : mvVeblen v' = mvVeblen v := by
    rw [mvVeblen_cast, mvVeblen_append_zero]
  let w : Fin (k + 1) → Ordinal.{u} := Fin.cons 1 (fun _ : Fin k ↦ (0 : Ordinal.{u}))
  have hw_lt : mvVeblen (Fin.cons 0 v') < mvVeblen w := by
    refine mvVeblen_lt_of_prefix_lt w (Fin.cons 0 v') 0
      (fun i hi ↦ absurd hi (Fin.not_lt_zero _))
      (by simp [w])
      (fun j hj ↦ ?_)
    cases j using Fin.cases with
    | zero => exact absurd hj (lt_irrefl _)
    | succ r =>
      simp only [Fin.cons_succ, v', Function.comp_apply]
      refine Fin.addCases (m := k - m) (n := m)
        (motive := fun x ↦ Fin.append (fun _ : Fin (k - m) ↦ (0 : Ordinal.{u})) v x < mvVeblen w)
        (fun i ↦ ?_) (fun idx ↦ ?_) (Fin.cast hpad.symm r)
      · rw [Fin.append_left]
        exact mvVeblen_pos w
      · rw [Fin.append_right]
        have hlt_w :
            mvVeblen (Fin.cons 1 (fun _ : Fin n ↦ (0 : Ordinal.{u}))) ≤ mvVeblen w :=
          mvVeblen_cons_one_zero_strictMono.monotone
            ((Nat.le_succ n).trans (le_max_right m (n + 1)))
        exact (hn idx).trans_le hlt_w
  rw [mvVeblen_cons_zero, hv'_eq] at hw_lt
  exact hw_lt.trans (mvVeblen_cons_one_zero_lt_smallVeblen k)

/-- An ordinal `γ` is *multivariate-Veblen-closed* if `0 < γ` and `γ` is closed under `mvVeblen` of
every finite arity `m : ℕ`. -/
def IsMvVeblenClosed (γ : Ordinal.{u}) : Prop :=
  0 < γ ∧ ∀ {m : ℕ} (v : Fin m → Ordinal.{u}), (∀ i : Fin m, v i < γ) → mvVeblen v < γ

/-- Definitional unfolding of `Ordinal.IsMvVeblenClosed`. -/
lemma isMvVeblenClosed_def (γ : Ordinal.{u}) :
    IsMvVeblenClosed γ =
      (0 < γ ∧ ∀ {m : ℕ} (v : Fin m → Ordinal.{u}), (∀ i : Fin m, v i < γ) → mvVeblen v < γ) := by
  rfl

/-- Logical equivalence unfolding `Ordinal.IsMvVeblenClosed`. -/
@[simp, grind =]
theorem isMvVeblenClosed_iff {γ : Ordinal.{u}} :
    IsMvVeblenClosed γ ↔
      0 < γ ∧ ∀ {m : ℕ} (v : Fin m → Ordinal.{u}), (∀ i : Fin m, v i < γ) → mvVeblen v < γ := by
  rfl

/-- The small Veblen ordinal is multivariate-Veblen-closed. -/
theorem isMvVeblenClosed_smallVeblen : IsMvVeblenClosed smallVeblen.{u} :=
  ⟨(mvVeblen_pos _).trans (mvVeblen_cons_one_zero_lt_smallVeblen 0),
    fun _ hv ↦ mvVeblen_lt_smallVeblen hv⟩

/-- The small Veblen ordinal is the least multivariate-Veblen-closed ordinal. -/
theorem isLeast_isMvVeblenClosed_smallVeblen :
    IsLeast {γ : Ordinal.{u} | IsMvVeblenClosed γ} smallVeblen.{u} := by
  refine ⟨isMvVeblenClosed_smallVeblen, fun γ ⟨hγ0, hclosed⟩ ↦ ?_⟩
  have hγ1 : (1 : Ordinal.{u}) < γ := by
    simpa only [mvVeblen_fin_zero] using hclosed (0 : Fin 0 → Ordinal.{u}) (fun i ↦ i.elim0)
  rw [smallVeblen_def]
  refine Ordinal.iSup_le fun n ↦ (hclosed _ fun i ↦ ?_).le
  cases i using Fin.cases with
  | zero => exact hγ1
  | succ _ => exact hγ0

/-- The Feferman–Schütte ordinal `Γ₀` is not closed under all finite-arity Veblen functions. -/
theorem not_isMvVeblenClosed_gamma_zero : ¬ IsMvVeblenClosed (Γ₀ : Ordinal.{u}) :=
  fun h ↦ gamma0_lt_smallVeblen.not_ge (isLeast_isMvVeblenClosed_smallVeblen.2 h)

/-- The cardinality of the small Veblen ordinal is `ℵ₀`. -/
@[simp, grind =]
theorem card_smallVeblen : smallVeblen.{u}.card = ℵ₀ := by
  apply le_antisymm
  · rw [smallVeblen_def]
    refine card_iSup_le_lift (ι := ℕ) (c := ℵ₀) ?_ fun n ↦ ?_
    · rw [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_aleph0]
    · exact card_mvVeblen_le_aleph0 fun i ↦ by
        cases i using Fin.cases <;> simp
  · have hω : ω < smallVeblen.{u} := by
      have h0 : mvVeblen (Fin.cons 1 (fun _ : Fin 0 ↦ (0 : Ordinal.{u}))) = ω := by
        have hEq : Fin.cons 1 (fun _ : Fin 0 ↦ (0 : Ordinal.{u})) = ![1] := by
          ext i; fin_cases i; rfl
        rw [hEq, mvVeblen_singleton, opow_one]
      exact h0 ▸ mvVeblen_cons_one_zero_lt_smallVeblen 0
    exact aleph0_le_card.mpr hω.le

/-- Countability of the small Veblen ordinal (`smallVeblen < ω₁`). -/
theorem smallVeblen_lt_omega_one : smallVeblen.{u} < ω₁ := by
  rw [Cardinal.lt_omega_iff_card_lt, card_smallVeblen]
  exact Cardinal.aleph0_lt_aleph_one

/-- Countability of the small Veblen ordinal stated with `(ℵ_ 1).ord`. -/
theorem smallVeblen_lt_omega1 : smallVeblen.{u} < (ℵ_ (1 : Ordinal.{u})).ord := by
  rw [Cardinal.ord_aleph]
  exact smallVeblen_lt_omega_one

end SmallVeblen

end Ordinal
