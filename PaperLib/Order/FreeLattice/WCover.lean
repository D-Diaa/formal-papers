module

public import PaperLib.Order.FreeLattice.Canonical
public import PaperLib.Order.FreeLattice.FinitelyPresented

import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Day's `W`-Cover Construction, Projectivity, and Finite-Bounded Approximation

Formalizes product interval doubling (`Lattice.IntervalDoubling.prodOrderIso`), a refutation under
standard Lean axioms of
the unrestricted `W`-cover specification `PaperLib.Lattice.IsWCover` on `FD(3)`
(`Lattice.not_exists_isWCover_freeDistribThree`), Day's iterated `(W)`-failure doubling cover and
repaired projectivity characterization (`Lattice.IsBoundedWCover`,
`Lattice.exists_dayCover_of_finite`,
`Lattice.finite_isBoundedLattice_iff_exists_boundedWCover_projective`,
`Lattice.isProjectiveLattice_of_isBoundedWCover_of_isBoundedLattice`), residual finite-boundedness
of free lattices (`FreeLattice.exists_finite_bounded_quotient_separating`), and finite-bounded
quotient separation for projective images of `PaperLib.PDL.FP S`
(`PDL.FP.exists_finite_bounded_quotient_of_hom_projective`,
`PDL.FP.exists_projective_quotient_finite_bounded`).

## Main declarations

- `Lattice.IntervalDoubling.prodOrderIso`, `Lattice.IntervalDoubling.prodOrderIso_proj`
- `Lattice.not_exists_isWCover_freeDistribThree`
- `Lattice.IsBoundedWCover`, `Lattice.isBoundedWCover_def`,
  `Lattice.exists_dayCover_of_finite`,
  `Lattice.isProjectiveLattice_of_isBoundedWCover_of_isBoundedLattice`,
  `Lattice.finite_isBoundedLattice_iff_exists_boundedWCover_projective`
- `FreeLattice.exists_finite_bounded_quotient_separating`,
  `PDL.FP.exists_finite_bounded_quotient_of_hom_projective`,
  `PDL.FP.exists_projective_quotient_finite_bounded`
- `Lattice.bool_exists_boundedWCover_projective`,
  `Lattice.diamondM3_not_exists_boundedWCover_projective`
-/

@[expose] public section

namespace Lattice

/-! ### Section 1: Product Interval Doubling Isomorphism -/

section ProdDoubling

/-- Product isomorphism `(L × M)[(⊥, a), (⊤, b)] ≃o L × M[a, b]` for bounded `L`. -/
def IntervalDoubling.prodOrderIso {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M]
    (a b : M) : IntervalDoubling (L × M) (⊥, a) (⊤, b) ≃o L × IntervalDoubling M a b where
  toFun p := match p with
    | .outside (x, y) hy =>
      (x, IntervalDoubling.outside y fun h ↦ hy ⟨⟨bot_le, h.1⟩, le_top, h.2⟩)
    | .inIcc (x, y) hy j => (x, IntervalDoubling.inIcc y ⟨hy.1.2, hy.2.2⟩ j)
  invFun q := match q.2 with
    | .outside y hy => IntervalDoubling.outside (q.1, y) fun h ↦ hy ⟨h.1.2, h.2.2⟩
    | .inIcc y hy j => IntervalDoubling.inIcc (q.1, y) ⟨⟨bot_le, hy.1⟩, le_top, hy.2⟩ j
  left_inv p := by
    cases p with
    | outside xy _ => cases xy; rfl
    | inIcc xy _ _ => cases xy; rfl
  right_inv q := by rcases q with ⟨x, y⟩; cases y <;> rfl
  map_rel_iff' {p q} := by
    cases p with
    | outside xy₁ _ =>
      rcases xy₁ with ⟨x₁, y₁⟩
      cases q with
      | outside xy₂ _ => rcases xy₂ with ⟨x₂, y₂⟩; rfl
      | inIcc xy₂ _ _ => rcases xy₂ with ⟨x₂, y₂⟩; rfl
    | inIcc xy₁ h₁ i =>
      rcases xy₁ with ⟨x₁, y₁⟩
      cases q with
      | outside xy₂ _ => rcases xy₂ with ⟨x₂, y₂⟩; rfl
      | inIcc xy₂ h₂ j =>
        rcases xy₂ with ⟨x₂, y₂⟩
        change (x₁ ≤ x₂ ∧ (y₁ ≤ y₂ ∧ i ≤ j)) ↔ (x₁ ≤ x₂ ∧ y₁ ≤ y₂) ∧ i ≤ j
        simp only [and_assoc]

/-- Projection of `prodOrderIso a b p` recovers `p.val` in `L × M`. -/
@[simp]
lemma IntervalDoubling.prodOrderIso_proj {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M]
    (a b : M) (p : IntervalDoubling (L × M) (⊥, a) (⊤, b)) :
    ((IntervalDoubling.prodOrderIso a b p).1, (IntervalDoubling.prodOrderIso a b p).2.val) =
      p.val := by
  cases p with
  | outside xy _ => cases xy; rfl
  | inIcc xy _ _ => cases xy; rfl

end ProdDoubling

/-! ### Section 2: Refutation of Unrestricted `IsWCover` on `FD(3)` -/

section FreeDistribAndRefutation

private def freeDistribEval {X : Type*} (v : X → Bool) :
    LatticeHom (FreeDistribLattice X) Bool where
  toFun p := p.1 v
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

private lemma freeDistrib_gen_indep_pullback {X L : Type*} [Lattice L]
    (f : LatticeHom L (FreeDistribLattice X)) (g : X → L)
    (hfg : ∀ x : X, f (g x) = FreeDistribLattice.of x) :
    Function.Injective g ∧ Lattice.IsIndependent L (Set.range g) := by
  classical
  have hginj : Function.Injective g := fun x y hxy ↦
    FreeDistribLattice.of_injective (by rw [← hfg x, ← hfg y, hxy])
  refine ⟨hginj, (Lattice.isIndependent_range_iff hginj).mpr fun i T hT hi ↦ ⟨?_, ?_⟩⟩
  · intro hle
    let e := (freeDistribEval (X := X) fun k ↦ decide (k = i)).comp f
    have h1 : e (g i) ≤ T.sup' hT (⇑e ∘ g) := by
      rw [← map_finset_sup']; exact OrderHomClass.mono e hle
    have hL : e (g i) = true := by simp [e, freeDistribEval, hfg i]
    have hR : T.sup' hT (⇑e ∘ g) ≤ false := Finset.sup'_le hT _ fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [e, freeDistribEval, hfg j, hji]
    exact Bool.false_ne_true (hL ▸ le_antisymm (h1.trans hR) (Bool.false_le _)).symm
  · intro hle
    let e := (freeDistribEval (X := X) fun k ↦ decide (k ≠ i)).comp f
    have h1 : T.inf' hT (⇑e ∘ g) ≤ e (g i) := by
      rw [← map_finset_inf']; exact OrderHomClass.mono e hle
    have hR : e (g i) = false := by simp [e, freeDistribEval, hfg i]
    have hL : true ≤ T.inf' hT (⇑e ∘ g) := Finset.le_inf' hT _ fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [e, freeDistribEval, hfg j, hji]
    exact Bool.false_ne_true (hR ▸ le_antisymm (Bool.le_true _) (hL.trans h1))

private lemma freeDistrib_fromFree_eq_gen_iff {X : Type*} (i : X) (w : FreeLattice X) :
    FreeLattice.toFreeDistrib w = FreeDistribLattice.of i ↔ w = FreeLattice.of i := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  let e1 := (freeDistribEval (X := X) fun j ↦ decide (j = i)).comp FreeLattice.toFreeDistrib
  let e2 := (freeDistribEval (X := X) fun j ↦ decide (j ≠ i)).comp FreeLattice.toFreeDistrib
  have h1 : ∀ t : LatticeTerm X, e1 (FreeLattice.mk t) = true →
      FreeLattice.of i ≤ FreeLattice.mk t := fun t ↦ by
    induction t with
    | var j =>
      intro hv; change decide (j = i) = true at hv; rw [decide_eq_true_eq] at hv; subst hv; rfl
    | sup _ _ ihs iht =>
      intro hv; rw [FreeLattice.mk_sup] at hv ⊢; rw [map_sup] at hv
      exact ((Bool.or_eq_true _ _).mp hv).elim (fun hs ↦ (ihs hs).trans le_sup_left)
        (fun ht ↦ (iht ht).trans le_sup_right)
    | inf _ _ ihs iht =>
      intro hv; rw [FreeLattice.mk_inf] at hv ⊢; rw [map_inf] at hv
      have ⟨hs, ht⟩ := (Bool.and_eq_true _ _).mp hv; exact le_inf (ihs hs) (iht ht)
  have h2 : ∀ t : LatticeTerm X, e2 (FreeLattice.mk t) = false →
      FreeLattice.mk t ≤ FreeLattice.of i := fun t ↦ by
    induction t with
    | var j =>
      intro hv; change decide (j ≠ i) = false at hv
      rw [decide_eq_false_iff_not, not_not] at hv; subst hv; rfl
    | sup _ _ ihs iht =>
      intro hv; rw [FreeLattice.mk_sup] at hv ⊢; rw [map_sup] at hv
      have ⟨hs, ht⟩ := Bool.or_eq_false_iff.mp hv; exact sup_le (ihs hs) (iht ht)
    | inf _ _ ihs iht =>
      intro hv; rw [FreeLattice.mk_inf] at hv ⊢; rw [map_inf] at hv
      exact (Bool.and_eq_false_iff.mp hv).elim (fun hs ↦ inf_le_left.trans (ihs hs))
        (fun ht ↦ inf_le_right.trans (iht ht))
  exact FreeLattice.ind (fun t ht ↦
    le_antisymm (h2 t (by simp [e2, freeDistribEval, ht]))
      (h1 t (by simp [e1, freeDistribEval, ht]))) w h

private def splitTerms : List Bool → ℕ × LatticeTerm ℕ × LatticeTerm ℕ
  | [] => (2, .inf (.var 0) (.var 1), .sup (.var 0) (.var 1))
  | b :: bs =>
    let (n, lo, hi) := splitTerms bs
    let mid := LatticeTerm.sup lo (LatticeTerm.inf hi (.var n))
    if b then (n + 1, mid, hi) else (n + 1, lo, mid)

private lemma lift_eq_of_vars_lt {n : ℕ} (c : FreeLattice ℕ) (t : LatticeTerm ℕ)
    (ht : ∀ k ∈ t.vars, k < n) :
    FreeLattice.lift (fun k ↦ if k = n then c else FreeLattice.of k) (FreeLattice.mk t) =
      FreeLattice.mk t := by
  induction t with
  | var k =>
    have hne : k ≠ n := Nat.ne_of_lt (ht k (Finset.mem_singleton_self k))
    change (if k = n then c else FreeLattice.of k) = FreeLattice.of k; simp [hne]
  | sup _ _ ihs iht =>
    rw [FreeLattice.mk_sup, map_sup, ihs (fun k hk ↦ ht k (Finset.mem_union_left _ hk)),
      iht (fun k hk ↦ ht k (Finset.mem_union_right _ hk))]
  | inf _ _ ihs iht =>
    rw [FreeLattice.mk_inf, map_inf, ihs (fun k hk ↦ ht k (Finset.mem_union_left _ hk)),
      iht (fun k hk ↦ ht k (Finset.mem_union_right _ hk))]

private lemma splitTerms_spec (bs : List Bool) :
    let r := splitTerms bs
    (∀ k ∈ r.2.1.vars, k < r.1) ∧ (∀ k ∈ r.2.2.vars, k < r.1) ∧
      FreeLattice.mk r.2.1 < FreeLattice.mk r.2.2 := by
  induction bs with
  | nil =>
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · dsimp only [splitTerms] at hk ⊢
      simp only [LatticeTerm.vars_inf, LatticeTerm.vars_var, Finset.mem_union,
        Finset.mem_singleton] at hk; omega
    · dsimp only [splitTerms] at hk ⊢
      simp only [LatticeTerm.vars_sup, LatticeTerm.vars_var, Finset.mem_union,
        Finset.mem_singleton] at hk; omega
    · change FreeLattice.of 0 ⊓ FreeLattice.of 1 < FreeLattice.of 0 ⊔ FreeLattice.of 1
      refine lt_of_le_of_ne (inf_le_left.trans le_sup_left) fun heq ↦ ?_
      have h01 : (FreeLattice.of 0 : FreeLattice ℕ) ≤ FreeLattice.of 1 :=
        le_sup_left.trans (heq.symm.le.trans inf_le_right)
      have := FreeLattice.of_le_of_iff.mp h01; omega
  | cons b bs ih =>
    rcases ih with ⟨hlo, hhi, hlt⟩
    set n := (splitTerms bs).1; set lo := (splitTerms bs).2.1; set hi := (splitTerms bs).2.2
    set mid := LatticeTerm.sup lo (LatticeTerm.inf hi (.var n))
    have hmid_eval : ∀ c : FreeLattice ℕ,
        FreeLattice.lift (fun k ↦ if k = n then c else FreeLattice.of k) (FreeLattice.mk mid) =
          FreeLattice.mk lo ⊔ (FreeLattice.mk hi ⊓ c) := fun c ↦ by
      have hvn : FreeLattice.lift (fun k ↦ if k = n then c else FreeLattice.of k)
          (FreeLattice.mk (.var n)) = c := by change (if n = n then c else _) = c; simp
      simp only [mid, FreeLattice.mk_sup, FreeLattice.mk_inf, map_sup, map_inf, hvn,
        lift_eq_of_vars_lt _ lo hlo, lift_eq_of_vars_lt _ hi hhi]
    have hmid_gt : FreeLattice.mk lo < FreeLattice.mk mid := by
      refine lt_of_le_of_ne (by rw [FreeLattice.mk_sup]; exact le_sup_left) fun heq ↦ ?_
      have h1 := OrderHomClass.mono
        (FreeLattice.lift fun k ↦ if k = n then FreeLattice.mk hi else FreeLattice.of k) heq.ge
      rw [hmid_eval, lift_eq_of_vars_lt _ lo hlo, inf_idem, sup_eq_right.mpr hlt.le] at h1
      exact hlt.not_ge h1
    have hmid_lt : FreeLattice.mk mid < FreeLattice.mk hi := by
      refine lt_of_le_of_ne (by
        rw [FreeLattice.mk_sup, FreeLattice.mk_inf]; exact sup_le hlt.le inf_le_left) fun heq ↦ ?_
      have h1 := OrderHomClass.mono
        (FreeLattice.lift fun k ↦ if k = n then FreeLattice.mk lo else FreeLattice.of k) heq.ge
      rw [hmid_eval, lift_eq_of_vars_lt _ hi hhi, inf_eq_right.mpr hlt.le, sup_idem] at h1
      exact hlt.not_ge h1
    have hmid_vars : ∀ k ∈ mid.vars, k < n + 1 := fun k hk ↦ by
      simp only [mid, LatticeTerm.vars_sup, LatticeTerm.vars_inf, LatticeTerm.vars_var,
        Finset.mem_union, Finset.mem_singleton] at hk
      rcases hk with h | h | rfl
      · exact Nat.lt_succ_of_lt (hlo k h)
      · exact Nat.lt_succ_of_lt (hhi k h)
      · exact Nat.lt_succ_self n
    cases b with
    | false =>
      simp only [splitTerms, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun k hk ↦ Nat.lt_succ_of_lt (hlo k hk), hmid_vars, hmid_gt⟩
    | true =>
      simp only [splitTerms, ↓reduceIte]
      exact ⟨hmid_vars, fun k hk ↦ Nat.lt_succ_of_lt (hhi k hk), hmid_lt⟩

private def prefixList (σ : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 => σ k :: prefixList σ k

private lemma splitTerms_prefix_mono (σ : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    FreeLattice.mk (splitTerms (prefixList σ m)).2.1 ≤
        FreeLattice.mk (splitTerms (prefixList σ n)).2.1 ∧
      FreeLattice.mk (splitTerms (prefixList σ n)).2.2 ≤
        FreeLattice.mk (splitTerms (prefixList σ m)).2.2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step k _ ih =>
    have hlt := (splitTerms_spec (prefixList σ k)).2.2
    cases hσ : σ k with
    | false =>
      refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
      · simp only [prefixList, hσ, splitTerms, Bool.false_eq_true, ↓reduceIte]; exact le_rfl
      · simp only [prefixList, hσ, splitTerms, Bool.false_eq_true, ↓reduceIte,
          FreeLattice.mk_sup, FreeLattice.mk_inf]; exact sup_le hlt.le inf_le_left
    | true =>
      refine ⟨ih.1.trans ?_, le_trans ?_ ih.2⟩
      · simp only [prefixList, hσ, splitTerms, ↓reduceIte, FreeLattice.mk_sup]; exact le_sup_left
      · simp only [prefixList, hσ, splitTerms, ↓reduceIte]; exact le_rfl

private def encodeTerm {X : Type*} (encX : X → ℕ) : LatticeTerm X → ℕ
  | .var x => 3 * encX x
  | .sup s t => 3 * Nat.pair (encodeTerm encX s) (encodeTerm encX t) + 1
  | .inf s t => 3 * Nat.pair (encodeTerm encX s) (encodeTerm encX t) + 2

private lemma encodeTerm_injective {X : Type*} {encX : X → ℕ} (henc : Function.Injective encX) :
    Function.Injective (encodeTerm encX) := by
  intro s; induction s with
  | var x =>
    intro t h; cases t <;> simp only [encodeTerm] at h
    · exact congrArg LatticeTerm.var (henc (by omega))
    · omega
    · omega
  | sup s₁ s₂ ih₁ ih₂ =>
    intro t h; cases t with
    | sup t₁ t₂ =>
      simp only [encodeTerm] at h
      have hp : Nat.pair (encodeTerm encX s₁) (encodeTerm encX s₂) =
          Nat.pair (encodeTerm encX t₁) (encodeTerm encX t₂) := by omega
      rw [ih₁ (by simpa using congrArg (fun k ↦ (Nat.unpair k).1) hp),
        ih₂ (by simpa using congrArg (fun k ↦ (Nat.unpair k).2) hp)]
    | _ => simp only [encodeTerm] at h; omega
  | inf s₁ s₂ ih₁ ih₂ =>
    intro t h; cases t with
    | inf t₁ t₂ =>
      simp only [encodeTerm] at h
      have hp : Nat.pair (encodeTerm encX s₁) (encodeTerm encX s₂) =
          Nat.pair (encodeTerm encX t₁) (encodeTerm encX t₂) := by omega
      rw [ih₁ (by simpa using congrArg (fun k ↦ (Nat.unpair k).1) hp),
        ih₂ (by simpa using congrArg (fun k ↦ (Nat.unpair k).2) hp)]
    | _ => simp only [encodeTerm] at h; omega

private lemma exists_unfilled_cut_finThree :
    ∃ τ : ℕ → Bool, ∀ z : FreeLattice (Fin 3),
      ¬ ∀ m : ℕ,
        FreeLattice.natToFinThree
            (FreeLattice.mk (splitTerms (prefixList (fun k ↦ τ (k / 2)) m)).2.1) ≤ z ∧
          z ≤ FreeLattice.natToFinThree
            (FreeLattice.mk (splitTerms (prefixList (fun k ↦ τ (k / 2)) m)).2.2) := by
  classical
  by_contra hall; push Not at hall
  choose z hz using hall
  have hz_inj : Function.Injective z := by
    intro τ₁ τ₂ heq; by_contra hne
    have hex : ∃ k : ℕ, τ₁ k ≠ τ₂ k := Function.ne_iff.mp hne
    let k := Nat.find hex
    have hk_ne : τ₁ k ≠ τ₂ k := Nat.find_spec hex
    have hk_eq : ∀ j < k, τ₁ j = τ₂ j := fun j hj ↦ by_contra fun h ↦ Nat.find_min hex hj h
    have hpre : prefixList (fun m ↦ τ₁ (m / 2)) (2 * k) =
        prefixList (fun m ↦ τ₂ (m / 2)) (2 * k) := by
      suffices ∀ r ≤ 2 * k, prefixList (fun m ↦ τ₁ (m / 2)) r =
          prefixList (fun m ↦ τ₂ (m / 2)) r from this (2 * k) le_rfl
      intro r hr; induction r with
      | zero => rfl
      | succ r ih => simp only [prefixList, ih (by omega), hk_eq (r / 2) (by omega)]
    set bs := prefixList (fun m ↦ τ₁ (m / 2)) (2 * k)
    have hstep : ∀ (τ : ℕ → Bool), prefixList (fun m ↦ τ (m / 2)) (2 * k) = bs →
        prefixList (fun m ↦ τ (m / 2)) (2 * k + 2) = τ k :: τ k :: bs := fun τ hτ ↦ by
      change τ ((2 * k + 1) / 2) :: τ ((2 * k) / 2) :: prefixList (fun m ↦ τ (m / 2)) (2 * k) = _
      rw [hτ, show (2 * k + 1) / 2 = k by omega, show (2 * k) / 2 = k by omega]
    have h1 := hstep τ₁ rfl; have h2 := hstep τ₂ hpre.symm
    have hcontra : ∀ {σ₁ σ₂ : ℕ → Bool},
        prefixList (fun m ↦ σ₁ (m / 2)) (2 * k + 2) = false :: false :: bs →
        prefixList (fun m ↦ σ₂ (m / 2)) (2 * k + 2) = true :: true :: bs →
        z σ₁ = z σ₂ → False := fun {σ₁ σ₂} hs₁ hs₂ hz_eq ↦ by
      have hle1 : z σ₁ ≤ FreeLattice.natToFinThree
          (FreeLattice.mk (splitTerms (false :: false :: bs)).2.2) := by
        simpa [hs₁] using (hz σ₁ (2 * k + 2)).2
      have hle2 : FreeLattice.natToFinThree
          (FreeLattice.mk (splitTerms (true :: true :: bs)).2.1) ≤ z σ₂ := by
        simpa [hs₂] using (hz σ₂ (2 * k + 2)).1
      have htrans := (FreeLattice.natToFinThree_le_iff _ _).mp (hle2.trans (hz_eq ▸ hle1))
      have hlt_l : FreeLattice.mk (splitTerms (false :: false :: bs)).2.2 <
          FreeLattice.mk (splitTerms (false :: bs)).2.2 :=
        (splitTerms_spec (true :: false :: bs)).2.2
      have hlt_r : FreeLattice.mk (splitTerms (true :: bs)).2.1 <
          FreeLattice.mk (splitTerms (true :: true :: bs)).2.1 :=
        (splitTerms_spec (false :: true :: bs)).2.2
      have heq_mid : FreeLattice.mk (splitTerms (false :: bs)).2.2 =
          FreeLattice.mk (splitTerms (true :: bs)).2.1 := rfl
      exact (hlt_l.trans (heq_mid ▸ hlt_r)).not_ge htrans
    cases hτ₁ : τ₁ k <;> cases hτ₂ : τ₂ k
    · exact hk_ne (hτ₁.trans hτ₂.symm)
    · rw [hτ₁] at h1; rw [hτ₂] at h2; exact hcontra h1 h2 heq
    · rw [hτ₁] at h1; rw [hτ₂] at h2; exact hcontra h2 h1 heq.symm
    · exact hk_ne (hτ₁.trans hτ₂.symm)
  have hrep_ex : ∀ w : FreeLattice (Fin 3), ∃ t : LatticeTerm (Fin 3), FreeLattice.mk t = w :=
    fun w ↦ FreeLattice.ind (fun t ↦ ⟨t, rfl⟩) w
  choose rep hrep using hrep_ex
  let g : (ℕ → Bool) → ℕ := fun τ ↦ encodeTerm Fin.val (rep (z τ))
  have hg_inj : Function.Injective g := fun τ₁ τ₂ h ↦
    hz_inj (by rw [← hrep (z τ₁), ← hrep (z τ₂), encodeTerm_injective Fin.val_injective h])
  let diag : ℕ → Bool := fun n ↦
    if h : ∃ τ : ℕ → Bool, g τ = n then !(Classical.choose h n) else false
  have hdiag : diag (g diag) = !(diag (g diag)) := by
    have hex : ∃ τ : ℕ → Bool, g τ = g diag := ⟨diag, rfl⟩
    have hch : Classical.choose hex = diag := hg_inj (Classical.choose_spec hex)
    have hstep : diag (g diag) = !(Classical.choose hex (g diag)) := by
      change (if h : ∃ τ, g τ = g diag then !Classical.choose h (g diag) else false) = _
      split_ifs; rfl
    exact hstep.trans (congrArg (fun f : ℕ → Bool ↦ !(f (g diag))) hch)
  cases h : diag (g diag) <;> simp [h] at hdiag

private lemma germ_satisfiesWhitman {L : Type*} [Lattice L] (hW : SatisfiesWhitman L)
    (U : Ultrafilter ℕ) : SatisfiesWhitman (Filter.Germ (U : Filter ℕ) L) := fun a b c d ↦
  Filter.Germ.inductionOn a fun fa ↦ Filter.Germ.inductionOn b fun fb ↦
    Filter.Germ.inductionOn c fun fc ↦ Filter.Germ.inductionOn d fun fd hle ↦ by
      have hsub : {n : ℕ | fa n ⊓ fb n ≤ fc n ⊔ fd n} ⊆
          ({n | fa n ≤ fc n ⊔ fd n} ∪ {n | fb n ≤ fc n ⊔ fd n}) ∪
          ({n | fa n ⊓ fb n ≤ fc n} ∪ {n | fa n ⊓ fb n ≤ fd n}) := fun n hn ↦ by
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        rcases hW (fa n) (fb n) (fc n) (fd n) hn with h | h | h | h <;> tauto
      rcases U.union_mem_iff.mp (Filter.mem_of_superset hle hsub) with h12 | h34
      · rcases U.union_mem_iff.mp h12 with h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h)]
      · rcases U.union_mem_iff.mp h34 with h | h <;>
          [exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))]

private noncomputable def germMapFinite {K L : Type*} [Lattice K] [Lattice L] [Finite L]
    (U : Ultrafilter ℕ) (f : LatticeHom K L) :
    LatticeHom (Filter.Germ (U : Filter ℕ) K) L := by
  classical
  have hex : ∀ x : ℕ → K, ∃ v : L, ∀ᶠ n in (U : Filter ℕ), f (x n) = v := fun x ↦
    (Ultrafilter.eventually_exists_iff (f := U) (P := fun v n ↦ f (x n) = v)).mp
      (Filter.Eventually.of_forall fun n ↦ ⟨f (x n), rfl⟩)
  let gFun : Filter.Germ (U : Filter ℕ) K → L := fun q ↦ Filter.Germ.liftOn q
    (fun x ↦ Classical.choose (hex x)) (fun x y hxy ↦ by
      obtain ⟨n, hn, hxn, hyn⟩ := Filter.Eventually.exists
        (hxy.and ((Classical.choose_spec (hex x)).and (Classical.choose_spec (hex y))))
      dsimp only; rw [← hxn, hn, hyn])
  have hg_ev : ∀ x : ℕ → K, ∀ᶠ n in (U : Filter ℕ), f (x n) = gFun (Filter.Germ.ofFun x) :=
    fun x ↦ Classical.choose_spec (hex x)
  exact
    { toFun := gFun
      map_sup' := fun a b ↦ Filter.Germ.inductionOn₂ a b fun x y ↦ by
        obtain ⟨n, h1, h2, h3⟩ := Filter.Eventually.exists
          ((hg_ev x).and ((hg_ev y).and (hg_ev (fun n ↦ x n ⊔ y n))))
        change gFun (Filter.Germ.ofFun (fun n ↦ x n ⊔ y n)) = _; rw [← h3, map_sup, h1, h2]
      map_inf' := fun a b ↦ Filter.Germ.inductionOn₂ a b fun x y ↦ by
        obtain ⟨n, h1, h2, h3⟩ := Filter.Eventually.exists
          ((hg_ev x).and ((hg_ev y).and (hg_ev (fun n ↦ x n ⊓ y n))))
        change gFun (Filter.Germ.ofFun (fun n ↦ x n ⊓ y n)) = _; rw [← h3, map_inf, h1, h2] }

private lemma germMapFinite_const {K L : Type*} [Lattice K] [Lattice L] [Finite L]
    (U : Ultrafilter ℕ) (f : LatticeHom K L) (w : K) :
    germMapFinite U f (Filter.Germ.const w) = f w := by
  classical
  obtain ⟨_, hn⟩ := Filter.Eventually.exists <| Classical.choose_spec
    ((Ultrafilter.eventually_exists_iff (f := U) (P := fun v _ ↦ f w = v)).mp
      (Filter.Eventually.of_forall fun _ ↦ ⟨f w, rfl⟩))
  exact hn.symm

/-- Unsatisfiability witness: the unrestricted `W`-cover predicate `PaperLib.Lattice.IsWCover`
cannot hold for any lattice homomorphism into `FreeDistribLattice (Fin 3)` (`FD(3)`). -/
theorem not_exists_isWCover_freeDistribThree :
    ¬ ∃ (Lhat : Type) (_ : Lattice Lhat) (f : LatticeHom Lhat (FreeDistribLattice (Fin 3))),
      PaperLib.Lattice.IsWCover f := by
  classical
  rintro ⟨Lhat, _, f', hW_Lhat, _, huniv⟩
  obtain ⟨φ, hφ_surj, hφ_comp⟩ := huniv (FreeLattice (Fin 3)) (freeLattice_satisfiesWhitman _)
    FreeLattice.toFreeDistrib FreeLattice.toFreeDistrib_surjective
  have ⟨hx_inj, hx_indep⟩ := freeDistrib_gen_indep_pullback f' (fun i ↦ φ (FreeLattice.of i))
    fun i ↦ DFunLike.congr_fun hφ_comp (FreeLattice.of i)
  have hφ_eq_lift : φ = FreeLattice.lift (fun i : Fin 3 ↦ φ (FreeLattice.of i)) := by
    apply FreeLattice.hom_ext; intro i; rfl
  have hφ_le : ∀ x y : FreeLattice (Fin 3), φ x ≤ φ y ↔ x ≤ y := fun x y ↦ by
    rw [hφ_eq_lift]; exact hW_Lhat.lift_le_iff_of_isIndependent_range hx_inj hx_indep x y
  let e : FreeLattice (Fin 3) ≃o Lhat :=
    { toEquiv := Equiv.ofBijective φ
        ⟨fun x y h ↦ le_antisymm ((hφ_le x y).mp h.le) ((hφ_le y x).mp h.ge), hφ_surj⟩
      map_rel_iff' := fun {x y} ↦ hφ_le x y }
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  let K : Type := Filter.Germ (U : Filter ℕ) (FreeLattice (Fin 3))
  let g : LatticeHom K (FreeDistribLattice (Fin 3)) :=
    germMapFinite U FreeLattice.toFreeDistrib
  obtain ⟨h, _, hh_comp⟩ := huniv K (germ_satisfiesWhitman (freeLattice_satisfiesWhitman _) U) g
    fun y ↦ let ⟨w, hw⟩ := FreeLattice.toFreeDistrib_surjective y
      ⟨Filter.Germ.const w, (germMapFinite_const U _ w).trans hw⟩
  let ψ : LatticeHom K (FreeLattice (Fin 3)) :=
    { toFun := fun x ↦ e.symm (h x)
      map_sup' := fun _ _ ↦ by rw [map_sup, map_sup]
      map_inf' := fun _ _ ↦ by rw [map_inf, map_inf] }
  have hψ_comp : ∀ x : K, FreeLattice.toFreeDistrib (ψ x) = g x := fun x ↦
    (DFunLike.congr_fun hφ_comp (e.symm (h x))).symm.trans
      ((congrArg f' (e.apply_symm_apply (h x))).trans (DFunLike.congr_fun hh_comp x))
  have hψ_const : ∀ w : FreeLattice (Fin 3), ψ (Filter.Germ.const w) = w := by
    let constHom : LatticeHom (FreeLattice (Fin 3)) K :=
      { toFun := Filter.Germ.const, map_sup' := fun _ _ ↦ rfl, map_inf' := fun _ _ ↦ rfl }
    have heq : ψ.comp constHom = LatticeHom.id (FreeLattice (Fin 3)) := by
      apply FreeLattice.hom_ext; intro i
      exact (freeDistrib_fromFree_eq_gen_iff i _).mp ((hψ_comp _).trans (germMapFinite_const U _ _))
    exact DFunLike.congr_fun heq
  obtain ⟨τ, hτ⟩ := exists_unfilled_cut_finThree
  let e_τ : K := Filter.Germ.ofFun fun n ↦
    FreeLattice.natToFinThree (FreeLattice.mk (splitTerms (prefixList (fun k ↦ τ (k / 2)) n)).2.1)
  refine hτ (ψ e_τ) fun m ↦ ⟨?_, ?_⟩
  · simpa only [hψ_const] using OrderHomClass.mono ψ (a := Filter.Germ.const _) (b := e_τ)
      (Ultrafilter.of_le Filter.atTop (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦
        (FreeLattice.natToFinThree_le_iff _ _).mpr (splitTerms_prefix_mono _ hmn).1⟩))
  · simpa only [hψ_const] using OrderHomClass.mono ψ (a := e_τ) (b := Filter.Germ.const _)
      (Ultrafilter.of_le Filter.atTop (Filter.eventually_atTop.mpr ⟨m, fun n hmn ↦
        (FreeLattice.natToFinThree_le_iff _ _).mpr
          ((splitTerms_spec _).2.2.le.trans (splitTerms_prefix_mono _ hmn).2)⟩))

end FreeDistribAndRefutation

/-! ### Section 3: Day's Iterated `(W)`-Failure Doubling Inverse-Limit Engine -/

section DayInverseLimit

private lemma intervalDoubling_outside_inf_outside {L : Type*} [Lattice L] {u v a b : L}
    (ha : a ∉ Set.Icc u v) (hb : b ∉ Set.Icc u v) (hab : a ⊓ b ∈ Set.Icc u v) :
    IntervalDoubling.outside a ha ⊓ IntervalDoubling.outside b hb =
      IntervalDoubling.inIcc (a ⊓ b) hab true := by
  refine le_antisymm ?_ (le_inf inf_le_left inf_le_right)
  have hval : (IntervalDoubling.outside a ha ⊓ IntervalDoubling.outside b hb).val = a ⊓ b := by
    rw [← IntervalDoubling.proj_apply, map_inf]; rfl
  cases h : (IntervalDoubling.outside a ha ⊓ IntervalDoubling.outside b hb) with
  | outside x hx => rw [h] at hval; change x = a ⊓ b at hval; exact absurd (hval ▸ hab) hx
  | inIcc x hx j =>
    rw [h] at hval; change x = a ⊓ b at hval
    exact (IntervalDoubling.inIcc_le_inIcc hx hab j true).mpr ⟨hval.le, Bool.le_true j⟩

private lemma intervalDoubling_outside_sup_outside {L : Type*} [Lattice L] {u v c d : L}
    (hc : c ∉ Set.Icc u v) (hd : d ∉ Set.Icc u v) (hcd : c ⊔ d ∈ Set.Icc u v) :
    IntervalDoubling.outside c hc ⊔ IntervalDoubling.outside d hd =
      IntervalDoubling.inIcc (c ⊔ d) hcd false := by
  refine le_antisymm (sup_le le_sup_left le_sup_right) ?_
  have hval : (IntervalDoubling.outside c hc ⊔ IntervalDoubling.outside d hd).val = c ⊔ d := by
    rw [← IntervalDoubling.proj_apply, map_sup]; rfl
  cases h : (IntervalDoubling.outside c hc ⊔ IntervalDoubling.outside d hd) with
  | outside x hx => rw [h] at hval; change x = c ⊔ d at hval; exact absurd (hval ▸ hcd) hx
  | inIcc x hx j =>
    rw [h] at hval; change x = c ⊔ d at hval
    exact (IntervalDoubling.inIcc_le_inIcc hcd hx false j).mpr ⟨hval.ge, Bool.false_le j⟩

private lemma intervalDoubling_eq_outside_of_val {L : Type*} [Preorder L] {u v : L}
    {p : IntervalDoubling L u v} {x : L} (hx : x ∉ Set.Icc u v) (hval : p.val = x) :
    p = IntervalDoubling.outside x hx := by
  cases p with
  | outside y hy => change y = x at hval; subst hval; rfl
  | inIcc y hy _ => change y = x at hval; exact absurd (hval ▸ hy) hx

private lemma intervalDoubling_surj_of_sublattice_wFailure {L : Type*} [Lattice L]
    {a b c d : L} (hle : a ⊓ b ≤ c ⊔ d) (ha : ¬ a ≤ c ⊔ d) (hb : ¬ b ≤ c ⊔ d)
    (hc : ¬ a ⊓ b ≤ c) (hd : ¬ a ⊓ b ≤ d)
    {S : Sublattice (IntervalDoubling L (a ⊓ b) (c ⊔ d))}
    (hsurj : ∀ x : L, ∃ p ∈ S, IntervalDoubling.proj p = x) :
    ∀ p : IntervalDoubling L (a ⊓ b) (c ⊔ d), p ∈ S := by
  have ha_out : a ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun h ↦ ha h.2
  have hb_out : b ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun h ↦ hb h.2
  have hc_out : c ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun h ↦ hc h.1
  have hd_out : d ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun h ↦ hd h.1
  have huI : a ⊓ b ∈ Set.Icc (a ⊓ b) (c ⊔ d) := ⟨le_rfl, hle⟩
  have hvI : c ⊔ d ∈ Set.Icc (a ⊓ b) (c ⊔ d) := ⟨hle, le_rfl⟩
  have hmem_out : ∀ {x : L} (hx : x ∉ Set.Icc (a ⊓ b) (c ⊔ d)),
      IntervalDoubling.outside x hx ∈ S := fun {x} hx ↦ by
    obtain ⟨p, hpS, hpv⟩ := hsurj x
    exact (intervalDoubling_eq_outside_of_val hx hpv) ▸ hpS
  have hu_mem : IntervalDoubling.inIcc (a ⊓ b) huI true ∈ S := by
    rw [← intervalDoubling_outside_inf_outside ha_out hb_out huI]
    exact S.infClosed (hmem_out ha_out) (hmem_out hb_out)
  have hv_mem : IntervalDoubling.inIcc (c ⊔ d) hvI false ∈ S := by
    rw [← intervalDoubling_outside_sup_outside hc_out hd_out hvI]
    exact S.supClosed (hmem_out hc_out) (hmem_out hd_out)
  intro p; cases p with
  | outside x hx => exact hmem_out hx
  | inIcc x hx j =>
    obtain ⟨q, hqS, hqv⟩ := hsurj x
    cases q with
    | outside y hy => change y = x at hqv; exact absurd (hqv ▸ hx) hy
    | inIcc y hy k =>
      change y = x at hqv; subst hqv
      cases j with
      | true =>
        have heq : IntervalDoubling.inIcc y hx k ⊔ IntervalDoubling.inIcc (a ⊓ b) huI true =
            IntervalDoubling.inIcc y hx true := by
          rw [IntervalDoubling.inIcc_sup_inIcc]; simp [sup_eq_left.mpr hx.1]
        exact heq ▸ S.supClosed hqS hu_mem
      | false =>
        have heq : IntervalDoubling.inIcc y hx k ⊓ IntervalDoubling.inIcc (c ⊔ d) hvI false =
            IntervalDoubling.inIcc y hx false := by
          rw [IntervalDoubling.inIcc_inf_inIcc]; simp [inf_eq_left.mpr hx.2]
        exact heq ▸ S.infClosed hqS hv_mem

private noncomputable def liftTrue {L : Type*} [Preorder L] {a b : L} (x : L) :
    IntervalDoubling L a b := by
  classical
  exact if hx : x ∈ Set.Icc a b then IntervalDoubling.inIcc x hx true
    else IntervalDoubling.outside x hx

private lemma val_liftTrue {L : Type*} [Preorder L] {a b : L} (x : L) :
    (liftTrue (a := a) (b := b) x).val = x := by
  dsimp [liftTrue]; split_ifs <;> rfl

private lemma le_liftTrue_iff {L : Type*} [Preorder L] {a b : L} {p : IntervalDoubling L a b}
    {x : L} : p ≤ liftTrue (a := a) (b := b) x ↔ p.val ≤ x := by
  refine ⟨fun h ↦ by simpa only [val_liftTrue] using IntervalDoubling.val_le_val_of_le h,
    fun h ↦ ?_⟩
  dsimp [liftTrue]; split_ifs with hx
  · cases p with
    | outside _ _ => exact h
    | inIcc _ _ j => exact ⟨h, Bool.le_true j⟩
  · cases p <;> exact h

private noncomputable def liftBit {L : Type*} [Lattice L] {a b : L} (bit : Bool) (x : L) :
    IntervalDoubling L a b :=
  if bit then liftTrue x else IntervalDoubling.liftFalse x

private lemma val_liftBit {L : Type*} [Lattice L] {a b : L} (bit : Bool) (x : L) :
    (liftBit (a := a) (b := b) bit x).val = x := by
  cases bit <;> simp [liftBit, val_liftTrue, IntervalDoubling.val_liftFalse]

private structure DayStage (X : Type) where
  carrier : Type
  instLattice : Lattice carrier
  instFinite : Finite carrier
  gen : X → carrier
  surj : Function.Surjective (FreeLattice.lift (L := carrier) gen)

private instance instLatticeDayStage {X : Type} (S : DayStage X) : Lattice S.carrier :=
  S.instLattice

private instance instFiniteDayStage {X : Type} (S : DayStage X) : Finite S.carrier :=
  S.instFinite

private noncomputable def encodeQuad {X : Type} [Finite X]
    (q : LatticeTerm X × LatticeTerm X × LatticeTerm X × LatticeTerm X) : ℕ := by
  classical
  let _ := Fintype.ofFinite X
  let enc1 := encodeTerm fun x : X ↦ (Fintype.equivFinOfCardEq rfl x).val
  exact Nat.pair (Nat.pair (enc1 q.1) (enc1 q.2.1)) (Nat.pair (enc1 q.2.2.1) (enc1 q.2.2.2))

private lemma encodeQuad_injective {X : Type} [Finite X] :
    Function.Injective (encodeQuad (X := X)) := by
  classical
  let _ := Fintype.ofFinite X
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFinOfCardEq rfl
  let enc1 := encodeTerm fun x : X ↦ (e x).val
  have henc1 : Function.Injective enc1 := encodeTerm_injective (Fin.val_injective.comp e.injective)
  intro ⟨a₁, b₁, c₁, d₁⟩ ⟨a₂, b₂, c₂, d₂⟩ h
  have h12 : Nat.pair (enc1 a₁) (enc1 b₁) = Nat.pair (enc1 a₂) (enc1 b₂) := by
    simpa [encodeQuad, enc1, e] using congrArg (fun k ↦ (Nat.unpair k).1) h
  have h34 : Nat.pair (enc1 c₁) (enc1 d₁) = Nat.pair (enc1 c₂) (enc1 d₂) := by
    simpa [encodeQuad, enc1, e] using congrArg (fun k ↦ (Nat.unpair k).2) h
  have ha : a₁ = a₂ := henc1 (by simpa using congrArg (fun k ↦ (Nat.unpair k).1) h12)
  have hb : b₁ = b₂ := henc1 (by simpa using congrArg (fun k ↦ (Nat.unpair k).2) h12)
  have hc : c₁ = c₂ := henc1 (by simpa using congrArg (fun k ↦ (Nat.unpair k).1) h34)
  have hd : d₁ = d₂ := henc1 (by simpa using congrArg (fun k ↦ (Nat.unpair k).2) h34)
  subst ha hb hc hd; rfl

private noncomputable def dayTermEnum {X : Type} [Finite X] [Nonempty X] (n : ℕ) :
    LatticeTerm X × LatticeTerm X × LatticeTerm X × LatticeTerm X := by
  classical
  exact if h : ∃ q, encodeQuad q = n then Classical.choose h
    else (.var (Classical.arbitrary X), .var (Classical.arbitrary X),
      .var (Classical.arbitrary X), .var (Classical.arbitrary X))

private lemma dayTermEnum_surjective {X : Type} [Finite X] [Nonempty X] :
    Function.Surjective (dayTermEnum (X := X)) := fun q ↦ by
  classical
  have hex : ∃ q', encodeQuad q' = encodeQuad q := ⟨q, rfl⟩
  refine ⟨encodeQuad q, ?_⟩
  unfold dayTermEnum; simp only [hex, ↓reduceDIte]
  exact encodeQuad_injective (Classical.choose_spec hex)

private def isWFailureQuad {L : Type*} [Lattice L] (a b c d : L) : Prop :=
  a ⊓ b ≤ c ⊔ d ∧ ¬ a ≤ c ⊔ d ∧ ¬ b ≤ c ⊔ d ∧ ¬ a ⊓ b ≤ c ∧ ¬ a ⊓ b ≤ d

private structure DayStepResult {X : Type} [Finite X] [Nonempty X] (bit : X → Bool) (k : ℕ)
    (S : DayStage X) where
  next : DayStage X
  trans : LatticeHom next.carrier S.carrier
  trans_gen : ∀ x : X, trans (next.gen x) = S.gen x
  surj_sub : ∀ T : Sublattice next.carrier,
    (∀ y : S.carrier, ∃ p ∈ T, trans p = y) → ∀ p : next.carrier, p ∈ T
  bounded : IsBoundedLattice S.carrier → IsBoundedLattice next.carrier
  gen_le_iff : ∀ {x : X}, bit x = false → ∀ p : next.carrier,
    next.gen x ≤ p ↔ S.gen x ≤ trans p
  le_gen_iff : ∀ {x : X}, bit x = true → ∀ p : next.carrier,
    p ≤ next.gen x ↔ trans p ≤ S.gen x
  kills_fail :
    let q := dayTermEnum (X := X) (Nat.unpair k).1
    isWFailureQuad (FreeLattice.lift S.gen (FreeLattice.mk q.1))
        (FreeLattice.lift S.gen (FreeLattice.mk q.2.1))
        (FreeLattice.lift S.gen (FreeLattice.mk q.2.2.1))
        (FreeLattice.lift S.gen (FreeLattice.mk q.2.2.2)) →
      ¬ FreeLattice.lift next.gen (FreeLattice.mk q.1) ⊓
          FreeLattice.lift next.gen (FreeLattice.mk q.2.1) ≤
        FreeLattice.lift next.gen (FreeLattice.mk q.2.2.1) ⊔
          FreeLattice.lift next.gen (FreeLattice.mk q.2.2.2)

private noncomputable def mkDayStepResult {X : Type} [Finite X] [Nonempty X] (bit : X → Bool)
    (k : ℕ) (S : DayStage X) : DayStepResult bit k S := by
  classical
  let q := dayTermEnum (X := X) (Nat.unpair k).1
  let a := FreeLattice.lift (L := S.carrier) S.gen (FreeLattice.mk q.1)
  let b := FreeLattice.lift (L := S.carrier) S.gen (FreeLattice.mk q.2.1)
  let c := FreeLattice.lift (L := S.carrier) S.gen (FreeLattice.mk q.2.2.1)
  let d := FreeLattice.lift (L := S.carrier) S.gen (FreeLattice.mk q.2.2.2)
  by_cases h : isWFailureQuad a b c d
  · let M := IntervalDoubling S.carrier (a ⊓ b) (c ⊔ d)
    let g : X → M := fun x ↦ liftBit (bit x) (S.gen x)
    have hcomp : IntervalDoubling.proj.comp (FreeLattice.lift g) = FreeLattice.lift S.gen := by
      apply FreeLattice.hom_ext; intro x; exact val_liftBit (bit x) (S.gen x)
    have hsurj : Function.Surjective (FreeLattice.lift g) := fun p ↦ by
      have hmem := intervalDoubling_surj_of_sublattice_wFailure h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2 (S := (⊤ : Sublattice (FreeLattice X)).map (FreeLattice.lift g)) (fun y ↦ by
          obtain ⟨w, hw⟩ := S.surj y
          exact ⟨FreeLattice.lift g w, ⟨w, trivial, rfl⟩,
            (DFunLike.congr_fun hcomp w).trans hw⟩) p
      obtain ⟨w, _, hw⟩ := hmem; exact ⟨w, hw⟩
    refine ⟨⟨M, inferInstance, inferInstance, g, hsurj⟩, IntervalDoubling.proj,
      fun x ↦ val_liftBit (bit x) (S.gen x),
      fun T hT ↦ intervalDoubling_surj_of_sublattice_wFailure h.1 h.2.1 h.2.2.1 h.2.2.2.1
        h.2.2.2.2 hT,
      fun hB ↦ (IntervalDoubling.isBoundedLattice_iff _ _).mpr hB,
      fun {x} hx (p : IntervalDoubling S.carrier (a ⊓ b) (c ⊔ d)) ↦ by
        change liftBit (bit x) (S.gen x) ≤ p ↔ S.gen x ≤ p.val
        simp only [liftBit, hx, Bool.false_eq_true, ↓reduceIte,
          IntervalDoubling.liftFalse_le_iff],
      fun {x} hx (p : IntervalDoubling S.carrier (a ⊓ b) (c ⊔ d)) ↦ by
        change p ≤ liftBit (bit x) (S.gen x) ↔ p.val ≤ S.gen x
        simp only [liftBit, hx, ↓reduceIte, le_liftTrue_iff],
      fun _ hle ↦ ?_⟩
    have ha_out : a ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun hm ↦ h.2.1 hm.2
    have hb_out : b ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun hm ↦ h.2.2.1 hm.2
    have hc_out : c ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun hm ↦ h.2.2.2.1 hm.1
    have hd_out : d ∉ Set.Icc (a ⊓ b) (c ⊔ d) := fun hm ↦ h.2.2.2.2 hm.1
    have huI : a ⊓ b ∈ Set.Icc (a ⊓ b) (c ⊔ d) := ⟨le_rfl, h.1⟩
    have hvI : c ⊔ d ∈ Set.Icc (a ⊓ b) (c ⊔ d) := ⟨h.1, le_rfl⟩
    change FreeLattice.lift g (FreeLattice.mk q.1) ⊓ FreeLattice.lift g (FreeLattice.mk q.2.1) ≤
      FreeLattice.lift g (FreeLattice.mk q.2.2.1) ⊔ FreeLattice.lift g (FreeLattice.mk q.2.2.2)
      at hle
    have hpa : (FreeLattice.lift g (FreeLattice.mk q.1)).val = a := DFunLike.congr_fun hcomp _
    have hpb : (FreeLattice.lift g (FreeLattice.mk q.2.1)).val = b := DFunLike.congr_fun hcomp _
    have hpc : (FreeLattice.lift g (FreeLattice.mk q.2.2.1)).val = c := DFunLike.congr_fun hcomp _
    have hpd : (FreeLattice.lift g (FreeLattice.mk q.2.2.2)).val = d := DFunLike.congr_fun hcomp _
    rw [intervalDoubling_eq_outside_of_val ha_out hpa,
      intervalDoubling_eq_outside_of_val hb_out hpb,
      intervalDoubling_eq_outside_of_val hc_out hpc,
      intervalDoubling_eq_outside_of_val hd_out hpd,
      intervalDoubling_outside_inf_outside ha_out hb_out huI,
      intervalDoubling_outside_sup_outside hc_out hd_out hvI] at hle
    exact Bool.false_ne_true (((IntervalDoubling.inIcc_le_inIcc huI hvI true false).mp hle).2 rfl)
  · exact ⟨S, LatticeHom.id _, fun _ ↦ rfl,
      fun T hT p ↦ let ⟨q, hqT, hqp⟩ := hT p; hqp ▸ hqT, id,
      fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl, fun hf ↦ (h hf).elim⟩

section DaySystem

variable {X L : Type} [Finite X] [Nonempty X] [Lattice L] [Finite L]
  (s₀ : X → L) (hs₀ : Function.Surjective (FreeLattice.lift s₀)) (bit : X → Bool)

private noncomputable def daySeq : ℕ → DayStage X
  | 0 => ⟨L, inferInstance, inferInstance, s₀, hs₀⟩
  | k + 1 => (mkDayStepResult bit k (daySeq k)).next

private noncomputable def dayStepOf (k : ℕ) : DayStepResult bit k (daySeq s₀ hs₀ bit k) :=
  mkDayStepResult bit k (daySeq s₀ hs₀ bit k)

private noncomputable def dayTrans (k : ℕ) :
    LatticeHom (daySeq s₀ hs₀ bit (k + 1)).carrier (daySeq s₀ hs₀ bit k).carrier :=
  (dayStepOf s₀ hs₀ bit k).trans

private lemma dayTrans_comp_lift (k : ℕ) :
    (dayTrans s₀ hs₀ bit k).comp (FreeLattice.lift (daySeq s₀ hs₀ bit (k + 1)).gen) =
      FreeLattice.lift (daySeq s₀ hs₀ bit k).gen := by
  apply FreeLattice.hom_ext; intro x; exact (dayStepOf s₀ hs₀ bit k).trans_gen x

private lemma daySeq_isBoundedLattice (hL : IsBoundedLattice L) :
    ∀ k : ℕ, IsBoundedLattice (daySeq s₀ hs₀ bit k).carrier := fun k ↦ by
  induction k with
  | zero => exact hL
  | succ k ih => exact (dayStepOf s₀ hs₀ bit k).bounded ih

private noncomputable def DayInvLim : Type :=
  {x : ∀ k : ℕ, (daySeq s₀ hs₀ bit k).carrier //
    ∀ k : ℕ, dayTrans s₀ hs₀ bit k (x (k + 1)) = x k}

private noncomputable instance instLatticeDayInvLim : Lattice (DayInvLim s₀ hs₀ bit) where
  le x y := ∀ k : ℕ, x.1 k ≤ y.1 k
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 k := (h1 k).trans (h2 k)
  le_antisymm _ _ h1 h2 := Subtype.ext (funext fun k ↦ le_antisymm (h1 k) (h2 k))
  sup x y := ⟨fun k ↦ x.1 k ⊔ y.1 k, fun k ↦ by rw [map_sup, x.2 k, y.2 k]⟩
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h1 h2 k := sup_le (h1 k) (h2 k)
  inf x y := ⟨fun k ↦ x.1 k ⊓ y.1 k, fun k ↦ by rw [map_inf, x.2 k, y.2 k]⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h1 h2 k := le_inf (h1 k) (h2 k)

private noncomputable def dayProj (k : ℕ) :
    LatticeHom (DayInvLim s₀ hs₀ bit) (daySeq s₀ hs₀ bit k).carrier where
  toFun x := x.1 k
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

private noncomputable def dayProjZero : LatticeHom (DayInvLim s₀ hs₀ bit) L :=
  dayProj s₀ hs₀ bit 0

private noncomputable def dayHom : LatticeHom (FreeLattice X) (DayInvLim s₀ hs₀ bit) where
  toFun w := ⟨fun k ↦ FreeLattice.lift (daySeq s₀ hs₀ bit k).gen w,
    fun k ↦ DFunLike.congr_fun (dayTrans_comp_lift s₀ hs₀ bit k) w⟩
  map_sup' _ _ := Subtype.ext (funext fun _ ↦ map_sup _ _ _)
  map_inf' _ _ := Subtype.ext (funext fun _ ↦ map_inf _ _ _)

private lemma dayInvLim_le_of_le_index {x y : DayInvLim s₀ hs₀ bit} {m n : ℕ} (hmn : m ≤ n)
    (hle : x.1 n ≤ y.1 n) : x.1 m ≤ y.1 m := by
  induction hmn with
  | refl => exact hle
  | @step k _ ih =>
    exact ih (by rw [← x.2 k, ← y.2 k]; exact OrderHomClass.mono (dayTrans s₀ hs₀ bit k) hle)

private lemma dayRange_satisfiesWhitman :
    SatisfiesWhitman ((⊤ : Sublattice (FreeLattice X)).map (dayHom s₀ hs₀ bit)) := by
  classical
  rintro ⟨_, wa, _, rfl⟩ ⟨_, wb, _, rfl⟩ ⟨_, wc, _, rfl⟩ ⟨_, wd, _, rfl⟩ hle
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨h1, h2, h3, h4⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k, ¬ (dayHom s₀ hs₀ bit wa).1 k ≤ (dayHom s₀ hs₀ bit (wc ⊔ wd)).1 k := by
    by_contra! hall; exact h1 (fun k ↦ by simpa [map_sup] using hall k)
  obtain ⟨k₂, hk₂⟩ : ∃ k, ¬ (dayHom s₀ hs₀ bit wb).1 k ≤ (dayHom s₀ hs₀ bit (wc ⊔ wd)).1 k := by
    by_contra! hall; exact h2 (fun k ↦ by simpa [map_sup] using hall k)
  obtain ⟨k₃, hk₃⟩ : ∃ k, ¬ (dayHom s₀ hs₀ bit (wa ⊓ wb)).1 k ≤ (dayHom s₀ hs₀ bit wc).1 k := by
    by_contra! hall; exact h3 (fun k ↦ by simpa [map_inf] using hall k)
  obtain ⟨k₄, hk₄⟩ : ∃ k, ¬ (dayHom s₀ hs₀ bit (wa ⊓ wb)).1 k ≤ (dayHom s₀ hs₀ bit wd).1 k := by
    by_contra! hall; exact h4 (fun k ↦ by simpa [map_inf] using hall k)
  have hrep : ∀ w : FreeLattice X, ∃ t : LatticeTerm X, FreeLattice.mk t = w :=
    fun w ↦ FreeLattice.ind (fun t ↦ ⟨t, rfl⟩) w
  obtain ⟨ta, rfl⟩ := hrep wa; obtain ⟨tb, rfl⟩ := hrep wb
  obtain ⟨tc, rfl⟩ := hrep wc; obtain ⟨td, rfl⟩ := hrep wd
  obtain ⟨idx, hidx⟩ := dayTermEnum_surjective (X := X) (ta, tb, tc, td)
  let N := max (max k₁ k₂) (max k₃ k₄)
  let m := Nat.pair idx N
  have hNm : N ≤ m := Nat.right_le_pair idx N
  have hfail : isWFailureQuad
      (FreeLattice.lift (daySeq s₀ hs₀ bit m).gen (FreeLattice.mk ta))
      (FreeLattice.lift (daySeq s₀ hs₀ bit m).gen (FreeLattice.mk tb))
      (FreeLattice.lift (daySeq s₀ hs₀ bit m).gen (FreeLattice.mk tc))
      (FreeLattice.lift (daySeq s₀ hs₀ bit m).gen (FreeLattice.mk td)) := by
    refine ⟨hle m,
      fun h ↦ hk₁ (dayInvLim_le_of_le_index s₀ hs₀ bit
        (((le_max_left k₁ k₂).trans (le_max_left _ _)).trans hNm) (by rw [map_sup]; exact h)),
      fun h ↦ hk₂ (dayInvLim_le_of_le_index s₀ hs₀ bit
        (((le_max_right k₁ k₂).trans (le_max_left _ _)).trans hNm) (by rw [map_sup]; exact h)),
      fun h ↦ hk₃ (dayInvLim_le_of_le_index s₀ hs₀ bit
        (((le_max_left k₃ k₄).trans (le_max_right _ _)).trans hNm) (by rw [map_inf]; exact h)),
      fun h ↦ hk₄ (dayInvLim_le_of_le_index s₀ hs₀ bit
        (((le_max_right k₃ k₄).trans (le_max_right _ _)).trans hNm) (by rw [map_inf]; exact h))⟩
  have hkill := (dayStepOf s₀ hs₀ bit m).kills_fail
  have hunp : dayTermEnum (X := X) (Nat.unpair m).1 = (ta, tb, tc, td) := by
    rw [Nat.unpair_pair]; exact hidx
  dsimp only at hkill; rw [hunp] at hkill
  exact hkill hfail (hle (m + 1))

private lemma dayHom_of_le_iff_of_false {x : X} (hx : bit x = false) (p : DayInvLim s₀ hs₀ bit) :
    dayHom s₀ hs₀ bit (FreeLattice.of x) ≤ p ↔ s₀ x ≤ dayProjZero s₀ hs₀ bit p := by
  refine ⟨fun h ↦ h 0, fun h0 k ↦ ?_⟩
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact ((dayStepOf s₀ hs₀ bit k).gen_le_iff hx (p.1 (k + 1))).mpr ((p.2 k).symm ▸ ih)

private lemma le_dayHom_of_iff_of_true {x : X} (hx : bit x = true) (p : DayInvLim s₀ hs₀ bit) :
    p ≤ dayHom s₀ hs₀ bit (FreeLattice.of x) ↔ dayProjZero s₀ hs₀ bit p ≤ s₀ x := by
  refine ⟨fun h ↦ h 0, fun h0 k ↦ ?_⟩
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact ((dayStepOf s₀ hs₀ bit k).le_gen_iff hx (p.1 (k + 1))).mpr ((p.2 k).symm ▸ ih)

private lemma dayCover_surj_stage {K : Type} [Lattice K] (g : LatticeHom K (DayInvLim s₀ hs₀ bit))
    (hg : Function.Surjective ((dayProjZero s₀ hs₀ bit).comp g)) :
    ∀ k : ℕ, Function.Surjective ((dayProj s₀ hs₀ bit k).comp g) := fun k ↦ by
  induction k with
  | zero => exact hg
  | succ k ih =>
    intro p
    have hmem := (dayStepOf s₀ hs₀ bit k).surj_sub
      ((⊤ : Sublattice K).map ((dayProj s₀ hs₀ bit (k + 1)).comp g))
      (fun y ↦ let ⟨u, hu⟩ := ih y; ⟨_, ⟨u, trivial, rfl⟩, ((g u).2 k).trans hu⟩) p
    obtain ⟨u, _, hu⟩ := hmem; exact ⟨u, hu⟩

private lemma dayInvLim_exists_preimage_false {K : Type} [Lattice K] (hBL : IsBoundedLattice L)
    (hfgK : IsFinitelyGenerated K) (h : LatticeHom K (DayInvLim s₀ hs₀ bit))
    (hg_surj : Function.Surjective ((dayProjZero s₀ hs₀ bit).comp h))
    {x : X} (hx : bit x = false) :
    ∃ w₀ : K, h w₀ = dayHom s₀ hs₀ bit (FreeLattice.of x) := by
  let g := (dayProjZero s₀ hs₀ bit).comp h
  have hk := dayCover_surj_stage s₀ hs₀ bit h hg_surj
  obtain ⟨u₀, hu₀⟩ := hg_surj (s₀ x)
  obtain ⟨w₀, hw₀_le, hw₀_min⟩ := hBL.1 K hfgK g (s₀ x) ⟨u₀, hu₀.ge⟩
  refine ⟨w₀, Subtype.ext (funext fun k ↦ ?_)⟩
  induction k with
  | zero =>
    change g w₀ = s₀ x
    exact le_antisymm ((OrderHomClass.mono g (hw₀_min hu₀.ge)).trans hu₀.le) hw₀_le
  | succ k ih =>
    refine le_antisymm ?_ ?_
    · obtain ⟨u, hu⟩ := hk (k + 1) ((daySeq s₀ hs₀ bit (k + 1)).gen x)
      have hu0 : s₀ x ≤ g u :=
        dayInvLim_le_of_le_index s₀ hs₀ bit (x := dayHom s₀ hs₀ bit (FreeLattice.of x)) (y := h u)
          (Nat.zero_le (k + 1)) hu.ge
      change (dayProj s₀ hs₀ bit (k + 1)).comp h w₀ ≤ (daySeq s₀ hs₀ bit (k + 1)).gen x
      exact hu ▸ OrderHomClass.mono ((dayProj s₀ hs₀ bit (k + 1)).comp h) (hw₀_min hu0)
    · exact ((dayStepOf s₀ hs₀ bit k).gen_le_iff hx ((h w₀).1 (k + 1))).mpr
        (((h w₀).2 k).symm ▸ ih.ge)

private lemma dayInvLim_exists_preimage_true {K : Type} [Lattice K] (hBL : IsBoundedLattice L)
    (hfgK : IsFinitelyGenerated K) (h : LatticeHom K (DayInvLim s₀ hs₀ bit))
    (hg_surj : Function.Surjective ((dayProjZero s₀ hs₀ bit).comp h))
    {x : X} (hx : bit x = true) :
    ∃ w₀ : K, h w₀ = dayHom s₀ hs₀ bit (FreeLattice.of x) := by
  let g := (dayProjZero s₀ hs₀ bit).comp h
  have hk := dayCover_surj_stage s₀ hs₀ bit h hg_surj
  obtain ⟨u₀, hu₀⟩ := hg_surj (s₀ x)
  obtain ⟨w₀, hw₀_le, hw₀_max⟩ := hBL.2 K hfgK g (s₀ x) ⟨u₀, hu₀.le⟩
  refine ⟨w₀, Subtype.ext (funext fun k ↦ ?_)⟩
  induction k with
  | zero =>
    change g w₀ = s₀ x
    exact le_antisymm hw₀_le (hu₀.ge.trans (OrderHomClass.mono g (hw₀_max hu₀.le)))
  | succ k ih =>
    refine le_antisymm ?_ ?_
    · exact ((dayStepOf s₀ hs₀ bit k).le_gen_iff hx ((h w₀).1 (k + 1))).mpr
        (((h w₀).2 k).symm ▸ ih.le)
    · obtain ⟨u, hu⟩ := hk (k + 1) ((daySeq s₀ hs₀ bit (k + 1)).gen x)
      have hu0 : g u ≤ s₀ x :=
        dayInvLim_le_of_le_index s₀ hs₀ bit (x := h u) (y := dayHom s₀ hs₀ bit (FreeLattice.of x))
          (Nat.zero_le (k + 1)) hu.le
      change (daySeq s₀ hs₀ bit (k + 1)).gen x ≤ (dayProj s₀ hs₀ bit (k + 1)).comp h w₀
      exact hu ▸ OrderHomClass.mono ((dayProj s₀ hs₀ bit (k + 1)).comp h) (hw₀_max hu0)

end DaySystem

end DayInverseLimit

/-! ### Section 4: Bounded Projective `W`-Covers and Day's Projectivity Theorem -/

section BoundedWCover

universe u

/-- `f : Lhat ↠ L` is a **bounded projective `W`-cover** of `L` if `Lhat` satisfies Whitman's
condition `(W)`, `f` is surjective and bounded (`IsBoundedHom f`), and every surjective
homomorphism `g : K ↠ L` from a finitely generated projective lattice `K` factors surjectively
through `f`. -/
def IsBoundedWCover {L Lhat : Type u} [Lattice L] [Lattice Lhat] (f : LatticeHom Lhat L) : Prop :=
  SatisfiesWhitman Lhat ∧ Function.Surjective f ∧ IsBoundedHom f ∧
    ∀ (K : Type u) [Lattice K], IsFinitelyGenerated K → IsProjectiveLattice K →
      ∀ g : LatticeHom K L, Function.Surjective g →
        ∃ h : LatticeHom K Lhat, Function.Surjective h ∧ f.comp h = g

/-- Definition unfolding lemma for `IsBoundedWCover f`. -/
lemma isBoundedWCover_def {L Lhat : Type u} [Lattice L] [Lattice Lhat] (f : LatticeHom Lhat L) :
    IsBoundedWCover f ↔
      SatisfiesWhitman Lhat ∧ Function.Surjective f ∧ IsBoundedHom f ∧
        ∀ (K : Type u) [Lattice K], IsFinitelyGenerated K → IsProjectiveLattice K →
          ∀ g : LatticeHom K L, Function.Surjective g →
            ∃ h : LatticeHom K Lhat, Function.Surjective h ∧ f.comp h = g :=
  Iff.rfl

private def rangeHom {A B : Type*} [Lattice A] [Lattice B] (f : LatticeHom A B) :
    LatticeHom A ((⊤ : Sublattice A).map f) where
  toFun x := ⟨f x, x, trivial, rfl⟩
  map_sup' _ _ := Subtype.ext (map_sup f _ _)
  map_inf' _ _ := Subtype.ext (map_inf f _ _)

private lemma rangeHom_surjective {A B : Type*} [Lattice A] [Lattice B] (f : LatticeHom A B) :
    Function.Surjective (rangeHom f) := fun ⟨_, x, _, hx⟩ ↦ ⟨x, Subtype.ext hx⟩

private lemma isLowerBoundedHom_comp {K L M : Type*} [Lattice K] [Lattice L] [Lattice M]
    {g : LatticeHom L M} {f : LatticeHom K L}
    (hg : IsLowerBoundedHom g) (hf : IsLowerBoundedHom f) : IsLowerBoundedHom (g.comp f) := by
  intro a ⟨u, hu⟩
  obtain ⟨v₀, hv₀⟩ := hg a ⟨f u, hu⟩; obtain ⟨u₀, hu₀⟩ := hf v₀ ⟨u, hv₀.2 hu⟩
  exact ⟨u₀, hv₀.1.trans (OrderHomClass.mono g hu₀.1), fun w hw ↦ hu₀.2 (hv₀.2 hw)⟩

private lemma isUpperBoundedHom_comp {K L M : Type*} [Lattice K] [Lattice L] [Lattice M]
    {g : LatticeHom L M} {f : LatticeHom K L}
    (hg : IsUpperBoundedHom g) (hf : IsUpperBoundedHom f) : IsUpperBoundedHom (g.comp f) := by
  rw [isUpperBoundedHom_iff_dual] at hg hf ⊢; exact isLowerBoundedHom_comp hg hf

private lemma surj_lift_finset_image {X K : Type*} [Fintype X] [Lattice K] [DecidableEq K]
    (g : X → K) (hsurj : Function.Surjective (FreeLattice.lift g)) :
    Function.Surjective (FreeLattice.lift (Subtype.val : (Finset.univ.image g) → K)) := by
  intro y; obtain ⟨w, rfl⟩ := hsurj y
  let φ : LatticeHom (FreeLattice X) (FreeLattice (Finset.univ.image g)) :=
    FreeLattice.lift fun x ↦ FreeLattice.of ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩
  have hc : (FreeLattice.lift (Subtype.val : (Finset.univ.image g) → K)).comp φ =
      FreeLattice.lift g := by apply FreeLattice.hom_ext; intro x; rfl
  exact ⟨φ w, DFunLike.congr_fun hc w⟩

private lemma isFinitelyGenerated_of_surj_free {X K : Type*} [Finite X] [Lattice K]
    (f : LatticeHom (FreeLattice X) K) (hsurj : Function.Surjective f) :
    IsFinitelyGenerated K := by
  classical
  let _ := Fintype.ofFinite X
  have hf : FreeLattice.lift (fun x ↦ f (FreeLattice.of x)) = f := by
    apply FreeLattice.hom_ext; intro x; rfl
  exact ⟨Finset.univ.image fun x ↦ f (FreeLattice.of x),
    surj_lift_finset_image _ (hf.symm ▸ hsurj)⟩

private lemma isLowerBoundedLattice_iff_free {K : Type*} [Lattice K] (hfg : IsFinitelyGenerated K) :
    IsLowerBoundedLattice K ↔
      ∃ (X : Type) (_ : Fintype X) (φ : LatticeHom (FreeLattice X) K),
        Function.Surjective φ ∧ IsLowerBoundedHom φ := (lowerBoundedLattice_tfae hfg).out 2 1

private lemma isUpperBoundedLattice_iff_free {K : Type*} [Lattice K] (hfg : IsFinitelyGenerated K) :
    IsUpperBoundedLattice K ↔
      ∃ (X : Type) (_ : Fintype X) (φ : LatticeHom (FreeLattice X) K),
        Function.Surjective φ ∧ IsUpperBoundedHom φ := (upperBoundedLattice_tfae hfg).out 2 1

private lemma isBoundedLattice_of_surj_boundedHom {K L : Type*} [Lattice K] [Lattice L]
    (hfgK : IsFinitelyGenerated K) (hBK : IsBoundedLattice K)
    (f : LatticeHom K L) (hsurj : Function.Surjective f) (hbf : IsBoundedHom f) :
    IsBoundedLattice L := by
  classical
  have hfgL : IsFinitelyGenerated L := let ⟨_, hs⟩ := hfgK
    isFinitelyGenerated_of_surj_free (f.comp (FreeLattice.lift Subtype.val)) (hsurj.comp hs)
  obtain ⟨X, _, φ, hφ_surj, hφ_lb⟩ := (isLowerBoundedLattice_iff_free hfgK).mp hBK.1
  obtain ⟨Y, _, ψ, hψ_surj, hψ_ub⟩ := (isUpperBoundedLattice_iff_free hfgK).mp hBK.2
  exact ⟨(isLowerBoundedLattice_iff_free hfgL).mpr ⟨X, inferInstance, f.comp φ, hsurj.comp hφ_surj,
      isLowerBoundedHom_comp hbf.1 hφ_lb⟩,
    (isUpperBoundedLattice_iff_free hfgL).mpr ⟨Y, inferInstance, f.comp ψ, hsurj.comp hψ_surj,
      isUpperBoundedHom_comp hbf.2 hψ_ub⟩⟩

private lemma lowerD_pullback_of_lowerBounded {K L : Type*} [Lattice K] [Lattice L]
    (f : LatticeHom K L) (hsurj : Function.Surjective f)
    {β : L → K} (hgal : ∀ (a : L) (w : K), a ≤ f w ↔ β a ≤ w) :
    ∀ (k : ℕ) (a : L), a ∈ lowerDSet L k → β a ∈ lowerDSet K k := by
  classical
  have hmin_imp : ∀ (a : L), IsMin (β a) → IsMin a := fun a hmin y _ ↦ by
    obtain ⟨w, rfl⟩ := hsurj y; exact (hgal a w).mpr ((hmin inf_le_right).trans inf_le_left)
  intro k; induction k with
  | zero =>
    intro a ha; rw [mem_lowerDSet_zero_iff] at ha ⊢
    refine ⟨fun hmin ↦ ha.1 (hmin_imp a hmin), fun u v hle ↦ ?_⟩
    rcases ha.2 ((hgal a (u ⊔ v)).mpr hle |> fun h ↦ by rwa [map_sup] at h) with h1 | h2
    · exact Or.inl ((hgal a u).mp h1)
    · exact Or.inr ((hgal a v).mp h2)
  | succ k ih =>
    intro a ha V ⟨hVcov, hVnt⟩
    have hVcovL : IsJoinCover a (V.image f) := by
      by_cases hVne : V.Nonempty
      · rw [isJoinCover_iff_le_sup' (hVne.image f), Finset.sup'_image]
        change a ≤ V.sup' hVne (⇑f ∘ id); rw [← map_finset_sup']
        exact (hgal a (V.sup' hVne id)).mpr ((isJoinCover_iff_le_sup' hVne).mp hVcov)
      · rw [Finset.not_nonempty_iff_eq_empty] at hVne
        rw [hVne, Finset.image_empty, isJoinCover_empty_iff]
        exact hmin_imp a ((isJoinCover_empty_iff (β a)).mp (hVne ▸ hVcov))
    have hVntL : IsNontrivialJoinCover a (V.image f) := ⟨hVcovL, fun y hy hle ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact hVnt v hv ((hgal a v).mp hle)⟩
    obtain ⟨U, hUsub, hUcov, hUref⟩ := ha (V.image f) hVntL
    refine ⟨U.image β, fun z hz ↦ ?_, fun w hw ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact ih u (hUsub hu)
    · exact (hgal a w).mp (hUcov (f w) fun u hu ↦
        (hgal u w).mpr (hw (β u) (Finset.mem_image_of_mem β hu)))
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz; obtain ⟨y, hy, huy⟩ := hUref u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy; exact ⟨v, hv, (hgal u v).mp huy⟩

private lemma lowerD_eq_univ_of_gen_subset {K : Type*} [Lattice K]
    (hW : SatisfiesWhitman K) {s : Finset K}
    (hs : Function.Surjective (FreeLattice.lift (Subtype.val : s → K)))
    (hsub : ∀ x ∈ s, x ∈ lowerD K) : lowerD K = Set.univ := by
  ext y; simp only [Set.mem_univ, iff_true]
  obtain ⟨w, rfl⟩ := hs y
  refine FreeLattice.ind (fun t ↦ ?_) w
  induction t with
  | var x => exact hsub x.1 x.2
  | sup _ _ ih₁ ih₂ =>
    rw [FreeLattice.mk_sup, map_sup]
    obtain ⟨k₁, hk₁⟩ := mem_lowerD_iff.mp ih₁; obtain ⟨k₂, hk₂⟩ := mem_lowerD_iff.mp ih₂
    exact mem_lowerD_iff.mpr ⟨max k₁ k₂ + 1, sup_mem_lowerDSet_succ
      (lowerDSet_mono K (le_max_left k₁ k₂) hk₁) (lowerDSet_mono K (le_max_right k₁ k₂) hk₂)⟩
  | inf _ _ ih₁ ih₂ =>
    rw [FreeLattice.mk_inf, map_inf]
    obtain ⟨k₁, hk₁⟩ := mem_lowerD_iff.mp ih₁; obtain ⟨k₂, hk₂⟩ := mem_lowerD_iff.mp ih₂
    exact mem_lowerD_iff.mpr ⟨max k₁ k₂ + 1, hW.inf_mem_lowerDSet_succ
      (lowerDSet_mono K (le_max_left k₁ k₂) hk₁) (lowerDSet_mono K (le_max_right k₁ k₂) hk₂)⟩

private lemma upperD_eq_univ_of_gen_subset {K : Type*} [Lattice K]
    (hW : SatisfiesWhitman K) {s : Finset K}
    (hs : Function.Surjective (FreeLattice.lift (Subtype.val : s → K)))
    (hsub : ∀ x ∈ s, x ∈ upperD K) : upperD K = Set.univ := by
  rw [upperD_eq_univ_iff_lowerD_dual]
  have hWd : SatisfiesWhitman Kᵒᵈ := fun a b c d h ↦ by
    rcases hW (OrderDual.ofDual c) (OrderDual.ofDual d) (OrderDual.ofDual a)
        (OrderDual.ofDual b) h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr h2))
    · exact Or.inl h3
    · exact Or.inr (Or.inl h4)
  have hsd : Function.Surjective (FreeLattice.lift
      (Subtype.val : (s.map OrderDual.toDual.toEmbedding) → Kᵒᵈ)) := by
    intro y; obtain ⟨w, hw⟩ := hs (OrderDual.ofDual y)
    let e : LatticeHom (FreeLattice s)ᵒᵈ (FreeLattice (s.map OrderDual.toDual.toEmbedding)) :=
      (FreeLattice.map (fun x : s ↦ (⟨OrderDual.toDual x.1, Finset.mem_map_of_mem _ x.2⟩ :
        s.map OrderDual.toDual.toEmbedding))).comp (LatticeHom.dual.symm (freeLatticeDualHom s))
    have hcomm :
        (FreeLattice.lift (Subtype.val : (s.map OrderDual.toDual.toEmbedding) → Kᵒᵈ)).comp e =
        LatticeHom.dual (FreeLattice.lift (Subtype.val : s → K)) := by
      apply LatticeHom.dual.symm.injective; ext a; rfl
    exact ⟨e (OrderDual.toDual w),
      (DFunLike.congr_fun hcomm (OrderDual.toDual w)).trans (congrArg OrderDual.toDual hw)⟩
  refine lowerD_eq_univ_of_gen_subset hWd hsd fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; exact (mem_upperD_iff_dual y).mp (hsub y hy)

private lemma isProjectiveLattice_of_bounded_adjoints {L Lhat : Type} [Lattice L] [Finite L]
    [Lattice Lhat] (hBL : IsBoundedLattice L) (hfg : IsFinitelyGenerated Lhat)
    (hW : SatisfiesWhitman Lhat) (f : LatticeHom Lhat L) (hf_surj : Function.Surjective f)
    {β α : L → Lhat} (hβ_gal : ∀ (x : L) (p : Lhat), x ≤ f p ↔ β x ≤ p)
    (hα_gal : ∀ (x : L) (p : Lhat), f p ≤ x ↔ p ≤ α x)
    (hβ_surj : Function.Surjective (FreeLattice.lift β))
    (hα_surj : Function.Surjective (FreeLattice.lift α)) : IsProjectiveLattice Lhat := by
  classical
  have hfgL : IsFinitelyGenerated L := IsFinitelyGenerated.of_finite
  have hDL : lowerD L = Set.univ := ((lowerBoundedLattice_tfae hfgL).out 2 3).mp hBL.1
  have hDdL : upperD L = Set.univ := ((upperBoundedLattice_tfae hfgL).out 2 3).mp hBL.2
  let _ := Fintype.ofFinite L
  have hD_Lhat : lowerD Lhat = Set.univ := by
    refine lowerD_eq_univ_of_gen_subset hW (surj_lift_finset_image β hβ_surj) fun z hz ↦ ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk⟩ := mem_lowerD_iff.mp (hDL.symm ▸ Set.mem_univ x)
    exact mem_lowerD_iff.mpr ⟨k, lowerD_pullback_of_lowerBounded f hf_surj hβ_gal k x hk⟩
  have hDd_Lhat : upperD Lhat = Set.univ := by
    refine upperD_eq_univ_of_gen_subset hW (surj_lift_finset_image α hα_surj) fun z hz ↦ ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, hk⟩ := mem_upperD_iff.mp (hDdL.symm ▸ Set.mem_univ x)
    rw [mem_upperD_iff_dual, mem_lowerD_iff]
    exact ⟨k, lowerD_pullback_of_lowerBounded (LatticeHom.dual f) hf_surj
      (fun a w ↦ hα_gal (OrderDual.ofDual a) (OrderDual.ofDual w)) k
      (OrderDual.toDual x) ((mem_upperDSet_iff_dual k x).mp hk)⟩
  have h31 : (lowerD Lhat = Set.univ ∧ upperD Lhat = Set.univ ∧ SatisfiesWhitman Lhat) ↔
      IsProjectiveLattice Lhat := (fg_isProjectiveLattice_tfae hfg).out 3 1
  exact h31.mp ⟨hD_Lhat, hDd_Lhat, hW⟩

private lemma dayCover_nonempty_core (L : Type) [Lattice L] [Finite L] [Nonempty L] :
    ∃ (Lhat : Type) (_ : Lattice Lhat) (f : LatticeHom Lhat L),
      IsFinitelyGenerated Lhat ∧ SatisfiesWhitman Lhat ∧ Function.Surjective f ∧ IsBoundedHom f ∧
        (IsBoundedLattice L ↔ IsProjectiveLattice Lhat) ∧
        (IsBoundedLattice L → IsBoundedWCover f) ∧
        (IsBoundedLattice L →
          ∃ (β α : L → Lhat), (∀ x p, x ≤ f p ↔ β x ≤ p) ∧ (∀ x p, f p ≤ x ↔ p ≤ α x) ∧
            Function.Surjective (FreeLattice.lift β) ∧
            Function.Surjective (FreeLattice.lift α)) := by
  classical
  let s₀ : L × Bool → L := Prod.fst; let bit : L × Bool → Bool := Prod.snd
  have hs₀ : Function.Surjective (FreeLattice.lift s₀) := fun x ↦ ⟨FreeLattice.of (x, false), rfl⟩
  let S := (⊤ : Sublattice (FreeLattice (L × Bool))).map (dayHom s₀ hs₀ bit)
  let Lhat : Type := S
  let φ : LatticeHom (FreeLattice (L × Bool)) Lhat := rangeHom (dayHom s₀ hs₀ bit)
  have hφ_surj : Function.Surjective φ := rangeHom_surjective _
  have hfg : IsFinitelyGenerated Lhat := isFinitelyGenerated_of_surj_free φ hφ_surj
  have hW : SatisfiesWhitman Lhat := dayRange_satisfiesWhitman s₀ hs₀ bit
  let f : LatticeHom Lhat L := (dayProjZero s₀ hs₀ bit).comp S.subtype
  have hf_surj : Function.Surjective f := fun x ↦ ⟨φ (FreeLattice.of (x, false)), rfl⟩
  let xLo : L → Lhat := fun x ↦ φ (FreeLattice.of (x, false))
  let xHi : L → Lhat := fun x ↦ φ (FreeLattice.of (x, true))
  have hxLo_gal : ∀ (x : L) (p : Lhat), x ≤ f p ↔ xLo x ≤ p := fun x p ↦
    (dayHom_of_le_iff_of_false s₀ hs₀ bit (x := (x, false)) rfl p.1).symm
  have hxHi_gal : ∀ (x : L) (p : Lhat), f p ≤ x ↔ p ≤ xHi x := fun x p ↦
    (le_dayHom_of_iff_of_true s₀ hs₀ bit (x := (x, true)) rfl p.1).symm
  have hbf : IsBoundedHom f :=
    ⟨fun a _ ↦ ⟨xLo a, (hxLo_gal a (xLo a)).mpr le_rfl, fun v hv ↦ (hxLo_gal a v).mp hv⟩,
     fun a _ ↦ ⟨xHi a, (hxHi_gal a (xHi a)).mpr le_rfl, fun v hv ↦ (hxHi_gal a v).mp hv⟩⟩
  have hgen_of_bounded : IsBoundedLattice L →
      Function.Surjective (FreeLattice.lift xLo) ∧ Function.Surjective (FreeLattice.lift xHi) := by
    intro hBL
    have hxHi_mem : ∀ x : L, ∃ w : FreeLattice L, FreeLattice.lift xLo w = xHi x := fun x ↦ by
      obtain ⟨w, hw⟩ := dayInvLim_exists_preimage_true s₀ hs₀ bit hBL
        IsFinitelyGenerated.freeLattice (S.subtype.comp (FreeLattice.lift xLo))
        (fun y ↦ ⟨FreeLattice.of y, rfl⟩) (x := (x, true)) rfl
      exact ⟨w, Subtype.ext hw⟩
    have hxLo_mem : ∀ x : L, ∃ w : FreeLattice L, FreeLattice.lift xHi w = xLo x := fun x ↦ by
      obtain ⟨w, hw⟩ := dayInvLim_exists_preimage_false s₀ hs₀ bit hBL
        IsFinitelyGenerated.freeLattice (S.subtype.comp (FreeLattice.lift xHi))
        (fun y ↦ ⟨FreeLattice.of y, rfl⟩) (x := (x, false)) rfl
      exact ⟨w, Subtype.ext hw⟩
    choose wHi hwHi using hxHi_mem; choose wLo hwLo using hxLo_mem
    refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨u, rfl⟩ := hφ_surj y
      let ψ := FreeLattice.lift fun xb : L × Bool ↦ if xb.2 then wHi xb.1 else FreeLattice.of xb.1
      have hc : (FreeLattice.lift xLo).comp ψ = φ := by
        apply FreeLattice.hom_ext; rintro ⟨x, b⟩; cases b <;> [rfl; exact hwHi x]
      exact ⟨ψ u, DFunLike.congr_fun hc u⟩
    · obtain ⟨u, rfl⟩ := hφ_surj y
      let ψ := FreeLattice.lift fun xb : L × Bool ↦ if xb.2 then FreeLattice.of xb.1 else wLo xb.1
      have hc : (FreeLattice.lift xHi).comp ψ = φ := by
        apply FreeLattice.hom_ext; rintro ⟨x, b⟩; cases b <;> [exact hwLo x; rfl]
      exact ⟨ψ u, DFunLike.congr_fun hc u⟩
  have h14 : IsProjectiveLattice Lhat ↔ IsBoundedLattice Lhat ∧ SatisfiesWhitman Lhat :=
    (fg_isProjectiveLattice_tfae hfg).out 1 4
  have hproj_iff : IsBoundedLattice L ↔ IsProjectiveLattice Lhat :=
    ⟨fun hBL ↦ let ⟨hlo, hhi⟩ := hgen_of_bounded hBL
      isProjectiveLattice_of_bounded_adjoints hBL hfg hW f hf_surj hxLo_gal hxHi_gal hlo hhi,
     fun hP ↦ isBoundedLattice_of_surj_boundedHom hfg (h14.mp hP).1 f hf_surj hbf⟩
  refine ⟨Lhat, inferInstance, f, hfg, hW, hf_surj, hbf, hproj_iff, fun hBL ↦ ?_,
    fun hBL ↦ let ⟨hlo, hhi⟩ := hgen_of_bounded hBL; ⟨xLo, xHi, hxLo_gal, hxHi_gal, hlo, hhi⟩⟩
  refine ⟨hW, hf_surj, hbf, fun K _ hfgK hprojK g hg_surj ↦ ?_⟩
  obtain ⟨h, hh⟩ := hprojK Lhat L f hf_surj g
  refine ⟨h, ?_, hh⟩
  have hxLo_mem : ∀ x : L, ∃ u : K, h u = xLo x := fun x ↦ by
    obtain ⟨u, hu⟩ := dayInvLim_exists_preimage_false s₀ hs₀ bit hBL hfgK (S.subtype.comp h)
      (by rwa [show (dayProjZero s₀ hs₀ bit).comp (S.subtype.comp h) = f.comp h from rfl, hh])
      (x := (x, false)) rfl
    exact ⟨u, Subtype.ext hu⟩
  obtain ⟨hlo_surj, _⟩ := hgen_of_bounded hBL; choose uLo huLo using hxLo_mem
  intro y; obtain ⟨w, rfl⟩ := hlo_surj y
  have hc : h.comp (FreeLattice.lift uLo) = FreeLattice.lift xLo := by
    apply FreeLattice.hom_ext; exact huLo
  exact ⟨FreeLattice.lift uLo w, DFunLike.congr_fun hc w⟩

private def emptyLatticeHom {A B : Type*} [Lattice A] [Lattice B] [IsEmpty A] :
    LatticeHom A B where
  toFun a := isEmptyElim a
  map_sup' a := isEmptyElim a
  map_inf' a := isEmptyElim a

/-- **Day's `W`-Cover Construction for Finite Lattices**: every finite lattice `L : Type` admits a
finitely generated `(W)`-lattice `Lhat` with a surjective bounded homomorphism `f : Lhat ↠ L` such
that `L` is bounded iff `Lhat` is projective; moreover, when `L` is bounded, `f` is a bounded
projective `W`-cover (`IsBoundedWCover f`). -/
theorem exists_dayCover_of_finite (L : Type) [Lattice L] [Finite L] :
    ∃ (Lhat : Type) (_ : Lattice Lhat) (f : LatticeHom Lhat L),
      IsFinitelyGenerated Lhat ∧ SatisfiesWhitman Lhat ∧ Function.Surjective f ∧ IsBoundedHom f ∧
        (IsBoundedLattice L ↔ IsProjectiveLattice Lhat) ∧
        (IsBoundedLattice L → IsBoundedWCover f) := by
  by_cases hne : Nonempty L
  · obtain ⟨Lhat, _, f, h1, h2, h3, h4, h5, h6, _⟩ := dayCover_nonempty_core L
    exact ⟨Lhat, inferInstance, f, h1, h2, h3, h4, h5, h6⟩
  · rw [not_nonempty_iff] at hne
    refine ⟨L, inferInstance, LatticeHom.id L, IsFinitelyGenerated.of_finite,
      fun a ↦ isEmptyElim a, Function.surjective_id,
      ⟨fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩,
      ⟨fun _ _ _ _ _ _ _ _ ↦ ⟨emptyLatticeHom, by ext a; exact isEmptyElim a⟩,
       fun _ ↦ ⟨fun _ _ _ _ a ↦ isEmptyElim a, fun _ _ _ _ a ↦ isEmptyElim a⟩⟩,
      fun _ ↦ ⟨fun a ↦ isEmptyElim a, Function.surjective_id,
        ⟨fun a ↦ isEmptyElim a, fun a ↦ isEmptyElim a⟩,
        fun K _ _ _ g hg ↦ ⟨g, hg, rfl⟩⟩⟩

/-- **Day's Projectivity Theorem (`∀` direction)**: if `L : Type` is a finite bounded lattice, then
every finitely generated bounded projective `W`-cover of `L` is projective. -/
theorem isProjectiveLattice_of_isBoundedWCover_of_isBoundedLattice {L Lhat : Type} [Lattice L]
    [Finite L] [Lattice Lhat] (hBL : IsBoundedLattice L) (hfg : IsFinitelyGenerated Lhat)
    (f : LatticeHom Lhat L) (hcov : IsBoundedWCover f) : IsProjectiveLattice Lhat := by
  classical
  by_cases hne : Nonempty L
  · obtain ⟨G, _, fG, hfgG, _, hfG_surj, _, hprojG, _, hgenG⟩ := dayCover_nonempty_core L
    obtain ⟨βG, αG, hβG_gal, hαG_gal, hβG_surj, hαG_surj⟩ := hgenG hBL
    obtain ⟨h, hh_surj, hh_comp⟩ := hcov.2.2.2 G hfgG (hprojG.mp hBL) fG hfG_surj
    choose β hβ using fun x : L ↦ let ⟨u, hu⟩ := hcov.2.1 x; hcov.2.2.1.1 x ⟨u, hu.ge⟩
    choose α hα using fun x : L ↦ let ⟨u, hu⟩ := hcov.2.1 x; hcov.2.2.1.2 x ⟨u, hu.le⟩
    have hβ_gal : ∀ (x : L) (p : Lhat), x ≤ f p ↔ β x ≤ p := fun x p ↦
      ⟨fun hp ↦ (hβ x).2 hp, fun hp ↦ (hβ x).1.trans (OrderHomClass.mono f hp)⟩
    have hα_gal : ∀ (x : L) (p : Lhat), f p ≤ x ↔ p ≤ α x := fun x p ↦
      ⟨fun hp ↦ (hα x).2 hp, fun hp ↦ (OrderHomClass.mono f hp).trans (hα x).1⟩
    have hcomp_pt : ∀ u : G, f (h u) = fG u := fun u ↦ DFunLike.congr_fun hh_comp u
    have hhβ : ∀ x : L, h (βG x) = β x := fun x ↦ le_antisymm
      (let ⟨u, hu⟩ := hh_surj (β x)
       hu ▸ OrderHomClass.mono h ((hβG_gal x u).mp (by rw [← hcomp_pt u, hu]; exact (hβ x).1)))
      ((hβ_gal x _).mp (by rw [hcomp_pt (βG x)]; exact (hβG_gal x (βG x)).mpr le_rfl))
    have hhα : ∀ x : L, h (αG x) = α x := fun x ↦ le_antisymm
      ((hα_gal x _).mp (by rw [hcomp_pt (αG x)]; exact (hαG_gal x (αG x)).mpr le_rfl))
      (let ⟨u, hu⟩ := hh_surj (α x)
       hu ▸ OrderHomClass.mono h ((hαG_gal x u).mp (by rw [← hcomp_pt u, hu]; exact (hα x).1)))
    have hsurj_of : ∀ {γG : L → G} {γ : L → Lhat}, (∀ x, h (γG x) = γ x) →
        Function.Surjective (FreeLattice.lift γG) → Function.Surjective (FreeLattice.lift γ) :=
      fun {γG γ} hγ hγG y ↦ by
        obtain ⟨g, rfl⟩ := hh_surj y; obtain ⟨w, rfl⟩ := hγG g
        have hc : h.comp (FreeLattice.lift γG) = FreeLattice.lift γ := by
          apply FreeLattice.hom_ext; exact hγ
        exact ⟨w, (DFunLike.congr_fun hc w).symm⟩
    exact isProjectiveLattice_of_bounded_adjoints hBL hfg hcov.1 f hcov.2.1 hβ_gal hα_gal
      (hsurj_of hhβ hβG_surj) (hsurj_of hhα hαG_surj)
  · rw [not_nonempty_iff] at hne
    have : IsEmpty Lhat := ⟨fun x ↦ isEmptyElim (f x)⟩
    intro _ _ _ _ _ _ _; exact ⟨emptyLatticeHom, by ext a; exact isEmptyElim a⟩

/-- **Day's Boundedness–Projectivity Equivalence**: a finite lattice `L : Type` is bounded if and
only if it admits a finitely generated bounded projective `W`-cover that is projective. -/
theorem finite_isBoundedLattice_iff_exists_boundedWCover_projective
    (L : Type) [Lattice L] [Finite L] :
    IsBoundedLattice L ↔
      ∃ (Lhat : Type) (_ : Lattice Lhat) (f : LatticeHom Lhat L),
        IsFinitelyGenerated Lhat ∧ IsBoundedWCover f ∧ IsProjectiveLattice Lhat := by
  refine ⟨fun hBL ↦ ?_, fun ⟨Lhat, _, f, hfg, hcov, hproj⟩ ↦ ?_⟩
  · obtain ⟨Lhat, _, f, hfg, _, _, _, hproj_iff, hcov⟩ := exists_dayCover_of_finite L
    exact ⟨Lhat, inferInstance, f, hfg, hcov hBL, hproj_iff.mp hBL⟩
  · have h14 : IsProjectiveLattice Lhat ↔ IsBoundedLattice Lhat ∧ SatisfiesWhitman Lhat :=
      (fg_isProjectiveLattice_tfae hfg).out 1 4
    exact isBoundedLattice_of_surj_boundedHom hfg (h14.mp hproj).1 f hcov.2.1 hcov.2.2.1

end BoundedWCover

/-! ### Section 5: Residual Finite-Boundedness of Free Lattices and `PDL.FP S` -/

section ResidualFiniteBounded

private lemma isBoundedLattice_of_injective_finite {K L : Type} [Lattice K] [Lattice L] [Finite L]
    (hBL : IsBoundedLattice L) (ι : LatticeHom K L) (hι : Function.Injective ι) :
    IsBoundedLattice K := by
  have := Finite.of_injective ι hι
  have hfgK : IsFinitelyGenerated K := IsFinitelyGenerated.of_finite
  have ⟨s, hs⟩ := hfgK
  let φ : LatticeHom (FreeLattice ↥s) K := FreeLattice.lift (Subtype.val : ↥s → K)
  have hle : ∀ x y : K, ι x ≤ ι y ↔ x ≤ y := fun x y ↦
    ⟨fun h ↦ sup_eq_right.mp (hι (by rw [map_sup, sup_eq_right.mpr h])),
     fun h ↦ OrderHomClass.mono ι h⟩
  have hφ_lb : IsLowerBoundedHom φ := fun a ⟨u, hu⟩ ↦ by
    obtain ⟨w₀, hw₀⟩ := hBL.1 (FreeLattice ↥s) IsFinitelyGenerated.freeLattice (ι.comp φ) (ι a)
      ⟨u, (hle a (φ u)).mpr hu⟩
    exact ⟨w₀, (hle a (φ w₀)).mp hw₀.1, fun v hv ↦ hw₀.2 ((hle a (φ v)).mpr hv)⟩
  have hφ_ub : IsUpperBoundedHom φ := fun a ⟨u, hu⟩ ↦ by
    obtain ⟨w₀, hw₀⟩ := hBL.2 (FreeLattice ↥s) IsFinitelyGenerated.freeLattice (ι.comp φ) (ι a)
      ⟨u, (hle (φ u) a).mpr hu⟩
    exact ⟨w₀, (hle (φ w₀) a).mp hw₀.1, fun v hv ↦ hw₀.2 ((hle (φ v) a).mpr hv)⟩
  exact ⟨(isLowerBoundedLattice_iff_free hfgK).mpr ⟨↥s, inferInstance, φ, hs, hφ_lb⟩,
    (isUpperBoundedLattice_iff_free hfgK).mpr ⟨↥s, inferInstance, φ, hs, hφ_ub⟩⟩

/-- **Residual Finite-Boundedness of Free Lattices**: for any finite type `X : Type` and any finite
set `R : Finset (FreeLattice X × FreeLattice X)` of non-inclusions in `FreeLattice X`, there exists
a finite bounded lattice `Q` and a lattice homomorphism `π : FreeLattice X → Q` preserving every
non-inclusion in `R`. -/
theorem _root_.FreeLattice.exists_finite_bounded_quotient_separating {X : Type} [Finite X]
    (R : Finset (FreeLattice X × FreeLattice X)) (hsep : ∀ p ∈ R, ¬ p.1 ≤ p.2) :
    ∃ (Q : Type) (_ : Lattice Q) (_ : Finite Q) (π : LatticeHom (FreeLattice X) Q),
      Function.Surjective π ∧ IsBoundedLattice Q ∧ ∀ p ∈ R, ¬ π p.1 ≤ π p.2 := by
  classical
  by_cases hne : Nonempty X
  · have hfinFD : Finite (FreeDistribLattice X) := inferInstance
    have hBFD : IsBoundedLattice (FreeDistribLattice X) :=
      PaperLib.Lattice.isBoundedLattice_of_finite_distrib
    let s₀ : X → FreeDistribLattice X := FreeDistribLattice.of
    have hs₀ : Function.Surjective (FreeLattice.lift s₀) := FreeLattice.toFreeDistrib_surjective
    let bit : X → Bool := fun _ ↦ false
    let S := (⊤ : Sublattice (FreeLattice X)).map (dayHom s₀ hs₀ bit)
    let φ : LatticeHom (FreeLattice X) S := rangeHom (dayHom s₀ hs₀ bit)
    have hW : SatisfiesWhitman S := dayRange_satisfiesWhitman s₀ hs₀ bit
    have ⟨hx_inj, hx_indep⟩ := freeDistrib_gen_indep_pullback
      ((dayProjZero s₀ hs₀ bit).comp S.subtype) (fun x ↦ φ (FreeLattice.of x)) fun _ ↦ rfl
    have hφ_eq : φ = FreeLattice.lift (fun x ↦ φ (FreeLattice.of x)) := by
      apply FreeLattice.hom_ext; intro x; rfl
    have hφ_le : ∀ u v : FreeLattice X, φ u ≤ φ v ↔ u ≤ v := fun u v ↦ by
      rw [hφ_eq]; exact hW.lift_le_iff_of_isIndependent_range hx_inj hx_indep u v
    have hex_k : ∀ p : FreeLattice X × FreeLattice X,
        p ∈ R → ∃ k : ℕ, ¬ (dayHom s₀ hs₀ bit p.1).1 k ≤ (dayHom s₀ hs₀ bit p.2).1 k := by
      intro p hp; by_contra! hall; exact hsep p hp ((hφ_le p.1 p.2).mp hall)
    choose kf hkf using fun p : R ↦ hex_k p.1 p.2
    let k₀ : ℕ := R.attach.sup kf
    refine ⟨(daySeq s₀ hs₀ bit k₀).carrier, inferInstance, inferInstance,
      FreeLattice.lift (daySeq s₀ hs₀ bit k₀).gen, (daySeq s₀ hs₀ bit k₀).surj,
      daySeq_isBoundedLattice s₀ hs₀ bit hBFD k₀, fun p hp hle ↦ ?_⟩
    exact hkf ⟨p, hp⟩ (dayInvLim_le_of_le_index s₀ hs₀ bit
      (Finset.le_sup (Finset.mem_attach R ⟨p, hp⟩)) hle)
  · rw [not_nonempty_iff] at hne
    have hEmptyFL : IsEmpty (FreeLattice X) := ⟨fun w ↦ by
      refine FreeLattice.ind (fun t ↦ ?_) w
      induction t with
      | var x => exact isEmptyElim x
      | sup _ _ ih _ => exact ih
      | inf _ _ ih _ => exact ih⟩
    refine ⟨FreeLattice X, inferInstance, inferInstance, LatticeHom.id _, Function.surjective_id,
      ⟨fun _ _ _ _ a ↦ isEmptyElim a, fun _ _ _ _ a ↦ isEmptyElim a⟩,
      fun p _ ↦ isEmptyElim p.1⟩

end ResidualFiniteBounded

end Lattice

namespace PDL

namespace FP

open PaperLib.PDL (FP)
open PaperLib.PDL.FP (embed mkHom mkHom_surjective)

/-- If `S` is a finite partially defined lattice and `f : FP S → G` is a lattice homomorphism into
a projective lattice `G` preserving every non-inclusion in `R_`, then there exists a finite bounded
lattice `Q` and a surjective homomorphism `q : FP S ↠ Q` preserving every non-inclusion in `R_`. -/
theorem exists_finite_bounded_quotient_of_hom_projective
    {S G : Type} [PartialOrder S] [PartiallyDefinedLattice S] [Finite S]
    [Lattice G] (hproj : Lattice.IsProjectiveLattice G)
    (f : LatticeHom (FP S) G) (R_ : Finset (S × S))
    (hsep : ∀ p ∈ R_, ¬ f (embed p.1) ≤ f (embed p.2)) :
    ∃ (Q : Type) (_ : Lattice Q) (_ : Finite Q) (q : LatticeHom (FP S) Q),
      Function.Surjective q ∧ Lattice.IsBoundedLattice Q ∧
        ∀ p ∈ R_, ¬ q (embed p.1) ≤ q (embed p.2) := by
  classical
  let G₀ := (⊤ : Sublattice (FP S)).map f
  let f₀ : LatticeHom (FP S) G₀ := Lattice.rangeHom f
  have hfg_G₀ : Lattice.IsFinitelyGenerated G₀ :=
    Lattice.isFinitelyGenerated_of_surj_free (f₀.comp mkHom)
      ((Lattice.rangeHom_surjective f).comp mkHom_surjective)
  have hG12 : Lattice.IsProjectiveLattice G ↔ ∃ Y : Type, Lattice.IsRetractOf G (FreeLattice Y) :=
    (Lattice.isProjectiveLattice_tfae G).out 1 2
  obtain ⟨Y, r, i, hri⟩ := hG12.mp hproj
  have hi_inj : Function.Injective (i.comp G₀.subtype) := fun a b hab ↦ Subtype.ext <|
    (DFunLike.congr_fun hri a.1).symm.trans ((congrArg r hab).trans (DFunLike.congr_fun hri b.1))
  have hG₀21 : (∃ (Z : Type) (ι : LatticeHom G₀ (FreeLattice Z)), Function.Injective ι) ↔
      Lattice.IsProjectiveLattice G₀ := (Lattice.fg_isProjectiveLattice_tfae hfg_G₀).out 2 1
  have hproj_G₀ : Lattice.IsProjectiveLattice G₀ := hG₀21.mp ⟨Y, i.comp G₀.subtype, hi_inj⟩
  obtain ⟨s, hs⟩ := hfg_G₀
  have hG₀13 : Lattice.IsProjectiveLattice G₀ ↔
      ∀ (K : Type) [Lattice K] (g : LatticeHom K G₀),
        Function.Surjective g → ∃ ι : LatticeHom G₀ K, g.comp ι = LatticeHom.id G₀ :=
    (Lattice.isProjectiveLattice_tfae G₀).out 1 3
  obtain ⟨ι, hι⟩ := hG₀13.mp hproj_G₀ (FreeLattice ↥s) (FreeLattice.lift (Subtype.val : ↥s → G₀)) hs
  let φ : LatticeHom (FP S) (FreeLattice ↥s) := ι.comp f₀
  have hφ_sep : ∀ p ∈ R_, ¬ φ (embed p.1) ≤ φ (embed p.2) := fun p hp hle ↦ by
    have h1 := OrderHomClass.mono (FreeLattice.lift (Subtype.val : ↥s → G₀)) hle
    have h2 : (FreeLattice.lift (Subtype.val : ↥s → G₀)) (φ (embed p.1)) = f₀ (embed p.1) :=
      DFunLike.congr_fun hι (f₀ (embed p.1))
    have h3 : (FreeLattice.lift (Subtype.val : ↥s → G₀)) (φ (embed p.2)) = f₀ (embed p.2) :=
      DFunLike.congr_fun hι (f₀ (embed p.2))
    rw [h2, h3] at h1; exact hsep p hp h1
  let R' : Finset (FreeLattice ↥s × FreeLattice ↥s) :=
    R_.image fun p ↦ (φ (embed p.1), φ (embed p.2))
  obtain ⟨M, _, _, π, _, hBM, hπ_sep⟩ := FreeLattice.exists_finite_bounded_quotient_separating R'
    fun q hq ↦ let ⟨p, hp, hpe⟩ := Finset.mem_image.mp hq; hpe ▸ hφ_sep p hp
  let Q := (⊤ : Sublattice (FP S)).map (π.comp φ)
  refine ⟨Q, inferInstance, Subtype.finite, Lattice.rangeHom (π.comp φ),
    Lattice.rangeHom_surjective _,
    Lattice.isBoundedLattice_of_injective_finite hBM Q.subtype Subtype.coe_injective,
    fun p hp hle ↦ hπ_sep (φ (embed p.1), φ (embed p.2)) (Finset.mem_image_of_mem _ hp) hle⟩

/-- If `S` is a finite partially defined lattice and `ρ : FP S → FP S` is an endomorphism with
projective image `(⊤ : Sublattice (FP S)).map ρ` (in particular, a projective retraction
`ρ.comp ρ = ρ`) separating every pair in `R_`, then there exists a finite bounded lattice `Q` and
a surjective homomorphism `q : FP S ↠ Q` separating every pair in `R_`. -/
theorem exists_projective_quotient_finite_bounded
    {S : Type} [PartialOrder S] [PartiallyDefinedLattice S] [Finite S]
    (ρ : LatticeHom (FP S) (FP S))
    (hproj : Lattice.IsProjectiveLattice ((⊤ : Sublattice (FP S)).map ρ))
    (R_ : Finset (S × S))
    (hsep : ∀ p ∈ R_, ¬ ρ (embed p.1) ≤ ρ (embed p.2)) :
    ∃ (Q : Type) (_ : Lattice Q) (_ : Finite Q) (q : LatticeHom (FP S) Q),
      Function.Surjective q ∧ Lattice.IsBoundedLattice Q ∧
        ∀ p ∈ R_, ¬ q (embed p.1) ≤ q (embed p.2) :=
  exists_finite_bounded_quotient_of_hom_projective hproj (Lattice.rangeHom ρ) R_ hsep

end FP

end PDL

/-! ### Section 6: `[Nontrivial]` Positive and Negative Witnesses -/

namespace Lattice

section Witnesses

/-- Positive witness: the nontrivial finite bounded lattice `Bool` admits a finitely generated
projective bounded `W`-cover. -/
theorem bool_exists_boundedWCover_projective :
    ∃ (Lhat : Type) (_ : Lattice Lhat) (f : LatticeHom Lhat Bool),
      IsFinitelyGenerated Lhat ∧ IsBoundedWCover f ∧ IsProjectiveLattice Lhat :=
  (finite_isBoundedLattice_iff_exists_boundedWCover_projective Bool).mp
    PaperLib.Lattice.isBoundedLattice_of_finite_distrib

/-- Negative witness: the nontrivial finite non-bounded lattice `DiamondM3` admits no finitely
generated projective bounded `W`-cover. -/
theorem diamondM3_not_exists_boundedWCover_projective :
    ¬ ∃ (Lhat : Type) (_ : Lattice Lhat) (f : LatticeHom Lhat DiamondM3),
      IsFinitelyGenerated Lhat ∧ IsBoundedWCover f ∧ IsProjectiveLattice Lhat := fun h ↦
  DiamondM3.not_isLowerBounded_not_isProjective_diamondM3.2.1
    ((finite_isBoundedLattice_iff_exists_boundedWCover_projective DiamondM3).mpr h).1

end Witnesses

end Lattice
