module

public import PaperLib.KnotTheory.RandomDiagram.PatternOccurrence

import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Connect-Sum Splicing Equivalence and Exterior Diagram Decomposition

This module establishes the algebraic cycle-merging theory for edge-splicing of planar diagram
codes and the exterior diagram code decomposition of any two-leg tangle occurrence:
* permutation cycle-merging algebra under a single transposition
  (`sameCycle_swap_mul_iff_of_not_sameCycle`) and disjoint-sum orbit additivity
  (`orbitCount_sumCongr`);
* unified connect-sum splicing equivalence `IsSplicedEquiv` giving exact `crossingComponentCount`
  additivity, `IsPlanar` equivalence, face-cycle restriction, and `IsReduced` equivalence;
* the exterior diagram code `PatternOccurrence.exteriorCode` of an occurrence
  `ι : PatternOccurrence P rP D rD` in a connected host diagram
  (`\label{prop:rd-pattern-sharpness}`(2)), proving connectivity, component-count decomposition,
  planarity equivalence, and reducedness equivalence.

## Main declarations

* `TauCeti.PDCode.IsSplicedEquiv`, `TauCeti.PDCode.IsSplicedEquiv.crossingComponentCount_eq`,
  `TauCeti.PDCode.IsSplicedEquiv.isPlanar_iff`,
  `TauCeti.PDCode.IsSplicedEquiv.sameCycle_facePerm_inl_iff`,
  `TauCeti.PDCode.IsSplicedEquiv.sameCycle_facePerm_inr_iff`,
  `TauCeti.PDCode.IsSplicedEquiv.isReduced_iff`.
* `TauCeti.PDCode.PatternOccurrence.lt_crossings`,
  `TauCeti.PDCode.PatternOccurrence.exteriorEdgeRoot`,
  `TauCeti.PDCode.PatternOccurrence.exteriorCode`,
  `TauCeti.PDCode.PatternOccurrence.exteriorFullEquiv`,
  `TauCeti.PDCode.PatternOccurrence.isSplicedEquiv_exteriorCode`,
  `TauCeti.PDCode.PatternOccurrence.isConnected_exteriorCode`,
  `TauCeti.PDCode.PatternOccurrence.crossingComponentCount_eq`,
  `TauCeti.PDCode.PatternOccurrence.isPlanar_iff`,
  `TauCeti.PDCode.PatternOccurrence.isReduced_iff`.
-/

public section

open scoped Finset

namespace TauCeti

open Equiv Equiv.Perm

namespace PDCode

section PermSwapOrbits

private theorem permCongr_zpow {α β : Type*} (e : α ≃ β) (σ : Perm α) (m : ℤ) :
    e.permCongr (σ ^ m) = e.permCongr σ ^ m := by
  induction m using Int.induction_on with
  | zero => ext b; simp [Equiv.permCongr_apply]
  | succ k ih => rw [zpow_add_one, Equiv.permCongr_mul, ih, zpow_add_one]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.permCongr_mul, ih, zpow_sub_one]
    congr 1

private theorem sumCongr_zpow_inl {α β : Type*} (σ : Perm α) (τ : Perm β) (a : α) (n : ℤ) :
    (Perm.sumCongr σ τ ^ n) (.inl a) = .inl ((σ ^ n) a) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply, ih, zpow_one_add, Perm.mul_apply]; rfl
  | pred k ih =>
    rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by omega, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
      zpow_add, zpow_neg_one, Perm.mul_apply]
    change (Perm.sumCongr σ⁻¹ τ⁻¹) _ = _; rfl

private theorem sumCongr_zpow_inr {α β : Type*} (σ : Perm α) (τ : Perm β) (b : β) (n : ℤ) :
    (Perm.sumCongr σ τ ^ n) (.inr b) = .inr ((τ ^ n) b) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply, ih, zpow_one_add, Perm.mul_apply]; rfl
  | pred k ih =>
    rw [show (-↑k - 1 : ℤ) = -1 + (-↑k) by omega, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
      zpow_add, zpow_neg_one, Perm.mul_apply]
    change (Perm.sumCongr σ⁻¹ τ⁻¹) _ = _; rfl

private theorem sameCycle_sumCongr_inl_iff {α β : Type*} (σ : Perm α) (τ : Perm β) (a b : α) :
    (Perm.sumCongr σ τ).SameCycle (.inl a) (.inl b) ↔ σ.SameCycle a b := by
  constructor
  · rintro ⟨m, hm⟩
    rw [sumCongr_zpow_inl] at hm
    exact ⟨m, Sum.inl.inj hm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, sumCongr_zpow_inl σ τ a m⟩

private theorem sameCycle_sumCongr_inr_iff {α β : Type*} (σ : Perm α) (τ : Perm β) (a b : β) :
    (Perm.sumCongr σ τ).SameCycle (.inr a) (.inr b) ↔ τ.SameCycle a b := by
  constructor
  · rintro ⟨m, hm⟩
    rw [sumCongr_zpow_inr] at hm
    exact ⟨m, Sum.inr.inj hm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, sumCongr_zpow_inr σ τ a m⟩

private theorem not_sameCycle_sumCongr_inl_inr {α β : Type*} (σ : Perm α) (τ : Perm β)
    (a : α) (b : β) : ¬ (Perm.sumCongr σ τ).SameCycle (.inl a) (.inr b) := by
  rintro ⟨m, hm⟩
  rw [sumCongr_zpow_inl] at hm
  exact Sum.inl_ne_inr hm

private theorem orbitCount_sumCongr {α β : Type*} [Finite α] [Finite β]
    (σ : Perm α) (τ : Perm β) :
    orbitCount (Perm.sumCongr σ τ) = orbitCount σ + orbitCount τ := by
  classical
  rw [orbitCount_def, orbitCount_def, orbitCount_def]
  let e : Quotient (SameCycle.setoid σ) ⊕ Quotient (SameCycle.setoid τ) ≃
      Quotient (SameCycle.setoid (Perm.sumCongr σ τ)) :=
    { toFun := Sum.elim
        (Quotient.lift (fun a ↦ Quotient.mk _ (.inl a)) fun _ _ h ↦
          Quotient.sound ((sameCycle_sumCongr_inl_iff σ τ _ _).mpr h))
        (Quotient.lift (fun b ↦ Quotient.mk _ (.inr b)) fun _ _ h ↦
          Quotient.sound ((sameCycle_sumCongr_inr_iff σ τ _ _).mpr h))
      invFun := Quotient.lift
        (Sum.elim (fun a ↦ .inl (Quotient.mk _ a)) (fun b ↦ .inr (Quotient.mk _ b)))
        (fun x y h ↦ by
          cases x with
          | inl a =>
            cases y with
            | inl a' =>
              exact congrArg Sum.inl (Quotient.sound ((sameCycle_sumCongr_inl_iff σ τ a a').mp h))
            | inr b' => exact absurd h (not_sameCycle_sumCongr_inl_inr σ τ a b')
          | inr b =>
            cases y with
            | inl a' => exact absurd h.symm (not_sameCycle_sumCongr_inl_inr σ τ a' b)
            | inr b' =>
              exact congrArg Sum.inr (Quotient.sound ((sameCycle_sumCongr_inr_iff σ τ b b').mp h)))
      left_inv := fun s ↦ by
        rcases s with q | q <;> induction q using Quotient.inductionOn <;> rfl
      right_inv := fun q ↦ by
        induction q using Quotient.inductionOn with
        | h x => cases x <;> rfl }
  rw [← Nat.card_congr e, Nat.card_sum]

private theorem exists_pow_of_sameCycle {α : Type*} [Finite α] {σ : Perm α} {a b : α}
    (h : σ.SameCycle a b) : ∃ m : ℕ, (σ ^ m) a = b := by
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨k, rfl⟩ := h
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  have hpow_ord : σ ^ (orderOf σ : ℤ) = 1 := by exact_mod_cast pow_orderOf_eq_one σ
  let r : ℤ := k % (orderOf σ : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg k (by positivity)
  refine ⟨r.toNat, ?_⟩
  have hk : k = (orderOf σ : ℤ) * (k / (orderOf σ : ℤ)) + r := by
    rw [Int.mul_ediv_add_emod]
  have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
  calc
    (σ ^ r.toNat) a = (σ ^ (r.toNat : ℤ)) a := by rw [zpow_natCast]
    _ = (σ ^ r) a := by rw [hr_eq]
    _ = ((σ ^ (orderOf σ : ℤ)) ^ (k / (orderOf σ : ℤ)) * σ ^ r) a := by
          rw [hpow_ord, one_zpow, one_mul]
    _ = (σ ^ k) a := by rw [← zpow_mul, ← zpow_add, ← hk]

private theorem sameCycle_swap_mul_iff_of_not_sameCycle {α : Type*} [Finite α] [DecidableEq α]
    {σ : Perm α} {x y : α} (hxy : ¬ σ.SameCycle x y) (p q : α) :
    (Equiv.swap x y * σ).SameCycle p q ↔
      σ.SameCycle p q ∨ (σ.SameCycle p x ∧ σ.SameCycle q y) ∨
        (σ.SameCycle p y ∧ σ.SameCycle q x) := by
  classical
  set τ : Perm α := Equiv.swap x y * σ
  have hτ_xy : τ.SameCycle x y :=
    sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle (σ.injective.mem_periodicPts y) hxy
  let R : α → α → Prop := fun a b ↦
    σ.SameCycle a b ∨ (σ.SameCycle a x ∧ σ.SameCycle b y) ∨ (σ.SameCycle a y ∧ σ.SameCycle b x)
  have hR_symm : ∀ {a b}, R a b → R b a := by
    rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl h.symm
    · exact .inr (.inr ⟨h2, h1⟩)
    · exact .inr (.inl ⟨h2, h1⟩)
  have hR_trans : ∀ {a b c}, R a b → R b c → R a c := by
    rintro a b c (hab | ⟨hax, hby⟩ | ⟨hay, hbx⟩) (hbc | ⟨hbx', hcy⟩ | ⟨hby', hcx⟩)
    · exact .inl (hab.trans hbc)
    · exact .inr (.inl ⟨hab.trans hbx', hcy⟩)
    · exact .inr (.inr ⟨hab.trans hby', hcx⟩)
    · exact .inr (.inl ⟨hax, hbc.symm.trans hby⟩)
    · exact absurd (hbx'.symm.trans hby) hxy
    · exact .inl (hax.trans hcx.symm)
    · exact .inr (.inr ⟨hay, hbc.symm.trans hbx⟩)
    · exact .inl (hay.trans hcy.symm)
    · exact absurd (hbx.symm.trans hby') hxy
  have hR_step (z : α) : R z (τ z) := by
    by_cases h1 : σ z = x
    · exact .inr (.inl ⟨⟨1, by simpa using h1⟩, by
        rw [show τ z = y by simp [τ, Perm.mul_apply, h1]]⟩)
    by_cases h2 : σ z = y
    · exact .inr (.inr ⟨⟨1, by simpa using h2⟩, by
        rw [show τ z = x by simp [τ, Perm.mul_apply, h2]]⟩)
    · exact .inl ⟨1, by simp [τ, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]⟩
  have hτ_to_R : ∀ {a b}, τ.SameCycle a b → R a b := by
    rintro a b ⟨k, rfl⟩
    induction k using Int.induction_on with
    | zero => exact .inl (SameCycle.refl _ _)
    | succ n ih =>
      rw [add_comm (n : ℤ) 1, zpow_one_add, Perm.mul_apply]
      exact hR_trans ih (hR_step _)
    | pred n ih =>
      rw [show (-↑n - 1 : ℤ) = -1 + (-↑n) by omega, zpow_add, zpow_neg_one, Perm.mul_apply]
      have hs' := hR_step (τ⁻¹ ((τ ^ (-(n : ℤ))) a))
      rw [show τ (τ⁻¹ ((τ ^ (-(n : ℤ))) a)) = (τ ^ (-(n : ℤ))) a from τ.apply_symm_apply _] at hs'
      exact hR_trans ih (hR_symm hs')
  have hreach_x : ∀ z, (σ.SameCycle z x ∨ σ.SameCycle z y) → τ.SameCycle z x := by
    intro z hz
    have hex : ∃ m : ℕ, (σ ^ m) z = x ∨ (σ ^ m) z = y := by
      rcases hz with hzx | hzy
      · obtain ⟨m, hm⟩ := exists_pow_of_sameCycle hzx
        exact ⟨m, .inl hm⟩
      · obtain ⟨m, hm⟩ := exists_pow_of_sameCycle hzy
        exact ⟨m, .inr hm⟩
    let m := Nat.find hex
    have hm_spec : (σ ^ m) z = x ∨ (σ ^ m) z = y := Nat.find_spec hex
    have hm_min : ∀ j < m, (σ ^ j) z ≠ x ∧ (σ ^ j) z ≠ y := fun j hj ↦ by
      have hnot := Nat.find_min hex hj
      exact ⟨fun h ↦ hnot (.inl h), fun h ↦ hnot (.inr h)⟩
    have hpow_eq : ∀ j, j < m → (τ ^ j) z = (σ ^ j) z := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hstep := ih (Nat.lt_of_succ_lt hj)
        rw [pow_succ', Perm.mul_apply, hstep, pow_succ', Perm.mul_apply]
        have hne := hm_min (j + 1) hj
        rw [pow_succ', Perm.mul_apply] at hne
        exact Equiv.swap_apply_of_ne_of_ne hne.1 hne.2
    cases hm_eq : m with
    | zero =>
      rw [hm_eq, pow_zero, Perm.one_apply] at hm_spec
      rcases hm_spec with rfl | rfl
      · exact SameCycle.refl _ _
      · exact hτ_xy.symm
    | succ k =>
      have hτ_succ : (τ ^ (k + 1)) z = Equiv.swap x y ((σ ^ (k + 1)) z) := by
        rw [pow_succ', Perm.mul_apply, hpow_eq k (by omega), pow_succ', Perm.mul_apply]
        rfl
      rw [hm_eq] at hm_spec
      rcases hm_spec with hx' | hy'
      · rw [hx', Equiv.swap_apply_left] at hτ_succ
        have hzy : τ.SameCycle z y := ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hτ_succ⟩
        exact hzy.trans hτ_xy.symm
      · rw [hy', Equiv.swap_apply_right] at hτ_succ
        exact ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hτ_succ⟩
  constructor
  · exact hτ_to_R
  · intro hR
    rcases hR with hpq | ⟨hpx, hqy⟩ | ⟨hpy, hqx⟩
    · by_cases hpxy : σ.SameCycle p x ∨ σ.SameCycle p y
      · have hqxy : σ.SameCycle q x ∨ σ.SameCycle q y :=
          hpxy.elim (fun h ↦ .inl (hpq.symm.trans h)) (fun h ↦ .inr (hpq.symm.trans h))
        exact (hreach_x p hpxy).trans (hreach_x q hqxy).symm
      · obtain ⟨m, hm⟩ := exists_pow_of_sameCycle hpq
        have hpow : ∀ j : ℕ, (τ ^ j) p = (σ ^ j) p := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
            have hne1 : σ ((σ ^ j) p) ≠ x := fun h ↦ hpxy (.inl
              ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact h⟩)
            have hne2 : σ ((σ ^ j) p) ≠ y := fun h ↦ hpxy (.inr
              ⟨((j + 1 : ℕ) : ℤ), by rw [zpow_natCast, pow_succ', Perm.mul_apply]; exact h⟩)
            exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
        exact ⟨(m : ℤ), by rw [zpow_natCast, hpow]; exact hm⟩
    · exact (hreach_x p (.inl hpx)).trans (hreach_x q (.inr hqy)).symm
    · exact (hreach_x p (.inr hpy)).trans (hreach_x q (.inl hqx)).symm

private theorem orbitCount_conj {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    orbitCount (e.permCongr σ) = orbitCount σ := by
  rw [orbitCount_def, orbitCount_def]
  have hsc (a b : α) : (e.permCongr σ).SameCycle (e a) (e b) ↔ σ.SameCycle a b := by
    constructor
    · rintro ⟨m, hm⟩
      rw [← permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hm
      exact ⟨m, e.injective hm⟩
    · rintro ⟨m, rfl⟩
      exact ⟨m, by rw [← permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply]⟩
  let q : Quotient (SameCycle.setoid σ) ≃ Quotient (SameCycle.setoid (e.permCongr σ)) :=
    { toFun := Quotient.lift (fun a ↦ Quotient.mk _ (e a)) fun _ _ h ↦
        Quotient.sound ((hsc _ _).mpr h)
      invFun := Quotient.lift (fun b ↦ Quotient.mk _ (e.symm b)) fun b₁ b₂ h ↦ by
        change (e.permCongr σ).SameCycle b₁ b₂ at h
        exact Quotient.sound ((hsc _ _).mp (by simpa using h))
      left_inv := fun x ↦ by induction x using Quotient.inductionOn; simp
      right_inv := fun y ↦ by induction y using Quotient.inductionOn; simp }
  exact (Nat.card_congr q).symm

end PermSwapOrbits

section SplicedEquiv

variable {k m n : ℕ}

/-- Algebraic connect-sum splicing equivalence identifying a diagram code `D : PDCode n` with the
edge-splice of `(P, rP)` and `(R, rR)` along a half-edge bijection
`Φ : Fin (4 * k) ⊕ Fin (4 * m) ≃ Fin (4 * n)`. -/
structure IsSplicedEquiv (P : PDCode k) (rP : Fin (4 * k))
    (R : PDCode m) (rR : Fin (4 * m)) (D : PDCode n)
    (Φ : Fin (4 * k) ⊕ Fin (4 * m) ≃ Fin (4 * n)) : Prop where
  /-- Crossing count additivity `n = k + m`. -/
  crossings_eq : n = k + m
  /-- `Φ` conjugates `D.crossingRotation` to `Perm.sumCongr` of rotations. -/
  rot_conj :
    Φ.permCongr (Perm.sumCongr P.crossingRotation R.crossingRotation) = D.crossingRotation
  /-- `Φ` conjugates `D.edgePair` to the two-transposition splice of `edgePair`s. -/
  edge_conj :
    Φ.permCongr
      (Equiv.swap (.inl (P.edgePair.val rP)) (.inr rR) *
        Equiv.swap (.inl rP) (.inr (R.edgePair.val rR)) *
        Perm.sumCongr P.edgePair.val R.edgePair.val) = D.edgePair.val

namespace IsSplicedEquiv

variable {P : PDCode k} {rP : Fin (4 * k)} {R : PDCode m} {rR : Fin (4 * m)} {D : PDCode n}
  {Φ : Fin (4 * k) ⊕ Fin (4 * m) ≃ Fin (4 * n)}

private theorem splice_edge_right_eq :
    Equiv.swap (α := Fin (4 * k) ⊕ Fin (4 * m)) (.inl (P.edgePair.val rP)) (.inr rR) *
        Equiv.swap (.inl rP) (.inr (R.edgePair.val rR)) *
        Perm.sumCongr P.edgePair.val R.edgePair.val =
      Perm.sumCongr P.edgePair.val R.edgePair.val *
        Equiv.swap (.inl rP) (.inr (R.edgePair.val rR)) *
        Equiv.swap (.inl (P.edgePair.val rP)) (.inr rR) := by
  have hrP : rP ≠ P.edgePair.val rP := (P.edgePair.apply_ne rP).symm
  have hrR : rR ≠ R.edgePair.val rR := (R.edgePair.apply_ne rR).symm
  ext z
  rcases z with h | h
  · by_cases h1 : h = rP
    · subst h1; simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hrP, hrP.symm]
    by_cases h2 : h = P.edgePair.val rP
    · subst h2; simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hrR, hrR.symm]
    have h1' : P.edgePair.val h ≠ rP := fun heq ↦ h2 (by rw [← heq, P.edgePair.apply_apply])
    have h2' : P.edgePair.val h ≠ P.edgePair.val rP := fun heq ↦ h1 (P.edgePair.val.injective heq)
    simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h1', h2']
  · by_cases h1 : h = rR
    · subst h1; simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hrP, hrP.symm]
    by_cases h2 : h = R.edgePair.val rR
    · subst h2; simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, hrR, hrR.symm]
    have h1' : R.edgePair.val h ≠ rR := fun heq ↦ h2 (by rw [← heq, R.edgePair.apply_apply])
    have h2' : R.edgePair.val h ≠ R.edgePair.val rR := fun heq ↦ h1 (R.edgePair.val.injective heq)
    simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h1, h2, h1', h2']

private theorem turn_conj (h : IsSplicedEquiv P rP R rR D Φ) :
    Φ.permCongr (Perm.sumCongr P.crossingTurn R.crossingTurn) = D.crossingTurn := by
  rw [← D.crossingRotation_sq, ← h.rot_conj, sq, ← Equiv.permCongr_mul,
    ← P.crossingRotation_sq, ← R.crossingRotation_sq, sq, sq, Perm.sumCongr_mul]

private theorem face_conj (h : IsSplicedEquiv P rP R rR D Φ) :
    Φ.permCongr
      (Equiv.swap (.inl (P.edgePair.val rP)) (.inr rR) *
        (Equiv.swap (.inl rP) (.inr (R.edgePair.val rR)) *
          Perm.sumCongr P.facePerm R.facePerm)) = D.facePerm := by
  rw [D.facePerm_def, ← h.edge_conj, ← h.rot_conj, ← Equiv.permCongr_mul]
  congr 1
  simp only [mul_assoc, Perm.sumCongr_mul, ← facePerm_def]

/-- **Component-count additivity (`\label{prop:rd-pattern-sharpness}`(2))**: edge-splicing satisfies
`D.crossingComponentCount = P.crossingComponentCount + R.crossingComponentCount - 1`. -/
theorem crossingComponentCount_eq (h : IsSplicedEquiv P rP R rR D Φ) :
    D.crossingComponentCount = P.crossingComponentCount + R.crossingComponentCount - 1 := by
  set a : Fin (4 * k) ⊕ Fin (4 * m) := .inl rP
  set b : Fin (4 * k) ⊕ Fin (4 * m) := .inl (P.edgePair.val rP)
  set u : Fin (4 * k) ⊕ Fin (4 * m) := .inr rR
  set v : Fin (4 * k) ⊕ Fin (4 * m) := .inr (R.edgePair.val rR)
  set κ₀ : Perm (Fin (4 * k) ⊕ Fin (4 * m)) := Perm.sumCongr P.componentPerm R.componentPerm
  have hκ_conj :
      Φ.permCongr (κ₀ * Equiv.swap a v * Equiv.swap b u) = D.componentPerm := by
    rw [D.componentPerm_def, ← h.turn_conj, ← h.edge_conj, splice_edge_right_eq,
      ← Equiv.permCongr_mul]
    congr 1
    simp only [κ₀, a, b, u, v, ← mul_assoc, Perm.sumCongr_mul, ← componentPerm_def]
  have h1_not : ¬ κ₀.SameCycle a v := not_sameCycle_sumCongr_inl_inr _ _ _ _
  have h1_orb : orbitCount (κ₀ * Equiv.swap a v) + 1 = orbitCount κ₀ :=
    orbitCount_mul_swap_add_one_of_not_sameCycle h1_not
  have h2_not : ¬ (κ₀ * Equiv.swap a v).SameCycle b u := by
    intro hbu
    have hconj : (Equiv.swap a v * κ₀).SameCycle (Equiv.swap a v b) (Equiv.swap a v u) := by
      obtain ⟨t, ht⟩ := hbu
      refine ⟨t, ?_⟩
      have hsemi : SemiconjBy (Equiv.swap a v) (κ₀ * Equiv.swap a v) (Equiv.swap a v * κ₀) := by
        simp [SemiconjBy, mul_assoc]
      have hp := congrArg (fun g : Perm _ ↦ g b) (hsemi.zpow_right t)
      simp only [Perm.mul_apply, ht] at hp
      exact hp.symm
    have hba : b ≠ a := fun heq ↦ P.edgePair.apply_ne rP (Sum.inl.inj heq)
    have hbv : b ≠ v := Sum.inl_ne_inr
    have hua : u ≠ a := Sum.inr_ne_inl
    have huv : u ≠ v := fun heq ↦ R.edgePair.apply_ne rR (Sum.inr.inj heq).symm
    rw [Equiv.swap_apply_of_ne_of_ne hba hbv, Equiv.swap_apply_of_ne_of_ne hua huv] at hconj
    rcases (sameCycle_swap_mul_iff_of_not_sameCycle h1_not b u).mp hconj with
      hbu0 | ⟨hba0, _⟩ | ⟨hbv0, _⟩
    · exact not_sameCycle_sumCongr_inl_inr _ _ _ _ hbu0
    · exact P.not_sameCycle_componentPerm_edgePair rP
        ((sameCycle_sumCongr_inl_iff _ _ _ _).mp hba0).symm
    · exact not_sameCycle_sumCongr_inl_inr _ _ _ _ hbv0
  have h2_orb : orbitCount (κ₀ * Equiv.swap a v * Equiv.swap b u) + 1 =
      orbitCount (κ₀ * Equiv.swap a v) :=
    orbitCount_mul_swap_add_one_of_not_sameCycle h2_not
  have hD_orb :
      orbitCount D.componentPerm + 2 = orbitCount P.componentPerm + orbitCount R.componentPerm := by
    rw [← hκ_conj, orbitCount_conj, ← orbitCount_sumCongr P.componentPerm R.componentPerm]
    change orbitCount (κ₀ * Equiv.swap a v * Equiv.swap b u) + 2 = orbitCount κ₀
    omega
  have hP_pos : 1 ≤ P.crossingComponentCount := by
    have : Nonempty (Quotient (SameCycle.setoid P.componentPerm)) := ⟨Quotient.mk _ rP⟩
    have : 0 < orbitCount P.componentPerm := by rw [orbitCount_def]; exact Nat.card_pos
    have := P.two_mul_crossingComponentCount; omega
  have hR_pos : 1 ≤ R.crossingComponentCount := by
    have : Nonempty (Quotient (SameCycle.setoid R.componentPerm)) := ⟨Quotient.mk _ rR⟩
    have : 0 < orbitCount R.componentPerm := by rw [orbitCount_def]; exact Nat.card_pos
    have := R.two_mul_crossingComponentCount; omega
  have := D.two_mul_crossingComponentCount
  have := P.two_mul_crossingComponentCount
  have := R.two_mul_crossingComponentCount
  omega

/-- **Planarity equivalence (`\label{prop:rd-pattern-sharpness}`(2))**: when `P`, `R`, `D` are
connected, `D` is planar iff both `P` and `R` are planar. -/
theorem isPlanar_iff (h : IsSplicedEquiv P rP R rR D Φ)
    (hP_conn : P.toPermutationTriple.IsConnected) (hR_conn : R.toPermutationTriple.IsConnected)
    (hD_conn : D.toPermutationTriple.IsConnected) :
    D.IsPlanar ↔ P.IsPlanar ∧ R.IsPlanar := by
  set a : Fin (4 * k) ⊕ Fin (4 * m) := .inl rP
  set b : Fin (4 * k) ⊕ Fin (4 * m) := .inl (P.edgePair.val rP)
  set u : Fin (4 * k) ⊕ Fin (4 * m) := .inr rR
  set v : Fin (4 * k) ⊕ Fin (4 * m) := .inr (R.edgePair.val rR)
  set φ₀ : Perm (Fin (4 * k) ⊕ Fin (4 * m)) := Perm.sumCongr P.facePerm R.facePerm
  have h1_not : ¬ φ₀.SameCycle a v := not_sameCycle_sumCongr_inl_inr _ _ _ _
  have h1_orb : orbitCount (Equiv.swap a v * φ₀) + 1 = orbitCount φ₀ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle h1_not
  have hD_face : D.faceCount = orbitCount (Equiv.swap b u * (Equiv.swap a v * φ₀)) := by
    rw [faceCount_def, ← h.face_conj, orbitCount_conj]
  have hsum : orbitCount φ₀ = P.faceCount + R.faceCount := by
    rw [faceCount_def, faceCount_def]
    exact orbitCount_sumCongr P.facePerm R.facePerm
  have hP_le : P.faceCount ≤ k + 2 := by
    have hle := P.faceCount_le
    have : Nonempty (Fin (4 * k)) := ⟨rP⟩
    have := hP_conn.isPretransitive
    have hc : Nat.card P.toPermutationTriple.MonodromyOrbit = 1 :=
      TauCeti.MulAction.card_orbitRelQuotient_eq_one
    rw [hc] at hle; omega
  have hR_le : R.faceCount ≤ m + 2 := by
    have hle := R.faceCount_le
    have : Nonempty (Fin (4 * m)) := ⟨rR⟩
    have := hR_conn.isPretransitive
    have hc : Nat.card R.toPermutationTriple.MonodromyOrbit = 1 :=
      TauCeti.MulAction.card_orbitRelQuotient_eq_one
    rw [hc] at hle; omega
  have hnot_bu_of_planar :
      (P.IsPlanar ∨ R.IsPlanar) → ¬ (Equiv.swap a v * φ₀).SameCycle b u := by
    intro hor hbu
    rcases (sameCycle_swap_mul_iff_of_not_sameCycle h1_not b u).mp hbu with
      hbu0 | ⟨hba0, huv0⟩ | ⟨hbv0, _⟩
    · exact not_sameCycle_sumCongr_inl_inr _ _ _ _ hbu0
    · rcases hor with hPp | hRp
      · exact P.not_sameCycle_facePerm_edgePair_of_isPlanar hP_conn hPp rP
          ((sameCycle_sumCongr_inl_iff _ _ _ _).mp hba0).symm
      · exact R.not_sameCycle_facePerm_edgePair_of_isPlanar hR_conn hRp rR
          ((sameCycle_sumCongr_inr_iff _ _ _ _).mp huv0)
    · exact not_sameCycle_sumCongr_inl_inr _ _ _ _ hbv0
  have hface_of_one_planar :
      (P.IsPlanar ∨ R.IsPlanar) → D.faceCount + 2 = P.faceCount + R.faceCount := by
    intro hor
    have h2_orb : orbitCount (Equiv.swap b u * (Equiv.swap a v * φ₀)) + 1 =
        orbitCount (Equiv.swap a v * φ₀) :=
      orbitCount_swap_mul_add_one_of_not_sameCycle (hnot_bu_of_planar hor)
    rw [hD_face]; omega
  rw [isPlanar_iff_faceCount_eq_of_isConnected hD_conn,
    isPlanar_iff_faceCount_eq_of_isConnected hP_conn,
    isPlanar_iff_faceCount_eq_of_isConnected hR_conn]
  constructor
  · intro hD_eq
    by_cases hPp : P.IsPlanar
    · have hf := hface_of_one_planar (.inl hPp)
      have hP_eq := (isPlanar_iff_faceCount_eq_of_isConnected hP_conn).mp hPp
      have := h.crossings_eq
      exact ⟨hP_eq, by omega⟩
    by_cases hRp : R.IsPlanar
    · have hf := hface_of_one_planar (.inr hRp)
      have hR_eq := (isPlanar_iff_faceCount_eq_of_isConnected hR_conn).mp hRp
      have := h.crossings_eq
      exact ⟨by omega, hR_eq⟩
    · exfalso
      have hP_even : Even ((P.faceCount : ℤ) - k) := by
        rw [← P.eulerChar_toPermutationTriple]; exact P.toPermutationTriple.even_eulerChar
      have hR_even : Even ((R.faceCount : ℤ) - m) := by
        rw [← R.eulerChar_toPermutationTriple]; exact R.toPermutationTriple.even_eulerChar
      have hP_ne : P.faceCount ≠ k + 2 :=
        fun heq ↦ hPp ((isPlanar_iff_faceCount_eq_of_isConnected hP_conn).mpr heq)
      have hR_ne : R.faceCount ≠ m + 2 :=
        fun heq ↦ hRp ((isPlanar_iff_faceCount_eq_of_isConnected hR_conn).mpr heq)
      have hP_le' : P.faceCount ≤ k := by obtain ⟨t, ht⟩ := hP_even; omega
      have hR_le' : R.faceCount ≤ m := by obtain ⟨t, ht⟩ := hR_even; omega
      have hD_le_φ₀ : D.faceCount ≤ orbitCount φ₀ := by
        rw [hD_face]
        by_cases hbu : (Equiv.swap a v * φ₀).SameCycle b u
        · have h2 : orbitCount (Equiv.swap b u * (Equiv.swap a v * φ₀)) =
              orbitCount (Equiv.swap a v * φ₀) + 1 :=
            orbitCount_swap_mul_of_sameCycle (Sum.inl_ne_inr : b ≠ u) hbu
          omega
        · have h2 : orbitCount (Equiv.swap b u * (Equiv.swap a v * φ₀)) + 1 =
              orbitCount (Equiv.swap a v * φ₀) :=
            orbitCount_swap_mul_add_one_of_not_sameCycle hbu
          omega
      have := h.crossings_eq
      omega
  · rintro ⟨hP_eq, hR_eq⟩
    have hPp : P.IsPlanar := (isPlanar_iff_faceCount_eq_of_isConnected hP_conn).mpr hP_eq
    have hf := hface_of_one_planar (.inl hPp)
    have := h.crossings_eq
    omega

private theorem sameCycle_facePerm_conj_iff (h : IsSplicedEquiv P rP R rR D Φ)
    (z₁ z₂ : Fin (4 * k) ⊕ Fin (4 * m)) :
    D.facePerm.SameCycle (Φ z₁) (Φ z₂) ↔
      (Equiv.swap (Sum.inl (P.edgePair.val rP)) (Sum.inr rR) *
        (Equiv.swap (Sum.inl rP) (Sum.inr (R.edgePair.val rR)) *
          Perm.sumCongr P.facePerm R.facePerm)).SameCycle z₁ z₂ := by
  rw [← h.face_conj]
  constructor
  · rintro ⟨t, ht⟩
    rw [← permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply] at ht
    exact ⟨t, Φ.injective ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by rw [← permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, ht]⟩

private theorem not_sameCycle_swap_facePerm_sumCongr (P : PDCode k) (rP : Fin (4 * k))
    (R : PDCode m) (rR : Fin (4 * m)) (hP_conn : P.toPermutationTriple.IsConnected)
    (hP_plan : P.IsPlanar) :
    ¬ (Equiv.swap (Sum.inl rP : Fin (4 * k) ⊕ Fin (4 * m)) (Sum.inr (R.edgePair.val rR)) *
        Perm.sumCongr P.facePerm R.facePerm).SameCycle
      (.inl (P.edgePair.val rP)) (.inr rR) := by
  have h1_not : ¬ (Perm.sumCongr P.facePerm R.facePerm).SameCycle
      (.inl rP) (.inr (R.edgePair.val rR)) := not_sameCycle_sumCongr_inl_inr _ _ _ _
  have hP_not : ¬ P.facePerm.SameCycle rP (P.edgePair.val rP) :=
    P.not_sameCycle_facePerm_edgePair_of_isPlanar hP_conn hP_plan rP
  intro hbu
  rcases (sameCycle_swap_mul_iff_of_not_sameCycle h1_not _ _).mp hbu with
    hbu0 | ⟨hba0, _⟩ | ⟨hbv0, _⟩
  · exact not_sameCycle_sumCongr_inl_inr _ _ _ _ hbu0
  · exact hP_not ((sameCycle_sumCongr_inl_iff _ _ _ _).mp hba0).symm
  · exact not_sameCycle_sumCongr_inl_inr _ _ _ _ hbv0

/-- On planar connected diagrams, `Φ` preserves and reflects `facePerm.SameCycle` on the
`P`-summand. -/
theorem sameCycle_facePerm_inl_iff (h : IsSplicedEquiv P rP R rR D Φ)
    (hP_conn : P.toPermutationTriple.IsConnected) (hR_conn : R.toPermutationTriple.IsConnected)
    (hP_plan : P.IsPlanar) (hR_plan : R.IsPlanar) (h₁ h₂ : Fin (4 * k)) :
    D.facePerm.SameCycle (Φ (.inl h₁)) (Φ (.inl h₂)) ↔ P.facePerm.SameCycle h₁ h₂ := by
  have h1_not : ¬ (Perm.sumCongr P.facePerm R.facePerm).SameCycle
      (.inl rP) (.inr (R.edgePair.val rR)) := not_sameCycle_sumCongr_inl_inr _ _ _ _
  have hR_not : ¬ R.facePerm.SameCycle rR (R.edgePair.val rR) :=
    R.not_sameCycle_facePerm_edgePair_of_isPlanar hR_conn hR_plan rR
  have h2_not := not_sameCycle_swap_facePerm_sumCongr P rP R rR hP_conn hP_plan
  rw [h.sameCycle_facePerm_conj_iff, sameCycle_swap_mul_iff_of_not_sameCycle h2_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not]
  constructor
  · intro hdisj
    rcases hdisj with
      (h12 | ⟨_, h2v⟩ | ⟨h1v, _⟩) | ⟨_, h2u | ⟨_, huv⟩ | ⟨h2v, _⟩⟩ | ⟨h1u | ⟨_, huv⟩ | ⟨h1v, _⟩, _⟩
    · exact (sameCycle_sumCongr_inl_iff _ _ _ _).mp h12
    · exact absurd h2v (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd h1v (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd h2u (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd ((sameCycle_sumCongr_inr_iff _ _ _ _).mp huv) hR_not
    · exact absurd h2v (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd h1u (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd ((sameCycle_sumCongr_inr_iff _ _ _ _).mp huv) hR_not
    · exact absurd h1v (not_sameCycle_sumCongr_inl_inr _ _ _ _)
  · intro h12
    exact .inl (.inl ((sameCycle_sumCongr_inl_iff _ _ _ _).mpr h12))

/-- On planar connected diagrams, `Φ` preserves and reflects `facePerm.SameCycle` on the
`R`-summand. -/
theorem sameCycle_facePerm_inr_iff (h : IsSplicedEquiv P rP R rR D Φ)
    (hP_conn : P.toPermutationTriple.IsConnected) (hP_plan : P.IsPlanar) (h₁ h₂ : Fin (4 * m)) :
    D.facePerm.SameCycle (Φ (.inr h₁)) (Φ (.inr h₂)) ↔ R.facePerm.SameCycle h₁ h₂ := by
  have h1_not : ¬ (Perm.sumCongr P.facePerm R.facePerm).SameCycle
      (.inl rP) (.inr (R.edgePair.val rR)) := not_sameCycle_sumCongr_inl_inr _ _ _ _
  have hP_not : ¬ P.facePerm.SameCycle rP (P.edgePair.val rP) :=
    P.not_sameCycle_facePerm_edgePair_of_isPlanar hP_conn hP_plan rP
  have h2_not := not_sameCycle_swap_facePerm_sumCongr P rP R rR hP_conn hP_plan
  rw [h.sameCycle_facePerm_conj_iff, sameCycle_swap_mul_iff_of_not_sameCycle h2_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not,
    sameCycle_swap_mul_iff_of_not_sameCycle h1_not]
  constructor
  · intro hdisj
    rcases hdisj with
      (h12 | ⟨h1a, _⟩ | ⟨_, h2a⟩) | ⟨h1b | ⟨h1a, _⟩ | ⟨_, hba⟩, _⟩ | ⟨_, h2b | ⟨h2a, _⟩ | ⟨_, hba⟩⟩
    · exact (sameCycle_sumCongr_inr_iff _ _ _ _).mp h12
    · exact absurd h1a.symm (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd h2a.symm (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd h1b.symm (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd h1a.symm (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd ((sameCycle_sumCongr_inl_iff _ _ _ _).mp hba).symm hP_not
    · exact absurd h2b.symm (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd h2a.symm (not_sameCycle_sumCongr_inl_inr _ _ _ _)
    · exact absurd ((sameCycle_sumCongr_inl_iff _ _ _ _).mp hba).symm hP_not
  · intro h12
    exact .inl (.inl ((sameCycle_sumCongr_inr_iff _ _ _ _).mpr h12))

/-- **Reducedness equivalence (`\label{prop:rd-pattern-sharpness}`(2))**: for planar connected
spliced diagrams, `D` is diagrammatically reduced iff both `P` and `R` are diagrammatically
reduced. -/
theorem isReduced_iff (h : IsSplicedEquiv P rP R rR D Φ)
    (hP_conn : P.toPermutationTriple.IsConnected) (hR_conn : R.toPermutationTriple.IsConnected)
    (hP_plan : P.IsPlanar) (hR_plan : R.IsPlanar) :
    D.IsReduced ↔ P.IsReduced ∧ R.IsReduced := by
  have hturn (z : Fin (4 * k) ⊕ Fin (4 * m)) :
      D.crossingTurn (Φ z) = Φ (Perm.sumCongr P.crossingTurn R.crossingTurn z) := by
    rw [← h.turn_conj, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hred_iff_turn {p : ℕ} (X : PDCode p) :
      X.IsReduced ↔ ∀ x : Fin (4 * p), ¬ X.facePerm.SameCycle x (X.crossingTurn x) := by
    rw [X.isReduced_iff_forall_slot]
    constructor
    · intro hr x hsc
      rw [← X.crossing_crossingIndex_slotIndex x, X.crossingTurn_apply_crossing,
        ← X.face_eq_face_iff] at hsc
      exact hr _ _ hsc
    · intro hr i s hface
      have hsc := X.face_eq_face_iff.mp hface
      rw [← X.crossingTurn_apply_crossing] at hsc
      exact hr (X.crossing i s) hsc
  rw [hred_iff_turn D, hred_iff_turn P, hred_iff_turn R]
  constructor
  · intro hD
    refine ⟨fun x hsc ↦ hD (Φ (.inl x)) ?_, fun y hsc ↦ hD (Φ (.inr y)) ?_⟩
    · rw [hturn]; exact (h.sameCycle_facePerm_inl_iff hP_conn hR_conn hP_plan hR_plan _ _).mpr hsc
    · rw [hturn]; exact (h.sameCycle_facePerm_inr_iff hP_conn hP_plan _ _).mpr hsc
  · rintro ⟨hP, hR⟩ z hsc
    obtain ⟨w, rfl⟩ := Φ.surjective z
    cases w with
    | inl x =>
      rw [hturn] at hsc
      exact hP x ((h.sameCycle_facePerm_inl_iff hP_conn hR_conn hP_plan hR_plan _ _).mp hsc)
    | inr y =>
      rw [hturn] at hsc
      exact hR y ((h.sameCycle_facePerm_inr_iff hP_conn hP_plan _ _).mp hsc)

end IsSplicedEquiv

end SplicedEquiv

section ExteriorDiagram

variable {k n : ℕ}

namespace PatternOccurrence

/-- Crossing count strict inequality `k < n` for any occurrence `ι` (since `D.crossingIndex rD`
lies outside `ι.carrier`). -/
theorem lt_crossings {P : PDCode k} {rP : Fin (4 * k)} {D : PDCode n} {rD : Fin (4 * n)}
    (ι : PatternOccurrence P rP D rD) : k < n := by
  have hlt : ι.carrier.card < (Finset.univ : Finset (Fin n)).card :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hu ↦
      ι.crossingIndex_root_not_mem_carrier (hu ▸ Finset.mem_univ _))
  simpa [ι.card_carrier] using hlt

private noncomputable def exteriorCrossingEquiv {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD) :
    {v : Fin n // v ∉ ι.carrier} ≃ Fin (n - k) :=
  Fintype.equivFinOfCardEq <| by
    classical
    rw [Fintype.card_subtype, show Finset.univ.filter (fun v : Fin n ↦ v ∉ ι.carrier) =
        Finset.univ \ ι.carrier by ext; simp,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      ι.card_carrier]

private noncomputable def exteriorHalfEdgeMap {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (h : Fin (4 * (n - k))) : Fin (4 * n) :=
  let p := (crossingSlotEquiv (n - k)).symm h
  D.crossing (ι.exteriorCrossingEquiv.symm p.1).1 p.2

/-- Bijection `Fin (4 * k) ⊕ Fin (4 * (n - k)) ≃ Fin (4 * n)` decomposing host half-edges into
the embedded pattern `ι` and its exterior crossings. -/
noncomputable def exteriorFullEquiv {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD) :
    Fin (4 * k) ⊕ Fin (4 * (n - k)) ≃ Fin (4 * n) := by
  classical
  refine Equiv.ofBijective (Sum.elim ι.halfEdgeMap ι.exteriorHalfEdgeMap) ?_
  have hcard : Fintype.card (Fin (4 * k) ⊕ Fin (4 * (n - k))) = Fintype.card (Fin (4 * n)) := by
    have hk := ι.lt_crossings
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro a b hab
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl (ι.halfEdgeMap_injective hab)
    | inr y =>
      have hcr := congrArg D.crossingIndex hab
      simp only [Sum.elim_inl, Sum.elim_inr, crossingIndex_halfEdgeMap, exteriorHalfEdgeMap,
        crossingIndex_crossing] at hcr
      exact absurd (ι.mem_carrier_iff.mpr ⟨P.crossingIndex x, hcr⟩)
        (ι.exteriorCrossingEquiv.symm ((crossingSlotEquiv (n - k)).symm y).1).2
  | inr x =>
    cases b with
    | inl y =>
      have hcr := congrArg D.crossingIndex hab
      simp only [Sum.elim_inl, Sum.elim_inr, crossingIndex_halfEdgeMap, exteriorHalfEdgeMap,
        crossingIndex_crossing] at hcr
      exact absurd (ι.mem_carrier_iff.mpr ⟨P.crossingIndex y, hcr.symm⟩)
        (ι.exteriorCrossingEquiv.symm ((crossingSlotEquiv (n - k)).symm x).1).2
    | inr y =>
      simp only [Sum.elim_inr, exteriorHalfEdgeMap] at hab
      obtain ⟨hcr, hsl⟩ := D.crossing_eq_crossing_iff.mp hab
      have h1 : ((crossingSlotEquiv (n - k)).symm x).1 = ((crossingSlotEquiv (n - k)).symm y).1 :=
        ι.exteriorCrossingEquiv.symm.injective (Subtype.ext hcr)
      exact congrArg Sum.inr ((crossingSlotEquiv (n - k)).symm.injective (Prod.ext h1 hsl))

@[simp]
private theorem exteriorFullEquiv_inl {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD) (h : Fin (4 * k)) :
    ι.exteriorFullEquiv (.inl h) = ι.halfEdgeMap h := by
  simp [exteriorFullEquiv]

@[simp]
private theorem exteriorFullEquiv_inr {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (h : Fin (4 * (n - k))) :
    ι.exteriorFullEquiv (.inr h) = ι.exteriorHalfEdgeMap h := by
  simp [exteriorFullEquiv]

/-- Exterior boundary half-edge `r_R` paired with `ι(rP)` inside the exterior diagram code. -/
noncomputable def exteriorEdgeRoot {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hconn : D.toPermutationTriple.IsConnected) : Fin (4 * (n - k)) :=
  let x := D.edgePair.val (ι.halfEdgeMap rP)
  crossingSlotEquiv (n - k)
    (ι.exteriorCrossingEquiv ⟨D.crossingIndex x,
      ι.crossingIndex_edgePair_halfEdgeMap_root_not_mem_carrier hconn⟩, D.slotIndex x)

private theorem exteriorFullEquiv_inr_exteriorEdgeRoot {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hconn : D.toPermutationTriple.IsConnected) :
    ι.exteriorFullEquiv (.inr (ι.exteriorEdgeRoot hconn)) = D.edgePair.val (ι.halfEdgeMap rP) := by
  rw [exteriorFullEquiv_inr]
  simp [exteriorHalfEdgeMap, exteriorEdgeRoot]

/-- Exterior diagram code `R : PDCode (n - k)` obtained by removing `ι` and closing the two
boundary legs of `D \ im(ι)` (`\label{prop:rd-pattern-sharpness}`(2)). -/
noncomputable def exteriorCode {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hconn : D.toPermutationTriple.IsConnected) : PDCode (n - k) :=
  let x : Fin (4 * n) := D.edgePair.val (ι.halfEdgeMap rP)
  let y : Fin (4 * n) := D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP))
  let hy : D.crossingIndex y ∉ ι.carrier :=
    ι.crossingIndex_edgePair_halfEdgeMap_edgePair_root_not_mem_carrier hconn
  let u : Fin (4 * (n - k)) := ι.exteriorEdgeRoot hconn
  let v : Fin (4 * (n - k)) := crossingSlotEquiv (n - k)
    (ι.exteriorCrossingEquiv ⟨D.crossingIndex y, hy⟩, D.slotIndex y)
  have hv_eq : ι.exteriorHalfEdgeMap v = y := by simp [exteriorHalfEdgeMap, v]
  have hu_eq : ι.exteriorHalfEdgeMap u = x := by
    rw [← exteriorFullEquiv_inr]; exact ι.exteriorFullEquiv_inr_exteriorEdgeRoot hconn
  have hxy : x ≠ y := fun heq ↦
    P.edgePair.apply_ne rP (ι.halfEdgeMap_injective (D.edgePair.val.injective heq)).symm
  have huv : u ≠ v := fun heq ↦ hxy (by rw [← hu_eq, ← hv_eq, heq])
  have hclose_mem : ∀ z : Fin (4 * (n - k)), z ≠ u → z ≠ v →
      D.crossingIndex (D.edgePair.val (ι.exteriorHalfEdgeMap z)) ∉ ι.carrier := by
    intro z hzu hzv hmem
    obtain ⟨h, hh⟩ := ι.mem_range_halfEdgeMap_iff.mpr hmem
    by_cases hr : h = rP
    · subst hr
      have hxz : ι.exteriorHalfEdgeMap z = x := by
        rw [← D.edgePair.apply_apply (ι.exteriorHalfEdgeMap z), ← hh]
      exact hzu (Sum.inr.inj (ι.exteriorFullEquiv.injective (by
        rw [exteriorFullEquiv_inr, exteriorFullEquiv_inr, hxz, hu_eq])))
    by_cases hre : h = P.edgePair.val rP
    · subst hre
      have hyz : ι.exteriorHalfEdgeMap z = y := by
        rw [← D.edgePair.apply_apply (ι.exteriorHalfEdgeMap z), ← hh]
      exact hzv (Sum.inr.inj (ι.exteriorFullEquiv.injective (by
        rw [exteriorFullEquiv_inr, exteriorFullEquiv_inr, hyz, hv_eq])))
    · have hint := ι.halfEdgeMap_internal_edge hr hre
      rw [hh, D.edgePair.apply_apply] at hint
      have hcr : D.crossingIndex (ι.exteriorHalfEdgeMap z) ∈ ι.carrier := by
        rw [hint, crossingIndex_halfEdgeMap]; exact ι.mem_carrier_iff.mpr ⟨_, rfl⟩
      exact (ι.exteriorCrossingEquiv.symm ((crossingSlotEquiv (n - k)).symm z).1).2
        (by simpa [exteriorHalfEdgeMap] using hcr)
  let f : Fin (4 * (n - k)) → Fin (4 * (n - k)) := fun z ↦
    if hzu : z = u then v
    else if hzv : z = v then u
    else
      let w := D.edgePair.val (ι.exteriorHalfEdgeMap z)
      crossingSlotEquiv (n - k)
        (ι.exteriorCrossingEquiv ⟨D.crossingIndex w, hclose_mem z hzu hzv⟩, D.slotIndex w)
  have hf_map (z : Fin (4 * (n - k))) (hzu : z ≠ u) (hzv : z ≠ v) :
      ι.exteriorHalfEdgeMap (f z) = D.edgePair.val (ι.exteriorHalfEdgeMap z) := by
    simp [f, hzu, hzv, exteriorHalfEdgeMap]
  have hf_ne_u (z : Fin (4 * (n - k))) (hzu : z ≠ u) (hzv : z ≠ v) : f z ≠ u := by
    intro heq
    have h1 := congrArg ι.exteriorHalfEdgeMap heq
    rw [hf_map z hzu hzv, hu_eq] at h1
    have h2 := D.edgePair.val.injective h1
    have hcr : D.crossingIndex (ι.exteriorHalfEdgeMap z) ∈ ι.carrier := by
      rw [h2, crossingIndex_halfEdgeMap]; exact ι.mem_carrier_iff.mpr ⟨_, rfl⟩
    exact (ι.exteriorCrossingEquiv.symm ((crossingSlotEquiv (n - k)).symm z).1).2
      (by simpa [exteriorHalfEdgeMap] using hcr)
  have hf_ne_v (z : Fin (4 * (n - k))) (hzu : z ≠ u) (hzv : z ≠ v) : f z ≠ v := by
    intro heq
    have h1 := congrArg ι.exteriorHalfEdgeMap heq
    rw [hf_map z hzu hzv, hv_eq] at h1
    have h2 := D.edgePair.val.injective h1
    have hcr : D.crossingIndex (ι.exteriorHalfEdgeMap z) ∈ ι.carrier := by
      rw [h2, crossingIndex_halfEdgeMap]; exact ι.mem_carrier_iff.mpr ⟨_, rfl⟩
    exact (ι.exteriorCrossingEquiv.symm ((crossingSlotEquiv (n - k)).symm z).1).2
      (by simpa [exteriorHalfEdgeMap] using hcr)
  have hf_inv : Function.Involutive f := fun z ↦ by
    by_cases hzu : z = u
    · subst hzu; simp [f, huv.symm]
    by_cases hzv : z = v
    · subst hzv; simp [f]
    · have hmap : ι.exteriorHalfEdgeMap (f (f z)) = ι.exteriorHalfEdgeMap z := by
        rw [hf_map (f z) (hf_ne_u z hzu hzv) (hf_ne_v z hzu hzv), hf_map z hzu hzv,
          D.edgePair.apply_apply]
      exact Sum.inr.inj (ι.exteriorFullEquiv.injective (by
        rw [exteriorFullEquiv_inr, exteriorFullEquiv_inr, hmap]))
  have hf_fix : ∀ z, f z ≠ z := fun z heq ↦ by
    by_cases hzu : z = u
    · subst hzu; simp only [f, ↓reduceDIte] at heq; exact huv heq.symm
    by_cases hzv : z = v
    · subst hzv; simp only [f, huv.symm, ↓reduceDIte] at heq; exact huv heq
    · have h1 := hf_map z hzu hzv; rw [heq] at h1; exact D.edgePair.apply_ne _ h1.symm
  { halfEdge := 1
    edgePair := ⟨⟨f, f, hf_inv, hf_inv⟩, isPerfectMatching_iff.mpr ⟨hf_inv, hf_fix⟩⟩
    crossinglessComponentCount := 0
    overPair := fun j ↦ D.overPair (ι.exteriorCrossingEquiv.symm j).1 }

@[simp]
theorem exteriorCode_halfEdge {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hconn : D.toPermutationTriple.IsConnected) :
    (ι.exteriorCode hconn).halfEdge = 1 := by
  unfold exteriorCode; rfl

/-- `exteriorCode` satisfies `IsSplicedEquiv` with `D` along `exteriorFullEquiv`. -/
theorem isSplicedEquiv_exteriorCode {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hconn : D.toPermutationTriple.IsConnected) :
    IsSplicedEquiv P rP (ι.exteriorCode hconn)
      (ι.exteriorEdgeRoot hconn) D ι.exteriorFullEquiv := by
  have hk := ι.lt_crossings
  refine ⟨by omega, ?_, ?_⟩
  · refine Perm.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := ι.exteriorFullEquiv.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    cases w with
    | inl h =>
      rw [Perm.sumCongr_apply, Sum.map_inl, exteriorFullEquiv_inl, exteriorFullEquiv_inl]
      exact ι.halfEdgeMap_crossingRotation h
    | inr h =>
      rw [Perm.sumCongr_apply, Sum.map_inr, exteriorFullEquiv_inr, exteriorFullEquiv_inr]
      set j := ((crossingSlotEquiv (n - k)).symm h).1
      set s := ((crossingSlotEquiv (n - k)).symm h).2
      have hh : h = (ι.exteriorCode hconn).crossing j s := by
        simp [crossing_apply, j, s]
      rw [hh, crossingRotation_apply_crossing]
      simp [exteriorHalfEdgeMap, crossing_apply]
  · refine Perm.ext fun x ↦ ?_
    obtain ⟨w, rfl⟩ := ι.exteriorFullEquiv.surjective x
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    set u := ι.exteriorEdgeRoot hconn
    set v := (ι.exteriorCode hconn).edgePair.val u
    have hu_map : ι.exteriorHalfEdgeMap u = D.edgePair.val (ι.halfEdgeMap rP) := by
      rw [← exteriorFullEquiv_inr]; exact ι.exteriorFullEquiv_inr_exteriorEdgeRoot hconn
    have hv_map : ι.exteriorHalfEdgeMap v = D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP)) := by
      simp [v, exteriorCode, exteriorHalfEdgeMap, u]
    have huv : u ≠ v := (ι.exteriorCode hconn).edgePair.apply_ne u |>.symm
    have hrP_ne : rP ≠ P.edgePair.val rP := (P.edgePair.apply_ne rP).symm
    cases w with
    | inl h =>
      by_cases h1 : h = rP
      · subst h1
        have hne1 : (Sum.inl (P.edgePair.val h) : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠ .inl h :=
          fun heq ↦ hrP_ne.symm (Sum.inl.inj heq)
        simp only [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl,
          Equiv.swap_apply_of_ne_of_ne hne1 Sum.inl_ne_inr, Equiv.swap_apply_left,
          exteriorFullEquiv_inr, exteriorFullEquiv_inl]
        exact hu_map
      by_cases h2 : h = P.edgePair.val rP
      · subst h2
        have hne2 : (Sum.inr v : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠ .inr u :=
          fun heq ↦ huv.symm (Sum.inr.inj heq)
        simp only [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl, P.edgePair.apply_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne2,
          exteriorFullEquiv_inr, exteriorFullEquiv_inl]
        exact hv_map
      · have h1' : P.edgePair.val h ≠ rP := fun heq ↦ h2 (by rw [← heq, P.edgePair.apply_apply])
        have h2' : P.edgePair.val h ≠ P.edgePair.val rP :=
          fun heq ↦ h1 (P.edgePair.val.injective heq)
        have hne1 : (Sum.inl (P.edgePair.val h) : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠ .inl rP :=
          fun heq ↦ h1' (Sum.inl.inj heq)
        have hne2 :
            (Sum.inl (P.edgePair.val h) : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠
              .inl (P.edgePair.val rP) :=
          fun heq ↦ h2' (Sum.inl.inj heq)
        simp only [Perm.mul_apply, Perm.sumCongr_apply, Sum.map_inl,
          Equiv.swap_apply_of_ne_of_ne hne1 Sum.inl_ne_inr,
          Equiv.swap_apply_of_ne_of_ne hne2 Sum.inl_ne_inr, exteriorFullEquiv_inl]
        exact (ι.halfEdgeMap_internal_edge h1 h2).symm
    | inr h =>
      by_cases h1 : h = u
      · subst h1
        have hne1 : (Sum.inl rP : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠ .inl (P.edgePair.val rP) :=
          fun heq ↦ hrP_ne (Sum.inl.inj heq)
        change ι.exteriorFullEquiv
            ((Equiv.swap (.inl (P.edgePair.val rP)) (.inr u))
              ((Equiv.swap (.inl rP) (.inr v)) (.inr v))) =
          D.edgePair.val (ι.exteriorFullEquiv (.inr u))
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne1 Sum.inl_ne_inr,
          exteriorFullEquiv_inl, exteriorFullEquiv_inr, hu_map, D.edgePair.apply_apply]
      by_cases h2 : h = v
      · subst h2
        have hvu : (ι.exteriorCode hconn).edgePair.val v = u :=
          (ι.exteriorCode hconn).edgePair.apply_apply u
        have hne2 : (Sum.inr u : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠ .inr v :=
          fun heq ↦ huv (Sum.inr.inj heq)
        change ι.exteriorFullEquiv
            ((Equiv.swap (.inl (P.edgePair.val rP)) (.inr u))
              ((Equiv.swap (.inl rP) (.inr v)) (.inr ((ι.exteriorCode hconn).edgePair.val v)))) =
          D.edgePair.val (ι.exteriorFullEquiv (.inr v))
        rw [hvu, Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne2, Equiv.swap_apply_right,
          exteriorFullEquiv_inl, exteriorFullEquiv_inr, hv_map, D.edgePair.apply_apply]
      · have h1' : (ι.exteriorCode hconn).edgePair.val h ≠ u := fun heq ↦
          h2 (by dsimp [v]; rw [← heq, (ι.exteriorCode hconn).edgePair.apply_apply])
        have h2' : (ι.exteriorCode hconn).edgePair.val h ≠ v :=
          fun heq ↦ h1 ((ι.exteriorCode hconn).edgePair.val.injective heq)
        have hne1 :
            (Sum.inr ((ι.exteriorCode hconn).edgePair.val h) : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠
              .inr v := fun heq ↦ h2' (Sum.inr.inj heq)
        have hne2 :
            (Sum.inr ((ι.exteriorCode hconn).edgePair.val h) : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠
              .inr u := fun heq ↦ h1' (Sum.inr.inj heq)
        change ι.exteriorFullEquiv
            ((Equiv.swap (.inl (P.edgePair.val rP)) (.inr u))
              ((Equiv.swap (.inl rP) (.inr v)) (.inr ((ι.exteriorCode hconn).edgePair.val h)))) =
          D.edgePair.val (ι.exteriorFullEquiv (.inr h))
        rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne1,
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne2,
          exteriorFullEquiv_inr, exteriorFullEquiv_inr]
        have hv_def : v = crossingSlotEquiv (n - k)
            (ι.exteriorCrossingEquiv
              ⟨D.crossingIndex (D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP))),
                ι.crossingIndex_edgePair_halfEdgeMap_edgePair_root_not_mem_carrier hconn⟩,
              D.slotIndex (D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP)))) := by
          simp [v, exteriorCode, u]
        have h2'' : h ≠ crossingSlotEquiv (n - k)
            (ι.exteriorCrossingEquiv
              ⟨D.crossingIndex (D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP))),
                ι.crossingIndex_edgePair_halfEdgeMap_edgePair_root_not_mem_carrier hconn⟩,
              D.slotIndex (D.edgePair.val (ι.halfEdgeMap (P.edgePair.val rP)))) := by
          rwa [← hv_def]
        simp [exteriorCode, exteriorHalfEdgeMap, u, h1, h2'']

/-- `exteriorCode` has connected underlying permutation triple whenever `D` is connected. -/
theorem isConnected_exteriorCode {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hconn : D.toPermutationTriple.IsConnected) :
    (ι.exteriorCode hconn).toPermutationTriple.IsConnected := by
  classical
  set R := ι.exteriorCode hconn
  set u := ι.exteriorEdgeRoot hconn
  set v := R.edgePair.val u
  have hk := ι.lt_crossings
  have hne : 4 * (n - k) ≠ 0 := by omega
  let H := Subgroup.closure ({R.crossingRotation, R.edgePair.val} : Set (Perm (Fin (4 * (n - k)))))
  have hrot_mem : R.crossingRotation ∈ H := Subgroup.subset_closure (by simp)
  have hedge_mem : R.edgePair.val ∈ H := Subgroup.subset_closure (by simp)
  have hpre : MulAction.IsPretransitive H (Fin (4 * (n - k))) := by
    by_contra hnot
    have hnot_all : ¬ ∀ a b : Fin (4 * (n - k)), b ∈ MulAction.orbit H a :=
      fun hall ↦ hnot ⟨fun a b ↦ MulAction.mem_orbit_iff.mp (hall a b)⟩
    push Not at hnot_all
    obtain ⟨a₀, b₀, hnot_orb⟩ := hnot_all
    let O : Finset (Fin (4 * (n - k))) := Finset.univ.filter fun z ↦ z ∈ MulAction.orbit H a₀
    have hO_inv_rot (z : Fin (4 * (n - k))) (hz : z ∈ O) : R.crossingRotation z ∈ O := by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact MulAction.mem_orbit_trans ⟨⟨R.crossingRotation, hrot_mem⟩, rfl⟩ hz
    have hO_inv_edge (z : Fin (4 * (n - k))) (hz : z ∈ O) : R.edgePair.val z ∈ O := by
      simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact MulAction.mem_orbit_trans ⟨⟨R.edgePair.val, hedge_mem⟩, rfl⟩ hz
    have hrot4 (z : Fin (4 * (n - k))) :
        R.crossingRotation
          (R.crossingRotation (R.crossingRotation (R.crossingRotation z))) = z := by
      conv_lhs => rw [← R.crossing_crossingIndex_slotIndex z]
      conv_rhs => rw [← R.crossing_crossingIndex_slotIndex z]
      simp only [crossingRotation_apply_crossing]
      congr 1; exact (show ∀ s : Fin 4, s + 1 + 1 + 1 + 1 = s by decide) _
    have hchoose : ∃ C : Finset (Fin (4 * (n - k))),
        C.Nonempty ∧ u ∉ C ∧ v ∉ C ∧
        (∀ z ∈ C, R.crossingRotation z ∈ C) ∧ (∀ z ∈ C, R.edgePair.val z ∈ C) := by
      by_cases hu : u ∈ O
      · refine ⟨Finset.univ \ O, ⟨b₀, by simp [O, hnot_orb]⟩, by simp [hu], ?_, ?_, ?_⟩
        · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
          exact hO_inv_edge u hu
        · intro z hz
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢
          intro hmem
          have h3 := hO_inv_rot _ (hO_inv_rot _ (hO_inv_rot _ hmem))
          rw [hrot4] at h3; exact hz h3
        · intro z hz
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz ⊢
          intro hmem
          exact hz (by simpa using hO_inv_edge _ hmem)
      · exact ⟨O, ⟨a₀, by simp [O]⟩, hu, fun hv ↦ hu (by simpa [v] using hO_inv_edge v hv),
          hO_inv_rot, hO_inv_edge⟩
    obtain ⟨C, ⟨c₀, hc₀⟩, huC, hvC, hC_rot, hC_edge⟩ := hchoose
    let U : Finset (Fin n) := C.image fun z ↦ D.crossingIndex (ι.exteriorHalfEdgeMap z)
    have hU_ne : U.Nonempty := ⟨_, Finset.mem_image_of_mem _ hc₀⟩
    have hU_sub : ∀ w ∈ U, w ∉ ι.carrier := by
      intro w hw
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
      simpa [exteriorHalfEdgeMap] using
        (ι.exteriorCrossingEquiv.symm ((crossingSlotEquiv (n - k)).symm z).1).2
    have hU_ne_univ : U ≠ Finset.univ := fun hu ↦
      hU_sub (ι.crossingMap (P.crossingIndex rP)) (hu ▸ Finset.mem_univ _)
        (ι.mem_carrier_iff.mpr ⟨_, rfl⟩)
    have hC_cross (z : Fin (4 * (n - k))) (hz : z ∈ C) :
        ∀ s : Fin 4, R.crossing (R.crossingIndex z) s ∈ C := by
      have hstep : ∀ t : ℕ, R.crossing (R.crossingIndex z) (R.slotIndex z + Fin.ofNat 4 t) ∈ C := by
        intro t
        induction t with
        | zero => simpa [R.crossing_crossingIndex_slotIndex] using hz
        | succ t ih =>
          have h1 := hC_rot _ ih
          rw [R.crossingRotation_apply_crossing, add_assoc] at h1
          have hfin : Fin.ofNat 4 t + 1 = Fin.ofNat 4 (t + 1) :=
            Fin.ext (by simp [Fin.ofNat, Fin.val_add, Nat.add_mod])
          rwa [hfin] at h1
      intro s
      have := hstep (s - R.slotIndex z : Fin 4).val
      have hsub : ∀ a b : Fin 4, a + Fin.ofNat 4 (b - a).val = b := by decide
      simpa [hsub] using this
    have hcut_empty : D.cutBoundary U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_cutBoundary] at hx
      obtain ⟨z₀, hz₀C, hz₀_cr⟩ := Finset.mem_image.mp hx.1
      let j : Fin (n - k) := R.crossingIndex z₀
      have hj_eq : (ι.exteriorCrossingEquiv.symm j).1 = D.crossingIndex x := by
        have hcr_z0 : j = ((crossingSlotEquiv (n - k)).symm z₀).1 := by
          simp [j, crossingIndex_def, R]
          rfl
        simpa [exteriorHalfEdgeMap, hcr_z0] using hz₀_cr
      let z : Fin (4 * (n - k)) := R.crossing j (D.slotIndex x)
      have hzC : z ∈ C := hC_cross z₀ hz₀C (D.slotIndex x)
      have hzx : ι.exteriorHalfEdgeMap z = x := by
        have hz_cs : z = crossingSlotEquiv (n - k) (j, D.slotIndex x) := by
          simp [z, crossing_apply, R]
        rw [exteriorHalfEdgeMap, hz_cs, Equiv.symm_apply_apply, hj_eq,
          D.crossing_crossingIndex_slotIndex]
      have hzu : z ≠ u := fun h ↦ huC (h ▸ hzC)
      have hzv : z ≠ v := fun h ↦ hvC (h ▸ hzC)
      have hspl := ι.isSplicedEquiv_exteriorCode hconn
      have hedge_eq : D.edgePair.val x = ι.exteriorHalfEdgeMap (R.edgePair.val z) := by
        have hcon := congrArg (fun g : Perm (Fin (4 * n)) ↦ g (ι.exteriorFullEquiv (.inr z)))
          hspl.edge_conj
        rw [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hcon
        have h1' : R.edgePair.val z ≠ u :=
          fun heq ↦ hzv (by dsimp [v]; rw [← heq, R.edgePair.apply_apply])
        have h2' : R.edgePair.val z ≠ v := fun heq ↦ hzu (R.edgePair.val.injective heq)
        have hne1 :
            (Sum.inr (R.edgePair.val z) : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠ .inr v :=
          fun heq ↦ h2' (Sum.inr.inj heq)
        have hne2 :
            (Sum.inr (R.edgePair.val z) : Fin (4 * k) ⊕ Fin (4 * (n - k))) ≠ .inr u :=
          fun heq ↦ h1' (Sum.inr.inj heq)
        change ι.exteriorFullEquiv
            ((Equiv.swap (.inl (P.edgePair.val rP)) (.inr u))
              ((Equiv.swap (.inl rP) (.inr v)) (.inr (R.edgePair.val z)))) =
          D.edgePair.val (ι.exteriorFullEquiv (.inr z)) at hcon
        rw [Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne1,
          Equiv.swap_apply_of_ne_of_ne Sum.inr_ne_inl hne2,
          exteriorFullEquiv_inr, exteriorFullEquiv_inr, hzx] at hcon
        exact hcon.symm
      exact hx.2 (by rw [hedge_eq]; exact Finset.mem_image_of_mem _ (hC_edge z hzC))
    have h2 := D.two_le_card_cutBoundary hconn hU_ne hU_ne_univ
    rw [hcut_empty, Finset.card_empty] at h2
    omega
  rw [PermutationTriple.isConnected_iff, ← PermutationTriple.closure_pair_eq_monodromyGroup,
    toPermutationTriple_σ0, toPermutationTriple_σ1]
  exact ⟨hne, hpre⟩

/-- **Component-count decomposition (`\label{prop:rd-pattern-sharpness}`(2))**: for connected `D`
with an occurrence `ι`, `D.crossingComponentCount =
P.crossingComponentCount + (ι.exteriorCode hconn).crossingComponentCount - 1`. -/
theorem crossingComponentCount_eq {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hconn : D.toPermutationTriple.IsConnected) :
    D.crossingComponentCount =
      P.crossingComponentCount + (ι.exteriorCode hconn).crossingComponentCount - 1 :=
  (ι.isSplicedEquiv_exteriorCode hconn).crossingComponentCount_eq

/-- **Planarity decomposition (`\label{prop:rd-pattern-sharpness}`(2))**: for connected `P` and
connected `D` with an occurrence `ι`, `D` is planar iff both `P` and `ι.exteriorCode hconn` are
planar. -/
theorem isPlanar_iff {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hP_conn : P.toPermutationTriple.IsConnected) (hD_conn : D.toPermutationTriple.IsConnected) :
    D.IsPlanar ↔ P.IsPlanar ∧ (ι.exteriorCode hD_conn).IsPlanar :=
  (ι.isSplicedEquiv_exteriorCode hD_conn).isPlanar_iff hP_conn (ι.isConnected_exteriorCode hD_conn)
    hD_conn

/-- **Reducedness decomposition (`\label{prop:rd-pattern-sharpness}`(2))**: for connected `P` and
planar connected `D` with an occurrence `ι`, `D` is diagrammatically reduced iff both `P` and
`ι.exteriorCode hD_conn` are diagrammatically reduced. -/
theorem isReduced_iff {P : PDCode k} {rP : Fin (4 * k)}
    {D : PDCode n} {rD : Fin (4 * n)} (ι : PatternOccurrence P rP D rD)
    (hP_conn : P.toPermutationTriple.IsConnected) (hD_conn : D.toPermutationTriple.IsConnected)
    (hD_plan : D.IsPlanar) :
    D.IsReduced ↔ P.IsReduced ∧ (ι.exteriorCode hD_conn).IsReduced := by
  obtain ⟨hP_plan, hR_plan⟩ := (ι.isPlanar_iff hP_conn hD_conn).mp hD_plan
  exact (ι.isSplicedEquiv_exteriorCode hD_conn).isReduced_iff hP_conn
    (ι.isConnected_exteriorCode hD_conn) hP_plan hR_plan

end PatternOccurrence

end ExteriorDiagram

end PDCode

end TauCeti
