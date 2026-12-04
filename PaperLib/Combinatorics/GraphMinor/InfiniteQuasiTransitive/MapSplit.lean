module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapSurgery

/-!
# Vertex Splitting on Planar Combinatorial Maps

This module implements `SimpleGraph.CombMap.splitVertex`: given a combinatorial map `M` and two
distinct darts `d_start ≠ d_end` at the same source vertex `v₀`, splits `v₀` into an edge
`some v₀ — none : Option V`, moving the half-open rotation arc `inRotArc d_start d_end` to `none`
and keeping the complementary arc at `some v₀`.

## Main declarations

* `SimpleGraph.CombMap.inRotArc`: half-open `σ`-arc `[d_start .. d_end)` around `M.src d_start`.
* `SimpleGraph.CombMap.splitVertex`: planar vertex split recovering `M` under `contractEdge`.
* `SimpleGraph.CombMap.isPlanar_splitVertex`, `SimpleGraph.CombMap.isSimple_splitVertex`.
* `SimpleGraph.CombMap.toSimpleGraph_splitVertex_adj`.
* `SimpleGraph.CombMap.IsFaceCycleAt.splitVertex`: preserves all non-split face cycles.
* `SimpleGraph.CombMap.splitVertex_face_expand_start`,
  `SimpleGraph.CombMap.splitVertex_face_expand_end`: exact 4-gon expansion of triangular faces
  at `d_start` and `d_end`.
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u v

variable {V : Type u} {D : Type v} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-- Four-cycle permutation `(a, b, c, d)` on four pairwise distinct elements. -/
def fourCycle {X : Type*} [DecidableEq X] (a b c d : X) : Equiv.Perm X :=
  Equiv.swap a d * Equiv.swap a c * Equiv.swap a b

lemma fourCycle_apply {X : Type*} [DecidableEq X] {a b c d : X}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (x : X) :
    fourCycle a b c d x =
      if x = a then b else if x = b then c else if x = c then d else if x = d then a else x := by
  unfold fourCycle
  by_cases h1 : x = a
  · subst h1
    simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc,
      Equiv.swap_apply_of_ne_of_ne hab.symm hbd]
  · by_cases h2 : x = b
    · subst h2
      simp [h1, Equiv.swap_apply_right, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hac.symm hcd]
    · by_cases h3 : x = c
      · subst h3
        simp [h1, h2, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_right,
          Equiv.swap_apply_left]
      · by_cases h4 : x = d
        · subst h4
          simp [h1, h2, h3, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
            Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm, Equiv.swap_apply_right]
        · simp [h1, h2, h3, h4, Equiv.swap_apply_of_ne_of_ne]

/-- Predicate characterizing darts in the half-open `σ`-arc `[d_start .. d_end)` around
`M.src d_start`. -/
def inRotArc (M : CombMap V D) (d_start d_end x : D) : Prop :=
  ∃ k : ℕ, (M.σ ^ k) d_start = x ∧ ∀ j ≤ k, (M.σ ^ j) d_start ≠ d_end

lemma inRotArc_start (M : CombMap V D) {d_start d_end : D} (hne : d_start ≠ d_end) :
    M.inRotArc d_start d_end d_start :=
  ⟨0, rfl, fun j hj ↦ by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; exact hne⟩

@[simp]
lemma not_inRotArc_end (M : CombMap V D) (d_start d_end : D) :
    ¬ M.inRotArc d_start d_end d_end := by
  rintro ⟨k, hk, hall⟩; exact hall k le_rfl hk

lemma src_eq_of_inRotArc (M : CombMap V D) {d_start d_end x : D}
    (hx : M.inRotArc d_start d_end x) : M.src x = M.src d_start := by
  rcases hx with ⟨k, rfl, _⟩
  exact M.src_σ_pow k d_start

lemma inRotArc_σ_iff (M : CombMap V D) {d_start d_end : D}
    {x : D} (hx1 : x ≠ M.σ.symm d_start) (hx2 : x ≠ M.σ.symm d_end) :
    M.inRotArc d_start d_end (M.σ x) ↔ M.inRotArc d_start d_end x := by
  have hne_s : M.σ x ≠ d_start := fun h ↦ hx1 (by rw [← h, M.σ.symm_apply_apply])
  have hne_e : M.σ x ≠ d_end := fun h ↦ hx2 (by rw [← h, M.σ.symm_apply_apply])
  constructor
  · rintro ⟨k, hk, hall⟩
    cases k with
    | zero => exact absurd hk.symm hne_s
    | succ k =>
      rw [pow_succ', Equiv.Perm.mul_apply] at hk
      exact ⟨k, M.σ.injective hk, fun j hj ↦ hall j (Nat.le_succ_of_le hj)⟩
  · rintro ⟨k, rfl, hall⟩
    refine ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply], fun j hj ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [pow_succ', Equiv.Perm.mul_apply]; exact hne_e
    · exact hall j (Nat.lt_succ_iff.mp hlt)

lemma inRotArc_σ_symm_end (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) :
    M.inRotArc d_start d_end (M.σ.symm d_end) := by
  classical
  obtain ⟨n, hn⟩ := M.σ_trans d_start d_end hs
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (M.σ ^ k) d_start = d_end := by
    by_cases h0 : n = 0
    · subst h0; exact absurd hn hne
    · exact ⟨n, by omega, hn⟩
  let m := Nat.find hex
  have hm : 1 ≤ m ∧ (M.σ ^ m) d_start = d_end := Nat.find_spec hex
  refine ⟨m - 1, ?_, fun j hj hEq ↦ ?_⟩
  · apply M.σ.injective
    rw [M.σ.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm.1, hm.2]
  · by_cases hj0 : j = 0
    · subst hj0; exact hne hEq
    · exact Nat.find_min hex (show j < m by omega) ⟨by omega, hEq⟩

lemma not_inRotArc_σ_symm_start (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) :
    ¬ M.inRotArc d_start d_end (M.σ.symm d_start) := by
  rintro ⟨k, hk, hall⟩
  have hcyc : (M.σ ^ (k + 1)) d_start = d_start := by
    rw [pow_succ', Equiv.Perm.mul_apply, hk, M.σ.apply_symm_apply]
  obtain ⟨n, hn⟩ := M.σ_trans d_start d_end hs
  have hmod : (M.σ ^ n) d_start = (M.σ ^ (n % (k + 1))) d_start := by
    have hdiv : n = n % (k + 1) + (k + 1) * (n / (k + 1)) := by
      rw [add_comm]; exact (Nat.div_add_mod n (k + 1)).symm
    have hfix : ∀ t : ℕ, ((M.σ ^ (k + 1)) ^ t) d_start = d_start := fun t ↦ by
      induction t with
      | zero => rfl
      | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hcyc]
    conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul, hfix]
  have hlt : n % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by omega))
  exact hall (n % (k + 1)) hlt (hmod.symm.trans hn)

/-- Split vertex `v₀ = M.src d_start = M.src d_end` along two distinct darts `d_start ≠ d_end`
into an edge `{Sum.inr false, Sum.inr true}` joining `some v₀` to `none : Option V`.
Darts in `inRotArc d_start d_end` move to `none`, while all other darts at `v₀` stay at `some v₀`.
Contracting `Sum.inr false` recovers `M` identically. -/
noncomputable def splitVertex (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) :
    CombMap (Option V) (D ⊕ Bool) where
  α := Equiv.Perm.sumCongr M.α (Equiv.swap false true)
  α_invol := fun x ↦ by cases x with | inl d => simp [M.α_invol] | inr b => cases b <;> rfl
  α_ne := fun x h ↦ by
    cases x with
    | inl d => exact M.α_ne d (Sum.inl.inj h)
    | inr b => cases b <;> simp at h
  σ := fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) * liftPerm M.σ
  src := fun x ↦ match x with
    | Sum.inl d =>
      @ite _ (M.inRotArc d_start d_end d) (Classical.propDecidable _) none (some (M.src d))
    | Sum.inr false => some (M.src d_start)
    | Sum.inr true => none
  src_σ := fun x ↦ by
    classical
    have hρ := fourCycle_apply (a := (Sum.inl d_start : D ⊕ Bool)) (b := Sum.inr false)
      (c := Sum.inl d_end) (d := Sum.inr true)
      (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)
    cases x with
    | inl d =>
      rw [Equiv.Perm.mul_apply, liftPerm_inl, hρ]
      by_cases h1 : d = M.σ.symm d_start
      · subst h1
        have hna := M.not_inRotArc_σ_symm_start hs
        simp only [M.σ.apply_symm_apply, ↓reduceIte, hna]
        have hsrc := M.src_σ (M.σ.symm d_start)
        rw [M.σ.apply_symm_apply] at hsrc; exact congrArg some hsrc
      · by_cases h2 : d = M.σ.symm d_end
        · subst h2
          have ha := M.inRotArc_σ_symm_end hs hne
          simp only [M.σ.apply_symm_apply, hne.symm, Sum.inl.injEq, ↓reduceIte, reduceCtorEq, ha]
        · have hne1 : M.σ d ≠ d_start := fun h ↦ h1 (by rw [← h, M.σ.symm_apply_apply])
          have hne2 : M.σ d ≠ d_end := fun h ↦ h2 (by rw [← h, M.σ.symm_apply_apply])
          simp only [hne1, hne2, Sum.inl.injEq, ↓reduceIte, reduceCtorEq]
          have hiff := M.inRotArc_σ_iff h1 h2
          by_cases ha : M.inRotArc d_start d_end d
          · simp [ha, hiff.mpr ha]
          · simp [ha, show ¬ M.inRotArc d_start d_end (M.σ d) from fun h ↦ ha (hiff.mp h), M.src_σ]
    | inr b =>
      rw [Equiv.Perm.mul_apply, liftPerm_inr, hρ]
      cases b
      · simp [hs]
      · simp [M.inRotArc_start hne]
  σ_trans := fun x y hxy ↦ by
    classical
    let σ' : Equiv.Perm (D ⊕ Bool) :=
      fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) * liftPerm M.σ
    have hρ := fourCycle_apply (a := (Sum.inl d_start : D ⊕ Bool)) (b := Sum.inr false)
      (c := Sum.inl d_end) (d := Sum.inr true)
      (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)
    have hσ_f : σ' (Sum.inr false) = Sum.inl d_end := by simp [σ', hρ]
    have hσ_t : σ' (Sum.inr true) = Sum.inl d_start := by simp [σ', hρ]
    have hσ_gen : ∀ d : D, d ≠ M.σ.symm d_start → d ≠ M.σ.symm d_end →
        σ' (Sum.inl d) = Sum.inl (M.σ d) := fun d h1 h2 ↦ by
      have hs1 : M.σ d ≠ d_start := fun h ↦ h1 (by rw [← h, M.σ.symm_apply_apply])
      have hs2 : M.σ d ≠ d_end := fun h ↦ h2 (by rw [← h, M.σ.symm_apply_apply])
      simp [σ', hρ, hs1, hs2]
    have hsc_arc : ∀ d : D, M.inRotArc d_start d_end d →
        σ'.SameCycle (Sum.inr true) (Sum.inl d) := by
      rintro d ⟨k, rfl, hall⟩
      have hpow : ∀ j ≤ k, (σ' ^ (j + 1)) (Sum.inr true) = Sum.inl ((M.σ ^ j) d_start) := by
        intro j hj
        induction j with
        | zero => simpa using hσ_t
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hj), pow_succ',
            Equiv.Perm.mul_apply]
          have hne_s : (M.σ ^ j) d_start ≠ M.σ.symm d_start := fun h ↦
            M.not_inRotArc_σ_symm_start hs ⟨j, h, fun t ht ↦ hall t (by omega)⟩
          have hne_e : (M.σ ^ j) d_start ≠ M.σ.symm d_end := fun h ↦
            hall (j + 1) hj (by rw [pow_succ', Equiv.Perm.mul_apply, h, M.σ.apply_symm_apply])
          exact hσ_gen _ hne_s hne_e
      exact ⟨((k + 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hpow k le_rfl⟩
    have hsc_comp : ∀ d : D, M.src d = M.src d_start → ¬ M.inRotArc d_start d_end d →
        σ'.SameCycle (Sum.inr false) (Sum.inl d) := by
      intro d hsd hna
      obtain ⟨n, hn⟩ := M.σ_trans d_end d (hs.symm.trans hsd.symm)
      have hex : ∃ k : ℕ, (M.σ ^ k) d_end = d := ⟨n, hn⟩
      let m := Nat.find hex
      have hm : (M.σ ^ m) d_end = d := Nat.find_spec hex
      have hnot_s : ∀ j < m, (M.σ ^ j) d_end ≠ M.σ.symm d_start := fun j hjm hEq ↦ by
        have hstart : (M.σ ^ (j + 1)) d_end = d_start := by
          rw [pow_succ', Equiv.Perm.mul_apply, hEq, M.σ.apply_symm_apply]
        have hd_reach : (M.σ ^ (m - (j + 1))) d_start = d := by
          rw [← hstart, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hm]
        by_cases hhit : ∃ t ≤ m - (j + 1), (M.σ ^ t) d_start = d_end
        · rcases hhit with ⟨t, ht, hteq⟩
          have hd' : (M.σ ^ (m - (j + 1) - t)) d_end = d := by
            rw [← hteq, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel ht, hd_reach]
          exact Nat.find_min hex (show m - (j + 1) - t < m by omega) hd'
        · push Not at hhit
          exact hna ⟨m - (j + 1), hd_reach, hhit⟩
      have hnot_e : ∀ j < m, (M.σ ^ j) d_end ≠ M.σ.symm d_end := fun j hjm hEq ↦ by
        have hcyc : (M.σ ^ (j + 1)) d_end = d_end := by
          rw [pow_succ', Equiv.Perm.mul_apply, hEq, M.σ.apply_symm_apply]
        have hd' : (M.σ ^ (m - (j + 1))) d_end = d := by
          rw [← hcyc, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), hm]
        exact Nat.find_min hex (show m - (j + 1) < m by omega) hd'
      have hpow : ∀ j ≤ m, (σ' ^ (j + 1)) (Sum.inr false) = Sum.inl ((M.σ ^ j) d_end) := by
        intro j hj
        induction j with
        | zero => simpa using hσ_f
        | succ j ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le hj), pow_succ',
            Equiv.Perm.mul_apply]
          exact hσ_gen _ (hnot_s j (by omega)) (hnot_e j (by omega))
      exact ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast, ← hm]; exact hpow m le_rfl⟩
    have hsc_other : ∀ d₁ d₂ : D, M.src d₁ ≠ M.src d_start → M.src d₁ = M.src d₂ →
        σ'.SameCycle (Sum.inl d₁) (Sum.inl d₂) := by
      intro d₁ d₂ hne_v h12
      obtain ⟨n, rfl⟩ := M.σ_trans d₁ d₂ h12
      have hpow : ∀ k : ℕ, (σ' ^ k) (Sum.inl d₁) = Sum.inl ((M.σ ^ k) d₁) := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          have hsrc_k : M.src ((M.σ ^ k) d₁) ≠ M.src d_start := by
            rw [M.src_σ_pow]; exact hne_v
          exact hσ_gen _ (fun h ↦ hsrc_k (by
            rw [h]; have := M.src_σ (M.σ.symm d_start); rw [M.σ.apply_symm_apply] at this
            exact this.symm))
            (fun h ↦ hsrc_k (by
            rw [h]; have := M.src_σ (M.σ.symm d_end); rw [M.σ.apply_symm_apply] at this
            exact this.symm.trans hs.symm))
      exact ⟨(n : ℕ), by simpa using hpow n⟩
    let srcF : D ⊕ Bool → Option V := fun z ↦ match z with
      | Sum.inl d =>
        @ite _ (M.inRotArc d_start d_end d) (Classical.propDecidable _) none (some (M.src d))
      | Sum.inr false => some (M.src d_start)
      | Sum.inr true => none
    have hmem : ∀ z : D ⊕ Bool, srcF z = none → σ'.SameCycle (Sum.inr true) z := fun z hz ↦ by
      cases z with
      | inl d =>
        by_cases ha : M.inRotArc d_start d_end d
        · exact hsc_arc d ha
        · simp [srcF, ha] at hz
      | inr b =>
        cases b with
        | false => simp [srcF] at hz
        | true => exact Equiv.Perm.SameCycle.rfl
    have hmem_v0 : ∀ z : D ⊕ Bool, srcF z = some (M.src d_start) →
        σ'.SameCycle (Sum.inr false) z := fun z hz ↦ by
      cases z with
      | inl d =>
        by_cases ha : M.inRotArc d_start d_end d
        · simp [srcF, ha] at hz
        · simp only [srcF, ha, ↓reduceIte, Option.some.injEq] at hz
          exact hsc_comp d hz ha
      | inr b =>
        cases b with
        | false => exact Equiv.Perm.SameCycle.rfl
        | true => simp [srcF] at hz
    have hsc : σ'.SameCycle x y := by
      cases hx : srcF x with
      | none => exact (hmem x hx).symm.trans (hmem y (hxy.symm.trans hx))
      | some v =>
        by_cases hv : v = M.src d_start
        · subst hv; exact (hmem_v0 x hx).symm.trans (hmem_v0 y (hxy.symm.trans hx))
        · cases x with
          | inr b =>
            cases b with
            | false => simp [srcF] at hx; exact absurd hx.symm hv
            | true => simp [srcF] at hx
          | inl d₁ =>
            cases y with
            | inr b =>
              have hy : srcF (Sum.inr b) = some v := hxy.symm.trans hx
              cases b with
              | false => simp [srcF] at hy; exact absurd hy.symm hv
              | true => simp [srcF] at hy
            | inl d₂ =>
              have hy : srcF (Sum.inl d₂) = some v := hxy.symm.trans hx
              by_cases ha1 : M.inRotArc d_start d_end d₁
              · simp [srcF, ha1] at hx
              · by_cases ha2 : M.inRotArc d_start d_end d₂
                · simp [srcF, ha2] at hy
                · simp only [srcF, ha1, ↓reduceIte, Option.some.injEq] at hx
                  simp only [srcF, ha2, ↓reduceIte, Option.some.injEq] at hy
                  exact hsc_other d₁ d₂ (hx ▸ hv) (hx.trans hy.symm)
    exact hsc.exists_nat_pow_eq

lemma splitVertex_src_inl (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) (d : D) :
    (M.splitVertex hs hne).src (Sum.inl d) =
      @ite _ (M.inRotArc d_start d_end d) (Classical.propDecidable _) none (some (M.src d)) := rfl

lemma splitVertex_tgt_inl (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) (d : D) :
    (M.splitVertex hs hne).tgt (Sum.inl d) =
      @ite _ (M.inRotArc d_start d_end (M.α d)) (Classical.propDecidable _)
        none (some (M.tgt d)) := by
  rw [← (M.splitVertex hs hne).src_α]
  change (M.splitVertex hs hne).src (Sum.inl (M.α d)) = _
  rw [splitVertex_src_inl, M.src_α]

@[simp]
lemma splitVertex_φ_false (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) :
    (M.splitVertex hs hne).φ (Sum.inr false) = Sum.inl d_start := by
  rw [(M.splitVertex hs hne).φ_apply]
  change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
    liftPerm M.σ) (Sum.inr true) = Sum.inl d_start
  rw [Equiv.Perm.mul_apply, liftPerm_inr,
    fourCycle_apply (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)]
  simp

@[simp]
lemma splitVertex_φ_true (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) :
    (M.splitVertex hs hne).φ (Sum.inr true) = Sum.inl d_end := by
  rw [(M.splitVertex hs hne).φ_apply]
  change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
    liftPerm M.σ) (Sum.inr false) = Sum.inl d_end
  rw [Equiv.Perm.mul_apply, liftPerm_inr,
    fourCycle_apply (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)]
  simp

lemma splitVertex_φ_prev_start (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) :
    (M.splitVertex hs hne).φ (Sum.inl (M.φ.symm d_start)) = Sum.inr false := by
  rw [(M.splitVertex hs hne).φ_apply]
  have h1 : M.α (M.φ.symm d_start) = M.σ.symm d_start := by
    apply M.σ.injective
    have : M.σ (M.α (M.φ.symm d_start)) = M.φ (M.φ.symm d_start) := rfl
    rw [this, M.φ.apply_symm_apply, M.σ.apply_symm_apply]
  change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
    liftPerm M.σ) (Sum.inl (M.α (M.φ.symm d_start))) = Sum.inr false
  rw [Equiv.Perm.mul_apply, liftPerm_inl, h1, M.σ.apply_symm_apply,
    fourCycle_apply (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)]
  simp

lemma splitVertex_φ_prev_end (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) :
    (M.splitVertex hs hne).φ (Sum.inl (M.φ.symm d_end)) = Sum.inr true := by
  rw [(M.splitVertex hs hne).φ_apply]
  have h1 : M.α (M.φ.symm d_end) = M.σ.symm d_end := by
    apply M.σ.injective
    have : M.σ (M.α (M.φ.symm d_end)) = M.φ (M.φ.symm d_end) := rfl
    rw [this, M.φ.apply_symm_apply, M.σ.apply_symm_apply]
  change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
    liftPerm M.σ) (Sum.inl (M.α (M.φ.symm d_end))) = Sum.inr true
  rw [Equiv.Perm.mul_apply, liftPerm_inl, h1, M.σ.apply_symm_apply,
    fourCycle_apply (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)]
  simp [hne.symm]

lemma splitVertex_φ_inl_of_ne (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) {d : D}
    (h1 : M.φ d ≠ d_start) (h2 : M.φ d ≠ d_end) :
    (M.splitVertex hs hne).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  rw [(M.splitVertex hs hne).φ_apply]
  change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
    liftPerm M.σ) (Sum.inl (M.α d)) = Sum.inl (M.φ d)
  rw [Equiv.Perm.mul_apply, liftPerm_inl]
  change fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true)
    (Sum.inl (M.φ d)) = Sum.inl (M.φ d)
  rw [fourCycle_apply (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)]
  simp [h1, h2]

lemma isPlanar_splitVertex (M : CombMap V D) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end)
    (hno : ∀ v : V, ∃ d : D, M.src d = v) (hP : M.IsPlanar) :
    (M.splitVertex hs hne).IsPlanar := by
  classical
  let M' := M.splitVertex hs hne
  have hαf : M'.α (Sum.inr false) = Sum.inr true := rfl
  have hsrc_f : M'.src (Sum.inr false) = some (M.src d_start) := rfl
  have htgt_f : M'.tgt (Sum.inr false) = none := by rw [← M'.src_α, hαf]; rfl
  have hne_f : M'.src (Sum.inr false) ≠ M'.tgt (Sum.inr false) := by rw [hsrc_f, htgt_f]; simp
  let eV : V ≃ {v : Option V // v ≠ M'.tgt (Sum.inr false)} :=
    { toFun := fun v ↦ ⟨some v, by rw [htgt_f]; simp⟩
      invFun := fun v ↦ match v.1, v.2 with
        | some a, _ => a
        | none, h => absurd htgt_f.symm h
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        cases v with | none => exact absurd htgt_f.symm hv | some a => rfl }
  let eD : D ≃ {x : D ⊕ Bool // x ≠ Sum.inr false ∧ x ≠ M'.α (Sum.inr false)} :=
    { toFun := fun d ↦ ⟨Sum.inl d, by simp, by rw [hαf]; simp⟩
      invFun := fun x ↦ match x.1, x.2 with
        | Sum.inl d, _ => d
        | Sum.inr false, ⟨h, _⟩ => absurd rfl h
        | Sum.inr true, ⟨_, h⟩ => absurd hαf.symm h
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl d => rfl
        | inr b =>
          cases b with
          | false => exact absurd rfl hx.1
          | true => exact absurd hαf.symm hx.2 }
  have hρ := fourCycle_apply (a := (Sum.inl d_start : D ⊕ Bool)) (b := Sum.inr false)
    (c := Sum.inl d_end) (d := Sum.inr true)
    (by simp) (by simp [hne]) (by simp) (by simp) (by simp) (by simp)
  let τ : Equiv.Perm (D ⊕ Bool) := M'.σ * Equiv.swap (Sum.inr false) (M'.α (Sum.inr false))
  have hτ_f : τ (Sum.inr false) = Sum.inl d_start := by
    simp only [τ, hαf, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
      liftPerm M.σ) (Sum.inr true) = _
    rw [Equiv.Perm.mul_apply, liftPerm_inr, hρ]; simp
  have hτ_t : τ (M'.α (Sum.inr false)) = Sum.inl d_end := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
      liftPerm M.σ) (Sum.inr false) = _
    rw [Equiv.Perm.mul_apply, liftPerm_inr, hρ]; simp
  let iso : CombMapIso M (M'.contractEdge (Sum.inr false) hne_f) :=
    { vertEquiv := eV
      dartEquiv := eD
      map_α := fun _ ↦ rfl
      map_σ := fun d ↦ by
        apply Subtype.ext
        change Sum.inl (M.σ d) = skipTwo τ (Sum.inr false) (M'.α (Sum.inr false)) (Sum.inl d)
        rw [skipTwo_apply_of_ne τ (M'.α_ne _).symm (by simp) (by rw [hαf]; simp)]
        have hτd : τ (Sum.inl d) =
            if M.σ d = d_start then Sum.inr false
            else if M.σ d = d_end then Sum.inr true
            else Sum.inl (M.σ d) := by
          change M'.σ (Equiv.swap (Sum.inr false) (M'.α (Sum.inr false)) (Sum.inl d)) = _
          rw [hαf, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
          change (fourCycle (Sum.inl d_start) (Sum.inr false) (Sum.inl d_end) (Sum.inr true) *
            liftPerm M.σ) (Sum.inl d) = _
          rw [Equiv.Perm.mul_apply, liftPerm_inl, hρ]
          by_cases h1 : M.σ d = d_start
          · simp [h1]
          · by_cases h2 : M.σ d = d_end <;> simp [h1, h2]
        rw [hτd]
        by_cases h1 : M.σ d = d_start
        · have hne_s : (Sum.inl d_start : D ⊕ Bool) ≠ M'.α (Sum.inr false) := by rw [hαf]; simp
          simp [h1, hτ_f, hne_s]
        · by_cases h2 : M.σ d = d_end
          · rw [h2]
            simp only [hne.symm, ↓reduceIte, ← hαf, hτ_t]
            have hne_t : M'.α (Sum.inr false) ≠ Sum.inr false := M'.α_ne _
            simp [hne_t]
          · have hne1 : (Sum.inl (M.σ d) : D ⊕ Bool) ≠ Sum.inr false := by simp
            have hne2 : (Sum.inl (M.σ d) : D ⊕ Bool) ≠ M'.α (Sum.inr false) := by rw [hαf]; simp
            simp [h1, h2, hne1, hne2]
      map_src := fun d ↦ by
        apply Subtype.ext
        change some (M.src d) = (M'.contractVert (Sum.inr false) hne_f (M'.src (Sum.inl d))).1
        by_cases ha : M.inRotArc d_start d_end d
        · have hsrc_d : M'.src (Sum.inl d) = M'.tgt (Sum.inr false) := by
            rw [htgt_f, M.splitVertex_src_inl hs hne d]; simp [ha]
          rw [hsrc_d, M'.contractVert_tgt]
          exact congrArg some (M.src_eq_of_inRotArc ha)
        · have hsrc_d : M'.src (Sum.inl d) = some (M.src d) := by
            rw [M.splitVertex_src_inl hs hne d]; simp [ha]
          rw [hsrc_d, M'.contractVert_of_ne (Sum.inr false) hne_f (by rw [htgt_f]; simp)] }
  exact isPlanar_of_contractEdge_iso (Sum.inr false) hne_f hno iso hP

lemma isSimple_splitVertex (M : CombMap V D) (hS : M.IsSimple) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) :
    (M.splitVertex hs hne).IsSimple := by
  classical
  let M' := M.splitVertex hs hne
  have hproj : ∀ x : D, (M'.src (Sum.inl x)).getD (M.src d_start) = M.src x := fun x ↦ by
    rw [M.splitVertex_src_inl hs hne x]
    by_cases ha : M.inRotArc d_start d_end x
    · simp [ha, M.src_eq_of_inRotArc ha]
    · simp [ha]
  have hproj_t : ∀ x : D, (M'.tgt (Sum.inl x)).getD (M.src d_start) = M.tgt x := fun x ↦ by
    rw [M.splitVertex_tgt_inl hs hne x]
    by_cases ha : M.inRotArc d_start d_end (M.α x)
    · simp [ha, ← M.src_α, M.src_eq_of_inRotArc ha]
    · simp [ha]
  refine ⟨fun x h ↦ ?_, fun x y hs' ht' ↦ ?_⟩
  · cases x with
    | inl d => exact hS.1 d (by rw [← hproj d, ← hproj_t d, h])
    | inr b =>
      rw [← M'.src_α] at h
      cases b <;> simp [M', splitVertex] at h
  · cases x with
    | inl d₁ =>
      cases y with
      | inl d₂ =>
        exact congrArg Sum.inl (hS.2 d₁ d₂
          (by rw [← hproj d₁, ← hproj d₂, hs']) (by rw [← hproj_t d₁, ← hproj_t d₂, ht']))
      | inr b =>
        have ht_b : (M'.tgt (Sum.inr b)).getD (M.src d_start) = M.src d_start := by
          rw [← M'.src_α]; cases b <;> rfl
        have hs_b : (M'.src (Sum.inr b)).getD (M.src d_start) = M.src d_start := by
          cases b <;> rfl
        exact False.elim (hS.1 d₁ (by rw [← hproj d₁, ← hproj_t d₁, hs', ht', hs_b, ht_b]))
    | inr b =>
      cases y with
      | inl d₂ =>
        have ht_b : (M'.tgt (Sum.inr b)).getD (M.src d_start) = M.src d_start := by
          rw [← M'.src_α]; cases b <;> rfl
        have hs_b : (M'.src (Sum.inr b)).getD (M.src d_start) = M.src d_start := by
          cases b <;> rfl
        exact False.elim (hS.1 d₂ (by rw [← hproj d₂, ← hproj_t d₂, ← hs', ← ht', hs_b, ht_b]))
      | inr c =>
        cases b <;> cases c
        · rfl
        · simp [splitVertex] at hs'
        · simp [splitVertex] at hs'
        · rfl

lemma toSimpleGraph_splitVertex_adj (M : CombMap V D) (hS : M.IsSimple) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end) (x y : Option V) :
    (M.splitVertex hs hne).toSimpleGraph.Adj x y ↔
      match x, y with
      | some a, some b =>
        a ≠ b ∧ ∃ d : D, M.src d = a ∧ M.tgt d = b ∧
          ¬ M.inRotArc d_start d_end d ∧ ¬ M.inRotArc d_start d_end (M.α d)
      | some a, none =>
        a = M.src d_start ∨ ∃ d : D, M.src d = a ∧ M.inRotArc d_start d_end (M.α d)
      | none, some b =>
        b = M.src d_start ∨ ∃ d : D, M.inRotArc d_start d_end d ∧ M.tgt d = b
      | none, none => False := by
  classical
  let M' := M.splitVertex hs hne
  simp only [toSimpleGraph_adj]
  cases x with
  | none =>
    cases y with
    | none => simp
    | some b =>
      constructor
      · rintro ⟨_, (d | (false | true)), h1, h2⟩
        · rw [M.splitVertex_src_inl hs hne d] at h1
          rw [M.splitVertex_tgt_inl hs hne d] at h2
          by_cases ha1 : M.inRotArc d_start d_end d
          · by_cases ha2 : M.inRotArc d_start d_end (M.α d)
            · simp [ha2] at h2
            · simp only [ha2, ↓reduceIte, Option.some.injEq] at h2
              exact Or.inr ⟨d, ha1, h2⟩
          · simp [ha1] at h1
        · simp [splitVertex] at h1
        · rw [← M'.src_α] at h2; exact Or.inl (Option.some.inj h2).symm
      · rintro (rfl | ⟨d, ha1, rfl⟩)
        · exact ⟨by simp, Sum.inr true, rfl, by rw [← M'.src_α]; rfl⟩
        · have ha2 : ¬ M.inRotArc d_start d_end (M.α d) := fun h ↦
            hS.1 d ((M.src_eq_of_inRotArc ha1).trans (M.src_eq_of_inRotArc h).symm)
          exact ⟨by simp, Sum.inl d, by rw [M.splitVertex_src_inl]; simp [ha1],
            by rw [M.splitVertex_tgt_inl]; simp [ha2]⟩
  | some a =>
    cases y with
    | none =>
      constructor
      · rintro ⟨_, (d | (false | true)), h1, h2⟩
        · rw [M.splitVertex_src_inl hs hne d] at h1
          rw [M.splitVertex_tgt_inl hs hne d] at h2
          by_cases ha1 : M.inRotArc d_start d_end d
          · simp [ha1] at h1
          · by_cases ha2 : M.inRotArc d_start d_end (M.α d)
            · simp only [ha1, ↓reduceIte, Option.some.injEq] at h1
              exact Or.inr ⟨d, h1, ha2⟩
            · simp [ha2] at h2
        · exact Or.inl (Option.some.inj h1).symm
        · simp [splitVertex] at h1
      · rintro (rfl | ⟨d, rfl, ha2⟩)
        · exact ⟨by simp, Sum.inr false, rfl, by rw [← M'.src_α]; rfl⟩
        · have ha1 : ¬ M.inRotArc d_start d_end d := fun h ↦
            hS.1 d ((M.src_eq_of_inRotArc h).trans (M.src_eq_of_inRotArc ha2).symm)
          exact ⟨by simp, Sum.inl d, by rw [M.splitVertex_src_inl]; simp [ha1],
            by rw [M.splitVertex_tgt_inl]; simp [ha2]⟩
    | some b =>
      constructor
      · rintro ⟨hne', (d | (false | true)), h1, h2⟩
        · rw [M.splitVertex_src_inl hs hne d] at h1
          rw [M.splitVertex_tgt_inl hs hne d] at h2
          by_cases ha1 : M.inRotArc d_start d_end d
          · simp [ha1] at h1
          · by_cases ha2 : M.inRotArc d_start d_end (M.α d)
            · simp [ha2] at h2
            · simp only [ha1, ↓reduceIte, Option.some.injEq] at h1
              simp only [ha2, ↓reduceIte, Option.some.injEq] at h2
              exact ⟨fun h ↦ hne' (congrArg some h), d, h1, h2, ha1, ha2⟩
        · rw [← M'.src_α] at h2; simp [M', splitVertex] at h2
        · simp [splitVertex] at h1
      · rintro ⟨hab, d, rfl, rfl, ha1, ha2⟩
        exact ⟨by simpa using hab, Sum.inl d,
          by rw [M.splitVertex_src_inl]; simp [ha1], by rw [M.splitVertex_tgt_inl]; simp [ha2]⟩

lemma IsFaceCycleAt.splitVertex {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end)
    (hds : M.faceOf d_start ≠ M.faceOf d₀) (hde : M.faceOf d_end ≠ M.faceOf d₀)
    (hno_arc : ∀ i : Fin C.length, ¬ M.inRotArc d_start d_end ((M.φ ^ i.1) d₀)) :
    (M.splitVertex hs hne).IsFaceCycleAt (C.map some) (Sum.inl d₀) := by
  have hpow : ∀ n : ℕ, ((M.splitVertex hs hne).φ ^ n) (Sum.inl d₀) = Sum.inl ((M.φ ^ n) d₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact M.splitVertex_φ_inl_of_ne hs hne
        (fun h1 ↦ hds (by rw [← h1, M.faceOf_φ, M.faceOf_φ_pow]))
        (fun h2 ↦ hde (by rw [← h2, M.faceOf_φ, M.faceOf_φ_pow]))
  refine ⟨?_, ?_⟩
  · rw [List.length_map, hpow, h.1]
  · intro i
    rw [hpow, List.get_eq_getElem, List.getElem_map]
    have hi : i.1 < C.length := by simpa using i.2
    rw [M.splitVertex_src_inl hs hne ((M.φ ^ i.1) d₀)]
    simp only [hno_arc ⟨i.1, hi⟩, ↓reduceIte]
    exact congrArg some (h.2 ⟨i.1, hi⟩)

/-- When `d_start` belongs to a triangular face `(d_start, d₁, d₂)` distinct from `M.faceOf d_end`,
`splitVertex` expands that triangle into an exact 4-gon face at `Sum.inr false` reading
`[some (M.src d_start), none, some (M.tgt d_start), some (M.tgt (M.φ d_start))]`. -/
lemma splitVertex_face_expand_start (M : CombMap V D) (hS : M.IsSimple) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end)
    (htri : (M.φ ^ 3) d_start = d_start) (hdiff : M.faceOf d_start ≠ M.faceOf d_end) :
    (M.splitVertex hs hne).IsFaceCycleAt
      [some (M.src d_start), none, some (M.tgt d_start), some (M.tgt (M.φ d_start))]
      (Sum.inr false) := by
  let d₁ := M.φ d_start
  let d₂ := M.φ d₁
  have hd₂ : M.φ d₂ = d_start := by simpa [d₁, d₂, pow_succ'] using htri
  have hprev : M.φ.symm d_start = d₂ := by
    apply M.φ.injective; rw [M.φ.apply_symm_apply, hd₂]
  have hφ0 : (M.splitVertex hs hne).φ (Sum.inr false) = Sum.inl d_start :=
    M.splitVertex_φ_false hs hne
  have hφ1 : (M.splitVertex hs hne).φ (Sum.inl d_start) = Sum.inl d₁ := by
    apply M.splitVertex_φ_inl_of_ne hs hne
    · intro h; exact hS.1 d_start (by rw [← M.src_φ, h])
    · intro h; exact hdiff (by rw [← h, M.faceOf_φ])
  have hφ2 : (M.splitVertex hs hne).φ (Sum.inl d₁) = Sum.inl d₂ := by
    apply M.splitVertex_φ_inl_of_ne hs hne
    · intro h
      have hfix : M.φ d_start = d_start := by
        have h' : M.φ d₂ = M.φ d_start := congrArg M.φ h
        exact h'.symm.trans hd₂
      exact hS.1 d_start (by rw [← M.src_φ, hfix])
    · intro h; exact hdiff (by rw [← h, M.faceOf_φ, M.faceOf_φ])
  have hφ3 : (M.splitVertex hs hne).φ (Sum.inl d₂) = Sum.inr false := by
    rw [← hprev]; exact M.splitVertex_φ_prev_start hs hne
  have hna1 : ¬ M.inRotArc d_start d_end d₁ := fun ha ↦
    hS.1 d_start (by rw [← M.src_φ, M.src_eq_of_inRotArc ha])
  have hna2 : ¬ M.inRotArc d_start d_end d₂ := fun ha ↦
    hS.1 d₂ (by rw [M.src_eq_of_inRotArc ha, ← M.src_φ, hd₂])
  have h3 : ((M.splitVertex hs hne).φ ^ 3) (Sum.inr false) = Sum.inl d₂ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hφ0, hφ1, hφ2]
  refine ⟨?_, ?_⟩
  · change ((M.splitVertex hs hne).φ ^ 4) (Sum.inr false) = Sum.inr false
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply, h3, hφ3]
  · intro ⟨i, hi⟩
    have hi4 : i < 4 := hi
    interval_cases i
    · rfl
    · rw [pow_one, hφ0, M.splitVertex_src_inl hs hne d_start]
      simp [M.inRotArc_start hne]
    · rw [pow_two, Equiv.Perm.mul_apply, hφ0, hφ1, M.splitVertex_src_inl hs hne d₁]
      simp [hna1, d₁, M.src_φ]
    · rw [h3, M.splitVertex_src_inl hs hne d₂]
      simp [hna2, d₂, d₁, M.src_φ]

/-- When `d_end` belongs to a triangular face `(d_end, d₁', d₂')` distinct from `M.faceOf d_start`,
`splitVertex` expands that triangle into an exact 4-gon face at `Sum.inr true` reading
`[none, some (M.src d_end), some (M.tgt d_end), some (M.tgt (M.φ d_end))]`. -/
lemma splitVertex_face_expand_end (M : CombMap V D) (hS : M.IsSimple) {d_start d_end : D}
    (hs : M.src d_start = M.src d_end) (hne : d_start ≠ d_end)
    (htri : (M.φ ^ 3) d_end = d_end) (hdiff : M.faceOf d_start ≠ M.faceOf d_end) :
    (M.splitVertex hs hne).IsFaceCycleAt
      [none, some (M.src d_end), some (M.tgt d_end), some (M.tgt (M.φ d_end))]
      (Sum.inr true) := by
  let d₁ := M.φ d_end
  let d₂ := M.φ d₁
  have hd₂ : M.φ d₂ = d_end := by simpa [d₁, d₂, pow_succ'] using htri
  have hprev : M.φ.symm d_end = d₂ := by
    apply M.φ.injective; rw [M.φ.apply_symm_apply, hd₂]
  have hφ0 : (M.splitVertex hs hne).φ (Sum.inr true) = Sum.inl d_end :=
    M.splitVertex_φ_true hs hne
  have hφ1 : (M.splitVertex hs hne).φ (Sum.inl d_end) = Sum.inl d₁ := by
    apply M.splitVertex_φ_inl_of_ne hs hne
    · intro h; exact hdiff (by rw [← h, M.faceOf_φ])
    · intro h; exact hS.1 d_end (by rw [← M.src_φ, h])
  have hφ2 : (M.splitVertex hs hne).φ (Sum.inl d₁) = Sum.inl d₂ := by
    apply M.splitVertex_φ_inl_of_ne hs hne
    · intro h; exact hdiff (by rw [← h, M.faceOf_φ, M.faceOf_φ])
    · intro h
      have hfix : M.φ d_end = d_end := by
        have h' : M.φ d₂ = M.φ d_end := congrArg M.φ h
        exact h'.symm.trans hd₂
      exact hS.1 d_end (by rw [← M.src_φ, hfix])
  have hφ3 : (M.splitVertex hs hne).φ (Sum.inl d₂) = Sum.inr true := by
    rw [← hprev]; exact M.splitVertex_φ_prev_end hs hne
  have hna1 : ¬ M.inRotArc d_start d_end d₁ := fun ha ↦
    hS.1 d_end (by rw [← M.src_φ, M.src_eq_of_inRotArc ha, hs])
  have hna2 : ¬ M.inRotArc d_start d_end d₂ := fun ha ↦
    hS.1 d₂ (by rw [M.src_eq_of_inRotArc ha, hs, ← M.src_φ, hd₂])
  have h3 : ((M.splitVertex hs hne).φ ^ 3) (Sum.inr true) = Sum.inl d₂ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', pow_two, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, hφ0, hφ1, hφ2]
  refine ⟨?_, ?_⟩
  · change ((M.splitVertex hs hne).φ ^ 4) (Sum.inr true) = Sum.inr true
    rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ', Equiv.Perm.mul_apply, h3, hφ3]
  · intro ⟨i, hi⟩
    have hi4 : i < 4 := hi
    interval_cases i
    · rfl
    · rw [pow_one, hφ0, M.splitVertex_src_inl hs hne d_end]
      simp
    · rw [pow_two, Equiv.Perm.mul_apply, hφ0, hφ1, M.splitVertex_src_inl hs hne d₁]
      simp [hna1, d₁, M.src_φ]
    · rw [h3, M.splitVertex_src_inl hs hne d₂]
      simp [hna2, d₂, d₁, M.src_φ]

end CombMap

end SimpleGraph
