module

public import PaperLib.Combinatorics.GraphMinor.ThomassenFlatBase

/-!
# Flatness Reduction — Case 1 (Clique / `≤ 3`-Separator Reduction)

This module proves **Case 1** of the flatness / two-paths induction: when `(F, C)` admits a
separation `(K ∪ S, Kᶜ)` with `K` nonempty and disjoint from `Set.range C`, `S.encard ≤ 3`,
and every pair of distinct vertices in `S` connected through `K`:

* `SimpleGraph.cliqueSepGraph`: deletes `K` and adds a clique on `S`.
* `SimpleGraph.hasCross_lift_of_clique_sep`: lifts any cross on `cliqueSepGraph F S K` to
  `HasCross F C`.
* `SimpleGraph.flatDecomp_lift_of_clique_sep`: lifts any flat decomposition of
  `cliqueSepGraph F S K` to `FlatDecomp F C` (handling `S ⊄ U`, `|S| ≤ 2` uniformly via
  `exists_doubleEdge`, and `|S| = 3` via `exists_cutCycle` and a shared symmetric side helper).
-/

@[expose] public section

open Equiv Equiv.Perm MulAction TauCeti

namespace SimpleGraph

variable {W : Type*}

/-! ### 1. Clique-Separator Graph and Cross Lifting -/

/-- Delete `K` from `F` and turn `S ⊆ Kᶜ` into a clique. -/
def cliqueSepGraph (F : SimpleGraph W) (S K : Set W) : SimpleGraph (Kᶜ : Set W) where
  Adj u v := u ≠ v ∧ (F.Adj u.1 v.1 ∨ (u.1 ∈ S ∧ v.1 ∈ S))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun h ↦ Or.inl h.symm)
    (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- If a walk in `cliqueSepGraph F S K` visits at most one vertex of `S`, every edge of the walk
is already an edge of `F`, so it lifts to an `F`-walk with the exact same vertices. -/
private lemma exists_walk_of_at_most_one_S {F : SimpleGraph W} {S K : Set W}
    {u v : (Kᶜ : Set W)} (p : (cliqueSepGraph F S K).Walk u v)
    (h1 : ∀ z₁ ∈ p.support, ∀ z₂ ∈ p.support, z₁.1 ∈ S → z₂.1 ∈ S → z₁ = z₂) :
    ∃ q : F.Walk u.1 v.1, ∀ w ∈ q.support, ∃ z ∈ p.support, z.1 = w := by
  induction p with
  | nil =>
    exact ⟨Walk.nil, fun w hw ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact ⟨_, List.mem_cons_self, hw.symm⟩⟩
  | @cons a b c hab p' ih =>
    have hab_F : F.Adj a.1 b.1 := by
      rcases hab.2 with hF | ⟨haS, hbS⟩
      · exact hF
      · exfalso
        exact hab.1 (h1 a List.mem_cons_self b (List.mem_cons_of_mem _ p'.start_mem_support)
          haS hbS)
    have h1' : ∀ z₁ ∈ p'.support, ∀ z₂ ∈ p'.support, z₁.1 ∈ S → z₂.1 ∈ S → z₁ = z₂ :=
      fun z₁ hz₁ z₂ hz₂ ↦ h1 z₁ (List.mem_cons_of_mem _ hz₁) z₂ (List.mem_cons_of_mem _ hz₂)
    obtain ⟨q', hq'⟩ := ih h1'
    refine ⟨Walk.cons hab_F q', fun w hw ↦ ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := hq' w hw'
      exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩

/-- If a walk in `cliqueSepGraph F S K` visits at least one vertex of `S`, extract a prefix
`F`-walk from its start to the first vertex of `S` along the walk. -/
private lemma exists_prefix_hit_S {F : SimpleGraph W} {S K : Set W}
    {u v : (Kᶜ : Set W)} (p : (cliqueSepGraph F S K).Walk u v)
    (h : ∃ z ∈ p.support, z.1 ∈ S) :
    ∃ (s : (Kᶜ : Set W)) (q : F.Walk u.1 s.1),
      s.1 ∈ S ∧ s ∈ p.support ∧ ∀ w ∈ q.support, ∃ z ∈ p.support, z.1 = w := by
  classical
  induction p with
  | nil =>
    obtain ⟨z, hz, hzS⟩ := h
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨z, Walk.nil, hzS, List.mem_cons_self, fun w hw ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hw
      exact ⟨z, List.mem_cons_self, hw.symm⟩⟩
  | @cons a b c hab p' ih =>
    by_cases haS : a.1 ∈ S
    · exact ⟨a, Walk.nil, haS, List.mem_cons_self, fun w hw ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hw
        exact ⟨a, List.mem_cons_self, hw.symm⟩⟩
    · have hab_F : F.Adj a.1 b.1 := by
        rcases hab.2 with hF | ⟨h1, _⟩
        · exact hF
        · exact (haS h1).elim
      have h' : ∃ z ∈ p'.support, z.1 ∈ S := by
        obtain ⟨z, hz, hzS⟩ := h
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact (haS hzS).elim
        · exact ⟨z, hz', hzS⟩
      obtain ⟨s, q', hsS, hsp', hq'⟩ := ih h'
      refine ⟨s, Walk.cons hab_F q', hsS, List.mem_cons_of_mem _ hsp', fun w hw ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := hq' w hw'
        exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩

/-- Lift any walk in `cliqueSepGraph F S K` to an `F`-walk whose vertices lie either on the
original walk or inside `K`. -/
private lemma exists_walk_through_K {F : SimpleGraph W} {S K : Set W}
    (hK_conn : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ p : F.Walk u v, ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∈ K)
    {u v : (Kᶜ : Set W)} (p : (cliqueSepGraph F S K).Walk u v) :
    ∃ q : F.Walk u.1 v.1, ∀ w ∈ q.support, (∃ z ∈ p.support, z.1 = w) ∨ w ∈ K := by
  classical
  by_cases hhit : ∃ z ∈ p.support, z.1 ∈ S
  · obtain ⟨s₁, q_pre, hs₁S, hs₁p, hq_pre⟩ := exists_prefix_hit_S p hhit
    have hhit_rev : ∃ z ∈ p.reverse.support, z.1 ∈ S := by
      obtain ⟨z, hz, hzS⟩ := hhit
      exact ⟨z, by rw [Walk.support_reverse, List.mem_reverse]; exact hz, hzS⟩
    obtain ⟨s₂, q_suf_rev, hs₂S, hs₂p_rev, hq_suf_rev⟩ := exists_prefix_hit_S p.reverse hhit_rev
    have hs₂p : s₂ ∈ p.support := by
      rwa [Walk.support_reverse, List.mem_reverse] at hs₂p_rev
    have hq_suf : ∀ w ∈ q_suf_rev.reverse.support, ∃ z ∈ p.support, z.1 = w := by
      intro w hw
      rw [Walk.support_reverse, List.mem_reverse] at hw
      obtain ⟨z, hz, hzw⟩ := hq_suf_rev w hw
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact ⟨z, hz, hzw⟩
    have hmem_app : ∀ {a b c : W} {p₁ : F.Walk a b} {p₂ : F.Walk b c} {w : W},
        w ∈ (p₁.append p₂).support → w ∈ p₁.support ∨ w ∈ p₂.support := by
      intro a b c p₁ p₂ w hw
      rw [Walk.support_append, List.mem_append] at hw
      exact hw.imp_right List.mem_of_mem_tail
    by_cases heq : s₁ = s₂
    · subst heq
      refine ⟨q_pre.append q_suf_rev.reverse, fun w hw ↦ ?_⟩
      rcases hmem_app hw with h1 | h2
      · exact Or.inl (hq_pre w h1)
      · exact Or.inl (hq_suf w h2)
    · have hne : s₁.1 ≠ s₂.1 := fun h ↦ heq (Subtype.ext h)
      obtain ⟨q_mid, hq_mid⟩ := hK_conn s₁.1 hs₁S s₂.1 hs₂S hne
      refine ⟨(q_pre.append q_mid).append q_suf_rev.reverse, fun w hw ↦ ?_⟩
      rcases hmem_app hw with h12 | h3
      · rcases hmem_app h12 with h1 | h2
        · exact Or.inl (hq_pre w h1)
        · by_cases hw1 : w = s₁.1
          · exact Or.inl ⟨s₁, hs₁p, hw1.symm⟩
          · by_cases hw2 : w = s₂.1
            · exact Or.inl ⟨s₂, hs₂p, hw2.symm⟩
            · exact Or.inr (hq_mid w h2 hw1 hw2)
      · exact Or.inl (hq_suf w h3)
  · push Not at hhit
    obtain ⟨q, hq⟩ := exists_walk_of_at_most_one_S p (fun z₁ hz₁ _ _ hS _ ↦ (hhit z₁ hz₁ hS).elim)
    exact ⟨q, fun w hw ↦ Or.inl (hq w hw)⟩

/-- **Case 1 (Cross Lifting)**: If `cliqueSepGraph F S K` has a cross on `C` and `S.encard ≤ 3`
with `K` connecting every pair of distinct vertices in `S`, then `F` has a cross on `C`. -/
theorem hasCross_lift_of_clique_sep {F : SimpleGraph W} {m : ℕ} {C : Fin m → W}
    {S K : Set W} (hCK : Disjoint (Set.range C) K) (hS_card : S.encard ≤ 3)
    (hK_conn : ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
      ∃ p : F.Walk u v, ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∈ K)
    (hcr : HasCross (cliqueSepGraph F S K)
      (fun i ↦ ⟨C i, Set.disjoint_left.mp hCK ⟨i, rfl⟩⟩)) :
    HasCross F C := by
  classical
  obtain ⟨a, b, c, d, hord, p₁, p₂, hdisj⟩ := hcr
  have hat_most_one :
      (∀ z₁ ∈ p₁.support, ∀ z₂ ∈ p₁.support, z₁.1 ∈ S → z₂.1 ∈ S → z₁ = z₂) ∨
      (∀ z₁ ∈ p₂.support, ∀ z₂ ∈ p₂.support, z₁.1 ∈ S → z₂.1 ∈ S → z₁ = z₂) := by
    by_contra h
    push Not at h
    obtain ⟨⟨x₁, hx₁p, y₁, hy₁p, hx₁S, hy₁S, hne₁⟩,
      ⟨x₂, hx₂p, y₂, hy₂p, hx₂S, hy₂S, hne₂⟩⟩ := h
    have hsub : ({x₁.1, y₁.1, x₂.1, y₂.1} : Set W) ⊆ S := by
      intro w hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> assumption
    have hne_12 : x₁.1 ≠ y₁.1 := fun heq ↦ hne₁ (Subtype.ext heq)
    have hne_34 : x₂.1 ≠ y₂.1 := fun heq ↦ hne₂ (Subtype.ext heq)
    have hne_13 : x₁.1 ≠ x₂.1 := fun heq ↦ hdisj hx₁p (Subtype.ext heq ▸ hx₂p)
    have hne_14 : x₁.1 ≠ y₂.1 := fun heq ↦ hdisj hx₁p (Subtype.ext heq ▸ hy₂p)
    have hne_23 : y₁.1 ≠ x₂.1 := fun heq ↦ hdisj hy₁p (Subtype.ext heq ▸ hx₂p)
    have hne_24 : y₁.1 ≠ y₂.1 := fun heq ↦ hdisj hy₁p (Subtype.ext heq ▸ hy₂p)
    have hcard4 : ({x₁.1, y₁.1, x₂.1, y₂.1} : Set W).encard = 4 := by
      rw [Set.encard_insert_of_notMem (by simp [hne_12, hne_13, hne_14]),
        Set.encard_insert_of_notMem (by simp [hne_23, hne_24]),
        Set.encard_insert_of_notMem (by simp [hne_34]),
        Set.encard_singleton]
      norm_num
    have hle : (4 : ENat) ≤ 3 := by
      calc (4 : ENat) = ({x₁.1, y₁.1, x₂.1, y₂.1} : Set W).encard := hcard4.symm
        _ ≤ S.encard := Set.encard_le_encard hsub
        _ ≤ 3 := hS_card
    exact absurd hle (by decide)
  rcases hat_most_one with h1 | h2
  · obtain ⟨q₁, hq₁⟩ := exists_walk_of_at_most_one_S p₁ h1
    obtain ⟨q₂, hq₂⟩ := exists_walk_through_K hK_conn p₂
    refine ⟨a, b, c, d, hord, q₁, q₂, fun w hw₁ hw₂ ↦ ?_⟩
    obtain ⟨z₁, hz₁p, rfl⟩ := hq₁ w hw₁
    rcases hq₂ z₁.1 hw₂ with ⟨z₂, hz₂p, hz₂eq⟩ | hz₁K
    · exact hdisj hz₁p (Subtype.ext hz₂eq.symm ▸ hz₂p)
    · exact z₁.2 hz₁K
  · obtain ⟨q₁, hq₁⟩ := exists_walk_through_K hK_conn p₁
    obtain ⟨q₂, hq₂⟩ := exists_walk_of_at_most_one_S p₂ h2
    refine ⟨a, b, c, d, hord, q₁, q₂, fun w hw₁ hw₂ ↦ ?_⟩
    obtain ⟨z₂, hz₂p, rfl⟩ := hq₂ w hw₂
    rcases hq₁ z₂.1 hw₁ with ⟨z₁, hz₁p, hz₁eq⟩ | hz₂K
    · exact hdisj hz₁p (Subtype.ext hz₁eq ▸ hz₂p)
    · exact z₂.2 hz₂K

/-! ### 2. Symmetric Cut-Side Assembly Helper (`|S| = 3`) -/

/-- Shared symmetric helper for the `|S| = 3` branch of Case 1: given one side `M_keep` of
`exists_cutCycle` containing the outer face `fc`, assemble a `FlatDecomp F C` by retaining
flaps on `V_keep` and merging `K`, `V_drop \ V_keep`, and all dropped flaps into one flap inside
the new 3-cycle face `fc_tri`. -/
private theorem flatDecomp_of_cutSide {F : SimpleGraph W} {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} {S K : Set W}
    (hSK_disj : Disjoint S K) (hCK : Disjoint (Set.range C) K)
    (hK_adj : ∀ v ∈ K, ∀ w, F.Adj v w → w ∈ K ∨ w ∈ S)
    (fd' : FlatDecomp (cliqueSepGraph F S K)
      (fun i ↦ ⟨C i, Set.disjoint_left.mp hCK ⟨i, rfl⟩⟩))
    (hSU_eq : ∀ u : (Kᶜ : Set W), u.1 ∈ S → u ∈ fd'.U)
    {T : Fin 3 → fd'.U} (hT_range : Set.range T = {u : fd'.U | u.1.1 ∈ S})
    {V_keep V_drop : Set fd'.U}
    (hunion : V_keep ∪ V_drop = Set.univ)
    (hinter : V_keep ∩ V_drop = Set.range T)
    (hT_keep : ∀ i : Fin 3, T i ∈ V_keep)
    (M_keep : Q4CMap V_keep)
    (fc_tri : M_keep.FaceCycle (fun i : Fin 3 ↦ ⟨T i, hT_keep i⟩))
    (toKeep : Fin fd'.M.n → Option (Fin M_keep.n))
    (hkeep_inj : ∀ d₁ d₂ dk, toKeep d₁ = some dk → toKeep d₂ = some dk → d₁ = d₂)
    (hkeep_step : ∀ d dk, toKeep d = some dk →
      (M_keep.vtx dk).1 = fd'.M.vtx d ∧
      ¬ M_keep.facePerm.SameCycle (fc_tri.dart 0) dk ∧
      toKeep (fd'.M.facePerm d) = some (M_keep.facePerm dk))
    (hdrop_vtx : ∀ d, toKeep d = none → fd'.M.vtx d ∈ V_drop)
    (hkeep_edge : ∀ u v : V_keep,
      fd'.M.toSimpleGraph.Adj u.1 v.1 → M_keep.toSimpleGraph.Adj u v)
    (hdrop_edge : ∀ u v : fd'.U,
      fd'.M.toSimpleGraph.Adj u v → u ∈ V_drop \ V_keep → v ∈ V_drop)
    (hout_keep : ∃ dk, toKeep (fd'.fc.dart ⟨0, by omega⟩) = some dk) :
    Nonempty (FlatDecomp F C) := by
  classical
  -- Iterated facePerm transport under `toKeep`.
  have hkeep_pow : ∀ (t : ℕ) (d : Fin fd'.M.n) (dk : Fin M_keep.n),
      toKeep d = some dk →
      toKeep ((fd'.M.facePerm ^ t) d) = some ((M_keep.facePerm ^ t) dk) := by
    intro t
    induction t with
    | zero => intro d dk h; simpa using h
    | succ t ih =>
      intro d dk h
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      exact (hkeep_step _ _ (ih d dk h)).2.2
  have hkeep_sameCycle : ∀ {d₁ d₂ : Fin fd'.M.n} {dk₁ : Fin M_keep.n},
      toKeep d₁ = some dk₁ → fd'.M.facePerm.SameCycle d₁ d₂ →
      ∃ dk₂, toKeep d₂ = some dk₂ ∧ M_keep.facePerm.SameCycle dk₁ dk₂ := by
    intro d₁ d₂ dk₁ h1 hsc
    obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
    refine ⟨(M_keep.facePerm ^ t) dk₁, ?_, ⟨(t : ℤ), by rw [zpow_natCast]⟩⟩
    rw [← ht]
    exact hkeep_pow t d₁ dk₁ h1
  have hkeep_sameCycle_iff : ∀ {d₁ d₂ : Fin fd'.M.n} {dk₁ dk₂ : Fin M_keep.n},
      toKeep d₁ = some dk₁ → toKeep d₂ = some dk₂ →
      (M_keep.facePerm.SameCycle dk₁ dk₂ ↔ fd'.M.facePerm.SameCycle d₁ d₂) := by
    intro d₁ d₂ dk₁ dk₂ h1 h2
    constructor
    · intro hsc
      obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
      have hpow := hkeep_pow t d₁ dk₁ h1
      rw [ht] at hpow
      have heq : (fd'.M.facePerm ^ t) d₁ = d₂ := hkeep_inj _ _ dk₂ hpow h2
      exact ⟨(t : ℤ), by rw [zpow_natCast]; exact heq⟩
    · intro hsc
      obtain ⟨dk₂', h2', hsc'⟩ := hkeep_sameCycle h1 hsc
      have : dk₂' = dk₂ := Option.some.inj (h2'.symm.trans h2)
      rwa [← this]
  have hdrop_sameCycle : ∀ {d₁ d₂ : Fin fd'.M.n},
      toKeep d₁ = none → fd'.M.facePerm.SameCycle d₁ d₂ → toKeep d₂ = none := by
    intro d₁ d₂ h1 hsc
    cases h2 : toKeep d₂ with
    | none => rfl
    | some dk₂ =>
      obtain ⟨dk₁, h1', _⟩ := hkeep_sameCycle h2 hsc.symm
      rw [h1] at h1'
      exact absurd h1' (by simp)
  -- Transport the outer face cycle `fd'.fc` into `M_keep`.
  obtain ⟨dk₀, hdk₀⟩ := hout_keep
  have hfc_keep : ∀ i : Fin m,
      ∃ dk : Fin M_keep.n, toKeep (fd'.fc.dart i) = some dk ∧
        M_keep.facePerm.SameCycle dk₀ dk := by
    intro i
    have hsc : fd'.M.facePerm.SameCycle (fd'.fc.dart ⟨0, by omega⟩) (fd'.fc.dart i) := by
      have hpow : ∀ t : ℕ, (fd'.M.facePerm ^ t) (fd'.fc.dart ⟨0, by omega⟩) =
          fd'.fc.dart ((finRotate m ^ t) ⟨0, by omega⟩) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', Perm.mul_apply, ih, fd'.fc.hstep, pow_succ', Perm.mul_apply]
      refine ⟨(i.1 : ℤ), ?_⟩
      rw [zpow_natCast, hpow i.1]
      congr 1
      apply Fin.ext
      rw [finRotate_pow_val]
      simp [Nat.mod_eq_of_lt i.2]
    exact hkeep_sameCycle hdk₀ hsc
  let fc_dart : Fin m → Fin M_keep.n := fun i ↦ Classical.choose (hfc_keep i)
  have hfc_dart_eq : ∀ i, toKeep (fd'.fc.dart i) = some (fc_dart i) :=
    fun i ↦ (Classical.choose_spec (hfc_keep i)).1
  have hfc_step : ∀ i, M_keep.facePerm (fc_dart i) = fc_dart (finRotate m i) := by
    intro i
    have h1 := (hkeep_step _ _ (hfc_dart_eq i)).2.2
    rw [fd'.fc.hstep, hfc_dart_eq (finRotate m i)] at h1
    exact (Option.some.inj h1).symm
  have hfc_vtx : ∀ i, (M_keep.vtx (fc_dart i)).1 = ⟨⟨C i, Set.disjoint_left.mp hCK ⟨i, rfl⟩⟩,
      fd'.hCU i⟩ := by
    intro i
    rw [(hkeep_step _ _ (hfc_dart_eq i)).1, fd'.fc.hvtx i]
  have hC_keep : ∀ i : Fin m, (⟨⟨C i, Set.disjoint_left.mp hCK ⟨i, rfl⟩⟩, fd'.hCU i⟩ : fd'.U) ∈
      V_keep := by
    intro i
    rw [← hfc_vtx i]
    exact (M_keep.vtx (fc_dart i)).2
  -- Define `U_new` as the image of `V_keep` in `W`, with bijection `eV : V_keep ≃ U_new`.
  let U_new : Set W := {w | ∃ u : V_keep, u.1.1.1 = w}
  have heV_inj : Function.Injective (fun u : V_keep ↦ u.1.1.1) :=
    fun u v h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
  let eV : V_keep ≃ U_new :=
    Equiv.ofBijective (fun u ↦ ⟨u.1.1.1, ⟨u, rfl⟩⟩)
      ⟨fun u v h ↦ heV_inj (congrArg (fun z : U_new ↦ z.1) h),
       fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
  let M_new : Q4CMap U_new := M_keep.relabel eV
  have hCU_new : ∀ i : Fin m, C i ∈ U_new := fun i ↦
    ⟨⟨⟨⟨C i, Set.disjoint_left.mp hCK ⟨i, rfl⟩⟩, fd'.hCU i⟩, hC_keep i⟩, rfl⟩
  let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
    { dart := fc_dart
      hstep := hfc_step
      hvtx := fun i ↦ Subtype.ext (by
        change (M_keep.vtx (fc_dart i)).1.1.1 = C i
        rw [hfc_vtx i])
      hinj := fun i j h ↦ fd'.fc.hinj (hkeep_inj _ _ (fc_dart j)
        (by rw [hfc_dart_eq i, h]) (hfc_dart_eq j)) }
  -- Index kept flaps by `I_keep`, plus one extra flap `K_big` in `fc_tri`.
  let I_keep := {j : Fin fd'.r // (toKeep (fd'.fdart j)).isSome}
  let eI : I_keep ≃ Fin (Fintype.card I_keep) := Fintype.equivFin I_keep
  let r_new := Fintype.card I_keep + 1
  have hkeep_flap_dart : ∀ k : Fin (Fintype.card I_keep),
      ∃ dk : Fin M_keep.n, toKeep (fd'.fdart (eI.symm k).1) = some dk :=
    fun k ↦ Option.isSome_iff_exists.mp (eI.symm k).2
  let dk_flap : Fin (Fintype.card I_keep) → Fin M_keep.n :=
    fun k ↦ Classical.choose (hkeep_flap_dart k)
  have hdk_flap : ∀ k, toKeep (fd'.fdart (eI.symm k).1) = some (dk_flap k) :=
    fun k ↦ Classical.choose_spec (hkeep_flap_dart k)
  have hkeep_Ω_sub : ∀ (k : Fin (Fintype.card I_keep)) (u : fd'.U),
      u ∈ fd'.Ω (eI.symm k).1 → u ∈ V_keep := by
    intro k u hu
    obtain ⟨d, hsc, hdv⟩ := fd'.hΩ_sub (eI.symm k).1 hu
    obtain ⟨dk, hdk, _⟩ := hkeep_sameCycle (hdk_flap k) hsc
    rw [← hdv, ← (hkeep_step d dk hdk).1]
    exact (M_keep.vtx dk).2
  have hdrop_Ω_sub : ∀ (j : Fin fd'.r) (u : fd'.U),
      toKeep (fd'.fdart j) = none → u ∈ fd'.Ω j → u ∈ V_drop := by
    intro j u hnone hu
    obtain ⟨d, hsc, hdv⟩ := fd'.hΩ_sub j hu
    rw [← hdv]
    exact hdrop_vtx d (hdrop_sameCycle hnone hsc)
  let K_big : Set W :=
    K ∪ {w | ∃ u : fd'.U, u ∈ V_drop \ V_keep ∧ u.1.1 = w} ∪
      {w | ∃ j : Fin fd'.r, toKeep (fd'.fdart j) = none ∧ ∃ z ∈ fd'.flap j, z.1 = w}
  let Ω_big : Set U_new := {u | u.1 ∈ S}
  have hΩ_big_card : Ω_big.encard ≤ 3 := by
    have hsub : Ω_big ⊆ Set.range (fun i : Fin 3 ↦ eV ⟨T i, hT_keep i⟩) := by
      intro u hu
      have huS : (eV.symm u).1 ∈ {v : fd'.U | v.1.1 ∈ S} := by
        change (eV.symm u).1.1.1 ∈ S
        have heq : (eV (eV.symm u)).1 = u.1 := congrArg Subtype.val (eV.apply_symm_apply u)
        change (eV.symm u).1.1.1 = u.1 at heq
        rwa [heq]
      rw [← hT_range] at huS
      obtain ⟨i, hi⟩ := huS
      refine ⟨i, eV.symm.injective ?_⟩
      rw [eV.symm_apply_apply]
      exact Subtype.ext hi
    calc Ω_big.encard ≤ (Set.range (fun i : Fin 3 ↦ eV ⟨T i, hT_keep i⟩)).encard :=
          Set.encard_le_encard hsub
      _ ≤ (Set.univ : Set (Fin 3)).encard := by
          rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = 3 := by simp
  have hΩ_big_sub : Ω_big ⊆ M_new.faceVerts (fc_tri.dart 0) := by
    intro u hu
    have huS : (eV.symm u).1 ∈ {v : fd'.U | v.1.1 ∈ S} := by
      have heq : (eV (eV.symm u)).1 = u.1 := congrArg Subtype.val (eV.apply_symm_apply u)
      change (eV.symm u).1.1.1 = u.1 at heq
      change (eV.symm u).1.1.1 ∈ S
      rwa [heq]
    rw [← hT_range] at huS
    obtain ⟨i, hi⟩ := huS
    have hsc : M_keep.facePerm.SameCycle (fc_tri.dart 0) (fc_tri.dart i) := by
      have hpow : ∀ t : ℕ, (M_keep.facePerm ^ t) (fc_tri.dart 0) =
          fc_tri.dart ((finRotate 3 ^ t) 0) := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', Perm.mul_apply, ih, fc_tri.hstep, pow_succ', Perm.mul_apply]
      refine ⟨(i.1 : ℤ), ?_⟩
      rw [zpow_natCast, hpow i.1]
      congr 1
      apply Fin.ext
      rw [finRotate_pow_val]
      simp [Nat.mod_eq_of_lt i.2]
    refine ⟨fc_tri.dart i, hsc, ?_⟩
    change eV (M_keep.vtx (fc_tri.dart i)) = u
    rw [fc_tri.hvtx i]
    apply eV.symm.injective
    rw [eV.symm_apply_apply]
    exact Subtype.ext hi
  let flap_new : Fin r_new → Set W :=
    Fin.lastCases K_big (fun k ↦ {w | ∃ z ∈ fd'.flap (eI.symm k).1, z.1 = w})
  let fdart_new : Fin r_new → Fin M_keep.n :=
    Fin.lastCases (fc_tri.dart 0) dk_flap
  let Ω_new : Fin r_new → Set U_new :=
    Fin.lastCases Ω_big
      (fun k ↦ {u | (eV.symm u).1 ∈ fd'.Ω (eI.symm k).1})
  refine ⟨{
    U := U_new
    hCU := hCU_new
    M := M_new
    fc := fc_new
    hle := fun u v huv ↦ by
      have hu_eq : (eV.symm u).1.1.1 = u.1 := congrArg Subtype.val (eV.apply_symm_apply u)
      have hv_eq : (eV.symm v).1.1.1 = v.1 := congrArg Subtype.val (eV.apply_symm_apply v)
      have hne : (eV.symm u).1.1 ≠ (eV.symm v).1.1 := fun h ↦
        F.ne_of_adj huv (by rw [← hu_eq, ← hv_eq, h])
      have hadj_cs : (cliqueSepGraph F S K).Adj (eV.symm u).1.1 (eV.symm v).1.1 :=
        ⟨hne, Or.inl (by rw [hu_eq, hv_eq]; exact huv)⟩
      have hadj_keep := hkeep_edge (eV.symm u) (eV.symm v) (fd'.hle _ _ hadj_cs)
      obtain ⟨hneq, d, h1, h2⟩ := hadj_keep
      refine ⟨fun h ↦ hneq (congrArg eV.symm h), d, ?_, ?_⟩
      · change eV (M_keep.vtx d) = u; rw [h1, eV.apply_symm_apply]
      · change eV (M_keep.vtx (M_keep.α d)) = v; rw [h2, eV.apply_symm_apply]
    r := r_new
    flap := flap_new
    fdart := fdart_new
    Ω := Ω_new
    hflap_sub := fun j ↦ by
      refine Fin.lastCases ?_ ?_ j
      · intro w hw ⟨u, hu⟩
        simp only [flap_new, Fin.lastCases_last] at hw
        rcases hw with (hwK | ⟨v, hv, hvw⟩) | ⟨j', _, z, hz, hzw⟩
        · exact u.1.1.2 (hu ▸ hwK)
        · have huv : v = u.1 := Subtype.ext (Subtype.ext (hvw.trans hu.symm))
          exact hv.2 (huv ▸ u.2)
        · have hzu : z = u.1.1 := Subtype.ext (hzw.trans hu.symm)
          exact fd'.hflap_sub j' hz (hzu ▸ u.1.2)
      · intro k w hw ⟨u, hu⟩
        simp only [flap_new, Fin.lastCases_castSucc] at hw
        obtain ⟨z, hz, hzw⟩ := hw
        have hzu : z = u.1.1 := Subtype.ext (hzw.trans hu.symm)
        exact fd'.hflap_sub (eI.symm k).1 hz (hzu ▸ u.1.2)
    hflap_disj := fun j₁ j₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro w hw₁ hw₂
      refine Fin.lastCases (motive := fun j₁ ↦ j₁ ≠ j₂ → w ∈ flap_new j₁ → False) ?_ ?_ j₁ hne hw₁
      · intro hne hw₁
        refine Fin.lastCases (motive := fun j₂ ↦ Fin.last _ ≠ j₂ → w ∈ flap_new j₂ → False)
          ?_ ?_ j₂ hne hw₂
        · intro h _; exact h rfl
        · intro k _ hw₂
          simp only [flap_new, Fin.lastCases_last, Fin.lastCases_castSucc] at hw₁ hw₂
          obtain ⟨z₂, hz₂, rfl⟩ := hw₂
          rcases hw₁ with (hwK | ⟨v, _, hv⟩) | ⟨j', hnone, z₁, hz₁, hz₁eq⟩
          · exact z₂.2 hwK
          · exact fd'.hflap_sub (eI.symm k).1 hz₂ (Subtype.ext hv ▸ v.2)
          · have hjne : j' ≠ (eI.symm k).1 := by
              intro heq; rw [heq, hdk_flap k] at hnone; exact absurd hnone (by simp)
            exact Set.disjoint_left.mp (fd'.hflap_disj hjne) hz₁ (Subtype.ext hz₁eq.symm ▸ hz₂)
      · intro k₁ hne hw₁
        refine Fin.lastCases (motive := fun j₂ ↦ Fin.castSucc k₁ ≠ j₂ → w ∈ flap_new j₂ → False)
          ?_ ?_ j₂ hne hw₂
        · intro _ hw₂
          simp only [flap_new, Fin.lastCases_last, Fin.lastCases_castSucc] at hw₁ hw₂
          obtain ⟨z₁, hz₁, rfl⟩ := hw₁
          rcases hw₂ with (hwK | ⟨v, _, hv⟩) | ⟨j', hnone, z₂, hz₂, hz₂eq⟩
          · exact z₁.2 hwK
          · exact fd'.hflap_sub (eI.symm k₁).1 hz₁ (Subtype.ext hv ▸ v.2)
          · have hjne : j' ≠ (eI.symm k₁).1 := by
              intro heq; rw [heq, hdk_flap k₁] at hnone; exact absurd hnone (by simp)
            exact Set.disjoint_left.mp (fd'.hflap_disj hjne) hz₂ (Subtype.ext hz₂eq.symm ▸ hz₁)
        · intro k₂ hne hw₂
          simp only [flap_new, Fin.lastCases_castSucc] at hw₁ hw₂
          obtain ⟨z₁, hz₁, rfl⟩ := hw₁
          obtain ⟨z₂, hz₂, hz₂eq⟩ := hw₂
          have hk_ne : (eI.symm k₁).1 ≠ (eI.symm k₂).1 := fun heq ↦
            hne (congrArg Fin.castSucc (eI.symm.injective (Subtype.ext heq)))
          exact Set.disjoint_left.mp (fd'.hflap_disj hk_ne) hz₁ (Subtype.ext hz₂eq ▸ hz₂)
    hcov := fun w ↦ by
      by_cases hwK : w ∈ K
      · right; refine ⟨Fin.last _, ?_⟩
        simp only [flap_new, Fin.lastCases_last]; exact Or.inl (Or.inl hwK)
      · rcases fd'.hcov ⟨w, hwK⟩ with hu | ⟨j, hj⟩
        · by_cases hvk : (⟨⟨w, hwK⟩, hu⟩ : fd'.U) ∈ V_keep
          · left; exact ⟨⟨⟨⟨w, hwK⟩, hu⟩, hvk⟩, rfl⟩
          · have hvd : (⟨⟨w, hwK⟩, hu⟩ : fd'.U) ∈ V_drop := by
              have hmem : (⟨⟨w, hwK⟩, hu⟩ : fd'.U) ∈ V_keep ∪ V_drop := by
                rw [hunion]; exact Set.mem_univ _
              exact hmem.resolve_left hvk
            right; refine ⟨Fin.last _, ?_⟩
            simp only [flap_new, Fin.lastCases_last]
            exact Or.inl (Or.inr ⟨⟨⟨w, hwK⟩, hu⟩, ⟨hvd, hvk⟩, rfl⟩)
        · cases hkj : toKeep (fd'.fdart j) with
          | none =>
            right; refine ⟨Fin.last _, ?_⟩
            simp only [flap_new, Fin.lastCases_last]
            exact Or.inr ⟨j, hkj, ⟨w, hwK⟩, hj, rfl⟩
          | some dk =>
            have his : (toKeep (fd'.fdart j)).isSome := by rw [hkj]; rfl
            right; refine ⟨Fin.castSucc (eI ⟨j, his⟩), ?_⟩
            simp only [flap_new, Fin.lastCases_castSucc]
            refine ⟨⟨w, hwK⟩, ?_, rfl⟩
            simpa using hj
    hfdart_not_out := fun j _ ↦ by
      refine Fin.lastCases ?_ ?_ j
      · simp only [fdart_new, Fin.lastCases_last]
        intro hsc
        exact (hkeep_step _ _ (hfc_dart_eq ⟨0, by omega⟩)).2.1 hsc.symm
      · intro k
        simp only [fdart_new, Fin.lastCases_castSucc]
        intro hsc
        have hsc' := (hkeep_sameCycle_iff (hfc_dart_eq ⟨0, by omega⟩) (hdk_flap k)).mp hsc
        exact fd'.hfdart_not_out (eI.symm k).1 (by omega) hsc'
    hfdart_disj := fun j₁ j₂ hne ↦ by
      refine Fin.lastCases (motive := fun j₁ ↦ j₁ ≠ j₂ →
        ¬ M_new.facePerm.SameCycle (fdart_new j₁) (fdart_new j₂)) ?_ ?_ j₁ hne
      · intro hne
        refine Fin.lastCases (motive := fun j₂ ↦ Fin.last _ ≠ j₂ →
          ¬ M_new.facePerm.SameCycle (fdart_new (Fin.last _)) (fdart_new j₂)) ?_ ?_ j₂ hne
        · intro h; exact (h rfl).elim
        · intro k _
          simp only [fdart_new, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact (hkeep_step _ _ (hdk_flap k)).2.1
      · intro k₁ hne
        refine Fin.lastCases (motive := fun j₂ ↦ Fin.castSucc k₁ ≠ j₂ →
          ¬ M_new.facePerm.SameCycle (fdart_new (Fin.castSucc k₁)) (fdart_new j₂)) ?_ ?_ j₂ hne
        · intro _
          simp only [fdart_new, Fin.lastCases_castSucc, Fin.lastCases_last]
          intro hsc
          exact (hkeep_step _ _ (hdk_flap k₁)).2.1 hsc.symm
        · intro k₂ hne
          simp only [fdart_new, Fin.lastCases_castSucc]
          intro hsc
          have hsc' := (hkeep_sameCycle_iff (hdk_flap k₁) (hdk_flap k₂)).mp hsc
          have hk_ne : (eI.symm k₁).1 ≠ (eI.symm k₂).1 := fun heq ↦
            hne (congrArg Fin.castSucc (eI.symm.injective (Subtype.ext heq)))
          exact fd'.hfdart_disj hk_ne hsc'
    hΩ_card := fun j ↦ by
      refine Fin.lastCases ?_ ?_ j
      · simp only [Ω_new, Fin.lastCases_last]; exact hΩ_big_card
      · intro k
        simp only [Ω_new, Fin.lastCases_castSucc]
        have hle : ({u : U_new | (eV.symm u).1 ∈ fd'.Ω (eI.symm k).1}).encard ≤
            (fd'.Ω (eI.symm k).1).encard := by
          have hinj : Function.Injective (fun u : U_new ↦ (eV.symm u).1) :=
            fun u v h ↦ eV.symm.injective (Subtype.ext h)
          rw [← hinj.encard_image]
          apply Set.encard_le_encard
          rintro _ ⟨u, hu, rfl⟩; exact hu
        exact hle.trans (fd'.hΩ_card (eI.symm k).1)
    hΩ_sub := fun j ↦ by
      refine Fin.lastCases ?_ ?_ j
      · simp only [Ω_new, fdart_new, Fin.lastCases_last]
        exact hΩ_big_sub
      · intro k u hu
        simp only [Ω_new, fdart_new, Fin.lastCases_castSucc] at hu ⊢
        obtain ⟨d, hsc, hdv⟩ := fd'.hΩ_sub (eI.symm k).1 hu
        obtain ⟨dk, hdk, hsc_k⟩ := hkeep_sameCycle (hdk_flap k) hsc
        refine ⟨dk, hsc_k, ?_⟩
        change eV (M_keep.vtx dk) = u
        apply eV.symm.injective
        rw [eV.symm_apply_apply]
        exact Subtype.ext ((hkeep_step d dk hdk).1.trans hdv)
    hflap_adj := fun j v w hv hvw ↦ by
      refine Fin.lastCases (motive := fun j ↦ v ∈ flap_new j →
        w ∈ flap_new j ∨ ∃ u ∈ Ω_new j, w = u.1) ?_ ?_ j hv
      · intro hv
        simp only [flap_new, Ω_new, Fin.lastCases_last] at hv ⊢
        rcases hv with (hvK | ⟨u, hu_diff, rfl⟩) | ⟨j', hnone, z, hz, rfl⟩
        · -- Subcase `v ∈ K`
          rcases hK_adj v hvK w hvw with hwK | hwS
          · exact Or.inl (Or.inl (Or.inl hwK))
          · have hwK' : w ∉ K := Set.disjoint_left.mp hSK_disj hwS
            have hwU : (⟨w, hwK'⟩ : (Kᶜ : Set W)) ∈ fd'.U := hSU_eq ⟨w, hwK'⟩ hwS
            have hw_in_range : (⟨⟨w, hwK'⟩, hwU⟩ : fd'.U) ∈ Set.range T := by
              rw [hT_range]; exact hwS
            have hw_keep : (⟨⟨w, hwK'⟩, hwU⟩ : fd'.U) ∈ V_keep := by
              obtain ⟨i, hi⟩ := hw_in_range
              rw [← hi]; exact hT_keep i
            exact Or.inr ⟨eV ⟨⟨⟨w, hwK'⟩, hwU⟩, hw_keep⟩, hwS, rfl⟩
        · -- Subcase `v = u.1.1` with `u ∈ V_drop \ V_keep`
          by_cases hwK : w ∈ K
          · exact Or.inl (Or.inl (Or.inl hwK))
          · have hne : u.1 ≠ ⟨w, hwK⟩ := fun h ↦ F.ne_of_adj hvw (congrArg Subtype.val h)
            have hadj_cs : (cliqueSepGraph F S K).Adj u.1 ⟨w, hwK⟩ := ⟨hne, Or.inl hvw⟩
            rcases fd'.hcov ⟨w, hwK⟩ with hwU | ⟨j', hj'⟩
            · have hadj_M := fd'.hle u ⟨⟨w, hwK⟩, hwU⟩ hadj_cs
              have hw_drop : (⟨⟨w, hwK⟩, hwU⟩ : fd'.U) ∈ V_drop :=
                hdrop_edge u ⟨⟨w, hwK⟩, hwU⟩ hadj_M hu_diff
              by_cases hw_keep : (⟨⟨w, hwK⟩, hwU⟩ : fd'.U) ∈ V_keep
              · have hw_inter : (⟨⟨w, hwK⟩, hwU⟩ : fd'.U) ∈ V_keep ∩ V_drop :=
                  ⟨hw_keep, hw_drop⟩
                rw [hinter, hT_range] at hw_inter
                exact Or.inr ⟨eV ⟨⟨⟨w, hwK⟩, hwU⟩, hw_keep⟩, hw_inter, rfl⟩
              · exact Or.inl (Or.inl (Or.inr ⟨⟨⟨w, hwK⟩, hwU⟩, ⟨hw_drop, hw_keep⟩, rfl⟩))
            · rcases fd'.hflap_adj j' ⟨w, hwK⟩ u.1 hj' hadj_cs.symm with hu_fl | ⟨u', hu'Ω, hu'eq⟩
              · exact (fd'.hflap_sub j' hu_fl u.2).elim
              · have hu_eq : u' = u := Subtype.ext hu'eq.symm
                rw [hu_eq] at hu'Ω
                cases hkj' : toKeep (fd'.fdart j') with
                | none => exact Or.inl (Or.inr ⟨j', hkj', ⟨w, hwK⟩, hj', rfl⟩)
                | some dk =>
                  have his : (toKeep (fd'.fdart j')).isSome := by rw [hkj']; rfl
                  have hu_in_keep : u ∈ V_keep := by
                    have h := hkeep_Ω_sub (eI ⟨j', his⟩) u
                    simpa using h (by simpa using hu'Ω)
                  exact (hu_diff.2 hu_in_keep).elim
        · -- Subcase `v = z.1` with `z ∈ fd'.flap j'` and `toKeep (fd'.fdart j') = none`
          by_cases hwK : w ∈ K
          · exact Or.inl (Or.inl (Or.inl hwK))
          · have hne : z ≠ ⟨w, hwK⟩ := fun h ↦ F.ne_of_adj hvw (congrArg Subtype.val h)
            have hadj_cs : (cliqueSepGraph F S K).Adj z ⟨w, hwK⟩ := ⟨hne, Or.inl hvw⟩
            rcases fd'.hflap_adj j' z ⟨w, hwK⟩ hz hadj_cs with hw_fl | ⟨u, huΩ, hueq⟩
            · exact Or.inl (Or.inr ⟨j', hnone, ⟨w, hwK⟩, hw_fl, rfl⟩)
            · have hu_drop : u ∈ V_drop := hdrop_Ω_sub j' u hnone huΩ
              by_cases hu_keep : u ∈ V_keep
              · have hu_inter : u ∈ V_keep ∩ V_drop := ⟨hu_keep, hu_drop⟩
                rw [hinter, hT_range] at hu_inter
                refine Or.inr ⟨eV ⟨u, hu_keep⟩, hu_inter, ?_⟩
                exact congrArg Subtype.val hueq
              · exact Or.inl (Or.inl (Or.inr ⟨u, ⟨hu_drop, hu_keep⟩,
                  (congrArg Subtype.val hueq).symm⟩))
      · intro k hv
        simp only [flap_new, Ω_new, Fin.lastCases_castSucc] at hv ⊢
        obtain ⟨z, hz, rfl⟩ := hv
        by_cases hwK : w ∈ K
        · rcases hK_adj w hwK z.1 hvw.symm with hzK | hzS
          · exact (z.2 hzK).elim
          · exact (fd'.hflap_sub (eI.symm k).1 hz (hSU_eq z hzS)).elim
        · have hne : z ≠ ⟨w, hwK⟩ := fun h ↦ F.ne_of_adj hvw (congrArg Subtype.val h)
          have hadj_cs : (cliqueSepGraph F S K).Adj z ⟨w, hwK⟩ := ⟨hne, Or.inl hvw⟩
          rcases fd'.hflap_adj (eI.symm k).1 z ⟨w, hwK⟩ hz hadj_cs with hw_fl | ⟨u, huΩ, hueq⟩
          · exact Or.inl ⟨⟨w, hwK⟩, hw_fl, rfl⟩
          · have hu_keep : u ∈ V_keep := hkeep_Ω_sub k u huΩ
            refine Or.inr ⟨eV ⟨u, hu_keep⟩, ?_, congrArg Subtype.val hueq⟩
            change (eV.symm (eV ⟨u, hu_keep⟩)).1 ∈ fd'.Ω (eI.symm k).1
            rw [eV.symm_apply_apply]
            exact huΩ
  }⟩

/-! ### 3. Main Flat Decomposition Lifting for Case 1 -/

/-- **Case 1 (Flat Decomposition Lifting)**: Any flat decomposition of `cliqueSepGraph F S K`
(with `S.encard ≤ 3`, `Disjoint S K`, `Disjoint (range C) K`) lifts to a `FlatDecomp F C`. -/
theorem flatDecomp_lift_of_clique_sep {F : SimpleGraph W} {m : ℕ} (hm : 3 ≤ m)
    {C : Fin m → W} (hC : Function.Injective C)
    {S K : Set W} (hSK_disj : Disjoint S K) (hCK : Disjoint (Set.range C) K)
    (hS_card : S.encard ≤ 3)
    (hK_adj : ∀ v ∈ K, ∀ w, F.Adj v w → w ∈ K ∨ w ∈ S)
    (fd' : FlatDecomp (cliqueSepGraph F S K)
      (fun i ↦ ⟨C i, Set.disjoint_left.mp hCK ⟨i, rfl⟩⟩)) :
    Nonempty (FlatDecomp F C) := by
  classical
  let C' : Fin m → (Kᶜ : Set W) := fun i ↦ ⟨C i, Set.disjoint_left.mp hCK ⟨i, rfl⟩⟩
  let S' : Set (Kᶜ : Set W) := {u | u.1 ∈ S}
  by_cases hSU : S' ⊆ fd'.U
  · -- Subcase B: `S' ⊆ fd'.U`
    let SU : Set fd'.U := {u | u.1.1 ∈ S}
    have hSU_card : SU.encard ≤ 3 := by
      have hinj : Function.Injective (fun u : fd'.U ↦ u.1.1) :=
        fun u v h ↦ Subtype.ext (Subtype.ext h)
      rw [← hinj.encard_image]
      refine (Set.encard_le_encard ?_).trans hS_card
      rintro _ ⟨u, hu, rfl⟩; exact hu
    by_cases hle2 : SU.encard ≤ 2
    · -- Subcase B1: `|SU| ≤ 2`, uniformly via `exists_doubleEdge`
      have hex_dart : ∃ a : Fin fd'.M.n, fd'.M.α a ≠ a ∧
          SU ⊆ {fd'.M.vtx a, fd'.M.vtx (fd'.M.α a)} := by
        by_cases hne : SU.Nonempty
        · obtain ⟨s₁, hs₁⟩ := hne
          by_cases h2 : ∃ s₂ ∈ SU, s₂ ≠ s₁
          · obtain ⟨s₂, hs₂, hs₂ne⟩ := h2
            have hsub : SU ⊆ {s₁, s₂} := by
              intro u hu
              by_contra hnot
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
              have h3sub : ({u, s₁, s₂} : Set fd'.U) ⊆ SU := by
                intro x hx
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              have h3card : ({u, s₁, s₂} : Set fd'.U).encard = 3 := by
                rw [Set.encard_insert_of_notMem (by simp [hnot.1, hnot.2]),
                  Set.encard_insert_of_notMem (by simp [hs₂ne.symm]),
                  Set.encard_singleton]
                norm_num
              have : (3 : ENat) ≤ 2 := by
                calc (3 : ENat) = ({u, s₁, s₂} : Set fd'.U).encard := h3card.symm
                  _ ≤ SU.encard := Set.encard_le_encard h3sub
                  _ ≤ 2 := hle2
              exact absurd this (by decide)
            have hadj : fd'.M.toSimpleGraph.Adj s₁ s₂ :=
              fd'.hle s₁ s₂ ⟨fun h ↦ hs₂ne (Subtype.ext h.symm), Or.inr ⟨hs₁, hs₂⟩⟩
            obtain ⟨_, a, ha1, ha2⟩ := hadj
            refine ⟨a, fun h ↦ hs₂ne (by rw [← ha1, ← ha2, h]), ?_⟩
            rw [ha1, ha2]; exact hsub
          · push Not at h2
            have hsub1 : SU ⊆ {s₁} := fun u hu ↦ h2 u hu
            -- Pick another vertex `t ≠ s₁` (exists since `m ≥ 3`), get neighbor via connectivity
            have hex_t : ∃ t : fd'.U, t ≠ s₁ := by
              by_cases h0 : (⟨C' ⟨0, by omega⟩, fd'.hCU ⟨0, by omega⟩⟩ : fd'.U) = s₁
              · refine ⟨⟨C' ⟨1, by omega⟩, fd'.hCU ⟨1, by omega⟩⟩, fun h1 ↦ ?_⟩
                have hCeq : C ⟨1, by omega⟩ = C ⟨0, by omega⟩ :=
                  congrArg (fun z : fd'.U ↦ z.1.1) (h1.trans h0.symm)
                have hval : (1 : ℕ) = 0 := congrArg Fin.val (hC hCeq)
                omega
              · exact ⟨⟨C' ⟨0, by omega⟩, fd'.hCU ⟨0, by omega⟩⟩, h0⟩
            obtain ⟨t, htne⟩ := hex_t
            obtain ⟨p⟩ := fd'.M.connected_toSimpleGraph s₁ t
            cases p with
            | nil => exact (htne rfl).elim
            | @cons _ t' _ hadj _ =>
              obtain ⟨ht'ne, a, ha1, ha2⟩ := hadj
              refine ⟨a, fun h ↦ ht'ne (by rw [← ha1, ← ha2, h]), ?_⟩
              intro u hu
              have hu1 : u = s₁ := hsub1 hu
              rw [hu1, ← ha1]
              exact Or.inl rfl
        · -- `SU = ∅`: use any active dart from `C' 0` to `C' 1`
          have hSU_empty : SU = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          let u0 : fd'.U := ⟨C' ⟨0, by omega⟩, fd'.hCU ⟨0, by omega⟩⟩
          let u1 : fd'.U := ⟨C' ⟨1, by omega⟩, fd'.hCU ⟨1, by omega⟩⟩
          have hne01 : u0 ≠ u1 := by
            intro h
            have hval : (0 : ℕ) = 1 := congrArg Fin.val (hC (congrArg (fun z : fd'.U ↦ z.1.1) h))
            omega
          obtain ⟨p⟩ := fd'.M.connected_toSimpleGraph u0 u1
          clear_value u0 u1
          cases p with
          | nil => exact (hne01 rfl).elim
          | @cons _ t' _ hadj _ =>
            obtain ⟨ht'ne, a, ha1, ha2⟩ := hadj
            refine ⟨a, fun h ↦ ht'ne (by rw [← ha1, ← ha2, h]), ?_⟩
            rw [hSU_empty]; exact Set.empty_subset _
      obtain ⟨a, ha, hSU_sub⟩ := hex_dart
      obtain ⟨M₁, ι, p, q, tr, _, _, _, _, hvι, hvp, _, _, _, _, _, _, _, hfp, hfαa,
        _, hvtr, hftr, htr_ne, hgr₁⟩ := fd'.M.exists_doubleEdge a ha
      -- Relabel `M₁` from `fd'.U` to `U_new := {w | ∃ u : fd'.U, u.1.1 = w}`
      let U_new : Set W := {w | ∃ u : fd'.U, u.1.1 = w}
      have heU_inj : Function.Injective (fun u : fd'.U ↦ u.1.1) :=
        fun u v h ↦ Subtype.ext (Subtype.ext h)
      let eU : fd'.U ≃ U_new :=
        Equiv.ofBijective (fun u ↦ ⟨u.1.1, ⟨u, rfl⟩⟩)
          ⟨fun u v h ↦ heU_inj (congrArg (fun z : U_new ↦ z.1) h),
           fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
      let M_new : Q4CMap U_new := M₁.relabel eU
      have hCU_new : ∀ i : Fin m, C i ∈ U_new := fun i ↦ ⟨⟨C' i, fd'.hCU i⟩, rfl⟩
      have hpow_tr : ∀ (t : ℕ) (d : Fin fd'.M.n),
          (M₁.facePerm ^ t) (tr d) = tr ((fd'.M.facePerm ^ t) d) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro d; rw [pow_succ', Perm.mul_apply, ih, hftr, pow_succ', Perm.mul_apply]
      have hsc_tr_iff : ∀ d₁ d₂ : Fin fd'.M.n,
          M₁.facePerm.SameCycle (tr d₁) (tr d₂) ↔ fd'.M.facePerm.SameCycle d₁ d₂ := by
        intro d₁ d₂
        constructor
        · intro hsc
          obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
          rw [hpow_tr] at ht
          exact ⟨(t : ℤ), by rw [zpow_natCast]; exact tr.injective ht⟩
        · intro hsc
          obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
          exact ⟨(t : ℤ), by rw [zpow_natCast, hpow_tr, ht]⟩
      have htr_not_p : ∀ d : Fin fd'.M.n, ¬ M₁.facePerm.SameCycle (tr d) p := by
        intro d hsc
        obtain ⟨t, ht⟩ := hsc.exists_nat_pow_eq
        rw [hpow_tr] at ht
        exact (htr_ne ((fd'.M.facePerm ^ t) d)).1 ht
      let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
        { dart := fun i ↦ tr (fd'.fc.dart i)
          hstep := fun i ↦ by
            change M₁.facePerm (tr (fd'.fc.dart i)) = tr (fd'.fc.dart (finRotate m i))
            rw [hftr, fd'.fc.hstep]
          hvtx := fun i ↦ Subtype.ext (by
            change (M₁.vtx (tr (fd'.fc.dart i))).1.1 = C i
            rw [hvtr, fd'.fc.hvtx i])
          hinj := fun i j h ↦ fd'.fc.hinj (tr.injective h) }
      let r_new := fd'.r + 1
      let flap_new : Fin r_new → Set W :=
        Fin.lastCases K (fun j ↦ {w | ∃ z ∈ fd'.flap j, z.1 = w})
      let fdart_new : Fin r_new → Fin M₁.n :=
        Fin.lastCases p (fun j ↦ tr (fd'.fdart j))
      let Ω_new : Fin r_new → Set U_new :=
        Fin.lastCases (eU '' SU) (fun j ↦ eU '' fd'.Ω j)
      refine ⟨{
        U := U_new
        hCU := hCU_new
        M := M_new
        fc := fc_new
        hle := fun u v huv ↦ by
          have hu_eq : (eU.symm u).1.1 = u.1 := congrArg Subtype.val (eU.apply_symm_apply u)
          have hv_eq : (eU.symm v).1.1 = v.1 := congrArg Subtype.val (eU.apply_symm_apply v)
          have hne : (eU.symm u).1 ≠ (eU.symm v).1 := fun h ↦
            F.ne_of_adj huv (by rw [← hu_eq, ← hv_eq, h])
          have hadj_M₁ : M₁.toSimpleGraph.Adj (eU.symm u) (eU.symm v) := by
            rw [hgr₁]
            exact fd'.hle _ _ ⟨hne, Or.inl (by rw [hu_eq, hv_eq]; exact huv)⟩
          obtain ⟨hneq, d, h1, h2⟩ := hadj_M₁
          refine ⟨fun h ↦ hneq (congrArg eU.symm h), d, ?_, ?_⟩
          · change eU (M₁.vtx d) = u; rw [h1, eU.apply_symm_apply]
          · change eU (M₁.vtx (M₁.α d)) = v; rw [h2, eU.apply_symm_apply]
        r := r_new
        flap := flap_new
        fdart := fdart_new
        Ω := Ω_new
        hflap_sub := fun j ↦ by
          refine Fin.lastCases ?_ ?_ j
          · intro w hwK ⟨u, hu⟩
            simp only [flap_new, Fin.lastCases_last] at hwK
            exact u.1.2 (hu ▸ hwK)
          · intro j' w hw ⟨u, hu⟩
            simp only [flap_new, Fin.lastCases_castSucc] at hw
            obtain ⟨z, hz, hzw⟩ := hw
            exact fd'.hflap_sub j' hz (Subtype.ext (hzw.trans hu.symm) ▸ u.2)
        hflap_disj := fun j₁ j₂ hne ↦ by
          dsimp only
          rw [Set.disjoint_left]
          intro w hw₁ hw₂
          refine Fin.lastCases (motive := fun j₁ ↦ j₁ ≠ j₂ → w ∈ flap_new j₁ → False)
            ?_ ?_ j₁ hne hw₁
          · intro hne hw₁
            refine Fin.lastCases (motive := fun j₂ ↦ Fin.last _ ≠ j₂ → w ∈ flap_new j₂ → False)
              ?_ ?_ j₂ hne hw₂
            · intro h _; exact h rfl
            · intro j' _ hw₂
              simp only [flap_new, Fin.lastCases_last, Fin.lastCases_castSucc] at hw₁ hw₂
              obtain ⟨z, _, rfl⟩ := hw₂
              exact z.2 hw₁
          · intro j₁' hne hw₁
            refine Fin.lastCases (motive := fun j₂ ↦ Fin.castSucc j₁' ≠ j₂ →
              w ∈ flap_new j₂ → False) ?_ ?_ j₂ hne hw₂
            · intro _ hw₂
              simp only [flap_new, Fin.lastCases_castSucc, Fin.lastCases_last] at hw₁ hw₂
              obtain ⟨z, _, rfl⟩ := hw₁
              exact z.2 hw₂
            · intro j₂' hne hw₂
              simp only [flap_new, Fin.lastCases_castSucc] at hw₁ hw₂
              obtain ⟨z₁, hz₁, rfl⟩ := hw₁
              obtain ⟨z₂, hz₂, hz₂eq⟩ := hw₂
              have hne' : j₁' ≠ j₂' := fun h ↦ hne (congrArg Fin.castSucc h)
              exact Set.disjoint_left.mp (fd'.hflap_disj hne') hz₁ (Subtype.ext hz₂eq ▸ hz₂)
        hcov := fun w ↦ by
          by_cases hwK : w ∈ K
          · right; refine ⟨Fin.last _, ?_⟩
            simp only [flap_new, Fin.lastCases_last]; exact hwK
          · rcases fd'.hcov ⟨w, hwK⟩ with hu | ⟨j, hj⟩
            · left; exact ⟨⟨⟨w, hwK⟩, hu⟩, rfl⟩
            · right; refine ⟨Fin.castSucc j, ?_⟩
              simp only [flap_new, Fin.lastCases_castSucc]
              exact ⟨⟨w, hwK⟩, hj, rfl⟩
        hfdart_not_out := fun j _ ↦ by
          refine Fin.lastCases ?_ ?_ j
          · simp only [fdart_new, Fin.lastCases_last]
            exact htr_not_p (fd'.fc.dart ⟨0, by omega⟩)
          · intro j'
            simp only [fdart_new, Fin.lastCases_castSucc]
            change ¬ M₁.facePerm.SameCycle (tr (fd'.fc.dart ⟨0, by omega⟩)) (tr (fd'.fdart j'))
            rw [hsc_tr_iff]
            exact fd'.hfdart_not_out j' (by omega)
        hfdart_disj := fun j₁ j₂ hne ↦ by
          refine Fin.lastCases (motive := fun j₁ ↦ j₁ ≠ j₂ →
            ¬ M_new.facePerm.SameCycle (fdart_new j₁) (fdart_new j₂)) ?_ ?_ j₁ hne
          · intro hne
            refine Fin.lastCases (motive := fun j₂ ↦ Fin.last _ ≠ j₂ →
              ¬ M_new.facePerm.SameCycle (fdart_new (Fin.last _)) (fdart_new j₂)) ?_ ?_ j₂ hne
            · intro h; exact (h rfl).elim
            · intro j' _
              simp only [fdart_new, Fin.lastCases_last, Fin.lastCases_castSucc]
              intro hsc; exact htr_not_p (fd'.fdart j') hsc.symm
          · intro j₁' hne
            refine Fin.lastCases (motive := fun j₂ ↦ Fin.castSucc j₁' ≠ j₂ →
              ¬ M_new.facePerm.SameCycle (fdart_new (Fin.castSucc j₁')) (fdart_new j₂))
              ?_ ?_ j₂ hne
            · intro _
              simp only [fdart_new, Fin.lastCases_castSucc, Fin.lastCases_last]
              exact htr_not_p (fd'.fdart j₁')
            · intro j₂' hne
              simp only [fdart_new, Fin.lastCases_castSucc]
              change ¬ M₁.facePerm.SameCycle (tr (fd'.fdart j₁')) (tr (fd'.fdart j₂'))
              rw [hsc_tr_iff]
              exact fd'.hfdart_disj (fun h ↦ hne (congrArg Fin.castSucc h))
        hΩ_card := fun j ↦ by
          refine Fin.lastCases ?_ ?_ j
          · simp only [Ω_new, Fin.lastCases_last, eU.injective.encard_image]
            exact hSU_card
          · intro j'
            simp only [Ω_new, Fin.lastCases_castSucc, eU.injective.encard_image]
            exact fd'.hΩ_card j'
        hΩ_sub := fun j ↦ by
          refine Fin.lastCases ?_ ?_ j
          · simp only [Ω_new, fdart_new, Fin.lastCases_last]
            rintro _ ⟨u, hu, rfl⟩
            rcases hSU_sub hu with h1 | h2
            · exact ⟨p, Perm.SameCycle.refl _ _, by change eU (M₁.vtx p) = eU u; rw [hvp, h1]⟩
            · exact ⟨ι (fd'.M.α a), ⟨1, by rw [zpow_one]; exact hfp⟩, by
                change eU (M₁.vtx (ι (fd'.M.α a))) = eU u; rw [hvι, h2]⟩
          · intro j'
            simp only [Ω_new, fdart_new, Fin.lastCases_castSucc]
            rintro _ ⟨u, hu, rfl⟩
            obtain ⟨d, hsc, hdv⟩ := fd'.hΩ_sub j' hu
            refine ⟨tr d, (hsc_tr_iff _ _).mpr hsc, ?_⟩
            change eU (M₁.vtx (tr d)) = eU u
            rw [hvtr, hdv]
        hflap_adj := fun j v w hv hvw ↦ by
          refine Fin.lastCases (motive := fun j ↦ v ∈ flap_new j →
            w ∈ flap_new j ∨ ∃ u ∈ Ω_new j, w = u.1) ?_ ?_ j hv
          · intro hv
            simp only [flap_new, Ω_new, Fin.lastCases_last] at hv ⊢
            rcases hK_adj v hv w hvw with hwK | hwS
            · exact Or.inl hwK
            · have hwK' : w ∉ K := Set.disjoint_left.mp hSK_disj hwS
              have hwU : (⟨w, hwK'⟩ : (Kᶜ : Set W)) ∈ fd'.U := hSU hwS
              exact Or.inr ⟨eU ⟨⟨w, hwK'⟩, hwU⟩, ⟨⟨⟨w, hwK'⟩, hwU⟩, hwS, rfl⟩, rfl⟩
          · intro j' hv
            simp only [flap_new, Ω_new, Fin.lastCases_castSucc] at hv ⊢
            obtain ⟨z, hz, rfl⟩ := hv
            by_cases hwK : w ∈ K
            · rcases hK_adj w hwK z.1 hvw.symm with hzK | hzS
              · exact (z.2 hzK).elim
              · exact (fd'.hflap_sub j' hz (hSU hzS)).elim
            · have hne : z ≠ ⟨w, hwK⟩ := fun h ↦ F.ne_of_adj hvw (congrArg Subtype.val h)
              rcases fd'.hflap_adj j' z ⟨w, hwK⟩ hz ⟨hne, Or.inl hvw⟩ with hw_fl | ⟨u, huΩ, hueq⟩
              · exact Or.inl ⟨⟨w, hwK⟩, hw_fl, rfl⟩
              · exact Or.inr ⟨eU u, ⟨u, huΩ, rfl⟩, congrArg Subtype.val hueq⟩
      }⟩
    · -- Subcase B2: `|SU| = 3`, apply `exists_cutCycle` + `flatDecomp_of_cutSide`
      have hSU_eq3 : SU.encard = 3 := by
        have hgt : (2 : ENat) < SU.encard := lt_of_not_ge hle2
        exact le_antisymm hSU_card (Order.add_one_le_of_lt hgt)
      have hex_T : ∃ T : Fin 3 → fd'.U, Function.Injective T ∧ Set.range T = SU := by
        have hne0 : SU.Nonempty := by
          by_contra h
          have he : SU = ∅ := Set.not_nonempty_iff_eq_empty.mp h
          rw [he, Set.encard_empty] at hSU_eq3
          exact absurd hSU_eq3 (by decide)
        obtain ⟨t₀, ht₀⟩ := hne0
        have hne1 : (SU \ {t₀}).Nonempty := by
          by_contra h
          have hsub : SU ⊆ {t₀} := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)
          have hle1 : SU.encard ≤ 1 := by
            calc SU.encard ≤ ({t₀} : Set fd'.U).encard := Set.encard_le_encard hsub
              _ = 1 := Set.encard_singleton t₀
          rw [hSU_eq3] at hle1; exact absurd hle1 (by decide)
        obtain ⟨t₁, ht₁, ht₁_ne⟩ := hne1
        have ht₁₀ : t₁ ≠ t₀ := ht₁_ne
        have hne2 : (SU \ {t₀, t₁}).Nonempty := by
          by_contra h
          have hsub : SU ⊆ {t₀, t₁} := Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp h)
          have hle2' : SU.encard ≤ 2 := by
            calc SU.encard ≤ ({t₀, t₁} : Set fd'.U).encard := Set.encard_le_encard hsub
              _ = 2 := by
                  rw [Set.encard_insert_of_notMem (by simp [ht₁₀.symm]), Set.encard_singleton]
                  norm_num
          rw [hSU_eq3] at hle2'; exact absurd hle2' (by decide)
        obtain ⟨t₂, ht₂, ht₂_ne⟩ := hne2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht₂_ne
        have ht₂₀ : t₂ ≠ t₀ := ht₂_ne.1
        have ht₂₁ : t₂ ≠ t₁ := ht₂_ne.2
        let T : Fin 3 → fd'.U := ![t₀, t₁, t₂]
        have hT_inj : Function.Injective T := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp only [T] at hij
          · rfl
          · exact (ht₁₀.symm hij).elim
          · exact (ht₂₀.symm hij).elim
          · exact (ht₁₀ hij).elim
          · rfl
          · exact (ht₂₁.symm hij).elim
          · exact (ht₂₀ hij).elim
          · exact (ht₂₁ hij).elim
          · rfl
        refine ⟨T, hT_inj, ?_⟩
        ext u
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact ht₀
          · exact ht₁
          · exact ht₂
        · intro hu
          by_contra hnot
          have hu0 : u ≠ t₀ := fun h ↦ hnot ⟨0, h.symm⟩
          have hu1 : u ≠ t₁ := fun h ↦ hnot ⟨1, h.symm⟩
          have hu2 : u ≠ t₂ := fun h ↦ hnot ⟨2, h.symm⟩
          have h4sub : ({u, t₀, t₁, t₂} : Set fd'.U) ⊆ SU := by
            intro x hx
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have h4card : ({u, t₀, t₁, t₂} : Set fd'.U).encard = 4 := by
            rw [Set.encard_insert_of_notMem (by simp [hu0, hu1, hu2]),
              Set.encard_insert_of_notMem (by simp [ht₁₀.symm, ht₂₀.symm]),
              Set.encard_insert_of_notMem (by simp [ht₂₁.symm]),
              Set.encard_singleton]
            norm_num
          have : (4 : ENat) ≤ 3 := by
            calc (4 : ENat) = ({u, t₀, t₁, t₂} : Set fd'.U).encard := h4card.symm
              _ ≤ SU.encard := Set.encard_le_encard h4sub
              _ = 3 := hSU_eq3
          exact absurd this (by decide)
      obtain ⟨T, hT_inj, hT_range⟩ := hex_T
      have hT_adj : ∀ i : Fin 3, fd'.M.toSimpleGraph.Adj (T i) (T (finRotate 3 i)) := by
        intro i
        have hi_ne : i ≠ finRotate 3 i := by fin_cases i <;> decide
        have hTiS : (T i).1.1 ∈ S := by
          have : T i ∈ SU := hT_range ▸ ⟨i, rfl⟩; exact this
        have hTriS : (T (finRotate 3 i)).1.1 ∈ S := by
          have : T (finRotate 3 i) ∈ SU := hT_range ▸ ⟨finRotate 3 i, rfl⟩; exact this
        exact fd'.hle _ _ ⟨fun h ↦ hi_ne (hT_inj (Subtype.ext h)), Or.inr ⟨hTiS, hTriS⟩⟩
      let a : Fin 3 → Fin fd'.M.n := fun i ↦ Classical.choose (hT_adj i).2
      have ha_spec : ∀ i, fd'.M.vtx (a i) = T i ∧ fd'.M.vtx (fd'.M.α (a i)) = T (finRotate 3 i) :=
        fun i ↦ Classical.choose_spec (hT_adj i).2
      let b : Fin 3 → Fin fd'.M.n := fun i ↦ fd'.M.α (a ((finRotate 3)⁻¹ i))
      have hα_ab : ∀ i, fd'.M.α (a i) = b (finRotate 3 i) := by
        intro i; dsimp only [b]; congr 2
        rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      have hvtx_a : ∀ i, fd'.M.vtx (a i) = T i := fun i ↦ (ha_spec i).1
      have hvtx_b : ∀ i, fd'.M.vtx (b i) = T i := by
        intro i
        dsimp only [b]
        rw [(ha_spec ((finRotate 3)⁻¹ i)).2]
        congr 1
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      obtain ⟨V_L, V_R, hTL, hTR, M_L, M_R, fc_L, fc_R, toLR,
        hunion, hinter, hL_adj, hR_adj, hpart, htoLR_inj, hL_step, hR_step, _, _, _, _⟩ :=
        fd'.M.exists_cutCycle (by omega : 2 ≤ 3) hT_inj a b hα_ab hvtx_a hvtx_b
      have hL_edge_keep : ∀ u v : V_L,
          fd'.M.toSimpleGraph.Adj u.1 v.1 → M_L.toSimpleGraph.Adj u v := by
        intro u v huv
        rcases hpart u.1 v.1 huv with ⟨_, _, h⟩ | ⟨huR, hvR, _⟩
        · exact h
        · have huT : u.1 ∈ Set.range T := hinter ▸ ⟨u.2, huR⟩
          have hvT : v.1 ∈ Set.range T := hinter ▸ ⟨v.2, hvR⟩
          obtain ⟨i, hi⟩ := huT
          obtain ⟨j, hj⟩ := hvT
          have hij : i ≠ j := fun h ↦
            fd'.M.toSimpleGraph.ne_of_adj huv (by rw [← hi, ← hj, h])
          have h3 : j = finRotate 3 i ∨ i = finRotate 3 j := by
            fin_cases i <;> fin_cases j <;> simp at hij ⊢
          have hu_eq : (⟨T i, hTL i⟩ : V_L) = u := Subtype.ext hi
          have hv_eq : (⟨T j, hTL j⟩ : V_L) = v := Subtype.ext hj
          rcases h3 with rfl | rfl
          · rw [← hu_eq, ← hv_eq]
            exact fc_L.adj_finRotate (by omega)
              (fun a b h ↦ hT_inj (congrArg Subtype.val h)) i
          · rw [← hu_eq, ← hv_eq]
            exact (fc_L.adj_finRotate (by omega)
              (fun a b h ↦ hT_inj (congrArg Subtype.val h)) j).symm
      have hR_edge_keep : ∀ u v : V_R,
          fd'.M.toSimpleGraph.Adj u.1 v.1 → M_R.toSimpleGraph.Adj u v := by
        intro u v huv
        rcases hpart u.1 v.1 huv with ⟨huL, hvL, _⟩ | ⟨_, _, h⟩
        · have huT : u.1 ∈ Set.range T := hinter ▸ ⟨huL, u.2⟩
          have hvT : v.1 ∈ Set.range T := hinter ▸ ⟨hvL, v.2⟩
          obtain ⟨i, hi⟩ := huT
          obtain ⟨j, hj⟩ := hvT
          have hij : i ≠ j := fun h ↦
            fd'.M.toSimpleGraph.ne_of_adj huv (by rw [← hi, ← hj, h])
          have hij' : Fin.rev i ≠ Fin.rev j := fun h ↦ hij (Fin.rev_injective h)
          have h3 : Fin.rev j = finRotate 3 (Fin.rev i) ∨
              Fin.rev i = finRotate 3 (Fin.rev j) := by
            generalize Fin.rev i = i' at hij' ⊢
            generalize Fin.rev j = j' at hij' ⊢
            fin_cases i' <;> fin_cases j' <;> simp at hij' ⊢
          have hu_eq : (⟨T (Fin.rev (Fin.rev i)), hTR (Fin.rev (Fin.rev i))⟩ : V_R) = u := by
            apply Subtype.ext; rw [Fin.rev_rev]; exact hi
          have hv_eq : (⟨T (Fin.rev (Fin.rev j)), hTR (Fin.rev (Fin.rev j))⟩ : V_R) = v := by
            apply Subtype.ext; rw [Fin.rev_rev]; exact hj
          have hTrev_inj : Function.Injective (fun k : Fin 3 ↦ (⟨T (Fin.rev k),
              hTR (Fin.rev k)⟩ : V_R)) :=
            fun a b h ↦ Fin.rev_injective (hT_inj (congrArg Subtype.val h))
          rcases h3 with h3 | h3
          · rw [← hu_eq, ← hv_eq, h3]
            exact fc_R.adj_finRotate (by omega) hTrev_inj (Fin.rev i)
          · rw [← hu_eq, ← hv_eq, h3]
            exact (fc_R.adj_finRotate (by omega) hTrev_inj (Fin.rev j)).symm
        · exact h
      cases hout : toLR (fd'.fc.dart ⟨0, by omega⟩) with
      | inl dL₀ =>
        let toKeep : Fin fd'.M.n → Option (Fin M_L.n) := fun d ↦
          match toLR d with | Sum.inl dL => some dL | Sum.inr _ => none
        exact flatDecomp_of_cutSide hm hSK_disj hCK hK_adj fd' hSU hT_range hunion hinter hTL
          M_L fc_L toKeep
          (fun d₁ d₂ dk h1 h2 ↦ by
            cases hd1 : toLR d₁ with
            | inr _ => simp [toKeep, hd1] at h1
            | inl dL1 =>
              cases hd2 : toLR d₂ with
              | inr _ => simp [toKeep, hd2] at h2
              | inl dL2 =>
                simp only [toKeep, hd1, hd2, Option.some.injEq] at h1 h2
                exact htoLR_inj (by rw [hd1, hd2, h1, h2]))
          (fun d dk h ↦ by
            cases hd : toLR d with
            | inr _ => simp [toKeep, hd] at h
            | inl dL =>
              simp only [toKeep, hd, Option.some.injEq] at h
              subst h
              obtain ⟨hv, hnot, hfp⟩ := hL_step d dL hd
              exact ⟨hv, hnot, by simp [toKeep, hfp]⟩)
          (fun d hnone ↦ by
            cases hd : toLR d with
            | inl dL => simp [toKeep, hd] at hnone
            | inr dR =>
              rw [← (hR_step d dR hd).1]
              exact (M_R.vtx dR).2)
          hL_edge_keep
          (fun u v huv hu_diff ↦ by
            rcases hpart u v huv with ⟨huL, _, _⟩ | ⟨_, hvR, _⟩
            · exact (hu_diff.2 huL).elim
            · exact hvR)
          ⟨dL₀, by simp [toKeep, hout]⟩
      | inr dR₀ =>
        let toKeep : Fin fd'.M.n → Option (Fin M_R.n) := fun d ↦
          match toLR d with | Sum.inr dR => some dR | Sum.inl _ => none
        have hTrev_range : Set.range (fun i : Fin 3 ↦ T (Fin.rev i)) = SU := by
          rw [← hT_range]
          ext u
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨Fin.rev i, hi⟩,
            fun ⟨i, hi⟩ ↦ ⟨Fin.rev i, by dsimp only; rw [Fin.rev_rev]; exact hi⟩⟩
        have hinter' : V_R ∩ V_L = Set.range (fun i : Fin 3 ↦ T (Fin.rev i)) := by
          rw [Set.inter_comm, hinter, hT_range, hTrev_range]
        exact flatDecomp_of_cutSide hm hSK_disj hCK hK_adj fd' hSU hTrev_range
          (by rw [Set.union_comm]; exact hunion) hinter' (fun i ↦ hTR (Fin.rev i)) M_R fc_R
          toKeep
          (fun d₁ d₂ dk h1 h2 ↦ by
            cases hd1 : toLR d₁ with
            | inl _ => simp [toKeep, hd1] at h1
            | inr dR1 =>
              cases hd2 : toLR d₂ with
              | inl _ => simp [toKeep, hd2] at h2
              | inr dR2 =>
                simp only [toKeep, hd1, hd2, Option.some.injEq] at h1 h2
                exact htoLR_inj (by rw [hd1, hd2, h1, h2]))
          (fun d dk h ↦ by
            cases hd : toLR d with
            | inl _ => simp [toKeep, hd] at h
            | inr dR =>
              simp only [toKeep, hd, Option.some.injEq] at h
              subst h
              obtain ⟨hv, hnot, hfp⟩ := hR_step d dR hd
              exact ⟨hv, hnot, by simp [toKeep, hfp]⟩)
          (fun d hnone ↦ by
            cases hd : toLR d with
            | inr dR => simp [toKeep, hd] at hnone
            | inl dL =>
              rw [← (hL_step d dL hd).1]
              exact (M_L.vtx dL).2)
          hR_edge_keep
          (fun u v huv hu_diff ↦ by
            rcases hpart u v huv with ⟨_, hvL, _⟩ | ⟨huR, _, _⟩
            · exact hvL
            · exact (hu_diff.2 huR).elim)
          ⟨dR₀, by simp [toKeep, hout]⟩
  · -- Subcase A: `¬ S' ⊆ fd'.U`, so some `s₀ ∈ S'` lies in `fd'.flap j₀`; merge `K` into `j₀`
    rw [Set.not_subset] at hSU
    obtain ⟨s₀, hs₀S, hs₀_notU⟩ := hSU
    obtain ⟨j₀, hj₀⟩ := (fd'.hcov s₀).resolve_left hs₀_notU
    have hS_in_j₀ : ∀ s : (Kᶜ : Set W), s.1 ∈ S →
        s ∈ fd'.flap j₀ ∨ ∃ u ∈ fd'.Ω j₀, s = u.1 := by
      intro s hsS
      by_cases heq : s = s₀
      · exact Or.inl (heq ▸ hj₀)
      · exact fd'.hflap_adj j₀ s₀ s hj₀ ⟨fun h ↦ heq h.symm, Or.inr ⟨hs₀S, hsS⟩⟩
    let U_new : Set W := {w | ∃ u : fd'.U, u.1.1 = w}
    have heU_inj : Function.Injective (fun u : fd'.U ↦ u.1.1) :=
      fun u v h ↦ Subtype.ext (Subtype.ext h)
    let eU : fd'.U ≃ U_new :=
      Equiv.ofBijective (fun u ↦ ⟨u.1.1, ⟨u, rfl⟩⟩)
        ⟨fun u v h ↦ heU_inj (congrArg (fun z : U_new ↦ z.1) h),
         fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩⟩
    let M_new : Q4CMap U_new := fd'.M.relabel eU
    have hCU_new : ∀ i : Fin m, C i ∈ U_new := fun i ↦ ⟨⟨C' i, fd'.hCU i⟩, rfl⟩
    let fc_new : M_new.FaceCycle (fun i ↦ ⟨C i, hCU_new i⟩) :=
      { dart := fd'.fc.dart
        hstep := fd'.fc.hstep
        hvtx := fun i ↦ Subtype.ext (by
          change (fd'.M.vtx (fd'.fc.dart i)).1.1 = C i
          rw [fd'.fc.hvtx i])
        hinj := fd'.fc.hinj }
    let flap_new : Fin fd'.r → Set W := fun j ↦
      if j = j₀ then {w | ∃ z ∈ fd'.flap j₀, z.1 = w} ∪ K
      else {w | ∃ z ∈ fd'.flap j, z.1 = w}
    refine ⟨{
      U := U_new
      hCU := hCU_new
      M := M_new
      fc := fc_new
      hle := fun u v huv ↦ by
        have hu_eq : (eU.symm u).1.1 = u.1 := congrArg Subtype.val (eU.apply_symm_apply u)
        have hv_eq : (eU.symm v).1.1 = v.1 := congrArg Subtype.val (eU.apply_symm_apply v)
        have hne : (eU.symm u).1 ≠ (eU.symm v).1 := fun h ↦
          F.ne_of_adj huv (by rw [← hu_eq, ← hv_eq, h])
        obtain ⟨hneq, d, h1, h2⟩ := fd'.hle _ _ ⟨hne, Or.inl (by rw [hu_eq, hv_eq]; exact huv)⟩
        refine ⟨fun h ↦ hneq (congrArg eU.symm h), d, ?_, ?_⟩
        · change eU (fd'.M.vtx d) = u; rw [h1, eU.apply_symm_apply]
        · change eU (fd'.M.vtx (fd'.M.α d)) = v; rw [h2, eU.apply_symm_apply]
      r := fd'.r
      flap := flap_new
      fdart := fd'.fdart
      Ω := fun j ↦ eU '' fd'.Ω j
      hflap_sub := fun j w hw ⟨u, hu⟩ ↦ by
        dsimp only [flap_new] at hw
        by_cases hj : j = j₀
        · simp only [hj, ↓reduceIte] at hw
          rcases hw with ⟨z, hz, hzw⟩ | hwK
          · exact fd'.hflap_sub j₀ hz (Subtype.ext (hzw.trans hu.symm) ▸ u.2)
          · exact u.1.2 (hu ▸ hwK)
        · simp only [hj, ↓reduceIte] at hw
          obtain ⟨z, hz, hzw⟩ := hw
          exact fd'.hflap_sub j hz (Subtype.ext (hzw.trans hu.symm) ▸ u.2)
      hflap_disj := fun j₁ j₂ hne ↦ by
        dsimp only
        rw [Set.disjoint_left]
        intro w hw₁ hw₂
        dsimp only [flap_new] at hw₁ hw₂
        by_cases h1 : j₁ = j₀
        · have h2 : j₂ ≠ j₀ := fun h ↦ hne (h1.trans h.symm)
          simp only [h1, h2, ↓reduceIte] at hw₁ hw₂
          obtain ⟨z₂, hz₂, rfl⟩ := hw₂
          rcases hw₁ with ⟨z₁, hz₁, hz₁eq⟩ | hwK
          · exact Set.disjoint_left.mp (fd'.hflap_disj (h1 ▸ hne)) hz₁
              (Subtype.ext hz₁eq.symm ▸ hz₂)
          · exact z₂.2 hwK
        · simp only [h1, ↓reduceIte] at hw₁
          obtain ⟨z₁, hz₁, rfl⟩ := hw₁
          by_cases h2 : j₂ = j₀
          · simp only [h2, ↓reduceIte] at hw₂
            rcases hw₂ with ⟨z₂, hz₂, hz₂eq⟩ | hwK
            · exact Set.disjoint_left.mp (fd'.hflap_disj (h2 ▸ hne)) hz₁
                (Subtype.ext hz₂eq ▸ hz₂)
            · exact z₁.2 hwK
          · simp only [h2, ↓reduceIte] at hw₂
            obtain ⟨z₂, hz₂, hz₂eq⟩ := hw₂
            exact Set.disjoint_left.mp (fd'.hflap_disj hne) hz₁ (Subtype.ext hz₂eq ▸ hz₂)
      hcov := fun w ↦ by
        by_cases hwK : w ∈ K
        · right; refine ⟨j₀, ?_⟩
          dsimp only [flap_new]; simp only [↓reduceIte]; exact Or.inr hwK
        · rcases fd'.hcov ⟨w, hwK⟩ with hu | ⟨j, hj⟩
          · left; exact ⟨⟨⟨w, hwK⟩, hu⟩, rfl⟩
          · right; refine ⟨j, ?_⟩
            dsimp only [flap_new]
            by_cases hjj : j = j₀
            · subst hjj; simp only [↓reduceIte]; exact Or.inl ⟨⟨w, hwK⟩, hj, rfl⟩
            · simp only [hjj, ↓reduceIte]; exact ⟨⟨w, hwK⟩, hj, rfl⟩
      hfdart_not_out := fd'.hfdart_not_out
      hfdart_disj := fd'.hfdart_disj
      hΩ_card := fun j ↦ by rw [eU.injective.encard_image]; exact fd'.hΩ_card j
      hΩ_sub := fun j ↦ by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨d, hsc, hdv⟩ := fd'.hΩ_sub j hu
        exact ⟨d, hsc, congrArg eU hdv⟩
      hflap_adj := fun j v w hv hvw ↦ by
        dsimp only [flap_new] at hv ⊢
        by_cases hj : j = j₀
        · rw [hj] at hv ⊢
          simp only [↓reduceIte] at hv ⊢
          rcases hv with ⟨z, hz, rfl⟩ | hvK
          · by_cases hwK : w ∈ K
            · exact Or.inl (Or.inr hwK)
            · have hne : z ≠ ⟨w, hwK⟩ := fun h ↦ F.ne_of_adj hvw (congrArg Subtype.val h)
              rcases fd'.hflap_adj j₀ z ⟨w, hwK⟩ hz ⟨hne, Or.inl hvw⟩ with hw_fl | ⟨u, huΩ, hueq⟩
              · exact Or.inl (Or.inl ⟨⟨w, hwK⟩, hw_fl, rfl⟩)
              · exact Or.inr ⟨eU u, ⟨u, huΩ, rfl⟩, congrArg Subtype.val hueq⟩
          · rcases hK_adj v hvK w hvw with hwK | hwS
            · exact Or.inl (Or.inr hwK)
            · have hwK' : w ∉ K := Set.disjoint_left.mp hSK_disj hwS
              rcases hS_in_j₀ ⟨w, hwK'⟩ hwS with hw_fl | ⟨u, huΩ, hueq⟩
              · exact Or.inl (Or.inl ⟨⟨w, hwK'⟩, hw_fl, rfl⟩)
              · exact Or.inr ⟨eU u, ⟨u, huΩ, rfl⟩, congrArg Subtype.val hueq⟩
        · simp only [hj, ↓reduceIte] at hv ⊢
          obtain ⟨z, hz, rfl⟩ := hv
          by_cases hwK : w ∈ K
          · rcases hK_adj w hwK z.1 hvw.symm with hzK | hzS
            · exact (z.2 hzK).elim
            · rcases hS_in_j₀ z hzS with hz_j₀ | ⟨u, _, hueq⟩
              · exact (Set.disjoint_left.mp (fd'.hflap_disj hj) hz hz_j₀).elim
              · exact (fd'.hflap_sub j hz (hueq ▸ u.2)).elim
          · have hne : z ≠ ⟨w, hwK⟩ := fun h ↦ F.ne_of_adj hvw (congrArg Subtype.val h)
            rcases fd'.hflap_adj j z ⟨w, hwK⟩ hz ⟨hne, Or.inl hvw⟩ with hw_fl | ⟨u, huΩ, hueq⟩
            · exact Or.inl ⟨⟨w, hwK⟩, hw_fl, rfl⟩
            · exact Or.inr ⟨eU u, ⟨u, huΩ, rfl⟩, congrArg Subtype.val hueq⟩
    }⟩

end SimpleGraph
