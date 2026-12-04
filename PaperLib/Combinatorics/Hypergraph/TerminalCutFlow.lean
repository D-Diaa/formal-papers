module

public import PaperLib.Combinatorics.Hypergraph.RoutingFlow

/-!
# Dinic's `O(n p)` Blocking-Flow Terminal Cut Algorithm on Multi-Hypergraphs

This module formalizes the deterministic Dinic--Even--Tarjan layered blocking-flow algorithm on the
unweighted boolean split-gadget residual digraph of a finite multi-hypergraph `H` (building on
`PaperLib.Combinatorics.Hypergraph.RoutingFlow`):

1. **Admissible shortest-path augmentation (`augmentPath`, `augmentPath_flow_step`)**: pushing one
   unit of routing flow along a shortest `(S, T)`-admissible walk preserves `H.IsHyperFlow S T`,
   increments `H.hyperFlowVal S` by `+1`, and creates residual arcs only backward across BFS
   distance layers (`dist b + 1 = dist a`).
2. **Eager-pop DFS blocking-flow phase (`dfs`, `phaseLoop`, `blocking_dist_gt`)**: advancing and
   permanently popping dead/inadmissible arcs from per-node residual adjacency lists exhausts all
   shortest `(S, T)`-walks at distance `D` in `O(p + K_i D)` combinatorial steps and strictly
   increases the shortest `(S, T)`-distance to `≥ D + 1`.
3. **Full `O(n p)` Dinic algorithm (`dinicWorkConst`, `dinicHyperFlow`, `dinicTerminalCut`,
   `terminalCutWork`)**: at most `3 #H.verts` phases suffice (`dist_lt_three_mul_card_verts`),
   computing a maximum `(S, T)`-hyperedge-routing flow and the unique source-minimal minimum
   `(S, T)`-terminal cut `H.sourceMinimalMinTerminalCut` in `≤ 138 #H.verts H.reprSize`
   combinatorial steps on every nonempty hypergraph with `1 ≤ H.reprSize` (in particular every
   connected multi-hypergraph on `≥ 2` vertices).

## Main declarations

- `MultiHypergraph.dinicWorkConst`, `MultiHypergraph.one_le_dinicWorkConst`
- `MultiHypergraph.dinicHyperFlow`, `MultiHypergraph.dinicTerminalCut`,
  `MultiHypergraph.terminalCutWork`
- `MultiHypergraph.dinicTerminalCut_eq_sourceMinimalMinTerminalCut`,
  `MultiHypergraph.dinicHyperFlow_spec`
- `MultiHypergraph.one_le_terminalCutWork`, `MultiHypergraph.terminalCutWork_le`,
  `MultiHypergraph.terminalCutWork_le_of_one_le_reprSize`,
  `MultiHypergraph.terminalCutWork_le_of_isConnected`
-/

public section

open scoped Finset

namespace MultiHypergraph

/-! ### Deterministic `O(n p)` layered BFS + eager-pop DFS blocking-flow algorithm -/

section DinicBlockingFlow

variable {V E : Type*}

private def Adm (H : MultiHypergraph V E) (vis : Finset (RoutingNode V E))
    (dist : RoutingNode V E → ℕ) (D : ℕ) (φ : E → Option (V × V))
    (x y : RoutingNode V E) : Prop :=
  x ∈ vis ∧ y ∈ vis ∧ dist x < D ∧ dist y = dist x + 1 ∧ H.ResAdj φ x y

private inductive IsAdmChain (H : MultiHypergraph V E) (vis : Finset (RoutingNode V E))
    (dist : RoutingNode V E → ℕ) (D : ℕ) (φ : E → Option (V × V)) :
    List (RoutingNode V E) → RoutingNode V E → Prop
  | single {x : RoutingNode V E} (hx : x ∈ vis) : IsAdmChain H vis dist D φ [x] x
  | cons {x y last : RoutingNode V E} {ys : List (RoutingNode V E)}
      (hadm : Adm H vis dist D φ x y)
      (htail : IsAdmChain H vis dist D φ (y :: ys) last) :
      IsAdmChain H vis dist D φ (x :: y :: ys) last

private lemma IsAdmChain.dist_lt_of_mem_tail {H : MultiHypergraph V E}
    {vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    {φ : E → Option (V × V)} {x y last : RoutingNode V E} {ys : List (RoutingNode V E)}
    (hadm : Adm H vis dist D φ x y) (htail : IsAdmChain H vis dist D φ (y :: ys) last) :
    ∀ z ∈ y :: ys, dist x < dist z := by
  have hle : ∀ {a ys' last'}, IsAdmChain H vis dist D φ (a :: ys') last' →
      ∀ z ∈ a :: ys', dist a ≤ dist z := by
    intro a ys' last' hc
    generalize hL : a :: ys' = L at hc
    induction hc generalizing a ys' with
    | single _ =>
      cases hL; intro z hz; rcases List.mem_singleton.mp hz with rfl; exact le_rfl
    | @cons u w _ ws huw _ ih =>
      cases hL; intro z hz
      rcases List.mem_cons.mp hz with rfl | hzw
      · exact le_rfl
      · have := ih rfl z hzw; have := huw.2.2.2.1; omega
  intro z hz; have := hle htail z hz; have := hadm.2.2.2.1; omega

private lemma IsAdmChain.notMem_tail {H : MultiHypergraph V E}
    {vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    {φ : E → Option (V × V)} {x y last : RoutingNode V E} {ys : List (RoutingNode V E)}
    (hadm : Adm H vis dist D φ x y) (htail : IsAdmChain H vis dist D φ (y :: ys) last) :
    x ∉ y :: ys :=
  fun hx ↦ Nat.lt_irrefl _ (htail.dist_lt_of_mem_tail hadm x hx)

private lemma IsAdmChain.mono {H : MultiHypergraph V E}
    {vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    {φ φ₁ : E → Option (V × V)} {P : List (RoutingNode V E)} {last : RoutingNode V E}
    (hc : IsAdmChain H vis dist D φ P last)
    (himp : ∀ a ∈ P, ∀ b ∈ P, H.ResAdj φ a b → H.ResAdj φ₁ a b) :
    IsAdmChain H vis dist D φ₁ P last := by
  induction hc with
  | single hx => exact .single hx
  | @cons x y _ ys hadm htail ih =>
    exact .cons ⟨hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2.1,
      himp x List.mem_cons_self y (List.mem_cons_of_mem _ List.mem_cons_self) hadm.2.2.2.2⟩
      (ih fun a ha b hb ↦ himp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

private lemma IsAdmChain.length_eq {H : MultiHypergraph V E}
    {vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    {φ : E → Option (V × V)} {P : List (RoutingNode V E)} {last : RoutingNode V E}
    (hc : IsAdmChain H vis dist D φ P last) :
    ∀ {x tail}, P = x :: tail → dist x + P.length = dist last + 1 := by
  induction hc with
  | single _ => intro x tail h; cases h; simp
  | @cons a b _ ys hadm _ ih =>
    intro x tail h; cases h
    have hrec := ih rfl
    simp only [List.length_cons] at hrec ⊢
    have := hadm.2.2.2.1; omega

private def augmentPath [DecidableEq V] [DecidableEq E] (φ : E → Option (V × V)) :
    List (RoutingNode V E) → (E → Option (V × V)) × ℕ
  | [Sum.inl _] => (φ, 1)
  | Sum.inl v :: Sum.inr (e, false) :: Sum.inl u :: rest =>
      let φ₁ := match φ e with
        | some (_, w) => Function.update φ e (some (v, w))
        | none => φ
      let res := augmentPath φ₁ (Sum.inl u :: rest)
      (res.1, res.2 + 1)
  | Sum.inl v :: Sum.inr (e, false) :: Sum.inr (_, true) :: Sum.inl y :: rest =>
      let φ₁ := Function.update φ e (some (v, y))
      let res := augmentPath φ₁ (Sum.inl y :: rest)
      (res.1, res.2 + 1)
  | Sum.inl _ :: Sum.inr (e, true) :: Sum.inl y :: rest =>
      let φ₁ := match φ e with
        | some (u, _) => Function.update φ e (some (u, y))
        | none => φ
      let res := augmentPath φ₁ (Sum.inl y :: rest)
      (res.1, res.2 + 1)
  | Sum.inl _ :: Sum.inr (e, true) :: Sum.inr (_, false) :: Sum.inl u :: rest =>
      let φ₁ := Function.update φ e none
      let res := augmentPath φ₁ (Sum.inl u :: rest)
      (res.1, res.2 + 1)
  | _ => (φ, 1)

private lemma augmentPath_work_le [DecidableEq V] [DecidableEq E] (φ : E → Option (V × V))
    (P : List (RoutingNode V E)) :
    1 ≤ (augmentPath φ P).2 ∧ (augmentPath φ P).2 ≤ max 1 P.length := by
  fun_induction augmentPath φ P with
  | case1 => simp
  | case2 φ v e u rest φ₁ res ih => simp only [List.length_cons, res] at ih ⊢; omega
  | case3 φ v e _ y rest φ₁ res ih => simp only [List.length_cons, res] at ih ⊢; omega
  | case4 φ _ e y rest φ₁ res ih => simp only [List.length_cons, res] at ih ⊢; omega
  | case5 φ _ e _ u rest φ₁ res ih => simp only [List.length_cons, res] at ih ⊢; omega
  | case6 => exact ⟨le_rfl, le_max_left _ _⟩

private lemma validSupport_update [DecidableEq E] {H : MultiHypergraph V E}
    {φ : E → Option (V × V)} {e₁ : E} {u w : V}
    (hsupp : ∀ e p, φ e = some p → e ∈ H.edges ∧ p.1 ∈ H.inc e ∧ p.2 ∈ H.inc e)
    (he₁ : e₁ ∈ H.edges) (hu : u ∈ H.inc e₁) (hw : w ∈ H.inc e₁) :
    ∀ e p, Function.update φ e₁ (some (u, w)) e = some p →
      e ∈ H.edges ∧ p.1 ∈ H.inc e ∧ p.2 ∈ H.inc e := by
  intro e p hep; by_cases hee : e = e₁
  · subst hee; simp only [Function.update_self, Option.some.injEq] at hep
    subst hep; exact ⟨he₁, hu, hw⟩
  · exact hsupp e p (by simpa [hee] using hep)

private lemma resAdj_update_notMem [DecidableEq E] {H : MultiHypergraph V E}
    {φ : E → Option (V × V)} {e : E} {val : Option (V × V)} {a b : RoutingNode V E}
    (ha1 : a ≠ Sum.inr (e, false)) (ha2 : a ≠ Sum.inr (e, true))
    (hb1 : b ≠ Sum.inr (e, false)) (hb2 : b ≠ Sum.inr (e, true)) :
    H.ResAdj (Function.update φ e val) a b ↔ H.ResAdj φ a b := by
  rcases a with va | ⟨ea, ba⟩ <;> rcases b with vb | ⟨eb, bb⟩
  · exact Iff.rfl
  · cases bb
    · exact Iff.rfl
    · have heb : eb ≠ e := fun h ↦ hb2 (by subst h; rfl); simp [heb]
  · cases ba
    · have hea : ea ≠ e := fun h ↦ ha1 (by subst h; rfl); simp [hea]
    · exact Iff.rfl
  · cases ba <;> cases bb
    · exact Iff.rfl
    · have hea : ea ≠ e := fun h ↦ ha1 (by subst h; rfl); simp [hea]
    · have hea : ea ≠ e := fun h ↦ ha2 (by subst h; rfl); simp [hea]
    · exact Iff.rfl

private lemma resAdj_update_cases [DecidableEq E] {H : MultiHypergraph V E}
    {φ : E → Option (V × V)} {e : E} {val : Option (V × V)} {a b : RoutingNode V E}
    (h : H.ResAdj (Function.update φ e val) a b) :
    H.ResAdj φ a b ∨
      (∃ u w, val = some (u, w) ∧
        ((a = Sum.inr (e, false) ∧ b = Sum.inl u) ∨
         (a = Sum.inl w ∧ b = Sum.inr (e, true)) ∨
         (a = Sum.inr (e, true) ∧ b = Sum.inr (e, false) ∧ φ e = none))) ∨
      (val = none ∧ a = Sum.inr (e, false) ∧ b = Sum.inr (e, true)) := by
  rcases a with va | ⟨ea, ba⟩ <;> rcases b with vb | ⟨eb, bb⟩
  · exact Or.inl h
  · cases bb
    · exact Or.inl h
    · by_cases heb : eb = e
      · subst heb; rcases h with ⟨u, hu⟩; rw [Function.update_self] at hu
        exact Or.inr (Or.inl ⟨u, va, hu, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
      · rw [resAdj_inl_inr_true, Function.update_of_ne heb] at h; exact Or.inl h
  · cases ba
    · by_cases hea : ea = e
      · subst hea; rcases h with ⟨w, hw⟩; rw [Function.update_self] at hw
        exact Or.inr (Or.inl ⟨vb, w, hw, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [resAdj_inr_false_inl, Function.update_of_ne hea] at h; exact Or.inl h
    · exact Or.inl h
  · cases ba <;> cases bb
    · exact Or.inl h
    · rcases h with ⟨rfl, he, hne, hnone⟩
      by_cases hea : ea = e
      · subst hea; rw [Function.update_self] at hnone; exact Or.inr (Or.inr ⟨hnone, rfl, rfl⟩)
      · rw [Function.update_of_ne hea] at hnone; exact Or.inl ⟨rfl, he, hne, hnone⟩
    · rcases h with ⟨rfl, he, hne, hsome⟩
      by_cases hea : ea = e
      · subst hea; rw [Function.update_self] at hsome
        cases hφe : φ ea with
        | some _ => exact Or.inl ⟨rfl, he, hne, by simp [hφe]⟩
        | none =>
          cases val with
          | none => exact False.elim (hsome rfl)
          | some p => exact Or.inr (Or.inl ⟨p.1, p.2, rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩)
      · rw [Function.update_of_ne hea] at hsome; exact Or.inl ⟨rfl, he, hne, hsome⟩
    · exact Or.inl h

private lemma augmentPath_spec [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ} :
    ∀ {n : ℕ} {P : List (RoutingNode V E)} {v t : V} {φ : E → Option (V × V)},
      P.length ≤ n →
      (∃ tail, P = Sum.inl v :: tail) →
      (∀ e p, φ e = some p → e ∈ H.edges ∧ p.1 ∈ H.inc e ∧ p.2 ∈ H.inc e) →
      IsAdmChain H vis dist D φ P (Sum.inl t) →
      let φ' := (augmentPath φ P).1
      (∀ e p, φ' e = some p → e ∈ H.edges ∧ p.1 ∈ H.inc e ∧ p.2 ∈ H.inc e) ∧
        (∀ z : V, H.hyperFlowOut φ' z - H.hyperFlowIn φ' z =
          (H.hyperFlowOut φ z - H.hyperFlowIn φ z) +
            (if z = v then (1 : ℤ) else 0) - (if z = t then (1 : ℤ) else 0)) ∧
        ∀ a b, H.ResAdj φ' a b → H.ResAdj φ a b ∨ (a ∈ vis ∧ b ∈ vis ∧ dist b + 1 = dist a) := by
  intro n; induction n with
  | zero => intro P _ _ _ hlen ⟨_, hP⟩; rw [hP] at hlen; simp at hlen
  | succ n ih =>
    intro P v t φ hlen ⟨tail, hP⟩ hsupp hchain; subst hP
    cases hchain with
    | single _ => exact ⟨hsupp, fun _ ↦ by simp [augmentPath], fun _ _ h ↦ Or.inl h⟩
    | @cons _ y₁ _ ys₁ hadm₁ htail₁ =>
      rcases y₁ with u₁ | ⟨e₁, b₁⟩
      · exact False.elim hadm₁.2.2.2.2
      · cases htail₁ with
        | @cons _ y₂ _ ys₂ hadm₂ htail₂ =>
          cases b₁
          · obtain ⟨he₁, hv_inc⟩ := hadm₁.2.2.2.2
            rcases y₂ with u | ⟨e₂, b₂⟩
            · rcases hadm₂.2.2.2.2 with ⟨w₀, hφe₁⟩
              obtain ⟨_, _, hw₀_inc⟩ := hsupp e₁ (u, w₀) hφe₁
              set φ₁ := Function.update φ e₁ (some (v, w₀)) with hφ₁_def
              have hφ_inv : φ = Function.update φ₁ e₁ (some (u, w₀)) := by
                ext e; by_cases h : e = e₁ <;> simp [hφ₁_def, h, hφe₁]
              rw [show (augmentPath φ (Sum.inl v :: Sum.inr (e₁, false) :: Sum.inl u :: ys₂)).1
                  = (augmentPath φ₁ (Sum.inl u :: ys₂)).1 by simp [augmentPath, hφe₁, hφ₁_def]]
              have hnot_ef : Sum.inr (e₁, false) ∉ Sum.inl u :: ys₂ := htail₂.notMem_tail hadm₂
              obtain ⟨hsupp', hbal', hrev'⟩ := ih (φ := φ₁)
                (by simp only [List.length_cons] at hlen ⊢; omega) ⟨ys₂, rfl⟩
                (validSupport_update hsupp he₁ hv_inc hw₀_inc)
                (htail₂.mono fun a ha b _ hab ↦ by
                  rw [hφ_inv] at hab
                  rcases resAdj_update_cases hab with h1 | ⟨_, _, hs, hc⟩ | ⟨hn, _⟩
                  · exact h1
                  · cases hs; rcases hc with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hnone⟩
                    · exact False.elim (hnot_ef ha)
                    · exact ⟨v, by simp [hφ₁_def]⟩
                    · simp [hφ₁_def] at hnone
                  · cases hn)
              refine ⟨hsupp', fun z ↦ ?_, fun a b hab ↦ (hrev' a b hab).elim (fun hab₁ ↦ ?_) Or.inr⟩
              · have hb1 := netVert_update_eq (H := H) (φ := φ) he₁ (some (v, w₀)) z
                rw [← hφ₁_def, hφe₁] at hb1; simp only [vertPairTerm_some] at hb1
                rw [hbal' z, hb1]; split_ifs <;> omega
              · rcases resAdj_update_cases hab₁ with h0 | ⟨_, _, hs, hc⟩ | ⟨hn, _⟩
                · exact Or.inl h0
                · cases hs; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hnone⟩
                  · exact Or.inr ⟨hadm₁.2.1, hadm₁.1, hadm₁.2.2.2.1.symm⟩
                  · exact Or.inl ⟨u, hφe₁⟩
                  · rw [hφe₁] at hnone; cases hnone
                · cases hn
            · cases b₂
              · exact False.elim hadm₂.2.2.2.2
              · rcases hadm₂.2.2.2.2 with ⟨rfl, _, _, hφe₁⟩
                cases htail₂ with
                | @cons _ y₃ _ ys₃ hadm₃ htail₃ =>
                  rcases y₃ with y | ⟨e₃, b₃⟩
                  · obtain ⟨_, hy_inc⟩ := hadm₃.2.2.2.2
                    set φ₁ := Function.update φ e₁ (some (v, y)) with hφ₁_def
                    rw [show (augmentPath φ (Sum.inl v :: Sum.inr (e₁, false) ::
                        Sum.inr (e₁, true) :: Sum.inl y :: ys₃)).1 =
                        (augmentPath φ₁ (Sum.inl y :: ys₃)).1 by simp [augmentPath, hφ₁_def]]
                    have hnot_ef : Sum.inr (e₁, false) ∉ Sum.inl y :: ys₃ := fun h ↦
                      (htail₃.cons hadm₃).notMem_tail hadm₂ (List.mem_cons_of_mem _ h)
                    have hnot_et : Sum.inr (e₁, true) ∉ Sum.inl y :: ys₃ := htail₃.notMem_tail hadm₃
                    obtain ⟨hsupp', hbal', hrev'⟩ := ih (φ := φ₁)
                      (by simp only [List.length_cons] at hlen ⊢; omega) ⟨ys₃, rfl⟩
                      (validSupport_update hsupp he₁ hv_inc hy_inc)
                      (htail₃.mono fun a ha b hb hab ↦ (resAdj_update_notMem
                        (fun h ↦ hnot_ef (h ▸ ha)) (fun h ↦ hnot_et (h ▸ ha))
                        (fun h ↦ hnot_ef (h ▸ hb)) (fun h ↦ hnot_et (h ▸ hb))).mpr hab)
                    refine ⟨hsupp', fun z ↦ ?_,
                      fun a b hab ↦ (hrev' a b hab).elim (fun hab₁ ↦ ?_) Or.inr⟩
                    · have hb1 := netVert_update_eq (H := H) (φ := φ) he₁ (some (v, y)) z
                      rw [← hφ₁_def, hφe₁] at hb1
                      simp only [vertPairTerm_none, vertPairTerm_some] at hb1
                      rw [hbal' z, hb1]; split_ifs <;> omega
                    · rcases resAdj_update_cases hab₁ with h0 | ⟨_, _, hs, hc⟩ | ⟨hn, _⟩
                      · exact Or.inl h0
                      · cases hs; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, _⟩
                        · exact Or.inr ⟨hadm₁.2.1, hadm₁.1, hadm₁.2.2.2.1.symm⟩
                        · exact Or.inr ⟨hadm₃.2.1, hadm₃.1, hadm₃.2.2.2.1.symm⟩
                        · exact Or.inr ⟨hadm₂.2.1, hadm₂.1, hadm₂.2.2.2.1.symm⟩
                      · cases hn
                  · cases b₃
                    · rcases hadm₃.2.2.2.2 with ⟨rfl, _⟩
                      have := hadm₂.2.2.2.1; have := hadm₃.2.2.2.1; omega
                    · exact False.elim hadm₃.2.2.2.2
          · rcases hadm₁.2.2.2.2 with ⟨u₀, hφe₁⟩
            obtain ⟨he₁, hu₀_inc, _⟩ := hsupp e₁ (u₀, v) hφe₁
            rcases y₂ with y | ⟨e₂, b₂⟩
            · obtain ⟨_, hy_inc⟩ := hadm₂.2.2.2.2
              set φ₁ := Function.update φ e₁ (some (u₀, y)) with hφ₁_def
              have hφ_inv : φ = Function.update φ₁ e₁ (some (u₀, v)) := by
                ext e; by_cases h : e = e₁ <;> simp [hφ₁_def, h, hφe₁]
              rw [show (augmentPath φ (Sum.inl v :: Sum.inr (e₁, true) :: Sum.inl y :: ys₂)).1
                  = (augmentPath φ₁ (Sum.inl y :: ys₂)).1 by simp [augmentPath, hφe₁, hφ₁_def]]
              have hnot_et : Sum.inr (e₁, true) ∉ Sum.inl y :: ys₂ := htail₂.notMem_tail hadm₂
              obtain ⟨hsupp', hbal', hrev'⟩ := ih (φ := φ₁)
                (by simp only [List.length_cons] at hlen ⊢; omega) ⟨ys₂, rfl⟩
                (validSupport_update hsupp he₁ hu₀_inc hy_inc)
                (htail₂.mono fun a _ b hb hab ↦ by
                  rw [hφ_inv] at hab
                  rcases resAdj_update_cases hab with h1 | ⟨_, _, hs, hc⟩ | ⟨hn, _⟩
                  · exact h1
                  · cases hs; rcases hc with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, hnone⟩
                    · exact ⟨y, by simp [hφ₁_def]⟩
                    · exact False.elim (hnot_et hb)
                    · simp [hφ₁_def] at hnone
                  · cases hn)
              refine ⟨hsupp', fun z ↦ ?_, fun a b hab ↦ (hrev' a b hab).elim (fun hab₁ ↦ ?_) Or.inr⟩
              · have hb1 := netVert_update_eq (H := H) (φ := φ) he₁ (some (u₀, y)) z
                rw [← hφ₁_def, hφe₁] at hb1; simp only [vertPairTerm_some] at hb1
                rw [hbal' z, hb1]; split_ifs <;> omega
              · rcases resAdj_update_cases hab₁ with h0 | ⟨_, _, hs, hc⟩ | ⟨hn, _⟩
                · exact Or.inl h0
                · cases hs; rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, hnone⟩
                  · exact Or.inl ⟨v, hφe₁⟩
                  · exact Or.inr ⟨hadm₂.2.1, hadm₂.1, hadm₂.2.2.2.1.symm⟩
                  · rw [hφe₁] at hnone; cases hnone
                · cases hn
            · cases b₂
              · rcases hadm₂.2.2.2.2 with ⟨rfl, _, _, _⟩
                cases htail₂ with
                | @cons _ y₃ _ ys₃ hadm₃ htail₃ =>
                  rcases y₃ with u | ⟨e₃, b₃⟩
                  · rcases hadm₃.2.2.2.2 with ⟨w₀, hφe₁'⟩
                    have hpair : u₀ = u ∧ v = w₀ := by
                      rw [hφe₁] at hφe₁'; cases hφe₁'; exact ⟨rfl, rfl⟩
                    rcases hpair with ⟨hu₀, hv₀⟩; subst hu₀; subst hv₀
                    set φ₁ := Function.update φ e₁ none with hφ₁_def
                    rw [show (augmentPath φ (Sum.inl v :: Sum.inr (e₁, true) ::
                        Sum.inr (e₁, false) :: Sum.inl u₀ :: ys₃)).1 =
                        (augmentPath φ₁ (Sum.inl u₀ :: ys₃)).1 by simp [augmentPath, hφ₁_def]]
                    have hnot_et : Sum.inr (e₁, true) ∉ Sum.inl u₀ :: ys₃ := fun h ↦
                      (htail₃.cons hadm₃).notMem_tail hadm₂ (List.mem_cons_of_mem _ h)
                    have hnot_ef : Sum.inr (e₁, false) ∉ Sum.inl u₀ :: ys₃ :=
                      htail₃.notMem_tail hadm₃
                    obtain ⟨hsupp', hbal', hrev'⟩ := ih (φ := φ₁)
                      (by simp only [List.length_cons] at hlen ⊢; omega) ⟨ys₃, rfl⟩
                      (fun e p hep ↦ by
                        by_cases hee : e = e₁
                        · subst hee; simp [hφ₁_def] at hep
                        · exact hsupp e p (by simpa [hφ₁_def, hee] using hep))
                      (htail₃.mono fun a ha b hb hab ↦ (resAdj_update_notMem
                        (fun h ↦ hnot_ef (h ▸ ha)) (fun h ↦ hnot_et (h ▸ ha))
                        (fun h ↦ hnot_ef (h ▸ hb)) (fun h ↦ hnot_et (h ▸ hb))).mpr hab)
                    refine ⟨hsupp', fun z ↦ ?_,
                      fun a b hab ↦ (hrev' a b hab).elim (fun hab₁ ↦ ?_) Or.inr⟩
                    · have hb1 := netVert_update_eq (H := H) (φ := φ) he₁ none z
                      rw [← hφ₁_def, hφe₁] at hb1
                      simp only [vertPairTerm_none, vertPairTerm_some] at hb1
                      rw [hbal' z, hb1]; split_ifs <;> omega
                    · rcases resAdj_update_cases hab₁ with h0 | ⟨_, _, hs, _⟩ | ⟨_, rfl, rfl⟩
                      · exact Or.inl h0
                      · cases hs
                      · exact Or.inr ⟨hadm₂.2.1, hadm₂.1, hadm₂.2.2.2.1.symm⟩
                  · cases b₃
                    · exact False.elim hadm₃.2.2.2.2
                    · rcases hadm₃.2.2.2.2 with ⟨_, _, _, hnone⟩
                      rw [hφe₁] at hnone; cases hnone
              · exact False.elim hadm₂.2.2.2.2

private lemma augmentPath_flow_step [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {S T : Finset V} {vis : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    {φ : E → Option (V × V)} {P : List (RoutingNode V E)} {vs vt : V}
    (hφ : H.IsHyperFlow S T φ) (hST : Disjoint S T)
    (hvs : vs ∈ S ∩ H.activeVerts) (hvt : vt ∈ T ∩ H.activeVerts)
    (hP : ∃ tail, P = Sum.inl vs :: tail)
    (hchain : IsAdmChain H vis dist D φ P (Sum.inl vt)) :
    let φ' := (augmentPath φ P).1
    H.IsHyperFlow S T φ' ∧ H.hyperFlowVal S φ' = H.hyperFlowVal S φ + 1 ∧
      ∀ a b, H.ResAdj φ' a b → H.ResAdj φ a b ∨ (a ∈ vis ∧ b ∈ vis ∧ dist b + 1 = dist a) := by
  obtain ⟨hsupp', hbal', hrev'⟩ := augmentPath_spec le_rfl hP hφ.1 hchain
  set φ' := (augmentPath φ P).1
  have hvsS : vs ∈ S := (Finset.mem_inter.mp hvs).1
  have hvsV : vs ∈ H.verts := H.activeVerts_subset_verts (Finset.mem_inter.mp hvs).2
  have hvtT : vt ∈ T := (Finset.mem_inter.mp hvt).1
  have hvt_notS : vt ∉ S := Finset.disjoint_right.mp hST hvtT
  have hflow' : H.IsHyperFlow S T φ' := by
    refine ⟨hsupp', fun z hzV hzS hzT ↦ ?_⟩
    have h1 := hbal' z
    have h2 := hφ.2 z hzV hzS hzT
    have hzv : z ≠ vs := fun h ↦ hzS (h ▸ hvsS)
    have hzt : z ≠ vt := fun h ↦ hzT (h ▸ hvtT)
    simp only [hzv, hzt, ↓reduceIte] at h1
    omega
  have hval' : H.hyperFlowVal S φ' = H.hyperFlowVal S φ + 1 := by
    rw [hyperFlowVal_def, hyperFlowVal_def, hyperFlowNet_def, hyperFlowNet_def,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    set SV := @Finset.filter V (· ∈ S) (Classical.decPred _) H.verts
    have hvs_SV : vs ∈ SV := (@Finset.mem_filter V (· ∈ S) (Classical.decPred _) H.verts vs).mpr
      ⟨hvsV, hvsS⟩
    have hvt_SV : vt ∉ SV := fun h ↦ hvt_notS
      ((@Finset.mem_filter V (· ∈ S) (Classical.decPred _) H.verts vt).mp h).2
    have hcongr : ∑ z ∈ SV, (H.hyperFlowOut φ' z - H.hyperFlowIn φ' z) =
        ∑ z ∈ SV, ((H.hyperFlowOut φ z - H.hyperFlowIn φ z) + if z = vs then 1 else 0) :=
      Finset.sum_congr rfl fun z hz ↦ by
        have hzt : z ≠ vt := fun h ↦ hvt_SV (h ▸ hz)
        have hb := hbal' z; simp only [hzt, ↓reduceIte, sub_zero] at hb; exact hb
    rw [hcongr, Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq', hvs_SV]
  exact ⟨hflow', hval', hrev'⟩

private def CanReachTarget (H : MultiHypergraph V E) (vis targetSet : Finset (RoutingNode V E))
    (dist : RoutingNode V E → ℕ) (D : ℕ) (φ : E → Option (V × V)) (x : RoutingNode V E) : Prop :=
  ∃ t ∈ targetSet, Relation.ReflTransGen (Adm H vis dist D φ) x t

private lemma sum_length_update_cons [DecidableEq V] [DecidableEq E]
    {vis : Finset (RoutingNode V E)} {adj : RoutingNode V E → List (RoutingNode V E)}
    {x y : RoutingNode V E} {ys : List (RoutingNode V E)} (hx : x ∈ vis) (hadj : adj x = y :: ys) :
    ∑ z ∈ vis, (Function.update adj x ys z).length + 1 = ∑ z ∈ vis, (adj z).length := by
  rw [← Finset.add_sum_erase _ _ hx]
  conv_rhs => rw [← Finset.add_sum_erase _ _ hx]
  have her : ∑ z ∈ vis.erase x, (Function.update adj x ys z).length =
      ∑ z ∈ vis.erase x, (adj z).length :=
    Finset.sum_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]
  rw [her, Function.update_self, hadj, List.length_cons]
  omega

private def dfs [DecidableEq V] [DecidableEq E]
    (vis targetSet : Finset (RoutingNode V E)) (dist : RoutingNode V E → ℕ) (D : ℕ)
    (φ : E → Option (V × V)) (x : RoutingNode V E)
    (adj : RoutingNode V E → List (RoutingNode V E)) (budget : ℕ) :
    Option (List (RoutingNode V E)) × (RoutingNode V E → List (RoutingNode V E)) × ℕ × ℕ :=
  if D ≤ dist x then
    if dist x = D ∧ x ∈ targetSet then (some [x], adj, budget, 1) else (none, adj, budget, 1)
  else
    match adj x with
    | [] => (none, adj, budget, 1)
    | y :: ys =>
      match budget with
      | 0 => (none, adj, 0, 1)
      | bud' + 1 =>
        if y ∈ vis ∧ dist y = dist x + 1 ∧ resAdjCheck φ x y = true then
          let r₁ := dfs vis targetSet dist D φ y adj (bud' + 1)
          match r₁.1 with
          | some P => (some (x :: P), r₁.2.1, min (bud' + 1) r₁.2.2.1, 1 + r₁.2.2.2)
          | none =>
            match r₁.2.2.1 with
            | 0 => (none, r₁.2.1, 0, 1 + r₁.2.2.2)
            | b₂ + 1 =>
              let adj₂ := Function.update r₁.2.1 x ys
              let r₂ := dfs vis targetSet dist D φ x adj₂ (min bud' b₂)
              (r₂.1, r₂.2.1, min bud' r₂.2.2.1, 1 + r₁.2.2.2 + r₂.2.2.2)
        else
          let adj₁ := Function.update adj x ys
          let r₁ := dfs vis targetSet dist D φ x adj₁ bud'
          (r₁.1, r₁.2.1, min bud' r₁.2.2.1, 1 + r₁.2.2.2)
termination_by (budget, D - dist x)

private lemma dfs_spec [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {vis targetSet : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    {φ₀ φ : E → Option (V × V)} (htarget : ∀ t ∈ targetSet, t ∈ vis ∧ dist t = D) :
    ∀ (x : RoutingNode V E) (adj : RoutingNode V E → List (RoutingNode V E)) (budget : ℕ),
      x ∈ vis →
      budget = ∑ z ∈ vis, (adj z).length →
      (∀ z ∈ vis, ∀ u ∈ adj z, H.ResAdj φ₀ z u) →
      (∀ z ∈ vis, ∀ u, Adm H vis dist D φ z u → CanReachTarget H vis targetSet dist D φ u →
        u ∈ adj z) →
      let r := dfs vis targetSet dist D φ x adj budget
      r.2.2.1 = ∑ z ∈ vis, (r.2.1 z).length ∧
        r.2.2.1 ≤ budget ∧
        (∀ z, dist z < dist x → r.2.1 z = adj z) ∧
        (∀ z ∈ vis, ∀ u ∈ r.2.1 z, H.ResAdj φ₀ z u) ∧
        (∀ z ∈ vis, ∀ u, Adm H vis dist D φ z u → CanReachTarget H vis targetSet dist D φ u →
          u ∈ r.2.1 z) ∧
        1 ≤ r.2.2.2 ∧
        match r.1 with
        | none => ¬ CanReachTarget H vis targetSet dist D φ x ∧
            r.2.2.2 ≤ 1 + 2 * (budget - r.2.2.1)
        | some P => (∃ tail t, P = x :: tail ∧ t ∈ targetSet ∧ IsAdmChain H vis dist D φ P t) ∧
            r.2.2.2 ≤ 1 + 2 * (D - dist x) + 2 * (budget - r.2.2.1) := by
  intro x adj budget
  fun_induction dfs vis targetSet dist D φ x adj budget with
  | case1 x adj budget hD hdt =>
    intro hx hbud hsub hsound
    dsimp only
    exact ⟨hbud, le_rfl, fun _ _ ↦ rfl, hsub, hsound, le_rfl,
      ⟨[], x, rfl, hdt.2, .single hx⟩, by omega⟩
  | case2 x adj budget hD hdt =>
    intro _ hbud hsub hsound
    dsimp only
    refine ⟨hbud, le_rfl, fun _ _ ↦ rfl, hsub, hsound, le_rfl, fun ⟨t, ht, hrel⟩ ↦ ?_, by omega⟩
    rcases Relation.ReflTransGen.cases_head hrel with rfl | ⟨_, hadm, _⟩
    · exact hdt ⟨(htarget x ht).2, ht⟩
    · have := hadm.2.2.1; omega
  | case3 x adj budget hD hadjx =>
    intro hx hbud hsub hsound
    dsimp only
    refine ⟨hbud, le_rfl, fun _ _ ↦ rfl, hsub, hsound, le_rfl, fun ⟨t, ht, hrel⟩ ↦ ?_, by omega⟩
    rcases Relation.ReflTransGen.cases_head hrel with rfl | ⟨u, hadm, hrest⟩
    · have := (htarget x ht).2; omega
    · have hu := hsound x hx u hadm ⟨t, ht, hrest⟩
      rw [hadjx] at hu; exact List.not_mem_nil hu
  | case4 x adj hD y ys hadjx =>
    intro hx hbud _ _
    have hpos : 1 ≤ ∑ z ∈ vis, (adj z).length :=
      le_trans (by simp [hadjx]) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx)
    omega
  | case5 x adj hD y ys hadjx bud' hy r₁ P hP ih₁ =>
    intro hx hbud hsub hsound
    obtain ⟨hbud₁, hle₁, hpres₁, hsub₁, hsound₁, _, hspec₁⟩ := ih₁ hy.1 hbud hsub hsound
    dsimp only [r₁] at *
    rw [hP] at hspec₁
    rcases hspec₁ with ⟨⟨tail, t, hP_eq, ht, hchain⟩, hw₁⟩
    have hmin_eq : min (bud' + 1) (dfs vis targetSet dist D φ y adj (bud' + 1)).2.2.1 =
        (dfs vis targetSet dist D φ y adj (bud' + 1)).2.2.1 := Nat.min_eq_right hle₁
    have h0_xy : H.ResAdj φ₀ x y := hsub x hx y (by simp [hadjx])
    have hadm_xy : Adm H vis dist D φ x y :=
      ⟨hx, hy.1, by omega, hy.2.1, (resAdjCheck_eq_true_iff h0_xy).mp hy.2.2⟩
    refine ⟨hmin_eq.trans hbud₁, by omega, fun z hz ↦ hpres₁ z (by omega), hsub₁, hsound₁,
      by omega, ⟨P, t, rfl, ht, hP_eq ▸ .cons hadm_xy (hP_eq ▸ hchain)⟩, ?_⟩
    rw [hmin_eq]; have := hy.2.1; omega
  | case6 x adj hD y ys hadjx bud' hy r₁ hnone hb0 ih₁ =>
    intro hx hbud hsub hsound
    obtain ⟨hbud₁, _, hpres₁, _, _, _, _⟩ := ih₁ hy.1 hbud hsub hsound
    dsimp only [r₁] at *
    have hx₁ : (dfs vis targetSet dist D φ y adj (bud' + 1)).2.1 x = y :: ys :=
      (hpres₁ x (by omega)).trans hadjx
    have hpos : 1 ≤ ∑ z ∈ vis, ((dfs vis targetSet dist D φ y adj (bud' + 1)).2.1 z).length :=
      le_trans (by simp [hx₁]) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx)
    omega
  | case7 x adj hD y ys hadjx bud' hy r₁ hnone b₂ hb₂ adj₂ r₂ ih₁ ih₂ =>
    intro hx hbud hsub hsound
    obtain ⟨hbud₁, hle₁, hpres₁, hsub₁, hsound₁, _, hspec₁⟩ := ih₁ hy.1 hbud hsub hsound
    dsimp only [r₁] at hnone hb₂ adj₂ r₂ ih₂ ⊢
    rw [hnone] at hspec₁
    rcases hspec₁ with ⟨hnreach_y, hw₁⟩
    have hx₁ : (dfs vis targetSet dist D φ y adj (bud' + 1)).2.1 x = y :: ys :=
      (hpres₁ x (by omega)).trans hadjx
    have heq₂ := sum_length_update_cons hx hx₁
    have hb₂_le : b₂ ≤ bud' := by omega
    have hmin_b₂ : min bud' b₂ = b₂ := Nat.min_eq_right hb₂_le
    have hbud₂_in : min bud' b₂ = ∑ z ∈ vis, (adj₂ z).length := by
      dsimp only [adj₂, r₁]; rw [hmin_b₂]; omega
    have hsub₂ : ∀ z ∈ vis, ∀ u ∈ adj₂ z, H.ResAdj φ₀ z u := fun z hz u hu ↦ by
      by_cases hzx : z = x
      · subst hzx; simp only [adj₂, Function.update_self] at hu
        exact hsub₁ z hz u (hx₁ ▸ List.mem_cons_of_mem y hu)
      · simp only [adj₂, Function.update_of_ne hzx] at hu; exact hsub₁ z hz u hu
    have hsound₂ : ∀ z ∈ vis, ∀ u, Adm H vis dist D φ z u →
        CanReachTarget H vis targetSet dist D φ u → u ∈ adj₂ z := fun z hz u hadm hcr ↦ by
      by_cases hzx : z = x
      · subst hzx; simp only [adj₂, Function.update_self]
        have hm := hsound₁ z hz u hadm hcr; rw [hx₁] at hm
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact False.elim (hnreach_y hcr)
        · exact hmem
      · simp only [adj₂, Function.update_of_ne hzx]; exact hsound₁ z hz u hadm hcr
    obtain ⟨hbud₂, hle₂, hpres₂, hsub₃, hsound₃, _, hspec₂⟩ := ih₂ hx hbud₂_in hsub₂ hsound₂
    dsimp only [r₂] at *
    have hmin_r₂ : min bud' (dfs vis targetSet dist D φ x adj₂ (min bud' b₂)).2.2.1 =
        (dfs vis targetSet dist D φ x adj₂ (min bud' b₂)).2.2.1 := Nat.min_eq_right (by omega)
    refine ⟨hmin_r₂.trans hbud₂, by omega,
      fun z hz ↦ ((hpres₂ z hz).trans
        (Function.update_of_ne (fun h ↦ by subst h; omega) _ _)).trans
        (hpres₁ z (by have := hy.2.1; omega)), hsub₃, hsound₃, by omega, ?_⟩
    rw [hmin_r₂]
    cases hr₂ : (dfs vis targetSet dist D φ x adj₂ (min bud' b₂)).1 with
    | none => rw [hr₂] at hspec₂; exact ⟨hspec₂.1, by omega⟩
    | some P => rw [hr₂] at hspec₂; exact ⟨hspec₂.1, by omega⟩
  | case8 x adj hD y ys hadjx bud' hy adj₁ r₁ ih₁ =>
    intro hx hbud hsub hsound
    have heq₁ := sum_length_update_cons hx hadjx
    have hbud₁_in : bud' = ∑ z ∈ vis, (adj₁ z).length := by dsimp only [adj₁]; omega
    have hsub₁ : ∀ z ∈ vis, ∀ u ∈ adj₁ z, H.ResAdj φ₀ z u := fun z hz u hu ↦ by
      by_cases hzx : z = x
      · subst hzx; simp only [adj₁, Function.update_self] at hu
        exact hsub z hz u (hadjx ▸ List.mem_cons_of_mem y hu)
      · simp only [adj₁, Function.update_of_ne hzx] at hu; exact hsub z hz u hu
    have hnot_adm : ¬ Adm H vis dist D φ x y := fun hadm ↦
      hy ⟨hadm.2.1, hadm.2.2.2.1,
        (resAdjCheck_eq_true_iff (hsub x hx y (by simp [hadjx]))).mpr hadm.2.2.2.2⟩
    have hsound₁ : ∀ z ∈ vis, ∀ u, Adm H vis dist D φ z u →
        CanReachTarget H vis targetSet dist D φ u → u ∈ adj₁ z := fun z hz u hadm hcr ↦ by
      by_cases hzx : z = x
      · subst hzx; simp only [adj₁, Function.update_self]
        have hm := hsound z hz u hadm hcr; rw [hadjx] at hm
        rcases List.mem_cons.mp hm with rfl | hmem
        · exact False.elim (hnot_adm hadm)
        · exact hmem
      · simp only [adj₁, Function.update_of_ne hzx]; exact hsound z hz u hadm hcr
    obtain ⟨hbud₂, hle₂, hpres₁, hsub₂, hsound₂, _, hspec₁⟩ := ih₁ hx hbud₁_in hsub₁ hsound₁
    dsimp only [r₁] at *
    have hmin_r₁ : min bud' (dfs vis targetSet dist D φ x adj₁ bud').2.2.1 =
        (dfs vis targetSet dist D φ x adj₁ bud').2.2.1 := Nat.min_eq_right hle₂
    refine ⟨hmin_r₁.trans hbud₂, by omega,
      fun z hz ↦ (hpres₁ z hz).trans (Function.update_of_ne (fun h ↦ by subst h; omega) _ _),
      hsub₂, hsound₂, by omega, ?_⟩
    rw [hmin_r₁]
    cases hr₁ : (dfs vis targetSet dist D φ x adj₁ bud').1 with
    | none => rw [hr₁] at hspec₁; exact ⟨hspec₁.1, by omega⟩
    | some P => rw [hr₁] at hspec₁; exact ⟨hspec₁.1, by omega⟩

private lemma adm_mono_rev {H : MultiHypergraph V E}
    {vis targetSet : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    {φ φ' : E → Option (V × V)}
    (hrev : ∀ a b, H.ResAdj φ' a b → H.ResAdj φ a b ∨ (a ∈ vis ∧ b ∈ vis ∧ dist b + 1 = dist a)) :
    (∀ a b, Adm H vis dist D φ' a b → Adm H vis dist D φ a b) ∧
      (∀ x, CanReachTarget H vis targetSet dist D φ' x →
        CanReachTarget H vis targetSet dist D φ x) := by
  have hadm : ∀ a b, Adm H vis dist D φ' a b → Adm H vis dist D φ a b := fun a b h ↦ by
    rcases hrev a b h.2.2.2.2 with h0 | ⟨_, _, hd⟩
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h0⟩
    · have := h.2.2.2.1; omega
  have hmono : ∀ {a b}, Relation.ReflTransGen (Adm H vis dist D φ') a b →
      Relation.ReflTransGen (Adm H vis dist D φ) a b := fun hr ↦ by
    induction hr with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.tail (hadm _ _ hxy)
  exact ⟨hadm, fun _ ⟨t, ht, hr⟩ ↦ ⟨t, ht, hmono hr⟩⟩

private noncomputable def phaseLoop [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (vis targetSet : Finset (RoutingNode V E))
    (dist : RoutingNode V E → ℕ) (D : ℕ) :
    List V → (E → Option (V × V)) → (RoutingNode V E → List (RoutingNode V E)) → ℕ → ℕ →
      (E → Option (V × V)) × ℕ
  | [], φ, _, _, _ => (φ, 1)
  | _, φ, _, _, 0 => (φ, 1)
  | vs :: rest, φ, adj, budget, remAug + 1 =>
    let r := dfs vis targetSet dist D φ (Sum.inl vs) adj budget
    match r.1 with
    | none =>
      let res := H.phaseLoop vis targetSet dist D rest φ r.2.1 r.2.2.1 (remAug + 1)
      (res.1, 1 + r.2.2.2 + res.2)
    | some P =>
      let aug := augmentPath φ P
      let res := H.phaseLoop vis targetSet dist D (vs :: rest) aug.1 r.2.1 r.2.2.1 remAug
      (res.1, 1 + r.2.2.2 + aug.2 + res.2)
termination_by srcs _ _ _ remAug => (remAug, srcs.length)

private lemma phaseLoop_spec [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {S T : Finset V} (hST : Disjoint S T) {φ₀ : E → Option (V × V)}
    {vis targetSet : Finset (RoutingNode V E)} {dist : RoutingNode V E → ℕ} {D : ℕ}
    (h1D : 1 ≤ D)
    (htarget : ∀ t ∈ targetSet, t ∈ vis ∧ dist t = D ∧ ∃ vt ∈ T ∩ H.activeVerts, t = Sum.inl vt)
    (hL0 : ∀ v ∈ S ∩ H.activeVerts, Sum.inl v ∈ vis ∧ dist (Sum.inl v) = 0) :
    ∀ (srcs : List V) (φ : E → Option (V × V))
      (adj : RoutingNode V E → List (RoutingNode V E)) (budget remAug : ℕ),
      budget = ∑ z ∈ vis, (adj z).length →
      H.IsHyperFlow S T φ →
      0 ≤ H.hyperFlowVal S φ →
      (H.reprSize : ℤ) < H.hyperFlowVal S φ + (remAug : ℤ) →
      (∀ v ∈ srcs, v ∈ S ∩ H.activeVerts) →
      (∀ v ∈ S ∩ H.activeVerts, v ∉ srcs →
        ¬ CanReachTarget H vis targetSet dist D φ (Sum.inl v)) →
      (∀ a b, H.ResAdj φ a b → H.ResAdj φ₀ a b ∨ (a ∈ vis ∧ b ∈ vis ∧ dist b + 1 = dist a)) →
      (∀ z ∈ vis, ∀ u ∈ adj z, H.ResAdj φ₀ z u) →
      (∀ z ∈ vis, ∀ u, Adm H vis dist D φ z u → CanReachTarget H vis targetSet dist D φ u →
        u ∈ adj z) →
      let res := H.phaseLoop vis targetSet dist D srcs φ adj budget remAug
      H.IsHyperFlow S T res.1 ∧
        H.hyperFlowVal S φ ≤ H.hyperFlowVal S res.1 ∧
        (∀ v ∈ S ∩ H.activeVerts,
          ¬ CanReachTarget H vis targetSet dist D res.1 (Sum.inl v)) ∧
        (∀ a b, H.ResAdj res.1 a b →
          H.ResAdj φ₀ a b ∨ (a ∈ vis ∧ b ∈ vis ∧ dist b + 1 = dist a)) ∧
        1 ≤ res.2 ∧
        res.2 ≤ 1 + 2 * srcs.length + 2 * budget +
          ((H.hyperFlowVal S res.1 - H.hyperFlowVal S φ).toNat) * (3 * D + 3) := by
  have ht_basic : ∀ t ∈ targetSet, t ∈ vis ∧ dist t = D :=
    fun t ht ↦ ⟨(htarget t ht).1, (htarget t ht).2.1⟩
  intro srcs φ adj budget remAug
  fun_induction H.phaseLoop vis targetSet dist D srcs φ adj budget remAug with
  | case1 φ adj budget remAug =>
    intro _ hφ _ _ _ hexh hrev₀ _ _
    exact ⟨hφ, le_rfl, fun v hv ↦ hexh v hv List.not_mem_nil, hrev₀, le_rfl, by simp⟩
  | case2 vs rest φ adj budget =>
    intro _ hφ _ hrem _ _ _ _ _
    have hle := hyperFlowVal_le_reprSize hφ; omega
  | case3 vs rest φ adj budget remAug r hnone res ih =>
    intro hbud hφ hnn hrem hsrcs hexh hrev₀ hsub hsound
    have hvs_mem := hsrcs vs List.mem_cons_self
    obtain ⟨hbud₁, hle₁, _, hsub₁, hsound₁, _, hspec⟩ :=
      dfs_spec ht_basic (Sum.inl vs) adj budget (hL0 vs hvs_mem).1 hbud hsub hsound
    dsimp only [r, res] at *
    rw [hnone] at hspec
    rcases hspec with ⟨hnreach_vs, hw₁⟩
    obtain ⟨hφ₂, hval₂, hexh₂, hrev₂, _, hw₂⟩ := ih hbud₁ hφ hnn hrem
      (fun v hv ↦ hsrcs v (List.mem_cons_of_mem _ hv))
      (fun v hv hvn ↦ by
        by_cases hvv : v = vs
        · exact hvv ▸ hnreach_vs
        · exact hexh v hv fun hm ↦ (List.mem_cons.mp hm).elim hvv hvn)
      hrev₀ hsub₁ hsound₁
    refine ⟨hφ₂, hval₂, hexh₂, hrev₂, by omega, ?_⟩
    simp only [List.length_cons] at hw₂ ⊢; omega
  | case4 vs rest φ adj budget remAug r P hsome aug res ih =>
    intro hbud hφ hnn hrem hsrcs hexh hrev₀ hsub hsound
    have hvs_mem : vs ∈ S ∩ H.activeVerts := hsrcs vs List.mem_cons_self
    obtain ⟨hvs_vis, hd_vs⟩ := hL0 vs hvs_mem
    obtain ⟨hbud₁, hle₁, _, hsub₁, hsound₁, _, hspec⟩ :=
      dfs_spec ht_basic (Sum.inl vs) adj budget hvs_vis hbud hsub hsound
    dsimp only [r, res] at *
    rw [hsome] at hspec
    rcases hspec with ⟨⟨tail, t, hP_eq, ht, hchain⟩, hw₁⟩
    obtain ⟨_, hdt, vt, hvt, rfl⟩ := htarget t ht
    have hlen_P : P.length = D + 1 := by have h := hchain.length_eq hP_eq; omega
    have hw_aug : aug.2 ≤ D + 1 := by
      have hw := (augmentPath_work_le φ P).2
      rw [hlen_P, max_eq_right (by omega)] at hw; exact hw
    obtain ⟨hφ₁, hval₁, hrev_step⟩ := augmentPath_flow_step hφ hST hvs_mem hvt ⟨tail, hP_eq⟩ hchain
    have hval₁' : H.hyperFlowVal S aug.1 = H.hyperFlowVal S φ + 1 := hval₁
    obtain ⟨hadm_rev, hcr_rev⟩ := adm_mono_rev (targetSet := targetSet) (D := D) hrev_step
    obtain ⟨hφ₂, hval₂, hexh₂, hrev₂, _, hw₂⟩ := ih hbud₁ hφ₁ (by omega) (by omega) hsrcs
      (fun v hv hvn hcr ↦ hexh v hv hvn (hcr_rev _ hcr))
      (fun a b hab ↦ (hrev_step a b hab).elim (fun h ↦ hrev₀ a b h) Or.inr)
      hsub₁
      (fun z hz u hadm hcr ↦ hsound₁ z hz u (hadm_rev z u hadm) (hcr_rev u hcr))
    have hK : (H.hyperFlowVal S
        (H.phaseLoop vis targetSet dist D (vs :: rest) aug.1
          (dfs vis targetSet dist D φ (Sum.inl vs) adj budget).2.1
          (dfs vis targetSet dist D φ (Sum.inl vs) adj budget).2.2.1 remAug).1 -
        H.hyperFlowVal S φ).toNat =
      (H.hyperFlowVal S
        (H.phaseLoop vis targetSet dist D (vs :: rest) aug.1
          (dfs vis targetSet dist D φ (Sum.inl vs) adj budget).2.1
          (dfs vis targetSet dist D φ (Sum.inl vs) adj budget).2.2.1 remAug).1 -
        H.hyperFlowVal S aug.1).toNat + 1 := by omega
    refine ⟨hφ₂, by omega, hexh₂, hrev₂, by omega, ?_⟩
    rw [hd_vs, Nat.sub_zero] at hw₁
    rw [hK, Nat.add_mul, one_mul]; omega

private lemma blocking_dist_gt [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {S T : Finset V}
    {φ₀ φ' : E → Option (V × V)} {vis : Finset (RoutingNode V E)}
    {dist : RoutingNode V E → ℕ} {D : ℕ}
    (hL0 : ∀ s ∈ (S ∩ H.activeVerts).image (Sum.inl : V → RoutingNode V E),
      s ∈ vis ∧ dist s = 0)
    (hclosed₀ : ∀ x ∈ vis, ∀ y, H.ResAdj φ₀ x y → y ∈ vis ∧ dist y ≤ dist x + 1)
    (hD_le : ∀ t ∈ ((T ∩ H.activeVerts).image Sum.inl) ∩ vis, D ≤ dist t)
    (hrev : ∀ a b, H.ResAdj φ' a b → H.ResAdj φ₀ a b ∨ (a ∈ vis ∧ b ∈ vis ∧ dist b + 1 = dist a))
    (hexh : ∀ vs ∈ S ∩ H.activeVerts,
      ¬ CanReachTarget H vis ((((T ∩ H.activeVerts).image Sum.inl) ∩ vis).filter
          fun x ↦ dist x = D) dist D φ' (Sum.inl vs)) :
    ∀ t ∈ (T ∩ H.activeVerts).image (Sum.inl : V → RoutingNode V E), ∀ m,
      ReachIn (H.ResAdj φ') ((S ∩ H.activeVerts).image Sum.inl) t m → D + 1 ≤ m := by
  set L₀ : Finset (RoutingNode V E) := (S ∩ H.activeVerts).image Sum.inl
  set T_vis := ((T ∩ H.activeVerts).image Sum.inl) ∩ vis
  have hclosed' : ∀ x ∈ vis, ∀ y, H.ResAdj φ' x y → y ∈ vis ∧ dist y ≤ dist x + 1 :=
    fun x hx y hxy ↦ (hrev x y hxy).elim (hclosed₀ x hx y) fun ⟨_, hyv, hd⟩ ↦ ⟨hyv, by omega⟩
  have hadm_chain : ∀ {m y}, m ≤ D → ReachIn (H.ResAdj φ') L₀ y m → dist y = m →
      ∃ s ∈ L₀, Relation.ReflTransGen (Adm H vis dist D φ') s y := by
    intro m; induction m with
    | zero => intro y _ hy _; exact ⟨y, hy, .refl⟩
    | succ m ih =>
      intro y hm ⟨x, hxm, hxy⟩ hdy
      obtain ⟨hxv, hdx⟩ := reachIn_mem_vis_and_dist_le hL0 hclosed' hxm
      obtain ⟨hyv, hstep⟩ := hclosed' x hxv y hxy
      obtain ⟨s, hs, hsx⟩ := ih (by omega) hxm (by omega)
      exact ⟨s, hs, hsx.tail ⟨hxv, hyv, by omega, by omega, hxy⟩⟩
  intro t ht m hm
  obtain ⟨htv, hdt_le⟩ := reachIn_mem_vis_and_dist_le hL0 hclosed' hm
  have hD_t : D ≤ dist t := hD_le t (Finset.mem_inter.mpr ⟨ht, htv⟩)
  by_contra hlt
  have hdt_eq : dist t = D := by omega
  obtain ⟨s, hsL₀, hst⟩ := hadm_chain (by omega) hm (by omega)
  rcases Finset.mem_image.mp hsL₀ with ⟨vs, hvs, rfl⟩
  exact hexh vs hvs ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨ht, htv⟩, hdt_eq⟩, hst⟩

private noncomputable def dinicPhases [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (S T : Finset V)
    (φ : E → Option (V × V)) (fuel : ℕ) :
    (E → Option (V × V)) × Finset V × ℕ :=
  let b := H.bfs S φ
  let vis := b.1
  let dist := b.2.1
  let T_vis := ((T ∩ H.activeVerts).image Sum.inl) ∩ vis
  if hT : T_vis.Nonempty then
    match fuel with
    | 0 => (φ, H.residualCut S φ, 1 + b.2.2)
    | fuel' + 1 =>
      let D := (T_vis.image dist).min' (hT.image dist)
      let targetSet := T_vis.filter fun x ↦ dist x = D
      let adj₀ : RoutingNode V E → List (RoutingNode V E) :=
        fun x ↦ if x ∈ vis then H.resOut φ x else []
      let bud₀ := ∑ z ∈ vis, (adj₀ z).length
      let wInit := 1 + #T_vis + ∑ x ∈ vis, (1 + (H.resOut φ x).length)
      let ph := H.phaseLoop vis targetSet dist D
        (S ∩ H.activeVerts).toList φ adj₀ bud₀ (H.reprSize + 1)
      let recRes := H.dinicPhases S T ph.1 fuel'
      (recRes.1, recRes.2.1, b.2.2 + wInit + ph.2 + recRes.2.2)
  else
    (φ, H.residualCut S φ, 1 + b.2.2 + #(T ∩ H.activeVerts))

private lemma dinicPhases_spec [DecidableEq V] [DecidableEq E] {H : MultiHypergraph V E}
    {S T : Finset V} (hST : Disjoint S T) :
    ∀ (fuel lb : ℕ) (φ : E → Option (V × V)),
      lb + fuel = 3 * #H.verts →
      H.IsHyperFlow S T φ →
      0 ≤ H.hyperFlowVal S φ →
      (∀ t ∈ (T ∩ H.activeVerts).image (Sum.inl : V → RoutingNode V E), ∀ m,
        ReachIn (H.ResAdj φ) ((S ∩ H.activeVerts).image Sum.inl) t m → lb ≤ m) →
      let r := H.dinicPhases S T φ fuel
      H.IsHyperFlow S T r.1 ∧
        H.hyperFlowVal S φ ≤ H.hyperFlowVal S r.1 ∧
        r.2.1 = H.residualCut S r.1 ∧
        (∀ s ∈ S ∩ H.activeVerts, ∀ t ∈ T ∩ H.activeVerts,
          ¬ Relation.ReflTransGen (H.ResAdj r.1) (Sum.inl s) (Sum.inl t)) ∧
        1 ≤ r.2.2 ∧
        r.2.2 ≤ (3 + 12 * H.reprSize) + fuel * (4 + 34 * H.reprSize) +
          ((H.hyperFlowVal S r.1 - H.hyperFlowVal S φ).toNat) * (9 * #H.verts) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lb φ hsum hφ _ hlb
    dsimp only [dinicPhases]
    obtain ⟨hVR, hL0, hvis_iff, hreach, hclosed⟩ := bfs_spec hφ
    split_ifs with hT
    · rcases hT with ⟨x₀, hx₀⟩
      rcases Finset.mem_inter.mp hx₀ with ⟨hx₀_T, hx₀_vis⟩
      rcases Finset.mem_image.mp hx₀_T with ⟨vt, hvt, rfl⟩
      obtain ⟨_, hd_lt⟩ := dist_lt_three_mul_card_verts hST hVR hL0 hreach hclosed hvt hx₀_vis
      have hd_lb := hlb (Sum.inl vt) hx₀_T ((H.bfs S φ).2.1 (Sum.inl vt)) (hreach _ hx₀_vis)
      omega
    · dsimp only
      obtain ⟨hb1, hb2⟩ := H.bfs_work_bounds S φ
      have hcardT : #(T ∩ H.activeVerts) ≤ H.reprSize :=
        (Finset.card_le_card Finset.inter_subset_right).trans H.card_activeVerts_le_reprSize
      refine ⟨hφ, le_rfl, rfl, fun s hs t ht hrel ↦ hT ⟨Sum.inl t, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ ht, (hvis_iff _).mpr ⟨Sum.inl s,
          Finset.mem_image_of_mem _ hs, hrel⟩⟩⟩, by omega, by simp; omega⟩
  | succ fuel' ih =>
    intro lb φ hsum hφ hnn hlb
    dsimp only [dinicPhases]
    obtain ⟨hVR, hL0, hvis_iff, hreach, hclosed⟩ := bfs_spec hφ
    obtain ⟨hb1, hb2⟩ := H.bfs_work_bounds S φ
    by_cases hT : (((T ∩ H.activeVerts).image Sum.inl) ∩ (H.bfs S φ).1).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hT)]
      set b := H.bfs S φ
      set vis := b.1
      set dist := b.2.1
      set T_vis := ((T ∩ H.activeVerts).image Sum.inl) ∩ vis
      set D := (T_vis.image dist).min' (hT.image dist) with hD_def
      set targetSet := T_vis.filter fun x ↦ dist x = D
      set adj₀ : RoutingNode V E → List (RoutingNode V E) :=
        fun x ↦ if x ∈ vis then H.resOut φ x else []
      set bud₀ := ∑ z ∈ vis, (adj₀ z).length
      obtain ⟨x_min, hx_min, hD_eq⟩ := Finset.mem_image.mp (Finset.min'_mem (T_vis.image dist) _)
      rw [← hD_def] at hD_eq
      rcases Finset.mem_inter.mp hx_min with ⟨hx_minT, hx_minV⟩
      rcases Finset.mem_image.mp hx_minT with ⟨vt₀, hvt₀, rfl⟩
      obtain ⟨h1D_raw, hD_lt_raw⟩ :=
        dist_lt_three_mul_card_verts hST hVR hL0 hreach hclosed hvt₀ hx_minV
      have h1D : 1 ≤ D := hD_eq ▸ h1D_raw
      have hD_lt : D < 3 * #H.verts := hD_eq ▸ hD_lt_raw
      have hlb_D : lb ≤ D := hD_eq ▸ hlb (Sum.inl vt₀) hx_minT _ (hreach _ hx_minV)
      have hD_le : ∀ t ∈ T_vis, D ≤ dist t :=
        fun t ht ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem dist ht)
      have htarget : ∀ t ∈ targetSet,
          t ∈ vis ∧ dist t = D ∧ ∃ vt ∈ T ∩ H.activeVerts, t = Sum.inl vt := fun t ht ↦ by
        rcases Finset.mem_filter.mp ht with ⟨ht_Tv, hdt⟩
        rcases Finset.mem_inter.mp ht_Tv with ⟨ht_img, htv⟩
        rcases Finset.mem_image.mp ht_img with ⟨vt, hvt, rfl⟩
        exact ⟨htv, hdt, vt, hvt, rfl⟩
      have hL0_v : ∀ v ∈ S ∩ H.activeVerts, Sum.inl v ∈ vis ∧ dist (Sum.inl v) = 0 :=
        fun v hv ↦ hL0 (Sum.inl v) (Finset.mem_image_of_mem _ hv)
      have hrem₀ : (H.reprSize : ℤ) < H.hyperFlowVal S φ + ((H.reprSize + 1 : ℕ) : ℤ) := by omega
      obtain ⟨hφ₁, hval₁, hexh₁, hrev₁, hph1, hph2⟩ := phaseLoop_spec (φ₀ := φ) hST h1D htarget
        hL0_v (S ∩ H.activeVerts).toList φ adj₀ bud₀ (H.reprSize + 1) rfl hφ hnn hrem₀
        (fun v hv ↦ Finset.mem_toList.mp hv)
        (fun v hv hvn ↦ False.elim (hvn (Finset.mem_toList.mpr hv)))
        (fun _ _ h ↦ Or.inl h)
        (fun z hz u hu ↦ by
          simp only [adj₀, hz, ↓reduceIte] at hu; exact (mem_resOut_iff hφ.1 z u).mp hu)
        (fun z hz u hadm _ ↦ by
          simp only [adj₀, hz, ↓reduceIte]; exact (mem_resOut_iff hφ.1 z u).mpr hadm.2.2.2.2)
      have hnext_lb : ∀ t ∈ (T ∩ H.activeVerts).image (Sum.inl : V → RoutingNode V E), ∀ m,
          ReachIn (H.ResAdj _) ((S ∩ H.activeVerts).image Sum.inl) t m → D + 1 ≤ m :=
        blocking_dist_gt hL0 hclosed hD_le hrev₁ hexh₁
      obtain ⟨hφ₂, hval₂, hcut₂, hunreach₂, hrec1, hrec2⟩ := ih (lb + 1) _ (by omega) hφ₁
        (by omega) (fun t ht m hm ↦ le_trans (by omega : lb + 1 ≤ D + 1) (hnext_lb t ht m hm))
      have hTv_le : #T_vis ≤ 3 * H.reprSize :=
        ((Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_card hVR)).trans
          H.card_routingNodes_le
      have hvis_sum : ∑ x ∈ vis, (1 + (H.resOut φ x).length) ≤ 8 * H.reprSize := by
        calc ∑ x ∈ vis, (1 + (H.resOut φ x).length)
          _ ≤ ∑ x ∈ H.routingNodes, (1 + (H.resOut φ x).length) := Finset.sum_le_sum_of_subset hVR
          _ = #H.routingNodes + ∑ x ∈ H.routingNodes, (H.resOut φ x).length := by
              rw [Finset.sum_add_distrib]; simp
          _ ≤ 8 * H.reprSize := by
              have := H.card_routingNodes_le; have := H.sum_length_resOut_le φ; omega
      have hadj_sum : bud₀ ≤ 5 * H.reprSize := by
        calc bud₀ = ∑ z ∈ vis, (H.resOut φ z).length :=
              Finset.sum_congr rfl fun z hz ↦ by simp [adj₀, hz]
          _ ≤ ∑ z ∈ H.routingNodes, (H.resOut φ z).length := Finset.sum_le_sum_of_subset hVR
          _ ≤ 5 * H.reprSize := H.sum_length_resOut_le φ
      have hS_len : (S ∩ H.activeVerts).toList.length ≤ H.reprSize := by
        rw [Finset.length_toList]
        exact (Finset.card_le_card Finset.inter_subset_right).trans H.card_activeVerts_le_reprSize
      set ph :=
        H.phaseLoop vis targetSet dist D (S ∩ H.activeVerts).toList φ adj₀ bud₀ (H.reprSize + 1)
      set recRes := H.dinicPhases S T ph.1 fuel'
      have hK_split : (H.hyperFlowVal S recRes.1 - H.hyperFlowVal S φ).toNat =
          (H.hyperFlowVal S ph.1 - H.hyperFlowVal S φ).toNat +
            (H.hyperFlowVal S recRes.1 - H.hyperFlowVal S ph.1).toNat := by omega
      have hD_mul : (H.hyperFlowVal S ph.1 - H.hyperFlowVal S φ).toNat * (3 * D + 3) ≤
          (H.hyperFlowVal S ph.1 - H.hyperFlowVal S φ).toNat * (9 * #H.verts) :=
        Nat.mul_le_mul_left _ (by omega)
      dsimp only [recRes, ph, bud₀, adj₀, targetSet, D, T_vis, dist, vis, b] at *
      refine ⟨hφ₂, by omega, hcut₂, hunreach₂, by omega, ?_⟩
      rw [Nat.add_mul fuel' 1 (4 + 34 * H.reprSize), Nat.one_mul, hK_split,
        Nat.add_mul _ _ (9 * #H.verts)]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hT)]
      dsimp only
      have hcardT : #(T ∩ H.activeVerts) ≤ H.reprSize :=
        (Finset.card_le_card Finset.inter_subset_right).trans H.card_activeVerts_le_reprSize
      refine ⟨hφ, le_rfl, rfl, fun s hs t ht hrel ↦ hT ⟨Sum.inl t, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem _ ht, (hvis_iff _).mpr ⟨Sum.inl s,
          Finset.mem_image_of_mem _ hs, hrel⟩⟩⟩, by omega, by simp; omega⟩

private noncomputable def dinicRun [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (S T : Finset V) :
    (E → Option (V × V)) × Finset V × ℕ :=
  if Disjoint S T then
    dinicPhases H S T (fun _ ↦ none) (3 * #H.verts)
  else
    (fun _ ↦ none, S ∩ H.verts, 1)

/-- Explicit universal combinatorial work constant `C = 138` for the Dinic--Even--Tarjan hypergraph
blocking-flow algorithm. -/
@[expose] def dinicWorkConst : ℕ := 138

theorem one_le_dinicWorkConst : 1 ≤ dinicWorkConst := by decide

/-- Maximum `(S, T)`-hyperedge-routing flow computed by Dinic's blocking-flow algorithm on `H`. -/
noncomputable def dinicHyperFlow [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (S T : Finset V) : E → Option (V × V) :=
  (dinicRun H S T).1

/-- Source-minimal minimum `(S, T)`-terminal cut computed by Dinic's blocking-flow algorithm on
`H`. -/
noncomputable def dinicTerminalCut [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (S T : Finset V) : Finset V :=
  (dinicRun H S T).2.1

/-- Total combinatorial step count (`≥ 1`) of `dinicRun H S T` across all layered BFS and
eager-pop DFS blocking-flow phases. -/
noncomputable def terminalCutWork [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (S T : Finset V) : ℕ :=
  (dinicRun H S T).2.2

@[simp] theorem dinicHyperFlow_of_not_disjoint [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {S T : Finset V} (h : ¬ Disjoint S T) :
    H.dinicHyperFlow S T = fun _ ↦ none := by simp [dinicHyperFlow, dinicRun, h]

@[simp] theorem dinicTerminalCut_of_not_disjoint [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {S T : Finset V} (h : ¬ Disjoint S T) :
    H.dinicTerminalCut S T = S ∩ H.verts := by simp [dinicTerminalCut, dinicRun, h]

@[simp] theorem terminalCutWork_of_not_disjoint [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {S T : Finset V} (h : ¬ Disjoint S T) :
    H.terminalCutWork S T = 1 := by simp [terminalCutWork, dinicRun, h]

private lemma dinicRun_spec_of_disjoint [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) {S T : Finset V} (hST : Disjoint S T) :
    H.IsHyperFlow S T (H.dinicHyperFlow S T) ∧
      H.dinicTerminalCut S T = H.residualCut S (H.dinicHyperFlow S T) ∧
      (∀ s ∈ S ∩ H.activeVerts, ∀ t ∈ T ∩ H.activeVerts,
        ¬ Relation.ReflTransGen (H.ResAdj (H.dinicHyperFlow S T)) (Sum.inl s) (Sum.inl t)) ∧
      1 ≤ H.terminalCutWork S T ∧
      H.terminalCutWork S T ≤ 3 + 12 * H.reprSize + 12 * #H.verts +
        111 * (#H.verts * H.reprSize) := by
  have hd_eq : dinicRun H S T = dinicPhases H S T (fun _ ↦ none) (3 * #H.verts) := by
    simp [dinicRun, hST]
  obtain ⟨hφ, _, hcut, hunreach, hw1, hw2⟩ := dinicPhases_spec (H := H) hST (3 * #H.verts) 0
    (fun _ ↦ none) (Nat.zero_add _) (H.isHyperFlow_none S T)
    (by simp) (fun _ _ _ _ ↦ Nat.zero_le _)
  have hval_le : (H.hyperFlowVal S (dinicPhases H S T (fun _ ↦ none) (3 * #H.verts)).1 -
      H.hyperFlowVal S (fun _ ↦ none)).toNat ≤ H.reprSize := by
    have hle := hyperFlowVal_le_reprSize hφ
    rw [hyperFlowVal_none, sub_zero]; omega
  have hmul : (H.hyperFlowVal S (dinicPhases H S T (fun _ ↦ none) (3 * #H.verts)).1 -
      H.hyperFlowVal S (fun _ ↦ none)).toNat * (9 * #H.verts) ≤
      H.reprSize * (9 * #H.verts) := Nat.mul_le_mul_right _ hval_le
  have ht1 : 3 * #H.verts * (4 + 34 * H.reprSize) =
      12 * #H.verts + 102 * (#H.verts * H.reprSize) := by
    calc 3 * #H.verts * (4 + 34 * H.reprSize)
      _ = 3 * #H.verts * 4 + 3 * #H.verts * (34 * H.reprSize) := Nat.mul_add _ _ _
      _ = 12 * #H.verts + 3 * (#H.verts * (34 * H.reprSize)) := by
          rw [Nat.mul_right_comm 3 #H.verts 4, Nat.mul_assoc 3 #H.verts]
      _ = 12 * #H.verts + 102 * (#H.verts * H.reprSize) := by
          rw [Nat.mul_left_comm #H.verts 34 H.reprSize, ← Nat.mul_assoc 3 34]
  have ht2 : H.reprSize * (9 * #H.verts) = 9 * (#H.verts * H.reprSize) := by
    rw [Nat.mul_left_comm H.reprSize 9 #H.verts, Nat.mul_comm H.reprSize #H.verts]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [dinicHyperFlow, hd_eq] using hφ
  · simpa only [dinicTerminalCut, dinicHyperFlow, hd_eq] using hcut
  · simpa only [dinicHyperFlow, hd_eq] using hunreach
  · simpa only [terminalCutWork, hd_eq] using hw1
  · have hw2' : (dinicPhases H S T (fun _ ↦ none) (3 * #H.verts)).2.2 ≤
        3 + 12 * H.reprSize + 12 * #H.verts + 111 * (#H.verts * H.reprSize) := by omega
    simpa only [terminalCutWork, hd_eq] using hw2'

/-- **Correctness of Dinic's hypergraph blocking-flow algorithm.** For any disjoint terminal sets
`S, T` with `S ⊆ H.verts`, `H.dinicTerminalCut S T` equals the unique source-minimal minimum
`(S, T)`-terminal cut under unit weights. -/
theorem dinicTerminalCut_eq_sourceMinimalMinTerminalCut [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    H.dinicTerminalCut S T =
      H.sourceMinimalMinTerminalCut (fun _ ↦ (1 : ℕ)) (fun _ _ ↦ Nat.zero_le _) hST := by
  obtain ⟨hφ, hcut, hunreach, _, _⟩ := dinicRun_spec_of_disjoint H hST
  rw [hcut]
  exact (sourceMinimalMinTerminalCut_eq_of_unreachable hφ hS hST hunreach).2

/-- Strong max-flow min-cut certificate for `dinicHyperFlow` and `dinicTerminalCut`. -/
theorem dinicHyperFlow_spec [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} {S T : Finset V} (hS : S ⊆ H.verts) (hST : Disjoint S T) :
    H.IsHyperFlow S T (H.dinicHyperFlow S T) ∧
      (H.cutCard (H.dinicTerminalCut S T) : ℤ) = H.hyperFlowVal S (H.dinicHyperFlow S T) := by
  obtain ⟨hφ, hcut, hunreach, _, _⟩ := dinicRun_spec_of_disjoint H hST
  rw [hcut]
  exact ⟨hφ, (sourceMinimalMinTerminalCut_eq_of_unreachable hφ hS hST hunreach).1⟩

/-- Every execution of `terminalCutWork` performs at least `1` combinatorial step. -/
theorem one_le_terminalCutWork [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (S T : Finset V) : 1 ≤ H.terminalCutWork S T := by
  by_cases hST : Disjoint S T
  · exact (dinicRun_spec_of_disjoint H hST).2.2.2.1
  · simp [terminalCutWork, dinicRun, hST]

/-- Unconditional `O((1 + n)(1 + p))` combinatorial work bound on `terminalCutWork`. -/
theorem terminalCutWork_le [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) (S T : Finset V) :
    H.terminalCutWork S T ≤ dinicWorkConst * (1 + #H.verts) * (1 + H.reprSize) := by
  have hexp : dinicWorkConst * (1 + #H.verts) * (1 + H.reprSize) =
      138 + 138 * H.reprSize + 138 * #H.verts + 138 * (#H.verts * H.reprSize) := by
    unfold dinicWorkConst
    have h1 : 138 * (1 + #H.verts) = 138 + 138 * #H.verts := by omega
    rw [h1, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc]; omega
  by_cases hST : Disjoint S T
  · have hw := (dinicRun_spec_of_disjoint H hST).2.2.2.2
    omega
  · simp only [terminalCutWork, dinicRun, hST, ↓reduceIte]; omega

/-- **Pure `O(n p)` combinatorial work bound** whenever `H.verts.Nonempty` and `1 ≤ H.reprSize`. -/
theorem terminalCutWork_le_of_one_le_reprSize [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (hV : H.verts.Nonempty) (hp : 1 ≤ H.reprSize)
    (S T : Finset V) :
    H.terminalCutWork S T ≤ dinicWorkConst * #H.verts * H.reprSize := by
  have hn : 1 ≤ #H.verts := Finset.card_pos.mpr hV
  have hn_le : #H.verts ≤ #H.verts * H.reprSize := Nat.le_mul_of_pos_right _ hp
  have hp_le : H.reprSize ≤ #H.verts * H.reprSize := Nat.le_mul_of_pos_left _ hn
  have h1_le : 1 ≤ #H.verts * H.reprSize := le_trans hn hn_le
  by_cases hST : Disjoint S T
  · have hw := (dinicRun_spec_of_disjoint H (S := S) (T := T) hST).2.2.2.2
    unfold dinicWorkConst; rw [Nat.mul_assoc]; omega
  · simp only [terminalCutWork, dinicRun, hST, ↓reduceIte, dinicWorkConst]
    rw [Nat.mul_assoc]; omega

/-- **Pure `O(n p)` combinatorial work bound on connected multi-hypergraphs** with
`2 ≤ #H.verts`. -/
theorem terminalCutWork_le_of_isConnected [DecidableEq V] [DecidableEq E]
    {H : MultiHypergraph V E} (hconn : H.IsConnected) (hV2 : 2 ≤ #H.verts)
    (S T : Finset V) :
    H.terminalCutWork S T ≤ dinicWorkConst * #H.verts * H.reprSize :=
  terminalCutWork_le_of_one_le_reprSize (Finset.card_pos.mp (by omega))
    (H.one_le_reprSize_of_isConnected hconn hV2) S T

end DinicBlockingFlow

/-! ### Concrete non-vacuity and multi-phase rank-3 benchmark witnesses -/

section Witnesses

/-- On `pathThreeWitness` (`0 - 1 - 2`), Dinic's blocking-flow algorithm uniquely selects the
source-minimal minimum `({0}, {2})`-cut `{0}` over `{0, 1}` within the `O(n p)` work bound. -/
theorem pathThreeWitness_dinicTerminalCut :
    pathThreeWitness.dinicTerminalCut {0} {2} = {0} ∧
      pathThreeWitness.cutCard (pathThreeWitness.dinicTerminalCut {0} {2}) = 1 ∧
      pathThreeWitness.terminalCutWork {0} {2} ≤
        dinicWorkConst * #pathThreeWitness.verts * pathThreeWitness.reprSize := by
  have hconn : pathThreeWitness.IsConnected := exists_cut_and_component_witnesses.2.2.2.2.1
  have hcut0 : pathThreeWitness.cutEdges {0} = {0} := by
    ext e; rw [mem_cutEdges_iff]; fin_cases e <;> decide
  have hmin : pathThreeWitness.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) {0} {2} {0} := by
    refine ⟨⟨by decide, by decide, by decide⟩, fun B hB ↦ ?_⟩
    have h0 : (0 : Fin 3) ∈ B := hB.2.1 (by decide)
    have h2 : (2 : Fin 3) ∉ B := Finset.disjoint_right.mp hB.2.2 (by decide)
    rw [cutVal_one_eq_cutCard, cutVal_one_eq_cutCard, cutCard_def, hcut0]
    simp only [Finset.card_singleton, cutCard_def, Finset.one_le_card]
    by_cases h1 : (1 : Fin 3) ∈ B
    · exact ⟨1, mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨1, by decide, h1⟩, ⟨2, by decide, h2⟩⟩⟩
    · exact ⟨0, mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨0, by decide, h0⟩, ⟨1, by decide, h1⟩⟩⟩
  have hd : pathThreeWitness.dinicTerminalCut {0} {2} = {0} := by
    rw [dinicTerminalCut_eq_sourceMinimalMinTerminalCut (by decide) (by decide)]
    exact (sourceMinimalMinTerminalCut_eq_iff (fun _ _ ↦ Nat.zero_le _) (by decide)
      (by decide)).mpr ⟨hmin, fun B hB ↦ hB.1.2.1⟩
  exact ⟨hd, by rw [hd, cutCard_def, hcut0]; rfl,
    terminalCutWork_le_of_isConnected hconn (by decide) {0} {2}⟩

/-- Connected `5`-vertex multi-hypergraph with parallel `2`-edges `e₀ = e₁ = {0, 1}` and rank-`3`
hyperedges `e₂ = {1, 2, 3}`, `e₃ = {2, 3, 4}` (`reprSize = 10`), where `S = {0}` is non-optimal
(`cutCard {0} = 2`), both `{0, 1}` and `{0, 1, 2, 3}` are minimum `({0}, {4})`-cuts of value `1`
separated by non-optimal cuts `{0, 1, 2}` and `{0, 1, 3}` of value `2`, and `dinicTerminalCut`
selects `{0, 1}`. -/
@[expose] def multiPhaseThreeWitness : MultiHypergraph (Fin 5) (Fin 4) where
  verts := Finset.univ
  edges := Finset.univ
  inc e := match e with
    | 0 => {0, 1}
    | 1 => {0, 1}
    | 2 => {1, 2, 3}
    | 3 => {2, 3, 4}
  inc_subset_verts _ _ := Finset.subset_univ _
  inc_eq_empty_of_notMem e he := False.elim (he (Finset.mem_univ e))

@[simp] theorem multiPhaseThreeWitness_verts : multiPhaseThreeWitness.verts = Finset.univ := rfl

@[simp] theorem multiPhaseThreeWitness_edges : multiPhaseThreeWitness.edges = Finset.univ := rfl

@[simp] theorem multiPhaseThreeWitness_reprSize : multiPhaseThreeWitness.reprSize = 10 := by decide

/-- Joint non-vacuity and exact evaluation of `dinicTerminalCut`, `dinicHyperFlow`, `reprSize`,
connectivity, and `O(n p)` work bound on `multiPhaseThreeWitness`. -/
theorem multiPhaseThreeWitness_dinicTerminalCut :
    multiPhaseThreeWitness.IsConnected ∧
      multiPhaseThreeWitness.reprSize = 10 ∧
      multiPhaseThreeWitness.dinicTerminalCut {0} {4} = {0, 1} ∧
      multiPhaseThreeWitness.cutCard (multiPhaseThreeWitness.dinicTerminalCut {0} {4}) = 1 ∧
      multiPhaseThreeWitness.hyperFlowVal {0}
        (multiPhaseThreeWitness.dinicHyperFlow {0} {4}) = 1 ∧
      multiPhaseThreeWitness.terminalCutWork {0} {4} ≤
        dinicWorkConst * #multiPhaseThreeWitness.verts * multiPhaseThreeWitness.reprSize := by
  have h01 : multiPhaseThreeWitness.VertReachable 0 1 :=
    VertReachable.of_mem_inc (e := 0) (Finset.mem_univ _) (by decide) (by decide)
  have h12 : multiPhaseThreeWitness.VertReachable 1 2 :=
    VertReachable.of_mem_inc (e := 2) (Finset.mem_univ _) (by decide) (by decide)
  have h13 : multiPhaseThreeWitness.VertReachable 1 3 :=
    VertReachable.of_mem_inc (e := 2) (Finset.mem_univ _) (by decide) (by decide)
  have h24 : multiPhaseThreeWitness.VertReachable 2 4 :=
    VertReachable.of_mem_inc (e := 3) (Finset.mem_univ _) (by decide) (by decide)
  have h02 := h01.trans h12
  have h03 := h01.trans h13
  have h04 := h02.trans h24
  have hconn : multiPhaseThreeWitness.IsConnected := by
    refine ⟨⟨0, Finset.mem_univ _⟩, fun u _ v _ ↦ ?_⟩
    have hu0 : multiPhaseThreeWitness.VertReachable u 0 := by
      fin_cases u
      · exact VertReachable.refl (H := multiPhaseThreeWitness) (Finset.mem_univ _)
      · exact h01.symm
      · exact h02.symm
      · exact h03.symm
      · exact h04.symm
    have h0v : multiPhaseThreeWitness.VertReachable 0 v := by
      fin_cases v
      · exact VertReachable.refl (H := multiPhaseThreeWitness) (Finset.mem_univ _)
      · exact h01
      · exact h02
      · exact h03
      · exact h04
    exact hu0.trans h0v
  have hrepr : multiPhaseThreeWitness.reprSize = 10 := by decide
  have hcut01 : multiPhaseThreeWitness.cutEdges {0, 1} = {2} := by
    ext e; rw [mem_cutEdges_iff]; fin_cases e <;> decide
  have hge1 : ∀ B : Finset (Fin 5), multiPhaseThreeWitness.IsTerminalCut {0} {4} B →
      1 ≤ multiPhaseThreeWitness.cutCard B := fun B hB ↦ by
    have h0 : (0 : Fin 5) ∈ B := hB.2.1 (by decide)
    have h4 : (4 : Fin 5) ∉ B := Finset.disjoint_right.mp hB.2.2 (by decide)
    rw [cutCard_def, Finset.one_le_card]
    by_cases h1 : (1 : Fin 5) ∈ B
    · by_cases h2 : (2 : Fin 5) ∈ B
      · exact ⟨3, mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨2, by decide, h2⟩, ⟨4, by decide, h4⟩⟩⟩
      · exact ⟨2, mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨1, by decide, h1⟩, ⟨2, by decide, h2⟩⟩⟩
    · exact ⟨0, mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨0, by decide, h0⟩, ⟨1, by decide, h1⟩⟩⟩
  have hcard01 : multiPhaseThreeWitness.cutCard {0, 1} = 1 := by rw [cutCard_def, hcut01]; rfl
  have hmin01 : multiPhaseThreeWitness.IsMinTerminalCut (fun _ ↦ (1 : ℕ)) {0} {4} {0, 1} := by
    refine ⟨⟨by decide, by decide, by decide⟩, fun B hB ↦ ?_⟩
    rw [cutVal_one_eq_cutCard, cutVal_one_eq_cutCard, hcard01]
    exact hge1 B hB
  have hd : multiPhaseThreeWitness.dinicTerminalCut {0} {4} = {0, 1} := by
    rw [dinicTerminalCut_eq_sourceMinimalMinTerminalCut (by decide) (by decide)]
    refine (sourceMinimalMinTerminalCut_eq_iff (fun _ _ ↦ Nat.zero_le _) (by decide)
      (by decide)).mpr ⟨hmin01, fun B hB ↦ ?_⟩
    have hvalB : multiPhaseThreeWitness.cutCard B = 1 := by
      have heq := hB.val_eq hmin01
      rw [cutVal_one_eq_cutCard, cutVal_one_eq_cutCard, hcard01] at heq
      exact heq
    have h0 : (0 : Fin 5) ∈ B := hB.1.2.1 (by decide)
    have h1 : (1 : Fin 5) ∈ B := by
      by_contra h1
      have he0 : (0 : Fin 4) ∈ multiPhaseThreeWitness.cutEdges B :=
        mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨0, by decide, h0⟩, ⟨1, by decide, h1⟩⟩
      have he1 : (1 : Fin 4) ∈ multiPhaseThreeWitness.cutEdges B :=
        mem_cutEdges_iff.mpr ⟨Finset.mem_univ _, ⟨0, by decide, h0⟩, ⟨1, by decide, h1⟩⟩
      have hsub : ({0, 1} : Finset (Fin 4)) ⊆ multiPhaseThreeWitness.cutEdges B := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact he0
        · exact (Finset.mem_singleton.mp hx') ▸ he1
      have h2 := Finset.card_le_card hsub
      rw [← cutCard_def, hvalB] at h2
      exact absurd h2 (by decide)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h0
    · exact (Finset.mem_singleton.mp hx') ▸ h1
  have hflow := (multiPhaseThreeWitness.dinicHyperFlow_spec (S := {0}) (T := {4})
    (by decide) (by decide)).2
  rw [hd, hcard01] at hflow
  exact ⟨hconn, hrepr, hd, by rw [hd, hcard01], by omega,
    terminalCutWork_le_of_isConnected hconn (by decide) {0} {4}⟩

end Witnesses

end MultiHypergraph
