module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sort

/-!
# Finite Rooted Tree Star-vs-Comb Lemma

Under standard Lean axioms, finite tree combinatorics used in the Halin star-vs-comb dichotomy:
pruning a spanning tree of a finite connected graph to a terminal set `X`, and proving that every
finite pruned tree with `(m + 1) ^ K < X.card` contains either an `m`-branch star of internally
`X`-disjoint paths from a center `v` to `m` distinct terminals in `X \ {v}`, or a `K`-tooth comb
connecting `K` distinct terminals along a spine whose internal vertices avoid `X`.

## Main declarations

* `SimpleGraph.treePath`, `SimpleGraph.treePath_isPath`, `SimpleGraph.treePath_eq_of_isPath`
* `SimpleGraph.tree_star_or_comb`
* `SimpleGraph.exists_pruned_subtree`
-/

@[expose] public section

namespace SimpleGraph

section TreeStarComb

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (u v : W) :
    T.Walk u v :=
  (hT.existsUnique_path u v).exists.choose

/-- `treePath hT u v` is a simple path. -/
theorem treePath_isPath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (u v : W) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).exists.choose_spec

/-- Every simple path between `u` and `v` in a tree `T` equals `treePath hT u v`. -/
theorem treePath_eq_of_isPath {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {u v : W} {p : T.Walk u v} (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).unique hp (treePath_isPath hT u v)

private lemma treePath_takeUntil {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree)
    {x₀ u v : W} (hu : u ∈ (treePath hT x₀ v).support) :
    (treePath hT x₀ v).takeUntil u hu = treePath hT x₀ u :=
  treePath_eq_of_isPath hT ((treePath_isPath hT x₀ v).takeUntil hu)

private lemma treePath_concat_of_notMem {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {x₀ u v : W} (huv : T.Adj u v) (hv : v ∉ (treePath hT x₀ u).support) :
    treePath hT x₀ v = (treePath hT x₀ u).concat huv :=
  (treePath_eq_of_isPath hT ((treePath_isPath hT x₀ u).concat hv huv)).symm

/-- For a simple path `p`, `getVert` is injective on `0..p.length`. -/
private lemma getVert_inj_of_isPath {W : Type*} {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : p.IsPath) {a b : ℕ} (ha : a ≤ p.length) (hb : b ≤ p.length)
    (heq : p.getVert a = p.getVert b) : a = b := by
  have hget : ∀ k (hk : k ≤ p.length),
      p.support[k]'(by rw [Walk.length_support]; exact Nat.lt_succ_of_le hk) = p.getVert k :=
    fun k hk ↦ (Walk.getVert_eq_support_getElem p hk).symm
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp
    (show p.support[a]'(by rw [Walk.length_support]; omega) =
        p.support[b]'(by rw [Walk.length_support]; omega) by
      rw [hget a ha, hget b hb]; exact heq)

/-- Every vertex in the support of a walk `p` is `p.getVert t` for some `t ≤ p.length`. -/
private lemma exists_getVert_of_mem_support {W : Type*} {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) {z : W} (hz : z ∈ p.support) :
    ∃ t ≤ p.length, p.getVert t = z := by
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hz
  rw [Walk.length_support] at ht
  refine ⟨t, Nat.lt_succ_iff.mp ht, ?_⟩
  rw [Walk.getVert_eq_support_getElem p (Nat.lt_succ_iff.mp ht)]
  exact hget

private lemma support_takeUntil_congr {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u v w₁ w₂ : W} (p : G.Walk u v) (h₁ : w₁ ∈ p.support) (h₂ : w₂ ∈ p.support)
    (heq : w₁ = w₂) : (p.takeUntil w₁ h₁).support = (p.takeUntil w₂ h₂).support := by
  subst heq; rfl

private lemma length_takeUntil_congr {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u v w₁ w₂ : W} (p : G.Walk u v) (h₁ : w₁ ∈ p.support) (h₂ : w₂ ∈ p.support)
    (heq : w₁ = w₂) : (p.takeUntil w₁ h₁).length = (p.takeUntil w₂ h₂).length := by
  subst heq; rfl

private lemma support_dropUntil_congr {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u v w₁ w₂ : W} (p : G.Walk u v) (h₁ : w₁ ∈ p.support) (h₂ : w₂ ∈ p.support)
    (heq : w₁ = w₂) : (p.dropUntil w₁ h₁).support = (p.dropUntil w₂ h₂).support := by
  subst heq; rfl

private lemma length_takeUntil_getVert {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v : W}
    {p : G.Walk u v} (hp : p.IsPath) {b : ℕ} (hb : b ≤ p.length)
    (hmem : p.getVert b ∈ p.support) :
    (p.takeUntil (p.getVert b) hmem).length = b := by
  have hle : (p.takeUntil (p.getVert b) hmem).length ≤ p.length :=
    Walk.length_takeUntil_le_length p hmem
  have hgv : p.getVert (p.takeUntil (p.getVert b) hmem).length = p.getVert b := by
    have h1 := congrArg (fun w ↦ w.getVert (p.takeUntil (p.getVert b) hmem).length)
      (Walk.take_spec p hmem)
    rw [Walk.getVert_append', ite_eq_left le_rfl, Walk.getVert_length] at h1
    exact h1.symm
  exact getVert_inj_of_isPath hp hle hb hgv

private lemma mem_support_takeUntil_getVert_iff {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u v : W} {p : G.Walk u v} (hp : p.IsPath) {b : ℕ} (hb : b ≤ p.length)
    (hmem : p.getVert b ∈ p.support) {z : W} :
    z ∈ (p.takeUntil (p.getVert b) hmem).support ↔ ∃ t ≤ b, p.getVert t = z := by
  have hlen := length_takeUntil_getVert hp hb hmem
  constructor
  · intro hz
    obtain ⟨t, ht, hgt⟩ := exists_getVert_of_mem_support (p.takeUntil (p.getVert b) hmem) hz
    refine ⟨t, hlen ▸ ht, ?_⟩
    have h1 := congrArg (fun w ↦ w.getVert t) (Walk.take_spec p hmem)
    rw [Walk.getVert_append', ite_eq_left ht] at h1
    exact h1.symm.trans hgt
  · rintro ⟨t, htb, rfl⟩
    have ht : t ≤ (p.takeUntil (p.getVert b) hmem).length := hlen.symm ▸ htb
    have h1 := congrArg (fun w ↦ w.getVert t) (Walk.take_spec p hmem)
    rw [Walk.getVert_append', ite_eq_left ht] at h1
    rw [← h1]
    exact Walk.getVert_mem_support _ t

private lemma mem_support_dropUntil_getVert_iff {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {u v : W} {p : G.Walk u v} (hp : p.IsPath) {a : ℕ} (ha : a ≤ p.length)
    (hmem : p.getVert a ∈ p.support) {z : W} :
    z ∈ (p.dropUntil (p.getVert a) hmem).support ↔
      ∃ t, a ≤ t ∧ t ≤ p.length ∧ p.getVert t = z := by
  have hlen := length_takeUntil_getVert hp ha hmem
  have hlen_add : a + (p.dropUntil (p.getVert a) hmem).length = p.length := by
    have := congrArg Walk.length (Walk.take_spec p hmem)
    rw [Walk.length_append, hlen] at this
    exact this
  have htu_end : (p.takeUntil (p.getVert a) hmem).getVert a = p.getVert a := by
    have h1 := Walk.getVert_length (p.takeUntil (p.getVert a) hmem)
    rwa [hlen] at h1
  constructor
  · intro hz
    obtain ⟨d, hd, hgd⟩ := exists_getVert_of_mem_support (p.dropUntil (p.getVert a) hmem) hz
    refine ⟨a + d, Nat.le_add_right a d, by omega, ?_⟩
    have h1 := congrArg (fun w ↦ w.getVert (a + d)) (Walk.take_spec p hmem)
    rw [Walk.getVert_append', hlen] at h1
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.add_zero, le_rfl, ↓reduceIte] at h1
      rw [Walk.getVert_zero] at hgd
      exact h1.symm.trans (htu_end.trans hgd)
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left] at h1
      exact h1.symm.trans hgd
  · rintro ⟨t, hat, htp, rfl⟩
    have h1 := congrArg (fun w ↦ w.getVert t) (Walk.take_spec p hmem)
    rw [Walk.getVert_append', hlen] at h1
    by_cases hta : t = a
    · subst hta
      exact Walk.start_mem_support _
    · rw [ite_eq_right (by omega)] at h1
      rw [← h1]
      exact Walk.getVert_mem_support _ (t - a)

/-- Slice of a simple path `p` from index `a` to index `b` (`a ≤ b ≤ p.length`). -/
private noncomputable def walkSlice {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) (hp : p.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    G.Walk (p.getVert a) (p.getVert b) := by
  have hvb : p.getVert b ∈ p.support := Walk.getVert_mem_support p b
  have hva : p.getVert a ∈ (p.takeUntil (p.getVert b) hvb).support :=
    (mem_support_takeUntil_getVert_iff hp hb hvb).mpr ⟨a, hab, rfl⟩
  exact (p.takeUntil (p.getVert b) hvb).dropUntil (p.getVert a) hva

private lemma walkSlice_isPath {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) (hp : p.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (walkSlice p hp hab hb).IsPath :=
  (hp.takeUntil _).dropUntil _

private lemma mem_support_walkSlice_iff {W : Type*} [DecidableEq W] {G : SimpleGraph W} {u v : W}
    (p : G.Walk u v) (hp : p.IsPath) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) {z : W} :
    z ∈ (walkSlice p hp hab hb).support ↔ ∃ t, a ≤ t ∧ t ≤ b ∧ p.getVert t = z := by
  have hvb : p.getVert b ∈ p.support := Walk.getVert_mem_support p b
  let q := p.takeUntil (p.getVert b) hvb
  have hq_path : q.IsPath := hp.takeUntil hvb
  have hq_len : q.length = b := length_takeUntil_getVert hp hb hvb
  have hq_gv : ∀ t ≤ b, q.getVert t = p.getVert t := by
    intro t ht
    have h1 := congrArg (fun w ↦ w.getVert t) (Walk.take_spec p hvb)
    rw [Walk.getVert_append', ite_eq_left (hq_len.symm ▸ ht)] at h1
    exact h1
  have ha_q : a ≤ q.length := hq_len.symm ▸ hab
  have hva_eq : q.getVert a = p.getVert a := hq_gv a hab
  have hva : p.getVert a ∈ q.support :=
    (mem_support_takeUntil_getVert_iff hp hb hvb).mpr ⟨a, hab, rfl⟩
  have hqa : q.getVert a ∈ q.support := Walk.getVert_mem_support q a
  have hdrop := mem_support_dropUntil_getVert_iff hq_path ha_q hqa (z := z)
  have hsupp_eq : (walkSlice p hp hab hb).support = (q.dropUntil (q.getVert a) hqa).support :=
    support_dropUntil_congr q hva hqa hva_eq.symm
  rw [hsupp_eq, hdrop, hq_len]
  constructor
  · rintro ⟨t, hat, htb, hgt⟩
    exact ⟨t, hat, htb, (hq_gv t htb).symm.trans hgt⟩
  · rintro ⟨t, hat, htb, hgt⟩
    exact ⟨t, hat, htb, (hq_gv t htb).trans hgt⟩

/-- **Finite Rooted Tree Star-vs-Comb Lemma**: in a finite pruned tree `T` with root `x₀ ∈ X`
and `(m + 1) ^ K < X.card`, either `T` contains an `m`-branch star of internally `X`-disjoint
paths from some `v` to `m` distinct terminals in `X \ {v}`, or `T` contains a `K`-tooth comb
connecting `K` distinct terminals in `X` along a spine whose internal vertices avoid `X`. -/
theorem tree_star_or_comb {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) {X : Finset W} {x₀ : W}
    (hprune : ∀ w : W, ∃ x ∈ X, w ∈ (treePath hT x₀ x).support)
    {m K : ℕ} (hcard : (m + 1) ^ K < X.card) :
    (∃ (v : W) (x : Fin m → W) (q : ∀ j : Fin m, T.Walk v (x j)),
      Function.Injective x ∧ (∀ j, x j ∈ X) ∧ (∀ j, v ≠ x j) ∧
      (∀ j, (q j).IsPath) ∧
      (∀ j, ∀ z ∈ (q j).support, z ≠ v → z ≠ x j → z ∉ X) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ →
        ∀ z ∈ (q j₁).support, z ∈ (q j₂).support → z = v)) ∨
    (∃ (v x : Fin K → W) (tooth : ∀ r : Fin K, T.Walk (v r) (x r))
      (spine : ∀ (r : Fin K) (hr : r.1 + 1 < K), T.Walk (v r) (v ⟨r.1 + 1, hr⟩)),
      Function.Injective x ∧ (∀ r, x r ∈ X) ∧ (∀ r, (tooth r).IsPath) ∧
      (∀ r, ∀ z ∈ (tooth r).support, z ≠ x r → z ∉ X) ∧
      (∀ r₁ r₂, r₁ ≠ r₂ → (tooth r₁).support.Disjoint (tooth r₂).support) ∧
      (∀ r hr, (spine r hr).IsPath) ∧
      (∀ r hr, ∀ z ∈ (spine r hr).support,
        z ≠ v r → z ≠ v ⟨r.1 + 1, hr⟩ → z ∉ X) ∧
      (∀ r hr r', ∀ z ∈ (spine r hr).support, z ∈ (tooth r').support →
        z = v r ∨ z = v ⟨r.1 + 1, hr⟩) ∧
      (∀ r₁ hr₁ r₂ hr₂, r₁ ≠ r₂ →
        ∀ z ∈ (spine r₁ hr₁).support, z ∈ (spine r₂ hr₂).support →
          (z = v r₁ ∨ z = v ⟨r₁.1 + 1, hr₁⟩) ∧
          (z = v r₂ ∨ z = v ⟨r₂.1 + 1, hr₂⟩))) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let P (v : W) : T.Walk x₀ v := treePath hT x₀ v
  let depth (v : W) : ℕ := (P v).length
  let sub (v : W) : Finset W := Finset.univ.filter fun w ↦ v ∈ (P w).support
  let children (v : W) : Finset W := Finset.univ.filter fun c ↦ T.Adj v c ∧ c ∉ (P v).support
  have hP_path (v : W) : (P v).IsPath := treePath_isPath hT x₀ v
  have hP_tu : ∀ {u v : W} (hu : u ∈ (P v).support), (P v).takeUntil u hu = P u :=
    fun hu ↦ treePath_takeUntil hT hu
  have hmem_sub (v w : W) : w ∈ sub v ↔ v ∈ (P w).support := by simp [sub]
  have hself_sub (v : W) : v ∈ sub v := (hmem_sub v v).mpr (P v).end_mem_support
  have hdepth_le : ∀ {v w : W}, w ∈ sub v → depth v ≤ depth w := by
    intro v w hw
    have hv := (hmem_sub v w).mp hw
    change (P v).length ≤ (P w).length
    rw [← hP_tu hv]
    exact Walk.length_takeUntil_le_length (P w) hv
  have hdepth_lt : ∀ {v w : W}, w ∈ sub v → w ≠ v → depth v < depth w := by
    intro v w hw hne
    have hv := (hmem_sub v w).mp hw
    have hspec := congrArg Walk.length (Walk.take_spec (P w) hv)
    rw [Walk.length_append] at hspec
    have hdrop_pos : 0 < ((P w).dropUntil v hv).length := by
      cases hq : (P w).dropUntil v hv with
      | nil => exact (hne rfl).elim
      | cons _ _ => simp
    change (P v).length < (P w).length
    rw [← hP_tu hv]
    omega
  have hsub_trans : ∀ {u v w : W}, v ∈ sub u → w ∈ sub v → w ∈ sub u := by
    intro u v w hv hw
    have hv' := (hmem_sub u v).mp hv
    have hw' := (hmem_sub v w).mp hw
    rw [← hP_tu hw'] at hv'
    exact (hmem_sub u w).mpr (Walk.support_takeUntil_subset_support (P w) hw' hv')
  have hchild_P : ∀ {v c : W} (hc : c ∈ children v),
      P c = (P v).concat (Finset.mem_filter.mp hc).2.1 := fun hc ↦
    treePath_concat_of_notMem hT (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2
  have hchild_depth : ∀ {v c : W}, c ∈ children v → depth c = depth v + 1 := by
    intro v c hc
    change (P c).length = (P v).length + 1
    rw [hchild_P hc, Walk.length_concat]
  have hchild_sub : ∀ {v c : W}, c ∈ children v → c ∈ sub v := by
    intro v c hc
    rw [hmem_sub, hchild_P hc, Walk.support_concat]
    exact List.mem_append_left _ (P v).end_mem_support
  have hsub_child_ssub : ∀ {v c : W}, c ∈ children v → sub c ⊂ sub v := by
    intro v c hc
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun w hw ↦ hsub_trans (hchild_sub hc) hw, fun heq ↦ ?_⟩
    have hv_in : v ∈ sub c := heq ▸ hself_sub v
    have hle := hdepth_le hv_in
    have hd := hchild_depth hc
    omega
  have hchild_sub_disj : ∀ {v c₁ c₂ : W}, c₁ ∈ children v → c₂ ∈ children v →
      c₁ ≠ c₂ → Disjoint (sub c₁) (sub c₂) := by
    intro v c₁ c₂ hc₁ hc₂ hne
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (hmem_sub c₁ w).mp hw₁
    have h2 := (hmem_sub c₂ w).mp hw₂
    have hgv : ∀ c ∈ children v, ∀ hc : c ∈ (P w).support,
        (P w).getVert (depth v + 1) = c := by
      intro c hcm hcs
      have hlen : ((P w).takeUntil c hcs).length = depth v + 1 := by
        rw [hP_tu hcs]; exact hchild_depth hcm
      conv_lhs => rw [← Walk.take_spec (P w) hcs]
      rw [Walk.getVert_append', ite_eq_left hlen.ge, ← hlen, Walk.getVert_length]
    exact hne ((hgv c₁ hc₁ h1).symm.trans (hgv c₂ hc₂ h2))
  have hsub_part : ∀ v w, w ∈ sub v → w = v ∨ ∃ c ∈ children v, w ∈ sub c := by
    intro v w hw
    by_cases hweq : w = v
    · exact .inl hweq
    · right
      have hv := (hmem_sub v w).mp hw
      have hspec := Walk.take_spec (P w) hv
      cases hq : (P w).dropUntil v hv with
      | nil => exact (hweq rfl).elim
      | @cons _ c _ hvc tail =>
        have hc_notPv : c ∉ (P v).support := by
          rw [hq, hP_tu hv] at hspec
          intro hcPv
          have hp := hP_path w
          rw [← hspec] at hp
          have hnodup := hp.support_nodup
          rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hnodup
          exact (List.nodup_append.mp hnodup).2.2 c hcPv c (Walk.start_mem_support tail) rfl
        have hc_ch : c ∈ children v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ c, hvc, hc_notPv⟩
        refine ⟨c, hc_ch, (hmem_sub c w).mpr ?_⟩
        rw [← hspec, hq]
        exact (Walk.mem_support_append_iff _ _).mpr
          (.inr (List.mem_cons_of_mem v tail.start_mem_support))
  -- Minimum-depth terminal in any child subtree `sub c`:
  have hex_minTerm : ∀ (v c : W), c ∈ children v →
      ∃ (x : W) (q : T.Walk v x),
        x ∈ sub c ∧ x ∈ X ∧ q.IsPath ∧
        (∀ z ∈ q.support, z = v ∨ z ∈ sub c) ∧
        (∀ z ∈ q.support, z ≠ v → z ≠ x → z ∉ X) := by
    intro v c hc
    obtain ⟨x_any, hx_anyX, hc_on⟩ := hprune c
    have hne : (sub c ∩ X).Nonempty :=
      ⟨x_any, Finset.mem_inter.mpr ⟨(hmem_sub c _).mpr hc_on, hx_anyX⟩⟩
    obtain ⟨x, hx_mem, hx_min⟩ := Finset.exists_min_image (sub c ∩ X) depth hne
    obtain ⟨hx_sub, hxX⟩ := Finset.mem_inter.mp hx_mem
    have hcx := (hmem_sub c x).mp hx_sub
    have hvc : T.Adj v c := (Finset.mem_filter.mp hc).2.1
    let tail : T.Walk c x := (P x).dropUntil c hcx
    have htail_path : tail.IsPath := (hP_path x).dropUntil hcx
    have htail_sub : ∀ z ∈ tail.support, z ∈ sub c := by
      intro z hz
      have hspec := Walk.take_spec (P x) hcx
      have hzx : z ∈ (P x).support := Walk.support_dropUntil_subset_support (P x) hcx hz
      have hgv_c : (P x).getVert (depth c) = c := by
        have h1 := congrArg (fun w ↦ w.getVert (depth c)) hspec
        rw [Walk.getVert_append', hP_tu hcx, ite_eq_left le_rfl, Walk.getVert_length] at h1
        exact h1.symm
      have hlen_c : depth c ≤ depth z := by
        have hcm : (P x).getVert (depth c) ∈ (P x).support := Walk.getVert_mem_support _ _
        have hdrop_eq := support_dropUntil_congr (P x) hcx hcm hgv_c.symm
        obtain ⟨t, ht1, ht2, hgt⟩ :=
          (mem_support_dropUntil_getVert_iff (hP_path x) (hdepth_le hx_sub) hcm (z := z)).mp
            (hdrop_eq ▸ hz)
        have htz : depth z = t := by
          have htm : (P x).getVert t ∈ (P x).support := Walk.getVert_mem_support _ _
          have hlen_t := length_takeUntil_getVert (hP_path x) ht2 htm
          have hcong := length_takeUntil_congr (P x) hzx htm hgt.symm
          change (P z).length = t
          rw [← hP_tu hzx, hcong, hlen_t]
        omega
      have hc_on_Pz : c ∈ (P z).support := by
        have hlen_z := hdepth_le ((hmem_sub z x).mpr hzx)
        have hgv_z : (P x).getVert (depth z) = z := by
          have h1 := congrArg (fun w ↦ w.getVert (depth z)) (Walk.take_spec (P x) hzx)
          rw [Walk.getVert_append', hP_tu hzx, ite_eq_left le_rfl, Walk.getVert_length] at h1
          exact h1.symm
        have hzm : (P x).getVert (depth z) ∈ (P x).support := Walk.getVert_mem_support _ _
        rw [← hP_tu hzx, support_takeUntil_congr (P x) hzx hzm hgv_z.symm,
          mem_support_takeUntil_getVert_iff (hP_path x) hlen_z hzm]
        exact ⟨depth c, hlen_c, hgv_c⟩
      exact (hmem_sub c z).mpr hc_on_Pz
    have hv_not_tail : v ∉ tail.support := fun hv ↦ by
      have hle := hdepth_le (htail_sub v hv)
      have hd := hchild_depth hc
      omega
    refine ⟨x, Walk.cons hvc tail, hx_sub, hxX,
      (Walk.cons_isPath_iff hvc tail).mpr ⟨htail_path, hv_not_tail⟩,
      fun z hz ↦ ?_, fun z hz hzv hzx hzX ↦ ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact .inl rfl
      · exact .inr (htail_sub z hz')
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hzv rfl
      · have hz_sub : z ∈ sub c := htail_sub z hz'
        have hz_mem_Px : z ∈ (P x).support :=
          Walk.support_dropUntil_subset_support (P x) hcx hz'
        have hlt : depth z < depth x := hdepth_lt ((hmem_sub z x).mpr hz_mem_Px) hzx.symm
        have hge := hx_min z (Finset.mem_inter.mpr ⟨hz_sub, hzX⟩)
        omega
  -- Split: Star Case if some vertex has ≥ m children; else Comb Case.
  by_cases hstar : ∃ v : W, m ≤ (children v).card
  · left
    obtain ⟨v, hv_deg⟩ := hstar
    let e := (children v).equivFin
    let cOf : Fin m → W := fun j ↦ (e.symm ⟨j.1, lt_of_lt_of_le j.2 hv_deg⟩).1
    have hcOf_mem : ∀ j : Fin m, cOf j ∈ children v := fun j ↦
      (e.symm ⟨j.1, lt_of_lt_of_le j.2 hv_deg⟩).2
    have hcOf_inj : Function.Injective cOf := by
      intro j₁ j₂ h12
      have hsub := e.symm.injective (Subtype.ext h12)
      exact Fin.ext (by simpa using congrArg (Fin.val : Fin (children v).card → ℕ) hsub)
    let xOf (j : Fin m) : W := (hex_minTerm v (cOf j) (hcOf_mem j)).choose
    let qOf (j : Fin m) : T.Walk v (xOf j) :=
      (hex_minTerm v (cOf j) (hcOf_mem j)).choose_spec.choose
    have hq_spec (j : Fin m) := (hex_minTerm v (cOf j) (hcOf_mem j)).choose_spec.choose_spec
    refine ⟨v, xOf, qOf, ?_, fun j ↦ (hq_spec j).2.1, fun j heq ↦ ?_,
      fun j ↦ (hq_spec j).2.2.1, fun j ↦ (hq_spec j).2.2.2.2,
      fun j₁ j₂ hne z hz₁ hz₂ ↦ ?_⟩
    · intro j₁ j₂ h12
      by_contra hne
      have hdisj := hchild_sub_disj (hcOf_mem j₁) (hcOf_mem j₂) (hcOf_inj.ne hne)
      have hx₂ : xOf j₁ ∈ sub (cOf j₂) := by rw [h12]; exact (hq_spec j₂).1
      exact Finset.disjoint_left.mp hdisj (hq_spec j₁).1 hx₂
    · have hv_in : v ∈ sub (cOf j) := by rw [heq]; exact (hq_spec j).1
      have hle := hdepth_le hv_in
      have hd := hchild_depth (hcOf_mem j)
      omega
    · rcases (hq_spec j₁).2.2.2.1 z hz₁ with rfl | hz₁_sub
      · rfl
      · rcases (hq_spec j₂).2.2.2.1 z hz₂ with rfl | hz₂_sub
        · rfl
        · exact (Finset.disjoint_left.mp
            (hchild_sub_disj (hcOf_mem j₁) (hcOf_mem j₂) (hcOf_inj.ne hne))
            hz₁_sub hz₂_sub).elim
  · right
    push Not at hstar
    have hdeg_le : ∀ v : W, (children v).card ≤ m := fun v ↦ Nat.le_of_lt (hstar v)
    let IsMarked (v : W) : Prop := v ∈ X ∨ 2 ≤ (children v).card
    -- Exponential upper bound on terminals in a subtree with ≤ r marked vertices per path.
    have hbound : ∀ (n : ℕ) (v : W), (sub v).card ≤ n → ∀ r : ℕ,
        (∀ (u : W) (hu : u ∈ sub v),
          (((P u).dropUntil v ((hmem_sub v u).mp hu)).support.filter
            fun z ↦ decide (IsMarked z)).length ≤ r) →
        (sub v ∩ X).card ≤ (m + 1) ^ r := by
      intro n
      induction n with
      | zero =>
        intro v hvn
        have hpos : 0 < (sub v).card := Finset.card_pos.mpr ⟨v, hself_sub v⟩
        omega
      | succ n ih =>
        intro v hvn r hr
        have hdrop_cons : ∀ (c : W) (hc : c ∈ children v) (u : W) (hu : u ∈ sub c),
            ((P u).dropUntil v ((hmem_sub v u).mp (hsub_trans (hchild_sub hc) hu))).support =
              v :: ((P u).dropUntil c ((hmem_sub c u).mp hu)).support := by
          intro c hc u hu
          have hvu := (hmem_sub v u).mp (hsub_trans (hchild_sub hc) hu)
          have hcu := (hmem_sub c u).mp hu
          have hspec_v := Walk.take_spec (P u) hvu
          have hspec_c := Walk.take_spec (P u) hcu
          rw [hP_tu hvu] at hspec_v
          rw [hP_tu hcu, hchild_P hc] at hspec_c
          have heq_supp := congrArg Walk.support (hspec_v.trans hspec_c.symm)
          rw [Walk.support_append, Walk.support_append, Walk.support_concat,
            List.append_assoc, List.singleton_append] at heq_supp
          have htail := List.append_cancel_left heq_supp
          have hcons_eq : ((P u).dropUntil v hvu).support =
              v :: ((P u).dropUntil v hvu).support.tail := by
            cases hq : (P u).dropUntil v hvu <;> simp
          have hcons_c : ((P u).dropUntil c hcu).support =
              c :: ((P u).dropUntil c hcu).support.tail := by
            cases hq : (P u).dropUntil c hcu <;> simp
          rw [hcons_eq, htail, ← hcons_c]
        by_cases hmv : IsMarked v
        · have hr_pos : 1 ≤ r := by
            have h0 := hr v (hself_sub v)
            have hnil : ((P v).dropUntil v (P v).end_mem_support).support = [v] := by
              have hspec := congrArg Walk.length (Walk.take_spec (P v) (P v).end_mem_support)
              rw [Walk.length_append, hP_tu] at hspec
              cases hq : (P v).dropUntil v (P v).end_mem_support with
              | nil => rfl
              | cons _ _ => rw [hq] at hspec; simp at hspec
            rw [hnil] at h0
            simpa [hmv] using h0
          obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
          have hchild_le : ∀ c ∈ children v, (sub c ∩ X).card ≤ (m + 1) ^ r' := by
            intro c hc
            have hlt : (sub c).card < (sub v).card := Finset.card_lt_card (hsub_child_ssub hc)
            refine ih c (by omega) r' fun u hu ↦ ?_
            have h1 := hr u (hsub_trans (hchild_sub hc) hu)
            rw [hdrop_cons c hc u hu] at h1
            simp only [List.filter_cons, decide_eq_true hmv, ↓reduceIte,
              List.length_cons] at h1
            omega
          have hcov : sub v ∩ X ⊆ insert v ((children v).biUnion fun c ↦ sub c ∩ X) := by
            intro w hw
            obtain ⟨hw_sub, hwX⟩ := Finset.mem_inter.mp hw
            rcases hsub_part v w hw_sub with rfl | ⟨c, hc, hwc⟩
            · exact Finset.mem_insert_self w _
            · exact Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hwc, hwX⟩⟩)
          calc (sub v ∩ X).card
              ≤ (insert v ((children v).biUnion fun c ↦ sub c ∩ X)).card :=
                Finset.card_le_card hcov
            _ ≤ 1 + ((children v).biUnion fun c ↦ sub c ∩ X).card := by
                have := Finset.card_insert_le v ((children v).biUnion fun c ↦ sub c ∩ X)
                omega
            _ ≤ 1 + ∑ c ∈ children v, (sub c ∩ X).card :=
                Nat.add_le_add_left Finset.card_biUnion_le 1
            _ ≤ 1 + ∑ _c ∈ children v, (m + 1) ^ r' :=
                Nat.add_le_add_left (Finset.sum_le_sum hchild_le) 1
            _ = 1 + (children v).card * (m + 1) ^ r' := by simp
            _ ≤ 1 + m * (m + 1) ^ r' :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ (hdeg_le v)) 1
            _ ≤ (m + 1) ^ r' + m * (m + 1) ^ r' :=
                Nat.add_le_add_right (Nat.one_le_pow r' (m + 1) (Nat.succ_pos m)) _
            _ = (m + 1) ^ (r' + 1) := by
                rw [pow_succ', Nat.add_mul, Nat.one_mul, Nat.add_comm]
        · have hv_notX : v ∉ X := fun h ↦ hmv (.inl h)
          have hch_le1 : (children v).card ≤ 1 := by
            by_contra hgt; exact hmv (.inr (by omega))
          by_cases hch0 : (children v).card = 0
          · have hempty : sub v ∩ X = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              obtain ⟨hw_sub, hwX⟩ := Finset.mem_inter.mp hw
              rcases hsub_part v w hw_sub with rfl | ⟨c, hc, _⟩
              · exact hv_notX hwX
              · have := Finset.card_pos.mpr ⟨c, hc⟩; omega
            rw [hempty, Finset.card_empty]
            exact Nat.zero_le _
          · have hch1 : (children v).card = 1 := by omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hch1
            have hc : c ∈ children v := hc_eq ▸ Finset.mem_singleton_self c
            have hsub_eq : sub v ∩ X ⊆ sub c ∩ X := by
              intro w hw
              obtain ⟨hw_sub, hwX⟩ := Finset.mem_inter.mp hw
              rcases hsub_part v w hw_sub with rfl | ⟨c', hc', hwc'⟩
              · exact (hv_notX hwX).elim
              · rw [hc_eq, Finset.mem_singleton] at hc'
                subst hc'
                exact Finset.mem_inter.mpr ⟨hwc', hwX⟩
            have hlt : (sub c).card < (sub v).card := Finset.card_lt_card (hsub_child_ssub hc)
            refine (Finset.card_le_card hsub_eq).trans (ih c (by omega) r fun u hu ↦ ?_)
            have h1 := hr u (hsub_trans (hchild_sub hc) hu)
            rw [hdrop_cons c hc u hu] at h1
            simp only [List.filter_cons, decide_eq_false hmv, Bool.false_eq_true,
              ↓reduceIte] at h1
            exact h1
    have hsub_x₀ : sub x₀ = Finset.univ := by ext w; simp [sub, P]
    have hex_u : ∃ u : W, K < ((P u).support.filter fun z ↦ decide (IsMarked z)).length := by
      by_contra hall
      push Not at hall
      have hle := hbound (sub x₀).card x₀ le_rfl K fun u _ ↦ by
        have hdrop_x₀ :
            ((P u).dropUntil x₀ (P u).start_mem_support).support = (P u).support := by
          have hspec := Walk.take_spec (P u) (P u).start_mem_support
          have hnil : P x₀ = .nil := (treePath_eq_of_isPath hT Walk.IsPath.nil).symm
          rw [hP_tu (P u).start_mem_support, hnil, Walk.nil_append] at hspec
          exact congrArg Walk.support hspec
        rw [hdrop_x₀]
        exact hall u
      rw [hsub_x₀, Finset.univ_inter] at hle
      omega
    obtain ⟨u, hu_gt⟩ := hex_u
    let L : ℕ := (P u).length
    let S : Finset (Fin (L + 1)) := Finset.univ.filter fun t ↦ IsMarked ((P u).getVert t.1)
    have hS_ge : K ≤ S.card := by
      let fl := (P u).support.filter fun z ↦ decide (IsMarked z)
      have hnodup : fl.Nodup := (hP_path u).support_nodup.filter _
      let f : fl.toFinset → S := fun z ↦
        have hm := List.mem_filter.mp (List.mem_toFinset.mp z.2)
        let hex := exists_getVert_of_mem_support (P u) hm.1
        ⟨⟨hex.choose, Nat.lt_succ_of_le hex.choose_spec.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hex.choose_spec.2.symm ▸ of_decide_eq_true hm.2⟩⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        have ha := List.mem_filter.mp (List.mem_toFinset.mp a.2)
        have hb := List.mem_filter.mp (List.mem_toFinset.mp b.2)
        have hidx : (exists_getVert_of_mem_support (P u) ha.1).choose =
            (exists_getVert_of_mem_support (P u) hb.1).choose := by
          have h1 := congrArg (fun s : S ↦ s.1.1) hab
          simpa [f] using h1
        apply Subtype.ext
        rw [← (exists_getVert_of_mem_support (P u) ha.1).choose_spec.2, hidx,
          (exists_getVert_of_mem_support (P u) hb.1).choose_spec.2]
      have hle := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Fintype.card_coe, List.toFinset_card_of_nodup hnodup] at hle
      dsimp only [fl] at hle
      omega
    let eS := S.orderEmbOfFin rfl
    let a (r : Fin K) : ℕ := (eS ⟨r.1, lt_of_lt_of_le r.2 hS_ge⟩).1
    have ha_le (r : Fin K) : a r ≤ L :=
      Nat.lt_succ_iff.mp (eS ⟨r.1, lt_of_lt_of_le r.2 hS_ge⟩).2
    have ha_marked (r : Fin K) : IsMarked ((P u).getVert (a r)) := by
      have hmem : eS ⟨r.1, lt_of_lt_of_le r.2 hS_ge⟩ ∈ S := Finset.orderEmbOfFin_mem S rfl _
      exact (Finset.mem_filter.mp hmem).2
    have ha_strict : StrictMono a := fun r₁ r₂ hlt ↦
      eS.strictMono (show (⟨r₁.1, _⟩ : Fin S.card) < ⟨r₂.1, _⟩ from hlt)
    have ha_consec : ∀ (r : Fin K) (hr : r.1 + 1 < K), ∀ t,
        a r < t → t < a ⟨r.1 + 1, hr⟩ → ¬ IsMarked ((P u).getVert t) := by
      intro r hr t hlt1 hlt2 hmt
      have htL : t < L + 1 := Nat.lt_succ_of_le (lt_of_lt_of_le hlt2 (ha_le _)).le
      have hmemS : (⟨t, htL⟩ : Fin (L + 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmt⟩
      have hrange : (⟨t, htL⟩ : Fin (L + 1)) ∈ Set.range eS := by
        rw [Finset.range_orderEmbOfFin]; exact hmemS
      obtain ⟨idx, hidx⟩ := hrange
      have h1 : (⟨r.1, lt_of_lt_of_le r.2 hS_ge⟩ : Fin S.card) < idx :=
        eS.lt_iff_lt.mp (show eS ⟨r.1, _⟩ < eS idx by rw [hidx]; exact hlt1)
      have h2 : idx < ⟨r.1 + 1, lt_of_lt_of_le hr hS_ge⟩ :=
        eS.lt_iff_lt.mp (show eS idx < eS ⟨r.1 + 1, _⟩ by rw [hidx]; exact hlt2)
      change r.1 < idx.1 at h1
      change idx.1 < r.1 + 1 at h2
      omega
    let vOf (r : Fin K) : W := (P u).getVert (a r)
    have hvOf_depth (r : Fin K) : depth (vOf r) = a r := by
      have hmem := Walk.getVert_mem_support (P u) (a r)
      change (P (vOf r)).length = a r
      rw [← hP_tu hmem]
      exact length_takeUntil_getVert (hP_path u) (ha_le r) hmem
    -- Off-spine child for every non-terminal marked vertex `vOf r`:
    have hex_offChild : ∀ r : Fin K, vOf r ∉ X →
        ∃ c ∈ children (vOf r), c ∉ (P u).support := by
      intro r hr_notX
      have hdeg2 : 2 ≤ (children (vOf r)).card := (ha_marked r).resolve_left hr_notX
      by_cases hlt : a r < L
      · let nextV : W := (P u).getVert (a r + 1)
        obtain ⟨c, hc_mem, hc_ne⟩ :=
          Finset.exists_mem_ne (by omega : 1 < (children (vOf r)).card) nextV
        refine ⟨c, hc_mem, fun hc_on ↦ hc_ne ?_⟩
        obtain ⟨t, htL, hgt⟩ := exists_getVert_of_mem_support (P u) hc_on
        have hdc : depth c = t := by
          have htm : (P u).getVert t ∈ (P u).support := Walk.getVert_mem_support _ _
          have hlen_t := length_takeUntil_getVert (hP_path u) htL htm
          have hcong := length_takeUntil_congr (P u) hc_on htm hgt.symm
          change (P c).length = t
          rw [← hP_tu hc_on, hcong, hlen_t]
        have hdc' : depth c = a r + 1 := by rw [hchild_depth hc_mem, hvOf_depth r]
        have ht_eq : t = a r + 1 := by omega
        exact hgt.symm.trans (congrArg (P u).getVert ht_eq)
      · obtain ⟨c, hc_mem⟩ := Finset.card_pos.mp (by omega : 0 < (children (vOf r)).card)
        refine ⟨c, hc_mem, fun hc_on ↦ ?_⟩
        have hle := hdepth_le ((hmem_sub c u).mpr hc_on)
        have hdc : depth c = a r + 1 := by rw [hchild_depth hc_mem, hvOf_depth r]
        have hdu : depth u = L := rfl
        omega
    -- Off-spine child subtrees are disjoint from `(P u).support` and pairwise disjoint:
    have hoff_disj_P : ∀ {r : Fin K} {c : W}, c ∈ children (vOf r) → c ∉ (P u).support →
        ∀ z ∈ sub c, z ∉ (P u).support := by
      intro r c _ hc_not z hz hz_on
      have hcz := (hmem_sub c z).mp hz
      rw [← hP_tu hz_on] at hcz
      exact hc_not (Walk.support_takeUntil_subset_support (P u) hz_on hcz)
    have hoff_disj_off : ∀ {r₁ r₂ : Fin K} {c₁ c₂ : W}, r₁ ≠ r₂ →
        c₁ ∈ children (vOf r₁) → c₁ ∉ (P u).support →
        c₂ ∈ children (vOf r₂) → c₂ ∉ (P u).support →
        Disjoint (sub c₁) (sub c₂) := by
      intro r₁ r₂ c₁ c₂ hne hc₁ hnot₁ hc₂ hnot₂
      wlog hlt : r₁.1 < r₂.1 generalizing r₁ r₂ c₁ c₂
      · exact (this hne.symm hc₂ hnot₂ hc₁ hnot₁ (by omega)).symm
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      have hc₁z := (hmem_sub c₁ z).mp hz₁
      have hv₂z := (hmem_sub (vOf r₂) z).mp (hsub_trans (hchild_sub hc₂) hz₂)
      have ha_lt : a r₁ < a r₂ := ha_strict hlt
      have hdc₁ : depth c₁ ≤ depth (vOf r₂) := by
        rw [hchild_depth hc₁, hvOf_depth r₁, hvOf_depth r₂]; omega
      have hgv_c₁ : (P z).getVert (depth c₁) = c₁ := by
        have h1 := congrArg (fun w ↦ w.getVert (depth c₁)) (Walk.take_spec (P z) hc₁z)
        rw [Walk.getVert_append', hP_tu hc₁z, ite_eq_left le_rfl, Walk.getVert_length] at h1
        exact h1.symm
      have hgv_v₂ : (P z).getVert (depth (vOf r₂)) = vOf r₂ := by
        have h1 := congrArg (fun w ↦ w.getVert (depth (vOf r₂))) (Walk.take_spec (P z) hv₂z)
        rw [Walk.getVert_append', hP_tu hv₂z, ite_eq_left le_rfl, Walk.getVert_length] at h1
        exact h1.symm
      have hc₁_on_Pv₂ : c₁ ∈ (P (vOf r₂)).support := by
        have hlen := hdepth_le ((hmem_sub (vOf r₂) z).mpr hv₂z)
        have hvm : (P z).getVert (depth (vOf r₂)) ∈ (P z).support :=
          Walk.getVert_mem_support _ _
        rw [← hP_tu hv₂z, support_takeUntil_congr (P z) hv₂z hvm hgv_v₂.symm,
          mem_support_takeUntil_getVert_iff (hP_path z) hlen hvm]
        exact ⟨depth c₁, hdc₁, hgv_c₁⟩
      rw [← hP_tu (Walk.getVert_mem_support (P u) (a r₂))] at hc₁_on_Pv₂
      exact hnot₁ (Walk.support_takeUntil_subset_support (P u) _ hc₁_on_Pv₂)
    -- Construct tooth for each `r : Fin K`:
    have hex_tooth : ∀ r : Fin K, ∃ (x : W) (q : T.Walk (vOf r) x),
        x ∈ X ∧ q.IsPath ∧
        (∀ z ∈ q.support, z ≠ x → z ∉ X) ∧
        (∀ z ∈ q.support, z ∈ (P u).support → z = vOf r) ∧
        (vOf r ∈ X → x = vOf r ∧ ∀ z ∈ q.support, z = vOf r) ∧
        (∀ hnot : vOf r ∉ X, ∀ z ∈ q.support, z = vOf r ∨
          z ∈ sub (hex_offChild r hnot).choose) := by
      intro r
      by_cases hrX : vOf r ∈ X
      · refine ⟨vOf r, .nil, hrX, Walk.IsPath.nil, fun z hz hzx ↦ ?_,
          fun z hz _ ↦ by simpa using hz, fun _ ↦ ⟨rfl, fun z hz ↦ by simpa using hz⟩,
          fun hnot ↦ (hnot hrX).elim⟩
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact (hzx hz).elim
      · let c := (hex_offChild r hrX).choose
        have hc_ch : c ∈ children (vOf r) := (hex_offChild r hrX).choose_spec.1
        have hc_notP : c ∉ (P u).support := (hex_offChild r hrX).choose_spec.2
        obtain ⟨x, q, hx_sub, hxX, hq_path, hq_sub, hq_int⟩ := hex_minTerm (vOf r) c hc_ch
        refine ⟨x, q, hxX, hq_path, fun z hz hzx ↦ ?_, fun z hz hzP ↦ ?_,
          fun hX ↦ (hrX hX).elim, fun _ z hz ↦ hq_sub z hz⟩
        · by_cases hzv : z = vOf r
          · exact hzv ▸ hrX
          · exact hq_int z hz hzv hzx
        · rcases hq_sub z hz with rfl | hzc
          · rfl
          · exact (hoff_disj_P hc_ch hc_notP z hzc hzP).elim
    let xOf (r : Fin K) : W := (hex_tooth r).choose
    let toothOf (r : Fin K) : T.Walk (vOf r) (xOf r) := (hex_tooth r).choose_spec.choose
    have ht_spec (r : Fin K) := (hex_tooth r).choose_spec.choose_spec
    let spineOf (r : Fin K) (hr : r.1 + 1 < K) : T.Walk (vOf r) (vOf ⟨r.1 + 1, hr⟩) :=
      walkSlice (P u) (hP_path u)
        (ha_strict (show r < ⟨r.1 + 1, hr⟩ by change r.1 < r.1 + 1; omega)).le
        (ha_le ⟨r.1 + 1, hr⟩)
    have htooth_disj : ∀ r₁ r₂ : Fin K, r₁ ≠ r₂ →
        (toothOf r₁).support.Disjoint (toothOf r₂).support := by
      intro r₁ r₂ hne
      rw [List.disjoint_left]
      intro z hz₁ hz₂
      have hv_ne : vOf r₁ ≠ vOf r₂ := fun h ↦
        hne (ha_strict.injective (getVert_inj_of_isPath (hP_path u) (ha_le r₁) (ha_le r₂) h))
      by_cases h1X : vOf r₁ ∈ X <;> by_cases h2X : vOf r₂ ∈ X
      · have h1 := ((ht_spec r₁).2.2.2.2.1 h1X).2 z hz₁
        have h2 := ((ht_spec r₂).2.2.2.2.1 h2X).2 z hz₂
        exact hv_ne (h1.symm.trans h2)
      · have h1 := ((ht_spec r₁).2.2.2.2.1 h1X).2 z hz₁
        have h2 := (ht_spec r₂).2.2.2.1 z hz₂
          (h1.symm ▸ Walk.getVert_mem_support (P u) (a r₁))
        exact hv_ne (h1.symm.trans h2)
      · have h2 := ((ht_spec r₂).2.2.2.2.1 h2X).2 z hz₂
        have h1 := (ht_spec r₁).2.2.2.1 z hz₁
          (h2.symm ▸ Walk.getVert_mem_support (P u) (a r₂))
        exact hv_ne (h1.symm.trans h2)
      · rcases (ht_spec r₁).2.2.2.2.2 h1X z hz₁ with rfl | hz₁_sub
        · exact hv_ne ((ht_spec r₂).2.2.2.1 _ hz₂ (Walk.getVert_mem_support (P u) (a r₁)))
        · rcases (ht_spec r₂).2.2.2.2.2 h2X z hz₂ with rfl | hz₂_sub
          · exact hv_ne
              ((ht_spec r₁).2.2.2.1 _ hz₁ (Walk.getVert_mem_support (P u) (a r₂))).symm
          · exact Finset.disjoint_left.mp
              (hoff_disj_off hne (hex_offChild r₁ h1X).choose_spec.1
                (hex_offChild r₁ h1X).choose_spec.2
                (hex_offChild r₂ h2X).choose_spec.1 (hex_offChild r₂ h2X).choose_spec.2)
              hz₁_sub hz₂_sub
    refine ⟨vOf, xOf, toothOf, spineOf, ?_, fun r ↦ (ht_spec r).1, fun r ↦ (ht_spec r).2.1,
      fun r ↦ (ht_spec r).2.2.1, htooth_disj, fun r hr ↦ walkSlice_isPath _ _ _ _,
      fun r hr z hz hzv1 hzv2 hzX ↦ ?_, fun r hr r' z hz_sp hz_t ↦ ?_,
      fun r₁ hr₁ r₂ hr₂ hne z hz₁ hz₂ ↦ ?_⟩
    · intro r₁ r₂ h12
      by_contra hne
      have hm₂ : xOf r₁ ∈ (toothOf r₂).support := by
        rw [h12]; exact (toothOf r₂).end_mem_support
      exact List.disjoint_left.mp (htooth_disj r₁ r₂ hne) (toothOf r₁).end_mem_support hm₂
    · rcases (mem_support_walkSlice_iff (P u) (hP_path u) _ _).mp hz with ⟨t, ht1, ht2, rfl⟩
      have hne1 : t ≠ a r := fun h ↦ hzv1 (congrArg (P u).getVert h)
      have hne2 : t ≠ a ⟨r.1 + 1, hr⟩ := fun h ↦ hzv2 (congrArg (P u).getVert h)
      exact ha_consec r hr t (by omega) (by omega) (.inl hzX)
    · rcases (mem_support_walkSlice_iff (P u) (hP_path u) _ _).mp hz_sp with ⟨t, ht1, ht2, rfl⟩
      have hzv : (P u).getVert t = vOf r' :=
        (ht_spec r').2.2.2.1 _ hz_t (Walk.getVert_mem_support (P u) t)
      have ht_eq : t = a r' :=
        getVert_inj_of_isPath (hP_path u) (ht2.trans (ha_le _)) (ha_le r') hzv
      subst ht_eq
      have hr1 : r.1 ≤ r'.1 := by
        by_contra h
        exact absurd (ha_strict (show r' < r by change r'.1 < r.1; omega)) (by omega)
      have hr2 : r'.1 ≤ r.1 + 1 := by
        by_contra h
        exact absurd (ha_strict (show (⟨r.1 + 1, hr⟩ : Fin K) < r' by
          change r.1 + 1 < r'.1; omega)) (by omega)
      rcases (show r'.1 = r.1 ∨ r'.1 = r.1 + 1 by omega) with h | h
      · left; exact congrArg (fun idx : Fin K ↦ (P u).getVert (a idx)) (Fin.ext h)
      · right; exact congrArg (fun idx : Fin K ↦ (P u).getVert (a idx)) (Fin.ext h)
    · rcases (mem_support_walkSlice_iff (P u) (hP_path u) _ _).mp hz₁ with
        ⟨t₁, h1a, h1b, rfl⟩
      rcases (mem_support_walkSlice_iff (P u) (hP_path u) _ _).mp hz₂ with
        ⟨t₂, h2a, h2b, ht12⟩
      have ht_eq : t₁ = t₂ :=
        getVert_inj_of_isPath (hP_path u) (h1b.trans (ha_le _)) (h2b.trans (ha_le _)) ht12.symm
      subst ht_eq
      by_cases hlt : r₁.1 < r₂.1
      · have hmid : a ⟨r₁.1 + 1, hr₁⟩ ≤ a r₂ := by
          rcases (show r₁.1 + 1 = r₂.1 ∨ r₁.1 + 1 < r₂.1 by omega) with h | h
          · exact le_of_eq (congrArg a (Fin.ext h))
          · exact (ha_strict (show (⟨r₁.1 + 1, hr₁⟩ : Fin K) < r₂ from h)).le
        have ht_end : t₁ = a ⟨r₁.1 + 1, hr₁⟩ := by omega
        have ht_start : t₁ = a r₂ := by omega
        exact ⟨.inr (congrArg (P u).getVert ht_end), .inl (congrArg (P u).getVert ht_start)⟩
      · have hgt : r₂.1 < r₁.1 := by
          have : r₁.1 ≠ r₂.1 := fun h ↦ hne (Fin.ext h)
          omega
        have hmid : a ⟨r₂.1 + 1, hr₂⟩ ≤ a r₁ := by
          rcases (show r₂.1 + 1 = r₁.1 ∨ r₂.1 + 1 < r₁.1 by omega) with h | h
          · exact le_of_eq (congrArg a (Fin.ext h))
          · exact (ha_strict (show (⟨r₂.1 + 1, hr₂⟩ : Fin K) < r₁ from h)).le
        have ht_start : t₁ = a r₁ := by omega
        have ht_end : t₁ = a ⟨r₂.1 + 1, hr₂⟩ := by omega
        exact ⟨.inl (congrArg (P u).getVert ht_start), .inr (congrArg (P u).getVert ht_end)⟩

/-- Prune a spanning tree of a finite connected graph `H` to the union of tree-paths from
`x₀ ∈ X` to all terminals `x ∈ X`, preserving `IsTree`, `≤ H`, and `X`. -/
theorem exists_pruned_subtree {W : Type*} [Finite W]
    {H : SimpleGraph W} (hH : H.Connected) {X : Finset W} {x₀ : W} (hx₀ : x₀ ∈ X) :
    ∃ (W' : Finset W) (T : SimpleGraph W') (hT : T.IsTree) (hX : ∀ x ∈ X, x ∈ W'),
      (∀ u v : W', T.Adj u v → H.Adj u.1 v.1) ∧
      ∀ w : W', ∃ x : W', x.1 ∈ X ∧
        w ∈ (treePath hT ⟨x₀, hX x₀ hx₀⟩ x).support := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨T₀, hT₀_le, hT₀⟩ := hH.exists_isTree_le
  let W' : Finset W :=
    Finset.univ.filter fun w ↦ ∃ x ∈ X, w ∈ (treePath hT₀ x₀ x).support
  have hX_sub : ∀ x ∈ X, x ∈ W' := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, x, hx, (treePath hT₀ x₀ x).end_mem_support⟩
  let T : SimpleGraph W' := T₀.induce (W' : Set W)
  have hT_conn : T.Connected := by
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨x₀, hX_sub x₀ hx₀⟩⟩⟩
    have hreach : ∀ w : W', T.Reachable ⟨x₀, hX_sub x₀ hx₀⟩ w := by
      intro w
      obtain ⟨x, hxX, hw_on⟩ := (Finset.mem_filter.mp w.2).2
      let q := (treePath hT₀ x₀ x).takeUntil w.1 hw_on
      refine ⟨q.induce (W' : Set W) fun z hz ↦ ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ z, x, hxX, Walk.support_takeUntil_subset_support _ hw_on hz⟩
    exact (hreach a).symm.trans (hreach b)
  have hT_acyc : T.IsAcyclic := by
    intro v c hc
    let ι : T →g T₀ := { toFun := Subtype.val, map_rel' := id }
    exact hT₀.isAcyclic (c.map ι) (hc.map Subtype.val_injective)
  have hT : T.IsTree := ⟨hT_conn, hT_acyc⟩
  refine ⟨W', T, hT, hX_sub, fun u v huv ↦ hT₀_le huv, fun w ↦ ?_⟩
  obtain ⟨x, hxX, hw_on⟩ := (Finset.mem_filter.mp w.2).2
  let x' : W' := ⟨x, hX_sub x hxX⟩
  let q : T.Walk ⟨x₀, hX_sub x₀ hx₀⟩ x' :=
    (treePath hT₀ x₀ x).induce (W' : Set W) fun z hz ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ z, x, hxX, hz⟩
  have hq_path : q.IsPath := by
    let ι : T →g T₀ := { toFun := Subtype.val, map_rel' := id }
    have hsupp : (q.map ι).support = (treePath hT₀ x₀ x).support := by
      have hmap : ∀ {a b : W} (p : T₀.Walk a b) (hp : ∀ z ∈ p.support, z ∈ (W' : Set W)),
          ((p.induce (W' : Set W) hp).map ι).support = p.support := by
        intro a b p hp
        induction p with
        | nil => rfl
        | cons _ _ ih =>
          simp only [Walk.induce_cons, Walk.map_cons, Walk.support_cons]
          exact congrArg (List.cons _) (ih _)
      exact hmap (treePath hT₀ x₀ x) _
    have hnd : (q.support.map Subtype.val).Nodup := by
      have h1 : (q.map ι).support = q.support.map Subtype.val := Walk.support_map ι q
      rw [← h1, hsupp]
      exact (treePath_isPath hT₀ x₀ x).support_nodup
    exact Walk.IsPath.mk' (List.Nodup.of_map Subtype.val hnd)
  have hq_eq : q = treePath hT ⟨x₀, hX_sub x₀ hx₀⟩ x' := treePath_eq_of_isPath hT hq_path
  refine ⟨x', hxX, hq_eq ▸ ?_⟩
  have hmem : ∀ {a b : W} (p : T₀.Walk a b) (hp : ∀ z ∈ p.support, z ∈ (W' : Set W))
      {y : W'}, y.1 ∈ p.support → y ∈ (p.induce (W' : Set W) hp).support := by
    intro a b p hp y hy
    induction p with
    | @nil a =>
      simp only [Walk.support_nil, List.mem_singleton] at hy
      have hya : y = ⟨a, hp a (Walk.start_mem_support _)⟩ := Subtype.ext hy
      exact hya ▸ (Walk.induce (W' : Set W) Walk.nil hp).start_mem_support
    | @cons a c b hac tail ih =>
      simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hy ⊢
      rcases hy with hy' | hy'
      · exact .inl (Subtype.ext hy')
      · exact .inr (ih _ hy')
  exact hmem (treePath hT₀ x₀ x) _ hw_on

end TreeStarComb

end SimpleGraph
