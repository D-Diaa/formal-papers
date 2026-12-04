module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapGlueEdge

/-!
# Gluing Planar Combinatorial Maps Along a Simple Face Cycle

This module implements face-cycle gluing (`SimpleGraph.CombMap.exists_glueAlongFaceCycle`):
given two connected simple planar maps `M₁` and `M₂` with matching simple face cycles `F₁`
(in `M₁`) and `F₂.reverse` (in `M₂`) of length `k ≥ 3` and no common chord between
non-consecutive vertices of `F₁`/`F₂`, glues `M₂` into the face `F₁` of `M₁`, preserving
planarity, simplicity, and every other face cycle of `M₁` together with face distinctness.

## Main declarations

* `SimpleGraph.CombMap.exists_glueAlongFaceCycle`
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u₁ u₂ v₁ v₂

/-! ### Section 3: Gluing Along a Simple Face Cycle (`exists_glueAlongFaceCycle`) -/

/-- Glue a connected simple planar map `M₂` (with outer face cycle `F₂.reverse`) into a face
`F₁` of a connected simple planar map `M₁` (of matching length `k ≥ 3`), assuming no non-adjacent
pair of vertices on `F₁`/`F₂` is joined by a chord in both `M₁` and `M₂`.
Produces a connected simple planar map `M` on `V₁ ⊕ {v : V₂ // v ∉ F₂}`, together with an
embedding of all non-`F₁` darts of `M₁` that preserves every other face cycle and face
distinctness. -/
theorem exists_glueAlongFaceCycle
    {V₁ : Type u₁} {V₂ : Type u₂} {D₁ : Type v₁} {D₂ : Type v₂}
    [Fintype V₁] [Fintype V₂] [Fintype D₁] [Fintype D₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : CombMap V₁ D₁) (M₂ : CombMap V₂ D₂)
    (hP₁ : M₁.IsPlanar) (hS₁ : M₁.IsSimple) (hconn₁ : M₁.toSimpleGraph.Connected)
    (hP₂ : M₂.IsPlanar) (hS₂ : M₂.IsSimple) (hconn₂ : M₂.toSimpleGraph.Connected)
    {F₁ : List V₁} {F₂ : List V₂} {d₁ : D₁} {d₂ : D₂}
    (h3 : 3 ≤ F₁.length) (hlen : F₂.length = F₁.length)
    (hnd₁ : F₁.Nodup) (hnd₂ : F₂.Nodup)
    (hfc₁ : M₁.IsFaceCycleAt F₁ d₁) (hfc₂ : M₂.IsFaceCycleAt F₂.reverse d₂)
    (hnochord : ∀ i j : Fin F₁.length,
      M₁.toSimpleGraph.Adj (F₁.get i) (F₁.get j) →
      M₂.toSimpleGraph.Adj (F₂.get ⟨i.1, by omega⟩) (F₂.get ⟨j.1, by omega⟩) →
      (i.1 + 1) % F₁.length = j.1 ∨ (j.1 + 1) % F₁.length = i.1) :
    let V := V₁ ⊕ {v : V₂ // v ∉ F₂}
    ∃ (D : Type (max v₁ v₂)) (_ : Fintype D) (_ : DecidableEq D) (M : CombMap V D)
      (emb : {d : D₁ // M₁.faceOf d ≠ M₁.faceOf d₁} → D),
      M.IsPlanar ∧ M.IsSimple ∧ M.toSimpleGraph.Connected ∧
      (∀ (d : D₁) (hd : M₁.faceOf d ≠ M₁.faceOf d₁) (C' : List V₁),
        M₁.IsFaceCycleAt C' d → M.IsFaceCycleAt (C'.map Sum.inl) (emb ⟨d, hd⟩)) ∧
      (∀ x y : {d : D₁ // M₁.faceOf d ≠ M₁.faceOf d₁},
        M.faceOf (emb x) = M.faceOf (emb y) ↔ M₁.faceOf x.1 = M₁.faceOf y.1) ∧
      ∀ a b : V, M.toSimpleGraph.Adj a b ↔
        match a, b with
        | Sum.inl u, Sum.inl w =>
          M₁.toSimpleGraph.Adj u w ∨
          ∃ i j : Fin F₁.length, F₁.get i = u ∧ F₁.get j = w ∧
            M₂.toSimpleGraph.Adj (F₂.get ⟨i.1, by omega⟩) (F₂.get ⟨j.1, by omega⟩)
        | Sum.inr u, Sum.inr w => M₂.toSimpleGraph.Adj u.1 w.1
        | Sum.inl u, Sum.inr w =>
          ∃ i : Fin F₁.length, F₁.get i = u ∧
            M₂.toSimpleGraph.Adj (F₂.get ⟨i.1, by omega⟩) w.1
        | Sum.inr u, Sum.inl w =>
          ∃ i : Fin F₁.length, F₁.get i = w ∧
            M₂.toSimpleGraph.Adj u.1 (F₂.get ⟨i.1, by omega⟩) := by
  intro V
  classical
  let k := F₁.length
  have hpos : 0 < k := by omega
  have hnd₂r : F₂.reverse.Nodup := List.nodup_reverse.mpr hnd₂
  have h3r : 3 ≤ F₂.reverse.length := by rw [List.length_reverse, hlen]; exact h3
  -- Boundary dart indexing: `e₁ i` runs `F₁[i] → F₁[i+1]`, `e₂ i` runs `F₂[i+1] → F₂[i]`
  let e₁ : Fin k → D₁ := fun i ↦ (M₁.φ ^ i.1) d₁
  let jIdx : Fin k → Fin F₂.reverse.length := fun i ↦
    ⟨(k + k - 2 - i.1) % k, by rw [List.length_reverse, hlen]; exact Nat.mod_lt _ hpos⟩
  let e₂ : Fin k → D₂ := fun i ↦ (M₂.φ ^ (jIdx i).1) d₂
  have hjIdx_rev : ∀ i : Fin k, k - 1 - (jIdx i).1 = (i.1 + 1) % k := fun i ↦ by
    dsimp [jIdx]
    by_cases hlt : i.1 + 1 < k
    · have h1 : k + k - 2 - i.1 = (k - 2 - i.1) + k := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]; omega
    · have hi : i.1 = k - 1 := by omega
      rw [hi]
      have h1 : k + k - 2 - (k - 1) = k - 1 := by omega
      have h2 : k - 1 + 1 = k := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega), h2, Nat.mod_self]; omega
  have hjIdx_next : ∀ i : Fin k, ((jIdx i).1 + 1) % k = k - 1 - i.1 := fun i ↦ by
    dsimp [jIdx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : k + k - 2 - i.1 + 1 = (k - 1 - i.1) + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have he₁_src : ∀ i : Fin k, M₁.src (e₁ i) = F₁.get i := fun i ↦ hfc₁.2 i
  have he₁_tgt : ∀ i : Fin k, M₁.tgt (e₁ i) = F₁.get (finNext k h3 i) := fun i ↦
    hfc₁.tgt_pow hpos i
  have he₁_φ : ∀ i : Fin k, M₁.φ (e₁ i) = e₁ (finNext k h3 i) := fun i ↦ by
    change M₁.φ ((M₁.φ ^ i.1) d₁) = (M₁.φ ^ ((i.1 + 1) % k)) d₁
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    by_cases hlt : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt hlt]
    · have hi : i.1 + 1 = k := by omega
      rw [hi, Nat.mod_self, pow_zero, Equiv.Perm.one_apply]; exact hfc₁.1
  have he₂_src : ∀ i : Fin k, M₂.src (e₂ i) = F₂.get ⟨(finNext k h3 i).1, by omega⟩ := fun i ↦ by
    dsimp [e₂]
    rw [hfc₂.2 (jIdx i), List.get_eq_getElem, List.getElem_reverse]
    congr 1; rw [hlen]; exact hjIdx_rev i
  have he₂_tgt : ∀ i : Fin k, M₂.tgt (e₂ i) = F₂.get ⟨i.1, by omega⟩ := fun i ↦ by
    dsimp [e₂]
    rw [hfc₂.tgt_pow (by rw [List.length_reverse, hlen]; exact hpos) (jIdx i),
      List.get_eq_getElem, List.getElem_reverse]
    congr 1
    have hlenr : F₂.reverse.length = k := by rw [List.length_reverse, hlen]
    have hmod : ((jIdx i).1 + 1) % F₂.reverse.length = ((jIdx i).1 + 1) % k :=
      congrArg (fun n ↦ ((jIdx i).1 + 1) % n) hlenr
    change F₂.length - 1 - ((jIdx i).1 + 1) % F₂.reverse.length = i.1
    rw [hmod, hjIdx_next i, hlen]; omega
  have he₂_φ : ∀ i : Fin k, M₂.φ (e₂ i) = e₂ (finPrev k h3 i) := fun i ↦ by
    dsimp [e₂]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hlenr : F₂.reverse.length = k := by rw [List.length_reverse, hlen]
    have hnext_j : ((jIdx i).1 + 1) % k = (jIdx (finPrev k h3 i)).1 := by
      rw [hjIdx_next i]
      change k - 1 - i.1 = (k + k - 2 - (i.1 + k - 1) % k) % k
      by_cases h0 : i.1 = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega)]
        have h1 : k + k - 2 - (k - 1) = k - 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (show k - 1 < k by omega)]; omega
      · have h1 : i.1 + k - 1 = (i.1 - 1) + k := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show i.1 - 1 < k by omega)]
        have h2 : k + k - 2 - (i.1 - 1) = (k - 1 - i.1) + k := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (show k - 1 - i.1 < k by omega)]
    by_cases hlt : (jIdx i).1 + 1 < k
    · rw [← Nat.mod_eq_of_lt hlt, hnext_j]
    · have hfull : (jIdx i).1 + 1 = F₂.reverse.length := by omega
      rw [hfull, hfc₂.1]
      have h0 : (jIdx (finPrev k h3 i)).1 = 0 := by
        rw [← hnext_j, hfull, hlenr, Nat.mod_self]
      rw [h0, pow_zero, Equiv.Perm.one_apply]
  have he₁_inj : Function.Injective e₁ := fun i j hij ↦
    List.nodup_iff_injective_get.mp hnd₁ (by rw [← he₁_src i, ← he₁_src j, hij])
  have he₂_inj : Function.Injective e₂ := fun i j hij ↦ by
    have h1 : F₂.get ⟨i.1, by omega⟩ = F₂.get ⟨j.1, by omega⟩ := by
      rw [← he₂_tgt i, ← he₂_tgt j, hij]
    exact Fin.ext (Fin.mk.inj (List.nodup_iff_injective_get.mp hnd₂ h1))
  have he₁_face : ∀ i : Fin k, M₁.faceOf (e₁ i) = M₁.faceOf d₁ := fun i ↦ M₁.faceOf_φ_pow i.1 d₁
  have he₂_face : ∀ i : Fin k, M₂.faceOf (e₂ i) = M₂.faceOf d₂ := fun i ↦
    M₂.faceOf_φ_pow (jIdx i).1 d₂
  have hmem₁_iff : ∀ d : D₁, M₁.faceOf d = M₁.faceOf d₁ ↔ ∃ i : Fin k, e₁ i = d := fun d ↦ by
    rw [hfc₁.mem_orbit_iff hpos d]
    constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩
  have hmem₂_iff : ∀ e : D₂, M₂.faceOf e = M₂.faceOf d₂ ↔ ∃ i : Fin k, e₂ i = e := fun e ↦ by
    rw [hfc₂.mem_orbit_iff (by rw [List.length_reverse, hlen]; exact hpos) e]
    constructor
    · rintro ⟨m, rfl⟩
      have hm : m.1 < k := lt_of_lt_of_eq m.2 (by rw [List.length_reverse, hlen])
      let i : Fin k := ⟨(k + k - 2 - m.1) % k, Nat.mod_lt _ hpos⟩
      refine ⟨i, ?_⟩
      dsimp [e₂, jIdx]
      have hinv : (k + k - 2 - (k + k - 2 - m.1) % k) % k = m.1 := by
        by_cases hlt : m.1 < k - 1
        · have h1 : k + k - 2 - m.1 = (k - 2 - m.1) + k := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show k - 2 - m.1 < k by omega)]
          have h2 : k + k - 2 - (k - 2 - m.1) = m.1 + k := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
        · have hm' : m.1 = k - 1 := by omega
          rw [hm']
          have h1 : k + k - 2 - (k - 1) = k - 1 := by omega
          rw [h1, Nat.mod_eq_of_lt (show k - 1 < k by omega),
            h1, Nat.mod_eq_of_lt (show k - 1 < k by omega)]
      rw [hinv]
    · rintro ⟨i, rfl⟩; exact ⟨jIdx i, rfl⟩
  let D₁' := {d : D₁ // M₁.faceOf d ≠ M₁.faceOf d₁}
  let D₂' := {e : D₂ // M₂.faceOf e ≠ M₂.faceOf d₂}
  let D := ULift.{max v₁ v₂} D₁' ⊕ ULift.{max v₁ v₂} D₂'
  let mk₁ : D₁' → D := fun x ↦ Sum.inl (ULift.up x)
  let mk₂ : D₂' → D := fun y ↦ Sum.inr (ULift.up y)
  let p : Fin k → D₁' := fun i ↦ ⟨M₁.α (e₁ i), hfc₁.α_not_sameFace h3 hnd₁ i⟩
  let q : Fin k → D₂' := fun i ↦ ⟨M₂.α (e₂ i), hfc₂.α_not_sameFace h3r hnd₂r (jIdx i)⟩
  have hp_inj : Function.Injective p := fun i j hij ↦
    he₁_inj (M₁.α.injective (congrArg Subtype.val hij))
  have hq_inj : Function.Injective q := fun i j hij ↦
    he₂_inj (M₂.α.injective (congrArg Subtype.val hij))
  -- Vertex projection `toV : V₂ → V` mapping `F₂[i] ↦ inl F₁[i]`
  let toV : V₂ → V := fun v ↦
    if h : v ∈ F₂ then
      let idx := Nat.find (List.getElem_of_mem h)
      have hidx : idx < F₂.length := (Nat.find_spec (List.getElem_of_mem h)).1
      Sum.inl (F₁.get ⟨idx, by omega⟩)
    else Sum.inr ⟨v, h⟩
  have htoV_F₂ : ∀ i : Fin k, toV (F₂.get ⟨i.1, by omega⟩) = Sum.inl (F₁.get i) := fun i ↦ by
    have hmem : F₂.get ⟨i.1, by omega⟩ ∈ F₂ := List.get_mem F₂ ⟨i.1, by omega⟩
    simp only [toV, hmem, ↓reduceDIte]
    have hspec := Nat.find_spec (List.getElem_of_mem hmem)
    have heq : Nat.find (List.getElem_of_mem hmem) = i.1 := by
      have hget : F₂.get ⟨Nat.find (List.getElem_of_mem hmem), hspec.1⟩ = F₂.get ⟨i.1, by omega⟩ :=
        hspec.2
      exact congrArg Fin.val (List.nodup_iff_injective_get.mp hnd₂ hget)
    congr 2; exact Fin.ext heq
  have htoV_not_mem : ∀ (v : V₂) (hv : v ∉ F₂), toV v = Sum.inr ⟨v, hv⟩ := fun v hv ↦ by
    simp [toV, hv]
  have htoV_inj : Function.Injective toV := fun a b hab ↦ by
    by_cases ha : a ∈ F₂ <;> by_cases hb : b ∈ F₂
    · obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
      change toV (F₂.get ⟨ia, hia⟩) = toV (F₂.get ⟨ib, hib⟩) at hab
      rw [htoV_F₂ ⟨ia, by omega⟩, htoV_F₂ ⟨ib, by omega⟩] at hab
      have heq := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd₁ (Sum.inl.inj hab))
      dsimp at heq; congr 1
    · simp only [toV, ha, hb, ↓reduceDIte] at hab; simp at hab
    · simp only [toV, ha, hb, ↓reduceDIte] at hab; simp at hab
    · simp only [toV, ha, hb, ↓reduceDIte] at hab
      exact congrArg Subtype.val (Sum.inr.inj hab)
  let αFun : D → D := fun z ↦ match z with
    | Sum.inl ⟨x⟩ =>
      if h : ∃ i : Fin k, p i = x then mk₂ (q (Classical.choose h))
      else mk₁ ⟨M₁.α x.1, fun hface ↦ h (by
        obtain ⟨i, hi⟩ := (hmem₁_iff (M₁.α x.1)).mp hface
        exact ⟨i, Subtype.ext (by change M₁.α (e₁ i) = x.1; rw [hi, M₁.α_invol])⟩)⟩
    | Sum.inr ⟨y⟩ =>
      if h : ∃ i : Fin k, q i = y then mk₁ (p (Classical.choose h))
      else mk₂ ⟨M₂.α y.1, fun hface ↦ h (by
        obtain ⟨i, hi⟩ := (hmem₂_iff (M₂.α y.1)).mp hface
        exact ⟨i, Subtype.ext (by change M₂.α (e₂ i) = y.1; rw [hi, M₂.α_invol])⟩)⟩
  have hα_p : ∀ i : Fin k, αFun (mk₁ (p i)) = mk₂ (q i) := fun i ↦ by
    simp only [αFun, mk₁]
    have hex : ∃ j : Fin k, p j = p i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hp_inj (Classical.choose_spec hex)]
  have hα_q : ∀ i : Fin k, αFun (mk₂ (q i)) = mk₁ (p i) := fun i ↦ by
    simp only [αFun, mk₂]
    have hex : ∃ j : Fin k, q j = q i := ⟨i, rfl⟩
    simp only [hex, ↓reduceDIte]
    rw [hq_inj (Classical.choose_spec hex)]
  have hα_inl_of_ne : ∀ (x : D₁') (hx : ∀ i : Fin k, p i ≠ x),
      αFun (mk₁ x) = mk₁ ⟨M₁.α x.1, fun hface ↦ by
        obtain ⟨i, hi⟩ := (hmem₁_iff (M₁.α x.1)).mp hface
        exact hx i (Subtype.ext (by change M₁.α (e₁ i) = x.1; rw [hi, M₁.α_invol]))⟩ :=
    fun x hx ↦ by
      have hnot : ¬ ∃ i : Fin k, p i = x := by push Not; exact hx
      simp [αFun, mk₁, hnot]
  have hα_inr_of_ne : ∀ (y : D₂') (hy : ∀ i : Fin k, q i ≠ y),
      αFun (mk₂ y) = mk₂ ⟨M₂.α y.1, fun hface ↦ by
        obtain ⟨i, hi⟩ := (hmem₂_iff (M₂.α y.1)).mp hface
        exact hy i (Subtype.ext (by change M₂.α (e₂ i) = y.1; rw [hi, M₂.α_invol]))⟩ :=
    fun y hy ↦ by
      have hnot : ¬ ∃ i : Fin k, q i = y := by push Not; exact hy
      simp [αFun, mk₂, hnot]
  have hα_invol : ∀ z : D, αFun (αFun z) = z := fun z ↦ by
    cases z with
    | inl x =>
      rcases x with ⟨x⟩
      by_cases h : ∃ i : Fin k, p i = x
      · obtain ⟨i, rfl⟩ := h
        rw [show Sum.inl (ULift.up (p i)) = mk₁ (p i) from rfl, hα_p, hα_q]
      · push Not at h
        rw [show Sum.inl (ULift.up x) = mk₁ x from rfl, hα_inl_of_ne x h, hα_inl_of_ne]
        · exact congrArg mk₁ (Subtype.ext (M₁.α_invol x.1))
        · intro i heq
          exact x.2 (by
            have h1 : e₁ i = x.1 := M₁.α.injective (congrArg Subtype.val heq)
            rw [← h1]; exact he₁_face i)
    | inr y =>
      rcases y with ⟨y⟩
      by_cases h : ∃ i : Fin k, q i = y
      · obtain ⟨i, rfl⟩ := h
        rw [show Sum.inr (ULift.up (q i)) = mk₂ (q i) from rfl, hα_q, hα_p]
      · push Not at h
        rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, hα_inr_of_ne y h, hα_inr_of_ne]
        · exact congrArg mk₂ (Subtype.ext (M₂.α_invol y.1))
        · intro i heq
          exact y.2 (by
            have h1 : e₂ i = y.1 := M₂.α.injective (congrArg Subtype.val heq)
            rw [← h1]; exact he₂_face i)
  let α' : Equiv.Perm D := ⟨αFun, αFun, hα_invol, hα_invol⟩
  let φ₁_sub : Equiv.Perm D₁' :=
    M₁.φ.subtypePerm fun x ↦ by simp [M₁.faceOf_φ]
  let φ₂_sub : Equiv.Perm D₂' :=
    M₂.φ.subtypePerm fun y ↦ by simp [M₂.faceOf_φ]
  let φ₁' : Equiv.Perm (ULift.{max v₁ v₂} D₁') :=
    Equiv.ulift.trans (φ₁_sub.trans Equiv.ulift.symm)
  let φ₂' : Equiv.Perm (ULift.{max v₁ v₂} D₂') :=
    Equiv.ulift.trans (φ₂_sub.trans Equiv.ulift.symm)
  let φ' : Equiv.Perm D := Equiv.Perm.sumCongr φ₁' φ₂'
  let σ' : Equiv.Perm D := φ' * α'
  let src' : D → V := fun z ↦ match z with
    | Sum.inl ⟨x⟩ => Sum.inl (M₁.src x.1)
    | Sum.inr ⟨y⟩ => toV (M₂.src y.1)
  have hσ'_p : ∀ i : Fin k, σ' (mk₁ (p i)) = mk₂ (φ₂_sub (q i)) := fun i ↦ by
    change φ' (αFun (mk₁ (p i))) = _; rw [hα_p]; rfl
  have hσ'_q : ∀ i : Fin k, σ' (mk₂ (q i)) = mk₁ (φ₁_sub (p i)) := fun i ↦ by
    change φ' (αFun (mk₂ (q i))) = _; rw [hα_q]; rfl
  have hσ'_inl_of_ne : ∀ (x : D₁') (hx : ∀ i : Fin k, p i ≠ x),
      σ' (mk₁ x) = mk₁ ⟨M₁.σ x.1, fun hface ↦ by
        obtain ⟨i, hi⟩ := (hmem₁_iff (M₁.σ x.1)).mp hface
        have hx' : x.1 = M₁.α (e₁ (finPrev k h3 i)) := by
          apply M₁.σ.injective
          rw [← hi, ← M₁.φ_apply, he₁_φ, finNext_finPrev]
        exact hx (finPrev k h3 i) (Subtype.ext hx'.symm)⟩ := fun x hx ↦ by
    change φ' (αFun (mk₁ x)) = _
    rw [hα_inl_of_ne x hx]
    exact congrArg mk₁ (Subtype.ext (by
      change M₁.φ (M₁.α x.1) = M₁.σ x.1
      rw [M₁.φ_apply, M₁.α_invol]))
  have hσ'_inr_of_ne : ∀ (y : D₂') (hy : ∀ i : Fin k, q i ≠ y),
      σ' (mk₂ y) = mk₂ ⟨M₂.σ y.1, fun hface ↦ by
        obtain ⟨i, hi⟩ := (hmem₂_iff (M₂.σ y.1)).mp hface
        have hy' : y.1 = M₂.α (e₂ (finNext k h3 i)) := by
          apply M₂.σ.injective
          rw [← hi, ← M₂.φ_apply, he₂_φ, finPrev_finNext]
        exact hy (finNext k h3 i) (Subtype.ext hy'.symm)⟩ := fun y hy ↦ by
    change φ' (αFun (mk₂ y)) = _
    rw [hα_inr_of_ne y hy]
    exact congrArg mk₂ (Subtype.ext (by
      change M₂.φ (M₂.α y.1) = M₂.σ y.1
      rw [M₂.φ_apply, M₂.α_invol]))
  have hsrc_σ' : ∀ z : D, src' (σ' z) = src' z := fun z ↦ by
    cases z with
    | inl x =>
      rcases x with ⟨x⟩
      by_cases h : ∃ i : Fin k, p i = x
      · obtain ⟨i, rfl⟩ := h
        rw [show Sum.inl (ULift.up (p i)) = mk₁ (p i) from rfl, hσ'_p]
        change toV (M₂.src (M₂.φ (M₂.α (e₂ i)))) = Sum.inl (M₁.src (M₁.α (e₁ i)))
        rw [M₂.src_φ, M₂.tgt_α, he₂_src, htoV_F₂, M₁.src_α, he₁_tgt]
      · push Not at h
        rw [show Sum.inl (ULift.up x) = mk₁ x from rfl, hσ'_inl_of_ne x h]
        exact congrArg Sum.inl (M₁.src_σ x.1)
    | inr y =>
      rcases y with ⟨y⟩
      by_cases h : ∃ i : Fin k, q i = y
      · obtain ⟨i, rfl⟩ := h
        rw [show Sum.inr (ULift.up (q i)) = mk₂ (q i) from rfl, hσ'_q]
        change Sum.inl (M₁.src (M₁.φ (M₁.α (e₁ i)))) = toV (M₂.src (M₂.α (e₂ i)))
        rw [M₁.src_φ, M₁.tgt_α, he₁_src, M₂.src_α, he₂_tgt, htoV_F₂]
      · push Not at h
        rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, hσ'_inr_of_ne y h]
        exact congrArg toV (M₂.src_σ y.1)
  have hσ'_trans : ∀ z₁ z₂ : D, src' z₁ = src' z₂ → ∃ n : ℕ, (σ' ^ n) z₁ = z₂ := by
    have hreach_F1 : ∀ (i : Fin k) (x : D₁'), M₁.src x.1 = F₁.get i →
        σ'.SameCycle (mk₁ x) (mk₁ (p (finPrev k h3 i))) := by
      intro i x hx
      let i' := finPrev k h3 i
      have hpre_eq : M₁.σ.symm (e₁ i) = (p i').1 := by
        apply M₁.σ.injective; rw [M₁.σ.apply_symm_apply]
        change e₁ i = M₁.φ (e₁ i'); rw [he₁_φ, finNext_finPrev]
      have hS_vert : ∀ d : D₁, M₁.src d = M₁.src (e₁ i) → d ≠ e₁ i →
          M₁.faceOf d ≠ M₁.faceOf d₁ := fun d hsd hne hface ↦ by
        obtain ⟨j, rfl⟩ := (hmem₁_iff d).mp hface
        have hij : j = i := List.nodup_iff_injective_get.mp hnd₁ (by rw [← he₁_src, ← he₁_src, hsd])
        exact hne (congrArg e₁ hij)
      obtain ⟨m, hm, hall⟩ := reach_pred_avoid M₁ (d_del := e₁ i)
        (S := fun d ↦ M₁.faceOf d ≠ M₁.faceOf d₁)
        (by simp [he₁_face]) hS_vert
        (hx.trans (he₁_src i).symm) x.2
      have hpow : ∀ j ≤ m, ∃ hj : M₁.faceOf ((M₁.σ ^ j) x.1) ≠ M₁.faceOf d₁,
          (σ' ^ j) (mk₁ x) = mk₁ ⟨(M₁.σ ^ j) x.1, hj⟩ := by
        intro j hj
        induction j with
        | zero => exact ⟨x.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj', hstep⟩ := ih (Nat.le_of_succ_le hj)
          have hinfo := hall j hj
          have hnp : ∀ r : Fin k, p r ≠ ⟨(M₁.σ ^ j) x.1, hj'⟩ := fun r heq ↦ by
            have heqv : M₁.α (e₁ r) = (M₁.σ ^ j) x.1 := congrArg Subtype.val heq
            have hsrc_r : F₁.get (finNext k h3 r) = F₁.get i := by
              rw [← he₁_tgt, ← M₁.src_α, heqv, M₁.src_σ_pow, hx]
            have hr : r = i' := by
              have := List.nodup_iff_injective_get.mp hnd₁ hsrc_r
              rw [← finPrev_finNext k h3 r, this]
            exact hinfo.1 (by rw [hpre_eq, ← hr]; exact heqv.symm)
          have hface_next : M₁.faceOf ((M₁.σ ^ (j + 1)) x.1) ≠ M₁.faceOf d₁ := by
            rw [pow_succ', Equiv.Perm.mul_apply]
            refine hS_vert _ (by rw [M₁.src_σ, M₁.src_σ_pow, hx, he₁_src]) fun h ↦ ?_
            exact hinfo.1 (by rw [← h, M₁.σ.symm_apply_apply])
          refine ⟨hface_next, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inl_of_ne _ hnp]
          exact congrArg mk₁ (Subtype.ext (by
            change M₁.σ ((M₁.σ ^ j) x.1) = (M₁.σ ^ (j + 1)) x.1
            rw [pow_succ', Equiv.Perm.mul_apply]))
      obtain ⟨hm', hpow_m⟩ := hpow m le_rfl
      exact ⟨(m : ℤ), by
        rw [zpow_natCast, hpow_m]; exact congrArg mk₁ (Subtype.ext (hm.trans hpre_eq))⟩
    have hreach_F2 : ∀ (i : Fin k) (y : D₂'), M₂.src y.1 = F₂.get ⟨i.1, by omega⟩ →
        σ'.SameCycle (mk₂ y) (mk₂ (q i)) := by
      intro i y hy
      let i' := finPrev k h3 i
      have hpre_eq : M₂.σ.symm (e₂ i') = (q i).1 := by
        apply M₂.σ.injective; rw [M₂.σ.apply_symm_apply]
        change e₂ i' = M₂.φ (e₂ i); rw [he₂_φ]
      have hsrc_e2 : M₂.src (e₂ i') = F₂.get ⟨i.1, by omega⟩ := by
        rw [he₂_src]; congr 1
        exact Fin.ext (congrArg (Fin.val (n := k)) (finNext_finPrev k h3 i))
      have hS_vert : ∀ e : D₂, M₂.src e = M₂.src (e₂ i') → e ≠ e₂ i' →
          M₂.faceOf e ≠ M₂.faceOf d₂ := fun e hse hne hface ↦ by
        obtain ⟨r, rfl⟩ := (hmem₂_iff e).mp hface
        have h1 : F₂.get ⟨(finNext k h3 r).1, by omega⟩ = F₂.get ⟨i.1, by omega⟩ := by
          rw [← he₂_src, hse, hsrc_e2]
        have hr : finNext k h3 r = i :=
          Fin.ext (Fin.mk.inj (List.nodup_iff_injective_get.mp hnd₂ h1))
        exact hne (congrArg e₂ (by rw [← finPrev_finNext k h3 r, hr]))
      obtain ⟨m, hm, hall⟩ := reach_pred_avoid M₂ (d_del := e₂ i')
        (S := fun e ↦ M₂.faceOf e ≠ M₂.faceOf d₂)
        (by simp [he₂_face]) hS_vert
        (hy.trans hsrc_e2.symm) y.2
      have hpow : ∀ j ≤ m, ∃ hj : M₂.faceOf ((M₂.σ ^ j) y.1) ≠ M₂.faceOf d₂,
          (σ' ^ j) (mk₂ y) = mk₂ ⟨(M₂.σ ^ j) y.1, hj⟩ := by
        intro j hj
        induction j with
        | zero => exact ⟨y.2, rfl⟩
        | succ j ih =>
          obtain ⟨hj', hstep⟩ := ih (Nat.le_of_succ_le hj)
          have hinfo := hall j hj
          have hnq : ∀ r : Fin k, q r ≠ ⟨(M₂.σ ^ j) y.1, hj'⟩ := fun r heq ↦ by
            have heqv : M₂.α (e₂ r) = (M₂.σ ^ j) y.1 := congrArg Subtype.val heq
            have hsrc_r : F₂.get ⟨r.1, by omega⟩ = F₂.get ⟨i.1, by omega⟩ := by
              rw [← he₂_tgt, ← M₂.src_α, heqv, M₂.src_σ_pow, hy]
            have hr : r = i :=
              Fin.ext (Fin.mk.inj (List.nodup_iff_injective_get.mp hnd₂ hsrc_r))
            exact hinfo.1 (by rw [hpre_eq, ← hr]; exact heqv.symm)
          have hface_next : M₂.faceOf ((M₂.σ ^ (j + 1)) y.1) ≠ M₂.faceOf d₂ := by
            rw [pow_succ', Equiv.Perm.mul_apply]
            refine hS_vert _ (by rw [M₂.src_σ, M₂.src_σ_pow, hy, hsrc_e2]) fun h ↦ ?_
            exact hinfo.1 (by rw [← h, M₂.σ.symm_apply_apply])
          refine ⟨hface_next, ?_⟩
          rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inr_of_ne _ hnq]
          exact congrArg mk₂ (Subtype.ext (by
            change M₂.σ ((M₂.σ ^ j) y.1) = (M₂.σ ^ (j + 1)) y.1
            rw [pow_succ', Equiv.Perm.mul_apply]))
      obtain ⟨hm', hpow_m⟩ := hpow m le_rfl
      exact ⟨(m : ℤ), by
        rw [zpow_natCast, hpow_m]; exact congrArg mk₂ (Subtype.ext (hm.trans hpre_eq))⟩
    have hlink : ∀ i : Fin k, σ'.SameCycle (mk₁ (p (finPrev k h3 i))) (mk₂ (q i)) := fun i ↦ by
      have hstep : σ' (mk₁ (p (finPrev k h3 i))) = mk₂ (φ₂_sub (q (finPrev k h3 i))) := hσ'_p _
      have hsrc_next : M₂.src (φ₂_sub (q (finPrev k h3 i))).1 = F₂.get ⟨i.1, by omega⟩ := by
        change M₂.src (M₂.φ (M₂.α (e₂ (finPrev k h3 i)))) = _
        rw [M₂.src_φ, M₂.tgt_α, he₂_src]
        congr 1; exact Fin.ext (congrArg (Fin.val (n := k)) (finNext_finPrev k h3 i))
      exact Equiv.Perm.SameCycle.trans ⟨1, by simpa using hstep⟩ (hreach_F2 i _ hsrc_next)
    intro z₁ z₂ h12
    have hsc : σ'.SameCycle z₁ z₂ := by
      cases hv : src' z₁ with
      | inl v =>
        by_cases hmem : v ∈ F₁
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
          let i : Fin k := ⟨idx, hidx⟩
          have h1 : σ'.SameCycle z₁ (mk₂ (q i)) := by
            cases z₁ with
            | inl x =>
              rcases x with ⟨x⟩
              exact (hreach_F1 i x (Sum.inl.inj hv)).trans (hlink i)
            | inr y =>
              rcases y with ⟨y⟩
              have hy : M₂.src y.1 = F₂.get ⟨i.1, by omega⟩ :=
                htoV_inj (hv.trans (htoV_F₂ i).symm)
              exact hreach_F2 i y hy
          have h2 : σ'.SameCycle z₂ (mk₂ (q i)) := by
            have hv2 : src' z₂ = Sum.inl (F₁.get i) := h12.symm.trans hv
            cases z₂ with
            | inl x =>
              rcases x with ⟨x⟩
              exact (hreach_F1 i x (Sum.inl.inj hv2)).trans (hlink i)
            | inr y =>
              rcases y with ⟨y⟩
              have hy : M₂.src y.1 = F₂.get ⟨i.1, by omega⟩ :=
                htoV_inj (hv2.trans (htoV_F₂ i).symm)
              exact hreach_F2 i y hy
          exact h1.trans h2.symm
        · have hnot_inr : ∀ y : D₂', src' (mk₂ y) ≠ Sum.inl v := fun y hy ↦ by
            by_cases hm2 : M₂.src y.1 ∈ F₂
            · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hm2
              change toV (M₂.src y.1) = Sum.inl v at hy
              rw [← hget] at hy
              change toV (F₂.get ⟨idx, hidx⟩) = Sum.inl v at hy
              rw [htoV_F₂ ⟨idx, by omega⟩] at hy
              exact hmem (Sum.inl.inj hy ▸ List.get_mem F₁ ⟨idx, by omega⟩)
            · change toV (M₂.src y.1) = Sum.inl v at hy
              rw [htoV_not_mem _ hm2] at hy; simp at hy
          cases z₁ with
          | inr y => rcases y with ⟨y⟩; exact absurd hv (hnot_inr y)
          | inl x₁' =>
            rcases x₁' with ⟨x₁'⟩
            have hv2 : src' z₂ = Sum.inl v := h12.symm.trans hv
            cases z₂ with
            | inr y => rcases y with ⟨y⟩; exact absurd hv2 (hnot_inr y)
            | inl x₂' =>
              rcases x₂' with ⟨x₂'⟩
              have hs1 : M₁.src x₁'.1 = v := Sum.inl.inj hv
              have hs2 : M₁.src x₂'.1 = v := Sum.inl.inj hv2
              obtain ⟨n, hn⟩ := M₁.σ_trans x₁'.1 x₂'.1 (hs1.trans hs2.symm)
              have hpow : ∀ j : ℕ, ∃ hj : M₁.faceOf ((M₁.σ ^ j) x₁'.1) ≠ M₁.faceOf d₁,
                  (σ' ^ j) (mk₁ x₁') = mk₁ ⟨(M₁.σ ^ j) x₁'.1, hj⟩ := fun j ↦ by
                induction j with
                | zero => exact ⟨x₁'.2, rfl⟩
                | succ j ih =>
                  obtain ⟨hj', hstep⟩ := ih
                  have hsrcj : M₁.src ((M₁.σ ^ j) x₁'.1) = v := by rw [M₁.src_σ_pow, hs1]
                  have hnp : ∀ r : Fin k, p r ≠ ⟨(M₁.σ ^ j) x₁'.1, hj'⟩ := fun r heq ↦ hmem (by
                    have heqv : M₁.α (e₁ r) = (M₁.σ ^ j) x₁'.1 := congrArg Subtype.val heq
                    rw [← hsrcj, ← heqv, M₁.src_α, he₁_tgt]
                    exact List.get_mem F₁ _)
                  have hfn : M₁.faceOf ((M₁.σ ^ (j + 1)) x₁'.1) ≠ M₁.faceOf d₁ := fun hf ↦ by
                    obtain ⟨r, hr⟩ := (hmem₁_iff _).mp hf
                    exact hmem (by
                      have hsr : M₁.src ((M₁.σ ^ (j + 1)) x₁'.1) = v := by rw [M₁.src_σ_pow, hs1]
                      rw [← hsr, ← hr, he₁_src]; exact List.get_mem F₁ _)
                  refine ⟨hfn, ?_⟩
                  rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inl_of_ne _ hnp]
                  exact congrArg mk₁ (Subtype.ext (by
                    change M₁.σ ((M₁.σ ^ j) x₁'.1) = (M₁.σ ^ (j + 1)) x₁'.1
                    rw [pow_succ', Equiv.Perm.mul_apply]))
              obtain ⟨hn', hpow_n⟩ := hpow n
              exact ⟨(n : ℤ), by rw [zpow_natCast, hpow_n]; exact congrArg mk₁ (Subtype.ext hn)⟩
      | inr v =>
        cases z₁ with
        | inl _ => simp [src'] at hv
        | inr y₁' =>
          rcases y₁' with ⟨y₁'⟩
          have hv2 : src' z₂ = Sum.inr v := h12.symm.trans hv
          cases z₂ with
          | inl _ => simp [src'] at hv2
          | inr y₂' =>
            rcases y₂' with ⟨y₂'⟩
            have hy1 : M₂.src y₁'.1 = v.1 := htoV_inj (hv.trans (htoV_not_mem v.1 v.2).symm)
            have hy2 : M₂.src y₂'.1 = v.1 := htoV_inj (hv2.trans (htoV_not_mem v.1 v.2).symm)
            obtain ⟨n, hn⟩ := M₂.σ_trans y₁'.1 y₂'.1 (hy1.trans hy2.symm)
            have hpow : ∀ j : ℕ, ∃ hj : M₂.faceOf ((M₂.σ ^ j) y₁'.1) ≠ M₂.faceOf d₂,
                (σ' ^ j) (mk₂ y₁') = mk₂ ⟨(M₂.σ ^ j) y₁'.1, hj⟩ := fun j ↦ by
              induction j with
              | zero => exact ⟨y₁'.2, rfl⟩
              | succ j ih =>
                obtain ⟨hj', hstep⟩ := ih
                have hsrcj : M₂.src ((M₂.σ ^ j) y₁'.1) = v.1 := by rw [M₂.src_σ_pow, hy1]
                have hnq : ∀ r : Fin k, q r ≠ ⟨(M₂.σ ^ j) y₁'.1, hj'⟩ := fun r heq ↦ v.2 (by
                  have heqv : M₂.α (e₂ r) = (M₂.σ ^ j) y₁'.1 := congrArg Subtype.val heq
                  rw [← hsrcj, ← heqv, M₂.src_α, he₂_tgt]
                  exact List.get_mem F₂ _)
                have hfn : M₂.faceOf ((M₂.σ ^ (j + 1)) y₁'.1) ≠ M₂.faceOf d₂ := fun hf ↦ by
                  obtain ⟨r, hr⟩ := (hmem₂_iff _).mp hf
                  exact v.2 (by
                    have hsr : M₂.src ((M₂.σ ^ (j + 1)) y₁'.1) = v.1 := by rw [M₂.src_σ_pow, hy1]
                    rw [← hsr, ← hr, he₂_src]; exact List.get_mem F₂ _)
                refine ⟨hfn, ?_⟩
                rw [pow_succ', Equiv.Perm.mul_apply, hstep, hσ'_inr_of_ne _ hnq]
                exact congrArg mk₂ (Subtype.ext (by
                  change M₂.σ ((M₂.σ ^ j) y₁'.1) = (M₂.σ ^ (j + 1)) y₁'.1
                  rw [pow_succ', Equiv.Perm.mul_apply]))
            obtain ⟨hn', hpow_n⟩ := hpow n
            exact ⟨(n : ℤ), by rw [zpow_natCast, hpow_n]; exact congrArg mk₂ (Subtype.ext hn)⟩
    exact hsc.exists_nat_pow_eq
  let M : CombMap V D :=
    { α := α'
      α_invol := hα_invol
      α_ne := fun z h ↦ by
        cases z with
        | inl x =>
          rcases x with ⟨x⟩
          by_cases hx : ∃ i : Fin k, p i = x
          · obtain ⟨i, rfl⟩ := hx
            change αFun (mk₁ (p i)) = mk₁ (p i) at h
            rw [hα_p] at h; simp [mk₁, mk₂] at h
          · push Not at hx
            change αFun (mk₁ x) = mk₁ x at h
            rw [hα_inl_of_ne x hx] at h
            exact M₁.α_ne x.1 (congrArg Subtype.val (ULift.up.inj (Sum.inl.inj h)))
        | inr y =>
          rcases y with ⟨y⟩
          by_cases hy : ∃ i : Fin k, q i = y
          · obtain ⟨i, rfl⟩ := hy
            change αFun (mk₂ (q i)) = mk₂ (q i) at h
            rw [hα_q] at h; simp [mk₁, mk₂] at h
          · push Not at hy
            change αFun (mk₂ y) = mk₂ y at h
            rw [hα_inr_of_ne y hy] at h
            exact M₂.α_ne y.1 (congrArg Subtype.val (ULift.up.inj (Sum.inr.inj h)))
      σ := σ'
      src := src'
      src_σ := hsrc_σ'
      σ_trans := hσ'_trans }
  have hMφ : M.φ = φ' := by
    ext z; rw [M.φ_apply]; change φ' (αFun (αFun z)) = φ' z; rw [hα_invol]
  have htgt_inl : ∀ x : D₁', M.tgt (mk₁ x) = Sum.inl (M₁.tgt x.1) := fun x ↦ by
    rw [← M.src_α]
    by_cases hx : ∃ i : Fin k, p i = x
    · obtain ⟨i, rfl⟩ := hx
      change src' (αFun (mk₁ (p i))) = _
      rw [hα_p]
      change toV (M₂.src (M₂.α (e₂ i))) = Sum.inl (M₁.tgt (M₁.α (e₁ i)))
      rw [M₂.src_α, he₂_tgt, htoV_F₂, M₁.tgt_α, he₁_src]
    · push Not at hx
      change src' (αFun (mk₁ x)) = _
      rw [hα_inl_of_ne x hx]
      exact congrArg Sum.inl (M₁.src_α x.1)
  have htgt_inr : ∀ y : D₂', M.tgt (mk₂ y) = toV (M₂.tgt y.1) := fun y ↦ by
    rw [← M.src_α]
    by_cases hy : ∃ i : Fin k, q i = y
    · obtain ⟨i, rfl⟩ := hy
      change src' (αFun (mk₂ (q i))) = _
      rw [hα_q]
      change Sum.inl (M₁.src (M₁.α (e₁ i))) = toV (M₂.tgt (M₂.α (e₂ i)))
      rw [M₁.src_α, he₁_tgt, M₂.tgt_α, he₂_src, htoV_F₂]
    · push Not at hy
      change src' (αFun (mk₂ y)) = _
      rw [hα_inr_of_ne y hy]
      exact congrArg toV (M₂.src_α y.1)
  have hS : M.IsSimple := by
    refine ⟨fun z h ↦ ?_, fun z₁ z₂ hs ht ↦ ?_⟩
    · cases z with
      | inl x =>
        rcases x with ⟨x⟩; rw [show Sum.inl (ULift.up x) = mk₁ x from rfl, htgt_inl] at h
        exact hS₁.1 x.1 (Sum.inl.inj h)
      | inr y =>
        rcases y with ⟨y⟩; rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, htgt_inr] at h
        exact hS₂.1 y.1 (htoV_inj h)
    · have hcross : ∀ (x : D₁') (y : D₂'),
          Sum.inl (M₁.src x.1) = toV (M₂.src y.1) →
          Sum.inl (M₁.tgt x.1) = toV (M₂.tgt y.1) → False := fun x y hs' ht' ↦ by
        have hm1 : M₂.src y.1 ∈ F₂ := by
          by_contra hnm; rw [htoV_not_mem _ hnm] at hs'; simp at hs'
        have hm2 : M₂.tgt y.1 ∈ F₂ := by
          by_contra hnm; rw [htoV_not_mem _ hnm] at ht'; simp at ht'
        obtain ⟨i, hi, his⟩ := List.getElem_of_mem hm1
        obtain ⟨j, hj, hjt⟩ := List.getElem_of_mem hm2
        let i' : Fin k := ⟨i, by omega⟩
        let j' : Fin k := ⟨j, by omega⟩
        have hxs : M₁.src x.1 = F₁.get i' := by
          have h1 : toV (M₂.src y.1) = Sum.inl (F₁.get i') := by
            rw [← his]; exact htoV_F₂ i'
          exact Sum.inl.inj (hs'.trans h1)
        have hxt : M₁.tgt x.1 = F₁.get j' := by
          have h1 : toV (M₂.tgt y.1) = Sum.inl (F₁.get j') := by
            rw [← hjt]; exact htoV_F₂ j'
          exact Sum.inl.inj (ht'.trans h1)
        have hadj1 : M₁.toSimpleGraph.Adj (F₁.get i') (F₁.get j') :=
          ⟨by rw [← hxs, ← hxt]; exact hS₁.1 x.1, x.1, hxs, hxt⟩
        have his' : F₂.get ⟨i'.1, by omega⟩ = M₂.src y.1 := his
        have hjt' : F₂.get ⟨j'.1, by omega⟩ = M₂.tgt y.1 := hjt
        have hadj2 : M₂.toSimpleGraph.Adj (F₂.get ⟨i'.1, by omega⟩) (F₂.get ⟨j'.1, by omega⟩) :=
          ⟨by rw [his', hjt']; exact hS₂.1 y.1, y.1, his'.symm, hjt'.symm⟩
        rcases hnochord i' j' hadj1 hadj2 with hnext | hprev
        · have hj_eq : j' = finNext k h3 i' := Fin.ext hnext.symm
          have hx_eq : x.1 = e₁ i' := hS₁.2 x.1 (e₁ i')
            (hxs.trans (he₁_src i').symm) (hxt.trans (by rw [hj_eq, he₁_tgt]))
          exact x.2 (by rw [hx_eq]; exact he₁_face i')
        · have hi_eq : i' = finNext k h3 j' := Fin.ext hprev.symm
          have hy_eq : y.1 = e₂ j' := hS₂.2 y.1 (e₂ j')
            (his'.symm.trans (by
              rw [he₂_src j']; congr 1; exact Fin.ext (congrArg (Fin.val (n := k)) hi_eq)))
            (hjt'.symm.trans (he₂_tgt j').symm)
          exact y.2 (by rw [hy_eq]; exact he₂_face j')
      cases z₁ with
      | inl x₁' =>
        rcases x₁' with ⟨x₁'⟩
        cases z₂ with
        | inl x₂' =>
          rcases x₂' with ⟨x₂'⟩
          rw [show Sum.inl (ULift.up x₁') = mk₁ x₁' from rfl,
            show Sum.inl (ULift.up x₂') = mk₁ x₂' from rfl, htgt_inl, htgt_inl] at ht
          exact congrArg mk₁ (Subtype.ext (hS₁.2 x₁'.1 x₂'.1 (Sum.inl.inj hs) (Sum.inl.inj ht)))
        | inr y₂' =>
          rcases y₂' with ⟨y₂'⟩
          rw [show Sum.inl (ULift.up x₁') = mk₁ x₁' from rfl,
            show Sum.inr (ULift.up y₂') = mk₂ y₂' from rfl, htgt_inl, htgt_inr] at ht
          exact False.elim (hcross x₁' y₂' hs ht)
      | inr y₁' =>
        rcases y₁' with ⟨y₁'⟩
        cases z₂ with
        | inl x₂' =>
          rcases x₂' with ⟨x₂'⟩
          rw [show Sum.inr (ULift.up y₁') = mk₂ y₁' from rfl,
            show Sum.inl (ULift.up x₂') = mk₁ x₂' from rfl, htgt_inr, htgt_inl] at ht
          exact False.elim (hcross x₂' y₁' hs.symm ht.symm)
        | inr y₂' =>
          rcases y₂' with ⟨y₂'⟩
          rw [show Sum.inr (ULift.up y₁') = mk₂ y₁' from rfl,
            show Sum.inr (ULift.up y₂') = mk₂ y₂' from rfl, htgt_inr, htgt_inr] at ht
          exact congrArg mk₂ (Subtype.ext (hS₂.2 y₁'.1 y₂'.1 (htoV_inj hs) (htoV_inj ht)))
  have hadj : ∀ a b : V, M.toSimpleGraph.Adj a b ↔
      match a, b with
      | Sum.inl u, Sum.inl w =>
        M₁.toSimpleGraph.Adj u w ∨
        ∃ i j : Fin F₁.length, F₁.get i = u ∧ F₁.get j = w ∧
          M₂.toSimpleGraph.Adj (F₂.get ⟨i.1, by omega⟩) (F₂.get ⟨j.1, by omega⟩)
      | Sum.inr u, Sum.inr w => M₂.toSimpleGraph.Adj u.1 w.1
      | Sum.inl u, Sum.inr w =>
        ∃ i : Fin F₁.length, F₁.get i = u ∧
          M₂.toSimpleGraph.Adj (F₂.get ⟨i.1, by omega⟩) w.1
      | Sum.inr u, Sum.inl w =>
        ∃ i : Fin F₁.length, F₁.get i = w ∧
          M₂.toSimpleGraph.Adj u.1 (F₂.get ⟨i.1, by omega⟩) := by
    have htoV_inl_iff : ∀ (v : V₂) (u : V₁),
        toV v = Sum.inl u ↔ ∃ i : Fin k, F₁.get i = u ∧ F₂.get ⟨i.1, by omega⟩ = v := fun v u ↦ by
      constructor
      · intro h
        have hmem : v ∈ F₂ := by
          by_contra hnm; rw [htoV_not_mem _ hnm] at h; simp at h
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
        have h1 := htoV_F₂ ⟨idx, by omega⟩
        exact ⟨⟨idx, by omega⟩, Sum.inl.inj (h1.symm.trans h), rfl⟩
      · rintro ⟨i, rfl, rfl⟩; exact htoV_F₂ i
    have htoV_inr_iff : ∀ (v : V₂) (w : {v : V₂ // v ∉ F₂}),
        toV v = Sum.inr w ↔ v = w.1 := fun v w ↦ by
      constructor
      · intro h; exact htoV_inj (h.trans (htoV_not_mem w.1 w.2).symm)
      · rintro rfl; exact htoV_not_mem w.1 w.2
    intro a b
    simp only [toSimpleGraph_adj]
    cases a with
    | inl u =>
      cases b with
      | inl w =>
        constructor
        · rintro ⟨hne, (x | y), hs, ht⟩
          · rcases x with ⟨x⟩
            rw [show Sum.inl (ULift.up x) = mk₁ x from rfl, htgt_inl] at ht
            exact Or.inl ⟨fun h ↦ hne (congrArg Sum.inl h), x.1, Sum.inl.inj hs, Sum.inl.inj ht⟩
          · rcases y with ⟨y⟩
            rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, htgt_inr] at ht
            obtain ⟨i, rfl, his⟩ := (htoV_inl_iff _ _).mp hs
            obtain ⟨j, rfl, hjt⟩ := (htoV_inl_iff _ _).mp ht
            exact Or.inr ⟨i, j, rfl, rfl,
              ⟨by rw [his, hjt]; exact hS₂.1 y.1, y.1, his.symm, hjt.symm⟩⟩
        · rintro (⟨hne, d, rfl, rfl⟩ | ⟨i, j, rfl, rfl, hne, e, hs, ht⟩)
          · by_cases hf : M₁.faceOf d = M₁.faceOf d₁
            · obtain ⟨i, rfl⟩ := (hmem₁_iff d).mp hf
              refine ⟨fun h ↦ hne (Sum.inl.inj h), mk₂ (q i), ?_, ?_⟩
              · change toV (M₂.src (M₂.α (e₂ i))) = Sum.inl (M₁.src (e₁ i))
                rw [M₂.src_α, he₂_tgt, htoV_F₂, he₁_src]
              · rw [htgt_inr, M₂.tgt_α, he₂_src, htoV_F₂, he₁_tgt]
            · exact ⟨fun h ↦ hne (Sum.inl.inj h), mk₁ ⟨d, hf⟩, rfl, htgt_inl ⟨d, hf⟩⟩
          · by_cases hf : M₂.faceOf e = M₂.faceOf d₂
            · obtain ⟨r, rfl⟩ := (hmem₂_iff e).mp hf
              have hir : i = finNext k h3 r := by
                have h1 : F₂.get ⟨i.1, by omega⟩ = F₂.get ⟨(finNext k h3 r).1, by omega⟩ :=
                  hs.symm.trans (he₂_src r)
                exact Fin.ext (Fin.mk.inj (List.nodup_iff_injective_get.mp hnd₂ h1))
              have hjr : j = r := by
                have h1 : F₂.get ⟨j.1, by omega⟩ = F₂.get ⟨r.1, by omega⟩ :=
                  ht.symm.trans (he₂_tgt r)
                exact Fin.ext (Fin.mk.inj (List.nodup_iff_injective_get.mp hnd₂ h1))
              refine ⟨fun h ↦ hne (by
                have hij : i = j := List.nodup_iff_injective_get.mp hnd₁ (Sum.inl.inj h)
                rw [hij]), mk₁ (p r), ?_, ?_⟩
              · change Sum.inl (M₁.src (M₁.α (e₁ r))) = Sum.inl (F₁.get i)
                rw [M₁.src_α, he₁_tgt, hir]
              · rw [htgt_inl, M₁.tgt_α, he₁_src, hjr]
            · refine ⟨fun h ↦ hne (by
                have hij : i = j := List.nodup_iff_injective_get.mp hnd₁ (Sum.inl.inj h)
                rw [hij]), mk₂ ⟨e, hf⟩, ?_, ?_⟩
              · change toV (M₂.src e) = _; rw [hs, htoV_F₂]
              · rw [htgt_inr, ht, htoV_F₂]
      | inr w =>
        constructor
        · rintro ⟨_, (x | y), hs, ht⟩
          · rcases x with ⟨x⟩
            rw [show Sum.inl (ULift.up x) = mk₁ x from rfl, htgt_inl] at ht; simp at ht
          · rcases y with ⟨y⟩
            rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, htgt_inr] at ht
            obtain ⟨i, rfl, his⟩ := (htoV_inl_iff _ _).mp hs
            have htw := (htoV_inr_iff _ _).mp ht
            exact ⟨i, rfl, by rw [his, ← htw]; exact hS₂.1 y.1, y.1, his.symm, htw⟩
        · rintro ⟨i, rfl, _, e, hs, ht⟩
          have hf : M₂.faceOf e ≠ M₂.faceOf d₂ := fun hf ↦ by
            obtain ⟨r, rfl⟩ := (hmem₂_iff e).mp hf
            exact w.2 (ht ▸ (he₂_tgt r ▸ List.get_mem F₂ _))
          exact ⟨by simp, mk₂ ⟨e, hf⟩, by change toV (M₂.src e) = _; rw [hs, htoV_F₂],
            by rw [htgt_inr, ht, htoV_not_mem w.1 w.2]⟩
    | inr u =>
      cases b with
      | inl w =>
        constructor
        · rintro ⟨_, (x | y), hs, ht⟩
          · simp [M, src'] at hs
          · rcases y with ⟨y⟩
            rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, htgt_inr] at ht
            have hsu := (htoV_inr_iff _ _).mp hs
            obtain ⟨i, rfl, hjt⟩ := (htoV_inl_iff _ _).mp ht
            exact ⟨i, rfl, by rw [← hsu, hjt]; exact hS₂.1 y.1, y.1, hsu, hjt.symm⟩
        · rintro ⟨i, rfl, _, e, hs, ht⟩
          have hf : M₂.faceOf e ≠ M₂.faceOf d₂ := fun hf ↦ by
            obtain ⟨r, rfl⟩ := (hmem₂_iff e).mp hf
            exact u.2 (hs ▸ (he₂_src r ▸ List.get_mem F₂ _))
          exact ⟨by simp, mk₂ ⟨e, hf⟩,
            by change toV (M₂.src e) = _; rw [hs, htoV_not_mem u.1 u.2],
            by rw [htgt_inr, ht, htoV_F₂]⟩
      | inr w =>
        constructor
        · rintro ⟨hne, (x | y), hs, ht⟩
          · simp [M, src'] at hs
          · rcases y with ⟨y⟩
            rw [show Sum.inr (ULift.up y) = mk₂ y from rfl, htgt_inr] at ht
            exact ⟨fun h ↦ hne (congrArg Sum.inr (Subtype.ext h)), y.1,
              (htoV_inr_iff _ _).mp hs, (htoV_inr_iff _ _).mp ht⟩
        · rintro ⟨hne, e, hs, ht⟩
          have hf : M₂.faceOf e ≠ M₂.faceOf d₂ := fun hf ↦ by
            obtain ⟨r, rfl⟩ := (hmem₂_iff e).mp hf
            exact u.2 (hs ▸ (he₂_src r ▸ List.get_mem F₂ _))
          exact ⟨fun h ↦ hne (congrArg Subtype.val (Sum.inr.inj h)), mk₂ ⟨e, hf⟩,
            by change toV (M₂.src e) = _; rw [hs, htoV_not_mem u.1 u.2],
            by rw [htgt_inr, ht, htoV_not_mem w.1 w.2]⟩
  have hconn : M.toSimpleGraph.Connected := by
    let v₀ := F₁.get ⟨0, hpos⟩
    have _ : Nonempty V := ⟨Sum.inl v₀⟩
    have hmap1 : ∀ u w : V₁, M₁.toSimpleGraph.Reachable u w →
        M.toSimpleGraph.Reachable (Sum.inl u) (Sum.inl w) := by
      intro u w ⟨p⟩
      refine ⟨p.map ⟨Sum.inl, fun {a b} h ↦ (hadj (Sum.inl a) (Sum.inl b)).mpr (Or.inl h)⟩⟩
    have hmap2 : ∀ u w : V₂, M₂.toSimpleGraph.Reachable u w →
        M.toSimpleGraph.Reachable (toV u) (toV w) := by
      intro u w ⟨p⟩
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        have hstep : M.toSimpleGraph.Adj (toV a) (toV b) := by
          by_cases ha : a ∈ F₂ <;> by_cases hb : b ∈ F₂
          · obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
            obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
            change M.toSimpleGraph.Adj (toV (F₂.get ⟨ia, hia⟩)) (toV (F₂.get ⟨ib, hib⟩))
            rw [htoV_F₂ ⟨ia, by omega⟩, htoV_F₂ ⟨ib, by omega⟩, hadj]
            exact Or.inr ⟨⟨ia, by omega⟩, ⟨ib, by omega⟩, rfl, rfl, hab⟩
          · obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
            change M.toSimpleGraph.Adj (toV (F₂.get ⟨ia, hia⟩)) (toV b)
            rw [htoV_F₂ ⟨ia, by omega⟩, htoV_not_mem b hb, hadj]
            exact ⟨⟨ia, by omega⟩, rfl, hab⟩
          · obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
            change M.toSimpleGraph.Adj (toV a) (toV (F₂.get ⟨ib, hib⟩))
            rw [htoV_not_mem a ha, htoV_F₂ ⟨ib, by omega⟩, hadj]
            exact ⟨⟨ib, by omega⟩, rfl, hab⟩
          · rw [htoV_not_mem a ha, htoV_not_mem b hb, hadj]; exact hab
        exact hstep.reachable
    refine ⟨fun a b ↦ ?_⟩
    have hto_v0 : ∀ z : V, M.toSimpleGraph.Reachable z (Sum.inl v₀) := fun z ↦ by
      cases z with
      | inl u => exact hmap1 u v₀ (hconn₁ u v₀)
      | inr u =>
        have h := hmap2 u.1 (F₂.get ⟨0, by omega⟩) (hconn₂ u.1 _)
        rw [htoV_not_mem u.1 u.2, htoV_F₂ ⟨0, hpos⟩] at h; exact h
    exact (hto_v0 a).trans (hto_v0 b).symm
  have hcardV : Fintype.card V + k = Fintype.card V₁ + Fintype.card V₂ := by
    have hF2 : Fintype.card {v : V₂ // v ∈ F₂} = k := by
      have heq : Fintype.card {v : V₂ // v ∈ F₂} = Fintype.card (Fin k) := by
        refine Fintype.card_congr
          { toFun := fun ⟨v, hv⟩ ↦
              ⟨Nat.find (List.getElem_of_mem hv), by
                have := (Nat.find_spec (List.getElem_of_mem hv)).1; omega⟩
            invFun := fun i ↦ ⟨F₂.get ⟨i.1, by omega⟩, List.get_mem F₂ _⟩
            left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext (Nat.find_spec (List.getElem_of_mem hv)).2
            right_inv := fun i ↦ by
              apply Fin.ext
              have hspec := Nat.find_spec (List.getElem_of_mem (List.get_mem F₂ ⟨i.1, by omega⟩))
              exact Fin.mk.inj (List.nodup_iff_injective_get.mp hnd₂
                (show F₂.get ⟨_, hspec.1⟩ = F₂.get ⟨i.1, by omega⟩ from hspec.2)) }
      rw [heq, Fintype.card_fin]
    have hsub := Fintype.card_subtype_compl (fun v : V₂ ↦ v ∈ F₂)
    have hle := Fintype.card_subtype_le (fun v : V₂ ↦ v ∈ F₂)
    rw [Fintype.card_sum]; omega
  have hcardE : M.numEdges + k = M₁.numEdges + M₂.numEdges := by
    have hD₁ : Fintype.card D₁' + k = Fintype.card D₁ := by
      have horb : Fintype.card {d : D₁ // M₁.faceOf d = M₁.faceOf d₁} = k := by
        have heq : Fintype.card {d : D₁ // M₁.faceOf d = M₁.faceOf d₁} = Fintype.card (Fin k) :=
          Fintype.card_congr (Equiv.ofBijective (fun i : Fin k ↦ ⟨e₁ i, he₁_face i⟩)
            ⟨fun i j h ↦ he₁_inj (congrArg Subtype.val h), fun ⟨d, hd⟩ ↦ by
              obtain ⟨i, rfl⟩ := (hmem₁_iff d).mp hd; exact ⟨i, rfl⟩⟩).symm
        rw [heq, Fintype.card_fin]
      have hc := Fintype.card_subtype_compl (fun d : D₁ ↦ M₁.faceOf d = M₁.faceOf d₁)
      have hle := Fintype.card_subtype_le (fun d : D₁ ↦ M₁.faceOf d = M₁.faceOf d₁)
      change Fintype.card {d : D₁ // ¬ M₁.faceOf d = M₁.faceOf d₁} + k = _; omega
    have hD₂ : Fintype.card D₂' + k = Fintype.card D₂ := by
      have horb : Fintype.card {e : D₂ // M₂.faceOf e = M₂.faceOf d₂} = k := by
        have heq : Fintype.card {e : D₂ // M₂.faceOf e = M₂.faceOf d₂} = Fintype.card (Fin k) :=
          Fintype.card_congr (Equiv.ofBijective (fun i : Fin k ↦ ⟨e₂ i, he₂_face i⟩)
            ⟨fun i j h ↦ he₂_inj (congrArg Subtype.val h), fun ⟨e, he⟩ ↦ by
              obtain ⟨i, rfl⟩ := (hmem₂_iff e).mp he; exact ⟨i, rfl⟩⟩).symm
        rw [heq, Fintype.card_fin]
      have hc := Fintype.card_subtype_compl (fun e : D₂ ↦ M₂.faceOf e = M₂.faceOf d₂)
      have hle := Fintype.card_subtype_le (fun e : D₂ ↦ M₂.faceOf e = M₂.faceOf d₂)
      change Fintype.card {e : D₂ // ¬ M₂.faceOf e = M₂.faceOf d₂} + k = _; omega
    have hD : Fintype.card D + 2 * k = Fintype.card D₁ + Fintype.card D₂ := by
      rw [Fintype.card_sum, Fintype.card_ulift, Fintype.card_ulift]; omega
    have he := M.two_mul_numEdges
    have he1 := M₁.two_mul_numEdges
    have he2 := M₂.two_mul_numEdges
    omega
  have hcardF : cmPermOrb M.φ + 2 = cmPermOrb M₁.φ + cmPermOrb M₂.φ := by
    rw [hMφ, permOrbitCount_sumCongr]
    have h1 : cmPermOrb φ₁' + 1 = cmPermOrb M₁.φ := by
      have heq1 : cmPermOrb φ₁' = cmPermOrb φ₁_sub :=
        (cmPermOrb_congr Equiv.ulift.symm φ₁_sub φ₁' (fun _ ↦ rfl)).symm
      have heq2 : cmPermOrb φ₁_sub =
          cmPermOrb (M₁.φ.subtypePerm (p := fun x ↦ ¬ M₁.φ.SameCycle x d₁) fun x ↦
            ⟨fun h h' ↦ h (Equiv.Perm.SameCycle.trans
                (Equiv.Perm.SameCycle.symm (⟨1, by simp⟩ : M₁.φ.SameCycle x (M₁.φ x))) h'),
             fun h h' ↦ h (Equiv.Perm.SameCycle.trans
                (⟨1, by simp⟩ : M₁.φ.SameCycle x (M₁.φ x)) h')⟩) :=
        cmPermOrb_congr (Equiv.subtypeEquivRight fun _ ↦ not_congr Quotient.eq)
          _ _ (fun _ ↦ rfl)
      rw [heq1, heq2]; exact permOrbitCount_compl_orbit M₁.φ d₁
    have h2 : cmPermOrb φ₂' + 1 = cmPermOrb M₂.φ := by
      have heq1 : cmPermOrb φ₂' = cmPermOrb φ₂_sub :=
        (cmPermOrb_congr Equiv.ulift.symm φ₂_sub φ₂' (fun _ ↦ rfl)).symm
      have heq2 : cmPermOrb φ₂_sub =
          cmPermOrb (M₂.φ.subtypePerm (p := fun x ↦ ¬ M₂.φ.SameCycle x d₂) fun x ↦
            ⟨fun h h' ↦ h (Equiv.Perm.SameCycle.trans
                (Equiv.Perm.SameCycle.symm (⟨1, by simp⟩ : M₂.φ.SameCycle x (M₂.φ x))) h'),
             fun h h' ↦ h (Equiv.Perm.SameCycle.trans
                (⟨1, by simp⟩ : M₂.φ.SameCycle x (M₂.φ x)) h')⟩) :=
        cmPermOrb_congr (Equiv.subtypeEquivRight fun _ ↦ not_congr Quotient.eq)
          _ _ (fun _ ↦ rfl)
      rw [heq1, heq2]; exact permOrbitCount_compl_orbit M₂.φ d₂
    omega
  have hcardV₁ : k ≤ Fintype.card V₁ := by
    have : Fintype.card V₁ ≥ (Finset.image F₁.get Finset.univ).card := Finset.card_le_univ _
    rw [Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hnd₁),
      Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hcardV₂ : k ≤ Fintype.card V₂ := by
    have : Fintype.card V₂ ≥ (Finset.image F₂.get Finset.univ).card := Finset.card_le_univ _
    rw [Finset.card_image_of_injective _ (List.nodup_iff_injective_get.mp hnd₂),
      Finset.card_univ, Fintype.card_fin] at this
    omega
  have hP : M.IsPlanar := by
    have he1 := euler_of_connected_planar M₁ hP₁ hconn₁ (by omega)
    have he2 := euler_of_connected_planar M₂ hP₂ hconn₂ (by omega)
    have hno : ∀ v : V, ∃ z : D, M.src z = v := noIsolated_of_connected M hconn (by omega)
    exact isPlanar_of_connected_euler M hconn hno (by omega)
  have hpow_emb : ∀ (n : ℕ) (x : D₁'),
      (M.φ ^ n) (mk₁ x) = mk₁ ⟨(M₁.φ ^ n) x.1, by rw [M₁.faceOf_φ_pow]; exact x.2⟩ := fun n x ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hMφ]
      exact congrArg mk₁ (Subtype.ext (by
        change M₁.φ ((M₁.φ ^ n) x.1) = (M₁.φ ^ (n + 1)) x.1
        rw [pow_succ', Equiv.Perm.mul_apply]))
  have hzpow_emb : ∀ (n : ℤ) (x : D₁'),
      (M.φ ^ n) (mk₁ x) = mk₁ ((φ₁_sub ^ n) x) := by
    intro n x
    rw [hMφ]
    induction n using Int.induction_on generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
      exact ih (φ₁_sub x)
    | pred m ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply]
      exact ih (φ₁_sub⁻¹ x)
  have hsub_inv : ∀ x : D₁', (φ₁_sub⁻¹ x).1 = M₁.φ⁻¹ x.1 := fun x ↦ by
    apply M₁.φ.injective
    change (φ₁_sub (φ₁_sub.symm x)).1 = M₁.φ (M₁.φ.symm x.1)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hsub_zpow : ∀ (n : ℤ) (x : D₁'), ((φ₁_sub ^ n) x).1 = (M₁.φ ^ n) x.1 := by
    intro n x
    induction n using Int.induction_on generalizing x with
    | zero => rfl
    | succ m ih =>
      rw [zpow_add_one, Equiv.Perm.mul_apply, zpow_add_one, Equiv.Perm.mul_apply]
      exact ih (φ₁_sub x)
    | pred m ih =>
      rw [zpow_sub_one, Equiv.Perm.mul_apply, zpow_sub_one, Equiv.Perm.mul_apply, ← hsub_inv]
      exact ih (φ₁_sub⁻¹ x)
  refine ⟨D, inferInstance, inferInstance, M, mk₁, hP, hS, hconn, ?_, ?_, hadj⟩
  · intro d hd C' hfc'
    refine ⟨?_, ?_⟩
    · rw [List.length_map, hpow_emb]
      exact congrArg mk₁ (Subtype.ext hfc'.1)
    · intro i
      rw [hpow_emb, List.get_eq_getElem, List.getElem_map]
      exact congrArg Sum.inl (hfc'.2 ⟨i.1, by simpa using i.2⟩)
  · intro x y
    change Quotient.mk (Equiv.Perm.SameCycle.setoid M.φ) (mk₁ x) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid M.φ) (mk₁ y) ↔
      Quotient.mk (Equiv.Perm.SameCycle.setoid M₁.φ) x.1 =
      Quotient.mk (Equiv.Perm.SameCycle.setoid M₁.φ) y.1
    rw [Quotient.eq, Quotient.eq]
    constructor
    · rintro ⟨n, hn⟩
      rw [hzpow_emb] at hn
      exact ⟨n, by rw [← hsub_zpow n x]; exact congrArg Subtype.val (ULift.up.inj (Sum.inl.inj hn))⟩
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hzpow_emb]; exact congrArg mk₁ (Subtype.ext (by rw [hsub_zpow]; exact hn))

end CombMap

end SimpleGraph
