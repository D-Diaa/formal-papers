module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.MapBoundary

/-!
# Planar Map Surgeries: Edge Subdivision, Face Chords, and Stellar Subdivision

This module provides three core planar surgeries on finite combinatorial maps
(`SimpleGraph.CombMap`), building on `MapBoundary.lean`:

1. **Edge subdivision (`subdivideEdge`)**: replace an edge `{d_e, M.α d_e}` by a 2-path through a
   new vertex `none : Option V`, preserving planarity (via reverse `contractEdge`), simplicity,
   non-incident face cycles, and subdividing an incident outer face cycle (`subdivideEdge_head`).
2. **Face-chord insertion (`addEdgeInFace`)**: insert a new edge across a single face between
   `M.tgt d₁` and `M.tgt d₂`, splitting that face into two while preserving planarity (via reverse
   `deleteEdge`) and every other face cycle.
3. **Stellar subdivision of a triangular face (`stellarSubdivideTriangle`)**: compose `addLeaf`
   with two `addEdgeInFace` steps to insert a degree-3 vertex inside a triangular face.

## Main declarations

* `SimpleGraph.CombMap.subdivideEdge`
* `SimpleGraph.CombMap.addEdgeInFace`
* `SimpleGraph.CombMap.stellarSubdivideTriangle`
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u v

variable {V : Type u} {D : Type v} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-! ### Section 1: Edge Subdivision (`subdivideEdge`) -/

/-- Subdivide edge `{d_e, M.α d_e}` by inserting a new degree-2 vertex `none : Option V`.
Dart `Sum.inl d_e` runs `some (M.src d_e) → none`, `Sum.inr false` runs `none → some (M.src d_e)`,
`Sum.inr true` runs `none → some (M.tgt d_e)`, and `Sum.inl (M.α d_e)` runs
`some (M.tgt d_e) → none`. -/
def subdivideEdge (M : CombMap V D) (d_e : D) : CombMap (Option V) (D ⊕ Bool) where
  α :=
    { toFun := fun x ↦ match x with
        | Sum.inl d =>
          if d = d_e then Sum.inr false
          else if d = M.α d_e then Sum.inr true
          else Sum.inl (M.α d)
        | Sum.inr false => Sum.inl d_e
        | Sum.inr true => Sum.inl (M.α d_e)
      invFun := fun x ↦ match x with
        | Sum.inl d =>
          if d = d_e then Sum.inr false
          else if d = M.α d_e then Sum.inr true
          else Sum.inl (M.α d)
        | Sum.inr false => Sum.inl d_e
        | Sum.inr true => Sum.inl (M.α d_e)
      left_inv := fun x ↦ by
        cases x with
        | inl d =>
          by_cases h1 : d = d_e
          · subst h1; simp
          · by_cases h2 : d = M.α d_e
            · subst h2; simp [M.α_ne d_e]
            · simp only [h1, h2, ↓reduceIte]
              have h3 : M.α d ≠ d_e := fun h ↦ h2 (by rw [← h, M.α_invol])
              have h4 : M.α d ≠ M.α d_e := fun h ↦ h1 (M.α.injective h)
              simp [h3, h4, M.α_invol]
        | inr b => cases b <;> simp [M.α_ne d_e]
      right_inv := fun x ↦ by
        cases x with
        | inl d =>
          by_cases h1 : d = d_e
          · subst h1; simp
          · by_cases h2 : d = M.α d_e
            · subst h2; simp [M.α_ne d_e]
            · simp only [h1, h2, ↓reduceIte]
              have h3 : M.α d ≠ d_e := fun h ↦ h2 (by rw [← h, M.α_invol])
              have h4 : M.α d ≠ M.α d_e := fun h ↦ h1 (M.α.injective h)
              simp [h3, h4, M.α_invol]
        | inr b => cases b <;> simp [M.α_ne d_e] }
  α_invol := fun x ↦ by
    cases x with
    | inl d =>
      dsimp
      by_cases h1 : d = d_e
      · subst h1; simp
      · by_cases h2 : d = M.α d_e
        · subst h2; simp [M.α_ne d_e]
        · simp only [h1, h2, ↓reduceIte]
          have h3 : M.α d ≠ d_e := fun h ↦ h2 (by rw [← h, M.α_invol])
          have h4 : M.α d ≠ M.α d_e := fun h ↦ h1 (M.α.injective h)
          simp [h3, h4, M.α_invol]
    | inr b => cases b <;> simp [M.α_ne d_e]
  α_ne := fun x h ↦ by
    cases x with
    | inl d =>
      dsimp at h
      by_cases h1 : d = d_e
      · simp [h1] at h
      · by_cases h2 : d = M.α d_e
        · simp [h2, M.α_ne d_e] at h
        · simp only [h1, h2, ↓reduceIte, Sum.inl.injEq] at h
          exact M.α_ne d h
    | inr b => cases b <;> simp at h
  σ := Equiv.Perm.sumCongr M.σ (Equiv.swap false true)
  src := fun x ↦ match x with
    | Sum.inl d => some (M.src d)
    | Sum.inr _ => none
  src_σ := fun x ↦ by
    cases x with
    | inl d => simp [M.src_σ]
    | inr b => cases b <;> rfl
  σ_trans := fun x y hxy ↦ by
    cases x with
    | inl d₁ =>
      cases y with
      | inl d₂ =>
        obtain ⟨n, rfl⟩ := M.σ_trans d₁ d₂ (Option.some.inj hxy)
        refine ⟨n, ?_⟩
        clear hxy
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
      | inr _ => simp at hxy
    | inr b₁ =>
      cases y with
      | inl _ => simp at hxy
      | inr b₂ =>
        cases b₁ <;> cases b₂
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩

lemma subdivideEdge_φ_inl_of_ne (M : CombMap V D) {d_e d : D}
    (h1 : d ≠ d_e) (h2 : d ≠ M.α d_e) :
    (M.subdivideEdge d_e).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  rw [(M.subdivideEdge d_e).φ_apply, M.φ_apply]
  change (Equiv.Perm.sumCongr M.σ (Equiv.swap false true))
    (if d = d_e then Sum.inr false else if d = M.α d_e then Sum.inr true else Sum.inl (M.α d)) = _
  simp [h1, h2]

lemma subdivideEdge_φ_de (M : CombMap V D) (d_e : D) :
    (M.subdivideEdge d_e).φ (Sum.inl d_e) = Sum.inr true := by
  rw [(M.subdivideEdge d_e).φ_apply]
  have hα : (M.subdivideEdge d_e).α (Sum.inl d_e) = Sum.inr false := by
    change (if d_e = d_e then Sum.inr false else _) = _; simp
  rw [hα]; rfl

lemma subdivideEdge_φ_true (M : CombMap V D) (d_e : D) :
    (M.subdivideEdge d_e).φ (Sum.inr true) = Sum.inl (M.φ d_e) := by
  rw [(M.subdivideEdge d_e).φ_apply, M.φ_apply]; rfl

lemma subdivideEdge_φ_α_de (M : CombMap V D) (d_e : D) :
    (M.subdivideEdge d_e).φ (Sum.inl (M.α d_e)) = Sum.inr false := by
  rw [(M.subdivideEdge d_e).φ_apply]
  have hα : (M.subdivideEdge d_e).α (Sum.inl (M.α d_e)) = Sum.inr true := by
    change (if M.α d_e = d_e then Sum.inr false else if M.α d_e = M.α d_e then Sum.inr true
      else Sum.inl (M.α (M.α d_e))) = Sum.inr true
    simp [M.α_ne d_e]
  rw [hα]; rfl

lemma subdivideEdge_φ_false (M : CombMap V D) (d_e : D) :
    (M.subdivideEdge d_e).φ (Sum.inr false) = Sum.inl (M.σ d_e) := by
  rw [(M.subdivideEdge d_e).φ_apply]; rfl

lemma isPlanar_subdivideEdge (M : CombMap V D) (d_e : D)
    (hno : ∀ v : V, ∃ d : D, M.src d = v) (hP : M.IsPlanar) :
    (M.subdivideEdge d_e).IsPlanar := by
  let M' := M.subdivideEdge d_e
  let e_con : D ⊕ Bool := Sum.inl (M.α d_e)
  have hαe : M'.α e_con = Sum.inr true := by
    change (if M.α d_e = d_e then Sum.inr false else if M.α d_e = M.α d_e then Sum.inr true
      else Sum.inl (M.α (M.α d_e))) = Sum.inr true
    simp [M.α_ne d_e]
  have htgt_e : M'.tgt e_con = none := by rw [← M'.src_α, hαe]; rfl
  have hne : M'.src e_con ≠ M'.tgt e_con := by
    rw [htgt_e]; change some (M.src (M.α d_e)) ≠ none; simp
  let eV : V ≃ {v : Option V // v ≠ M'.tgt e_con} :=
    { toFun := fun v ↦ ⟨some v, by rw [htgt_e]; simp⟩
      invFun := fun v ↦ match v.1, v.2 with
        | some a, _ => a
        | none, h => absurd htgt_e.symm h
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        cases v with | none => exact absurd htgt_e.symm hv | some a => rfl }
  let fD : D → {x : D ⊕ Bool // x ≠ e_con ∧ x ≠ M'.α e_con} := fun d ↦
    if h : d = M.α d_e then ⟨Sum.inr false, by simp [e_con], by rw [hαe]; simp⟩
    else ⟨Sum.inl d, by simp [e_con, h], by rw [hαe]; simp⟩
  let gD : {x : D ⊕ Bool // x ≠ e_con ∧ x ≠ M'.α e_con} → D := fun x ↦
    match x.1, x.2 with
    | Sum.inl d, _ => d
    | Sum.inr false, _ => M.α d_e
    | Sum.inr true, ⟨_, h⟩ => absurd hαe.symm h
  let eD : D ≃ {x : D ⊕ Bool // x ≠ e_con ∧ x ≠ M'.α e_con} :=
    { toFun := fD
      invFun := gD
      left_inv := fun d ↦ by by_cases h : d = M.α d_e <;> simp [fD, gD, h]
      right_inv := fun ⟨x, hx⟩ ↦ by
        cases x with
        | inl d =>
          have hne' : d ≠ M.α d_e := fun h ↦ hx.1 (by simp [e_con, h])
          simp [fD, gD, hne']
        | inr b =>
          cases b with
          | false => simp [fD, gD]
          | true => exact absurd hαe.symm hx.2 }
  let τ : Equiv.Perm (D ⊕ Bool) := M'.σ * Equiv.swap e_con (M'.α e_con)
  have hτ_inl : ∀ d : D, τ (Sum.inl d) =
      if d = M.α d_e then Sum.inr false else Sum.inl (M.σ d) := fun d ↦ by
    simp only [τ, hαe, Equiv.Perm.mul_apply]
    by_cases h : d = M.α d_e
    · subst h
      have h1 : Equiv.swap e_con (Sum.inr true) (Sum.inl (M.α d_e)) = Sum.inr true :=
        Equiv.swap_apply_left e_con (Sum.inr true)
      rw [h1]; simp [M', subdivideEdge]
    · rw [Equiv.swap_apply_of_ne_of_ne (by simp [e_con, h]) (by simp)]
      simp [h, M', subdivideEdge]
  have hτ_e : τ e_con = Sum.inr false := by simpa [e_con] using hτ_inl (M.α d_e)
  have hτ_f : τ (Sum.inr false) = Sum.inr true := by
    change M'.σ (Equiv.swap e_con (M'.α e_con) (Sum.inr false)) = Sum.inr true
    rw [hαe, Equiv.swap_apply_of_ne_of_ne (by simp [e_con]) (by simp)]; rfl
  have hτ_αe : τ (M'.α e_con) = Sum.inl (M.σ (M.α d_e)) := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]; rfl
  let iso : CombMapIso M (M'.contractEdge e_con hne) :=
    { vertEquiv := eV
      dartEquiv := eD
      map_α := fun d ↦ by
        apply Subtype.ext
        change (fD (M.α d)).1 = M'.α (fD d).1
        by_cases h1 : d = d_e
        · have hne1 : d_e ≠ M.α d_e := (M.α_ne d_e).symm
          rw [h1]; simp [fD, hne1, M', subdivideEdge]
        · by_cases h2 : d = M.α d_e
          · have hne2 : d_e ≠ M.α d_e := (M.α_ne d_e).symm
            rw [h2]; simp [fD, M.α_invol, hne2, M', subdivideEdge]
          · have h3 : M.α d ≠ M.α d_e := M.α.injective.ne h1
            simp [fD, h1, h2, h3, M', subdivideEdge]
      map_σ := fun d ↦ by
        apply Subtype.ext
        change (fD (M.σ d)).1 = skipTwo τ e_con (M'.α e_con) (fD d).1
        rw [skipTwo_apply_of_ne τ (M'.α_ne e_con).symm (fD d).2.1 (fD d).2.2]
        by_cases hd : d = M.α d_e
        · rw [hd]
          simp only [fD, ↓reduceDIte, hτ_f, ↓reduceIte, ← hαe, hτ_αe, hτ_e, M'.α_ne e_con]
          by_cases hfix : M.σ (M.α d_e) = M.α d_e
          · simp [hfix, e_con]
          · have hneq : Sum.inl (M.σ (M.α d_e)) ≠ e_con := by simp [e_con, hfix]
            simp [hfix, hneq]
        · simp only [fD, hd, ↓reduceDIte, hτ_inl d, ↓reduceIte]
          by_cases hs : M.σ d = M.α d_e
          · have hne_f : (Sum.inr false : D ⊕ Bool) ≠ M'.α e_con := by rw [hαe]; simp
            rw [hs]
            simp [e_con, hτ_e, hne_f]
          · have h1 : Sum.inl (M.σ d) ≠ e_con := by simp [e_con, hs]
            have h2 : Sum.inl (M.σ d) ≠ M'.α e_con := by rw [hαe]; simp
            simp [hs, h1, h2]
      map_src := fun d ↦ by
        apply Subtype.ext
        change some (M.src d) = (M'.contractVert e_con hne (M'.src (fD d).1)).1
        by_cases hd : d = M.α d_e
        · rw [hd]
          simp only [fD, ↓reduceDIte]
          have hsrc_f : M'.src (Sum.inr false) = M'.tgt e_con := by rw [htgt_e]; rfl
          rw [hsrc_f, M'.contractVert_tgt]; rfl
        · simp only [fD, hd, ↓reduceDIte]
          have hne_t : M'.src (Sum.inl d) ≠ M'.tgt e_con := by
            rw [htgt_e]; simp [M', subdivideEdge]
          rw [M'.contractVert_of_ne e_con hne hne_t]; rfl }
  exact isPlanar_of_contractEdge_iso e_con hne hno iso hP

lemma isSimple_subdivideEdge (M : CombMap V D) (hS : M.IsSimple) (d_e : D) :
    (M.subdivideEdge d_e).IsSimple := by
  have htgt_inl : ∀ d : D, (M.subdivideEdge d_e).tgt (Sum.inl d) =
      if d = d_e ∨ d = M.α d_e then none else some (M.tgt d) := fun d ↦ by
    rw [← (M.subdivideEdge d_e).src_α]
    by_cases h1 : d = d_e
    · rw [h1]; simp [subdivideEdge]
    · by_cases h2 : d = M.α d_e
      · rw [h2]; simp [subdivideEdge, M.α_ne d_e]
      · simp [h1, h2, subdivideEdge, M.src_α]
  refine ⟨fun x h ↦ ?_, fun x y hs ht ↦ ?_⟩
  · cases x with
    | inl d =>
      rw [htgt_inl] at h
      by_cases hd : d = d_e ∨ d = M.α d_e
      · simp [hd, subdivideEdge] at h
      · simp only [hd, ↓reduceIte] at h
        exact hS.1 d (Option.some.inj h)
    | inr b =>
      rw [← (M.subdivideEdge d_e).src_α] at h
      cases b <;> simp [subdivideEdge] at h
  · cases x with
    | inl d₁ =>
      cases y with
      | inl d₂ =>
        rw [htgt_inl, htgt_inl] at ht
        by_cases h1 : d₁ = d_e ∨ d₁ = M.α d_e <;> by_cases h2 : d₂ = d_e ∨ d₂ = M.α d_e
        · simp only [subdivideEdge] at hs
          have hs' : M.src d₁ = M.src d₂ := Option.some.inj hs
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · rw [h1, h2]
          · rw [h1, h2] at hs'; exact absurd hs' (hS.1 d_e)
          · rw [h1, h2] at hs'; exact absurd hs'.symm (hS.1 d_e)
          · rw [h1, h2]
        · simp [h1, h2] at ht
        · simp [h1, h2] at ht
        · simp only [h1, h2, ↓reduceIte] at ht
          exact congrArg Sum.inl (hS.2 d₁ d₂ (Option.some.inj hs) (Option.some.inj ht))
      | inr _ => simp [subdivideEdge] at hs
    | inr b₁ =>
      cases y with
      | inl _ => simp [subdivideEdge] at hs
      | inr b₂ =>
        rw [← (M.subdivideEdge d_e).src_α, ← (M.subdivideEdge d_e).src_α] at ht
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd (Option.some.inj ht) (hS.1 d_e)
        · exact absurd (Option.some.inj ht).symm (hS.1 d_e)
        · rfl

lemma toSimpleGraph_subdivideEdge_adj (M : CombMap V D) (hS : M.IsSimple) (d_e : D)
    (x y : Option V) :
    (M.subdivideEdge d_e).toSimpleGraph.Adj x y ↔
      match x, y with
      | some a, some b => M.toSimpleGraph.Adj a b ∧ s(a, b) ≠ s(M.src d_e, M.tgt d_e)
      | some a, none => a = M.src d_e ∨ a = M.tgt d_e
      | none, some b => b = M.src d_e ∨ b = M.tgt d_e
      | none, none => False := by
  have htgt_inl : ∀ d : D, (M.subdivideEdge d_e).tgt (Sum.inl d) =
      if d = d_e ∨ d = M.α d_e then none else some (M.tgt d) := fun d ↦ by
    rw [← (M.subdivideEdge d_e).src_α]
    by_cases h1 : d = d_e
    · rw [h1]; simp [subdivideEdge]
    · by_cases h2 : d = M.α d_e
      · rw [h2]; simp [subdivideEdge, M.α_ne d_e]
      · simp [h1, h2, subdivideEdge, M.src_α]
  simp only [toSimpleGraph_adj]
  cases x with
  | none =>
    cases y with
    | none => simp
    | some b =>
      constructor
      · rintro ⟨_, (d | (false | true)), hs, ht⟩
        · simp [subdivideEdge] at hs
        · left; rw [← (M.subdivideEdge d_e).src_α] at ht; exact (Option.some.inj ht).symm
        · right; rw [← (M.subdivideEdge d_e).src_α] at ht; exact (Option.some.inj ht).symm
      · rintro (rfl | rfl)
        · exact ⟨by simp, Sum.inr false, rfl, by rw [← (M.subdivideEdge d_e).src_α]; rfl⟩
        · exact ⟨by simp, Sum.inr true, rfl, by rw [← (M.subdivideEdge d_e).src_α]; rfl⟩
  | some a =>
    cases y with
    | none =>
      constructor
      · rintro ⟨_, (d | (false | true)), hs, ht⟩
        · rw [htgt_inl] at ht
          by_cases hd : d = d_e ∨ d = M.α d_e
          · rcases hd with rfl | rfl
            · left; exact (Option.some.inj hs).symm
            · right; exact (Option.some.inj hs).symm
          · simp [hd] at ht
        · simp [subdivideEdge] at hs
        · simp [subdivideEdge] at hs
      · rintro (rfl | rfl)
        · exact ⟨by simp, Sum.inl d_e, rfl, by rw [htgt_inl]; simp⟩
        · exact ⟨by simp, Sum.inl (M.α d_e), rfl, by rw [htgt_inl]; simp⟩
    | some b =>
      constructor
      · rintro ⟨hne, (d | (false | true)), hs, ht⟩
        · rw [htgt_inl] at ht
          by_cases hd : d = d_e ∨ d = M.α d_e
          · simp [hd] at ht
          · simp only [hd, ↓reduceIte] at ht
            have hs' : M.src d = a := Option.some.inj hs
            have ht' : M.tgt d = b := Option.some.inj ht
            refine ⟨⟨fun h ↦ hne (congrArg some h), d, hs', ht'⟩, fun heq ↦ ?_⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hd (Or.inl (hS.2 d d_e (hs'.trans h1) (ht'.trans h2)))
            · exact hd (Or.inr (hS.2 d (M.α d_e) (hs'.trans h1)
                (ht'.trans (by rw [M.tgt_α]; exact h2))))
        · simp [subdivideEdge] at hs
        · simp [subdivideEdge] at hs
      · rintro ⟨⟨hne, d, rfl, rfl⟩, hne_e⟩
        have hd : ¬ (d = d_e ∨ d = M.α d_e) := by
          rintro (rfl | rfl)
          · exact hne_e rfl
          · exact hne_e (by rw [M.src_α, M.tgt_α, Sym2.eq_swap])
        exact ⟨by simpa using hne, Sum.inl d, rfl, by rw [htgt_inl]; simp [hd]⟩

lemma IsFaceCycleAt.subdivideEdge_of_not_mem {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) {d_e : D}
    (hd1 : M.faceOf d_e ≠ M.faceOf d₀) (hd2 : M.faceOf (M.α d_e) ≠ M.faceOf d₀) :
    (M.subdivideEdge d_e).IsFaceCycleAt (C.map some) (Sum.inl d₀) := by
  have hpow : ∀ n : ℕ, ((M.subdivideEdge d_e).φ ^ n) (Sum.inl d₀) = Sum.inl ((M.φ ^ n) d₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact M.subdivideEdge_φ_inl_of_ne
        (fun h1 ↦ hd1 (by rw [← h1, M.faceOf_φ_pow]))
        (fun h2 ↦ hd2 (by rw [← h2, M.faceOf_φ_pow]))
  refine ⟨?_, ?_⟩
  · rw [List.length_map, hpow, h.1]
  · intro i
    rw [hpow, List.get_eq_getElem, List.getElem_map]
    exact congrArg some (h.2 ⟨i.1, by simpa using i.2⟩)

/-- Subdividing the first dart `d₀` of a face cycle `v₀ :: Cs` inserts `none` immediately after
`v₀`, yielding face cycle `some v₀ :: none :: Cs.map some`. -/
lemma IsFaceCycleAt.subdivideEdge_head {M : CombMap V D} {v₀ : V} {Cs : List V} {d₀ : D}
    (h : M.IsFaceCycleAt (v₀ :: Cs) d₀) (h3 : 3 ≤ (v₀ :: Cs).length) (hnd : (v₀ :: Cs).Nodup) :
    (M.subdivideEdge d₀).IsFaceCycleAt (some v₀ :: none :: Cs.map some) (Sum.inl d₀) := by
  have hpos : 0 < (v₀ :: Cs).length := by omega
  have hα : M.faceOf (M.α d₀) ≠ M.faceOf d₀ := by
    simpa using h.α_not_sameFace h3 hnd ⟨0, hpos⟩
  have hne_de : ∀ i : ℕ, 1 ≤ i → i < (v₀ :: Cs).length → (M.φ ^ i) d₀ ≠ d₀ := fun i h1 h2 heq ↦ by
    have h0 := h.src_pow ⟨0, hpos⟩
    simp only [pow_zero, Equiv.Perm.one_apply] at h0
    have hsrc : (v₀ :: Cs).get ⟨i, h2⟩ = (v₀ :: Cs).get ⟨0, hpos⟩ := by
      rw [← h.src_pow ⟨i, h2⟩, heq, h0]
    have hi0 : i = 0 := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd hsrc)
    omega
  have hpow : ∀ n : ℕ, 1 ≤ n → n ≤ (v₀ :: Cs).length →
      ((M.subdivideEdge d₀).φ ^ (n + 1)) (Sum.inl d₀) = Sum.inl ((M.φ ^ n) d₀) := by
    intro n h1 hle
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        rw [show 0 + 1 + 1 = 2 from rfl, pow_two, Equiv.Perm.mul_apply,
          M.subdivideEdge_φ_de, M.subdivideEdge_φ_true, pow_one]
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega), pow_succ',
          Equiv.Perm.mul_apply]
        exact M.subdivideEdge_φ_inl_of_ne (hne_de m (by omega) (by omega))
          (fun heq ↦ hα (by rw [← heq, M.faceOf_φ_pow]))
  refine ⟨?_, ?_⟩
  · have hlen : (some v₀ :: none :: Cs.map some).length = (v₀ :: Cs).length + 1 := by simp
    rw [hlen, hpow _ hpos le_rfl, h.1]
  · intro ⟨i, hi⟩
    cases i with
    | zero =>
      simp only [pow_zero, Equiv.Perm.one_apply, List.get_eq_getElem, List.getElem_cons_zero]
      exact congrArg some (h.2 ⟨0, hpos⟩)
    | succ j =>
      cases j with
      | zero => rw [pow_one, M.subdivideEdge_φ_de]; rfl
      | succ m =>
        have hm : m + 1 < (v₀ :: Cs).length := by
          simp only [List.length_cons, List.length_map] at hi ⊢; omega
        have hstep := hpow (m + 1) (by omega) (by omega)
        change (M.subdivideEdge d₀).src (((M.subdivideEdge d₀).φ ^ ((m + 1) + 1)) (Sum.inl d₀)) = _
        rw [hstep]
        change some (M.src ((M.φ ^ (m + 1)) d₀)) = _
        rw [h.2 ⟨m + 1, hm⟩]
        simp [List.get_eq_getElem]

/-! ### Section 2: Face-Chord Insertion (`addEdgeInFace`) and Stellar Subdivision -/

/-- Disjoint pair-of-swaps evaluation helper: `(swap a b * swap c d) x`. -/
private lemma swapPair_apply {X : Type*} [DecidableEq X] {a b c d : X}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (x : X) :
    (Equiv.swap a b * Equiv.swap c d) x =
      if x = a then b else if x = b then a else if x = c then d else if x = d then c else x := by
  rw [Equiv.Perm.mul_apply]
  by_cases h1 : x = a
  · subst h1; simp [Equiv.swap_apply_of_ne_of_ne hac had]
  · by_cases h2 : x = b
    · subst h2; simp [h1, Equiv.swap_apply_of_ne_of_ne hbc hbd]
    · by_cases h3 : x = c
      · subst h3; simp [h1, h2, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
      · by_cases h4 : x = d
        · subst h4; simp [h1, h2, h3, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · simp [h1, h2, h3, h4, Equiv.swap_apply_of_ne_of_ne]

/-- Insert a new edge `{Sum.inr false, Sum.inr true}` across a single face `M.faceOf d₁`
connecting `M.tgt d₁` to `M.tgt d₂`, where `M.faceOf d₁ = M.faceOf d₂` and `d₁ ≠ d₂`.
In `φ'`: `d₁ ↦ inr false ↦ M.φ d₂` and `d₂ ↦ inr true ↦ M.φ d₁`, leaving all other `φ`-steps
unchanged. -/
def addEdgeInFace (M : CombMap V D) {d₁ d₂ : D}
    (_hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) : CombMap V (D ⊕ Bool) where
  α := Equiv.Perm.sumCongr M.α (Equiv.swap false true)
  α_invol := fun x ↦ by
    cases x with
    | inl d => simp [M.α_invol]
    | inr b => cases b <;> rfl
  α_ne := fun x h ↦ by
    cases x with
    | inl d => exact M.α_ne d (Sum.inl.inj h)
    | inr b => cases b <;> simp at h
  σ :=
    (Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
      Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) *
    liftPerm M.σ
  src := fun x ↦ match x with
    | Sum.inl d => M.src d
    | Sum.inr false => M.tgt d₁
    | Sum.inr true => M.tgt d₂
  src_σ := fun x ↦ by
    have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
    have hsp := swapPair_apply (a := (Sum.inl (M.φ d₁) : D ⊕ Bool)) (b := Sum.inr false)
      (c := Sum.inl (M.φ d₂)) (d := Sum.inr true)
      (by simp [hφne]) (by simp) (by simp) (by simp)
    cases x with
    | inl d =>
      change _ = M.src d
      rw [Equiv.Perm.mul_apply, liftPerm_inl, hsp]
      by_cases h1 : M.σ d = M.φ d₁
      · simp only [h1, ↓reduceIte]
        rw [← M.src_φ, ← h1, M.src_σ]
      · by_cases h2 : M.σ d = M.φ d₂
        · simp only [h2, hφne.symm, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
          rw [← M.src_φ, ← h2, M.src_σ]
        · simp only [h1, h2, Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
          exact M.src_σ d
    | inr b =>
      rw [Equiv.Perm.mul_apply, liftPerm_inr, hsp]
      cases b
      · simp [M.src_φ]
      · simp [M.src_φ]
  σ_trans := fun x y hxy ↦ by
    have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
    let τ : Equiv.Perm (D ⊕ Bool) :=
      (Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
        Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ
    have hsp := swapPair_apply (a := (Sum.inl (M.φ d₁) : D ⊕ Bool)) (b := Sum.inr false)
      (c := Sum.inl (M.φ d₂)) (d := Sum.inr true)
      (by simp [hφne]) (by simp) (by simp) (by simp)
    have hτ_f : τ (Sum.inr false) = Sum.inl (M.φ d₁) := by
      simp only [τ, Equiv.Perm.mul_apply, liftPerm_inr, hsp]; simp
    have hτ_t : τ (Sum.inr true) = Sum.inl (M.φ d₂) := by
      simp only [τ, Equiv.Perm.mul_apply, liftPerm_inr, hsp]; simp
    have hτ_α1 : τ (Sum.inl (M.α d₁)) = Sum.inr false := by
      simp only [τ, Equiv.Perm.mul_apply, liftPerm_inl, hsp]
      have h1 : M.σ (M.α d₁) = M.φ d₁ := rfl
      simp [h1]
    have hτ_α2 : τ (Sum.inl (M.α d₂)) = Sum.inr true := by
      simp only [τ, Equiv.Perm.mul_apply, liftPerm_inl, hsp]
      have h2 : M.σ (M.α d₂) = M.φ d₂ := rfl
      simp [h2, hφne.symm]
    have hstep_σ : ∀ d : D, τ.SameCycle (Sum.inl d) (Sum.inl (M.σ d)) := fun d ↦ by
      by_cases h1 : d = M.α d₁
      · subst h1; exact ⟨2, by simp [pow_two, hτ_α1, hτ_f]; rfl⟩
      · by_cases h2 : d = M.α d₂
        · subst h2; exact ⟨2, by simp [pow_two, hτ_α2, hτ_t]; rfl⟩
        · have hs1 : M.σ d ≠ M.φ d₁ := fun h ↦ h1 (M.σ.injective h)
          have hs2 : M.σ d ≠ M.φ d₂ := fun h ↦ h2 (M.σ.injective h)
          refine ⟨1, ?_⟩
          simp only [zpow_one, τ, Equiv.Perm.mul_apply, liftPerm_inl, hsp, hs1, hs2,
            Sum.inl.injEq, reduceCtorEq, ↓reduceIte]
    have hreach_pow : ∀ (n : ℕ) (d : D), τ.SameCycle (Sum.inl d) (Sum.inl ((M.σ ^ n) d)) := by
      intro n d
      induction n with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (hstep_σ _)
    have hsc_inl : ∀ d₁' d₂' : D, M.src d₁' = M.src d₂' →
        τ.SameCycle (Sum.inl d₁') (Sum.inl d₂') := fun a b h ↦ by
      obtain ⟨n, rfl⟩ := M.σ_trans a b h; exact hreach_pow n a
    have hsc_x : ∀ z : D ⊕ Bool, ∃ d : D, M.src d = (match z with
        | Sum.inl d => M.src d | Sum.inr false => M.tgt d₁ | Sum.inr true => M.tgt d₂) ∧
        τ.SameCycle z (Sum.inl d) := fun z ↦ by
      cases z with
      | inl d => exact ⟨d, rfl, Equiv.Perm.SameCycle.rfl⟩
      | inr b =>
        cases b
        · exact ⟨M.φ d₁, M.src_φ d₁, ⟨1, by simpa using hτ_f⟩⟩
        · exact ⟨M.φ d₂, M.src_φ d₂, ⟨1, by simpa using hτ_t⟩⟩
    obtain ⟨dx, hdx, hscx⟩ := hsc_x x
    obtain ⟨dy, hdy, hscy⟩ := hsc_x y
    have hsc : τ.SameCycle x y :=
      hscx.trans ((hsc_inl dx dy (hdx.trans (hxy.trans hdy.symm))).trans hscy.symm)
    exact hsc.exists_nat_pow_eq

lemma addEdgeInFace_φ_d1 (M : CombMap V D) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) :
    (M.addEdgeInFace hface hne).φ (Sum.inl d₁) = Sum.inr false := by
  have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
  rw [(M.addEdgeInFace hface hne).φ_apply]
  change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
    Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inl (M.α d₁)) = _
  rw [Equiv.Perm.mul_apply, liftPerm_inl,
    swapPair_apply (by simp [hφne]) (by simp) (by simp) (by simp)]
  have h1 : M.σ (M.α d₁) = M.φ d₁ := rfl
  simp [h1]

lemma addEdgeInFace_φ_false (M : CombMap V D) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) :
    (M.addEdgeInFace hface hne).φ (Sum.inr false) = Sum.inl (M.φ d₂) := by
  have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
  rw [(M.addEdgeInFace hface hne).φ_apply]
  change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
    Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inr true) = _
  rw [Equiv.Perm.mul_apply, liftPerm_inr,
    swapPair_apply (by simp [hφne]) (by simp) (by simp) (by simp)]
  simp

lemma addEdgeInFace_φ_d2 (M : CombMap V D) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) :
    (M.addEdgeInFace hface hne).φ (Sum.inl d₂) = Sum.inr true := by
  have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
  rw [(M.addEdgeInFace hface hne).φ_apply]
  change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
    Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inl (M.α d₂)) = _
  rw [Equiv.Perm.mul_apply, liftPerm_inl,
    swapPair_apply (by simp [hφne]) (by simp) (by simp) (by simp)]
  have h2 : M.σ (M.α d₂) = M.φ d₂ := rfl
  simp [h2, hφne.symm]

lemma addEdgeInFace_φ_true (M : CombMap V D) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) :
    (M.addEdgeInFace hface hne).φ (Sum.inr true) = Sum.inl (M.φ d₁) := by
  have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
  rw [(M.addEdgeInFace hface hne).φ_apply]
  change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
    Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inr false) = _
  rw [Equiv.Perm.mul_apply, liftPerm_inr,
    swapPair_apply (by simp [hφne]) (by simp) (by simp) (by simp)]
  simp

lemma addEdgeInFace_φ_inl_of_ne (M : CombMap V D) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) {d : D}
    (h1 : d ≠ d₁) (h2 : d ≠ d₂) :
    (M.addEdgeInFace hface hne).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
  rw [(M.addEdgeInFace hface hne).φ_apply]
  change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
    Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inl (M.α d)) = _
  rw [Equiv.Perm.mul_apply, liftPerm_inl,
    swapPair_apply (by simp [hφne]) (by simp) (by simp) (by simp)]
  have hf : M.σ (M.α d) = M.φ d := rfl
  simp [hf, M.φ.injective.ne h1, M.φ.injective.ne h2]

lemma isPlanar_addEdgeInFace (M : CombMap V D) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂)
    (hno : ∀ v : V, ∃ d : D, M.src d = v) (hP : M.IsPlanar) :
    (M.addEdgeInFace hface hne).IsPlanar := by
  let M' := M.addEdgeInFace hface hne
  have hαf : M'.α (Sum.inr false) = Sum.inr true := rfl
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
  have hφne : M.φ d₁ ≠ M.φ d₂ := M.φ.injective.ne hne
  have hsp := swapPair_apply (a := (Sum.inl (M.φ d₁) : D ⊕ Bool)) (b := Sum.inr false)
    (c := Sum.inl (M.φ d₂)) (d := Sum.inr true)
    (by simp [hφne]) (by simp) (by simp) (by simp)
  have hσ_f : M'.σ (Sum.inr false) = Sum.inl (M.φ d₁) := by
    change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
      Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inr false) = _
    rw [Equiv.Perm.mul_apply, liftPerm_inr, hsp]; simp
  have hσ_t : M'.σ (Sum.inr true) = Sum.inl (M.φ d₂) := by
    change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
      Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inr true) = _
    rw [Equiv.Perm.mul_apply, liftPerm_inr, hsp]; simp
  let iso : CombMapIso M (M'.deleteEdge (Sum.inr false)) :=
    { vertEquiv := Equiv.refl V
      dartEquiv := eD
      map_α := fun _ ↦ rfl
      map_σ := fun d ↦ by
        apply Subtype.ext
        change Sum.inl (M.σ d) = skipTwo M'.σ (Sum.inr false) (M'.α (Sum.inr false)) (Sum.inl d)
        rw [skipTwo_apply_of_ne M'.σ (M'.α_ne _).symm (by simp) (by rw [hαf]; simp)]
        have hσ_d : M'.σ (Sum.inl d) =
            if M.σ d = M.φ d₁ then Sum.inr false
            else if M.σ d = M.φ d₂ then Sum.inr true
            else Sum.inl (M.σ d) := by
          change ((Equiv.swap (Sum.inl (M.φ d₁)) (Sum.inr false) *
            Equiv.swap (Sum.inl (M.φ d₂)) (Sum.inr true)) * liftPerm M.σ) (Sum.inl d) = _
          rw [Equiv.Perm.mul_apply, liftPerm_inl, hsp]
          by_cases h1 : M.σ d = M.φ d₁
          · simp [h1]
          · by_cases h2 : M.σ d = M.φ d₂ <;> simp [h1, h2]
        rw [hσ_d]
        by_cases h1 : M.σ d = M.φ d₁
        · have hne_f : Sum.inl (M.φ d₁) ≠ M'.α (Sum.inr false) := by rw [hαf]; simp
          simp only [h1, ↓reduceIte, hσ_f, hne_f]
        · by_cases h2 : M.σ d = M.φ d₂
          · simp [h2, hφne.symm, hαf, hσ_t]
          · have hne1 : (Sum.inl (M.σ d) : D ⊕ Bool) ≠ Sum.inr false := by simp
            have hne2 : (Sum.inl (M.σ d) : D ⊕ Bool) ≠ M'.α (Sum.inr false) := by rw [hαf]; simp
            simp only [h1, h2, hne1, hne2, ↓reduceIte]
      map_src := fun _ ↦ rfl }
  have hsc12 : M.φ.SameCycle d₂ d₁ := (Quotient.exact hface).symm
  obtain ⟨k₁, hk₁⟩ := hsc12.exists_nat_pow_eq
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (M.φ ^ m) d₂ = d₁ := by
    by_cases h0 : k₁ = 0
    · subst h0; simp at hk₁; exact absurd hk₁.symm hne
    · exact ⟨k₁, by omega, hk₁⟩
  classical
  let m := Nat.find hex
  have hm_spec : 1 ≤ m ∧ (M.φ ^ m) d₂ = d₁ := Nat.find_spec hex
  have hm_min : ∀ j : ℕ, 1 ≤ j → j < m → (M.φ ^ j) d₂ ≠ d₁ := fun j hj1 hjm h ↦
    Nat.find_min hex hjm ⟨hj1, h⟩
  have hm_ne_d2 : ∀ j : ℕ, 1 ≤ j → j < m → (M.φ ^ j) d₂ ≠ d₂ := fun j hj1 hjm h ↦ by
    have hsub : (M.φ ^ (m - j)) d₂ = d₁ := by
      have h1 : (M.φ ^ (m - j)) ((M.φ ^ j) d₂) = (M.φ ^ m) d₂ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [h, hm_spec.2] at h1; exact h1
    exact Nat.find_min hex (show m - j < m by omega) ⟨by omega, hsub⟩
  have hpow_M' : ∀ j : ℕ, 1 ≤ j → j ≤ m →
      (M'.φ ^ j) (Sum.inr false) = Sum.inl ((M.φ ^ j) d₂) := fun j hj1 hjm ↦ by
    induction j with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0; rw [pow_one, pow_one]; exact M.addEdgeInFace_φ_false hface hne
      · rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega), pow_succ',
          Equiv.Perm.mul_apply]
        exact M.addEdgeInFace_φ_inl_of_ne hface hne (hm_min r (by omega) (by omega))
          (hm_ne_d2 r (by omega) (by omega))
  have hcycle_false : (M'.φ ^ (m + 1)) (Sum.inr false) = Sum.inr false := by
    rw [pow_succ', Equiv.Perm.mul_apply, hpow_M' m hm_spec.1 le_rfl, hm_spec.2]
    exact M.addEdgeInFace_φ_d1 hface hne
  have hnsc : ¬ M'.φ.SameCycle (Sum.inr false) (M'.α (Sum.inr false)) := by
    rw [hαf]
    intro hsc
    obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
    have hmod : (M'.φ ^ n) (Sum.inr false) = (M'.φ ^ (n % (m + 1))) (Sum.inr false) := by
      have hdiv : n = n % (m + 1) + (m + 1) * (n / (m + 1)) := by
        rw [add_comm]; exact (Nat.div_add_mod n (m + 1)).symm
      have hfix : ∀ t : ℕ, ((M'.φ ^ (m + 1)) ^ t) (Sum.inr false) = Sum.inr false := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hcycle_false]
      conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul, hfix]
    rw [hmod] at hn
    have hlt : n % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
    by_cases hr0 : n % (m + 1) = 0
    · rw [hr0, pow_zero, Equiv.Perm.one_apply] at hn; simp at hn
    · rw [hpow_M' (n % (m + 1)) (by omega) (by omega)] at hn; simp at hn
  have hreach_M : M.toSimpleGraph.Reachable (M.tgt d₂) (M.tgt d₁) := by
    have hstep : ∀ d : D, M.toSimpleGraph.Reachable (M.src d) (M.src (M.φ d)) := fun d ↦ by
      rw [M.src_φ]
      by_cases hloop : M.src d = M.tgt d
      · rw [hloop]
      · exact (show M.toSimpleGraph.Adj (M.src d) (M.tgt d) from ⟨hloop, d, rfl, rfl⟩).reachable
    have hpow_r : ∀ n : ℕ,
        M.toSimpleGraph.Reachable (M.src (M.φ d₂)) (M.src ((M.φ ^ (n + 1)) d₂)) := by
      intro n
      induction n with
      | zero => rw [pow_one]
      | succ n ih =>
        refine ih.trans ?_
        have hnext : (M.φ ^ (n + 1 + 1)) d₂ = M.φ ((M.φ ^ (n + 1)) d₂) := by
          rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hnext]; exact hstep _
    have h1 := hpow_r m
    rw [pow_succ', Equiv.Perm.mul_apply, hm_spec.2, M.src_φ, M.src_φ] at h1
    exact h1
  have hreach : (M'.deleteEdge (Sum.inr false)).toSimpleGraph.Reachable
      (M'.src (Sum.inr false)) (M'.tgt (Sum.inr false)) := by
    have h1 : M'.src (Sum.inr false) = M.tgt d₁ := rfl
    have h2 : M'.tgt (Sum.inr false) = M.tgt d₂ := by rw [← M'.src_α, hαf]; rfl
    rw [h1, h2]
    exact hreach_M.symm.map iso.toSimpleGraphIso.toHom
  exact isPlanar_of_deleteEdge_iso (Sum.inr false) hnsc hreach hno iso hP

lemma isSimple_addEdgeInFace (M : CombMap V D) (hS : M.IsSimple) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂)
    (htne : M.tgt d₁ ≠ M.tgt d₂) (hnadj : ¬ M.toSimpleGraph.Adj (M.tgt d₁) (M.tgt d₂)) :
    (M.addEdgeInFace hface hne).IsSimple := by
  refine ⟨fun x h ↦ ?_, fun x y hs ht ↦ ?_⟩
  · cases x with
    | inl d => exact hS.1 d h
    | inr b =>
      rw [← (M.addEdgeInFace hface hne).src_α] at h
      cases b
      · exact htne h
      · exact htne.symm h
  · cases x with
    | inl a =>
      cases y with
      | inl b => exact congrArg Sum.inl (hS.2 a b hs ht)
      | inr b =>
        rw [← (M.addEdgeInFace hface hne).src_α, ← (M.addEdgeInFace hface hne).src_α] at ht
        cases b
        · exact absurd ⟨htne, a, hs, by rw [← M.src_α]; exact ht⟩ hnadj
        · have hadj : M.toSimpleGraph.Adj (M.tgt d₂) (M.tgt d₁) :=
            ⟨htne.symm, a, hs, by rw [← M.src_α]; exact ht⟩
          exact absurd hadj.symm hnadj
    | inr b =>
      cases y with
      | inl a =>
        rw [← (M.addEdgeInFace hface hne).src_α, ← (M.addEdgeInFace hface hne).src_α] at ht
        cases b
        · exact absurd ⟨htne, a, hs.symm, by rw [← M.src_α]; exact ht.symm⟩ hnadj
        · have hadj : M.toSimpleGraph.Adj (M.tgt d₂) (M.tgt d₁) :=
            ⟨htne.symm, a, hs.symm, by rw [← M.src_α]; exact ht.symm⟩
          exact absurd hadj.symm hnadj
      | inr c =>
        cases b <;> cases c
        · rfl
        · exact absurd hs htne
        · exact absurd hs.symm htne
        · rfl

lemma toSimpleGraph_addEdgeInFace_adj (M : CombMap V D) {d₁ d₂ : D}
    (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂) (htne : M.tgt d₁ ≠ M.tgt d₂) (a b : V) :
    (M.addEdgeInFace hface hne).toSimpleGraph.Adj a b ↔
      M.toSimpleGraph.Adj a b ∨ s(a, b) = s(M.tgt d₁, M.tgt d₂) := by
  simp only [toSimpleGraph_adj, Sym2.eq_iff]
  constructor
  · rintro ⟨hab, (d | (false | true)), hs, ht⟩
    · rw [← (M.addEdgeInFace hface hne).src_α] at ht
      exact Or.inl ⟨hab, d, hs, by rw [← M.src_α]; exact ht⟩
    · rw [← (M.addEdgeInFace hface hne).src_α] at ht
      exact Or.inr (Or.inl ⟨hs.symm, ht.symm⟩)
    · rw [← (M.addEdgeInFace hface hne).src_α] at ht
      exact Or.inr (Or.inr ⟨hs.symm, ht.symm⟩)
  · rintro (⟨hab, d, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨hab, Sum.inl d, rfl, rfl⟩
    · exact ⟨htne, Sum.inr false, rfl, rfl⟩
    · exact ⟨htne.symm, Sum.inr true, rfl, rfl⟩

lemma IsFaceCycleAt.addEdgeInFace {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) {d₁ d₂ : D} (hface : M.faceOf d₁ = M.faceOf d₂) (hne : d₁ ≠ d₂)
    (hdiff : M.faceOf d₁ ≠ M.faceOf d₀) :
    (M.addEdgeInFace hface hne).IsFaceCycleAt C (Sum.inl d₀) := by
  have hpow : ∀ n : ℕ, ((M.addEdgeInFace hface hne).φ ^ n) (Sum.inl d₀) =
      Sum.inl ((M.φ ^ n) d₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      exact M.addEdgeInFace_φ_inl_of_ne hface hne
        (fun h1 ↦ hdiff (by rw [← h1, M.faceOf_φ_pow]))
        (fun h2 ↦ hdiff (hface.trans (by rw [← h2, M.faceOf_φ_pow])))
  refine ⟨?_, ?_⟩
  · rw [hpow, h.1]
  · intro i; rw [hpow]; exact h.2 i

/-- Stellar subdivision of a triangular face `(d₀, M.φ d₀, M.φ (M.φ d₀))` (distinct from the
outer face `M.faceOf d_out`): inserts a new vertex `none : Option V` inside the triangle adjacent
to its three boundary vertices, preserving planarity, simplicity, and `HasFaceCycle`. -/
theorem stellarSubdivideTriangle (M : CombMap V D) (hP : M.IsPlanar) (hS : M.IsSimple)
    (hno : ∀ v : V, ∃ d : D, M.src d = v)
    {C : List V} (hpos : 0 < C.length) {d_out : D} (hfc : M.IsFaceCycleAt C d_out)
    {d₀ : D} (htri : (M.φ ^ 3) d₀ = d₀) (hdiff : M.faceOf d₀ ≠ M.faceOf d_out)
    (hnd3 : M.src d₀ ≠ M.tgt d₀ ∧ M.tgt d₀ ≠ M.tgt (M.φ d₀) ∧ M.tgt (M.φ d₀) ≠ M.src d₀) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap (Option V) D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.HasFaceCycle (C.map some) ∧
      ∀ x y : Option V, M'.toSimpleGraph.Adj x y ↔
        match x, y with
        | some a, some b => M.toSimpleGraph.Adj a b
        | some a, none => a = M.src d₀ ∨ a = M.tgt d₀ ∨ a = M.tgt (M.φ d₀)
        | none, some b => b = M.src d₀ ∨ b = M.tgt d₀ ∨ b = M.tgt (M.φ d₀)
        | none, none => False := by
  let d₁ := M.φ d₀
  let d₂ := M.φ d₁
  have hd₂ : M.φ d₂ = d₀ := by simpa [d₁, d₂, pow_succ'] using htri
  have hαd₂ : M.α (M.α d₂) = d₂ := M.α_invol d₂
  have hsrc_αd₂ : M.src (M.α d₂) = M.src d₀ := by rw [M.src_α, ← M.src_φ, hd₂]
  let M₁ := M.addLeaf (M.α d₂)
  have hP₁ : M₁.IsPlanar := M.isPlanar_addLeaf (M.α d₂) hno hP
  have hS₁ : M₁.IsSimple := M.isSimple_addLeaf hS (M.α d₂)
  have hno₁ : ∀ x : Option V, ∃ e : D ⊕ Bool, M₁.src e = x := fun x ↦ by
    cases x with
    | none => exact ⟨Sum.inr true, rfl⟩
    | some a => obtain ⟨e, he⟩ := hno a; exact ⟨Sum.inl e, congrArg some he⟩
  have hf2 : M.faceOf d₂ = M.faceOf d₀ := by rw [← M.faceOf_φ d₂, hd₂]
  have hfc₁ : M₁.IsFaceCycleAt (C.map some) (Sum.inl d_out) :=
    hfc.addLeaf (by rw [hαd₂, hf2]; exact hdiff)
  have h02 : d₀ ≠ d₂ := fun h ↦ hnd3.2.2 (by
    have := congrArg M.src h; rw [M.src_φ d₁] at this; exact this.symm)
  have h12 : d₁ ≠ d₂ := fun h ↦ hnd3.2.1 (by
    have := congrArg M.src h; rw [M.src_φ, M.src_φ] at this; exact this)
  have hφ₁_d0 : M₁.φ (Sum.inl d₀) = Sum.inl d₁ :=
    M.addLeaf_φ_inl_of_ne (M.α d₂) d₀ (by rw [hαd₂]; exact h02)
  have hφ₁_d1 : M₁.φ (Sum.inl d₁) = Sum.inl d₂ :=
    M.addLeaf_φ_inl_of_ne (M.α d₂) d₁ (by rw [hαd₂]; exact h12)
  have hφ₁_f : M₁.φ (Sum.inr false) = Sum.inr true := M.addLeaf_φ_false (M.α d₂)
  have hφ₁_t : M₁.φ (Sum.inr true) = Sum.inl d₀ := by
    have hσ : M.σ (M.α d₂) = d₀ := by rw [← M.φ_apply, hd₂]
    simpa [hσ] using M.addLeaf_φ_true (M.α d₂)
  have hface_f_d0 : M₁.faceOf (Sum.inr false) = M₁.faceOf (Sum.inl d₀) := by
    rw [← M₁.faceOf_φ (Sum.inr false), hφ₁_f, ← M₁.faceOf_φ (Sum.inr true), hφ₁_t]
  have hdiff₁ : M₁.faceOf (Sum.inr false) ≠ M₁.faceOf (Sum.inl d_out) := by
    intro hf
    rw [hface_f_d0] at hf
    have hpos' : 0 < (C.map some).length := by simpa using hpos
    obtain ⟨i, hi⟩ := (hfc₁.mem_orbit_iff hpos' (Sum.inl d₀)).mp hf
    have hpow : ∀ n : ℕ, (M₁.φ ^ n) (Sum.inl d_out) = Sum.inl ((M.φ ^ n) d_out) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        apply M.addLeaf_φ_inl_of_ne
        intro heq; rw [hαd₂] at heq
        exact hdiff (hf2.symm.trans (by rw [← heq, M.faceOf_φ_pow]))
    rw [hpow] at hi
    have hd0_eq : d₀ = (M.φ ^ i.1) d_out := Sum.inl.inj hi
    exact hdiff (by rw [hd0_eq, M.faceOf_φ_pow])
  have hne_f_d0 : (Sum.inr false : D ⊕ Bool) ≠ Sum.inl d₀ := by simp
  let M₂ := M₁.addEdgeInFace hface_f_d0 hne_f_d0
  have hP₂ : M₂.IsPlanar := M₁.isPlanar_addEdgeInFace hface_f_d0 hne_f_d0 hno₁ hP₁
  have ht_f : M₁.tgt (Sum.inr false) = none := rfl
  have ht_d0 : M₁.tgt (Sum.inl d₀) = some (M.tgt d₀) := rfl
  have hS₂ : M₂.IsSimple := M₁.isSimple_addEdgeInFace hS₁ hface_f_d0 hne_f_d0
    (by rw [ht_f, ht_d0]; simp) (by
      rw [ht_f, ht_d0, M.toSimpleGraph_addLeaf_adj, hsrc_αd₂]; exact hnd3.1.symm)
  have hno₂ : ∀ x : Option V, ∃ e : (D ⊕ Bool) ⊕ Bool, M₂.src e = x := fun x ↦ by
    obtain ⟨e, he⟩ := hno₁ x; exact ⟨Sum.inl e, he⟩
  have hfc₂ : M₂.IsFaceCycleAt (C.map some) (Sum.inl (Sum.inl d_out)) :=
    hfc₁.addEdgeInFace hface_f_d0 hne_f_d0 hdiff₁
  have hφ₂_f : M₂.φ (Sum.inl (Sum.inr false)) = Sum.inr false :=
    M₁.addEdgeInFace_φ_d1 hface_f_d0 hne_f_d0
  have hφ₂_newf : M₂.φ (Sum.inr false) = Sum.inl (Sum.inl d₁) := by
    rw [M₁.addEdgeInFace_φ_false hface_f_d0 hne_f_d0, hφ₁_d0]
  have hface_f_d1 : M₂.faceOf (Sum.inl (Sum.inr false)) = M₂.faceOf (Sum.inl (Sum.inl d₁)) := by
    rw [← M₂.faceOf_φ (Sum.inl (Sum.inr false)), hφ₂_f, ← M₂.faceOf_φ (Sum.inr false), hφ₂_newf]
  have hdiff₂ : M₂.faceOf (Sum.inl (Sum.inr false)) ≠ M₂.faceOf (Sum.inl (Sum.inl d_out)) := by
    intro hf
    have hpos' : 0 < (C.map some).length := by simpa using hpos
    obtain ⟨i, hi⟩ := (hfc₂.mem_orbit_iff hpos' (Sum.inl (Sum.inr false))).mp hf
    have hpow : ∀ n : ℕ, (M₂.φ ^ n) (Sum.inl (Sum.inl d_out)) =
        Sum.inl ((M₁.φ ^ n) (Sum.inl d_out)) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        exact M₁.addEdgeInFace_φ_inl_of_ne hface_f_d0 hne_f_d0
          (fun h1 ↦ hdiff₁ (by rw [← h1, M₁.faceOf_φ_pow]))
          (fun h2 ↦ hdiff₁ (hface_f_d0.trans (by rw [← h2, M₁.faceOf_φ_pow])))
    rw [hpow] at hi
    exact hdiff₁ (by rw [Sum.inl.inj hi, M₁.faceOf_φ_pow])
  have hne_f_d1 : (Sum.inl (Sum.inr false) : (D ⊕ Bool) ⊕ Bool) ≠ Sum.inl (Sum.inl d₁) := by simp
  let M₃ := M₂.addEdgeInFace hface_f_d1 hne_f_d1
  have ht2_f : M₂.tgt (Sum.inl (Sum.inr false)) = none := rfl
  have ht2_d1 : M₂.tgt (Sum.inl (Sum.inl d₁)) = some (M.tgt d₁) := rfl
  have hP₃ : M₃.IsPlanar := M₂.isPlanar_addEdgeInFace hface_f_d1 hne_f_d1 hno₂ hP₂
  have hS₃ : M₃.IsSimple := M₂.isSimple_addEdgeInFace hS₂ hface_f_d1 hne_f_d1
    (by rw [ht2_f, ht2_d1]; simp) (by
      rw [ht2_f, ht2_d1, M₁.toSimpleGraph_addEdgeInFace_adj hface_f_d0 hne_f_d0
        (by rw [ht_f, ht_d0]; simp), M.toSimpleGraph_addLeaf_adj, hsrc_αd₂,
        ht_f, ht_d0, Sym2.eq_iff]
      rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
      · exact hnd3.2.2 h
      · exact hnd3.2.1 (Option.some.inj h).symm
      · simp at h)
  have hfc₃ : M₃.IsFaceCycleAt (C.map some) (Sum.inl (Sum.inl (Sum.inl d_out))) :=
    hfc₂.addEdgeInFace hface_f_d1 hne_f_d1 hdiff₂
  refine ⟨((D ⊕ Bool) ⊕ Bool) ⊕ Bool, inferInstance, inferInstance, M₃, hP₃, hS₃, ⟨_, hfc₃⟩, ?_⟩
  intro x y
  rw [M₂.toSimpleGraph_addEdgeInFace_adj hface_f_d1 hne_f_d1 (by rw [ht2_f, ht2_d1]; simp),
    M₁.toSimpleGraph_addEdgeInFace_adj hface_f_d0 hne_f_d0 (by rw [ht_f, ht_d0]; simp),
    M.toSimpleGraph_addLeaf_adj, ht_f, ht_d0, ht2_f, ht2_d1, hsrc_αd₂, Sym2.eq_iff, Sym2.eq_iff]
  cases x with
  | none =>
    cases y with
    | none => simp
    | some b =>
      constructor
      · rintro ((rfl | ⟨_, h⟩ | ⟨h, _⟩) | ⟨_, h⟩ | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Option.some.inj h))
        · simp at h
        · exact Or.inr (Or.inr (Option.some.inj h))
        · simp at h
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | some a =>
    cases y with
    | none =>
      constructor
      · rintro ((rfl | ⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inl rfl
        · simp at h
        · exact Or.inr (Or.inl (Option.some.inj h))
        · simp at h
        · exact Or.inr (Or.inr (Option.some.inj h))
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | some b => simp

end CombMap

end SimpleGraph
