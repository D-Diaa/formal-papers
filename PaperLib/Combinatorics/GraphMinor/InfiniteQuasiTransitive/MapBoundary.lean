module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.JordanCurve

/-!
# Combinatorial Map Isomorphisms, Face Cycles, Mirroring, Cycle Maps, and Leaf Attachment

This module provides the boundary and isomorphism layer for finite planar combinatorial maps
(`SimpleGraph.CombMap`) under standard Lean axioms:

1. **Map isomorphisms (`CombMapIso`)**: transfer `numEdges`, `numFaces` (for maps without isolated
   vertices), `numComps`, `IsPlanar`, and `IsSimple`, and lift planarity backwards across
   `CombMap.contractEdge` and `CombMap.deleteEdge`.
2. **Face-cycle boundary API (`IsFaceCycleAt`, `HasFaceCycle`)**: witness a face whose boundary
   walk reads a simple cycle `C : List V` in exact cyclic order, with rotation, reindexing,
   non-boundary edge deletion (`exists_deleteNonEdges`), and orientation reversal (`mirror`).
3. **Base cycle map (`cycleMapFin`, `cycleMap`)**: explicit simple planar map of any cycle of
   length $\ge 3$.
4. **Leaf attachment (`addLeaf`)**: attach a new degree-1 vertex to a corner while preserving
   planarity, simplicity, and non-incident face cycles.

## Main declarations

* `SimpleGraph.CombMap.CombMapIso`
* `SimpleGraph.CombMap.isPlanar_of_contractEdge_iso`
* `SimpleGraph.CombMap.isPlanar_of_deleteEdge_iso`
* `SimpleGraph.CombMap.IsFaceCycleAt`, `SimpleGraph.CombMap.HasFaceCycle`
* `SimpleGraph.CombMap.exists_deleteNonEdges`
* `SimpleGraph.CombMap.mirror`, `SimpleGraph.CombMap.cycleMap`
* `SimpleGraph.CombMap.addLeaf`
-/

@[expose] public section

namespace SimpleGraph

namespace CombMap

universe u v w

/-! ### Section 1: Combinatorial Map Isomorphisms and Reverse Planarity Transfer -/

/-- Helper evaluating `skipTwo p a b x` for `x ∉ {a, b}` via `skipPt_apply_of_ne`. -/
lemma skipTwo_apply_of_ne {X : Type*} [DecidableEq X] (p : Equiv.Perm X) {a b x : X}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    skipTwo p a b x =
      if p x = a then (if p a = b then p b else p a)
      else if p x = b then (if p b = a then p a else p b)
      else p x := by
  change skipPt (skipPt p a) b x = _
  rw [skipPt_apply_of_ne _ hxb, skipPt_apply_of_ne _ hxa, skipPt_apply_of_ne _ hab.symm]
  by_cases h1 : p x = a
  · have hpb : p b ≠ a := fun h ↦ hxb (p.injective (h1.trans h.symm))
    by_cases h2 : p a = b <;> simp [h1, hpb, h2]
  · by_cases h2 : p x = b
    · simp [h2, hab.symm]
    · simp [h1, h2]

/-- An isomorphism between two finite combinatorial maps, intertwining `α`, `σ`, and `src`. -/
structure CombMapIso {V₁ V₂ D₁ D₂ : Type*} [Fintype V₁] [Fintype V₂] [Fintype D₁] [Fintype D₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D₁] [DecidableEq D₂]
    (M₁ : CombMap V₁ D₁) (M₂ : CombMap V₂ D₂) where
  /-- Bijection between vertex sets. -/
  vertEquiv : V₁ ≃ V₂
  /-- Bijection between dart sets. -/
  dartEquiv : D₁ ≃ D₂
  map_α : ∀ d, dartEquiv (M₁.α d) = M₂.α (dartEquiv d)
  map_σ : ∀ d, dartEquiv (M₁.σ d) = M₂.σ (dartEquiv d)
  map_src : ∀ d, vertEquiv (M₁.src d) = M₂.src (dartEquiv d)

namespace CombMapIso

variable {V₁ V₂ D₁ D₂ : Type*} [Fintype V₁] [Fintype V₂] [Fintype D₁] [Fintype D₂]
  [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D₁] [DecidableEq D₂]
  {M₁ : CombMap V₁ D₁} {M₂ : CombMap V₂ D₂}

lemma map_tgt (e : CombMapIso M₁ M₂) (d : D₁) :
    e.vertEquiv (M₁.tgt d) = M₂.tgt (e.dartEquiv d) := by
  rw [← M₁.src_α, e.map_src, e.map_α, M₂.src_α]

lemma map_φ (e : CombMapIso M₁ M₂) (d : D₁) :
    e.dartEquiv (M₁.φ d) = M₂.φ (e.dartEquiv d) := by
  rw [M₁.φ_apply, M₂.φ_apply, e.map_σ, e.map_α]

lemma map_φ_pow (e : CombMapIso M₁ M₂) (n : ℕ) (d : D₁) :
    e.dartEquiv ((M₁.φ ^ n) d) = (M₂.φ ^ n) (e.dartEquiv d) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, e.map_φ, ih, pow_succ', Equiv.Perm.mul_apply]

/-- Graph isomorphism on underlying simple graphs induced by a `CombMapIso`. -/
def toSimpleGraphIso (e : CombMapIso M₁ M₂) : M₁.toSimpleGraph ≃g M₂.toSimpleGraph where
  toEquiv := e.vertEquiv
  map_rel_iff' := by
    intro a b
    simp only [toSimpleGraph_adj]
    constructor
    · rintro ⟨hne, d, h1, h2⟩
      exact ⟨fun h ↦ hne (congrArg e.vertEquiv h), e.dartEquiv.symm d,
        e.vertEquiv.injective (by rw [e.map_src, e.dartEquiv.apply_symm_apply, h1]),
        e.vertEquiv.injective (by rw [e.map_tgt, e.dartEquiv.apply_symm_apply, h2])⟩
    · rintro ⟨hne, d, h1, h2⟩
      exact ⟨e.vertEquiv.injective.ne hne, e.dartEquiv d,
        by rw [← e.map_src, h1], by rw [← e.map_tgt, h2]⟩

lemma numEdges_eq (e : CombMapIso M₁ M₂) : M₁.numEdges = M₂.numEdges := by
  have h1 := M₁.two_mul_numEdges
  have h2 := M₂.two_mul_numEdges
  have hD : Fintype.card D₁ = Fintype.card D₂ := Fintype.card_congr e.dartEquiv
  omega

lemma numComps_eq (e : CombMapIso M₁ M₂) : M₁.numComps = M₂.numComps := by
  classical
  have _ : Finite M₁.toSimpleGraph.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have _ : Fintype M₁.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  have _ : Finite M₂.toSimpleGraph.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have _ : Fintype M₂.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [M₁.numComps_eq_card, M₂.numComps_eq_card]
  let g := e.toSimpleGraphIso
  refine Fintype.card_congr
    { toFun := ConnectedComponent.map g.toHom
      invFun := ConnectedComponent.map g.symm.toHom
      left_inv := fun c ↦ ConnectedComponent.ind (fun v ↦ by
        change M₁.toSimpleGraph.connectedComponentMk (g.symm (g v)) = _
        simp) c
      right_inv := fun c ↦ ConnectedComponent.ind (fun v ↦ by
        change M₂.toSimpleGraph.connectedComponentMk (g (g.symm v)) = _
        simp) c }

lemma noIso_iff (e : CombMapIso M₁ M₂) :
    (∀ v : V₁, ∃ d : D₁, M₁.src d = v) ↔ (∀ v : V₂, ∃ d : D₂, M₂.src d = v) := by
  constructor
  · intro h v
    obtain ⟨d, hd⟩ := h (e.vertEquiv.symm v)
    exact ⟨e.dartEquiv d, by rw [← e.map_src, hd, e.vertEquiv.apply_symm_apply]⟩
  · intro h v
    obtain ⟨d, hd⟩ := h (e.vertEquiv v)
    exact ⟨e.dartEquiv.symm d, e.vertEquiv.injective (by
      rw [e.map_src, e.dartEquiv.apply_symm_apply, hd])⟩

lemma numFaces_eq_of_noIso (e : CombMapIso M₁ M₂) (hno : ∀ v : V₁, ∃ d : D₁, M₁.src d = v) :
    M₁.numFaces = M₂.numFaces := by
  classical
  have _ : Finite M₁.Face := Quotient.finite _
  have _ : Fintype M₁.Face := Fintype.ofFinite _
  have _ : Finite M₂.Face := Quotient.finite _
  have _ : Fintype M₂.Face := Fintype.ofFinite _
  rw [M₁.numFaces_eq_card_face (M₁.numIsolated_eq_zero_of_forall hno),
    M₂.numFaces_eq_card_face (M₂.numIsolated_eq_zero_of_forall (e.noIso_iff.mp hno))]
  have h1 : cmPermOrb M₁.φ = Fintype.card M₁.Face := by
    rw [permOrbitCount_eq_card]; exact Fintype.card_congr (Equiv.refl _)
  have h2 : cmPermOrb M₂.φ = Fintype.card M₂.Face := by
    rw [permOrbitCount_eq_card]; exact Fintype.card_congr (Equiv.refl _)
  rw [← h1, ← h2]
  exact cmPermOrb_congr e.dartEquiv M₁.φ M₂.φ e.map_φ

lemma isPlanar_iff_of_noIso (e : CombMapIso M₁ M₂) (hno : ∀ v : V₁, ∃ d : D₁, M₁.src d = v) :
    M₁.IsPlanar ↔ M₂.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, eulerChar_def, eulerChar_def,
    Fintype.card_congr e.vertEquiv, e.numEdges_eq, e.numFaces_eq_of_noIso hno, e.numComps_eq]

lemma isSimple_iff (e : CombMapIso M₁ M₂) : M₁.IsSimple ↔ M₂.IsSimple := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun d h ↦ h1 (e.dartEquiv.symm d) (e.vertEquiv.injective (by
        rw [e.map_src, e.map_tgt, e.dartEquiv.apply_symm_apply]; exact h)),
      fun d₁ d₂ hs ht ↦ e.dartEquiv.symm.injective (h2 _ _
        (e.vertEquiv.injective (by rw [e.map_src, e.map_src, e.dartEquiv.apply_symm_apply,
          e.dartEquiv.apply_symm_apply, hs]))
        (e.vertEquiv.injective (by rw [e.map_tgt, e.map_tgt, e.dartEquiv.apply_symm_apply,
          e.dartEquiv.apply_symm_apply, ht])))⟩
  · intro ⟨h1, h2⟩
    refine ⟨fun d h ↦ h1 (e.dartEquiv d) (by rw [← e.map_src, ← e.map_tgt, h]),
      fun d₁ d₂ hs ht ↦ e.dartEquiv.injective (h2 _ _
        (by rw [← e.map_src, ← e.map_src, hs]) (by rw [← e.map_tgt, ← e.map_tgt, ht]))⟩

end CombMapIso

/-- Planarity transfer from a contracted map back to the pre-contraction map. -/
lemma isPlanar_of_contractEdge_iso {V₁ V₂ D₁ D₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype D₁] [Fintype D₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D₁] [DecidableEq D₂]
    {M₁ : CombMap V₁ D₁} {M₂ : CombMap V₂ D₂} (d : D₂) (hne : M₂.src d ≠ M₂.tgt d)
    (hno : ∀ v : V₁, ∃ x : D₁, M₁.src x = v)
    (e : CombMapIso M₁ (M₂.contractEdge d hne)) (hP : M₁.IsPlanar) : M₂.IsPlanar := by
  have hPc : (M₂.contractEdge d hne).IsPlanar := (e.isPlanar_iff_of_noIso hno).mp hP
  rw [isPlanar_iff, M₂.eulerChar_contractEdge d hne, M₂.numComps_contractEdge d hne] at hPc
  exact hPc

/-- Planarity transfer from an edge-deleted map back to the map with one extra face-splitting
edge `d` whose endpoints are already connected in the deleted map. -/
lemma isPlanar_of_deleteEdge_iso {V₁ V₂ D₁ D₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype D₁] [Fintype D₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D₁] [DecidableEq D₂]
    {M₁ : CombMap V₁ D₁} {M₂ : CombMap V₂ D₂} (d : D₂)
    (hnsc : ¬ M₂.φ.SameCycle d (M₂.α d))
    (hreach : (M₂.deleteEdge d).toSimpleGraph.Reachable (M₂.src d) (M₂.tgt d))
    (hno : ∀ v : V₁, ∃ x : D₁, M₁.src x = v)
    (e : CombMapIso M₁ (M₂.deleteEdge d)) (hP : M₁.IsPlanar) : M₂.IsPlanar := by
  classical
  have hPd : (M₂.deleteEdge d).IsPlanar := (e.isPlanar_iff_of_noIso hno).mp hP
  have hE : (M₂.deleteEdge d).numEdges + 1 = M₂.numEdges := M₂.numEdges_deleteEdge d
  have hF : (M₂.deleteEdge d).numFaces + 1 = M₂.numFaces :=
    M₂.numFaces_deleteEdge_of_not_sameCycle hnsc
  have hC : (M₂.deleteEdge d).numComps = M₂.numComps := by
    let G := M₂.toSimpleGraph
    let G' := (M₂.deleteEdge d).toSimpleGraph
    have hle : G' ≤ G := M₂.toSimpleGraph_deleteEdge_le d
    have _ : Finite G.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
    have _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have _ : Finite G'.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
    have _ : Fintype G'.ConnectedComponent := Fintype.ofFinite _
    rw [(M₂.deleteEdge d).numComps_eq_card, M₂.numComps_eq_card]
    let f : G'.ConnectedComponent → G.ConnectedComponent := ConnectedComponent.map (Hom.ofLE hle)
    refine Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · intro c₁ c₂ hEq
      refine ConnectedComponent.ind (fun u ↦ ConnectedComponent.ind (fun v hEq ↦ ?_) c₂) c₁ hEq
      have hG : G.Reachable u v := ConnectedComponent.eq.mp hEq
      obtain ⟨w⟩ := hG
      apply ConnectedComponent.eq.mpr
      clear hEq
      induction w with
      | nil => exact Reachable.refl _
      | @cons a b c hadj _ ih =>
        refine Reachable.trans ?_ ih
        rcases hadj with ⟨hne, x, rfl, rfl⟩
        by_cases h1 : x = d
        · subst h1; exact hreach
        · by_cases h2 : x = M₂.α d
          · subst h2; rw [M₂.src_α, M₂.tgt_α]; exact hreach.symm
          · exact (show G'.Adj (M₂.src x) (M₂.tgt x) from ⟨hne, ⟨x, h1, h2⟩, rfl, rfl⟩).reachable
    · intro c
      refine ConnectedComponent.ind (fun v ↦ ⟨G'.connectedComponentMk v, rfl⟩) c
  rw [isPlanar_iff, eulerChar_def] at hPd ⊢
  omega

/-! ### Section 2: Face-Cycle Boundary API, Reindexing, Mirroring, and Non-Edge Deletion -/

variable {V : Type u} {W : Type w} {D : Type v}
  [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-- A dart `d₀` generates a facial boundary reading the list `C` in exact cyclic order under
`M.φ`: `(M.φ ^ C.length) d₀ = d₀` and `M.src ((M.φ ^ i) d₀) = C[i]` for all `i < C.length`. -/
def IsFaceCycleAt (M : CombMap V D) (C : List V) (d₀ : D) : Prop :=
  (M.φ ^ C.length) d₀ = d₀ ∧
  ∀ (i : Fin C.length), M.src ((M.φ ^ i.1) d₀) = C.get i

lemma isFaceCycleAt_iff (M : CombMap V D) (C : List V) (d₀ : D) :
    M.IsFaceCycleAt C d₀ ↔
      (M.φ ^ C.length) d₀ = d₀ ∧
      ∀ (i : Fin C.length), M.src ((M.φ ^ i.1) d₀) = C.get i := Iff.rfl

/-- `M` has a face whose boundary reads `C` in exact cyclic order. -/
def HasFaceCycle (M : CombMap V D) (C : List V) : Prop :=
  ∃ d₀ : D, M.IsFaceCycleAt C d₀

lemma hasFaceCycle_iff (M : CombMap V D) (C : List V) :
    M.HasFaceCycle C ↔ ∃ d₀ : D, M.IsFaceCycleAt C d₀ := Iff.rfl

lemma faceOf_φ_pow (M : CombMap V D) (n : ℕ) (d : D) :
    M.faceOf ((M.φ ^ n) d) = M.faceOf d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.faceOf_φ, ih]

lemma IsFaceCycleAt.pow_mod {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) (n : ℕ) :
    (M.φ ^ n) d₀ = (M.φ ^ (n % C.length)) d₀ := by
  have hdiv : n = n % C.length + C.length * (n / C.length) := by
    rw [add_comm]; exact (Nat.div_add_mod n C.length).symm
  have hfix : ∀ m : ℕ, ((M.φ ^ C.length) ^ m) d₀ = d₀ := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, h.1]
  conv_lhs => rw [hdiv, pow_add, Equiv.Perm.mul_apply, pow_mul, hfix]

lemma IsFaceCycleAt.mem_orbit_iff {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) (hpos : 0 < C.length) (d : D) :
    M.faceOf d = M.faceOf d₀ ↔ ∃ i : Fin C.length, d = (M.φ ^ i.1) d₀ := by
  constructor
  · intro hf
    have hsc : M.φ.SameCycle d₀ d := (Quotient.exact hf).symm
    obtain ⟨m, rfl⟩ := hsc.exists_nat_pow_eq
    exact ⟨⟨m % C.length, Nat.mod_lt _ hpos⟩, h.pow_mod m⟩
  · rintro ⟨i, rfl⟩
    exact M.faceOf_φ_pow i.1 d₀

lemma IsFaceCycleAt.src_pow {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) (i : Fin C.length) :
    M.src ((M.φ ^ i.1) d₀) = C.get i := h.2 i

lemma IsFaceCycleAt.tgt_pow {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) (hpos : 0 < C.length) (i : Fin C.length) :
    M.tgt ((M.φ ^ i.1) d₀) = C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ := by
  rw [← M.src_φ, ← Equiv.Perm.mul_apply, ← pow_succ', h.pow_mod (i.1 + 1)]
  exact h.2 ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩

lemma IsFaceCycleAt.α_not_sameFace {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) (h3 : 3 ≤ C.length) (hnd : C.Nodup) (i : Fin C.length) :
    M.faceOf (M.α ((M.φ ^ i.1) d₀)) ≠ M.faceOf d₀ := by
  intro hf
  have hpos : 0 < C.length := by omega
  obtain ⟨j, hj⟩ := (h.mem_orbit_iff hpos _).mp hf
  have hs : C.get j = C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ := by
    rw [← h.src_pow j, ← hj, M.src_α, h.tgt_pow hpos i]
  have ht : C.get ⟨(j.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ = C.get i := by
    rw [← h.tgt_pow hpos j, ← hj, M.tgt_α, h.src_pow i]
  have hj_eq : j.1 = (i.1 + 1) % C.length :=
    congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) hs)
  have hi_eq : (j.1 + 1) % C.length = i.1 :=
    congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) ht)
  have h2 : (i.1 + 2) % C.length = i.1 := by
    have : ((i.1 + 1) % C.length + 1) % C.length = (i.1 + 2) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [← this, ← hj_eq, hi_eq]
  have hi := i.2
  by_cases hc : i.1 + 2 < C.length
  · rw [Nat.mod_eq_of_lt hc] at h2; omega
  · have hlt : i.1 + 2 - C.length < C.length := by omega
    have hmod : (i.1 + 2) % C.length = i.1 + 2 - C.length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
    omega

lemma IsFaceCycleAt.rotate {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) (hpos : 0 < C.length) (r : ℕ) :
    M.IsFaceCycleAt (C.rotate r) ((M.φ ^ r) d₀) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_rotate, ← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add,
      Equiv.Perm.mul_apply, h.1]
  · intro i
    have hi : i.1 < C.length := by simpa [List.length_rotate] using i.2
    rw [← Equiv.Perm.mul_apply, ← pow_add, h.pow_mod (i.1 + r)]
    have hget : (C.rotate r).get i =
        C.get ⟨(i.1 + r) % C.length, Nat.mod_lt _ hpos⟩ := by
      simp [List.get_eq_getElem, List.getElem_rotate]
    rw [hget]
    exact h.2 ⟨(i.1 + r) % C.length, Nat.mod_lt _ hpos⟩

lemma IsFaceCycleAt.iso {V₁ V₂ D₁ D₂ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype D₁] [Fintype D₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq D₁] [DecidableEq D₂]
    {M₁ : CombMap V₁ D₁} {M₂ : CombMap V₂ D₂} (e : CombMapIso M₁ M₂)
    {C : List V₁} {d₀ : D₁} (h : M₁.IsFaceCycleAt C d₀) :
    M₂.IsFaceCycleAt (C.map e.vertEquiv) (e.dartEquiv d₀) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_map, ← e.map_φ_pow, h.1]
  · intro i
    rw [← e.map_φ_pow, ← e.map_src, List.get_eq_getElem, List.getElem_map]
    exact congrArg e.vertEquiv (h.2 ⟨i.1, by simpa using i.2⟩)

lemma isSimple_reindexVert [Fintype W] [DecidableEq W] (M : CombMap V D) (e : V ≃ W) :
    (M.reindexVert e).IsSimple ↔ M.IsSimple := by
  let iso : CombMapIso M (M.reindexVert e) :=
    ⟨e, Equiv.refl D, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact iso.isSimple_iff.symm

lemma IsFaceCycleAt.reindexVert [Fintype W] [DecidableEq W] {M : CombMap V D}
    {C : List V} {d₀ : D} (h : M.IsFaceCycleAt C d₀) (e : V ≃ W) :
    (M.reindexVert e).IsFaceCycleAt (C.map e) d₀ := by
  let iso : CombMapIso M (M.reindexVert e) :=
    ⟨e, Equiv.refl D, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact h.iso iso

/-- Deleting an edge whose two darts are disjoint from the outer face `faceOf d₀` preserves
`IsFaceCycleAt C d₀`. -/
lemma IsFaceCycleAt.deleteEdge {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) {d : D}
    (hd1 : M.faceOf d ≠ M.faceOf d₀) (hd2 : M.faceOf (M.α d) ≠ M.faceOf d₀) :
    (M.deleteEdge d).IsFaceCycleAt C
      ⟨d₀, fun h1 ↦ hd1 (by rw [h1]), fun h2 ↦ hd2 (by rw [h2])⟩ := by
  have hmem : ∀ n : ℕ, (M.φ ^ n) d₀ ≠ d ∧ (M.φ ^ n) d₀ ≠ M.α d := fun n ↦
    ⟨fun h1 ↦ hd1 (by rw [← h1, M.faceOf_φ_pow]),
     fun h2 ↦ hd2 (by rw [← h2, M.faceOf_φ_pow])⟩
  let d₀' : {x : D // x ≠ d ∧ x ≠ M.α d} := ⟨d₀, hmem 0⟩
  have hstep : ∀ n : ℕ, (((M.deleteEdge d).φ ^ n) d₀').1 = (M.φ ^ n) d₀ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
      have hα_ne1 : M.α ((M.φ ^ n) d₀) ≠ d := fun h1 ↦ (hmem n).2 (by rw [← h1, M.α_invol])
      have hα_ne2 : M.α ((M.φ ^ n) d₀) ≠ M.α d := fun h2 ↦ (hmem n).1 (M.α.injective h2)
      have hφ_ne : M.φ ((M.φ ^ n) d₀) ≠ d ∧ M.φ ((M.φ ^ n) d₀) ≠ M.α d := by
        simpa [pow_succ'] using hmem (n + 1)
      change skipTwo M.σ d (M.α d) (M.α (((M.deleteEdge d).φ ^ n) d₀').1) = M.φ ((M.φ ^ n) d₀)
      rw [ih, skipTwo_apply_of_ne M.σ (M.α_ne d).symm hα_ne1 hα_ne2]
      have h1 : M.σ (M.α ((M.φ ^ n) d₀)) ≠ d := hφ_ne.1
      have h2 : M.σ (M.α ((M.φ ^ n) d₀)) ≠ M.α d := hφ_ne.2
      simp [h1, h2, M.φ_apply]
  refine ⟨Subtype.ext ((hstep C.length).trans h.1), fun i ↦ ?_⟩
  change M.src ((((M.deleteEdge d).φ ^ i.1) d₀').1) = C.get i
  rw [hstep i.1]
  exact h.2 i

/-- Iteratively delete all edges of a simple planar map `M` that do not belong to a spanning
subgraph `H ≤ M.toSimpleGraph`, preserving planarity, simplicity, and any outer face cycle `C`
whose edges lie in `H`. -/
theorem exists_deleteNonEdges {H : SimpleGraph V} (M : CombMap V D)
    (hP : M.IsPlanar) (hS : M.IsSimple) (hle : H ≤ M.toSimpleGraph)
    {C : List V} (h3 : 3 ≤ C.length) (hface : M.HasFaceCycle C)
    (hC_sub : ∀ i : Fin C.length,
      H.Adj (C.get i) (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩)) :
    ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap V D'),
      M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph = H ∧ M'.HasFaceCycle C := by
  suffices h : ∀ (n : ℕ) {D₀ : Type v} [Fintype D₀] [DecidableEq D₀] (N : CombMap V D₀),
      N.numEdges ≤ n → N.IsPlanar → N.IsSimple → H ≤ N.toSimpleGraph → N.HasFaceCycle C →
      ∃ (D' : Type v) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap V D'),
        M'.IsPlanar ∧ M'.IsSimple ∧ M'.toSimpleGraph = H ∧ M'.HasFaceCycle C from
    h M.numEdges M le_rfl hP hS hle hface
  intro n
  induction n with
  | zero =>
    intro D₀ _ _ N hE hN hSN hleN hFN
    have hcard : Fintype.card D₀ = 0 := by have := N.two_mul_numEdges; omega
    have _ : IsEmpty D₀ := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨D₀, inferInstance, inferInstance, N, hN, hSN, le_antisymm ?_ hleN, hFN⟩
    intro a b ⟨_, d, _⟩; exact isEmptyElim d
  | succ n ih =>
    intro D₀ _ _ N hE hN hSN hleN hFN
    by_cases hex : ∃ d : D₀, ¬ H.Adj (N.src d) (N.tgt d)
    · rcases hex with ⟨d, hd⟩
      rcases hFN with ⟨d₀, hd₀⟩
      have hpos : 0 < C.length := by omega
      have hd1 : N.faceOf d ≠ N.faceOf d₀ := fun hf ↦ by
        obtain ⟨i, rfl⟩ := (hd₀.mem_orbit_iff hpos d).mp hf
        rw [hd₀.src_pow i, hd₀.tgt_pow hpos i] at hd
        exact hd (hC_sub i)
      have hd2 : N.faceOf (N.α d) ≠ N.faceOf d₀ := fun hf ↦ by
        obtain ⟨i, hi⟩ := (hd₀.mem_orbit_iff hpos (N.α d)).mp hf
        have hs : N.tgt d = C.get i := by rw [← N.src_α, hi, hd₀.src_pow i]
        have ht : N.src d = C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hpos⟩ := by
          rw [← N.tgt_α, hi, hd₀.tgt_pow hpos i]
        rw [hs, ht] at hd
        exact hd (hC_sub i).symm
      have hle_del : H ≤ (N.deleteEdge d).toSimpleGraph := by
        intro a b hab
        rcases hleN hab with ⟨hne, e, hs, ht⟩
        have h1 : e ≠ d := fun h ↦ hd (by rw [← h, hs, ht]; exact hab)
        have h2 : e ≠ N.α d := fun h ↦ hd (by
          rw [h, N.src_α] at hs; rw [h, N.tgt_α] at ht
          rw [hs, ht]; exact hab.symm)
        exact ⟨hne, ⟨e, h1, h2⟩, hs, ht⟩
      have hSN' : (N.deleteEdge d).IsSimple :=
        ⟨fun x ↦ hSN.1 x.1, fun x y h1 h2 ↦ Subtype.ext (hSN.2 x.1 y.1 h1 h2)⟩
      exact ih (N.deleteEdge d) (by have := N.numEdges_deleteEdge d; omega)
        (N.isPlanar_deleteEdge hN d) hSN' hle_del ⟨_, hd₀.deleteEdge hd1 hd2⟩
    · push Not at hex
      refine ⟨D₀, inferInstance, inferInstance, N, hN, hSN, le_antisymm ?_ hleN, hFN⟩
      intro a b ⟨_, d, hs, ht⟩; rw [← hs, ← ht]; exact hex d

/-- Orientation reversal (mirror image) of a combinatorial map: replaces `σ` with `σ⁻¹`. -/
def mirror (M : CombMap V D) : CombMap V D where
  α := M.α
  α_invol := M.α_invol
  α_ne := M.α_ne
  σ := M.σ⁻¹
  src := M.src
  src_σ := fun d ↦ by
    have h := M.src_σ (M.σ⁻¹ d)
    simpa using h.symm
  σ_trans := fun d₁ d₂ h ↦ by
    obtain ⟨n, hn⟩ := M.σ_trans d₂ d₁ h.symm
    have hsc : M.σ.SameCycle d₂ d₁ := ⟨n, by simpa using hn⟩
    have hsc' : M.σ⁻¹.SameCycle d₁ d₂ := by
      rcases hsc.symm with ⟨k, hk⟩
      exact ⟨-k, by simpa [zpow_neg] using hk⟩
    exact hsc'.exists_nat_pow_eq

@[simp]
lemma mirror_src (M : CombMap V D) (d : D) : M.mirror.src d = M.src d := rfl

@[simp]
lemma mirror_tgt (M : CombMap V D) (d : D) : M.mirror.tgt d = M.tgt d := rfl

lemma toSimpleGraph_mirror (M : CombMap V D) : M.mirror.toSimpleGraph = M.toSimpleGraph := rfl

lemma isSimple_mirror (M : CombMap V D) : M.mirror.IsSimple ↔ M.IsSimple := Iff.rfl

lemma mirror_φ_α (M : CombMap V D) (d : D) : M.mirror.φ (M.α d) = M.α (M.φ⁻¹ d) := by
  change M.σ⁻¹ (M.α (M.α d)) = M.α ((M.σ * M.α)⁻¹ d)
  rw [M.α_invol, mul_inv_rev, Equiv.Perm.mul_apply]
  have hαinv : M.α⁻¹ = M.α := M.α_symm
  rw [hαinv, M.α_invol]

lemma mirror_φ_pow_α (M : CombMap V D) (n : ℕ) (d : D) :
    (M.mirror.φ ^ n) (M.α d) = M.α ((M.φ⁻¹ ^ n) d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, M.mirror_φ_α, pow_succ', Equiv.Perm.mul_apply]

lemma isPlanar_mirror (M : CombMap V D) (hno : ∀ v : V, ∃ d : D, M.src d = v) :
    M.mirror.IsPlanar ↔ M.IsPlanar := by
  classical
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite _
  have _ : Finite M.mirror.Face := Quotient.finite _
  have _ : Fintype M.mirror.Face := Fintype.ofFinite _
  have hF : M.mirror.numFaces = M.numFaces := by
    rw [M.mirror.numFaces_eq_card_face (M.mirror.numIsolated_eq_zero_of_forall hno),
      M.numFaces_eq_card_face (M.numIsolated_eq_zero_of_forall hno)]
    have h1 : cmPermOrb M.mirror.φ = Fintype.card M.mirror.Face := by
      rw [permOrbitCount_eq_card]; exact Fintype.card_congr (Equiv.refl _)
    have h2 : cmPermOrb M.φ = Fintype.card M.Face := by
      rw [permOrbitCount_eq_card]; exact Fintype.card_congr (Equiv.refl _)
    rw [← h1, ← h2]
    have h3 : cmPermOrb M.mirror.φ = cmPermOrb M.φ⁻¹ :=
      cmPermOrb_congr M.α M.mirror.φ M.φ⁻¹ fun d ↦ by
        have := M.mirror_φ_α (M.α d)
        rw [M.α_invol] at this
        exact (congrArg M.α this).trans (by rw [M.α_invol])
    rw [h3, permOrbitCount_eq_card, permOrbitCount_eq_card]
    refine Fintype.card_congr (Quotient.congr (Equiv.refl D) fun x y ↦ ?_)
    change M.φ⁻¹.SameCycle x y ↔ M.φ.SameCycle x y
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩, fun ⟨k, hk⟩ ↦ ⟨-k, by simpa using hk⟩⟩
  have hE : M.mirror.numEdges = M.numEdges := by
    have := M.mirror.two_mul_numEdges; have := M.two_mul_numEdges; omega
  have hC : M.mirror.numComps = M.numComps := rfl
  rw [isPlanar_iff, isPlanar_iff, eulerChar_def, eulerChar_def, hE, hF, hC]

/-- Mirroring reverses a facial cycle: if `M` has face cycle `C` at `d₀` with `2 ≤ C.length`,
then `M.mirror` has face cycle `C.reverse` at `M.α ((M.φ ^ (C.length - 2)) d₀)`. -/
lemma IsFaceCycleAt.mirror {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) (h2 : 2 ≤ C.length) :
    M.mirror.IsFaceCycleAt C.reverse (M.α ((M.φ ^ (C.length - 2)) d₀)) := by
  have hpos : 0 < C.length := by omega
  have hinv : ∀ j : ℕ, j ≤ C.length → (M.φ⁻¹ ^ j) d₀ = (M.φ ^ (C.length - j)) d₀ := fun j hj ↦ by
    have h1 : (M.φ ^ j) ((M.φ ^ (C.length - j)) d₀) = d₀ := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hj, h.1]
    have h2' : (M.φ⁻¹ ^ j * M.φ ^ j) ((M.φ ^ (C.length - j)) d₀) = (M.φ ^ (C.length - j)) d₀ := by
      rw [inv_pow, inv_mul_cancel, Equiv.Perm.one_apply]
    rw [Equiv.Perm.mul_apply, h1] at h2'
    exact h2'
  have hstart : (M.φ ^ (C.length - 2)) d₀ = (M.φ⁻¹ ^ 2) d₀ := (hinv 2 h2).symm
  have hpow : ∀ n : ℕ, n < C.length →
      (M.mirror.φ ^ n) (M.α ((M.φ ^ (C.length - 2)) d₀)) =
        M.α ((M.φ ^ ((C.length + C.length - 2 - n) % C.length)) d₀) := fun n hn ↦ by
    rw [M.mirror_φ_pow_α, hstart]
    congr 1
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    by_cases hle : n + 2 ≤ C.length
    · rw [hinv (n + 2) hle]
      congr 2
      have heq : C.length + C.length - 2 - n = (C.length - (n + 2)) + C.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hge : n + 2 = (n + 2 - C.length) + C.length := by omega
      rw [hge, pow_add, Equiv.Perm.mul_apply, hinv C.length le_rfl, Nat.sub_self, pow_zero,
        Equiv.Perm.one_apply, hinv (n + 2 - C.length) (by omega)]
      congr 2
      have hlt : C.length + C.length - 2 - n < C.length := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
  refine ⟨?_, ?_⟩
  · rw [List.length_reverse, M.mirror_φ_pow_α, hstart]
    congr 1
    rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply,
      hinv C.length le_rfl, Nat.sub_self, pow_zero, Equiv.Perm.one_apply]
  · intro i
    have hi : i.1 < C.length := by simpa using i.2
    rw [hpow i.1 hi, M.mirror_src, M.src_α,
      h.tgt_pow hpos ⟨(C.length + C.length - 2 - i.1) % C.length, Nat.mod_lt _ hpos⟩]
    rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_reverse]
    congr 1
    dsimp only
    have hmod : ((C.length + C.length - 2 - i.1) % C.length + 1) % C.length =
        C.length - 1 - i.1 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : C.length + C.length - 2 - i.1 + 1 = (C.length - 1 - i.1) + C.length := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact hmod

/-! ### Section 3: Base Cycle Map (`cycleMapFin`, `cycleMap`) -/

/-- Cyclic successor on `Fin k` (for `3 ≤ k`). -/
def finNext (k : ℕ) (hk : 3 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor on `Fin k` (for `3 ≤ k`). -/
def finPrev (k : ℕ) (hk : 3 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩

lemma finNext_finPrev (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    finNext k hk (finPrev k hk i) = i := by
  ext; dsimp [finNext, finPrev]
  by_cases h0 : i.1 = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega),
      Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : i.1 + k - 1 = (i.1 - 1) + k := by omega
    have hlt1 : i.1 - 1 < k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1,
      Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2]

lemma finPrev_finNext (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    finPrev k hk (finNext k hk i) = i := by
  ext; dsimp [finNext, finPrev]
  by_cases h1 : i.1 + 1 = k
  · rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega)]; omega
  · have hlt : i.1 + 1 < k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : i.1 + 1 + k - 1 = i.1 + k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

lemma finNext_injective (k : ℕ) (hk : 3 ≤ k) : Function.Injective (finNext k hk) :=
  Function.LeftInverse.injective (finPrev_finNext k hk)

lemma finNext_ne (k : ℕ) (hk : 3 ≤ k) (i : Fin k) : finNext k hk i ≠ i := by
  intro h
  have hv : (i.1 + 1) % k = i.1 := congrArg Fin.val h
  by_cases h1 : i.1 + 1 = k
  · rw [h1, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

lemma finNext_finNext_ne (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    finNext k hk (finNext k hk i) ≠ i := by
  intro h
  have hv : ((i.1 + 1) % k + 1) % k = i.1 := congrArg Fin.val h
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at hv
  have h12 : i.1 + 1 + 1 = i.1 + 2 := rfl
  rw [h12] at hv
  by_cases hlt : i.1 + 2 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : (i.1 + 2) % k = i.1 + 2 - k := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hsub] at hv; omega

/-- Explicit simple planar combinatorial map of a cycle of length `k ≥ 3` on `Fin k`.
Dart `(i, false)` runs `i → i + 1` and dart `(i, true)` runs `i + 1 → i`. -/
def cycleMapFin (k : ℕ) (hk : 3 ≤ k) : CombMap (Fin k) (Fin k × Bool) where
  α :=
    { toFun := fun p ↦ (p.1, !p.2)
      invFun := fun p ↦ (p.1, !p.2)
      left_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl
      right_inv := fun ⟨_, b⟩ ↦ by cases b <;> rfl }
  α_invol := fun ⟨_, b⟩ ↦ by cases b <;> rfl
  α_ne := fun p h ↦ by
    rcases p with ⟨i, b⟩
    have hb : (!b) = b := congrArg Prod.snd h
    cases b <;> simp at hb
  σ :=
    { toFun := fun p ↦ if p.2 then (finNext k hk p.1, false) else (finPrev k hk p.1, true)
      invFun := fun p ↦ if p.2 then (finNext k hk p.1, false) else (finPrev k hk p.1, true)
      left_inv := fun ⟨i, b⟩ ↦ by
        cases b <;> simp [finNext_finPrev, finPrev_finNext]
      right_inv := fun ⟨i, b⟩ ↦ by
        cases b <;> simp [finNext_finPrev, finPrev_finNext] }
  src := fun p ↦ if p.2 then finNext k hk p.1 else p.1
  src_σ := fun ⟨i, b⟩ ↦ by
    cases b <;> simp [finNext_finPrev]
  σ_trans := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦ by
    cases b₁ <;> cases b₂
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨0, by simp [h]⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      refine ⟨1, ?_⟩
      simp only [pow_one, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      rw [h, finPrev_finNext]
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨1, by simpa using h⟩
    · simp only [↓reduceIte] at h
      exact ⟨0, by simp [finNext_injective k hk h]⟩

lemma cycleMapFin_φ_false (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    (cycleMapFin k hk).φ (i, false) = (finNext k hk i, false) := rfl

lemma cycleMapFin_φ_true (k : ℕ) (hk : 3 ≤ k) (i : Fin k) :
    (cycleMapFin k hk).φ (i, true) = (finPrev k hk i, true) := rfl

lemma cycleMapFin_φ_pow_false (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (i : Fin k) :
    ((cycleMapFin k hk).φ ^ n) (i, false) = (⟨(i.1 + n) % k, Nat.mod_lt _ (by omega)⟩, false) := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cycleMapFin_φ_false]
    ext
    · dsimp [finNext]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    · rfl

lemma isFaceCycleAt_cycleMapFin (k : ℕ) (hk : 3 ≤ k) :
    (cycleMapFin k hk).IsFaceCycleAt (List.finRange k) (⟨0, by omega⟩, false) := by
  refine ⟨?_, ?_⟩
  · rw [List.length_finRange, cycleMapFin_φ_pow_false]
    ext <;> simp
  · intro i
    rw [cycleMapFin_φ_pow_false]
    have hi : i.1 < k := by simpa using i.2
    change ⟨(0 + i.1) % k, _⟩ = (List.finRange k).get i
    ext; simp [Nat.mod_eq_of_lt hi]

lemma isSimple_cycleMapFin (k : ℕ) (hk : 3 ≤ k) : (cycleMapFin k hk).IsSimple := by
  refine ⟨fun ⟨i, b⟩ h ↦ ?_, fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ hs ht ↦ ?_⟩
  · cases b
    · exact finNext_ne k hk i h.symm
    · exact finNext_ne k hk i h
  · rw [← (cycleMapFin k hk).src_α, ← (cycleMapFin k hk).src_α] at ht
    cases b₁ <;> cases b₂ <;>
      simp only [cycleMapFin, Equiv.coe_fn_mk, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] at hs ht
    · exact Prod.ext hs rfl
    · exact absurd (by rw [← hs, ht]) (finNext_finNext_ne k hk i₂)
    · exact absurd (by rw [hs, ← ht]) (finNext_finNext_ne k hk i₁)
    · exact Prod.ext (finNext_injective k hk hs) rfl

lemma toSimpleGraph_cycleMapFin_adj (k : ℕ) (hk : 3 ≤ k) (a b : Fin k) :
    (cycleMapFin k hk).toSimpleGraph.Adj a b ↔
      finNext k hk a = b ∨ finNext k hk b = a := by
  simp only [toSimpleGraph_adj]
  constructor
  · rintro ⟨_, ⟨i, c⟩, hs, ht⟩
    rw [← (cycleMapFin k hk).src_α] at ht
    cases c <;> simp only [cycleMapFin, Equiv.coe_fn_mk, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte] at hs ht
    · left; rw [← hs, ht]
    · right; rw [← ht, hs]
  · rintro (h | h)
    · exact ⟨fun heq ↦ finNext_ne k hk a (h.trans heq.symm), (a, false), rfl, h⟩
    · exact ⟨fun heq ↦ finNext_ne k hk b (h.trans heq), (b, true), h, rfl⟩

lemma isPlanar_cycleMapFin (k : ℕ) (hk : 3 ≤ k) : (cycleMapFin k hk).IsPlanar := by
  classical
  let M := cycleMapFin k hk
  have hno : ∀ v : Fin k, ∃ d : Fin k × Bool, M.src d = v := fun v ↦ ⟨(v, false), rfl⟩
  have hE : M.numEdges = k := by
    have h2 := M.two_mul_numEdges
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
    omega
  have hconn : M.toSimpleGraph.Connected := by
    have _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ n : ℕ, (hn : n < k) → M.toSimpleGraph.Reachable ⟨0, by omega⟩ ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => intro _; exact Reachable.refl _
      | succ n ih =>
        intro hn
        refine (ih (by omega)).trans ?_
        have hadj : M.toSimpleGraph.Adj ⟨n, by omega⟩ ⟨n + 1, hn⟩ :=
          (toSimpleGraph_cycleMapFin_adj k hk _ _).mpr
            (Or.inl (Fin.ext (Nat.mod_eq_of_lt hn)))
        exact hadj.reachable
    exact (h0 a.1 a.2).symm.trans (h0 b.1 b.2)
  have hC : M.numComps = 1 := M.numComps_eq_one_of_connected hconn
  have _ : Finite M.Face := Quotient.finite _
  have _ : Fintype M.Face := Fintype.ofFinite _
  have hF2 : Fintype.card M.Face = 2 := by
    let f : Bool → M.Face := fun b ↦ M.faceOf (⟨0, by omega⟩, b)
    have hf : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro b₁ b₂ hEq
        have hsc : M.φ.SameCycle (⟨0, by omega⟩, b₁) (⟨0, by omega⟩, b₂) := Quotient.exact hEq
        have hpres : ∀ (n : ℕ) (p : Fin k × Bool), ((M.φ ^ n) p).2 = p.2 := fun n p ↦ by
          have h1 : ∀ q : Fin k × Bool, (M.φ q).2 = q.2 := fun ⟨_, c⟩ ↦ by cases c <;> rfl
          induction n with
          | zero => rfl
          | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
        obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
        have := congrArg Prod.snd hn
        rwa [hpres] at this
      · intro c
        obtain ⟨⟨i, b⟩, rfl⟩ := Quotient.exists_rep c
        refine ⟨b, Quotient.sound ?_⟩
        cases b
        · refine ⟨(i.1 : ℤ), ?_⟩
          change (M.φ ^ i.1) (⟨0, by omega⟩, false) = (i, false)
          rw [cycleMapFin_φ_pow_false]
          ext <;> simp [Nat.mod_eq_of_lt i.2]
        · refine ⟨-(i.1 : ℤ), ?_⟩
          have hrev : ∀ n : ℕ, (M.φ ^ n) (i, true) =
              (⟨(i.1 + n * (k - 1)) % k, Nat.mod_lt _ (by omega)⟩, true) := fun n ↦ by
            induction n with
            | zero => simp [Nat.mod_eq_of_lt i.2]
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih, cycleMapFin_φ_true]
              ext
              · dsimp [finPrev]
                have heq : (i.1 + n * (k - 1)) % k + k - 1 = (i.1 + n * (k - 1)) % k + (k - 1) := by
                  omega
                rw [heq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, ← Nat.succ_mul]
              · rfl
          have hback : (M.φ ^ i.1) (i, true) = (⟨0, by omega⟩, true) := by
            rw [hrev i.1]
            ext
            · dsimp
              have : i.1 + i.1 * (k - 1) = i.1 * k := by
                calc i.1 + i.1 * (k - 1) = i.1 * (1 + (k - 1)) := by ring
                  _ = i.1 * k := by rw [Nat.add_sub_of_le (by omega)]
              rw [this, Nat.mul_mod_left]
            · rfl
          have : (M.φ ^ (-(i.1 : ℤ))) (⟨0, by omega⟩, true) = (i, true) := by
            rw [← hback, zpow_neg, zpow_natCast, ← Equiv.Perm.mul_apply, inv_mul_cancel,
              Equiv.Perm.one_apply]
          exact this
    rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_bool]
  have hF : M.numFaces = 2 :=
    (M.numFaces_eq_card_face (M.numIsolated_eq_zero_of_forall hno)).trans hF2
  rw [isPlanar_iff, eulerChar_def, hE, hF, hC, Fintype.card_fin]
  omega

/-- Explicit simple planar combinatorial map of a simple cycle `C` covering all vertices of `V`. -/
noncomputable def cycleMap (C : List V) (h3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hall : ∀ v : V, v ∈ C) : CombMap V (Fin C.length × Bool) :=
  let e : Fin C.length ≃ V :=
    Equiv.ofBijective C.get
      ⟨List.nodup_iff_injective_get.mp hnd, fun v ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall v)
        exact ⟨⟨i, hi⟩, rfl⟩⟩
  (cycleMapFin C.length h3).reindexVert e

lemma isPlanar_cycleMap (C : List V) (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hall : ∀ v : V, v ∈ C) :
    (cycleMap C h3 hnd hall).IsPlanar :=
  ((cycleMapFin C.length h3).isPlanar_reindexVert _).mpr (isPlanar_cycleMapFin C.length h3)

lemma isSimple_cycleMap (C : List V) (h3 : 3 ≤ C.length) (hnd : C.Nodup) (hall : ∀ v : V, v ∈ C) :
    (cycleMap C h3 hnd hall).IsSimple :=
  (isSimple_reindexVert (cycleMapFin C.length h3) _).mpr (isSimple_cycleMapFin C.length h3)

lemma hasFaceCycle_cycleMap (C : List V) (h3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hall : ∀ v : V, v ∈ C) : (cycleMap C h3 hnd hall).HasFaceCycle C := by
  let e : Fin C.length ≃ V :=
    Equiv.ofBijective C.get
      ⟨List.nodup_iff_injective_get.mp hnd, fun v ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall v)
        exact ⟨⟨i, hi⟩, rfl⟩⟩
  have h := (isFaceCycleAt_cycleMapFin C.length h3).reindexVert e
  have hmap : (List.finRange C.length).map e = C := List.map_get_finRange C
  rw [hmap] at h
  exact ⟨(⟨0, by omega⟩, false), h⟩

lemma toSimpleGraph_cycleMap_adj (C : List V) (h3 : 3 ≤ C.length) (hnd : C.Nodup)
    (hall : ∀ v : V, v ∈ C) (a b : V) :
    (cycleMap C h3 hnd hall).toSimpleGraph.Adj a b ↔
      ∃ i : Fin C.length,
        (a = C.get i ∧ b = C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩) ∨
        (b = C.get i ∧ a = C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (by omega)⟩) := by
  let e : Fin C.length ≃ V :=
    Equiv.ofBijective C.get
      ⟨List.nodup_iff_injective_get.mp hnd, fun v ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hall v)
        exact ⟨⟨i, hi⟩, rfl⟩⟩
  have h1 : (cycleMap C h3 hnd hall).toSimpleGraph.Adj a b ↔
      (cycleMapFin C.length h3).toSimpleGraph.Adj (e.symm a) (e.symm b) := by
    have h2 := ((cycleMapFin C.length h3).toSimpleGraphReindexIso e).map_rel_iff
      (a := e.symm a) (b := e.symm b)
    change ((cycleMapFin C.length h3).reindexVert e).toSimpleGraph.Adj (e (e.symm a))
      (e (e.symm b)) ↔ _ at h2
    rw [e.apply_symm_apply, e.apply_symm_apply] at h2
    exact h2
  rw [h1, toSimpleGraph_cycleMapFin_adj]
  constructor
  · rintro (h | h)
    · refine ⟨e.symm a, Or.inl ⟨(e.apply_symm_apply a).symm, ?_⟩⟩
      change b = e (finNext C.length h3 (e.symm a))
      rw [h, e.apply_symm_apply]
    · refine ⟨e.symm b, Or.inr ⟨(e.apply_symm_apply b).symm, ?_⟩⟩
      change a = e (finNext C.length h3 (e.symm b))
      rw [h, e.apply_symm_apply]
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left; change finNext C.length h3 (e.symm (e i)) = e.symm (e (finNext C.length h3 i))
      simp
    · right; change finNext C.length h3 (e.symm (e i)) = e.symm (e (finNext C.length h3 i))
      simp

/-! ### Section 4: Leaf Attachment (`addLeaf`) -/

/-- Sum-type dart lifting of a permutation `p : Equiv.Perm D` acting as `id` on `Bool`. -/
def liftPerm {D' : Type*} (p : Equiv.Perm D') : Equiv.Perm (D' ⊕ Bool) :=
  Equiv.Perm.sumCongr p (Equiv.refl Bool)

@[simp] lemma liftPerm_inl {D' : Type*} (p : Equiv.Perm D') (d : D') :
    liftPerm p (Sum.inl d) = Sum.inl (p d) := rfl

@[simp] lemma liftPerm_inr {D' : Type*} (p : Equiv.Perm D') (b : Bool) :
    liftPerm p (Sum.inr b) = Sum.inr b := rfl

/-- Attach a new degree-1 vertex `none : Option V` to `M.src d_after`, splicing the new dart
`Sum.inr false` immediately after `Sum.inl d_after` in the rotation `σ` at `some (M.src d_after)`.
The new dart `Sum.inr true` has `src = none` and is fixed by `σ`. -/
def addLeaf (M : CombMap V D) (d_after : D) : CombMap (Option V) (D ⊕ Bool) where
  α := Equiv.Perm.sumCongr M.α (Equiv.swap false true)
  α_invol := fun x ↦ by
    cases x with
    | inl d => simp [M.α_invol]
    | inr b => cases b <;> rfl
  α_ne := fun x h ↦ by
    cases x with
    | inl d => exact M.α_ne d (Sum.inl.inj h)
    | inr b => cases b <;> simp at h
  σ := Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ
  src := fun x ↦ match x with
    | Sum.inl d => some (M.src d)
    | Sum.inr false => some (M.src d_after)
    | Sum.inr true => none
  src_σ := fun x ↦ by
    cases x with
    | inl d =>
      simp only [Equiv.Perm.mul_apply, liftPerm_inl]
      by_cases hd : d = d_after
      · subst hd; simp [Equiv.swap_apply_left]
      · have hne : M.σ d ≠ M.σ d_after := M.σ.injective.ne hd
        rw [Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp)]
        simp [M.src_σ]
    | inr b =>
      cases b <;> simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, M.src_σ]
  σ_trans := fun x y hxy ↦ by
    let τ : Equiv.Perm (D ⊕ Bool) :=
      Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ
    have hstep_inl : ∀ d : D, d ≠ d_after → τ (Sum.inl d) = Sum.inl (M.σ d) := fun d hd ↦ by
      simp only [τ, Equiv.Perm.mul_apply, liftPerm_inl]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [M.σ.injective.ne hd]) (by simp)
    have hstep_da : τ (Sum.inl d_after) = Sum.inr false := by
      simp [τ, Equiv.swap_apply_left]
    have hstep_f : τ (Sum.inr false) = Sum.inl (M.σ d_after) := by
      simp [τ, Equiv.swap_apply_right]
    have hreach_σ : ∀ d : D, τ.SameCycle (Sum.inl d) (Sum.inl (M.σ d)) := fun d ↦ by
      by_cases hd : d = d_after
      · subst hd
        exact ⟨2, by simp [pow_two, hstep_da, hstep_f]⟩
      · exact ⟨1, by simp [hstep_inl d hd]⟩
    have hreach_pow : ∀ (n : ℕ) (d : D), τ.SameCycle (Sum.inl d) (Sum.inl ((M.σ ^ n) d)) := by
      intro n d
      induction n with
      | zero => exact Equiv.Perm.SameCycle.rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ih.trans (hreach_σ _)
    have hsc : τ.SameCycle x y := by
      cases x with
      | inl d₁ =>
        cases y with
        | inl d₂ =>
          obtain ⟨n, rfl⟩ := M.σ_trans d₁ d₂ (Option.some.inj hxy)
          exact hreach_pow n d₁
        | inr b₂ =>
          cases b₂
          · obtain ⟨n, rfl⟩ := M.σ_trans d₁ d_after (Option.some.inj hxy)
            exact (hreach_pow n d₁).trans ⟨1, by simpa using hstep_da⟩
          · simp at hxy
      | inr b₁ =>
        cases b₁
        · cases y with
          | inl d₂ =>
            obtain ⟨n, rfl⟩ := M.σ_trans d_after d₂ (Option.some.inj hxy)
            have h1 : τ.SameCycle (Sum.inl d_after) (Sum.inr false) := ⟨1, by simpa using hstep_da⟩
            exact h1.symm.trans (hreach_pow n d_after)
          | inr b₂ =>
            cases b₂
            · exact Equiv.Perm.SameCycle.rfl
            · simp at hxy
        · cases y with
          | inl _ => simp at hxy
          | inr b₂ =>
            cases b₂
            · simp at hxy
            · exact Equiv.Perm.SameCycle.rfl
    exact hsc.exists_nat_pow_eq

lemma addLeaf_φ_inl_of_ne (M : CombMap V D) (d_after d : D) (hd : d ≠ M.α d_after) :
    (M.addLeaf d_after).φ (Sum.inl d) = Sum.inl (M.φ d) := by
  rw [(M.addLeaf d_after).φ_apply, M.φ_apply]
  change (Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ) (Sum.inl (M.α d)) = _
  simp only [Equiv.Perm.mul_apply, liftPerm_inl]
  have hne : M.σ (M.α d) ≠ M.σ d_after := M.σ.injective.ne fun h ↦ hd (by rw [← h, M.α_invol])
  exact Equiv.swap_apply_of_ne_of_ne (by simp [hne]) (by simp)

lemma addLeaf_φ_α_after (M : CombMap V D) (d_after : D) :
    (M.addLeaf d_after).φ (Sum.inl (M.α d_after)) = Sum.inr false := by
  rw [(M.addLeaf d_after).φ_apply]
  change (Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ)
    (Sum.inl (M.α (M.α d_after))) = Sum.inr false
  simp [M.α_invol, Equiv.swap_apply_left]

lemma addLeaf_φ_false (M : CombMap V D) (d_after : D) :
    (M.addLeaf d_after).φ (Sum.inr false) = Sum.inr true := by
  rw [(M.addLeaf d_after).φ_apply]
  change (Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ) (Sum.inr true) =
    Sum.inr true
  simp [Equiv.swap_apply_of_ne_of_ne]

lemma addLeaf_φ_true (M : CombMap V D) (d_after : D) :
    (M.addLeaf d_after).φ (Sum.inr true) = Sum.inl (M.σ d_after) := by
  rw [(M.addLeaf d_after).φ_apply]
  change (Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ) (Sum.inr false) =
    Sum.inl (M.σ d_after)
  simp [Equiv.swap_apply_right]

lemma isPlanar_addLeaf (M : CombMap V D) (d_after : D)
    (hno : ∀ v : V, ∃ d : D, M.src d = v) (hP : M.IsPlanar) :
    (M.addLeaf d_after).IsPlanar := by
  let M' := M.addLeaf d_after
  have hαf : M'.α (Sum.inr false) = Sum.inr true := rfl
  have htgt_f : M'.tgt (Sum.inr false) = none := by rw [← M'.src_α, hαf]; rfl
  have hne : M'.src (Sum.inr false) ≠ M'.tgt (Sum.inr false) := by
    rw [htgt_f]; change some (M.src d_after) ≠ none; simp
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
  have hτ : ∀ d : D,
      (M'.σ * Equiv.swap (Sum.inr false) (M'.α (Sum.inr false))) (Sum.inl d) =
        if d = d_after then Sum.inr false else Sum.inl (M.σ d) := fun d ↦ by
    rw [hαf, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    change (Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ) (Sum.inl d) = _
    simp only [Equiv.Perm.mul_apply, liftPerm_inl]
    by_cases hd : d = d_after
    · subst hd; simp [Equiv.swap_apply_left]
    · simp only [hd, ↓reduceIte]
      exact Equiv.swap_apply_of_ne_of_ne (by simp [M.σ.injective.ne hd]) (by simp)
  have hτ_f : (M'.σ * Equiv.swap (Sum.inr false) (M'.α (Sum.inr false))) (Sum.inr false) =
      Sum.inr true := by
    rw [hαf, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    change (Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ) (Sum.inr true) = _
    simp [Equiv.swap_apply_of_ne_of_ne]
  have hτ_t : (M'.σ * Equiv.swap (Sum.inr false) (M'.α (Sum.inr false))) (Sum.inr true) =
      Sum.inl (M.σ d_after) := by
    rw [hαf, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    change (Equiv.swap (Sum.inl (M.σ d_after)) (Sum.inr false) * liftPerm M.σ) (Sum.inr false) = _
    simp [Equiv.swap_apply_right]
  let iso : CombMapIso M (M'.contractEdge (Sum.inr false) hne) :=
    { vertEquiv := eV
      dartEquiv := eD
      map_α := fun _ ↦ rfl
      map_σ := fun d ↦ by
        apply Subtype.ext
        change Sum.inl (M.σ d) =
          skipTwo (M'.σ * Equiv.swap (Sum.inr false) (M'.α (Sum.inr false)))
            (Sum.inr false) (M'.α (Sum.inr false)) (Sum.inl d)
        rw [skipTwo_apply_of_ne _ (M'.α_ne _).symm (by simp) (by rw [hαf]; simp), hτ d]
        by_cases hd : d = d_after
        · subst hd
          simp only [↓reduceIte, hτ_f]
          have heq : (if Sum.inr true = M'.α (Sum.inr false) then
              (M'.σ * Equiv.swap (Sum.inr false) (M'.α (Sum.inr false))) (M'.α (Sum.inr false))
            else Sum.inr true) = Sum.inl (M.σ d) := by
            simp only [hαf, ↓reduceIte]; exact hτ_t
          rw [heq]
        · have hne1 : (Sum.inl (M.σ d) : D ⊕ Bool) ≠ Sum.inr false := by simp
          have hne2 : (Sum.inl (M.σ d) : D ⊕ Bool) ≠ M'.α (Sum.inr false) := by rw [hαf]; simp
          simp only [hd, hne1, hne2, ↓reduceIte]
      map_src := fun d ↦ by
        apply Subtype.ext
        change some (M.src d) = (M'.contractVert (Sum.inr false) hne (some (M.src d))).1
        rw [M'.contractVert_of_ne (Sum.inr false) hne (by rw [htgt_f]; simp)] }
  exact isPlanar_of_contractEdge_iso (Sum.inr false) hne hno iso hP

lemma isSimple_addLeaf (M : CombMap V D) (hS : M.IsSimple) (d_after : D) :
    (M.addLeaf d_after).IsSimple := by
  refine ⟨fun x h ↦ ?_, fun x y hs ht ↦ ?_⟩
  · cases x with
    | inl d => exact hS.1 d (Option.some.inj h)
    | inr b => cases b <;> rw [← (M.addLeaf d_after).src_α] at h <;> simp [addLeaf] at h
  · cases x with
    | inl d₁ =>
      cases y with
      | inl d₂ => exact congrArg Sum.inl (hS.2 d₁ d₂ (Option.some.inj hs) (Option.some.inj ht))
      | inr b₂ =>
        rw [← (M.addLeaf d_after).src_α, ← (M.addLeaf d_after).src_α] at ht
        cases b₂ <;> simp [addLeaf] at hs ht
    | inr b₁ =>
      cases y with
      | inl d₂ =>
        rw [← (M.addLeaf d_after).src_α, ← (M.addLeaf d_after).src_α] at ht
        cases b₁ <;> simp [addLeaf] at hs ht
      | inr b₂ =>
        cases b₁ <;> cases b₂ <;> simp [addLeaf] at hs ⊢

lemma toSimpleGraph_addLeaf_adj (M : CombMap V D) (d_after : D) (x y : Option V) :
    (M.addLeaf d_after).toSimpleGraph.Adj x y ↔
      match x, y with
      | some a, some b => M.toSimpleGraph.Adj a b
      | some a, none => a = M.src d_after
      | none, some b => b = M.src d_after
      | none, none => False := by
  simp only [toSimpleGraph_adj]
  cases x with
  | none =>
    cases y with
    | none => simp
    | some b =>
      constructor
      · rintro ⟨_, (d | (false | true)), hs, ht⟩
        · simp [addLeaf] at hs
        · simp [addLeaf] at hs
        · rw [← (M.addLeaf d_after).src_α] at ht; exact (Option.some.inj ht).symm
      · rintro rfl; exact ⟨by simp, Sum.inr true, rfl, rfl⟩
  | some a =>
    cases y with
    | none =>
      constructor
      · rintro ⟨_, (d | (false | true)), hs, ht⟩
        · rw [← (M.addLeaf d_after).src_α] at ht; simp [addLeaf] at ht
        · exact (Option.some.inj hs).symm
        · simp [addLeaf] at hs
      · rintro rfl; exact ⟨by simp, Sum.inr false, rfl, rfl⟩
    | some b =>
      constructor
      · rintro ⟨hne, (d | (false | true)), hs, ht⟩
        · rw [← (M.addLeaf d_after).src_α] at ht
          exact ⟨fun h ↦ hne (congrArg some h), d, Option.some.inj hs,
            by rw [← M.src_α]; exact Option.some.inj ht⟩
        · rw [← (M.addLeaf d_after).src_α] at ht; simp [addLeaf] at ht
        · simp [addLeaf] at hs
      · rintro ⟨hne, d, rfl, rfl⟩
        exact ⟨by simpa using hne, Sum.inl d, rfl, rfl⟩

lemma IsFaceCycleAt.addLeaf {M : CombMap V D} {C : List V} {d₀ : D}
    (h : M.IsFaceCycleAt C d₀) {d_after : D}
    (hne : M.faceOf (M.α d_after) ≠ M.faceOf d₀) :
    (M.addLeaf d_after).IsFaceCycleAt (C.map some) (Sum.inl d₀) := by
  have hpow : ∀ n : ℕ, ((M.addLeaf d_after).φ ^ n) (Sum.inl d₀) =
      Sum.inl ((M.φ ^ n) d₀) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      apply M.addLeaf_φ_inl_of_ne
      intro heq
      exact hne (by rw [← heq, M.faceOf_φ_pow])
  refine ⟨?_, ?_⟩
  · rw [List.length_map, hpow, h.1]
  · intro i
    rw [hpow, List.get_eq_getElem, List.getElem_map]
    exact congrArg some (h.2 ⟨i.1, by simpa using i.2⟩)

end CombMap

end SimpleGraph
