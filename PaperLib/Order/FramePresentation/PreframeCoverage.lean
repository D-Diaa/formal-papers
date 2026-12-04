module

public import PaperLib.Order.FramePresentation.Basic
public import PaperLib.Order.FramePresentation.Preframe

/-!
# Preframe Presentations and Johnstone's Preframe Coverage Theorem

Develops formal preframe relations (`Order.PreframeRel`) over a generator type `G : Type u`,
satisfaction in meet-semilattices with top (`Order.PreframeRel.Holds`,
`Order.PreframeRel.AllHold`), translation into formal frame relations
(`Order.PreframeRel.toFrameRel`, `Order.PreframeRel.toFrameRels`), universal presented preframes
in `Type u` constructed as generated sub-preframes (`Order.PresentedPreframe`) via Johnstone's
embedding of any preframe into its frame of Scott-closed lower sets, **Johnstone's Preframe
Coverage Theorem** (`Order.prefrmCoverageOrderIso`, `Order.prefrmCoverageOrderIsoOfStable`)
identifying the frame presented by a join-semilattice with bottom modulo join-stable preframe
relations with the presented preframe, and a hypothesis-sharpness counterexample on
`Bool × Bool`.

## Main declarations

- `Order.PreframeRel`, `Order.PreframeRel.Holds`, `Order.PreframeRel.AllHold`,
  `Order.PreframeRel.toFrameRel`, `Order.PreframeRel.toFrameRels`,
  `Order.PreframeRel.countable_toFrameRels`: formal preframe relations and translation to frame
  relations.
- `Order.PreframeRel.IsSmythDirected`, `Order.PreframeRel.IsDirected`, `Order.IsPreframeTypeRel`,
  `Order.IsPreframeCongruenceStable`: Smyth directedness and join-stability over a
  join-semilattice `G`.
- `Order.ScottClosedLowerSet`, `Order.ScottClosedLowerSet.instFrame`,
  `Order.ScottClosedLowerSet.principalHom`: frame of Scott-closed lower sets and principal-ideal
  embedding.
- `Order.PresentedPreframe`, `Order.PresentedPreframe.gen`, `Order.PresentedPreframe.allHold_gen`,
  `Order.PresentedPreframe.lift`, `Order.PresentedPreframe.hom_ext`,
  `Order.PresentedPreframe.liftEquiv`: universal presented preframe in `Type u`.
- `Order.PresentedPreframe.frameOfStable`, `Order.prefrmCoverageOrderIsoOfStable`,
  `Order.prefrmCoverageOrderIso`: frame structure under join-stability and Johnstone's Preframe
  Coverage Theorem.
- `Order.nonJoinStablePreframeRels`, `Order.not_isPreframeTypeRel_nonJoinStablePreframeRels`,
  `Order.not_isPreframeCongruenceStable_nonJoinStablePreframeRels`,
  `Order.isEmpty_presentedFrame_orderIso_presentedPreframe_nonJoinStablePreframeRels`:
  hypothesis-sharpness counterexample on `Bool × Bool`.
-/

@[expose] public section

universe u

namespace Order

/-! ### Formal preframe relations and translation to frame relations -/

/-- A formal preframe relation `(𝒜, ℬ)` over `G : Type u`, representing
`⨆↑ A ∈ 𝒜, ⨅ a ∈ A, f a ≤ ⨆↑ B ∈ ℬ, ⨅ b ∈ B, f b`. -/
abbrev PreframeRel (G : Type u) : Type u := Set (Finset G) × Set (Finset G)

namespace PreframeRel
variable {G : Type u}

section SemilatticeInf
variable {P Q : Type*} [SemilatticeInf P] [OrderTop P] [SemilatticeInf Q] [OrderTop Q]

/-- Satisfaction of a single `PreframeRel G` in a meet-semilattice with top `P` under `f : G → P`:
every upper bound of `{t.inf f | t ∈ r.2}` bounds `{s.inf f | s ∈ r.1}`. -/
def Holds (f : G → P) (r : PreframeRel G) : Prop :=
  ∀ p : P, (∀ t ∈ r.2, t.inf f ≤ p) → ∀ s ∈ r.1, s.inf f ≤ p

lemma holds_def (f : G → P) (r : PreframeRel G) :
    Holds f r = (∀ p : P, (∀ t ∈ r.2, t.inf f ≤ p) → ∀ s ∈ r.1, s.inf f ≤ p) := rfl
lemma holds_iff {f : G → P} {r : PreframeRel G} :
    Holds f r ↔ ∀ p : P, (∀ t ∈ r.2, t.inf f ≤ p) → ∀ s ∈ r.1, s.inf f ≤ p := Iff.rfl

/-- In a complete lattice `L`, `PreframeRel.Holds f r` is equivalent to the supremum inequality
`(⨆ s ∈ r.1, s.inf f) ≤ (⨆ t ∈ r.2, t.inf f)`. -/
theorem holds_iff_iSup_le {L : Type*} [CompleteLattice L] {f : G → L} {r : PreframeRel G} :
    Holds f r ↔ (⨆ s ∈ r.1, s.inf f) ≤ (⨆ t ∈ r.2, t.inf f) where
  mp h := iSup₂_le fun s hs ↦ h _ (fun _ ht ↦ le_biSup (fun u : Finset G ↦ u.inf f) ht) s hs
  mpr h _ hp _ hs :=
    (le_biSup (fun u : Finset G ↦ u.inf f) hs).trans (h.trans (iSup₂_le fun _ ht ↦ hp _ ht))

/-- In a directed-complete meet-semilattice with top `P`, when both sides induce nonempty
upward-directed families of finite infima, `Holds f r` is equivalent to
`directedSup ≤ directedSup`. -/
theorem holds_iff_directedSup_le [IsDirectedComplete P] {f : G → P} {r : PreframeRel G}
    (hne₁ : ((fun s : Finset G ↦ s.inf f) '' r.1).Nonempty)
    (hdir₁ : DirectedOn (· ≤ ·) ((fun s : Finset G ↦ s.inf f) '' r.1))
    (hne₂ : ((fun t : Finset G ↦ t.inf f) '' r.2).Nonempty)
    (hdir₂ : DirectedOn (· ≤ ·) ((fun t : Finset G ↦ t.inf f) '' r.2)) :
    Holds f r ↔ directedSup _ hne₁ hdir₁ ≤ directedSup _ hne₂ hdir₂ where
  mp h := (isLUB_directedSup hne₁ hdir₁).2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h _ (fun t ht ↦ (isLUB_directedSup hne₂ hdir₂).1 ⟨t, ht, rfl⟩) s hs
  mpr h _ hp s hs :=
    ((isLUB_directedSup hne₁ hdir₁).1 ⟨s, hs, rfl⟩).trans <|
      h.trans <| (isLUB_directedSup hne₂ hdir₂).2 <| by rintro _ ⟨t, ht, rfl⟩; exact hp t ht

/-- A `PreframeHom` preserves `PreframeRel.Holds` whenever the right-hand side induces a nonempty
upward-directed family of finite infima in `P`. -/
theorem Holds.comp_of_directed [IsDirectedComplete P] {f : G → P} {r : PreframeRel G}
    (hr : Holds f r) (hne₂ : ((fun t : Finset G ↦ t.inf f) '' r.2).Nonempty)
    (hdir₂ : DirectedOn (· ≤ ·) ((fun t : Finset G ↦ t.inf f) '' r.2))
    (h : PreframeHom P Q) : Holds (h ∘ f) r := by
  intro q hq s hs
  have hlubQ := h.scottContinuous hne₂ hdir₂ (isLUB_directedSup hne₂ hdir₂)
  have hub : h (directedSup _ hne₂ hdir₂) ≤ q := hlubQ.2 <| by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact (h.map_finset_inf t f).trans_le (hq t ht)
  exact (h.map_finset_inf s f).symm.trans_le <|
    (OrderHomClass.mono h
      (hr _ (fun t ht ↦ (isLUB_directedSup hne₂ hdir₂).1 ⟨t, ht, rfl⟩) s hs)).trans hub

/-- Frame homomorphisms preserve satisfaction of individual preframe relations unconditionally. -/
theorem Holds.comp_frameHom {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    {f : G → L} {r : PreframeRel G} (hr : Holds f r) (h : FrameHom L M) : Holds (h ∘ f) r := by
  rw [holds_iff_iSup_le] at hr ⊢
  calc ⨆ s ∈ r.1, s.inf (h ∘ f)
    _ = ⨆ s ∈ r.1, h (s.inf f) := by
      congr 1 with s; congr 1 with _; exact (h.toPreframeHom.map_finset_inf s f).symm
    _ = h (⨆ s ∈ r.1, s.inf f) := by simp only [map_iSup]
    _ ≤ h (⨆ t ∈ r.2, t.inf f) := OrderHomClass.mono h hr
    _ = ⨆ t ∈ r.2, t.inf (h ∘ f) := by
      simp only [map_iSup]; congr 1 with t; congr 1 with _
      exact h.toPreframeHom.map_finset_inf t f

/-- Satisfaction of all preframe relations in `R : Set (PreframeRel G)` under `f : G → P`. -/
def AllHold (f : G → P) (R : Set (PreframeRel G)) : Prop := ∀ r ∈ R, Holds f r

lemma allHold_def (f : G → P) (R : Set (PreframeRel G)) :
    AllHold f R = (∀ r ∈ R, Holds f r) := rfl
lemma allHold_iff {f : G → P} {R : Set (PreframeRel G)} :
    AllHold f R ↔ ∀ r ∈ R, Holds f r := Iff.rfl
lemma allHold_empty (f : G → P) : AllHold f (∅ : Set (PreframeRel G)) :=
  fun _ h ↦ False.elim (Set.notMem_empty _ h)
@[grind =] lemma allHold_singleton {f : G → P} {r : PreframeRel G} :
    AllHold f {r} ↔ Holds f r := Set.forall_mem_singleton
@[grind =] lemma allHold_insert {f : G → P} {r : PreframeRel G} {R : Set (PreframeRel G)} :
    AllHold f (insert r R) ↔ Holds f r ∧ AllHold f R := Set.forall_mem_insert
@[grind =] lemma allHold_union {f : G → P} {R₁ R₂ : Set (PreframeRel G)} :
    AllHold f (R₁ ∪ R₂) ↔ AllHold f R₁ ∧ AllHold f R₂ := Set.forall_mem_union

/-- `PreframeRel.AllHold` is antitone in `R`. -/
theorem AllHold.mono {f : G → P} {R₁ R₂ : Set (PreframeRel G)} (hR : R₁ ⊆ R₂)
    (h : AllHold f R₂) : AllHold f R₁ := fun r hr ↦ h r (hR hr)

/-- Frame homomorphisms preserve `PreframeRel.AllHold`. -/
theorem AllHold.comp_frameHom {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    {f : G → L} {R : Set (PreframeRel G)} (hf : AllHold f R) (h : FrameHom L M) :
    AllHold (h ∘ f) R := fun r hr ↦ (hf r hr).comp_frameHom h

end SemilatticeInf

/-- Translate `r : PreframeRel G` into a formal frame inequality in `FrameRel G`. -/
def toFrameRel (r : PreframeRel G) : FrameRel G :=
  .le (.iSup fun s : r.1 ↦ .finInf s.1 FrameExpr.gen)
      (.iSup fun t : r.2 ↦ .finInf t.1 FrameExpr.gen)

lemma toFrameRel_def (r : PreframeRel G) :
    toFrameRel r =
      .le (.iSup fun s : r.1 ↦ .finInf s.1 FrameExpr.gen)
          (.iSup fun t : r.2 ↦ .finInf t.1 FrameExpr.gen) := rfl
@[simp, grind =] lemma holds_toFrameRel_iff {L : Type*} [CompleteLattice L] {f : G → L}
    {r : PreframeRel G} : (toFrameRel r).Holds f ↔ Holds f r := by
  simp only [toFrameRel_def, FrameRel.holds_le, FrameExpr.eval_iSup, FrameExpr.eval_finInf,
    FrameExpr.eval_gen, iSup_subtype, holds_iff_iSup_le]

/-- Translate a set of preframe relations `R : Set (PreframeRel G)` into `Set (FrameRel G)`. -/
def toFrameRels (R : Set (PreframeRel G)) : Set (FrameRel G) := toFrameRel '' R
lemma toFrameRels_def (R : Set (PreframeRel G)) : toFrameRels R = toFrameRel '' R := rfl

/-- Countability of `PreframeRel.toFrameRels R` from countability of `R`. -/
theorem countable_toFrameRels {R : Set (PreframeRel G)} (hR : R.Countable) :
    (toFrameRels R).Countable := hR.image toFrameRel

end PreframeRel

/-- `PreframeRel.toFrameRels R` holds in a complete lattice iff `PreframeRel.AllHold f R`. -/
@[simp, grind =] theorem PreframeRel.allHold_toFrameRels_iff {G : Type u} {L : Type*}
    [CompleteLattice L] {f : G → L} {R : Set (PreframeRel G)} :
    FrameRel.AllHold f (PreframeRel.toFrameRels R) ↔ PreframeRel.AllHold f R := by
  rw [FrameRel.allHold_iff, PreframeRel.toFrameRels_def, Set.forall_mem_image,
    PreframeRel.allHold_iff]
  exact forall₂_congr fun _ _ ↦ PreframeRel.holds_toFrameRel_iff

/-! ### Smyth directedness of finite-meet families -/

namespace PreframeRel
section Preorder
variable {G : Type u} [Preorder G]

/-- A family `𝒜 : Set (Finset G)` is *Smyth-directed* if it is nonempty and for any `s₁, s₂ ∈ 𝒜`
there exists `s₃ ∈ 𝒜` every element of which lies above some element of `s₁` and some element of
`s₂` (so `s₁.inf f ≤ s₃.inf f` and `s₂.inf f ≤ s₃.inf f` for every monotone `f`). -/
def IsSmythDirected (𝒜 : Set (Finset G)) : Prop :=
  𝒜.Nonempty ∧ ∀ s₁ ∈ 𝒜, ∀ s₂ ∈ 𝒜,
    ∃ s₃ ∈ 𝒜, (∀ c ∈ s₃, ∃ a ∈ s₁, a ≤ c) ∧ (∀ c ∈ s₃, ∃ b ∈ s₂, b ≤ c)

lemma isSmythDirected_def (𝒜 : Set (Finset G)) :
    IsSmythDirected 𝒜 =
      (𝒜.Nonempty ∧ ∀ s₁ ∈ 𝒜, ∀ s₂ ∈ 𝒜,
        ∃ s₃ ∈ 𝒜, (∀ c ∈ s₃, ∃ a ∈ s₁, a ≤ c) ∧ (∀ c ∈ s₃, ∃ b ∈ s₂, b ≤ c)) := rfl

/-- Along any monotone map `f : G → P` into a meet-semilattice with top, a Smyth-directed family
`𝒜 : Set (Finset G)` induces a nonempty upward-directed family `{s.inf f | s ∈ 𝒜}` in `P`. -/
theorem IsSmythDirected.image_finset_inf {𝒜 : Set (Finset G)} (h𝒜 : IsSmythDirected 𝒜)
    {P : Type*} [SemilatticeInf P] [OrderTop P] {f : G → P} (hf : Monotone f) :
    ((fun s : Finset G ↦ s.inf f) '' 𝒜).Nonempty ∧
      DirectedOn (· ≤ ·) ((fun s : Finset G ↦ s.inf f) '' 𝒜) :=
  ⟨h𝒜.1.image _, by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    obtain ⟨s₃, hs₃, h₁₃, h₂₃⟩ := h𝒜.2 s₁ hs₁ s₂ hs₂
    refine ⟨s₃.inf f, ⟨s₃, hs₃, rfl⟩,
      Finset.le_inf fun c hc ↦ let ⟨a, ha, hac⟩ := h₁₃ c hc; (Finset.inf_le ha).trans (hf hac),
      Finset.le_inf fun c hc ↦ let ⟨b, hb, hbc⟩ := h₂₃ c hc; (Finset.inf_le hb).trans (hf hbc)⟩⟩

/-- A `PreframeRel G` is *directed* if both its left-hand side `r.1` and right-hand side `r.2` are
Smyth-directed families of finite subsets of `G`. -/
def IsDirected (r : PreframeRel G) : Prop := IsSmythDirected r.1 ∧ IsSmythDirected r.2

lemma isDirected_def (r : PreframeRel G) :
    IsDirected r = (IsSmythDirected r.1 ∧ IsSmythDirected r.2) := rfl

end Preorder
end PreframeRel

/-! ### Johnstone's frame of Scott-closed lower sets of a preframe -/

/-- Scott-closed lower sets of a preorder `Q`: lower sets closed under least upper bounds of
nonempty upward-directed subsets. -/
def ScottClosedLowerSet (Q : Type*) [Preorder Q] : Type _ :=
  {I : LowerSet Q //
    ∀ (D : Set Q), D.Nonempty → DirectedOn (· ≤ ·) D → D ⊆ (I : Set Q) →
      ∀ a : Q, IsLUB D a → a ∈ I}

namespace ScottClosedLowerSet

section Preorder
variable {Q : Type*} [Preorder Q]

/-- Pointwise inclusion partial order on `Order.ScottClosedLowerSet Q`. -/
instance instPartialOrder : PartialOrder (ScottClosedLowerSet Q) := Subtype.partialOrder _

@[ext] theorem ext {I J : ScottClosedLowerSet Q} (h : (I.1 : Set Q) = (J.1 : Set Q)) : I = J :=
  Subtype.ext (SetLike.ext fun x ↦ by change x ∈ (I.1 : Set Q) ↔ x ∈ (J.1 : Set Q); rw [h])

lemma isScottClosed_sInf {𝒮 : Set (LowerSet Q)}
    (h𝒮 : ∀ J ∈ 𝒮, ∀ (D : Set Q), D.Nonempty → DirectedOn (· ≤ ·) D →
      D ⊆ (J : Set Q) → ∀ a : Q, IsLUB D a → a ∈ J)
    (D : Set Q) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D)
    (hD : D ⊆ ((sInf 𝒮 : LowerSet Q) : Set Q)) (a : Q) (ha : IsLUB D a) :
    a ∈ (sInf 𝒮 : LowerSet Q) := by
  rw [LowerSet.mem_sInf_iff]
  intro J hJ
  refine h𝒮 J hJ D hne hdir (hD.trans ?_) a ha
  rw [LowerSet.coe_sInf]; exact Set.biInter_subset_of_mem hJ

/-- Closure operator on `LowerSet Q` sending a lower set to the smallest Scott-closed lower set
containing it. -/
def closureOperator : ClosureOperator (LowerSet Q) where
  toFun I := sInf {J : LowerSet Q | I ≤ J ∧
    ∀ (D : Set Q), D.Nonempty → DirectedOn (· ≤ ·) D → D ⊆ (J : Set Q) →
      ∀ a : Q, IsLUB D a → a ∈ J}
  monotone' _ _ hIJ := le_sInf fun _ hJ ↦ sInf_le ⟨hIJ.trans hJ.1, hJ.2⟩
  le_closure' _ := le_sInf fun _ hJ ↦ hJ.1
  idempotent' _ := le_antisymm
    (sInf_le ⟨le_rfl, isScottClosed_sInf fun _ hJ ↦ hJ.2⟩) (le_sInf fun _ hJ ↦ hJ.1)
  IsClosed I := ∀ (D : Set Q), D.Nonempty → DirectedOn (· ≤ ·) D →
    D ⊆ (I : Set Q) → ∀ a : Q, IsLUB D a → a ∈ I
  isClosed_iff :=
    ⟨fun hI ↦ le_antisymm (sInf_le ⟨le_rfl, hI⟩) (le_sInf fun _ hJ ↦ hJ.1),
      fun hEq ↦ hEq ▸ isScottClosed_sInf fun _ hJ ↦ hJ.2⟩

/-- Galois insertion between `ScottClosedLowerSet Q` and `LowerSet Q`. -/
def gi :
    GaloisInsertion (fun I : LowerSet Q ↦
        (⟨closureOperator I, closureOperator.isClosed_closure I⟩ : ScottClosedLowerSet Q))
      (Subtype.val : ScottClosedLowerSet Q → LowerSet Q) where
  choice I hI := ⟨I, closureOperator.isClosed_iff_closure_le.mpr hI⟩
  gc I u := by
    change closureOperator I ≤ u.1 ↔ I ≤ u.1
    exact (closureOperator.isClosed_iff.mp u.2) ▸ closureOperator.le_closure_iff.symm
  le_l_u I := Subtype.coe_le_coe.mp (closureOperator.le_closure I.1)
  choice_eq I hI := Subtype.ext (le_antisymm (closureOperator.le_closure I) hI)

/-- Complete lattice structure on `ScottClosedLowerSet Q`. -/
instance instCompleteLattice : CompleteLattice (ScottClosedLowerSet Q) :=
  (gi (Q := Q)).liftCompleteLattice

lemma coe_inf (I J : ScottClosedLowerSet Q) :
    ((I ⊓ J : ScottClosedLowerSet Q).1 : LowerSet Q) = I.1 ⊓ J.1 := (gi (Q := Q)).gc.u_inf

/-- Principal lower set `LowerSet.Iic q` as a `ScottClosedLowerSet Q`. -/
def principal (q : Q) : ScottClosedLowerSet Q :=
  ⟨LowerSet.Iic q, fun _ _ _ hD _ ha ↦ ha.2 fun _ hd ↦ hD hd⟩
@[simp, grind =] lemma mem_principal_iff {q x : Q} : x ∈ (principal q).1 ↔ x ≤ q := Iff.rfl
@[simp, grind =] lemma principal_le_iff {q₁ q₂ : Q} : principal q₁ ≤ principal q₂ ↔ q₁ ≤ q₂ where
  mp h := h le_rfl
  mpr h _ hx := le_trans hx h

end Preorder

section Preframe
variable {Q : Type*} [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] [IsPreframe Q]

private def residual (U W : ScottClosedLowerSet Q) : ScottClosedLowerSet Q :=
  ⟨⟨{q : Q | ∀ u ∈ U.1, u ⊓ q ∈ W.1},
    fun _ _ hq'q hq u hu ↦ W.1.lower (inf_le_inf_left u hq'q) (hq u hu)⟩,
    fun D hne hdir hD a ha u hu ↦ by
      refine W.2 ((fun d : Q ↦ u ⊓ d) '' D) (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_left u h)) ?_ (u ⊓ a)
        (scottContinuous_inf_left u hne hdir ha)
      rintro _ ⟨d, hd, rfl⟩; exact hD hd u hu⟩

/-- When `Q` is a preframe, `ScottClosedLowerSet Q` is a frame (`Order.Frame`). -/
instance instFrame : Order.Frame (ScottClosedLowerSet Q) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun U 𝒮 ↦ by
        have hgc : ∀ V : ScottClosedLowerSet Q,
            U ⊓ V ≤ (⨆ W ∈ 𝒮, U ⊓ W) ↔ V ≤ residual U (⨆ W ∈ 𝒮, U ⊓ W) := fun V ↦
          ⟨fun h v hv u hu ↦ h (by
             change u ⊓ v ∈ (U ⊓ V).1.1; rw [coe_inf]
             exact ⟨U.1.lower inf_le_left hu, V.1.lower inf_le_right hv⟩),
           fun h x hx ↦ by
             change x ∈ (U ⊓ V).1.1 at hx; rw [coe_inf] at hx
             have hxx := h hx.2 x hx.1; rw [inf_idem] at hxx; exact hxx⟩
        exact (hgc (sSup 𝒮)).mpr <| sSup_le fun W hW w hw u hu ↦
          (le_biSup (fun X : ScottClosedLowerSet Q ↦ U ⊓ X) hW) (by
            change u ⊓ w ∈ (U ⊓ W).1.1; rw [coe_inf]
            exact ⟨U.1.lower inf_le_left hu, W.1.lower inf_le_right hw⟩) }

end Preframe

section SemilatticeInf
variable {Q : Type*} [SemilatticeInf Q] [OrderTop Q]

/-- Canonical principal-ideal `PreframeHom` embedding a preframe `Q` into
`ScottClosedLowerSet Q`. -/
def principalHom : PreframeHom Q (ScottClosedLowerSet Q) where
  toFun := principal
  map_inf' _ _ := ext (by rw [coe_inf]; exact Set.Iic_inter_Iic.symm)
  map_top' := le_antisymm le_top fun _ _ ↦ le_top
  scottContinuous' D hne hdir a ha := by
    refine ⟨fun _ ⟨d, hd, hEq⟩ ↦ hEq ▸ principal_le_iff.mpr (ha.1 hd), fun W hW ↦ ?_⟩
    exact fun x hx ↦ W.1.lower hx (W.2 D hne hdir
      (fun d hd ↦ hW ⟨d, hd, rfl⟩ (LowerSet.mem_Iic_iff.mpr le_rfl)) a ha)

@[simp, grind =] lemma principalHom_apply (q : Q) : principalHom q = principal q := rfl

end SemilatticeInf
end ScottClosedLowerSet

/-! ### Universal presented preframes in `Type u` -/

namespace PresentedPreframe

/-- Ambient frame `PresentedFrame (posetFrameRels G ∪ PreframeRel.toFrameRels R)` in which
`PresentedPreframe R` is constructed as the smallest sub-preframe containing all generators. -/
abbrev AmbientFrame {G : Type u} [Preorder G] (R : Set (PreframeRel G)) : Type u :=
  PresentedFrame (posetFrameRels G ∪ PreframeRel.toFrameRels R)

/-- Predicates characterizing sub-preframes of `AmbientFrame R` containing all generators. -/
def IsSubpreframeWithGens {G : Type u} [Preorder G] (R : Set (PreframeRel G))
    (S : Set (AmbientFrame R)) : Prop :=
  (∀ g : G, PresentedFrame.gen _ g ∈ S) ∧ (⊤ : AmbientFrame R) ∈ S ∧
    (∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) ∧
    (∀ (D : Set (AmbientFrame R)) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
      D ⊆ S → Order.directedSup D hne hdir ∈ S)

/-- Carrier of `PresentedPreframe R` inside `AmbientFrame R`. -/
def carrier {G : Type u} [Preorder G] (R : Set (PreframeRel G)) : Set (AmbientFrame R) :=
  ⋂₀ {S : Set (AmbientFrame R) | IsSubpreframeWithGens R S}

end PresentedPreframe

/-- The preframe presented in `Type u` by a preorder `G : Type u` and preframe relations
`R : Set (PreframeRel G)`, constructed as the smallest sub-preframe of
`PresentedFrame (posetFrameRels G ∪ PreframeRel.toFrameRels R)` containing all generators. -/
def PresentedPreframe {G : Type u} [Preorder G] (R : Set (PreframeRel G)) : Type u :=
  {x : PresentedPreframe.AmbientFrame R // x ∈ PresentedPreframe.carrier R}

namespace PresentedPreframe
section Preorder
variable {G : Type u} [Preorder G]

instance instPartialOrder {R : Set (PreframeRel G)} : PartialOrder (PresentedPreframe R) :=
  Subtype.partialOrder _
@[ext] theorem ext {R : Set (PreframeRel G)} {x y : PresentedPreframe R} (h : x.1 = y.1) :
    x = y := Subtype.ext h

lemma carrier_isSubpreframeWithGens (R : Set (PreframeRel G)) :
    IsSubpreframeWithGens R (carrier R) :=
  ⟨fun g _ hS ↦ hS.1 g, fun _ hS ↦ hS.2.1,
   fun x hx y hy _ hS ↦ hS.2.2.1 x (hx _ hS) y (hy _ hS),
   fun D hne hdir hD _ hS ↦ hS.2.2.2 D hne hdir (fun _ hd ↦ hD hd _ hS)⟩

/-- `SemilatticeInf` instance on `PresentedPreframe R`. -/
instance instSemilatticeInf {R : Set (PreframeRel G)} : SemilatticeInf (PresentedPreframe R) where
  inf x y := ⟨x.1 ⊓ y.1, (carrier_isSubpreframeWithGens R).2.2.1 x.1 x.2 y.1 y.2⟩
  inf_le_left _ _ := Subtype.coe_le_coe.mp inf_le_left
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  le_inf _ _ _ h₁ h₂ := Subtype.coe_le_coe.mp (le_inf h₁ h₂)

/-- `OrderTop` instance on `PresentedPreframe R`. -/
instance instOrderTop {R : Set (PreframeRel G)} : OrderTop (PresentedPreframe R) where
  top := ⟨⊤, (carrier_isSubpreframeWithGens R).2.1⟩
  le_top _ := Subtype.coe_le_coe.mp le_top

/-- `PresentedPreframe R` is inhabited by `⊤`. -/
instance instInhabited {R : Set (PreframeRel G)} : Inhabited (PresentedPreframe R) := ⟨⊤⟩
lemma coe_top {R : Set (PreframeRel G)} :
    ((⊤ : PresentedPreframe R).1 : AmbientFrame R) = ⊤ := rfl
@[simp, grind =] lemma coe_inf {R : Set (PreframeRel G)} (x y : PresentedPreframe R) :
    ((x ⊓ y : PresentedPreframe R).1 : AmbientFrame R) = x.1 ⊓ y.1 := rfl

/-- `Order.IsDirectedComplete` instance on `PresentedPreframe R`. -/
instance instIsDirectedComplete {R : Set (PreframeRel G)} :
    Order.IsDirectedComplete (PresentedPreframe R) where
  exists_isLUB D hne hdir :=
    ⟨⟨Order.directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)),
      (carrier_isSubpreframeWithGens R).2.2.2 _ (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) (by rintro _ ⟨d, _, rfl⟩; exact d.2)⟩,
     fun d hd ↦ (Order.isLUB_directedSup (hne.image Subtype.val)
       (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))).1 ⟨d, hd, rfl⟩,
     fun _ hb ↦ (Order.isLUB_directedSup (hne.image Subtype.val)
       (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))).2 <| by
       rintro _ ⟨d, hd, rfl⟩; exact hb hd⟩

@[simp, grind =] lemma coe_directedSup {R : Set (PreframeRel G)}
    {D : Set (PresentedPreframe R)} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ((Order.directedSup D hne hdir : PresentedPreframe R).1 : AmbientFrame R) =
      Order.directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) := by
  have hle : Order.directedSup D hne hdir ≤
      ⟨Order.directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)),
        (carrier_isSubpreframeWithGens R).2.2.2 _ (hne.image Subtype.val)
          (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))
          (by rintro _ ⟨d, _, rfl⟩; exact d.2)⟩ :=
    (Order.isLUB_directedSup hne hdir).2 fun d hd ↦
      (Order.isLUB_directedSup (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))).1 ⟨d, hd, rfl⟩
  exact le_antisymm hle <| (Order.isLUB_directedSup (hne.image Subtype.val)
    (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))).2 <| by
    rintro _ ⟨d, hd, rfl⟩; exact (Order.isLUB_directedSup hne hdir).1 hd

/-- `Order.IsPreframe` instance on `PresentedPreframe R`. -/
instance instIsPreframe {R : Set (PreframeRel G)} :
    Order.IsPreframe (PresentedPreframe R) := by
  refine Order.isPreframe_iff.mpr fun b D hne hdir a ha ↦ ?_
  have ha' : IsLUB (Subtype.val '' D) a.1 :=
    ⟨by rintro _ ⟨d, hd, rfl⟩; exact ha.1 hd,
     fun _ hu ↦ by
       rw [ha.unique (Order.isLUB_directedSup hne hdir), coe_directedSup]
       exact (Order.isLUB_directedSup (hne.image Subtype.val)
         (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))).2 hu⟩
  have hinf := Order.scottContinuous_inf_left b.1 (hne.image Subtype.val)
    (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) ha'
  exact ⟨by rintro _ ⟨d, hd, rfl⟩; exact hinf.1 ⟨d.1, ⟨d, hd, rfl⟩, rfl⟩,
    fun _ hu ↦ hinf.2 <| by rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact hu ⟨d, hd, rfl⟩⟩

/-- Canonical generator map `G → PresentedPreframe R`. -/
def gen (R : Set (PreframeRel G)) (g : G) : PresentedPreframe R :=
  ⟨PresentedFrame.gen _ g, (carrier_isSubpreframeWithGens R).1 g⟩

@[simp, grind =] lemma coe_gen (R : Set (PreframeRel G)) (g : G) :
    (gen R g).1 = PresentedFrame.gen _ g := rfl

/-- `PresentedPreframe.gen R` is monotone on the preorder `G`. -/
theorem monotone_gen (R : Set (PreframeRel G)) : Monotone (gen R) := fun _ _ hab ↦
  FrameRel.allHold_posetFrameRels_iff.mp
    ((PresentedFrame.allHold_gen _).mono Set.subset_union_left) hab

/-- Structural induction on `PresentedPreframe R`: any property holding on generators and `⊤` and
closed under binary `⊓` and `Order.directedSup` holds on all of `PresentedPreframe R`. -/
theorem induction {R : Set (PreframeRel G)} {P : PresentedPreframe R → Prop}
    (hgen : ∀ g : G, P (gen R g)) (htop : P ⊤)
    (hinf : ∀ x y : PresentedPreframe R, P x → P y → P (x ⊓ y))
    (hsup : ∀ (D : Set (PresentedPreframe R)) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
      (∀ d ∈ D, P d) → P (Order.directedSup D hne hdir))
    (x : PresentedPreframe R) : P x := by
  let S : Set (AmbientFrame R) := {z : AmbientFrame R | ∃ hz : z ∈ carrier R, P ⟨z, hz⟩}
  have hS : IsSubpreframeWithGens R S :=
    ⟨fun g ↦ ⟨(carrier_isSubpreframeWithGens R).1 g, hgen g⟩,
     ⟨(carrier_isSubpreframeWithGens R).2.1, htop⟩,
     fun u ⟨hu, hPu⟩ v ⟨hv, hPv⟩ ↦
       ⟨(carrier_isSubpreframeWithGens R).2.2.1 u hu v hv, hinf ⟨u, hu⟩ ⟨v, hv⟩ hPu hPv⟩,
     fun D hne hdir hD ↦ by
       have hD_car : D ⊆ carrier R := fun d hd ↦ (hD hd).1
       refine ⟨(carrier_isSubpreframeWithGens R).2.2.2 D hne hdir hD_car, ?_⟩
       let D' : Set (PresentedPreframe R) := {d : PresentedPreframe R | d.1 ∈ D}
       have hne' : D'.Nonempty := let ⟨z, hz⟩ := hne; ⟨⟨z, hD_car hz⟩, hz⟩
       have hdir' : DirectedOn (· ≤ ·) D' := fun d₁ hd₁ d₂ hd₂ ↦
         let ⟨z, hzD, h₁z, h₂z⟩ := hdir d₁.1 hd₁ d₂.1 hd₂; ⟨⟨z, hD_car hzD⟩, hzD, h₁z, h₂z⟩
       have himg : Subtype.val '' D' = D :=
         Set.ext fun z ↦ ⟨by rintro ⟨d, hd, rfl⟩; exact hd, fun hz ↦ ⟨⟨z, hD_car hz⟩, hz, rfl⟩⟩
       have heq : (⟨Order.directedSup D hne hdir,
           (carrier_isSubpreframeWithGens R).2.2.2 D hne hdir hD_car⟩ : PresentedPreframe R) =
           Order.directedSup D' hne' hdir' := by
         apply Subtype.ext; rw [coe_directedSup]
         exact (Order.isLUB_directedSup hne hdir).unique
           (himg ▸ Order.isLUB_directedSup (hne'.image Subtype.val)
             (directedOn_image.mpr (hdir'.mono fun _ _ h ↦ h)))
       rw [heq]; exact hsup D' hne' hdir' fun d hd ↦ (hD hd).2⟩
  exact (x.2 S hS).2

private lemma coe_finset_inf {R : Set (PreframeRel G)} (s : Finset G)
    (f : G → PresentedPreframe R) :
    ((s.inf f : PresentedPreframe R).1 : AmbientFrame R) = s.inf (fun g ↦ (f g).1) :=
  Finset.cons_induction_on s rfl fun a t _ ih ↦ by simp only [Finset.inf_cons, coe_inf, ih]

/-- All defining preframe relations `R` hold on `PresentedPreframe.gen R`. -/
theorem allHold_gen (R : Set (PreframeRel G)) : PreframeRel.AllHold (gen R) R := by
  have hall : PreframeRel.AllHold
      (PresentedFrame.gen (posetFrameRels G ∪ PreframeRel.toFrameRels R)) R :=
    PreframeRel.allHold_toFrameRels_iff.mp
      ((PresentedFrame.allHold_gen _).mono Set.subset_union_right)
  intro r hr p hp s hs
  change (s.inf (gen R)).1 ≤ p.1; rw [coe_finset_inf s (gen R)]
  exact hall r hr p.1 (fun t ht ↦ (coe_finset_inf t (gen R)).symm.trans_le (hp t ht)) s hs

section UniversalProperty
variable {Q : Type*} [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] [IsPreframe Q]

omit [IsPreframe Q] in
lemma lift_allHold {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    (f : G → Q) (hf_mono : Monotone f) (hf : PreframeRel.AllHold f R) :
    FrameRel.AllHold (ScottClosedLowerSet.principalHom (Q := Q) ∘ f)
      (posetFrameRels G ∪ PreframeRel.toFrameRels R) := by
  let ι := ScottClosedLowerSet.principalHom (Q := Q)
  rw [FrameRel.allHold_union, FrameRel.allHold_posetFrameRels_iff,
    PreframeRel.allHold_toFrameRels_iff]
  refine ⟨(OrderHomClass.mono ι).comp hf_mono, fun r hr ↦ ?_⟩
  obtain ⟨hne₂, hdir₂⟩ := (hR r hr).2.image_finset_inf hf_mono
  let u₂ : Q := Order.directedSup ((fun t : Finset G ↦ t.inf f) '' r.2) hne₂ hdir₂
  have hlub₂ := ι.scottContinuous hne₂ hdir₂ (Order.isLUB_directedSup hne₂ hdir₂)
  rw [PreframeRel.holds_iff_iSup_le]
  refine iSup₂_le fun s hs ↦ ?_
  calc s.inf (ι ∘ f)
    _ = ι (s.inf f) := (ι.map_finset_inf s f).symm
    _ ≤ ι u₂ := OrderHomClass.mono ι
      (hf r hr u₂ (fun t ht ↦ (Order.isLUB_directedSup hne₂ hdir₂).1 ⟨t, ht, rfl⟩) s hs)
    _ ≤ ⨆ t ∈ r.2, t.inf (ι ∘ f) := hlub₂.2 <| by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [ι.map_finset_inf]
      exact le_biSup (fun w : Finset G ↦ w.inf (ι ∘ f)) ht

omit [IsDirectedComplete Q] [IsPreframe Q] in
lemma principalHom_inj {q₁ q₂ : Q}
    (h : ScottClosedLowerSet.principalHom (Q := Q) q₁ =
      ScottClosedLowerSet.principalHom (Q := Q) q₂) : q₁ = q₂ :=
  le_antisymm (ScottClosedLowerSet.principal_le_iff.mp (le_of_eq h))
    (ScottClosedLowerSet.principal_le_iff.mp (le_of_eq h.symm))

/-- Auxiliary universal lift witnessing compatibility with `ScottClosedLowerSet.principalHom`. -/
noncomputable def liftAux {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    (f : G → Q) (hf_mono : Monotone f) (hf : PreframeRel.AllHold f R) :
    {h : PreframeHom (PresentedPreframe R) Q //
      ∀ x : PresentedPreframe R, ScottClosedLowerSet.principalHom (h x) =
        PresentedFrame.lift (ScottClosedLowerSet.principalHom (Q := Q) ∘ f)
          (lift_allHold hR f hf_mono hf) x.1} := by
  classical
  let ι := ScottClosedLowerSet.principalHom (Q := Q)
  let Φ : FrameHom (AmbientFrame R) (ScottClosedLowerSet Q) :=
    PresentedFrame.lift (ι ∘ f) (lift_allHold hR f hf_mono hf)
  have hex : ∀ x : PresentedPreframe R, ∃ q : Q, Φ x.1 = ι q := by
    refine induction (P := fun x ↦ ∃ q : Q, Φ x.1 = ι q)
      (fun g ↦ ⟨f g, PresentedFrame.lift_gen _ (lift_allHold hR f hf_mono hf) g⟩)
      ⟨⊤, (map_top Φ).trans (map_top ι).symm⟩
      (fun _ _ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ↦ ⟨q₁ ⊓ q₂, by rw [coe_inf, map_inf, hq₁, hq₂, map_inf]⟩)
      fun D hne hdir ih ↦ ?_
    choose q hq using fun d : D ↦ ih d.1 d.2
    let E : Set Q := Set.range q
    have hneE : E.Nonempty := let ⟨d, hd⟩ := hne; ⟨q ⟨d, hd⟩, ⟨d, hd⟩, rfl⟩
    have hdirE : DirectedOn (· ≤ ·) E := by
      rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩
      obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hdir d₁.1 d₁.2 d₂.1 d₂.2
      refine ⟨q ⟨d₃, hd₃⟩, ⟨⟨d₃, hd₃⟩, rfl⟩, ?_, ?_⟩
      · apply ScottClosedLowerSet.principal_le_iff.mp
        rw [← ScottClosedLowerSet.principalHom_apply, ← hq d₁,
          ← ScottClosedLowerSet.principalHom_apply, ← hq ⟨d₃, hd₃⟩]
        exact OrderHomClass.mono Φ h₁₃
      · apply ScottClosedLowerSet.principal_le_iff.mp
        rw [← ScottClosedLowerSet.principalHom_apply, ← hq d₂,
          ← ScottClosedLowerSet.principalHom_apply, ← hq ⟨d₃, hd₃⟩]
        exact OrderHomClass.mono Φ h₂₃
    refine ⟨Order.directedSup E hneE hdirE, ?_⟩
    have himg : Φ '' (Subtype.val '' D) = ι '' E := by
      ext W; simp only [Set.mem_image, E, Set.mem_range]
      exact ⟨by rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩; exact ⟨q ⟨d, hd⟩, ⟨⟨d, hd⟩, rfl⟩, (hq _).symm⟩,
        by rintro ⟨_, ⟨d, rfl⟩, rfl⟩; exact ⟨d.1.1, ⟨d.1, d.2, rfl⟩, hq d⟩⟩
    have hΦlub : IsLUB (ι '' E) (Φ (Order.directedSup D hne hdir).1) := by
      have h1 := Φ.toScottContinuousHom.isLUB_image (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))
        (Order.isLUB_directedSup (hne.image Subtype.val)
          (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)))
      simp only [FrameHom.coe_toScottContinuousHom] at h1
      rw [himg, ← coe_directedSup hne hdir] at h1; exact h1
    exact hΦlub.unique (ι.scottContinuous hneE hdirE (Order.isLUB_directedSup hneE hdirE))
  let toFun : PresentedPreframe R → Q := fun x ↦ (hex x).choose
  have hspec : ∀ x : PresentedPreframe R, Φ x.1 = ι (toFun x) := fun x ↦ (hex x).choose_spec
  refine
    ⟨{ toFun := toFun
       map_inf' := fun x y ↦ principalHom_inj (by
         change ι (toFun (x ⊓ y)) = ι (toFun x ⊓ toFun y)
         rw [← hspec, coe_inf, map_inf, hspec, hspec, map_inf])
       map_top' := principalHom_inj (by
         change ι (toFun ⊤) = ι ⊤; rw [← hspec, coe_top, map_top, map_top])
       scottContinuous' := fun D hne hdir a ha ↦ by
         have hmono : Monotone toFun := fun x y hxy ↦ by
           apply ScottClosedLowerSet.principal_le_iff.mp
           rw [← ScottClosedLowerSet.principalHom_apply, ← hspec x,
             ← ScottClosedLowerSet.principalHom_apply, ← hspec y]
           exact OrderHomClass.mono Φ hxy
         refine ⟨fun _ ⟨d, hd, hEq⟩ ↦ hEq ▸ hmono (ha.1 hd), fun _ hu ↦ ?_⟩
         have ha_eq : a.1 = (Order.directedSup D hne hdir).1 :=
           congrArg Subtype.val (ha.unique (Order.isLUB_directedSup hne hdir))
         have hΦlub : IsLUB (Φ '' (Subtype.val '' D)) (Φ a.1) := by
           have h1 := Φ.toScottContinuousHom.isLUB_image (hne.image Subtype.val)
             (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))
             (Order.isLUB_directedSup (hne.image Subtype.val)
               (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)))
           simp only [FrameHom.coe_toScottContinuousHom] at h1
           rw [← coe_directedSup hne hdir, ← ha_eq] at h1; exact h1
         apply ScottClosedLowerSet.principal_le_iff.mp
         rw [← ScottClosedLowerSet.principalHom_apply, ← hspec a]
         refine hΦlub.2 ?_
         rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
         rw [hspec d]; exact ScottClosedLowerSet.principal_le_iff.mpr (hu ⟨d, hd, rfl⟩) },
     fun x ↦ (hspec x).symm⟩

/-- Universal lift of a monotone map `f : G → Q` satisfying `R` (with directed relations) to a
`PreframeHom (PresentedPreframe R) Q`, constructed via Johnstone's embedding of `Q` into
`ScottClosedLowerSet Q`. -/
noncomputable def lift {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    (f : G → Q) (hf_mono : Monotone f) (hf : PreframeRel.AllHold f R) :
    PreframeHom (PresentedPreframe R) Q :=
  (liftAux hR f hf_mono hf).1

@[simp, grind =] lemma lift_gen {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    (f : G → Q) (hf_mono : Monotone f) (hf : PreframeRel.AllHold f R) (g : G) :
    lift hR f hf_mono hf (gen R g) = f g :=
  principalHom_inj (((liftAux hR f hf_mono hf).2 (gen R g)).trans (PresentedFrame.lift_gen _ _ g))

omit [IsPreframe Q] in
/-- Two `PreframeHom`s out of `PresentedPreframe R` are equal if they agree on all generators. -/
theorem hom_ext {R : Set (PreframeRel G)} {h₁ h₂ : PreframeHom (PresentedPreframe R) Q}
    (H : ∀ g : G, h₁ (gen R g) = h₂ (gen R g)) : h₁ = h₂ := by
  ext x
  refine induction (P := fun z ↦ h₁ z = h₂ z) H (by simp only [map_top])
    (fun _ _ iha ihb ↦ by simp only [map_inf, iha, ihb])
    (fun D hne hdir ih ↦ ?_) x
  rw [h₁.map_directedSup hne hdir, h₂.map_directedSup hne hdir]
  exact (Order.isLUB_directedSup (hne.image h₁) _).unique <| by
    have himg : h₁ '' D = h₂ '' D := Set.ext fun _ ↦
      ⟨by rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, (ih d hd).symm⟩,
       by rintro ⟨d, hd, rfl⟩; exact ⟨d, hd, ih d hd⟩⟩
    rw [himg]; exact Order.isLUB_directedSup (hne.image h₂) _

@[simp] lemma lift_comp_gen {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    (h : PreframeHom (PresentedPreframe R) Q) :
    lift hR (fun g ↦ h (gen R g)) ((OrderHomClass.mono h).comp (monotone_gen R))
      (fun r hr ↦ (allHold_gen R r hr).comp_of_directed
        ((hR r hr).2.image_finset_inf (monotone_gen R)).1
        ((hR r hr).2.image_finset_inf (monotone_gen R)).2 h) = h :=
  hom_ext fun g ↦ lift_gen _ _ _ _ g

end UniversalProperty

/-- Universal-property equivalence identifying `PreframeHom (PresentedPreframe R) Q` with
monotone assignments `{f : G → Q // Monotone f ∧ PreframeRel.AllHold f R}`. -/
noncomputable def liftEquiv {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    (Q : Type*) [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] [IsPreframe Q] :
    PreframeHom (PresentedPreframe R) Q ≃
      {f : G → Q // Monotone f ∧ PreframeRel.AllHold f R} where
  toFun h := ⟨fun g ↦ h (gen R g), (OrderHomClass.mono h).comp (monotone_gen R),
    fun r hr ↦ (allHold_gen R r hr).comp_of_directed
      ((hR r hr).2.image_finset_inf (monotone_gen R)).1
      ((hR r hr).2.image_finset_inf (monotone_gen R)).2 h⟩
  invFun f := lift hR f.1 f.2.1 f.2.2
  left_inv h := lift_comp_gen hR h
  right_inv f := Subtype.ext (funext fun g ↦ lift_gen hR f.1 f.2.1 f.2.2 g)

@[simp, grind =] lemma liftEquiv_apply {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    {Q : Type*} [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] [IsPreframe Q]
    (h : PreframeHom (PresentedPreframe R) Q) (g : G) :
    (liftEquiv hR Q h : G → Q) g = h (gen R g) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply {R : Set (PreframeRel G)} (hR : ∀ r ∈ R, r.IsDirected)
    {Q : Type*} [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] [IsPreframe Q]
    (f : {f : G → Q // Monotone f ∧ PreframeRel.AllHold f R}) :
    (liftEquiv hR Q).symm f = lift hR f.1 f.2.1 f.2.2 := rfl

end Preorder
end PresentedPreframe

/-! ### Join-stable preframe relations and Johnstone's Preframe Coverage Theorem -/

section JoinStability
variable {G : Type u} [SemilatticeSup G]

/-- Translate a `PreframeRel G` by joining every element of every finite subset with `c : G`. -/
noncomputable def PreframeRel.shiftSup (c : G) (r : PreframeRel G) : PreframeRel G :=
  ((fun s : Finset G ↦ @Finset.image _ _ (Classical.decEq G) (· ⊔ c) s) '' r.1,
   (fun t : Finset G ↦ @Finset.image _ _ (Classical.decEq G) (· ⊔ c) t) '' r.2)

lemma PreframeRel.shiftSup_def (c : G) (r : PreframeRel G) :
    r.shiftSup c =
      ((fun s : Finset G ↦ @Finset.image _ _ (Classical.decEq G) (· ⊔ c) s) '' r.1,
       (fun t : Finset G ↦ @Finset.image _ _ (Classical.decEq G) (· ⊔ c) t) '' r.2) := rfl

/-- Syntactic join-stability of `R : Set (PreframeRel G)` over a join-semilattice `G`: every
relation in `R` has Smyth-directed sides and translating all finite subsets by `(· ⊔ c)` sends `R`
into `R`. -/
def IsPreframeTypeRel (R : Set (PreframeRel G)) : Prop :=
  (∀ r ∈ R, r.IsDirected) ∧ ∀ r ∈ R, ∀ c : G, r.shiftSup c ∈ R

lemma isPreframeTypeRel_def (R : Set (PreframeRel G)) :
    IsPreframeTypeRel R = ((∀ r ∈ R, r.IsDirected) ∧ ∀ r ∈ R, ∀ c : G, r.shiftSup c ∈ R) := rfl
@[simp, grind =] lemma isPreframeTypeRel_iff {R : Set (PreframeRel G)} :
    IsPreframeTypeRel R ↔ (∀ r ∈ R, r.IsDirected) ∧ ∀ r ∈ R, ∀ c : G, r.shiftSup c ∈ R := Iff.rfl

/-- Congruence-stability of `R : Set (PreframeRel G)`: every relation in `R` has Smyth-directed
sides and every join-translated relation holds in `PresentedPreframe R` under `gen R`. -/
def IsPreframeCongruenceStable (R : Set (PreframeRel G)) : Prop :=
  (∀ r ∈ R, r.IsDirected) ∧
    ∀ r ∈ R, ∀ c : G, PreframeRel.Holds (PresentedPreframe.gen R) (r.shiftSup c)

lemma isPreframeCongruenceStable_def (R : Set (PreframeRel G)) :
    IsPreframeCongruenceStable R =
      ((∀ r ∈ R, r.IsDirected) ∧
        ∀ r ∈ R, ∀ c : G, PreframeRel.Holds (PresentedPreframe.gen R) (r.shiftSup c)) := rfl
@[simp, grind =] lemma isPreframeCongruenceStable_iff {R : Set (PreframeRel G)} :
    IsPreframeCongruenceStable R ↔
      (∀ r ∈ R, r.IsDirected) ∧
        ∀ r ∈ R, ∀ c : G, PreframeRel.Holds (PresentedPreframe.gen R) (r.shiftSup c) := Iff.rfl

/-- Every `IsPreframeTypeRel` relation set is `IsPreframeCongruenceStable`. -/
theorem IsPreframeTypeRel.isPreframeCongruenceStable {R : Set (PreframeRel G)}
    (hR : IsPreframeTypeRel R) : IsPreframeCongruenceStable R :=
  ⟨hR.1, fun r hr c ↦ PresentedPreframe.allHold_gen R _ (hR.2 r hr c)⟩

namespace PresentedPreframe

/-- Right-shift preframe endomorphism `x ↦ x ⊔ gen R c` on `PresentedPreframe R`. -/
noncomputable def shiftGen {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (c : G) : PreframeHom (PresentedPreframe R) (PresentedPreframe R) :=
  lift hR.1 (fun g ↦ gen R (g ⊔ c)) (fun _ _ hab ↦ monotone_gen R (sup_le_sup_right hab c))
    (fun r hr q hq s hs ↦ by
      classical
      have hs' := Set.mem_image_of_mem
        (fun u : Finset G ↦ @Finset.image _ _ (Classical.decEq G) (· ⊔ c) u) hs
      have hholds := hR.2 r hr c q
        (by rintro _ ⟨t, ht, rfl⟩; rw [Finset.inf_image]; exact hq t ht)
        (@Finset.image _ _ (Classical.decEq G) (· ⊔ c) s) hs'
      rwa [Finset.inf_image] at hholds)

lemma shiftGen_gen {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R) (c g : G) :
    shiftGen hR c (gen R g) = gen R (g ⊔ c) := lift_gen _ _ _ _ g

lemma le_shiftGen {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (c : G) (x : PresentedPreframe R) : x ≤ shiftGen hR c x :=
  induction (P := fun z ↦ z ≤ shiftGen hR c z)
    (fun g ↦ by rw [shiftGen_gen]; exact monotone_gen R le_sup_left)
    (by simp only [map_top, le_top]) (fun _ _ iha ihb ↦ by rw [map_inf]; exact inf_le_inf iha ihb)
    (fun D hne hdir ih ↦ by
      rw [(shiftGen hR c).map_directedSup hne hdir]
      exact (Order.isLUB_directedSup hne hdir).2 fun d hd ↦
        (ih d hd).trans ((Order.isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩)) x

lemma gen_le_shiftGen {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (c : G) (x : PresentedPreframe R) : gen R c ≤ shiftGen hR c x :=
  induction (P := fun z ↦ gen R c ≤ shiftGen hR c z)
    (fun g ↦ by rw [shiftGen_gen]; exact monotone_gen R le_sup_right)
    (by simp only [map_top, le_top]) (fun _ _ iha ihb ↦ by rw [map_inf]; exact le_inf iha ihb)
    (fun D hne hdir ih ↦ by
      rcases hne with ⟨d₀, hd₀⟩; rw [(shiftGen hR c).map_directedSup ⟨d₀, hd₀⟩ hdir]
      exact (ih d₀ hd₀).trans
        ((Order.isLUB_directedSup (Set.Nonempty.image _ ⟨d₀, hd₀⟩) _).1 ⟨d₀, hd₀, rfl⟩)) x

lemma shiftGen_mono_param {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (x : PresentedPreframe R) : Monotone fun c : G ↦ shiftGen hR c x :=
  induction (P := fun z ↦ Monotone fun c : G ↦ shiftGen hR c z)
    (fun g c₁ c₂ hc ↦ by
      dsimp only; rw [shiftGen_gen, shiftGen_gen]; exact monotone_gen R (sup_le_sup_left hc g))
    (fun _ _ _ ↦ by simp only [map_top, le_rfl])
    (fun _ _ iha ihb _ _ hc ↦ by
      dsimp only; simp only [map_inf]; exact inf_le_inf (iha hc) (ihb hc))
    (fun D hne hdir ih c₁ c₂ hc ↦ by
      dsimp only
      rw [(shiftGen hR c₁).map_directedSup hne hdir, (shiftGen hR c₂).map_directedSup hne hdir]
      refine (Order.isLUB_directedSup (hne.image _) _).2 ?_; rintro _ ⟨d, hd, rfl⟩
      exact (ih d hd hc).trans ((Order.isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩)) x

/-- Binary join preframe endomorphism `y ↦ x ⊔ y` on `PresentedPreframe R`. -/
noncomputable def joinWith {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (x : PresentedPreframe R) : PreframeHom (PresentedPreframe R) (PresentedPreframe R) :=
  lift hR.1 (fun c ↦ shiftGen hR c x) (shiftGen_mono_param hR x)
    (by
      classical
      refine induction (P := fun z ↦ PreframeRel.AllHold (fun c : G ↦ shiftGen hR c z) R)
        (fun g r hr q hq s hs ↦ by
          have hs' := Set.mem_image_of_mem
            (fun u : Finset G ↦ @Finset.image _ _ (Classical.decEq G) (· ⊔ g) u) hs
          have hholds := hR.2 r hr g q
            (by
              rintro _ ⟨t, ht, rfl⟩; rw [Finset.inf_image]
              exact (Finset.inf_congr rfl fun x _ ↦ by
                dsimp [Function.comp]; rw [shiftGen_gen]; congr 1; ac_rfl).trans_le (hq t ht))
            (@Finset.image _ _ (Classical.decEq G) (· ⊔ g) s) hs'
          rw [Finset.inf_image] at hholds
          exact (Finset.inf_congr rfl fun x _ ↦ by
            dsimp [Function.comp]; rw [shiftGen_gen]; congr 1; ac_rfl).trans_le hholds)
        (fun r hr _ hq _ _ ↦ by
          obtain ⟨t₀, ht₀⟩ := (hR.1 r hr).2.1
          have ht₀_inf : t₀.inf (fun c ↦ shiftGen hR c (⊤ : PresentedPreframe R)) = ⊤ := by
            simp only [map_top, Finset.inf_top]
          exact le_top.trans (ht₀_inf ▸ hq t₀ ht₀))
        (fun a b iha ihb r hr q hq s hs ↦ by
          have hinf_eq : ∀ u : Finset G,
              u.inf (fun c ↦ shiftGen hR c (a ⊓ b)) =
                u.inf (fun c ↦ shiftGen hR c a) ⊓ u.inf (fun c ↦ shiftGen hR c b) := fun u ↦
            Finset.cons_induction_on u (by simp) fun x t _ ih ↦ by
              simp only [Finset.inf_cons, map_inf]
              have hcongr : t.inf (fun c ↦ shiftGen hR c a ⊓ shiftGen hR c b) =
                  t.inf (fun c ↦ shiftGen hR c (a ⊓ b)) :=
                Finset.inf_congr rfl fun c _ ↦ (map_inf (shiftGen hR c) a b).symm
              rw [hcongr.trans ih]; ac_rfl
          obtain ⟨hne₂a, hdir₂a⟩ := (hR.1 r hr).2.image_finset_inf (shiftGen_mono_param hR a)
          obtain ⟨hne₂b, hdir₂b⟩ := (hR.1 r hr).2.image_finset_inf (shiftGen_mono_param hR b)
          have hub_ab :
              Order.directedSup ((fun t : Finset G ↦ t.inf fun c ↦ shiftGen hR c a) '' r.2)
                hne₂a hdir₂a ⊓
              Order.directedSup ((fun t : Finset G ↦ t.inf fun c ↦ shiftGen hR c b) '' r.2)
                hne₂b hdir₂b ≤ q := by
            rw [Order.directedSup_inf_eq]
            refine (Order.isLUB_directedSup (hne₂a.image _) _).2 ?_
            rintro _ ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩; dsimp only; rw [Order.inf_directedSup_eq]
            refine (Order.isLUB_directedSup (hne₂b.image _) _).2 ?_
            rintro _ ⟨_, ⟨t₂, ht₂, rfl⟩, rfl⟩
            obtain ⟨t₃, ht₃, h₁₃, h₂₃⟩ := (hR.1 r hr).2.2 t₁ ht₁ t₂ ht₂
            have hle₁ : t₁.inf (fun c ↦ shiftGen hR c a) ≤ t₃.inf (fun c ↦ shiftGen hR c a) :=
              Finset.le_inf fun c hc ↦
                let ⟨d, hd, hdc⟩ := h₁₃ c hc
                (Finset.inf_le hd).trans (shiftGen_mono_param hR a hdc)
            have hle₂ : t₂.inf (fun c ↦ shiftGen hR c b) ≤ t₃.inf (fun c ↦ shiftGen hR c b) :=
              Finset.le_inf fun c hc ↦
                let ⟨d, hd, hdc⟩ := h₂₃ c hc
                (Finset.inf_le hd).trans (shiftGen_mono_param hR b hdc)
            exact (inf_le_inf hle₁ hle₂).trans ((hinf_eq t₃).symm.trans_le (hq t₃ ht₃))
          rw [hinf_eq]
          exact (inf_le_inf
            (iha r hr _ (fun t ht ↦ (Order.isLUB_directedSup hne₂a hdir₂a).1 ⟨t, ht, rfl⟩) s hs)
            (ihb r hr _ (fun t ht ↦ (Order.isLUB_directedSup hne₂b hdir₂b).1 ⟨t, ht, rfl⟩) s hs)
            ).trans hub_ab)
        (fun D hne hdir ih r hr q hq s hs ↦ ?_) x
      have hcomm : ∀ u : Finset G,
          u.inf (fun c ↦ shiftGen hR c (Order.directedSup D hne hdir)) ≤
            Order.directedSup ((fun d ↦ u.inf (fun c ↦ shiftGen hR c d)) '' D) (hne.image _)
              (directedOn_image.mpr (hdir.mono fun _ _ h ↦
                Finset.inf_mono_fun fun _ _ ↦ OrderHomClass.mono (shiftGen hR _) h)) := by
        intro u; refine Finset.cons_induction_on u ?_ fun a t _ iht ↦ ?_
        · simp only [Finset.inf_empty]; rcases hne with ⟨d₀, hd₀⟩
          exact le_top.trans ((Order.isLUB_directedSup
            (Set.Nonempty.image _ ⟨d₀, hd₀⟩) _).1 ⟨d₀, hd₀, rfl⟩)
        · simp only [Finset.inf_cons]; rw [(shiftGen hR a).map_directedSup hne hdir]
          have hdir_img : DirectedOn (· ≤ ·) ((fun d ↦ t.inf (fun c ↦ shiftGen hR c d)) '' D) :=
            directedOn_image.mpr (hdir.mono fun _ _ h ↦
              Finset.inf_mono_fun fun _ _ ↦ OrderHomClass.mono (shiftGen hR _) h)
          calc Order.directedSup ((shiftGen hR a) '' D) (hne.image _) _ ⊓
                  t.inf (fun c ↦ shiftGen hR c (Order.directedSup D hne hdir))
            _ ≤ Order.directedSup ((shiftGen hR a) '' D) (hne.image _) _ ⊓
                  Order.directedSup ((fun d ↦ t.inf (fun c ↦ shiftGen hR c d)) '' D)
                    (hne.image _) hdir_img := inf_le_inf_left _ iht
            _ ≤ Order.directedSup
                  ((fun d ↦ shiftGen hR a d ⊓ t.inf (fun c ↦ shiftGen hR c d)) '' D)
                  (hne.image _) _ := by
              rw [Order.directedSup_inf_eq]
              refine (Order.isLUB_directedSup ((hne.image _).image _) _).2 ?_
              rintro _ ⟨_, ⟨d₁, hd₁, rfl⟩, rfl⟩; dsimp only; rw [Order.inf_directedSup_eq]
              refine (Order.isLUB_directedSup ((hne.image _).image _) _).2 ?_
              rintro _ ⟨_, ⟨d₂, hd₂, rfl⟩, rfl⟩
              obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
              exact (inf_le_inf (OrderHomClass.mono (shiftGen hR a) h₁₃)
                (Finset.inf_mono_fun fun _ _ ↦ OrderHomClass.mono (shiftGen hR _) h₂₃)).trans
                ((Order.isLUB_directedSup (hne.image _) _).1 ⟨d₃, hd₃, rfl⟩)
      refine (hcomm s).trans <| (Order.isLUB_directedSup (hne.image _) _).2 ?_
      rintro _ ⟨d, hd, rfl⟩
      exact ih d hd r hr q (fun t ht ↦ (Finset.inf_mono_fun fun c _ ↦
        OrderHomClass.mono (shiftGen hR c) ((Order.isLUB_directedSup hne hdir).1 hd)).trans
        (hq t ht)) s hs)

lemma joinWith_gen {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (x : PresentedPreframe R) (c : G) : joinWith hR x (gen R c) = shiftGen hR c x :=
  lift_gen _ _ _ _ c

lemma left_le_joinWith {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (x y : PresentedPreframe R) : x ≤ joinWith hR x y :=
  induction (P := fun z ↦ x ≤ joinWith hR x z)
    (fun c ↦ by rw [joinWith_gen]; exact le_shiftGen hR c x) (by simp only [map_top, le_top])
    (fun _ _ iha ihb ↦ by rw [map_inf]; exact le_inf iha ihb)
    (fun D hne hdir ih ↦ by
      rcases hne with ⟨d₀, hd₀⟩; rw [(joinWith hR x).map_directedSup ⟨d₀, hd₀⟩ hdir]
      exact (ih d₀ hd₀).trans
        ((Order.isLUB_directedSup (Set.Nonempty.image _ ⟨d₀, hd₀⟩) _).1 ⟨d₀, hd₀, rfl⟩)) y

lemma right_le_joinWith {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (x y : PresentedPreframe R) : y ≤ joinWith hR x y :=
  induction (P := fun z ↦ z ≤ joinWith hR x z)
    (fun c ↦ by rw [joinWith_gen]; exact gen_le_shiftGen hR c x) (by simp only [map_top, le_top])
    (fun _ _ iha ihb ↦ by rw [map_inf]; exact inf_le_inf iha ihb)
    (fun D hne hdir ih ↦ by
      rw [(joinWith hR x).map_directedSup hne hdir]
      exact (Order.isLUB_directedSup hne hdir).2 fun d hd ↦
        (ih d hd).trans ((Order.isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩)) y

lemma joinWith_mono_left {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    {x₁ x₂ : PresentedPreframe R} (hx : x₁ ≤ x₂) (y : PresentedPreframe R) :
    joinWith hR x₁ y ≤ joinWith hR x₂ y :=
  induction (P := fun z ↦ joinWith hR x₁ z ≤ joinWith hR x₂ z)
    (fun c ↦ by simp only [joinWith_gen]; exact OrderHomClass.mono (shiftGen hR c) hx)
    (by simp only [map_top, le_rfl])
    (fun _ _ iha ihb ↦ by simp only [map_inf]; exact inf_le_inf iha ihb)
    (fun D hne hdir ih ↦ by
      rw [(joinWith hR x₁).map_directedSup hne hdir, (joinWith hR x₂).map_directedSup hne hdir]
      refine (Order.isLUB_directedSup (hne.image _) _).2 ?_; rintro _ ⟨d, hd, rfl⟩
      exact (ih d hd).trans ((Order.isLUB_directedSup (hne.image _) _).1 ⟨d, hd, rfl⟩)) y

private lemma scottContinuous_joinWith_left {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) (y : PresentedPreframe R) :
    ScottContinuous (fun x : PresentedPreframe R ↦ joinWith hR x y) :=
  induction (P := fun z ↦ ScottContinuous (fun x : PresentedPreframe R ↦ joinWith hR x z))
    (fun c ↦ by
      have heq : (fun x ↦ joinWith hR x (gen R c)) = shiftGen hR c := funext (joinWith_gen hR · c)
      rw [heq]; exact (shiftGen hR c).scottContinuous)
    (by
      have heq : (fun x : PresentedPreframe R ↦ joinWith hR x ⊤) = fun _ ↦ ⊤ :=
        funext fun x ↦ map_top (joinWith hR x)
      rw [heq]; exact ScottContinuous.const ⊤)
    (fun a b iha ihb ↦ by
      have heq : (fun x ↦ joinWith hR x (a ⊓ b)) = fun x ↦ joinWith hR x a ⊓ joinWith hR x b :=
        funext fun x ↦ map_inf (joinWith hR x) a b
      rw [heq]; exact (iha.prodMk ihb).comp Order.IsPreframe.scottContinuous_inf)
    (fun E hneE hdirE ih D hneD hdirD u hu ↦ by
      refine ⟨by rintro _ ⟨d, hd, rfl⟩; exact joinWith_mono_left hR (hu.1 hd) _, fun w hw ↦ ?_⟩
      dsimp only; rw [(joinWith hR u).map_directedSup hneE hdirE]
      refine (Order.isLUB_directedSup (hneE.image _) _).2 ?_; rintro _ ⟨e, he, rfl⟩
      refine (ih e he hneD hdirD hu).2 ?_; rintro _ ⟨d, hd, rfl⟩
      exact (OrderHomClass.mono (joinWith hR d) ((Order.isLUB_directedSup hneE hdirE).1 he)).trans
        (hw ⟨d, hd, rfl⟩)) y

lemma joinWith_self {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R)
    (z : PresentedPreframe R) : joinWith hR z z = z :=
  induction (P := fun z ↦ joinWith hR z z = z)
    (fun g ↦ by rw [joinWith_gen, shiftGen_gen, sup_idem]) (map_top _)
    (fun a b iha ihb ↦ le_antisymm
      (le_inf
        ((joinWith_mono_left hR inf_le_left (a ⊓ b)).trans
          ((OrderHomClass.mono (joinWith hR a) inf_le_left).trans_eq iha))
        ((joinWith_mono_left hR inf_le_right (a ⊓ b)).trans
          ((OrderHomClass.mono (joinWith hR b) inf_le_right).trans_eq ihb)))
      (left_le_joinWith hR (a ⊓ b) (a ⊓ b)))
    (fun D hne hdir ih ↦ by
      refine le_antisymm ?_ (left_le_joinWith hR _ _)
      rw [(joinWith hR (Order.directedSup D hne hdir)).map_directedSup hne hdir]
      refine (Order.isLUB_directedSup (hne.image _) _).2 ?_; rintro _ ⟨d₂, hd₂, rfl⟩
      refine (scottContinuous_joinWith_left hR d₂ hne hdir
        (Order.isLUB_directedSup hne hdir)).2 ?_; rintro _ ⟨d₁, hd₁, rfl⟩
      obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hdir d₁ hd₁ d₂ hd₂
      exact ((joinWith_mono_left hR h₁₃ d₂).trans
        (OrderHomClass.mono (joinWith hR d₃) h₂₃)).trans
        ((ih d₃ hd₃).trans_le ((Order.isLUB_directedSup hne hdir).1 hd₃))) z

/-- Under `IsPreframeCongruenceStable R`, `PresentedPreframe R` carries a `Lattice` structure
extending its `SemilatticeInf` structure with binary join `joinWith hR`. -/
@[instance_reducible]
noncomputable def latticeOfStable {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R) :
    Lattice (PresentedPreframe R) where
  sup x y := joinWith hR x y
  le_sup_left := left_le_joinWith hR
  le_sup_right := right_le_joinWith hR
  sup_le _ _ z hxz hyz :=
    ((joinWith_mono_left hR hxz _).trans (OrderHomClass.mono (joinWith hR z) hyz)).trans_eq
      (joinWith_self hR z)

lemma gen_sup_ofStable {R : Set (PreframeRel G)} (hR : IsPreframeCongruenceStable R) (a b : G) :
    (latticeOfStable hR).sup (gen R a) (gen R b) = gen R (a ⊔ b) :=
  (joinWith_gen hR (gen R a) b).trans (shiftGen_gen hR b a)
/-- `BoundedOrder` structure on `PresentedPreframe R` with `⊥ = gen R ⊥`. -/
@[instance_reducible]
noncomputable def boundedOrderOfStable [OrderBot G] {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) : BoundedOrder (PresentedPreframe R) :=
  let _ : Lattice (PresentedPreframe R) := latticeOfStable hR
  { top := ⊤, le_top := fun _ ↦ le_top, bot := gen R ⊥
    bot_le := induction (P := fun z ↦ gen R ⊥ ≤ z)
      (fun _ ↦ monotone_gen R bot_le) le_top (fun _ _ iha ihb ↦ le_inf iha ihb)
      (fun _ hne hdir ih ↦ let ⟨d₀, hd₀⟩ := hne; (ih d₀ hd₀).trans
        ((Order.isLUB_directedSup hne hdir).1 hd₀)) }
/-- Finite suprema of elements of `𝒮` in `PresentedPreframe R`. -/
noncomputable def finJoins [OrderBot G] {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) (𝒮 : Set (PresentedPreframe R)) :
    Set (PresentedPreframe R) :=
  let _ : Lattice (PresentedPreframe R) := latticeOfStable hR
  let _ : BoundedOrder (PresentedPreframe R) := boundedOrderOfStable hR
  {x | ∃ s : Finset (PresentedPreframe R), (s : Set _) ⊆ 𝒮 ∧ s.sup id = x}
lemma finJoins_nonempty [OrderBot G] {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) (𝒮 : Set (PresentedPreframe R)) :
    (finJoins hR 𝒮).Nonempty := by
  let _ : Lattice (PresentedPreframe R) := latticeOfStable hR
  let _ : BoundedOrder (PresentedPreframe R) := boundedOrderOfStable hR
  exact ⟨gen R ⊥, ∅, by simp, rfl⟩

lemma finJoins_directedOn [OrderBot G] {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) (𝒮 : Set (PresentedPreframe R)) :
    DirectedOn (· ≤ ·) (finJoins hR 𝒮) := by
  classical
  let _ : Lattice (PresentedPreframe R) := latticeOfStable hR
  let _ : BoundedOrder (PresentedPreframe R) := boundedOrderOfStable hR
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
  exact ⟨(s₁ ∪ s₂).sup id,
    ⟨s₁ ∪ s₂, by rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂, rfl⟩,
    Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩

lemma isLUB_finJoins [OrderBot G] {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) (𝒮 : Set (PresentedPreframe R)) :
    IsLUB 𝒮 (Order.directedSup (finJoins hR 𝒮) (finJoins_nonempty hR 𝒮)
      (finJoins_directedOn hR 𝒮)) := by
  let _ : Lattice (PresentedPreframe R) := latticeOfStable hR
  let _ : BoundedOrder (PresentedPreframe R) := boundedOrderOfStable hR
  refine ⟨fun x hx ↦ (Order.isLUB_directedSup _ _).1
      ⟨{x}, by simp only [Finset.coe_singleton, Set.singleton_subset_iff, hx],
        Finset.sup_singleton⟩,
    fun b hb ↦ (Order.isLUB_directedSup _ _).2 fun _ ⟨s, hs, hEq⟩ ↦
      hEq ▸ Finset.sup_le fun x hx ↦ hb (hs hx)⟩

/-- Under `IsPreframeCongruenceStable R` on a join-semilattice with bottom `G`,
`PresentedPreframe R` carries a `CompleteLattice` structure. -/
@[instance_reducible]
noncomputable def completeLatticeOfStable [OrderBot G] {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) : CompleteLattice (PresentedPreframe R) :=
  { toLattice := latticeOfStable hR, top := ⊤, bot := gen R ⊥, le_top := fun _ ↦ le_top
    bot_le := (boundedOrderOfStable hR).bot_le
    sSup := fun 𝒮 ↦ Order.directedSup (finJoins hR 𝒮) (finJoins_nonempty hR 𝒮)
      (finJoins_directedOn hR 𝒮)
    sInf := fun 𝒮 ↦ Order.directedSup (finJoins hR {b | ∀ a ∈ 𝒮, b ≤ a})
      (finJoins_nonempty hR _) (finJoins_directedOn hR _)
    isLUB_sSup := isLUB_finJoins hR
    isGLB_sInf := fun 𝒮 ↦
      ⟨fun x hx ↦ (isLUB_finJoins hR {b | ∀ a ∈ 𝒮, b ≤ a}).2 fun _ hb ↦ hb x hx,
       fun _ hb ↦ (isLUB_finJoins hR {b | ∀ a ∈ 𝒮, b ≤ a}).1 hb⟩ }

/-- Under `IsPreframeCongruenceStable R` on a join-semilattice with bottom `G`,
`PresentedPreframe R` carries an `Order.Frame` structure. -/
@[instance_reducible]
noncomputable def frameOfStable [OrderBot G] {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) : Order.Frame (PresentedPreframe R) := by
  classical
  let _ : CompleteLattice (PresentedPreframe R) := completeLatticeOfStable hR
  refine @Order.Frame.ofMinimalAxioms (PresentedPreframe R) (completeLatticeOfStable hR)
    { inf_sSup_le_iSup_inf := fun u 𝒮 ↦ ?_ }
  rw [(isLUB_sSup 𝒮).unique (isLUB_finJoins hR 𝒮), Order.inf_directedSup_eq]
  refine (Order.isLUB_directedSup _ _).2 ?_
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩; revert hs
  refine Finset.induction_on s (fun _ ↦ by simp) fun a t _ iht hs ↦ ?_
  rw [Finset.coe_insert, Set.insert_subset_iff] at hs; simp only [Finset.sup_insert, id_eq]
  have hsup_inf : ∀ x y z : PresentedPreframe R, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) :=
    fun x y z ↦ map_inf (joinWith hR x) y z
  have h1 : u ⊓ (a ⊔ t.sup id) ≤ (u ⊓ a) ⊔ t.sup id := by
    calc u ⊓ (a ⊔ t.sup id)
      _ ≤ (u ⊔ t.sup id) ⊓ (a ⊔ t.sup id) := inf_le_inf_right _ le_sup_left
      _ = (u ⊓ a) ⊔ t.sup id := by rw [sup_comm u, sup_comm a, ← hsup_inf, sup_comm]
  have hdistrib : u ⊓ (a ⊔ t.sup id) = (u ⊓ a) ⊔ (u ⊓ t.sup id) := by
    refine le_antisymm ?_ le_inf_sup
    calc u ⊓ (a ⊔ t.sup id)
      _ = u ⊓ ((u ⊓ a) ⊔ t.sup id) := le_antisymm (le_inf inf_le_left h1)
          (inf_le_inf_left u (sup_le_sup_right inf_le_right _))
      _ ≤ ((u ⊓ a) ⊔ u) ⊓ ((u ⊓ a) ⊔ t.sup id) :=
          le_inf (le_sup_of_le_right inf_le_left) inf_le_right
      _ = (u ⊓ a) ⊔ (u ⊓ t.sup id) := (hsup_inf (u ⊓ a) u (t.sup id)).symm
  rw [hdistrib]; exact sup_le (le_biSup (fun v ↦ u ⊓ v) hs.1) (iht hs.2)

end PresentedPreframe
end JoinStability

/-! ### Johnstone's Preframe Coverage Theorem -/

section Coverage
variable {G : Type u} [SemilatticeSup G] [OrderBot G]

/-- `PresentedPreframe.gen R` satisfies `supBotFrameRels G ∪ PreframeRel.toFrameRels R` in the
frame `PresentedPreframe.frameOfStable hR`. -/
theorem allHold_gen_prefrmCoverage {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) :
    @FrameRel.AllHold G (PresentedPreframe R)
      (PresentedPreframe.frameOfStable hR).toCompleteLattice
      (PresentedPreframe.gen R) (supBotFrameRels G ∪ PreframeRel.toFrameRels R) := by
  let _ : CompleteLattice (PresentedPreframe R) :=
    (PresentedPreframe.frameOfStable hR).toCompleteLattice
  rw [FrameRel.allHold_union, FrameRel.allHold_supBotFrameRels_iff,
    PreframeRel.allHold_toFrameRels_iff]
  refine ⟨⟨rfl, fun a b ↦ ?_⟩, PresentedPreframe.allHold_gen R⟩
  change PresentedPreframe.gen R (a ⊔ b) =
    (PresentedPreframe.latticeOfStable hR).sup (PresentedPreframe.gen R a)
      (PresentedPreframe.gen R b)
  exact (PresentedPreframe.gen_sup_ofStable hR a b).symm

private lemma sup_sSup_eq_of_nonempty {L : Type*} [CompleteLattice L] (a : L) {D : Set L}
    (hne : D.Nonempty) : a ⊔ sSup D = sSup ((fun d ↦ a ⊔ d) '' D) :=
  le_antisymm
    (sup_le (let ⟨d₀, hd₀⟩ := hne; le_sup_left.trans (le_sSup ⟨d₀, hd₀, rfl⟩))
      (sSup_le fun d hd ↦ le_sup_right.trans (le_sSup ⟨d, hd, rfl⟩)))
    (sSup_le fun _ ⟨_, hd, hEq⟩ ↦ hEq ▸ sup_le_sup_left (le_sSup hd) a)

private lemma sSup_sup_eq_of_nonempty {L : Type*} [CompleteLattice L] {D : Set L}
    (hne : D.Nonempty) (b : L) : sSup D ⊔ b = sSup ((fun d ↦ d ⊔ b) '' D) := by
  rw [sup_comm, sup_sSup_eq_of_nonempty b hne]; congr 1; ext x
  simp only [Set.mem_image, sup_comm]

theorem supBotFrame_subpreframe_eq_univ {R : Set (PreframeRel G)} :
    ∀ x : PresentedFrame (supBotFrameRels G ∪ PreframeRel.toFrameRels R),
      x ∈ ⋂₀ {S : Set (PresentedFrame (supBotFrameRels G ∪ PreframeRel.toFrameRels R)) |
        (∀ g : G, PresentedFrame.gen _ g ∈ S) ∧ (⊤ : PresentedFrame _) ∈ S ∧
        (∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S) ∧
        (∀ (D : Set (PresentedFrame _)) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
          D ⊆ S → Order.directedSup D hne hdir ∈ S)} := by
  classical
  set R_frm := supBotFrameRels G ∪ PreframeRel.toFrameRels R
  let C : Set (PresentedFrame R_frm) := ⋂₀ {S : Set (PresentedFrame R_frm) |
    (∀ g : G, PresentedFrame.gen R_frm g ∈ S) ∧ (⊤ : PresentedFrame R_frm) ∈ S ∧
    (∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S) ∧
    (∀ (D : Set (PresentedFrame R_frm)) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
      D ⊆ S → Order.directedSup D hne hdir ∈ S)}
  have hgenC : ∀ g : G, PresentedFrame.gen R_frm g ∈ C := fun g _ hS ↦ hS.1 g
  have htopC : (⊤ : PresentedFrame R_frm) ∈ C := fun _ hS ↦ hS.2.1
  have hinfC : ∀ {a b : PresentedFrame R_frm}, a ∈ C → b ∈ C → a ⊓ b ∈ C :=
    fun ha hb _ hS ↦ hS.2.2.1 _ (ha _ hS) _ (hb _ hS)
  have hdirC : ∀ (D : Set (PresentedFrame R_frm)) (hne : D.Nonempty)
      (hdir : DirectedOn (· ≤ ·) D), D ⊆ C → Order.directedSup D hne hdir ∈ C :=
    fun D hne hdir hD _ hS ↦ hS.2.2.2 D hne hdir fun d hd ↦ hD hd _ hS
  obtain ⟨hfbot, hfsup⟩ := FrameRel.allHold_supBotFrameRels_iff.mp
    ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_left)
  have hbotC : (⊥ : PresentedFrame R_frm) ∈ C := hfbot ▸ hgenC ⊥
  have hgen_supC : ∀ (g : G) {y : PresentedFrame R_frm}, y ∈ C →
      PresentedFrame.gen R_frm g ⊔ y ∈ C := fun g {y} hy ↦
    hy {z : PresentedFrame R_frm | PresentedFrame.gen R_frm g ⊔ z ∈ C}
      ⟨fun g' ↦ by change PresentedFrame.gen R_frm g ⊔ _ ∈ C; rw [← hfsup g g']; exact hgenC _,
       by change PresentedFrame.gen R_frm g ⊔ ⊤ ∈ C; rw [sup_top_eq]; exact htopC,
       fun a ha b hb ↦ by
         change PresentedFrame.gen R_frm g ⊔ (a ⊓ b) ∈ C; rw [sup_inf_left]; exact hinfC ha hb,
       fun D hne hdir hD ↦ by
         change PresentedFrame.gen R_frm g ⊔ Order.directedSup D hne hdir ∈ C
         have hdir' : DirectedOn (· ≤ ·) ((fun d ↦ PresentedFrame.gen R_frm g ⊔ d) '' D) :=
           directedOn_image.mpr (hdir.mono fun _ _ h ↦ sup_le_sup_left h _)
         rw [(Order.isLUB_directedSup hne hdir).unique (isLUB_sSup D),
           sup_sSup_eq_of_nonempty _ hne,
           (isLUB_sSup ((fun d ↦ PresentedFrame.gen R_frm g ⊔ d) '' D)).unique
             (Order.isLUB_directedSup (hne.image _) hdir')]
         exact hdirC _ (hne.image _) hdir' (by rintro _ ⟨d, hd, rfl⟩; exact hD hd)⟩
  have hsupC : ∀ {x y : PresentedFrame R_frm}, x ∈ C → y ∈ C → x ⊔ y ∈ C := fun {x y} hx hy ↦
    hx {z : PresentedFrame R_frm | z ⊔ y ∈ C}
      ⟨fun g ↦ hgen_supC g hy, by change ⊤ ⊔ y ∈ C; rw [top_sup_eq]; exact htopC,
       fun a ha b hb ↦ by change (a ⊓ b) ⊔ y ∈ C; rw [sup_inf_right]; exact hinfC ha hb,
       fun D hne hdir hD ↦ by
         change Order.directedSup D hne hdir ⊔ y ∈ C
         have hdir' : DirectedOn (· ≤ ·) ((fun d ↦ d ⊔ y) '' D) :=
           directedOn_image.mpr (hdir.mono fun _ _ h ↦ sup_le_sup_right h _)
         rw [(Order.isLUB_directedSup hne hdir).unique (isLUB_sSup D),
           sSup_sup_eq_of_nonempty hne _,
           (isLUB_sSup ((fun d ↦ d ⊔ y) '' D)).unique
             (Order.isLUB_directedSup (hne.image _) hdir')]
         exact hdirC _ (hne.image _) hdir' (by rintro _ ⟨d, hd, rfl⟩; exact hD hd)⟩
  have hsSupC : ∀ (U : Set (PresentedFrame R_frm)), U ⊆ C → sSup U ∈ C := by
    intro U hU
    let D : Set (PresentedFrame R_frm) :=
      {z | ∃ s : Finset (PresentedFrame R_frm), (s : Set _) ⊆ U ∧ s.sup id = z}
    have hne : D.Nonempty := ⟨⊥, ∅, by simp, rfl⟩
    have hdir : DirectedOn (· ≤ ·) D := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      refine ⟨(s₁ ∪ s₂).sup id, ⟨s₁ ∪ s₂, ?_, rfl⟩,
        Finset.sup_mono Finset.subset_union_left, Finset.sup_mono Finset.subset_union_right⟩
      rw [Finset.coe_union]; exact Set.union_subset hs₁ hs₂
    have hlub : IsLUB D (sSup U) :=
      ⟨by rintro _ ⟨s, hs, rfl⟩; exact Finset.sup_le fun u hu ↦ le_sSup (hs hu),
       fun _ hb ↦ sSup_le fun u hu ↦
         hb ⟨{u}, by simp only [Finset.coe_singleton, Set.singleton_subset_iff, hu],
           Finset.sup_singleton⟩⟩
    rw [hlub.unique (Order.isLUB_directedSup hne hdir)]; refine hdirC D hne hdir ?_
    rintro _ ⟨s, hs, rfl⟩; revert hs
    refine Finset.induction_on s (fun _ ↦ hbotC) fun a t _ iht hs ↦ ?_
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    simp only [Finset.sup_insert, id_eq]; exact hsupC (hU hs.1) (iht hs.2)
  intro x
  have hI : (x.1 : LowerSet (FreeInfWord G)) =
      ⨆ w ∈ (x.1 : Set (FreeInfWord G)), LowerSet.Iic w :=
    SetLike.ext fun u ↦ by
      rw [LowerSet.mem_iSup₂_iff]
      exact ⟨fun hu ↦ ⟨u, hu, LowerSet.mem_Iic_iff.mpr le_rfl⟩,
        fun ⟨_, hw, huw⟩ ↦ x.1.lower (LowerSet.mem_Iic_iff.mp huw) hw⟩
  have hIic : ∀ w : FreeInfWord G, LowerSet.Iic w = w.ofDual.toFinset.inf freeFrameGen := fun w ↦
    SetLike.ext fun u ↦ by
      rw [Finset.inf_eq_iInf, LowerSet.mem_Iic_iff, LowerSet.mem_iInf_iff]
      refine ⟨fun h g ↦ LowerSet.mem_iInf_iff.mpr fun hg ↦ ?_, fun h g hg ↦ ?_⟩
      · rw [freeFrameGen_def, LowerSet.mem_Iic_iff]
        exact FreeSemilatSup.singleton_le_iff.mpr (h (FreeSemilatSup.mem_toFinset.mp hg))
      · have hu := LowerSet.mem_iInf_iff.mp (h g)
          (FreeSemilatSup.mem_toFinset.mpr (hg : g ∈ w.ofDual))
        rw [freeFrameGen_def, LowerSet.mem_Iic_iff] at hu
        exact FreeSemilatSup.singleton_le_iff.mp hu
  have hmap : ∀ w : FreeInfWord G, w.ofDual.toFinset.inf (PresentedFrame.gen R_frm) =
      PresentedFrame.quotientHom R_frm (LowerSet.Iic w) := fun w ↦ by
    rw [hIic w, map_finset_inf (PresentedFrame.quotientHom R_frm)]; rfl
  have hx_repr : x = sSup {z | ∃ w ∈ (x.1 : Set (FreeInfWord G)),
      w.ofDual.toFinset.inf (PresentedFrame.gen R_frm) = z} :=
    le_antisymm
      (calc x = PresentedFrame.quotientHom R_frm x.1 :=
            ((quotientSublocale (presentedFramePairs R_frm)).giRestrict.l_u_eq x).symm
        _ = ⨆ w ∈ (x.1 : Set (FreeInfWord G)),
              PresentedFrame.quotientHom R_frm (LowerSet.Iic w) := by
            conv_lhs => rw [hI]; simp only [map_iSup]
        _ ≤ sSup {z | ∃ w ∈ (x.1 : Set (FreeInfWord G)),
              w.ofDual.toFinset.inf (PresentedFrame.gen R_frm) = z} :=
            iSup₂_le fun w hw ↦ le_sSup ⟨w, hw, hmap w⟩)
      (sSup_le <| by
        rintro _ ⟨w, hw, rfl⟩; rw [hmap w]
        exact ((quotientSublocale (presentedFramePairs R_frm)).giRestrict.l_u_eq x) ▸
          OrderHomClass.mono (PresentedFrame.quotientHom R_frm)
            (fun _ hu ↦ x.1.lower (LowerSet.mem_Iic_iff.mp hu) hw))
  rw [hx_repr]; refine hsSupC _ ?_; rintro _ ⟨w, _, rfl⟩
  refine Finset.induction_on w.ofDual.toFinset htopC fun g t _ iht ↦ ?_
  simp only [Finset.inf_insert]; exact hinfC (hgenC g) iht

/-- Congruence-stable **Johnstone Preframe Coverage Theorem**: for a join-semilattice with bottom
`G` and a congruence-stable preframe relation set `R`, the frame presented by
`supBotFrameRels G ∪ PreframeRel.toFrameRels R` is order-isomorphic to `PresentedPreframe R`. -/
noncomputable def prefrmCoverageOrderIsoOfStable {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) :
    PresentedFrame (supBotFrameRels G ∪ PreframeRel.toFrameRels R) ≃o PresentedPreframe R := by
  set R_frm := supBotFrameRels G ∪ PreframeRel.toFrameRels R
  let _ : CompleteLattice (PresentedPreframe R) :=
    (PresentedPreframe.frameOfStable hR).toCompleteLattice
  let φ : FrameHom (PresentedFrame R_frm) (PresentedPreframe R) :=
    @PresentedFrame.lift G (PresentedPreframe R) (PresentedPreframe.frameOfStable hR)
      R_frm (PresentedPreframe.gen R) (allHold_gen_prefrmCoverage hR)
  let ψ : PreframeHom (PresentedPreframe R) (PresentedFrame R_frm) :=
    PresentedPreframe.lift hR.1 (PresentedFrame.gen R_frm)
      ((PresentedFrame.allHold_gen R_frm).mono
        Set.subset_union_left).monotone_of_supBotFrameRels
      (PreframeRel.allHold_toFrameRels_iff.mp
        ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_right))
  have hφ_lub : ∀ (D : Set (PresentedFrame R_frm)) (hne : D.Nonempty)
      (hdir : DirectedOn (· ≤ ·) D), IsLUB (φ '' D) (φ (Order.directedSup D hne hdir)) := by
    intro D hne hdir
    rw [(Order.isLUB_directedSup hne hdir).unique (isLUB_sSup D), map_sSup]
    exact isLUB_sSup (φ '' D)
  refine OrderIso.ofHomInv { toFun := φ, monotone' := OrderHomClass.mono φ }
    { toFun := ψ, monotone' := OrderHomClass.mono ψ }
    (OrderHom.ext _ _ (funext fun y ↦ ?_)) (OrderHom.ext _ _ (funext fun x ↦ ?_))
  · let φ_pf : PreframeHom (PresentedFrame R_frm) (PresentedPreframe R) :=
      { toFun := φ, map_inf' := map_inf φ, map_top' := map_top φ
        scottContinuous' := fun D hne hdir a ha ↦ by
          rw [ha.unique (Order.isLUB_directedSup hne hdir)]; exact hφ_lub D hne hdir }
    exact DFunLike.congr_fun
      (PresentedPreframe.hom_ext (h₁ := φ_pf.comp ψ) (h₂ := PreframeHom.id _) fun g ↦ by
        change φ (ψ (PresentedPreframe.gen R g)) = PresentedPreframe.gen R g
        rw [PresentedPreframe.lift_gen]
        exact @PresentedFrame.lift_gen G (PresentedPreframe R)
          (PresentedPreframe.frameOfStable hR) R_frm (PresentedPreframe.gen R)
          (allHold_gen_prefrmCoverage hR) g) y
  · exact supBotFrame_subpreframe_eq_univ (R := R) x {z : PresentedFrame R_frm | ψ (φ z) = z}
      ⟨fun g ↦ by
         change ψ (φ (PresentedFrame.gen R_frm g)) = PresentedFrame.gen R_frm g
         rw [@PresentedFrame.lift_gen G (PresentedPreframe R)
           (PresentedPreframe.frameOfStable hR) R_frm (PresentedPreframe.gen R)
           (allHold_gen_prefrmCoverage hR) g]
         exact PresentedPreframe.lift_gen _ _ _ _ g,
       by change ψ (φ ⊤) = ⊤; rw [map_top φ, map_top],
       fun a ha b hb ↦ by
         change ψ (φ (a ⊓ b)) = a ⊓ b; rw [map_inf φ, map_inf]; exact congrArg₂ (· ⊓ ·) ha hb,
       fun D hne hdir hD ↦ by
         change ψ (φ (Order.directedSup D hne hdir)) = Order.directedSup D hne hdir
         have hψlub := ψ.scottContinuous (hne.image φ)
           (directedOn_image.mpr (hdir.mono fun _ _ h ↦ OrderHomClass.mono φ h))
           (hφ_lub D hne hdir)
         rw [← Set.image_comp] at hψlub
         have himg : (ψ ∘ φ) '' D = D := by
           ext z; simp only [Set.mem_image, Function.comp_apply]
           exact ⟨by rintro ⟨d, hd, rfl⟩; rwa [hD hd], fun hz ↦ ⟨z, hz, hD hz⟩⟩
         rw [himg] at hψlub; exact hψlub.unique (Order.isLUB_directedSup hne hdir)⟩

@[simp, grind =] theorem prefrmCoverageOrderIsoOfStable_gen {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) (g : G) :
    prefrmCoverageOrderIsoOfStable hR
      (PresentedFrame.gen (supBotFrameRels G ∪ PreframeRel.toFrameRels R) g) =
      PresentedPreframe.gen R g :=
  @PresentedFrame.lift_gen G (PresentedPreframe R) (PresentedPreframe.frameOfStable hR)
    (supBotFrameRels G ∪ PreframeRel.toFrameRels R) (PresentedPreframe.gen R)
    (allHold_gen_prefrmCoverage hR) g

@[simp, grind =] theorem prefrmCoverageOrderIsoOfStable_symm_gen {R : Set (PreframeRel G)}
    (hR : IsPreframeCongruenceStable R) (g : G) :
    (prefrmCoverageOrderIsoOfStable hR).symm (PresentedPreframe.gen R g) =
      PresentedFrame.gen (supBotFrameRels G ∪ PreframeRel.toFrameRels R) g :=
  PresentedPreframe.lift_gen hR.1
    (PresentedFrame.gen (supBotFrameRels G ∪ PreframeRel.toFrameRels R))
    ((PresentedFrame.allHold_gen _).mono Set.subset_union_left).monotone_of_supBotFrameRels
    (PreframeRel.allHold_toFrameRels_iff.mp
      ((PresentedFrame.allHold_gen _).mono Set.subset_union_right)) g

/-- **Johnstone's Preframe Coverage Theorem**: for a join-semilattice with bottom `G` and a
join-stable preframe relation set `R` (`IsPreframeTypeRel R`), the frame presented by
`supBotFrameRels G ∪ PreframeRel.toFrameRels R` is order-isomorphic to `PresentedPreframe R`. -/
noncomputable def prefrmCoverageOrderIso {R : Set (PreframeRel G)} (hR : IsPreframeTypeRel R) :
    PresentedFrame (supBotFrameRels G ∪ PreframeRel.toFrameRels R) ≃o PresentedPreframe R :=
  prefrmCoverageOrderIsoOfStable hR.isPreframeCongruenceStable
@[simp, grind =] theorem prefrmCoverageOrderIso_gen {R : Set (PreframeRel G)}
    (hR : IsPreframeTypeRel R) (g : G) :
    prefrmCoverageOrderIso hR
      (PresentedFrame.gen (supBotFrameRels G ∪ PreframeRel.toFrameRels R) g) =
      PresentedPreframe.gen R g :=
  prefrmCoverageOrderIsoOfStable_gen hR.isPreframeCongruenceStable g
@[simp, grind =] theorem prefrmCoverageOrderIso_symm_gen {R : Set (PreframeRel G)}
    (hR : IsPreframeTypeRel R) (g : G) :
    (prefrmCoverageOrderIso hR).symm (PresentedPreframe.gen R g) =
      PresentedFrame.gen (supBotFrameRels G ∪ PreframeRel.toFrameRels R) g :=
  prefrmCoverageOrderIsoOfStable_symm_gen hR.isPreframeCongruenceStable g
end Coverage

/-! ### `[Nontrivial]` hypothesis-sharpness counterexample on `Bool × Bool` -/
section Counterexample

/-- Non-join-stable singleton preframe relation `{({{(true, false)}}, {{(false, false)}})}` on the
nontrivial 4-element diamond join-semilattice `Bool × Bool`. -/
def nonJoinStablePreframeRels : Set (PreframeRel (Bool × Bool)) :=
  {({({(true, false)} : Finset (Bool × Bool))}, {({(false, false)} : Finset (Bool × Bool))})}

/-- Every relation in `nonJoinStablePreframeRels` has Smyth-directed sides. -/
theorem isDirected_nonJoinStablePreframeRels :
    ∀ r ∈ nonJoinStablePreframeRels, r.IsDirected := by
  have hsing : ∀ s : Finset (Bool × Bool), PreframeRel.IsSmythDirected {s} := fun s ↦
    ⟨⟨s, rfl⟩, fun a ha b hb ↦ by
      rw [Set.mem_singleton_iff] at ha hb; rw [ha, hb]
      exact ⟨s, rfl, fun c hc ↦ ⟨c, hc, le_rfl⟩, fun c hc ↦ ⟨c, hc, le_rfl⟩⟩⟩
  rintro r rfl; exact ⟨hsing _, hsing _⟩

/-- `nonJoinStablePreframeRels` fails `IsPreframeTypeRel` because translating by `(false, true)`
sends `({{(true, false)}}, {{(false, false)}})` to `({{(true, true)}}, {{(false, true)}})`. -/
theorem not_isPreframeTypeRel_nonJoinStablePreframeRels :
    ¬ IsPreframeTypeRel nonJoinStablePreframeRels := by
  intro h
  have hmem := h.2 _ (Set.mem_singleton _) (false, true)
  rw [PreframeRel.shiftSup_def, nonJoinStablePreframeRels, Set.mem_singleton_iff, Prod.mk.injEq,
    Set.image_singleton, Set.singleton_eq_singleton_iff] at hmem
  exact absurd hmem.1 (by decide)

private lemma isSubframe_bot_elem_top {L : Type*} [Order.Frame L] (a : L) :
    IsSubframe ({⊥, a, ⊤} : Set L) :=
  ⟨Or.inr (Or.inr rfl), by rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp,
   fun U hU ↦ by
     by_cases htop : (⊤ : L) ∈ U
     · rw [eq_top_iff.mpr (le_sSup htop)]; exact Or.inr (Or.inr rfl)
     · by_cases ha : a ∈ U
       · have hle : sSup U ≤ a := sSup_le fun u hu ↦ by
           rcases hU hu with rfl | rfl | rfl
           · exact bot_le
           · exact le_rfl
           · exact False.elim (htop hu)
         rw [le_antisymm hle (le_sSup ha)]; exact Or.inr (Or.inl rfl)
       · have hle : sSup U ≤ ⊥ := sSup_le fun u hu ↦ by
           rcases hU hu with rfl | rfl | rfl
           · exact le_rfl
           · exact False.elim (ha hu)
           · exact False.elim (htop hu)
         rw [le_bot_iff.mp hle]; exact Or.inl rfl⟩

private lemma eq_bot_or_gen_or_top_nonJoinStable :
    ∀ x : PresentedFrame
      (supBotFrameRels (Bool × Bool) ∪ PreframeRel.toFrameRels nonJoinStablePreframeRels),
      x = ⊥ ∨ x = PresentedFrame.gen _ (false, true) ∨ x = ⊤ := by
  set R_frm := supBotFrameRels (Bool × Bool) ∪ PreframeRel.toFrameRels nonJoinStablePreframeRels
  intro x; set a := PresentedFrame.gen R_frm (false, true)
  let S : Subframe (PresentedFrame R_frm) := Subframe.ofSet {⊥, a, ⊤} (isSubframe_bot_elem_top a)
  have hbot_sup := FrameRel.allHold_supBotFrameRels_iff.mp
    ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_left)
  have hrel : PreframeRel.AllHold (PresentedFrame.gen R_frm) nonJoinStablePreframeRels :=
    PreframeRel.allHold_toFrameRels_iff.mp
      ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_right)
  rw [nonJoinStablePreframeRels, PreframeRel.allHold_singleton,
    PreframeRel.holds_iff_iSup_le] at hrel
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Finset.inf_singleton] at hrel
  have h10 : PresentedFrame.gen R_frm (true, false) = ⊥ := le_bot_iff.mp (hbot_sup.1 ▸ hrel)
  have h11 : PresentedFrame.gen R_frm (true, true) = a := by
    have hjoin : ((true, false) : Bool × Bool) ⊔ (false, true) = (true, true) := rfl
    rw [← hjoin, hbot_sup.2, h10, bot_sup_eq]
  have hmem : ∀ p : Bool × Bool, PresentedFrame.gen R_frm p ∈ S := fun ⟨b₁, b₂⟩ ↦ by
    cases b₁ <;> cases b₂
    · change PresentedFrame.gen R_frm ⊥ ∈ S; rw [hbot_sup.1]; exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rw [h10]; exact Or.inl rfl
    · rw [h11]; exact Or.inr (Or.inl rfl)
  let gS : Bool × Bool → S := fun p ↦ ⟨PresentedFrame.gen R_frm p, hmem p⟩
  have hgS : FrameRel.AllHold gS R_frm := by
    rw [FrameRel.allHold_union, FrameRel.allHold_supBotFrameRels_iff,
      PreframeRel.allHold_toFrameRels_iff]
    refine ⟨⟨Subtype.ext hbot_sup.1, fun p q ↦ Subtype.ext (hbot_sup.2 p q)⟩, ?_⟩
    rw [nonJoinStablePreframeRels, PreframeRel.allHold_singleton, PreframeRel.holds_iff_iSup_le]
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Finset.inf_singleton,
      ← Subtype.coe_le_coe]
    exact hrel
  have hid : S.subtype.comp (PresentedFrame.lift gS hgS) = FrameHom.id _ :=
    PresentedFrame.hom_ext fun p ↦ by simp [gS]
  have hx : S.subtype (PresentedFrame.lift gS hgS x) = x := DFunLike.congr_fun hid x
  exact hx ▸ (PresentedFrame.lift gS hgS x).2

private def witnessMapNonJoinStable : Bool × Bool → Fin 4
  | (false, false) => 0 | (true, false) => 0 | (false, true) => 1 | (true, true) => 2
private noncomputable def evalWitnessNonJoinStable :
    PreframeHom (PresentedPreframe nonJoinStablePreframeRels) (Fin 4) :=
  PresentedPreframe.lift isDirected_nonJoinStablePreframeRels witnessMapNonJoinStable
    (fun a b ↦ by revert a b; decide)
    (by
      rw [nonJoinStablePreframeRels, PreframeRel.allHold_singleton, PreframeRel.holds_iff_iSup_le]
      simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Finset.inf_singleton]; decide)
private lemma evalWitnessNonJoinStable_gen (p : Bool × Bool) :
    evalWitnessNonJoinStable (PresentedPreframe.gen nonJoinStablePreframeRels p) =
      witnessMapNonJoinStable p := PresentedPreframe.lift_gen _ _ _ _ p

/-- Both `PresentedFrame` and `PresentedPreframe` for `nonJoinStablePreframeRels` are nontrivial,
yet no order isomorphism exists between them (they have cardinalities `3` and `≥ 4` respectively),
witnessing sharpness of `IsPreframeTypeRel` and `IsPreframeCongruenceStable` in Johnstone's
Preframe Coverage Theorem. -/
theorem isEmpty_presentedFrame_orderIso_presentedPreframe_nonJoinStablePreframeRels :
    IsEmpty (PresentedFrame
      (supBotFrameRels (Bool × Bool) ∪ PreframeRel.toFrameRels nonJoinStablePreframeRels) ≃o
        PresentedPreframe nonJoinStablePreframeRels) := by
  refine ⟨fun e ↦ ?_⟩
  let u₀ := PresentedPreframe.gen nonJoinStablePreframeRels (false, false)
  let u₁ := PresentedPreframe.gen nonJoinStablePreframeRels (false, true)
  let u₂ := PresentedPreframe.gen nonJoinStablePreframeRels (true, true)
  let u₃ : PresentedPreframe nonJoinStablePreframeRels := ⊤
  have hne : ∀ {x y : PresentedPreframe nonJoinStablePreframeRels},
      evalWitnessNonJoinStable x ≠ evalWitnessNonJoinStable y → x ≠ y :=
    fun hxy h ↦ hxy (congrArg evalWitnessNonJoinStable h)
  have h01 : u₀ < u₁ := lt_of_le_of_ne
    (PresentedPreframe.monotone_gen nonJoinStablePreframeRels ⟨le_rfl, Bool.false_le true⟩)
    (hne (by dsimp [u₀, u₁]; rw [evalWitnessNonJoinStable_gen, evalWitnessNonJoinStable_gen]
             decide))
  have h12 : u₁ < u₂ := lt_of_le_of_ne
    (PresentedPreframe.monotone_gen nonJoinStablePreframeRels ⟨Bool.false_le true, le_rfl⟩)
    (hne (by dsimp [u₁, u₂]; rw [evalWitnessNonJoinStable_gen, evalWitnessNonJoinStable_gen]
             decide))
  have h23 : u₂ < u₃ := lt_of_le_of_ne le_top
    (hne (by dsimp [u₂, u₃]; rw [evalWitnessNonJoinStable_gen, map_top]; decide))
  rcases eq_bot_or_gen_or_top_nonJoinStable (e.symm u₁) with h₁ | h₁ | h₁
  · exact not_lt_bot (h₁ ▸ e.symm.strictMono h01)
  · rcases eq_bot_or_gen_or_top_nonJoinStable (e.symm u₂) with h₂ | h₂ | h₂
    · exact not_lt_bot (h₂ ▸ e.symm.strictMono h12)
    · exact (e.symm.strictMono h12).ne (h₁.trans h₂.symm)
    · exact not_top_lt (h₂ ▸ e.symm.strictMono h23)
  · exact not_top_lt (h₁ ▸ e.symm.strictMono h12)

/-- `nonJoinStablePreframeRels` also fails `IsPreframeCongruenceStable`. -/
theorem not_isPreframeCongruenceStable_nonJoinStablePreframeRels :
    ¬ IsPreframeCongruenceStable nonJoinStablePreframeRels :=
  fun h ↦ isEmpty_presentedFrame_orderIso_presentedPreframe_nonJoinStablePreframeRels.false
    (prefrmCoverageOrderIsoOfStable h)

/-- `PresentedFrame` for `nonJoinStablePreframeRels` is `[Nontrivial]`. -/
instance instNontrivialPresentedFrameNonJoinStablePreframeRels :
    Nontrivial (PresentedFrame
      (supBotFrameRels (Bool × Bool) ∪ PreframeRel.toFrameRels nonJoinStablePreframeRels)) := by
  have hf : FrameRel.AllHold (fun p : Bool × Bool ↦ p.2)
      (supBotFrameRels (Bool × Bool) ∪ PreframeRel.toFrameRels nonJoinStablePreframeRels) := by
    rw [FrameRel.allHold_union, FrameRel.allHold_supBotFrameRels_iff,
      PreframeRel.allHold_toFrameRels_iff]
    refine ⟨⟨rfl, fun _ _ ↦ rfl⟩, ?_⟩
    rw [nonJoinStablePreframeRels, PreframeRel.allHold_singleton, PreframeRel.holds_iff_iSup_le]
    simp
  let ψ := PresentedFrame.lift (fun p : Bool × Bool ↦ p.2) hf
  exact ⟨⟨⊥, ⊤, fun h ↦ Bool.false_ne_true
    ((map_bot ψ).symm.trans ((congrArg ψ h).trans (map_top ψ)))⟩⟩

/-- `PresentedPreframe nonJoinStablePreframeRels` is `[Nontrivial]`. -/
instance instNontrivialPresentedPreframeNonJoinStablePreframeRels :
    Nontrivial (PresentedPreframe nonJoinStablePreframeRels) :=
  ⟨⟨PresentedPreframe.gen nonJoinStablePreframeRels (false, false), ⊤, fun h ↦ by
    have hEq := congrArg evalWitnessNonJoinStable h
    rw [evalWitnessNonJoinStable_gen, map_top] at hEq; exact absurd hEq (by decide)⟩⟩
end Counterexample
end Order
