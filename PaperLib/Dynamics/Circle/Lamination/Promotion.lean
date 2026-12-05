module

public import PaperLib.Dynamics.Circle.Lamination.Geodesic

import PaperLib.Topology.Constructions.Sym.Sym2

/-!
# Chords in Gaps, Calegari's Lamination Promotion Theorem, and Concrete Witnesses

This module develops chords in gaps of monotone circle maps (`Order.Circular.IsChordInGap`,
`Order.Circular.gapChordSet`), proves openness of linked pairs and closedness of unlinked pairs in
`Symm2 S × Symm2 S` whenever open circular intervals `Set.cIoo` are open
(`Order.Circular.isOpen_areLinked_prod`, `Order.Circular.isClosed_unlinkedPairs`), establishes
closure stability of pairwise unlinked sets and Calegari's Lamination Promotion Theorem
(`Order.Circular.isCircleLamination_closure`,
`Order.Circular.isCircleLamination_closure_iUnion_of_coreInGap`), proves compatibility lemmas for
convex hull boundaries under subset inclusion and arc separation, and provides concrete finite and
real witnesses on `Fin 4`, `Fin 8`, `AddCircle (2 * Real.pi)`, and `ℝ`.

## Main declarations

- `Order.Circular.areUnlinked_of_mem_carrier_of_notMem_interiorSet`,
  `Order.Circular.IsChordInGap`, `Order.Circular.gapChordSet`,
  `Order.Circular.isChordInGap_endpointPair_of_isGap`,
  `Order.Circular.areUnlinked_of_isChordInGap_of_coreInGap`,
  `Order.Circular.isPairwiseUnlinked_iUnion_of_coreInGap`: chords in gaps and pairwise unlinkedness
  under core-in-gap compatibility.
- `Order.Circular.isOpen_areLinked_prod`, `Order.Circular.isClosed_unlinkedPairs`,
  `Order.Circular.isPairwiseUnlinked_closure`, `Order.Circular.isCircleLamination_closure`,
  `Order.Circular.isCircleLamination_closure_iUnion_of_coreInGap`: topological closedness of
  unlinkedness and Calegari's Lamination Promotion Theorem.
- `Order.Circular.areUnlinked_of_mem_convexHullBoundary_of_closure_subset`,
  `Order.Circular.isPairwiseUnlinked_union_convexHullBoundary_of_subset`,
  `Order.Circular.areUnlinked_of_mem_convexHullBoundary_of_subset_carrier_of_disjoint_closure`,
  `Order.Circular.areUnlinked_of_mem_convexHullBoundary_of_subset_carrier`: convex hull boundary
  compatibility under subset and arc separation.
- `Order.Circular.fin4Pair02`, `Order.Circular.fin4Pair13`, `Order.Circular.fin4Pair01`,
  `Order.Circular.fin4Pair23`, `Order.Circular.fin8Pair16`, `Order.Circular.fin8Pair25`,
  `Order.Circular.realPair01`, `Order.Circular.realPair23`: concrete witnesses on `Fin 4`, `Fin 8`,
  and `ℝ`.
-/

@[expose] public section

namespace Order.Circular
open scoped PaperLib.Sym2
section ChordsInGapsAndCalegariPromotion
variable {S : Type*}

private lemma sbtw_of_btw_of_sbtw_of_ne [CircularOrder S] {a x u b : S} (hab : a ≠ b)
    (haxb : btw a x b) (hxub : sbtw x u b) : sbtw a u b :=
  (eq_or_ne a x).elim (fun h ↦ h ▸ hxub) fun hax ↦
    (eq_or_ne x b).elim (fun h ↦ (sbtw_irrefl_left_right (h ▸ hxub)).elim) fun hxb ↦
      (sbtw_iff_btw_and_ne.mpr ⟨haxb, hax, hxb, hab.symm⟩).trans_left hxub

private lemma cIoo_subset_cIoo_or_symm_of_mem_cIcc [CircularOrder S] {a b x y : S} (hab : a ≠ b)
    (hx : x ∈ Set.cIcc a b) (hy : y ∈ Set.cIcc a b) :
    Set.cIoo x y ⊆ Set.cIoo a b ∨ Set.cIoo y x ⊆ Set.cIoo a b := by
  rw [Set.mem_cIcc] at hx hy; rcases eq_or_ne x y with rfl | hxy
  · exact Or.inl fun _ hu ↦ (sbtw_irrefl_left_right hu).elim
  · rcases eq_or_ne y b with rfl | hyb
    · exact Or.inl fun _ hu ↦ sbtw_of_btw_of_sbtw_of_ne hab hx hu
    · rcases eq_or_ne x b with rfl | hxb
      · exact Or.inr fun _ hu ↦ sbtw_of_btw_of_sbtw_of_ne hab hy hu
      · exact (btw_total x y b).imp
          (fun hxyb _ hu ↦ sbtw_of_btw_of_sbtw_of_ne hab hx
            (hu.trans_right (sbtw_iff_btw_and_ne.mpr ⟨hxyb, hxy, hyb, hxb.symm⟩)))
          (fun hbyx _ hu ↦ sbtw_of_btw_of_sbtw_of_ne hab hy
            (hu.trans_right (sbtw_iff_btw_and_ne.mpr ⟨hbyx, hyb.symm, hxy.symm, hxb⟩).cyclic_left))

/-- A pair `d₁` in `G.carrier` and a pair `d₂` avoiding `G.interiorSet` are unlinked. -/
theorem areUnlinked_of_mem_carrier_of_notMem_interiorSet [CircularOrder S] {G : ClosedArc S}
    {d₁ d₂ : Symm2 S} (hd₁ : ∀ x ∈ (d₁ : Sym2 S), x ∈ G.carrier)
    (hd₂ : ∀ y ∈ (d₂ : Sym2 S), y ∉ G.interiorSet) : AreUnlinked d₁ d₂ := by
  rcases Symm2.exists_mkOfNe d₁ with ⟨x, y, hxy, rfl⟩
  rcases Symm2.exists_mkOfNe d₂ with ⟨z, w, hzw, rfl⟩
  have hx := hd₁ x (Sym2.mem_mk_left x y); have hy := hd₁ y (Sym2.mem_mk_right x y)
  have hz := hd₂ z (Sym2.mem_mk_left z w); have hw := hd₂ w (Sym2.mem_mk_right z w)
  have hprop : G.IsProper := ClosedArc.not_isSingleton_iff_isProper.mp fun hsing ↦ hxy <|
    (Set.mem_singleton_iff.mp (G.carrier_eq_singleton_of_isSingleton hsing ▸ hx)).trans
      (Set.mem_singleton_iff.mp (G.carrier_eq_singleton_of_isSingleton hsing ▸ hy)).symm
  rw [ClosedArc.carrier_eq_cIcc_of_isProper hprop] at hx hy
  rw [ClosedArc.mem_interiorSet_iff, ← Set.mem_cIoo] at hz hw
  rw [areUnlinked_iff_areUnlinkedSide, areUnlinkedSide_mkOfNe_iff_notMem_cIoo]
  exact (cIoo_subset_cIoo_or_symm_of_mem_cIcc (G.isProper_iff.mp hprop) hx hy).symm.imp
    (fun hsub ↦ ⟨fun h ↦ hz (hsub h), fun h ↦ hw (hsub h)⟩)
    (fun hsub ↦ ⟨fun h ↦ hz (hsub h), fun h ↦ hw (hsub h)⟩)

/-- Chord in a gap `g` of `f`: `f.IsGap g` and endpoints of `d` belong to `f.core ∩ g.carrier`. -/
def IsChordInGap [CircularOrder S] {L : Type*} [CircularOrder L] (f : MonotoneCircleMap S L)
    (g : ClosedArc S) (d : Symm2 S) : Prop :=
  f.IsGap g ∧ ∀ x ∈ (d : Sym2 S), x ∈ f.core ∧ x ∈ g.carrier

/-- Definitional equality for `IsChordInGap`. -/
lemma isChordInGap_def [CircularOrder S] {L : Type*} [CircularOrder L] (f : MonotoneCircleMap S L)
    (g : ClosedArc S) (d : Symm2 S) :
    IsChordInGap f g d = (f.IsGap g ∧ ∀ x ∈ (d : Sym2 S), x ∈ f.core ∧ x ∈ g.carrier) := rfl

/-- Equivalence unfolding `IsChordInGap` via `f.IsGap g` and endpoints in `f.core ∩ |g|`. -/
@[simp, grind =] lemma isChordInGap_iff [CircularOrder S] {L : Type*} [CircularOrder L]
    {f : MonotoneCircleMap S L} {g : ClosedArc S} {d : Symm2 S} :
    IsChordInGap f g d ↔ f.IsGap g ∧ ∀ x ∈ (d : Sym2 S), x ∈ f.core ∧ x ∈ g.carrier := Iff.rfl

/-- Set `𝒞_gap(f) ⊆ Symm2 S` of all chords in gaps of `f : MonotoneCircleMap S L`. -/
def gapChordSet [CircularOrder S] {L : Type*} [CircularOrder L] (f : MonotoneCircleMap S L) :
    Set (Symm2 S) := { d : Symm2 S | ∃ g : ClosedArc S, IsChordInGap f g d }

/-- Definitional equality for `gapChordSet`. -/
lemma gapChordSet_def [CircularOrder S] {L : Type*} [CircularOrder L] (f : MonotoneCircleMap S L) :
    gapChordSet f = { d : Symm2 S | ∃ g : ClosedArc S, IsChordInGap f g d } := rfl

/-- Membership criterion for `gapChordSet f`. -/
@[simp, grind =] lemma mem_gapChordSet [CircularOrder S] {L : Type*} [CircularOrder L]
    (f : MonotoneCircleMap S L) (d : Symm2 S) :
    d ∈ gapChordSet f ↔ ∃ g : ClosedArc S, IsChordInGap f g d := Iff.rfl

/-- For every gap `g` of `f : MonotoneCircleMap S L`, `g.endpointPair` is a chord in `g`. -/
theorem isChordInGap_endpointPair_of_isGap [CircularOrder S] {L : Type*} [CircularOrder L]
    {f : MonotoneCircleMap S L} {g : ClosedArc S} (hg : f.IsGap g) :
    IsChordInGap f g (g.endpointPair (f.isGap_iff.mp hg).1) := by
  refine isChordInGap_iff.mpr ⟨hg, fun x hx ↦ ?_⟩
  rcases Sym2.mem_iff.mp (ClosedArc.coe_endpointPair (f.isGap_iff.mp hg).1 ▸ hx) with rfl | rfl
  exacts [⟨f.leftEndpoint_mem_core_of_isGap hg, g.leftEndpoint_mem_carrier⟩,
    ⟨f.rightEndpoint_mem_core_of_isGap hg, g.rightEndpoint_mem_carrier⟩]

/-- Chords in gaps of `f₁` and `f₂` are unlinked whenever `f₂.CoreInGap f₁`. -/
theorem areUnlinked_of_isChordInGap_of_coreInGap [CircularOrder S] {L₁ L₂ : Type*}
    [CircularOrder L₁] [CircularOrder L₂] {f₁ : MonotoneCircleMap S L₁}
    {f₂ : MonotoneCircleMap S L₂} {g₁ g₂ : ClosedArc S} {d₁ d₂ : Symm2 S}
    (hcore : f₂.CoreInGap f₁) (hd₁ : IsChordInGap f₁ g₁ d₁) (hd₂ : IsChordInGap f₂ g₂ d₂) :
    AreUnlinked d₁ d₂ := by
  obtain ⟨G, hG, hsub⟩ := (f₂.coreInGap_iff f₁).mp hcore
  exact (areUnlinked_of_mem_carrier_of_notMem_interiorSet (G := G)
    (fun x hx ↦ hsub ((isChordInGap_iff.mp hd₂).2 x hx).1) fun y hy ↦
    Set.disjoint_right.mp (f₁.disjoint_interiorSet_core_of_isGap hG)
      ((isChordInGap_iff.mp hd₁).2 y hy).1).symm

/-- Union of pairwise unlinked gap-chord families under `CoreInGap` compatibility is unlinked. -/
theorem isPairwiseUnlinked_iUnion_of_coreInGap [CircularOrder S] {ι : Type*} {S_i : ι → Type*}
    [∀ i : ι, CircularOrder (S_i i)] {f : ∀ i : ι, MonotoneCircleMap S (S_i i)}
    {L : ι → Set (Symm2 S)} (hL : ∀ i : ι, IsPairwiseUnlinked (L i))
    (hchord : ∀ i : ι, L i ⊆ gapChordSet (f i))
    (hcore : ∀ ⦃i j : ι⦄, i ≠ j → (f i).CoreInGap (f j) ∨ (f j).CoreInGap (f i)) :
    IsPairwiseUnlinked (⋃ i : ι, L i) :=
  isPairwiseUnlinked_iff.mpr fun _ hp _ hq ↦ by
    rcases Set.mem_iUnion.mp hp with ⟨i, hpi⟩; rcases Set.mem_iUnion.mp hq with ⟨j, hqj⟩
    rcases eq_or_ne i j with rfl | hij
    · exact isPairwiseUnlinked_iff.mp (hL i) hpi hqj
    · rcases (mem_gapChordSet (f i) _).mp (hchord i hpi) with ⟨_, hd₁⟩
      rcases (mem_gapChordSet (f j) _).mp (hchord j hqj) with ⟨_, hd₂⟩
      exact (hcore hij).elim (fun h12 ↦ (areUnlinked_of_isChordInGap_of_coreInGap h12 hd₂ hd₁).symm)
        (fun h21 ↦ areUnlinked_of_isChordInGap_of_coreInGap h21 hd₁ hd₂)

private lemma exists_open_nhds_sbtw [CircularOrder S] [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) {d a b c : S} (hdab : sbtw d a b)
    (hbcd : sbtw b c d) : ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
      ∀ a' ∈ U, ∀ b' ∈ V, sbtw d a' b' ∧ sbtw a' b' c := by
  have habc := sbtw_alt_rotate hdab hbcd; have hcda := sbtw_alt_rotate hbcd hdab
  by_cases hempty : (Set.cIoo a b).Nonempty
  · rcases hempty with ⟨m, hm⟩; rw [Set.mem_cIoo] at hm
    refine ⟨Set.cIoo d m, Set.cIoo m c, hopen d m, hopen m c, sbtw_alt_rotate hdab.cyclic_right hm,
      sbtw_alt_rotate hm habc.cyclic_left, fun a' ha' b' hb' ↦ ?_⟩
    rw [Set.mem_cIoo] at ha' hb'
    have hdmc : sbtw d m c := (hdab.trans_left hm).trans_right hbcd.cyclic_right
    have ha'b'c : sbtw a' b' c := (sbtw_alt_rotate ha' hdmc.cyclic_left).trans_left hb'
    exact ⟨sbtw_alt_rotate (ha'.trans_right hdmc).cyclic_right ha'b'c, ha'b'c⟩
  · refine ⟨Set.cIoo d b, Set.cIoo a c, hopen d b, hopen a c, hdab, habc, fun a' ha' b' hb' ↦ ?_⟩
    rw [Set.mem_cIoo] at ha' hb'
    have ha'0 : a' = a ∨ sbtw d a' a := (eq_or_ne a' a).imp id fun hne ↦
      sbtw_alt_rotate ha'.cyclic_right (sbtw_iff_btw_and_ne.mpr
        ⟨btw_iff_not_sbtw.mpr fun h ↦ hempty ⟨a', h⟩, (ne_right_of_sbtw ha').symm, hne,
          ne_right_of_sbtw hdab⟩).cyclic_left
    have hb'0 : b' = b ∨ sbtw b b' c := (eq_or_ne b' b).imp id fun hne ↦
      sbtw_alt_rotate (sbtw_iff_btw_and_ne.mpr
        ⟨btw_iff_not_sbtw.mpr fun h ↦ hempty ⟨b', h⟩, hne.symm, (ne_left_of_sbtw hb').symm,
          ne_left_of_sbtw habc⟩).cyclic_right hb'.cyclic_left
    exact ⟨hb'0.elim (· ▸ ha') fun hs ↦ ha'.trans_right (sbtw_alt_rotate hbcd.cyclic_left hs),
      ha'0.elim (· ▸ hb') fun hs ↦ (sbtw_alt_rotate hs hcda.cyclic_right).trans_left hb'⟩

private lemma exists_open_nhds_four_sbtw [CircularOrder S] [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) {z x w y : S} (hzxw : sbtw z x w)
    (hwyz : sbtw w y z) : ∃ Uz Ux Uw Uy : Set S,
      IsOpen Uz ∧ IsOpen Ux ∧ IsOpen Uw ∧ IsOpen Uy ∧ z ∈ Uz ∧ x ∈ Ux ∧ w ∈ Uw ∧ y ∈ Uy ∧
      ∀ z' ∈ Uz, ∀ x' ∈ Ux, ∀ w' ∈ Uw, ∀ y' ∈ Uy, sbtw z' x' w' ∧ sbtw w' y' z' := by
  have hxwy := sbtw_alt_rotate hzxw hwyz; have hyzx := sbtw_alt_rotate hwyz hzxw
  rcases exists_open_nhds_sbtw hopen hyzx hxwy with ⟨Uz1, Ux1, hUz1, hUx1, hz1, hx1, h1⟩
  rcases exists_open_nhds_sbtw hopen hzxw hwyz with ⟨Ux2, Uw2, hUx2, hUw2, hx2, hw2, h2⟩
  rcases exists_open_nhds_sbtw hopen hxwy hyzx with ⟨Uw3, Uy3, hUw3, hUy3, hw3, hy3, h3⟩
  rcases exists_open_nhds_sbtw hopen hwyz hzxw with ⟨Uy4, Uz4, hUy4, hUz4, hy4, hz4, h4⟩
  exact ⟨Uz1 ∩ Uz4, Ux1 ∩ Ux2, Uw2 ∩ Uw3, Uy3 ∩ Uy4, hUz1.inter hUz4, hUx1.inter hUx2,
    hUw2.inter hUw3, hUy3.inter hUy4, ⟨hz1, hz4⟩, ⟨hx1, hx2⟩, ⟨hw2, hw3⟩, ⟨hy3, hy4⟩,
    fun z' ⟨hz'1, hz'4⟩ x' ⟨hx'1, hx'2⟩ w' ⟨hw'2, hw'3⟩ y' ⟨hy'3, hy'4⟩ ↦
      ⟨((h2 x' hx'2 w' hw'2).2.trans_right (h1 z' hz'1 x' hx'1).1.cyclic_right).cyclic_right,
       ((h4 y' hy'4 z' hz'4).2.trans_right (h3 w' hw'3 y' hy'3).1.cyclic_right).cyclic_right⟩⟩

/-- When `Set.cIoo` is open, `{r : Symm2 S × Symm2 S | AreLinked r.1 r.2}` is open. -/
theorem isOpen_areLinked_prod [CircularOrder S] [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) :
    IsOpen { r : Symm2 S × Symm2 S | AreLinked r.1 r.2 } := by
  rw [isOpen_prod_iff]; rintro p q hpq
  rcases Symm2.exists_mkOfNe p with ⟨x, y, hxy, rfl⟩
  rcases Symm2.exists_mkOfNe q with ⟨z, w, hzw, rfl⟩
  rw [Set.mem_ofPred_eq, areLinked_mkOfNe_iff hxy hzw] at hpq
  have hmain {x₀ y₀ : S} (hxy₀ : x₀ ≠ y₀) (hzxw : sbtw z x₀ w) (hwyz : sbtw w y₀ z) :
      ∃ u v : Set (Symm2 S), IsOpen u ∧ IsOpen v ∧ Symm2.mkOfNe hxy₀ ∈ u ∧
        Symm2.mkOfNe hzw ∈ v ∧ u ×ˢ v ⊆ { r : Symm2 S × Symm2 S | AreLinked r.1 r.2 } := by
    rcases exists_open_nhds_four_sbtw hopen hzxw hwyz with
      ⟨Uz, Ux, Uw, Uy, hUz, hUx, hUw, hUy, hz, hx, hw, hy, hfour⟩
    refine ⟨Symm2.pairOpen Ux Uy, Symm2.pairOpen Uz Uw, Symm2.isOpen_pairOpen hUx hUy,
      Symm2.isOpen_pairOpen hUz hUw, (Symm2.mem_pairOpen_mkOfNe_iff hxy₀).mpr (Or.inl ⟨hx, hy⟩),
      (Symm2.mem_pairOpen_mkOfNe_iff hzw).mpr (Or.inl ⟨hz, hw⟩), fun ⟨p', q'⟩ ⟨hp', hq'⟩ ↦ ?_⟩
    rcases Symm2.exists_mkOfNe p' with ⟨x', y', hxy', rfl⟩
    rcases Symm2.exists_mkOfNe q' with ⟨z', w', hzw', rfl⟩
    rw [Symm2.mem_pairOpen_mkOfNe_iff hxy'] at hp'; rw [Symm2.mem_pairOpen_mkOfNe_iff hzw'] at hq'
    rw [Set.mem_ofPred_eq, areLinked_mkOfNe_iff hxy' hzw']
    rcases hp' with ⟨hx', hy'⟩ | ⟨hx', hy'⟩ <;> rcases hq' with ⟨hz', hw'⟩ | ⟨hz', hw'⟩
    exacts [Or.inl (hfour z' hz' x' hx' w' hw' y' hy'),
      Or.inr (hfour w' hw' x' hx' z' hz' y' hy'),
      Or.inr (hfour z' hz' y' hy' w' hw' x' hx').symm,
      Or.inl (hfour w' hw' y' hy' z' hz' x' hx').symm]
  exact hpq.elim (fun ⟨hzxw, hwyz⟩ ↦ hmain hxy hzxw hwyz)
    (fun ⟨hwxz, hzwy⟩ ↦ Symm2.mkOfNe_comm hxy ▸ hmain hxy.symm hzwy hwxz)

/-- When `Set.cIoo` is open, `{r : Symm2 S × Symm2 S | AreUnlinked r.1 r.2}` is closed. -/
theorem isClosed_unlinkedPairs [CircularOrder S] [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) :
    IsClosed { p : Symm2 S × Symm2 S | AreUnlinked p.1 p.2 } :=
  isOpen_compl_iff.mp (isOpen_areLinked_prod hopen)

/-- When `Set.cIoo` is open, the closure of any pairwise unlinked subset is pairwise unlinked. -/
theorem isPairwiseUnlinked_closure [CircularOrder S] [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) {L : Set (Symm2 S)} (hL : IsPairwiseUnlinked L) :
    IsPairwiseUnlinked (closure L) :=
  isPairwiseUnlinked_iff.mpr fun p hp q hq ↦
    closure_minimal (s := L ×ˢ L) (fun _ hr ↦ isPairwiseUnlinked_iff.mp hL hr.1 hr.2)
      (isClosed_unlinkedPairs hopen)
      ((closure_prod_eq (s := L) (t := L)).symm ▸ ⟨hp, hq⟩ : (p, q) ∈ closure (L ×ˢ L))

/-- When `Set.cIoo` is open, the closure of any pairwise unlinked subset is a circle lamination. -/
theorem isCircleLamination_closure [CircularOrder S] [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) {L : Set (Symm2 S)} (hL : IsPairwiseUnlinked L) :
    IsCircleLamination (closure L) :=
  isCircleLamination_iff.mpr ⟨isClosed_closure, isPairwiseUnlinked_closure hopen hL⟩

/-- Calegari's Lamination Promotion Theorem: closure of a union of core-in-gap compatible
gap-chord families is a circle lamination. -/
theorem isCircleLamination_closure_iUnion_of_coreInGap [CircularOrder S] [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) {ι : Type*} {S_i : ι → Type*}
    [∀ i : ι, CircularOrder (S_i i)] {f : ∀ i : ι, MonotoneCircleMap S (S_i i)}
    {L : ι → Set (Symm2 S)} (hL : ∀ i : ι, IsPairwiseUnlinked (L i))
    (hchord : ∀ i : ι, L i ⊆ gapChordSet (f i))
    (hcore : ∀ ⦃i j : ι⦄, i ≠ j → (f i).CoreInGap (f j) ∨ (f j).CoreInGap (f i)) :
    IsCircleLamination (closure (⋃ i : ι, L i)) :=
  isCircleLamination_closure hopen (isPairwiseUnlinked_iUnion_of_coreInGap hL hchord hcore)

section ConvexHullCompatibility
variable [CircularOrder S] [TopologicalSpace S]

/-- If `closure A₁ ⊆ closure A₂`, pairs in `convexHullBoundary` of `A₁` and `A₂` are unlinked. -/
theorem areUnlinked_of_mem_convexHullBoundary_of_closure_subset {A₁ A₂ : Set S}
    (hsub : closure A₁ ⊆ closure A₂) {p q : Symm2 S}
    (hp : p ∈ convexHullBoundary A₁) (hq : q ∈ convexHullBoundary A₂) : AreUnlinked p q := by
  rcases (mem_convexHullBoundary A₁ p).mp hp with ⟨G₁, hG₁, rfl⟩
  rcases (mem_convexHullBoundary A₂ q).mp hq with ⟨G₂, hG₂, rfl⟩
  rcases isComplementaryGap_iff.mp hG₁, isComplementaryGap_iff.mp hG₂ with
    ⟨⟨_, hl₁, hr₁, _⟩, _, _, _, hd₂⟩
  rw [areUnlinked_comm, ClosedArc.endpointPair_def, ClosedArc.endpointPair_def,
    areUnlinked_iff_areUnlinkedSide, areUnlinkedSide_mkOfNe_iff_notMem_cIoo]
  refine Or.inr ⟨?_, ?_⟩ <;> rw [Set.mem_cIoo, ← G₂.mem_interiorSet_iff]
  exacts [Set.disjoint_right.mp hd₂ (hsub hl₁), Set.disjoint_right.mp hd₂ (hsub hr₁)]

/-- If `A₁ ⊆ A₂`, then `convexHullBoundary A₁ ∪ convexHullBoundary A₂` is pairwise unlinked. -/
theorem isPairwiseUnlinked_union_convexHullBoundary_of_subset {A₁ A₂ : Set S} (hsub : A₁ ⊆ A₂) :
    IsPairwiseUnlinked (convexHullBoundary A₁ ∪ convexHullBoundary A₂) :=
  isPairwiseUnlinked_iff.mpr <| by
    rintro p (hp | hp) q (hq | hq)
    exacts [isPairwiseUnlinked_iff.mp (isPairwiseUnlinked_convexHullBoundary A₁) hp hq,
      areUnlinked_of_mem_convexHullBoundary_of_closure_subset (closure_mono hsub) hp hq,
      (areUnlinked_of_mem_convexHullBoundary_of_closure_subset (closure_mono hsub) hq hp).symm,
      isPairwiseUnlinked_iff.mp (isPairwiseUnlinked_convexHullBoundary A₂) hp hq]

/-- Unlinkedness of `convexHullBoundary A₁` and `convexHullBoundary A₂` separated by an arc `G`. -/
theorem areUnlinked_of_mem_convexHullBoundary_of_subset_carrier_of_disjoint_closure
    {A₁ A₂ : Set S} {G : ClosedArc S} (hsub : closure A₁ ⊆ G.carrier)
    (hdisj : Disjoint G.interiorSet (closure A₂)) {p q : Symm2 S}
    (hp : p ∈ convexHullBoundary A₁) (hq : q ∈ convexHullBoundary A₂) : AreUnlinked p q := by
  rcases (mem_convexHullBoundary A₁ p).mp hp with ⟨G₁, hG₁, rfl⟩
  rcases (mem_convexHullBoundary A₂ q).mp hq with ⟨G₂, hG₂, rfl⟩
  rcases isComplementaryGap_iff.mp hG₁, isComplementaryGap_iff.mp hG₂ with
    ⟨⟨hprop₁, hl₁, hr₁, _⟩, hprop₂, hl₂, hr₂, _⟩
  refine areUnlinked_of_mem_carrier_of_notMem_interiorSet (G := G) ?_ ?_
  · intro x hx; rcases Sym2.mem_iff.mp (ClosedArc.coe_endpointPair hprop₁ ▸ hx) with rfl | rfl
    exacts [hsub hl₁, hsub hr₁]
  · intro y hy; rcases Sym2.mem_iff.mp (ClosedArc.coe_endpointPair hprop₂ ▸ hy) with rfl | rfl
    exacts [Set.disjoint_right.mp hdisj hl₂, Set.disjoint_right.mp hdisj hr₂]

/-- Unlinkedness of `convexHullBoundary` for subsets separated by a proper closed arc. -/
theorem areUnlinked_of_mem_convexHullBoundary_of_subset_carrier
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) {A₁ A₂ : Set S} {G : ClosedArc S} (hG : G.IsProper)
    (hsub : A₁ ⊆ G.carrier) (hdisj : Disjoint G.interiorSet A₂) {p q : Symm2 S}
    (hp : p ∈ convexHullBoundary A₁) (hq : q ∈ convexHullBoundary A₂) : AreUnlinked p q := by
  have heq : G.interiorSet = Set.cIoo G.leftEndpoint G.rightEndpoint :=
    Set.ext fun _ ↦ G.mem_interiorSet_iff.trans Set.mem_cIoo.symm
  exact areUnlinked_of_mem_convexHullBoundary_of_subset_carrier_of_disjoint_closure
    (closure_minimal hsub (G.isClosed_carrier_of_isProper hopen hG))
    (hdisj.closure_right (heq ▸ hopen G.leftEndpoint G.rightEndpoint)) hp hq
end ConvexHullCompatibility
end ChordsInGapsAndCalegariPromotion

section ConcreteLaminationWitnesses
attribute [local instance] decidableBtwFin decidableSbtwFin ClosedArc.decidableIsProper
  decidableMemClosedArcCarrierFin decidableMemClosedArcInteriorSetFin decidableMemCIccFin
  Symm2.instMulAction Symm2.instContinuousConstSMul LinearOrder.toCircularOrder
  AddCircle.instCircularOrder Circle.instCircularOrder

/-- Diagonal unordered pair `{0, 2}` on `Fin 4`. -/
def fin4Pair02 : Symm2 (Fin 4) := Symm2.mkOfNe (by decide : (0 : Fin 4) ≠ 2)

/-- Definitional equality for `fin4Pair02`. -/
lemma fin4Pair02_def : fin4Pair02 = Symm2.mkOfNe (by decide : (0 : Fin 4) ≠ 2) := rfl

/-- Coercion of `fin4Pair02` to `Sym2 (Fin 4)` is `s(0, 2)`. -/
@[simp, grind =] lemma coe_fin4Pair02 : (fin4Pair02 : Sym2 (Fin 4)) = s(0, 2) := rfl

/-- Diagonal unordered pair `{1, 3}` on `Fin 4` crossing `fin4Pair02`. -/
def fin4Pair13 : Symm2 (Fin 4) := Symm2.mkOfNe (by decide : (1 : Fin 4) ≠ 3)

/-- Definitional equality for `fin4Pair13`. -/
lemma fin4Pair13_def : fin4Pair13 = Symm2.mkOfNe (by decide : (1 : Fin 4) ≠ 3) := rfl

/-- Coercion of `fin4Pair13` to `Sym2 (Fin 4)` is `s(1, 3)`. -/
@[simp, grind =] lemma coe_fin4Pair13 : (fin4Pair13 : Sym2 (Fin 4)) = s(1, 3) := rfl

/-- Disjoint boundary unordered pair `{0, 1}` on `Fin 4`. -/
def fin4Pair01 : Symm2 (Fin 4) := Symm2.mkOfNe (by decide : (0 : Fin 4) ≠ 1)

/-- Definitional equality for `fin4Pair01`. -/
lemma fin4Pair01_def : fin4Pair01 = Symm2.mkOfNe (by decide : (0 : Fin 4) ≠ 1) := rfl

/-- Coercion of `fin4Pair01` to `Sym2 (Fin 4)` is `s(0, 1)`. -/
@[simp, grind =] lemma coe_fin4Pair01 : (fin4Pair01 : Sym2 (Fin 4)) = s(0, 1) := rfl

/-- Disjoint boundary unordered pair `{2, 3}` on `Fin 4` unlinked with `fin4Pair01`. -/
def fin4Pair23 : Symm2 (Fin 4) := Symm2.mkOfNe (by decide : (2 : Fin 4) ≠ 3)

/-- Definitional equality for `fin4Pair23`. -/
lemma fin4Pair23_def : fin4Pair23 = Symm2.mkOfNe (by decide : (2 : Fin 4) ≠ 3) := rfl

/-- Coercion of `fin4Pair23` to `Sym2 (Fin 4)` is `s(2, 3)`. -/
@[simp, grind =] lemma coe_fin4Pair23 : (fin4Pair23 : Sym2 (Fin 4)) = s(2, 3) := rfl

/-- Disjoint unordered pair `{1, 6}` on `Fin 8`. -/
def fin8Pair16 : Symm2 (Fin 8) := Symm2.mkOfNe (by decide : (1 : Fin 8) ≠ 6)

/-- Definitional equality for `fin8Pair16`. -/
lemma fin8Pair16_def : fin8Pair16 = Symm2.mkOfNe (by decide : (1 : Fin 8) ≠ 6) := rfl

/-- Coercion of `fin8Pair16` to `Sym2 (Fin 8)` is `s(1, 6)`. -/
@[simp, grind =] lemma coe_fin8Pair16 : (fin8Pair16 : Sym2 (Fin 8)) = s(1, 6) := rfl

/-- Disjoint unordered pair `{2, 5}` on `Fin 8` unlinked with `fin8Pair16`. -/
def fin8Pair25 : Symm2 (Fin 8) := Symm2.mkOfNe (by decide : (2 : Fin 8) ≠ 5)

/-- Definitional equality for `fin8Pair25`. -/
lemma fin8Pair25_def : fin8Pair25 = Symm2.mkOfNe (by decide : (2 : Fin 8) ≠ 5) := rfl

/-- Coercion of `fin8Pair25` to `Sym2 (Fin 8)` is `s(2, 5)`. -/
@[simp, grind =] lemma coe_fin8Pair25 : (fin8Pair25 : Sym2 (Fin 8)) = s(2, 5) := rfl

/-- Unordered pair `{0, 1}` on `ℝ` equipped with `LinearOrder.toCircularOrder`. -/
noncomputable def realPair01 : Symm2 ℝ := Symm2.mkOfNe (by norm_num : (0 : ℝ) ≠ 1)

/-- Definitional equality for `realPair01`. -/
lemma realPair01_def : realPair01 = Symm2.mkOfNe (by norm_num : (0 : ℝ) ≠ 1) := rfl

/-- Coercion of `realPair01` to `Sym2 ℝ` is `s(0, 1)`. -/
@[simp, grind =] lemma coe_realPair01 : (realPair01 : Sym2 ℝ) = s(0, 1) := rfl

/-- Unordered pair `{2, 3}` on `ℝ` equipped with `LinearOrder.toCircularOrder`. -/
noncomputable def realPair23 : Symm2 ℝ := Symm2.mkOfNe (by norm_num : (2 : ℝ) ≠ 3)

/-- Definitional equality for `realPair23`. -/
lemma realPair23_def : realPair23 = Symm2.mkOfNe (by norm_num : (2 : ℝ) ≠ 3) := rfl

/-- Coercion of `realPair23` to `Sym2 ℝ` is `s(2, 3)`. -/
@[simp, grind =] lemma coe_realPair23 : (realPair23 : Sym2 ℝ) = s(2, 3) := rfl

/-- The pairs `{0, 1}` and `{2, 3}` on `Fin 4` are distinct. -/
theorem fin4Pair01_ne_fin4Pair23 : fin4Pair01 ≠ fin4Pair23 := by decide

/-- On `Fin 4`, `{2, 3}` is one-sided unlinked with `{0, 1}`. -/
theorem areUnlinkedSide_fin4Pair01_fin4Pair23 : AreUnlinkedSide fin4Pair01 fin4Pair23 := by
  rw [fin4Pair01_def, fin4Pair23_def, areUnlinkedSide_mkOfNe_iff]; decide

/-- On `Fin 4`, the crossing diagonals `{0, 2}` and `{1, 3}` fail one-sided unlinkedness. -/
theorem not_areUnlinkedSide_fin4Pair02_fin4Pair13 : ¬ AreUnlinkedSide fin4Pair02 fin4Pair13 := by
  rw [fin4Pair02_def, fin4Pair13_def, areUnlinkedSide_mkOfNe_iff]; decide

/-- On `Fin 4`, `{0, 1}` and `{2, 3}` are unlinked. -/
theorem areUnlinked_fin4Pair01_fin4Pair23 : AreUnlinked fin4Pair01 fin4Pair23 :=
  areUnlinked_iff_areUnlinkedSide.mpr areUnlinkedSide_fin4Pair01_fin4Pair23

/-- On `Fin 4`, `{0, 2}` and `{1, 3}` are not unlinked. -/
theorem not_areUnlinked_fin4Pair02_fin4Pair13 : ¬ AreUnlinked fin4Pair02 fin4Pair13 :=
  fun h ↦ not_areUnlinkedSide_fin4Pair02_fin4Pair13 (areUnlinked_iff.mp h).1

/-- On `Fin 4`, `{0, 2}` and `{1, 3}` are linked. -/
theorem areLinked_fin4Pair02_fin4Pair13 : AreLinked fin4Pair02 fin4Pair13 :=
  areLinked_iff.mpr not_areUnlinked_fin4Pair02_fin4Pair13

/-- On `Fin 4`, `{0, 1}` and `{2, 3}` are not linked. -/
theorem not_areLinked_fin4Pair01_fin4Pair23 : ¬ AreLinked fin4Pair01 fin4Pair23 :=
  fun h ↦ areLinked_iff.mp h areUnlinked_fin4Pair01_fin4Pair23

/-- On `Fin 4`, `{fin4Pair01, fin4Pair23}` is pairwise unlinked. -/
theorem isPairwiseUnlinked_fin4_twoLeaves :
    IsPairwiseUnlinked ({fin4Pair01, fin4Pair23} : Set (Symm2 (Fin 4))) :=
  isPairwiseUnlinked_iff.mpr <| by
    rintro p (rfl | rfl) q (rfl | rfl)
    exacts [AreUnlinked.refl _, areUnlinked_fin4Pair01_fin4Pair23,
      areUnlinked_fin4Pair01_fin4Pair23.symm, AreUnlinked.refl _]

/-- On `Fin 4`, `{fin4Pair02, fin4Pair13}` is not pairwise unlinked. -/
theorem not_isPairwiseUnlinked_fin4_crossing :
    ¬ IsPairwiseUnlinked ({fin4Pair02, fin4Pair13} : Set (Symm2 (Fin 4))) :=
  fun h ↦ areLinked_iff.mp areLinked_fin4Pair02_fin4Pair13
    (isPairwiseUnlinked_iff.mp h (Or.inl rfl) (Or.inr rfl))

/-- On `Fin 4`, `{fin4Pair02, fin4Pair13}` is not a circle lamination. -/
theorem not_isCircleLamination_fin4_crossing :
    ¬ IsCircleLamination ({fin4Pair02, fin4Pair13} : Set (Symm2 (Fin 4))) :=
  fun h ↦ not_isPairwiseUnlinked_fin4_crossing (isCircleLamination_iff.mp h).2

/-- On `Fin 4`, `Set.univ : Set (Symm2 (Fin 4))` is `Equiv.Perm (Fin 4)`-invariant. -/
theorem isInvariantLamination_fin4_univ :
    Symm2.IsInvariantLamination (Equiv.Perm (Fin 4)) (Set.univ : Set (Symm2 (Fin 4))) :=
  Symm2.isInvariantLamination_iff.mpr fun _ _ _ ↦ Set.mem_univ _

/-- On `Fin 4`, the identity pushforward of `Set.univ` is `Equiv.Perm (Fin 4)`-invariant. -/
theorem isInvariantLamination_fin4_univ_map :
    Symm2.IsInvariantLamination (Equiv.Perm (Fin 4))
      (Symm2.map Function.injective_id '' (Set.univ : Set (Symm2 (Fin 4)))) :=
  isInvariantLamination_fin4_univ.image_map Function.injective_id fun _ _ ↦ rfl

/-- Union of `Subgroup.zpowers (Equiv.swap 0 2)`-orbits of `fin4Pair02` and `fin4Pair13`. -/
theorem isInvariantLamination_iUnion_orbit_fin4 :
    Symm2.IsInvariantLamination ↥(Subgroup.zpowers (Equiv.swap (0 : Fin 4) 2))
      (⋃ b : Bool, MulAction.orbit ↥(Subgroup.zpowers (Equiv.swap (0 : Fin 4) 2))
        (if b then fin4Pair02 else fin4Pair13)) :=
  Symm2.IsInvariantLamination.iUnion fun _ ↦
    Symm2.isInvariantLamination_iff.mpr fun g _ ⟨h, hp⟩ ↦
      ⟨g * h, (mul_smul g h _).trans (congrArg (g • ·) hp)⟩

/-- On `Fin 4`, `{fin4Pair01}` is not `Equiv.Perm (Fin 4)`-invariant. -/
theorem not_isInvariantLamination_fin4_singleton :
    ¬ Symm2.IsInvariantLamination (Equiv.Perm (Fin 4)) ({fin4Pair01} : Set (Symm2 (Fin 4))) := by
  intro hinv
  have hcoe := congrArg Subtype.val (Set.mem_singleton_iff.mp
    (Symm2.isInvariantLamination_iff.mp hinv (Equiv.swap (1 : Fin 4) 2)
      (Set.mem_singleton fin4Pair01)))
  rw [fin4Pair01_def, Symm2.smul_mkOfNe, Symm2.coe_mkOfNe, Symm2.coe_mkOfNe] at hcoe
  revert hcoe; decide

/-- On `Fin 4`, `⟨1, 0⟩` is a complementary gap of `{0, 1}`. -/
theorem isComplementaryGap_fin4_10 : IsComplementaryGap ({0, 1} : Set (Fin 4)) ⟨1, 0⟩ := by
  refine isComplementaryGap_iff.mpr ⟨by decide, Or.inr rfl, Or.inl rfl,
    Set.disjoint_left.mpr fun x hx hmem ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem; revert x hx hmem; decide

/-- On `Fin 4`, `⟨0, 2⟩` is not a complementary gap of `{0, 1}`. -/
theorem not_isComplementaryGap_fin4_02 : ¬ IsComplementaryGap ({0, 1} : Set (Fin 4)) ⟨0, 2⟩ :=
  fun h ↦ Set.disjoint_left.mp (isComplementaryGap_iff.mp h).2.2.2
    (by decide : (1 : Fin 4) ∈ (⟨0, 2⟩ : ClosedArc (Fin 4)).interiorSet) (Or.inr rfl)

/-- On `Fin 4`, `fin4Pair01` is a chord in gap `⟨0, 1⟩` of `MonotoneCircleMap.fin4Collapse01Map`. -/
theorem isChordInGap_fin4Collapse01Map_fin4Pair01 :
    IsChordInGap MonotoneCircleMap.fin4Collapse01Map ⟨0, 1⟩ fin4Pair01 :=
  isChordInGap_endpointPair_of_isGap MonotoneCircleMap.isGap_fin4Collapse01Map

/-- On `Fin 4`, `fin4Pair23` is not a chord in gap `⟨0, 1⟩` of `fin4Collapse01Map`. -/
theorem not_isChordInGap_fin4Collapse01Map_fin4Pair23 :
    ¬ IsChordInGap MonotoneCircleMap.fin4Collapse01Map ⟨0, 1⟩ fin4Pair23 := by
  intro h; have hmem := ((isChordInGap_iff.mp h).2 2 (Sym2.mem_mk_left 2 3)).2; revert hmem; decide

/-- On `Fin 8`, `fin8Pair16` is a chord in gap `⟨1, 6⟩` of `MonotoneCircleMap.fin8Collapse16Map`. -/
theorem isChordInGap_fin8Collapse16Map_fin8Pair16 :
    IsChordInGap MonotoneCircleMap.fin8Collapse16Map ⟨1, 6⟩ fin8Pair16 :=
  isChordInGap_endpointPair_of_isGap MonotoneCircleMap.isGap_fin8Collapse16Map

/-- On `Fin 8`, `fin8Pair25` is a chord in gap `⟨5, 2⟩` of `MonotoneCircleMap.fin8Collapse52Map`. -/
theorem isChordInGap_fin8Collapse52Map_fin8Pair25 :
    IsChordInGap MonotoneCircleMap.fin8Collapse52Map ⟨5, 2⟩ fin8Pair25 := by
  have heq : (⟨5, 2⟩ : ClosedArc (Fin 8)).endpointPair
      (MonotoneCircleMap.fin8Collapse52Map.isGap_iff.mp
        MonotoneCircleMap.isGap_fin8Collapse52Map).1 = fin8Pair25 :=
    (Symm2.mkOfNe_eq_mkOfNe_iff _ _).mpr (Or.inr ⟨rfl, rfl⟩)
  exact heq ▸ isChordInGap_endpointPair_of_isGap MonotoneCircleMap.isGap_fin8Collapse52Map

/-- On `Fin 8`, core-in-gap compatibility yields unlinkedness of `fin8Pair25` and `fin8Pair16`. -/
theorem areUnlinked_fin8Pair25_fin8Pair16_of_coreInGap : AreUnlinked fin8Pair25 fin8Pair16 :=
  areUnlinked_of_isChordInGap_of_coreInGap
    MonotoneCircleMap.coreInGap_fin8Collapse16Map_fin8Collapse52Map
    isChordInGap_fin8Collapse52Map_fin8Pair25 isChordInGap_fin8Collapse16Map_fin8Pair16

/-- Singleton-leaf map `p ↦ {p}` on `Fin 4` satisfies `IsIdealGeodesicParametrization`. -/
theorem isIdealGeodesicParametrization_singleton :
    IsIdealGeodesicParametrization (fun p : Symm2 (Fin 4) ↦ ({p} : Set (Symm2 (Fin 4)))) :=
  ⟨Set.singleton_nonempty, fun _ _ ↦ Set.singleton_eq_singleton_iff.mp⟩

/-- A constant leaf map on `Fin 4` does not satisfy `IsIdealGeodesicParametrization`. -/
theorem not_isIdealGeodesicParametrization_const :
    ¬ IsIdealGeodesicParametrization
      (fun _ : Symm2 (Fin 4) ↦ ({fin4Pair01} : Set (Symm2 (Fin 4)))) :=
  fun h ↦ fin4Pair01_ne_fin4Pair23 (h.geodesic_injective rfl)

/-- Transport of `convexHullBoundary` along `AddCircle.homeomorphCircle'`. -/
theorem image_convexHullBoundary_homeomorphCircle' (A : Set (AddCircle (2 * Real.pi))) :
    Symm2.map AddCircle.homeomorphCircle'.injective '' convexHullBoundary A =
      convexHullBoundary (AddCircle.homeomorphCircle' '' A) :=
  image_convexHullBoundary AddCircle.homeomorphCircle'
    AddCircle.preservesCyclicOrder_homeomorphCircle' A

/-- On `ℝ`, `{0, 1}` and `{2, 3}` are unlinked. -/
theorem areUnlinked_realPair01_realPair23 : AreUnlinked realPair01 realPair23 := by
  rw [realPair01_def, realPair23_def, areUnlinked_iff_areUnlinkedSide, areUnlinkedSide_mkOfNe_iff]
  exact Or.inr ⟨Or.inr (Or.inr ⟨by norm_num, by norm_num⟩),
    Or.inr (Or.inr ⟨by norm_num, by norm_num⟩)⟩

/-- On `ℝ`, `{realPair01, realPair23}` is pairwise unlinked. -/
theorem isPairwiseUnlinked_real_twoLeaves :
    IsPairwiseUnlinked ({realPair01, realPair23} : Set (Symm2 ℝ)) :=
  isPairwiseUnlinked_iff.mpr <| by
    rintro p (rfl | rfl) q (rfl | rfl)
    exacts [AreUnlinked.refl _, areUnlinked_realPair01_realPair23,
      areUnlinked_realPair01_realPair23.symm, AreUnlinked.refl _]

/-- On `ℝ`, `closure {realPair01, realPair23}` is a circle lamination. -/
theorem isCircleLamination_closure_real_twoLeaves :
    IsCircleLamination (closure ({realPair01, realPair23} : Set (Symm2 ℝ))) :=
  isCircleLamination_closure isOpen_cIoo_of_orderTopology isPairwiseUnlinked_real_twoLeaves

/-- On `ℝ`, `convexHullBoundary ((-∞, 0] ∪ [1, ∞))` equals `{realPair01}`. -/
theorem convexHullBoundary_real_rays_eq :
    convexHullBoundary (Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ)) = {realPair01} := by
  have hcl : closure (Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ)) = Set.Iic 0 ∪ Set.Ici 1 :=
    (isClosed_Iic.union isClosed_Ici).closure_eq
  ext p; simp only [mem_convexHullBoundary, hcl, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨G, hG, rfl⟩
    rcases isComplementaryGap_iff.mp hG with ⟨hprop, hl, hr, hdisj⟩
    have hne := G.isProper_iff.mp hprop
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici] at hl hr
    have hnot (x : ℝ) (hx : sbtw G.leftEndpoint x G.rightEndpoint) (hmem : x ≤ 0 ∨ 1 ≤ x) : False :=
      Set.disjoint_left.mp hdisj (G.mem_interiorSet_iff.mpr hx) hmem
    have hab : G.leftEndpoint = 0 ∧ G.rightEndpoint = 1 := by
      by_contra hne'; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (lt_or_ge G.leftEndpoint 0).elim
          (fun _ ↦ hnot ((G.leftEndpoint + min G.rightEndpoint 0) / 2)
            (sbtw_iff.mpr (Or.inl ⟨by grind, by grind⟩)) (Or.inl (by grind)))
          (fun _ ↦ hnot ((max G.leftEndpoint 1 + G.rightEndpoint) / 2)
            (sbtw_iff.mpr (Or.inl ⟨by grind, by grind⟩)) (Or.inr (by grind)))
      · exact hnot (max G.leftEndpoint 1 + 1)
          (sbtw_iff.mpr (Or.inr (Or.inr ⟨by grind, by grind⟩))) (Or.inr (by grind))
    exact (Symm2.mkOfNe_eq_mkOfNe_iff _ _).mpr (Or.inl hab)
  · rintro rfl
    refine ⟨⟨0, 1⟩, isComplementaryGap_iff.mpr
      ⟨(ClosedArc.isProper_iff ⟨(0 : ℝ), 1⟩).mpr (by norm_num),
      Or.inl (Set.mem_Iic.mpr le_rfl), Or.inr (Set.mem_Ici.mpr le_rfl),
      Set.disjoint_left.mpr fun x hx hmem ↦ ?_⟩, rfl⟩
    rw [ClosedArc.mem_interiorSet_iff, sbtw_iff] at hx
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici] at hmem; grind

/-- On `ℝ`, `convexHullBoundary ((-∞, 0] ∪ [1, ∞))` is a circle lamination. -/
theorem isCircleLamination_convexHullBoundary_real_rays :
    IsCircleLamination (convexHullBoundary (Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ))) :=
  isCircleLamination_convexHullBoundary_of_isClosed
    (convexHullBoundary_real_rays_eq ▸ isClosed_singleton)

/-- On `ℝ`, `closure {realPair01, realPair23} ∩ convexHullBoundary ((-∞, 0] ∪ [1, ∞))` is a circle
lamination. -/
theorem isCircleLamination_inter_real :
    IsCircleLamination (closure ({realPair01, realPair23} : Set (Symm2 ℝ)) ∩
      convexHullBoundary (Set.Iic (0 : ℝ) ∪ Set.Ici (1 : ℝ))) :=
  isCircleLamination_closure_real_twoLeaves.inter isCircleLamination_convexHullBoundary_real_rays
end ConcreteLaminationWitnesses
end Order.Circular
