module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.HamannTightSep

/-!
# End Separations and Automatic Tightness

End orientation relative to finite-order separations, minimum separating order `minEndSepOrder`,
automatic tightness of minimum-order end separations, and automorphism equivariance on ends.
-/

@[expose] public section

namespace SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- An end `ω` lies on the left side of `p = (A, B)` if its component in `G - (A ∩ B)` is
contained in `A \ B`. -/
def EndOnLeft (G : SimpleGraph V) (ω : G.GraphEnd) (p : Set V × Set V)
    (hfin : (p.1 ∩ p.2).Finite) : Prop :=
  (ω.endComponent hfin : Set V) ⊆ p.1 \ p.2

/-- An end `ω` lies on the right side of `p = (A, B)` if its component in `G - (A ∩ B)` is
contained in `B \ A`. -/
def EndOnRight (G : SimpleGraph V) (ω : G.GraphEnd) (p : Set V × Set V)
    (hfin : (p.1 ∩ p.2).Finite) : Prop :=
  (ω.endComponent hfin : Set V) ⊆ p.2 \ p.1

lemma endOnLeft_swap_iff {ω : G.GraphEnd} {p : Set V × Set V} {hfin : (p.1 ∩ p.2).Finite}
    {hfin' : (p.swap.1 ∩ p.swap.2).Finite} :
    G.EndOnLeft ω p.swap hfin' ↔ G.EndOnRight ω p hfin := by
  have hEq : p.swap.1 ∩ p.swap.2 = p.1 ∩ p.2 := Set.inter_comm p.2 p.1
  have aux : ∀ {S₁ S₂ : Set V} (_h : S₁ = S₂) (h1 : S₁.Finite) (h2 : S₂.Finite),
      (ω.endComponent h1 : Set V) = (ω.endComponent h2 : Set V) := by
    rintro _ _ rfl _ _; rfl
  simp only [EndOnLeft, EndOnRight, Prod.fst_swap, Prod.snd_swap, aux hEq hfin' hfin]

lemma endOnRight_swap_iff {ω : G.GraphEnd} {p : Set V × Set V} {hfin : (p.1 ∩ p.2).Finite}
    {hfin' : (p.swap.1 ∩ p.swap.2).Finite} :
    G.EndOnRight ω p.swap hfin' ↔ G.EndOnLeft ω p hfin := by
  have hEq : p.swap.1 ∩ p.swap.2 = p.1 ∩ p.2 := Set.inter_comm p.2 p.1
  have aux : ∀ {S₁ S₂ : Set V} (_h : S₁ = S₂) (h1 : S₁.Finite) (h2 : S₂.Finite),
      (ω.endComponent h1 : Set V) = (ω.endComponent h2 : Set V) := by
    rintro _ _ rfl _ _; rfl
  simp only [EndOnLeft, EndOnRight, Prod.fst_swap, Prod.snd_swap, aux hEq hfin' hfin]

lemma endOnLeft_or_endOnRight {p : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hfin : (p.1 ∩ p.2).Finite) (ω : G.GraphEnd) :
    G.EndOnLeft ω p hfin ∨ G.EndOnRight ω p hfin :=
  hp.hCompCompl_subset_lr (ω.endComponent hfin)

lemma not_endOnLeft_and_endOnRight {p : Set V × Set V} {hfin : (p.1 ∩ p.2).Finite}
    {ω : G.GraphEnd} (hL : G.EndOnLeft ω p hfin) (hR : G.EndOnRight ω p hfin) : False := by
  obtain ⟨⟨u, hu⟩, hrep⟩ := (ω.endComponent hfin).exists_rep
  exact (hL ⟨hu, hrep⟩).2 (hR ⟨hu, hrep⟩).1

lemma endOnLeft_toEnd_iff {r : G.Ray} {p : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hfin : (p.1 ∩ p.2).Finite) :
    G.EndOnLeft r.toEnd p hfin ↔ ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ p.1 \ p.2 := by
  constructor
  · intro hL
    obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hfin
    exact ⟨N, fun n hn ↦ hL (hN n hn)⟩
  · rintro ⟨N, hN⟩
    refine (endOnLeft_or_endOnRight hp hfin r.toEnd).resolve_right fun hR ↦ ?_
    obtain ⟨M, hM⟩ := r.eventually_mem_endComponent hfin
    exact (hN (max N M) (le_max_left _ _)).2 (hR (hM (max N M) (le_max_right _ _))).1

lemma endOnRight_toEnd_iff {r : G.Ray} {p : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hfin : (p.1 ∩ p.2).Finite) :
    G.EndOnRight r.toEnd p hfin ↔ ∃ N : ℕ, ∀ n ≥ N, r.1 n ∈ p.2 \ p.1 := by
  have hfin' : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
  have h := endOnLeft_toEnd_iff (r := r) (p := p.swap) hp.symm hfin'
  exact (endOnLeft_swap_iff (hfin := hfin) (hfin' := hfin')).symm.trans h

lemma endOnLeft_sepInf {p q : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hq : G.IsSeparation q.1 q.2) {hfp : (p.1 ∩ p.2).Finite} {hfq : (q.1 ∩ q.2).Finite}
    {hfi : ((hInf p q).1 ∩ (hInf p q).2).Finite} {ω : G.GraphEnd}
    (h1 : G.EndOnLeft ω p hfp) (h2 : G.EndOnLeft ω q hfq) :
    G.EndOnLeft ω (hInf p q) hfi := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N₁, hN₁⟩ := (endOnLeft_toEnd_iff hp hfp).mp h1
    obtain ⟨N₂, hN₂⟩ := (endOnLeft_toEnd_iff hq hfq).mp h2
    refine (endOnLeft_toEnd_iff (hp.hInf hq) hfi).mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have a := hN₁ n ((le_max_left _ _).trans hn)
    have b := hN₂ n ((le_max_right _ _).trans hn)
    exact ⟨⟨a.1, b.1⟩, fun h ↦ h.elim a.2 b.2⟩

lemma endOnRight_sepInf_of_left {p q : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hq : G.IsSeparation q.1 q.2) {hfp : (p.1 ∩ p.2).Finite}
    {hfi : ((hInf p q).1 ∩ (hInf p q).2).Finite} {ω : G.GraphEnd}
    (h1 : G.EndOnRight ω p hfp) : G.EndOnRight ω (hInf p q) hfi := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N, hN⟩ := (endOnRight_toEnd_iff hp hfp).mp h1
    refine (endOnRight_toEnd_iff (hp.hInf hq) hfi).mpr ⟨N, fun n hn ↦ ?_⟩
    have a := hN n hn
    exact ⟨.inl a.1, fun h ↦ a.2 h.1⟩

lemma endOnRight_sepInf_of_right {p q : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hq : G.IsSeparation q.1 q.2) {hfq : (q.1 ∩ q.2).Finite}
    {hfi : ((hInf p q).1 ∩ (hInf p q).2).Finite} {ω : G.GraphEnd}
    (h2 : G.EndOnRight ω q hfq) : G.EndOnRight ω (hInf p q) hfi := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N, hN⟩ := (endOnRight_toEnd_iff hq hfq).mp h2
    refine (endOnRight_toEnd_iff (hp.hInf hq) hfi).mpr ⟨N, fun n hn ↦ ?_⟩
    have b := hN n hn
    exact ⟨.inr b.1, fun h ↦ b.2 h.2⟩

lemma endOnRight_sepSup {p q : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hq : G.IsSeparation q.1 q.2) {hfp : (p.1 ∩ p.2).Finite} {hfq : (q.1 ∩ q.2).Finite}
    {hfs : ((hSup p q).1 ∩ (hSup p q).2).Finite} {ω : G.GraphEnd}
    (h1 : G.EndOnRight ω p hfp) (h2 : G.EndOnRight ω q hfq) :
    G.EndOnRight ω (hSup p q) hfs := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N₁, hN₁⟩ := (endOnRight_toEnd_iff hp hfp).mp h1
    obtain ⟨N₂, hN₂⟩ := (endOnRight_toEnd_iff hq hfq).mp h2
    refine (endOnRight_toEnd_iff (hp.hSup hq) hfs).mpr ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have a := hN₁ n ((le_max_left _ _).trans hn)
    have b := hN₂ n ((le_max_right _ _).trans hn)
    exact ⟨⟨a.1, b.1⟩, fun h ↦ h.elim a.2 b.2⟩

lemma endOnLeft_sepSup_of_left {p q : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hq : G.IsSeparation q.1 q.2) {hfp : (p.1 ∩ p.2).Finite}
    {hfs : ((hSup p q).1 ∩ (hSup p q).2).Finite} {ω : G.GraphEnd}
    (h1 : G.EndOnLeft ω p hfp) : G.EndOnLeft ω (hSup p q) hfs := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N, hN⟩ := (endOnLeft_toEnd_iff hp hfp).mp h1
    refine (endOnLeft_toEnd_iff (hp.hSup hq) hfs).mpr ⟨N, fun n hn ↦ ?_⟩
    have a := hN n hn
    exact ⟨.inl a.1, fun h ↦ a.2 h.1⟩

lemma endOnLeft_sepSup_of_right {p q : Set V × Set V} (hp : G.IsSeparation p.1 p.2)
    (hq : G.IsSeparation q.1 q.2) {hfq : (q.1 ∩ q.2).Finite}
    {hfs : ((hSup p q).1 ∩ (hSup p q).2).Finite} {ω : G.GraphEnd}
    (h2 : G.EndOnLeft ω q hfq) : G.EndOnLeft ω (hSup p q) hfs := by
  induction ω using GraphEnd.ind with
  | h r =>
    obtain ⟨N, hN⟩ := (endOnLeft_toEnd_iff hq hfq).mp h2
    refine (endOnLeft_toEnd_iff (hp.hSup hq) hfs).mpr ⟨N, fun n hn ↦ ?_⟩
    have b := hN n hn
    exact ⟨.inr b.1, fun h ↦ b.2 h.2⟩

/-- A separation `p = (A, B)` separates ends `ω₁, ω₂` if `A ∩ B` is finite and `ω₁, ω₂` lie on
strictly opposite sides of `p`. -/
def SeparatesEnds (G : SimpleGraph V) (p : Set V × Set V) (ω₁ ω₂ : G.GraphEnd) : Prop :=
  G.IsSeparation p.1 p.2 ∧ ∃ hfin : (p.1 ∩ p.2).Finite,
    (G.EndOnLeft ω₁ p hfin ∧ G.EndOnRight ω₂ p hfin) ∨
      (G.EndOnRight ω₁ p hfin ∧ G.EndOnLeft ω₂ p hfin)

lemma SeparatesEnds.symm_ends {p : Set V × Set V} {ω₁ ω₂ : G.GraphEnd}
    (h : G.SeparatesEnds p ω₁ ω₂) : G.SeparatesEnds p ω₂ ω₁ := by
  obtain ⟨hsep, hfin, h1 | h2⟩ := h
  · exact ⟨hsep, hfin, .inr ⟨h1.2, h1.1⟩⟩
  · exact ⟨hsep, hfin, .inl ⟨h2.2, h2.1⟩⟩

lemma SeparatesEnds.swap {p : Set V × Set V} {ω₁ ω₂ : G.GraphEnd}
    (h : G.SeparatesEnds p ω₁ ω₂) : G.SeparatesEnds p.swap ω₁ ω₂ := by
  obtain ⟨hsep, hfin, hSide⟩ := h
  have hfin' : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
  refine ⟨hsep.symm, hfin', ?_⟩
  rcases hSide with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · exact .inr ⟨endOnRight_swap_iff.mpr hL, endOnLeft_swap_iff.mpr hR⟩
  · exact .inl ⟨endOnLeft_swap_iff.mpr hR, endOnRight_swap_iff.mpr hL⟩

@[simp] lemma not_separatesEnds_self {p : Set V × Set V} (ω : G.GraphEnd) :
    ¬ G.SeparatesEnds p ω ω := by
  rintro ⟨_, _, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩
  · exact not_endOnLeft_and_endOnRight hL hR
  · exact not_endOnLeft_and_endOnRight hL hR

/-- Any two distinct ends are separated by a finite-order separation. -/
theorem exists_separatesEnds_of_ne {ω₁ ω₂ : G.GraphEnd} (hne : ω₁ ≠ ω₂) :
    ∃ p : Set V × Set V, G.SeparatesEnds p ω₁ ω₂ := by
  have hnot := (GraphEnd.eq_iff_endComponent_eq (ω₁ := ω₁) (ω₂ := ω₂)).not.mp hne
  push Not at hnot
  obtain ⟨K, hK, hCne⟩ := hnot
  let C₁ : Set V := (ω₁.endComponent hK : Set V)
  let p : Set V × Set V := (K ∪ C₁, C₁ᶜ)
  have hsep : G.IsSeparation p.1 p.2 := by
    refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
    · ext x; simp only [p, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    · have huC : u ∈ C₁ := hu.1.resolve_left fun huK ↦ hu.2 fun huC1 ↦
        (ω₁.endComponent hK).notMem_of_mem huC1 huK
      have hvK : v ∉ K := fun h ↦ hv.2 (.inl h)
      have hvC : v ∈ C₁ := (ω₁.endComponent hK).mem_of_adj u v huC hvK hadj
      exact hv.1 hvC
  have hinter : p.1 ∩ p.2 = K := by
    ext x; simp only [p, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right hnot,
      fun hxK ↦ ⟨.inl hxK, fun hxC ↦ (ω₁.endComponent hK).notMem_of_mem hxC hxK⟩⟩
  have hfin : (p.1 ∩ p.2).Finite := hinter ▸ hK
  have hdiff1 : p.1 \ p.2 = C₁ := by
    ext x; simp only [p, Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_not]
    exact ⟨fun ⟨_, hxC⟩ ↦ hxC, fun hxC ↦ ⟨.inr hxC, hxC⟩⟩
  have hdiff2 : p.2 \ p.1 = (K ∪ C₁)ᶜ := by
    ext x; simp only [p, Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, not_or]
    exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2⟩⟩
  have aux : ∀ (ω : G.GraphEnd), (ω.endComponent hfin : Set V) = (ω.endComponent hK : Set V) := by
    intro ω
    have aux' : ∀ {S₁ S₂ : Set V} (_h : S₁ = S₂) (h1 : S₁.Finite) (h2 : S₂.Finite),
        (ω.endComponent h1 : Set V) = (ω.endComponent h2 : Set V) := by
      rintro _ _ rfl _ _; rfl
    exact aux' hinter hfin hK
  refine ⟨p, hsep, hfin, .inl ⟨?_, ?_⟩⟩
  · change (ω₁.endComponent hfin : Set V) ⊆ p.1 \ p.2
    rw [aux ω₁, hdiff1]
  · change (ω₂.endComponent hfin : Set V) ⊆ p.2 \ p.1
    rw [aux ω₂, hdiff2]
    intro x hx
    refine fun hxKC ↦ hxKC.elim ((ω₂.endComponent hK).notMem_of_mem hx) fun hxC1 ↦ hCne ?_
    exact hxC1.2.symm.trans hx.2

/-- Minimum separator order needed to separate two ends `ω₁` and `ω₂`. -/
noncomputable def minEndSepOrder (G : SimpleGraph V) (ω₁ ω₂ : G.GraphEnd) : ℕ :=
  sInf {m : ℕ | ∃ p : Set V × Set V, G.SeparatesEnds p ω₁ ω₂ ∧ (p.1 ∩ p.2).ncard = m}

@[simp] lemma minEndSepOrder_self (ω : G.GraphEnd) : G.minEndSepOrder ω ω = 0 := by
  have hemp : {m : ℕ | ∃ p : Set V × Set V, G.SeparatesEnds p ω ω ∧ (p.1 ∩ p.2).ncard = m} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h, _⟩ ↦ not_separatesEnds_self ω h
  simp only [minEndSepOrder, hemp, Nat.sInf_empty]

lemma minEndSepOrder_comm (ω₁ ω₂ : G.GraphEnd) :
    G.minEndSepOrder ω₁ ω₂ = G.minEndSepOrder ω₂ ω₁ := by
  simp only [minEndSepOrder]
  congr 1; ext m
  exact exists_congr fun q ↦
    ⟨fun ⟨hs, hc⟩ ↦ ⟨hs.symm_ends, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hs.symm_ends, hc⟩⟩

theorem minEndSepOrder_le {p : Set V × Set V} {ω₁ ω₂ : G.GraphEnd}
    (h : G.SeparatesEnds p ω₁ ω₂) : G.minEndSepOrder ω₁ ω₂ ≤ (p.1 ∩ p.2).ncard :=
  Nat.sInf_le ⟨p, h, rfl⟩

theorem exists_minEndSepOrder {ω₁ ω₂ : G.GraphEnd} (hne : ω₁ ≠ ω₂) :
    ∃ p : Set V × Set V, G.SeparatesEnds p ω₁ ω₂ ∧ (p.1 ∩ p.2).ncard = G.minEndSepOrder ω₁ ω₂ := by
  obtain ⟨p₀, hp₀⟩ := exists_separatesEnds_of_ne hne
  exact Nat.sInf_mem (s := {m : ℕ | ∃ p, G.SeparatesEnds p ω₁ ω₂ ∧ (p.1 ∩ p.2).ncard = m})
    ⟨(p₀.1 ∩ p₀.2).ncard, p₀, hp₀, rfl⟩

/-- **Automatic tightness**: every separation of minimum order separating two ends is tight. -/
theorem isTightSeparation_of_minEndSepOrder {p : Set V × Set V} {ω₁ ω₂ : G.GraphEnd}
    (h : G.SeparatesEnds p ω₁ ω₂) (hmin : (p.1 ∩ p.2).ncard = G.minEndSepOrder ω₁ ω₂) :
    G.IsTightSeparation p.1 p.2 := by
  have helper : ∀ {q : Set V × Set V} {η₁ η₂ : G.GraphEnd} (hq : G.IsSeparation q.1 q.2)
      (hfq : (q.1 ∩ q.2).Finite) (hL : G.EndOnLeft η₁ q hfq) (hR : G.EndOnRight η₂ q hfq)
      (hminq : (q.1 ∩ q.2).ncard = G.minEndSepOrder η₁ η₂),
      ∀ s ∈ q.1 ∩ q.2, ∃ u ∈ η₁.endComponent hfq, G.Adj s u := by
    intro q η₁ η₂ hq hfq hL hR hminq s hs
    by_contra hno
    push Not at hno
    let C₁ : Set V := (η₁.endComponent hfq : Set V)
    let S' : Set V := (q.1 ∩ q.2) \ {s}
    let q' : Set V × Set V := (S' ∪ C₁, C₁ᶜ)
    have hS'fin : S'.Finite := hfq.subset Set.sdiff_subset
    have hsep' : G.IsSeparation q'.1 q'.2 := by
      refine ⟨?_, fun u hu v hv hadj ↦ ?_⟩
      · ext x; simp only [q', Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
      · have huC : u ∈ C₁ := hu.1.resolve_left fun huS' ↦ hu.2 fun huC1 ↦
          (η₁.endComponent hfq).notMem_of_mem huC1 huS'.1
        have hvS' : v ∉ S' := fun h ↦ hv.2 (.inl h)
        have hvne : v ≠ s := fun h ↦ hno u huC (h ▸ hadj.symm)
        have hvS : v ∉ q.1 ∩ q.2 := fun h ↦ hvS' ⟨h, hvne⟩
        exact hv.1 ((η₁.endComponent hfq).mem_of_adj u v huC hvS hadj)
    have hinter' : q'.1 ∩ q'.2 = S' := by
      ext x; simp only [q', Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_right hnot,
        fun hxS' ↦ ⟨.inl hxS', fun hxC ↦ (η₁.endComponent hfq).notMem_of_mem hxC hxS'.1⟩⟩
    have hfq' : (q'.1 ∩ q'.2).Finite := hinter' ▸ hS'fin
    have hL' : G.EndOnLeft η₁ q' hfq' := by
      induction η₁ using GraphEnd.ind with
      | h r =>
        obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hfq
        refine (endOnLeft_toEnd_iff hsep' hfq').mpr ⟨N, fun n hn ↦ ?_⟩
        exact ⟨.inr (hN n hn), fun hc ↦ hc (hN n hn)⟩
    have hR' : G.EndOnRight η₂ q' hfq' := by
      induction η₂ using GraphEnd.ind with
      | h r =>
        obtain ⟨N, hN⟩ := r.eventually_mem_endComponent hfq
        refine (endOnRight_toEnd_iff hsep' hfq').mpr ⟨N, fun n hn ↦ ?_⟩
        have h2 : r.1 n ∈ q.2 \ q.1 := hR (hN n hn)
        have hnotC1 : r.1 n ∉ C₁ := fun hc ↦ h2.2 (hL hc).1
        have hnotS' : r.1 n ∉ S' := fun hs' ↦ h2.2 hs'.1.1
        exact ⟨hnotC1, fun h ↦ h.elim hnotS' hnotC1⟩
    have hle : G.minEndSepOrder η₁ η₂ ≤ (q'.1 ∩ q'.2).ncard :=
      minEndSepOrder_le ⟨hsep', hfq', .inl ⟨hL', hR'⟩⟩
    have hcard_lt : (q'.1 ∩ q'.2).ncard < (q.1 ∩ q.2).ncard := by
      rw [hinter']
      dsimp only [S']
      have := Set.ncard_sdiff_singleton_add_one hs hfq
      omega
    omega
  have endComp_eq : ∀ (ω : G.GraphEnd) {S₁ S₂ : Set V} (_he : S₁ = S₂)
      (h1 : S₁.Finite) (h2 : S₂.Finite),
      (ω.endComponent h1 : Set V) = (ω.endComponent h2 : Set V) := by
    rintro _ _ _ rfl _ _; rfl
  obtain ⟨hsep, hfin, ⟨hL, hR⟩ | ⟨hR, hL⟩⟩ := h
  · have hmin_symm : (p.swap.1 ∩ p.swap.2).ncard = G.minEndSepOrder ω₂ ω₁ := by
      simpa [Set.inter_comm, minEndSepOrder_comm ω₁ ω₂] using hmin
    have hfin' : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
    refine ⟨hsep, ω₁.endComponent hfin, ω₂.endComponent hfin, hL, hR,
      helper hsep hfin hL hR hmin, fun s hs ↦ ?_⟩
    have hs' : s ∈ p.swap.1 ∩ p.swap.2 := ⟨hs.2, hs.1⟩
    have hL2 : G.EndOnLeft ω₂ p.swap hfin' := endOnLeft_swap_iff.mpr hR
    have hR1 : G.EndOnRight ω₁ p.swap hfin' := endOnRight_swap_iff.mpr hL
    obtain ⟨v, hv, hadj⟩ := helper hsep.symm hfin' hL2 hR1 hmin_symm s hs'
    have hv' : v ∈ (ω₂.endComponent hfin : Set V) :=
      endComp_eq ω₂ (Set.inter_comm p.2 p.1) hfin' hfin ▸ (hv : v ∈ (ω₂.endComponent hfin' : Set V))
    exact ⟨v, hv', hadj⟩
  · have hmin_symm : (p.1 ∩ p.2).ncard = G.minEndSepOrder ω₂ ω₁ :=
      (minEndSepOrder_comm ω₁ ω₂) ▸ hmin
    have hfin' : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
    refine ⟨hsep, ω₂.endComponent hfin, ω₁.endComponent hfin, hL, hR,
      helper hsep hfin hL hR hmin_symm, fun s hs ↦ ?_⟩
    have hs' : s ∈ p.swap.1 ∩ p.swap.2 := ⟨hs.2, hs.1⟩
    have hL1 : G.EndOnLeft ω₁ p.swap hfin' := endOnLeft_swap_iff.mpr hR
    have hR2 : G.EndOnRight ω₂ p.swap hfin' := endOnRight_swap_iff.mpr hL
    obtain ⟨v, hv, hadj⟩ :=
      helper hsep.symm hfin' hL1 hR2 (by simpa [Set.inter_comm] using hmin) s hs'
    have hv' : v ∈ (ω₁.endComponent hfin : Set V) :=
      endComp_eq ω₁ (Set.inter_comm p.2 p.1) hfin' hfin ▸ (hv : v ∈ (ω₁.endComponent hfin' : Set V))
    exact ⟨v, hv', hadj⟩

/-- Action of a graph isomorphism on ends. -/
noncomputable def Iso.mapEnd {W : Type u} {H : SimpleGraph W} (e : G ≃g H) :
    G.GraphEnd → H.GraphEnd :=
  Quotient.lift (fun r ↦ (e.mapRay r).toEnd) fun r₁ r₂ h ↦ by
    apply Quotient.sound
    intro K hK
    have hK' : (e ⁻¹' K).Finite := hK.preimage e.injective.injOn
    obtain ⟨N₁, hN₁⟩ := r₁.eventually_mem_endComponent hK'
    obtain ⟨N₂, hN₂⟩ := r₂.eventually_mem_endComponent hK'
    let M := max N₁ N₂
    have h1 := hN₁ M (le_max_left _ _)
    have h2 : r₂.1 M ∈ r₁.endComponent hK' := h hK' ▸ hN₂ M (le_max_right _ _)
    obtain ⟨w⟩ := ConnectedComponent.exact (h1.2.trans h2.2.symm)
    let ι : G.induce (e ⁻¹' K)ᶜ →g H.induce Kᶜ :=
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        map_rel' := fun h ↦ e.map_rel_iff.mpr h }
    have hreach : (H.induce Kᶜ).Reachable
        ⟨e (r₁.1 M), fun hm ↦ h1.1 hm⟩ ⟨e (r₂.1 M), fun hm ↦ h2.1 hm⟩ := ⟨w.map ι⟩
    have hm1 : (e.mapRay r₁).endComponent hK = H.componentComplMk (fun hm ↦ h1.1 hm) := by
      rw [Ray.endComponent_eq_iff]
      refine ⟨M, fun n hn ↦ ?_⟩
      have hmn := hN₁ n ((le_max_left _ _).trans hn)
      have hrn : (G.induce (e ⁻¹' K)ᶜ).Reachable ⟨r₁.1 M, h1.1⟩ ⟨r₁.1 n, hmn.1⟩ :=
        ConnectedComponent.exact (h1.2.trans hmn.2.symm)
      exact ⟨hmn.1, (ConnectedComponent.sound (hrn.map ι)).symm⟩
    have hm2 : (e.mapRay r₂).endComponent hK = H.componentComplMk (fun hm ↦ h2.1 hm) := by
      rw [Ray.endComponent_eq_iff]
      refine ⟨M, fun n hn ↦ ?_⟩
      have hmn := hN₂ n ((le_max_right _ _).trans hn)
      have hrn : (G.induce (e ⁻¹' K)ᶜ).Reachable ⟨r₂.1 M, h2.1⟩ ⟨r₂.1 n, hmn.1⟩ :=
        ConnectedComponent.exact (h2.2.trans (h hK' ▸ hmn.2).symm)
      exact ⟨hmn.1, (ConnectedComponent.sound (hrn.map ι)).symm⟩
    exact hm1.trans ((ConnectedComponent.sound hreach).trans hm2.symm)

lemma mapEnd_separatesEnds (g : G ≃g G) {p : Set V × Set V} {ω₁ ω₂ : G.GraphEnd}
    (h : G.SeparatesEnds p ω₁ ω₂) :
    G.SeparatesEnds (hMap g p) (g.mapEnd ω₁) (g.mapEnd ω₂) := by
  have hL_map : ∀ {q : Set V × Set V} (hq : G.IsSeparation q.1 q.2) (hfq : (q.1 ∩ q.2).Finite)
      {ω : G.GraphEnd}, G.EndOnLeft ω q hfq →
      G.EndOnLeft (g.mapEnd ω) (hMap g q) (hMap_inter g q ▸ hfq.image g) := by
    intro q hq hfq ω hL
    induction ω using GraphEnd.ind with
    | h r =>
      obtain ⟨N, hN⟩ := (endOnLeft_toEnd_iff hq hfq).mp hL
      refine (endOnLeft_toEnd_iff (sepMap_isSeparation g hq) _).mpr ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn
      exact ⟨⟨r.1 n, h1.1, rfl⟩, fun ⟨z, hz2, hzeq⟩ ↦ h1.2 (g.injective hzeq ▸ hz2)⟩
  obtain ⟨hsep, hfin, hSide⟩ := h
  have hfin' : ((hMap g p).1 ∩ (hMap g p).2).Finite := hMap_inter g p ▸ hfin.image g
  have hfin_sw : (p.swap.1 ∩ p.swap.2).Finite := by simpa [Set.inter_comm] using hfin
  refine ⟨sepMap_isSeparation g hsep, hfin', ?_⟩
  rcases hSide with ⟨hL, hR⟩ | ⟨hR, hL⟩
  · left
    refine ⟨hL_map hsep hfin hL, ?_⟩
    have := hL_map hsep.symm hfin_sw (endOnLeft_swap_iff.mpr hR)
    exact endOnLeft_swap_iff.mp this
  · right
    refine ⟨?_, hL_map hsep hfin hL⟩
    have := hL_map hsep.symm hfin_sw (endOnLeft_swap_iff.mpr hR)
    exact endOnLeft_swap_iff.mp this

@[simp] lemma mapEnd_symm_mapEnd (g : G ≃g G) (ω : G.GraphEnd) :
    g.symm.mapEnd (g.mapEnd ω) = ω := by
  induction ω using GraphEnd.ind with
  | h r =>
    apply Quotient.sound
    intro K hK
    have heq : g.symm.mapRay (g.mapRay r) = r := by
      ext n; exact g.symm_apply_apply (r.1 n)
    rw [heq]

lemma minEndSepOrder_mapEnd (g : G ≃g G) (ω₁ ω₂ : G.GraphEnd) :
    G.minEndSepOrder (g.mapEnd ω₁) (g.mapEnd ω₂) = G.minEndSepOrder ω₁ ω₂ := by
  apply le_antisymm
  · by_cases hne : ω₁ = ω₂
    · subst hne; rw [minEndSepOrder_self, minEndSepOrder_self]
    · obtain ⟨p, hp, hcard⟩ := exists_minEndSepOrder hne
      have hle := minEndSepOrder_le (mapEnd_separatesEnds g hp)
      rw [hMap_inter, Set.ncard_image_of_injective _ g.injective, hcard] at hle
      exact hle
  · by_cases hne : g.mapEnd ω₁ = g.mapEnd ω₂
    · have h1 : ω₁ = ω₂ := by
        have := congrArg g.symm.mapEnd hne
        rwa [mapEnd_symm_mapEnd, mapEnd_symm_mapEnd] at this
      subst h1; rw [minEndSepOrder_self, minEndSepOrder_self]
    · obtain ⟨p, hp, hcard⟩ := exists_minEndSepOrder hne
      have hle := minEndSepOrder_le (mapEnd_separatesEnds g.symm hp)
      rw [mapEnd_symm_mapEnd, mapEnd_symm_mapEnd, hMap_inter,
        Set.ncard_image_of_injective _ g.symm.injective, hcard] at hle
      exact hle

end SimpleGraph
