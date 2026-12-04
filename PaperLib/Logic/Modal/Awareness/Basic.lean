module

public import PaperLib.Logic.Modal.Correspondence

/-!
# Unawareness Frames, Multi-Agent Kripke Spaces, and Fagin–Halpern Awareness Structures

This module develops the semantic carriers of multi-agent epistemic logic with awareness over an
arbitrary agent type `Ag` and propositional-variable type `At` under standard Lean axioms:

- **Heifetz–Meier–Schipper (HMS) unawareness frames (`EpistemicAwareness.UnawarenessFrame`)**:
  complete lattices `(SIdx, ≤)` indexing pairwise disjoint non-empty state-spaces `Space i`
  equipped with surjective, identity-preserving, functorial downwards projections
  `proj : i ≤ j → Space j → Space i`, upwards closures (`upwardsClosure`, `setUpwardsClosure`),
  and possibility correspondences `poss : Ag → (Σ i, Space i) → Set (Σ i, Space i)` satisfying
  Confinement (`conf`), Generalized Reflexivity (`gref`), Stationarity (`stat`), Projections
  Preserve Ignorance (`ppi`), and Projections Preserve Knowledge (`ppk`), together with the exact
  lattice-meet law `possBase_proj_eq_inf` (`S(Π_a(r_i^j(x))) = i ⊓ S(Π_a(x))`).
- **Syntax-free HMS events (`EpistemicAwareness.Event`) and HMS spaces
  (`EpistemicAwareness.HMSSpace`)**: events `(D^↑, S)` represented by base index `base : SIdx` and
  subset `carrier : Set (Space base)`, uniqueness of the base space for non-empty events
  (`Event.base_eq_of_set_eq_of_nonempty`), event operations (`Event.neg`, `Event.conj`,
  `Event.inf`, `Event.know`, `Event.aware`), atomic valuations `val : At → Event frame`, and
  defined-atom sets `HMSSpace.definedAtoms` preserving binary meets (`definedAtoms_inf`).
- **Multi-agent Kripke spaces (`EpistemicAwareness.KripkeSpace`) and Fagin–Halpern awareness
  structures (`EpistemicAwareness.AwarenessStructure`)**: multi-agent accessibility relations
  `Ag → SetRel W W`, information cells `infoCell`, vocabulary restrictions `restrict`, and
  syntactic awareness maps `aware : Ag → W → Set Form` with propositional generation
  (`IsPropGenerated`), knowing awareness (`KnowsAwareness`), propositional determination
  (`IsPropDetermined`), and upward awareness persistence (`UpwardAware`).

## Main declarations

- `EpistemicAwareness.UnawarenessFrame`, `EpistemicAwareness.UnawarenessFrame.upwardsClosure`,
  `EpistemicAwareness.UnawarenessFrame.setUpwardsClosure`,
  `EpistemicAwareness.UnawarenessFrame.possBase`,
  `EpistemicAwareness.UnawarenessFrame.possBase_proj_eq_inf`,
  `EpistemicAwareness.UnawarenessFrame.card_space_le_of_le`
- `EpistemicAwareness.Event`, `EpistemicAwareness.Event.set`, `EpistemicAwareness.Event.neg`,
  `EpistemicAwareness.Event.conj`, `EpistemicAwareness.Event.inf`,
  `EpistemicAwareness.Event.know`, `EpistemicAwareness.Event.aware`,
  `EpistemicAwareness.Event.base_eq_of_set_eq_of_nonempty`
- `EpistemicAwareness.HMSSpace`, `EpistemicAwareness.HMSSpace.definedAtoms`,
  `EpistemicAwareness.HMSSpace.definedAtoms_inf`, `EpistemicAwareness.HMSSpace.vocabBase`
- `EpistemicAwareness.KripkeSpace`, `EpistemicAwareness.KripkeSpace.infoCell`,
  `EpistemicAwareness.KripkeSpace.restrict`
- `EpistemicAwareness.AwarenessStructure`,
  `EpistemicAwareness.AwarenessStructure.IsPropGenerated`,
  `EpistemicAwareness.AwarenessStructure.KnowsAwareness`,
  `EpistemicAwareness.AwarenessStructure.IsPropDetermined`,
  `EpistemicAwareness.AwarenessStructure.UpwardAware`
- `EpistemicAwareness.twoSpaceHMSSpace`, `EpistemicAwareness.twoWorldAwarenessStructure`

## Source correspondence

- `\label{sec:eab_carriers}`:
  - `\label{def:eab_unawareness_frame}`: `EpistemicAwareness.UnawarenessFrame`,
    `EpistemicAwareness.UnawarenessFrame.upwardsClosure`,
    `EpistemicAwareness.UnawarenessFrame.setUpwardsClosure`,
    `EpistemicAwareness.UnawarenessFrame.possBase`,
    `EpistemicAwareness.UnawarenessFrame.projState`.
  - `\label{prop:eab_frame_meet_and_card}`:
    `EpistemicAwareness.UnawarenessFrame.card_space_le_of_le`,
    `EpistemicAwareness.UnawarenessFrame.poss_nonempty`,
    `EpistemicAwareness.UnawarenessFrame.poss_projState_possBase`,
    `EpistemicAwareness.UnawarenessFrame.possBase_le_of_le`,
    `EpistemicAwareness.UnawarenessFrame.possBase_proj_eq_inf`,
    `EpistemicAwareness.UnawarenessFrame.poss_proj_eq_image`.
  - `\label{def:eab_hms_events_spaces}`: `EpistemicAwareness.Event`,
    `EpistemicAwareness.Event.set`, `EpistemicAwareness.Event.neg`,
    `EpistemicAwareness.Event.conj`, `EpistemicAwareness.Event.inf`,
    `EpistemicAwareness.Event.know`, `EpistemicAwareness.Event.aware`,
    `EpistemicAwareness.HMSSpace`, `EpistemicAwareness.HMSSpace.definedAtoms`,
    `EpistemicAwareness.HMSSpace.vocabBase`.
  - `\label{prop:eab_hms_event_properties}`:
    `EpistemicAwareness.Event.base_eq_of_set_eq_of_nonempty`,
    `EpistemicAwareness.Event.mem_neg_set_iff`,
    `EpistemicAwareness.Event.mem_conj_set_iff`,
    `EpistemicAwareness.Event.mem_inf_set_iff`,
    `EpistemicAwareness.Event.mem_know_set_iff`,
    `EpistemicAwareness.Event.mem_aware_set_iff`,
    `EpistemicAwareness.HMSSpace.definedAtoms_inf`,
    `EpistemicAwareness.HMSSpace.definedAtoms_vocabBase_definedAtoms`.
  - `\label{def:eab_kripke_fh_structures}`: `EpistemicAwareness.KripkeSpace`,
    `EpistemicAwareness.KripkeSpace.infoCell`, `EpistemicAwareness.KripkeSpace.restrict`,
    `EpistemicAwareness.AwarenessStructure`,
    `EpistemicAwareness.AwarenessStructure.IsPropGenerated`,
    `EpistemicAwareness.AwarenessStructure.KnowsAwareness`,
    `EpistemicAwareness.AwarenessStructure.IsPropDetermined`,
    `EpistemicAwareness.AwarenessStructure.UpwardAware`.
  - `\label{prop:eab_fh_awareness_persistence}`:
    `EpistemicAwareness.AwarenessStructure.upwardAware_of_knowsAwareness`,
    `EpistemicAwareness.AwarenessStructure.knowsAwareness_of_upwardAware_of_symm`,
    `EpistemicAwareness.twoSpaceHMSSpace`,
    `EpistemicAwareness.twoWorldAwarenessStructure`.
-/

public section

namespace EpistemicAwareness

universe u v s w

/-! ### Heifetz–Meier–Schipper Unawareness Frames and Events -/

section HMSCarriers

/-- A Heifetz–Meier–Schipper unawareness frame over agent type `Ag` and complete lattice
`SIdx` of state-space indices, where each index `i : SIdx` carries a non-empty state-space
`Space i` and every pair `i ≤ j` carries a surjective downwards projection `proj` commuting with
identities and compositions, together with possibility correspondences `poss` satisfying
Confinement, Generalized Reflexivity, Stationarity, Projections Preserve Ignorance, and
Projections Preserve Knowledge. -/
structure UnawarenessFrame (Ag : Type u) (SIdx : Type s) (Space : SIdx → Type w)
    [CompleteLattice SIdx] [∀ i, Nonempty (Space i)] where
  /-- Downwards projection `r_i^j : Space j → Space i` for `i ≤ j`. -/
  proj : ∀ {i j : SIdx}, i ≤ j → Space j → Space i
  /-- Every downwards projection is surjective. -/
  proj_surj : ∀ {i j : SIdx} (h : i ≤ j), Function.Surjective (proj h)
  /-- Projection from a state-space to itself is the identity map. -/
  proj_self : ∀ (i : SIdx) (x : Space i), proj le_rfl x = x
  /-- Projections commute along chains `i ≤ j ≤ k`. -/
  proj_comp : ∀ {i j k : SIdx} (hij : i ≤ j) (hjk : j ≤ k) (x : Space k),
    proj (hij.trans hjk) x = proj hij (proj hjk x)
  /-- Agent possibility correspondence assigning to each state `w ∈ Ω_F` its information cell. -/
  poss : Ag → (Σ i, Space i) → Set (Σ i, Space i)
  /-- Confinement (`Conf`): `Π_a(w)` is contained in a single state-space at or below `w.1`. -/
  conf : ∀ a (w : Σ i, Space i), ∃ i ≤ w.1, ∀ v ∈ poss a w, v.1 = i
  /-- Generalized Reflexivity (`Gref`): every state `w` belongs to `(Π_a(w))^↑`. -/
  gref : ∀ a (w : Σ i, Space i), ∃ v ∈ poss a w, ∃ h : v.1 ≤ w.1, proj h w.2 = v.2
  /-- Stationarity (`Stat`): `v ∈ Π_a(w)` implies `Π_a(v) = Π_a(w)`. -/
  stat : ∀ a {w v : Σ i, Space i}, v ∈ poss a w → poss a v = poss a w
  /-- Projections Preserve Ignorance (`PPI`): `(Π_a(w))^↑ ⊆ (Π_a(r_i^j(w)))^↑`. -/
  ppi : ∀ a {i j : SIdx} (h : i ≤ j) (x : Space j),
    ∀ u : Σ m, Space m,
      (∃ v ∈ poss a ⟨j, x⟩, ∃ hv : v.1 ≤ u.1, proj hv u.2 = v.2) →
      (∃ v' ∈ poss a ⟨i, proj h x⟩, ∃ hv' : v'.1 ≤ u.1, proj hv' u.2 = v'.2)
  /-- Projections Preserve Knowledge (`PPK`): if `i ≤ j ≤ k` and `Π_a(⟨k, x⟩) ⊆ S_j`, then
  `r_i^j(Π_a(⟨k, x⟩)) = Π_a(r_i^k(⟨k, x⟩))`. -/
  ppk : ∀ a {i j k : SIdx} (hij : i ≤ j) (hjk : j ≤ k) (x : Space k),
    (∀ v ∈ poss a ⟨k, x⟩, v.1 = j) →
    ∀ u : Σ m, Space m,
      u ∈ poss a ⟨i, proj (hij.trans hjk) x⟩ ↔
      ∃ v ∈ poss a ⟨k, x⟩, ∃ hv : v.1 = j, u = ⟨i, proj hij (hv ▸ v.2)⟩

attribute [simp] UnawarenessFrame.proj_self

namespace UnawarenessFrame

variable {Ag : Type u} {SIdx : Type s} {Space : SIdx → Type w}
  [CompleteLattice SIdx] [∀ i, Nonempty (Space i)] (F : UnawarenessFrame Ag SIdx Space)

/-- Upwards closure `D^↑ = ⋃_{j ≥ i} (r_i^j)⁻¹(D)` of a subset `D ⊆ Space i` inside
`Σ j, Space j`. -/
def upwardsClosure (i : SIdx) (D : Set (Space i)) : Set (Σ j, Space j) :=
  {w : Σ j, Space j | ∃ h : i ≤ w.1, F.proj h w.2 ∈ D}

/-- Definitional expansion of `UnawarenessFrame.upwardsClosure`. -/
theorem upwardsClosure_def (i : SIdx) (D : Set (Space i)) :
    F.upwardsClosure i D = {w : Σ j, Space j | ∃ h : i ≤ w.1, F.proj h w.2 ∈ D} := by rfl

/-- Membership characterization for `UnawarenessFrame.upwardsClosure`. -/
@[simp, grind =]
theorem mem_upwardsClosure_iff {i : SIdx} {D : Set (Space i)} {w : Σ j, Space j} :
    w ∈ F.upwardsClosure i D ↔ ∃ h : i ≤ w.1, F.proj h w.2 ∈ D := by rfl

/-- A state `⟨i, x⟩` in the base space `i` belongs to `D^↑` if and only if `x ∈ D`. -/
theorem mk_mem_upwardsClosure_iff {i : SIdx} {D : Set (Space i)} {x : Space i} :
    (⟨i, x⟩ : Σ j, Space j) ∈ F.upwardsClosure i D ↔ x ∈ D := by
  rw [mem_upwardsClosure_iff]
  constructor
  · rintro ⟨h, hx⟩
    have hl : h = le_rfl := Subsingleton.elim _ _
    subst hl
    rwa [F.proj_self] at hx
  · intro hx
    exact ⟨le_rfl, by simpa using hx⟩

/-- Upwards closure is monotone in the subset `D ⊆ Space i`. -/
theorem upwardsClosure_mono {i : SIdx} {D₁ D₂ : Set (Space i)} (hD : D₁ ⊆ D₂) :
    F.upwardsClosure i D₁ ⊆ F.upwardsClosure i D₂ := by
  rintro w hw
  rw [mem_upwardsClosure_iff] at hw ⊢
  obtain ⟨h, hx⟩ := hw
  exact ⟨h, hD hx⟩

/-- Two subsets `D₁, D₂ ⊆ Space i` with equal upwards closures are equal. -/
theorem eq_of_upwardsClosure_eq {i : SIdx} {D₁ D₂ : Set (Space i)}
    (h : F.upwardsClosure i D₁ = F.upwardsClosure i D₂) : D₁ = D₂ := by
  ext x
  have hx := Set.ext_iff.mp h ⟨i, x⟩
  simpa only [mk_mem_upwardsClosure_iff] using hx

/-- Upwards closure of an arbitrary subset `E ⊆ Σ j, Space j`. -/
def setUpwardsClosure (E : Set (Σ j, Space j)) : Set (Σ j, Space j) :=
  {u : Σ j, Space j | ∃ v ∈ E, ∃ h : v.1 ≤ u.1, F.proj h u.2 = v.2}

/-- Definitional expansion of `UnawarenessFrame.setUpwardsClosure`. -/
theorem setUpwardsClosure_def (E : Set (Σ j, Space j)) :
    F.setUpwardsClosure E = {u : Σ j, Space j | ∃ v ∈ E, ∃ h : v.1 ≤ u.1, F.proj h u.2 = v.2} := by
  rfl

/-- Membership characterization for `UnawarenessFrame.setUpwardsClosure`. -/
@[simp, grind =]
theorem mem_setUpwardsClosure_iff {E : Set (Σ j, Space j)} {u : Σ j, Space j} :
    u ∈ F.setUpwardsClosure E ↔ ∃ v ∈ E, ∃ h : v.1 ≤ u.1, F.proj h u.2 = v.2 := by rfl

/-- Every set `E` is contained in its upwards closure. -/
theorem subset_setUpwardsClosure (E : Set (Σ j, Space j)) :
    E ⊆ F.setUpwardsClosure E := by
  intro v hv
  rw [mem_setUpwardsClosure_iff]
  exact ⟨v, hv, le_rfl, F.proj_self v.1 v.2⟩

/-- When `E` is supported on fiber `i`, `setUpwardsClosure E` equals `upwardsClosure i` of the
fiber slice. -/
theorem setUpwardsClosure_eq_upwardsClosure {E : Set (Σ j, Space j)} {i : SIdx}
    (hE : ∀ v ∈ E, v.1 = i) :
    F.setUpwardsClosure E =
      F.upwardsClosure i {x : Space i | (⟨i, x⟩ : Σ j, Space j) ∈ E} := by
  ext ⟨j, y⟩
  simp only [mem_setUpwardsClosure_iff, mem_upwardsClosure_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, z⟩, hv, hk, hy⟩
    have hki : k = i := hE ⟨k, z⟩ hv
    subst hki
    exact ⟨hk, hy ▸ hv⟩
  · rintro ⟨hi, hy⟩
    exact ⟨⟨i, F.proj hi y⟩, hy, hi, rfl⟩

/-- Every possibility set `F.poss a w` is non-empty by Generalized Reflexivity. -/
theorem poss_nonempty (a : Ag) (w : Σ i, Space i) : (F.poss a w).Nonempty := by
  obtain ⟨v, hv, _⟩ := F.gref a w
  exact ⟨v, hv⟩

/-- For `i ≤ j`, surjectivity of `F.proj h` implies `#(Space i) ≤ #(Space j)`. -/
theorem card_space_le_of_le (F : UnawarenessFrame Ag SIdx Space) {i j : SIdx} (h : i ≤ j) :
    Cardinal.mk (Space i) ≤ Cardinal.mk (Space j) :=
  Cardinal.mk_le_of_surjective (F.proj_surj h)

/-- Unique state-space index `i₀ ≤ w.1` containing `F.poss a w`. -/
noncomputable def possBase (a : Ag) (w : Σ i, Space i) : SIdx :=
  Classical.choose (F.conf a w)

/-- Definitional expansion of `UnawarenessFrame.possBase`. -/
theorem possBase_def (a : Ag) (w : Σ i, Space i) :
    F.possBase a w = Classical.choose (F.conf a w) := by rfl

/-- The target space `F.possBase a w` is at or below `w.1`. -/
theorem possBase_le (a : Ag) (w : Σ i, Space i) : F.possBase a w ≤ w.1 := by
  rw [possBase_def]
  exact (Classical.choose_spec (F.conf a w)).1

/-- Every state in `F.poss a w` lies in fiber `F.possBase a w`. -/
theorem poss_fst_eq_possBase {a : Ag} {w v : Σ i, Space i} (hv : v ∈ F.poss a w) :
    v.1 = F.possBase a w := by
  rw [possBase_def]
  exact (Classical.choose_spec (F.conf a w)).2 v hv

/-- Uniqueness of the target fiber index for `F.poss a w`: if `v ∈ F.poss a w`, then
`F.possBase a w = v.1`. -/
theorem possBase_eq_of_mem {a : Ag} {w v : Σ i, Space i} (hv : v ∈ F.poss a w) :
    F.possBase a w = v.1 :=
  (F.poss_fst_eq_possBase hv).symm

/-- Generalized Reflexivity refined to `F.possBase a w`: projecting `w` to `F.possBase a w`
lands inside `F.poss a w`. -/
theorem proj_possBase_mem_poss (a : Ag) (w : Σ i, Space i) :
    (⟨F.possBase a w, F.proj (F.possBase_le a w) w.2⟩ : Σ i, Space i) ∈ F.poss a w := by
  obtain ⟨v, hv, hvw, hproj⟩ := F.gref a w
  have hv1 : v.1 = F.possBase a w := F.poss_fst_eq_possBase hv
  rcases v with ⟨j, y⟩
  simp only at hv1 hvw hproj
  subst hv1
  have hl : F.possBase_le a w = hvw := Subsingleton.elim _ _
  rw [hl, hproj]
  exact hv

/-- Downwards projection of a state `w` to any lower space `i ≤ w.1` inside the disjoint union
`Σ j, Space j`. -/
@[expose] def projState {i : SIdx} (w : Σ j, Space j) (h : i ≤ w.1) : Σ j, Space j :=
  ⟨i, F.proj h w.2⟩

/-- Definitional expansion of `UnawarenessFrame.projState`. -/
theorem projState_def {i : SIdx} (w : Σ j, Space j) (h : i ≤ w.1) :
    F.projState w h = ⟨i, F.proj h w.2⟩ := rfl

/-- Projecting a state `w` to `w.1` returns `w`. -/
@[simp, grind =]
theorem projState_self (w : Σ j, Space j) : F.projState w le_rfl = w := by
  rcases w with ⟨i, x⟩
  simp [projState_def]

/-- Projections of states in `Σ j, Space j` compose along `i ≤ j ≤ w.1`. -/
theorem projState_comp {i j : SIdx} (w : Σ k, Space k) (hij : i ≤ j) (hjw : j ≤ w.1) :
    F.projState w (hij.trans hjw) = F.projState (F.projState w hjw) hij := by
  rcases w with ⟨k, x⟩
  simp only [projState_def, Sigma.mk.inj_iff, heq_eq_eq, true_and]
  exact F.proj_comp hij hjw x

/-- If `w ∈ F.upwardsClosure i D` and `h : i ≤ w.1`, then `F.proj h w.2 ∈ D`. -/
theorem proj_mem_of_mem_upwardsClosure {i : SIdx} {D : Set (Space i)} {w : Σ j, Space j}
    (hw : w ∈ F.upwardsClosure i D) (h : i ≤ w.1) : F.proj h w.2 ∈ D := by
  rw [mem_upwardsClosure_iff] at hw
  obtain ⟨h', hx⟩ := hw
  have hl : h = h' := Subsingleton.elim _ _
  rwa [hl]

/-- If `u` projects down to `w` (`h : w.1 ≤ u.1` and `F.proj h u.2 = w.2`), then `u` belongs to
`F.upwardsClosure i D` whenever `w` does. -/
theorem mem_upwardsClosure_of_proj {i : SIdx} {D : Set (Space i)} {w u : Σ j, Space j}
    (hw : w ∈ F.upwardsClosure i D) (h : w.1 ≤ u.1) (hproj : F.proj h u.2 = w.2) :
    u ∈ F.upwardsClosure i D := by
  rw [mem_upwardsClosure_iff] at hw ⊢
  obtain ⟨hiw, hx⟩ := hw
  refine ⟨hiw.trans h, ?_⟩
  rw [F.proj_comp hiw h u.2, hproj]
  exact hx

/-- If `w ∈ F.upwardsClosure i D` and `i ≤ j ≤ w.1`, then `F.projState w hjw` also belongs to
`F.upwardsClosure i D`. -/
theorem projState_mem_upwardsClosure {i j : SIdx} {D : Set (Space i)} {w : Σ k, Space k}
    (hw : w ∈ F.upwardsClosure i D) (hij : i ≤ j) (hjw : j ≤ w.1) :
    F.projState w hjw ∈ F.upwardsClosure i D := by
  rw [mem_upwardsClosure_iff] at hw ⊢
  obtain ⟨hiw, hx⟩ := hw
  refine ⟨hij, ?_⟩
  simp only [projState_def]
  rw [← F.proj_comp hij hjw w.2]
  exact hx

/-- `F.poss a (F.projState w (F.possBase_le a w))` equals `F.poss a w`. -/
theorem poss_projState_possBase (a : Ag) (w : Σ i, Space i) :
    F.poss a (F.projState w (F.possBase_le a w)) = F.poss a w :=
  F.stat a (F.proj_possBase_mem_poss a w)

/-- Monotonicity of `possBase` along downwards projections (`PPI` + `Gref`): for `h : i ≤ j`,
`F.possBase a ⟨i, F.proj h x⟩ ≤ F.possBase a ⟨j, x⟩`. -/
theorem possBase_le_of_le (a : Ag) {i j : SIdx} (h : i ≤ j) (x : Space j) :
    F.possBase a ⟨i, F.proj h x⟩ ≤ F.possBase a ⟨j, x⟩ := by
  obtain ⟨v, hv⟩ := F.poss_nonempty a ⟨j, x⟩
  have hppi := F.ppi a h x v ⟨v, hv, le_rfl, F.proj_self v.1 v.2⟩
  rcases hppi with ⟨v', hv', hle, _⟩
  rw [← F.poss_fst_eq_possBase hv', ← F.poss_fst_eq_possBase hv]
  exact hle

/-- Exact lattice-meet law for possibility bases (`Conf`, `Gref`, `PPI`, and `PPK`): for any
`h : i ≤ j` and `x : Space j`, `F.possBase a ⟨i, F.proj h x⟩ = i ⊓ F.possBase a ⟨j, x⟩`. -/
theorem possBase_proj_eq_inf (a : Ag) {i j : SIdx} (h : i ≤ j) (x : Space j) :
    F.possBase a ⟨i, F.proj h x⟩ = i ⊓ F.possBase a ⟨j, x⟩ := by
  apply le_antisymm
  · exact le_inf (F.possBase_le a ⟨i, F.proj h x⟩) (F.possBase_le_of_le a h x)
  · set k := F.possBase a ⟨j, x⟩
    have hkj : k ≤ j := F.possBase_le a ⟨j, x⟩
    have hik_k : i ⊓ k ≤ k := inf_le_right
    have hik_i : i ⊓ k ≤ i := inf_le_left
    have hmem : ∀ v ∈ F.poss a ⟨j, x⟩, v.1 = k := fun v hv ↦ F.poss_fst_eq_possBase hv
    obtain ⟨v₀, hv₀⟩ := F.poss_nonempty a ⟨j, x⟩
    have hv₀k : v₀.1 = k := hmem v₀ hv₀
    let u₀ : Σ m, Space m := ⟨i ⊓ k, F.proj hik_k (hv₀k ▸ v₀.2)⟩
    have hu₀ : u₀ ∈ F.poss a ⟨i ⊓ k, F.proj (hik_k.trans hkj) x⟩ :=
      (F.ppk a hik_k hkj x hmem u₀).mpr ⟨v₀, hv₀, hv₀k, rfl⟩
    have hcomp : F.proj (hik_k.trans hkj) x = F.proj hik_i (F.proj h x) := by
      rw [← F.proj_comp hik_i h x]
    have hbase : F.possBase a ⟨i ⊓ k, F.proj hik_i (F.proj h x)⟩ = i ⊓ k := by
      rw [← hcomp]
      exact F.possBase_eq_of_mem hu₀
    calc
      i ⊓ k = F.possBase a ⟨i ⊓ k, F.proj hik_i (F.proj h x)⟩ := hbase.symm
      _ ≤ F.possBase a ⟨i, F.proj h x⟩ := F.possBase_le_of_le a hik_i (F.proj h x)

/-- Exact image formula for `F.poss a ⟨i, F.proj h x⟩` along any projection `h : i ≤ j`. -/
theorem poss_proj_eq_image (a : Ag) {i j : SIdx} (h : i ≤ j) (x : Space j)
    (u : Σ m, Space m) :
    u ∈ F.poss a ⟨i, F.proj h x⟩ ↔
      ∃ v ∈ F.poss a ⟨j, x⟩,
        ∃ hv : v.1 = F.possBase a ⟨j, x⟩,
          u = ⟨F.possBase a ⟨i, F.proj h x⟩,
            F.proj ((F.possBase_proj_eq_inf a h x).trans_le inf_le_right) (hv ▸ v.2)⟩ := by
  set m := F.possBase a ⟨i, F.proj h x⟩
  set k := F.possBase a ⟨j, x⟩
  have hmk : m ≤ k := (F.possBase_proj_eq_inf a h x).trans_le inf_le_right
  have hmi : m ≤ i := F.possBase_le a ⟨i, F.proj h x⟩
  have hkj : k ≤ j := F.possBase_le a ⟨j, x⟩
  have hmem : ∀ v ∈ F.poss a ⟨j, x⟩, v.1 = k := fun v hv ↦ F.poss_fst_eq_possBase hv
  have hstat : F.poss a ⟨i, F.proj h x⟩ = F.poss a ⟨m, F.proj hmi (F.proj h x)⟩ :=
    (F.poss_projState_possBase a ⟨i, F.proj h x⟩).symm
  have hproj_eq : F.proj hmi (F.proj h x) = F.proj (hmk.trans hkj) x := by
    rw [← F.proj_comp hmi h x]
  rw [hstat, hproj_eq]
  exact F.ppk a hmk hkj x hmem u

end UnawarenessFrame

/-- An event in an unawareness frame `F`, represented canonically by its base state-space index
`base : SIdx` and base subset `carrier : Set (Space base)` (denoting `(carrier^↑, base)`). -/
@[ext]
structure Event {Ag : Type u} {SIdx : Type s} {Space : SIdx → Type w}
    [CompleteLattice SIdx] [∀ i, Nonempty (Space i)]
    (F : UnawarenessFrame Ag SIdx Space) where
  /-- The least state-space index in which the event is expressible. -/
  base : SIdx
  /-- The set of states in `Space base` where the event holds. -/
  carrier : Set (Space base)

namespace Event

variable {Ag : Type u} {SIdx : Type s} {Space : SIdx → Type w}
  [CompleteLattice SIdx] [∀ i, Nonempty (Space i)]
  {F : UnawarenessFrame Ag SIdx Space}

/-- The upwards-closed subset `carrier^↑ ⊆ Σ i, Space i` of states where the event holds. -/
def set (e : Event F) : Set (Σ i, Space i) :=
  F.upwardsClosure e.base e.carrier

/-- Definitional expansion of `Event.set`. -/
lemma set_def (e : Event F) : e.set = F.upwardsClosure e.base e.carrier := by rfl

/-- Two events with the same base space and upwards-closed extension are equal. -/
theorem ext_set {e₁ e₂ : Event F} (hb : e₁.base = e₂.base) (hs : e₁.set = e₂.set) :
    e₁ = e₂ := by
  rcases e₁ with ⟨b₁, c₁⟩
  rcases e₂ with ⟨b₂, c₂⟩
  rw [set_def, set_def] at hs
  simp only at hb hs
  subst hb
  have hc : c₁ = c₂ := F.eq_of_upwardsClosure_eq hs
  subst hc
  rfl

/-- Uniqueness of the base state-space index for non-empty events: if `e₁.carrier` is non-empty
and `e₁.set = e₂.set`, then `e₁.base = e₂.base` (and hence `e₁ = e₂`). -/
theorem base_eq_of_set_eq_of_nonempty {e₁ e₂ : Event F} (hne : e₁.carrier.Nonempty)
    (hs : e₁.set = e₂.set) : e₁.base = e₂.base := by
  rw [set_def, set_def] at hs
  obtain ⟨x₁, hx₁⟩ := hne
  have hmem₁ : (⟨e₁.base, x₁⟩ : Σ i, Space i) ∈ F.upwardsClosure e₂.base e₂.carrier :=
    hs ▸ (F.mk_mem_upwardsClosure_iff.mpr hx₁)
  have hle₂₁ : e₂.base ≤ e₁.base := hmem₁.1
  have hx₂ : F.proj hle₂₁ x₁ ∈ e₂.carrier := hmem₁.2
  have hmem₂ : (⟨e₂.base, F.proj hle₂₁ x₁⟩ : Σ i, Space i) ∈ F.upwardsClosure e₁.base e₁.carrier :=
    hs.symm ▸ (F.mk_mem_upwardsClosure_iff.mpr hx₂)
  exact le_antisymm hmem₂.1 hle₂₁

/-- Negation `¬ (D^↑, S) = ((S \ D)^↑, S)` of an HMS event. -/
def neg (e : Event F) : Event F where
  base := e.base
  carrier := e.carrierᶜ

/-- Definitional expansion of `Event.neg`. -/
lemma neg_def (e : Event F) : e.neg = ⟨e.base, e.carrierᶜ⟩ := by rfl

/-- The base space of `e.neg` equals `e.base`. -/
@[simp, grind =]
theorem base_neg (e : Event F) : e.neg.base = e.base := by rfl

/-- Membership in `(e.neg).set`: `w ∈ (¬ e)^↑` iff `e.base ≤ w.1` and `w ∉ e.set`. -/
@[simp, grind =]
theorem mem_neg_set_iff {e : Event F} {w : Σ i, Space i} :
    w ∈ e.neg.set ↔ e.base ≤ w.1 ∧ w ∉ e.set := by
  simp only [set_def, neg_def, F.mem_upwardsClosure_iff, Set.mem_compl_iff]
  constructor
  · rintro ⟨h, hx⟩
    exact ⟨h, fun ⟨h', hx'⟩ ↦ by
      have hl : h' = h := Subsingleton.elim _ _
      exact hx (hl ▸ hx')⟩
  · rintro ⟨h, hnot⟩
    exact ⟨h, fun hx ↦ hnot ⟨h, hx⟩⟩

/-- Arbitrary indexed conjunction `⋀_{k : ι} e k = (⋂ k, (e k).set, ⨆ k, (e k).base)` of HMS
events. -/
def conj {ι : Sort*} (e : ι → Event F) : Event F where
  base := ⨆ k, (e k).base
  carrier :=
    {x : Space (⨆ k, (e k).base) |
      ∀ k, F.proj (le_iSup (fun j ↦ (e j).base) k) x ∈ (e k).carrier}

/-- Definitional expansion of `Event.conj`. -/
lemma conj_def {ι : Sort*} (e : ι → Event F) :
    conj e = ⟨⨆ k, (e k).base,
      {x | ∀ k, F.proj (le_iSup (fun j ↦ (e j).base) k) x ∈ (e k).carrier}⟩ := by rfl

/-- The base space of `Event.conj e` is `⨆ k, (e k).base`. -/
@[simp, grind =]
theorem base_conj {ι : Sort*} (e : ι → Event F) :
    (conj e).base = ⨆ k, (e k).base := by rfl

/-- Membership in `(Event.conj e).set` is exact set intersection `∀ k, w ∈ (e k).set`. -/
@[simp, grind =]
theorem mem_conj_set_iff {ι : Sort*} {e : ι → Event F} {w : Σ i, Space i} :
    w ∈ (conj e).set ↔ ∀ k, w ∈ (e k).set := by
  simp only [set_def, conj_def, F.mem_upwardsClosure_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsup, hx⟩ k
    refine ⟨(le_iSup (fun j ↦ (e j).base) k).trans hsup, ?_⟩
    rw [F.proj_comp]
    exact hx k
  · intro hw
    have hsup : (⨆ k, (e k).base) ≤ w.1 := iSup_le fun k ↦ (hw k).1
    refine ⟨hsup, fun k ↦ ?_⟩
    rw [← F.proj_comp]
    exact (hw k).2

/-- Binary conjunction `e₁ ⊓ e₂` of two HMS events. -/
def inf (e₁ e₂ : Event F) : Event F where
  base := e₁.base ⊔ e₂.base
  carrier := {x : Space (e₁.base ⊔ e₂.base) |
    F.proj le_sup_left x ∈ e₁.carrier ∧ F.proj le_sup_right x ∈ e₂.carrier}

/-- Definitional expansion of `Event.inf`. -/
lemma inf_def (e₁ e₂ : Event F) :
    e₁.inf e₂ = ⟨e₁.base ⊔ e₂.base,
      {x | F.proj le_sup_left x ∈ e₁.carrier ∧ F.proj le_sup_right x ∈ e₂.carrier}⟩ := by rfl

/-- The base space of `e₁.inf e₂` is `e₁.base ⊔ e₂.base`. -/
@[simp, grind =]
theorem base_inf (e₁ e₂ : Event F) : (e₁.inf e₂).base = e₁.base ⊔ e₂.base := by rfl

/-- Membership in `(e₁.inf e₂).set` is exact binary intersection `w ∈ e₁.set ∧ w ∈ e₂.set`. -/
@[simp, grind =]
theorem mem_inf_set_iff {e₁ e₂ : Event F} {w : Σ i, Space i} :
    w ∈ (e₁.inf e₂).set ↔ w ∈ e₁.set ∧ w ∈ e₂.set := by
  simp only [set_def, inf_def, F.mem_upwardsClosure_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsup, hx₁, hx₂⟩
    exact ⟨⟨le_sup_left.trans hsup, by rw [F.proj_comp]; exact hx₁⟩,
      ⟨le_sup_right.trans hsup, by rw [F.proj_comp]; exact hx₂⟩⟩
  · rintro ⟨⟨h₁, hx₁⟩, ⟨h₂, hx₂⟩⟩
    exact ⟨sup_le h₁ h₂,
      ⟨by rw [← F.proj_comp]; exact hx₁, by rw [← F.proj_comp]; exact hx₂⟩⟩

/-- Syntax-free epistemic necessity event `K_a(e)` in `F`. -/
def know (a : Ag) (e : Event F) : Event F where
  base := e.base
  carrier := {x : Space e.base | F.poss a ⟨e.base, x⟩ ⊆ e.set}

/-- Definitional expansion of `Event.know`. -/
lemma know_def (a : Ag) (e : Event F) :
    know a e = ⟨e.base, {x : Space e.base | F.poss a ⟨e.base, x⟩ ⊆ e.set}⟩ := by rfl

/-- The base space of `Event.know a e` equals `e.base`. -/
@[simp, grind =]
theorem base_know (a : Ag) (e : Event F) : (know a e).base = e.base := by rfl

/-- A state `w` belongs to `(Event.know a e).set` if and only if `F.poss a w ⊆ e.set`. -/
@[simp, grind =]
theorem mem_know_set_iff {a : Ag} {e : Event F} {w : Σ i, Space i} :
    w ∈ (know a e).set ↔ F.poss a w ⊆ e.set := by
  rcases w with ⟨j, y⟩
  simp only [set_def, know_def, F.mem_upwardsClosure_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hij, hsub⟩ u hu
    have hppi := F.ppi a hij y u ⟨u, hu, le_rfl, F.proj_self u.1 u.2⟩
    rcases hppi with ⟨v', hv', hvu, hproj⟩
    rw [← set_def]
    exact F.mem_upwardsClosure_of_proj (hsub hv') hvu hproj
  · intro hsub
    obtain ⟨v₀, hv₀, hv₀j, _⟩ := F.gref a ⟨j, y⟩
    have hv₀set : v₀ ∈ F.upwardsClosure e.base e.carrier := e.set_def ▸ hsub hv₀
    obtain ⟨hev₀, _⟩ := hv₀set
    have hij : e.base ≤ j := hev₀.trans hv₀j
    refine ⟨hij, ?_⟩
    obtain ⟨m, hmj, hm⟩ := F.conf a ⟨j, y⟩
    have hv₀m : v₀.1 = m := hm v₀ hv₀
    have him : e.base ≤ m := hv₀m ▸ hev₀
    intro u hu
    have hppk := (F.ppk a him hmj y hm u).mp hu
    rcases hppk with ⟨⟨k, z⟩, hv, hvm, rfl⟩
    have hvset : (⟨k, z⟩ : Σ r, Space r) ∈ F.upwardsClosure e.base e.carrier :=
      e.set_def ▸ hsub hv
    simp only at hvm
    subst hvm
    obtain ⟨hem, hz⟩ := hvset
    rw [F.mem_upwardsClosure_iff]
    exact ⟨le_rfl, by rwa [F.proj_self]⟩

/-- Syntax-free awareness event `A_a(e)` in `F`. -/
def aware (a : Ag) (e : Event F) : Event F where
  base := e.base
  carrier := {x : Space e.base | F.poss a ⟨e.base, x⟩ ⊆ F.upwardsClosure e.base Set.univ}

/-- Definitional expansion of `Event.aware`. -/
lemma aware_def (a : Ag) (e : Event F) :
    aware a e =
      ⟨e.base, {x : Space e.base | F.poss a ⟨e.base, x⟩ ⊆ F.upwardsClosure e.base Set.univ}⟩ := by
  rfl

/-- The base space of `Event.aware a e` equals `e.base`. -/
@[simp, grind =]
theorem base_aware (a : Ag) (e : Event F) : (aware a e).base = e.base := by rfl

/-- `Event.aware a e` coincides with `Event.know a ⟨e.base, Set.univ⟩`. -/
theorem aware_eq_know_univ (a : Ag) (e : Event F) :
    aware a e = know a ⟨e.base, Set.univ⟩ := by
  rw [aware_def, know_def, set_def]

/-- A state `w` belongs to `(Event.aware a e).set` if and only if
`F.poss a w ⊆ F.upwardsClosure e.base Set.univ`. -/
@[simp, grind =]
theorem mem_aware_set_iff {a : Ag} {e : Event F} {w : Σ i, Space i} :
    w ∈ (aware a e).set ↔ F.poss a w ⊆ F.upwardsClosure e.base Set.univ := by
  rw [aware_eq_know_univ, mem_know_set_iff, set_def]

end Event

/-- A Heifetz–Meier–Schipper (HMS) space (HMS model), consisting of an unawareness frame `frame`
together with an atomic valuation `val : At → Event frame`. -/
structure HMSSpace (Ag : Type u) (At : Type v) (SIdx : Type s) (Space : SIdx → Type w)
    [CompleteLattice SIdx] [∀ i, Nonempty (Space i)] where
  /-- Underlying unawareness frame. -/
  frame : UnawarenessFrame Ag SIdx Space
  /-- Atomic valuation assigning an event in `frame` to each atom `p : At`. -/
  val : At → Event frame

namespace HMSSpace

variable {Ag : Type u} {At : Type v} {SIdx : Type s} {Space : SIdx → Type w}
  [CompleteLattice SIdx] [∀ i, Nonempty (Space i)] (M : HMSSpace Ag At SIdx Space)

/-- The set `At(S_i)` of atoms that have defined truth values in state-space `i : SIdx`,
characterizing `S_i ⊆ V(p) ∪ ¬ V(p)`. -/
def definedAtoms (i : SIdx) : Set At :=
  {p : At | (M.val p).base ≤ i}

/-- Definitional expansion of `HMSSpace.definedAtoms`. -/
lemma definedAtoms_def (i : SIdx) : M.definedAtoms i = {p : At | (M.val p).base ≤ i} := by rfl

/-- Membership characterization for `HMSSpace.definedAtoms`. -/
@[simp, grind =]
theorem mem_definedAtoms_iff {i : SIdx} {p : At} :
    p ∈ M.definedAtoms i ↔ (M.val p).base ≤ i := by rfl

/-- An atom `p` belongs to `M.definedAtoms i` if and only if every state in fiber `i` lies in
`(M.val p).set ∪ (M.val p).neg.set`. -/
theorem mem_definedAtoms_iff_forall_mem_val_union_neg {i : SIdx} {p : At} :
    p ∈ M.definedAtoms i ↔
      ∀ x : Space i, (⟨i, x⟩ : Σ j, Space j) ∈ (M.val p).set ∪ (M.val p).neg.set := by
  rw [mem_definedAtoms_iff]
  constructor
  · intro hp x
    by_cases hx : M.frame.proj hp x ∈ (M.val p).carrier
    · exact Or.inl ((M.val p).set_def ▸ ⟨hp, hx⟩)
    · refine Or.inr ?_
      rw [Event.mem_neg_set_iff, Event.set_def]
      exact ⟨hp, fun ⟨hp', hx'⟩ ↦ hx ((Subsingleton.elim hp hp') ▸ hx')⟩
  · intro hx
    obtain ⟨x₀⟩ := ‹∀ j, Nonempty (Space j)› i
    rcases hx x₀ with h | h
    · rw [Event.set_def] at h
      exact h.1
    · rw [Event.mem_neg_set_iff] at h
      exact h.1

/-- `HMSSpace.definedAtoms` is monotone in the state-space index `i ≤ j`. -/
theorem definedAtoms_mono {i j : SIdx} (h : i ≤ j) :
    M.definedAtoms i ⊆ M.definedAtoms j := by
  intro p hp
  rw [mem_definedAtoms_iff] at hp ⊢
  exact hp.trans h

/-- `HMSSpace.definedAtoms` preserves binary meets:
`M.definedAtoms (i ⊓ j) = M.definedAtoms i ∩ M.definedAtoms j`. -/
@[simp, grind =]
theorem definedAtoms_inf (i j : SIdx) :
    M.definedAtoms (i ⊓ j) = M.definedAtoms i ∩ M.definedAtoms j := by
  ext p
  simp [mem_definedAtoms_iff]

/-- Minimum state-space index `S_X = ⨆ p ∈ X, (M.val p).base` supporting a vocabulary `X : Set At`.
Matches `min {S | At(S) = X}` whenever non-empty and remains well-defined for arbitrary `X`. -/
noncomputable def vocabBase (X : Set At) : SIdx :=
  ⨆ p : X, (M.val p.1).base

/-- Definitional expansion of `HMSSpace.vocabBase`. -/
lemma vocabBase_def (X : Set At) :
    M.vocabBase X = ⨆ p : X, (M.val p.1).base := by rfl

/-- `(M.vocabBase X) ≤ i` if and only if `X ⊆ M.definedAtoms i`. -/
@[simp, grind =]
theorem vocabBase_le_iff {X : Set At} {i : SIdx} :
    M.vocabBase X ≤ i ↔ X ⊆ M.definedAtoms i := by
  rw [vocabBase_def]
  constructor
  · intro h p hp
    rw [mem_definedAtoms_iff]
    exact (le_iSup (fun q : X ↦ (M.val q.1).base) ⟨p, hp⟩).trans h
  · intro hsub
    exact iSup_le fun p ↦ (M.mem_definedAtoms_iff.mp (hsub p.2))

/-- Every atom in `X` is defined in `M.vocabBase X`. -/
theorem subset_definedAtoms_vocabBase (X : Set At) :
    X ⊆ M.definedAtoms (M.vocabBase X) :=
  M.vocabBase_le_iff.mp le_rfl

/-- `M.vocabBase` is monotone with respect to subset inclusion `Y ⊆ X`. -/
theorem vocabBase_mono {Y X : Set At} (hYX : Y ⊆ X) :
    M.vocabBase Y ≤ M.vocabBase X :=
  M.vocabBase_le_iff.mpr (hYX.trans (M.subset_definedAtoms_vocabBase X))

/-- For any state-space `i`, `M.vocabBase (M.definedAtoms i) ≤ i`. -/
theorem vocabBase_definedAtoms_le (i : SIdx) :
    M.vocabBase (M.definedAtoms i) ≤ i :=
  M.vocabBase_le_iff.mpr Set.Subset.rfl

/-- For any state-space `i`,
`M.definedAtoms (M.vocabBase (M.definedAtoms i)) = M.definedAtoms i`. -/
@[simp]
theorem definedAtoms_vocabBase_definedAtoms (i : SIdx) :
    M.definedAtoms (M.vocabBase (M.definedAtoms i)) = M.definedAtoms i :=
  Set.Subset.antisymm (M.definedAtoms_mono (M.vocabBase_definedAtoms_le i))
    (M.subset_definedAtoms_vocabBase (M.definedAtoms i))

end HMSSpace

end HMSCarriers

/-! ### Multi-Agent Kripke Spaces and Fagin–Halpern Awareness Structures -/

section KripkeAndFHCarriers

/-- A multi-agent Kripke space `(W, R, V)` over agent type `Ag` and atom type `At` with non-empty
world carrier `W`. -/
structure KripkeSpace (Ag : Type u) (At : Type v) (W : Type w) [Nonempty W] where
  /-- Accessibility relation `R_a : SetRel W W` for each agent `a : Ag`. -/
  rel : Ag → SetRel W W
  /-- Atomic valuation `V : At → Set W`. -/
  val : At → Set W

namespace KripkeSpace

variable {Ag : Type u} {At : Type v} {W : Type w} [Nonempty W] (K : KripkeSpace Ag At W)

/-- The information cell `I_a(w) = {v ∈ W | (w, v) ∈ R_a}` of agent `a` at world `w`. -/
def infoCell (a : Ag) (w : W) : Set W :=
  (K.rel a).succ w

/-- Definitional expansion of `KripkeSpace.infoCell`. -/
lemma infoCell_def (a : Ag) (w : W) : K.infoCell a w = (K.rel a).succ w := by rfl

/-- Membership characterization for `KripkeSpace.infoCell`. -/
@[simp, grind =]
theorem mem_infoCell_iff {a : Ag} {w v : W} : v ∈ K.infoCell a w ↔ (w, v) ∈ K.rel a := by rfl

/-- The restriction `K_X` of a Kripke space `K` to an atomic vocabulary `X : Set At`. -/
def restrict (X : Set At) : KripkeSpace Ag X (W × {A : Set At // A = X}) where
  rel a := {p | (p.1.1, p.2.1) ∈ K.rel a}
  val p := {w | w.1 ∈ K.val p.1}

/-- Definitional expansion of `KripkeSpace.restrict`. -/
lemma restrict_def (X : Set At) :
    K.restrict X = ⟨fun a ↦ {p | (p.1.1, p.2.1) ∈ K.rel a}, fun p ↦ {w | w.1 ∈ K.val p.1}⟩ := by
  rfl

/-- Accessibility in `K.restrict X` holds between `(w, X)` and `(v, X)` iff `(w, v) ∈ K.rel a`. -/
@[simp, grind =]
theorem mem_restrict_rel_iff {X : Set At} {a : Ag}
    {u v : W × {A : Set At // A = X}} :
    (u, v) ∈ (K.restrict X).rel a ↔ (u.1, v.1) ∈ K.rel a := by rfl

/-- Atomic valuation in `K.restrict X` holds at `(w, X)` for `p : X` iff `w ∈ K.val p.1`. -/
@[simp, grind =]
theorem mem_restrict_val_iff {X : Set At} {p : X} {u : W × {A : Set At // A = X}} :
    u ∈ (K.restrict X).val p ↔ u.1 ∈ K.val p.1 := by rfl

end KripkeSpace

/-- A Fagin–Halpern (FH) syntactic awareness structure `S = (W, R, V, A)` over agent type `Ag`,
atom type `At`, non-empty world carrier `W`, and formula type `Form`. -/
structure AwarenessStructure (Ag : Type u) (At : Type v) (W : Type w) [Nonempty W]
    (Form : Type*) extends KripkeSpace Ag At W where
  /-- Syntactic awareness function `A : Ag → W → Set Form`. -/
  aware : Ag → W → Set Form

namespace AwarenessStructure

variable {Ag : Type u} {At : Type v} {W : Type w} [Nonempty W] {Form : Type*}
  (S : AwarenessStructure Ag At W Form)

/-- Propositional generation (`PP`): an agent is aware of `φ` at `w` if and only if
she is aware of every atomic proposition occurring in `φ`. -/
def IsPropGenerated (atomOf : At → Form) (atoms : Form → Set At) : Prop :=
  ∀ (a : Ag) (w : W) (φ : Form),
    φ ∈ S.aware a w ↔ ∀ p ∈ atoms φ, atomOf p ∈ S.aware a w

/-- Knowing awareness (`KA`): `R_a`-accessible worlds have identical awareness sets. -/
def KnowsAwareness : Prop :=
  ∀ (a : Ag) (w v : W), (w, v) ∈ S.rel a → S.aware a w = S.aware a v

/-- Propositional determination (`PP ∧ KA`): both propositionally generated and knowing
awareness. -/
def IsPropDetermined (atomOf : At → Form) (atoms : Form → Set At) : Prop :=
  S.IsPropGenerated atomOf atoms ∧ S.KnowsAwareness

/-- Upward awareness persistence along accessibility: if `(w, v) ∈ R_a` and `φ ∈ A_a(w)`, then
`φ ∈ A_a(v)`. -/
def UpwardAware : Prop :=
  ∀ (a : Ag) (w v : W) (φ : Form), (w, v) ∈ S.rel a → φ ∈ S.aware a w → φ ∈ S.aware a v

/-- Definitional expansion of `AwarenessStructure.IsPropGenerated`. -/
lemma isPropGenerated_def (atomOf : At → Form) (atoms : Form → Set At) :
    S.IsPropGenerated atomOf atoms =
      (∀ (a : Ag) (w : W) (φ : Form),
        φ ∈ S.aware a w ↔ ∀ p ∈ atoms φ, atomOf p ∈ S.aware a w) := by rfl

/-- Definitional expansion of `AwarenessStructure.KnowsAwareness`. -/
lemma knowsAwareness_def :
    S.KnowsAwareness =
      (∀ (a : Ag) (w v : W), (w, v) ∈ S.rel a → S.aware a w = S.aware a v) := by rfl

/-- Definitional expansion of `AwarenessStructure.IsPropDetermined`. -/
lemma isPropDetermined_def (atomOf : At → Form) (atoms : Form → Set At) :
    S.IsPropDetermined atomOf atoms =
      (S.IsPropGenerated atomOf atoms ∧ S.KnowsAwareness) := by rfl

/-- Definitional expansion of `AwarenessStructure.UpwardAware`. -/
lemma upwardAware_def :
    S.UpwardAware =
      (∀ (a : Ag) (w v : W) (φ : Form),
        (w, v) ∈ S.rel a → φ ∈ S.aware a w → φ ∈ S.aware a v) := by rfl

/-- Every structure satisfying `KnowsAwareness` is `UpwardAware`. -/
theorem upwardAware_of_knowsAwareness (hka : S.KnowsAwareness) : S.UpwardAware := by
  rw [upwardAware_def]
  rw [knowsAwareness_def] at hka
  intro a w v φ hwv hφ
  rwa [← hka a w v hwv]

/-- On symmetric accessibility relations, `UpwardAware` implies `KnowsAwareness`. -/
theorem knowsAwareness_of_upwardAware_of_symm
    (hup : S.UpwardAware) (hsymm : ∀ a : Ag, SetRel.IsSymm (S.rel a)) :
    S.KnowsAwareness := by
  rw [knowsAwareness_def]
  rw [upwardAware_def] at hup
  intro a w v hwv
  ext φ
  exact ⟨fun h ↦ hup a w v φ hwv h, fun h ↦ hup a v w φ ((hsymm a).symm w v hwv) h⟩

end AwarenessStructure

end KripkeAndFHCarriers

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Helper projection between two-space fibers `Unit ⊕ {u : Unit // u ∈ Y}` and
`Unit ⊕ {u : Unit // u ∈ X}`. -/
private noncomputable def twoSpaceProj {X Y : Set Unit} :
    (Unit ⊕ {u : Unit // u ∈ Y}) → (Unit ⊕ {u : Unit // u ∈ X})
  | .inl u => .inl u
  | .inr ⟨u, _⟩ => by
      classical
      exact if h : u ∈ X then .inr ⟨u, h⟩ else .inl ()

/-- Concrete 2-space unawareness frame indexed by `Set Unit` (`∅` carrying 1 state and `{()}`
carrying 2 states), witnessing non-vacuity of `UnawarenessFrame` and `HMSSpace`. -/
noncomputable def twoSpaceHMSSpace :
    HMSSpace Unit Unit (Set Unit) (fun X ↦ Unit ⊕ {u : Unit // u ∈ X}) where
  frame :=
    { proj := @fun _ _ _ ↦ twoSpaceProj
      proj_surj := by
        intro X Y hXY y
        rcases y with u | ⟨u, hu⟩
        · exact ⟨.inl u, rfl⟩
        · refine ⟨.inr ⟨u, hXY hu⟩, ?_⟩
          simp [twoSpaceProj, hu]
      proj_self := by
        intro X x
        rcases x with u | ⟨u, hu⟩
        · rfl
        · simp [twoSpaceProj, hu]
      proj_comp := by
        intro X Y Z hXY hYZ x
        rcases x with u | ⟨u, hu⟩
        · rfl
        · by_cases huY : u ∈ Y <;> by_cases huX : u ∈ X
          · simp [twoSpaceProj, huY, huX]
          · simp [twoSpaceProj, huY, huX]
          · exact False.elim (huY (hXY huX))
          · simp [twoSpaceProj, huY, huX]
      poss := fun _ w ↦ {w}
      conf := fun _ w ↦ ⟨w.1, le_rfl, fun _ hv ↦ hv ▸ rfl⟩
      gref := fun _ w ↦ ⟨w, rfl, le_rfl, by
        rcases w with ⟨X, x⟩
        rcases x with u | ⟨u, hu⟩
        · rfl
        · simp [twoSpaceProj, hu]⟩
      stat := fun _ _ _ hv ↦ hv ▸ rfl
      ppi := by
        intro _ X Y hXY x u ⟨v, hv, hvu, hproj⟩
        simp only [Set.mem_singleton_iff] at hv
        subst hv
        rcases u with ⟨Z, z⟩
        simp only at hvu hproj
        subst hproj
        refine ⟨⟨X, twoSpaceProj (twoSpaceProj z)⟩, rfl, hXY.trans hvu, ?_⟩
        rcases z with u | ⟨u, hu⟩
        · rfl
        · by_cases huY : u ∈ Y <;> by_cases huX : u ∈ X
          · simp [twoSpaceProj, huY, huX]
          · simp [twoSpaceProj, huY, huX]
          · exact False.elim (huY (hXY huX))
          · simp [twoSpaceProj, huY, huX]
      ppk := by
        intro _ X Y Z hXY hYZ x hsub u
        have hZY := (hsub ⟨Z, x⟩ rfl).symm
        dsimp only at hZY
        subst hZY
        simp only [Set.mem_singleton_iff]
        constructor
        · rintro rfl
          exact ⟨⟨Y, x⟩, rfl, rfl, rfl⟩
        · rintro ⟨⟨W, w⟩, hw, _, rfl⟩
          simp only [Sigma.mk.inj_iff] at hw
          rcases hw with ⟨rfl, hw⟩
          subst hw
          rfl }
  val _ := ⟨{()}, {.inr ⟨(), rfl⟩}⟩

/-- Concrete 2-world propositionally determined Fagin–Halpern awareness structure on `Bool`. -/
def twoWorldAwarenessStructure : AwarenessStructure Unit ℕ Bool (Set ℕ) where
  rel _ := {p : Bool × Bool | p.1 = p.2}
  val n := {b : Bool | b = true ∧ n = 0}
  aware _ b := if b then Set.univ else {s : Set ℕ | s = ∅}

/-- `twoWorldAwarenessStructure` is propositionally determined (`PP ∧ KA`). -/
theorem twoWorldAwarenessStructure_isPropDetermined :
    twoWorldAwarenessStructure.IsPropDetermined (fun n ↦ {n}) id := by
  refine ⟨?_, ?_⟩
  · intro _ b s
    cases b
    · simp only [twoWorldAwarenessStructure, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq,
        id_eq]
      constructor
      · rintro rfl p hp
        exact False.elim hp
      · intro h
        ext n
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hn
        have hsing := h n hn
        exact Set.singleton_ne_empty n hsing
    · simp [twoWorldAwarenessStructure]
  · intro _ w v hwv
    have hwv' : w = v := hwv
    subst hwv'
    rfl

end ConcreteWitnesses

end EpistemicAwareness
