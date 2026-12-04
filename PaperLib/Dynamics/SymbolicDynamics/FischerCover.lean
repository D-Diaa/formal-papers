module

public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import PaperLib.Dynamics.SymbolicDynamics.Sofic

/-!
# Right-Resolving Presentations, Synchronizing Words, and the Fischer Cover

This module develops language transitivity and language mixing for one-sided subshifts (bridged to
topological transitivity and mixing of the unit shift), synchronizing words for shift-invariant
sets and sofic shifts, right-resolving edge-labeled directed multigraphs, and the canonical Fischer
cover construction for transitive sofic shifts together with explicit separation witnesses on
`ℕ → Bool`.

## Main declarations
* `SymbolicDynamics.FullShift.Subshift.IsLanguageTransitive`,
  `SymbolicDynamics.FullShift.Subshift.IsLanguageMixing`,
  `SymbolicDynamics.FullShift.Subshift.isLanguageTransitive_iff_isTopologicallyTransitive`, and
  `SymbolicDynamics.FullShift.Subshift.isLanguageMixing_iff_isTopologicallyMixing`: language
  transitivity and mixing of one-sided subshifts and their equivalence with topological
  transitivity and mixing of `X.restrictShift 1` on nonempty subshifts over discrete alphabets.
* `SymbolicDynamics.FullShift.IsSynchronizingWord`,
  `SymbolicDynamics.FullShift.IsSynchronizingWord.followerSet_append_eq`,
  `SymbolicDynamics.FullShift.IsSynchronizingWord.append_right`,
  `SymbolicDynamics.FullShift.IsSynchronizingWord.append_left`,
  `SymbolicDynamics.FullShift.Subshift.IsSofic.exists_isSynchronizingWord_append`,
  `SymbolicDynamics.FullShift.Subshift.IsSofic.exists_isSynchronizingWord`, and
  `SymbolicDynamics.FullShift.Subshift.IsSofic.exists_isSynchronizingWord_length_ge`:
  synchronizing words, stability under extension and follower-set collapse, and universal existence
  of synchronizing extensions for sofic shifts.
* `SymbolicDynamics.FullShift.IsRightResolving`,
  `SymbolicDynamics.FullShift.IsEdgeWalk`, and
  `SymbolicDynamics.FullShift.walk_eq_of_isRightResolving`: right-resolving edge-labeled
  multigraphs, finite edge walks, and label-determined path uniqueness.
* `SymbolicDynamics.FullShift.fischerVertices`, `SymbolicDynamics.FullShift.fischerEdge`,
  `SymbolicDynamics.FullShift.fischerSrc`, `SymbolicDynamics.FullShift.fischerLabel`,
  `SymbolicDynamics.FullShift.fischerTgt`,
  `SymbolicDynamics.FullShift.fischerCover_isRightResolving`,
  `SymbolicDynamics.FullShift.fischerWalk_iff`,
  `SymbolicDynamics.FullShift.fischerCover_tgt_eq_followerSet_of_isSynchronizingWord`,
  `SymbolicDynamics.FullShift.labeledEdgeShift_fischerCover_eq`,
  `SymbolicDynamics.FullShift.fischerCover_isIrreducible`, and
  `SymbolicDynamics.FullShift.fischerCover_isPrimitive_of_isLanguageMixing`: the canonical Fischer
  cover presentation of a transitive sofic shift, its irreducibility, and its primitivity under
  language mixing.
* `SymbolicDynamics.FullShift.goldenMeanSubshift_isLanguageMixing`,
  `SymbolicDynamics.FullShift.nontrivial_fischerCover_goldenMean`,
  `SymbolicDynamics.FullShift.swapMarkovShift_isLanguageTransitive_and_not_isLanguageMixing`,
  `SymbolicDynamics.FullShift.sunnySideUpSubshift_not_isLanguageTransitive_and_fischerCover_ne`,
  `SymbolicDynamics.FullShift.not_isLanguageTransitive_one_bool_markovShift`, and
  `SymbolicDynamics.FullShift.exists_isRightResolving_and_exists_not_isRightResolving`:
  non-vacuity and separation witnesses on `Bool`.
-/

@[expose] public section
noncomputable section
open Function Set
universe u

namespace SymbolicDynamics.FullShift

/-! ### 1. Language transitivity and mixing -/

section LanguageTransitivityMixing

section Helpers
variable {A : Type*}

private lemma prefixWord_eq_append3 {x : ℕ → A} {u w v : List A}
    (h : prefixWord x (u ++ w ++ v).length = u ++ w ++ v) :
    prefixWord x u.length = u ∧ prefixWord (shift (u.length + w.length) x) v.length = v := by
  have h1 : prefixWord x u.length ++ prefixWord (shift u.length x) (w ++ v).length =
      u ++ (w ++ v) := by
    simpa [List.length_append, add_assoc, prefixWord_add, List.append_assoc] using h
  have h2 : prefixWord x (u.length + w.length) ++
      prefixWord (shift (u.length + w.length) x) v.length = (u ++ w) ++ v := by
    simpa [List.length_append, prefixWord_add, ← shift_add] using h
  exact ⟨(List.append_inj h1 (by simp)).1, (List.append_inj h2 (by simp)).2⟩

private lemma prefixWord_append3 {z : ℕ → A} {u w v : List A}
    (hu : prefixWord z u.length = u) (hw : prefixWord (shift u.length z) w.length = w)
    (hv : prefixWord (shift (u.length + w.length) z) v.length = v) :
    prefixWord z (u ++ w ++ v).length = u ++ w ++ v := by
  rw [List.length_append, List.length_append, prefixWord_add, prefixWord_add, hu, hw, hv]

variable [TopologicalSpace A]

private lemma coe_iterate_restrictShift (X : Subshift A ℕ) (n : ℕ) (x : X) :
    ((X.restrictShift 1)^[n] x).1 = shift n x.1 := by
  induction n with
  | zero => ext k; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Subshift.coe_restrictShift, ih, ← shift_add, Nat.add_comm]

private lemma exists_prefixWord_eq_subset_of_isOpen {X : Subshift A ℕ} {U : Set X}
    (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ m : ℕ, ∀ y : X, prefixWord y.1 m = prefixWord x.1 m → y ∈ U := by
  obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hW_open x.1 hx
  refine ⟨I.sup id + 1, fun y hy ↦ hpi fun j hj ↦ ?_⟩
  have hlt : j < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  have hj_eq : y.1 j = x.1 j := by
    have h1 := (prefixWord_eq_iff.mp hy).2 j (by simpa using hlt)
    simpa [hlt] using h1
  rw [hj_eq]; exact (hu j hj).2

private lemma isOpen_prefixWord_subshift [DiscreteTopology A] (X : Subshift A ℕ) (w : List A) :
    IsOpen {x : X | prefixWord x.1 w.length = w} := by
  have heq : {x : X | prefixWord x.1 w.length = w} =
      Subtype.val ⁻¹' ⋂ i : Fin w.length, (fun z : ℕ → A ↦ z i.1) ⁻¹' {w[i.1]} := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_preimage, mem_iInter, mem_singleton_iff, prefixWord_eq_iff,
      true_and]
    exact ⟨fun h i ↦ h i.1 i.2, fun h i hi ↦ h ⟨i, hi⟩⟩
  rw [heq]
  have hopen : ∀ i : Fin w.length, IsOpen ((fun z : ℕ → A ↦ z i.1) ⁻¹' ({w[i.1]} : Set A)) :=
    fun i ↦ (isOpen_discrete _).preimage (continuous_apply i.1)
  exact (isOpen_iInter_of_finite hopen).preimage continuous_subtype_val

end Helpers

private lemma exists_ge_inter_preimage_of_isTopologicallyTransitive {Z : Type*}
    [TopologicalSpace Z] [T2Space Z] {f : Z → Z} (hf : Continuous f)
    (htr : Dynamics.IsTopologicallyTransitive f) {U V : Set Z}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) (M : ℕ) :
    ∃ n ≥ M, (U ∩ f^[n] ⁻¹' V).Nonempty := by
  have hpos := (Dynamics.isTopologicallyTransitive_iff_pos_preimage hf).mp htr
  induction M with
  | zero => obtain ⟨n, _, hn⟩ := hpos U V hU hUne hV hVne; exact ⟨n, Nat.zero_le _, hn⟩
  | succ M ih =>
    obtain ⟨n, hnM, hn⟩ := ih
    let W : Set Z := U ∩ f^[n] ⁻¹' V
    have hW : IsOpen W := hU.inter (hV.preimage (hf.iterate n))
    obtain ⟨k, hk1, z, hzU, hzW⟩ := hpos U W hU hUne hW hn
    refine ⟨n + k, by omega, z, hzU, ?_⟩
    change f^[n + k] z ∈ V; rw [Function.iterate_add_apply]; exact hzW.2

section LanguageTransitivity
variable {A : Type*} [TopologicalSpace A]

/-- A one-sided subshift `X : Subshift A ℕ` is **language-transitive** if it is nonempty and for
all admissible prefix words `u, v ∈ prefixLanguage (X : Set (ℕ → A))` there exists a connecting
word `w : List A` such that `u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A))`. -/
def Subshift.IsLanguageTransitive (X : Subshift A ℕ) : Prop :=
  (X : Set (ℕ → A)).Nonempty ∧
    ∀ u ∈ prefixLanguage (X : Set (ℕ → A)), ∀ v ∈ prefixLanguage (X : Set (ℕ → A)),
      ∃ w : List A, u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A))

/-- Definitional expansion of `Subshift.IsLanguageTransitive`. -/
theorem Subshift.isLanguageTransitive_def (X : Subshift A ℕ) :
    X.IsLanguageTransitive =
      ((X : Set (ℕ → A)).Nonempty ∧
        ∀ u ∈ prefixLanguage (X : Set (ℕ → A)), ∀ v ∈ prefixLanguage (X : Set (ℕ → A)),
          ∃ w : List A, u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A))) := rfl

/-- Characterization of `Subshift.IsLanguageTransitive`. -/
theorem Subshift.isLanguageTransitive_iff {X : Subshift A ℕ} :
    X.IsLanguageTransitive ↔
      (X : Set (ℕ → A)).Nonempty ∧
        ∀ u ∈ prefixLanguage (X : Set (ℕ → A)), ∀ v ∈ prefixLanguage (X : Set (ℕ → A)),
          ∃ w : List A, u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A)) := Iff.rfl

/-- Every language-transitive subshift is nonempty. -/
theorem Subshift.IsLanguageTransitive.nonempty {X : Subshift A ℕ}
    (hX : X.IsLanguageTransitive) : (X : Set (ℕ → A)).Nonempty := hX.1

/-- The empty subshift `⊥` is not language-transitive. -/
theorem Subshift.not_isLanguageTransitive_bot :
    ¬ (⊥ : Subshift A ℕ).IsLanguageTransitive := fun h ↦ by
  have hne := h.nonempty; simp at hne

/-- On `⊥`, `Dynamics.IsTopologicallyTransitive` holds vacuously (showing nonemptiness is needed
in the bridge with `Subshift.IsLanguageTransitive`). -/
theorem isTopologicallyTransitive_bot_restrictShift :
    Dynamics.IsTopologicallyTransitive ((⊥ : Subshift A ℕ).restrictShift 1) :=
  fun _ _ _ ⟨x, _⟩ _ _ ↦ False.elim x.2

/-- **Transitivity bridge**: for a nonempty one-sided subshift `X` over a discrete alphabet `A`,
`X.IsLanguageTransitive` holds if and only if `X.restrictShift 1` is topologically transitive. -/
theorem Subshift.isLanguageTransitive_iff_isTopologicallyTransitive [DiscreteTopology A]
    {X : Subshift A ℕ} (hX : (X : Set (ℕ → A)).Nonempty) :
    X.IsLanguageTransitive ↔ Dynamics.IsTopologicallyTransitive (X.restrictShift 1) := by
  refine ⟨fun htr ↦ Dynamics.isTopologicallyTransitive_iff_preimage.mpr fun U V hU ⟨x, hxU⟩ hV
      ⟨y, hyV⟩ ↦ ?_, fun htr ↦ ⟨hX, fun u ⟨x, hx, hxu⟩ v ⟨y, hy, hyv⟩ ↦ ?_⟩⟩
  · obtain ⟨m₁, hm₁⟩ := exists_prefixWord_eq_subset_of_isOpen hU hxU
    obtain ⟨m₂, hm₂⟩ := exists_prefixWord_eq_subset_of_isOpen hV hyV
    obtain ⟨w, z, hz, hzw⟩ := htr.2 (prefixWord x.1 m₁) (prefixWord_mem_prefixLanguage x.2 m₁)
      (prefixWord y.1 m₂) (prefixWord_mem_prefixLanguage y.2 m₂)
    obtain ⟨hzu, hzv⟩ := prefixWord_eq_append3 hzw
    refine ⟨m₁ + w.length, ⟨z, hz⟩, hm₁ ⟨z, hz⟩ (by simpa using hzu), hm₂ _ ?_⟩
    simpa [coe_iterate_restrictShift] using hzv
  · obtain ⟨n, hn, z, hzU, hzV⟩ :=
      exists_ge_inter_preimage_of_isTopologicallyTransitive (X.continuous_restrictShift 1) htr
        (isOpen_prefixWord_subshift X u) ⟨⟨x, hx⟩, hxu⟩
        (isOpen_prefixWord_subshift X v) ⟨⟨y, hy⟩, hyv⟩ u.length
    have hzV' : prefixWord (shift n z.1) v.length = v := by
      simpa [coe_iterate_restrictShift] using hzV
    refine ⟨prefixWord (shift u.length z.1) (n - u.length), z.1, z.2,
      prefixWord_append3 hzU (by simp) ?_⟩
    simpa [length_prefixWord, show u.length + (n - u.length) = n by omega] using hzV'

/-- A one-sided subshift `X : Subshift A ℕ` is **language-mixing** if it is nonempty and for all
`u, v ∈ prefixLanguage (X : Set (ℕ → A))` there exists `N` such that for every `m ≥ N` there is a
word `w` of length `m` with `u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A))`. -/
def Subshift.IsLanguageMixing (X : Subshift A ℕ) : Prop :=
  (X : Set (ℕ → A)).Nonempty ∧
    ∀ u ∈ prefixLanguage (X : Set (ℕ → A)), ∀ v ∈ prefixLanguage (X : Set (ℕ → A)),
      ∃ N : ℕ, ∀ m ≥ N, ∃ w : List A, w.length = m ∧ u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A))

/-- Definitional expansion of `Subshift.IsLanguageMixing`. -/
theorem Subshift.isLanguageMixing_def (X : Subshift A ℕ) :
    X.IsLanguageMixing =
      ((X : Set (ℕ → A)).Nonempty ∧
        ∀ u ∈ prefixLanguage (X : Set (ℕ → A)), ∀ v ∈ prefixLanguage (X : Set (ℕ → A)),
          ∃ N : ℕ, ∀ m ≥ N,
            ∃ w : List A, w.length = m ∧ u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A))) := rfl

/-- Characterization of `Subshift.IsLanguageMixing`. -/
theorem Subshift.isLanguageMixing_iff {X : Subshift A ℕ} :
    X.IsLanguageMixing ↔
      (X : Set (ℕ → A)).Nonempty ∧
        ∀ u ∈ prefixLanguage (X : Set (ℕ → A)), ∀ v ∈ prefixLanguage (X : Set (ℕ → A)),
          ∃ N : ℕ, ∀ m ≥ N,
            ∃ w : List A, w.length = m ∧ u ++ w ++ v ∈ prefixLanguage (X : Set (ℕ → A)) := Iff.rfl

/-- Every language-mixing subshift is nonempty. -/
theorem Subshift.IsLanguageMixing.nonempty {X : Subshift A ℕ} (hX : X.IsLanguageMixing) :
    (X : Set (ℕ → A)).Nonempty := hX.1

/-- The empty subshift `⊥` is not language-mixing. -/
theorem Subshift.not_isLanguageMixing_bot : ¬ (⊥ : Subshift A ℕ).IsLanguageMixing := fun h ↦ by
  have hne := h.nonempty; simp at hne

/-- On `⊥`, `Dynamics.IsTopologicallyMixing` holds vacuously (showing nonemptiness is needed in
the bridge with `Subshift.IsLanguageMixing`). -/
theorem isTopologicallyMixing_bot_restrictShift :
    Dynamics.IsTopologicallyMixing ((⊥ : Subshift A ℕ).restrictShift 1) :=
  fun _ _ _ ⟨x, _⟩ _ _ ↦ False.elim x.2

/-- Every language-mixing subshift is language-transitive. -/
theorem Subshift.IsLanguageMixing.isLanguageTransitive {X : Subshift A ℕ}
    (hX : X.IsLanguageMixing) : X.IsLanguageTransitive :=
  ⟨hX.1, fun u hu v hv ↦ let ⟨N, hN⟩ := hX.2 u hu v hv; let ⟨w, _, hw⟩ := hN N le_rfl; ⟨w, hw⟩⟩

/-- **Mixing bridge**: for a nonempty one-sided subshift `X` over a discrete alphabet `A`,
`X.IsLanguageMixing` holds if and only if `X.restrictShift 1` is topologically mixing. -/
theorem Subshift.isLanguageMixing_iff_isTopologicallyMixing [DiscreteTopology A]
    {X : Subshift A ℕ} (hX : (X : Set (ℕ → A)).Nonempty) :
    X.IsLanguageMixing ↔ Dynamics.IsTopologicallyMixing (X.restrictShift 1) := by
  refine ⟨fun hmix ↦ Dynamics.isTopologicallyMixing_iff_preimage.mpr fun U V hU ⟨x, hxU⟩ hV
      ⟨y, hyV⟩ ↦ ?_, fun hmix ↦ ⟨hX, fun u ⟨x, hx, hxu⟩ v ⟨y, hy, hyv⟩ ↦ ?_⟩⟩
  · obtain ⟨m₁, hm₁⟩ := exists_prefixWord_eq_subset_of_isOpen hU hxU
    obtain ⟨m₂, hm₂⟩ := exists_prefixWord_eq_subset_of_isOpen hV hyV
    obtain ⟨N, hN⟩ := hmix.2 (prefixWord x.1 m₁) (prefixWord_mem_prefixLanguage x.2 m₁)
      (prefixWord y.1 m₂) (prefixWord_mem_prefixLanguage y.2 m₂)
    refine ⟨m₁ + N, fun n hn ↦ ?_⟩
    obtain ⟨w, hwl, z, hz, hzw⟩ := hN (n - m₁) (by omega)
    obtain ⟨hzu, hzv⟩ := prefixWord_eq_append3 hzw
    refine ⟨⟨z, hz⟩, hm₁ ⟨z, hz⟩ (by simpa using hzu), hm₂ _ ?_⟩
    simpa [coe_iterate_restrictShift, length_prefixWord, show m₁ + w.length = n by omega] using hzv
  · obtain ⟨N, hN⟩ := Dynamics.isTopologicallyMixing_iff_preimage.mp hmix _ _
      (isOpen_prefixWord_subshift X u) ⟨⟨x, hx⟩, hxu⟩
      (isOpen_prefixWord_subshift X v) ⟨⟨y, hy⟩, hyv⟩
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨z, hzU, hzV⟩ := hN (u.length + m) (by omega)
    have hzV' : prefixWord (shift (u.length + m) z.1) v.length = v := by
      simpa [coe_iterate_restrictShift] using hzV
    refine ⟨prefixWord (shift u.length z.1) m, length_prefixWord _ _, z.1, z.2,
      prefixWord_append3 hzU (by simp) ?_⟩
    simpa [length_prefixWord] using hzV'

end LanguageTransitivity

end LanguageTransitivityMixing

/-! ### 2. Synchronizing words -/

section SynchronizingWords

section ShiftPrefixHelpers
variable {A : Type*}

private lemma mapsTo_shift_of_one {Y : Set (ℕ → A)} (hinv : MapsTo (shift (1 : ℕ)) Y Y) :
    ∀ k : ℕ, MapsTo (shift k) Y Y := fun k ↦ by
  induction k with
  | zero => intro y hy; simpa using hy
  | succ k ih => intro y hy; rw [shift_add]; exact hinv (ih hy)

private lemma mem_prefixLanguage_right_of_append {Y : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) Y Y) {u v : List A} (huv : u ++ v ∈ prefixLanguage Y) :
    v ∈ prefixLanguage Y := by
  rcases huv with ⟨y, hy, hpre⟩
  rw [List.length_append, prefixWord_add] at hpre
  exact ⟨shift u.length y, mapsTo_shift_of_one hinv u.length hy, (List.append_inj hpre (by simp)).2⟩

private lemma followerSet_append_subset {Y : Set (ℕ → A)} (hinv : MapsTo (shift (1 : ℕ)) Y Y)
    (u w : List A) : followerSet Y (u ++ w) ⊆ followerSet Y w := fun _ hv ↦
  mem_followerSet_iff.mpr <| mem_prefixLanguage_right_of_append hinv <| by
    rw [← List.append_assoc]; exact mem_followerSet_iff.mp hv

end ShiftPrefixHelpers

section SynchronizingDef
variable {A : Type*}

/-- A finite word `w : List A` is a **synchronizing word** for `Y : Set (ℕ → A)` if `w` lies in
`prefixLanguage Y` and whenever `u ++ w ∈ prefixLanguage Y` and `w ++ v ∈ prefixLanguage Y`, the
concatenation `u ++ w ++ v` also belongs to `prefixLanguage Y`. -/
def IsSynchronizingWord (Y : Set (ℕ → A)) (w : List A) : Prop :=
  w ∈ prefixLanguage Y ∧
    ∀ u v : List A, u ++ w ∈ prefixLanguage Y → w ++ v ∈ prefixLanguage Y →
      u ++ w ++ v ∈ prefixLanguage Y

/-- Definitional expansion of `IsSynchronizingWord`. -/
theorem isSynchronizingWord_def (Y : Set (ℕ → A)) (w : List A) :
    IsSynchronizingWord Y w =
      (w ∈ prefixLanguage Y ∧
        ∀ u v : List A, u ++ w ∈ prefixLanguage Y → w ++ v ∈ prefixLanguage Y →
          u ++ w ++ v ∈ prefixLanguage Y) := rfl

/-- Characterization of `IsSynchronizingWord`. -/
theorem isSynchronizingWord_iff {Y : Set (ℕ → A)} {w : List A} :
    IsSynchronizingWord Y w ↔
      w ∈ prefixLanguage Y ∧
        ∀ u v : List A, u ++ w ∈ prefixLanguage Y → w ++ v ∈ prefixLanguage Y →
          u ++ w ++ v ∈ prefixLanguage Y := Iff.rfl

/-- Every synchronizing word for `Y` belongs to `prefixLanguage Y`. -/
theorem IsSynchronizingWord.mem_prefixLanguage {Y : Set (ℕ → A)} {w : List A}
    (hw : IsSynchronizingWord Y w) : w ∈ prefixLanguage Y := hw.1

/-- For a shift-invariant set `Y` and synchronizing word `w`, prepending any prefix `u` with
`u ++ w ∈ prefixLanguage Y` leaves the follower set unchanged: `F_Y(u w) = F_Y(w)`. -/
theorem IsSynchronizingWord.followerSet_append_eq {Y : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) Y Y) {w : List A} (hw : IsSynchronizingWord Y w)
    {u : List A} (huw : u ++ w ∈ prefixLanguage Y) :
    followerSet Y (u ++ w) = followerSet Y w :=
  Subset.antisymm (followerSet_append_subset hinv u w) fun v hv ↦
    mem_followerSet_iff.mpr (hw.2 u v huw (mem_followerSet_iff.mp hv))

/-- Right extensions of a synchronizing word in `prefixLanguage Y` remain synchronizing. -/
theorem IsSynchronizingWord.append_right {Y : Set (ℕ → A)} {w : List A}
    (hw : IsSynchronizingWord Y w) {x : List A} (hwx : w ++ x ∈ prefixLanguage Y) :
    IsSynchronizingWord Y (w ++ x) := by
  refine ⟨hwx, fun u v hu hv ↦ ?_⟩
  have huw : u ++ w ∈ prefixLanguage Y :=
    mem_prefixLanguage_of_isPrefix ⟨x, by simp [List.append_assoc]⟩ hu
  have hwv : w ++ (x ++ v) ∈ prefixLanguage Y := by simpa [List.append_assoc] using hv
  simpa [List.append_assoc] using hw.2 u (x ++ v) huw hwv

/-- Left extensions of a synchronizing word in a shift-invariant set `Y` remain synchronizing. -/
theorem IsSynchronizingWord.append_left {Y : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) Y Y) {w : List A} (hw : IsSynchronizingWord Y w)
    {u : List A} (huw : u ++ w ∈ prefixLanguage Y) :
    IsSynchronizingWord Y (u ++ w) := by
  refine ⟨huw, fun u' v hu' hv ↦ ?_⟩
  have huuw : (u' ++ u) ++ w ∈ prefixLanguage Y := by simpa [List.append_assoc] using hu'
  have hwv : w ++ v ∈ prefixLanguage Y :=
    followerSet_append_subset hinv u w (mem_followerSet_iff.mp hv)
  simpa [List.append_assoc] using hw.2 (u' ++ u) v huuw hwv

end SynchronizingDef

section SynchronizingExistence
variable {A : Type*}

private def leftQuotWord (w : List A) (F : Set (List A)) : Set (List A) :=
  {v : List A | w ++ v ∈ F}

private lemma mem_leftQuotWord_iff {w : List A} {F : Set (List A)} {v : List A} :
    v ∈ leftQuotWord w F ↔ w ++ v ∈ F := Iff.rfl

private lemma leftQuotWord_eq_foldl (F : Set (List A)) (w : List A) :
    leftQuotWord w F = List.foldl (fun S a ↦ wordLeftQuotient a S) F w := by
  induction w generalizing F with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.foldl_cons, ← ih]
    ext v; simp [mem_leftQuotWord_iff, mem_wordLeftQuotient_iff]

private lemma leftQuotWord_append (w₁ w₂ : List A) (F : Set (List A)) :
    leftQuotWord (w₁ ++ w₂) F = leftQuotWord w₂ (leftQuotWord w₁ F) := by
  ext v; simp [mem_leftQuotWord_iff, List.append_assoc]

private lemma leftQuotWord_followerSet (Y : Set (ℕ → A)) (u w : List A) :
    leftQuotWord w (followerSet Y u) = followerSet Y (u ++ w) := by
  ext v; simp [mem_leftQuotWord_iff, List.append_assoc]

private def reachTargets (Y : Set (ℕ → A)) (w : List A) : Set (Set (List A)) :=
  {F' | ∃ F ∈ followerSetFamily Y, w ∈ F ∧ F' = leftQuotWord w F}

private lemma reachTargets_subset_followerSetFamily (Y : Set (ℕ → A)) (w : List A) :
    reachTargets Y w ⊆ followerSetFamily Y := by
  rintro F' ⟨F, ⟨u, _, rfl⟩, hw, rfl⟩
  rw [leftQuotWord_followerSet]
  exact followerSet_mem_followerSetFamily (mem_followerSet_iff.mp hw)

private lemma followerSet_mem_reachTargets {Y : Set (ℕ → A)} {p w : List A}
    (hpw : p ++ w ∈ prefixLanguage Y) : followerSet Y (p ++ w) ∈ reachTargets Y w :=
  ⟨followerSet Y p, followerSet_mem_followerSetFamily
      (mem_prefixLanguage_of_isPrefix (List.prefix_append p w) hpw),
    mem_followerSet_iff.mpr hpw, (leftQuotWord_followerSet Y p w).symm⟩

private lemma reachTargets_append (Y : Set (ℕ → A)) (w x : List A) :
    reachTargets Y (w ++ x) = leftQuotWord x '' {F' ∈ reachTargets Y w | x ∈ F'} := by
  ext F''
  refine ⟨?_, ?_⟩
  · rintro ⟨F, ⟨u, huL, rfl⟩, hwx, rfl⟩
    have hw_mem : w ∈ followerSet Y u := by
      have h' : u ++ (w ++ x) ∈ prefixLanguage Y := mem_followerSet_iff.mp hwx
      exact mem_followerSet_iff.mpr
        (mem_prefixLanguage_of_isPrefix ⟨x, by simp [List.append_assoc]⟩ h')
    refine ⟨leftQuotWord w (followerSet Y u),
      ⟨⟨followerSet Y u, followerSet_mem_followerSetFamily huL, hw_mem, rfl⟩, ?_⟩,
      (leftQuotWord_append w x _).symm⟩
    simpa [mem_leftQuotWord_iff] using hwx
  · rintro ⟨F', ⟨⟨F, hF, hw, rfl⟩, hx⟩, rfl⟩
    exact ⟨F, hF, mem_leftQuotWord_iff.mp hx, (leftQuotWord_append w x F).symm⟩

/-- Every admissible prefix in a shift-invariant set with finite follower-set family admits an
extension on the right that is a synchronizing word. -/
theorem exists_isSynchronizingWord_append_of_finite_followerSetFamily {Y : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) Y Y) (hfin : (followerSetFamily Y).Finite)
    {u : List A} (hu : u ∈ prefixLanguage Y) :
    ∃ v : List A, IsSynchronizingWord Y (u ++ v) := by
  let S : Set ℕ :=
    {n : ℕ | ∃ v : List A, u ++ v ∈ prefixLanguage Y ∧ (reachTargets Y (u ++ v)).ncard = n}
  have hSne : S.Nonempty := ⟨(reachTargets Y u).ncard, [], by simpa using hu, by simp⟩
  obtain ⟨v, huv, hcard⟩ := Nat.sInf_mem hSne
  have hsub : (reachTargets Y (u ++ v)).Subsingleton := by
    by_contra hnsub
    rw [Set.not_subsingleton_iff] at hnsub
    obtain ⟨F₁, hF₁, F₂, hF₂, hne⟩ := hnsub
    have hdiff : ∃ G₁ ∈ reachTargets Y (u ++ v), ∃ G₂ ∈ reachTargets Y (u ++ v),
        ∃ x : List A, x ∈ G₁ ∧ x ∉ G₂ := by
      by_cases h12 : F₁ ⊆ F₂
      · obtain ⟨x, hx₂, hx₁⟩ := Set.not_subset.mp fun h21 ↦ hne (Subset.antisymm h12 h21)
        exact ⟨F₂, hF₂, F₁, hF₁, x, hx₂, hx₁⟩
      · obtain ⟨x, hx₁, hx₂⟩ := Set.not_subset.mp h12
        exact ⟨F₁, hF₁, F₂, hF₂, x, hx₁, hx₂⟩
    obtain ⟨G₁, ⟨F₀, ⟨z, _, rfl⟩, _, rfl⟩, G₂, hG₂, x, hx₁, hx₂⟩ := hdiff
    have huvx : u ++ (v ++ x) ∈ prefixLanguage Y := by
      rw [leftQuotWord_followerSet, mem_followerSet_iff, List.append_assoc] at hx₁
      simpa [List.append_assoc] using mem_prefixLanguage_right_of_append hinv hx₁
    have hfin_uv : (reachTargets Y (u ++ v)).Finite :=
      hfin.subset (reachTargets_subset_followerSetFamily Y (u ++ v))
    let R : Set (Set (List A)) := {F' ∈ reachTargets Y (u ++ v) | x ∈ F'}
    have hR_ssub : R ⊂ reachTargets Y (u ++ v) :=
      ssubset_iff_subset_ne.mpr ⟨sep_subset _ _, fun heq ↦
        hx₂ ((Set.ext_iff.mp heq G₂).mpr hG₂).2⟩
    have hlt : (reachTargets Y (u ++ (v ++ x))).ncard < sInf S := by
      calc (reachTargets Y (u ++ (v ++ x))).ncard
          = (leftQuotWord x '' R).ncard := by rw [← List.append_assoc, reachTargets_append]
        _ ≤ R.ncard := Set.ncard_image_le (hfin_uv.subset (sep_subset _ _))
        _ < (reachTargets Y (u ++ v)).ncard := Set.ncard_lt_ncard hR_ssub hfin_uv
        _ = sInf S := hcard
    have hmem_S : (reachTargets Y (u ++ (v ++ x))).ncard ∈ S := ⟨v ++ x, huvx, rfl⟩
    exact not_lt_of_ge (Nat.sInf_le hmem_S) hlt
  refine ⟨v, huv, fun p q hpuw hwq ↦ ?_⟩
  have h1 : followerSet Y (u ++ v) ∈ reachTargets Y (u ++ v) := by
    simpa using followerSet_mem_reachTargets (p := []) (w := u ++ v) (by simpa using huv)
  have h2 : followerSet Y (p ++ (u ++ v)) ∈ reachTargets Y (u ++ v) :=
    followerSet_mem_reachTargets hpuw
  have heq : followerSet Y (p ++ (u ++ v)) = followerSet Y (u ++ v) := hsub h2 h1
  have hq : q ∈ followerSet Y (p ++ (u ++ v)) := heq ▸ mem_followerSet_iff.mpr hwq
  simpa [List.append_assoc] using mem_followerSet_iff.mp hq

/-- Every one-sided sofic shift over a discrete alphabet has a finite follower-set family. -/
theorem Subshift.IsSofic.finite_followerSetFamily [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A ℕ} (hX : X.IsSofic) :
    (followerSetFamily (X : Set (ℕ → A))).Finite := by
  obtain ⟨_, _, _, _, M, lbl, _, hY⟩ := hX.exists_oneBlockCode_markovShift
  rw [hY]; exact finite_followerSetFamily_oneBlockCode_markovShift M lbl

/-- In any one-sided sofic shift over a discrete alphabet, every admissible prefix word extends on
the right to a synchronizing word. -/
theorem Subshift.IsSofic.exists_isSynchronizingWord_append [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A ℕ} (hX : X.IsSofic) {u : List A}
    (hu : u ∈ prefixLanguage (X : Set (ℕ → A))) :
    ∃ v : List A, IsSynchronizingWord (X : Set (ℕ → A)) (u ++ v) :=
  exists_isSynchronizingWord_append_of_finite_followerSetFamily
    (X.mapsTo 1) hX.finite_followerSetFamily hu

/-- Every nonempty one-sided sofic shift over a discrete alphabet admits a synchronizing word. -/
theorem Subshift.IsSofic.exists_isSynchronizingWord [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A ℕ} (hXne : (X : Set (ℕ → A)).Nonempty) (hX : X.IsSofic) :
    ∃ w : List A, IsSynchronizingWord (X : Set (ℕ → A)) w := by
  obtain ⟨v, hv⟩ := hX.exists_isSynchronizingWord_append (nil_mem_prefixLanguage_iff.mpr hXne)
  exact ⟨v, by simpa using hv⟩

/-- Every nonempty one-sided sofic shift over a discrete alphabet admits arbitrarily long
synchronizing words. -/
theorem Subshift.IsSofic.exists_isSynchronizingWord_length_ge [TopologicalSpace A]
    [DiscreteTopology A] {X : Subshift A ℕ} (hXne : (X : Set (ℕ → A)).Nonempty)
    (hX : X.IsSofic) (ℓ : ℕ) :
    ∃ w : List A, IsSynchronizingWord (X : Set (ℕ → A)) w ∧ ℓ ≤ w.length := by
  obtain ⟨x, hx⟩ := hXne
  obtain ⟨v, hv⟩ := hX.exists_isSynchronizingWord_append (prefixWord_mem_prefixLanguage hx ℓ)
  exact ⟨prefixWord x ℓ ++ v, hv, by simp⟩

end SynchronizingExistence

end SynchronizingWords

/-! ### 3. Right-resolving edge-labeled multigraphs and finite walks -/

section RightResolvingMultigraphs

section CoreDefs
variable {E V A : Type*}

/-- An edge-labeled directed multigraph `(E, V, src, tgt, ell)` is **right-resolving** if
distinct outgoing edges from the same source vertex carry distinct labels. -/
def IsRightResolving (src : E → V) (ell : E → A) : Prop :=
  ∀ e₁ e₂ : E, src e₁ = src e₂ → ell e₁ = ell e₂ → e₁ = e₂

/-- Definitional expansion of `IsRightResolving`. -/
theorem isRightResolving_def (src : E → V) (ell : E → A) :
    IsRightResolving src ell = (∀ e₁ e₂ : E, src e₁ = src e₂ → ell e₁ = ell e₂ → e₁ = e₂) := rfl

/-- Characterization of `IsRightResolving`. -/
theorem isRightResolving_iff {src : E → V} {ell : E → A} :
    IsRightResolving src ell ↔ ∀ e₁ e₂ : E, src e₁ = src e₂ → ell e₁ = ell e₂ → e₁ = e₂ := Iff.rfl

/-- A list of edges `γ : List E` is a valid **finite walk** from `u : V` to `v : V` in `(src, tgt)`
if `u = v` when `γ = []`, and `src e = u` with `es` a walk from `tgt e` to `v` when `γ = e :: es`.
-/
def IsEdgeWalk (src tgt : E → V) : V → V → List E → Prop
  | u, v, [] => u = v
  | u, v, e :: es => src e = u ∧ IsEdgeWalk src tgt (tgt e) v es

/-- Simplification of `IsEdgeWalk` on the empty walk. -/
@[simp, grind =]
theorem isEdgeWalk_nil_iff {src tgt : E → V} {u v : V} :
    IsEdgeWalk src tgt u v [] ↔ u = v := Iff.rfl

/-- Simplification of `IsEdgeWalk` on a cons walk. -/
@[simp, grind =]
theorem isEdgeWalk_cons_iff {src tgt : E → V} {u v : V} {e : E} {es : List E} :
    IsEdgeWalk src tgt u v (e :: es) ↔ src e = u ∧ IsEdgeWalk src tgt (tgt e) v es := Iff.rfl

/-- Concatenation of compatible finite edge walks is a valid edge walk. -/
theorem isEdgeWalk_append {src tgt : E → V} {u v w : V} {γ₁ γ₂ : List E}
    (h₁ : IsEdgeWalk src tgt u v γ₁) (h₂ : IsEdgeWalk src tgt v w γ₂) :
    IsEdgeWalk src tgt u w (γ₁ ++ γ₂) := by
  induction γ₁ generalizing u with
  | nil => obtain rfl := isEdgeWalk_nil_iff.mp h₁; exact h₂
  | cons e es ih => rw [List.cons_append, isEdgeWalk_cons_iff]; exact ⟨h₁.1, ih h₁.2⟩

/-- In a right-resolving multigraph, two finite walks from the same starting vertex with identical
label lists are equal and terminate at the same vertex. -/
theorem IsRightResolving.walk_eq_and_tgt_eq {src tgt : E → V} {ell : E → A}
    (hrr : IsRightResolving src ell) {u v₁ v₂ : V} {γ₁ γ₂ : List E}
    (h₁ : IsEdgeWalk src tgt u v₁ γ₁) (h₂ : IsEdgeWalk src tgt u v₂ γ₂)
    (hlbl : γ₁.map ell = γ₂.map ell) : γ₁ = γ₂ ∧ v₁ = v₂ := by
  induction γ₁ generalizing u γ₂ with
  | nil =>
    cases γ₂ with
    | nil => exact ⟨rfl, h₁.symm.trans h₂⟩
    | cons _ _ => simp at hlbl
  | cons e₁ es₁ ih =>
    cases γ₂ with
    | nil => simp at hlbl
    | cons e₂ es₂ =>
      simp only [List.map_cons, List.cons.injEq] at hlbl
      have he : e₁ = e₂ := hrr e₁ e₂ (h₁.1.trans h₂.1.symm) hlbl.1
      subst he
      obtain ⟨hes, hv⟩ := ih h₁.2 h₂.2 hlbl.2
      exact ⟨congrArg (e₁ :: ·) hes, hv⟩

/-- **Walk uniqueness in right-resolving multigraphs**: two finite walks from the same starting
vertex with identical label lists are equal. -/
theorem walk_eq_of_isRightResolving {src tgt : E → V} {ell : E → A}
    (hrr : IsRightResolving src ell) {u v₁ v₂ : V} {γ₁ γ₂ : List E}
    (h₁ : IsEdgeWalk src tgt u v₁ γ₁) (h₂ : IsEdgeWalk src tgt u v₂ γ₂)
    (hlbl : γ₁.map ell = γ₂.map ell) : γ₁ = γ₂ :=
  (hrr.walk_eq_and_tgt_eq h₁ h₂ hlbl).1

/-- In a right-resolving multigraph, two infinite walks in `oneSidedEdgeShift src tgt` starting at
the same vertex and carrying the same `1`-block label sequence are identical. -/
theorem IsRightResolving.oneSidedEdgeShift_eq_of_oneBlockCode_eq [TopologicalSpace E]
    [DiscreteTopology E] {src tgt : E → V} {ell : E → A} (hrr : IsRightResolving src ell)
    {ξ₁ ξ₂ : ℕ → E} (h₁ : ξ₁ ∈ oneSidedEdgeShift src tgt) (h₂ : ξ₂ ∈ oneSidedEdgeShift src tgt)
    (hsrc : src (ξ₁ 0) = src (ξ₂ 0)) (hlbl : oneBlockCode ell ξ₁ = oneBlockCode ell ξ₂) :
    ξ₁ = ξ₂ := by
  ext n
  induction n with
  | zero => exact hrr _ _ hsrc (congrFun hlbl 0)
  | succ n ih =>
    have hs1 := mem_oneSidedEdgeShift_iff.mp h₁ n
    have hs2 := mem_oneSidedEdgeShift_iff.mp h₂ n
    exact hrr _ _ (hs1.symm.trans (ih ▸ hs2)) (congrFun hlbl (n + 1))

end CoreDefs

section MatrixWalkBridge
variable {E V : Type*}

private lemma isEdgeWalk_getElem_step {src tgt : E → V} {u v : V} {γ : List E}
    (hγ : IsEdgeWalk src tgt u v γ) :
    (∀ (hi : 0 < γ.length), src (γ[0]'hi) = u) ∧
      (∀ (hi : 0 < γ.length), tgt (γ[γ.length - 1]'(by omega)) = v) ∧
      ∀ i : ℕ, (hi : i + 1 < γ.length) → tgt (γ[i]'(by omega)) = src (γ[i + 1]'hi) := by
  induction γ generalizing u with
  | nil => simp
  | cons e es ih =>
    obtain ⟨h0, hlast, hstep⟩ := ih hγ.2
    refine ⟨fun _ ↦ hγ.1, fun _ ↦ ?_, fun i hi ↦ ?_⟩
    · cases es with
      | nil => exact hγ.2
      | cons e' es' => simpa using hlast (by simp)
    · cases i with
      | zero => exact (h0 (by simpa using hi)).symm
      | succ i => exact hstep i (by simpa using hi)

/-- Any finite walk `γ` from `tgt e₁` to `src e₂` witnesses `(e₁, e₂)`-positivity of
`(edgeTransitionMatrix src tgt).natPow (γ.length + 1)`. -/
theorem natPow_edgeTransitionMatrix_pos_of_isEdgeWalk [Fintype E] {src tgt : E → V}
    {e₁ e₂ : E} {γ : List E} (hγ : IsEdgeWalk src tgt (tgt e₁) (src e₂) γ) :
    0 < ((edgeTransitionMatrix src tgt).natPow (γ.length + 1)) e₁ e₂ := by
  let δ : List E := e₁ :: (γ ++ [e₂])
  have hδ_len : δ.length = γ.length + 2 := by simp [δ]
  let w : Fin (γ.length + 2) → E := fun i ↦ δ[i.1]'(by omega)
  have hwalk : IsEdgeWalk src tgt (src e₁) (tgt e₂) δ :=
    isEdgeWalk_cons_iff.mpr ⟨rfl, isEdgeWalk_append hγ (isEdgeWalk_cons_iff.mpr ⟨rfl, rfl⟩)⟩
  have hadm : w ∈ admissibleWordsBetween (edgeTransitionMatrix src tgt) (γ.length + 1) e₁ e₂ :=
    ⟨fun k ↦ edgeTransitionMatrix_apply_eq_one_iff.mpr
      ((isEdgeWalk_getElem_step hwalk).2.2 k.1 (by omega)), rfl, by simp [w, δ]⟩
  exact (natPow_pos_iff_admissibleWordsBetween_nonempty
    (isZeroOne_edgeTransitionMatrix src tgt) (γ.length + 1) e₁ e₂).mpr ⟨w, hadm⟩

/-- Vertex-level walk reachability in `(src, tgt)` implies `IsIrreducibleNat` of
`edgeTransitionMatrix src tgt`. -/
theorem isIrreducibleNat_edgeTransitionMatrix_of_walk [Fintype E] {src tgt : E → V}
    (hwalk : ∀ u v : V, ∃ γ : List E, IsEdgeWalk src tgt u v γ) :
    (edgeTransitionMatrix src tgt).IsIrreducibleNat := fun e₁ e₂ ↦ by
  obtain ⟨γ, hγ⟩ := hwalk (tgt e₁) (src e₂)
  exact ⟨γ.length + 1, by omega, natPow_edgeTransitionMatrix_pos_of_isEdgeWalk hγ⟩

/-- Uniform vertex-level walk mixing in `(src, tgt)` implies `IsPrimitiveNat` of
`edgeTransitionMatrix src tgt`. -/
theorem isPrimitiveNat_edgeTransitionMatrix_of_walk [Fintype E] {src tgt : E → V} {N : ℕ}
    (hmix : ∀ m ≥ N, ∀ u v : V, ∃ γ : List E, γ.length = m ∧ IsEdgeWalk src tgt u v γ) :
    (edgeTransitionMatrix src tgt).IsPrimitiveNat := by
  refine ⟨N + 1, by omega, fun e₁ e₂ ↦ ?_⟩
  obtain ⟨γ, hlen, hγ⟩ := hmix N le_rfl (tgt e₁) (src e₂)
  simpa [hlen] using natPow_edgeTransitionMatrix_pos_of_isEdgeWalk hγ

end MatrixWalkBridge

end RightResolvingMultigraphs

/-! ### 4. The Fischer cover construction and main theorems -/

section FischerCover

section Construction
variable {A : Type u}

/-- The set of **Fischer cover vertices** of `Y : Set (ℕ → A)`, consisting of all follower sets
`followerSet Y w` of synchronizing words `w` for `Y`. -/
def fischerVertices (Y : Set (ℕ → A)) : Set (Set (List A)) :=
  {F | ∃ w : List A, IsSynchronizingWord Y w ∧ F = followerSet Y w}

/-- Definitional expansion of `fischerVertices`. -/
theorem fischerVertices_def (Y : Set (ℕ → A)) :
    fischerVertices Y = {F | ∃ w : List A, IsSynchronizingWord Y w ∧ F = followerSet Y w} := rfl

/-- Membership characterization for `fischerVertices Y`. -/
@[simp, grind =]
theorem mem_fischerVertices_iff {Y : Set (ℕ → A)} {F : Set (List A)} :
    F ∈ fischerVertices Y ↔ ∃ w : List A, IsSynchronizingWord Y w ∧ F = followerSet Y w := Iff.rfl

/-- Every Fischer cover vertex belongs to `followerSetFamily Y`. -/
theorem fischerVertices_subset_followerSetFamily (Y : Set (ℕ → A)) :
    fischerVertices Y ⊆ followerSetFamily Y := fun _ ⟨w, hw, hF⟩ ↦
  ⟨w, hw.mem_prefixLanguage, hF.symm⟩

/-- Finiteness of `followerSetFamily Y` implies finiteness of `fischerVertices Y`. -/
theorem finite_fischerVertices {Y : Set (ℕ → A)} (hfin : (followerSetFamily Y).Finite) :
    (fischerVertices Y).Finite :=
  hfin.subset (fischerVertices_subset_followerSetFamily Y)

/-- Every sofic subshift over a discrete alphabet has finitely many Fischer cover vertices. -/
theorem Subshift.IsSofic.finite_fischerVertices [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A ℕ} (hX : X.IsSofic) : (fischerVertices (X : Set (ℕ → A))).Finite :=
  FullShift.finite_fischerVertices hX.finite_followerSetFamily

/-- `fischerVertices Y` is nonempty whenever `Y` admits a synchronizing word. -/
theorem nonempty_fischerVertices {Y : Set (ℕ → A)} (hw : ∃ w, IsSynchronizingWord Y w) :
    (fischerVertices Y).Nonempty :=
  let ⟨w, hw⟩ := hw; ⟨followerSet Y w, w, hw, rfl⟩

/-- Every nonempty sofic subshift over a discrete alphabet has nonempty `fischerVertices`. -/
theorem Subshift.IsSofic.nonempty_fischerVertices [TopologicalSpace A] [DiscreteTopology A]
    {X : Subshift A ℕ} (hXne : (X : Set (ℕ → A)).Nonempty) (hX : X.IsSofic) :
    (fischerVertices (X : Set (ℕ → A))).Nonempty :=
  FullShift.nonempty_fischerVertices (hX.exists_isSynchronizingWord hXne)

/-- Single-symbol left quotient `wordLeftQuotient a F` preserves membership in `fischerVertices Y`
whenever `[a] ∈ F`. -/
theorem wordLeftQuotient_mem_fischerVertices {Y : Set (ℕ → A)} {F : Set (List A)}
    (hF : F ∈ fischerVertices Y) {a : A} (ha : [a] ∈ F) :
    wordLeftQuotient a F ∈ fischerVertices Y := by
  rcases hF with ⟨w, hw, rfl⟩
  exact ⟨w ++ [a], hw.append_right (mem_followerSet_iff.mp ha),
    (followerSet_append_singleton Y w a).symm⟩

/-- The edge type `{(F, a) ∈ fischerVertices Y × A | [a] ∈ F}` of the Fischer cover of `Y`. -/
def fischerEdge (Y : Set (ℕ → A)) : Type u := {p : fischerVertices Y × A // [p.2] ∈ p.1.1}

/-- Definitional expansion of `fischerEdge`. -/
theorem fischerEdge_def (Y : Set (ℕ → A)) :
    fischerEdge Y = {p : fischerVertices Y × A // [p.2] ∈ p.1.1} := rfl

/-- Discrete topology on `fischerEdge Y`. -/
instance instTopologicalSpaceFischerEdge (Y : Set (ℕ → A)) :
    TopologicalSpace (fischerEdge Y) := ⊥

/-- `fischerEdge Y` carries the discrete topology. -/
instance instDiscreteTopologyFischerEdge (Y : Set (ℕ → A)) :
    DiscreteTopology (fischerEdge Y) := ⟨rfl⟩

/-- When `A` is finite and `fischerVertices Y` is finite, `fischerEdge Y` is finite. -/
theorem finite_fischerEdge [Finite A] {Y : Set (ℕ → A)} (hfin : (fischerVertices Y).Finite) :
    Finite (fischerEdge Y) := by
  have hfinV : Finite (fischerVertices Y) := hfin.to_subtype
  rw [fischerEdge_def]
  infer_instance

/-- When `A` is finite and discrete and `X` is sofic, `fischerEdge (X : Set (ℕ → A))` is finite. -/
theorem Subshift.IsSofic.finite_fischerEdge [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {X : Subshift A ℕ} (hX : X.IsSofic) : Finite (fischerEdge (X : Set (ℕ → A))) :=
  FullShift.finite_fischerEdge hX.finite_fischerVertices

/-- Source vertex map `(F, a) ↦ F` of the Fischer cover. -/
def fischerSrc (Y : Set (ℕ → A)) (e : fischerEdge Y) : fischerVertices Y := e.1.1

/-- Evaluation of `fischerSrc`. -/
@[simp, grind =]
theorem fischerSrc_apply (Y : Set (ℕ → A)) (e : fischerEdge Y) : fischerSrc Y e = e.1.1 := rfl

/-- Edge-label map `(F, a) ↦ a` of the Fischer cover. -/
def fischerLabel (Y : Set (ℕ → A)) (e : fischerEdge Y) : A := e.1.2

/-- Evaluation of `fischerLabel`. -/
@[simp, grind =]
theorem fischerLabel_apply (Y : Set (ℕ → A)) (e : fischerEdge Y) : fischerLabel Y e = e.1.2 := rfl

/-- Target vertex map `(F, a) ↦ a⁻¹ F` of the Fischer cover. -/
def fischerTgt (Y : Set (ℕ → A)) (e : fischerEdge Y) : fischerVertices Y :=
  ⟨wordLeftQuotient e.1.2 e.1.1.1, wordLeftQuotient_mem_fischerVertices e.1.1.2 e.2⟩

/-- Coercion evaluation of `fischerTgt`. -/
@[simp, grind =]
theorem coe_fischerTgt_apply (Y : Set (ℕ → A)) (e : fischerEdge Y) :
    (fischerTgt Y e : Set (List A)) = wordLeftQuotient e.1.2 e.1.1.1 := rfl

/-- The Fischer cover is right-resolving. -/
theorem fischerCover_isRightResolving (Y : Set (ℕ → A)) :
    IsRightResolving (fischerSrc Y) (fischerLabel Y) := fun _ _ hsrc hlbl ↦
  Subtype.ext (Prod.ext hsrc hlbl)

/-- Characterization of finite walks in the Fischer cover: a walk from `F` to `F'` labeled `w`
exists if and only if `w ∈ F.1` and `F'.1 = List.foldl (fun S a ↦ wordLeftQuotient a S) F.1 w`.
-/
theorem fischerWalk_iff {Y : Set (ℕ → A)} {F F' : fischerVertices Y} {w : List A} :
    (∃ γ : List (fischerEdge Y),
      IsEdgeWalk (fischerSrc Y) (fischerTgt Y) F F' γ ∧ γ.map (fischerLabel Y) = w) ↔
      w ∈ F.1 ∧ F'.1 = List.foldl (fun S a ↦ wordLeftQuotient a S) F.1 w := by
  induction w generalizing F with
  | nil =>
    refine ⟨?_, fun ⟨_, hF'⟩ ↦ ⟨[], isEdgeWalk_nil_iff.mpr (Subtype.ext hF'.symm), rfl⟩⟩
    rintro ⟨γ, hγ, hmap⟩
    cases γ with
    | nil =>
      obtain rfl := isEdgeWalk_nil_iff.mp hγ
      rcases F.2 with ⟨u, hu, hFu⟩
      exact ⟨hFu.symm ▸ nil_mem_followerSet_iff.mpr hu.mem_prefixLanguage, rfl⟩
    | cons _ _ => simp at hmap
  | cons a ws ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨γ, hγ, hmap⟩
      cases γ with
      | nil => simp at hmap
      | cons e es =>
        simp only [List.map_cons, List.cons.injEq] at hmap
        obtain ⟨hsrc, hwalk⟩ := isEdgeWalk_cons_iff.mp hγ
        have he1 : e.1.1 = F := hsrc
        have he2 : e.1.2 = a := hmap.1
        obtain ⟨hws, hfold⟩ := (ih (F := fischerTgt Y e)).mp ⟨es, hwalk, hmap.2⟩
        rw [coe_fischerTgt_apply, he1, he2, mem_wordLeftQuotient_iff] at hws
        rw [coe_fischerTgt_apply, he1, he2] at hfold
        exact ⟨hws, hfold⟩
    · rintro ⟨hmem, hfold⟩
      have ha : [a] ∈ F.1 := by
        rcases F.2 with ⟨u, _, hFu⟩
        have hmem' : a :: ws ∈ followerSet Y u := hFu ▸ hmem
        exact hFu.symm ▸ mem_followerSet_iff.mpr
          (mem_prefixLanguage_of_isPrefix ⟨ws, by simp⟩ (mem_followerSet_iff.mp hmem'))
      let e : fischerEdge Y := ⟨(F, a), ha⟩
      have hws : ws ∈ (fischerTgt Y e).1 := by
        rw [coe_fischerTgt_apply, mem_wordLeftQuotient_iff]; exact hmem
      obtain ⟨es, hwalk, hmap⟩ := (ih (F := fischerTgt Y e)).mpr ⟨hws, hfold⟩
      exact ⟨e :: es, isEdgeWalk_cons_iff.mpr ⟨rfl, hwalk⟩, by
        rw [List.map_cons, fischerLabel_apply, hmap]⟩

/-- Unique-walk form of `fischerWalk_iff` (by right-resolvingness of the Fischer cover). -/
theorem existsUnique_fischerWalk_iff {Y : Set (ℕ → A)} {F F' : fischerVertices Y} {w : List A} :
    (∃! γ : List (fischerEdge Y),
      IsEdgeWalk (fischerSrc Y) (fischerTgt Y) F F' γ ∧ γ.map (fischerLabel Y) = w) ↔
      w ∈ F.1 ∧ F'.1 = List.foldl (fun S a ↦ wordLeftQuotient a S) F.1 w :=
  ⟨fun ⟨γ, hγ, _⟩ ↦ fischerWalk_iff.mp ⟨γ, hγ⟩, fun h ↦
    let ⟨γ, hγ⟩ := fischerWalk_iff.mpr h
    ⟨γ, hγ, fun _ hγ' ↦ walk_eq_of_isRightResolving (fischerCover_isRightResolving Y)
      hγ'.1 hγ.1 (hγ'.2.trans hγ.2.symm)⟩⟩

/-- Every walk in the Fischer cover labeled by a synchronizing word `w` resets its terminal
vertex to `followerSet Y w`. -/
theorem fischerCover_tgt_eq_followerSet_of_isSynchronizingWord {Y : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) Y Y) {F F' : fischerVertices Y} {w : List A}
    (hw : IsSynchronizingWord Y w) {γ : List (fischerEdge Y)}
    (hγ : IsEdgeWalk (fischerSrc Y) (fischerTgt Y) F F' γ) (hlbl : γ.map (fischerLabel Y) = w) :
    F'.1 = followerSet Y w := by
  obtain ⟨hwF, hfold⟩ := fischerWalk_iff.mp ⟨γ, hγ, hlbl⟩
  rcases F.2 with ⟨u, _, hFu⟩
  have huw : u ++ w ∈ prefixLanguage Y := mem_followerSet_iff.mp (hFu ▸ hwF)
  have hleft : List.foldl (fun S a ↦ wordLeftQuotient a S) F.1 w = followerSet Y (u ++ w) := by
    rw [← leftQuotWord_eq_foldl, hFu, leftQuotWord_followerSet]
  rw [hfold, hleft]
  exact hw.followerSet_append_eq hinv huw

end Construction

section MainTheorems
variable {A : Type u} [TopologicalSpace A] [DiscreteTopology A]

private lemma prefixLanguage_labeledEdgeShift_fischerCover_subset (X : Subshift A ℕ)
    [Finite (fischerEdge (X : Set (ℕ → A)))] :
    prefixLanguage (labeledEdgeShift (fischerSrc (X : Set (ℕ → A)))
        (fischerTgt (X : Set (ℕ → A))) (fischerLabel (X : Set (ℕ → A))) : Set (ℕ → A)) ⊆
      prefixLanguage (X : Set (ℕ → A)) := by
  rintro w ⟨y, hy, hyw⟩
  rw [SetLike.mem_coe, mem_labeledEdgeShift_iff] at hy
  rcases hy with ⟨ξ, hξ, rfl⟩
  let m : ℕ := w.length
  let γ : List (fischerEdge (X : Set (ℕ → A))) := List.ofFn fun i : Fin m ↦ ξ i.1
  let F' : fischerVertices (X : Set (ℕ → A)) :=
    if hm : m = 0 then fischerSrc (X : Set (ℕ → A)) (ξ 0)
    else fischerTgt (X : Set (ℕ → A)) (ξ (m - 1))
  have hwalk : IsEdgeWalk (fischerSrc (X : Set (ℕ → A))) (fischerTgt (X : Set (ℕ → A)))
      (fischerSrc (X : Set (ℕ → A)) (ξ 0)) F' γ := by
    have hstep : ∀ k : ℕ, IsEdgeWalk (fischerSrc (X : Set (ℕ → A))) (fischerTgt (X : Set (ℕ → A)))
        (fischerSrc (X : Set (ℕ → A)) (ξ 0))
        (if k = 0 then fischerSrc (X : Set (ℕ → A)) (ξ 0)
          else fischerTgt (X : Set (ℕ → A)) (ξ (k - 1)))
        (List.ofFn fun i : Fin k ↦ ξ i.1) := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.ofFn_succ', List.concat_eq_append]
        refine isEdgeWalk_append ih (isEdgeWalk_cons_iff.mpr ⟨?_, ?_⟩)
        · split_ifs with hk0
          · subst hk0; rfl
          · simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using
              (mem_oneSidedEdgeShift_iff.mp hξ (k - 1)).symm
        · simp
    simpa [γ, F'] using hstep m
  have hmap : γ.map (fischerLabel (X : Set (ℕ → A))) =
      prefixWord (oneBlockCode (fischerLabel (X : Set (ℕ → A))) ξ) m :=
    List.ext_getElem (by simp [γ]) fun i hi₁ hi₂ ↦ by simp [γ, m]
  obtain ⟨hmem, _⟩ := fischerWalk_iff.mp ⟨γ, hwalk, hmap⟩
  rcases (fischerSrc (X : Set (ℕ → A)) (ξ 0)).2 with ⟨u, _, hFu⟩
  have huw : u ++ w ∈ prefixLanguage (X : Set (ℕ → A)) := by
    rw [← hyw]; exact mem_followerSet_iff.mp (hFu ▸ hmem)
  exact mem_prefixLanguage_right_of_append (X.mapsTo 1) huw

/-- **Fischer Cover Presentation Theorem**: for every language-transitive sofic subshift `X` over a
finite discrete alphabet, the edge-labeled shift of its Fischer cover equals `X`. -/
theorem labeledEdgeShift_fischerCover_eq [Finite A] {X : Subshift A ℕ}
    (htr : X.IsLanguageTransitive) (hsofic : X.IsSofic) :
    let _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
    labeledEdgeShift (fischerSrc (X : Set (ℕ → A)))
      (fischerTgt (X : Set (ℕ → A))) (fischerLabel (X : Set (ℕ → A))) = X := by
  let _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
  refine Subshift.prefixLanguage_eq_iff.mp
    (Subset.antisymm (prefixLanguage_labeledEdgeShift_fischerCover_subset X) fun w hw ↦ ?_)
  obtain ⟨s, hs⟩ := hsofic.exists_isSynchronizingWord htr.nonempty
  obtain ⟨t, z, hz, hpre⟩ := htr.2 s hs.mem_prefixLanguage w hw
  obtain ⟨hzs, hzw⟩ := prefixWord_eq_append3 hpre
  let k : ℕ := s.length + t.length
  let u : ℕ → List A := fun n ↦ prefixWord z (k + n)
  have hu_sync : ∀ n : ℕ, IsSynchronizingWord (X : Set (ℕ → A)) (u n) := fun n ↦ by
    have hpre_n : u n ∈ prefixLanguage (X : Set (ℕ → A)) :=
      prefixWord_mem_prefixLanguage hz (k + n)
    have hsplit : u n = s ++ prefixWord (shift s.length z) (t.length + n) := by
      simpa [u, k, add_assoc, hzs] using prefixWord_add z s.length (t.length + n)
    exact hsplit ▸ hs.append_right (hsplit ▸ hpre_n)
  have hedge_mem : ∀ n : ℕ, [z (k + n)] ∈ followerSet (X : Set (ℕ → A)) (u n) := fun n ↦ by
    rw [mem_followerSet_iff, ← prefixWord_succ]
    exact prefixWord_mem_prefixLanguage hz (k + n + 1)
  let ξ : ℕ → fischerEdge (X : Set (ℕ → A)) := fun n ↦
    ⟨(⟨followerSet (X : Set (ℕ → A)) (u n), u n, hu_sync n, rfl⟩, z (k + n)), hedge_mem n⟩
  have hξ : ξ ∈ oneSidedEdgeShift (fischerSrc (X : Set (ℕ → A))) (fischerTgt (X : Set (ℕ → A))) :=
    mem_oneSidedEdgeShift_iff.mpr fun n ↦ Subtype.ext <| by
      rw [coe_fischerTgt_apply, fischerSrc_apply]
      dsimp only [ξ]
      rw [← followerSet_append_singleton, ← prefixWord_succ]
      rfl
  refine ⟨oneBlockCode (fischerLabel (X : Set (ℕ → A))) ξ,
    mem_labeledEdgeShift_iff.mpr ⟨ξ, hξ, rfl⟩, ?_⟩
  have hshift_eq : oneBlockCode (fischerLabel (X : Set (ℕ → A))) ξ = shift k z := by ext n; rfl
  rw [hshift_eq]; exact hzw

/-- **Irreducibility of the Fischer Cover**: when `X` is language-transitive and sofic, every pair
of Fischer cover vertices is connected by a nonempty finite walk, and the edge transition matrix is
irreducible (`IsIrreducibleNat`). -/
theorem fischerCover_isIrreducible [Finite A] {X : Subshift A ℕ}
    (htr : X.IsLanguageTransitive) (hsofic : X.IsSofic) :
    (∀ F₁ F₂ : fischerVertices (X : Set (ℕ → A)),
      ∃ γ : List (fischerEdge (X : Set (ℕ → A))), 1 ≤ γ.length ∧
        IsEdgeWalk (fischerSrc (X : Set (ℕ → A))) (fischerTgt (X : Set (ℕ → A))) F₁ F₂ γ) ∧
    (have _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
     let _ : Fintype (fischerEdge (X : Set (ℕ → A))) := Fintype.ofFinite _
     (edgeTransitionMatrix (fischerSrc (X : Set (ℕ → A)))
       (fischerTgt (X : Set (ℕ → A)))).IsIrreducibleNat) := by
  have hreach : ∀ F₁ F₂ : fischerVertices (X : Set (ℕ → A)),
      ∃ γ : List (fischerEdge (X : Set (ℕ → A))), 1 ≤ γ.length ∧
        IsEdgeWalk (fischerSrc (X : Set (ℕ → A))) (fischerTgt (X : Set (ℕ → A))) F₁ F₂ γ := by
    intro F₁ F₂
    rcases F₁.2 with ⟨w₁, hw₁, hF₁⟩
    rcases F₂.2 with ⟨w₂, hw₂, hF₂⟩
    obtain ⟨y, hy, hypre⟩ := hw₁.mem_prefixLanguage
    have hw₁_ext : w₁ ++ [y w₁.length] ∈ prefixLanguage (X : Set (ℕ → A)) :=
      ⟨y, hy, by rw [List.length_append, List.length_singleton, prefixWord_succ, hypre]⟩
    obtain ⟨t, ht⟩ := htr.2 (w₁ ++ [y w₁.length]) hw₁_ext w₂ hw₂.mem_prefixLanguage
    let z : List A := y w₁.length :: (t ++ w₂)
    have hwz : w₁ ++ z ∈ prefixLanguage (X : Set (ℕ → A)) := by
      simpa only [z, List.append_assoc, List.cons_append, List.nil_append] using ht
    have hzF₁ : z ∈ F₁.1 := hF₁.symm ▸ mem_followerSet_iff.mpr hwz
    have hfold : F₂.1 = List.foldl (fun S a ↦ wordLeftQuotient a S) F₁.1 z := by
      rw [← leftQuotWord_eq_foldl, hF₁, leftQuotWord_followerSet, hF₂]
      have hwz' : (w₁ ++ [y w₁.length] ++ t) ++ w₂ ∈ prefixLanguage (X : Set (ℕ → A)) := by
        simpa only [List.append_assoc] using ht
      have hinv : MapsTo (shift (1 : ℕ)) (X : Set (ℕ → A)) (X : Set (ℕ → A)) := X.mapsTo 1
      have hcoll := hw₂.followerSet_append_eq hinv hwz'
      simpa only [z, List.append_assoc, List.cons_append, List.nil_append] using hcoll.symm
    obtain ⟨γ, hγ, hmap⟩ := fischerWalk_iff.mpr ⟨hzF₁, hfold⟩
    refine ⟨γ, ?_, hγ⟩
    have hlen : γ.length = z.length := by simpa using congrArg List.length hmap
    rw [hlen]; dsimp only [z]; simp
  refine ⟨hreach, ?_⟩
  have _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
  let _ : Fintype (fischerEdge (X : Set (ℕ → A))) := Fintype.ofFinite _
  exact isIrreducibleNat_edgeTransitionMatrix_of_walk fun u v ↦
    let ⟨γ, _, hγ⟩ := hreach u v; ⟨γ, hγ⟩

/-- Arbitrary-`Fintype` form of edge-matrix irreducibility for the Fischer cover. -/
theorem isIrreducibleNat_edgeTransitionMatrix_fischerCover [Finite A] {X : Subshift A ℕ}
    [Fintype (fischerEdge (X : Set (ℕ → A)))]
    (htr : X.IsLanguageTransitive) (hsofic : X.IsSofic) :
    (edgeTransitionMatrix (fischerSrc (X : Set (ℕ → A)))
      (fischerTgt (X : Set (ℕ → A)))).IsIrreducibleNat :=
  isIrreducibleNat_edgeTransitionMatrix_of_walk fun u v ↦
    let ⟨γ, _, hγ⟩ := (fischerCover_isIrreducible htr hsofic).1 u v; ⟨γ, hγ⟩

/-- **Primitivity of the Fischer Cover under Mixing**: when `X` is language-mixing and sofic,
there exists a uniform threshold `N` such that every ordered pair of Fischer vertices is joined by
a walk of every length `m ≥ N`, and the edge transition matrix is primitive (`IsPrimitiveNat`). -/
theorem fischerCover_isPrimitive_of_isLanguageMixing [Finite A] {X : Subshift A ℕ}
    (hmix : X.IsLanguageMixing) (hsofic : X.IsSofic) :
    (∃ N : ℕ, ∀ m ≥ N, ∀ F₁ F₂ : fischerVertices (X : Set (ℕ → A)),
      ∃ γ : List (fischerEdge (X : Set (ℕ → A))), γ.length = m ∧
        IsEdgeWalk (fischerSrc (X : Set (ℕ → A))) (fischerTgt (X : Set (ℕ → A))) F₁ F₂ γ) ∧
    (have _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
     let _ : Fintype (fischerEdge (X : Set (ℕ → A))) := Fintype.ofFinite _
     (edgeTransitionMatrix (fischerSrc (X : Set (ℕ → A)))
       (fischerTgt (X : Set (ℕ → A)))).IsPrimitiveNat) := by
  have _ : Finite (fischerVertices (X : Set (ℕ → A))) :=
    hsofic.finite_fischerVertices.to_subtype
  let _ : Fintype (fischerVertices (X : Set (ℕ → A))) := Fintype.ofFinite _
  choose rep hrep_sync hrep_eq using fun F : fischerVertices (X : Set (ℕ → A)) ↦ F.2
  have hpair : ∀ p : fischerVertices (X : Set (ℕ → A)) × fischerVertices (X : Set (ℕ → A)),
      ∃ Np : ℕ, ∀ k ≥ Np, ∃ t : List A, t.length = k ∧
        rep p.1 ++ t ++ rep p.2 ∈ prefixLanguage (X : Set (ℕ → A)) := fun ⟨F₁, F₂⟩ ↦
    hmix.2 (rep F₁) (hrep_sync F₁).mem_prefixLanguage (rep F₂) (hrep_sync F₂).mem_prefixLanguage
  choose N_of hN_of using hpair
  let N : ℕ := Finset.univ.sup fun p : fischerVertices (X : Set (ℕ → A)) ×
      fischerVertices (X : Set (ℕ → A)) ↦ N_of p + (rep p.2).length
  have hmix_vert : ∀ m ≥ N, ∀ F₁ F₂ : fischerVertices (X : Set (ℕ → A)),
      ∃ γ : List (fischerEdge (X : Set (ℕ → A))), γ.length = m ∧
        IsEdgeWalk (fischerSrc (X : Set (ℕ → A))) (fischerTgt (X : Set (ℕ → A))) F₁ F₂ γ := by
    intro m hm F₁ F₂
    have hle : N_of (F₁, F₂) + (rep F₂).length ≤ N := Finset.le_sup (f := fun p ↦
      N_of p + (rep p.2).length) (Finset.mem_univ (F₁, F₂))
    obtain ⟨t, htl, hmem⟩ := hN_of (F₁, F₂) (m - (rep F₂).length) (by omega)
    let z : List A := t ++ rep F₂
    have hz_mem : rep F₁ ++ z ∈ prefixLanguage (X : Set (ℕ → A)) := by
      simpa only [z, List.append_assoc] using hmem
    have hzF₁ : z ∈ F₁.1 := hrep_eq F₁ ▸ mem_followerSet_iff.mpr hz_mem
    have hfold : F₂.1 = List.foldl (fun S a ↦ wordLeftQuotient a S) F₁.1 z := by
      rw [← leftQuotWord_eq_foldl, hrep_eq F₁, leftQuotWord_followerSet, hrep_eq F₂]
      have hinv : MapsTo (shift (1 : ℕ)) (X : Set (ℕ → A)) (X : Set (ℕ → A)) := X.mapsTo 1
      have hcoll := (hrep_sync F₂).followerSet_append_eq hinv hmem
      simpa only [z, List.append_assoc] using hcoll.symm
    obtain ⟨γ, hγ, hmap⟩ := fischerWalk_iff.mpr ⟨hzF₁, hfold⟩
    refine ⟨γ, ?_, hγ⟩
    have hlen : γ.length = z.length := by simpa using congrArg List.length hmap
    rw [hlen]; simp only [z, List.length_append, htl]; omega
  refine ⟨⟨N, hmix_vert⟩, ?_⟩
  have _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
  let _ : Fintype (fischerEdge (X : Set (ℕ → A))) := Fintype.ofFinite _
  exact isPrimitiveNat_edgeTransitionMatrix_of_walk hmix_vert

/-- Arbitrary-`Fintype` form of edge-matrix primitivity for the Fischer cover. -/
theorem isPrimitiveNat_edgeTransitionMatrix_fischerCover [Finite A] {X : Subshift A ℕ}
    [Fintype (fischerEdge (X : Set (ℕ → A)))]
    (hmix : X.IsLanguageMixing) (hsofic : X.IsSofic) :
    (edgeTransitionMatrix (fischerSrc (X : Set (ℕ → A)))
      (fischerTgt (X : Set (ℕ → A)))).IsPrimitiveNat :=
  let ⟨_, hmix_vert⟩ := (fischerCover_isPrimitive_of_isLanguageMixing hmix hsofic).1
  isPrimitiveNat_edgeTransitionMatrix_of_walk hmix_vert

omit [DiscreteTopology A] in
private lemma fischerEdge_row_essential {X : Subshift A ℕ} :
    ∀ e : fischerEdge (X : Set (ℕ → A)), ∃ e' : fischerEdge (X : Set (ℕ → A)),
      edgeTransitionMatrix (fischerSrc (X : Set (ℕ → A)))
        (fischerTgt (X : Set (ℕ → A))) e e' = 1 := fun e ↦ by
  rcases (fischerTgt (X : Set (ℕ → A)) e).2 with ⟨w, hw, hw_eq⟩
  obtain ⟨y, hy, hypre⟩ := hw.mem_prefixLanguage
  have ha : [y w.length] ∈ (fischerTgt (X : Set (ℕ → A)) e).1 := by
    refine hw_eq.symm ▸ mem_followerSet_iff.mpr ⟨y, hy, ?_⟩
    rw [List.length_append, List.length_singleton, prefixWord_succ, hypre]
  exact ⟨⟨(fischerTgt (X : Set (ℕ → A)) e, y w.length), ha⟩,
    edgeTransitionMatrix_apply_eq_one_iff.mpr rfl⟩

/-- The one-sided edge shift of the Fischer cover of a language-transitive sofic shift is
topologically transitive. -/
theorem isTopologicallyTransitive_oneSidedEdgeShift_fischerCover [Finite A] {X : Subshift A ℕ}
    (htr : X.IsLanguageTransitive) (hsofic : X.IsSofic) :
    Dynamics.IsTopologicallyTransitive
      ((oneSidedEdgeShift (fischerSrc (X : Set (ℕ → A)))
        (fischerTgt (X : Set (ℕ → A)))).restrictShift 1) := by
  have _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
  let _ : Fintype (fischerEdge (X : Set (ℕ → A))) := Fintype.ofFinite _
  rw [oneSidedEdgeShift_def, isTopologicallyTransitive_oneSidedMarkovShift_iff
    (isZeroOne_edgeTransitionMatrix _ _) fischerEdge_row_essential]
  exact isIrreducibleNat_edgeTransitionMatrix_fischerCover htr hsofic

/-- The one-sided edge shift of the Fischer cover of a language-mixing sofic shift is
topologically mixing. -/
theorem isTopologicallyMixing_oneSidedEdgeShift_fischerCover [Finite A] {X : Subshift A ℕ}
    (hmix : X.IsLanguageMixing) (hsofic : X.IsSofic) :
    Dynamics.IsTopologicallyMixing
      ((oneSidedEdgeShift (fischerSrc (X : Set (ℕ → A)))
        (fischerTgt (X : Set (ℕ → A)))).restrictShift 1) := by
  have _ : Finite (fischerEdge (X : Set (ℕ → A))) := hsofic.finite_fischerEdge
  let _ : Fintype (fischerEdge (X : Set (ℕ → A))) := Fintype.ofFinite _
  rw [oneSidedEdgeShift_def, isTopologicallyMixing_oneSidedMarkovShift_iff
    (isZeroOne_edgeTransitionMatrix _ _) fischerEdge_row_essential]
  exact isPrimitiveNat_edgeTransitionMatrix_fischerCover hmix hsofic

end MainTheorems

end FischerCover

/-! ### 5. Non-vacuity and separation witnesses on `Bool` -/

section SeparationWitnesses

private lemma mem_prefixLanguage_goldenMean_iff {u : List Bool} :
    u ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool)) ↔
      ∀ (i : ℕ) (hi : i + 1 < u.length), ¬ (u[i] = true ∧ u[i + 1] = true) := by
  refine ⟨fun ⟨y, hy, hyu⟩ i hi ⟨hi0, hi1⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hget := (prefixWord_eq_iff.mp hyu).2
    rw [← hget i (by omega)] at hi0
    rw [← hget (i + 1) hi] at hi1
    exact mem_goldenMeanSubshift_iff.mp hy i ⟨hi0, hi1⟩
  · let y : ℕ → Bool := fun n ↦ if hn : n < u.length then u[n] else false
    refine ⟨y, mem_goldenMeanSubshift_iff.mpr fun n ⟨hn0, hn1⟩ ↦ ?_,
      prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ by simp [y, hi]⟩⟩
    by_cases h1 : n + 1 < u.length
    · have h0 : n < u.length := by omega
      simp only [y, h0, h1, ↓reduceDIte] at hn0 hn1
      exact hu n h1 ⟨hn0, hn1⟩
    · simp only [y, h1, ↓reduceDIte] at hn1
      exact Bool.false_ne_true hn1

private lemma mem_prefixLanguage_goldenMean_append_false_append {u v : List Bool} {m : ℕ}
    (hm : 1 ≤ m) (hu : u ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool)))
    (hv : v ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool))) :
    u ++ List.replicate m false ++ v ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool)) := by
  rcases hu with ⟨xu, hxu, hpu⟩
  rcases hv with ⟨xv, hxv, hpv⟩
  let z : ℕ → Bool := fun n ↦
    if n < u.length then xu n else if n < u.length + m then false else xv (n - (u.length + m))
  refine ⟨z, mem_goldenMeanSubshift_iff.mpr fun n ⟨hn0, hn1⟩ ↦ ?_, prefixWord_append3
    (by
      refine prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩
      have hi' : i < u.length := by simpa using hi
      have hget := (prefixWord_eq_iff.mp hpu).2 i (by simpa using hi')
      simpa [z, hi'] using hget)
    (by
      refine prefixWord_eq_iff.mpr ⟨by simp, fun i hi ↦ ?_⟩
      have hi' : i < m := by simpa using hi
      simp [z, shift_apply, show ¬ u.length + i < u.length by omega,
        show u.length + i < u.length + m by omega])
    (by
      refine prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩
      have hi' : i < v.length := by simpa using hi
      have hget := (prefixWord_eq_iff.mp hpv).2 i (by simpa using hi')
      simp [z, shift_apply, show ¬ u.length + m + i < u.length by omega,
        show ¬ u.length + m + i < u.length + m by omega, hget])⟩
  dsimp only [z] at hn0 hn1
  by_cases h0 : n + 1 < u.length
  · have h0' : n < u.length := by omega
    simp only [h0', h0, ↓reduceIte] at hn0 hn1
    exact mem_goldenMeanSubshift_iff.mp hxu n ⟨hn0, hn1⟩
  · by_cases h1 : n < u.length + m
    · by_cases hn : n < u.length
      · have hge : u.length ≤ n + 1 := by omega
        have hlt : n + 1 < u.length + m := by omega
        simp only [show ¬ n + 1 < u.length by omega, hlt, ↓reduceIte] at hn1
        exact Bool.false_ne_true hn1
      · simp only [hn, ↓reduceIte, h1] at hn0
        exact Bool.false_ne_true hn0
    · have hn' : ¬ n < u.length := by omega
      have hn1' : ¬ n + 1 < u.length := by omega
      have h1' : ¬ n + 1 < u.length + m := by omega
      simp only [hn', h1, hn1', h1', ↓reduceIte] at hn0 hn1
      rw [show n + 1 - (u.length + m) = n - (u.length + m) + 1 by omega] at hn1
      exact mem_goldenMeanSubshift_iff.mp hxv (n - (u.length + m)) ⟨hn0, hn1⟩

/-- Positive mixing witness: `goldenMeanSubshift` is language-mixing (and hence
language-transitive). -/
theorem goldenMeanSubshift_isLanguageMixing : goldenMeanSubshift.IsLanguageMixing :=
  ⟨⟨_, alternating_mem_goldenMeanSubshift⟩, fun _ hu _ hv ↦ ⟨1, fun m hm ↦
    ⟨List.replicate m false, List.length_replicate,
      mem_prefixLanguage_goldenMean_append_false_append hm hu hv⟩⟩⟩

/-- `goldenMeanSubshift` is language-transitive. -/
theorem goldenMeanSubshift_isLanguageTransitive : goldenMeanSubshift.IsLanguageTransitive :=
  goldenMeanSubshift_isLanguageMixing.isLanguageTransitive

/-- `[false]` is a synchronizing word for `goldenMeanSubshift`. -/
theorem isSynchronizingWord_singleton_false_goldenMean :
    IsSynchronizingWord (goldenMeanSubshift : Set (ℕ → Bool)) [false] := by
  refine ⟨mem_prefixLanguage_goldenMean_iff.mpr fun i hi ↦ by simp at hi, fun u v hu hv ↦ ?_⟩
  have hu' : u ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool)) :=
    mem_prefixLanguage_of_isPrefix (List.prefix_append u [false]) hu
  have hv' : v ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool)) :=
    mem_prefixLanguage_right_of_append (goldenMeanSubshift.mapsTo 1) hv
  simpa using mem_prefixLanguage_goldenMean_append_false_append (m := 1) le_rfl hu' hv'

/-- `[true]` is a synchronizing word for `goldenMeanSubshift`. -/
theorem isSynchronizingWord_singleton_true_goldenMean :
    IsSynchronizingWord (goldenMeanSubshift : Set (ℕ → Bool)) [true] := by
  refine ⟨mem_prefixLanguage_goldenMean_iff.mpr fun i hi ↦ by simp at hi, fun u v hu hv ↦ ?_⟩
  cases v with
  | nil => simpa using hu
  | cons b v' =>
    have hb : b = false := by
      cases b with
      | false => rfl
      | true =>
        exfalso
        exact mem_prefixLanguage_goldenMean_iff.mp hv 0 (by simp) ⟨rfl, rfl⟩
    subst hb
    have hv' : v' ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool)) :=
      mem_prefixLanguage_right_of_append (goldenMeanSubshift.mapsTo 1) (u := [true, false])
        (by simpa using hv)
    simpa [List.append_assoc] using
      mem_prefixLanguage_goldenMean_append_false_append (m := 1) le_rfl hu hv'

/-- Negative synchronizing-word witness: `[]` is not a synchronizing word for
`goldenMeanSubshift`. -/
theorem not_isSynchronizingWord_nil_goldenMean :
    ¬ IsSynchronizingWord (goldenMeanSubshift : Set (ℕ → Bool)) [] := by
  intro h
  have h1 : [true] ∈ prefixLanguage (goldenMeanSubshift : Set (ℕ → Bool)) :=
    isSynchronizingWord_singleton_true_goldenMean.mem_prefixLanguage
  exact mem_prefixLanguage_goldenMean_iff.mp (h.2 [true] [true] h1 h1) 0 (by simp) ⟨rfl, rfl⟩

/-- Non-triviality witness: the Fischer cover of `goldenMeanSubshift` has at least two distinct
vertices and at least two distinct edges, presents `goldenMeanSubshift`, and has a primitive
edge transition matrix. -/
theorem nontrivial_fischerCover_goldenMean :
    Nontrivial (fischerVertices (goldenMeanSubshift : Set (ℕ → Bool))) ∧
      Nontrivial (fischerEdge (goldenMeanSubshift : Set (ℕ → Bool))) ∧
      (let _ : Finite (fischerEdge (goldenMeanSubshift : Set (ℕ → Bool))) :=
        goldenMeanSubshift_isOfFiniteType.isSofic.finite_fischerEdge
       labeledEdgeShift (fischerSrc (goldenMeanSubshift : Set (ℕ → Bool)))
         (fischerTgt (goldenMeanSubshift : Set (ℕ → Bool)))
         (fischerLabel (goldenMeanSubshift : Set (ℕ → Bool))) = goldenMeanSubshift) ∧
      (let _ : Fintype (fischerEdge (goldenMeanSubshift : Set (ℕ → Bool))) :=
        have _ := goldenMeanSubshift_isOfFiniteType.isSofic.finite_fischerEdge
        Fintype.ofFinite _
       (edgeTransitionMatrix (fischerSrc (goldenMeanSubshift : Set (ℕ → Bool)))
         (fischerTgt (goldenMeanSubshift : Set (ℕ → Bool)))).IsPrimitiveNat) := by
  let Y : Set (ℕ → Bool) := (goldenMeanSubshift : Set (ℕ → Bool))
  let F₀ : fischerVertices Y :=
    ⟨followerSet Y [false], [false], isSynchronizingWord_singleton_false_goldenMean, rfl⟩
  let F₁ : fischerVertices Y :=
    ⟨followerSet Y [true], [true], isSynchronizingWord_singleton_true_goldenMean, rfl⟩
  have htrue0 : [true] ∈ F₀.1 := mem_followerSet_iff.mpr <|
    mem_prefixLanguage_goldenMean_iff.mpr fun i hi ↦ by
      rcases Nat.lt_one_iff.mp (by simpa using hi) with rfl; simp
  have hfalse0 : [false] ∈ F₀.1 := mem_followerSet_iff.mpr <|
    mem_prefixLanguage_goldenMean_iff.mpr fun i hi ↦ by
      rcases Nat.lt_one_iff.mp (by simpa using hi) with rfl; simp
  have hneV : F₀ ≠ F₁ := fun h ↦ mem_prefixLanguage_goldenMean_iff.mp
    (mem_followerSet_iff.mp (h ▸ htrue0)) 0 (by simp) ⟨rfl, rfl⟩
  let e₀ : fischerEdge Y := ⟨(F₀, false), hfalse0⟩
  let e₁ : fischerEdge Y := ⟨(F₀, true), htrue0⟩
  have hneE : e₀ ≠ e₁ := fun h ↦ Bool.false_ne_true (congrArg (fischerLabel Y) h)
  exact ⟨⟨⟨F₀, F₁, hneV⟩⟩, ⟨⟨e₀, e₁, hneE⟩⟩,
    labeledEdgeShift_fischerCover_eq goldenMeanSubshift_isLanguageTransitive
      goldenMeanSubshift_isOfFiniteType.isSofic,
    (fischerCover_isPrimitive_of_isLanguageMixing goldenMeanSubshift_isLanguageMixing
      goldenMeanSubshift_isOfFiniteType.isSofic).2⟩

/-- Separation witness (transitive non-mixing sofic shift): `oneSidedMarkovShift swapMarkovMatrix`
is sofic and language-transitive with an irreducible Fischer cover, yet not language-mixing. -/
theorem swapMarkovShift_isLanguageTransitive_and_not_isLanguageMixing :
    (oneSidedMarkovShift swapMarkovMatrix).IsSofic ∧
      (oneSidedMarkovShift swapMarkovMatrix).IsLanguageTransitive ∧
      ¬ (oneSidedMarkovShift swapMarkovMatrix).IsLanguageMixing ∧
      (let _ : Fintype (fischerEdge ((oneSidedMarkovShift swapMarkovMatrix : Subshift Bool ℕ) :
          Set (ℕ → Bool))) :=
        have _ := (oneSidedMarkovShift_isOfFiniteType swapMarkovMatrix).isSofic.finite_fischerEdge
        Fintype.ofFinite _
       (edgeTransitionMatrix
         (fischerSrc ((oneSidedMarkovShift swapMarkovMatrix : Subshift Bool ℕ) : Set (ℕ → Bool)))
         (fischerTgt ((oneSidedMarkovShift swapMarkovMatrix : Subshift Bool ℕ) :
           Set (ℕ → Bool)))).IsIrreducibleNat) := by
  have hne : ((oneSidedMarkovShift swapMarkovMatrix : Subshift Bool ℕ) : Set (ℕ → Bool)).Nonempty :=
    ⟨fun n ↦ decide (n % 2 = 0), mem_oneSidedMarkovShift_iff.mpr fun n ↦ by
      simp only [swapMarkovMatrix_apply]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]⟩
  have hsof : (oneSidedMarkovShift swapMarkovMatrix).IsSofic :=
    (oneSidedMarkovShift_isOfFiniteType swapMarkovMatrix).isSofic
  have htr : (oneSidedMarkovShift swapMarkovMatrix).IsLanguageTransitive :=
    (Subshift.isLanguageTransitive_iff_isTopologicallyTransitive hne).mpr
      swapMarkovShifts_transitive_and_not_mixing.1
  have hnmix : ¬ (oneSidedMarkovShift swapMarkovMatrix).IsLanguageMixing := fun h ↦
    swapMarkovShifts_transitive_and_not_mixing.2.1
      ((Subshift.isLanguageMixing_iff_isTopologicallyMixing hne).mp h)
  exact ⟨hsof, htr, hnmix, (fischerCover_isIrreducible htr hsof).2⟩

private lemma sunnySideUp_not_true_append_true (w : List Bool) :
    [true] ++ w ++ [true] ∉ prefixLanguage (sunnySideUpSubshift : Set (ℕ → Bool)) := by
  rintro ⟨y, hy, hpre⟩
  have hget := (prefixWord_eq_iff.mp hpre).2
  have hy0 : y 0 = true := by simpa using hget 0 (by simp)
  have hyk : y (1 + w.length) = true := by
    have h1 := hget (1 + w.length) (by simp; omega)
    have hlen : ([true] ++ w).length = w.length + 1 := by simp
    rw [List.getElem_append_right (by rw [hlen]; omega)] at h1
    simpa [show 1 + w.length - ([true] ++ w).length = 0 by omega] using h1.symm
  exact mem_sunnySideUpSubshift_iff.mp hy 0 (1 + w.length) (by omega) ⟨hy0, hyk⟩

/-- Non-transitivity and sharpness witness: `sunnySideUpSubshift` is strictly sofic yet not
language-transitive, and its Fischer cover strictly differs from `sunnySideUpSubshift` (every
synchronizing word contains `true`, so all Fischer cover edges carry label `false`). -/
theorem sunnySideUpSubshift_not_isLanguageTransitive_and_fischerCover_ne :
    sunnySideUpSubshift.IsSofic ∧
      ¬ sunnySideUpSubshift.IsOfFiniteType ∧
      ¬ sunnySideUpSubshift.IsLanguageTransitive ∧
      (let _ : Finite (fischerEdge (sunnySideUpSubshift : Set (ℕ → Bool))) :=
        sunnySideUpSubshift_isSofic.finite_fischerEdge
       labeledEdgeShift (fischerSrc (sunnySideUpSubshift : Set (ℕ → Bool)))
         (fischerTgt (sunnySideUpSubshift : Set (ℕ → Bool)))
         (fischerLabel (sunnySideUpSubshift : Set (ℕ → Bool))) ≠ sunnySideUpSubshift) := by
  have hnt : ¬ sunnySideUpSubshift.IsLanguageTransitive := by
    intro htr
    have h1 : [true] ∈ prefixLanguage (sunnySideUpSubshift : Set (ℕ → Bool)) :=
      prefixWord_mem_prefixLanguage (single_true_mem_sunnySideUpSubshift 0) 1
    obtain ⟨w, hw⟩ := htr.2 [true] h1 [true] h1
    exact sunnySideUp_not_true_append_true w hw
  refine ⟨sunnySideUpSubshift_isSofic, not_sunnySideUpSubshift_isOfFiniteType, hnt, fun heq ↦ ?_⟩
  let _ : Finite (fischerEdge (sunnySideUpSubshift : Set (ℕ → Bool))) :=
    sunnySideUpSubshift_isSofic.finite_fischerEdge
  have hmem : (fun n : ℕ ↦ decide (n = 0)) ∈
      labeledEdgeShift (fischerSrc (sunnySideUpSubshift : Set (ℕ → Bool)))
        (fischerTgt (sunnySideUpSubshift : Set (ℕ → Bool)))
        (fischerLabel (sunnySideUpSubshift : Set (ℕ → Bool))) := by
    rw [heq]; exact single_true_mem_sunnySideUpSubshift 0
  obtain ⟨ξ, _, hlbl⟩ := mem_labeledEdgeShift_iff.mp hmem
  have htrue : (ξ 0).1.2 = true := by
    simpa [oneBlockCode_apply, fischerLabel_apply] using congrFun hlbl 0
  rcases (ξ 0).1.1.2 with ⟨w, hw, hFw⟩
  have hmem_F : [true] ∈ followerSet (sunnySideUpSubshift : Set (ℕ → Bool)) w :=
    hFw ▸ htrue ▸ (ξ 0).2
  have hw_all_false : ∀ i : ℕ, (hi : i < w.length) → w[i] = false := by
    intro i hi
    cases hwi : w[i]
    · rfl
    · exfalso
      rcases mem_followerSet_iff.mp hmem_F with ⟨y, hy, hypre⟩
      have hget := (prefixWord_eq_iff.mp hypre).2
      have hyi : y i = true := by
        rw [hget i (by simp; omega), List.getElem_append_left hi, hwi]
      have hyw : y w.length = true := by
        rw [hget w.length (by simp), List.getElem_append_right le_rfl]; simp
      exact mem_sunnySideUpSubshift_iff.mp hy i w.length (Nat.ne_of_lt hi) ⟨hyi, hyw⟩
  have h1w : [true] ++ w ∈ prefixLanguage (sunnySideUpSubshift : Set (ℕ → Bool)) := by
    refine ⟨fun n ↦ decide (n = 0), single_true_mem_sunnySideUpSubshift 0,
      prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩⟩
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < w.length := by simpa using hi
      simpa using (hw_all_false j hj).symm
  exact sunnySideUp_not_true_append_true w (hw.2 [true] [true] h1w (mem_followerSet_iff.mp hmem_F))

/-- Negative witness: the two-constant SFT `oneSidedMarkovShift (1 : Matrix Bool Bool ℕ)` is
nonempty and sofic, yet not language-transitive (and not language-mixing). -/
theorem not_isLanguageTransitive_one_bool_markovShift :
    ((oneSidedMarkovShift (1 : Matrix Bool Bool ℕ) : Subshift Bool ℕ) : Set (ℕ → Bool)).Nonempty ∧
      (oneSidedMarkovShift (1 : Matrix Bool Bool ℕ)).IsSofic ∧
      ¬ (oneSidedMarkovShift (1 : Matrix Bool Bool ℕ)).IsLanguageTransitive ∧
      ¬ (oneSidedMarkovShift (1 : Matrix Bool Bool ℕ)).IsLanguageMixing := by
  have hne : ((oneSidedMarkovShift (1 : Matrix Bool Bool ℕ) : Subshift Bool ℕ) :
      Set (ℕ → Bool)).Nonempty :=
    ⟨fun _ ↦ false, mem_oneSidedMarkovShift_iff.mpr fun _ ↦ Matrix.one_apply_eq false⟩
  have hnt : ¬ (oneSidedMarkovShift (1 : Matrix Bool Bool ℕ)).IsLanguageTransitive := fun h ↦
    one_bool_markovShifts_not_transitive.1
      ((Subshift.isLanguageTransitive_iff_isTopologicallyTransitive hne).mp h)
  exact ⟨hne, (oneSidedMarkovShift_isOfFiniteType 1).isSofic, hnt,
    fun h ↦ hnt h.isLanguageTransitive⟩

/-- Negative non-sofic witness: `increasingGapSubshift` is nonempty and not sofic. -/
theorem increasingGapSubshift_nonempty_and_not_isSofic :
    (increasingGapSubshift : Set (ℕ → Bool)).Nonempty ∧ ¬ increasingGapSubshift.IsSofic :=
  ⟨⟨_, const_false_mem_increasingGapSubshift⟩, not_increasingGapSubshift_isSofic⟩

/-- Positive and negative `[Nontrivial]` witnesses for `IsRightResolving`. -/
theorem exists_isRightResolving_and_exists_not_isRightResolving :
    (∃ (E V A : Type) (_ : Nontrivial E) (_ : Nontrivial A) (src : E → V) (ell : E → A),
      IsRightResolving src ell) ∧
    (∃ (E V A : Type) (_ : Nontrivial E) (_ : Nontrivial A) (src : E → V) (ell : E → A),
      ¬ IsRightResolving src ell) :=
  ⟨⟨Bool, Unit, Bool, inferInstance, inferInstance, fun _ ↦ (), id, fun _ _ _ h ↦ h⟩,
   ⟨Bool, Unit, Bool, inferInstance, inferInstance, fun _ ↦ (), fun _ ↦ false,
     fun h ↦ Bool.false_ne_true (h false true rfl rfl)⟩⟩

end SeparationWitnesses

end SymbolicDynamics.FullShift
