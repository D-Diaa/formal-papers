module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

/-!
# Discrete Morse Supernode DAG, Morse Filtration, and Simplicial Collapsibility

Combinatorial order-theoretic and collapsing foundations for Forman's discrete Morse theory on
`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`: the supernode poset/DAG
(`MorseSupernode`, `SupernodeLtOne`, `SupernodeLt`), directed-path bridge to the modified Hasse
diagram, irreflexivity and finite well-foundedness, order ideals and induced subcomplexes
(`IsSupernodeLowerSet`, `supernodeSubcomplex`), non-straddling of `unpairEmpty M`, step-by-step
Morse filtrations on finite simplicial complexes, Forman's collapsibility characterization via
acyclic matchings with a unique critical simplex, and the equivalence between the critical
supernode order and generalised `M`-paths.

## Main declarations

- `PreAbstractSimplicialComplex.MorseSupernode`,
  `PreAbstractSimplicialComplex.MorseSupernode.maxFace`,
  `PreAbstractSimplicialComplex.MorseSupernode.faces`,
  `PreAbstractSimplicialComplex.supernodeSet`,
  `PreAbstractSimplicialComplex.SupernodeLtOne`,
  `PreAbstractSimplicialComplex.SupernodeLt`.
- `PreAbstractSimplicialComplex.IsAcyclicMatching.transGen_modifiedHasseStep_of_supernodeLt`,
  `PreAbstractSimplicialComplex.IsAcyclicMatching.irrefl_supernodeLt`,
  `PreAbstractSimplicialComplex.IsAcyclicMatching.wellFounded_supernodeLt`.
- `PreAbstractSimplicialComplex.IsSupernodeLowerSet`,
  `PreAbstractSimplicialComplex.supernodeSubcomplex`,
  `PreAbstractSimplicialComplex.supernodeSubcomplex_le`,
  `PreAbstractSimplicialComplex.IsMorseMatching.mem_supernodeSubcomplex_iff_of_mem_unpairEmpty`,
  `PreAbstractSimplicialComplex.IsMorseMatching.isCritical_restrictMatching_supernodeSubcomplex_iff`
  .
- `PreAbstractSimplicialComplex.IsAcyclicMatching.exists_morseFiltration`.
- `PreAbstractSimplicialComplex.IsAcyclicMatching.collapsesTo_supernodeSubcomplex`,
  `PreAbstractSimplicialComplex.IsAcyclicMatching.collapsible_of_unique_isCritical`,
  `PreAbstractSimplicialComplex.Collapsible.exists_isAcyclicMatching_unique_isCritical`,
  `PreAbstractSimplicialComplex.collapsible_iff_exists_isAcyclicMatching_unique_isCritical`,
  `AbstractSimplicialComplex.IsAcyclicMatching.collapsible_of_unique_isCritical`,
  `AbstractSimplicialComplex.collapsible_iff_exists_isAcyclicMatching_unique_isCritical`.
- `PreAbstractSimplicialComplex.IsAcyclicMatching.supernodeLt_critical_iff_exists_isGenMorsePath`,
  `AbstractSimplicialComplex.IsAcyclicMatching.supernodeLt_critical_iff_exists_isGenMorsePath`.
-/

public section

namespace PreAbstractSimplicialComplex

/-! ### 1. Supernodes and the supernode DAG -/

section Supernodes

variable {ι : Type*}

/-- A supernode of a discrete Morse matching: either a critical simplex `α` or a matched pair
`(σ, τ)` of nonempty simplices. -/
inductive MorseSupernode (ι : Type*)
  | critical (α : Finset ι)
  | matched (σ τ : Finset ι)
deriving DecidableEq

/-- The inclusion-maximal simplex represented by a supernode (`α` for `.critical α`, and `τ` for
`.matched σ τ`). -/
@[expose] def MorseSupernode.maxFace : MorseSupernode ι → Finset ι
  | .critical α => α
  | .matched _ τ => τ

/-- Evaluation of `MorseSupernode.maxFace` on a critical supernode. -/
@[simp, grind =] theorem MorseSupernode.maxFace_critical (α : Finset ι) :
    (MorseSupernode.critical α).maxFace = α := rfl

/-- Evaluation of `MorseSupernode.maxFace` on a matched supernode. -/
@[simp, grind =] theorem MorseSupernode.maxFace_matched (σ τ : Finset ι) :
    (MorseSupernode.matched σ τ).maxFace = τ := rfl

/-- The set of faces belonging to a supernode (`{α}` for `.critical α`, and `{σ, τ}` for
`.matched σ τ`). -/
@[expose] def MorseSupernode.faces : MorseSupernode ι → Set (Finset ι)
  | .critical α => {α}
  | .matched σ τ => {σ, τ}

/-- Membership in `(MorseSupernode.critical α).faces`. -/
@[simp, grind =] theorem MorseSupernode.mem_faces_critical {α x : Finset ι} :
    x ∈ (MorseSupernode.critical α).faces ↔ x = α := Iff.rfl

/-- Membership in `(MorseSupernode.matched σ τ).faces`. -/
@[simp, grind =] theorem MorseSupernode.mem_faces_matched {σ τ x : Finset ι} :
    x ∈ (MorseSupernode.matched σ τ).faces ↔ x = σ ∨ x = τ := Iff.rfl

/-- Every supernode contains its `maxFace` in its face set. -/
@[simp] theorem MorseSupernode.maxFace_mem_faces (U : MorseSupernode ι) :
    U.maxFace ∈ U.faces := by
  cases U with
  | critical α => exact Set.mem_singleton α
  | matched σ τ => exact Or.inr rfl

/-- The set of supernodes of `(K, M)`, consisting of `.critical α` for each `M`-critical simplex
`α` of `K` and `.matched σ τ` for each nonempty matched pair `(σ, τ) ∈ unpairEmpty M`. -/
def supernodeSet (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : Set (MorseSupernode ι) :=
  {U : MorseSupernode ι | match U with
    | .critical α => K.IsCritical M α
    | .matched σ τ => (σ, τ) ∈ PreAbstractSimplicialComplex.unpairEmpty M}

/-- Definitional equation for `PreAbstractSimplicialComplex.supernodeSet`. -/
theorem supernodeSet_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) :
    K.supernodeSet M = {U : MorseSupernode ι | match U with
      | .critical α => K.IsCritical M α
      | .matched σ τ => (σ, τ) ∈ PreAbstractSimplicialComplex.unpairEmpty M} := by rfl

/-- Membership of `.critical α` in `K.supernodeSet M`. -/
@[simp, grind =] theorem mem_supernodeSet_critical_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {α : Finset ι} :
    MorseSupernode.critical α ∈ K.supernodeSet M ↔ K.IsCritical M α := Iff.rfl

/-- Membership of `.matched σ τ` in `K.supernodeSet M`. -/
@[simp, grind =] theorem mem_supernodeSet_matched_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {σ τ : Finset ι} :
    MorseSupernode.matched σ τ ∈ K.supernodeSet M ↔
      (σ, τ) ∈ PreAbstractSimplicialComplex.unpairEmpty M := Iff.rfl

/-- Every face of a supernode in `K.supernodeSet M` belongs to `K`. -/
theorem IsMorseMatching.mem_of_mem_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {U : MorseSupernode ι} (hU : U ∈ K.supernodeSet M) {x : Finset ι} (hx : x ∈ U.faces) :
    x ∈ K := by
  cases U with
  | critical α =>
      rw [MorseSupernode.mem_faces_critical] at hx
      subst hx
      exact (isCritical_iff.mp hU).1
  | matched σ τ =>
      rcases MorseSupernode.mem_faces_matched.mp hx with rfl | rfl
      · exact (hM.both_mem_of_mem_unpairEmpty hU).1
      · exact (hM.both_mem_of_mem_unpairEmpty hU).2

/-- The maximal face of a supernode in `K.supernodeSet M` belongs to `K`. -/
theorem IsMorseMatching.maxFace_mem_of_mem_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {U : MorseSupernode ι} (hU : U ∈ K.supernodeSet M) : U.maxFace ∈ K :=
  hM.mem_of_mem_supernodeSet hU U.maxFace_mem_faces

/-- Every face of a supernode in `K.supernodeSet M` is a subset of its `maxFace`. -/
theorem IsMorseMatching.subset_maxFace_of_mem_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {U : MorseSupernode ι} (hU : U ∈ K.supernodeSet M) {x : Finset ι} (hx : x ∈ U.faces) :
    x ⊆ U.maxFace := by
  cases U with
  | critical α =>
      rw [MorseSupernode.mem_faces_critical] at hx
      subst hx; exact Finset.Subset.rfl
  | matched σ τ =>
      rcases MorseSupernode.mem_faces_matched.mp hx with rfl | rfl
      · exact hM.fst_subset_snd (mem_unpairEmpty_iff.mp hU).1
      · exact Finset.Subset.rfl

/-- Distinct supernodes in `K.supernodeSet M` have disjoint face sets. -/
theorem IsMorseMatching.eq_of_mem_supernodeSet_of_mem_faces {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {U V : MorseSupernode ι} (hU : U ∈ K.supernodeSet M) (hV : V ∈ K.supernodeSet M)
    {x : Finset ι} (hxU : x ∈ U.faces) (hxV : x ∈ V.faces) : U = V := by
  cases U with
  | critical α =>
      rw [MorseSupernode.mem_faces_critical] at hxU; subst hxU
      cases V with
      | critical β =>
          rw [MorseSupernode.mem_faces_critical] at hxV; subst hxV; rfl
      | matched σ τ =>
          exfalso
          have hcrit := hM.isCritical_iff_forall_mem.mp hU
          obtain ⟨hσK, hτK⟩ := hM.both_mem_of_mem_unpairEmpty hV
          have hV1 := (mem_unpairEmpty_iff.mp hV).1
          rcases MorseSupernode.mem_faces_matched.mp hxV with rfl | rfl
          · exact (hcrit.2 τ hτK).1 hV1
          · exact (hcrit.2 σ hσK).2 hV1
  | matched σ₁ τ₁ =>
      cases V with
      | critical β =>
          rw [MorseSupernode.mem_faces_critical] at hxV; subst hxV
          exfalso
          have hcrit := hM.isCritical_iff_forall_mem.mp hV
          obtain ⟨hσK, hτK⟩ := hM.both_mem_of_mem_unpairEmpty hU
          have hU1 := (mem_unpairEmpty_iff.mp hU).1
          rcases MorseSupernode.mem_faces_matched.mp hxU with rfl | rfl
          · exact (hcrit.2 τ₁ hτK).1 hU1
          · exact (hcrit.2 σ₁ hσK).2 hU1
      | matched σ₂ τ₂ =>
          have hU1 := (mem_unpairEmpty_iff.mp hU).1
          have hV1 := (mem_unpairEmpty_iff.mp hV).1
          have hp : (σ₁, τ₁) = (σ₂, τ₂) := by
            rcases MorseSupernode.mem_faces_matched.mp hxU with hxU_eq | hxU_eq <;>
              rcases MorseSupernode.mem_faces_matched.mp hxV with hxV_eq | hxV_eq
            · exact hM.pair_eq_of_fst_eq hU1 hV1 (hxU_eq.symm.trans hxV_eq)
            · exact (isMorseMatching_iff.mp hM).2 (σ₁, τ₁) hU1 (σ₂, τ₂) hV1
                (Or.inr (Or.inl (hxU_eq.symm.trans hxV_eq)))
            · exact (isMorseMatching_iff.mp hM).2 (σ₁, τ₁) hU1 (σ₂, τ₂) hV1
                (Or.inr (Or.inr (Or.inl (hxU_eq.symm.trans hxV_eq))))
            · exact hM.pair_eq_of_snd_eq hU1 hV1 (hxU_eq.symm.trans hxV_eq)
          cases hp; rfl

/-- `MorseSupernode.maxFace` is injective on `K.supernodeSet M`. -/
theorem IsMorseMatching.injOn_maxFace_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) :
    Set.InjOn MorseSupernode.maxFace (K.supernodeSet M) := fun U hU V hV heq ↦
  hM.eq_of_mem_supernodeSet_of_mem_faces hU hV U.maxFace_mem_faces (heq ▸ V.maxFace_mem_faces)

/-- On a simplicial precomplex with finitely many faces, `K.supernodeSet M` is finite. -/
theorem IsMorseMatching.finite_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hK : K.faces.Finite) (hM : K.IsMorseMatching M) :
    (K.supernodeSet M).Finite :=
  (hK.subset (by
    rintro _ ⟨U, hU, rfl⟩
    exact hM.maxFace_mem_of_mem_supernodeSet hU)).of_finite_image hM.injOn_maxFace_supernodeSet

/-- Every face `x ∈ K` belongs to a unique supernode in `K.supernodeSet M`. -/
theorem IsMorseMatching.exists_mem_supernodeSet_of_mem {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {x : Finset ι} (hx : x ∈ K) :
    ∃ U ∈ K.supernodeSet M, x ∈ U.faces := by
  by_cases hcrit : K.IsCritical M x
  · exact ⟨.critical x, hcrit, rfl⟩
  · rw [hM.isCritical_iff_forall_mem] at hcrit
    push Not at hcrit
    obtain ⟨y, hyK, hxy⟩ := hcrit hx
    have hx_ne : x ≠ ∅ := (K.isRelLowerSet_faces hx).1.ne_empty
    have hy_ne : y ≠ ∅ := (K.isRelLowerSet_faces hyK).1.ne_empty
    by_cases h1 : (x, y) ∈ M
    · exact ⟨.matched x y, mem_unpairEmpty_iff.mpr ⟨h1, hx_ne⟩, Or.inl rfl⟩
    · exact ⟨.matched y x, mem_unpairEmpty_iff.mpr ⟨hxy h1, hy_ne⟩, Or.inr rfl⟩

/-- Single directed edge `U <₁ V` in the supernode DAG of `(K, M)`: `U` and `V` are distinct
supernodes in `K.supernodeSet M` with some face `x ∈ U.faces` strictly contained in some face
`y ∈ V.faces`. -/
def SupernodeLtOne (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (U V : MorseSupernode ι) : Prop :=
  U ∈ K.supernodeSet M ∧ V ∈ K.supernodeSet M ∧ U ≠ V ∧
    ∃ x ∈ U.faces, ∃ y ∈ V.faces, x ⊂ y

/-- Definitional equation for `PreAbstractSimplicialComplex.SupernodeLtOne`. -/
theorem supernodeLtOne_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (U V : MorseSupernode ι) :
    K.SupernodeLtOne M U V ↔
      U ∈ K.supernodeSet M ∧ V ∈ K.supernodeSet M ∧ U ≠ V ∧
        ∃ x ∈ U.faces, ∃ y ∈ V.faces, x ⊂ y := by rfl

/-- Characterization of `K.SupernodeLtOne M U V`. -/
theorem supernodeLtOne_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {U V : MorseSupernode ι} :
    K.SupernodeLtOne M U V ↔
      U ∈ K.supernodeSet M ∧ V ∈ K.supernodeSet M ∧ U ≠ V ∧
        ∃ x ∈ U.faces, ∃ y ∈ V.faces, x ⊂ y := by rfl

/-- Strict partial-order relation `U < V` on supernodes generated by `SupernodeLtOne K M`. -/
def SupernodeLt (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (U V : MorseSupernode ι) : Prop :=
  Relation.TransGen (K.SupernodeLtOne M) U V

/-- Definitional equation for `PreAbstractSimplicialComplex.SupernodeLt`. -/
theorem supernodeLt_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (U V : MorseSupernode ι) :
    K.SupernodeLt M U V ↔ Relation.TransGen (K.SupernodeLtOne M) U V := by rfl

/-- If `K.SupernodeLt M U V`, then `U ∈ K.supernodeSet M`. -/
theorem SupernodeLt.left_mem_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {U V : MorseSupernode ι}
    (h : K.SupernodeLt M U V) : U ∈ K.supernodeSet M := by
  induction h with
  | single h1 => exact h1.1
  | tail _ _ ih => exact ih

/-- If `K.SupernodeLt M U V`, then `V ∈ K.supernodeSet M`. -/
theorem SupernodeLt.right_mem_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {U V : MorseSupernode ι}
    (h : K.SupernodeLt M U V) : V ∈ K.supernodeSet M := by
  induction h with
  | single h1 => exact h1.2.1
  | tail _ h1 _ => exact h1.2.1

end Supernodes

/-! ### 2. Directed-path bridge, irreflexivity, and well-foundedness -/

section SupernodeAcyclicity

variable {ι : Type*}

private lemma exists_transGen_modifiedHasseStep_down {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) {x : Finset ι} (hx : x ∈ K) :
    ∀ (n : ℕ) (s : Finset ι), s ∈ K → x ⊂ s → (x, s) ∉ M → s.card = x.card + (n + 1) →
      ∃ u ∈ K, Relation.TransGen (K.ModifiedHasseStep M) s u ∧
        (u = x ∨ (x, u) ∈ PreAbstractSimplicialComplex.unpairEmpty M)
  | 0, s, hsK, hxs, hxnsM, hcard => by
      have hstep : K.ModifiedHasseStep M s x :=
        modifiedHasseStep_iff.mpr (Or.inr ⟨hsK, Or.inr hx, hxs, by omega, hxnsM⟩)
      exact ⟨x, hx, Relation.TransGen.single hstep, Or.inl rfl⟩
  | n + 1, s, hsK, hxs, _, hcard => by
      classical
      have hx_ne : x ≠ ∅ := (K.isRelLowerSet_faces hx).1.ne_empty
      have hsdiff : 2 ≤ (s \ x).card := by
        rw [Finset.card_sdiff_of_subset hxs.subset]; omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (s \ x).card)
      rw [Finset.mem_sdiff] at ha hb
      let w₁ : Finset ι := s.erase a
      let w₂ : Finset ι := s.erase b
      have hw_prop : ∀ c ∈ s, c ∉ x →
          x ⊂ s.erase c ∧ s.erase c ⊂ s ∧ s.card = (s.erase c).card + 1 ∧ s.erase c ∈ K := by
        intro c hc hcx
        have hsub : x ⊆ s.erase c := Finset.subset_erase.mpr ⟨hxs.subset, hcx⟩
        have hcard_c : (s.erase c).card + 1 = s.card := Finset.card_erase_add_one hc
        have hss : x ⊂ s.erase c :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by rw [← heq] at hcard_c; omega⟩
        have hmem_c : s.erase c ∈ K :=
          (K.isRelLowerSet_faces hsK).2 (Finset.erase_subset c s)
            ((K.isRelLowerSet_faces hx).1.mono hsub)
        exact ⟨hss, Finset.erase_ssubset hc, hcard_c.symm, hmem_c⟩
      obtain ⟨hss₁, hws₁, hcd₁, hm₁⟩ := hw_prop a ha.1 ha.2
      obtain ⟨hss₂, hws₂, hcd₂, hm₂⟩ := hw_prop b hb.1 hb.2
      have hw_ne : w₁ ≠ w₂ := by
        intro heq
        have hb1 : b ∈ w₁ := Finset.mem_erase.mpr ⟨hab.symm, hb.1⟩
        rw [heq] at hb1
        exact Finset.notMem_erase b s hb1
      have hex : ∃ w ∈ K, x ⊂ w ∧ w ⊂ s ∧ s.card = w.card + 1 ∧ (w, s) ∉ M := by
        by_cases h1 : (w₁, s) ∈ M
        · exact ⟨w₂, hm₂, hss₂, hws₂, hcd₂, fun h2 ↦
            hw_ne (congrArg Prod.fst (hM.pair_eq_of_snd_eq h1 h2 rfl))⟩
        · exact ⟨w₁, hm₁, hss₁, hws₁, hcd₁, h1⟩
      obtain ⟨w, hwK, hxw, hws, hcd_w, hwsM⟩ := hex
      have hstep : K.ModifiedHasseStep M s w :=
        modifiedHasseStep_iff.mpr (Or.inr ⟨hsK, Or.inr hwK, hws, hcd_w, hwsM⟩)
      rcases eq_or_ne w.card (x.card + 1) with hw1 | hw2
      · by_cases hxwM : (x, w) ∈ M
        · exact ⟨w, hwK, Relation.TransGen.single hstep,
            Or.inr (mem_unpairEmpty_iff.mpr ⟨hxwM, hx_ne⟩)⟩
        · have hstep2 : K.ModifiedHasseStep M w x :=
            modifiedHasseStep_iff.mpr (Or.inr ⟨hwK, Or.inr hx, hxw, hw1, hxwM⟩)
          exact ⟨x, hx, (Relation.TransGen.single hstep).tail hstep2, Or.inl rfl⟩
      · have hxwM : (x, w) ∉ M := by
          intro hm; have hc := hM.card_snd_eq hm; dsimp only at hc; omega
        obtain ⟨u, huK, hwu, hres⟩ :=
          exists_transGen_modifiedHasseStep_down hM hx n w hwK hxw hxwM (by omega)
        exact ⟨u, huK, (Relation.TransGen.single hstep).trans hwu, hres⟩

/-- A single edge `K.SupernodeLtOne M U V` induces a directed path in `K.ModifiedHasseStep M`
from `V.maxFace` to `U.maxFace`. -/
theorem IsMorseMatching.transGen_modifiedHasseStep_of_supernodeLtOne
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {U V : MorseSupernode ι} (hUV : K.SupernodeLtOne M U V) :
    Relation.TransGen (K.ModifiedHasseStep M) V.maxFace U.maxFace := by
  obtain ⟨hU, hV, hne, x, hxU, y, hyV, hxy⟩ := hUV
  have hxK : x ∈ K := hM.mem_of_mem_supernodeSet hU hxU
  have hVmaxK : V.maxFace ∈ K := hM.maxFace_mem_of_mem_supernodeSet hV
  have hx_lt_V : x ⊂ V.maxFace := hxy.trans_le (hM.subset_maxFace_of_mem_supernodeSet hV hyV)
  have hxVmaxM : (x, V.maxFace) ∉ M := by
    intro hm
    have hx_ne : x ≠ ∅ := (K.isRelLowerSet_faces hxK).1.ne_empty
    have hV_match : V = .matched x V.maxFace :=
      hM.eq_of_mem_supernodeSet_of_mem_faces hV
        (mem_unpairEmpty_iff.mpr ⟨hm, hx_ne⟩) V.maxFace_mem_faces (Or.inr rfl)
    have hxV : x ∈ V.faces := by rw [hV_match]; exact Or.inl rfl
    exact hne (hM.eq_of_mem_supernodeSet_of_mem_faces hU hV hxU hxV)
  have hlt_card : x.card < V.maxFace.card := Finset.card_lt_card hx_lt_V
  obtain ⟨n, hn⟩ : ∃ n, V.maxFace.card = x.card + (n + 1) :=
    ⟨V.maxFace.card - x.card - 1, by omega⟩
  obtain ⟨u, _, hVu, hres⟩ :=
    exists_transGen_modifiedHasseStep_down hM hxK n V.maxFace hVmaxK hx_lt_V hxVmaxM hn
  rcases hres with rfl | hxu
  · by_cases hxu_eq : u = U.maxFace
    · rwa [← hxu_eq]
    · have hU_match : ∃ σ τ, U = .matched σ τ ∧ u = σ ∧ U.maxFace = τ := by
        cases U with
        | critical α =>
            rw [MorseSupernode.mem_faces_critical] at hxU
            exact absurd hxU hxu_eq
        | matched σ τ =>
            rcases MorseSupernode.mem_faces_matched.mp hxU with rfl | rfl
            · exact ⟨u, τ, rfl, rfl, rfl⟩
            · exact absurd rfl hxu_eq
      obtain ⟨σ, τ, hUeq, rfl, hmax_eq⟩ := hU_match
      rw [hUeq] at hU
      have hU_mem : (u, τ) ∈ M := (mem_unpairEmpty_iff.mp hU).1
      rw [← hmax_eq] at hU_mem
      have hstep : K.ModifiedHasseStep M u U.maxFace := modifiedHasseStep_iff.mpr (Or.inl hU_mem)
      exact hVu.tail hstep
  · have hUeq : U = .matched x u :=
      hM.eq_of_mem_supernodeSet_of_mem_faces hU hxu hxU (Or.inl rfl)
    have hmax : U.maxFace = u := by rw [hUeq]; rfl
    rwa [hmax]

/-- Any strict chain `K.SupernodeLt M U V` induces a directed path in `K.ModifiedHasseStep M`
from `V.maxFace` to `U.maxFace`. -/
theorem IsMorseMatching.transGen_modifiedHasseStep_of_supernodeLt
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {U V : MorseSupernode ι} (hUV : K.SupernodeLt M U V) :
    Relation.TransGen (K.ModifiedHasseStep M) V.maxFace U.maxFace := by
  induction hUV with
  | single h1 => exact hM.transGen_modifiedHasseStep_of_supernodeLtOne h1
  | tail _ h1 ih => exact (hM.transGen_modifiedHasseStep_of_supernodeLtOne h1).trans ih

/-- For an acyclic matching `M`, any `K.SupernodeLt M U V` induces a directed path in
`K.ModifiedHasseStep M` from `V.maxFace` to `U.maxFace`. -/
theorem IsAcyclicMatching.transGen_modifiedHasseStep_of_supernodeLt
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsAcyclicMatching M) {U V : MorseSupernode ι} (hUV : K.SupernodeLt M U V) :
    Relation.TransGen (K.ModifiedHasseStep M) V.maxFace U.maxFace :=
  hM.isMorseMatching.transGen_modifiedHasseStep_of_supernodeLt hUV

/-- For an acyclic matching `M` on `K`, the supernode relation `K.SupernodeLt M` is irreflexive
(the supernode graph is a DAG). -/
theorem IsAcyclicMatching.irrefl_supernodeLt {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsAcyclicMatching M) :
    Std.Irrefl (K.SupernodeLt M) := by
  refine ⟨fun U hUU ↦ ?_⟩
  have hirr := hM.isMorseMatching.isAcyclicMatching_iff_irrefl_modifiedHasseStep.mp hM
  exact hirr.irrefl U.maxFace (hM.transGen_modifiedHasseStep_of_supernodeLt hUU)

/-- On a simplicial precomplex with finitely many faces, `K.SupernodeLt M` is well-founded
whenever `M` is acyclic. -/
theorem IsAcyclicMatching.wellFounded_supernodeLt {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hK : K.faces.Finite) (hM : K.IsAcyclicMatching M) :
    WellFounded (K.SupernodeLt M) := by
  have hirr := hM.irrefl_supernodeLt
  have hSfin := hM.isMorseMatching.finite_supernodeSet hK
  have hfin : ∀ V, {U : MorseSupernode ι | K.SupernodeLt M U V}.Finite := fun V ↦
    hSfin.subset fun _ hU ↦ hU.left_mem_supernodeSet
  refine Subrelation.wf (r := InvImage (· < ·)
    (fun V ↦ Set.ncard {U : MorseSupernode ι | K.SupernodeLt M U V})) ?_
    (InvImage.wf _ wellFounded_lt)
  intro U V hUV
  refine Set.ncard_lt_ncard
    (Set.ssubset_iff_subset_ne.mpr ⟨fun W hWU ↦ hWU.trans hUV, ?_⟩) (hfin V)
  intro heq
  have hmem : U ∈ {W : MorseSupernode ι | K.SupernodeLt M W V} := hUV
  rw [← heq] at hmem
  exact hirr.irrefl U hmem

end SupernodeAcyclicity

/-! ### 3. Supernode lower sets and induced subcomplexes -/

section SupernodeLowerSets

variable {ι : Type*}

/-- An order ideal (downward-closed subset) in the supernode poset `(K.supernodeSet M,
K.SupernodeLt M)`. -/
def IsSupernodeLowerSet (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (I : Set (MorseSupernode ι)) : Prop :=
  I ⊆ K.supernodeSet M ∧ ∀ ⦃U V : MorseSupernode ι⦄, V ∈ I → K.SupernodeLt M U V → U ∈ I

/-- Definitional equation for `PreAbstractSimplicialComplex.IsSupernodeLowerSet`. -/
theorem isSupernodeLowerSet_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (I : Set (MorseSupernode ι)) :
    K.IsSupernodeLowerSet M I ↔
      I ⊆ K.supernodeSet M ∧ ∀ ⦃U V : MorseSupernode ι⦄, V ∈ I → K.SupernodeLt M U V → U ∈ I := by
  rfl

/-- Characterization of `K.IsSupernodeLowerSet M I`. -/
theorem isSupernodeLowerSet_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {I : Set (MorseSupernode ι)} :
    K.IsSupernodeLowerSet M I ↔
      I ⊆ K.supernodeSet M ∧ ∀ ⦃U V : MorseSupernode ι⦄, V ∈ I → K.SupernodeLt M U V → U ∈ I := by
  rfl

/-- Characterization of `K.IsSupernodeLowerSet M I` via single-step edges `SupernodeLtOne`. -/
theorem isSupernodeLowerSet_iff_supernodeLtOne {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {I : Set (MorseSupernode ι)} :
    K.IsSupernodeLowerSet M I ↔
      I ⊆ K.supernodeSet M ∧
        ∀ ⦃U V : MorseSupernode ι⦄, V ∈ I → K.SupernodeLtOne M U V → U ∈ I := by
  refine and_congr_right fun _ ↦ ⟨fun h U V hV h1 ↦ h hV (.single h1), fun h U V hV hlt ↦ ?_⟩
  induction hlt with
  | single h1 => exact h hV h1
  | @tail B C _ h1 ih => exact ih (h hV h1)

/-- The empty set of supernodes is a supernode lower set. -/
@[simp] theorem isSupernodeLowerSet_empty (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : K.IsSupernodeLowerSet M ∅ :=
  ⟨Set.empty_subset _, fun _ _ h ↦ h.elim⟩

/-- The full supernode set `K.supernodeSet M` is a supernode lower set. -/
@[simp] theorem isSupernodeLowerSet_supernodeSet (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : K.IsSupernodeLowerSet M (K.supernodeSet M) :=
  ⟨Set.Subset.rfl, fun _ _ _ hlt ↦ hlt.left_mem_supernodeSet⟩

/-- The subcomplex of `K` generated by a set `I` of supernodes. When `M` is a discrete Morse
matching on `K` and `I` is a supernode lower set, its faces are precisely the faces of supernodes
in `I`. -/
def supernodeSubcomplex (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (I : Set (MorseSupernode ι)) :
    PreAbstractSimplicialComplex ι where
  faces := {x : Finset ι | x ∈ K ∧ ∃ U ∈ I ∩ K.supernodeSet M, ∃ y ∈ U.faces, x ⊆ y}
  isRelLowerSet_faces := by
    rintro x ⟨hxK, U, hUI, y, hyU, hxy⟩
    refine ⟨(K.isRelLowerSet_faces hxK).1, fun {z} hzx hzne ↦ ?_⟩
    exact ⟨(K.isRelLowerSet_faces hxK).2 hzx hzne, U, hUI, y, hyU, hzx.trans hxy⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.supernodeSubcomplex`. -/
theorem supernodeSubcomplex_def (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (I : Set (MorseSupernode ι)) :
    K.supernodeSubcomplex M I =
      { faces := {x : Finset ι | x ∈ K ∧ ∃ U ∈ I ∩ K.supernodeSet M, ∃ y ∈ U.faces, x ⊆ y}
        isRelLowerSet_faces := by
          rintro x ⟨hxK, U, hUI, y, hyU, hxy⟩
          refine ⟨(K.isRelLowerSet_faces hxK).1, fun {z} hzx hzne ↦ ?_⟩
          exact ⟨(K.isRelLowerSet_faces hxK).2 hzx hzne, U, hUI, y, hyU, hzx.trans hxy⟩ } := by
  rfl

/-- Membership characterization for `K.supernodeSubcomplex M I`. -/
theorem mem_supernodeSubcomplex_def {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {I : Set (MorseSupernode ι)} {x : Finset ι} :
    x ∈ K.supernodeSubcomplex M I ↔
      x ∈ K ∧ ∃ U ∈ I ∩ K.supernodeSet M, ∃ y ∈ U.faces, x ⊆ y := Iff.rfl

/-- Every supernode subcomplex is a subcomplex of `K`. -/
theorem supernodeSubcomplex_le (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) (I : Set (MorseSupernode ι)) :
    K.supernodeSubcomplex M I ≤ K :=
  fun _ hx ↦ hx.1

/-- The supernode subcomplex of `∅` is `⊥`. -/
@[simp] theorem supernodeSubcomplex_empty (K : PreAbstractSimplicialComplex ι)
    (M : Set (Finset ι × Finset ι)) : K.supernodeSubcomplex M ∅ = ⊥ := by
  ext x
  change (x ∈ K ∧ ∃ U ∈ (∅ : Set (MorseSupernode ι)) ∩ K.supernodeSet M, ∃ y ∈ U.faces, x ⊆ y) ↔
    False
  simp

/-- `K.supernodeSubcomplex M` is monotone in the supernode set `I`. -/
theorem supernodeSubcomplex_mono {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} {I J : Set (MorseSupernode ι)} (hIJ : I ⊆ J) :
    K.supernodeSubcomplex M I ≤ K.supernodeSubcomplex M J :=
  fun _ ⟨hxK, U, hUI, y, hyU, hxy⟩ ↦ ⟨hxK, U, ⟨hIJ hUI.1, hUI.2⟩, y, hyU, hxy⟩

/-- For a supernode lower set `I` of a discrete Morse matching `M` on `K`, a simplex `x` belongs
to `K.supernodeSubcomplex M I` if and only if `x ∈ U.faces` for some `U ∈ I`. -/
theorem IsMorseMatching.mem_supernodeSubcomplex_iff {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M)
    {I : Set (MorseSupernode ι)} (hI : K.IsSupernodeLowerSet M I) {x : Finset ι} :
    x ∈ K.supernodeSubcomplex M I ↔ ∃ U ∈ I, x ∈ U.faces := by
  refine ⟨fun ⟨hxK, U, hUI, y, hyU, hxy⟩ ↦ ?_, fun ⟨U, hUI, hxU⟩ ↦
    ⟨hM.mem_of_mem_supernodeSet (hI.1 hUI) hxU, U, ⟨hUI, hI.1 hUI⟩, x, hxU, Finset.Subset.rfl⟩⟩
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨U, hUI.1, hyU⟩
  · obtain ⟨W, hWS, hxW⟩ := hM.exists_mem_supernodeSet_of_mem hxK
    by_cases hWU : W = U
    · subst hWU; exact ⟨W, hUI.1, hxW⟩
    · have hlt : K.SupernodeLtOne M W U :=
        ⟨hWS, hUI.2, hWU, x, hxW, y, hyU, Finset.ssubset_iff_subset_ne.mpr ⟨hxy, hne⟩⟩
      exact ⟨W, hI.2 hUI.1 (.single hlt), hxW⟩

/-- The supernode subcomplex of the full supernode set `K.supernodeSet M` equals `K`. -/
theorem IsMorseMatching.supernodeSubcomplex_supernodeSet {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hM : K.IsMorseMatching M) :
    K.supernodeSubcomplex M (K.supernodeSet M) = K := by
  refine le_antisymm (K.supernodeSubcomplex_le M _) fun x hxK ↦ ?_
  obtain ⟨U, hUS, hxU⟩ := hM.exists_mem_supernodeSet_of_mem hxK
  exact (hM.mem_supernodeSubcomplex_iff (K.isSupernodeLowerSet_supernodeSet M)).mpr ⟨U, hUS, hxU⟩

/-- No nonempty matched pair `p ∈ PreAbstractSimplicialComplex.unpairEmpty M` straddles
`K.supernodeSubcomplex M I` when `I` is a supernode lower set. -/
theorem IsMorseMatching.mem_supernodeSubcomplex_iff_of_mem_unpairEmpty
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {I : Set (MorseSupernode ι)} (hI : K.IsSupernodeLowerSet M I)
    {p : Finset ι × Finset ι} (hp : p ∈ PreAbstractSimplicialComplex.unpairEmpty M) :
    p.1 ∈ K.supernodeSubcomplex M I ↔ p.2 ∈ K.supernodeSubcomplex M I := by
  rw [hM.mem_supernodeSubcomplex_iff hI, hM.mem_supernodeSubcomplex_iff hI]
  have hU₀ : MorseSupernode.matched p.1 p.2 ∈ K.supernodeSet M := hp
  refine ⟨fun ⟨U, hUI, hp1⟩ ↦ ?_, fun ⟨U, hUI, hp2⟩ ↦ ?_⟩
  · have heq : U = .matched p.1 p.2 :=
      hM.eq_of_mem_supernodeSet_of_mem_faces (hI.1 hUI) hU₀ hp1 (Or.inl rfl)
    exact ⟨U, hUI, heq ▸ Or.inr rfl⟩
  · have heq : U = .matched p.1 p.2 :=
      hM.eq_of_mem_supernodeSet_of_mem_faces (hI.1 hUI) hU₀ hp2 (Or.inr rfl)
    exact ⟨U, hUI, heq ▸ Or.inl rfl⟩

/-- Critical simplices of `M` restricted to `K.supernodeSubcomplex M I` are precisely the
`M`-critical simplices of `K` that lie in `K.supernodeSubcomplex M I`. -/
theorem IsMorseMatching.isCritical_restrictMatching_supernodeSubcomplex_iff
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {I : Set (MorseSupernode ι)} (hI : K.IsSupernodeLowerSet M I)
    {α : Finset ι} :
    (K.supernodeSubcomplex M I).IsCritical
        ((K.supernodeSubcomplex M I).restrictMatching M) α ↔
      α ∈ K.supernodeSubcomplex M I ∧ K.IsCritical M α :=
  hM.isCritical_restrictMatching_iff (K.supernodeSubcomplex_le M I)
    fun _ hp hne ↦
      hM.mem_supernodeSubcomplex_iff_of_mem_unpairEmpty hI (mem_unpairEmpty_iff.mpr ⟨hp, hne⟩)

end SupernodeLowerSets

/-! ### 4. Step-by-step Morse filtration on finite simplicial complexes -/

section MorseFiltration

variable {ι : Type*}

private lemma exists_linear_extension_of_wellFounded {α : Type*} {r : α → α → Prop}
    (hr : WellFounded r) :
    ∀ (n : ℕ) (S : Set α), S.Finite → S.ncard = n →
      ∃ (N : ℕ) (f : Fin N → α),
        Set.range f = S ∧ Function.Injective f ∧ ∀ i j : Fin N, r (f i) (f j) → i < j
  | 0, S, hS, hcard => by
      have hemp : S = ∅ := (Set.ncard_eq_zero hS).mp hcard
      subst hemp
      refine ⟨0, Fin.elim0, ?_, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
      ext x; simp
  | n + 1, S, hS, hcard => by
      have hSne : S.Nonempty := (Set.ncard_pos hS).mp (by omega)
      obtain ⟨m₀, hm₀S, hmin⟩ := hr.has_min S hSne
      let S' : Set α := S \ {m₀}
      have hS' : S'.Finite := hS.sdiff
      have hcard' : S'.ncard = n := by
        dsimp only [S']
        rw [Set.ncard_sdiff_singleton_of_mem hm₀S]
        omega
      obtain ⟨N', f', hrange', hinj', hmono'⟩ :=
        exists_linear_extension_of_wellFounded hr n S' hS' hcard'
      refine ⟨N' + 1, Fin.cons m₀ f', ?_, ?_, ?_⟩
      · rw [Fin.range_cons, hrange']
        exact Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hm₀S)
      · intro i j hij
        cases i using Fin.cases <;> cases j using Fin.cases
        · rfl
        · exfalso
          rw [Fin.cons_zero, Fin.cons_succ] at hij
          rename_i j'
          have hmem : f' j' ∈ S' := hrange' ▸ Set.mem_range_self j'
          exact hmem.2 (Set.mem_singleton_iff.mpr hij.symm)
        · exfalso
          rw [Fin.cons_succ, Fin.cons_zero] at hij
          rename_i i'
          have hmem : f' i' ∈ S' := hrange' ▸ Set.mem_range_self i'
          exact hmem.2 (Set.mem_singleton_iff.mpr hij)
        · rw [Fin.cons_succ, Fin.cons_succ] at hij
          exact congrArg Fin.succ (hinj' hij)
      · intro i j hrij
        cases j using Fin.cases
        · exfalso
          rw [Fin.cons_zero] at hrij
          have hiS : (Fin.cons m₀ f' : Fin (N' + 1) → α) i ∈ S := by
            rw [← Set.insert_eq_of_mem hm₀S, ← Set.insert_sdiff_singleton]
            change (Fin.cons m₀ f' : Fin (N' + 1) → α) i ∈ insert m₀ S'
            rw [← hrange', ← Fin.range_cons]
            exact Set.mem_range_self i
          exact hmin ((Fin.cons m₀ f' : Fin (N' + 1) → α) i) hiS hrij
        · cases i using Fin.cases
          · exact Nat.zero_lt_succ _
          · rw [Fin.cons_succ, Fin.cons_succ] at hrij
            rename_i j' i'
            exact Fin.succ_lt_succ_iff.mpr (hmono' i' j' hrij)

private lemma IsMorseMatching.elementaryCollapsesTo_supernodeSubcomplex_insert
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {I : Set (MorseSupernode ι)}
    (hI : K.IsSupernodeLowerSet M I) {σ τ : Finset ι}
    (hp : (σ, τ) ∈ PreAbstractSimplicialComplex.unpairEmpty M)
    (hnot : MorseSupernode.matched σ τ ∉ I)
    (hI' : K.IsSupernodeLowerSet M (insert (.matched σ τ) I)) :
    ElementaryCollapsesTo
      (K.supernodeSubcomplex M (insert (.matched σ τ) I)) (K.supernodeSubcomplex M I) := by
  have hσ_not : σ ∉ K.supernodeSubcomplex M I := by
    rw [hM.mem_supernodeSubcomplex_iff hI]; rintro ⟨W, hWI, hσW⟩
    have heq : W = .matched σ τ :=
      hM.eq_of_mem_supernodeSet_of_mem_faces (hI.1 hWI) hp hσW (Or.inl rfl)
    exact hnot (heq ▸ hWI)
  have hτ_not : τ ∉ K.supernodeSubcomplex M I := by
    rw [hM.mem_supernodeSubcomplex_iff hI]; rintro ⟨W, hWI, hτW⟩
    have heq : W = .matched σ τ :=
      hM.eq_of_mem_supernodeSet_of_mem_faces (hI.1 hWI) hp hτW (Or.inr rfl)
    exact hnot (heq ▸ hWI)
  have hp_mem := mem_unpairEmpty_iff.mp hp
  have hfree : IsFreePair (K.supernodeSubcomplex M (insert (.matched σ τ) I)) σ τ := by
    refine
      { lower_mem := (hM.mem_supernodeSubcomplex_iff hI').mpr
          ⟨.matched σ τ, Set.mem_insert _ _, Or.inl rfl⟩
        upper_mem := (hM.mem_supernodeSubcomplex_iff hI').mpr
          ⟨.matched σ τ, Set.mem_insert _ _, Or.inr rfl⟩
        lower_ssubset_upper := hM.fst_ssubset_snd hp_mem.1
        eq_lower_or_eq_upper := fun ω hω hσω ↦ ?_ }
    by_contra hne
    push Not at hne
    obtain ⟨U, hUI', hωU⟩ := (hM.mem_supernodeSubcomplex_iff hI').mp hω
    rcases Set.mem_insert_iff.mp hUI' with rfl | hUI
    · rcases MorseSupernode.mem_faces_matched.mp hωU with rfl | rfl
      · exact hne.1 rfl
      · exact hne.2 rfl
    · have hωI : ω ∈ K.supernodeSubcomplex M I :=
        (hM.mem_supernodeSubcomplex_iff hI).mpr ⟨U, hUI, hωU⟩
      have hσ_ne : σ.Nonempty := Finset.nonempty_iff_ne_empty.mpr hp_mem.2
      exact hσ_not (((K.supernodeSubcomplex M I).isRelLowerSet_faces hωI).2 hσω hσ_ne)
  refine ElementaryCollapsesTo.of_isFreePair hfree ?_
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_deletion, mem_deletion_of_isFreePair _ hfree, hM.mem_supernodeSubcomplex_iff hI',
    hM.mem_supernodeSubcomplex_iff hI]
  constructor
  · rintro ⟨U, hUI, hωU⟩
    refine ⟨⟨U, Set.mem_insert_of_mem _ hUI, hωU⟩, ?_, ?_⟩
    · rintro rfl; exact hσ_not ((hM.mem_supernodeSubcomplex_iff hI).mpr ⟨U, hUI, hωU⟩)
    · rintro rfl; exact hτ_not ((hM.mem_supernodeSubcomplex_iff hI).mpr ⟨U, hUI, hωU⟩)
  · rintro ⟨⟨U, hUI', hωU⟩, hωσ, hωτ⟩
    rcases Set.mem_insert_iff.mp hUI' with rfl | hUI
    · exfalso
      rcases MorseSupernode.mem_faces_matched.mp hωU with rfl | rfl
      · exact hωσ rfl
      · exact hωτ rfl
    · exact ⟨U, hUI, hωU⟩

private lemma IsMorseMatching.supernodeSubcomplex_insert_critical
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {I : Set (MorseSupernode ι)}
    (hI : K.IsSupernodeLowerSet M I) {α : Finset ι} (hcrit : K.IsCritical M α)
    (hnot : MorseSupernode.critical α ∉ I)
    (hI' : K.IsSupernodeLowerSet M (insert (.critical α) I)) :
    K.supernodeSubcomplex M (insert (.critical α) I) =
        K.supernodeSubcomplex M I ⊔ simplex α ∧
      ∀ ρ : Finset ι, ρ.Nonempty → ρ ⊂ α → ρ ∈ K.supernodeSubcomplex M I := by
  have hαK : α ∈ K := (isCritical_iff.mp hcrit).1
  have hproper : ∀ ρ : Finset ι, ρ.Nonempty → ρ ⊂ α → ρ ∈ K.supernodeSubcomplex M I := by
    intro ρ hρne hρα
    have hρK : ρ ∈ K := (K.isRelLowerSet_faces hαK).2 hρα.subset hρne
    obtain ⟨W, hWS, hρW⟩ := hM.exists_mem_supernodeSet_of_mem hρK
    have hW_ne : W ≠ .critical α := by
      rintro rfl
      rw [MorseSupernode.mem_faces_critical] at hρW
      exact hρα.ne hρW
    have hlt : K.SupernodeLtOne M W (.critical α) :=
      ⟨hWS, hcrit, hW_ne, ρ, hρW, α, rfl, hρα⟩
    have hWI' : W ∈ insert (.critical α) I :=
      hI'.2 (Set.mem_insert _ _) (.single hlt)
    rcases Set.mem_insert_iff.mp hWI' with heq | hWI
    · exact absurd heq hW_ne
    · exact (hM.mem_supernodeSubcomplex_iff hI).mpr ⟨W, hWI, hρW⟩
  refine ⟨?_, hproper⟩
  refine SetLike.ext fun ω ↦ ?_
  rw [hM.mem_supernodeSubcomplex_iff hI', mem_sup, hM.mem_supernodeSubcomplex_iff hI, mem_simplex]
  refine ⟨fun ⟨U, hUI', hωU⟩ ↦ ?_, ?_⟩
  · rcases Set.mem_insert_iff.mp hUI' with rfl | hUI
    · rw [MorseSupernode.mem_faces_critical] at hωU
      subst hωU
      exact Or.inr ⟨(K.isRelLowerSet_faces hαK).1, Finset.Subset.rfl⟩
    · exact Or.inl ⟨U, hUI, hωU⟩
  · rintro (⟨U, hUI, hωU⟩ | ⟨hωne, hωα⟩)
    · exact ⟨U, Set.mem_insert_of_mem _ hUI, hωU⟩
    · rcases eq_or_ne ω α with rfl | hne
      · exact ⟨.critical ω, Set.mem_insert _ _, rfl⟩
      · obtain ⟨U, hUI, hωU⟩ := (hM.mem_supernodeSubcomplex_iff hI).mp
          (hproper ω hωne (Finset.ssubset_iff_subset_ne.mpr ⟨hωα, hne⟩))
        exact ⟨U, Set.mem_insert_of_mem _ hUI, hωU⟩

/-- **Step-by-step Morse filtration**: on a finite simplicial precomplex `K` equipped with an
acyclic matching `M`, there exists a linear extension `U : Fin N → MorseSupernode ι` of
`K.SupernodeLt M` whose cumulative subcomplexes `F : Fin (N + 1) → PreAbstractSimplicialComplex ι`
satisfy `F 0 = ⊥`, `F (Fin.last N) = K`, an elementary collapse `F m.succ ↘ F m.castSucc` at every
matched supernode `U m = .matched σ τ`, and an attachment `F m.succ = F m.castSucc ⊔ simplex α`
along the full boundary `simplexBoundary α ⊆ F m.castSucc` at every critical supernode
`U m = .critical α`. -/
theorem IsAcyclicMatching.exists_morseFiltration {K : PreAbstractSimplicialComplex ι}
    {M : Set (Finset ι × Finset ι)} (hK : K.faces.Finite) (hM : K.IsAcyclicMatching M) :
    ∃ (N : ℕ) (U : Fin N → MorseSupernode ι)
      (F : Fin (N + 1) → PreAbstractSimplicialComplex ι),
      (Set.range U = K.supernodeSet M ∧ Function.Injective U ∧
        ∀ i j : Fin N, K.SupernodeLt M (U i) (U j) → i < j) ∧
      (F 0 = ⊥ ∧ F (Fin.last N) = K) ∧
      ∀ m : Fin N,
        (∀ σ τ, U m = .matched σ τ → ElementaryCollapsesTo (F m.succ) (F m.castSucc)) ∧
        (∀ α, U m = .critical α →
          F m.succ = F m.castSucc ⊔ simplex α ∧
            ∀ ρ : Finset ι, ρ.Nonempty → ρ ⊂ α → ρ ∈ F m.castSucc) := by
  obtain ⟨N, U, hrange, hinj, hmono⟩ :=
    exists_linear_extension_of_wellFounded (hM.wellFounded_supernodeLt hK)
      (K.supernodeSet M).ncard (K.supernodeSet M) (hM.isMorseMatching.finite_supernodeSet hK) rfl
  let I : ℕ → Set (MorseSupernode ι) :=
    fun m ↦ {W : MorseSupernode ι | ∃ i : Fin N, i.val < m ∧ U i = W}
  have hI_lower : ∀ m : ℕ, K.IsSupernodeLowerSet M (I m) := by
    intro m
    refine ⟨?_, fun W V ⟨j, hjm, hjV⟩ hWV ↦ ?_⟩
    · rintro _ ⟨i, _, rfl⟩
      exact hrange ▸ Set.mem_range_self i
    · have hWS : W ∈ K.supernodeSet M := hWV.left_mem_supernodeSet
      rw [← hrange] at hWS
      obtain ⟨i, rfl⟩ := hWS
      subst hjV
      exact ⟨i, Nat.lt_trans (hmono i j hWV) hjm, rfl⟩
  let F : Fin (N + 1) → PreAbstractSimplicialComplex ι :=
    fun k ↦ K.supernodeSubcomplex M (I k.val)
  have hI0 : I 0 = ∅ := by
    ext W; simp [I]
  have hIN : I N = K.supernodeSet M := by
    rw [← hrange]
    ext W
    refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, i.isLt, hi⟩⟩
  have hI_succ : ∀ m : Fin N, I (m.val + 1) = insert (U m) (I m.val) := by
    intro m
    ext W
    simp only [I, Set.mem_ofPred_eq, Set.mem_insert_iff]
    refine ⟨fun ⟨i, hilt, hiW⟩ ↦ ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with hlt | heq
      · exact Or.inr ⟨i, hlt, hiW⟩
      · exact Or.inl (hiW.symm.trans (congrArg U (Fin.ext heq)))
    · rintro (rfl | ⟨i, hlt, hiW⟩)
      · exact ⟨m, Nat.lt_succ_self m.val, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hlt, hiW⟩
  have hnot_mem : ∀ m : Fin N, U m ∉ I m.val := by
    rintro m ⟨i, hilt, heq⟩
    have him : i = m := hinj heq
    subst him; omega
  refine ⟨N, U, F, ⟨hrange, hinj, hmono⟩, ?_, fun m ↦ ?_⟩
  · refine ⟨?_, ?_⟩
    · change K.supernodeSubcomplex M (I 0) = ⊥
      rw [hI0, supernodeSubcomplex_empty]
    · change K.supernodeSubcomplex M (I N) = K
      rw [hIN, hM.isMorseMatching.supernodeSubcomplex_supernodeSet]
  · have hF_succ : F m.succ = K.supernodeSubcomplex M (insert (U m) (I m.val)) := by
      change K.supernodeSubcomplex M (I (m.val + 1)) = _
      rw [hI_succ m]
    have hI_ins : K.IsSupernodeLowerSet M (insert (U m) (I m.val)) := by
      rw [← hI_succ m]; exact hI_lower (m.val + 1)
    have hUmS : U m ∈ K.supernodeSet M := hrange ▸ Set.mem_range_self m
    have hUm_not : U m ∉ I m.val := hnot_mem m
    refine ⟨fun σ τ hUm ↦ ?_, fun α hUm ↦ ?_⟩
    · rw [hF_succ, hUm]
      rw [hUm] at hUmS hUm_not hI_ins
      exact hM.isMorseMatching.elementaryCollapsesTo_supernodeSubcomplex_insert
        (hI_lower m.val) hUmS hUm_not hI_ins
    · rw [hF_succ, hUm]
      rw [hUm] at hUmS hUm_not hI_ins
      exact hM.isMorseMatching.supernodeSubcomplex_insert_critical
        (hI_lower m.val) hUmS hUm_not hI_ins

end MorseFiltration

/-! ### 5. Simplicial collapsibility characterization -/

section Collapsibility

variable {ι : Type*}

private theorem IsAcyclicMatching.collapsesTo_supernodeSubcomplex_aux
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hK : K.faces.Finite) (hM : K.IsAcyclicMatching M) :
    ∀ (n : ℕ) (I : Set (MorseSupernode ι)),
      K.IsSupernodeLowerSet M I →
      (∀ α : Finset ι, K.IsCritical M α → MorseSupernode.critical α ∈ I) →
      (K.supernodeSet M \ I).ncard = n →
      CollapsesTo K (K.supernodeSubcomplex M I)
  | 0, I, hI, _, hcard => by
      have hdiff_fin : (K.supernodeSet M \ I).Finite :=
        (hM.isMorseMatching.finite_supernodeSet hK).sdiff
      have hemp : K.supernodeSet M \ I = ∅ := (Set.ncard_eq_zero hdiff_fin).mp hcard
      have hsub : K.supernodeSet M ⊆ I := Set.sdiff_eq_empty.mp hemp
      have heq : I = K.supernodeSet M := le_antisymm hI.1 hsub
      rw [heq, hM.isMorseMatching.supernodeSubcomplex_supernodeSet]
  | n + 1, I, hI, hcrit, hcard => by
      have hdiff_fin : (K.supernodeSet M \ I).Finite :=
        (hM.isMorseMatching.finite_supernodeSet hK).sdiff
      have hne : (K.supernodeSet M \ I).Nonempty := (Set.ncard_pos hdiff_fin).mp (by omega)
      obtain ⟨U, hUdiff, hmin⟩ := (hM.wellFounded_supernodeLt hK).has_min _ hne
      let I' : Set (MorseSupernode ι) := insert U I
      have hI' : K.IsSupernodeLowerSet M I' := by
        refine ⟨Set.insert_subset hUdiff.1 hI.1, fun W V hVI' hWV ↦ ?_⟩
        rcases Set.mem_insert_iff.mp hVI' with rfl | hVI
        · by_cases hWI : W ∈ I
          · exact Set.mem_insert_of_mem _ hWI
          · exfalso
            exact hmin W ⟨hWV.left_mem_supernodeSet, hWI⟩ hWV
        · exact Set.mem_insert_of_mem _ (hI.2 hVI hWV)
      have hU_match :
          ∃ σ τ, U = .matched σ τ ∧ (σ, τ) ∈ PreAbstractSimplicialComplex.unpairEmpty M := by
        have hUS := hUdiff.1
        cases U with
        | critical α => exact absurd (hcrit α hUS) hUdiff.2
        | matched σ τ => exact ⟨σ, τ, rfl, hUS⟩
      obtain ⟨σ, τ, rfl, hp⟩ := hU_match
      have hstep : ElementaryCollapsesTo
          (K.supernodeSubcomplex M I') (K.supernodeSubcomplex M I) :=
        hM.isMorseMatching.elementaryCollapsesTo_supernodeSubcomplex_insert hI hp hUdiff.2 hI'
      have hcard' : (K.supernodeSet M \ I').ncard = n := by
        have hdiff_eq : K.supernodeSet M \ I' = (K.supernodeSet M \ I) \ {.matched σ τ} := by
          ext W
          simp only [I', Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          tauto
        rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem hUdiff]; omega
      exact (IsAcyclicMatching.collapsesTo_supernodeSubcomplex_aux hK hM n I' hI'
        (fun α hα ↦ Set.mem_insert_of_mem _ (hcrit α hα)) hcard').tail hstep

/-- **Relative discrete Morse collapse**: on a finite simplicial precomplex `K` with an acyclic
matching `M`, `K` collapses to `K.supernodeSubcomplex M I` whenever `I` is a supernode lower set
containing every `M`-critical supernode. -/
theorem IsAcyclicMatching.collapsesTo_supernodeSubcomplex
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hK : K.faces.Finite) (hM : K.IsAcyclicMatching M)
    {I : Set (MorseSupernode ι)} (hI : K.IsSupernodeLowerSet M I)
    (hcrit : ∀ α : Finset ι, K.IsCritical M α → MorseSupernode.critical α ∈ I) :
    CollapsesTo K (K.supernodeSubcomplex M I) :=
  IsAcyclicMatching.collapsesTo_supernodeSubcomplex_aux hK hM _ I hI hcrit rfl

/-- If a finite simplicial precomplex `K` admits an acyclic matching with a unique critical
simplex, then `K` is collapsible. -/
theorem IsAcyclicMatching.collapsible_of_unique_isCritical
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hK : K.faces.Finite) (hM : K.IsAcyclicMatching M)
    (huniq : ∃! α : Finset ι, K.IsCritical M α) : Collapsible K := by
  obtain ⟨α₀, hα₀, hα_uniq⟩ := huniq
  have hne : K ≠ ⊥ := by
    intro hbot
    have hmem : α₀ ∈ (⊥ : PreAbstractSimplicialComplex ι) := hbot ▸ (isCritical_iff.mp hα₀).1
    exact hmem
  obtain ⟨v, hv⟩ := hM.exists_isCritical_singleton hK hne
  have hv_eq : ({v} : Finset ι) = α₀ := hα_uniq {v} hv
  let I : Set (MorseSupernode ι) := {MorseSupernode.critical {v}}
  have hI : K.IsSupernodeLowerSet M I := by
    rw [isSupernodeLowerSet_iff_supernodeLtOne]
    refine ⟨Set.singleton_subset_iff.mpr hv, fun U V hVI hUV ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hVI
    subst hVI
    obtain ⟨hUS, _, _, x, hxU, y, hyV, hxy⟩ := hUV
    rw [MorseSupernode.mem_faces_critical] at hyV
    subst hyV
    have hxK : x ∈ K := hM.isMorseMatching.mem_of_mem_supernodeSet hUS hxU
    have hxne : x.Nonempty := (K.isRelLowerSet_faces hxK).1
    exact absurd (Finset.ssubset_singleton_iff.mp hxy) hxne.ne_empty
  have hcrit_I : ∀ α : Finset ι, K.IsCritical M α → MorseSupernode.critical α ∈ I := by
    intro α hα
    rw [Set.mem_singleton_iff, (hα_uniq α hα).trans hv_eq.symm]
  have hsub_eq : K.supernodeSubcomplex M I = point v := by
    refine SetLike.ext fun x ↦ ?_
    rw [hM.isMorseMatching.mem_supernodeSubcomplex_iff hI, mem_point]
    simp [I]
  have hcol := hM.collapsesTo_supernodeSubcomplex hK hI hcrit_I
  rw [hsub_eq] at hcol
  exact collapsible_iff.mpr ⟨v, hcol⟩

private theorem collapsesTo_point_exists_isAcyclicMatching
    {K : PreAbstractSimplicialComplex ι} {v : ι} (h : CollapsesTo K (point v)) :
    ∃ M : Set (Finset ι × Finset ι),
      K.IsAcyclicMatching M ∧ ∀ α : Finset ι, K.IsCritical M α ↔ α = {v} := by
  have hstep_lift : ∀ {A B : PreAbstractSimplicialComplex ι},
      ElementaryCollapsesTo A B →
      (∃ M_B : Set (Finset ι × Finset ι),
        B.IsAcyclicMatching M_B ∧ ∀ α : Finset ι, B.IsCritical M_B α ↔ α = {v}) →
      ∃ M_A : Set (Finset ι × Finset ι),
        A.IsAcyclicMatching M_A ∧ ∀ α : Finset ι, A.IsCritical M_A α ↔ α = {v} := by
    rintro A B hAB ⟨M_B, hM_B, hcrit_B⟩
    obtain ⟨σ, τ, hfree, hcov, hmemB⟩ := hAB.exists_pair
    have hBA : B ≤ A := hAB.le
    have hσ_notB : σ ∉ B := fun hσ ↦ (hmemB σ).mp hσ |>.2.1 rfl
    have hτ_notB : τ ∉ B := fun hτ ↦ (hmemB τ).mp hτ |>.2.2 rfl
    have hvB : ({v} : Finset ι) ∈ B := (isCritical_iff.mp ((hcrit_B {v}).mpr rfl)).1
    have hv_ne_σ : ({v} : Finset ι) ≠ σ := fun heq ↦ hσ_notB (heq ▸ hvB)
    have hv_ne_τ : ({v} : Finset ι) ≠ τ := fun heq ↦ hτ_notB (heq ▸ hvB)
    have hcard_στ : τ.card = σ.card + 1 := by
      classical
      have hlt : σ.card < τ.card := Finset.card_lt_card hfree.lower_ssubset_upper
      by_contra hne
      have hgt : σ.card + 1 < τ.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
        (by rw [Finset.card_sdiff_of_subset hfree.lower_ssubset_upper.subset]; omega :
          1 < (τ \ σ).card)
      rw [Finset.mem_sdiff] at ha hb
      let ω : Finset ι := τ.erase b
      have hsub_ω : σ ⊆ ω := Finset.subset_erase.mpr ⟨hfree.lower_ssubset_upper.subset, hb.2⟩
      have hcard_ω : ω.card + 1 = τ.card := Finset.card_erase_add_one hb.1
      have hσω : σ ⊂ ω :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub_ω, fun heq ↦ by rw [← heq] at hcard_ω; omega⟩
      have hωτ : ω ⊂ τ := Finset.erase_ssubset hb.1
      exact hcov.2 hσω hωτ
    have hdisj_MB : ∀ p ∈ M_B, p.1 ≠ σ ∧ p.1 ≠ τ ∧ p.2 ≠ σ ∧ p.2 ≠ τ := by
      intro p hp
      have hp2B : p.2 ∈ B := hM_B.isMorseMatching.snd_mem hp
      refine ⟨?_, ?_, fun h ↦ hσ_notB (h ▸ hp2B), fun h ↦ hτ_notB (h ▸ hp2B)⟩
      · intro h1
        have hσp2 : σ ⊆ p.2 := h1 ▸ hM_B.isMorseMatching.fst_subset_snd hp
        rcases hfree.eq_lower_or_eq_upper (hBA hp2B) hσp2 with rfl | rfl
        · exact hσ_notB hp2B
        · exact hτ_notB hp2B
      · intro h1
        have hσp2 : σ ⊆ p.2 :=
          hfree.lower_ssubset_upper.subset.trans (h1 ▸ hM_B.isMorseMatching.fst_subset_snd hp)
        rcases hfree.eq_lower_or_eq_upper (hBA hp2B) hσp2 with rfl | rfl
        · exact hσ_notB hp2B
        · exact hτ_notB hp2B
    let M_A : Set (Finset ι × Finset ι) := insert (σ, τ) M_B
    have hM_A_match : A.IsMorseMatching M_A := by
      rw [isMorseMatching_iff]
      refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hor ↦ ?_⟩
      · rcases Set.mem_insert_iff.mp hp with rfl | hpB
        · exact ⟨hfree.upper_mem, hfree.lower_ssubset_upper.subset, hcard_στ⟩
        · obtain ⟨h2B, hsub, hcd⟩ := (isMorseMatching_iff.mp hM_B.isMorseMatching).1 p hpB
          exact ⟨hBA h2B, hsub, hcd⟩
      · rcases Set.mem_insert_iff.mp hp₁ with rfl | hp₁B <;>
          rcases Set.mem_insert_iff.mp hp₂ with rfl | hp₂B
        · rfl
        · exfalso
          obtain ⟨h1, h2, h3, h4⟩ := hdisj_MB p₂ hp₂B
          rcases hor with h | h | h | h
          · exact h1 h.symm
          · exact h3 h.symm
          · exact h2 h.symm
          · exact h4 h.symm
        · exfalso
          obtain ⟨h1, h2, h3, h4⟩ := hdisj_MB p₁ hp₁B
          rcases hor with h | h | h | h
          · exact h1 h
          · exact h2 h
          · exact h3 h
          · exact h4 h
        · exact (isMorseMatching_iff.mp hM_B.isMorseMatching).2 p₁ hp₁B p₂ hp₂B hor
    have hM_A_acyc : A.IsAcyclicMatching M_A := by
      rw [isAcyclicMatching_iff]
      refine ⟨hM_A_match, fun r α β hpath hlast ↦ ?_⟩
      have hp_iff := isMorsePath_iff.mp hpath
      have hno_στ : ∀ i : Fin (r + 1), (α i.castSucc, β i) ≠ (σ, τ) := by
        intro i heq
        have hαi : α i.castSucc = σ := congrArg Prod.fst heq
        have hβi : β i = τ := congrArg Prod.snd heq
        have hsucc_ss : α i.succ ⊂ τ := hβi ▸ (hp_iff i).2.1
        have hsucc_ne : α i.succ ≠ σ := hαi ▸ (hp_iff i).2.2.1
        have hsucc_cd : τ.card = (α i.succ).card + 1 := hβi ▸ (hp_iff i).2.2.2
        have hσ_ne : σ.Nonempty := (A.isRelLowerSet_faces hfree.lower_mem).1
        have hsucc_ne_emp : (α i.succ).Nonempty :=
          Finset.card_pos.mp (by have := Finset.card_pos.mpr hσ_ne; omega)
        have hsucc_A : α i.succ ∈ A :=
          (A.isRelLowerSet_faces hfree.upper_mem).2 hsucc_ss.subset hsucc_ne_emp
        have hsucc_B : α i.succ ∈ B :=
          (hmemB (α i.succ)).mpr ⟨hsucc_A, hsucc_ne, hsucc_ss.ne⟩
        have hpropagate : ∀ (k : ℕ) (hk : i.val + 1 + k ≤ r + 1),
            α ⟨i.val + 1 + k, Nat.lt_succ_of_le hk⟩ ∈ B := by
          intro k
          induction k with
          | zero =>
              intro _
              exact hsucc_B
          | succ k ihk =>
              intro hk
              let j : Fin (r + 1) := ⟨i.val + 1 + k, by omega⟩
              have hjB : α j.castSucc ∈ B := ihk (by omega)
              have hpair_ne : (α j.castSucc, β j) ≠ (σ, τ) := by
                intro h
                have hfst : α j.castSucc = σ := congrArg Prod.fst h
                exact hσ_notB (hfst ▸ hjB)
              have hpair_MB : (α j.castSucc, β j) ∈ M_B :=
                (Set.mem_insert_iff.mp (hp_iff j).1).resolve_left hpair_ne
              have hstep_B : MorseStep M_B (α j.castSucc) (α j.succ) :=
                morseStep_iff.mpr ⟨β j, hpair_MB, (hp_iff j).2⟩
              exact (hstep_B.mem_of_isMorseMatching hM_B.isMorseMatching).2
        have hlast_B : α (Fin.last (r + 1)) ∈ B := by
          have := hpropagate (r - i.val) (by omega)
          have hidx : (⟨i.val + 1 + (r - i.val), Nat.lt_succ_of_le (by omega)⟩ :
              Fin (r + 2)) = Fin.last (r + 1) := by
            ext; dsimp [Fin.last]; omega
          rwa [hidx] at this
        rw [hlast] at hlast_B
        have hprefix : ∀ (k : ℕ) (hk : k ≤ i.val),
            α ⟨k, Nat.lt_succ_of_le (by omega)⟩ ∈ B := by
          intro k
          induction k with
          | zero =>
              intro _; exact hlast_B
          | succ k ihk =>
              intro hk
              let j : Fin (r + 1) := ⟨k, by omega⟩
              have hjB : α j.castSucc ∈ B := ihk (by omega)
              have hpair_ne : (α j.castSucc, β j) ≠ (σ, τ) := by
                intro h
                have hfst : α j.castSucc = σ := congrArg Prod.fst h
                exact hσ_notB (hfst ▸ hjB)
              have hpair_MB : (α j.castSucc, β j) ∈ M_B :=
                (Set.mem_insert_iff.mp (hp_iff j).1).resolve_left hpair_ne
              have hstep_B : MorseStep M_B (α j.castSucc) (α j.succ) :=
                morseStep_iff.mpr ⟨β j, hpair_MB, (hp_iff j).2⟩
              exact (hstep_B.mem_of_isMorseMatching hM_B.isMorseMatching).2
        have hcast_B : α i.castSucc ∈ B := hprefix i.val le_rfl
        rw [hαi] at hcast_B
        exact hσ_notB hcast_B
      have hpath_B : IsMorsePath M_B α β := isMorsePath_iff.mpr fun i ↦
        ⟨(Set.mem_insert_iff.mp (hp_iff i).1).resolve_left (hno_στ i), (hp_iff i).2⟩
      exact (isAcyclicMatching_iff.mp hM_B).2 r α β hpath_B hlast
    refine ⟨M_A, hM_A_acyc, fun α ↦ ?_⟩
    rw [hM_A_match.isCritical_iff_forall_mem, ← hcrit_B α,
      hM_B.isMorseMatching.isCritical_iff_forall_mem]
    by_cases hασ : α = σ
    · subst hασ
      refine ⟨fun ⟨_, h⟩ ↦ absurd (Or.inl rfl) (h τ hfree.upper_mem).1,
        fun h ↦ absurd h.1 hσ_notB⟩
    by_cases hατ : α = τ
    · subst hατ
      refine ⟨fun ⟨_, h⟩ ↦ absurd (Or.inl rfl) (h σ hfree.lower_mem).2,
        fun h ↦ absurd h.1 hτ_notB⟩
    rw [hmemB α]
    refine ⟨fun ⟨hαA, h⟩ ↦ ⟨⟨hαA, hασ, hατ⟩, fun ω hωB ↦ ?_⟩,
      fun ⟨⟨hαA, _, _⟩, h⟩ ↦ ⟨hαA, fun ω hωA ↦ ?_⟩⟩
    · refine ⟨fun h1 ↦ (h ω (hBA hωB)).1 (Or.inr h1),
        fun h2 ↦ (h ω (hBA hωB)).2 (Or.inr h2)⟩
    · refine ⟨?_, ?_⟩
      · rintro (heq | h1)
        · exact hασ (congrArg Prod.fst heq)
        · by_cases hωσ : ω = σ
          · subst hωσ; exact absurd rfl (hdisj_MB _ h1).2.2.1
          · by_cases hωτ : ω = τ
            · subst hωτ; exact absurd rfl (hdisj_MB _ h1).2.2.2
            · exact (h ω ((hmemB ω).mpr ⟨hωA, hωσ, hωτ⟩)).1 h1
      · rintro (heq | h2)
        · exact hατ (congrArg Prod.snd heq)
        · by_cases hωσ : ω = σ
          · subst hωσ; exact absurd rfl (hdisj_MB _ h2).1
          · by_cases hωτ : ω = τ
            · subst hωτ; exact absurd rfl (hdisj_MB _ h2).2.1
            · exact (h ω ((hmemB ω).mpr ⟨hωA, hωσ, hωτ⟩)).2 h2
  have h_lift : ∀ {A B : PreAbstractSimplicialComplex ι}, CollapsesTo A B →
      (∃ M_B : Set (Finset ι × Finset ι),
        B.IsAcyclicMatching M_B ∧ ∀ α : Finset ι, B.IsCritical M_B α ↔ α = {v}) →
      ∃ M_A : Set (Finset ι × Finset ι),
        A.IsAcyclicMatching M_A ∧ ∀ α : Finset ι, A.IsCritical M_A α ↔ α = {v} := by
    intro A B hAB
    refine CollapsesTo.trans_induction_on hAB
      (fun _ hB ↦ hB)
      (fun h1 ↦ hstep_lift h1)
      (fun _ _ ih1 ih2 hC ↦ ih1 (ih2 hC))
  refine h_lift h ⟨∅, (point v).isAcyclicMatching_empty, fun α ↦ ?_⟩
  simp [isCritical_iff]

/-- Every collapsible simplicial precomplex admits an acyclic discrete Morse matching with a
unique critical simplex. -/
theorem Collapsible.exists_isAcyclicMatching_unique_isCritical
    {K : PreAbstractSimplicialComplex ι} (hK : Collapsible K) :
    ∃ M : Set (Finset ι × Finset ι), K.IsAcyclicMatching M ∧ ∃! α : Finset ι, K.IsCritical M α := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp hK
  obtain ⟨M, hM, hcrit⟩ := collapsesTo_point_exists_isAcyclicMatching hv
  exact ⟨M, hM, {v}, (hcrit {v}).mpr rfl, fun α hα ↦ (hcrit α).mp hα⟩

/-- **Forman's collapsibility characterization**: a simplicial precomplex `K` is collapsible if
and only if `K` has finitely many faces and admits an acyclic discrete Morse matching with a
unique critical simplex. -/
theorem collapsible_iff_exists_isAcyclicMatching_unique_isCritical
    {K : PreAbstractSimplicialComplex ι} :
    Collapsible K ↔
      K.faces.Finite ∧
        ∃ M : Set (Finset ι × Finset ι),
          K.IsAcyclicMatching M ∧ ∃! α : Finset ι, K.IsCritical M α :=
  ⟨fun h ↦ ⟨h.finite_faces, h.exists_isAcyclicMatching_unique_isCritical⟩,
    fun ⟨hK, _, hM, huniq⟩ ↦ hM.collapsible_of_unique_isCritical hK huniq⟩

end Collapsibility

/-! ### 6. Critical supernode order and generalised `M`-paths -/

section GenPathsAndSupernodes

variable {ι : Type*}

/-- If there is a generalised `M`-path starting at `α` and ending at `β` between distinct
`M`-critical simplices `α ≠ β`, then `K.SupernodeLt M (.critical β) (.critical α)`. -/
theorem IsMorseMatching.supernodeLt_critical_of_isGenMorsePath
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {α β : Finset ι}
    (hα : K.IsCritical M α) (hβ : K.IsCritical M β) (hne : α ≠ β)
    {k : ℕ} {σ : Fin (k + 1) → Finset ι} {τ : Fin k → Finset ι}
    (hpath : IsGenMorsePath M α σ τ) (hlast : σ (Fin.last k) = β) :
    K.SupernodeLt M (.critical β) (.critical α) := by
  obtain ⟨h0, hm, hstep⟩ := isGenMorsePath_iff.mp hpath
  have hαK : α ∈ K := (isCritical_iff.mp hα).1
  have hβK : β ∈ K := (isCritical_iff.mp hβ).1
  have hσ0_ne : σ 0 ≠ ∅ := by
    intro hemp
    cases k with
    | zero =>
        rw [Fin.last_zero] at hlast
        exact (K.isRelLowerSet_faces hβK).1.ne_empty (hlast.symm.trans hemp)
    | succ m =>
        have hc : (τ 0).card = 1 := by
          have := hM.card_snd_eq (hm 0)
          dsimp only at this
          rw [Fin.castSucc_zero, hemp, Finset.card_empty] at this
          exact this
        have hlt : (σ (0 : Fin (m + 1)).succ).card < (τ 0).card :=
          Finset.card_lt_card (hstep 0).1
        have h1emp : σ (0 : Fin (m + 1)).succ = ∅ := Finset.card_eq_zero.mp (by omega)
        exact (hstep 0).2 (h1emp.trans hemp.symm)
  have hσ_mem : ∀ j : Fin (k + 1), σ j ∈ K ∧ σ j ≠ ∅ := by
    intro j
    refine j.induction ?_ fun i ⟨_, hi_ne⟩ ↦ ?_
    · have hσ0K : σ 0 ∈ K :=
        (K.isRelLowerSet_faces hαK).2 h0.subset (Finset.nonempty_iff_ne_empty.mpr hσ0_ne)
      exact ⟨hσ0K, hσ0_ne⟩
    · have hτiK : τ i ∈ K := hM.snd_mem (hm i)
      have hsucc_ne : σ i.succ ≠ ∅ := by
        intro hemp
        by_cases hlt_k : i.val + 1 < k
        · let j' : Fin k := ⟨i.val + 1, hlt_k⟩
          have hj_eq : j'.castSucc = i.succ := Fin.ext rfl
          have hc : (τ j').card = 1 := by
            have := hM.card_snd_eq (hm j')
            dsimp only at this
            rw [hj_eq, hemp, Finset.card_empty] at this
            exact this
          have hlt : (σ j'.succ).card < (τ j').card := Finset.card_lt_card (hstep j').1
          have hj1_emp : σ j'.succ = ∅ := Finset.card_eq_zero.mp (by omega)
          exact (hstep j').2 (hj1_emp.trans (hj_eq ▸ hemp).symm)
        · have hlast_i : i.succ = Fin.last k := by
            ext; dsimp [Fin.last]; omega
          rw [hlast_i, hlast] at hemp
          exact (K.isRelLowerSet_faces hβK).1.ne_empty hemp
      exact ⟨(K.isRelLowerSet_faces hτiK).2 (hstep i).1.subset
        (Finset.nonempty_iff_ne_empty.mpr hsucc_ne), hsucc_ne⟩
  cases k with
  | zero =>
      rw [Fin.last_zero] at hlast
      rw [hlast] at h0
      exact .single ⟨hβ, hα, fun h ↦ hne (MorseSupernode.critical.inj h).symm,
        β, rfl, α, rfl, h0⟩
  | succ m =>
      let W : Fin (m + 1) → MorseSupernode ι := fun i ↦ .matched (σ i.castSucc) (τ i)
      have hW_mem : ∀ i : Fin (m + 1), W i ∈ K.supernodeSet M := fun i ↦
        mem_unpairEmpty_iff.mpr ⟨hm i, (hσ_mem i.castSucc).2⟩
      have htop : K.SupernodeLtOne M (W 0) (.critical α) :=
        ⟨hW_mem 0, hα, (fun h ↦ by cases h), σ 0, Or.inl rfl, α, rfl, h0⟩
      have hbot : K.SupernodeLtOne M (.critical β) (W (Fin.last m)) := by
        refine ⟨hβ, hW_mem (Fin.last m), (fun h ↦ by cases h),
          β, rfl, τ (Fin.last m), Or.inr rfl, ?_⟩
        rw [← hlast, ← Fin.succ_last]
        exact (hstep (Fin.last m)).1
      have hchain : ∀ (r : ℕ) (hr : r ≤ m),
          K.SupernodeLt M (W ⟨r, Nat.lt_succ_of_le hr⟩) (.critical α) := by
        intro r
        induction r with
        | zero => intro _; exact .single htop
        | succ r ihr =>
            intro hr
            have hstep_W : K.SupernodeLtOne M
                (W ⟨r + 1, Nat.lt_succ_of_le hr⟩) (W ⟨r, by omega⟩) := by
              refine ⟨hW_mem _, hW_mem _, fun heq ↦ ?_,
                σ ⟨r + 1, by omega⟩, Or.inl rfl, τ ⟨r, by omega⟩, Or.inr rfl, ?_⟩
              · have hfst := congrArg
                  (fun u ↦ match u with | .critical a => a | .matched a _ => a) heq
                dsimp only [W, Fin.castSucc_mk] at hfst
                exact (hstep ⟨r, by omega⟩).2 hfst
              · exact (hstep ⟨r, by omega⟩).1
            exact (ihr (by omega)).head hstep_W
      exact (hchain m le_rfl).head hbot

/-- If `K.SupernodeLt M (.critical β) (.critical α)` for an `M`-critical simplex `β`, then there
exists a generalised `M`-path starting at `α` and ending at `β`. -/
theorem IsMorseMatching.exists_isGenMorsePath_of_supernodeLt_critical
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {α β : Finset ι} (hβ : K.IsCritical M β)
    (hlt : K.SupernodeLt M (.critical β) (.critical α)) :
    ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
      IsGenMorsePath M α σ τ ∧ σ (Fin.last k) = β := by
  have haux : ∀ {U : MorseSupernode ι}, K.SupernodeLt M (.critical β) U →
      ∃ y ∈ U.faces, ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
        IsGenMorsePath M y σ τ ∧ σ (Fin.last k) = β := by
    intro U hU
    induction hU with
    | @single U h1 =>
        obtain ⟨_, _, _, x, hxβ, y, hyU, hxy⟩ := h1
        rw [MorseSupernode.mem_faces_critical] at hxβ
        subst hxβ
        refine ⟨y, hyU, 0, ![x], Fin.elim0,
          isGenMorsePath_iff.mpr ⟨?_, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, rfl⟩
        simpa using hxy
    | @tail U V _ hUV ih =>
        obtain ⟨yU, hyU, k, σ, τ, hpath, hlast⟩ := ih
        obtain ⟨h0, hm, hstep⟩ := isGenMorsePath_iff.mp hpath
        obtain ⟨hUS, _, _, xU, hxU, yV, hyV, hxyV⟩ := hUV
        by_cases hyx : yU = xU
        · subst hyx
          exact ⟨yV, hyV, k, σ, τ, isGenMorsePath_iff.mpr ⟨h0.trans hxyV, hm, hstep⟩, hlast⟩
        · have hU_match :
              ∃ a b, U = .matched a b ∧ (a, b) ∈ PreAbstractSimplicialComplex.unpairEmpty M := by
            cases U with
            | critical c =>
                rw [MorseSupernode.mem_faces_critical] at hyU hxU
                exact absurd (hyU.trans hxU.symm) hyx
            | matched a b => exact ⟨a, b, rfl, hUS⟩
          obtain ⟨a, b, rfl, hp⟩ := hU_match
          have hp1 := (mem_unpairEmpty_iff.mp hp).1
          rcases MorseSupernode.mem_faces_matched.mp hyU with hy_eq | hy_eq <;>
            rcases MorseSupernode.mem_faces_matched.mp hxU with hx_eq | hx_eq
          · exact absurd (hy_eq.trans hx_eq.symm) hyx
          · subst hy_eq; subst hx_eq
            exact ⟨yV, hyV, k, σ, τ, isGenMorsePath_iff.mpr
              ⟨h0.trans ((hM.fst_ssubset_snd hp1).trans hxyV), hm, hstep⟩, hlast⟩
          · subst hy_eq; subst hx_eq
            by_cases hσ0 : σ 0 = xU
            · exact ⟨yV, hyV, k, σ, τ, isGenMorsePath_iff.mpr ⟨hσ0 ▸ hxyV, hm, hstep⟩, hlast⟩
            · refine ⟨yV, hyV, k + 1, Fin.cons xU σ, Fin.cons yU τ,
                isGenMorsePath_iff.mpr ⟨?_, ?_, ?_⟩, ?_⟩
              · exact hxyV
              · intro i
                refine i.cases ?_ fun j ↦ ?_
                · exact hp1
                · exact hm j
              · intro i
                refine i.cases ?_ fun j ↦ ?_
                · exact ⟨h0, hσ0⟩
                · exact hstep j
              · exact hlast
          · exact absurd (hy_eq.trans hx_eq.symm) hyx
  obtain ⟨y, hyα, k, σ, τ, hpath, hlast⟩ := haux hlt
  rw [MorseSupernode.mem_faces_critical] at hyα
  subst hyα
  exact ⟨k, σ, τ, hpath, hlast⟩

/-- Equivalence of the critical supernode order and generalised `M`-paths for a discrete Morse
matching `M` on `K`. -/
theorem IsMorseMatching.supernodeLt_critical_iff_exists_isGenMorsePath
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsMorseMatching M) {α β : Finset ι}
    (hα : K.IsCritical M α) (hβ : K.IsCritical M β) (hne : α ≠ β) :
    K.SupernodeLt M (.critical β) (.critical α) ↔
      ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
        IsGenMorsePath M α σ τ ∧ σ (Fin.last k) = β :=
  ⟨hM.exists_isGenMorsePath_of_supernodeLt_critical hβ,
    fun ⟨_, _, _, hpath, hlast⟩ ↦ hM.supernodeLt_critical_of_isGenMorsePath hα hβ hne hpath hlast⟩

/-- **Critical supernode order versus generalised `M`-paths**: for an acyclic matching `M` on a
finite simplicial precomplex `K` and distinct `M`-critical simplices `α ≠ β`, `.critical β` precedes
`.critical α` in the supernode DAG if and only if there exists a generalised `M`-path starting at
`α` and ending at `β`. -/
theorem IsAcyclicMatching.supernodeLt_critical_iff_exists_isGenMorsePath
    {K : PreAbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (_hK : K.faces.Finite) (hM : K.IsAcyclicMatching M) {α β : Finset ι}
    (hα : K.IsCritical M α) (hβ : K.IsCritical M β) (hne : α ≠ β) :
    K.SupernodeLt M (.critical β) (.critical α) ↔
      ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
        IsGenMorsePath M α σ τ ∧ σ (Fin.last k) = β :=
  hM.isMorseMatching.supernodeLt_critical_iff_exists_isGenMorsePath hα hβ hne

end GenPathsAndSupernodes

/-! ### 7. Concrete `Fin 3` collapsibility witness -/

section ConcreteWitness

/-- The full `2`-simplex on `Fin 3` is collapsible, witnessed by `finThreeSimplexMatching`. -/
theorem collapsible_top_finThree :
    (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.Collapsible := by
  have hfin : (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.faces.Finite :=
    Set.toFinite _
  have hM : (⊤ : AbstractSimplicialComplex (Fin 3)).toPreAbstractSimplicialComplex.IsAcyclicMatching
      finThreeSimplexMatching :=
    (AbstractSimplicialComplex.isAcyclicMatching_def _ _).mp
      isAcyclicMatching_finThreeSimplexMatching
  refine hM.collapsible_of_unique_isCritical hfin ⟨{0}, ?_, fun α hα ↦ ?_⟩
  · dsimp only
    rw [isCritical_iff, AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
      finThreeSimplexMatching_def]
    refine ⟨Finset.singleton_nonempty 0, Or.inr fun p hp ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  · dsimp only at hα
    rw [isCritical_iff, AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
      finThreeSimplexMatching_def] at hα
    change α.Nonempty ∧
      ((∅, α) ∈ ({({1}, {0, 1}), ({2}, {0, 2}), ({1, 2}, {0, 1, 2})} :
        Finset (Finset (Fin 3) × Finset (Fin 3))) ∨
      ∀ p ∈ ({({1}, {0, 1}), ({2}, {0, 2}), ({1, 2}, {0, 1, 2})} :
        Finset (Finset (Fin 3) × Finset (Fin 3))), p.1 ≠ α ∧ p.2 ≠ α) at hα
    revert α; decide

end ConcreteWitness

end PreAbstractSimplicialComplex

/-! ### 8. `AbstractSimplicialComplex` discrete Morse collapsibility API -/

namespace AbstractSimplicialComplex

variable {ι : Type*}

private lemma faces_finite_of_finite [Finite ι] (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.faces.Finite := by
  classical let _ := Fintype.ofFinite ι; exact Set.toFinite _

/-- If an abstract simplicial complex over a finite vertex type admits an acyclic matching with a
unique critical simplex, then its underlying simplicial precomplex is collapsible. -/
theorem IsAcyclicMatching.collapsible_of_unique_isCritical [Finite ι]
    {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsAcyclicMatching M) (huniq : ∃! α : Finset ι, K.IsCritical M α) :
    K.toPreAbstractSimplicialComplex.Collapsible :=
  PreAbstractSimplicialComplex.IsAcyclicMatching.collapsible_of_unique_isCritical
    (faces_finite_of_finite K) (K.isAcyclicMatching_def M |>.mp hM)
    (by simpa only [isCritical_def] using huniq)

/-- Over a finite vertex type, an abstract simplicial complex is collapsible if and only if it
admits an acyclic discrete Morse matching with a unique critical simplex. -/
theorem collapsible_iff_exists_isAcyclicMatching_unique_isCritical [Finite ι]
    (K : AbstractSimplicialComplex ι) :
    K.toPreAbstractSimplicialComplex.Collapsible ↔
      ∃ M : Set (Finset ι × Finset ι),
        K.IsAcyclicMatching M ∧ ∃! α : Finset ι, K.IsCritical M α := by
  rw [PreAbstractSimplicialComplex.collapsible_iff_exists_isAcyclicMatching_unique_isCritical,
    and_iff_right (faces_finite_of_finite K)]
  simp only [isAcyclicMatching_def, isCritical_def]

/-- For an acyclic matching `M` on an abstract simplicial complex `K` over a finite vertex type
and distinct `M`-critical simplices `α ≠ β`, `.critical β` precedes `.critical α` in the supernode
DAG if and only if there exists a generalised `M`-path starting at `α` and ending at `β`. -/
theorem IsAcyclicMatching.supernodeLt_critical_iff_exists_isGenMorsePath [Finite ι]
    {K : AbstractSimplicialComplex ι} {M : Set (Finset ι × Finset ι)}
    (hM : K.IsAcyclicMatching M) {α β : Finset ι}
    (hα : K.IsCritical M α) (hβ : K.IsCritical M β) (hne : α ≠ β) :
    K.toPreAbstractSimplicialComplex.SupernodeLt M (.critical β) (.critical α) ↔
      ∃ (k : ℕ) (σ : Fin (k + 1) → Finset ι) (τ : Fin k → Finset ι),
        PreAbstractSimplicialComplex.IsGenMorsePath M α σ τ ∧ σ (Fin.last k) = β :=
  PreAbstractSimplicialComplex.IsAcyclicMatching.supernodeLt_critical_iff_exists_isGenMorsePath
    (faces_finite_of_finite K) (K.isAcyclicMatching_def M |>.mp hM)
    ((K.isCritical_def M α).mp hα) ((K.isCritical_def M β).mp hβ) hne

end AbstractSimplicialComplex
