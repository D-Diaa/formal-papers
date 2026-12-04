module

public import Mathlib.Data.Rat.Encodable
public import Mathlib.ModelTheory.Graph
public import Mathlib.ModelTheory.Order
public import TauCeti.ModelTheory.BackAndForth.Karp
public import TauCeti.ModelTheory.Scott.Rank

import PaperLib.ModelTheory.BackAndForth.RelationalBridge
import TauCeti.ModelTheory.Scott.ExtensionPair

/-!
# Ultrahomogeneous Extension Characterizations and Fraïssé's Amalgamation Theorem

This module develops the back-and-forth theory of ultrahomogeneous first-order structures and
establishes Fraïssé's limit existence and amalgamation correspondence across arbitrary universes:

1. **Age Inclusion, Extension Pairs, and Universality**: minimal finitely generated partial
   isomorphisms from age inclusion (`FirstOrder.Language.nonempty_fgEquiv_of_age_subset`), the
   two-way characterization of `L.age N ⊆ L.age M` when `M` is ultrahomogeneous via extension pairs
   and nonempty `L.FGEquiv N M`
   (`FirstOrder.Language.IsUltrahomogeneous.isExtensionPair_and_nonempty_fgEquiv_iff_age_subset`),
   universality and partial-isomorphism extension for countably generated structures
   (`FirstOrder.Language.IsUltrahomogeneous.exists_le_embedding_of_cg_of_age_subset`,
   `FirstOrder.Language.IsUltrahomogeneous.nonempty_embedding_iff_age_subset_of_cg`), potential
   isomorphism of ultrahomogeneous structures of equal age in arbitrary cardinalities
   (`FirstOrder.Language.IsUltrahomogeneous.potentialIso_of_age_eq`), and isomorphism uniqueness for
   countably generated ultrahomogeneous structures of equal age
   (`FirstOrder.Language.IsUltrahomogeneous.nonempty_equiv_iff_age_eq_of_cg`).
2. **Fraïssé's Amalgamation and Limit Existence Theorem**: explicit directed-chain
   construction of the countable Fraïssé limit (`FirstOrder.Language.fraisseLimit`) in any universe
   $w$ over a language with countably many function symbols, its countability, ultrahomogeneity, and
   age (`FirstOrder.Language.instCountableFraisseLimit`,
   `FirstOrder.Language.fraisseLimit_isUltrahomogeneous`,
   `FirstOrder.Language.fraisseLimit_age`, `FirstOrder.Language.isFraisseLimit_fraisseLimit`), the
   equivalence between `IsFraisse K` and existence of a countable Fraïssé limit
   (`FirstOrder.Language.isFraisse_iff_exists_isFraisseLimit`), countable universality of Fraïssé
   limits (`FirstOrder.Language.IsFraisseLimit.nonempty_embedding_iff_age_subset`), and internal
   Scott rank $1$ for relational Fraïssé limits
   (`FirstOrder.Language.IsFraisseLimit.internalScottRank_eq_one`).
3. **Nontrivial Fraïssé Witnesses and Independence of Amalgamation**: positive witness on
   $(\mathbb{Q}, \le)$ in `FirstOrder.Language.order`
   (`FirstOrder.Language.isUltrahomogeneous_rat_order`,
   `FirstOrder.Language.isFraisseLimit_rat_order`, `FirstOrder.Language.isFraisse_age_rat_order`),
   and negative witness on the three-vertex path graph $P_3$ (`FirstOrder.Language.pathThreeGraph`,
   `FirstOrder.Language.PathThreeVertex`) in `FirstOrder.Language.graph`, whose age satisfies
   nonemptiness, finite generation, essential countability, the hereditary property, and the joint
   embedding property, yet fails amalgamation
   (`FirstOrder.Language.not_amalgamation_age_pathThreeVertex`) and is therefore not a Fraïssé class
   (`FirstOrder.Language.not_isFraisse_age_pathThreeVertex`).

## Main declarations

- `FirstOrder.Language.nonempty_fgEquiv_of_age_subset`
- `FirstOrder.Language.IsUltrahomogeneous.isExtensionPair_of_age_subset`
- `FirstOrder.Language.IsExtensionPair.age_subset_of_nonempty_fgEquiv`
- `FirstOrder.Language.IsUltrahomogeneous.isExtensionPair_and_nonempty_fgEquiv_iff_age_subset`
- `FirstOrder.Language.IsUltrahomogeneous.exists_le_embedding_of_cg_of_age_subset`
- `FirstOrder.Language.IsUltrahomogeneous.nonempty_embedding_iff_age_subset_of_cg`
- `FirstOrder.Language.IsUltrahomogeneous.potentialIso_of_age_eq`
- `FirstOrder.Language.IsUltrahomogeneous.infEquivAt_of_age_eq`
- `FirstOrder.Language.IsUltrahomogeneous.infEquivW_of_age_eq`
- `FirstOrder.Language.IsUltrahomogeneous.elementarilyEquivalent_of_age_eq`
- `FirstOrder.Language.IsUltrahomogeneous.nonempty_equiv_iff_age_eq_of_cg`
- `FirstOrder.Language.fraisseLimit`
- `FirstOrder.Language.instCountableFraisseLimit`
- `FirstOrder.Language.fraisseLimit_isUltrahomogeneous`
- `FirstOrder.Language.fraisseLimit_age`
- `FirstOrder.Language.isFraisseLimit_fraisseLimit`
- `FirstOrder.Language.IsFraisse.exists_isFraisseLimit`
- `FirstOrder.Language.isFraisse_iff_exists_isFraisseLimit`
- `FirstOrder.Language.IsFraisseLimit.nonempty_embedding_iff_age_subset`
- `FirstOrder.Language.IsFraisseLimit.internalScottRank_eq_one`
- `FirstOrder.Language.isUltrahomogeneous_rat_order`
- `FirstOrder.Language.isFraisseLimit_rat_order`
- `FirstOrder.Language.isFraisse_age_rat_order`
- `FirstOrder.Language.pathThreeGraph`
- `FirstOrder.Language.PathThreeVertex`
- `FirstOrder.Language.not_amalgamation_age_pathThreeVertex`
- `FirstOrder.Language.not_isFraisse_age_pathThreeVertex`
-/

@[expose] public section

universe u v w w' uκ

open FirstOrder CategoryTheory

namespace FirstOrder.Language

open Structure Substructure

/-! ### Age Inclusion, Extension Pairs, and Universality -/

section AgeAndUniversality

variable {L : Language.{u, v}} {M N : Type w} [L.Structure M] [L.Structure N]

/-- If the age of `N` is contained in the age of `M`, then there exists at least one finitely
generated partial isomorphism between `N` and `M` (induced on the least substructure `⊥`). -/
theorem nonempty_fgEquiv_of_age_subset (h : L.age N ⊆ L.age M) :
    Nonempty (L.FGEquiv N M) := by
  obtain ⟨_, ⟨e⟩⟩ := h (age.fg_substructure fg_bot)
  exact ⟨⟨⟨⊥, e.toHom.range, e.equivRange⟩, fg_bot⟩⟩

/-- If `M` is ultrahomogeneous and `L.age N ⊆ L.age M`, then `(N, M)` is an extension pair. -/
theorem IsUltrahomogeneous.isExtensionPair_of_age_subset (hM : L.IsUltrahomogeneous M)
    (hage : L.age N ⊆ L.age M) : L.IsExtensionPair N M := by
  intro ⟨f, hf⟩ y
  let B : L.Substructure N := f.dom ⊔ closure L {y}
  have hB_fg : B.FG := hf.sup (fg_closure_singleton y)
  have hB_emb : Nonempty (B ↪[L] M) := (hage (age.fg_substructure hB_fg)).2
  obtain ⟨h, hh⟩ := hM.extend_embedding ((fg_iff_structure_fg f.dom).1 hf)
    f.toEmbedding (inclusion (le_sup_left : f.dom ≤ B))
  refine ⟨⟨⟨B, h.toHom.range, h.equivRange⟩, hB_fg⟩,
    subset_closure.trans (le_sup_right : closure L {y} ≤ B) (Set.mem_singleton y),
    ⟨le_sup_left, ?_⟩⟩
  ext x
  simpa using (DFunLike.congr_fun hh x).symm

/-- If `(N, M)` is an extension pair and `L.FGEquiv N M` is nonempty, then `L.age N ⊆ L.age M`. -/
theorem IsExtensionPair.age_subset_of_nonempty_fgEquiv (hNM : L.IsExtensionPair N M)
    (hne : Nonempty (L.FGEquiv N M)) : L.age N ⊆ L.age M := by
  obtain ⟨f₀⟩ := hne
  rintro A ⟨hA_fg, ⟨j⟩⟩
  obtain ⟨g, -, hj_le, -⟩ := FGEquiv.exists_le_and_le_dom_of_fg (T := Set.univ)
    (fun f _ y ↦ let ⟨g', hy, hfg⟩ := hNM f y; ⟨g', Set.mem_univ g', hy, hfg⟩)
    (Set.mem_univ f₀) (hA_fg.range j.toHom)
  exact ⟨hA_fg, ⟨g.1.toEmbedding.comp ((inclusion hj_le).comp j.equivRange.toEmbedding)⟩⟩

/-- When `M` is ultrahomogeneous, `(N, M)` is an extension pair with `L.FGEquiv N M` nonempty if and
only if `L.age N ⊆ L.age M`. -/
theorem IsUltrahomogeneous.isExtensionPair_and_nonempty_fgEquiv_iff_age_subset
    (hM : L.IsUltrahomogeneous M) :
    (L.IsExtensionPair N M ∧ Nonempty (L.FGEquiv N M)) ↔ L.age N ⊆ L.age M :=
  ⟨fun ⟨hNM, hne⟩ ↦ hNM.age_subset_of_nonempty_fgEquiv hne,
    fun hage ↦ ⟨hM.isExtensionPair_of_age_subset hage, nonempty_fgEquiv_of_age_subset hage⟩⟩

/-- If `M` is ultrahomogeneous, `N` is countably generated, and `L.age N ⊆ L.age M`, then every
finitely generated partial isomorphism `g : L.FGEquiv N M` extends to an embedding `N ↪[L] M`. -/
theorem IsUltrahomogeneous.exists_le_embedding_of_cg_of_age_subset
    (hM : L.IsUltrahomogeneous M) (hN : Structure.CG L N) (hage : L.age N ⊆ L.age M)
    (g : L.FGEquiv N M) : ∃ e : N ↪[L] M, g ≤ e.toPartialEquiv :=
  embedding_from_cg hN g (hM.isExtensionPair_of_age_subset hage)

/-- If `M` is ultrahomogeneous and `N` is countably generated, then `N` embeds into `M` if and only
if `L.age N ⊆ L.age M`. -/
theorem IsUltrahomogeneous.nonempty_embedding_iff_age_subset_of_cg
    (hM : L.IsUltrahomogeneous M) (hN : Structure.CG L N) :
    Nonempty (N ↪[L] M) ↔ L.age N ⊆ L.age M := by
  refine ⟨fun ⟨e⟩ ↦ e.age_subset_age, fun hage ↦ ?_⟩
  obtain ⟨g⟩ := nonempty_fgEquiv_of_age_subset hage
  obtain ⟨e, -⟩ := hM.exists_le_embedding_of_cg_of_age_subset hN hage g
  exact ⟨e⟩

/-- Two ultrahomogeneous structures `M` and `N` (of arbitrary cardinalities) with equal ages are
potentially isomorphic. -/
theorem IsUltrahomogeneous.potentialIso_of_age_eq (hM : L.IsUltrahomogeneous M)
    (hN : L.IsUltrahomogeneous N) (hage : L.age M = L.age N) :
    TauCeti.PotentialIso (L := L) M N :=
  IsExtensionPair.potentialIso (hN.isExtensionPair_of_age_subset hage.le)
    (hM.isExtensionPair_of_age_subset hage.ge) (nonempty_fgEquiv_of_age_subset hage.le)

/-- Two ultrahomogeneous `L`-structures (of arbitrary cardinalities) with equal ages satisfy the
same `L_{∞ω}`-sentences at every branching carrier `κ`. -/
theorem IsUltrahomogeneous.infEquivAt_of_age_eq (hM : L.IsUltrahomogeneous M)
    (hN : L.IsUltrahomogeneous N) (hage : L.age M = L.age N) (κ : Type uκ) :
    TauCeti.InfEquivAt (L := L) κ M N :=
  (hM.potentialIso_of_age_eq hN hage).infEquivAt_any κ

/-- Two ultrahomogeneous `L`-structures (of arbitrary cardinalities) with equal ages satisfy
`TauCeti.InfEquivW`. -/
theorem IsUltrahomogeneous.infEquivW_of_age_eq (hM : L.IsUltrahomogeneous M)
    (hN : L.IsUltrahomogeneous N) (hage : L.age M = L.age N) :
    TauCeti.InfEquivW (L := L) M N :=
  potentialIso_iff_infEquivW.mp (hM.potentialIso_of_age_eq hN hage)

/-- Two ultrahomogeneous `L`-structures (of arbitrary cardinalities) with equal ages are
first-order elementarily equivalent. -/
theorem IsUltrahomogeneous.elementarilyEquivalent_of_age_eq (hM : L.IsUltrahomogeneous M)
    (hN : L.IsUltrahomogeneous N) (hage : L.age M = L.age N) : M ≅[L] N :=
  (hM.potentialIso_of_age_eq hN hage).elementarilyEquivalent

/-- Two countably generated ultrahomogeneous structures `M` and `N` are isomorphic if and only if
they have the same age. -/
theorem IsUltrahomogeneous.nonempty_equiv_iff_age_eq_of_cg
    (hM : L.IsUltrahomogeneous M) (hN : L.IsUltrahomogeneous N)
    (hMCG : Structure.CG L M) (hNCG : Structure.CG L N) :
    Nonempty (M ≃[L] N) ↔ L.age M = L.age N :=
  ⟨fun ⟨e⟩ ↦ e.age_eq_age,
    fun hage ↦ (hM.potentialIso_of_age_eq hN hage).nonempty_equiv_of_cg hMCG hNCG⟩

end AgeAndUniversality

/-! ### Fraïssé's Amalgamation and Limit Existence Theorem -/

section FraisseReps

variable {L : Language.{u, v}}

private noncomputable def fraisseRep (K : Set (Bundled.{w} L.Structure)) [hK : IsFraisse K] :
    ℕ → K := by
  have hmem : ∀ q : ℕ → Quotient (equivSetoid (L := L)),
      Set.range q = Quotient.mk' '' K → ∀ n, (q n).out ∈ K := by
    intro q hq n
    obtain ⟨P, hPK, hPq⟩ : q n ∈ Quotient.mk' '' K := hq ▸ Set.mem_range_self n
    have heqv : P ≈ (q n).out :=
      Quotient.exact (hPq.trans (Quotient.out_eq (q n)).symm)
    exact (IsFraisse.is_equiv_invariant heqv).1 hPK
  let ex := hK.is_essentially_countable.exists_eq_range (hK.is_nonempty.image _)
  exact fun n ↦ ⟨(ex.choose n).out, hmem ex.choose ex.choose_spec.symm n⟩

private lemma exists_fraisseRep_equiv (K : Set (Bundled.{w} L.Structure)) [hK : IsFraisse K]
    {A : Bundled.{w} L.Structure} (hAK : A ∈ K) :
    ∃ r : ℕ, Nonempty ((fraisseRep (L := L) K r).1 ≃[L] A) := by
  let ex := hK.is_essentially_countable.exists_eq_range (hK.is_nonempty.image _)
  obtain ⟨r, hr⟩ : Quotient.mk' A ∈ Set.range ex.choose :=
    ex.choose_spec ▸ Set.mem_image_of_mem _ hAK
  exact ⟨r, Quotient.exact ((Quotient.out_eq (ex.choose r)).trans hr)⟩

private abbrev FraisseTask (K : Set (Bundled.{w} L.Structure)) [IsFraisse K]
    (B : Bundled.{w} L.Structure) : Type w :=
  Σ (r s : ℕ),
    ((fraisseRep (L := L) K r).1 ↪[L] (fraisseRep (L := L) K s).1) ×
      ((fraisseRep (L := L) K r).1 ↪[L] B)

private structure StagePrefix (L : Language.{u, v}) (K : Set (Bundled.{w} L.Structure)) :
    Type (max u v (w + 1)) where
  lastObj : K
  entry : ℕ → Σ X : K, X.1 ↪[L] lastObj.1

private abbrev StagePrefix.zero {K : Set (Bundled.{w} L.Structure)} (G₀ : K) : StagePrefix L K where
  lastObj := G₀
  entry _ := ⟨G₀, Embedding.refl L G₀.1⟩

private abbrev StagePrefix.extend {K : Set (Bundled.{w} L.Structure)} (P : StagePrefix L K)
    (k : ℕ) (G_next : K) (step : P.lastObj.1 ↪[L] G_next.1) : StagePrefix L K where
  lastObj := G_next
  entry i :=
    if i ≤ k then
      ⟨(P.entry i).1, step.comp (P.entry i).2⟩
    else
      ⟨G_next, Embedding.refl L G_next.1⟩

private structure StepResult {K : Set (Bundled.{w} L.Structure)} (Gₖ F_next : K) :
    Type (max u v (w + 1)) where
  nextObj : K
  step : Gₖ.1 ↪[L] nextObj.1
  repEmb : F_next.1 ↪[L] nextObj.1

private noncomputable def fraisseStepAux {K : Set (Bundled.{w} L.Structure)} [hK : IsFraisse K]
    (Gₖ F_next X : K) (m : X.1 ↪[L] Gₖ.1) (opt : Option (FraisseTask (L := L) K X.1)) :
    StepResult (L := L) Gₖ F_next :=
  let hjep := hK.jointEmbedding Gₖ.1 Gₖ.2 F_next.1 F_next.2
  let H : K := ⟨hjep.choose, hjep.choose_spec.1⟩
  let j_map : Gₖ.1 ↪[L] H.1 := hjep.choose_spec.2.1.some
  let q_map : F_next.1 ↪[L] H.1 := hjep.choose_spec.2.2.some
  match opt with
  | none => ⟨H, j_map, q_map⟩
  | some ⟨r, s, u, v⟩ =>
    let hamalg := hK.amalgamation (fraisseRep (L := L) K r).1
      (fraisseRep (L := L) K s).1 H.1 u (j_map.comp (m.comp v))
      (fraisseRep (L := L) K r).2 (fraisseRep (L := L) K s).2 H.2
    let Q : K := ⟨hamalg.choose, hamalg.choose_spec.choose_spec.choose_spec.1⟩
    let p_map : H.1 ↪[L] Q.1 := hamalg.choose_spec.choose_spec.choose
    ⟨Q, p_map.comp j_map, p_map.comp q_map⟩

private lemma fraisseStepAux_some {K : Set (Bundled.{w} L.Structure)} [hK : IsFraisse K]
    {Gₖ F_next X : K} {m : X.1 ↪[L] Gₖ.1} {r s : ℕ}
    {u : (fraisseRep (L := L) K r).1 ↪[L] (fraisseRep (L := L) K s).1}
    {v : (fraisseRep (L := L) K r).1 ↪[L] X.1} {res : StepResult (L := L) Gₖ F_next}
    (hres : res = fraisseStepAux (L := L) Gₖ F_next X m (some ⟨r, s, u, v⟩)) :
    ∃ w : (fraisseRep (L := L) K s).1 ↪[L] res.nextObj.1,
      (res.step.comp m).comp v = w.comp u := by
  subst hres
  dsimp only [fraisseStepAux]
  let hjep := hK.jointEmbedding Gₖ.1 Gₖ.2 F_next.1 F_next.2
  let H : K := ⟨hjep.choose, hjep.choose_spec.1⟩
  let j_map : Gₖ.1 ↪[L] H.1 := hjep.choose_spec.2.1.some
  let hamalg := hK.amalgamation (fraisseRep (L := L) K r).1
    (fraisseRep (L := L) K s).1 H.1 u (j_map.comp (m.comp v))
    (fraisseRep (L := L) K r).2 (fraisseRep (L := L) K s).2 H.2
  refine ⟨hamalg.choose_spec.choose, ?_⟩
  have hcomm := hamalg.choose_spec.choose_spec.choose_spec.2
  ext x
  exact (DFunLike.congr_fun hcomm x).symm

end FraisseReps

section FraisseChainHelpers

variable {L : Language.{u, v}} [Countable (Σ l, L.Functions l)]
variable {K : Set (Bundled.{w} L.Structure)} [hK : IsFraisse K]

private instance instCountableFraisseTask (B : K) :
    Countable (FraisseTask (L := L) K B.1) := by
  have hcnt : ∀ X : K, Countable X.1 :=
    fun X ↦ Structure.cg_iff_countable.1 (hK.FG X.1 X.2).cg
  have hemb₁ : ∀ r s : ℕ,
      Countable ((fraisseRep (L := L) K r).1 ↪[L] (fraisseRep (L := L) K s).1) :=
    fun r s ↦ by
      have : Countable (fraisseRep (L := L) K s).1 := hcnt (fraisseRep (L := L) K s)
      exact (hK.FG _ (fraisseRep (L := L) K r).2).countable_embedding _
  have hemb₂ : ∀ r : ℕ, Countable ((fraisseRep (L := L) K r).1 ↪[L] B.1) :=
    fun r ↦ by
      have : Countable B.1 := hcnt B
      exact (hK.FG _ (fraisseRep (L := L) K r).2).countable_embedding _
  exact @instCountableSigma ℕ (fun r ↦ Σ s : ℕ,
    ((fraisseRep (L := L) K r).1 ↪[L] (fraisseRep (L := L) K s).1) ×
      ((fraisseRep (L := L) K r).1 ↪[L] B.1)) _
    fun r ↦ @instCountableSigma ℕ
      (fun s ↦ ((fraisseRep (L := L) K r).1 ↪[L] (fraisseRep (L := L) K s).1) ×
        ((fraisseRep (L := L) K r).1 ↪[L] B.1)) _
      fun s ↦ @instCountableProd _ _ (hemb₁ r s) (hemb₂ r)

@[instance_reducible]
private noncomputable def fraisseTaskEncodable (B : K) :
    Encodable (FraisseTask (L := L) K B.1) :=
  Encodable.ofCountable (FraisseTask (L := L) K B.1)

private noncomputable def fraisseStep (P : StagePrefix L K) (k : ℕ) :
    StepResult (L := L) P.lastObj (fraisseRep (L := L) K (k + 1)) :=
  let e := P.entry (Nat.unpair k).1
  fraisseStepAux P.lastObj (fraisseRep (L := L) K (k + 1)) e.1 e.2
    (@Encodable.decode _ (fraisseTaskEncodable e.1) (Nat.unpair k).2)

end FraisseChainHelpers

section FraisseLimit

variable (L : Language.{u, v}) [Countable (Σ l, L.Functions l)]
variable (K : Set (Bundled.{w} L.Structure))

section WithIsFraisse

variable [hK : IsFraisse K]

private noncomputable abbrev fraisseStage : ℕ → StagePrefix L K :=
  Nat.rec (StagePrefix.zero (fraisseRep (L := L) K 0)) fun k P ↦
    let res := fraisseStep P k
    P.extend k res.nextObj res.step

private noncomputable abbrev fraisseChainObj (k : ℕ) : K :=
  (fraisseStage L K k).lastObj

private noncomputable abbrev fraisseChainStep (k : ℕ) :
    (fraisseChainObj L K k).1 ↪[L] (fraisseChainObj L K (k + 1)).1 :=
  (fraisseStep (fraisseStage L K k) k).step

private noncomputable abbrev fraisseChainMap (i j : ℕ) (hij : i ≤ j) :
    (fraisseChainObj L K i).1 ↪[L] (fraisseChainObj L K j).1 :=
  DirectedSystem.natLERec (fraisseChainStep L K) i j hij

private lemma fraisseChainMap_self (i : ℕ) :
    fraisseChainMap L K i i (le_refl i) = Embedding.refl L _ := by
  ext x
  simp [fraisseChainMap, Nat.leRecOn_self]

private lemma fraisseChainMap_succ (i k : ℕ) (hik : i ≤ k) :
    (fraisseChainStep L K k).comp (fraisseChainMap L K i k hik) =
      fraisseChainMap L K i (k + 1) (hik.trans (Nat.le_succ k)) := by
  ext x
  simp [fraisseChainMap, Nat.leRecOn_succ hik]

private lemma fraisseStage_entry_eq (k i : ℕ) (hik : i ≤ k) :
    (fraisseStage L K k).entry i =
      ⟨fraisseChainObj L K i, fraisseChainMap L K i k hik⟩ := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.1 hik
    exact Sigma.ext rfl (heq_of_eq (fraisseChainMap_self L K 0).symm)
  | succ k ih =>
    rcases hik.eq_or_lt with rfl | hlt
    · have hk : ¬ k + 1 ≤ k := Nat.not_succ_le_self k
      simp only [fraisseStage, StagePrefix.extend, hk, ↓reduceIte]
      exact Sigma.ext rfl (heq_of_eq (fraisseChainMap_self L K (k + 1)).symm)
    · have hik' : i ≤ k := Nat.lt_succ_iff.1 hlt
      simp only [fraisseStage, StagePrefix.extend, hik', ↓reduceIte]
      rw [ih hik']
      exact Sigma.ext rfl (heq_of_eq (fraisseChainMap_succ L K i k hik'))

private lemma fraisseRep_nonempty_emb (r : ℕ) :
    Nonempty ((fraisseRep (L := L) K r).1 ↪[L] (fraisseChainObj L K r).1) := by
  rcases r with - | k
  · exact ⟨Embedding.refl L _⟩
  · exact ⟨(fraisseStep (fraisseStage L K k) k).repEmb⟩

private lemma fraisseTask_scheduled (i r s : ℕ)
    (u : (fraisseRep (L := L) K r).1 ↪[L] (fraisseRep (L := L) K s).1)
    (v : (fraisseRep (L := L) K r).1 ↪[L] (fraisseChainObj L K i).1) :
    ∃ (k : ℕ) (hik : i ≤ k + 1)
      (w : (fraisseRep (L := L) K s).1 ↪[L] (fraisseChainObj L K (k + 1)).1),
      (fraisseChainMap L K i (k + 1) hik).comp v = w.comp u := by
  let task : FraisseTask (L := L) K (fraisseChainObj L K i).1 := ⟨r, s, u, v⟩
  let t : ℕ := @Encodable.encode _ (fraisseTaskEncodable (fraisseChainObj L K i)) task
  let k : ℕ := Nat.pair i t
  have hpair : Nat.unpair k = (i, t) := Nat.unpair_pair i t
  have hik₀ : i ≤ k := by
    have h1 : (Nat.unpair k).1 = i := congrArg Prod.fst hpair
    exact h1 ▸ Nat.unpair_left_le k
  have hik : i ≤ k + 1 := hik₀.trans (Nat.le_succ k)
  refine ⟨k, hik, ?_⟩
  have hentry : (fraisseStage L K k).entry (Nat.unpair k).1 =
      ⟨fraisseChainObj L K i, fraisseChainMap L K i k hik₀⟩ := by
    rw [congrArg Prod.fst hpair]
    exact fraisseStage_entry_eq L K k i hik₀
  have hstep_eq : fraisseStep (fraisseStage L K k) k =
      fraisseStepAux (fraisseChainObj L K k) (fraisseRep (L := L) K (k + 1))
        (fraisseChainObj L K i) (fraisseChainMap L K i k hik₀)
        (some ⟨r, s, u, v⟩) := by
    dsimp only [fraisseStep]
    rw [hentry, congrArg Prod.snd hpair]
    dsimp only
    rw [@Encodable.encodek _ (fraisseTaskEncodable (fraisseChainObj L K i)) task]
  obtain ⟨w, hw⟩ := fraisseStepAux_some hstep_eq
  refine ⟨w, ?_⟩
  rw [← fraisseChainMap_succ L K i k hik₀]
  exact hw

private noncomputable def fraisseDirectLimit : Bundled.{w} L.Structure :=
  Bundled.of (@DirectLimit L ℕ _ (fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w)) _
    (fraisseChainMap L K) _ _)

/-- The canonical countable Fraïssé limit of a Fraïssé class `K` in universe `w`, constructed as
the directed colimit of an amalgamation chain scheduling all extension tasks. -/
@[no_expose]
noncomputable def fraisseLimit : Bundled.{w} L.Structure :=
  fraisseDirectLimit L K

variable {L K}

private lemma fraisseLimit_cg : Structure.CG L (fraisseLimit L K) :=
  DirectLimit.cg (fraisseChainMap L K) fun n ↦ (hK.FG _ (fraisseChainObj L K n).2).cg

/-- The canonical Fraïssé limit `fraisseLimit L K` is countable. -/
instance instCountableFraisseLimit : Countable (fraisseLimit L K) :=
  Structure.cg_iff_countable.1 fraisseLimit_cg

/-- The age of `fraisseLimit L K` equals `K`. -/
@[simp]
theorem fraisseLimit_age : L.age (fraisseLimit L K) = K := by
  refine (age_directLimit (fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w))
    (fraisseChainMap L K)).trans (Set.Subset.antisymm ?_ ?_)
  · exact Set.iUnion_subset fun n N hN ↦
      hK.hereditary (fraisseChainObj L K n).1 (fraisseChainObj L K n).2 hN
  · intro A hAK
    obtain ⟨r, ⟨α⟩⟩ := exists_fraisseRep_equiv K hAK
    obtain ⟨eᵣ⟩ := fraisseRep_nonempty_emb L K r
    exact Set.mem_iUnion_of_mem r ⟨hK.FG A hAK, ⟨eᵣ.comp α.symm.toEmbedding⟩⟩

private lemma fraisseLimit_exists_stage_factor {A : Type w} [L.Structure A]
    (hA : Structure.FG L A) (f : A ↪[L] fraisseLimit L K) :
    ∃ (i : ℕ) (v : A ↪[L] (fraisseChainObj L K i).1),
      (DirectLimit.of L ℕ (fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w))
        (fraisseChainMap L K) i).comp v = f := by
  classical
  let f' : A ↪[L] @DirectLimit L ℕ _ (fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w)) _
      (fraisseChainMap L K) _ _ := f
  have hf_fg : f'.toHom.range.FG := hA.range f'.toHom
  obtain ⟨i, T, hT⟩ := DirectLimit.exists_fg_substructure_in_Sigma f'.toHom.range hf_fg
  let η : (fraisseChainObj L K i).1 ↪[L] fraisseLimit L K :=
    DirectLimit.of L ℕ (fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w))
      (fraisseChainMap L K) i
  have hrange : f.toHom.range ≤ η.toHom.range := by
    intro x hx
    change x ∈ f'.toHom.range at hx
    rw [← hT] at hx
    exact Hom.map_le_range hx
  let v₀ : A ↪[L] η.toHom.range := (inclusion hrange).comp f.equivRange.toEmbedding
  refine ⟨i, η.equivRange.symm.toEmbedding.comp v₀, ?_⟩
  ext a
  have h1 : η.equivRange (η.equivRange.symm (v₀ a)) = v₀ a :=
    η.equivRange.apply_symm_apply (v₀ a)
  exact congrArg Subtype.val h1

/-- The canonical Fraïssé limit `fraisseLimit L K` is ultrahomogeneous. -/
theorem fraisseLimit_isUltrahomogeneous : L.IsUltrahomogeneous (fraisseLimit L K) := by
  rw [isUltrahomogeneous_iff_IsExtensionPair fraisseLimit_cg,
    isExtensionPair_iff_exists_embedding_closure_singleton_sup]
  intro A hA_fg f m
  let B : L.Substructure (fraisseLimit L K) := closure L {m} ⊔ A
  have hB_fg : B.FG := (fg_closure_singleton m).sup hA_fg
  have hAK : Bundled.mk A ∈ K := by
    have hmem : Bundled.mk A ∈ L.age (fraisseLimit L K) := age.fg_substructure hA_fg
    rwa [fraisseLimit_age] at hmem
  have hBK : Bundled.mk B ∈ K := by
    have hmem : Bundled.mk B ∈ L.age (fraisseLimit L K) := age.fg_substructure hB_fg
    rwa [fraisseLimit_age] at hmem
  obtain ⟨r, ⟨α⟩⟩ := exists_fraisseRep_equiv K hAK
  obtain ⟨s, ⟨β⟩⟩ := exists_fraisseRep_equiv K hBK
  have hFr_fg : Structure.FG L (fraisseRep (L := L) K r).1 :=
    hK.FG _ (fraisseRep (L := L) K r).2
  obtain ⟨i, v, hv⟩ := fraisseLimit_exists_stage_factor hFr_fg (f.comp α.toEmbedding)
  let ιAB : A ↪[L] B := inclusion le_sup_right
  let u : (fraisseRep (L := L) K r).1 ↪[L] (fraisseRep (L := L) K s).1 :=
    β.symm.toEmbedding.comp (ιAB.comp α.toEmbedding)
  obtain ⟨k, hik, w, hw⟩ := fraisseTask_scheduled L K i r s u v
  let η_i : (fraisseChainObj L K i).1 ↪[L] fraisseLimit L K :=
    DirectLimit.of L ℕ (fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w))
      (fraisseChainMap L K) i
  let η_next : (fraisseChainObj L K (k + 1)).1 ↪[L] fraisseLimit L K :=
    DirectLimit.of L ℕ (fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w))
      (fraisseChainMap L K) (k + 1)
  refine ⟨η_next.comp (w.comp β.symm.toEmbedding), ?_⟩
  ext x
  let x₀ := α.symm x
  have hx : α x₀ = x := α.apply_symm_apply x
  rw [← hx]
  have h1 : f (α x₀) = η_i (v x₀) := (DFunLike.congr_fun hv x₀).symm
  have h2 : η_i (v x₀) = η_next (fraisseChainMap L K i (k + 1) hik (v x₀)) :=
    (DirectLimit.of_f (G := fun n : ℕ ↦ ((fraisseChainObj L K n).1 : Type w))
      (f := fraisseChainMap L K) (i := i) (j := k + 1) (hij := hik) (x := v x₀)).symm
  have h3 : η_next (fraisseChainMap L K i (k + 1) hik (v x₀)) = η_next (w (u x₀)) :=
    congrArg η_next (DFunLike.congr_fun hw x₀)
  exact h1.trans (h2.trans h3)

/-- `fraisseLimit L K` is a Fraïssé limit of `K`. -/
theorem isFraisseLimit_fraisseLimit : IsFraisseLimit K (fraisseLimit L K) :=
  ⟨fraisseLimit_isUltrahomogeneous, fraisseLimit_age⟩

end WithIsFraisse

variable {L K}

/-- Every Fraïssé class `K` in universe `w` over a language with countably many function symbols
admits a countable Fraïssé limit in universe `w`. -/
theorem IsFraisse.exists_isFraisseLimit (hK : IsFraisse K) :
    ∃ (M : Bundled.{w} L.Structure) (_ : Countable M), IsFraisseLimit K M :=
  ⟨fraisseLimit L K, instCountableFraisseLimit, isFraisseLimit_fraisseLimit⟩

/-- Over a language with countably many function symbols, a class `K` of structures in universe `w`
is a Fraïssé class if and only if it admits a countable Fraïssé limit in universe `w`. -/
theorem isFraisse_iff_exists_isFraisseLimit :
    IsFraisse K ↔ ∃ (M : Bundled.{w} L.Structure) (_ : Countable M), IsFraisseLimit K M :=
  ⟨fun hK ↦ hK.exists_isFraisseLimit, fun ⟨_, _, hM⟩ ↦ hM.isFraisse⟩

/-- A countable structure `N` in universe `w` embeds into a countable Fraïssé limit `M` of `K` if
and only if `L.age N ⊆ K`. -/
theorem IsFraisseLimit.nonempty_embedding_iff_age_subset {M : Type w} [L.Structure M]
    [Countable M] (hM : IsFraisseLimit K M) {N : Type w} [L.Structure N] [Countable N] :
    Nonempty (N ↪[L] M) ↔ L.age N ⊆ K := by
  rw [← hM.age]
  exact hM.ultrahomogeneous.nonempty_embedding_iff_age_subset_of_cg Structure.cg_of_countable

end FraisseLimit

section RelationalFraisseLimit

variable {L : Language.{u, v}} [L.IsRelational] {K : Set (Bundled.{w} L.Structure)}

/-- Every countable Fraïssé limit over a relational language has internal Scott rank `1`. -/
theorem IsFraisseLimit.internalScottRank_eq_one {M : Type w} [L.Structure M] [Countable M]
    (hM : IsFraisseLimit K M) :
    TauCeti.internalScottRank (L := L) M = 1 :=
  ((isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).1
    hM.ultrahomogeneous).internalScottRank_eq_one

end RelationalFraisseLimit

/-! ### Nontrivial Fraïssé Witnesses and Independence of Amalgamation -/

section Witnesses

attribute [local instance] Language.orderStructure

private instance instOrderedStructureRat : Language.order.OrderedStructure ℚ where
  relMap_leSymb _ := Iff.rfl

/-- The rational linear order `(ℚ, ≤)` is ultrahomogeneous in `FirstOrder.Language.order`. -/
theorem isUltrahomogeneous_rat_order : Language.order.IsUltrahomogeneous ℚ :=
  (isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable).2 (dlo_isExtensionPair ℚ ℚ)

/-- The rational linear order `(ℚ, ≤)` is a Fraïssé limit of its age in
`FirstOrder.Language.order`. -/
theorem isFraisseLimit_rat_order : Language.IsFraisseLimit (Language.order.age ℚ) ℚ :=
  ⟨isUltrahomogeneous_rat_order, rfl⟩

/-- The age of `(ℚ, ≤)` in `FirstOrder.Language.order` is a Fraïssé class. -/
theorem isFraisse_age_rat_order : Language.IsFraisse (Language.order.age ℚ) :=
  isFraisseLimit_rat_order.isFraisse

/-- The three-vertex path graph $P_3$ on `Fin 3` with edges $0 \sim 1$ and $1 \sim 2$. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by omega⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Adjacency characterization for the three-vertex path graph `pathThreeGraph`. -/
@[simp, grind =]
theorem pathThreeGraph_adj_iff (u v : Fin 3) :
    pathThreeGraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) :=
  Iff.rfl

/-- Dedicated vertex carrier for the three-vertex path graph $P_3$, equipped with its canonical
`FirstOrder.Language.graph.Structure`. -/
@[ext]
structure PathThreeVertex where
  /-- Underlying vertex index in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace PathThreeVertex

/-- Canonical equivalence between `PathThreeVertex` and `Fin 3`. -/
@[simps]
def equivFin : PathThreeVertex ≃ Fin 3 where
  toFun := PathThreeVertex.val
  invFun := PathThreeVertex.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- `PathThreeVertex` is a finite three-element type. -/
instance instFintype : Fintype PathThreeVertex :=
  Fintype.ofEquiv (Fin 3) equivFin.symm

/-- `PathThreeVertex` is nontrivial (witnessed by distinct vertices `0` and `1`). -/
instance instNontrivial : Nontrivial PathThreeVertex :=
  ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ by cases h⟩⟩

end PathThreeVertex

/-- The simple graph structure on `PathThreeVertex` induced from `pathThreeGraph`. -/
def pathThreeVertexGraph : SimpleGraph PathThreeVertex where
  Adj u v := pathThreeGraph.Adj u.val v.val
  symm := ⟨fun _ _ h ↦ pathThreeGraph.symm.symm _ _ h⟩
  loopless := ⟨fun u h ↦ pathThreeGraph.loopless.irrefl u.val h⟩

/-- Adjacency characterization for `pathThreeVertexGraph` on `PathThreeVertex`. -/
@[simp, grind =]
theorem pathThreeVertexGraph_adj_iff (u v : PathThreeVertex) :
    pathThreeVertexGraph.Adj u v ↔
      (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
        (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) :=
  Iff.rfl

namespace PathThreeVertex

/-- Canonical `FirstOrder.Language.graph` structure on `PathThreeVertex` given by $P_3$. -/
instance instGraphStructure : Language.graph.Structure PathThreeVertex :=
  pathThreeVertexGraph.structure

/-- Graph adjacency relation `Language.adj` on `PathThreeVertex` agrees with
`pathThreeVertexGraph.Adj`. -/
@[grind =]
theorem relMap_adj_iff (u v : PathThreeVertex) :
    RelMap Language.adj ![u, v] ↔ pathThreeVertexGraph.Adj u v :=
  Iff.rfl

end PathThreeVertex

/-- The age of $P_3$ in `FirstOrder.Language.graph` is nonempty. -/
theorem nonempty_age_pathThreeVertex : (Language.graph.age PathThreeVertex).Nonempty :=
  age.nonempty PathThreeVertex

/-- Every member of the age of $P_3$ in `FirstOrder.Language.graph` is finitely generated. -/
theorem fg_age_pathThreeVertex (M : Bundled.{0} Language.graph.Structure)
    (hM : M ∈ Language.graph.age PathThreeVertex) : Structure.FG Language.graph M :=
  hM.1

/-- The age of $P_3$ in `FirstOrder.Language.graph` has countably many isomorphism classes. -/
theorem countable_quotient_age_pathThreeVertex :
    (Quotient.mk' '' Language.graph.age PathThreeVertex).Countable :=
  age.countable_quotient PathThreeVertex

/-- The age of $P_3$ in `FirstOrder.Language.graph` satisfies the hereditary property. -/
theorem hereditary_age_pathThreeVertex :
    Language.Hereditary (Language.graph.age PathThreeVertex) :=
  age.hereditary PathThreeVertex

/-- The age of $P_3$ in `FirstOrder.Language.graph` satisfies the joint embedding property. -/
theorem jointEmbedding_age_pathThreeVertex :
    Language.JointEmbedding (Language.graph.age PathThreeVertex) :=
  age.jointEmbedding PathThreeVertex

private lemma mem_closure_zero_eq (x : PathThreeVertex)
    (hx : x ∈ closure Language.graph ({⟨0⟩} : Set PathThreeVertex)) : x = ⟨0⟩ := by
  have hx' : x ∈ (closure Language.graph ({⟨0⟩} : Set PathThreeVertex) : Set PathThreeVertex) := hx
  rw [closure_eq_of_isRelational Language.graph ({⟨0⟩} : Set PathThreeVertex)] at hx'
  exact Set.mem_singleton_iff.1 hx'

private def singleVertexEmb (target : PathThreeVertex) :
    (closure Language.graph ({⟨0⟩} : Set PathThreeVertex)) ↪[Language.graph] PathThreeVertex where
  toFun _ := target
  inj' x y _ :=
    Subtype.ext ((mem_closure_zero_eq x.1 x.2).trans (mem_closure_zero_eq y.1 y.2).symm)
  map_fun' f := isEmptyElim f
  map_rel' {n} r xs := by
    cases r
    have h0 : ¬ pathThreeVertexGraph.Adj (xs 0).1 (xs 1).1 := by
      rw [mem_closure_zero_eq (xs 0).1 (xs 0).2, mem_closure_zero_eq (xs 1).1 (xs 1).2]
      exact pathThreeVertexGraph.loopless.irrefl ⟨0⟩
    have ht : ¬ pathThreeVertexGraph.Adj target target :=
      pathThreeVertexGraph.loopless.irrefl target
    change pathThreeVertexGraph.Adj target target ↔
      pathThreeVertexGraph.Adj (xs 0).1 (xs 1).1
    exact iff_of_false ht h0

private lemma eq_one_of_adj_zero {w : PathThreeVertex}
    (h : pathThreeVertexGraph.Adj ⟨0⟩ w) : w = ⟨1⟩ := by
  ext
  rcases h with ⟨-, hw⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · exact congrArg Fin.val hw
  · cases h0
  · cases h0
  · cases h0

/-- The age of the three-vertex path graph $P_3$ fails the amalgamation property (identifying the
leaf `0` of one copy of $P_3$ with the degree-$2$ midpoint `1` of another cannot be amalgamated
inside any subgraph of $P_3$). -/
theorem not_amalgamation_age_pathThreeVertex :
    ¬ Language.Amalgamation (Language.graph.age PathThreeVertex) := by
  intro hamalg
  let A_sub : Language.graph.Substructure PathThreeVertex :=
    closure Language.graph ({⟨0⟩} : Set PathThreeVertex)
  let A : Bundled.{0} Language.graph.Structure := Bundled.of A_sub
  let P : Bundled.{0} Language.graph.Structure := Bundled.of PathThreeVertex
  have hAK : A ∈ Language.graph.age PathThreeVertex :=
    age.fg_substructure (fg_closure_singleton (⟨0⟩ : PathThreeVertex))
  have hPK : P ∈ Language.graph.age PathThreeVertex :=
    ⟨@Structure.FG.of_finite Language.graph PathThreeVertex _ inferInstance,
      ⟨Embedding.refl Language.graph PathThreeVertex⟩⟩
  let u₀ : A ↪[Language.graph] P := singleVertexEmb ⟨0⟩
  let u₁ : A ↪[Language.graph] P := singleVertexEmb ⟨1⟩
  obtain ⟨Q, g₀, g₁, ⟨_, ⟨q⟩⟩, hcomm⟩ := hamalg A P P u₀ u₁ hAK hPK hPK
  let h₀ : PathThreeVertex ↪[Language.graph] PathThreeVertex := q.comp g₀
  let h₁ : PathThreeVertex ↪[Language.graph] PathThreeVertex := q.comp g₁
  let a₀ : A_sub := ⟨⟨0⟩, subset_closure (Set.mem_singleton (⟨0⟩ : PathThreeVertex))⟩
  have heq01 : h₀ ⟨0⟩ = h₁ ⟨1⟩ := congrArg q (DFunLike.congr_fun hcomm a₀)
  have hbij₀ : Function.Bijective h₀ := Finite.injective_iff_bijective.1 h₀.injective
  have hadj₁_0 : pathThreeVertexGraph.Adj (h₁ ⟨1⟩) (h₁ ⟨0⟩) := by
    have hadj : pathThreeVertexGraph.Adj ⟨1⟩ ⟨0⟩ := by simp
    exact (h₁.map_rel Language.adj ![⟨1⟩, ⟨0⟩]).2 hadj
  have hadj₁_2 : pathThreeVertexGraph.Adj (h₁ ⟨1⟩) (h₁ ⟨2⟩) := by
    have hadj : pathThreeVertexGraph.Adj ⟨1⟩ ⟨2⟩ := by simp
    exact (h₁.map_rel Language.adj ![⟨1⟩, ⟨2⟩]).2 hadj
  obtain ⟨w₀, hw₀⟩ := hbij₀.2 (h₁ ⟨0⟩)
  obtain ⟨w₂, hw₂⟩ := hbij₀.2 (h₁ ⟨2⟩)
  have hw₀_adj : pathThreeVertexGraph.Adj ⟨0⟩ w₀ := by
    apply (h₀.map_rel Language.adj ![⟨0⟩, w₀]).1
    change pathThreeVertexGraph.Adj (h₀ ⟨0⟩) (h₀ w₀)
    rwa [heq01, hw₀]
  have hw₂_adj : pathThreeVertexGraph.Adj ⟨0⟩ w₂ := by
    apply (h₀.map_rel Language.adj ![⟨0⟩, w₂]).1
    change pathThreeVertexGraph.Adj (h₀ ⟨0⟩) (h₀ w₂)
    rwa [heq01, hw₂]
  have hw₀_eq : w₀ = ⟨1⟩ := eq_one_of_adj_zero hw₀_adj
  have hw₂_eq : w₂ = ⟨1⟩ := eq_one_of_adj_zero hw₂_adj
  have h02 : (⟨0⟩ : PathThreeVertex) = ⟨2⟩ := by
    apply h₁.injective
    rw [← hw₀, ← hw₂, hw₀_eq, hw₂_eq]
  cases h02

/-- The age of the three-vertex path graph $P_3$ is not a Fraïssé class, demonstrating the
independence of the amalgamation property from the remaining Fraïssé axioms. -/
theorem not_isFraisse_age_pathThreeVertex :
    ¬ Language.IsFraisse (Language.graph.age PathThreeVertex) :=
  fun h ↦ not_amalgamation_age_pathThreeVertex h.amalgamation

end Witnesses

end FirstOrder.Language
