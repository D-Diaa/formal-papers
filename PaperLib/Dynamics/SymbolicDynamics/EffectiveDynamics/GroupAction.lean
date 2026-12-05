module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Topology.Category.InverseLimit
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Effective Word Problems, Continuous Group Actions, Subshift Bridges, and Inverse Limits

Foundations for effective dynamical systems over countable and finitely generated groups:
word problems for generating families, the Mal'cev--Rabin characterization and computable
categoricity for finitely generated computable groups, continuous group-action morphisms,
topological factor maps and conjugacies, the left-shift action and Curtis--Hedlund--Lyndon
bridge on `MulSubshift A G`, orbit shifts on `G × ℕ → Bool`, pullback and descent of subshifts
along surjective group homomorphisms, and sequential inverse limits of continuous group actions.

## Main declarations

- Word problems & computable categoricity (`PaperLib.Group`): `PaperLib.Group.wordProblem`,
  `PaperLib.Group.HasDecidableWordProblemSeq`, `PaperLib.Group.HasDecidableWordProblem`,
  `PaperLib.Group.hasDecidableWordProblemSeq_iff_exists_isComputableGroup`,
  `PaperLib.Group.computable_id_of_isComputableGroup_gen`,
  `PaperLib.Group.computable_id_of_isComputableGroup_fg`,
  `PaperLib.Group.hasDecidableWordProblem_iff_exists_isComputableGroup`,
  `PaperLib.Group.hasDecidableWordProblem_iff_forall_gen`,
  `PaperLib.Group.hasDecidableWordProblem_freeGroup_fin`,
  `PaperLib.Group.hasDecidableWordProblem_int`,
  `PaperLib.Group.hasDecidableWordProblem_of_finite`.
- Continuous group actions (`PaperLib.Dynamics`): `PaperLib.Dynamics.IsGroupMorphism`,
  `PaperLib.Dynamics.IsTopologicalFactorMap`, `PaperLib.Dynamics.IsTopologicalFactorOf`,
  `PaperLib.Dynamics.IsTopologicallyConjugateGroup`.
- Left-shift subshifts, Curtis--Hedlund--Lyndon bridge, orbit shifts, pullback & descent:
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.instMulAction`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.instContinuousConstSMul`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.smul_apply`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.isGroupMorphism_iff_isMorphism`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.isTopologicalFactorMap_iff_isFactorMap`,
- `PaperLib.SymbolicDynamics.FullShift.MulSubshift.isTopologicallyConjugateGroup_iff_nonempty_equiv`
  and `PaperLib.SymbolicDynamics.FullShift.MulSubshift.exists_localRule_of_isGroupMorphism`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.countable_morphisms`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.countable_factorMaps`,
  `PaperLib.Dynamics.leftShiftOrbit`, `PaperLib.Dynamics.curryOrbitHomeomorph`,
  `PaperLib.Dynamics.orbitMulSubshift`, `PaperLib.Dynamics.orbitMulSubshiftHomeomorph`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullback`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullbackHomeomorph`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullbackHomeomorph_smul`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullback_ker_trivial`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.descend`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullback_descend`,
  `PaperLib.SymbolicDynamics.FullShift.MulSubshift.descend_pullback`.
- Sequential inverse limits of continuous group actions (`PaperLib.Dynamics`):
  `PaperLib.Dynamics.GroupInverseSeq`, `PaperLib.Dynamics.GroupInverseSeq.Limit`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.equiv`, `PaperLib.Dynamics.GroupInverseSeq.Limit.proj`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.lift`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.instMulAction`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.instContinuousConstSMul`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.isGroupMorphism_proj`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.isTopologicalFactorMap_proj`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.compactSpace_of_compact_t2`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.nonempty_of_nonempty`,
  `PaperLib.Dynamics.GroupInverseSeq.const`,
  `PaperLib.Dynamics.GroupInverseSeq.isTopologicallyConjugateGroup_const`,
  `PaperLib.Dynamics.GroupInverseSeq.Limit.homeomorphOfLevelwise`,
  `PaperLib.Dynamics.GroupInverseSeq.isTopologicallyConjugateGroup_of_levelwise`.

## References

- M. O. Rabin, *Computable algebra, general theory and theory of computable fields*,
  Transactions of the American Mathematical Society, 1960.
  DOI: 10.1090/s0002-9947-1960-0113807-4.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag, Berlin, 2001.
  DOI: 10.1007/978-3-642-61896-3.
- M. Hochman, *On the dynamics and recursive properties of multidimensional symbolic systems*,
  Inventiones mathematicae, 2008. DOI: 10.1007/s00222-008-0161-7.
- T. Ceccherini-Silberstein and M. Coornaert, *Cellular Automata and Groups*, Springer-Verlag,
  Berlin, 2010. DOI: 10.1007/978-3-642-14034-1.
- S. Barbieri, M. Sablik, and V. Salo, *Soficity of free extensions of effective subshifts*,
  Discrete and Continuous Dynamical Systems, 2024. DOI: 10.3934/dcds.2024125.
- S. Barbieri and L. Poirier, *A remark on inverse limits of effective subshifts*,
  arXiv:2506.00183, 2025. DOI: 10.48550/arxiv.2506.00183.
-/

public section

namespace PaperLib

universe u v w

/-! ### Word Problems and Computable Categoricity for Groups -/

namespace Group

section WordProblemDefs
variable {I G : Type*} [Group G]

/-- The word problem of `G` with respect to `gen : I → G`, consisting of words in `FreeGroup I`
evaluating to `1 : G` under `FreeGroup.lift gen`. -/
def wordProblem (gen : I → G) : Set (FreeGroup I) := { w | FreeGroup.lift gen w = 1 }

/-- Definitional unfolding of `PaperLib.Group.wordProblem`. -/
theorem wordProblem_def (gen : I → G) : wordProblem gen = { w | FreeGroup.lift gen w = 1 } := by
  rfl

@[simp, grind =] theorem mem_wordProblem_iff {gen : I → G} {w : FreeGroup I} :
    w ∈ wordProblem gen ↔ FreeGroup.lift gen w = 1 := by rfl

/-- A generating family `gen : I → G` indexed by `[Primcodable I]` has **decidable word problem**
when membership in `wordProblem gen` is a computable predicate on `FreeGroup I`. -/
def HasDecidableWordProblemSeq [Primcodable I] (gen : I → G) : Prop :=
  ComputablePred (· ∈ wordProblem gen)

/-- Definitional unfolding of `PaperLib.Group.HasDecidableWordProblemSeq`. -/
theorem hasDecidableWordProblemSeq_def [Primcodable I] (gen : I → G) :
    HasDecidableWordProblemSeq gen = ComputablePred (· ∈ wordProblem gen) := by rfl

@[simp, grind =] theorem hasDecidableWordProblemSeq_iff [Primcodable I] {gen : I → G} :
    HasDecidableWordProblemSeq gen ↔ ComputablePred (· ∈ wordProblem gen) := by rfl

variable (G)
/-- A group `G` has **decidable word problem** if it admits a finite generating family
`gen : Fin k → G` whose word problem `wordProblem gen` is decidable. -/
def HasDecidableWordProblem : Prop :=
  ∃ (k : ℕ) (gen : Fin k → G),
    Subgroup.closure (Set.range gen) = ⊤ ∧ HasDecidableWordProblemSeq gen

/-- Definitional unfolding of `PaperLib.Group.HasDecidableWordProblem`. -/
theorem hasDecidableWordProblem_def : HasDecidableWordProblem G =
    ∃ (k : ℕ) (gen : Fin k → G),
      Subgroup.closure (Set.range gen) = ⊤ ∧ HasDecidableWordProblemSeq gen := by rfl

/-- Existential characterization of `PaperLib.Group.HasDecidableWordProblem`. -/
theorem hasDecidableWordProblem_iff : HasDecidableWordProblem G ↔
    ∃ (k : ℕ) (gen : Fin k → G),
      Subgroup.closure (Set.range gen) = ⊤ ∧ HasDecidableWordProblemSeq gen := by rfl
end WordProblemDefs

section WordProblemCategoricity

private lemma range_freeGroupLift_eq_closure {I G : Type*} [Group G] (gen : I → G) :
    (FreeGroup.lift gen).range = Subgroup.closure (Set.range gen) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    refine FreeGroup.induction_on w (Subgroup.one_mem _)
      (fun i ↦ Subgroup.subset_closure ⟨i, (FreeGroup.lift_apply_of (x := i)).symm⟩)
      (fun _ hi ↦ by rw [map_inv]; exact Subgroup.inv_mem _ hi)
      (fun _ _ hx hy ↦ by rw [map_mul]; exact Subgroup.mul_mem _ hx hy)
  · rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩; exact ⟨FreeGroup.of i, FreeGroup.lift_apply_of⟩

private lemma surjective_freeGroupLift_of_closure_eq_top {I G : Type*} [Group G] {gen : I → G}
    (hgen : Subgroup.closure (Set.range gen) = ⊤) : Function.Surjective (FreeGroup.lift gen) := by
  rw [← MonoidHom.range_eq_top, range_freeGroupLift_eq_closure, hgen]

private lemma exists_fin_gen_of_fg {G : Type*} [Group G] [_root_.Group.FG G] :
    ∃ (k : ℕ) (gen : Fin k → G), Subgroup.closure (Set.range gen) = ⊤ := by
  obtain ⟨_, S, rfl, hS⟩ := _root_.Group.fg_iff'.mp ‹_root_.Group.FG G›
  refine ⟨S.card, fun i ↦ (S.equivFin.symm i).1, ?_⟩
  have hrange : Set.range (fun i : Fin S.card ↦ (S.equivFin.symm i).1) = (S : Set G) := by
    ext g; simp only [Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (S.equivFin.symm i).2, fun hg ↦ ⟨S.equivFin ⟨g, hg⟩, by simp⟩⟩
  rw [hrange, hS]

/-- **Mal'cev--Rabin Generating-Family Word Problem Theorem**: for a generating family
`gen : I → G` indexed by `[Primcodable I]`, `wordProblem gen` is decidable if and only if `G`
admits a `Primcodable` encoding making `G` a computable group and `gen` computable. -/
theorem hasDecidableWordProblemSeq_iff_exists_isComputableGroup {I G : Type*} [Primcodable I]
    [Group G] {gen : I → G} (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    HasDecidableWordProblemSeq gen ↔
      ∃ (_ : Primcodable G), IsComputableGroup G ∧ Computable gen := by
  constructor
  · intro hwp
    let φ : FreeGroup I →* G := FreeGroup.lift gen
    have hsurj : Function.Surjective φ := surjective_freeGroupLift_of_closure_eq_top hgen
    have hker : ComputablePred (· ∈ φ.ker) :=
      hwp.of_eq fun w ↦ by simp [φ, MonoidHom.mem_ker]
    let instPQ : Primcodable (FreeGroup I ⧸ φ.ker) := φ.ker.malcevPrimcodable hker
    have _ : @IsComputableGroup (FreeGroup I ⧸ φ.ker) instPQ _ :=
      φ.ker.isComputableGroup_quotient hker
    have hmk : @Computable _ _ _ instPQ (QuotientGroup.mk' φ.ker) :=
      φ.ker.computable_mk'_malcevPrimcodable hker
    let e : (FreeGroup I ⧸ φ.ker) ≃* G := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
    let instPG : Primcodable G := Primcodable.ofEquiv (FreeGroup I ⧸ φ.ker) e.symm.toEquiv
    have he : @Computable _ _ instPQ instPG e :=
      (@Primrec.of_equiv_symm (FreeGroup I ⧸ φ.ker) instPQ G e.symm.toEquiv).to_comp
    have hCG : @IsComputableGroup G instPG _ := e.isComputableGroup he
    have hcgen : @Computable I G _ instPG gen :=
      (he.comp (hmk.comp FreeGroup.computable_of)).of_eq fun i ↦ by
        change φ (FreeGroup.of i) = gen i; exact FreeGroup.lift_apply_of
    exact ⟨instPG, hCG, hcgen⟩
  · rintro ⟨instPG, _, hcgen⟩
    have hlift : @Computable (FreeGroup I) G _ instPG (FreeGroup.lift gen) :=
      FreeGroup.computable_lift hcgen
    exact ((FreeGroup.lift gen).computablePred_mem_ker hlift).of_eq fun _ ↦ by
      simp [MonoidHom.mem_ker]

/-- **Computable Categoricity along a Generating Family**: if `gen : I → G` generates `G` and is
computable in two computable-group encodings `P₁` and `P₂` of `G`, then `id : G → G` is
computable from `P₁` to `P₂`. -/
theorem computable_id_of_isComputableGroup_gen {I G : Type*} [Primcodable I] [Group G]
    {gen : I → G} (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (P₁ P₂ : Primcodable G) [hCG₁ : @IsComputableGroup G P₁ _] [hCG₂ : @IsComputableGroup G P₂ _]
    (hc₁ : @Computable I G _ P₁ gen) (hc₂ : @Computable I G _ P₂ gen) :
    @Computable G G P₁ P₂ id := by
  let φ : FreeGroup I →* G := FreeGroup.lift gen
  have hsurj : Function.Surjective φ := surjective_freeGroupLift_of_closure_eq_top hgen
  have hφ₁ : @Computable (FreeGroup I) G _ P₁ φ :=
    @FreeGroup.computable_lift I G _ P₁ _ hCG₁ gen hc₁
  have hφ₂ : @Computable (FreeGroup I) G _ P₂ φ :=
    @FreeGroup.computable_lift I G _ P₂ _ hCG₂ gen hc₂
  obtain ⟨sec, hsec, hright⟩ :=
    @Computable.exists_computable_rightInverse_of_surjective _ _ _ P₁ φ hφ₁ hsurj
  exact @Computable.of_eq G G P₁ P₂ (φ ∘ sec) id
    (@Computable.comp G (FreeGroup I) G P₁ _ P₂ φ sec hφ₂ hsec) hright

/-- **Computable Categoricity for Finitely Generated Groups**: any two computable-group encodings
`P₁` and `P₂` of a finitely generated group `G` are computably equivalent via `id : G → G`. -/
theorem computable_id_of_isComputableGroup_fg {G : Type*} [Group G] [_root_.Group.FG G]
    (P₁ P₂ : Primcodable G) [hCG₁ : @IsComputableGroup G P₁ _] [hCG₂ : @IsComputableGroup G P₂ _] :
    @Computable G G P₁ P₂ id := by
  obtain ⟨k, gen, hgen⟩ := exists_fin_gen_of_fg (G := G)
  have hc₁ : @Computable (Fin k) G _ P₁ gen :=
    @Primrec.to_comp (Fin k) G _ P₁ gen (@Primrec.dom_finite (Fin k) G _ P₁ _ gen)
  have hc₂ : @Computable (Fin k) G _ P₂ gen :=
    @Primrec.to_comp (Fin k) G _ P₂ gen (@Primrec.dom_finite (Fin k) G _ P₂ _ gen)
  exact @computable_id_of_isComputableGroup_gen (Fin k) G _ _ gen hgen P₁ P₂ hCG₁ hCG₂ hc₁ hc₂

/-- A finitely generated group `G` has decidable word problem if and only if `G` admits a
`Primcodable` encoding making it a computable group. -/
theorem hasDecidableWordProblem_iff_exists_isComputableGroup {G : Type*} [Group G]
    [_root_.Group.FG G] :
    HasDecidableWordProblem G ↔ ∃ (_ : Primcodable G), IsComputableGroup G := by
  constructor
  · rintro ⟨_, _, hgen, hwp⟩
    obtain ⟨instP, hCG, _⟩ := (hasDecidableWordProblemSeq_iff_exists_isComputableGroup hgen).mp hwp
    exact ⟨instP, hCG⟩
  · rintro ⟨instP, hCG⟩
    obtain ⟨k, gen, hgen⟩ := exists_fin_gen_of_fg (G := G)
    have hcgen : @Computable (Fin k) G _ instP gen :=
      (@Primrec.dom_finite (Fin k) G _ instP _ gen).to_comp
    exact ⟨k, gen, hgen,
      (hasDecidableWordProblemSeq_iff_exists_isComputableGroup hgen).mpr ⟨instP, hCG, hcgen⟩⟩

/-- **Generator-Independence of the Word Problem**: a finitely generated group `G` has decidable
word problem if and only if every finite generating family `gen : Fin k → G` has decidable word
problem. -/
theorem hasDecidableWordProblem_iff_forall_gen {G : Type*} [Group G] [_root_.Group.FG G] :
    HasDecidableWordProblem G ↔
      ∀ (k : ℕ) (gen : Fin k → G),
        Subgroup.closure (Set.range gen) = ⊤ → HasDecidableWordProblemSeq gen := by
  constructor
  · intro hG k gen hgen
    obtain ⟨instP, hCG⟩ := hasDecidableWordProblem_iff_exists_isComputableGroup.mp hG
    have hcgen : @Computable (Fin k) G _ instP gen :=
      (@Primrec.dom_finite (Fin k) G _ instP _ gen).to_comp
    exact (hasDecidableWordProblemSeq_iff_exists_isComputableGroup hgen).mpr ⟨instP, hCG, hcgen⟩
  · intro hall
    obtain ⟨k, gen, hgen⟩ := exists_fin_gen_of_fg (G := G)
    exact ⟨k, gen, hgen, hall k gen hgen⟩

/-- Every finitely generated free group `FreeGroup (Fin k)` has decidable word problem. -/
theorem hasDecidableWordProblem_freeGroup_fin (k : ℕ) :
    HasDecidableWordProblem (FreeGroup (Fin k)) := by
  have hgen : Subgroup.closure (Set.range (FreeGroup.of : Fin k → FreeGroup (Fin k))) = ⊤ := by
    rw [← range_freeGroupLift_eq_closure]
    have hl : FreeGroup.lift (FreeGroup.of : Fin k → FreeGroup (Fin k)) = MonoidHom.id _ := by
      ext i; simp
    rw [hl, MonoidHom.range_eq_top]; exact Function.surjective_id
  exact ⟨k, FreeGroup.of, hgen,
    (hasDecidableWordProblemSeq_iff_exists_isComputableGroup hgen).mpr
      ⟨FreeGroup.instPrimcodable, FreeGroup.instIsComputableGroup, FreeGroup.computable_of⟩⟩

/-- The infinite cyclic group `Multiplicative ℤ` has decidable word problem. -/
theorem hasDecidableWordProblem_int : HasDecidableWordProblem (Multiplicative ℤ) := by
  let gen : Fin 1 → Multiplicative ℤ := fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hgen : Subgroup.closure (Set.range gen) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (Set.range gen) :=
      Subgroup.subset_closure ⟨0, rfl⟩
    have hz : Multiplicative.ofAdd (1 : ℤ) ^ (Multiplicative.toAdd x) = x := by
      change Multiplicative.ofAdd (Multiplicative.toAdd x • (1 : ℤ)) = x; simp
    rw [← hz]; exact Subgroup.zpow_mem _ hmem _
  let instP : Primcodable (Multiplicative ℤ) := Primcodable.ofEquiv ℤ Multiplicative.toAdd
  have hto : @Computable (Multiplicative ℤ) ℤ instP _ Multiplicative.toAdd :=
    (@Primrec.of_equiv ℤ _ (Multiplicative ℤ) Multiplicative.toAdd).to_comp
  have hof : @Computable ℤ (Multiplicative ℤ) _ instP Multiplicative.ofAdd :=
    (@Primrec.of_equiv_symm ℤ _ (Multiplicative ℤ) Multiplicative.toAdd).to_comp
  have hCG : @IsComputableGroup (Multiplicative ℤ) instP _ :=
    { computable_mul := Computable₂.mk <|
        (hof.comp ((hto.comp Computable.fst).add (hto.comp Computable.snd))).of_eq fun _ ↦ rfl
      computable_inv := (hof.comp hto.neg).of_eq fun _ ↦ rfl }
  have hcgen : @Computable (Fin 1) (Multiplicative ℤ) _ instP gen :=
    (@Primrec.dom_finite (Fin 1) (Multiplicative ℤ) _ instP _ gen).to_comp
  exact ⟨1, gen, hgen,
    (hasDecidableWordProblemSeq_iff_exists_isComputableGroup hgen).mpr ⟨instP, hCG, hcgen⟩⟩

/-- Every finite group has decidable word problem. -/
theorem hasDecidableWordProblem_of_finite {G : Type*} [Group G] [Finite G] :
    HasDecidableWordProblem G := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let gen : Fin k → G := e.symm
  have hgen : Subgroup.closure (Set.range gen) = ⊤ := by
    rw [e.symm.range_eq_univ, Subgroup.closure_univ]
  let instP : Primcodable G := Primcodable.ofEquiv (Fin k) e
  have hCG : @IsComputableGroup G instP _ :=
    { computable_mul :=
        (@Primrec.dom_finite (G × G) G _ instP _ (Function.uncurry (· * ·))).to₂.to_comp
      computable_inv := (@Primrec.dom_finite G G instP instP _ Inv.inv).to_comp }
  have hcgen : @Computable (Fin k) G _ instP gen :=
    (@Primrec.dom_finite (Fin k) G _ instP _ gen).to_comp
  exact ⟨k, gen, hgen,
    (hasDecidableWordProblemSeq_iff_exists_isComputableGroup hgen).mpr ⟨instP, hCG, hcgen⟩⟩

end WordProblemCategoricity

end Group

/-! ### Continuous Group Actions, Morphisms, Factor Maps, and Topological Conjugacies -/

namespace Dynamics

section GroupMorphisms

/-- A map `f : X → Y` between topological `G`-spaces is a **group-action morphism** if it is
continuous and `G`-equivariant. -/
@[expose] def IsGroupMorphism (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : X → Y) : Prop :=
  Continuous f ∧ ∀ (g : G) (x : X), f (g • x) = g • f x

/-- Definitional unfolding of `PaperLib.Dynamics.IsGroupMorphism`. -/
theorem isGroupMorphism_def (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : X → Y) :
    IsGroupMorphism G f = (Continuous f ∧ ∀ (g : G) (x : X), f (g • x) = g • f x) := rfl

/-- Equivalence characterization of `PaperLib.Dynamics.IsGroupMorphism`. -/
@[grind =] theorem isGroupMorphism_iff {G : Type*} [Group G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {f : X → Y} :
    IsGroupMorphism G f ↔ Continuous f ∧ ∀ (g : G) (x : X), f (g • x) = g • f x := Iff.rfl

/-- The identity map on any topological `G`-space is a group-action morphism. -/
theorem IsGroupMorphism.id (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X] :
    IsGroupMorphism G (id : X → X) := ⟨continuous_id, fun _ _ ↦ rfl⟩

/-- Composition of group-action morphisms is a group-action morphism. -/
theorem IsGroupMorphism.comp {G : Type*} [Group G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z]
    {f : Y → Z} {h : X → Y} (hf : IsGroupMorphism G f) (hh : IsGroupMorphism G h) :
    IsGroupMorphism G (f ∘ h) :=
  ⟨hf.1.comp hh.1, fun g x ↦ by simp only [Function.comp_apply, hh.2 g x, hf.2 g (h x)]⟩

/-- A map `f : X → Y` between topological `G`-spaces is a **topological factor map** if it is a
surjective group-action morphism. -/
@[expose] def IsTopologicalFactorMap (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : X → Y) : Prop :=
  IsGroupMorphism G f ∧ Function.Surjective f

/-- Definitional unfolding of `PaperLib.Dynamics.IsTopologicalFactorMap`. -/
theorem isTopologicalFactorMap_def (G : Type*) [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] (f : X → Y) :
    IsTopologicalFactorMap G f = (IsGroupMorphism G f ∧ Function.Surjective f) := rfl

@[simp, grind =] theorem isTopologicalFactorMap_iff {G : Type*} [Group G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y] {f : X → Y} :
    IsTopologicalFactorMap G f ↔ IsGroupMorphism G f ∧ Function.Surjective f := Iff.rfl

/-- The identity map on any topological `G`-space is a topological factor map. -/
theorem IsTopologicalFactorMap.id (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : IsTopologicalFactorMap G (id : X → X) :=
  ⟨IsGroupMorphism.id G X, Function.surjective_id⟩

/-- Composition of topological factor maps is a topological factor map. -/
theorem IsTopologicalFactorMap.comp {G : Type*} [Group G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z]
    {f : Y → Z} {h : X → Y} (hf : IsTopologicalFactorMap G f) (hh : IsTopologicalFactorMap G h) :
    IsTopologicalFactorMap G (f ∘ h) := ⟨hf.1.comp hh.1, hf.2.comp hh.2⟩

/-- `IsTopologicalFactorOf G Y X` asserts that `Y` is a topological factor of `X` (`X ↠ Y`). -/
def IsTopologicalFactorOf (G : Type*) [Group G] (Y X : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] : Prop :=
  ∃ f : X → Y, IsTopologicalFactorMap G f

/-- Definitional unfolding of `PaperLib.Dynamics.IsTopologicalFactorOf`. -/
theorem isTopologicalFactorOf_def (G : Type*) [Group G] (Y X : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] :
    IsTopologicalFactorOf G Y X = ∃ f : X → Y, IsTopologicalFactorMap G f := by rfl

/-- Existential characterization of `PaperLib.Dynamics.IsTopologicalFactorOf`. -/
theorem isTopologicalFactorOf_iff {G : Type*} [Group G] {Y X : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] :
    IsTopologicalFactorOf G Y X ↔ ∃ f : X → Y, IsTopologicalFactorMap G f := by rfl

/-- Every topological `G`-space is a topological factor of itself. -/
theorem IsTopologicalFactorOf.refl (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : IsTopologicalFactorOf G X X := ⟨id, IsTopologicalFactorMap.id G X⟩

/-- Being a topological factor is transitive. -/
theorem IsTopologicalFactorOf.trans {G : Type*} [Group G] {Z Y X : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z]
    (hZY : IsTopologicalFactorOf G Z Y) (hYX : IsTopologicalFactorOf G Y X) :
    IsTopologicalFactorOf G Z X :=
  let ⟨f, hf⟩ := hZY; let ⟨h, hh⟩ := hYX; ⟨f ∘ h, hf.comp hh⟩

/-- `IsTopologicallyConjugateGroup G X Y` asserts that the topological `G`-actions on `X` and `Y`
are topologically conjugate via a `G`-equivariant homeomorphism `e : X ≃ₜ Y`. -/
def IsTopologicallyConjugateGroup (G : Type*) [Group G] (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] : Prop :=
  ∃ e : X ≃ₜ Y, ∀ (g : G) (x : X), e (g • x) = g • e x

/-- Definitional unfolding of `PaperLib.Dynamics.IsTopologicallyConjugateGroup`. -/
theorem isTopologicallyConjugateGroup_def (G : Type*) [Group G] (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] :
    IsTopologicallyConjugateGroup G X Y =
      ∃ e : X ≃ₜ Y, ∀ (g : G) (x : X), e (g • x) = g • e x := by rfl

/-- Existential characterization of `PaperLib.Dynamics.IsTopologicallyConjugateGroup`. -/
theorem isTopologicallyConjugateGroup_iff {G : Type*} [Group G] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] :
    IsTopologicallyConjugateGroup G X Y ↔
      ∃ e : X ≃ₜ Y, ∀ (g : G) (x : X), e (g • x) = g • e x := by rfl

/-- Topological conjugacy of `G`-actions is reflexive. -/
theorem IsTopologicallyConjugateGroup.refl (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] : IsTopologicallyConjugateGroup G X X := ⟨Homeomorph.refl X, fun _ _ ↦ rfl⟩

/-- Topological conjugacy of `G`-actions is symmetric. -/
theorem IsTopologicallyConjugateGroup.symm {G : Type*} [Group G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (h : IsTopologicallyConjugateGroup G X Y) : IsTopologicallyConjugateGroup G Y X := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g y ↦ e.injective ?_⟩
  rw [e.apply_symm_apply, he g (e.symm y), e.apply_symm_apply]

/-- Topological conjugacy of `G`-actions is transitive. -/
theorem IsTopologicallyConjugateGroup.trans {G : Type*} [Group G] {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [MulAction G X] [MulAction G Y] [MulAction G Z]
    (hXY : IsTopologicallyConjugateGroup G X Y) (hYZ : IsTopologicallyConjugateGroup G Y Z) :
    IsTopologicallyConjugateGroup G X Z := by
  obtain ⟨e₁, he₁⟩ := hXY; obtain ⟨e₂, he₂⟩ := hYZ
  exact ⟨e₁.trans e₂, fun g x ↦ by simp only [Homeomorph.trans_apply, he₁, he₂]⟩

/-- Topologically conjugate `G`-actions are topological factors of one another. -/
theorem IsTopologicallyConjugateGroup.isTopologicalFactorOf {G : Type*} [Group G] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]
    (h : IsTopologicallyConjugateGroup G X Y) : IsTopologicalFactorOf G X Y :=
  let ⟨e, he⟩ := h.symm; ⟨e, ⟨e.continuous, he⟩, e.surjective⟩

/-- The topological-factor relation is invariant under topological conjugacy in both arguments. -/
theorem IsTopologicallyConjugateGroup.isTopologicalFactorOf_congr {G : Type*} [Group G]
    {X₁ X₂ Y₁ Y₂ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    [MulAction G X₁] [MulAction G X₂] [MulAction G Y₁] [MulAction G Y₂]
    (hY : IsTopologicallyConjugateGroup G Y₁ Y₂) (hX : IsTopologicallyConjugateGroup G X₁ X₂) :
    IsTopologicalFactorOf G Y₁ X₁ ↔ IsTopologicalFactorOf G Y₂ X₂ :=
  ⟨fun h ↦ hY.symm.isTopologicalFactorOf.trans (h.trans hX.isTopologicalFactorOf),
    fun h ↦ hY.isTopologicalFactorOf.trans (h.trans hX.symm.isTopologicalFactorOf)⟩

end GroupMorphisms

end Dynamics

/-! ### Left-Shift Action, Curtis--Hedlund--Lyndon Bridge, and Pullback/Descent on Subshifts -/

namespace SymbolicDynamics.FullShift.MulSubshift

open _root_.SymbolicDynamics.FullShift

section LeftShiftAction
variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- Canonical left shift action of `G` on `X : MulSubshift A G`, defined by
`g • x = restrictShift g⁻¹ x`. -/
@[expose, instance_reducible]
def instMulAction (X : MulSubshift A G) : MulAction G X where
  smul g x := X.restrictShift g⁻¹ x
  one_smul x := by change X.restrictShift 1⁻¹ x = x; rw [inv_one, X.restrictShift_one]
  mul_smul g₁ g₂ x := by
    change X.restrictShift (g₁ * g₂)⁻¹ x = X.restrictShift g₁⁻¹ (X.restrictShift g₂⁻¹ x)
    rw [mul_inv_rev, X.restrictShift_mul]

scoped[PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics]
attribute [instance] PaperLib.SymbolicDynamics.FullShift.MulSubshift.instMulAction

section ScopedLeftShift

open scoped PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics

/-- The left shift action on `X : MulSubshift A G` acts by continuous maps. -/
theorem instContinuousConstSMul (X : MulSubshift A G) : ContinuousConstSMul G X where
  continuous_const_smul g := X.continuous_restrictShift g⁻¹

scoped[PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics]
attribute [instance] PaperLib.SymbolicDynamics.FullShift.MulSubshift.instContinuousConstSMul

/-- Coercion of `g • x` in `X : MulSubshift A G` equals `mulShift g⁻¹ x`. -/
theorem coe_smul {X : MulSubshift A G} (g : G) (x : X) :
    ((g • x : X) : G → A) = mulShift g⁻¹ x := rfl

/-- Coordinatewise evaluation of the left shift action on `X : MulSubshift A G`. -/
theorem smul_apply {X : MulSubshift A G} (g : G) (x : X) (h : G) :
    ((g • x : X) : G → A) h = (x : G → A) (g⁻¹ * h) := rfl

scoped[PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics]
attribute [simp, grind =] PaperLib.SymbolicDynamics.FullShift.MulSubshift.smul_apply

end ScopedLeftShift

end LeftShiftAction

section MorphismBridge
open scoped PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics
variable {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Group G]

/-- `PaperLib.Dynamics.IsGroupMorphism` for the left shift action coincides with
`MulSubshift.IsMorphism`. -/
theorem isGroupMorphism_iff_isMorphism {X : MulSubshift A G} {Y : MulSubshift B G} {Ψ : X → Y} :
    Dynamics.IsGroupMorphism G Ψ ↔ X.IsMorphism Y Ψ := by
  refine and_congr_right fun _ ↦ ⟨fun h g x ↦ ?_, fun h g x ↦ h g⁻¹ x⟩
  have hg : Ψ (X.restrictShift g⁻¹⁻¹ x) = Y.restrictShift g⁻¹⁻¹ (Ψ x) := h g⁻¹ x
  rwa [inv_inv] at hg

/-- `PaperLib.Dynamics.IsTopologicalFactorMap` coincides with `MulSubshift.IsFactorMap` on
subshifts. -/
theorem isTopologicalFactorMap_iff_isFactorMap {X : MulSubshift A G} {Y : MulSubshift B G}
    {Ψ : X → Y} : Dynamics.IsTopologicalFactorMap G Ψ ↔ X.IsFactorMap Y Ψ :=
  and_congr_left fun _ ↦ isGroupMorphism_iff_isMorphism

/-- Two subshifts over `G` are topologically conjugate iff `MulSubshiftEquiv X Y` is nonempty. -/
theorem isTopologicallyConjugateGroup_iff_nonempty_equiv (X : MulSubshift A G)
    (Y : MulSubshift B G) :
    Dynamics.IsTopologicallyConjugateGroup G X Y ↔ Nonempty (MulSubshiftEquiv X Y) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨{ toHomeomorph := e
             map_shift' := fun g x ↦ by
               have hg : e (X.restrictShift g⁻¹⁻¹ x) = Y.restrictShift g⁻¹⁻¹ (e x) := he g⁻¹ x
               rwa [inv_inv] at hg }⟩
  · rintro ⟨e⟩
    exact ⟨e.toHomeomorph, fun g x ↦ e.map_restrictShift g⁻¹ x⟩

/-- **Curtis--Hedlund--Lyndon Theorem for Left-Shift Group Subshifts**: every group-action
morphism `f : X → Y` between subshifts over a finite discrete alphabet `A` and a nonempty discrete
alphabet `B` arises from a local rule `Φ : (F → A) → B` on a finite window `F : Finset G`. -/
theorem exists_localRule_of_isGroupMorphism [DiscreteTopology A] [Finite A] [DiscreteTopology B]
    [Nonempty B] {X : MulSubshift A G} {Y : MulSubshift B G} {f : X → Y}
    (hf : Dynamics.IsGroupMorphism G f) :
    ∃ (F : Finset G) (Φ : (F → A) → B),
      ∀ (x : X) (g : G), (f x : G → B) g = Φ fun u ↦ ((g⁻¹ • x : X) : G → A) u.1 := by
  obtain ⟨F, Φ, hΦ⟩ :=
    (X.isMorphism_iff_exists_mulSlidingBlockCode Y f).mp (isGroupMorphism_iff_isMorphism.mp hf)
  refine ⟨F, Φ, fun x g ↦ ?_⟩
  rw [hΦ x, mulSlidingBlockCode_apply]; congr 1; ext u; simp

/-- Over a countable group `G` and finite discrete alphabets `A`, `B`, there are only countably
many group-action morphisms from `X : MulSubshift A G` to `Y : MulSubshift B G`. -/
theorem countable_morphisms [Countable G] [DiscreteTopology A] [Finite A]
    [DiscreteTopology B] [Finite B] (X : MulSubshift A G) (Y : MulSubshift B G) :
    ({ f : X → Y | Dynamics.IsGroupMorphism G f }).Countable := by
  classical
  have hcode : ∀ f : { f : X → Y // Dynamics.IsGroupMorphism G f },
      ∃ p : Σ U : Finset G, admissibleBlocks (X : Set (G → A)) U → B,
        ∀ x : X, (f.1 x : G → B) = X.restrictedSlidingBlockCode p.1 p.2 x := fun f ↦ by
    obtain ⟨U, f₀, hf₀⟩ := (X.isMorphism_iff_exists_restrictedSlidingBlockCode Y f.1).mp
      (isGroupMorphism_iff_isMorphism.mp f.2)
    exact ⟨⟨U, f₀⟩, hf₀⟩
  choose code hcode_spec using hcode
  have hinj : Function.Injective code := fun f₁ f₂ heq ↦ by
    apply Subtype.ext; funext x; apply Subtype.ext; rw [hcode_spec f₁ x, hcode_spec f₂ x, heq]
  have _ : Countable (Σ U : Finset G, admissibleBlocks (X : Set (G → A)) U → B) := by
    have _ : ∀ U : Finset G, Countable (admissibleBlocks (X : Set (G → A)) U → B) := fun U ↦ by
      have _ : Finite (admissibleBlocks (X : Set (G → A)) U) := Subtype.finite
      exact Finite.to_countable
    exact instCountableSigma
  exact hinj.countable

/-- Over a countable group `G` and finite discrete alphabets `A`, `B`, there are only countably
many topological factor maps from `X : MulSubshift A G` to `Y : MulSubshift B G`. -/
theorem countable_factorMaps [Countable G] [DiscreteTopology A] [Finite A]
    [DiscreteTopology B] [Finite B] (X : MulSubshift A G) (Y : MulSubshift B G) :
    ({ f : X → Y | Dynamics.IsTopologicalFactorMap G f }).Countable :=
  (countable_morphisms X Y).mono fun _ hf ↦ hf.1
end MorphismBridge

section PullbackAndDescent
open scoped PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics
variable {A H G : Type*} [TopologicalSpace A]

/-- Pullback of `X : MulSubshift A G` along a surjective monoid homomorphism `φ : H →* G`. -/
def pullback [T2Space A] [Monoid H] [Monoid G] (X : MulSubshift A G) (φ : H →* G)
    (hφ : Function.Surjective φ) : MulSubshift A H where
  carrier := { y : H → A | ∃ x ∈ X, ∀ w : H, y w = x (φ w) }
  isClosed := by
    let σ : G → H := Function.surjInv hφ
    have hEq : { y : H → A | ∃ x ∈ X, ∀ w : H, y w = x (φ w) } =
        (⋂ (w₁ : H) (w₂ : H) (_ : φ w₁ = φ w₂), { y : H → A | y w₁ = y w₂ }) ∩
          ((fun (y : H → A) (g : G) ↦ y (σ g)) ⁻¹' (X : Set (G → A))) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        SetLike.mem_coe]
      constructor
      · rintro ⟨x, hx, hy⟩
        refine ⟨fun w₁ w₂ hw ↦ by rw [hy w₁, hy w₂, hw], ?_⟩
        have hcomp : (fun g ↦ y (σ g)) = x := funext fun g ↦ by
          rw [hy (σ g), Function.surjInv_eq hφ g]
        rwa [hcomp]
      · rintro ⟨hinv, hx⟩
        exact ⟨fun g ↦ y (σ g), hx, fun w ↦ hinv w (σ (φ w)) (Function.surjInv_eq hφ (φ w)).symm⟩
    rw [hEq]
    exact IsClosed.inter
      (isClosed_iInter fun w₁ ↦ isClosed_iInter fun w₂ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply w₁) (continuous_apply w₂))
      (X.isClosed.preimage (continuous_pi fun g ↦ continuous_apply (σ g)))
  mapsTo h y hy := by
    rcases hy with ⟨x, hx, hy⟩
    refine ⟨mulShift (φ h) x, X.mapsTo (φ h) hx, fun w ↦ ?_⟩
    simp only [mulShift_apply, ← map_mul, hy]

/-- Definitional unfolding of `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullback`. -/
theorem pullback_def [T2Space A] [Monoid H] [Monoid G] (X : MulSubshift A G) (φ : H →* G)
    (hφ : Function.Surjective φ) :
    (pullback X φ hφ : Set (H → A)) = { y : H → A | ∃ x ∈ X, ∀ w : H, y w = x (φ w) } := by rfl

/-- Membership characterization of `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullback`. -/
@[grind =] theorem mem_pullback_iff [T2Space A] [Monoid H] [Monoid G] {X : MulSubshift A G}
    {φ : H →* G} {hφ : Function.Surjective φ} {y : H → A} :
    y ∈ pullback X φ hφ ↔ ∃ x ∈ X, ∀ w : H, y w = x (φ w) := by rfl

/-- Every configuration in `pullback X φ hφ` is constant on fibers of `φ`. -/
theorem pullback_eq_of_map_eq [T2Space A] [Monoid H] [Monoid G] (X : MulSubshift A G)
    (φ : H →* G) (hφ : Function.Surjective φ) {y : H → A} (hy : y ∈ pullback X φ hφ)
    {w₁ w₂ : H} (hw : φ w₁ = φ w₂) : y w₁ = y w₂ := by
  rcases hy with ⟨x, _, hy⟩; rw [hy w₁, hy w₂, hw]

/-- Canonical homeomorphism `X ≃ₜ pullback X φ hφ` sending `x` to `x ∘ φ`. -/
noncomputable def pullbackHomeomorph [T2Space A] [Monoid H] [Monoid G]
    (X : MulSubshift A G) (φ : H →* G) (hφ : Function.Surjective φ) :
    X ≃ₜ pullback X φ hφ where
  toFun x := ⟨fun w ↦ x.1 (φ w), x.1, x.2, fun _ ↦ rfl⟩
  invFun y :=
    ⟨fun g ↦ y.1 (Function.surjInv hφ g), by
      rcases y.2 with ⟨x, hx, hy⟩
      have hEq : (fun g ↦ y.1 (Function.surjInv hφ g)) = x :=
        funext fun g ↦ by rw [hy, Function.surjInv_eq hφ g]
      rwa [hEq]⟩
  left_inv x := Subtype.ext <| funext fun g ↦ by dsimp only; rw [Function.surjInv_eq hφ g]
  right_inv y := Subtype.ext <| funext fun w ↦ by
    rcases y.2 with ⟨x, _, hy⟩; dsimp only
    rw [hy (Function.surjInv hφ (φ w)), Function.surjInv_eq hφ (φ w), hy w]
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun w ↦ ?_) _
    exact (continuous_apply (φ w)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun g ↦ ?_) _
    exact (continuous_apply (Function.surjInv hφ g)).comp continuous_subtype_val

/-- Definitional unfolding of `PaperLib.SymbolicDynamics.FullShift.MulSubshift.pullbackHomeomorph`.
-/
theorem pullbackHomeomorph_def [T2Space A] [Monoid H] [Monoid G] (X : MulSubshift A G)
    (φ : H →* G) (hφ : Function.Surjective φ) (x : X) :
    (pullbackHomeomorph X φ hφ x : H → A) = fun w ↦ x.1 (φ w) := by rfl

@[simp, grind =] theorem pullbackHomeomorph_apply [T2Space A] [Monoid H] [Monoid G]
    (X : MulSubshift A G) (φ : H →* G) (hφ : Function.Surjective φ) (x : X) (w : H) :
    ((pullbackHomeomorph X φ hφ x : pullback X φ hφ) : H → A) w = (x : G → A) (φ w) := by rfl

@[simp, grind =] theorem pullbackHomeomorph_symm_apply [T2Space A] [Monoid H] [Monoid G]
    (X : MulSubshift A G) (φ : H →* G) (hφ : Function.Surjective φ) (y : pullback X φ hφ)
    (g : G) : (((pullbackHomeomorph X φ hφ).symm y : X) : G → A) g =
      (y : H → A) (Function.surjInv hφ g) := by rfl

/-- Evaluating `(pullbackHomeomorph X φ hφ).symm y` at `φ w` recovers `y w`. -/
theorem pullbackHomeomorph_symm_apply_map [T2Space A] [Monoid H] [Monoid G] (X : MulSubshift A G)
    (φ : H →* G) (hφ : Function.Surjective φ) (y : pullback X φ hφ) (w : H) :
    (((pullbackHomeomorph X φ hφ).symm y : X) : G → A) (φ w) = (y : H → A) w := by
  rw [pullbackHomeomorph_symm_apply]
  exact pullback_eq_of_map_eq X φ hφ y.2 (Function.surjInv_eq hφ (φ w))

/-- Equivariance of `pullbackHomeomorph`: `w` acts on `pullback X φ hφ` via `φ w`. -/
theorem pullbackHomeomorph_smul [T2Space A] [Group H] [Group G] (X : MulSubshift A G)
    (φ : H →* G) (hφ : Function.Surjective φ) (w : H) (x : X) :
    w • pullbackHomeomorph X φ hφ x = pullbackHomeomorph X φ hφ (φ w • x) := by
  apply Subtype.ext; funext u; simp [map_mul, map_inv]

/-- Every element of `φ.ker` acts trivially on `pullback X φ hφ`. -/
theorem pullback_ker_trivial [T2Space A] [Group H] [Group G] (X : MulSubshift A G)
    (φ : H →* G) (hφ : Function.Surjective φ) {w : H} (hw : w ∈ φ.ker)
    (y : pullback X φ hφ) : w • y = y := by
  apply Subtype.ext; funext u; rcases y.2 with ⟨x, _, hy⟩
  rw [smul_apply, hy (w⁻¹ * u), map_mul, map_inv, MonoidHom.mem_ker.mp hw, inv_one, one_mul, hy u]

/-- Descent of a fiber-invariant subshift `Y : MulSubshift A H` along `φ : H →* G`. -/
noncomputable def descend [Monoid H] [Monoid G] (Y : MulSubshift A H) (φ : H →* G)
    (hφ : Function.Surjective φ)
    (hinv : ∀ y ∈ Y, ∀ w₁ w₂ : H, φ w₁ = φ w₂ → y w₁ = y w₂) : MulSubshift A G where
  carrier := (fun (y : H → A) (g : G) ↦ y (Function.surjInv hφ g)) '' (Y : Set (H → A))
  isClosed := by
    have hEq : ((fun (y : H → A) (g : G) ↦ y (Function.surjInv hφ g)) '' (Y : Set (H → A))) =
        (fun (x : G → A) (w : H) ↦ x (φ w)) ⁻¹' (Y : Set (H → A)) := by
      ext x; simp only [Set.mem_image, SetLike.mem_coe, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hcomp : (fun w ↦ y (Function.surjInv hφ (φ w))) = y :=
          funext fun w ↦ hinv y hy _ _ (Function.surjInv_eq hφ (φ w))
        rwa [hcomp]
      · intro hx
        refine ⟨fun w ↦ x (φ w), hx, funext fun g ↦ ?_⟩; dsimp only; rw [Function.surjInv_eq hφ g]
    rw [hEq]; exact Y.isClosed.preimage (continuous_pi fun w ↦ continuous_apply (φ w))
  mapsTo g x hx := by
    rcases hx with ⟨y, hy, rfl⟩; obtain ⟨h, rfl⟩ := hφ g
    refine ⟨mulShift h y, Y.mapsTo h hy, funext fun a ↦ ?_⟩
    simp only [mulShift_apply]
    refine hinv y hy (h * Function.surjInv hφ a) (Function.surjInv hφ (φ h * a)) ?_
    rw [map_mul, Function.surjInv_eq hφ a, Function.surjInv_eq hφ (φ h * a)]

/-- Definitional unfolding of `PaperLib.SymbolicDynamics.FullShift.MulSubshift.descend`. -/
theorem descend_def [Monoid H] [Monoid G] (Y : MulSubshift A H) (φ : H →* G)
    (hφ : Function.Surjective φ)
    (hinv : ∀ y ∈ Y, ∀ w₁ w₂ : H, φ w₁ = φ w₂ → y w₁ = y w₂) :
    (descend Y φ hφ hinv : Set (G → A)) =
      (fun (y : H → A) (g : G) ↦ y (Function.surjInv hφ g)) '' (Y : Set (H → A)) := by rfl

@[simp, grind =] theorem mem_descend_iff [Monoid H] [Monoid G] {Y : MulSubshift A H} {φ : H →* G}
    {hφ : Function.Surjective φ}
    {hinv : ∀ y ∈ Y, ∀ w₁ w₂ : H, φ w₁ = φ w₂ → y w₁ = y w₂} {x : G → A} :
    x ∈ descend Y φ hφ hinv ↔ (fun w ↦ x (φ w)) ∈ Y := by
  change x ∈ (fun (y : H → A) (g : G) ↦ y (Function.surjInv hφ g)) '' (Y : Set (H → A)) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hcomp : (fun w ↦ y (Function.surjInv hφ (φ w))) = y :=
      funext fun w ↦ hinv y hy _ _ (Function.surjInv_eq hφ (φ w))
    rwa [hcomp]
  · intro hx
    refine ⟨fun w ↦ x (φ w), hx, funext fun g ↦ ?_⟩; dsimp only; rw [Function.surjInv_eq hφ g]

/-- Pulling back the descent `descend Y φ hφ hinv` along `φ` recovers `Y`. -/
theorem pullback_descend [T2Space A] [Monoid H] [Monoid G] (Y : MulSubshift A H) (φ : H →* G)
    (hφ : Function.Surjective φ)
    (hinv : ∀ y ∈ Y, ∀ w₁ w₂ : H, φ w₁ = φ w₂ → y w₁ = y w₂) :
    pullback (descend Y φ hφ hinv) φ hφ = Y := by
  ext y; rw [mem_pullback_iff]
  constructor
  · rintro ⟨x, hx, hy⟩; rw [funext hy]; exact (mem_descend_iff (hinv := hinv)).mp hx
  · intro hy
    refine ⟨fun g ↦ y (Function.surjInv hφ g), ?_, fun w ↦ ?_⟩
    · exact (mem_descend_iff (hinv := hinv)).mpr <| by
        have hcomp : (fun w ↦ y (Function.surjInv hφ (φ w))) = y :=
          funext fun w ↦ hinv y hy _ _ (Function.surjInv_eq hφ (φ w))
        rwa [hcomp]
    · exact hinv y hy w (Function.surjInv hφ (φ w)) (Function.surjInv_eq hφ (φ w)).symm

/-- Descending the pullback `pullback X φ hφ` along `φ` recovers `X`. -/
theorem descend_pullback [T2Space A] [Monoid H] [Monoid G] (X : MulSubshift A G) (φ : H →* G)
    (hφ : Function.Surjective φ) :
    descend (pullback X φ hφ) φ hφ
      (fun _ hy _ _ hw ↦ pullback_eq_of_map_eq X φ hφ hy hw) = X := by
  ext x; rw [mem_descend_iff, mem_pullback_iff]
  refine ⟨fun ⟨x', hx', hEq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, fun _ ↦ rfl⟩⟩
  have hxx' : x = x' := funext fun g ↦ let ⟨w, hw⟩ := hφ g; hw ▸ hEq w
  rwa [hxx']
end PullbackAndDescent

end SymbolicDynamics.FullShift.MulSubshift

/-! ### Orbit Shifts on `G × ℕ → Bool` and Subshift Realization -/

namespace Dynamics

section OrbitShift
open scoped PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics

/-- Left shift action of `g : G` on orbit configurations `G × ℕ → Bool`, defined by
`leftShiftOrbit g y (h, n) = y (g⁻¹ * h, n)`. -/
def leftShiftOrbit {G : Type*} [Group G] (g : G) (y : G × ℕ → Bool) : G × ℕ → Bool :=
  fun p ↦ y (g⁻¹ * p.1, p.2)

/-- Definitional unfolding of `PaperLib.Dynamics.leftShiftOrbit`. -/
theorem leftShiftOrbit_def {G : Type*} [Group G] (g : G) (y : G × ℕ → Bool) :
    leftShiftOrbit g y = fun p ↦ y (g⁻¹ * p.1, p.2) := by rfl

@[simp, grind =] theorem leftShiftOrbit_apply {G : Type*} [Group G] (g : G) (y : G × ℕ → Bool)
    (p : G × ℕ) : leftShiftOrbit g y p = y (g⁻¹ * p.1, p.2) := by rfl

/-- Shifting by `1 : G` acts as the identity on `G × ℕ → Bool`. -/
@[simp] theorem leftShiftOrbit_one {G : Type*} [Group G] (y : G × ℕ → Bool) :
    leftShiftOrbit (1 : G) y = y := by ext ⟨h, n⟩; simp

/-- `leftShiftOrbit` satisfies the left action law. -/
theorem leftShiftOrbit_mul {G : Type*} [Group G] (g₁ g₂ : G) (y : G × ℕ → Bool) :
    leftShiftOrbit (g₁ * g₂) y = leftShiftOrbit g₁ (leftShiftOrbit g₂ y) := by
  ext ⟨h, n⟩; simp [mul_assoc]

/-- Each left orbit shift `leftShiftOrbit g` is continuous on `G × ℕ → Bool`. -/
@[fun_prop] theorem continuous_leftShiftOrbit {G : Type*} [Group G] (g : G) :
    Continuous (leftShiftOrbit g) := continuous_pi fun p ↦ continuous_apply (g⁻¹ * p.1, p.2)

/-- Canonical currying homeomorphism `(G × ℕ → Bool) ≃ₜ (G → ℕ → Bool)`. -/
def curryOrbitHomeomorph (G : Type*) : (G × ℕ → Bool) ≃ₜ (G → ℕ → Bool) where
  toFun y g n := y (g, n)
  invFun z p := z p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun g ↦ continuous_pi fun n ↦ continuous_apply (g, n)
  continuous_invFun := continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1)

/-- Definitional unfolding of `PaperLib.Dynamics.curryOrbitHomeomorph`. -/
theorem curryOrbitHomeomorph_def (G : Type*) : curryOrbitHomeomorph G =
    { toFun := fun y g n ↦ y (g, n), invFun := fun z p ↦ z p.1 p.2
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun g ↦ continuous_pi fun n ↦ continuous_apply (g, n)
      continuous_invFun :=
        continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1) } := by rfl

@[simp, grind =] theorem curryOrbitHomeomorph_apply {G : Type*} (y : G × ℕ → Bool) (g : G)
    (n : ℕ) : curryOrbitHomeomorph G y g n = y (g, n) := by rfl

@[simp, grind =] theorem curryOrbitHomeomorph_symm_apply {G : Type*} (z : G → ℕ → Bool)
    (p : G × ℕ) : (curryOrbitHomeomorph G).symm z p = z p.1 p.2 := by rfl

@[simp, grind =] theorem curryOrbitHomeomorph_leftShiftOrbit {G : Type*} [Group G] (g : G)
    (y : G × ℕ → Bool) : curryOrbitHomeomorph G (leftShiftOrbit g y) =
      _root_.SymbolicDynamics.FullShift.mulShift g⁻¹ (curryOrbitHomeomorph G y) := by rfl

@[simp, grind =] theorem curryOrbitHomeomorph_symm_mulShift {G : Type*} [Group G] (g : G)
    (z : G → ℕ → Bool) :
    (curryOrbitHomeomorph G).symm (_root_.SymbolicDynamics.FullShift.mulShift g z) =
      leftShiftOrbit g⁻¹ ((curryOrbitHomeomorph G).symm z) := by ext ⟨h, n⟩; simp

/-- Realize any closed `leftShiftOrbit`-invariant subset `Y ⊆ G × ℕ → Bool` as a
`_root_.SymbolicDynamics.FullShift.MulSubshift (ℕ → Bool) G` via `curryOrbitHomeomorph`. -/
def orbitMulSubshift {G : Type*} [Group G] (Y : Set (G × ℕ → Bool))
    (hclosed : IsClosed Y) (hinv : ∀ g : G, Set.MapsTo (leftShiftOrbit g) Y Y) :
    _root_.SymbolicDynamics.FullShift.MulSubshift (ℕ → Bool) G where
  carrier := (curryOrbitHomeomorph G).symm ⁻¹' Y
  isClosed := hclosed.preimage (curryOrbitHomeomorph G).symm.continuous
  mapsTo g z hz := by
    change (curryOrbitHomeomorph G).symm (_root_.SymbolicDynamics.FullShift.mulShift g z) ∈ Y
    rw [curryOrbitHomeomorph_symm_mulShift]; exact hinv g⁻¹ hz

/-- Definitional unfolding of `PaperLib.Dynamics.orbitMulSubshift`. -/
theorem orbitMulSubshift_def {G : Type*} [Group G] (Y : Set (G × ℕ → Bool))
    (hclosed : IsClosed Y) (hinv : ∀ g : G, Set.MapsTo (leftShiftOrbit g) Y Y) :
    (orbitMulSubshift Y hclosed hinv : Set (G → ℕ → Bool)) =
      (curryOrbitHomeomorph G).symm ⁻¹' Y := by rfl

@[simp, grind =] theorem mem_orbitMulSubshift_iff {G : Type*} [Group G] {Y : Set (G × ℕ → Bool)}
    {hclosed : IsClosed Y} {hinv : ∀ g : G, Set.MapsTo (leftShiftOrbit g) Y Y}
    {z : G → ℕ → Bool} :
    z ∈ orbitMulSubshift Y hclosed hinv ↔ (curryOrbitHomeomorph G).symm z ∈ Y := by rfl

/-- Canonical homeomorphism `Y ≃ₜ orbitMulSubshift Y hclosed hinv`. -/
def orbitMulSubshiftHomeomorph {G : Type*} [Group G] (Y : Set (G × ℕ → Bool))
    (hclosed : IsClosed Y) (hinv : ∀ g : G, Set.MapsTo (leftShiftOrbit g) Y Y) :
    Y ≃ₜ orbitMulSubshift Y hclosed hinv where
  toFun y := ⟨curryOrbitHomeomorph G y.1, y.2⟩
  invFun z := ⟨(curryOrbitHomeomorph G).symm z.1, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((curryOrbitHomeomorph G).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((curryOrbitHomeomorph G).symm.continuous.comp continuous_subtype_val).subtype_mk _

@[simp, grind =] theorem orbitMulSubshiftHomeomorph_apply {G : Type*} [Group G]
    (Y : Set (G × ℕ → Bool)) (hclosed : IsClosed Y)
    (hinv : ∀ g : G, Set.MapsTo (leftShiftOrbit g) Y Y) (y : Y) (g : G) (n : ℕ) :
    ((orbitMulSubshiftHomeomorph Y hclosed hinv y : orbitMulSubshift Y hclosed hinv) :
      G → ℕ → Bool) g n = y.1 (g, n) := by rfl

@[simp, grind =] theorem orbitMulSubshiftHomeomorph_symm_apply {G : Type*} [Group G]
    (Y : Set (G × ℕ → Bool)) (hclosed : IsClosed Y)
    (hinv : ∀ g : G, Set.MapsTo (leftShiftOrbit g) Y Y)
    (z : orbitMulSubshift Y hclosed hinv) (p : G × ℕ) :
    ((orbitMulSubshiftHomeomorph Y hclosed hinv).symm z : G × ℕ → Bool) p = z.1 p.1 p.2 := by rfl

/-- `orbitMulSubshiftHomeomorph` intertwines `leftShiftOrbit g` with `(g • ·)`. -/
theorem orbitMulSubshiftHomeomorph_leftShiftOrbit {G : Type*} [Group G] (Y : Set (G × ℕ → Bool))
    (hclosed : IsClosed Y) (hinv : ∀ g : G, Set.MapsTo (leftShiftOrbit g) Y Y) (g : G) (y : Y) :
    orbitMulSubshiftHomeomorph Y hclosed hinv ⟨leftShiftOrbit g y.1, hinv g y.2⟩ =
      g • orbitMulSubshiftHomeomorph Y hclosed hinv y := by rfl

end OrbitShift

/-! ### Sequential Inverse Limits of Continuous Group Actions -/

/-- A countable inverse sequence of continuous `G`-actions connected by single-step topological
factor maps `bond n : obj (n + 1) → obj n`. -/
structure GroupInverseSeq (G : Type v) [Group G] extends Topology.InverseSeq.{u} where
  /-- Topology on each stage `obj n`. -/
  [top : ∀ n : ℕ, TopologicalSpace (obj n)]
  /-- Left `G`-action on each stage `obj n`. -/
  [act : ∀ n : ℕ, MulAction G (obj n)]
  /-- Continuity of the `G`-action on each stage `obj n`. -/
  [contSMul : ∀ n : ℕ, ContinuousConstSMul G (obj n)]
  /-- Each single-step bonding map is a topological factor map. -/
  factor_bond : ∀ n : ℕ, IsTopologicalFactorMap G (bond n)

attribute [instance] GroupInverseSeq.top GroupInverseSeq.act GroupInverseSeq.contSMul

namespace GroupInverseSeq

section Basic
variable {G : Type v} [Group G]

/-- Every multi-step bonding map of a `GroupInverseSeq` is a topological factor map. -/
theorem isTopologicalFactorMap_bondingMap (C : GroupInverseSeq.{u, v} G) {n m : ℕ} (h : n ≤ m) :
    IsTopologicalFactorMap G (C.bondingMap n m h) := by
  induction h with
  | refl => rw [C.toInverseSeq.bondingMap_self]; exact IsTopologicalFactorMap.id G (C.obj n)
  | @step k hnk ih =>
    have heq : C.bondingMap n (k + 1) (Nat.le_succ_of_le hnk) =
        C.bondingMap n k hnk ∘ C.bond k :=
      funext fun x ↦ C.toInverseSeq.bondingMap_succ_right hnk x
    rw [heq]; exact ih.comp (C.factor_bond k)

/-- The sequential inverse limit of a `GroupInverseSeq`. -/
@[expose] def Limit (C : GroupInverseSeq.{u, v} G) : Type u :=
  Topology.InverseLimit C.toInverseSeq

/-- Definitional unfolding of `PaperLib.Dynamics.GroupInverseSeq.Limit`. -/
theorem limit_def (C : GroupInverseSeq.{u, v} G) :
    C.Limit = Topology.InverseLimit C.toInverseSeq := rfl

namespace Limit

/-- Subspace topology on `C.Limit` inherited from `Topology.InverseLimit C.toInverseSeq`. -/
instance instTopologicalSpace (C : GroupInverseSeq.{u, v} G) :
    TopologicalSpace C.Limit :=
  Topology.InverseLimit.instTopologicalSpace

/-- Hausdorffness of `C.Limit` when every stage `C.obj n` is Hausdorff. -/
instance instT2Space (C : GroupInverseSeq.{u, v} G) [∀ n, T2Space (C.obj n)] :
    T2Space C.Limit :=
  Topology.InverseLimit.instT2Space

/-- Canonical homeomorphism `C.Limit ≃ₜ Topology.InverseLimit C.toInverseSeq`. -/
@[expose] def equiv (C : GroupInverseSeq.{u, v} G) :
    C.Limit ≃ₜ Topology.InverseLimit C.toInverseSeq :=
  Homeomorph.refl (Topology.InverseLimit C.toInverseSeq)

/-- Definitional unfolding of `PaperLib.Dynamics.GroupInverseSeq.Limit.equiv`. -/
theorem equiv_def (C : GroupInverseSeq.{u, v} G) :
    equiv C = Homeomorph.refl (Topology.InverseLimit C.toInverseSeq) := rfl

/-- The `n`-th coordinate projection `C.Limit → C.obj n`. -/
@[expose] def proj (C : GroupInverseSeq.{u, v} G) (n : ℕ) (x : C.Limit) : C.obj n :=
  Topology.InverseLimit.proj C.toInverseSeq n (equiv C x)

/-- Definitional unfolding of `PaperLib.Dynamics.GroupInverseSeq.Limit.proj`. -/
theorem proj_def (C : GroupInverseSeq.{u, v} G) (n : ℕ) :
    proj C n = fun x ↦ Topology.InverseLimit.proj C.toInverseSeq n (equiv C x) := rfl

@[simp, grind =] theorem equiv_apply (C : GroupInverseSeq.{u, v} G) (x : C.Limit) (n : ℕ) :
    equiv C x n = proj C n x := rfl

@[simp, grind =] theorem proj_equiv_symm (C : GroupInverseSeq.{u, v} G)
    (y : Topology.InverseLimit C.toInverseSeq) (n : ℕ) : proj C n ((equiv C).symm y) = y n := rfl

/-- Two threads in `C.Limit` are equal iff all coordinate projections agree. -/
@[ext] theorem ext {C : GroupInverseSeq.{u, v} G} {x y : C.Limit}
    (h : ∀ n : ℕ, proj C n x = proj C n y) : x = y :=
  (equiv C).injective (Topology.InverseLimit.ext h)

@[simp, grind =] theorem bond_proj (C : GroupInverseSeq.{u, v} G) (x : C.Limit) (n : ℕ) :
    C.bond n (proj C (n + 1) x) = proj C n x := Topology.InverseLimit.bond_proj (equiv C x) n

@[simp, grind =] theorem bondingMap_proj (C : GroupInverseSeq.{u, v} G) (x : C.Limit) {n m : ℕ}
    (h : n ≤ m) : C.bondingMap n m h (proj C m x) = proj C n x :=
  Topology.InverseLimit.bondingMap_proj (equiv C x) h

/-- Every coordinate projection `proj C n : C.Limit → C.obj n` is continuous. -/
@[fun_prop] theorem continuous_proj (C : GroupInverseSeq.{u, v} G) (n : ℕ) :
    Continuous (proj C n) := Topology.InverseLimit.continuous_proj n

/-- Universal cone lift into `C.Limit` from a coherent family `f n : Y → C.obj n`. -/
@[expose] def lift (C : GroupInverseSeq.{u, v} G) {Y : Type w} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) (y : Y) : C.Limit :=
  (equiv C).symm (Topology.InverseLimit.lift C.toInverseSeq f hf y)

/-- Definitional unfolding of `PaperLib.Dynamics.GroupInverseSeq.Limit.lift`. -/
theorem lift_def (C : GroupInverseSeq.{u, v} G) {Y : Type w} (f : ∀ n : ℕ, Y → C.obj n)
    (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y) :
    lift C f hf = fun y ↦ (equiv C).symm (Topology.InverseLimit.lift C.toInverseSeq f hf y) := rfl

@[simp, grind =] theorem proj_lift (C : GroupInverseSeq.{u, v} G) {Y : Type w}
    (f : ∀ n : ℕ, Y → C.obj n) (hf : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y)
    (y : Y) (n : ℕ) : proj C n (lift C f hf y) = f n y := rfl

/-- Coordinatewise left `G`-action on `C.Limit`. -/
instance instMulAction (C : GroupInverseSeq.{u, v} G) : MulAction G C.Limit where
  smul g x := lift C (fun n y ↦ g • proj C n y)
    (fun n y ↦ by rw [(C.factor_bond n).1.2 g (proj C (n + 1) y), bond_proj C y n]) x
  one_smul x := ext fun n ↦ one_smul G (proj C n x)
  mul_smul g₁ g₂ x := ext fun n ↦ mul_smul g₁ g₂ (proj C n x)

@[simp, grind =] theorem proj_smul (C : GroupInverseSeq.{u, v} G) (n : ℕ) (g : G) (x : C.Limit) :
    proj C n (g • x) = g • proj C n x := rfl

/-- The coordinatewise `G`-action on `C.Limit` acts by continuous maps. -/
instance instContinuousConstSMul (C : GroupInverseSeq.{u, v} G) :
    ContinuousConstSMul G C.Limit where
  continuous_const_smul g :=
    Topology.InverseLimit.continuous_lift (C := C.toInverseSeq)
      (fun n (x : C.Limit) ↦ g • proj C n x)
      (fun n x ↦ by rw [(C.factor_bond n).1.2 g (proj C (n + 1) x), bond_proj C x n])
      fun n ↦ (continuous_const_smul g).comp (continuous_proj C n)

/-- The universal lift of a coherent family of group-action morphisms is a morphism. -/
theorem isGroupMorphism_lift (C : GroupInverseSeq.{u, v} G) {Y : Type w} [TopologicalSpace Y]
    [MulAction G Y] (f : ∀ n : ℕ, Y → C.obj n)
    (hf_bond : ∀ (n : ℕ) (y : Y), C.bond n (f (n + 1) y) = f n y)
    (hf_morph : ∀ n : ℕ, IsGroupMorphism G (f n)) : IsGroupMorphism G (lift C f hf_bond) :=
  ⟨Topology.InverseLimit.continuous_lift (C := C.toInverseSeq) f hf_bond fun n ↦ (hf_morph n).1,
    fun g y ↦ ext fun n ↦ by simp [(hf_morph n).2 g y]⟩

/-- Every coordinate projection `proj C n : C.Limit → C.obj n` is a group-action morphism. -/
theorem isGroupMorphism_proj (C : GroupInverseSeq.{u, v} G) (n : ℕ) :
    IsGroupMorphism G (proj C n) := ⟨continuous_proj C n, fun g x ↦ proj_smul C n g x⟩

private noncomputable def liftAbove (C : GroupInverseSeq.{u, v} G) (n : ℕ) (a : C.obj n) :
    ∀ d : ℕ, C.obj (n + d)
  | 0 => a
  | d + 1 => Classical.choose ((C.factor_bond (n + d)).2 (liftAbove C n a d))

private lemma bond_liftAbove (C : GroupInverseSeq.{u, v} G) (n : ℕ) (a : C.obj n) (d : ℕ) :
    C.bond (n + d) (liftAbove C n a (d + 1)) = liftAbove C n a d :=
  Classical.choose_spec ((C.factor_bond (n + d)).2 (liftAbove C n a d))

private lemma bond_cast (C : GroupInverseSeq.{u, v} G) {k m : ℕ} (h : k = m)
    (x : C.obj (k + 1)) :
    C.bond m (cast (congrArg C.obj (congrArg Nat.succ h)) x) =
      cast (congrArg C.obj h) (C.bond k x) := by subst h; rfl

private lemma cast_liftAbove_eq (C : GroupInverseSeq.{u, v} G) (n : ℕ) (a : C.obj n)
    {k d₁ d₂ : ℕ} (h1 : n + d₁ = k) (h2 : d₁ = d₂) (h3 : n + d₂ = k) :
    cast (congrArg C.obj h1) (liftAbove C n a d₁) =
      cast (congrArg C.obj h3) (liftAbove C n a d₂) := by subst h2; rfl

/-- Every coordinate projection `proj C n : C.Limit → C.obj n` is a topological factor map. -/
theorem isTopologicalFactorMap_proj (C : GroupInverseSeq.{u, v} G) (n : ℕ) :
    IsTopologicalFactorMap G (proj C n) := by
  refine ⟨isGroupMorphism_proj C n, fun a ↦ ?_⟩
  let seq : ∀ k : ℕ, C.obj k := fun k ↦
    if hk : k ≤ n then C.bondingMap k n hk a
    else cast (congrArg C.obj (Nat.add_sub_cancel' (le_of_not_ge hk))) (liftAbove C n a (k - n))
  have hcoh : ∀ k : ℕ, C.bond k (seq (k + 1)) = seq k := fun k ↦ by
    by_cases hk1 : k + 1 ≤ n
    · have hk : k ≤ n := Nat.le_of_succ_le hk1
      simp only [seq, hk1, hk, ↓reduceDIte]; exact C.toInverseSeq.bondingMap_succ_left hk1 a
    · by_cases hk : k ≤ n
      · have hkn : k = n := Nat.le_antisymm hk (Nat.le_of_lt_succ (lt_of_not_ge hk1))
        subst hkn; simp only [seq, hk1, le_refl, ↓reduceDIte]
        rw [cast_liftAbove_eq C k a (d₂ := 1) (Nat.add_sub_cancel' (Nat.le_succ k)) (by omega) rfl,
          cast_eq, C.toInverseSeq.bondingMap_self, id_eq]
        exact bond_liftAbove C k a 0
      · have hnk : n ≤ k := le_of_not_ge hk
        simp only [seq, hk1, hk, ↓reduceDIte]
        rw [cast_liftAbove_eq C n a (d₂ := (k - n) + 1)
            (Nat.add_sub_cancel' (Nat.le_succ_of_le hnk)) (by omega)
            (congrArg Nat.succ (Nat.add_sub_cancel' hnk)),
          bond_cast C (Nat.add_sub_cancel' hnk), bond_liftAbove C n a (k - n)]
  refine ⟨(equiv C).symm ⟨seq, hcoh⟩, ?_⟩
  change seq n = a; simp only [seq, le_refl, ↓reduceDIte, C.toInverseSeq.bondingMap_self, id_eq]

/-- `C.Limit` is compact whenever every stage `C.obj n` is compact and Hausdorff. -/
theorem compactSpace_of_compact_t2 (C : GroupInverseSeq.{u, v} G)
    [∀ n, CompactSpace (C.obj n)] [∀ n, T2Space (C.obj n)] : CompactSpace C.Limit :=
  Topology.InverseLimit.compactSpace_of_compact_t2 fun n ↦ (C.factor_bond n).1.1

/-- `C.Limit` is nonempty whenever stage `0` is nonempty. -/
theorem nonempty_of_nonempty (C : GroupInverseSeq.{u, v} G) [Nonempty (C.obj 0)] :
    Nonempty C.Limit :=
  let ⟨a⟩ := ‹Nonempty (C.obj 0)›; let ⟨x, _⟩ := (isTopologicalFactorMap_proj C 0).2 a; ⟨x⟩

/-- Levelwise homeomorphisms commuting with the bonding maps induce `C.Limit ≃ₜ D.Limit`. -/
def homeomorphOfLevelwise {C : GroupInverseSeq.{u, v} G} {D : GroupInverseSeq.{w, v} G}
    (e : ∀ n : ℕ, C.obj n ≃ₜ D.obj n)
    (he_bond : ∀ (n : ℕ) (x : C.obj (n + 1)), D.bond n (e (n + 1) x) = e n (C.bond n x)) :
    C.Limit ≃ₜ D.Limit where
  toFun := lift D (fun n x ↦ e n (proj C n x))
    (fun n x ↦ by rw [he_bond n (proj C (n + 1) x), bond_proj C x n])
  invFun := lift C (fun n y ↦ (e n).symm (proj D n y))
    (fun n y ↦ (e n).injective <| by
      rw [← he_bond n, (e (n + 1)).apply_symm_apply, (e n).apply_symm_apply, bond_proj D y n])
  left_inv x := ext fun n ↦ by simp
  right_inv y := ext fun n ↦ by simp
  continuous_toFun := Topology.InverseLimit.continuous_lift (C := D.toInverseSeq) _ _
    fun n ↦ (e n).continuous.comp (continuous_proj C n)
  continuous_invFun := Topology.InverseLimit.continuous_lift (C := C.toInverseSeq) _ _
    fun n ↦ (e n).symm.continuous.comp (continuous_proj D n)

@[simp, grind =] theorem proj_homeomorphOfLevelwise {C : GroupInverseSeq.{u, v} G}
    {D : GroupInverseSeq.{w, v} G} (e : ∀ n : ℕ, C.obj n ≃ₜ D.obj n)
    (he_bond : ∀ (n : ℕ) (x : C.obj (n + 1)), D.bond n (e (n + 1) x) = e n (C.bond n x))
    (x : C.Limit) (n : ℕ) :
    proj D n (homeomorphOfLevelwise e he_bond x) = e n (proj C n x) := by rfl

@[simp, grind =] theorem proj_homeomorphOfLevelwise_symm {C : GroupInverseSeq.{u, v} G}
    {D : GroupInverseSeq.{w, v} G} (e : ∀ n : ℕ, C.obj n ≃ₜ D.obj n)
    (he_bond : ∀ (n : ℕ) (x : C.obj (n + 1)), D.bond n (e (n + 1) x) = e n (C.bond n x))
    (y : D.Limit) (n : ℕ) :
    proj C n ((homeomorphOfLevelwise e he_bond).symm y) = (e n).symm (proj D n y) := by rfl
end Limit

/-- Levelwise `G`-equivariant homeomorphisms commuting with the bonding maps yield a topological
conjugacy between the sequential inverse limits `C.Limit` and `D.Limit`. -/
theorem isTopologicallyConjugateGroup_of_levelwise {C : GroupInverseSeq.{u, v} G}
    {D : GroupInverseSeq.{w, v} G} (e : ∀ n : ℕ, C.obj n ≃ₜ D.obj n)
    (he_smul : ∀ (n : ℕ) (g : G) (x : C.obj n), e n (g • x) = g • e n x)
    (he_bond : ∀ (n : ℕ) (x : C.obj (n + 1)), D.bond n (e (n + 1) x) = e n (C.bond n x)) :
    IsTopologicallyConjugateGroup G C.Limit D.Limit :=
  ⟨Limit.homeomorphOfLevelwise e he_bond, fun g x ↦
    Limit.ext fun n ↦ by simp [he_smul n g (Limit.proj C n x)]⟩
end Basic

section Const
variable (G : Type v) [Group G] (X : Type u) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- Constant inverse sequence of continuous `G`-actions on `X` with identity bonding maps. -/
@[expose] def const : GroupInverseSeq.{u, v} G where
  toInverseSeq := Topology.InverseSeq.const X
  top _ := inferInstance
  act _ := inferInstance
  contSMul _ := inferInstance
  factor_bond _ := IsTopologicalFactorMap.id G X

/-- Definitional unfolding of `PaperLib.Dynamics.GroupInverseSeq.const`. -/
theorem const_def : const G X =
    { toInverseSeq := Topology.InverseSeq.const X, top := fun _ ↦ inferInstance
      act := fun _ ↦ inferInstance, contSMul := fun _ ↦ inferInstance
      factor_bond := fun _ ↦ IsTopologicalFactorMap.id G X } := rfl

@[simp, grind =] theorem const_obj (n : ℕ) : (const G X).obj n = X := rfl

@[simp, grind =] theorem const_bond (n : ℕ) : (const G X).bond n = id := rfl

/-- The inverse limit of a constant `GroupInverseSeq` on `X` is topologically conjugate to `X`. -/
theorem isTopologicallyConjugateGroup_const :
    IsTopologicallyConjugateGroup G (const G X).Limit X :=
  ⟨Topology.InverseLimit.homeomorphConst X, fun _ _ ↦ rfl⟩
end Const

section NonVacuity
open scoped PaperLib.SymbolicDynamics.FullShift.EffectiveDynamics

/-- Non-vacuity witness on `Unit`: the constant inverse sequence on `Unit` with trivial
`Multiplicative ℤ`-action has a compact, nonempty limit topologically conjugate to `Unit`. -/
theorem exists_groupInverseSeq_const_unit :
    ∃ C : GroupInverseSeq.{0, 0} (Multiplicative ℤ),
      CompactSpace C.Limit ∧ Nonempty C.Limit ∧
      IsTopologicallyConjugateGroup (Multiplicative ℤ) C.Limit Unit := by
  let _ : MulAction (Multiplicative ℤ) Unit :=
    { smul _ x := x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  let _ : ContinuousConstSMul (Multiplicative ℤ) Unit := ⟨fun _ ↦ continuous_id⟩
  let C := const (Multiplicative ℤ) Unit
  have _ : ∀ n, CompactSpace (C.obj n) := fun _ ↦ inferInstanceAs (CompactSpace Unit)
  have _ : ∀ n, T2Space (C.obj n) := fun _ ↦ inferInstanceAs (T2Space Unit)
  have _ : Nonempty (C.obj 0) := inferInstanceAs (Nonempty Unit)
  exact ⟨C, Limit.compactSpace_of_compact_t2 C, Limit.nonempty_of_nonempty C,
    isTopologicallyConjugateGroup_const (Multiplicative ℤ) Unit⟩

/-- Non-vacuity witness on the full shift `⊤ : MulSubshift Bool (Multiplicative ℤ)`: a
nontrivial, compact, Hausdorff, nonempty `GroupInverseSeq` of left-shift actions whose limit is
nontrivial and topologically conjugate to the full shift. -/
theorem exists_nontrivial_groupInverseSeq_fullShift :
    ∃ C : GroupInverseSeq.{0, 0} (Multiplicative ℤ),
      CompactSpace C.Limit ∧ T2Space C.Limit ∧ Nonempty C.Limit ∧ Nontrivial C.Limit ∧
      IsTopologicallyConjugateGroup (Multiplicative ℤ) C.Limit
        (⊤ : _root_.SymbolicDynamics.FullShift.MulSubshift Bool (Multiplicative ℤ)) := by
  let X : _root_.SymbolicDynamics.FullShift.MulSubshift Bool (Multiplicative ℤ) := ⊤
  let C := const (Multiplicative ℤ) X
  have _ : Nonempty X := ⟨⟨fun _ ↦ false, trivial⟩⟩
  have _ : Nontrivial X :=
    ⟨⟨fun _ ↦ false, trivial⟩, ⟨fun _ ↦ true, trivial⟩, fun h ↦
      Bool.false_ne_true (congrFun (congrArg Subtype.val h) 1)⟩
  have _ : ∀ n, CompactSpace (C.obj n) := fun _ ↦ inferInstanceAs (CompactSpace X)
  have _ : ∀ n, T2Space (C.obj n) := fun _ ↦ inferInstanceAs (T2Space X)
  have _ : Nonempty (C.obj 0) := ‹Nonempty X›
  have hntLim : Nontrivial C.Limit :=
    (Topology.InverseLimit.homeomorphConst X).symm.injective.nontrivial
  exact ⟨C, Limit.compactSpace_of_compact_t2 C, inferInstance, Limit.nonempty_of_nonempty C, hntLim,
    isTopologicallyConjugateGroup_const (Multiplicative ℤ) X⟩

end NonVacuity

end GroupInverseSeq

end Dynamics

end PaperLib
