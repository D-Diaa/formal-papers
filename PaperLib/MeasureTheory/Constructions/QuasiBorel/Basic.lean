module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

import Mathlib.Data.Nat.Pairing

/-!
# Quasi-Borel Spaces, Lattice Structure, Borel Embeddings, and Bundled Morphisms

Following Heunen, Kammar, Staton, and Yang (*A Convenient Category for Higher-Order Probability
Theory*, LICS 2017), this module develops the core theory of **quasi-Borel spaces** under standard
Lean axioms:

1. **`QuasiBorelSpace`**: a carrier `X` equipped with a set `randomEl : Set (ℝ → X)` of admissible
   random elements closed under constants, precomposition by Borel-measurable maps `ℝ → ℝ`, and
   countable Borel gluing along measurable partitions `P : ℝ → ℕ` (equivalently, pairwise-disjoint
   measurable covers `(U n)_{n ∈ ℕ}` of `ℝ`, `isRandom_of_partition`).
2. **Complete lattice & extremal structures**: `QuasiBorelSpace X` forms a `CompleteLattice` via the
   Galois insertion `generateFrom ⊣ randomEl`, with discrete (`⊥`, countable-range maps with Borel
   fibers) and coarse (`⊤`, all functions `ℝ → X`) endpoints, arbitrary `sInf`/`iInf`/`sSup`/`iSup`,
   and induced/coinduced constructions.
3. **Borel spaces & standard constructions**: `borelQbs X` (making random elements precisely Borel
   measurable maps `ℝ → X`), induced/subspace, coinduced/quotient, product, indexed product
   `∀ i, X i`, sum `X ⊕ Y`, and sigma `Σ i, X i` quasi-Borel spaces with full characterization
   lemmas.
4. **Morphisms and equivalences**: `IsQbsHom`, bundled quasi-Borel morphisms `QbsHom X Y`
   (`FunLike`, `@[ext]`, product and coproduct combinators, `QbsHom.piEquiv`), and bundled
   quasi-Borel isomorphisms `QbsEquiv X Y` (`X ≃ᵩ Y`, `EquivLike`, structural equivalences).

## Main definitions

* `PaperLib.MeasureTheory.QuasiBorelSpace`, `PaperLib.MeasureTheory.IsRandom`.
* `PaperLib.MeasureTheory.QuasiBorelSpace.instPartialOrder`,
  `PaperLib.MeasureTheory.QuasiBorelSpace.generateFrom`,
  `PaperLib.MeasureTheory.QuasiBorelSpace.giGenerateFrom`,
  `PaperLib.MeasureTheory.QuasiBorelSpace.instCompleteLattice`.
* `PaperLib.MeasureTheory.borelQbs`, `PaperLib.MeasureTheory.QuasiBorelSpace.induced`,
  `PaperLib.MeasureTheory.QuasiBorelSpace.coinduced`,
  `PaperLib.MeasureTheory.instQuasiBorelSpaceSubtype`,
  `PaperLib.MeasureTheory.instQuasiBorelSpaceProd`,
  `PaperLib.MeasureTheory.instQuasiBorelSpacePi`,
  `PaperLib.MeasureTheory.instQuasiBorelSpaceSum`,
  `PaperLib.MeasureTheory.instQuasiBorelSpaceSigma`,
  `PaperLib.MeasureTheory.instQuasiBorelSpaceQuotient`.
* `PaperLib.MeasureTheory.IsQbsHom`, `PaperLib.MeasureTheory.QbsHom`,
  `PaperLib.MeasureTheory.QbsEquiv`.

## Main results

* `PaperLib.MeasureTheory.isRandom_def`, `PaperLib.MeasureTheory.isRandom_of_partition`,
  `PaperLib.MeasureTheory.isRandom_piecewise`.
* `PaperLib.MeasureTheory.isRandom_sInf_iff`, `PaperLib.MeasureTheory.isRandom_iInf_iff`,
  `PaperLib.MeasureTheory.isRandom_top`, `PaperLib.MeasureTheory.isRandom_bot_iff`.
* `PaperLib.MeasureTheory.isRandom_borelQbs_iff`, `PaperLib.MeasureTheory.borelQbs_anti`,
  `PaperLib.MeasureTheory.isRandom_quotient_iff`, `PaperLib.MeasureTheory.isRandom_sum_iff`.
* `PaperLib.MeasureTheory.isQbsHom_borelQbs_of_measurable`,
  `PaperLib.MeasureTheory.measurable_iff_isQbsHom_borelQbs_real`,
  `PaperLib.MeasureTheory.QbsHom.piEquiv`.

## Notation

* `X ≃ᵩ Y`: bundled quasi-Borel equivalence `PaperLib.MeasureTheory.QbsEquiv X Y`, scoped to
  `PaperLib.MeasureTheory`.

## References

* C. Heunen, O. Kammar, S. Staton, and H. Yang, *A Convenient Category for Higher-Order
  Probability Theory*, Proceedings of the 32nd Annual ACM/IEEE Symposium on Logic in Computer
  Science (LICS), 2017, `doi:10.1109/lics.2017.8005137`.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021,
  `doi:10.1007/978-3-030-61871-1`.
* A. S. Kechris, *Classical Descriptive Set Theory*, GTM 156, Springer, 1995,
  `doi:10.1007/978-1-4612-4190-4`.
-/

public section

open Function Set

namespace PaperLib.MeasureTheory

noncomputable section

/-! ### 1. Definition and Basic Closure Properties of `QuasiBorelSpace` -/

/-- A **quasi-Borel space** structure on a type `X`, specifying the set `randomEl ⊆ (ℝ → X)` of
admissible random elements closed under constants, Borel precomposition, and countable Borel gluing.
-/
@[ext]
class QuasiBorelSpace (X : Type*) where
  /-- The set of admissible random elements `ℝ → X`. -/
  randomEl : Set (ℝ → X)
  /-- Every constant map `ℝ → X` is an admissible random element. -/
  const_mem : ∀ x : X, (fun _ : ℝ ↦ x) ∈ randomEl
  /-- Admissible random elements are closed under precomposition by Borel measurable maps `ℝ → ℝ`.
  -/
  comp_mem : ∀ {α : ℝ → X} {f : ℝ → ℝ}, Measurable f → α ∈ randomEl → (α ∘ f) ∈ randomEl
  /-- Admissible random elements are closed under countable Borel gluing along measurable maps
  `P : ℝ → ℕ`. -/
  gluing_mem : ∀ {P : ℝ → ℕ} {α : ℕ → ℝ → X},
    Measurable P → (∀ n, α n ∈ randomEl) → (fun r ↦ α (P r) r) ∈ randomEl

/-- Predicate asserting that `α : ℝ → X` is an admissible random element of `X`. -/
@[expose]
def IsRandom {X : Type*} [q : QuasiBorelSpace X] (α : ℝ → X) : Prop :=
  α ∈ q.randomEl

/-- Definitional unfolding of `IsRandom`. -/
theorem isRandom_def {X : Type*} [q : QuasiBorelSpace X] (α : ℝ → X) :
    IsRandom α = (α ∈ q.randomEl) := rfl

section BasicClosure

variable {X : Type*} [QuasiBorelSpace X]

/-- Every constant map `ℝ → X` is random. -/
@[simp]
theorem isRandom_const (x : X) : IsRandom (fun _ : ℝ ↦ x) :=
  QuasiBorelSpace.const_mem x

/-- Precomposing a random element `α : ℝ → X` by a Borel measurable map `f : ℝ → ℝ` yields a random
element. -/
theorem isRandom_comp {α : ℝ → X} {f : ℝ → ℝ} (hf : Measurable f) (hα : IsRandom α) :
    IsRandom (α ∘ f) :=
  QuasiBorelSpace.comp_mem hf hα

/-- Gluing a countable family `(α n)_{n ∈ ℕ}` of random elements along a measurable partition
selector `P : ℝ → ℕ` yields a random element. -/
theorem isRandom_gluing {P : ℝ → ℕ} {α : ℕ → ℝ → X} (hP : Measurable P)
    (hα : ∀ n, IsRandom (α n)) : IsRandom (fun r ↦ α (P r) r) :=
  QuasiBorelSpace.gluing_mem hP hα

/-- A map `β : ℝ → X` agreeing with random elements `α n` on the pieces of a countable measurable
partition `U : ℕ → Set ℝ` covering `Set.univ` is itself random. -/
theorem isRandom_of_partition {U : ℕ → Set ℝ} (hU_meas : ∀ n, MeasurableSet (U n))
    (hU_disj : Pairwise (Disjoint on U)) (hU_cov : (⋃ n, U n) = Set.univ)
    {α : ℕ → ℝ → X} (hα : ∀ n, IsRandom (α n)) {β : ℝ → X}
    (hβ : ∀ n r, r ∈ U n → β r = α n r) : IsRandom β := by
  classical
  have hmem : ∀ r : ℝ, ∃ n, r ∈ U n := fun r ↦ Set.mem_iUnion.mp (hU_cov ▸ Set.mem_univ r)
  let P : ℝ → ℕ := fun r ↦ Nat.find (hmem r)
  have hP_pre : ∀ n : ℕ, P ⁻¹' {n} = U n := by
    intro n; ext r; constructor
    · intro hn
      change Nat.find (hmem r) = n at hn
      exact hn ▸ Nat.find_spec (hmem r)
    · intro hr
      change Nat.find (hmem r) = n
      have hspec := Nat.find_spec (hmem r)
      by_contra hne
      exact (hU_disj hne).le_bot ⟨hspec, hr⟩
  have hP_meas : Measurable P := by
    refine measurable_to_countable' fun n ↦ ?_
    simpa only [hP_pre n] using hU_meas n
  have h_eq : β = fun r ↦ α (P r) r := funext fun r ↦ hβ (P r) r (Nat.find_spec (hmem r))
  rw [h_eq]
  exact isRandom_gluing hP_meas hα

/-- Two random elements glued along a measurable subset `S ⊆ ℝ` yield a random element. -/
theorem isRandom_piecewise {S : Set ℝ} (hS : MeasurableSet S) {α₁ α₂ : ℝ → X}
    (h₁ : IsRandom α₁) (h₂ : IsRandom α₂) [DecidablePred (· ∈ S)] :
    IsRandom (fun r ↦ if r ∈ S then α₁ r else α₂ r) := by
  let U : ℕ → Set ℝ := fun
    | 0 => S
    | 1 => Sᶜ
    | _ + 2 => ∅
  refine isRandom_of_partition
    (U := U)
    (fun | 0 => hS | 1 => hS.compl | _ + 2 => MeasurableSet.empty)
    (fun i j hij ↦ by
      rcases i with _ | _ | i <;> rcases j with _ | _ | j
      · exact absurd rfl hij
      · exact disjoint_compl_right
      · exact disjoint_empty _
      · exact disjoint_compl_left
      · exact absurd rfl hij
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact empty_disjoint _
      · exact empty_disjoint _)
    (by
      ext r; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hr : r ∈ S
      · exact ⟨0, hr⟩
      · exact ⟨1, hr⟩)
    (α := fun | 0 => α₁ | _ + 1 => α₂)
    (fun | 0 => h₁ | _ + 1 => h₂)
    (fun n r hr ↦ by
      rcases n with _ | _ | n
      · simp [show r ∈ S from hr]
      · simp [show r ∉ S from hr]
      · exact False.elim hr)

end BasicClosure

/-! ### 2. Partial Order, Galois Insertion, and Complete Lattice Structure -/

namespace QuasiBorelSpace

/-- Fineness partial order on `QuasiBorelSpace X`: `q₁ ≤ q₂` means every random element of `q₁` is
also a random element of `q₂`. -/
instance instPartialOrder (X : Type*) : PartialOrder (QuasiBorelSpace X) :=
  PartialOrder.lift (@QuasiBorelSpace.randomEl X) fun _ _ ↦ QuasiBorelSpace.ext

/-- Characterization of `q₁ ≤ q₂` in terms of inclusion of random-element sets. -/
theorem le_def {X : Type*} {q₁ q₂ : QuasiBorelSpace X} : q₁ ≤ q₂ ↔ q₁.randomEl ⊆ q₂.randomEl :=
  Iff.rfl

/-- Characterization of `q₁ ≤ q₂` via `IsRandom`. -/
theorem le_iff {X : Type*} {q₁ q₂ : QuasiBorelSpace X} :
    q₁ ≤ q₂ ↔ ∀ α : ℝ → X, @IsRandom X q₁ α → @IsRandom X q₂ α :=
  Iff.rfl

private lemma measurable_pair_comp {P : ℝ → ℕ} {Q : ℕ → ℝ → ℕ}
    (hP : Measurable P) (hQ : ∀ n, Measurable (Q n)) :
    Measurable fun r ↦ Nat.pair (P r) (Q (P r) r) := by
  refine measurable_to_countable' fun c ↦ ?_
  have hpre : (fun r ↦ Nat.pair (P r) (Q (P r) r)) ⁻¹' {c} =
      P ⁻¹' {c.unpair.1} ∩ Q c.unpair.1 ⁻¹' {c.unpair.2} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff]
    constructor
    · intro h
      have hu := congrArg Nat.unpair h
      rw [Nat.unpair_pair] at hu
      have h1 : P r = c.unpair.1 := congrArg Prod.fst hu
      have h2 : Q (P r) r = c.unpair.2 := congrArg Prod.snd hu
      exact ⟨h1, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Nat.pair_unpair]
  rw [hpre]
  exact (hP (measurableSet_singleton _)).inter (hQ c.unpair.1 (measurableSet_singleton _))

/-- The coarsest quasi-Borel structure on `X` containing a given family `S : Set (ℝ → X)` of random
elements, explicitly constructed as countable Borel gluings of constants and Borel-reparametrized
elements of `S`. -/
@[expose, instance_reducible]
def generateFrom {X : Type*} (S : Set (ℝ → X)) : QuasiBorelSpace X where
  randomEl := {α : ℝ → X | ∃ (P : ℝ → ℕ) (β : ℕ → ℝ → X), Measurable P ∧
    (∀ n, (∃ x : X, β n = fun _ ↦ x) ∨ (∃ γ ∈ S, ∃ f : ℝ → ℝ, Measurable f ∧ β n = γ ∘ f)) ∧
    ∀ r, α r = β (P r) r}
  const_mem x := ⟨fun _ ↦ 0, fun _ _ ↦ x, measurable_const,
    fun _ ↦ Or.inl ⟨x, rfl⟩, fun _ ↦ rfl⟩
  comp_mem {α g} hg hα := by
    obtain ⟨P, β, hP, hβ, hα_eq⟩ := hα
    refine ⟨P ∘ g, fun n ↦ β n ∘ g, hP.comp hg, fun n ↦ ?_, fun r ↦ hα_eq (g r)⟩
    dsimp only
    rcases hβ n with ⟨x, hx⟩ | ⟨γ, hγ, f, hf, hβn⟩
    · exact Or.inl ⟨x, by rw [hx]; rfl⟩
    · exact Or.inr ⟨γ, hγ, f ∘ g, hf.comp hg, by rw [hβn]; rfl⟩
  gluing_mem {P α} hP hα := by
    classical
    choose Q hQ using hα
    let βs : ℕ → ℕ → ℝ → X := fun k ↦ (hQ k).choose
    have hQ_meas : ∀ k, Measurable (Q k) := fun k ↦ (hQ k).choose_spec.1
    have hβ_spec : ∀ k n, (∃ x : X, βs k n = fun _ ↦ x) ∨
        (∃ γ ∈ S, ∃ f : ℝ → ℝ, Measurable f ∧ βs k n = γ ∘ f) :=
      fun k ↦ (hQ k).choose_spec.2.1
    have hα_eq : ∀ k r, α k r = βs k (Q k r) r := fun k ↦ (hQ k).choose_spec.2.2
    refine ⟨fun r ↦ Nat.pair (P r) (Q (P r) r), fun c ↦ βs c.unpair.1 c.unpair.2,
      measurable_pair_comp hP hQ_meas, fun c ↦ hβ_spec c.unpair.1 c.unpair.2, fun r ↦ ?_⟩
    dsimp only
    rw [Nat.unpair_pair, hα_eq]

/-- Definitional characterization of random elements in `generateFrom S`. -/
theorem isRandom_generateFrom_iff {X : Type*} {S : Set (ℝ → X)} {α : ℝ → X} :
    @IsRandom X (generateFrom S) α ↔ ∃ (P : ℝ → ℕ) (β : ℕ → ℝ → X), Measurable P ∧
      (∀ n, (∃ x : X, β n = fun _ ↦ x) ∨ (∃ γ ∈ S, ∃ f : ℝ → ℝ, Measurable f ∧ β n = γ ∘ f)) ∧
      ∀ r, α r = β (P r) r :=
  Iff.rfl

/-- Every generator `γ ∈ S` is random in `generateFrom S`. -/
theorem isRandom_of_mem_generateFrom {X : Type*} {S : Set (ℝ → X)} {γ : ℝ → X} (hγ : γ ∈ S) :
    @IsRandom X (generateFrom S) γ :=
  ⟨fun _ ↦ 0, fun _ ↦ γ, measurable_const,
    fun _ ↦ Or.inr ⟨γ, hγ, _root_.id, measurable_id, rfl⟩, fun _ ↦ rfl⟩

/-- Adjunction condition for `generateFrom S ≤ q`. -/
theorem generateFrom_le_iff {X : Type*} {S : Set (ℝ → X)} {q : QuasiBorelSpace X} :
    generateFrom S ≤ q ↔ S ⊆ q.randomEl := by
  refine ⟨fun h γ hγ ↦ le_iff.mp h γ (isRandom_of_mem_generateFrom hγ), ?_⟩
  intro h
  refine le_iff.mpr fun α ⟨P, β, hP, hβ, hα_eq⟩ ↦ ?_
  have hβ_mem : ∀ n, @IsRandom X q (β n) := fun n ↦ by
    rcases hβ n with ⟨x, hx⟩ | ⟨γ, hγ, f, hf, hβn⟩
    · exact hx ▸ @isRandom_const X q x
    · exact hβn ▸ @isRandom_comp X q γ f hf (h hγ)
  have hα' : α = fun r ↦ β (P r) r := funext hα_eq
  rw [hα']
  exact @isRandom_gluing X q P β hP hβ_mem

/-- The Galois insertion `generateFrom ⊣ randomEl` on `QuasiBorelSpace X`. -/
@[expose]
def giGenerateFrom (X : Type*) :
    GaloisInsertion (generateFrom (X := X)) (@QuasiBorelSpace.randomEl X) where
  choice S hS :=
    { randomEl := S
      const_mem := fun x ↦ hS (@isRandom_const X (generateFrom S) x)
      comp_mem := fun hf hα ↦
        hS (@isRandom_comp X (generateFrom S) _ _ hf (isRandom_of_mem_generateFrom hα))
      gluing_mem := fun hP hα ↦
        hS (@isRandom_gluing X (generateFrom S) _ _ hP fun n ↦
          isRandom_of_mem_generateFrom (hα n)) }
  gc _ _ := generateFrom_le_iff
  le_l_u _ _ h := isRandom_of_mem_generateFrom h
  choice_eq _ h :=
    QuasiBorelSpace.ext (Set.Subset.antisymm (fun _ hα ↦ isRandom_of_mem_generateFrom hα) h)

/-- Complete lattice structure on `QuasiBorelSpace X`, with `⊥` discrete and `⊤` coarse. -/
instance instCompleteLattice (X : Type*) : CompleteLattice (QuasiBorelSpace X) :=
  (giGenerateFrom X).liftCompleteLattice

end QuasiBorelSpace

section LatticeAPI

open QuasiBorelSpace

private lemma isRandom_iff_generateFrom_le {X : Type*} (q : QuasiBorelSpace X) (α : ℝ → X) :
    @IsRandom X q α ↔ generateFrom {α} ≤ q := by
  rw [generateFrom_le_iff, Set.singleton_subset_iff]
  rfl

/-- In the infimum `sInf Q` of quasi-Borel spaces, `α` is random iff it is random in every
member of `Q`. -/
theorem isRandom_sInf_iff {X : Type*} {Q : Set (QuasiBorelSpace X)} {α : ℝ → X} :
    @IsRandom X (sInf Q) α ↔ ∀ q ∈ Q, @IsRandom X q α := by
  simp only [isRandom_iff_generateFrom_le, le_sInf_iff]

/-- In the indexed infimum `⨅ i, q i`, `α` is random iff it is random in `q i` for all `i`. -/
theorem isRandom_iInf_iff {X : Type*} {ι : Sort*} {q : ι → QuasiBorelSpace X} {α : ℝ → X} :
    @IsRandom X (⨅ i, q i) α ↔ ∀ i, @IsRandom X (q i) α := by
  rw [iInf, isRandom_sInf_iff, Set.forall_mem_range]

/-- In the binary infimum `q₁ ⊓ q₂`, `α` is random iff it is random in both `q₁` and `q₂`. -/
theorem isRandom_inf_iff {X : Type*} {q₁ q₂ : QuasiBorelSpace X} {α : ℝ → X} :
    @IsRandom X (q₁ ⊓ q₂) α ↔ @IsRandom X q₁ α ∧ @IsRandom X q₂ α := by
  rw [inf_eq_iInf, isRandom_iInf_iff, Bool.forall_bool, and_comm]

/-- Every function `ℝ → X` is random in the coarse quasi-Borel space `⊤`. -/
@[simp]
theorem isRandom_top {X : Type*} (α : ℝ → X) : @IsRandom X ⊤ α :=
  (isRandom_iff_generateFrom_le ⊤ α).mpr le_top

/-- In the coarse quasi-Borel space `⊤`, every map `ℝ → X` is random. -/
theorem isRandom_top_iff {X : Type*} {α : ℝ → X} : @IsRandom X ⊤ α ↔ True :=
  iff_true_intro (isRandom_top α)

/-- In the discrete quasi-Borel space `⊥`, `α : ℝ → X` is random iff it factors as `r ↦ x (P r)`
for a measurable partition selector `P : ℝ → ℕ` and a countable sequence `x : ℕ → X`. -/
theorem isRandom_bot_iff {X : Type*} {α : ℝ → X} :
    @IsRandom X ⊥ α ↔ ∃ (P : ℝ → ℕ) (x : ℕ → X), Measurable P ∧ ∀ r, α r = x (P r) := by
  have hbot : (⊥ : QuasiBorelSpace X) = generateFrom ∅ :=
    (bot_unique (generateFrom_le_iff.mpr (Set.empty_subset _))).symm
  rw [hbot, isRandom_generateFrom_iff]
  refine ⟨fun ⟨P, β, hP, hβ, hα⟩ ↦ ?_, fun ⟨P, x, hP, hα⟩ ↦
    ⟨P, fun n _ ↦ x n, hP, fun n ↦ Or.inl ⟨x n, rfl⟩, hα⟩⟩
  classical
  choose x hx using fun n ↦ (hβ n).resolve_right fun ⟨_, hγ, _⟩ ↦ hγ
  exact ⟨P, x, hP, fun r ↦ by rw [hα r, hx (P r)]⟩

end LatticeAPI

/-! ### 3. Borel Quasi-Borel Structure, Induced/Coinduced, Products, Coproducts, and Quotients -/

section BorelQbs

/-- The **Borel quasi-Borel space** associated to a measurable space `X`: its random elements are
precisely the measurable functions `ℝ → X`. -/
@[expose, instance_reducible]
def borelQbs (X : Type*) [MeasurableSpace X] : QuasiBorelSpace X where
  randomEl := {α : ℝ → X | Measurable α}
  const_mem _ := measurable_const
  comp_mem hf hα := hα.comp hf
  gluing_mem {P α} hP hα s hs := by
    have hpre : (fun r ↦ α (P r) r) ⁻¹' s = ⋃ n : ℕ, (P ⁻¹' {n} ∩ α n ⁻¹' s) := by
      ext r; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun hr ↦ ⟨P r, rfl, hr⟩, fun ⟨_, hPn, hr⟩ ↦ hPn ▸ hr⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun n ↦
      (hP (measurableSet_singleton n)).inter (hα n hs)

/-- Characterization of random elements in `borelQbs X`: `IsRandom α ↔ Measurable α`. -/
@[simp, grind =]
theorem isRandom_borelQbs_iff {X : Type*} [MeasurableSpace X] {α : ℝ → X} :
    @IsRandom X (borelQbs X) α ↔ Measurable α :=
  Iff.rfl

/-- `borelQbs` is antitone in the σ-algebra: a coarser σ-algebra admits more measurable probes. -/
theorem borelQbs_anti {X : Type*} {m₁ m₂ : MeasurableSpace X} (h : m₁ ≤ m₂) :
    @borelQbs X m₂ ≤ @borelQbs X m₁ :=
  QuasiBorelSpace.le_def.mpr fun _ hα ↦ Measurable.mono hα le_rfl h

end BorelQbs

section InducedCoinduced

namespace QuasiBorelSpace

/-- Pullback (induced) quasi-Borel space along `f : Y → X`: `β : ℝ → Y` is random iff `f ∘ β` is
random in `X`. -/
@[expose, instance_reducible]
def induced {X Y : Type*} [QuasiBorelSpace X] (f : Y → X) : QuasiBorelSpace Y where
  randomEl := {β : ℝ → Y | IsRandom (f ∘ β)}
  const_mem y := isRandom_const (f y)
  comp_mem {_ g} hg hβ := by
    change IsRandom (f ∘ (_ ∘ g))
    rw [← Function.comp_assoc]
    exact isRandom_comp hg hβ
  gluing_mem {P α} hP hβ := by
    change IsRandom (fun r ↦ f (α (P r) r))
    exact isRandom_gluing hP fun n ↦ hβ n

/-- Characterization of random elements in `QuasiBorelSpace.induced f`. -/
theorem isRandom_induced_iff {X Y : Type*} [QuasiBorelSpace X] {f : Y → X} {β : ℝ → Y} :
    @IsRandom Y (induced f) β ↔ IsRandom (f ∘ β) :=
  Iff.rfl

/-- Pushforward (coinduced) quasi-Borel space along `f : X → Y`, generated by
`{f ∘ α | IsRandom α}`. -/
@[expose, instance_reducible]
def coinduced {X Y : Type*} [QuasiBorelSpace X] (f : X → Y) : QuasiBorelSpace Y :=
  generateFrom {β : ℝ → Y | ∃ α : ℝ → X, IsRandom α ∧ β = f ∘ α}

/-- Every pushforward `f ∘ α` of a random element `α` of `X` is random in `coinduced f`. -/
theorem isRandom_comp_coinduced {X Y : Type*} [QuasiBorelSpace X] (f : X → Y) {α : ℝ → X}
    (hα : IsRandom α) : @IsRandom Y (coinduced f) (f ∘ α) :=
  isRandom_of_mem_generateFrom ⟨α, hα, rfl⟩

/-- `coinduced f` on `Y` is below `q` iff `f` sends random elements of `X` to random elements
of `q`. -/
theorem coinduced_le_iff {X Y : Type*} [QuasiBorelSpace X] (f : X → Y) {q : QuasiBorelSpace Y} :
    coinduced f ≤ q ↔ ∀ α : ℝ → X, IsRandom α → @IsRandom Y q (f ∘ α) := by
  rw [coinduced, generateFrom_le_iff]
  refine ⟨fun h α hα ↦ h ⟨α, hα, rfl⟩, fun h β ⟨α, hα, hβ⟩ ↦ hβ ▸ h α hα⟩

/-- Inducing along a composition equals iterated inducing. -/
theorem induced_comp {X Y Z : Type*} [QuasiBorelSpace X] (f : Z → Y) (g : Y → X) :
    induced (g ∘ f) = @induced Y Z (induced g) f :=
  QuasiBorelSpace.ext rfl

end QuasiBorelSpace

end InducedCoinduced

/-! ### 4. Subtypes, Products, Indexed Products, Sums, Sigma Types, and Quotients -/

section SubtypeProdPiSumSigmaQuotient

open QuasiBorelSpace

/-- Subspace quasi-Borel structure on `Subtype P` induced by `Subtype.val`. -/
instance instQuasiBorelSpaceSubtype {X : Type*} [QuasiBorelSpace X] {P : X → Prop} :
    QuasiBorelSpace (Subtype P) :=
  induced Subtype.val

/-- A map `α : ℝ → Subtype P` is random iff `Subtype.val ∘ α` is random in `X`. -/
@[simp]
theorem isRandom_subtype_iff {X : Type*} [QuasiBorelSpace X] {P : X → Prop}
    {α : ℝ → Subtype P} : IsRandom α ↔ IsRandom (Subtype.val ∘ α) :=
  Iff.rfl

/-- Product quasi-Borel structure on `X × Y`: `α` is random iff both projections are random. -/
instance instQuasiBorelSpaceProd {X Y : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y] :
    QuasiBorelSpace (X × Y) :=
  induced Prod.fst ⊓ induced Prod.snd

/-- A map `α : ℝ → X × Y` is random iff `Prod.fst ∘ α` and `Prod.snd ∘ α` are both random. -/
@[simp]
theorem isRandom_prod_iff {X Y : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y]
    {α : ℝ → X × Y} : IsRandom α ↔ IsRandom (Prod.fst ∘ α) ∧ IsRandom (Prod.snd ∘ α) :=
  isRandom_inf_iff

/-- Indexed product quasi-Borel structure on `∀ i, X i`: `α` is random iff each coordinate
`r ↦ α r i` is random. -/
instance instQuasiBorelSpacePi {ι : Type*} {X : ι → Type*} [∀ i, QuasiBorelSpace (X i)] :
    QuasiBorelSpace (∀ i, X i) :=
  ⨅ i, induced (Function.eval i)

/-- A map `α : ℝ → ∀ i, X i` is random iff `r ↦ α r i` is random for every `i`. -/
theorem isRandom_pi_iff {ι : Type*} {X : ι → Type*} [∀ i, QuasiBorelSpace (X i)]
    {α : ℝ → ∀ i, X i} : IsRandom α ↔ ∀ i, IsRandom (fun r ↦ α r i) :=
  isRandom_iInf_iff

/-- Coproduct quasi-Borel structure on `X ⊕ Y`. -/
instance instQuasiBorelSpaceSum {X Y : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y] :
    QuasiBorelSpace (X ⊕ Y) :=
  coinduced Sum.inl ⊔ coinduced Sum.inr

/-- Indexed sum quasi-Borel structure on `Σ i, X i`. -/
instance instQuasiBorelSpaceSigma {ι : Type*} {X : ι → Type*} [∀ i, QuasiBorelSpace (X i)] :
    QuasiBorelSpace (Σ i, X i) :=
  ⨆ i, coinduced (Sigma.mk i)

/-- Quotient quasi-Borel structure on `Quotient s`, coinduced by `Quotient.mk s`. -/
instance instQuasiBorelSpaceQuotient {X : Type*} [QuasiBorelSpace X] (s : Setoid X) :
    QuasiBorelSpace (Quotient s) :=
  coinduced (Quotient.mk s)

@[instance_reducible]
private def quotientRandomCarrier {X : Type*} [QuasiBorelSpace X] (s : Setoid X) :
    QuasiBorelSpace (Quotient s) where
  randomEl := {α : ℝ → Quotient s | ∃ β : ℝ → X, IsRandom β ∧ α = Quotient.mk s ∘ β}
  const_mem := fun q ↦ Quotient.inductionOn q fun x ↦ ⟨fun _ ↦ x, isRandom_const x, rfl⟩
  comp_mem := fun {α f} hf ⟨β, hβ, hα⟩ ↦
    ⟨β ∘ f, isRandom_comp hf hβ, by rw [hα, Function.comp_assoc]⟩
  gluing_mem := fun {P α} hP hα ↦ by
    classical
    choose β hβ_rand hβ_eq using hα
    refine ⟨fun r ↦ β (P r) r, isRandom_gluing hP hβ_rand, funext fun r ↦ ?_⟩
    exact congrFun (hβ_eq (P r)) r

/-- In `Quotient s`, a map `α : ℝ → Quotient s` is random if and only if it lifts globally to a
random element `β : ℝ → X`. -/
theorem isRandom_quotient_iff {X : Type*} [QuasiBorelSpace X] {s : Setoid X}
    {α : ℝ → Quotient s} :
    IsRandom α ↔ ∃ β : ℝ → X, IsRandom β ∧ α = Quotient.mk s ∘ β := by
  have hcoind : instQuasiBorelSpaceQuotient s = quotientRandomCarrier s := by
    refine le_antisymm ?_ (le_iff.mpr fun _ ⟨β, hβ, hα⟩ ↦
      hα ▸ isRandom_comp_coinduced (Quotient.mk s) hβ)
    exact (coinduced_le_iff (Quotient.mk s)).mpr fun β hβ ↦ ⟨β, hβ, rfl⟩
  change (α ∈ (instQuasiBorelSpaceQuotient s).randomEl) ↔ _
  rw [hcoind]
  rfl

/-- Explicit partition characterization of random elements into `X ⊕ Y`. -/
theorem isRandom_sum_iff {X Y : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y]
    {α : ℝ → X ⊕ Y} :
    IsRandom α ↔ MeasurableSet {r : ℝ | (α r).isLeft = true} ∧
      (∀ r₀, (α r₀).isLeft = true → ∃ β : ℝ → X, IsRandom β ∧
        ∀ r, (α r).isLeft = true → α r = Sum.inl (β r)) ∧
      (∀ r₀, (α r₀).isLeft = false → ∃ γ : ℝ → Y, IsRandom γ ∧
        ∀ r, (α r).isLeft = false → α r = Sum.inr (γ r)) := by
  let L : QuasiBorelSpace (X ⊕ Y) :=
    { randomEl := {α : ℝ → X ⊕ Y |
        MeasurableSet {r : ℝ | (α r).isLeft = true} ∧
        (∀ r₀, (α r₀).isLeft = true → ∃ β : ℝ → X, IsRandom β ∧
          ∀ r, (α r).isLeft = true → α r = Sum.inl (β r)) ∧
        (∀ r₀, (α r₀).isLeft = false → ∃ γ : ℝ → Y, IsRandom γ ∧
          ∀ r, (α r).isLeft = false → α r = Sum.inr (γ r))}
      const_mem := fun s ↦ by
        rcases s with x | y
        · exact ⟨by simp,
            fun _ _ ↦ ⟨fun _ ↦ x, isRandom_const x, fun _ _ ↦ rfl⟩,
            fun _ h ↦ by simp at h⟩
        · exact ⟨by simp,
            fun _ h ↦ by simp at h,
            fun _ _ ↦ ⟨fun _ ↦ y, isRandom_const y, fun _ _ ↦ rfl⟩⟩
      comp_mem := fun {α f} hf ⟨hS, hL, hR⟩ ↦ by
        refine ⟨hS.preimage hf, fun r₀ hr₀ ↦ ?_, fun r₀ hr₀ ↦ ?_⟩
        · obtain ⟨β, hβ, hβeq⟩ := hL (f r₀) hr₀
          exact ⟨β ∘ f, isRandom_comp hf hβ, fun r hr ↦ hβeq (f r) hr⟩
        · obtain ⟨γ, hγ, hγeq⟩ := hR (f r₀) hr₀
          exact ⟨γ ∘ f, isRandom_comp hf hγ, fun r hr ↦ hγeq (f r) hr⟩
      gluing_mem := fun {P α} hP hα ↦ by
        classical
        have hS : MeasurableSet {r : ℝ | (α (P r) r).isLeft = true} := by
          have heq : {r : ℝ | (α (P r) r).isLeft = true} =
              ⋃ n : ℕ, P ⁻¹' {n} ∩ {r : ℝ | (α n r).isLeft = true} := by
            ext r; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_iUnion, Set.mem_ofPred_eq]
            exact ⟨fun h ↦ ⟨P r, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ by rw [hn]; exact h⟩
          rw [heq]
          exact MeasurableSet.iUnion fun n ↦
            (hP (measurableSet_singleton n)).inter (hα n).1
        refine ⟨hS, fun r₀ hr₀ ↦ ?_, fun r₀ hr₀ ↦ ?_⟩
        · have hx0 : X := by
            cases h0 : α (P r₀) r₀ with
            | inl x => exact x
            | inr _ => simp [h0] at hr₀
          let βn : ℕ → ℝ → X := fun n ↦
            if h : ∃ r, (α n r).isLeft = true then
              ((hα n).2.1 h.choose h.choose_spec).choose
            else fun _ ↦ hx0
          have hβn_rand : ∀ n, IsRandom (βn n) := fun n ↦ by
            dsimp only [βn]
            split_ifs with h
            · exact ((hα n).2.1 h.choose h.choose_spec).choose_spec.1
            · exact isRandom_const hx0
          refine ⟨fun r ↦ βn (P r) r, isRandom_gluing hP hβn_rand, fun r hr ↦ ?_⟩
          dsimp only [βn]
          split_ifs with h
          · exact ((hα (P r)).2.1 h.choose h.choose_spec).choose_spec.2 r hr
          · exact absurd ⟨r, hr⟩ h
        · have hy0 : Y := by
            cases h0 : α (P r₀) r₀ with
            | inl _ => simp [h0] at hr₀
            | inr y => exact y
          let γn : ℕ → ℝ → Y := fun n ↦
            if h : ∃ r, (α n r).isLeft = false then
              ((hα n).2.2 h.choose h.choose_spec).choose
            else fun _ ↦ hy0
          have hγn_rand : ∀ n, IsRandom (γn n) := fun n ↦ by
            dsimp only [γn]
            split_ifs with h
            · exact ((hα n).2.2 h.choose h.choose_spec).choose_spec.1
            · exact isRandom_const hy0
          refine ⟨fun r ↦ γn (P r) r, isRandom_gluing hP hγn_rand, fun r hr ↦ ?_⟩
          dsimp only [γn]
          split_ifs with h
          · exact ((hα (P r)).2.2 h.choose h.choose_spec).choose_spec.2 r hr
          · exact absurd ⟨r, hr⟩ h }
  have heq : instQuasiBorelSpaceSum = L := by
    refine le_antisymm ?_ (le_iff.mpr fun α ⟨hS, hL, hR⟩ ↦ ?_)
    · refine sup_le ?_ ?_
      · exact (coinduced_le_iff Sum.inl).mpr fun β hβ ↦
          ⟨by simp,
            fun _ _ ↦ ⟨β, hβ, fun _ _ ↦ rfl⟩, fun _ h ↦ by simp at h⟩
      · exact (coinduced_le_iff Sum.inr).mpr fun γ hγ ↦
          ⟨by simp,
            fun _ h ↦ by simp at h, fun _ _ ↦ ⟨γ, hγ, fun _ _ ↦ rfl⟩⟩
    · classical
      by_cases hneL : ∃ r₀, (α r₀).isLeft = true <;> by_cases hneR : ∃ r₁, (α r₁).isLeft = false
      · obtain ⟨β, hβ, hβeq⟩ := hL hneL.choose hneL.choose_spec
        obtain ⟨γ, hγ, hγeq⟩ := hR hneR.choose hneR.choose_spec
        have hβ' : @IsRandom (X ⊕ Y) instQuasiBorelSpaceSum (Sum.inl ∘ β) :=
          le_iff.mp (le_sup_left : coinduced Sum.inl ≤ instQuasiBorelSpaceSum) _
            (isRandom_comp_coinduced Sum.inl hβ)
        have hγ' : @IsRandom (X ⊕ Y) instQuasiBorelSpaceSum (Sum.inr ∘ γ) :=
          le_iff.mp (le_sup_right : coinduced Sum.inr ≤ instQuasiBorelSpaceSum) _
            (isRandom_comp_coinduced Sum.inr hγ)
        have hp := @isRandom_piecewise _ instQuasiBorelSpaceSum _ hS _ _ hβ' hγ'
          (fun r ↦ Classical.propDecidable _)
        have hαeq : α = fun r ↦ @ite (X ⊕ Y) (r ∈ {r : ℝ | (α r).isLeft = true})
            (Classical.propDecidable _) ((Sum.inl ∘ β) r) ((Sum.inr ∘ γ) r) :=
          funext fun r ↦ by
            split_ifs with hr
            · exact hβeq r hr
            · exact hγeq r (Bool.eq_false_iff.mpr hr)
        exact hαeq ▸ hp
      · obtain ⟨β, hβ, hβeq⟩ := hL hneL.choose hneL.choose_spec
        have hαeq : α = Sum.inl ∘ β := funext fun r ↦
          hβeq r (Bool.eq_true_of_not_eq_false fun h ↦ hneR ⟨r, h⟩)
        exact hαeq ▸ le_iff.mp (le_sup_left : coinduced Sum.inl ≤ instQuasiBorelSpaceSum) _
          (isRandom_comp_coinduced Sum.inl hβ)
      · obtain ⟨γ, hγ, hγeq⟩ := hR hneR.choose hneR.choose_spec
        have hαeq : α = Sum.inr ∘ γ := funext fun r ↦
          hγeq r (Bool.eq_false_iff.mpr fun h ↦ hneL ⟨r, h⟩)
        exact hαeq ▸ le_iff.mp (le_sup_right : coinduced Sum.inr ≤ instQuasiBorelSpaceSum) _
          (isRandom_comp_coinduced Sum.inr hγ)
      · exact False.elim (by cases h : (α 0).isLeft <;> [exact hneR ⟨0, h⟩; exact hneL ⟨0, h⟩])
  change (α ∈ instQuasiBorelSpaceSum.randomEl) ↔ _
  rw [heq]
  rfl

end SubtypeProdPiSumSigmaQuotient

/-! ### 5. Quasi-Borel Morphisms and Universal Properties -/

section IsQbsHom

variable {X Y Z : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y] [QuasiBorelSpace Z]

/-- Predicate asserting that `f : X → Y` preserves admissible random elements. -/
@[expose, fun_prop]
def IsQbsHom (f : X → Y) : Prop :=
  ∀ ⦃α : ℝ → X⦄, IsRandom α → IsRandom (f ∘ α)

/-- Definitional unfolding of `IsQbsHom`. -/
theorem isQbsHom_def (f : X → Y) : IsQbsHom f = ∀ ⦃α : ℝ → X⦄, IsRandom α → IsRandom (f ∘ α) :=
  rfl

/-- Characterization of `IsQbsHom f`. -/
theorem isQbsHom_iff {f : X → Y} : IsQbsHom f ↔ ∀ α : ℝ → X, IsRandom α → IsRandom (f ∘ α) :=
  Iff.rfl

/-- The identity map is a quasi-Borel morphism. -/
@[simp, fun_prop]
theorem isQbsHom_id : IsQbsHom (_root_.id : X → X) := fun _ h ↦ h

/-- Composition of quasi-Borel morphisms is a quasi-Borel morphism. -/
@[fun_prop]
theorem IsQbsHom.comp {g : Y → Z} {f : X → Y} (hg : IsQbsHom g) (hf : IsQbsHom f) :
    IsQbsHom (g ∘ f) :=
  fun _ hα ↦ hg (hf hα)

/-- Every constant map is a quasi-Borel morphism. -/
@[simp, fun_prop]
theorem isQbsHom_const (y : Y) : IsQbsHom (fun _ : X ↦ y) :=
  fun _ _ ↦ isRandom_const y

omit [QuasiBorelSpace X] in
/-- Every function out of a discrete quasi-Borel space `(X, ⊥)` is a quasi-Borel morphism. -/
theorem isQbsHom_bot (f : X → Y) : @IsQbsHom X Y ⊥ ‹_› f := by
  intro α hα
  obtain ⟨P, x, hP, hα_eq⟩ := isRandom_bot_iff.mp hα
  have hcomp : f ∘ α = fun r ↦ (f ∘ x) (P r) := funext fun r ↦ congrArg f (hα_eq r)
  rw [hcomp]
  exact isRandom_gluing hP fun n ↦ isRandom_const ((f ∘ x) n)

omit [QuasiBorelSpace Y] in
/-- Every function into a coarse quasi-Borel space `(Y, ⊤)` is a quasi-Borel morphism. -/
theorem isQbsHom_top (f : X → Y) : @IsQbsHom X Y ‹_› ⊤ f := fun α _ ↦ isRandom_top (f ∘ α)

/-- Every measurable map induces a quasi-Borel morphism between the corresponding Borel
quasi-Borel spaces. -/
theorem isQbsHom_borelQbs_of_measurable {X' Y' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    {f : X' → Y'} (hf : Measurable f) :
    @IsQbsHom X' Y' (borelQbs X') (borelQbs Y') f :=
  fun _ hα ↦ hf.comp hα

/-- On `ℝ` equipped with `borelQbs ℝ`, a map into any `borelQbs Y'` is a quasi-Borel morphism if
and only if it is measurable. -/
theorem measurable_iff_isQbsHom_borelQbs_real {Y' : Type*} [MeasurableSpace Y'] {f : ℝ → Y'} :
    Measurable f ↔ @IsQbsHom ℝ Y' (borelQbs ℝ) (borelQbs Y') f :=
  ⟨isQbsHom_borelQbs_of_measurable, fun hf ↦ by simpa using hf measurable_id⟩

/-- Precomposition with `Subtype.val` characterizes `IsQbsHom` into `Subtype P`. -/
@[fun_prop]
theorem isQbsHom_subtype_val {P : X → Prop} : IsQbsHom (Subtype.val : Subtype P → X) :=
  fun _ h ↦ h

/-- A map into `X` factoring through `{x // P x}` is a QBS morphism iff its factor is. -/
@[fun_prop]
theorem IsQbsHom.subtype_mk {P : Y → Prop} {f : X → Y} (hf : IsQbsHom f) (hP : ∀ x, P (f x)) :
    IsQbsHom (fun x ↦ (⟨f x, hP x⟩ : Subtype P)) :=
  fun _ hα ↦ hf hα

/-- First projection `X × Y → X` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_fst : IsQbsHom (Prod.fst : X × Y → X) := fun _ h ↦ (isRandom_prod_iff.mp h).1

/-- Second projection `X × Y → Y` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_snd : IsQbsHom (Prod.snd : X × Y → Y) := fun _ h ↦ (isRandom_prod_iff.mp h).2

/-- Pairing of two quasi-Borel morphisms is a quasi-Borel morphism. -/
@[fun_prop]
theorem IsQbsHom.prodMk {f : Z → X} {g : Z → Y} (hf : IsQbsHom f) (hg : IsQbsHom g) :
    IsQbsHom (fun z ↦ (f z, g z)) :=
  fun _ hα ↦ isRandom_prod_iff.mpr ⟨hf hα, hg hα⟩

/-- Product map `Prod.map f g` of quasi-Borel morphisms is a quasi-Borel morphism. -/
@[fun_prop]
theorem IsQbsHom.prodMap {W : Type*} [QuasiBorelSpace W] {f : X → Z} {g : Y → W}
    (hf : IsQbsHom f) (hg : IsQbsHom g) : IsQbsHom (Prod.map f g) :=
  (hf.comp isQbsHom_fst).prodMk (hg.comp isQbsHom_snd)

/-- Coordinate evaluation on an indexed product `∀ i, X i` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_eval {ι : Type*} {F : ι → Type*} [∀ i, QuasiBorelSpace (F i)] (i : ι) :
    IsQbsHom (fun f : ∀ j, F j ↦ f i) :=
  fun _ hα ↦ isRandom_pi_iff.mp hα i

/-- A map into an indexed product `∀ i, F i` is a quasi-Borel morphism iff every coordinate is. -/
theorem isQbsHom_pi_iff {ι : Type*} {F : ι → Type*} [∀ i, QuasiBorelSpace (F i)]
    {f : Z → ∀ i, F i} : IsQbsHom f ↔ ∀ i, IsQbsHom (fun z ↦ f z i) :=
  ⟨fun hf i _ hα ↦ isRandom_pi_iff.mp (hf hα) i,
    fun hf _ hα ↦ isRandom_pi_iff.mpr fun i ↦ hf i hα⟩

/-- Left inclusion `Sum.inl : X → X ⊕ Y` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_inl : IsQbsHom (Sum.inl : X → X ⊕ Y) :=
  fun _ hα ↦ QuasiBorelSpace.le_iff.mp
    (le_sup_left : QuasiBorelSpace.coinduced Sum.inl ≤ instQuasiBorelSpaceSum) _
    (QuasiBorelSpace.isRandom_comp_coinduced Sum.inl hα)

/-- Right inclusion `Sum.inr : Y → X ⊕ Y` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_inr : IsQbsHom (Sum.inr : Y → X ⊕ Y) :=
  fun _ hα ↦ QuasiBorelSpace.le_iff.mp
    (le_sup_right : QuasiBorelSpace.coinduced Sum.inr ≤ instQuasiBorelSpaceSum) _
    (QuasiBorelSpace.isRandom_comp_coinduced Sum.inr hα)

/-- Coproduct universal property: `Sum.elim f g` is a QBS morphism iff `f` and `g` are. -/
@[simp, grind =]
theorem isQbsHom_sumElim_iff {f : X → Z} {g : Y → Z} :
    IsQbsHom (Sum.elim f g) ↔ IsQbsHom f ∧ IsQbsHom g := by
  refine ⟨fun h ↦ ⟨h.comp isQbsHom_inl, h.comp isQbsHom_inr⟩, fun ⟨hf, hg⟩ ↦ ?_⟩
  have hle : QuasiBorelSpace.coinduced Sum.inl ⊔ QuasiBorelSpace.coinduced Sum.inr ≤
      QuasiBorelSpace.induced (Sum.elim f g) := by
    refine sup_le ((QuasiBorelSpace.coinduced_le_iff Sum.inl).mpr fun α hα ↦ ?_)
      ((QuasiBorelSpace.coinduced_le_iff Sum.inr).mpr fun β hβ ↦ ?_)
    · simpa only [QuasiBorelSpace.isRandom_induced_iff, Function.comp_def, Sum.elim_inl]
        using hf hα
    · simpa only [QuasiBorelSpace.isRandom_induced_iff, Function.comp_def, Sum.elim_inr]
        using hg hβ
  exact fun _ hα ↦ QuasiBorelSpace.le_iff.mp hle _ hα

/-- `Sigma.mk i : X i → Σ j, X j` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_sigmaMk {ι : Type*} {F : ι → Type*} [∀ i, QuasiBorelSpace (F i)] (i : ι) :
    IsQbsHom (Sigma.mk i : F i → Σ j, F j) :=
  fun _ hα ↦ QuasiBorelSpace.le_iff.mp
    (le_iSup (fun j ↦ QuasiBorelSpace.coinduced (Sigma.mk j : F j → Σ k, F k)) i) _
    (QuasiBorelSpace.isRandom_comp_coinduced (Sigma.mk i) hα)

/-- Indexed coproduct universal property: `fun p : Σ i, F i ↦ f p.1 p.2` is a QBS morphism iff
each `f i` is. -/
theorem isQbsHom_sigma_iff {ι : Type*} {F : ι → Type*} [∀ i, QuasiBorelSpace (F i)]
    {f : ∀ i, F i → Z} : IsQbsHom (fun p : Σ i, F i ↦ f p.1 p.2) ↔ ∀ i, IsQbsHom (f i) := by
  refine ⟨fun h i ↦ h.comp (isQbsHom_sigmaMk i), fun hf ↦ ?_⟩
  have hle : (⨆ i, QuasiBorelSpace.coinduced (Sigma.mk i : F i → Σ k, F k)) ≤
      QuasiBorelSpace.induced (fun p : Σ i, F i ↦ f p.1 p.2) := by
    refine iSup_le fun i ↦ (QuasiBorelSpace.coinduced_le_iff (Sigma.mk i)).mpr fun α hα ↦ ?_
    exact hf i hα
  exact fun _ hα ↦ QuasiBorelSpace.le_iff.mp hle _ hα

/-- Quotient projection `Quotient.mk s` is a quasi-Borel morphism. -/
@[fun_prop]
theorem isQbsHom_quotientMk (s : Setoid X) : IsQbsHom (Quotient.mk s) :=
  fun _ hα ↦ isRandom_quotient_iff.mpr ⟨_, hα, rfl⟩

/-- Quotient universal property: `Quotient.lift f h` is a QBS morphism iff `f` is. -/
@[simp, grind =]
theorem isQbsHom_quotientLift_iff {s : Setoid X} {f : X → Y} (hf : ∀ a b, s.r a b → f a = f b) :
    IsQbsHom (Quotient.lift f hf) ↔ IsQbsHom f := by
  refine ⟨fun h ↦ h.comp (isQbsHom_quotientMk s), fun h _ hα ↦ ?_⟩
  obtain ⟨β, hβ, rfl⟩ := isRandom_quotient_iff.mp hα
  simpa only [Function.comp_def, Quotient.lift_mk] using h hβ

end IsQbsHom

/-! ### 6. Bundled Quasi-Borel Morphisms (`QbsHom`) and Equivalences (`QbsEquiv`) -/

/-- Bundled quasi-Borel morphisms `X → Y`, defined as functions preserving random elements. -/
@[expose]
def QbsHom (X Y : Type*) [QuasiBorelSpace X] [QuasiBorelSpace Y] : Type _ :=
  {f : X → Y // IsQbsHom f}

namespace QbsHom

section Basic

variable {X Y Z : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y] [QuasiBorelSpace Z]

/-- Definitional unfolding of `QbsHom X Y`. -/
theorem qbsHom_def : QbsHom X Y = {f : X → Y // IsQbsHom f} := rfl

instance instFunLike : FunLike (QbsHom X Y) X Y where
  coe f := f.1
  coe_injective _ _ := Subtype.ext

/-- Constructor for `QbsHom X Y` from a function and a proof of `IsQbsHom`. -/
@[expose]
def mk (f : X → Y) (hf : IsQbsHom f) : QbsHom X Y := ⟨f, hf⟩

/-- Two bundled quasi-Borel morphisms are equal iff they agree pointwise. -/
@[ext]
theorem ext {f g : QbsHom X Y} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Evaluation of `QbsHom.mk f hf`. -/
@[simp, grind =]
theorem coe_mk (f : X → Y) (hf : IsQbsHom f) : ⇑(mk f hf) = f := rfl

/-- Every `QbsHom` satisfies `IsQbsHom`. -/
@[fun_prop]
protected theorem isQbsHom (f : QbsHom X Y) : IsQbsHom f := f.2

variable (X) in
/-- Identity quasi-Borel morphism on `X`. -/
@[expose]
protected def id : QbsHom X X := ⟨_root_.id, isQbsHom_id⟩

/-- Underlying function of `QbsHom.id X`. -/
theorem id_def : ⇑(QbsHom.id X) = _root_.id := rfl

/-- Evaluation of `QbsHom.id X`. -/
@[simp, grind =]
theorem id_apply (x : X) : QbsHom.id X x = x := rfl

/-- Composition of bundled quasi-Borel morphisms. -/
@[expose]
def comp (g : QbsHom Y Z) (f : QbsHom X Y) : QbsHom X Z :=
  ⟨g ∘ f, g.isQbsHom.comp f.isQbsHom⟩

/-- Underlying function of `g.comp f`. -/
theorem comp_def (g : QbsHom Y Z) (f : QbsHom X Y) : ⇑(g.comp f) = g ∘ f := rfl

/-- Evaluation of `g.comp f`. -/
@[simp, grind =]
theorem comp_apply (g : QbsHom Y Z) (f : QbsHom X Y) (x : X) : g.comp f x = g (f x) := rfl

/-- Right unitality of `QbsHom.comp`. -/
@[simp, grind =]
theorem comp_id (f : QbsHom X Y) : f.comp (QbsHom.id X) = f := ext fun _ ↦ rfl

/-- Left unitality of `QbsHom.comp`. -/
@[simp, grind =]
theorem id_comp (f : QbsHom X Y) : (QbsHom.id Y).comp f = f := ext fun _ ↦ rfl

/-- Associativity of `QbsHom.comp`. -/
@[simp, grind =]
theorem comp_assoc {W : Type*} [QuasiBorelSpace W] (h : QbsHom Z W) (g : QbsHom Y Z)
    (f : QbsHom X Y) : (h.comp g).comp f = h.comp (g.comp f) := rfl

variable (X) in
/-- Constant quasi-Borel morphism `X → Y` with value `y`. -/
@[expose]
def const (y : Y) : QbsHom X Y := ⟨fun _ ↦ y, isQbsHom_const y⟩

/-- Underlying function of `QbsHom.const X y`. -/
theorem const_def (y : Y) : ⇑(const X y) = fun _ ↦ y := rfl

/-- Evaluation of `QbsHom.const X y`. -/
@[simp, grind =]
theorem const_apply (y : Y) (x : X) : const X y x = y := rfl

/-- Postcomposition with a constant morphism yields a constant morphism. -/
@[simp, grind =]
theorem comp_const (g : QbsHom Y Z) (y : Y) : g.comp (const X y) = const X (g y) :=
  ext fun _ ↦ rfl

/-- Precomposition of a constant morphism yields a constant morphism. -/
@[simp, grind =]
theorem const_comp (z : Z) (f : QbsHom X Y) : (const Y z).comp f = const X z :=
  ext fun _ ↦ rfl

/-- First projection `X × Y → X` as a `QbsHom`. -/
@[expose]
def fst : QbsHom (X × Y) X := ⟨Prod.fst, isQbsHom_fst⟩

/-- Underlying function of `QbsHom.fst`. -/
theorem fst_def : ⇑(fst : QbsHom (X × Y) X) = Prod.fst := rfl

/-- Evaluation of `QbsHom.fst`. -/
@[simp, grind =]
theorem fst_apply (p : X × Y) : (fst : QbsHom (X × Y) X) p = p.1 := rfl

/-- Second projection `X × Y → Y` as a `QbsHom`. -/
@[expose]
def snd : QbsHom (X × Y) Y := ⟨Prod.snd, isQbsHom_snd⟩

/-- Underlying function of `QbsHom.snd`. -/
theorem snd_def : ⇑(snd : QbsHom (X × Y) Y) = Prod.snd := rfl

/-- Evaluation of `QbsHom.snd`. -/
@[simp, grind =]
theorem snd_apply (p : X × Y) : (snd : QbsHom (X × Y) Y) p = p.2 := rfl

/-- Pairing of two bundled quasi-Borel morphisms into `X × Y`. -/
@[expose]
def prodMk (f : QbsHom Z X) (g : QbsHom Z Y) : QbsHom Z (X × Y) :=
  ⟨fun z ↦ (f z, g z), f.isQbsHom.prodMk g.isQbsHom⟩

/-- Underlying function of `prodMk f g`. -/
theorem prodMk_def (f : QbsHom Z X) (g : QbsHom Z Y) : ⇑(prodMk f g) = fun z ↦ (f z, g z) := rfl

/-- Evaluation of `prodMk f g`. -/
@[simp, grind =]
theorem prodMk_apply (f : QbsHom Z X) (g : QbsHom Z Y) (z : Z) :
    prodMk f g z = (f z, g z) := rfl

/-- Product morphism `Prod.map f g` of two bundled quasi-Borel morphisms. -/
@[expose]
def prodMap {W : Type*} [QuasiBorelSpace W] (f : QbsHom X Z) (g : Y → W) (hg : IsQbsHom g) :
    QbsHom (X × Y) (Z × W) :=
  ⟨Prod.map f g, f.isQbsHom.prodMap hg⟩

/-- Evaluation of `prodMap`. -/
@[simp, grind =]
theorem prodMap_apply {W : Type*} [QuasiBorelSpace W] (f : QbsHom X Z) (g : Y → W)
    (hg : IsQbsHom g) (p : X × Y) : prodMap f g hg p = (f p.1, g p.2) := rfl

/-- Left inclusion `X → X ⊕ Y` as a `QbsHom`. -/
@[expose]
def inl : QbsHom X (X ⊕ Y) := ⟨Sum.inl, isQbsHom_inl⟩

/-- Right inclusion `Y → X ⊕ Y` as a `QbsHom`. -/
@[expose]
def inr : QbsHom Y (X ⊕ Y) := ⟨Sum.inr, isQbsHom_inr⟩

/-- Coproduct elimination `Sum.elim` as a `QbsHom`. -/
@[expose]
def sumElim (f : QbsHom X Z) (g : QbsHom Y Z) : QbsHom (X ⊕ Y) Z :=
  ⟨Sum.elim f g, isQbsHom_sumElim_iff.mpr ⟨f.isQbsHom, g.isQbsHom⟩⟩

/-- Evaluation of `QbsHom.inl`. -/
@[simp, grind =]
theorem inl_apply (x : X) : (inl : QbsHom X (X ⊕ Y)) x = Sum.inl x := rfl

/-- Evaluation of `QbsHom.inr`. -/
@[simp, grind =]
theorem inr_apply (y : Y) : (inr : QbsHom Y (X ⊕ Y)) y = Sum.inr y := rfl

/-- Evaluation of `QbsHom.sumElim`. -/
@[simp, grind =]
theorem sumElim_apply (f : QbsHom X Z) (g : QbsHom Y Z) (s : X ⊕ Y) :
    sumElim f g s = Sum.elim f g s := rfl

end Basic

section Pi

variable {ι : Type*} {F : ι → Type*} [∀ i, QuasiBorelSpace (F i)]

/-- Coordinate projection `eval i : (∀ j, F j) → F i` as a `QbsHom`. -/
@[expose]
def eval (i : ι) : QbsHom (∀ j, F j) (F i) := ⟨fun f ↦ f i, isQbsHom_eval i⟩

/-- Evaluation of `QbsHom.eval i`. -/
@[simp, grind =]
theorem eval_apply (i : ι) (f : ∀ j, F j) : eval i f = f i := rfl

variable {Y : Type*} [QuasiBorelSpace Y]

/-- Tupling of an indexed family of quasi-Borel morphisms into `∀ i, F i`. -/
@[expose]
def pi (f : ∀ i, QbsHom Y (F i)) : QbsHom Y (∀ i, F i) :=
  ⟨fun y i ↦ f i y, isQbsHom_pi_iff.mpr fun i ↦ (f i).isQbsHom⟩

/-- Evaluation of `QbsHom.pi f`. -/
@[simp, grind =]
theorem pi_apply (f : ∀ i, QbsHom Y (F i)) (y : Y) (i : ι) : pi f y i = f i y := rfl

/-- Universal bijection between `QbsHom Y (∀ i, F i)` and `∀ i, QbsHom Y (F i)`. -/
@[expose]
def piEquiv : QbsHom Y (∀ i, F i) ≃ ∀ i, QbsHom Y (F i) where
  toFun f i := (eval i).comp f
  invFun := pi
  left_inv _ := ext fun _ ↦ funext fun _ ↦ rfl
  right_inv _ := funext fun _ ↦ ext fun _ ↦ rfl

/-- Evaluation of `piEquiv f i`. -/
@[simp, grind =]
theorem piEquiv_apply (f : QbsHom Y (∀ i, F i)) (i : ι) :
    piEquiv f i = (eval i).comp f := rfl

/-- Inverse evaluation of `piEquiv`. -/
@[simp, grind =]
theorem piEquiv_symm_apply (f : ∀ i, QbsHom Y (F i)) : piEquiv.symm f = pi f := rfl

end Pi

end QbsHom

/-- Bundled isomorphism between quasi-Borel spaces `X` and `Y`. -/
@[expose]
def QbsEquiv (X Y : Type*) [QuasiBorelSpace X] [QuasiBorelSpace Y] : Type _ :=
  {e : X ≃ Y // IsQbsHom e ∧ IsQbsHom e.symm}

/-- Scoped notation `X ≃ᵩ Y` for quasi-Borel equivalences. -/
scoped[PaperLib.MeasureTheory] infixl:25 " ≃ᵩ " => PaperLib.MeasureTheory.QbsEquiv

namespace QbsEquiv

section Core

variable {X Y Z : Type*} [QuasiBorelSpace X] [QuasiBorelSpace Y] [QuasiBorelSpace Z]

/-- Definitional unfolding of `QbsEquiv X Y`. -/
theorem qbsEquiv_def : QbsEquiv X Y = {e : X ≃ Y // IsQbsHom e ∧ IsQbsHom e.symm} := rfl

instance instEquivLike : EquivLike (X ≃ᵩ Y) X Y where
  coe e := e.1
  inv e := e.1.symm
  left_inv e := e.1.left_inv
  right_inv e := e.1.right_inv
  coe_injective' _ _ h _ := Subtype.ext (DFunLike.ext' h)

/-- Constructor for `X ≃ᵩ Y` from an underlying `Equiv` and morphism proofs in both directions.
-/
@[expose]
def mk (e : X ≃ Y) (he : IsQbsHom e) (he_symm : IsQbsHom e.symm) : X ≃ᵩ Y := ⟨e, he, he_symm⟩

/-- Underlying bijection `X ≃ Y` of `e : X ≃ᵩ Y`. -/
@[expose]
def toEquiv (e : X ≃ᵩ Y) : X ≃ Y := e.1

/-- Two quasi-Borel equivalences are equal iff their forward maps agree pointwise. -/
@[ext]
theorem ext {e₁ e₂ : X ≃ᵩ Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying bijection agrees with coercion to functions. -/
@[simp, grind =]
theorem coe_toEquiv (e : X ≃ᵩ Y) : ⇑e.toEquiv = e := rfl

/-- Evaluation of `QbsEquiv.mk`. -/
@[simp, grind =]
theorem coe_mk (e : X ≃ Y) (he : IsQbsHom e) (he_symm : IsQbsHom e.symm) :
    ⇑(mk e he he_symm) = e := rfl

variable (X) in
/-- Identity quasi-Borel equivalence on `X`. -/
@[expose]
protected def refl : X ≃ᵩ X := ⟨Equiv.refl X, isQbsHom_id, isQbsHom_id⟩

/-- Inverse of a quasi-Borel equivalence. -/
@[expose, symm]
protected def symm (e : X ≃ᵩ Y) : Y ≃ᵩ X := ⟨e.1.symm, e.2.2, e.2.1⟩

/-- Composition of quasi-Borel equivalences. -/
@[expose, trans]
protected def trans (e₁ : X ≃ᵩ Y) (e₂ : Y ≃ᵩ Z) : X ≃ᵩ Z :=
  ⟨e₁.1.trans e₂.1, e₂.2.1.comp e₁.2.1, e₁.2.2.comp e₂.2.2⟩

/-- Forward map of `e : X ≃ᵩ Y` as a bundled `QbsHom X Y`. -/
@[expose]
def toQbsHom (e : X ≃ᵩ Y) : QbsHom X Y := ⟨e, e.2.1⟩

/-- Underlying function of `e.toQbsHom` is `e`. -/
@[simp, grind =]
theorem toQbsHom_apply (e : X ≃ᵩ Y) (x : X) : e.toQbsHom x = e x := rfl

/-- Forward map is a quasi-Borel morphism. -/
@[fun_prop]
protected theorem isQbsHom (e : X ≃ᵩ Y) : IsQbsHom e := e.2.1

/-- Inverse map is a quasi-Borel morphism. -/
@[fun_prop]
protected theorem isQbsHom_symm (e : X ≃ᵩ Y) : IsQbsHom e.symm := e.2.2

/-- Left inverse identity for `QbsEquiv`. -/
@[simp, grind =]
theorem symm_apply_apply (e : X ≃ᵩ Y) (x : X) : e.symm (e x) = x := e.1.symm_apply_apply x

/-- Right inverse identity for `QbsEquiv`. -/
@[simp, grind =]
theorem apply_symm_apply (e : X ≃ᵩ Y) (y : Y) : e (e.symm y) = y := e.1.apply_symm_apply y

/-- Forward evaluation of `QbsEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply (x : X) : QbsEquiv.refl X x = x := rfl

/-- Inverse of `QbsEquiv.refl` is `QbsEquiv.refl`. -/
@[simp, grind =]
theorem refl_symm : (QbsEquiv.refl X).symm = QbsEquiv.refl X := rfl

/-- Forward evaluation of `e₁.trans e₂`. -/
@[simp, grind =]
theorem trans_apply (e₁ : X ≃ᵩ Y) (e₂ : Y ≃ᵩ Z) (x : X) : e₁.trans e₂ x = e₂ (e₁ x) := rfl

/-- Inverse evaluation of `e₁.trans e₂`. -/
@[simp, grind =]
theorem symm_trans_apply (e₁ : X ≃ᵩ Y) (e₂ : Y ≃ᵩ Z) (z : Z) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

/-- Double inverse returns the original equivalence. -/
@[simp, grind =]
theorem symm_symm (e : X ≃ᵩ Y) : e.symm.symm = e := rfl

end Core

section Structural

variable (X Y Z : Type*) [QuasiBorelSpace X] [QuasiBorelSpace Y] [QuasiBorelSpace Z]

/-- Commutativity equivalence `X × Y ≃ᵩ Y × X`. -/
@[expose]
def prodComm : X × Y ≃ᵩ Y × X :=
  ⟨Equiv.prodComm X Y, isQbsHom_snd.prodMk isQbsHom_fst, isQbsHom_snd.prodMk isQbsHom_fst⟩

/-- Forward evaluation of `prodComm`. -/
@[simp, grind =]
theorem prodComm_apply (p : X × Y) : prodComm X Y p = p.swap := rfl

/-- Inverse evaluation of `prodComm`. -/
@[simp, grind =]
theorem prodComm_symm_apply (p : Y × X) : (prodComm X Y).symm p = p.swap := rfl

/-- Associativity equivalence `(X × Y) × Z ≃ᵩ X × (Y × Z)`. -/
@[expose]
def prodAssoc : (X × Y) × Z ≃ᵩ X × (Y × Z) :=
  ⟨Equiv.prodAssoc X Y Z,
    (isQbsHom_fst.comp isQbsHom_fst).prodMk ((isQbsHom_snd.comp isQbsHom_fst).prodMk isQbsHom_snd),
    (isQbsHom_fst.prodMk (isQbsHom_fst.comp isQbsHom_snd)).prodMk (isQbsHom_snd.comp isQbsHom_snd)⟩

/-- Forward evaluation of `prodAssoc`. -/
@[simp, grind =]
theorem prodAssoc_apply (p : (X × Y) × Z) :
    prodAssoc X Y Z p = (p.1.1, (p.1.2, p.2)) := rfl

/-- Inverse evaluation of `prodAssoc`. -/
@[simp, grind =]
theorem prodAssoc_symm_apply (p : X × (Y × Z)) :
    (prodAssoc X Y Z).symm p = ((p.1, p.2.1), p.2.2) := rfl

end Structural

section Congr

variable {X₁ X₂ Y₁ Y₂ : Type*} [QuasiBorelSpace X₁] [QuasiBorelSpace X₂]
  [QuasiBorelSpace Y₁] [QuasiBorelSpace Y₂]

/-- Product congruence equivalence `(X₁ × Y₁) ≃ᵩ (X₂ × Y₂)`. -/
@[expose]
def prodCongr (e₁ : X₁ ≃ᵩ X₂) (e₂ : Y₁ ≃ᵩ Y₂) : X₁ × Y₁ ≃ᵩ X₂ × Y₂ :=
  ⟨e₁.toEquiv.prodCongr e₂.toEquiv, e₁.isQbsHom.prodMap e₂.isQbsHom,
    e₁.isQbsHom_symm.prodMap e₂.isQbsHom_symm⟩

/-- Forward evaluation of `prodCongr`. -/
@[simp, grind =]
theorem prodCongr_apply (e₁ : X₁ ≃ᵩ X₂) (e₂ : Y₁ ≃ᵩ Y₂) (p : X₁ × Y₁) :
    e₁.prodCongr e₂ p = (e₁ p.1, e₂ p.2) := rfl

/-- Inverse evaluation of `prodCongr`. -/
@[simp, grind =]
theorem prodCongr_symm_apply (e₁ : X₁ ≃ᵩ X₂) (e₂ : Y₁ ≃ᵩ Y₂) (p : X₂ × Y₂) :
    (e₁.prodCongr e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

end Congr

end QbsEquiv

end

end PaperLib.MeasureTheory
