module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.DecomposableArrangements.Flats
public import Mathlib.Algebra.Lie.Basic

/-!
# Chordal Bouquet Arrangements, the Type `A₃` Braid Arrangement, and Degree-Three Lie Obstructions

This module constructs two fundamental central hyperplane arrangements in `Fin 3 → K` over an
arbitrary field `K`, classifies their rank-two flats without characteristic restrictions, and
establishes the nilpotent Lie-algebraic obstruction distinguishing them:

1. **The `5`-hyperplane chordal `K₄ \ e` arrangement
   (`PaperLib.Projectivization.chordalArrangement`)**:
   consists of `[z₀], [z₁], [z₂], [z₀ + z₁], [z₀ + z₂]` in `ℙ K (Module.Dual K (Fin 3 → K))`. Its
   multiple rank-two flats are the two `3`-point lines `lineSpan [z₀] [z₁]` and `lineSpan [z₀] [z₂]`
   sharing `[z₀]`, with multiplicity-`2` cross-lines
   (`PaperLib.Projectivization.chordalArrangement_apex_transverse`).
2. **The `6`-hyperplane type `A₃` braid arrangement
   (`PaperLib.Projectivization.braidArrangementA3`)**:
   consists of `[z₀], [z₁], [z₂], [z₀ - z₁], [z₀ - z₂], [z₁ - z₂]`, whose `7` rank-two flats
   (`PaperLib.Projectivization.rankTwoFlats_braidArrangementA3`) split into `4` multiple (`3`-point)
   flats (`PaperLib.Projectivization.multipleRankTwoFlats_braidArrangementA3`) and `3` simple
   (`2`-point) flats (`PaperLib.Projectivization.simpleRankTwoFlats_braidArrangementA3`). Over any
   commutative ring `R`, the `3`-step nilpotent `R`-Lie algebra
   `PaperLib.Projectivization.BraidObstructionLie` kills all holonomy relations
   (`PaperLib.Projectivization.braidObstructionGen_lie_sum_eq_zero`) while `⁅e₂, ⁅e₀, e₁⁆⁆ ≠ 0`
   whenever `[Nontrivial R]` (`PaperLib.Projectivization.braidObstructionBasis_triple_lie_ne_zero`).

## Main declarations

* `PaperLib.Projectivization.chordalForm`, `PaperLib.Projectivization.chordalPoint`: defining
  linear forms and injective `Fin 5` parameterization of the chordal `K₄ \ e` hyperplanes
  (`PaperLib.Projectivization.hyperplane_chordalPoint`).
* `PaperLib.Projectivization.chordalArrangement`,
  `PaperLib.Projectivization.card_chordalArrangement`,
  `PaperLib.Projectivization.mem_multipleRankTwoFlats_chordalArrangement_iff`,
  `PaperLib.Projectivization.chordalArrangement_apex_transverse`: the `5`-hyperplane chordal
  arrangement, its multiple rank-two flat classification, and apex-transverse property.
* `PaperLib.Projectivization.braidA3Form`, `PaperLib.Projectivization.braidA3Point`: defining
  linear forms and injective `Fin 6` parameterization of the projectivized `A₃` braid hyperplanes
  (`PaperLib.Projectivization.hyperplane_braidA3Point`).
* `PaperLib.Projectivization.braidArrangementA3`,
  `PaperLib.Projectivization.card_braidArrangementA3`,
  `PaperLib.Projectivization.braidA3FlatIndices`, `PaperLib.Projectivization.braidA3FlatPair`,
  `PaperLib.Projectivization.braidA3Flat`,
  `PaperLib.Projectivization.rankTwoFlats_braidArrangementA3`,
  `PaperLib.Projectivization.localizedArrangement_braidA3Flat`,
  `PaperLib.Projectivization.multipleRankTwoFlats_braidArrangementA3`,
  `PaperLib.Projectivization.simpleRankTwoFlats_braidArrangementA3`,
  `PaperLib.Projectivization.exists_localizedArrangement_braidArrangementA3`: the `6`-hyperplane
  `A₃` braid arrangement and complete `7`-flat (`4` multiple + `3` simple) classification.
* `PaperLib.Projectivization.BraidObstructionLie`,
  `PaperLib.Projectivization.braidObstructionBasis`,
  `PaperLib.Projectivization.braidObstructionGen`,
  `PaperLib.Projectivization.braidObstructionGen_lie_sum_eq_zero`,
  `PaperLib.Projectivization.braidObstructionBasis_triple_lie_ne_zero`: `3`-step nilpotent `R`-Lie
  algebra witnessing the degree-three holonomy obstruction on `braidArrangementA3 K`.
-/

public section

namespace PaperLib.Projectivization

open scoped LinearAlgebra.Projectivization
open _root_.Projectivization (mk submodule_mk mk_eq_mk_iff')

/-! ### Shared linear-algebraic and binomial-saturation helpers -/

section Helpers

variable {K : Type*} [Field K]

private def coord3 (i : Fin 3) : Module.Dual K (Fin 3 → K) := LinearMap.proj i

private def stdVec (j : Fin 3) : Fin 3 → K := fun i ↦ if i = j then (1 : K) else 0

private lemma dual_ne_zero_of_eval {α : Module.Dual K (Fin 3 → K)}
    (v : Fin 3 → K) (h : α v = 1) : α ≠ 0 := by
  intro h0
  have happ := DFunLike.congr_fun h0 v
  rw [LinearMap.zero_apply, h] at happ
  exact one_ne_zero happ

private lemma mk_eq_mk_imp_false {α β : Module.Dual K (Fin 3 → K)}
    (hα : α ≠ 0) (hβ : β ≠ 0) (v w : Fin 3 → K)
    (hαv : α v = 1) (hαw : α w = 0) (hβw : β w ≠ 0)
    (h : mk K α hα = mk K β hβ) : False := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ hα hβ).mp h
  have hcw := DFunLike.congr_fun hc w
  rw [LinearMap.smul_apply, smul_eq_mul, hαw] at hcw
  have hw : c = 0 := (mul_eq_zero.mp hcw).resolve_right hβw
  have hv := DFunLike.congr_fun hc v
  rw [LinearMap.smul_apply, hw, zero_smul, hαv] at hv
  exact zero_ne_one hv

private lemma submodule_add_le_lineSpan {α β γ : Module.Dual K (Fin 3 → K)}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (h : γ = α + β) :
    (mk K γ hγ).submodule ≤ lineSpan (mk K α hα) (mk K β hβ) := by
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem, h]
  refine Submodule.add_mem _ (submodule_le_lineSpan_left _ _ ?_)
    (submodule_le_lineSpan_right _ _ ?_) <;>
    · rw [submodule_mk]; exact Submodule.mem_span_singleton_self _

private lemma submodule_sub_le_lineSpan {α β γ : Module.Dual K (Fin 3 → K)}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (h : γ = α - β) :
    (mk K γ hγ).submodule ≤ lineSpan (mk K α hα) (mk K β hβ) := by
  rw [submodule_mk, Submodule.span_singleton_le_iff_mem, h]
  refine Submodule.sub_mem _ (submodule_le_lineSpan_left _ _ ?_)
    (submodule_le_lineSpan_right _ _ ?_) <;>
    · rw [submodule_mk]; exact Submodule.mem_span_singleton_self _

private lemma lineSpan_injective_of_kerVec {n : ℕ}
    (α β : Fin n → Module.Dual K (Fin 3 → K))
    (hα : ∀ r, α r ≠ 0) (hβ : ∀ r, β r ≠ 0) (v : Fin n → (Fin 3 → K))
    (hker₁ : ∀ s, α s (v s) = 0) (hker₂ : ∀ s, β s (v s) = 0)
    (hsep : ∀ r s, r ≠ s → α r (v s) ≠ 0 ∨ β r (v s) ≠ 0) :
    Function.Injective (fun r : Fin n ↦ lineSpan (mk K (α r) (hα r)) (mk K (β r) (hβ r))) := by
  intro r s hrs; dsimp at hrs; by_contra hne
  have hvan : ∀ φ ∈ lineSpan (mk K (α s) (hα s)) (mk K (β s) (hβ s)), φ (v s) = 0 := by
    intro φ hφ; rw [lineSpan_def, submodule_mk, submodule_mk, Submodule.mem_sup] at hφ
    rcases hφ with ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hφ₁
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hφ₂
    simp [hker₁ s, hker₂ s]
  have hp1 : α r (v s) = 0 := hvan _ (hrs ▸ submodule_le_lineSpan_left _ _
    (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self _))
  have hp2 : β r (v s) = 0 := hvan _ (hrs ▸ submodule_le_lineSpan_right _ _
    (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self _))
  exact (hsep r s hne).elim (fun h ↦ h hp1) (fun h ↦ h hp2)

private lemma saturation_of_sum_choose_two_eq {V : Type*} [AddCommGroup V] [Module K V]
    {A : Finset (ℙ K (Module.Dual K V))} {n : ℕ}
    (f : Fin n ↪ Submodule K (Module.Dual K V))
    (S : Fin n → Finset (ℙ K (Module.Dual K V)))
    (hmem : ∀ r : Fin n, f r ∈ rankTwoFlats A)
    (hS_two : ∀ r : Fin n, 2 ≤ (S r).card)
    (hsub_loc : ∀ r : Fin n, S r ⊆ localizedArrangement A (f r))
    (hsum : ∑ r : Fin n, (S r).card.choose 2 = A.card.choose 2) :
    rankTwoFlats A = Finset.univ.map f ∧
      ∀ r : Fin n, localizedArrangement A (f r) = S r := by
  classical
  have hsub : Finset.univ.map f ⊆ rankTwoFlats A := fun X hX ↦ by
    rcases Finset.mem_map.mp hX with ⟨r, -, rfl⟩; exact hmem r
  have hle_choose : ∀ r : Fin n,
      (S r).card.choose 2 ≤ (localizedArrangement A (f r)).card.choose 2 :=
    fun r ↦ Nat.choose_le_choose 2 (Finset.card_le_card (hsub_loc r))
  have hsdiff :=
    (Finset.sum_sdiff hsub (f := fun X ↦ (localizedArrangement A X).card.choose 2)).symm
  rw [← choose_two_card_eq_sum_rankTwoFlats A, Finset.sum_map Finset.univ f _] at hsdiff
  have hdiff_zero : ∑ X ∈ rankTwoFlats A \ Finset.univ.map f,
      (localizedArrangement A X).card.choose 2 = 0 := by
    have h1 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hle_choose r; omega
  have heq_flats : rankTwoFlats A = Finset.univ.map f := by
    refine Finset.Subset.antisymm (fun X hX ↦ ?_) hsub; by_contra hnot
    have hpos := Nat.choose_le_choose 2 (two_le_card_localizedArrangement_of_mem_rankTwoFlats hX)
    have hle_zero := Finset.single_le_sum (f := fun Y ↦ (localizedArrangement A Y).card.choose 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨hX, hnot⟩)
    rw [Nat.choose_self] at hpos; omega
  refine ⟨heq_flats, fun r ↦ ?_⟩
  have _hsum_eq : ∑ s : Fin n, (S s).card.choose 2 =
      ∑ s : Fin n, (localizedArrangement A (f s)).card.choose 2 := by omega
  have hr_choose : (S r).card.choose 2 = (localizedArrangement A (f r)).card.choose 2 := by
    by_contra hne
    have hlt := Finset.sum_lt_sum (fun s _ ↦ hle_choose s)
      ⟨r, Finset.mem_univ r, lt_of_le_of_ne (hle_choose r) hne⟩
    omega
  have hcard_le : (localizedArrangement A (f r)).card ≤ (S r).card := by
    by_contra hgt
    have hsucc : (S r).card + 1 ≤ (localizedArrangement A (f r)).card := by omega
    have hstep : ((S r).card + 1).choose 2 = (S r).card.choose 2 + (S r).card := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ' (S r).card 1
    have hmono := Nat.choose_le_choose 2 hsucc
    have hSr := hS_two r; omega
  exact (Finset.eq_of_subset_of_card_le (hsub_loc r) hcard_le).symm

end Helpers

/-! ### Part 1: The `5`-hyperplane chordal `K₄ \ e` bouquet arrangement -/

section Chordal

/-- The five defining linear forms `z₀, z₁, z₂, z₀ + z₁, z₀ + z₂` on `Fin 3 → K` of the chordal
`K₄ \ e` bouquet arrangement. -/
def chordalForm (K : Type*) [Field K] : Fin 5 → Module.Dual K (Fin 3 → K)
  | 0 => coord3 0 | 1 => coord3 1 | 2 => coord3 2
  | 3 => coord3 0 + coord3 1 | 4 => coord3 0 + coord3 2

/-- Evaluation of the `0`-th chordal form `z₀`. -/
@[simp] theorem chordalForm_zero_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    chordalForm K 0 v = v 0 := by rfl

/-- Evaluation of the `1`-st chordal form `z₁`. -/
@[simp] theorem chordalForm_one_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    chordalForm K 1 v = v 1 := by rfl

/-- Evaluation of the `2`-nd chordal form `z₂`. -/
@[simp] theorem chordalForm_two_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    chordalForm K 2 v = v 2 := by rfl

/-- Evaluation of the `3`-rd chordal form `z₀ + z₁`. -/
@[simp] theorem chordalForm_three_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    chordalForm K 3 v = v 0 + v 1 := by rfl

/-- Evaluation of the `4`-th chordal form `z₀ + z₂`. -/
@[simp] theorem chordalForm_four_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    chordalForm K 4 v = v 0 + v 2 := by rfl

/-- Each defining linear form `chordalForm K i` of the chordal arrangement is nonzero over any
field `K`. -/
theorem chordalForm_ne_zero (K : Type*) [Field K] (i : Fin 5) : chordalForm K i ≠ 0 := by
  fin_cases i
  · exact dual_ne_zero_of_eval (stdVec 0) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 1) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 2) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 0) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 0) (by simp [stdVec])

private def sepVecChordal {K : Type*} [Field K] : Fin 5 → Fin 5 → (Fin 3 → K) × (Fin 3 → K)
  | 0, 1 => (stdVec 0, stdVec 1) | 0, 2 => (stdVec 0, stdVec 2)
  | 0, 3 => (stdVec 0 - stdVec 1, stdVec 1) | 0, 4 => (stdVec 0 - stdVec 2, stdVec 2)
  | 1, 2 => (stdVec 1, stdVec 2) | 1, 3 => (stdVec 1 - stdVec 0, stdVec 0)
  | 1, 4 => (stdVec 1, stdVec 0) | 2, 3 => (stdVec 2, stdVec 0)
  | 2, 4 => (stdVec 2 - stdVec 0, stdVec 0) | 3, 4 => (stdVec 1, stdVec 2)
  | _, _ => (0, 0)

private lemma chordal_mk_injective {K : Type*} [Field K] :
    Function.Injective (fun i : Fin 5 ↦ mk K (chordalForm K i) (chordalForm_ne_zero K i)) := by
  intro i j hij; by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  refine mk_eq_mk_imp_false (chordalForm_ne_zero K i) (chordalForm_ne_zero K j)
    (sepVecChordal (K := K) i j).1 (sepVecChordal (K := K) i j).2 ?_ ?_ ?_ hij
  all_goals fin_cases i <;> fin_cases j <;> first | contradiction | simp [sepVecChordal, stdVec]

/-- Injective `Fin 5` parameterization of the chordal `K₄ \ e` bouquet arrangement in
`ℙ K (Module.Dual K (Fin 3 → K))`, sending `0, 1, 2, 3, 4` to `[z₀], [z₁], [z₂], [z₀ + z₁],
[z₀ + z₂]`. -/
def chordalPoint (K : Type*) [Field K] : Fin 5 ↪ ℙ K (Module.Dual K (Fin 3 → K)) where
  toFun i := mk K (chordalForm K i) (chordalForm_ne_zero K i)
  inj' := chordal_mk_injective

/-- Evaluation of `chordalPoint K i` as the projective class of `chordalForm K i`. -/
theorem chordalPoint_apply (K : Type*) [Field K] (i : Fin 5) :
    chordalPoint K i = mk K (chordalForm K i) (chordalForm_ne_zero K i) := by rfl

/-- The central hyperplane cut out by `chordalPoint K i` is the kernel of `chordalForm K i`. -/
@[simp]
theorem hyperplane_chordalPoint (K : Type*) [Field K] (i : Fin 5) :
    hyperplane (chordalPoint K i) = LinearMap.ker (chordalForm K i) :=
  hyperplane_mk (chordalForm_ne_zero K i)

/-- The `5`-hyperplane chordal `K₄ \ e` bouquet arrangement in `Fin 3 → K`. -/
def chordalArrangement (K : Type*) [Field K] : Finset (ℙ K (Module.Dual K (Fin 3 → K))) :=
  Finset.univ.map (chordalPoint K)

/-- Definitional unfolding of `Projectivization.chordalArrangement`. -/
lemma chordalArrangement_def (K : Type*) [Field K] :
    chordalArrangement K = Finset.univ.map (chordalPoint K) := by rfl

/-- Over any field `K`, the chordal `K₄ \ e` bouquet arrangement `chordalArrangement K` has
cardinality `5`. -/
@[simp]
theorem card_chordalArrangement (K : Type*) [Field K] :
    (chordalArrangement K).card = 5 := by simp [chordalArrangement]

/-- A projective point belongs to `chordalArrangement K` if and only if it equals
`chordalPoint K i` for some `i : Fin 5`. -/
@[grind =]
theorem mem_chordalArrangement_iff {K : Type*} [Field K]
    {H : ℙ K (Module.Dual K (Fin 3 → K))} :
    H ∈ chordalArrangement K ↔ ∃ i : Fin 5, chordalPoint K i = H := by simp [chordalArrangement]

/-- Each indexed projective point `chordalPoint K i` belongs to `chordalArrangement K`. -/
theorem chordalPoint_mem_chordalArrangement {K : Type*} [Field K] (i : Fin 5) :
    chordalPoint K i ∈ chordalArrangement K := mem_chordalArrangement_iff.mpr ⟨i, rfl⟩

private def chordalFlatPair : Fin 6 → Fin 5 × Fin 5
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 2) | 3 => (1, 4) | 4 => (2, 3) | 5 => (3, 4)

private def chordalKerVec {K : Type*} [Field K] : Fin 6 → (Fin 3 → K)
  | 0 => stdVec 2 | 1 => stdVec 1 | 2 => stdVec 0
  | 3 => stdVec 0 - stdVec 2 | 4 => stdVec 0 - stdVec 1 | 5 => stdVec 0 - stdVec 1 - stdVec 2

private def chordalFlatIndices : Fin 6 → Finset (Fin 5)
  | 0 => {0, 1, 3} | 1 => {0, 2, 4} | 2 => {1, 2} | 3 => {1, 4} | 4 => {2, 3} | 5 => {3, 4}

private lemma chordalFlat_injective {K : Type*} [Field K] :
    Function.Injective (fun r : Fin 6 ↦
      lineSpan (chordalPoint K (chordalFlatPair r).1) (chordalPoint K (chordalFlatPair r).2)) := by
  refine lineSpan_injective_of_kerVec (fun r ↦ chordalForm K (chordalFlatPair r).1)
    (fun r ↦ chordalForm K (chordalFlatPair r).2)
    (fun _ ↦ chordalForm_ne_zero K _) (fun _ ↦ chordalForm_ne_zero K _) chordalKerVec ?_ ?_ ?_
  · intro s; fin_cases s <;> simp [chordalFlatPair, chordalKerVec, stdVec]
  · intro s; fin_cases s <;> simp [chordalFlatPair, chordalKerVec, stdVec]
  · intro r s hne; fin_cases r <;> fin_cases s <;>
      first | contradiction | simp [chordalFlatPair, chordalKerVec, stdVec]

private def chordalFlatEmbedding (K : Type*) [Field K] :
    Fin 6 ↪ Submodule K (Module.Dual K (Fin 3 → K)) where
  toFun r := lineSpan (chordalPoint K (chordalFlatPair r).1) (chordalPoint K (chordalFlatPair r).2)
  inj' := chordalFlat_injective

private lemma chordalFlat_mem_rankTwoFlats {K : Type*} [Field K] (r : Fin 6) :
    chordalFlatEmbedding K r ∈ rankTwoFlats (chordalArrangement K) := by
  refine lineSpan_mem_rankTwoFlats (chordalPoint_mem_chordalArrangement _)
    (chordalPoint_mem_chordalArrangement _) fun h ↦ ?_
  have heq := (chordalPoint K).injective h; fin_cases r <;> simp [chordalFlatPair] at heq

private lemma chordalFlat_subset_localized {K : Type*} [Field K] (r : Fin 6) :
    (chordalFlatIndices r).map (chordalPoint K) ⊆
      localizedArrangement (chordalArrangement K) (chordalFlatEmbedding K r) := by
  intro H hH; rcases Finset.mem_map.mp hH with ⟨k, hk, rfl⟩
  rw [mem_localizedArrangement_iff]; refine ⟨chordalPoint_mem_chordalArrangement k, ?_⟩
  fin_cases r <;> simp only [chordalFlatIndices, Finset.mem_insert, Finset.mem_singleton] at hk
  · rcases hk with rfl | rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _
    · exact submodule_add_le_lineSpan _ _ _ rfl
  · rcases hk with rfl | rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _
    · exact submodule_add_le_lineSpan _ _ _ rfl
  all_goals
    rcases hk with rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _

private lemma chordal_saturation (K : Type*) [Field K] :
    rankTwoFlats (chordalArrangement K) = Finset.univ.map (chordalFlatEmbedding K) ∧
      ∀ r : Fin 6, localizedArrangement (chordalArrangement K) (chordalFlatEmbedding K r) =
        (chordalFlatIndices r).map (chordalPoint K) := by
  refine saturation_of_sum_choose_two_eq (chordalFlatEmbedding K)
    (fun r ↦ (chordalFlatIndices r).map (chordalPoint K))
    chordalFlat_mem_rankTwoFlats ?_ chordalFlat_subset_localized ?_
  · intro r; rw [Finset.card_map]; fin_cases r <;> decide
  · rw [card_chordalArrangement]; simp only [Finset.card_map]; decide

/-- The localization of `chordalArrangement K` at `lineSpan [z₀] [z₁]` consists precisely of
`[z₀], [z₁], [z₀ + z₁]`. -/
theorem localizedArrangement_chordal_first (K : Type*) [Field K] :
    localizedArrangement (chordalArrangement K)
      (lineSpan (chordalPoint K 0) (chordalPoint K 1)) =
      ({0, 1, 3} : Finset (Fin 5)).map (chordalPoint K) := (chordal_saturation K).2 0

/-- The localization of `chordalArrangement K` at `lineSpan [z₀] [z₂]` consists precisely of
`[z₀], [z₂], [z₀ + z₂]`. -/
theorem localizedArrangement_chordal_second (K : Type*) [Field K] :
    localizedArrangement (chordalArrangement K)
      (lineSpan (chordalPoint K 0) (chordalPoint K 2)) =
      ({0, 2, 4} : Finset (Fin 5)).map (chordalPoint K) := (chordal_saturation K).2 1

/-- The multiple rank-two flats of `chordalArrangement K` are precisely the two `3`-point lines
`lineSpan [z₀] [z₁]` and `lineSpan [z₀] [z₂]`. -/
theorem mem_multipleRankTwoFlats_chordalArrangement_iff {K : Type*} [Field K]
    {X : Submodule K (Module.Dual K (Fin 3 → K))} :
    X ∈ multipleRankTwoFlats (chordalArrangement K) ↔
      X = lineSpan (chordalPoint K 0) (chordalPoint K 1) ∨
        X = lineSpan (chordalPoint K 0) (chordalPoint K 2) := by
  rw [mem_multipleRankTwoFlats_iff, (chordal_saturation K).1, Finset.mem_map]
  constructor
  · rintro ⟨⟨r, -, rfl⟩, hcard⟩
    rw [(chordal_saturation K).2 r, Finset.card_map] at hcard
    fin_cases r
    · exact Or.inl rfl
    · exact Or.inr rfl
    all_goals exfalso; revert hcard; decide
  · rintro (rfl | rfl)
    · refine ⟨⟨0, Finset.mem_univ 0, rfl⟩, ?_⟩
      rw [localizedArrangement_chordal_first, Finset.card_map]; decide
    · refine ⟨⟨1, Finset.mem_univ 1, rfl⟩, ?_⟩
      rw [localizedArrangement_chordal_second, Finset.card_map]; decide

/-- The chordal `K₄ \ e` arrangement has exactly `2` multiple rank-two flats over any field `K`. -/
theorem card_multipleRankTwoFlats_chordalArrangement (K : Type*) [Field K] :
    (multipleRankTwoFlats (chordalArrangement K)).card = 2 := by
  classical
  have heq : multipleRankTwoFlats (chordalArrangement K) =
      {chordalFlatEmbedding K 0, chordalFlatEmbedding K 1} := by
    ext X
    rw [mem_multipleRankTwoFlats_chordalArrangement_iff, Finset.mem_insert, Finset.mem_singleton]
    rfl
  rw [heq, Finset.card_pair]
  exact fun h ↦ absurd ((chordalFlatEmbedding K).injective h) (by decide)

private lemma card_localized_chordal_cross {K : Type*} [Field K] {i j : Fin 5}
    (hij : (i, j) = (1, 2) ∨ (i, j) = (1, 4) ∨ (i, j) = (2, 3) ∨ (i, j) = (3, 4)) :
    (localizedArrangement (chordalArrangement K)
      (lineSpan (chordalPoint K i) (chordalPoint K j))).card = 2 := by
  have hcard : ∀ r : Fin 6, r ∈ ({2, 3, 4, 5} : Finset (Fin 6)) →
      (localizedArrangement (chordalArrangement K) (chordalFlatEmbedding K r)).card = 2 := by
    intro r hr; rw [(chordal_saturation K).2 r, Finset.card_map]
    fin_cases r <;> simp at hr <;> decide
  rcases hij with h | h | h | h <;> cases h
  · exact hcard 2 (by decide)
  · exact hcard 3 (by decide)
  · exact hcard 4 (by decide)
  · exact hcard 5 (by decide)

/-- Apex-transverse property of `chordalArrangement K`: every multiple rank-two flat contains the
common apex `chordalPoint K 0`, and every dual line joining a non-apex member of a multiple flat
to a hyperplane outside that flat has localized cardinality `2`. -/
theorem chordalArrangement_apex_transverse (K : Type*) [Field K]
    {X : Submodule K (Module.Dual K (Fin 3 → K))}
    (hX : X ∈ multipleRankTwoFlats (chordalArrangement K)) :
    chordalPoint K 0 ∈ localizedArrangement (chordalArrangement K) X ∧
      ∀ H ∈ localizedArrangement (chordalArrangement K) X, H ≠ chordalPoint K 0 →
        ∀ M ∈ chordalArrangement K, M ∉ localizedArrangement (chordalArrangement K) X →
          (localizedArrangement (chordalArrangement K) (lineSpan M H)).card = 2 := by
  rcases mem_multipleRankTwoFlats_chordalArrangement_iff.mp hX with rfl | rfl
  · rw [localizedArrangement_chordal_first]
    refine ⟨Finset.mem_map.mpr ⟨0, by decide, rfl⟩, fun H hH hH0 M hM hMnot ↦ ?_⟩
    rcases Finset.mem_map.mp hH with ⟨i, hi, rfl⟩
    rcases mem_chordalArrangement_iff.mp hM with ⟨j, rfl⟩
    have hi0 : i ≠ 0 := fun h ↦ hH0 (h ▸ rfl)
    have hjnot : j ∉ ({0, 1, 3} : Finset (Fin 5)) := fun hj ↦
      hMnot (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    fin_cases i <;> simp at hi hi0 <;> fin_cases j <;> simp at hjnot
    · rw [lineSpan_comm]; exact card_localized_chordal_cross (Or.inl rfl)
    · rw [lineSpan_comm]; exact card_localized_chordal_cross (Or.inr (Or.inl rfl))
    · exact card_localized_chordal_cross (Or.inr (Or.inr (Or.inl rfl)))
    · rw [lineSpan_comm]; exact card_localized_chordal_cross (Or.inr (Or.inr (Or.inr rfl)))
  · rw [localizedArrangement_chordal_second]
    refine ⟨Finset.mem_map.mpr ⟨0, by decide, rfl⟩, fun H hH hH0 M hM hMnot ↦ ?_⟩
    rcases Finset.mem_map.mp hH with ⟨i, hi, rfl⟩
    rcases mem_chordalArrangement_iff.mp hM with ⟨j, rfl⟩
    have hi0 : i ≠ 0 := fun h ↦ hH0 (h ▸ rfl)
    have hjnot : j ∉ ({0, 2, 4} : Finset (Fin 5)) := fun hj ↦
      hMnot (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
    fin_cases i <;> simp at hi hi0 <;> fin_cases j <;> simp at hjnot
    · exact card_localized_chordal_cross (Or.inl rfl)
    · rw [lineSpan_comm]; exact card_localized_chordal_cross (Or.inr (Or.inr (Or.inl rfl)))
    · exact card_localized_chordal_cross (Or.inr (Or.inl rfl))
    · exact card_localized_chordal_cross (Or.inr (Or.inr (Or.inr rfl)))

end Chordal

/-! ### Part 2: The `6`-hyperplane projectivized `A₃` braid arrangement -/

section BraidA3

/-- The six defining linear forms `z₀, z₁, z₂, z₀ - z₁, z₀ - z₂, z₁ - z₂` on `Fin 3 → K` of the
projectivized `A₃` braid arrangement. -/
def braidA3Form (K : Type*) [Field K] : Fin 6 → Module.Dual K (Fin 3 → K)
  | 0 => coord3 0 | 1 => coord3 1 | 2 => coord3 2
  | 3 => coord3 0 - coord3 1 | 4 => coord3 0 - coord3 2 | 5 => coord3 1 - coord3 2

/-- Evaluation of the `0`-th `A₃` braid form `z₀`. -/
@[simp] theorem braidA3Form_zero_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    braidA3Form K 0 v = v 0 := by rfl

/-- Evaluation of the `1`-st `A₃` braid form `z₁`. -/
@[simp] theorem braidA3Form_one_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    braidA3Form K 1 v = v 1 := by rfl

/-- Evaluation of the `2`-nd `A₃` braid form `z₂`. -/
@[simp] theorem braidA3Form_two_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    braidA3Form K 2 v = v 2 := by rfl

/-- Evaluation of the `3`-rd `A₃` braid form `z₀ - z₁`. -/
@[simp] theorem braidA3Form_three_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    braidA3Form K 3 v = v 0 - v 1 := by rfl

/-- Evaluation of the `4`-th `A₃` braid form `z₀ - z₂`. -/
@[simp] theorem braidA3Form_four_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    braidA3Form K 4 v = v 0 - v 2 := by rfl

/-- Evaluation of the `5`-th `A₃` braid form `z₁ - z₂`. -/
@[simp] theorem braidA3Form_five_apply {K : Type*} [Field K] (v : Fin 3 → K) :
    braidA3Form K 5 v = v 1 - v 2 := by rfl

/-- Each defining linear form `braidA3Form K i` of the projectivized `A₃` braid arrangement is
nonzero over any field `K` (including characteristic `2`). -/
theorem braidA3Form_ne_zero (K : Type*) [Field K] (i : Fin 6) : braidA3Form K i ≠ 0 := by
  fin_cases i
  · exact dual_ne_zero_of_eval (stdVec 0) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 1) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 2) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 0) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 0) (by simp [stdVec])
  · exact dual_ne_zero_of_eval (stdVec 1) (by simp [stdVec])

private def sepVecBraid {K : Type*} [Field K] : Fin 6 → Fin 6 → (Fin 3 → K) × (Fin 3 → K)
  | 0, 1 => (stdVec 0, stdVec 1) | 0, 2 => (stdVec 0, stdVec 2)
  | 0, 3 => (stdVec 0 + stdVec 1, stdVec 1) | 0, 4 => (stdVec 0 + stdVec 2, stdVec 2)
  | 0, 5 => (stdVec 0, stdVec 1) | 1, 2 => (stdVec 1, stdVec 2)
  | 1, 3 => (stdVec 1 + stdVec 0, stdVec 0) | 1, 4 => (stdVec 1, stdVec 0)
  | 1, 5 => (stdVec 1 + stdVec 2, stdVec 2) | 2, 3 => (stdVec 2, stdVec 0)
  | 2, 4 => (stdVec 2 + stdVec 0, stdVec 0) | 2, 5 => (stdVec 2 + stdVec 1, stdVec 1)
  | 3, 4 => (stdVec 0, stdVec 2) | 3, 5 => (stdVec 0, stdVec 2)
  | 4, 5 => (stdVec 0, stdVec 1) | _, _ => (0, 0)

private lemma braidA3_mk_injective {K : Type*} [Field K] :
    Function.Injective (fun i : Fin 6 ↦ mk K (braidA3Form K i) (braidA3Form_ne_zero K i)) := by
  intro i j hij; by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  refine mk_eq_mk_imp_false (braidA3Form_ne_zero K i) (braidA3Form_ne_zero K j)
    (sepVecBraid (K := K) i j).1 (sepVecBraid (K := K) i j).2 ?_ ?_ ?_ hij
  all_goals fin_cases i <;> fin_cases j <;> first | contradiction | simp [sepVecBraid, stdVec]

/-- Injective `Fin 6` parameterization of the projectivized `A₃` braid hyperplanes in
`ℙ K (Module.Dual K (Fin 3 → K))`, sending `0, 1, 2, 3, 4, 5` to
`[z₀], [z₁], [z₂], [z₀ - z₁], [z₀ - z₂], [z₁ - z₂]`. -/
def braidA3Point (K : Type*) [Field K] : Fin 6 ↪ ℙ K (Module.Dual K (Fin 3 → K)) where
  toFun i := mk K (braidA3Form K i) (braidA3Form_ne_zero K i)
  inj' := braidA3_mk_injective

/-- Evaluation of `braidA3Point K i` as the projective class of `braidA3Form K i`. -/
theorem braidA3Point_apply (K : Type*) [Field K] (i : Fin 6) :
    braidA3Point K i = mk K (braidA3Form K i) (braidA3Form_ne_zero K i) := by rfl

/-- The central hyperplane cut out by `braidA3Point K i` is the kernel of `braidA3Form K i`. -/
@[simp]
theorem hyperplane_braidA3Point (K : Type*) [Field K] (i : Fin 6) :
    hyperplane (braidA3Point K i) = LinearMap.ker (braidA3Form K i) :=
  hyperplane_mk (braidA3Form_ne_zero K i)

/-- The `6`-hyperplane projectivized `A₃` braid arrangement in `Fin 3 → K`. -/
def braidArrangementA3 (K : Type*) [Field K] : Finset (ℙ K (Module.Dual K (Fin 3 → K))) :=
  Finset.univ.map (braidA3Point K)

/-- Definitional unfolding of `Projectivization.braidArrangementA3`. -/
lemma braidArrangementA3_def (K : Type*) [Field K] :
    braidArrangementA3 K = Finset.univ.map (braidA3Point K) := by rfl

/-- Over any field `K`, the projectivized `A₃` braid arrangement `braidArrangementA3 K` has
cardinality `6`. -/
@[simp]
theorem card_braidArrangementA3 (K : Type*) [Field K] :
    (braidArrangementA3 K).card = 6 := by simp [braidArrangementA3]

/-- A projective point belongs to `braidArrangementA3 K` if and only if it equals
`braidA3Point K i` for some `i : Fin 6`. -/
@[grind =]
theorem mem_braidArrangementA3_iff {K : Type*} [Field K]
    {H : ℙ K (Module.Dual K (Fin 3 → K))} :
    H ∈ braidArrangementA3 K ↔ ∃ i : Fin 6, braidA3Point K i = H := by simp [braidArrangementA3]

/-- Each indexed projective point `braidA3Point K i` belongs to `braidArrangementA3 K`. -/
theorem braidA3Point_mem_braidArrangementA3 {K : Type*} [Field K] (i : Fin 6) :
    braidA3Point K i ∈ braidArrangementA3 K := mem_braidArrangementA3_iff.mpr ⟨i, rfl⟩

/-- The `7` index subsets of `Fin 6` describing the rank-two flats of `braidArrangementA3 K`:
`4` three-element triangles (`{0, 1, 3}`, `{0, 2, 4}`, `{1, 2, 5}`, `{3, 4, 5}`) and `3`
two-element opposite pairs (`{0, 5}`, `{1, 4}`, `{2, 3}`). -/
@[expose] def braidA3FlatIndices : Fin 7 → Finset (Fin 6)
  | 0 => {0, 1, 3} | 1 => {0, 2, 4} | 2 => {1, 2, 5} | 3 => {3, 4, 5}
  | 4 => {0, 5} | 5 => {1, 4} | 6 => {2, 3}

/-- Index set `{0, 1, 3}` of the `0`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatIndices_zero : braidA3FlatIndices 0 = {0, 1, 3} := rfl

/-- Index set `{0, 2, 4}` of the `1`-st `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatIndices_one : braidA3FlatIndices 1 = {0, 2, 4} := rfl

/-- Index set `{1, 2, 5}` of the `2`-nd `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatIndices_two : braidA3FlatIndices 2 = {1, 2, 5} := rfl

/-- Index set `{3, 4, 5}` of the `3`-rd `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatIndices_three : braidA3FlatIndices 3 = {3, 4, 5} := rfl

/-- Index set `{0, 5}` of the `4`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatIndices_four : braidA3FlatIndices 4 = {0, 5} := rfl

/-- Index set `{1, 4}` of the `5`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatIndices_five : braidA3FlatIndices 5 = {1, 4} := rfl

/-- Index set `{2, 3}` of the `6`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatIndices_six : braidA3FlatIndices 6 = {2, 3} := rfl

/-- Generating index pairs `(i, j) : Fin 6 × Fin 6` spanning the `7` rank-two flats of
`braidArrangementA3 K`. -/
@[expose] def braidA3FlatPair : Fin 7 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 2) | 3 => (3, 4)
  | 4 => (0, 5) | 5 => (1, 4) | 6 => (2, 3)

/-- Generating index pair `(0, 1)` of the `0`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatPair_zero : braidA3FlatPair 0 = (0, 1) := rfl

/-- Generating index pair `(0, 2)` of the `1`-st `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatPair_one : braidA3FlatPair 1 = (0, 2) := rfl

/-- Generating index pair `(1, 2)` of the `2`-nd `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatPair_two : braidA3FlatPair 2 = (1, 2) := rfl

/-- Generating index pair `(3, 4)` of the `3`-rd `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatPair_three : braidA3FlatPair 3 = (3, 4) := rfl

/-- Generating index pair `(0, 5)` of the `4`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatPair_four : braidA3FlatPair 4 = (0, 5) := rfl

/-- Generating index pair `(1, 4)` of the `5`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatPair_five : braidA3FlatPair 5 = (1, 4) := rfl

/-- Generating index pair `(2, 3)` of the `6`-th `A₃` rank-two flat. -/
@[simp] theorem braidA3FlatPair_six : braidA3FlatPair 6 = (2, 3) := rfl

private def braidKerVec {K : Type*} [Field K] : Fin 7 → (Fin 3 → K)
  | 0 => stdVec 2 | 1 => stdVec 1 | 2 => stdVec 0 | 3 => stdVec 0 + stdVec 1 + stdVec 2
  | 4 => stdVec 1 + stdVec 2 | 5 => stdVec 0 + stdVec 2 | 6 => stdVec 0 + stdVec 1

private lemma braidFlat_injective {K : Type*} [Field K] :
    Function.Injective (fun r : Fin 7 ↦ lineSpan
      (braidA3Point K (braidA3FlatPair r).1) (braidA3Point K (braidA3FlatPair r).2)) := by
  refine lineSpan_injective_of_kerVec (fun r ↦ braidA3Form K (braidA3FlatPair r).1)
    (fun r ↦ braidA3Form K (braidA3FlatPair r).2)
    (fun _ ↦ braidA3Form_ne_zero K _) (fun _ ↦ braidA3Form_ne_zero K _) braidKerVec ?_ ?_ ?_
  · intro s; fin_cases s <;> simp [braidA3FlatPair, braidKerVec, stdVec]
  · intro s; fin_cases s <;> simp [braidA3FlatPair, braidKerVec, stdVec]
  · intro r s hne; fin_cases r <;> fin_cases s <;>
      first | contradiction | simp [braidA3FlatPair, braidKerVec, stdVec]

/-- Injective `Fin 7` parameterization of the `7` rank-two flats of `braidArrangementA3 K`:
indices `0, 1, 2, 3` are the four `3`-point triangle flats and `4, 5, 6` are the three `2`-point
simple flats. -/
def braidA3Flat (K : Type*) [Field K] :
    Fin 7 ↪ Submodule K (Module.Dual K (Fin 3 → K)) where
  toFun r := lineSpan (braidA3Point K (braidA3FlatPair r).1) (braidA3Point K (braidA3FlatPair r).2)
  inj' := braidFlat_injective

/-- Evaluation of `braidA3Flat K r` as the dual line spanned by the pair `braidA3FlatPair r`. -/
theorem braidA3Flat_apply (K : Type*) [Field K] (r : Fin 7) :
    braidA3Flat K r = lineSpan (braidA3Point K (braidA3FlatPair r).1)
      (braidA3Point K (braidA3FlatPair r).2) := by rfl

private lemma braidFlat_mem_rankTwoFlats {K : Type*} [Field K] (r : Fin 7) :
    braidA3Flat K r ∈ rankTwoFlats (braidArrangementA3 K) := by
  refine lineSpan_mem_rankTwoFlats (braidA3Point_mem_braidArrangementA3 _)
    (braidA3Point_mem_braidArrangementA3 _) fun h ↦ ?_
  have heq := (braidA3Point K).injective h; fin_cases r <;> simp [braidA3FlatPair] at heq

private lemma braidFlat_subset_localized {K : Type*} [Field K] (r : Fin 7) :
    (braidA3FlatIndices r).map (braidA3Point K) ⊆
      localizedArrangement (braidArrangementA3 K) (braidA3Flat K r) := by
  intro H hH; rcases Finset.mem_map.mp hH with ⟨k, hk, rfl⟩
  rw [mem_localizedArrangement_iff]; refine ⟨braidA3Point_mem_braidArrangementA3 k, ?_⟩
  fin_cases r <;> simp only [braidA3FlatIndices, Finset.mem_insert, Finset.mem_singleton] at hk
  · rcases hk with rfl | rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _
    · exact submodule_sub_le_lineSpan _ _ _ rfl
  · rcases hk with rfl | rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _
    · exact submodule_sub_le_lineSpan _ _ _ rfl
  · rcases hk with rfl | rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _
    · exact submodule_sub_le_lineSpan _ _ _ rfl
  · rcases hk with rfl | rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _
    · refine submodule_sub_le_lineSpan (braidA3Form_ne_zero K 4) (braidA3Form_ne_zero K 3)
        (braidA3Form_ne_zero K 5) ?_ |>.trans (lineSpan_comm _ _).le
      ext v; simp [sub_sub_sub_cancel_left]
  all_goals
    rcases hk with rfl | rfl
    · exact submodule_le_lineSpan_left _ _
    · exact submodule_le_lineSpan_right _ _

private lemma braidA3_saturation (K : Type*) [Field K] :
    rankTwoFlats (braidArrangementA3 K) = Finset.univ.map (braidA3Flat K) ∧
      ∀ r : Fin 7, localizedArrangement (braidArrangementA3 K) (braidA3Flat K r) =
        (braidA3FlatIndices r).map (braidA3Point K) := by
  refine saturation_of_sum_choose_two_eq (braidA3Flat K)
    (fun r ↦ (braidA3FlatIndices r).map (braidA3Point K))
    braidFlat_mem_rankTwoFlats ?_ braidFlat_subset_localized ?_
  · intro r; rw [Finset.card_map]; fin_cases r <;> decide
  · rw [card_braidArrangementA3]; simp only [Finset.card_map]; decide

/-- Complete classification of the rank-two flats of `braidArrangementA3 K` as the image of the
`7`-element embedding `braidA3Flat K`. -/
theorem rankTwoFlats_braidArrangementA3 (K : Type*) [Field K] :
    rankTwoFlats (braidArrangementA3 K) = Finset.univ.map (braidA3Flat K) :=
  (braidA3_saturation K).1

/-- For each `r : Fin 7`, the localization of `braidArrangementA3 K` at `braidA3Flat K r` is the
image of `braidA3FlatIndices r` under `braidA3Point K`. -/
theorem localizedArrangement_braidA3Flat (K : Type*) [Field K] (r : Fin 7) :
    localizedArrangement (braidArrangementA3 K) (braidA3Flat K r) =
      (braidA3FlatIndices r).map (braidA3Point K) :=
  (braidA3_saturation K).2 r

/-- Over any field `K`, `braidArrangementA3 K` has exactly `7` rank-two flats. -/
@[simp]
theorem card_rankTwoFlats_braidArrangementA3 (K : Type*) [Field K] :
    (rankTwoFlats (braidArrangementA3 K)).card = 7 := by
  rw [rankTwoFlats_braidArrangementA3, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The multiple rank-two flats of `braidArrangementA3 K` are precisely the `4` triangle flats
`braidA3Flat K 0, ..., braidA3Flat K 3`. -/
theorem multipleRankTwoFlats_braidArrangementA3 (K : Type*) [Field K] :
    multipleRankTwoFlats (braidArrangementA3 K) =
      ({0, 1, 2, 3} : Finset (Fin 7)).map (braidA3Flat K) := by
  ext X
  rw [mem_multipleRankTwoFlats_iff, rankTwoFlats_braidArrangementA3, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨⟨r, -, rfl⟩, hcard⟩; refine ⟨r, ?_, rfl⟩
    rw [localizedArrangement_braidA3Flat, Finset.card_map] at hcard
    fin_cases r <;> first | decide | (exfalso; revert hcard; decide)
  · rintro ⟨r, hr, rfl⟩; refine ⟨⟨r, Finset.mem_univ r, rfl⟩, ?_⟩
    rw [localizedArrangement_braidA3Flat, Finset.card_map]; fin_cases r <;> simp at hr <;> decide

/-- Over any field `K`, `braidArrangementA3 K` has exactly `4` multiple rank-two flats. -/
@[simp]
theorem card_multipleRankTwoFlats_braidArrangementA3 (K : Type*) [Field K] :
    (multipleRankTwoFlats (braidArrangementA3 K)).card = 4 := by
  rw [multipleRankTwoFlats_braidArrangementA3, Finset.card_map]; decide

/-- The simple rank-two flats of `braidArrangementA3 K` are precisely the `3` opposite-pair flats
`braidA3Flat K 4, braidA3Flat K 5, braidA3Flat K 6`. -/
theorem simpleRankTwoFlats_braidArrangementA3 (K : Type*) [Field K] :
    simpleRankTwoFlats (braidArrangementA3 K) =
      ({4, 5, 6} : Finset (Fin 7)).map (braidA3Flat K) := by
  ext X
  rw [mem_simpleRankTwoFlats_iff, rankTwoFlats_braidArrangementA3, Finset.mem_map, Finset.mem_map]
  constructor
  · rintro ⟨⟨r, -, rfl⟩, hcard⟩; refine ⟨r, ?_, rfl⟩
    rw [localizedArrangement_braidA3Flat, Finset.card_map] at hcard
    fin_cases r <;> first | decide | (exfalso; revert hcard; decide)
  · rintro ⟨r, hr, rfl⟩; refine ⟨⟨r, Finset.mem_univ r, rfl⟩, ?_⟩
    rw [localizedArrangement_braidA3Flat, Finset.card_map]; fin_cases r <;> simp at hr <;> decide

/-- Over any field `K`, `braidArrangementA3 K` has exactly `3` simple rank-two flats. -/
@[simp]
theorem card_simpleRankTwoFlats_braidArrangementA3 (K : Type*) [Field K] :
    (simpleRankTwoFlats (braidArrangementA3 K)).card = 3 := by
  rw [simpleRankTwoFlats_braidArrangementA3, Finset.card_map]; decide

/-- Every rank-two flat of `braidArrangementA3 K` has localization equal to
`(braidA3FlatIndices r).map (braidA3Point K)` for one of the `7` flats `r : Fin 7`. -/
theorem exists_localizedArrangement_braidArrangementA3 {K : Type*} [Field K]
    {X : Submodule K (Module.Dual K (Fin 3 → K))}
    (hX : X ∈ rankTwoFlats (braidArrangementA3 K)) :
    ∃ r : Fin 7,
      localizedArrangement (braidArrangementA3 K) X =
        (braidA3FlatIndices r).map (braidA3Point K) := by
  rw [rankTwoFlats_braidArrangementA3, Finset.mem_map] at hX
  rcases hX with ⟨r, -, rfl⟩; exact ⟨r, localizedArrangement_braidA3Flat K r⟩

/-- The localization of `braidArrangementA3 K` at its first triangle flat
`lineSpan [z₀] [z₁]` consists of `[z₀], [z₁], [z₀ - z₁]`. -/
theorem localizedArrangement_braidA3_firstTriangle (K : Type*) [Field K] :
    localizedArrangement (braidArrangementA3 K)
      (lineSpan (braidA3Point K 0) (braidA3Point K 1)) =
      ({0, 1, 3} : Finset (Fin 6)).map (braidA3Point K) :=
  localizedArrangement_braidA3Flat K 0

/-- The line `lineSpan (braidA3Point K 0) (braidA3Point K 1)` is a multiple rank-two flat of
`braidArrangementA3 K`. -/
theorem braidA3_firstTriangle_mem_multipleRankTwoFlats (K : Type*) [Field K] :
    lineSpan (braidA3Point K 0) (braidA3Point K 1) ∈
      multipleRankTwoFlats (braidArrangementA3 K) := by
  rw [multipleRankTwoFlats_braidArrangementA3]; exact Finset.mem_map.mpr ⟨0, by decide, rfl⟩

/-- The hyperplane `braidA3Point K 0` belongs to the localization at the first triangle flat
`lineSpan (braidA3Point K 0) (braidA3Point K 1)`. -/
theorem braidA3Point_zero_mem_firstTriangle (K : Type*) [Field K] :
    braidA3Point K 0 ∈ localizedArrangement (braidArrangementA3 K)
      (lineSpan (braidA3Point K 0) (braidA3Point K 1)) := by
  rw [localizedArrangement_braidA3_firstTriangle]; exact Finset.mem_map.mpr ⟨0, by decide, rfl⟩

/-- The hyperplane `braidA3Point K 1` belongs to the localization at the first triangle flat
`lineSpan (braidA3Point K 0) (braidA3Point K 1)`. -/
theorem braidA3Point_one_mem_firstTriangle (K : Type*) [Field K] :
    braidA3Point K 1 ∈ localizedArrangement (braidArrangementA3 K)
      (lineSpan (braidA3Point K 0) (braidA3Point K 1)) := by
  rw [localizedArrangement_braidA3_firstTriangle]; exact Finset.mem_map.mpr ⟨1, by decide, rfl⟩

/-- The hyperplane `braidA3Point K 2` does not belong to the localization at the first triangle
flat `lineSpan (braidA3Point K 0) (braidA3Point K 1)`. -/
theorem braidA3Point_two_notMem_firstTriangle (K : Type*) [Field K] :
    braidA3Point K 2 ∉ localizedArrangement (braidArrangementA3 K)
      (lineSpan (braidA3Point K 0) (braidA3Point K 1)) := by
  rw [localizedArrangement_braidA3_firstTriangle, Finset.mem_map]
  rintro ⟨i, hi, heq⟩; cases (braidA3Point K).injective heq; exact absurd hi (by decide)

end BraidA3

/-! ### Part 3: The `3`-step nilpotent `R`-Lie algebra `BraidObstructionLie R` -/

/-- Carrier of the `3`-step nilpotent `R`-Lie algebra `(Fin 6 → R) × (Fin 4 → R) × R` witnessing
the degree-three holonomy obstruction for `braidArrangementA3 K`. -/
@[expose] def BraidObstructionLie (R : Type*) : Type _ :=
  (Fin 6 → R) × (Fin 4 → R) × R

/-- Extensionality for elements of `BraidObstructionLie R` by graded components. -/
@[ext]
theorem BraidObstructionLie.ext {R : Type*} {x y : BraidObstructionLie R}
    (h₁ : ∀ i, x.1 i = y.1 i) (h₂ : ∀ j, x.2.1 j = y.2.1 j) (h₃ : x.2.2 = y.2.2) : x = y :=
  Prod.ext (funext h₁) (Prod.ext (funext h₂) h₃)

section BraidObstructionLieInstances

variable {R : Type*} [CommRing R]

/-- Additive commutative group structure on `BraidObstructionLie R`. -/
instance instAddCommGroupBraidObstructionLie : AddCommGroup (BraidObstructionLie R) :=
  inferInstanceAs (AddCommGroup ((Fin 6 → R) × (Fin 4 → R) × R))

/-- `R`-module structure on `BraidObstructionLie R`. -/
instance instModuleBraidObstructionLie : Module R (BraidObstructionLie R) :=
  inferInstanceAs (Module R ((Fin 6 → R) × (Fin 4 → R) × R))

/-- Degree-one component of `0 : BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.zero_fst : (0 : BraidObstructionLie R).1 = 0 := by rfl

/-- Degree-two component of `0 : BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.zero_snd_fst : (0 : BraidObstructionLie R).2.1 = 0 := by rfl

/-- Degree-three component of `0 : BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.zero_snd_snd : (0 : BraidObstructionLie R).2.2 = 0 := by rfl

/-- Degree-one component of a sum in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.add_fst (x y : BraidObstructionLie R) :
    (x + y).1 = x.1 + y.1 := by rfl

/-- Degree-two component of a sum in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.add_snd_fst (x y : BraidObstructionLie R) :
    (x + y).2.1 = x.2.1 + y.2.1 := by rfl

/-- Degree-three component of a sum in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.add_snd_snd (x y : BraidObstructionLie R) :
    (x + y).2.2 = x.2.2 + y.2.2 := by rfl

/-- Degree-one component of a scalar multiple in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.smul_fst (t : R) (x : BraidObstructionLie R) :
    (t • x).1 = t • x.1 := by rfl

/-- Degree-two component of a scalar multiple in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.smul_snd_fst (t : R) (x : BraidObstructionLie R) :
    (t • x).2.1 = t • x.2.1 := by rfl

/-- Degree-three component of a scalar multiple in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.smul_snd_snd (t : R) (x : BraidObstructionLie R) :
    (t • x).2.2 = t * x.2.2 := by rfl

/-- Degree-two alternating bilinear map `(Fin 6 → R) → (Fin 6 → R) → (Fin 4 → R)` encoding the
four `3`-point flat brackets of `braidArrangementA3`. -/
@[expose] def braidObstructionB1 (u v : Fin 6 → R) : Fin 4 → R
  | 0 => (u 0 * v 1 - u 1 * v 0) + (u 1 * v 3 - u 3 * v 1) + (u 3 * v 0 - u 0 * v 3)
  | 1 => (u 0 * v 2 - u 2 * v 0) + (u 2 * v 4 - u 4 * v 2) + (u 4 * v 0 - u 0 * v 4)
  | 2 => (u 1 * v 2 - u 2 * v 1) + (u 2 * v 5 - u 5 * v 2) + (u 5 * v 1 - u 1 * v 5)
  | 3 => (u 3 * v 4 - u 4 * v 3) + (u 4 * v 5 - u 5 * v 4) + (u 5 * v 3 - u 3 * v 5)

/-- Degree-three bilinear pairing `(Fin 6 → R) → (Fin 4 → R) → R` satisfying the Jacobi cocycle
identity against `braidObstructionB1`. -/
@[expose] def braidObstructionB2 (u : Fin 6 → R) (t : Fin 4 → R) : R :=
  (u 2 - u 4) * t 0 + (u 1 - u 3) * t 1 + (u 3 - u 4) * t 2 + (u 1 - u 2) * t 3

/-- Lie bracket on `BraidObstructionLie R`. -/
instance instBracketBraidObstructionLie :
    Bracket (BraidObstructionLie R) (BraidObstructionLie R) where
  bracket x y := ((0 : Fin 6 → R), braidObstructionB1 x.1 y.1,
    braidObstructionB2 x.1 y.2.1 - braidObstructionB2 y.1 x.2.1)

/-- Degree-one component of a Lie bracket in `BraidObstructionLie R` vanishes. -/
@[simp] theorem BraidObstructionLie.lie_fst (x y : BraidObstructionLie R) :
    (⁅x, y⁆ : BraidObstructionLie R).1 = 0 := by rfl

/-- Degree-two component of a Lie bracket in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.lie_snd_fst (x y : BraidObstructionLie R) :
    (⁅x, y⁆ : BraidObstructionLie R).2.1 = braidObstructionB1 x.1 y.1 := by rfl

/-- Degree-three component of a Lie bracket in `BraidObstructionLie R`. -/
@[simp] theorem BraidObstructionLie.lie_snd_snd (x y : BraidObstructionLie R) :
    (⁅x, y⁆ : BraidObstructionLie R).2.2 =
      braidObstructionB2 x.1 y.2.1 - braidObstructionB2 y.1 x.2.1 := by rfl

/-- Lie ring structure on `BraidObstructionLie R`. -/
instance instLieRingBraidObstructionLie : LieRing (BraidObstructionLie R) where
  add_lie x y z := by
    ext i; · simp
    · fin_cases i <;> simp [braidObstructionB1] <;> ring
    · simp [braidObstructionB2]; ring
  lie_add x y z := by
    ext i; · simp
    · fin_cases i <;> simp [braidObstructionB1] <;> ring
    · simp [braidObstructionB2]; ring
  lie_self x := by
    ext i; · simp
    · fin_cases i <;> simp [braidObstructionB1] <;> ring
    · simp [braidObstructionB2]
  leibniz_lie x y z := by
    ext i; · simp
    · fin_cases i <;> simp [braidObstructionB1]
    · simp [braidObstructionB1, braidObstructionB2]; ring

/-- `R`-Lie algebra structure on `BraidObstructionLie R`. -/
instance instLieAlgebraBraidObstructionLie : LieAlgebra R (BraidObstructionLie R) where
  lie_smul t x y := by
    ext i; · simp
    · fin_cases i <;> simp [braidObstructionB1] <;> ring
    · simp [braidObstructionB2]; ring

end BraidObstructionLieInstances

section BraidObstructionGen

/-- Standard degree-one generator `eᵢ` of `BraidObstructionLie R` for `i : Fin 6`. -/
def braidObstructionBasis (R : Type*) [CommRing R] (i : Fin 6) : BraidObstructionLie R :=
  (Pi.single i 1, 0, 0)

/-- Definitional unfolding of `Projectivization.braidObstructionBasis`. -/
lemma braidObstructionBasis_def (R : Type*) [CommRing R] (i : Fin 6) :
    braidObstructionBasis R i = (Pi.single i 1, 0, 0) := by rfl

/-- Degree-one component of `braidObstructionBasis R i`. -/
@[simp] theorem braidObstructionBasis_fst {R : Type*} [CommRing R] (i : Fin 6) :
    (braidObstructionBasis R i).1 = Pi.single i 1 := by rfl

/-- Degree-two component of `braidObstructionBasis R i` vanishes. -/
@[simp] theorem braidObstructionBasis_snd_fst {R : Type*} [CommRing R] (i : Fin 6) :
    (braidObstructionBasis R i).2.1 = 0 := by rfl

/-- Degree-three component of `braidObstructionBasis R i` vanishes. -/
@[simp] theorem braidObstructionBasis_snd_snd {R : Type*} [CommRing R] (i : Fin 6) :
    (braidObstructionBasis R i).2.2 = 0 := by rfl

/-- Degree-one generator of `BraidObstructionLie R` associated to a hyperplane
`H : braidArrangementA3 K`. -/
noncomputable def braidObstructionGen (R : Type*) [CommRing R] {K : Type*} [Field K]
    (H : braidArrangementA3 K) : BraidObstructionLie R :=
  braidObstructionBasis R (mem_braidArrangementA3_iff.mp H.2).choose

/-- Definitional unfolding of `Projectivization.braidObstructionGen`. -/
lemma braidObstructionGen_def (R : Type*) [CommRing R] {K : Type*} [Field K]
    (H : braidArrangementA3 K) :
    braidObstructionGen R H =
      braidObstructionBasis R (mem_braidArrangementA3_iff.mp H.2).choose := by rfl

/-- On the `i`-th hyperplane `braidA3Point K i`, `braidObstructionGen R` evaluates to
`braidObstructionBasis R i`. -/
@[simp]
theorem braidObstructionGen_point (R : Type*) [CommRing R] {K : Type*} [Field K]
    (i : Fin 6) (hi : braidA3Point K i ∈ braidArrangementA3 K) :
    braidObstructionGen R ⟨braidA3Point K i, hi⟩ = braidObstructionBasis R i := by
  dsimp [braidObstructionGen]
  exact congr_arg _ ((braidA3Point K).injective (mem_braidArrangementA3_iff.mp hi).choose_spec)

private lemma sum_fst {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → BraidObstructionLie R) : (∑ a ∈ s, f a).1 = ∑ a ∈ s, (f a).1 := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BraidObstructionLie.add_fst, ih]

private lemma sum_snd_fst {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → BraidObstructionLie R) : (∑ a ∈ s, f a).2.1 = ∑ a ∈ s, (f a).2.1 := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BraidObstructionLie.add_snd_fst, ih]

private lemma braidObstructionBasis_lie_sum_eq_zero {R : Type*} [CommRing R]
    (r : Fin 7) {i : Fin 6} (hi : i ∈ braidA3FlatIndices r) :
    ⁅braidObstructionBasis R i,
      ∑ j ∈ braidA3FlatIndices r, braidObstructionBasis R j⁆ = 0 := by
  ext k
  · simp
  · rw [BraidObstructionLie.lie_snd_fst, sum_fst]
    fin_cases r <;>
      simp only [braidA3FlatIndices, Finset.mem_insert, Finset.mem_singleton] at hi <;>
      rcases hi with rfl | rfl | rfl <;> fin_cases k <;>
      simp [braidA3FlatIndices, braidObstructionB1]
  · rw [BraidObstructionLie.lie_snd_snd, sum_snd_fst]; simp [braidObstructionB2]

private lemma sum_attach_eq_of_eq_map {α β M : Type*} [AddCommMonoid M]
    {S : Finset β} {s : Finset α} {f : α ↪ β}
    (hS : S = s.map f) (g : {x // x ∈ S} → M) (h : α → M)
    (hgh : ∀ j (hj : f j ∈ S), g ⟨f j, hj⟩ = h j) :
    ∑ x ∈ S.attach, g x = ∑ j ∈ s, h j := by
  subst hS; rw [← Finset.sum_attach s h]
  refine Finset.sum_nbij (fun x ↦ ⟨(Finset.mem_map.mp x.2).choose,
    (Finset.mem_map.mp x.2).choose_spec.1⟩) (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro x₁ _ x₂ _ heq
    exact Subtype.ext ((Finset.mem_map.mp x₁.2).choose_spec.2.symm.trans
      ((congr_arg f (congr_arg Subtype.val heq)).trans (Finset.mem_map.mp x₂.2).choose_spec.2))
  · rintro ⟨j, hj⟩ _
    exact ⟨⟨f j, Finset.mem_map.mpr ⟨j, hj, rfl⟩⟩, Finset.mem_attach _ _, Subtype.ext
      (f.injective (Finset.mem_map.mp (Finset.mem_map.mpr ⟨j, hj, rfl⟩)).choose_spec.2)⟩
  · intro x _; dsimp
    set j := (Finset.mem_map.mp x.2).choose
    have hj : f j = x.1 := (Finset.mem_map.mp x.2).choose_spec.2
    have hx : (⟨f j, hj.symm ▸ x.2⟩ : {y // y ∈ s.map f}) = x := Subtype.ext hj
    rw [← hx, hgh]

/-- Every quadratic holonomy relation of `braidArrangementA3 K` vanishes in
`BraidObstructionLie R`: for any rank-two flat `X` and any `H` in the localization at `X`,
`⁅g_H, ∑_{H' ∈ A_X} g_{H'}⁆ = 0`. -/
theorem braidObstructionGen_lie_sum_eq_zero (R : Type*) [CommRing R] {K : Type*} [Field K]
    {X : Submodule K (Module.Dual K (Fin 3 → K))}
    (hX : X ∈ rankTwoFlats (braidArrangementA3 K))
    {H : ℙ K (Module.Dual K (Fin 3 → K))}
    (hH : H ∈ localizedArrangement (braidArrangementA3 K) X) :
    ⁅braidObstructionGen R ⟨H, localizedArrangement_subset _ _ hH⟩,
      ∑ H' ∈ (localizedArrangement (braidArrangementA3 K) X).attach,
        braidObstructionGen R ⟨H'.1, localizedArrangement_subset _ _ H'.2⟩⁆ = 0 := by
  obtain ⟨r, hr⟩ := exists_localizedArrangement_braidArrangementA3 hX
  rcases Finset.mem_map.mp (hr ▸ hH) with ⟨i, hi, rfl⟩
  rw [braidObstructionGen_point, sum_attach_eq_of_eq_map hr
    (fun H' ↦ braidObstructionGen R ⟨H'.1, localizedArrangement_subset _ _ H'.2⟩)
    (braidObstructionBasis R) (fun j _ ↦ braidObstructionGen_point R j _)]
  exact braidObstructionBasis_lie_sum_eq_zero r hi

/-- Over any nontrivial commutative ring `R`, the degree-three nested Lie bracket
`⁅e₂, ⁅e₀, e₁⁆⁆` in `BraidObstructionLie R` is nonzero. -/
theorem braidObstructionBasis_triple_lie_ne_zero (R : Type*) [CommRing R] [Nontrivial R] :
    ⁅braidObstructionBasis R 2, ⁅braidObstructionBasis R 0, braidObstructionBasis R 1⁆⁆ ≠ 0 := by
  intro h
  have h3 : (⁅braidObstructionBasis R 2,
      ⁅braidObstructionBasis R 0, braidObstructionBasis R 1⁆⁆ : BraidObstructionLie R).2.2 = 0 := by
    rw [h]; rfl
  simp [braidObstructionB1, braidObstructionB2] at h3

end BraidObstructionGen

end PaperLib.Projectivization
