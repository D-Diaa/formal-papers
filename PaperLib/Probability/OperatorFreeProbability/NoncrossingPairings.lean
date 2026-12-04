module

public import PaperLib.Probability.OperatorFreeProbability.Semicircular
public import TauCeti.Combinatorics.ChordDiagram

import Mathlib.Tactic.NoncommRing

/-!
# Noncrossing Perfect Matchings and Flanked Semicircular Moment Sums

Combinatorial bijection from exact-image non-singleton maps `Fin (2 * r) → Fin m` to
`TauCeti.PerfectMatching (Fin (2 * r))` (`sum_exact_support_eq_sum_perfectMatching`),
gap-insertion and adjacent-pair collapse preserving `Equiv.Perm.IsNoncrossingMatching`,
recursive flanked evaluation `evalFlankedPair`, and the noncrossing pair-partition identity
`sum_evalFlankedPair_eq_flankedSemicircular` equating `∑ σ, evalFlankedPair η r σ d` to
`opValSemicircularMoment` under standard Lean axioms.

## Main declarations

* `perfectMatchingLeftPts`, `card_perfectMatchingLeftPts`, `perfectMatchingPairProj`,
  `perfectMatchingPairProj_eq_iff`, `perfectMatchingPairProj_surjective`,
  `equivFinOfCardEq_symm_perfectMatchingPairProj`, `sum_exact_support_eq_sum_perfectMatching`.
* `insertPairGap`, `insertPairGap_def`, `insertPairGap_val`, `insertPairGap_ne`,
  `insertPairGap_strictMono`, `removePairGap`, `removePairGap_def`,
  `insertPairGap_removePairGap`.
* `adjacentPairs`, `mem_adjacentPairs_iff`,
  `adjacentPairs_nonempty_of_isNoncrossingMatching`, `collapsePair`, `collapsePair_apply`,
  `insertPairGap_collapsePair`, `collapsePair_val`, `isNoncrossingMatching_collapsePair_iff`.
* `collapseFlankAt`, `collapseFlankAt_def`, `collapseFlankAt_apply`,
  `collapseFlankAt_apply_lt`, `collapseFlankAt_apply_eq`, `collapseFlankAt_apply_gt`,
  `evalFlankedPair`, `evalFlankedPair_zero`, `evalFlankedPair_succ`,
  `evalFlankedPair_of_not_isNoncrossingMatching`, `evalFlankedPair_collapse_any`.
* `flankedSemicircular`, `flankedSemicircular_zero`, `flankedSemicircular_succ`,
  `flankedSemicircular_eq_opValSemicircularMoment`, `sum_evalFlankedPair_eq_flankedSemicircular`.
-/

public section

open Finset TauCeti

namespace ProbabilityTheory

/-! ### Support-partition bijection onto perfect matchings -/

section PerfectMatchingCombinatorics

private lemma two_le_card_fiber_pm {N : ℕ} {α : Type*} [DecidableEq α] {f : Fin N → α}
    (hf : ∀ i : Fin N, ∃ j : Fin N, j ≠ i ∧ f j = f i) {y : α}
    (hy : y ∈ Finset.univ.image f) :
    2 ≤ #(Finset.univ.filter fun i : Fin N ↦ f i = y) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; obtain ⟨j, hji, hfj⟩ := hf i
  exact Finset.one_lt_card_iff.mpr
    ⟨i, j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩, hji.symm⟩

private lemma card_fiber_eq_two_pm {r : ℕ} {α : Type*} [DecidableEq α] {f : Fin (2 * r) → α}
    (hf : ∀ i : Fin (2 * r), ∃ j : Fin (2 * r), j ≠ i ∧ f j = f i)
    (hcard : #(Finset.univ.image f) = r) (i : Fin (2 * r)) :
    #(Finset.univ.filter fun j : Fin (2 * r) ↦ f j = f i) = 2 := by
  have hsum : ∑ y ∈ Finset.univ.image f, #(Finset.univ.filter fun j : Fin (2 * r) ↦ f j = y) =
      ∑ _ ∈ Finset.univ.image f, 2 := by
    rw [← Finset.card_eq_sum_card_fiberwise fun j _ ↦
      Finset.mem_image_of_mem f (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
      Finset.sum_const, hcard, smul_eq_mul, mul_comm]
  exact ((Finset.sum_eq_sum_iff_of_le fun _ hy ↦ two_le_card_fiber_pm hf hy).mp hsum.symm (f i)
    (Finset.mem_image_of_mem f (Finset.mem_univ i))).symm

/-- Left endpoints `{i | i < σ.val i}` of a perfect matching `σ` on `Fin (2 * r)`. -/
def perfectMatchingLeftPts {r : ℕ} (σ : PerfectMatching (Fin (2 * r))) : Finset (Fin (2 * r)) :=
  Finset.univ.filter fun i ↦ i < σ.val i

/-- Definitional unfolding of `ProbabilityTheory.perfectMatchingLeftPts`. -/
theorem perfectMatchingLeftPts_def {r : ℕ} (σ : PerfectMatching (Fin (2 * r))) :
    perfectMatchingLeftPts σ = Finset.univ.filter fun i ↦ i < σ.val i := by rfl

/-- Membership characterization for `perfectMatchingLeftPts`. -/
@[simp] theorem mem_perfectMatchingLeftPts {r : ℕ} (σ : PerfectMatching (Fin (2 * r)))
    (i : Fin (2 * r)) :
    i ∈ perfectMatchingLeftPts σ ↔ i < σ.val i := by
  simp [perfectMatchingLeftPts_def]

/-- A perfect matching on `Fin (2 * r)` has exactly `r` left endpoints. -/
theorem card_perfectMatchingLeftPts {r : ℕ} (σ : PerfectMatching (Fin (2 * r))) :
    #(perfectMatchingLeftPts σ) = r := by
  let rightPts : Finset (Fin (2 * r)) := Finset.univ.filter fun i ↦ σ.val i < i
  have hdisj : Disjoint (perfectMatchingLeftPts σ) rightPts :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
  have hunion : perfectMatchingLeftPts σ ∪ rightPts = Finset.univ := by
    ext i; simp only [perfectMatchingLeftPts_def, rightPts, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne (σ.apply_ne i).symm
  have hbij : #(perfectMatchingLeftPts σ) = #rightPts :=
    Finset.card_bij (fun i _ ↦ σ.val i)
      (fun i hi ↦ by
        simp only [perfectMatchingLeftPts_def, rightPts, Finset.mem_filter, Finset.mem_univ,
          true_and] at hi ⊢
        rwa [σ.apply_apply])
      (fun _ _ _ _ h ↦ σ.val.injective h)
      (fun j hj ↦ ⟨σ.val j, by
        simp only [perfectMatchingLeftPts_def, rightPts, Finset.mem_filter, Finset.mem_univ,
          true_and] at hj ⊢
        rwa [σ.apply_apply], σ.apply_apply j⟩)
  have htot : #(perfectMatchingLeftPts σ) + #rightPts = 2 * r := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  omega

/-- Canonical pair-block index `Fin (2 * r) → Fin r` induced by ordering the left endpoints of
`σ : PerfectMatching (Fin (2 * r))`. -/
noncomputable def perfectMatchingPairProj {r : ℕ} (σ : PerfectMatching (Fin (2 * r)))
    (i : Fin (2 * r)) : Fin r :=
  have hmem : min i (σ.val i) ∈ perfectMatchingLeftPts σ := by
    rw [mem_perfectMatchingLeftPts]
    rcases lt_or_gt_of_ne (σ.apply_ne i).symm with h | h
    · rwa [min_eq_left h.le]
    · rw [min_eq_right h.le, σ.apply_apply]; exact h
  (perfectMatchingLeftPts σ).equivFinOfCardEq (card_perfectMatchingLeftPts σ)
    ⟨min i (σ.val i), hmem⟩

/-- Two indices map to the same pair block under `perfectMatchingPairProj σ` iff they are equal
or matched by `σ`. -/
theorem perfectMatchingPairProj_eq_iff {r : ℕ} (σ : PerfectMatching (Fin (2 * r)))
    (i j : Fin (2 * r)) :
    perfectMatchingPairProj σ i = perfectMatchingPairProj σ j ↔ j = i ∨ j = σ.val i := by
  simp only [perfectMatchingPairProj, Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
  constructor
  · intro h
    rcases min_choice i (σ.val i) with hi | hi <;> rcases min_choice j (σ.val j) with hj | hj
    · left; omega
    · right; have h1 : σ.val j = i := by rw [← hi, ← hj, h]
      rw [← h1, σ.apply_apply]
    · right; rw [← hj, ← h, hi]
    · left; exact σ.val.injective (by rw [← hi, ← hj, h])
  · rintro (rfl | rfl)
    · rfl
    · rw [σ.apply_apply, min_comm]

/-- Surjectivity of `perfectMatchingPairProj σ : Fin (2 * r) → Fin r`. -/
theorem perfectMatchingPairProj_surjective {r : ℕ} (σ : PerfectMatching (Fin (2 * r))) :
    Function.Surjective (perfectMatchingPairProj σ) := fun l ↦ by
  let x := ((perfectMatchingLeftPts σ).equivFinOfCardEq (card_perfectMatchingLeftPts σ)).symm l
  have hx : x.1 < σ.val x.1 := (mem_perfectMatchingLeftPts σ x.1).mp x.2
  refine ⟨x.1, ?_⟩
  simp only [perfectMatchingPairProj, min_eq_left hx.le, Subtype.coe_eta]
  exact ((perfectMatchingLeftPts σ).equivFinOfCardEq
    (card_perfectMatchingLeftPts σ)).apply_symm_apply l

/-- The left endpoint corresponding to `perfectMatchingPairProj σ i` is `min i (σ.val i)`. -/
@[simp] theorem equivFinOfCardEq_symm_perfectMatchingPairProj {r : ℕ}
    (σ : PerfectMatching (Fin (2 * r))) (i : Fin (2 * r)) :
    (((perfectMatchingLeftPts σ).equivFinOfCardEq (card_perfectMatchingLeftPts σ)).symm
      (perfectMatchingPairProj σ i)).1 = min i (σ.val i) := by
  dsimp only [perfectMatchingPairProj]; rw [Equiv.symm_apply_apply]

/-- Factorization of a sum over functions `f : Fin (2 * r) → Fin m` with no singleton fibers and
exact image size `r` into a double sum over `σ : PerfectMatching (Fin (2 * r))` and embeddings
`g : Fin r ↪ Fin m`. -/
theorem sum_exact_support_eq_sum_perfectMatching {M : Type*} [AddCommMonoid M]
    (r m : ℕ) [DecidablePred (fun f : Fin (2 * r) → Fin m ↦
      (∀ i, ∃ j, j ≠ i ∧ f j = f i) ∧ #(Finset.univ.image f) = r)]
    (F : (Fin (2 * r) → Fin m) → M) :
    ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * r) → Fin m ↦
        (∀ i, ∃ j, j ≠ i ∧ f j = f i) ∧ #(Finset.univ.image f) = r), F f =
      ∑ σ : PerfectMatching (Fin (2 * r)), ∑ g : Fin r ↪ Fin m,
        F (g ∘ perfectMatchingPairProj σ) := by
  classical
  rw [← Fintype.sum_prod_type']; symm
  refine Finset.sum_bij
    (fun (p : PerfectMatching (Fin (2 * r)) × (Fin r ↪ Fin m)) _ ↦
      p.2 ∘ perfectMatchingPairProj p.1)
    (fun ⟨σ, g⟩ _ ↦ ?_) (fun ⟨σ₁, g₁⟩ _ ⟨σ₂, g₂⟩ _ heq ↦ ?_) (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i ↦ ⟨σ.val i, σ.apply_ne i, ?_⟩, ?_⟩
    · simp only [Function.comp_apply]
      rw [(perfectMatchingPairProj_eq_iff σ i (σ.val i)).mpr (.inr rfl)]
    · have himg : Finset.univ.image (g ∘ perfectMatchingPairProj σ) = Finset.univ.image g := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨perfectMatchingPairProj σ i, hi⟩,
          fun ⟨l, hl⟩ ↦ by
            obtain ⟨i, rfl⟩ := perfectMatchingPairProj_surjective σ l; exact ⟨i, hl⟩⟩
      rw [himg, Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  · have hiff (i j : Fin (2 * r)) : j = i ∨ j = σ₁.val i ↔ j = i ∨ j = σ₂.val i := by
      rw [← perfectMatchingPairProj_eq_iff σ₁, ← perfectMatchingPairProj_eq_iff σ₂,
        ← g₁.injective.eq_iff, ← g₂.injective.eq_iff]
      exact iff_of_eq (congr_arg₂ (· = ·) (congrFun heq i) (congrFun heq j))
    have hσ : σ₁ = σ₂ := Subtype.ext <| Equiv.ext fun i ↦ by
      rcases (hiff i (σ₁.val i)).mp (.inr rfl) with h | h
      · exact absurd h (σ₁.apply_ne i)
      · exact h
    subst hσ
    refine Prod.ext rfl (Function.Embedding.ext fun l ↦ ?_)
    obtain ⟨i, rfl⟩ := perfectMatchingPairProj_surjective σ₁ l; exact congrFun heq i
  · rw [Finset.mem_filter] at hf; obtain ⟨-, hns, hcard⟩ := hf
    have hpart (i : Fin (2 * r)) :
        (Finset.univ.filter fun j : Fin (2 * r) ↦ j ≠ i ∧ f j = f i).Nonempty := by
      obtain ⟨j, hj, hfj⟩ := hns i; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, hfj⟩⟩
    have huniq (i j : Fin (2 * r)) (hji : j ≠ i) (hfj : f j = f i) :
        j = (Finset.univ.filter fun k ↦ k ≠ i ∧ f k = f i).min' (hpart i) := by
      have herase : (Finset.univ.filter fun k ↦ k ≠ i ∧ f k = f i) =
          (Finset.univ.filter fun k ↦ f k = f i).erase i := by ext k; simp [and_comm]
      have hmem_i : i ∈ Finset.univ.filter fun k ↦ f k = f i :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hc1 : #(Finset.univ.filter fun k ↦ k ≠ i ∧ f k = f i) = 1 := by
        rw [herase, Finset.card_erase_of_mem hmem_i, card_fiber_eq_two_pm hns hcard i]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc1
      have h1 : j ∈ ({u} : Finset _) := hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji, hfj⟩
      have h2 : (Finset.univ.filter fun k ↦ k ≠ i ∧ f k = f i).min' (hpart i) ∈ ({u} : Finset _) :=
        hu ▸ Finset.min'_mem _ (hpart i)
      rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2]
    let σfun : Fin (2 * r) → Fin (2 * r) := fun i ↦
      (Finset.univ.filter fun k ↦ k ≠ i ∧ f k = f i).min' (hpart i)
    have hsp (i : Fin (2 * r)) : σfun i ≠ i ∧ f (σfun i) = f i :=
      (Finset.mem_filter.mp (Finset.min'_mem _ (hpart i))).2
    let σ : PerfectMatching (Fin (2 * r)) := PerfectMatching.ofInvolutive (f := σfun)
      (fun i ↦ (huniq (σfun i) i (hsp i).1.symm (hsp i).2.symm).symm) (fun i ↦ (hsp i).1)
    have hσ_val (i : Fin (2 * r)) : σ.val i = σfun i :=
      PerfectMatching.ofInvolutive_apply _ _ i
    let e := (perfectMatchingLeftPts σ).equivFinOfCardEq (card_perfectMatchingLeftPts σ)
    let g : Fin r ↪ Fin m := ⟨fun l ↦ f (e.symm l).1, fun l₁ l₂ hfl ↦ by
      by_contra hne
      have hvn : (e.symm l₁).1 ≠ (e.symm l₂).1 := fun hv ↦ hne (e.symm.injective (Subtype.ext hv))
      have heq : (e.symm l₁).1 = σfun (e.symm l₂).1 := huniq _ _ hvn hfl
      have hl₁ : (e.symm l₁).1 < σ.val (e.symm l₁).1 :=
        (mem_perfectMatchingLeftPts σ _).mp (e.symm l₁).2
      have hl₂ : (e.symm l₂).1 < σ.val (e.symm l₂).1 :=
        (mem_perfectMatchingLeftPts σ _).mp (e.symm l₂).2
      rw [hσ_val] at hl₁ hl₂
      have hinv2 : σfun (e.symm l₁).1 = (e.symm l₂).1 := by
        rw [heq]; exact (huniq (σfun _) _ (hsp _).1.symm (hsp _).2.symm).symm
      omega⟩
    refine ⟨(σ, g), Finset.mem_univ _, funext fun i ↦ ?_⟩
    have hmin_eq : f (e.symm (perfectMatchingPairProj σ i)).1 = f (min i (σ.val i)) := by
      dsimp only [perfectMatchingPairProj, e]; rw [Equiv.symm_apply_apply]
    change f (e.symm (perfectMatchingPairProj σ i)).1 = f i
    rw [hmin_eq]
    rcases min_choice i (σ.val i) with hmin | hmin
    · rw [hmin]
    · rw [hmin, hσ_val]; exact (hsp i).2

end PerfectMatchingCombinatorics

/-! ### Gap insertion, adjacent pair collapse, and noncrossing preservation -/

section GapAndCollapse

/-- Order-preserving embedding `Fin (2 * r) → Fin (2 * r + 2)` skipping indices `p` and `p + 1`. -/
def insertPairGap {r : ℕ} (p : ℕ) (i : Fin (2 * r)) : Fin (2 * r + 2) :=
  if i.1 < p then ⟨i.1, by omega⟩ else ⟨i.1 + 2, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.insertPairGap`. -/
theorem insertPairGap_def {r : ℕ} (p : ℕ) (i : Fin (2 * r)) :
    insertPairGap p i = if i.1 < p then ⟨i.1, by omega⟩ else ⟨i.1 + 2, by omega⟩ := by rfl

/-- Underlying natural number of `insertPairGap p i`. -/
theorem insertPairGap_val {r : ℕ} (p : ℕ) (i : Fin (2 * r)) :
    (insertPairGap p i).1 = if i.1 < p then i.1 else i.1 + 2 := by
  rw [insertPairGap_def]; split_ifs <;> rfl

/-- `insertPairGap p i` never takes values `p` or `p + 1`. -/
theorem insertPairGap_ne {r : ℕ} (p : ℕ) (i : Fin (2 * r)) :
    (insertPairGap p i).1 ≠ p ∧ (insertPairGap p i).1 ≠ p + 1 := by
  rw [insertPairGap_val]; split_ifs <;> omega

/-- Strict monotonicity of `insertPairGap p`. -/
theorem insertPairGap_strictMono {r : ℕ} (p : ℕ) :
    StrictMono (insertPairGap (r := r) p) := by
  intro i j hij; change (insertPairGap p i).1 < (insertPairGap p j).1
  rw [insertPairGap_val, insertPairGap_val]; split_ifs <;> omega

/-- Left inverse to `insertPairGap p` on `Fin (2 * r + 2) \ {p, p + 1}`. -/
def removePairGap {r : ℕ} (p : ℕ) (hp : p < 2 * r + 1) (j : Fin (2 * r + 2))
    (hj1 : j.1 ≠ p) (hj2 : j.1 ≠ p + 1) : Fin (2 * r) :=
  if hj : j.1 < p then ⟨j.1, by omega⟩ else ⟨j.1 - 2, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.removePairGap`. -/
theorem removePairGap_def {r : ℕ} (p : ℕ) (hp : p < 2 * r + 1) (j : Fin (2 * r + 2))
    (hj1 : j.1 ≠ p) (hj2 : j.1 ≠ p + 1) :
    removePairGap p hp j hj1 hj2 = if hj : j.1 < p then ⟨j.1, by omega⟩ else ⟨j.1 - 2, by omega⟩ :=
  by rfl

/-- Underlying natural number of `removePairGap`. -/
theorem removePairGap_val {r : ℕ} (p : ℕ) (hp : p < 2 * r + 1) (j : Fin (2 * r + 2))
    (hj1 : j.1 ≠ p) (hj2 : j.1 ≠ p + 1) :
    (removePairGap p hp j hj1 hj2).1 = if j.1 < p then j.1 else j.1 - 2 := by
  rw [removePairGap_def]; split_ifs <;> rfl

/-- `insertPairGap` cancels `removePairGap`. -/
@[simp] theorem insertPairGap_removePairGap {r : ℕ} {p : ℕ} (hp : p < 2 * r + 1)
    {j : Fin (2 * r + 2)} (hj1 : j.1 ≠ p) (hj2 : j.1 ≠ p + 1) :
    insertPairGap p (removePairGap p hp j hj1 hj2) = j := by
  ext; rw [insertPairGap_val, removePairGap_val]; split_ifs <;> omega

/-- Indices `p : Fin (2 * r + 1)` such that `σ` pairs `p` with `p + 1`. -/
def adjacentPairs {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2))) : Finset (Fin (2 * r + 1)) :=
  Finset.univ.filter fun p ↦ σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.adjacentPairs`. -/
theorem adjacentPairs_def {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2))) :
    adjacentPairs σ = Finset.univ.filter fun p ↦ σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩ := by
  rfl

/-- Membership characterization for `adjacentPairs`. -/
@[simp] theorem mem_adjacentPairs_iff {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2)))
    (p : Fin (2 * r + 1)) :
    p ∈ adjacentPairs σ ↔ σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩ := by
  simp [adjacentPairs_def]

private lemma pair_image_ne_adj {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2)))
    (p : Fin (2 * r + 1)) (hp : p ∈ adjacentPairs σ) (i : Fin (2 * r)) :
    (σ.val (insertPairGap p.1 i)).1 ≠ p.1 ∧ (σ.val (insertPairGap p.1 i)).1 ≠ p.1 + 1 := by
  have hp_eq : σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩ := (mem_adjacentPairs_iff σ p).mp hp
  have hp_eq' : σ.val ⟨p.1 + 1, by omega⟩ = ⟨p.1, by omega⟩ := σ.apply_eq_of_apply_eq hp_eq
  obtain ⟨h1, h2⟩ := insertPairGap_ne p.1 i
  refine ⟨fun h ↦ h2 ?_, fun h ↦ h1 ?_⟩
  · have heq : σ.val (insertPairGap p.1 i) = ⟨p.1, by omega⟩ := Fin.ext h
    have := σ.apply_eq_of_apply_eq heq; rw [hp_eq] at this; exact congrArg Fin.val this.symm
  · have heq : σ.val (insertPairGap p.1 i) = ⟨p.1 + 1, by omega⟩ := Fin.ext h
    have := σ.apply_eq_of_apply_eq heq; rw [hp_eq'] at this; exact congrArg Fin.val this.symm

/-- Collapse the adjacent pair `{p, p + 1}` of `σ : PerfectMatching (Fin (2 * r + 2))` to obtain
a perfect matching on `Fin (2 * r)`. -/
def collapsePair {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2))) (p : Fin (2 * r + 1))
    (hp : p ∈ adjacentPairs σ) : PerfectMatching (Fin (2 * r)) :=
  PerfectMatching.ofInvolutive
    (f := fun i ↦ removePairGap p.1 p.2 (σ.val (insertPairGap p.1 i))
      (pair_image_ne_adj σ p hp i).1 (pair_image_ne_adj σ p hp i).2)
    (fun i ↦ (insertPairGap_strictMono p.1).injective <| by
      dsimp only
      rw [insertPairGap_removePairGap p.2, insertPairGap_removePairGap p.2, σ.apply_apply])
    (fun i h ↦ by
      have := congrArg (insertPairGap p.1) h
      rw [insertPairGap_removePairGap p.2 (pair_image_ne_adj σ p hp i).1
        (pair_image_ne_adj σ p hp i).2] at this
      exact σ.apply_ne _ this)

/-- Pointwise evaluation of `(collapsePair σ p hp).val i`. -/
theorem collapsePair_apply {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2))) (p : Fin (2 * r + 1))
    (hp : p ∈ adjacentPairs σ) (i : Fin (2 * r))
    (h1 : (σ.val (insertPairGap p.1 i)).1 ≠ p.1)
    (h2 : (σ.val (insertPairGap p.1 i)).1 ≠ p.1 + 1) :
    (collapsePair σ p hp).val i =
      removePairGap p.1 p.2 (σ.val (insertPairGap p.1 i)) h1 h2 :=
  PerfectMatching.ofInvolutive_apply _ _ i

/-- Inserting a gap after collapsing an adjacent pair recovers `σ` on the remaining indices. -/
@[simp] theorem insertPairGap_collapsePair {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2)))
    (p : Fin (2 * r + 1)) (hp : p ∈ adjacentPairs σ) (i : Fin (2 * r)) :
    insertPairGap p.1 ((collapsePair σ p hp).val i) = σ.val (insertPairGap p.1 i) := by
  rw [collapsePair_apply σ p hp i (pair_image_ne_adj σ p hp i).1 (pair_image_ne_adj σ p hp i).2,
    insertPairGap_removePairGap]

/-- Underlying natural number of `(collapsePair σ p hp).val i`. -/
theorem collapsePair_val {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2))) (p : Fin (2 * r + 1))
    (hp : p ∈ adjacentPairs σ) (i : Fin (2 * r)) :
    ((collapsePair σ p hp).val i).1 =
      if (σ.val (insertPairGap p.1 i)).1 < p.1 then (σ.val (insertPairGap p.1 i)).1
      else (σ.val (insertPairGap p.1 i)).1 - 2 := by
  rw [collapsePair_apply σ p hp i (pair_image_ne_adj σ p hp i).1 (pair_image_ne_adj σ p hp i).2,
    removePairGap_val]

/-- Every noncrossing perfect matching on `Fin (2 * (r + 1))` possesses at least one adjacent
pair. -/
theorem adjacentPairs_nonempty_of_isNoncrossingMatching {r : ℕ}
    {σ : PerfectMatching (Fin (2 * (r + 1)))} (hnc : σ.val.IsNoncrossingMatching) :
    (adjacentPairs σ).Nonempty := by
  have hne1 : σ.val ≠ 1 := fun h ↦ σ.apply_ne 0 (by simp [h])
  obtain ⟨a, ha, hmid⟩ := hnc.exists_forall_apply_eq_self σ.prop.involutive hne1
  have hno : ∀ x : Fin (2 * (r + 1)), a < x → x < σ.val a → False :=
    fun x hax hxa ↦ σ.apply_ne x (hmid x hax hxa)
  have hadj : (σ.val a).1 = a.1 + 1 := by
    by_contra hne
    have hlt : a.1 + 1 < (σ.val a).1 := by
      have : a.1 < (σ.val a).1 := ha; omega
    exact hno ⟨a.1 + 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      (Fin.lt_def.mpr (by dsimp; omega))
  refine ⟨⟨a.1, by omega⟩, (mem_adjacentPairs_iff σ _).mpr (Fin.ext ?_)⟩
  change (σ.val ⟨a.1, _⟩).1 = a.1 + 1; exact hadj

/-- Collapsing an adjacent pair preserves and reflects `Equiv.Perm.IsNoncrossingMatching`. -/
theorem isNoncrossingMatching_collapsePair_iff {r : ℕ} (σ : PerfectMatching (Fin (2 * r + 2)))
    (p : Fin (2 * r + 1)) (hp : p ∈ adjacentPairs σ) :
    (collapsePair σ p hp).val.IsNoncrossingMatching ↔ σ.val.IsNoncrossingMatching := by
  have hp_eq : σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩ := (mem_adjacentPairs_iff σ p).mp hp
  have hp_eq' : σ.val ⟨p.1 + 1, by omega⟩ = ⟨p.1, by omega⟩ := σ.apply_eq_of_apply_eq hp_eq
  constructor
  · intro hnc
    rw [Equiv.Perm.isNoncrossingMatching_iff] at hnc ⊢
    intro a b hab hba hlt
    have hne (x : Fin (2 * r + 2)) (hdist : x.1 + 1 < (σ.val x).1 ∨ (σ.val x).1 + 1 < x.1) :
        x.1 ≠ p.1 ∧ x.1 ≠ p.1 + 1 := by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have h1 : σ.val x = ⟨p.1 + 1, by omega⟩ := (congrArg σ.val (Fin.ext hx)).trans hp_eq
        have hv := congrArg Fin.val h1; dsimp at hv; omega
      · have h1 : σ.val x = ⟨p.1, by omega⟩ := (congrArg σ.val (Fin.ext hx)).trans hp_eq'
        have hv := congrArg Fin.val h1; dsimp at hv; omega
    have ha_gt : a.1 + 1 < (σ.val a).1 := by
      have h1 : a.1 < b.1 := hab; have h2 : b.1 < (σ.val a).1 := hba; omega
    have hb_gt : b.1 + 1 < (σ.val b).1 := by
      have h1 : b.1 < (σ.val a).1 := hba; have h2 : (σ.val a).1 < (σ.val b).1 := hlt; omega
    obtain ⟨ha1, ha2⟩ := hne a (.inl ha_gt)
    obtain ⟨hb1, hb2⟩ := hne b (.inl hb_gt)
    have hσa_ne := hne (σ.val a) (.inr (by rw [σ.apply_apply]; exact ha_gt))
    have hσb_ne := hne (σ.val b) (.inr (by rw [σ.apply_apply]; exact hb_gt))
    have hmono {u v : Fin (2 * r)} (huv : insertPairGap p.1 u < insertPairGap p.1 v) : u < v :=
      (insertPairGap_strictMono p.1).lt_iff_lt.mp huv
    let a' := removePairGap p.1 p.2 a ha1 ha2
    let b' := removePairGap p.1 p.2 b hb1 hb2
    have hca : (collapsePair σ p hp).val a' =
        removePairGap p.1 p.2 (σ.val a) hσa_ne.1 hσa_ne.2 := by
      apply (insertPairGap_strictMono p.1).injective
      rw [insertPairGap_collapsePair, insertPairGap_removePairGap,
        insertPairGap_removePairGap]
    have hcb : (collapsePair σ p hp).val b' =
        removePairGap p.1 p.2 (σ.val b) hσb_ne.1 hσb_ne.2 := by
      apply (insertPairGap_strictMono p.1).injective
      rw [insertPairGap_collapsePair, insertPairGap_removePairGap,
        insertPairGap_removePairGap]
    have h1 : a' < b' := hmono (by
      dsimp only [a', b']; rw [insertPairGap_removePairGap, insertPairGap_removePairGap]; exact hab)
    have h2 : b' < (collapsePair σ p hp).val a' := hmono (by
      dsimp only [b']; rw [hca, insertPairGap_removePairGap, insertPairGap_removePairGap]
      exact hba)
    have h3 : (collapsePair σ p hp).val a' < (collapsePair σ p hp).val b' := hmono (by
      rw [hca, hcb, insertPairGap_removePairGap, insertPairGap_removePairGap]; exact hlt)
    exact hnc h1 h2 h3
  · intro hnc
    exact hnc.of_semiconj (insertPairGap_strictMono p.1) (insertPairGap_collapsePair σ p hp)

end GapAndCollapse

/-! ### Recursive flanked pair evaluation and noncrossing moment identity -/

section FlankedPairEvaluation

/-- Collapse the coefficient tuple `d : Fin (2 * r + 3) → B` across an adjacent pair at `p`
with inner contracted value `x : B`, replacing `(d p, d (p + 1), d (p + 2))` by
`d p * x * d (p + 2)`. -/
def collapseFlankAt {B : Type*} [Mul B] {r : ℕ} (d : Fin (2 * r + 3) → B)
    (p : Fin (2 * r + 1)) (x : B) (i : Fin (2 * r + 1)) : B :=
  if i.1 < p.1 then d ⟨i.1, by omega⟩
  else if i.1 = p.1 then d ⟨p.1, by omega⟩ * x * d ⟨p.1 + 2, by omega⟩
  else d ⟨i.1 + 2, by omega⟩

/-- Definitional unfolding of `ProbabilityTheory.collapseFlankAt`. -/
theorem collapseFlankAt_def {B : Type*} [Mul B] {r : ℕ} (d : Fin (2 * r + 3) → B)
    (p : Fin (2 * r + 1)) (x : B) :
    collapseFlankAt d p x = fun i : Fin (2 * r + 1) ↦
      if i.1 < p.1 then d ⟨i.1, by omega⟩
      else if i.1 = p.1 then d ⟨p.1, by omega⟩ * x * d ⟨p.1 + 2, by omega⟩
      else d ⟨i.1 + 2, by omega⟩ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.collapseFlankAt`. -/
theorem collapseFlankAt_apply {B : Type*} [Mul B] {r : ℕ} (d : Fin (2 * r + 3) → B)
    (p : Fin (2 * r + 1)) (x : B) (i : Fin (2 * r + 1)) :
    collapseFlankAt d p x i =
      if i.1 < p.1 then d ⟨i.1, by omega⟩
      else if i.1 = p.1 then d ⟨p.1, by omega⟩ * x * d ⟨p.1 + 2, by omega⟩
      else d ⟨i.1 + 2, by omega⟩ := by rfl

/-- Value of `collapseFlankAt d p x i` when `i < p`. -/
@[simp] theorem collapseFlankAt_apply_lt {B : Type*} [Mul B] {r : ℕ} (d : Fin (2 * r + 3) → B)
    (p : Fin (2 * r + 1)) (x : B) {i : Fin (2 * r + 1)} (hi : i.1 < p.1) :
    collapseFlankAt d p x i = d ⟨i.1, by omega⟩ := by
  simp [collapseFlankAt_apply, hi]

/-- Value of `collapseFlankAt d p x p`. -/
@[simp] theorem collapseFlankAt_apply_eq {B : Type*} [Mul B] {r : ℕ} (d : Fin (2 * r + 3) → B)
    (p : Fin (2 * r + 1)) (x : B) :
    collapseFlankAt d p x p = d ⟨p.1, by omega⟩ * x * d ⟨p.1 + 2, by omega⟩ := by
  simp [collapseFlankAt_apply]

/-- Value of `collapseFlankAt d p x i` when `p < i`. -/
@[simp] theorem collapseFlankAt_apply_gt {B : Type*} [Mul B] {r : ℕ} (d : Fin (2 * r + 3) → B)
    (p : Fin (2 * r + 1)) (x : B) {i : Fin (2 * r + 1)} (hi : p.1 < i.1) :
    collapseFlankAt d p x i = d ⟨i.1 + 2, by omega⟩ := by
  rw [collapseFlankAt_apply, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Flanked evaluation `evalFlankedPair η r σ d` of a perfect matching `σ` on `Fin (2 * r)`
relative to `η : B →ₗ[ℂ] B` and coefficient tuple `d : Fin (2 * r + 1) → B`, defined recursively by
collapsing the least adjacent pair when one exists and returning `0` on crossing matchings. -/
def evalFlankedPair {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B) :
    ∀ (r : ℕ), PerfectMatching (Fin (2 * r)) → (Fin (2 * r + 1) → B) → B
  | 0, _, d => d 0
  | r + 1, σ, d =>
    if h : (adjacentPairs σ).Nonempty then
      let p := (adjacentPairs σ).min' h
      evalFlankedPair η r (collapsePair σ p (Finset.min'_mem _ h))
        (collapseFlankAt d p (η (d ⟨p.1 + 1, by omega⟩)))
    else 0

/-- Base-case evaluation of `evalFlankedPair` at `r = 0`. -/
@[simp] theorem evalFlankedPair_zero {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B)
    (σ : PerfectMatching (Fin (2 * 0))) (d : Fin (2 * 0 + 1) → B) :
    evalFlankedPair η 0 σ d = d 0 := by rfl

/-- Recursive step of `evalFlankedPair` at `r + 1`. -/
theorem evalFlankedPair_succ {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B)
    (r : ℕ) (σ : PerfectMatching (Fin (2 * (r + 1)))) (d : Fin (2 * (r + 1) + 1) → B) :
    evalFlankedPair η (r + 1) σ d =
      if h : (adjacentPairs σ).Nonempty then
        let p := (adjacentPairs σ).min' h
        evalFlankedPair η r (collapsePair σ p (Finset.min'_mem _ h))
          (collapseFlankAt d p (η (d ⟨p.1 + 1, by omega⟩)))
      else 0 := by rfl

/-- `evalFlankedPair` vanishes when `σ` has no adjacent pairs. -/
theorem evalFlankedPair_of_not_nonempty {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B)
    {r : ℕ} {σ : PerfectMatching (Fin (2 * (r + 1)))} (h : ¬(adjacentPairs σ).Nonempty)
    (d : Fin (2 * (r + 1) + 1) → B) :
    evalFlankedPair η (r + 1) σ d = 0 := by
  rw [evalFlankedPair_succ, dite_eq_right h]

/-- `evalFlankedPair` vanishes on every crossing perfect matching. -/
theorem evalFlankedPair_of_not_isNoncrossingMatching {B : Type*} [Semiring B] [Algebra ℂ B]
    (η : B →ₗ[ℂ] B) :
    ∀ (r : ℕ) (σ : PerfectMatching (Fin (2 * r))) (d : Fin (2 * r + 1) → B),
      ¬σ.val.IsNoncrossingMatching → evalFlankedPair η r σ d = 0
  | 0, _, _, hnc => by
    rw [Equiv.Perm.isNoncrossingMatching_iff] at hnc
    exact absurd (fun a _ hab _ ↦ absurd hab (Fin.elim0 a)) hnc
  | r + 1, σ, d, hnc => by
    rw [evalFlankedPair_succ]; split_ifs with hadj
    · exact evalFlankedPair_of_not_isNoncrossingMatching η r _ _
        (mt (isNoncrossingMatching_collapsePair_iff σ _ _).mp hnc)
    · rfl

private lemma evalFlankedPair_mul_left {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B) :
    ∀ (r : ℕ) (σ : PerfectMatching (Fin (2 * r))) (u : B) (d : Fin (2 * r + 1) → B),
      evalFlankedPair η r σ (fun i ↦ if i.1 = 0 then u * d 0 else d i) =
        u * evalFlankedPair η r σ d
  | 0, _, _, _ => rfl
  | r + 1, σ, u, d => by
    by_cases hadj : (adjacentPairs σ).Nonempty
    · let p := (adjacentPairs σ).min' hadj
      let d' : Fin (2 * (r + 1) + 1) → B := fun i ↦ if i.1 = 0 then u * d 0 else d i
      have hd'_p1 : d' ⟨p.1 + 1, by omega⟩ = d ⟨p.1 + 1, by omega⟩ := by simp [d']
      have hconn : collapseFlankAt d' p (η (d' ⟨p.1 + 1, by omega⟩)) =
          fun i ↦ if i.1 = 0 then
            u * collapseFlankAt d p (η (d ⟨p.1 + 1, by omega⟩)) 0
          else collapseFlankAt d p (η (d ⟨p.1 + 1, by omega⟩)) i := by
        ext i; rw [hd'_p1]
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = 0 := Fin.ext hi0
          rw [hi_eq]; simp only [Fin.val_zero, ↓reduceIte]
          by_cases hp0 : p.1 = 0
          · have h0p : (0 : Fin (2 * r + 1)) = p := Fin.ext hp0.symm
            rw [h0p, collapseFlankAt_apply_eq, collapseFlankAt_apply_eq]
            have hp_fin : (⟨p.1, by omega⟩ : Fin (2 * (r + 1) + 1)) = 0 := Fin.ext hp0
            have hp2_ne : (⟨p.1 + 2, by omega⟩ : Fin (2 * (r + 1) + 1)).1 ≠ 0 := by dsimp; omega
            rw [hp_fin]
            simp only [d', Fin.val_zero, ↓reduceIte, hp2_ne]
            noncomm_ring
          · rw [collapseFlankAt_apply_lt _ _ _ (by simp; omega),
              collapseFlankAt_apply_lt _ _ _ (by simp; omega)]
            simp [d']
        · rw [ite_eq_right hi0]
          rcases lt_trichotomy i.1 p.1 with hlt | heq | hgt
          · rw [collapseFlankAt_apply_lt _ _ _ hlt, collapseFlankAt_apply_lt _ _ _ hlt]
            simp [d', hi0]
          · have hip : i = p := Fin.ext heq
            rw [hip, collapseFlankAt_apply_eq, collapseFlankAt_apply_eq]
            have hp0 : p.1 ≠ 0 := by omega
            simp [d', hp0]
          · rw [collapseFlankAt_apply_gt _ _ _ hgt, collapseFlankAt_apply_gt _ _ _ hgt]
            simp [d']
      rw [evalFlankedPair_succ, dite_eq_left hadj, evalFlankedPair_succ, dite_eq_left hadj]
      dsimp only
      change evalFlankedPair η r (collapsePair σ p _) (collapseFlankAt d' p _) =
        u * evalFlankedPair η r (collapsePair σ p _) _
      rw [hconn]; exact evalFlankedPair_mul_left η r _ u _
    · rw [evalFlankedPair_of_not_nonempty _ hadj, evalFlankedPair_of_not_nonempty _ hadj, mul_zero]

private lemma adj_disjoint_of_ne {r : ℕ} {σ : PerfectMatching (Fin (2 * (r + 2)))}
    {p q : Fin (2 * r + 3)} (hp : p ∈ adjacentPairs σ) (hq : q ∈ adjacentPairs σ)
    (hpq : p ≠ q) :
    p.1 + 1 < q.1 ∨ q.1 + 1 < p.1 := by
  have hp1 : σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩ := (mem_adjacentPairs_iff σ p).mp hp
  have hq1 : σ.val ⟨q.1, by omega⟩ = ⟨q.1 + 1, by omega⟩ := (mem_adjacentPairs_iff σ q).mp hq
  by_contra h
  have h1 : q.1 = p.1 + 1 ∨ p.1 = q.1 + 1 := by
    have : p.1 ≠ q.1 := fun he ↦ hpq (Fin.ext he); omega
  rcases h1 with hqp | hpq'
  · have := congrArg (fun x ↦ (σ.val x).1)
      (show (⟨q.1, by omega⟩ : Fin _) = σ.val ⟨p.1, by omega⟩ by rw [hp1]; exact Fin.ext hqp)
    rw [hq1, σ.apply_apply] at this; dsimp at this; omega
  · have := congrArg (fun x ↦ (σ.val x).1)
      (show (⟨p.1, by omega⟩ : Fin _) = σ.val ⟨q.1, by omega⟩ by rw [hq1]; exact Fin.ext hpq')
    rw [hp1, σ.apply_apply] at this; dsimp at this; omega

private lemma collapsePair_comm {r : ℕ} (σ : PerfectMatching (Fin (2 * (r + 2))))
    {p q : Fin (2 * r + 3)} (hp : p ∈ adjacentPairs σ) (hq : q ∈ adjacentPairs σ)
    (hpq : p ≠ q) :
    let p' : Fin (2 * r + 1) := ⟨if p.1 < q.1 then p.1 else p.1 - 2, by
      rcases adj_disjoint_of_ne hp hq hpq with h | h <;> split_ifs <;> omega⟩
    let q' : Fin (2 * r + 1) := ⟨if q.1 < p.1 then q.1 else q.1 - 2, by
      rcases adj_disjoint_of_ne hp hq hpq with h | h <;> split_ifs <;> omega⟩
    ∃ (hp' : p' ∈ adjacentPairs (collapsePair σ q hq))
      (hq' : q' ∈ adjacentPairs (collapsePair σ p hp)),
      collapsePair (collapsePair σ q hq) p' hp' = collapsePair (collapsePair σ p hp) q' hq' := by
  intro p' q'
  have hdj := adj_disjoint_of_ne hp hq hpq
  have hp' : p' ∈ adjacentPairs (collapsePair σ q hq) := by
    refine (mem_adjacentPairs_iff _ _).mpr (Fin.ext ?_); rw [collapsePair_val]
    have hp_eq : σ.val ⟨p.1, by omega⟩ = ⟨p.1 + 1, by omega⟩ := (mem_adjacentPairs_iff σ p).mp hp
    have hgap : insertPairGap (r := r + 1) q.1 ⟨p'.1, by omega⟩ = ⟨p.1, by omega⟩ := Fin.ext <| by
      rw [insertPairGap_val]; dsimp [p']; rcases hdj with h | h <;> split_ifs <;> omega
    rw [hgap, hp_eq]; dsimp [p']; rcases hdj with h | h <;> split_ifs <;> omega
  have hq' : q' ∈ adjacentPairs (collapsePair σ p hp) := by
    refine (mem_adjacentPairs_iff _ _).mpr (Fin.ext ?_); rw [collapsePair_val]
    have hq_eq : σ.val ⟨q.1, by omega⟩ = ⟨q.1 + 1, by omega⟩ := (mem_adjacentPairs_iff σ q).mp hq
    have hgap : insertPairGap (r := r + 1) p.1 ⟨q'.1, by omega⟩ = ⟨q.1, by omega⟩ := Fin.ext <| by
      rw [insertPairGap_val]; dsimp [q']; rcases hdj with h | h <;> split_ifs <;> omega
    rw [hgap, hq_eq]; dsimp [q']; rcases hdj with h | h <;> split_ifs <;> omega
  refine ⟨hp', hq', Subtype.ext <| Equiv.ext fun i ↦ Fin.ext ?_⟩
  have h1 : insertPairGap (r := r + 1) q.1 (insertPairGap p'.1 i) =
      insertPairGap (r := r + 1) p.1 (insertPairGap q'.1 i) :=
    Fin.ext <| by
      rw [insertPairGap_val, insertPairGap_val, insertPairGap_val, insertPairGap_val]
      dsimp only [p', q']
      rcases hdj with h | h <;> split_ifs <;> omega
  have hval_l := collapsePair_val σ q hq (insertPairGap p'.1 i)
  have hval_r := collapsePair_val σ p hp (insertPairGap q'.1 i)
  conv_lhs => rw [collapsePair_val]
  conv_rhs => rw [collapsePair_val]
  rw [hval_l, hval_r, h1]
  have hp_ne := pair_image_ne_adj σ p hp (insertPairGap q'.1 i)
  have hq_ne := pair_image_ne_adj σ q hq (insertPairGap p'.1 i)
  rw [h1] at hq_ne
  set v : ℕ := (σ.val (insertPairGap (r := r + 1) p.1 (insertPairGap q'.1 i))).1
  dsimp only [p', q']
  rcases hdj with h | h <;> split_ifs <;> omega

private lemma collapseFlankAt_comm_aux {B : Type*} [Semiring B] {r : ℕ}
    (d : Fin (2 * r + 5) → B) {p q : Fin (2 * r + 3)} (hpq : p.1 + 1 < q.1) (xp xq : B) :
    collapseFlankAt (collapseFlankAt (r := r + 1) d q xq) ⟨p.1, by omega⟩ xp =
      collapseFlankAt (collapseFlankAt (r := r + 1) d p xp) ⟨q.1 - 2, by omega⟩ xq := by
  ext i
  rcases lt_trichotomy i.1 p.1 with hip | hip | hip
  · rw [collapseFlankAt_apply_lt _ _ _ hip, collapseFlankAt_apply_lt _ _ _ (by dsimp; omega),
      collapseFlankAt_apply_lt _ _ _ (by dsimp; omega),
      collapseFlankAt_apply_lt _ _ _ (by dsimp; omega)]
  · have hi_eq : i = ⟨p.1, by omega⟩ := Fin.ext hip
    rw [hi_eq]
    by_cases hpq2 : p.1 = q.1 - 2
    · have hp_fin : (⟨p.1, by omega⟩ : Fin (2 * r + 1)) = ⟨q.1 - 2, by omega⟩ := Fin.ext hpq2
      rw [collapseFlankAt_apply_eq]
      conv_rhs => rw [hp_fin, collapseFlankAt_apply_eq]
      have ha : (⟨(⟨p.1, by omega⟩ : Fin (2 * r + 1)).1, by omega⟩ : Fin (2 * r + 3)) =
          ⟨p.1, by omega⟩ := rfl
      have hb : (⟨(⟨p.1, by omega⟩ : Fin (2 * r + 1)).1 + 2, by omega⟩ : Fin (2 * r + 3)) =
          q := Fin.ext (by dsimp; omega)
      have hc : (⟨(⟨q.1 - 2, by omega⟩ : Fin (2 * r + 1)).1, by omega⟩ : Fin (2 * r + 3)) =
          p := Fin.ext (by dsimp; omega)
      have hd : (⟨(⟨q.1 - 2, by omega⟩ : Fin (2 * r + 1)).1 + 2, by omega⟩ : Fin (2 * r + 3)) =
          ⟨q.1 - 2 + 2, by omega⟩ := rfl
      rw [ha, hb, hc, hd, collapseFlankAt_apply_lt _ _ _ (by dsimp; omega),
        collapseFlankAt_apply_eq, collapseFlankAt_apply_eq,
        collapseFlankAt_apply_gt _ _ _ (by dsimp; omega)]
      have hq_eq : (⟨p.1 + 2, by omega⟩ : Fin (2 * r + 5)) = ⟨q.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hq2_eq : (⟨q.1 - 2 + 2 + 2, by omega⟩ : Fin (2 * r + 5)) = ⟨q.1 + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hq_eq, hq2_eq]; simp only [mul_assoc]
    · rw [collapseFlankAt_apply_eq, collapseFlankAt_apply_lt _ _ _ (by dsimp; omega),
        collapseFlankAt_apply_lt _ _ _ (by dsimp; omega),
        collapseFlankAt_apply_lt _ _ _ (by dsimp; omega)]
      have hp_eq : (⟨p.1, by omega⟩ : Fin (2 * r + 3)) = p := Fin.ext rfl
      rw [hp_eq, collapseFlankAt_apply_eq]
  · rw [collapseFlankAt_apply_gt _ _ _ (by dsimp; exact hip)]
    rcases lt_trichotomy i.1 (q.1 - 2) with hiq | hiq | hiq
    · rw [collapseFlankAt_apply_lt _ _ _ (by dsimp; omega),
        collapseFlankAt_apply_lt _ _ _ (by dsimp; exact hiq),
        collapseFlankAt_apply_gt _ _ _ (by dsimp; exact hip)]
    · have hi_eq : i = ⟨q.1 - 2, by omega⟩ := Fin.ext hiq
      rw [hi_eq, collapseFlankAt_apply_eq]
      have hq2 : (⟨(⟨q.1 - 2, by omega⟩ : Fin (2 * r + 1)).1 + 2, by omega⟩ : Fin (2 * r + 3)) =
          q := Fin.ext (by dsimp; omega)
      have hgt1 : p.1 < (⟨q.1 - 2, by omega⟩ : Fin (2 * r + 3)).1 := by dsimp; omega
      have hgt2 : p.1 < q.1 := by omega
      have ha : (⟨(⟨q.1 - 2, by omega⟩ : Fin (2 * r + 1)).1, by omega⟩ : Fin (2 * r + 3)) =
          ⟨q.1 - 2, by omega⟩ := rfl
      rw [hq2, ha, collapseFlankAt_apply_eq, collapseFlankAt_apply_gt _ _ _ hgt1,
        collapseFlankAt_apply_gt _ _ _ hgt2]
      have hd1 : (⟨q.1 - 2 + 2, by omega⟩ : Fin (2 * r + 5)) = ⟨q.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hd1]
    · rw [collapseFlankAt_apply_gt _ _ _ (by dsimp; omega),
        collapseFlankAt_apply_gt _ _ _ (by dsimp; exact hiq),
        collapseFlankAt_apply_gt _ _ _ (by dsimp; omega)]

private lemma collapseFlankAt_comm {B : Type*} [Semiring B] {r : ℕ}
    (d : Fin (2 * r + 5) → B) {p q : Fin (2 * r + 3)} (hpq : p.1 + 1 < q.1 ∨ q.1 + 1 < p.1)
    (xp xq : B) :
    let p' : Fin (2 * r + 1) := ⟨if p.1 < q.1 then p.1 else p.1 - 2, by
      rcases hpq with h | h <;> split_ifs <;> omega⟩
    let q' : Fin (2 * r + 1) := ⟨if q.1 < p.1 then q.1 else q.1 - 2, by
      rcases hpq with h | h <;> split_ifs <;> omega⟩
    collapseFlankAt (collapseFlankAt (r := r + 1) d q xq) p' xp =
      collapseFlankAt (collapseFlankAt (r := r + 1) d p xp) q' xq := by
  intro p' q'
  rcases hpq with h | h
  · have hp' : p' = ⟨p.1, by omega⟩ := Fin.ext (by dsimp [p']; rw [ite_eq_left (by omega)])
    have hq' : q' = ⟨q.1 - 2, by omega⟩ := Fin.ext (by dsimp [q']; rw [ite_eq_right (by omega)])
    rw [hp', hq']; exact collapseFlankAt_comm_aux d h xp xq
  · have hp' : p' = ⟨p.1 - 2, by omega⟩ := Fin.ext (by dsimp [p']; rw [ite_eq_right (by omega)])
    have hq' : q' = ⟨q.1, by omega⟩ := Fin.ext (by dsimp [q']; rw [ite_eq_left (by omega)])
    rw [hp', hq']; exact (collapseFlankAt_comm_aux d h xq xp).symm

/-- Independence of collapse order: collapsing *any* adjacent pair `p ∈ adjacentPairs σ` yields the
same `evalFlankedPair` value as collapsing `(adjacentPairs σ).min'`. -/
theorem evalFlankedPair_collapse_any {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B) :
    ∀ (r : ℕ) (σ : PerfectMatching (Fin (2 * (r + 1)))) (p : Fin (2 * r + 1))
      (hp : p ∈ adjacentPairs σ) (d : Fin (2 * (r + 1) + 1) → B),
      evalFlankedPair η (r + 1) σ d =
        evalFlankedPair η r (collapsePair σ p hp)
          (collapseFlankAt d p (η (d ⟨p.1 + 1, by omega⟩)))
  | 0, σ, p, hp, d => by
    have hadj : (adjacentPairs σ).Nonempty := ⟨p, hp⟩
    have hmin : (adjacentPairs σ).min' hadj = p := Fin.ext (by omega)
    simp only [evalFlankedPair_succ, hadj, ↓reduceDIte, hmin]
  | r + 1, σ, p, hp, d => by
    have hadj : (adjacentPairs σ).Nonempty := ⟨p, hp⟩
    let q := (adjacentPairs σ).min' hadj
    have hq : q ∈ adjacentPairs σ := min'_mem _ hadj
    have hstep : evalFlankedPair η (r + 2) σ d =
        evalFlankedPair η (r + 1) (collapsePair σ q hq)
          (collapseFlankAt d q (η (d ⟨q.1 + 1, by omega⟩))) := by
      rw [evalFlankedPair_succ, dite_eq_left hadj]
    rw [hstep]
    by_cases hpq : p = q
    · subst hpq; rfl
    · obtain ⟨hp', hq', hcomm⟩ := collapsePair_comm σ hp hq hpq
      have hdj := adj_disjoint_of_ne hp hq hpq
      let p' : Fin (2 * r + 1) := ⟨if p.1 < q.1 then p.1 else p.1 - 2, by
        rcases hdj with h | h <;> split_ifs <;> omega⟩
      let q' : Fin (2 * r + 1) := ⟨if q.1 < p.1 then q.1 else q.1 - 2, by
        rcases hdj with h | h <;> split_ifs <;> omega⟩
      rw [evalFlankedPair_collapse_any η r (collapsePair σ q hq) p' hp',
        evalFlankedPair_collapse_any η r (collapsePair σ p hp) q' hq', hcomm]
      congr 1
      have hp_eq : collapseFlankAt (r := r + 1) d q (η (d ⟨q.1 + 1, by omega⟩))
            ⟨p'.1 + 1, by omega⟩ = d ⟨p.1 + 1, by omega⟩ := by
        rcases hdj with h | h
        · rw [collapseFlankAt_apply_lt _ _ _ (by dsimp [p']; rw [ite_eq_left (by omega)]; omega)]
          exact congrArg d (Fin.ext (by dsimp [p']; rw [ite_eq_left (by omega)]))
        · rw [collapseFlankAt_apply_gt _ _ _ (by dsimp [p']; rw [ite_eq_right (by omega)]; omega)]
          exact congrArg d (Fin.ext (by dsimp [p']; rw [ite_eq_right (by omega)]; omega))
      have hq_eq : collapseFlankAt (r := r + 1) d p (η (d ⟨p.1 + 1, by omega⟩))
            ⟨q'.1 + 1, by omega⟩ = d ⟨q.1 + 1, by omega⟩ := by
        rcases hdj with h | h
        · rw [collapseFlankAt_apply_gt _ _ _ (by dsimp [q']; rw [ite_eq_right (by omega)]; omega)]
          exact congrArg d (Fin.ext (by dsimp [q']; rw [ite_eq_right (by omega)]; omega))
        · rw [collapseFlankAt_apply_lt _ _ _ (by dsimp [q']; rw [ite_eq_left (by omega)]; omega)]
          exact congrArg d (Fin.ext (by dsimp [q']; rw [ite_eq_left (by omega)]))
      rw [hp_eq, hq_eq]
      exact collapseFlankAt_comm d hdj _ _

private lemma evalFlankedPair_congr {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B) :
    ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (σ : PerfectMatching (Fin (2 * r₁)))
      (d : Fin (2 * r₂ + 1) → B),
      evalFlankedPair η r₂ (PerfectMatching.congr (finCongr (congrArg (2 * ·) hr)) σ) d =
        evalFlankedPair η r₁ σ fun i ↦ d ⟨i.1, by omega⟩
  | _, _, rfl, _, _ => by simp

private def glueNCFun {r q s : ℕ} (_hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) (x : Fin (2 * (r + 1))) : Fin (2 * (r + 1)) :=
  if hx0 : x.1 = 0 then ⟨2 * q + 1, by omega⟩
  else if hxq : x.1 < 2 * q + 1 then ⟨(σ_in.val ⟨x.1 - 1, by omega⟩).1 + 1, by omega⟩
  else if hx1 : x.1 = 2 * q + 1 then ⟨0, by omega⟩
  else ⟨2 * q + 2 + (σ_out.val ⟨x.1 - (2 * q + 2), by omega⟩).1, by omega⟩

private lemma glueNCFun_zero {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) {x : Fin (2 * (r + 1))} (hx0 : x.1 = 0) :
    glueNCFun hr σ_in σ_out x = ⟨2 * q + 1, by omega⟩ := by
  dsimp only [glueNCFun]; rw [dite_eq_left hx0]

private lemma glueNCFun_in {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) {x : Fin (2 * (r + 1))} (hx0 : x.1 ≠ 0)
    (hxq : x.1 < 2 * q + 1) :
    glueNCFun hr σ_in σ_out x = ⟨(σ_in.val ⟨x.1 - 1, by omega⟩).1 + 1, by omega⟩ := by
  dsimp only [glueNCFun]; rw [dite_eq_right hx0, dite_eq_left hxq]

private lemma glueNCFun_mid {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) {x : Fin (2 * (r + 1))} (hx1 : x.1 = 2 * q + 1) :
    glueNCFun hr σ_in σ_out x = ⟨0, by omega⟩ := by
  dsimp only [glueNCFun]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hx1]

private lemma glueNCFun_out {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) {x : Fin (2 * (r + 1))} (hxout : 2 * q + 1 < x.1) :
    glueNCFun hr σ_in σ_out x =
      ⟨2 * q + 2 + (σ_out.val ⟨x.1 - (2 * q + 2), by omega⟩).1, by omega⟩ := by
  dsimp only [glueNCFun]
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private def glueNC {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) : PerfectMatching (Fin (2 * (r + 1))) :=
  PerfectMatching.ofInvolutive (f := glueNCFun hr σ_in σ_out)
    (fun x ↦ Fin.ext <| by
      rcases eq_or_ne x.1 0 with hx0 | hx0
      · rw [glueNCFun_zero hr σ_in σ_out hx0, glueNCFun_mid hr σ_in σ_out rfl]; exact hx0.symm
      · rcases Nat.lt_trichotomy x.1 (2 * q + 1) with hxq | hx1 | hxout
        · have hb := (σ_in.val ⟨x.1 - 1, by omega⟩).2
          rw [glueNCFun_in hr σ_in σ_out hx0 hxq,
            glueNCFun_in hr σ_in σ_out (by dsimp; omega) (by dsimp; omega)]
          have harg : (⟨(σ_in.val ⟨x.1 - 1, by omega⟩).1 + 1 - 1, by omega⟩ : Fin (2 * q)) =
              σ_in.val ⟨x.1 - 1, by omega⟩ := Fin.ext (by simp)
          have hinv := congrArg (fun z ↦ (σ_in.val z).1) harg
          rw [σ_in.apply_apply] at hinv; dsimp at hinv ⊢; omega
        · rw [glueNCFun_mid hr σ_in σ_out hx1, glueNCFun_zero hr σ_in σ_out rfl]
          exact hx1.symm
        · have hb := (σ_out.val ⟨x.1 - (2 * q + 2), by omega⟩).2
          rw [glueNCFun_out hr σ_in σ_out hxout, glueNCFun_out hr σ_in σ_out (by dsimp; omega)]
          have harg : (⟨2 * q + 2 + (σ_out.val ⟨x.1 - (2 * q + 2), by omega⟩).1 - (2 * q + 2),
              by omega⟩ : Fin (2 * s)) = σ_out.val ⟨x.1 - (2 * q + 2), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hinv := congrArg (fun z ↦ (σ_out.val z).1) harg
          rw [σ_out.apply_apply] at hinv; dsimp at hinv ⊢; omega)
    (fun x h ↦ by
      have hv := congrArg Fin.val h
      rcases eq_or_ne x.1 0 with hx0 | hx0
      · rw [glueNCFun_zero hr σ_in σ_out hx0] at hv; dsimp at hv; omega
      · rcases Nat.lt_trichotomy x.1 (2 * q + 1) with hxq | hx1 | hxout
        · rw [glueNCFun_in hr σ_in σ_out hx0 hxq] at hv; dsimp at hv
          exact σ_in.apply_ne ⟨x.1 - 1, by omega⟩ (Fin.ext (by dsimp; omega))
        · rw [glueNCFun_mid hr σ_in σ_out hx1] at hv; dsimp at hv; omega
        · rw [glueNCFun_out hr σ_in σ_out hxout] at hv; dsimp at hv
          exact σ_out.apply_ne ⟨x.1 - (2 * q + 2), by omega⟩ (Fin.ext (by dsimp; omega)))

private lemma glueNC_val_zero {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) :
    ((glueNC hr σ_in σ_out).val 0).1 = 2 * q + 1 :=
  (congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)).trans <|
    congrArg Fin.val (glueNCFun_zero hr σ_in σ_out (rfl : (0 : Fin (2 * (r + 1))).1 = 0))

private lemma glueNC_val_in {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) {x : Fin (2 * (r + 1))} (hx0 : x.1 ≠ 0)
    (hxq : x.1 < 2 * q + 1) :
    ((glueNC hr σ_in σ_out).val x).1 = (σ_in.val ⟨x.1 - 1, by omega⟩).1 + 1 :=
  (congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)).trans <|
    congrArg Fin.val (glueNCFun_in hr σ_in σ_out hx0 hxq)

private lemma glueNC_val_mid {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) {x : Fin (2 * (r + 1))} (hx1 : x.1 = 2 * q + 1) :
    ((glueNC hr σ_in σ_out).val x).1 = 0 :=
  (congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)).trans <|
    congrArg Fin.val (glueNCFun_mid hr σ_in σ_out hx1)

private lemma glueNC_val_out {r q s : ℕ} (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
    (σ_out : PerfectMatching (Fin (2 * s))) {x : Fin (2 * (r + 1))} (hxout : 2 * q + 1 < x.1) :
    ((glueNC hr σ_in σ_out).val x).1 =
      2 * q + 2 + (σ_out.val ⟨x.1 - (2 * q + 2), by omega⟩).1 :=
  (congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)).trans <|
    congrArg Fin.val (glueNCFun_out hr σ_in σ_out hxout)

private lemma isNoncrossingMatching_glueNC {r q s : ℕ} (hr : q + s = r)
    {σ_in : PerfectMatching (Fin (2 * q))} {σ_out : PerfectMatching (Fin (2 * s))}
    (h_in : σ_in.val.IsNoncrossingMatching) (h_out : σ_out.val.IsNoncrossingMatching) :
    (glueNC hr σ_in σ_out).val.IsNoncrossingMatching := by
  rw [Equiv.Perm.isNoncrossingMatching_iff] at h_in h_out ⊢
  intro a c hac hcb hlt
  have hac_v : a.1 < c.1 := hac
  have hcb_v : c.1 < ((glueNC hr σ_in σ_out).val a).1 := hcb
  have hlt_v : ((glueNC hr σ_in σ_out).val a).1 < ((glueNC hr σ_in σ_out).val c).1 := hlt
  rcases eq_or_ne a.1 0 with ha0 | ha0
  · have ha_eq : a = 0 := Fin.ext ha0
    rw [ha_eq, glueNC_val_zero] at hcb_v hlt_v
    have hcv := glueNC_val_in hr σ_in σ_out (by omega : c.1 ≠ 0) hcb_v
    have hb := (σ_in.val ⟨c.1 - 1, by omega⟩).2
    omega
  · rcases Nat.lt_trichotomy a.1 (2 * q + 1) with haq | ha1 | haout
    · have ha_v := glueNC_val_in hr σ_in σ_out ha0 haq
      have hba := (σ_in.val ⟨a.1 - 1, by omega⟩).2
      have hcv := glueNC_val_in hr σ_in σ_out (by omega : c.1 ≠ 0) (by omega : c.1 < 2 * q + 1)
      rw [ha_v] at hcb_v hlt_v; rw [hcv] at hlt_v
      exact h_in (a := ⟨a.1 - 1, by omega⟩) (b := ⟨c.1 - 1, by omega⟩)
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by omega))
    · rw [glueNC_val_mid hr σ_in σ_out ha1] at hcb_v; omega
    · have ha_v := glueNC_val_out hr σ_in σ_out haout
      have hcv := glueNC_val_out hr σ_in σ_out (by omega : 2 * q + 1 < c.1)
      rw [ha_v] at hcb_v hlt_v; rw [hcv] at hlt_v
      exact h_out (a := ⟨a.1 - (2 * q + 2), by omega⟩) (b := ⟨c.1 - (2 * q + 2), by omega⟩)
        (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
        (Fin.lt_def.mpr (by omega))

private lemma evalFlankedPair_glueNC {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B) :
    ∀ (q r s : ℕ) (hr : q + s = r) (σ_in : PerfectMatching (Fin (2 * q)))
      (σ_out : PerfectMatching (Fin (2 * s))) (_ : σ_in.val.IsNoncrossingMatching)
      (d : Fin (2 * (r + 1) + 1) → B),
      evalFlankedPair η (r + 1) (glueNC hr σ_in σ_out) d =
        d 0 * η (evalFlankedPair η q σ_in (fun i ↦ d ⟨i.1 + 1, by omega⟩)) *
          evalFlankedPair η s σ_out (fun i ↦ d ⟨2 * q + 2 + i.1, by omega⟩)
  | 0, r, s, hr, σ_in, σ_out, _, d => by
    have hrs : s = r := by omega
    have h0_mem : (0 : Fin (2 * r + 1)) ∈ adjacentPairs (glueNC hr σ_in σ_out) := by
      refine (mem_adjacentPairs_iff _ _).mpr (Fin.ext ?_)
      exact glueNC_val_zero hr σ_in σ_out
    rw [evalFlankedPair_collapse_any η r _ 0 h0_mem]
    have hcol : collapsePair (glueNC hr σ_in σ_out) 0 h0_mem =
        PerfectMatching.congr (finCongr (congrArg (2 * ·) hrs)) σ_out := by
      refine Subtype.ext <| Equiv.ext fun j ↦ Fin.ext ?_
      have hv : ((collapsePair (glueNC hr σ_in σ_out) 0 h0_mem).val j).1 =
          ((glueNC hr σ_in σ_out).val (insertPairGap 0 j)).1 - 2 := by
        rw [collapsePair_val]; split_ifs with hlt0
        · simp only [Fin.val_zero] at hlt0; exact absurd hlt0 (Nat.not_lt_zero _)
        · rfl
      rw [hv, PerfectMatching.congr_val_apply]
      have hj : (insertPairGap (r := r) 0 j).1 = j.1 + 2 := by rw [insertPairGap_val]; simp
      have hj_gt : 2 * 0 + 1 < (insertPairGap (r := r) 0 j).1 := by rw [hj]; omega
      rw [glueNC_val_out hr σ_in σ_out hj_gt]
      have hsub : (⟨(insertPairGap (r := r) 0 j).1 - (2 * 0 + 2), by omega⟩ : Fin (2 * s)) =
          (finCongr (congrArg (2 * ·) hrs)).symm j := Fin.ext (by dsimp; omega)
      rw [hsub]; dsimp; omega
    have hconn : collapseFlankAt d 0 (η (d ⟨(0 : Fin (2 * r + 1)).1 + 1, by omega⟩)) =
        fun i : Fin (2 * r + 1) ↦
          if i.1 = 0 then (d 0 * η (d ⟨1, by omega⟩)) * d ⟨2, by omega⟩
          else d ⟨2 + i.1, by omega⟩ := by
      ext i
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = 0 := Fin.ext hi0
        rw [hi_eq, collapseFlankAt_apply_eq]; simp
      · rw [collapseFlankAt_apply_gt _ _ _ (by rw [Fin.val_zero]; omega), ite_eq_right hi0]
        exact congrArg d (Fin.ext (by dsimp; omega))
    rw [hcol, hconn]
    have hmul := evalFlankedPair_mul_left η r
      (PerfectMatching.congr (finCongr (congrArg (2 * ·) hrs)) σ_out)
      (d 0 * η (d ⟨1, by omega⟩)) (fun i : Fin (2 * r + 1) ↦ d ⟨2 + i.1, by omega⟩)
    have hleft : (fun i : Fin (2 * r + 1) ↦
        if i.1 = 0 then d 0 * η (d ⟨1, by omega⟩) * d ⟨2, by omega⟩ else d ⟨2 + i.1, by omega⟩) =
        fun i : Fin (2 * r + 1) ↦
          if i.1 = 0 then (d 0 * η (d ⟨1, by omega⟩)) *
            (fun j : Fin (2 * r + 1) ↦ d ⟨2 + j.1, by omega⟩) 0
          else d ⟨2 + i.1, by omega⟩ := rfl
    rw [hleft, hmul, evalFlankedPair_congr η hrs]
    change d 0 * η (d ⟨1, by omega⟩) * evalFlankedPair η s σ_out (fun i ↦ d ⟨2 + i.1, by omega⟩) =
      d 0 * η (evalFlankedPair η 0 σ_in _) *
        evalFlankedPair η s σ_out (fun i ↦ d ⟨2 * 0 + 2 + i.1, by omega⟩)
    simp only [evalFlankedPair_zero]; rfl
  | q' + 1, r, s, hr, σ_in, σ_out, hnc_in, d => by
    obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    subst hr'
    have hr_sub : q' + s = r' := by omega
    have hadj_in : (adjacentPairs σ_in).Nonempty :=
      adjacentPairs_nonempty_of_isNoncrossingMatching hnc_in
    let p_in := (adjacentPairs σ_in).min' hadj_in
    have hp_in_mem : p_in ∈ adjacentPairs σ_in := min'_mem _ hadj_in
    have hp_in_eq : σ_in.val ⟨p_in.1, by omega⟩ = ⟨p_in.1 + 1, by omega⟩ :=
      (mem_adjacentPairs_iff σ_in p_in).mp hp_in_mem
    let p : Fin (2 * (r' + 1) + 1) := ⟨p_in.1 + 1, by omega⟩
    have hp_mem : p ∈ adjacentPairs (glueNC hr σ_in σ_out) := by
      refine (mem_adjacentPairs_iff _ _).mpr (Fin.ext ?_)
      rw [glueNC_val_in hr σ_in σ_out (by dsimp [p]; omega) (by dsimp [p]; omega)]
      have hsub : (⟨p.1 - 1, by omega⟩ : Fin (2 * (q' + 1))) = ⟨p_in.1, by omega⟩ :=
        Fin.ext rfl
      rw [hsub, hp_in_eq]
    rw [evalFlankedPair_collapse_any η (r' + 1) _ p hp_mem]
    let σ_in' := collapsePair σ_in p_in hp_in_mem
    have hcol : collapsePair (glueNC hr σ_in σ_out) p hp_mem = glueNC hr_sub σ_in' σ_out := by
      refine Subtype.ext <| Equiv.ext fun x ↦ Fin.ext ?_
      rw [collapsePair_val]
      have hins := insertPairGap_val (r := r' + 1) p.1 x
      have hp_val : p.1 = p_in.1 + 1 := rfl
      rcases eq_or_ne x.1 0 with hx0 | hx0
      · have hx_lt : x.1 < p.1 := by rw [hp_val]; omega
        have hx_ins : insertPairGap (r := r' + 1) p.1 x = 0 :=
          Fin.ext (by rw [hins, ite_eq_left hx_lt]; exact hx0)
        have hx_eq : x = 0 := Fin.ext hx0
        rw [hx_ins, glueNC_val_zero, hx_eq, glueNC_val_zero, ite_eq_right (by rw [hp_val]; omega)]
        omega
      · rcases Nat.lt_trichotomy x.1 (2 * q' + 1) with hxq | hx1 | hxout
        · have hx_ge1 : (insertPairGap (r := r' + 1) p.1 x).1 ≠ 0 := by
            rw [hins]; split_ifs <;> omega
          have hx_ltq : (insertPairGap (r := r' + 1) p.1 x).1 < 2 * (q' + 1) + 1 := by
            rw [hins]; split_ifs <;> omega
          rw [glueNC_val_in hr σ_in σ_out hx_ge1 hx_ltq, glueNC_val_in hr_sub σ_in' σ_out hx0 hxq]
          have harg : (⟨(insertPairGap (r := r' + 1) p.1 x).1 - 1, by omega⟩ :
              Fin (2 * (q' + 1))) = insertPairGap p_in.1 ⟨x.1 - 1, by omega⟩ := Fin.ext <| by
            have hfx : (⟨x.1 - 1, by omega⟩ : Fin (2 * (q' + 1))).1 = x.1 - 1 := rfl
            change ((insertPairGap (r := r' + 1) p.1 x).1 - 1) =
              (insertPairGap p_in.1 ⟨x.1 - 1, by omega⟩).1
            rw [hins, insertPairGap_val, hp_val, hfx]; split_ifs <;> omega
          have hσ := congrArg (fun z ↦ (σ_in.val z).1) harg
          have hcv := collapsePair_val σ_in p_in hp_in_mem ⟨x.1 - 1, by omega⟩
          rw [hσ]
          dsimp [σ_in'] at hcv ⊢; rw [hcv]
          have hv_ne := pair_image_ne_adj σ_in p_in hp_in_mem ⟨x.1 - 1, by omega⟩
          have hv_bnd := (σ_in.val (insertPairGap p_in.1 ⟨x.1 - 1, by omega⟩)).2
          set v : ℕ := (σ_in.val (insertPairGap p_in.1 ⟨x.1 - 1, by omega⟩)).1
          have hp_lt := p_in.isLt
          rw [hp_val]; split_ifs <;> omega
        · have hins_ge : (insertPairGap (r := r' + 1) p.1 x).1 = x.1 + 2 := by
            rw [hins, ite_eq_right (by rw [hp_val]; omega)]
          rw [glueNC_val_mid hr σ_in σ_out
              (by omega : (insertPairGap (r := r' + 1) p.1 x).1 = 2 * (q' + 1) + 1),
            glueNC_val_mid hr_sub σ_in' σ_out hx1, ite_eq_left (by rw [hp_val]; omega)]
        · have hins_ge : (insertPairGap (r := r' + 1) p.1 x).1 = x.1 + 2 := by
            rw [hins, ite_eq_right (by rw [hp_val]; omega)]
          rw [glueNC_val_out hr σ_in σ_out
              (by omega : 2 * (q' + 1) + 1 < (insertPairGap (r := r' + 1) p.1 x).1),
            glueNC_val_out hr_sub σ_in' σ_out hxout]
          have harg : (⟨(insertPairGap (r := r' + 1) p.1 x).1 - (2 * (q' + 1) + 2), by omega⟩ :
              Fin (2 * s)) = ⟨x.1 - (2 * q' + 2), by omega⟩ := Fin.ext (by dsimp; omega)
          have hσ := congrArg (fun z ↦ (σ_out.val z).1) harg
          rw [hσ, ite_eq_right (by rw [hp_val]; omega)]; omega
    let d' := collapseFlankAt d p (η (d ⟨p.1 + 1, by omega⟩))
    have hd'_0 : d' 0 = d 0 := by
      change collapseFlankAt d p _ 0 = _
      rw [collapseFlankAt_apply_lt _ _ _ (by dsimp [p]; simp)]
      exact congrArg d (Fin.ext rfl)
    have hd'_in : (fun i : Fin (2 * q' + 1) ↦ d' ⟨i.1 + 1, by omega⟩) =
        collapseFlankAt (fun i ↦ d ⟨i.1 + 1, by omega⟩) p_in (η (d ⟨p_in.1 + 2, by omega⟩)) := by
      ext i; dsimp only [d']
      rcases lt_trichotomy i.1 p_in.1 with hlt | heq | hgt
      · rw [collapseFlankAt_apply_lt _ _ _ (by dsimp [p]; omega),
          collapseFlankAt_apply_lt _ _ _ hlt]
      · have hip : i = p_in := Fin.ext heq; subst hip
        have hip' : (⟨p_in.1 + 1, by omega⟩ : Fin (2 * (r' + 1) + 1)) = p := Fin.ext rfl
        rw [hip', collapseFlankAt_apply_eq, collapseFlankAt_apply_eq]
      · rw [collapseFlankAt_apply_gt _ _ _ (by dsimp [p]; omega),
          collapseFlankAt_apply_gt _ _ _ hgt]
    have hd'_out : (fun i : Fin (2 * s + 1) ↦ d' ⟨2 * q' + 2 + i.1, by omega⟩) =
        fun i ↦ d ⟨2 * (q' + 1) + 2 + i.1, by omega⟩ := by
      ext i; dsimp only [d']
      rw [collapseFlankAt_apply_gt _ _ _ (by dsimp [p]; omega)]
      exact congrArg d (Fin.ext (by dsimp; omega))
    have hnc_in' : σ_in'.val.IsNoncrossingMatching :=
      (isNoncrossingMatching_collapsePair_iff σ_in p_in hp_in_mem).mpr hnc_in
    rw [hcol]
    change evalFlankedPair η (r' + 1) (glueNC hr_sub σ_in' σ_out) d' = _
    rw [evalFlankedPair_glueNC η q' r' s hr_sub σ_in' σ_out hnc_in' d', hd'_0, hd'_in, hd'_out]
    rw [evalFlankedPair_collapse_any η q' σ_in p_in hp_in_mem _]; rfl

/-- Recursive flanked semicircular moment functional summing over all Catalan decompositions
of length `2 * r`. -/
def flankedSemicircular {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B) :
    (r : ℕ) → (Fin (2 * r + 1) → B) → B
  | 0, d => d 0
  | r + 1, d =>
    ∑ q : Fin (r + 1),
      d 0 * η (flankedSemicircular η q.1 (fun i ↦ d ⟨i.1 + 1, by omega⟩)) *
        flankedSemicircular η (r - q.1) (fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩)

/-- Base-case evaluation of `flankedSemicircular` at `r = 0`. -/
@[simp] theorem flankedSemicircular_zero {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B)
    (d : Fin (2 * 0 + 1) → B) :
    flankedSemicircular η 0 d = d 0 := by simp [flankedSemicircular]

/-- Recursive step of `flankedSemicircular` at `r + 1`. -/
theorem flankedSemicircular_succ {B : Type*} [Semiring B] [Algebra ℂ B] (η : B →ₗ[ℂ] B)
    (r : ℕ) (d : Fin (2 * (r + 1) + 1) → B) :
    flankedSemicircular η (r + 1) d =
      ∑ q : Fin (r + 1),
        d 0 * η (flankedSemicircular η q.1 (fun i ↦ d ⟨i.1 + 1, by omega⟩)) *
          flankedSemicircular η (r - q.1) (fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩) := by
  simp [flankedSemicircular]

/-- `flankedSemicircular η (k + 1) d` equals the flanked `(2 * k + 2)`-th operator-valued
semicircular moment `d 0 * opValSemicircularMoment η (2 * k + 1) (fun i ↦ d (i + 1)) * d (2k + 2)`.
-/
theorem flankedSemicircular_eq_opValSemicircularMoment {B : Type*} [Semiring B] [Algebra ℂ B]
    (η : B →ₗ[ℂ] B) :
    ∀ (k : ℕ) (d : Fin (2 * (k + 1) + 1) → B),
      flankedSemicircular η (k + 1) d =
        d 0 * opValSemicircularMoment η (2 * k + 1) (fun i ↦ d ⟨i.1 + 1, by omega⟩) *
          d (Fin.last (2 * (k + 1)))
  | k, d => by
    let b : Fin (2 * k + 1) → B := fun i ↦ d ⟨i.1 + 1, by omega⟩
    let term (j : Fin (2 * k + 1)) : B :=
      let inner : B := match j with
        | ⟨0, _⟩ => b 0
        | ⟨r + 1, hj⟩ =>
          b 0 * opValSemicircularMoment η r (fun i : Fin r ↦ b ⟨i.1 + 1, by omega⟩) *
            b ⟨r + 1, hj⟩
      if hjn : j.1 = 2 * k then η inner
      else η inner * b ⟨j.1 + 1, by omega⟩ * opValSemicircularMoment η (2 * k - 1 - j.1)
        (fun i : Fin (2 * k - 1 - j.1) ↦ b ⟨j.1 + 2 + i.1, by omega⟩)
    have hmom_eq : opValSemicircularMoment η (2 * k + 1) b = ∑ j : Fin (2 * k + 1), term j := by
      rw [opValSemicircularMoment_succ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rcases j with ⟨_ | r', hj'⟩ <;> rfl
    rw [flankedSemicircular_succ, hmom_eq, Finset.mul_sum, Finset.sum_mul]
    have hsplit : ∑ j : Fin (2 * k + 1), d 0 * term j * d (Fin.last (2 * (k + 1))) =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ Even j.1),
          d 0 * term j * d (Fin.last (2 * (k + 1)))) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ ¬Even j.1),
          d 0 * term j * d (Fin.last (2 * (k + 1)))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hodd : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * k + 1) ↦ ¬Even j.1),
        d 0 * term j * d (Fin.last (2 * (k + 1))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne_ev : ¬Even j.1 := (Finset.mem_filter.mp hj).2
      have hterm0 : term j = 0 := by
        rcases j with ⟨_ | r', hj'⟩
        · exact absurd (by decide : Even 0) hne_ev
        · have hev_r : Even r' := by
            obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hne_ev; exact ⟨t, by dsimp at ht; omega⟩
          have hne_last : r' + 1 ≠ 2 * k := fun h ↦ hne_ev ⟨k, by dsimp; omega⟩
          dsimp only [term]
          rw [opValSemicircularMoment_of_even η r' _ hev_r, mul_zero, zero_mul, map_zero]
          simp only [hne_last, ↓reduceDIte, zero_mul]
      rw [hterm0, mul_zero, zero_mul]
    rw [hsplit, hodd, add_zero]
    refine Finset.sum_bij (fun (q : Fin (k + 1)) _ ↦ ⟨2 * q.1, by omega⟩)
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, even_two_mul q.1⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun j hj ↦ by
        obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨⟨t, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun q _ ↦ ?_)
    have hinner : (match (⟨2 * q.1, by omega⟩ : Fin (2 * k + 1)) with
          | ⟨0, _⟩ => b 0
          | ⟨r + 1, hj⟩ =>
            b 0 * opValSemicircularMoment η r (fun i : Fin r ↦ b ⟨i.1 + 1, by omega⟩) *
              b ⟨r + 1, hj⟩) =
          flankedSemicircular η q.1 (fun i ↦ d ⟨i.1 + 1, by omega⟩) := by
      rcases q with ⟨_ | q', hq'⟩
      · simp only [Fin.val_zero, mul_zero, flankedSemicircular_zero, b]
      · exact (flankedSemicircular_eq_opValSemicircularMoment η q'
          (fun i ↦ d ⟨i.1 + 1, by omega⟩)).symm
    dsimp only [term]; rw [hinner]
    by_cases hqk : q.1 = k
    · have hsub : k - q.1 = 0 := by omega
      simp only [show (2 * q.1 : ℕ) = 2 * k by omega, ↓reduceDIte]
      have hout : flankedSemicircular η (k - q.1) (fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩) =
          d (Fin.last (2 * (k + 1))) := by
        have h0 : ∀ r (hr : r = 0) (f : Fin (2 * r + 1) → B),
            flankedSemicircular η r f = f ⟨0, by omega⟩ := by
          rintro _ rfl f; simp [flankedSemicircular_zero]
        rw [h0 (k - q.1) hsub _]; congr 1; exact Fin.ext (by dsimp; omega)
      have harg : (fun i : Fin (2 * (k - q.1) + 1) ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩) =
          fun i ↦ d ⟨2 * k + 2 + i.1, by omega⟩ := by
        funext i; congr 1; exact Fin.ext (by dsimp; omega)
      rw [← harg, hout, mul_assoc]
    · simp only [show (2 * q.1 : ℕ) ≠ 2 * k by omega, ↓reduceDIte]
      obtain ⟨r', hr'⟩ : ∃ r' : ℕ, k - q.1 = r' + 1 := ⟨k - q.1 - 1, by omega⟩
      have ih_out := flankedSemicircular_eq_opValSemicircularMoment η r'
        (fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩)
      have hsub : 2 * k - 1 - 2 * q.1 = 2 * r' + 1 := by omega
      have hout : flankedSemicircular η (k - q.1) (fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩) =
          b ⟨2 * q.1 + 1, by omega⟩ * opValSemicircularMoment η (2 * k - 1 - 2 * q.1)
            (fun i : Fin (2 * k - 1 - 2 * q.1) ↦ b ⟨2 * q.1 + 2 + i.1, by omega⟩) *
          d (Fin.last (2 * (k + 1))) := by
        have hshift : ∀ m (hm : m = r' + 1) (g : Fin (2 * m + 1) → B),
            flankedSemicircular η m g =
              flankedSemicircular η (r' + 1) (fun i ↦ g ⟨i.1, by omega⟩) := by
          rintro _ rfl g; rfl
        rw [hshift (k - q.1) hr' _, ih_out]; congr 1
        · congr 1
          have hfun : ∀ m (hm : m = 2 * r' + 1),
              opValSemicircularMoment η m
                (fun i : Fin m ↦ b ⟨2 * q.1 + 2 + i.1, by omega⟩) =
              opValSemicircularMoment η (2 * r' + 1)
                (fun i : Fin (2 * r' + 1) ↦ d ⟨2 * q.1 + 2 + (i.1 + 1), by omega⟩) := by
            rintro _ rfl; congr 1
          exact (hfun (2 * k - 1 - 2 * q.1) hsub).symm
        · congr 1; exact Fin.ext (by dsimp; omega)
      rw [hout]; noncomm_ring

/-- Summing `evalFlankedPair η r σ d` over all perfect matchings `σ : PerfectMatching (Fin (2 * r))`
yields `flankedSemicircular η r d`. -/
theorem sum_evalFlankedPair_eq_flankedSemicircular {B : Type*} [Semiring B] [Algebra ℂ B]
    (η : B →ₗ[ℂ] B) :
    ∀ (r : ℕ) (d : Fin (2 * r + 1) → B),
      ∑ σ : PerfectMatching (Fin (2 * r)), evalFlankedPair η r σ d = flankedSemicircular η r d
  | 0, d => by
    have huniv : (Finset.univ : Finset (PerfectMatching (Fin 0))) =
        {PerfectMatching.ofInvolutive (f := fun i : Fin 0 ↦ i.elim0)
          (fun i ↦ i.elim0) (fun i ↦ i.elim0)} := by
      ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Equiv.ext fun i ↦ i.elim0)
    rw [huniv, Finset.sum_singleton, evalFlankedPair_zero, flankedSemicircular_zero]
  | r + 1, d => by
    classical
    let NC (k : ℕ) : Finset (PerfectMatching (Fin (2 * k))) :=
      Finset.univ.filter fun σ ↦ σ.val.IsNoncrossingMatching
    have hfilt : ∑ σ : PerfectMatching (Fin (2 * (r + 1))), evalFlankedPair η (r + 1) σ d =
        ∑ σ ∈ NC (r + 1), evalFlankedPair η (r + 1) σ d :=
      (Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ ↦
        evalFlankedPair_of_not_isNoncrossingMatching η (r + 1) σ d (by simpa [NC] using hσ)).symm
    rw [hfilt, flankedSemicircular_succ]
    let S := (Finset.univ : Finset (Fin (r + 1))).sigma fun q : Fin (r + 1) ↦
      NC q.1 ×ˢ NC (r - q.1)
    have hbij : ∑ σ ∈ NC (r + 1), evalFlankedPair η (r + 1) σ d =
        ∑ p ∈ S,
          d 0 * η (evalFlankedPair η p.1.1 p.2.1 (fun i ↦ d ⟨i.1 + 1, by omega⟩)) *
            evalFlankedPair η (r - p.1.1) p.2.2
              (fun i ↦ d ⟨2 * p.1.1 + 2 + i.1, by omega⟩) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ glueNC (Nat.add_sub_of_le (Nat.le_of_lt_succ p.1.2))
          p.2.1 p.2.2)
        (fun ⟨q, σ_in, σ_out⟩ hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, isNoncrossingMatching_glueNC _ hp.2.1.2 hp.2.2.2⟩)
        (fun ⟨q₁, σ_in1, σ_out1⟩ _ ⟨q₂, σ_in2, σ_out2⟩ _ heq ↦ by
          have h0 := congrArg (fun τ : PerfectMatching (Fin (2 * (r + 1))) ↦ (τ.val 0).1) heq
          have h0_1 := glueNC_val_zero (Nat.add_sub_of_le (Nat.le_of_lt_succ q₁.2)) σ_in1 σ_out1
          have h0_2 := glueNC_val_zero (Nat.add_sub_of_le (Nat.le_of_lt_succ q₂.2)) σ_in2 σ_out2
          rw [h0_1, h0_2] at h0
          have hq : q₁ = q₂ := Fin.ext (by omega)
          subst hq
          have h_in : σ_in1 = σ_in2 := Subtype.ext <| Equiv.ext fun i ↦ Fin.ext <| by
            have hi_lt := i.isLt
            have hi := congrArg (fun τ : PerfectMatching (Fin (2 * (r + 1))) ↦
              (τ.val ⟨i.1 + 1, by omega⟩).1) heq
            have hi1 := glueNC_val_in (Nat.add_sub_of_le (Nat.le_of_lt_succ q₁.2)) σ_in1 σ_out1
              (x := ⟨i.1 + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
            have hi2 := glueNC_val_in (Nat.add_sub_of_le (Nat.le_of_lt_succ q₁.2)) σ_in2 σ_out2
              (x := ⟨i.1 + 1, by omega⟩) (by dsimp; omega) (by dsimp; omega)
            dsimp only at hi; rw [hi1, hi2] at hi
            have hidx : (⟨(⟨i.1 + 1, by omega⟩ : Fin (2 * (r + 1))).1 - 1, by dsimp; omega⟩ :
                Fin (2 * q₁.1)) = i := Fin.ext rfl
            have hi' := Nat.succ.inj hi
            have hs1 := congrArg (fun z ↦ (σ_in1.val z).1) hidx
            have hs2 := congrArg (fun z ↦ (σ_in2.val z).1) hidx
            omega
          have h_out : σ_out1 = σ_out2 := Subtype.ext <| Equiv.ext fun i ↦ Fin.ext <| by
            have hi_lt := i.isLt
            have hi := congrArg (fun τ : PerfectMatching (Fin (2 * (r + 1))) ↦
              (τ.val ⟨2 * q₁.1 + 2 + i.1, by omega⟩).1) heq
            have hi1 := glueNC_val_out (Nat.add_sub_of_le (Nat.le_of_lt_succ q₁.2)) σ_in1 σ_out1
              (x := ⟨2 * q₁.1 + 2 + i.1, by omega⟩) (by dsimp; omega)
            have hi2 := glueNC_val_out (Nat.add_sub_of_le (Nat.le_of_lt_succ q₁.2)) σ_in2 σ_out2
              (x := ⟨2 * q₁.1 + 2 + i.1, by omega⟩) (by dsimp; omega)
            dsimp only at hi; rw [hi1, hi2] at hi
            have hidx : (⟨(⟨2 * q₁.1 + 2 + i.1, by omega⟩ : Fin (2 * (r + 1))).1 -
                (2 * q₁.1 + 2), by dsimp; omega⟩ : Fin (2 * (r - q₁.1))) = i :=
              Fin.ext (by dsimp; omega)
            have hs1 := congrArg (fun z ↦ (σ_out1.val z).1) hidx
            have hs2 := congrArg (fun z ↦ (σ_out2.val z).1) hidx
            omega
          subst h_in; subst h_out; rfl)
        (fun σ hσ ↦ ?_) (fun ⟨q, σ_in, σ_out⟩ hp ↦ by
          rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hp
          exact (evalFlankedPair_glueNC η q.1 r (r - q.1)
            (Nat.add_sub_of_le (Nat.le_of_lt_succ q.2)) σ_in σ_out hp.2.1.2 d).symm)
      rw [Finset.mem_filter] at hσ; obtain ⟨-, hnc⟩ := hσ
      let k := (σ.val 0).1
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ σ.apply_ne 0 (Fin.ext h)
      have hk_lt : k < 2 * (r + 1) := (σ.val 0).2
      have h_in_bnd {j : ℕ} (hj : j + 1 < k) :
          0 < (σ.val ⟨j + 1, by omega⟩).1 ∧ (σ.val ⟨j + 1, by omega⟩).1 < k := by
        refine ⟨Nat.pos_of_ne_zero fun h ↦ ?_, lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) fun h ↦ ?_⟩
        · have heq := congrArg Fin.val (σ.apply_eq_of_apply_eq (Fin.ext h : σ.val _ = 0))
          dsimp [k] at heq; omega
        · exact Equiv.Perm.isNoncrossingMatching_iff.mp hnc (Fin.lt_def.mpr (Nat.succ_pos _))
            (Fin.lt_def.mpr hj) hlt
        · have h0 : σ.val ⟨j + 1, by omega⟩ = σ.val 0 := Fin.ext h
          have heq := congrArg Fin.val (σ.val.injective h0); dsimp at heq; omega
      let σ_in_raw : PerfectMatching (Fin (k - 1)) := PerfectMatching.ofInvolutive
        (f := fun i : Fin (k - 1) ↦ ⟨(σ.val ⟨i.1 + 1, by have := i.isLt; omega⟩).1 - 1,
          by have := i.isLt; have := h_in_bnd (by omega : i.1 + 1 < k); omega⟩)
        (fun i ↦ Fin.ext <| by
          have hi := i.isLt
          have hb := h_in_bnd (by omega : i.1 + 1 < k)
          have heq : (⟨(σ.val ⟨i.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ :
              Fin (2 * (r + 1))) = σ.val ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hval := congrArg (fun x ↦ (σ.val x).1) heq
          rw [σ.apply_apply] at hval; dsimp at hval ⊢; omega)
        (fun i h ↦ σ.apply_ne ⟨i.1 + 1, by have := i.isLt; omega⟩ (Fin.ext <| by
          have hi := i.isLt
          have hb := (h_in_bnd (by omega : i.1 + 1 < k)).1
          have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
      obtain ⟨q_nat, hq_nat⟩ :=
        TauCeti.even_card_of_nonempty_perfectMatching (Fin (k - 1)) ⟨σ_in_raw⟩
      rw [Fintype.card_fin] at hq_nat
      let q : Fin (r + 1) := ⟨q_nat, by omega⟩
      have hkq : k = 2 * q.1 + 1 := by dsimp [q]; omega
      let σ_in : PerfectMatching (Fin (2 * q.1)) :=
        PerfectMatching.congr (finCongr (by dsimp [q]; omega)) σ_in_raw
      have hq_le : q.1 ≤ r := Nat.lt_succ_iff.mp q.isLt
      have h_out_bnd {j : ℕ} (hj : j < 2 * (r - q.1)) :
          2 * q.1 + 1 < (σ.val ⟨2 * q.1 + 2 + j, by omega⟩).1 := by
        refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) fun h ↦ ?_
        · by_cases h0 : (σ.val ⟨2 * q.1 + 2 + j, by omega⟩).1 = 0
          · have heq := congrArg Fin.val (σ.apply_eq_of_apply_eq (Fin.ext h0 : σ.val _ = 0))
            dsimp [k] at heq; omega
          · have hlt1 : (σ.val ⟨2 * q.1 + 2 + j, by omega⟩).1 < k := by rw [hkq]; exact hlt
            have hcross := Equiv.Perm.isNoncrossingMatching_iff.mp hnc
              (Fin.lt_def.mpr (Nat.pos_of_ne_zero h0))
              (Fin.lt_def.mpr hlt1 : σ.val ⟨2 * q.1 + 2 + j, by omega⟩ < σ.val 0)
            rw [σ.apply_apply] at hcross
            exact hcross (Fin.lt_def.mpr (by dsimp [k]; omega))
        · have h1 : σ.val ⟨2 * q.1 + 2 + j, by omega⟩ = σ.val 0 :=
            Fin.ext (by change (σ.val _).1 = k; rw [hkq, ← h])
          have heq := congrArg Fin.val (σ.val.injective h1); dsimp at heq; omega
      let σ_out : PerfectMatching (Fin (2 * (r - q.1))) := PerfectMatching.ofInvolutive
        (f := fun i : Fin (2 * (r - q.1)) ↦
          ⟨(σ.val ⟨2 * q.1 + 2 + i.1, by have := i.isLt; omega⟩).1 - (2 * q.1 + 2),
            by have := h_out_bnd i.isLt; omega⟩)
        (fun i ↦ Fin.ext <| by
          have hi := i.isLt
          have hb := h_out_bnd i.isLt
          have heq : (⟨2 * q.1 + 2 + ((σ.val ⟨2 * q.1 + 2 + i.1, by omega⟩).1 - (2 * q.1 + 2)),
              by omega⟩ : Fin (2 * (r + 1))) = σ.val ⟨2 * q.1 + 2 + i.1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hval := congrArg (fun x ↦ (σ.val x).1) heq
          rw [σ.apply_apply] at hval; dsimp at hval ⊢; omega)
        (fun i h ↦ σ.apply_ne ⟨2 * q.1 + 2 + i.1, by have := i.isLt; omega⟩ (Fin.ext <| by
          have hi := i.isLt
          have hb := h_out_bnd i.isLt; have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
      have hnc_in : σ_in.val.IsNoncrossingMatching :=
        Equiv.Perm.isNoncrossingMatching_iff.mpr fun a c hac hca hlt ↦ by
        have ha := a.isLt; have hc := c.isLt
        have hba := (h_in_bnd (by omega : a.1 + 1 < k)).1
        have hbc := (h_in_bnd (by omega : c.1 + 1 < k)).1
        have hva : (σ_in.val a).1 = (σ.val ⟨a.1 + 1, by omega⟩).1 - 1 := by
          dsimp [σ_in]; rw [PerfectMatching.congr_val_apply]
          change (σ_in_raw.val ((finCongr _).symm a)).1 = _
          exact congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)
        have hvc : (σ_in.val c).1 = (σ.val ⟨c.1 + 1, by omega⟩).1 - 1 := by
          dsimp [σ_in]; rw [PerfectMatching.congr_val_apply]
          change (σ_in_raw.val ((finCongr _).symm c)).1 = _
          exact congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)
        have hac' : a.1 < c.1 := hac
        have hca' : c.1 < (σ_in.val a).1 := hca
        have hlt' : (σ_in.val a).1 < (σ_in.val c).1 := hlt
        rw [hva] at hca' hlt'; rw [hvc] at hlt'
        have hnc' := Equiv.Perm.isNoncrossingMatching_iff.mp hnc
        exact hnc' (a := ⟨a.1 + 1, by omega⟩) (b := ⟨c.1 + 1, by omega⟩)
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by omega))
      have hnc_out : σ_out.val.IsNoncrossingMatching :=
        Equiv.Perm.isNoncrossingMatching_iff.mpr fun a c hac hca hlt ↦ by
        have ha := a.isLt; have hc := c.isLt
        have hba := h_out_bnd a.isLt; have hbc := h_out_bnd c.isLt
        have hva : (σ_out.val a).1 = (σ.val ⟨2 * q.1 + 2 + a.1, by omega⟩).1 - (2 * q.1 + 2) :=
          congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)
        have hvc : (σ_out.val c).1 = (σ.val ⟨2 * q.1 + 2 + c.1, by omega⟩).1 - (2 * q.1 + 2) :=
          congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)
        have hac' : a.1 < c.1 := hac
        have hca' : c.1 < (σ_out.val a).1 := hca
        have hlt' : (σ_out.val a).1 < (σ_out.val c).1 := hlt
        rw [hva] at hca' hlt'; rw [hvc] at hlt'
        have hnc' := Equiv.Perm.isNoncrossingMatching_iff.mp hnc
        exact hnc' (a := ⟨2 * q.1 + 2 + a.1, by omega⟩) (b := ⟨2 * q.1 + 2 + c.1, by omega⟩)
          (Fin.lt_def.mpr (by dsimp; omega)) (Fin.lt_def.mpr (by dsimp; omega))
          (Fin.lt_def.mpr (by omega))
      refine ⟨⟨q, σ_in, σ_out⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc_in⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnc_out⟩⟩⟩, Subtype.ext <| Equiv.ext fun x ↦
        Fin.ext ?_⟩
      rcases eq_or_ne x.1 0 with hx0 | hx0
      · have hx_eq : x = 0 := Fin.ext hx0
        rw [hx_eq, glueNC_val_zero]; exact hkq.symm
      · rcases Nat.lt_trichotomy x.1 (2 * q.1 + 1) with hxq | hx1 | hxout
        · rw [glueNC_val_in _ σ_in σ_out hx0 hxq]
          have hsub : (σ_in.val ⟨x.1 - 1, by omega⟩).1 = (σ.val ⟨x.1 - 1 + 1, by omega⟩).1 - 1 := by
            dsimp [σ_in]; rw [PerfectMatching.congr_val_apply]
            change (σ_in_raw.val ((finCongr _).symm ⟨x.1 - 1, by omega⟩)).1 = _
            exact congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)
          have hb := (h_in_bnd (by omega : x.1 - 1 + 1 < k)).1
          have hval := congrArg (fun z ↦ (σ.val z).1)
            (Fin.ext (by dsimp; omega) : (⟨x.1 - 1 + 1, by omega⟩ : Fin (2 * (r + 1))) = x)
          omega
        · rw [glueNC_val_mid _ σ_in σ_out hx1]
          have hx_eq : x = σ.val 0 := Fin.ext (by change x.1 = k; rw [hkq, hx1])
          rw [hx_eq, σ.apply_apply]; rfl
        · have hx_lt := x.isLt
          rw [glueNC_val_out _ σ_in σ_out hxout]
          have hsub : (σ_out.val ⟨x.1 - (2 * q.1 + 2), by omega⟩).1 =
              (σ.val ⟨2 * q.1 + 2 + (x.1 - (2 * q.1 + 2)), by omega⟩).1 - (2 * q.1 + 2) :=
            congrArg Fin.val (PerfectMatching.ofInvolutive_apply _ _ _)
          have hb := h_out_bnd (by omega : x.1 - (2 * q.1 + 2) < 2 * (r - q.1))
          have hval := congrArg (fun z ↦ (σ.val z).1)
            (Fin.ext (by dsimp; omega) :
              (⟨2 * q.1 + 2 + (x.1 - (2 * q.1 + 2)), by omega⟩ : Fin (2 * (r + 1))) = x)
          omega
    rw [hbij]
    change ∑ p ∈ (Finset.univ : Finset (Fin (r + 1))).sigma (fun q ↦ NC q.1 ×ˢ NC (r - q.1)),
      _ = _
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_product]
    have hmul_sum :
        (∑ σ_in ∈ NC q.1, ∑ σ_out ∈ NC (r - q.1),
          d 0 * η (evalFlankedPair η q.1 σ_in fun i ↦ d ⟨i.1 + 1, by omega⟩) *
            evalFlankedPair η (r - q.1) σ_out fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩) =
        d 0 * η (∑ σ_in ∈ NC q.1, evalFlankedPair η q.1 σ_in fun i ↦ d ⟨i.1 + 1, by omega⟩) *
          ∑ σ_out ∈ NC (r - q.1),
            evalFlankedPair η (r - q.1) σ_out fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩ := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, map_sum, ← Finset.mul_sum]
    have h_in_nc : ∑ x ∈ NC q.1, evalFlankedPair η q.1 x (fun i ↦ d ⟨i.1 + 1, by omega⟩) =
        ∑ x : PerfectMatching (Fin (2 * q.1)),
          evalFlankedPair η q.1 x (fun i ↦ d ⟨i.1 + 1, by omega⟩) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ ↦
        evalFlankedPair_of_not_isNoncrossingMatching η q.1 σ _ (by simpa [NC] using hσ)
    have h_out_nc : ∑ x ∈ NC (r - q.1),
          evalFlankedPair η (r - q.1) x (fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩) =
        ∑ x : PerfectMatching (Fin (2 * (r - q.1))),
          evalFlankedPair η (r - q.1) x (fun i ↦ d ⟨2 * q.1 + 2 + i.1, by omega⟩) :=
      Finset.sum_subset (Finset.filter_subset _ _) fun σ _ hσ ↦
        evalFlankedPair_of_not_isNoncrossingMatching η (r - q.1) σ _ (by simpa [NC] using hσ)
    rw [hmul_sum, h_in_nc, h_out_nc, sum_evalFlankedPair_eq_flankedSemicircular,
      sum_evalFlankedPair_eq_flankedSemicircular]

end FlankedPairEvaluation

end ProbabilityTheory

end
