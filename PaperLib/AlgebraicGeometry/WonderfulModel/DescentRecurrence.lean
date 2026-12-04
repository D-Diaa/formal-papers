module

public import PaperLib.AlgebraicGeometry.WonderfulModel.MonomialBasis

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-!
# Two-Variable Recurrence for Partial Permutation Descents and Gaiffi Monomials

This module proves unconditionally under standard Lean axioms that for every `k < n` and `i : ℕ`,
the partial permutation descent count `partialPermDescentCard n k i` ($D(n, k, i)$) coincides with
the degree-`i` Gaiffi monomial count `(Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i)`
(and hence with the rightmost-hook Foata--Han `lec` permutation counts):

1. **Step recurrence for `partialPermDescentCard` (`partialPermDescentCard_succ`)**:
   Fiberwise decomposition of `f : Fin (k + 2) ↪ Fin n` over its tail `g : Fin (k + 1) ↪ Fin n` and
   initial value `f 0 ∈ Finset.univ \ im(g)` (`k + 1 < n`) isolates a canonical pivot index
   preserving `partialPermDescentCount g` while bijecting the remaining `n - k - 2` complement
   choices onto shifts `adjDes(g) + α` (`1 ≤ α ≤ n - k - 2`), yielding
   $$D(n, k + 1, i) = D(n, k, i) + \binom{n}{k + 1} \sum_{\alpha = 1}^{\min(n - k - 2, i)}
     D(k + 1, k, i - \alpha).$$
2. **Matching step recurrence for `GaiffiMonomial` (`GaiffiMonomial.card_succ_deg_eq`)**:
   Partitioning `GaiffiMonomial n (k + 1)` into chains already admissible at truncation `k` and
   chains starting with `I₀` of minimal cardinality `|I₀| = n - (k + 1)` (`s ≥ 2`, whose tails are
   in degree-preserving bijection with `GaiffiMonomial (k + 1) k` on `Finset.univ \ I₀`) yields the
   identical step recurrence for degree-`i` Gaiffi monomials.
3. **Unconditional combinatorial equicardinality
   (`partialPermDescentCard_eq_card_gaiffiMonomial`)**:
   Strong induction on `n` and inner induction on `k` from the `k = 0` base cases
   (`partialPermDescentCard_zero` and `GaiffiMonomial.card_zero_deg_eq`) proves equality for all
   `k < n` and `i : ℕ`, together with the permutation `lec` / `rightmostHook` corollaries and a
   concrete `Fin 4` verification witness.

## Main declarations

* `AlgebraicGeometry.partialPermDescentCard_succ`: step recurrence for
  `partialPermDescentCard n (k + 1) i` when `k + 1 < n`.
* `AlgebraicGeometry.GaiffiMonomial.card_succ_deg_eq`: matching step recurrence for degree-`i`
  monomials in `GaiffiMonomial n (k + 1)` when `k + 1 < n`.
* `AlgebraicGeometry.partialPermDescentCard_eq_card_gaiffiMonomial`: unconditional equality between
  `partialPermDescentCard n k i` and the count of degree-`i` `GaiffiMonomial n k` for `k < n`.
* `AlgebraicGeometry.partialPermDescentCard_eq_card_lec_rightmostHook`,
  `AlgebraicGeometry.partialPermDescentCard_eq_card_lec_nontrivialHook`: unconditional equality
  with `PaperLib.Equiv.Perm.lec` and `PaperLib.Equiv.Perm.rightmostHook` /
  `PaperLib.Equiv.Perm.rightmostHook?` counts.
* `AlgebraicGeometry.partialPermDescentCard_fin4_witness`: concrete `n = 4, k = 1` intended-domain
  witness verifying the degree distribution `(1, 5, 5, 1)`.
-/

public section

namespace AlgebraicGeometry

section PartialPermStepRecurrence

private def adjDes {n k : ℕ} (g : Fin (k + 1) ↪ Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin k ↦ g j.succ < g j.castSucc).card

private def complSet {n k : ℕ} (g : Fin (k + 1) ↪ Fin n) : Finset (Fin n) :=
  Finset.univ \ Finset.univ.image g

private def extDes {n k : ℕ} (g : Fin (k + 1) ↪ Fin n) : ℕ :=
  ((complSet g).filter fun a : Fin n ↦ g 0 < a).card

private lemma partialPermDescentCount_eq_adjDes_add_extDes {n k : ℕ} (g : Fin (k + 1) ↪ Fin n) :
    partialPermDescentCount g = adjDes g + extDes g :=
  rfl

private lemma card_complSet {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n) :
    (complSet g).card = (n - k - 2) + 1 := by
  have himg : (Finset.univ.image g).card = k + 1 := by
    rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
  rw [complSet, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, himg]
  omega

private lemma extDes_le_succ {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n) :
    extDes g ≤ (n - k - 2) + 1 :=
  (Finset.card_filter_le _ _).trans_eq (card_complSet hk g)

private noncomputable def complOrderEmb {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n) :
    Fin ((n - k - 2) + 1) ↪o Fin n :=
  (complSet g).orderEmbOfFin (card_complSet hk g)

private lemma complOrderEmb_mem {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) : complOrderEmb hk g t ∈ complSet g :=
  Finset.orderEmbOfFin_mem (complSet g) (card_complSet hk g) t

private lemma complOrderEmb_ne_apply {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) (j : Fin (k + 1)) : complOrderEmb hk g t ≠ g j := by
  intro heq
  have hmem := (Finset.mem_sdiff.mp (complOrderEmb_mem hk g t)).2
  exact hmem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)

private lemma complSet_eq_image_complOrderEmb {n k : ℕ} (hk : k + 1 < n)
    (g : Fin (k + 1) ↪ Fin n) :
    complSet g = Finset.univ.image (complOrderEmb hk g) := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hx
    exact complOrderEmb_mem hk g t
  · rw [card_complSet hk g,
      Finset.card_image_of_injective _ (complOrderEmb hk g).injective, Finset.card_univ,
      Fintype.card_fin]

private noncomputable def consEmb {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) : Fin (k + 2) ↪ Fin n where
  toFun := Fin.cases (complOrderEmb hk g t) g
  inj' a b := by
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · intro _; rfl
    · intro h
      exact absurd (by simpa using h) (complOrderEmb_ne_apply hk g t j)
    · intro h
      exact absurd (by simpa using h.symm) (complOrderEmb_ne_apply hk g t i)
    · intro h
      exact congrArg Fin.succ (g.injective (by simpa using h))

@[simp]
private lemma consEmb_zero {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) :
    consEmb hk g t 0 = complOrderEmb hk g t :=
  rfl

@[simp]
private lemma consEmb_succ {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) (j : Fin (k + 1)) :
    consEmb hk g t j.succ = g j :=
  rfl

private lemma bijective_consEmb {n k : ℕ} (hk : k + 1 < n) :
    Function.Bijective
      (fun gt : (Fin (k + 1) ↪ Fin n) × Fin ((n - k - 2) + 1) ↦ consEmb hk gt.1 gt.2) := by
  constructor
  · rintro ⟨g₁, t₁⟩ ⟨g₂, t₂⟩ heq
    have hg : g₁ = g₂ := DFunLike.ext _ _ fun j ↦ by
      simpa using DFunLike.congr_fun heq j.succ
    subst hg
    have ht : complOrderEmb hk g₁ t₁ = complOrderEmb hk g₁ t₂ := by
      simpa using DFunLike.congr_fun heq 0
    exact Prod.ext rfl ((complOrderEmb hk g₁).injective ht)
  · intro f
    let g : Fin (k + 1) ↪ Fin n :=
      ⟨fun j ↦ f j.succ, fun a b h ↦ Fin.succ_injective _ (f.injective h)⟩
    have hf0 : f 0 ∈ complSet g := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact Fin.succ_ne_zero j (f.injective hj)
    rw [complSet_eq_image_complOrderEmb hk g] at hf0
    obtain ⟨t, -, ht⟩ := Finset.mem_image.mp hf0
    refine ⟨(g, t), DFunLike.ext _ _ fun x ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) x
    · exact ht
    · rfl

private lemma adjDes_consEmb {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) :
    adjDes (consEmb hk g t) =
      (if g 0 < complOrderEmb hk g t then 1 else 0) + adjDes g := by
  rw [adjDes, adjDes, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  have h0 : consEmb hk g t (0 : Fin (k + 1)).succ = g 0 := rfl
  have h0' : consEmb hk g t (0 : Fin (k + 1)).castSucc = complOrderEmb hk g t := rfl
  rw [h0, h0']
  congr 1

private lemma card_filter_fin_lt {m : ℕ} (t : Fin m) :
    (Finset.univ.filter fun u : Fin m ↦ t < u).card = m - 1 - t.val := by
  have himg :
      (Finset.univ.filter fun u : Fin m ↦ t < u).image Fin.val = Finset.Ico (t.val + 1) m := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨u, htu, hux⟩ ↦ hux ▸ ⟨htu, u.isLt⟩, fun ⟨htx, hxm⟩ ↦ ⟨⟨x, hxm⟩, htx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
  omega

private lemma card_filter_fin_le {m : ℕ} (t : Fin m) :
    (Finset.univ.filter fun u : Fin m ↦ t ≤ u).card = m - t.val := by
  have himg :
      (Finset.univ.filter fun u : Fin m ↦ t ≤ u).image Fin.val = Finset.Ico t.val m := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨fun ⟨u, htu, hux⟩ ↦ hux ▸ ⟨htu, u.isLt⟩, fun ⟨htx, hxm⟩ ↦ ⟨⟨x, hxm⟩, htx, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma extDes_consEmb {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) :
    extDes (consEmb hk g t) = n - k - 2 - t.val := by
  have hcompl : complSet (consEmb hk g t) = (complSet g).erase (complOrderEmb hk g t) := by
    ext a
    simp only [complSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_erase]
    constructor
    · intro ha
      refine ⟨fun h ↦ ha ⟨0, h.symm⟩, ?_⟩
      rintro ⟨j, rfl⟩
      exact ha ⟨j.succ, rfl⟩
    · rintro ⟨hne, ha⟩ ⟨x, hx⟩
      revert hx
      refine Fin.cases ?_ (fun j ↦ ?_) x
      · intro hx
        exact hne hx.symm
      · intro hx
        exact ha ⟨j, hx⟩
  have h0 : consEmb hk g t 0 = complOrderEmb hk g t := rfl
  have hfilt :
      (((complSet g).erase (complOrderEmb hk g t)).filter fun a ↦ complOrderEmb hk g t < a) =
        (complSet g).filter fun a ↦ complOrderEmb hk g t < a := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hm⟩, hlt⟩ ↦ ⟨hm, hlt⟩, fun ⟨hm, hlt⟩ ↦ ⟨⟨hlt.ne', hm⟩, hlt⟩⟩
  rw [extDes, hcompl, h0, hfilt, complSet_eq_image_complOrderEmb hk g, Finset.filter_image,
    Finset.card_image_of_injective _ (complOrderEmb hk g).injective]
  have hlt_congr :
      (Finset.univ.filter fun u : Fin ((n - k - 2) + 1) ↦
          complOrderEmb hk g t < complOrderEmb hk g u) =
        Finset.univ.filter fun u : Fin ((n - k - 2) + 1) ↦ t < u := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (complOrderEmb hk g).lt_iff_lt]
  rw [hlt_congr, card_filter_fin_lt]
  omega

private lemma lt_complOrderEmb_iff {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (t : Fin ((n - k - 2) + 1)) :
    g 0 < complOrderEmb hk g t ↔ ((n - k - 2) + 1) - extDes g ≤ t.val := by
  have hext :
      extDes g =
        (Finset.univ.filter fun u : Fin ((n - k - 2) + 1) ↦ g 0 < complOrderEmb hk g u).card := by
    rw [extDes, complSet_eq_image_complOrderEmb hk g, Finset.filter_image,
      Finset.card_image_of_injective _ (complOrderEmb hk g).injective]
  constructor
  · intro hlt
    have hsub :
        (Finset.univ.filter fun u : Fin ((n - k - 2) + 1) ↦ t ≤ u) ⊆
          Finset.univ.filter fun u : Fin ((n - k - 2) + 1) ↦ g 0 < complOrderEmb hk g u := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hlt.trans_le ((complOrderEmb hk g).monotone hu)
    have hcard :=
      (card_filter_fin_le t).symm.trans_le ((Finset.card_le_card hsub).trans_eq hext.symm)
    omega
  · intro hle
    by_contra hnot
    have hlt' : complOrderEmb hk g t < g 0 :=
      lt_of_le_of_ne (le_of_not_gt hnot) (complOrderEmb_ne_apply hk g t 0)
    have hsub :
        (Finset.univ.filter fun u : Fin ((n - k - 2) + 1) ↦ g 0 < complOrderEmb hk g u) ⊆
          Finset.univ.filter fun u : Fin ((n - k - 2) + 1) ↦ t < u := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact (complOrderEmb hk g).lt_iff_lt.mp (hlt'.trans hu)
    have hcard := hext.trans_le ((Finset.card_le_card hsub).trans_eq (card_filter_fin_lt t))
    have ht := t.isLt
    omega

private def pivIdx {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n) :
    Fin ((n - k - 2) + 1) :=
  ⟨n - k - 2 - extDes g, by omega⟩

private lemma des_consEmb_pivIdx {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n) :
    partialPermDescentCount (consEmb hk g (pivIdx hk g)) = partialPermDescentCount g := by
  have hext_le := extDes_le_succ hk g
  rw [partialPermDescentCount_eq_adjDes_add_extDes, partialPermDescentCount_eq_adjDes_add_extDes,
    adjDes_consEmb, extDes_consEmb]
  by_cases hlt : g 0 < complOrderEmb hk g (pivIdx hk g)
  · rw [ite_eq_left hlt]
    have hle := (lt_complOrderEmb_iff hk g (pivIdx hk g)).mp hlt
    dsimp only [pivIdx] at hle ⊢
    omega
  · rw [ite_eq_right hlt]
    have hnot := mt (lt_complOrderEmb_iff hk g (pivIdx hk g)).mpr hlt
    dsimp only [pivIdx] at hnot ⊢
    omega

private lemma des_consEmb_succAbove {n k : ℕ} (hk : k + 1 < n) (g : Fin (k + 1) ↪ Fin n)
    (u : Fin (n - k - 2)) :
    partialPermDescentCount (consEmb hk g ((pivIdx hk g).succAbove u)) =
      adjDes g + (n - k - 2 - u.val) := by
  have hext_le := extDes_le_succ hk g
  have hu_lt := u.isLt
  rw [partialPermDescentCount_eq_adjDes_add_extDes, adjDes_consEmb, extDes_consEmb]
  by_cases hcast : u.castSucc < pivIdx hk g
  · have hval : ((pivIdx hk g).succAbove u).val = u.val := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hcast, Fin.val_castSucc]
    have hlt_piv : u.val < n - k - 2 - extDes g := Fin.lt_def.mp hcast
    have hnot : ¬ g 0 < complOrderEmb hk g ((pivIdx hk g).succAbove u) := by
      rw [lt_complOrderEmb_iff, hval]
      omega
    rw [ite_eq_right hnot, hval]
    omega
  · have hval : ((pivIdx hk g).succAbove u).val = u.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hcast), Fin.val_succ]
    have hle_piv : n - k - 2 - extDes g ≤ u.val := Fin.le_def.mp (le_of_not_gt hcast)
    have hlt : g 0 < complOrderEmb hk g ((pivIdx hk g).succAbove u) := by
      rw [lt_complOrderEmb_iff, hval]
      omega
    rw [ite_eq_left hlt, hval]
    omega

private lemma card_filter_adjDes_eq {n k : ℕ} (j : ℕ) :
    (Finset.univ.filter fun g : Fin (k + 1) ↪ Fin n ↦ adjDes g = j).card =
      n.choose (k + 1) * partialPermDescentCard (k + 1) k j := by
  by_cases hkn : k + 1 ≤ n
  · let composeEmb :
        (Finset.univ : Finset (Fin n)).powersetCard (k + 1) × (Fin (k + 1) ↪ Fin (k + 1)) →
          (Fin (k + 1) ↪ Fin n) :=
      fun Sp ↦
        let eS := Sp.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp Sp.1.2).2
        Sp.2.trans eS.toEmbedding
    have hbij : Function.Bijective composeEmb := by
      constructor
      · rintro ⟨⟨S₁, hS₁⟩, π₁⟩ ⟨⟨S₂, hS₂⟩, π₂⟩ heq
        have hπ₁_surj : Function.Surjective π₁ :=
          (Fintype.bijective_iff_injective_and_card π₁).mpr ⟨π₁.injective, rfl⟩ |>.2
        have hπ₂_surj : Function.Surjective π₂ :=
          (Fintype.bijective_iff_injective_and_card π₂).mpr ⟨π₂.injective, rfl⟩ |>.2
        have himg (S : Finset (Fin n)) (hS : S ∈ Finset.univ.powersetCard (k + 1))
            (π : Fin (k + 1) ↪ Fin (k + 1)) :
            Finset.univ.image (composeEmb (⟨S, hS⟩, π)) = S := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.orderEmbOfFin_mem S (Finset.mem_powersetCard.mp hS).2 (π a)
          · rw [(Finset.mem_powersetCard.mp hS).2,
              Finset.card_image_of_injective _ (composeEmb (⟨S, hS⟩, π)).injective,
              Finset.card_univ, Fintype.card_fin]
        have hS_eq : S₁ = S₂ := by
          rw [← himg S₁ hS₁ π₁, ← himg S₂ hS₂ π₂, heq]
        subst hS_eq
        refine Prod.ext rfl (DFunLike.ext _ _ fun a ↦ ?_)
        let eS := S₁.orderEmbOfFin (Finset.mem_powersetCard.mp hS₁).2
        exact eS.injective (DFunLike.congr_fun heq a)
      · intro g
        let S : Finset (Fin n) := Finset.univ.image g
        have hS_card : S.card = k + 1 := by
          rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
        have hS_mem : S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + 1) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩
        let eS := S.orderEmbOfFin hS_card
        have heS_img : Finset.univ.image eS = S := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.orderEmbOfFin_mem S hS_card a
          · rw [hS_card, Finset.card_image_of_injective _ eS.injective, Finset.card_univ,
              Fintype.card_fin]
        have hg_in (a : Fin (k + 1)) : ∃ b : Fin (k + 1), eS b = g a := by
          have hmem : g a ∈ Finset.univ.image eS := by
            rw [heS_img]
            exact Finset.mem_image_of_mem g (Finset.mem_univ a)
          obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hmem
          exact ⟨b, hb⟩
        choose πf hπf using hg_in
        let π : Fin (k + 1) ↪ Fin (k + 1) :=
          ⟨πf, fun a b hab ↦ g.injective (by rw [← hπf a, ← hπf b, hab])⟩
        refine ⟨(⟨S, hS_mem⟩, π), DFunLike.ext _ _ fun a ↦ ?_⟩
        exact hπf a
    have hadj (Sp : (Finset.univ : Finset (Fin n)).powersetCard (k + 1) ×
        (Fin (k + 1) ↪ Fin (k + 1))) :
        adjDes (composeEmb Sp) = partialPermDescentCount Sp.2 := by
      let eS := Sp.1.1.orderEmbOfFin (Finset.mem_powersetCard.mp Sp.1.2).2
      have hadj_eq : adjDes (composeEmb Sp) = adjDes Sp.2 := by
        rw [adjDes, adjDes]
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, composeEmb,
          Function.Embedding.trans_apply]
        exact eS.lt_iff_lt
      have himg_univ : Finset.univ.image Sp.2 = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_image_of_injective _ Sp.2.injective, Finset.card_univ, Fintype.card_fin]
      have hext_zero : extDes Sp.2 = 0 := by
        simp [extDes, complSet, himg_univ]
      rw [hadj_eq, partialPermDescentCount_eq_adjDes_add_extDes, hext_zero, add_zero]
    let eqv := Equiv.ofBijective composeEmb hbij
    have hcard_eq :
        (Finset.univ.filter fun g : Fin (k + 1) ↪ Fin n ↦ adjDes g = j).card =
          (Finset.univ.filter fun Sp :
            (Finset.univ : Finset (Fin n)).powersetCard (k + 1) ×
              (Fin (k + 1) ↪ Fin (k + 1)) ↦ partialPermDescentCount Sp.2 = j).card := by
      refine (Finset.card_equiv eqv fun Sp ↦ ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change partialPermDescentCount Sp.2 = j ↔ adjDes (composeEmb Sp) = j
      rw [hadj]
    rw [hcard_eq, Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, Fintype.card_fin, ← Finset.card_filter,
      ← partialPermDescentCard_def]
  · have hchoose : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)
    have hempty : (Finset.univ.filter fun g : Fin (k + 1) ↪ Fin n ↦ adjDes g = j).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g _
      have hc := Fintype.card_le_of_embedding g
      simp only [Fintype.card_fin] at hc
      omega
    rw [hempty, hchoose, zero_mul]

/-- **Step recurrence for partial permutation descent counts**
(`\label{lem:wond-partial-perm-step-recurrence}`): for `k + 1 < n` and any `i : ℕ`,
`partialPermDescentCard n (k + 1) i` decomposes into `partialPermDescentCard n k i` plus
`n.choose (k + 1)` copies of the shifted Eulerian counts `partialPermDescentCard (k + 1) k (i - α)`
for `1 ≤ α ≤ min (n - k - 2) i`. -/
theorem partialPermDescentCard_succ {n k : ℕ} (hk : k + 1 < n) (i : ℕ) :
    partialPermDescentCard n (k + 1) i =
      partialPermDescentCard n k i +
        n.choose (k + 1) *
          ∑ α ∈ Finset.Ico 1 (min (n - k - 1) (i + 1)),
            partialPermDescentCard (k + 1) k (i - α) := by
  let eqv := Equiv.ofBijective _ (bijective_consEmb hk)
  have hbij_card :
      partialPermDescentCard n (k + 1) i =
        (Finset.univ.filter fun gt : (Fin (k + 1) ↪ Fin n) × Fin ((n - k - 2) + 1) ↦
          partialPermDescentCount (consEmb hk gt.1 gt.2) = i).card := by
    rw [partialPermDescentCard_def]
    refine (Finset.card_equiv eqv fun gt ↦ ?_).symm
    simp [eqv]
  rw [hbij_card, Finset.card_filter, Fintype.sum_prod_type]
  have hsplit :
      (∑ g : Fin (k + 1) ↪ Fin n, ∑ t : Fin ((n - k - 2) + 1),
          if partialPermDescentCount (consEmb hk g t) = i then 1 else 0) =
        (∑ g : Fin (k + 1) ↪ Fin n, if partialPermDescentCount g = i then 1 else 0) +
          ∑ u : Fin (n - k - 2), ∑ g : Fin (k + 1) ↪ Fin n,
            if adjDes g + (n - k - 2 - u.val) = i then 1 else 0 := by
    trans ∑ g : Fin (k + 1) ↪ Fin n,
        ((if partialPermDescentCount g = i then 1 else 0) +
          ∑ u : Fin (n - k - 2), if adjDes g + (n - k - 2 - u.val) = i then 1 else 0)
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Fin.sum_univ_succAbove _ (pivIdx hk g), des_consEmb_pivIdx]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [des_consEmb_succAbove]
    · rw [Finset.sum_add_distrib, Finset.sum_comm]
  rw [hsplit, ← Finset.card_filter, ← partialPermDescentCard_def]
  congr 1
  have hreindex :
      (∑ u : Fin (n - k - 2), ∑ g : Fin (k + 1) ↪ Fin n,
          if adjDes g + (n - k - 2 - u.val) = i then 1 else 0) =
        ∑ α ∈ Finset.Ico 1 (n - k - 1), ∑ g : Fin (k + 1) ↪ Fin n,
          if adjDes g + α = i then 1 else 0 := by
    refine Finset.sum_bij (fun u _ ↦ n - k - 2 - u.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro u _
      have hu := u.isLt
      rw [Finset.mem_Ico]
      omega
    · intro u₁ _ u₂ _ heq
      have hu₁ := u₁.isLt
      have hu₂ := u₂.isLt
      exact Fin.ext (by omega)
    · intro α hα
      rw [Finset.mem_Ico] at hα
      exact ⟨⟨n - k - 2 - α, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  rw [hreindex]
  have htrim :
      (∑ α ∈ Finset.Ico 1 (n - k - 1), ∑ g : Fin (k + 1) ↪ Fin n,
          if adjDes g + α = i then 1 else 0) =
        ∑ α ∈ Finset.Ico 1 (min (n - k - 1) (i + 1)), ∑ g : Fin (k + 1) ↪ Fin n,
          if adjDes g + α = i then 1 else 0 := by
    symm
    refine Finset.sum_subset (fun α hα ↦ ?_) (fun α hα hnot ↦ ?_)
    · rw [Finset.mem_Ico] at hα ⊢
      omega
    · rw [Finset.mem_Ico] at hα hnot
      have hgt : i < α := by omega
      refine Finset.sum_eq_zero fun g _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [htrim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_le : α ≤ i := by
    rw [Finset.mem_Ico] at hα
    omega
  have hiff :
      (∑ g : Fin (k + 1) ↪ Fin n, if adjDes g + α = i then 1 else 0) =
        (Finset.univ.filter fun g : Fin (k + 1) ↪ Fin n ↦ adjDes g = i - α).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have : (adjDes g + α = i) ↔ (adjDes g = i - α) := by omega
    simp only [this]
  rw [hiff, card_filter_adjDes_eq]

end PartialPermStepRecurrence

section GaiffiStepRecurrence

private lemma validFactors_succ_pred_iff_validTail_empty (k : ℕ)
    (l : List (Finset (Fin (k + 1)) × ℕ)) :
    GaiffiMonomial.ValidFactors (k + 1) k l ↔ GaiffiMonomial.ValidTail ∅ l := by
  cases l with
  | nil => simp
  | cons hd rest =>
    rcases hd with ⟨K₀, α₀⟩
    simp only [GaiffiMonomial.validFactors_cons, GaiffiMonomial.validTail_cons,
      mem_coordArrangement_iff, Finset.card_empty, Nat.sub_zero]
    constructor
    · rintro ⟨_, h2, h1, hlt, htail⟩
      exact ⟨Finset.empty_ssubset.mpr (Finset.card_pos.mp (by omega)), h2, h1, hlt, htail⟩
    · rintro ⟨_, h2, h1, hlt, htail⟩
      exact ⟨by omega, h2, h1, hlt, htail⟩

private def liftTail {n m : ℕ} (I₀ : Finset (Fin n)) (e : Fin m ↪ Fin n)
    (l : List (Finset (Fin m) × ℕ)) : List (Finset (Fin n) × ℕ) :=
  l.map fun p ↦ (I₀ ∪ p.1.image e, p.2)

@[simp]
private lemma liftTail_nil {n m : ℕ} (I₀ : Finset (Fin n)) (e : Fin m ↪ Fin n) :
    liftTail I₀ e [] = [] :=
  rfl

@[simp]
private lemma liftTail_cons {n m : ℕ} (I₀ : Finset (Fin n)) (e : Fin m ↪ Fin n)
    (K : Finset (Fin m)) (α : ℕ) (rest : List (Finset (Fin m) × ℕ)) :
    liftTail I₀ e ((K, α) :: rest) = (I₀ ∪ K.image e, α) :: liftTail I₀ e rest :=
  rfl

private def projTail {n m : ℕ} (e : Fin m ↪ Fin n)
    (l : List (Finset (Fin n) × ℕ)) : List (Finset (Fin m) × ℕ) :=
  l.map fun p ↦ (Finset.univ.filter fun j : Fin m ↦ e j ∈ p.1, p.2)

@[simp]
private lemma projTail_nil {n m : ℕ} (e : Fin m ↪ Fin n) :
    projTail e [] = [] :=
  rfl

@[simp]
private lemma projTail_cons {n m : ℕ} (e : Fin m ↪ Fin n)
    (I : Finset (Fin n)) (α : ℕ) (rest : List (Finset (Fin n) × ℕ)) :
    projTail e ((I, α) :: rest) =
      (Finset.univ.filter fun j : Fin m ↦ e j ∈ I, α) :: projTail e rest :=
  rfl

private lemma disjoint_image_of_image_eq_sdiff {n m : ℕ} {I₀ : Finset (Fin n)}
    {e : Fin m ↪ Fin n} (he : Finset.univ.image e = Finset.univ \ I₀) (K : Finset (Fin m)) :
    Disjoint I₀ (K.image e) := by
  refine Finset.disjoint_right.mpr fun x hx hxI₀ ↦ ?_
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
  have hmem : e j ∈ Finset.univ \ I₀ := by
    rw [← he]
    exact Finset.mem_image_of_mem e (Finset.mem_univ j)
  exact (Finset.mem_sdiff.mp hmem).2 hxI₀

private lemma projSet_liftSet {n m : ℕ} {I₀ : Finset (Fin n)} {e : Fin m ↪ Fin n}
    (he : Finset.univ.image e = Finset.univ \ I₀) (K : Finset (Fin m)) :
    (Finset.univ.filter fun j : Fin m ↦ e j ∈ I₀ ∪ K.image e) = K := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro (hjI₀ | ⟨a, haK, haje⟩)
    · have hmem : e j ∈ Finset.univ \ I₀ := by
        rw [← he]
        exact Finset.mem_image_of_mem e (Finset.mem_univ j)
      exact absurd hjI₀ (Finset.mem_sdiff.mp hmem).2
    · exact e.injective haje ▸ haK
  · intro hjK
    exact Or.inr ⟨j, hjK, rfl⟩

private lemma liftSet_projSet {n m : ℕ} {I₀ I : Finset (Fin n)} {e : Fin m ↪ Fin n}
    (he : Finset.univ.image e = Finset.univ \ I₀) (hsub : I₀ ⊆ I) :
    I₀ ∪ (Finset.univ.filter fun j : Fin m ↦ e j ∈ I).image e = I := by
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hxI₀ | ⟨j, hjI, rfl⟩)
    · exact hsub hxI₀
    · exact hjI
  · intro hxI
    by_cases hxI₀ : x ∈ I₀
    · exact Or.inl hxI₀
    · have hx_compl : x ∈ Finset.univ.image e := by
        rw [he]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxI₀⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx_compl
      exact Or.inr ⟨j, hxI, rfl⟩

private lemma validTail_liftTail_iff {n m : ℕ} {I₀ : Finset (Fin n)} {e : Fin m ↪ Fin n}
    (he : Finset.univ.image e = Finset.univ \ I₀) :
    ∀ (P : Finset (Fin m)) (l : List (Finset (Fin m) × ℕ)),
      GaiffiMonomial.ValidTail (I₀ ∪ P.image e) (liftTail I₀ e l) ↔
        GaiffiMonomial.ValidTail P l
  | P, [] => Iff.rfl
  | P, (K, α) :: rest => by
    simp only [liftTail_cons, GaiffiMonomial.validTail_cons]
    have hcard_P : (I₀ ∪ P.image e).card = I₀.card + P.card := by
      rw [Finset.card_union_of_disjoint (disjoint_image_of_image_eq_sdiff he P),
        Finset.card_image_of_injective _ e.injective]
    have hcard_K : (I₀ ∪ K.image e).card = I₀.card + K.card := by
      rw [Finset.card_union_of_disjoint (disjoint_image_of_image_eq_sdiff he K),
        Finset.card_image_of_injective _ e.injective]
    have hssub : I₀ ∪ P.image e ⊂ I₀ ∪ K.image e ↔ P ⊂ K := by
      rw [Finset.ssubset_iff_subset_ne, Finset.ssubset_iff_subset_ne]
      constructor
      · rintro ⟨hsub, hne⟩
        refine ⟨fun j hj ↦ ?_, fun heq ↦ hne (heq ▸ rfl)⟩
        have hmem : e j ∈ I₀ ∪ K.image e :=
          hsub (Finset.mem_union_right _ (Finset.mem_image_of_mem e hj))
        rw [← projSet_liftSet he K]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩
      · rintro ⟨hsub, hne⟩
        refine ⟨Finset.union_subset_union Finset.Subset.rfl (Finset.image_subset_image hsub), ?_⟩
        intro heq
        apply hne
        rw [← projSet_liftSet he P, ← projSet_liftSet he K, heq]
    have hdiff : (I₀ ∪ K.image e).card - (I₀ ∪ P.image e).card = K.card - P.card := by omega
    rw [hssub, hdiff, validTail_liftTail_iff he K rest]

private lemma liftTail_projTail {n m : ℕ} {I₀ : Finset (Fin n)} {e : Fin m ↪ Fin n}
    (he : Finset.univ.image e = Finset.univ \ I₀) :
    ∀ {prev : Finset (Fin n)} {l : List (Finset (Fin n) × ℕ)},
      I₀ ⊆ prev → GaiffiMonomial.ValidTail prev l → liftTail I₀ e (projTail e l) = l
  | _, [], _, _ => rfl
  | prev, (I, α) :: rest, hprev, hval => by
    rw [GaiffiMonomial.validTail_cons] at hval
    have hI₀_I : I₀ ⊆ I := hprev.trans hval.1.subset
    simp only [projTail_cons, liftTail_cons, liftSet_projSet he hI₀_I]
    exact congrArg ((I, α) :: ·) (liftTail_projTail he hI₀_I hval.2.2.2.2)

private lemma projTail_liftTail {n m : ℕ} {I₀ : Finset (Fin n)} {e : Fin m ↪ Fin n}
    (he : Finset.univ.image e = Finset.univ \ I₀) (l : List (Finset (Fin m) × ℕ)) :
    projTail e (liftTail I₀ e l) = l := by
  induction l with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨K, α⟩
    simp only [liftTail_cons, projTail_cons, projSet_liftSet he K, ih]

private def validTailEquivGaiffi {n k : ℕ} (I₀ : Finset (Fin n)) (e : Fin (k + 1) ↪ Fin n)
    (he : Finset.univ.image e = Finset.univ \ I₀) :
    {rest : List (Finset (Fin n) × ℕ) // GaiffiMonomial.ValidTail I₀ rest} ≃
      GaiffiMonomial (k + 1) k where
  toFun r :=
    ⟨projTail e r.1, by
      rw [validFactors_succ_pred_iff_validTail_empty]
      have hlift := liftTail_projTail he Finset.Subset.rfl r.2
      have hiff := validTail_liftTail_iff he ∅ (projTail e r.1)
      simp only [Finset.image_empty, Finset.union_empty, hlift] at hiff
      exact hiff.mp r.2⟩
  invFun μ :=
    ⟨liftTail I₀ e μ.factors, by
      have h0 := (validFactors_succ_pred_iff_validTail_empty k μ.factors).mp μ.valid
      have hiff := validTail_liftTail_iff he ∅ μ.factors
      simpa only [Finset.image_empty, Finset.union_empty] using hiff.mpr h0⟩
  left_inv r := Subtype.ext (liftTail_projTail he Finset.Subset.rfl r.2)
  right_inv μ := GaiffiMonomial.ext_factors (projTail_liftTail he μ.factors)

private lemma sum_snd_validTailEquivGaiffi_symm {n k : ℕ} (I₀ : Finset (Fin n))
    (e : Fin (k + 1) ↪ Fin n) (he : Finset.univ.image e = Finset.univ \ I₀)
    (μ : GaiffiMonomial (k + 1) k) :
    (((validTailEquivGaiffi I₀ e he).symm μ).1.map Prod.snd).sum = μ.deg := by
  change ((liftTail I₀ e μ.factors).map Prod.snd).sum = (μ.factors.map Prod.snd).sum
  simp [liftTail, Function.comp_def]

private def hasMinCardHead {n k : ℕ} (m : GaiffiMonomial n (k + 1)) : Bool :=
  match m.factors with
  | [] => false
  | (I₀, _) :: _ => decide (I₀.card = n - (k + 1))

/-- **Step recurrence for degreewise Gaiffi monomial counts**
(`\label{lem:wond-gaiffi-step-recurrence}`): for `k + 1 < n` and any `i : ℕ`, the number of
monomials in `GaiffiMonomial n (k + 1)` of degree `i` satisfies the exact same two-variable
recurrence as `partialPermDescentCard n (k + 1) i`. -/
theorem GaiffiMonomial.card_succ_deg_eq {n k : ℕ} (hk : k + 1 < n) (i : ℕ) :
    (Finset.univ.filter fun m : GaiffiMonomial n (k + 1) ↦ m.deg = i).card =
      (Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i).card +
        n.choose (k + 1) *
          ∑ α ∈ Finset.Ico 1 (min (n - k - 1) (i + 1)),
            (Finset.univ.filter fun m : GaiffiMonomial (k + 1) k ↦ m.deg = i - α).card := by
  by_cases htop : k + 2 = n
  · have hsum_empty : Finset.Ico 1 (min (n - k - 1) (i + 1)) = ∅ := by
      rw [Finset.Ico_eq_empty_iff]
      omega
    rw [hsum_empty, Finset.sum_empty, mul_zero, add_zero]
    have hiff_valid (l : List (Finset (Fin n) × ℕ)) :
        GaiffiMonomial.ValidFactors n (k + 1) l ↔ GaiffiMonomial.ValidFactors n k l := by
      cases l with
      | nil => exact Iff.rfl
      | cons hd rest =>
        rcases hd with ⟨I₀, α₀⟩
        simp only [GaiffiMonomial.validFactors_cons, mem_coordArrangement_iff]
        constructor <;> (rintro ⟨_, h2, h1, hlt, htail⟩; exact ⟨by omega, h2, h1, hlt, htail⟩)
    let eqv : GaiffiMonomial n (k + 1) ≃ GaiffiMonomial n k :=
      { toFun := fun m ↦ ⟨m.factors, (hiff_valid m.factors).mp m.valid⟩
        invFun := fun m ↦ ⟨m.factors, (hiff_valid m.factors).mpr m.valid⟩
        left_inv := fun _ ↦ GaiffiMonomial.ext_factors rfl
        right_inv := fun _ ↦ GaiffiMonomial.ext_factors rfl }
    refine Finset.card_equiv eqv fun m ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, h.2⟩, fun h ↦ ⟨Finset.mem_univ _, h.2⟩⟩
  · have hk2 : k + 2 ≤ n := by omega
    have hs2 : 2 ≤ n - (k + 1) := by omega
    have hpart :
        (Finset.univ.filter fun m : GaiffiMonomial n (k + 1) ↦ m.deg = i).card =
          (Finset.univ.filter fun m : GaiffiMonomial n (k + 1) ↦
              hasMinCardHead m = false ∧ m.deg = i).card +
            (Finset.univ.filter fun m : GaiffiMonomial n (k + 1) ↦
              hasMinCardHead m = true ∧ m.deg = i).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        cases hasMinCardHead m <;> simp
      · refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
        simp only [Finset.mem_filter] at hm₁ hm₂
        rw [hm₁.2.1] at hm₂
        exact Bool.false_ne_true hm₂.2.1
    rw [hpart]
    congr 1
    · refine Finset.card_bij
        (fun m hm ↦ (⟨m.factors, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          have hv := m.valid
          cases hf : m.factors with
          | nil => trivial
          | cons hd rest =>
            rcases hd with ⟨I₀, α₀⟩
            rw [hf, GaiffiMonomial.validFactors_cons, mem_coordArrangement_iff] at hv
            rw [GaiffiMonomial.validFactors_cons, mem_coordArrangement_iff]
            have hne : I₀.card ≠ n - (k + 1) := by
              simpa [hasMinCardHead, hf] using hm.1
            exact ⟨by omega, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩⟩ : GaiffiMonomial n k))
        (fun m hm ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
          exact hm.2)
        (fun m₁ _ m₂ _ heq ↦
          GaiffiMonomial.ext_factors (congrArg (GaiffiMonomial.factors (n := n) (k := k)) heq))
        (fun m hm ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      have hv' : GaiffiMonomial.ValidFactors n (k + 1) m.factors := by
        have hv := m.valid
        cases hf : m.factors with
        | nil => trivial
        | cons hd rest =>
          rcases hd with ⟨I₀, α₀⟩
          rw [hf, GaiffiMonomial.validFactors_cons] at hv
          rw [GaiffiMonomial.validFactors_cons]
          exact ⟨coordArrangement_mono (Nat.le_succ k) hv.1, hv.2⟩
      let m' : GaiffiMonomial n (k + 1) := ⟨m.factors, hv'⟩
      have hfalse : hasMinCardHead m' = false := by
        cases hf : m.factors with
        | nil => simp [m', hasMinCardHead, hf]
        | cons hd rest =>
          rcases hd with ⟨I₀, α₀⟩
          have hv := m.valid
          rw [hf, GaiffiMonomial.validFactors_cons, mem_coordArrangement_iff] at hv
          have hne : I₀.card ≠ n - (k + 1) := by omega
          simp [m', hasMinCardHead, hf, hne]
      exact ⟨m', by simp [hfalse, m', GaiffiMonomial.deg_def, ← hm], GaiffiMonomial.ext_factors rfl⟩
    · let Target :=
        Σ (_ : (Finset.univ : Finset (Fin n)).powersetCard (k + 1)),
          Σ (α : Finset.Ico 1 (min (n - k - 1) (i + 1))),
            {μ : GaiffiMonomial (k + 1) k // μ.deg = i - α.1}
      have hemb_img (J : (Finset.univ : Finset (Fin n)).powersetCard (k + 1)) :
          let hJ := (Finset.mem_powersetCard.mp J.2).2
          Finset.univ.image (J.1.orderEmbOfFin hJ).toEmbedding =
            Finset.univ \ (Finset.univ \ J.1) := by
        intro hJ
        have hsdiff : Finset.univ \ (Finset.univ \ J.1) = J.1 := by
          ext x
          simp
        rw [hsdiff]
        refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
        · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.orderEmbOfFin_mem J.1 hJ a
        · rw [hJ, Finset.card_image_of_injective _ (J.1.orderEmbOfFin hJ).toEmbedding.injective,
            Finset.card_univ, Fintype.card_fin]
      let buildMon (x : Target) : GaiffiMonomial n (k + 1) :=
        let J := x.1
        let α := x.2.1
        let μ := x.2.2
        let I₀ : Finset (Fin n) := Finset.univ \ J.1
        let hJ := (Finset.mem_powersetCard.mp J.2).2
        let e : Fin (k + 1) ↪ Fin n := (J.1.orderEmbOfFin hJ).toEmbedding
        let rest := ((validTailEquivGaiffi I₀ e (hemb_img J)).symm μ.1).1
        have hrest : GaiffiMonomial.ValidTail I₀ rest :=
          ((validTailEquivGaiffi I₀ e (hemb_img J)).symm μ.1).2
        have hI₀_card : I₀.card = n - (k + 1) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hJ]
        have hα_mem := Finset.mem_Ico.mp α.2
        ⟨(I₀, α.1) :: rest, by
          rw [GaiffiMonomial.validFactors_cons, mem_coordArrangement_iff]
          exact ⟨by omega, by omega, hα_mem.1, by omega, hrest⟩⟩
      have hcard_target :
          (Finset.univ.filter fun m : GaiffiMonomial n (k + 1) ↦
              hasMinCardHead m = true ∧ m.deg = i).card =
            Fintype.card Target := by
        rw [← Finset.card_univ]
        symm
        refine Finset.card_bij (fun x _ ↦ buildMon x) (fun x _ ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_)
          (fun m hm ↦ ?_)
        · rcases x with ⟨J, α, μ, hμ⟩
          have hJ := (Finset.mem_powersetCard.mp J.2).2
          have hI₀_card : (Finset.univ \ J.1).card = n - (k + 1) := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, hJ]
          have hα := Finset.mem_Ico.mp α.2
          have hhead : hasMinCardHead (buildMon ⟨J, ⟨α, ⟨μ, hμ⟩⟩⟩) = true := by
            simp [buildMon, hasMinCardHead, hI₀_card]
          have hdeg : (buildMon ⟨J, ⟨α, ⟨μ, hμ⟩⟩⟩).deg = i := by
            rw [GaiffiMonomial.deg_def]
            dsimp only [buildMon]
            rw [List.map_cons, List.sum_cons,
              sum_snd_validTailEquivGaiffi_symm (Finset.univ \ J.1) _ (hemb_img J) μ, hμ]
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhead, hdeg⟩
        · rcases x₁ with ⟨J₁, α₁, μ₁, hμ₁⟩
          rcases x₂ with ⟨J₂, α₂, μ₂, hμ₂⟩
          have hfac := congrArg GaiffiMonomial.factors heq
          dsimp only [buildMon] at hfac
          have hhead_eq := (List.cons.inj hfac).1
          have hI₀_eq : Finset.univ \ J₁.1 = Finset.univ \ J₂.1 := (Prod.mk.inj hhead_eq).1
          have hα_eq : α₁.1 = α₂.1 := (Prod.mk.inj hhead_eq).2
          have hJ_val : J₁.1 = J₂.1 := by
            have h1 : Finset.univ \ (Finset.univ \ J₁.1) = J₁.1 := by ext a; simp
            have h2 : Finset.univ \ (Finset.univ \ J₂.1) = J₂.1 := by ext a; simp
            rw [← h1, ← h2, hI₀_eq]
          have hJ_eq : J₁ = J₂ := Subtype.ext hJ_val
          subst hJ_eq
          have hα_sub : α₁ = α₂ := Subtype.ext hα_eq
          subst hα_sub
          have hrest_eq := (List.cons.inj hfac).2
          have hμ_eq : μ₁ = μ₂ :=
            (validTailEquivGaiffi (Finset.univ \ J₁.1) _ (hemb_img J₁)).symm.injective
              (Subtype.ext hrest_eq)
          subst hμ_eq
          rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
          obtain ⟨htrue, hdeg⟩ := hm
          cases hf : m.factors with
          | nil => simp [hasMinCardHead, hf] at htrue
          | cons hd rest =>
            rcases hd with ⟨I₀, α₀⟩
            have hI₀_card : I₀.card = n - (k + 1) := by
              simpa [hasMinCardHead, hf] using htrue
            have hv := m.valid
            rw [hf, GaiffiMonomial.validFactors_cons] at hv
            obtain ⟨_, _, h1, hlt, htail⟩ := hv
            let Jset : Finset (Fin n) := Finset.univ \ I₀
            have hJ_card : Jset.card = k + 1 := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, hI₀_card]
              omega
            let J : (Finset.univ : Finset (Fin n)).powersetCard (k + 1) :=
              ⟨Jset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ_card⟩⟩
            have hI₀_recover : Finset.univ \ J.1 = I₀ := by
              ext a; simp [J, Jset]
            have hdeg_sum : α₀ + (rest.map Prod.snd).sum = i := by
              simpa [GaiffiMonomial.deg_def, hf] using hdeg
            have hα_mem : α₀ ∈ Finset.Ico 1 (min (n - k - 1) (i + 1)) := by
              rw [Finset.mem_Ico]
              omega
            let e : Fin (k + 1) ↪ Fin n := (J.1.orderEmbOfFin hJ_card).toEmbedding
            have htail' : GaiffiMonomial.ValidTail (Finset.univ \ J.1) rest :=
              hI₀_recover.symm ▸ htail
            let μ : GaiffiMonomial (k + 1) k :=
              validTailEquivGaiffi (Finset.univ \ J.1) e (hemb_img J) ⟨rest, htail'⟩
            have hsymm :
                ((validTailEquivGaiffi (Finset.univ \ J.1) e (hemb_img J)).symm μ).1 = rest :=
              congrArg Subtype.val
                ((validTailEquivGaiffi (Finset.univ \ J.1) e (hemb_img J)).symm_apply_apply
                  ⟨rest, htail'⟩)
            have hμ_deg : μ.deg = i - α₀ := by
              have hsum := sum_snd_validTailEquivGaiffi_symm (Finset.univ \ J.1) e (hemb_img J) μ
              rw [hsymm] at hsum
              omega
            refine ⟨⟨J, ⟨⟨α₀, hα_mem⟩, ⟨μ, hμ_deg⟩⟩⟩, Finset.mem_univ _, ?_⟩
            apply GaiffiMonomial.ext_factors
            change (Finset.univ \ J.1, α₀) ::
              ((validTailEquivGaiffi (Finset.univ \ J.1) e (hemb_img J)).symm μ).1 = m.factors
            rw [hsymm, hI₀_recover, hf]
      rw [hcard_target]
      simp only [Target, Fintype.card_sigma, Finset.sum_const, smul_eq_mul, Finset.card_univ,
        Fintype.card_coe, Finset.card_powersetCard, Fintype.card_fin]
      congr 1
      rw [← Finset.sum_coe_sort (Finset.Ico 1 (min (n - k - 1) (i + 1)))]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Fintype.card_subtype]

end GaiffiStepRecurrence

section CombinatorialEquicardinality

/-- **Unconditional combinatorial equicardinality**
(`\label{thm:wond-combinatorial-descent-gaiffi-eq}`(i), proved under standard Lean axioms): for
every `k < n` and `i : ℕ`, `partialPermDescentCard n k i` equals the number of Gaiffi monomials in
`GaiffiMonomial n k` of degree `i`. -/
theorem partialPermDescentCard_eq_card_gaiffiMonomial {n k : ℕ} (hk : k < n) (i : ℕ) :
    partialPermDescentCard n k i =
      (Finset.univ.filter fun m : GaiffiMonomial n k ↦ m.deg = i).card := by
  induction n using Nat.strong_induction_on generalizing k i with
  | _ n ih_n =>
    induction k generalizing i with
    | zero =>
      rw [partialPermDescentCard_zero, GaiffiMonomial.card_zero_deg_eq hk]
    | succ k ih_k =>
      rw [partialPermDescentCard_succ hk i, GaiffiMonomial.card_succ_deg_eq hk i,
        ih_k (Nat.lt_of_succ_lt hk) i]
      congr 2
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      exact ih_n (k + 1) hk (Nat.lt_succ_self k) (i - α)

/-- **Unconditional rightmost-hook `lec` equicardinality**
(`\label{thm:wond-combinatorial-descent-gaiffi-eq}`(ii), proved under standard Lean axioms): for
every `k < n` and `i : ℕ`, `partialPermDescentCard n k i` equals the number of permutations
`σ : Equiv.Perm (Fin n)` with `PaperLib.Equiv.Perm.lec σ = i` and
`n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length`. -/
theorem partialPermDescentCard_eq_card_lec_rightmostHook {n k : ℕ} (hk : k < n) (i : ℕ) :
    partialPermDescentCard n k i =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        PaperLib.Equiv.Perm.lec σ = i ∧
          n - k ≤ (PaperLib.Equiv.Perm.rightmostHook σ).length).card := by
  rw [partialPermDescentCard_eq_card_gaiffiMonomial hk i, GaiffiMonomial.card_deg_eq n k i]

/-- **Unconditional nontrivial rightmost-hook `lec` equicardinality**
(`\label{thm:wond-combinatorial-descent-gaiffi-eq}`(iii), proved under standard Lean axioms): for
`k < n` and `0 < i`, `partialPermDescentCard n k i` equals the number of permutations
`σ : Equiv.Perm (Fin n)` with `PaperLib.Equiv.Perm.lec σ = i` and nontrivial rightmost hook
`PaperLib.Equiv.Perm.rightmostHook? σ = some hk_w` of length at least `n - k`. -/
theorem partialPermDescentCard_eq_card_lec_nontrivialHook {n k : ℕ} (hk : k < n) {i : ℕ}
    (hi : 0 < i) :
    partialPermDescentCard n k i =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        PaperLib.Equiv.Perm.lec σ = i ∧
          ∃ hk_w, PaperLib.Equiv.Perm.rightmostHook? σ = some hk_w ∧
            n - k ≤ hk_w.length).card := by
  rw [partialPermDescentCard_eq_card_gaiffiMonomial hk i,
    GaiffiMonomial.card_deg_eq_nontrivial n k hi]

/-- Concrete intended-domain witness at `n = 4, k = 1` (`0 < k < n - 2` nontrivial truncation,
proved under standard Lean axioms): the partial permutation descent counts and degreewise Gaiffi
monomial counts both evaluate to `(1, 5, 5, 1)` across degrees `i = 0, 1, 2, 3`. -/
theorem partialPermDescentCard_fin4_witness :
    partialPermDescentCard 4 1 0 = 1 ∧
      partialPermDescentCard 4 1 1 = 5 ∧
      partialPermDescentCard 4 1 2 = 5 ∧
      partialPermDescentCard 4 1 3 = 1 ∧
      (Finset.univ.filter fun m : GaiffiMonomial 4 1 ↦ m.deg = 1).card = 5 := by
  have hc : Nat.choose 4 1 = 4 := by decide
  have hd (i : ℕ) := partialPermDescentCard_succ (n := 4) (k := 0) (by omega) i
  have h0 : partialPermDescentCard 4 1 0 = 1 := by
    simpa [partialPermDescentCard_zero] using hd 0
  have h1 : partialPermDescentCard 4 1 1 = 5 := by
    have h := hd 1
    rw [show min (4 - 0 - 1) (1 + 1) = 2 by omega, show Finset.Ico 1 2 = {1} by decide,
      Finset.sum_singleton, hc, partialPermDescentCard_zero, partialPermDescentCard_zero] at h
    simpa using h
  have h2 : partialPermDescentCard 4 1 2 = 5 := by
    have h := hd 2
    rw [show min (4 - 0 - 1) (2 + 1) = 3 by omega, show Finset.Ico 1 3 = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hc, partialPermDescentCard_zero,
      partialPermDescentCard_zero, partialPermDescentCard_zero] at h
    simpa using h
  have h3 : partialPermDescentCard 4 1 3 = 1 := by
    have h := hd 3
    rw [show min (4 - 0 - 1) (3 + 1) = 3 by omega, show Finset.Ico 1 3 = {1, 2} by decide,
      Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hc, partialPermDescentCard_zero,
      partialPermDescentCard_zero, partialPermDescentCard_zero] at h
    simpa using h
  have hg1 : (Finset.univ.filter fun m : GaiffiMonomial 4 1 ↦ m.deg = 1).card = 5 := by
    rw [← partialPermDescentCard_eq_card_gaiffiMonomial (by omega : 1 < 4) 1, h1]
  exact ⟨h0, h1, h2, h3, hg1⟩

end CombinatorialEquicardinality

end AlgebraicGeometry
