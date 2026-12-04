module

public import PaperLib.Order.BooleanAlgebra.Charges

import PaperLib.Order.BooleanAlgebra.Atomic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Product Charges on Boolean Algebras

This module constructs finitely additive product probability charges for Boolean-independent
homomorphisms into a common ambient Boolean algebra:

- `BooleanAlgebra.Charge.exists_prod_charge`: given bounded lattice homomorphisms
  `f : BoundedLatticeHom α γ` and `g : BoundedLatticeHom β γ` satisfying Boolean independence
  (`f a ⊓ g b = ⊥ → a = ⊥ ∨ b = ⊥`), any two probability charges `μ₁ : Charge α` and
  `μ₂ : Charge β` admit a probability charge `ω : Charge γ` with `ω (f a ⊓ g b) = μ₁ a * μ₂ b`
  for all `a : α` and `b : β`.
- Nontrivial positive and sharpness witnesses on `Set (Fin 2 × Fin 2)` and `Set (Fin 2)`.

## Main declarations

- `BooleanAlgebra.Charge.exists_prod_charge`: existence of finitely additive product charges for
  Boolean-independent bounded lattice homomorphisms.
-/

@[expose] public section

namespace BooleanAlgebra

namespace Charge

section Product

variable {α β γ : Type*} [BooleanAlgebra α] [BooleanAlgebra β] [BooleanAlgebra γ]

private noncomputable def prodStoneInd {δ : Type*} [BooleanAlgebra δ] (a : δ) :
    StoneSpectrum δ → ℝ :=
  fun U ↦ by classical exact if a ∈ U then 1 else 0

private lemma prodStoneInd_bot {δ : Type*} [BooleanAlgebra δ] :
    prodStoneInd (⊥ : δ) = 0 := by
  ext U; classical simp [prodStoneInd]

private lemma prodStoneInd_top {δ : Type*} [BooleanAlgebra δ] :
    prodStoneInd (⊤ : δ) = fun _ ↦ 1 := by
  ext U; classical simp [prodStoneInd]

private lemma prodStoneInd_sup_disjoint {δ : Type*} [BooleanAlgebra δ] {a b : δ}
    (h : Disjoint a b) :
    prodStoneInd (a ⊔ b) = prodStoneInd a + prodStoneInd b := by
  ext U; classical
  simp only [prodStoneInd, Pi.add_apply]
  by_cases ha : a ∈ U
  · have hb : b ∉ U := fun hb ↦
      StoneSpectrum.bot_notMem U
        ((disjoint_iff.mp h) ▸ StoneSpectrum.inf_mem_iff.mpr ⟨ha, hb⟩)
    simp [ha, hb, U.mem_of_le le_sup_left ha]
  · by_cases hb : b ∈ U
    · simp [ha, hb, U.mem_of_le le_sup_right hb]
    · have hab : a ⊔ b ∉ U := fun hsup ↦ (U.sup_mem_iff.mp hsup).elim ha hb
      simp [ha, hb, hab]

private lemma prodStoneInd_finset_sup_disjoint {δ ι : Type*} [BooleanAlgebra δ]
    (s : Finset ι) (g : ι → δ) (hdisj : (s : Set ι).PairwiseDisjoint g) :
    prodStoneInd (s.sup g) = ∑ i ∈ s, prodStoneInd (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prodStoneInd_bot]
  | insert i₀ s hi₀ ih =>
    have hdisj_i₀ : Disjoint (g i₀) (s.sup g) := Finset.disjoint_sup_right.mpr fun j hj ↦
      hdisj (Finset.mem_insert_self i₀ s) (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj hi₀).symm
    rw [Finset.sup_insert, prodStoneInd_sup_disjoint hdisj_i₀, Finset.sum_insert hi₀,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert i₀ s)))]

private lemma prod_exists_mem_stoneSpectrum_of_ne_bot {δ : Type*} [BooleanAlgebra δ]
    {a : δ} (ha : a ≠ ⊥) : ∃ U : StoneSpectrum δ, a ∈ U := by
  by_contra h; push Not at h
  have hsub : StoneSpectrum.basicSet a = StoneSpectrum.basicSet (⊥ : δ) := by
    ext U; simp only [StoneSpectrum.mem_basicSet, StoneSpectrum.bot_notMem, iff_false]; exact h U
  exact ha (StoneSpectrum.setEmbedding_injective hsub)

private lemma prod_sup_fin2_compl {δ : Type*} [BooleanAlgebra δ] (a : δ) :
    (Finset.univ : Finset (Fin 2)).sup ![a, aᶜ] = ⊤ := by
  refine le_antisymm _root_.le_top ?_
  calc (⊤ : δ) = a ⊔ aᶜ := sup_compl_eq_top.symm
    _ ≤ Finset.univ.sup ![a, aᶜ] :=
      sup_le (Finset.le_sup (f := ![a, aᶜ]) (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_sup (f := ![a, aᶜ]) (Finset.mem_univ (1 : Fin 2)))

private noncomputable def prodTopSpan (δ : Type*) [BooleanAlgebra δ] :
    Submodule ℝ (StoneSpectrum δ → ℝ) :=
  Submodule.span ℝ (Set.range (prodStoneInd (δ := δ)))

private lemma prod_exists_le_const_of_mem_topSpan {δ : Type*} [BooleanAlgebra δ]
    {f : StoneSpectrum δ → ℝ} (hf : f ∈ prodTopSpan δ) :
    ∃ M : ℝ, ∀ U : StoneSpectrum δ, f U ≤ M := by
  classical
  rw [prodTopSpan, Finsupp.mem_span_range_iff_exists_finsupp] at hf
  rcases hf with ⟨coeff, rfl⟩
  refine ⟨∑ c ∈ coeff.support, |coeff c|, fun U ↦ ?_⟩
  change (coeff.sum fun c r ↦ r • prodStoneInd c) U ≤ _
  rw [Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, prodStoneInd]
  split_ifs
  · rw [mul_one]; exact le_abs_self (coeff c)
  · rw [mul_zero]; exact abs_nonneg (coeff c)

private lemma prodStoneInd_rect_refine
    (f : BoundedLatticeHom α γ) (g : BoundedLatticeHom β γ)
    {n m : ℕ} (p : Fin n → α) (q : Fin m → β)
    (hp_d : Pairwise (Function.onFun Disjoint p)) (hp_s : Finset.univ.sup p = ⊤)
    (hq_d : Pairwise (Function.onFun Disjoint q)) (hq_s : Finset.univ.sup q = ⊤)
    (a : α) (b : β) :
    prodStoneInd (f a ⊓ g b) =
      ∑ i : Fin n, ∑ j : Fin m, prodStoneInd (f (a ⊓ p i) ⊓ g (b ⊓ q j)) := by
  have ha : a = Finset.univ.sup fun i : Fin n ↦ a ⊓ p i := by
    rw [← Finset.sup_inf_distrib_left, hp_s, inf_top_eq]
  have hb : b = Finset.univ.sup fun j : Fin m ↦ b ⊓ q j := by
    rw [← Finset.sup_inf_distrib_left, hq_s, inf_top_eq]
  have hsup : f a ⊓ g b = (Finset.univ ×ˢ Finset.univ).sup fun ij : Fin n × Fin m ↦
      f (a ⊓ p ij.1) ⊓ g (b ⊓ q ij.2) := by
    conv_lhs => rw [ha, hb, map_finset_sup, map_finset_sup]
    apply le_antisymm
    · rw [Finset.sup_inf_distrib_right]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [Finset.sup_inf_distrib_left]
      exact Finset.sup_le fun j _ ↦ Finset.le_sup
        (f := fun ij : Fin n × Fin m ↦ f (a ⊓ p ij.1) ⊓ g (b ⊓ q ij.2)) (Finset.mem_univ (i, j))
    · exact Finset.sup_le fun ij _ ↦
        inf_le_inf (Finset.le_sup (f := fun i ↦ f (a ⊓ p i)) (Finset.mem_univ _))
          (Finset.le_sup (f := fun j ↦ g (b ⊓ q j)) (Finset.mem_univ _))
  rw [hsup, prodStoneInd_finset_sup_disjoint _ _ fun ij₁ _ ij₂ _ hne ↦ by
    change Disjoint _ _
    by_cases h1 : ij₁.1 = ij₂.1
    · have hd : Disjoint (g (b ⊓ q ij₁.2)) (g (b ⊓ q ij₂.2)) := by
        rw [disjoint_iff, ← map_inf,
          disjoint_iff.mp ((hq_d fun h2 ↦ hne (Prod.ext h1 h2)).mono inf_le_right inf_le_right),
          BotHomClass.map_bot]
      exact hd.mono inf_le_right inf_le_right
    · have hd : Disjoint (f (a ⊓ p ij₁.1)) (f (a ⊓ p ij₂.1)) := by
        rw [disjoint_iff, ← map_inf,
          disjoint_iff.mp ((hp_d h1).mono inf_le_right inf_le_right), BotHomClass.map_bot]
      exact hd.mono inf_le_left inf_le_left, Finset.sum_product]

/-- **Product Charge Existence**: given Boolean-independent bounded lattice homomorphisms
`f : BoundedLatticeHom α γ` and `g : BoundedLatticeHom β γ` (`f a ⊓ g b = ⊥ → a = ⊥ ∨ b = ⊥`),
any two probability charges `μ₁ : Charge α` and `μ₂ : Charge β` admit a product probability charge
`ω : Charge γ` satisfying `ω (f a ⊓ g b) = μ₁ a * μ₂ b` for all `a : α` and `b : β`. -/
theorem exists_prod_charge
    (f : BoundedLatticeHom α γ) (g : BoundedLatticeHom β γ)
    (hind : ∀ (a : α) (b : β), f a ⊓ g b = ⊥ → a = ⊥ ∨ b = ⊥)
    (μ₁ : Charge α) (μ₂ : Charge β) (hμ₁ : μ₁.IsProb) (hμ₂ : μ₂.IsProb) :
    ∃ ω : Charge γ, ω.IsProb ∧ ∀ (a : α) (b : β), ω (f a ⊓ g b) = μ₁ a * μ₂ b := by
  classical
  let E := prodTopSpan γ
  let rectInd : α × β → E := fun ab ↦
    ⟨prodStoneInd (f ab.1 ⊓ g ab.2), Submodule.subset_span ⟨f ab.1 ⊓ g ab.2, rfl⟩⟩
  let P : Submodule ℝ E := Submodule.span ℝ (Set.range rectInd)
  have hprod_repr : ∀ u ∈ P, ∃ (n m : ℕ) (p : Fin n → α) (q : Fin m → β) (c : Fin n → Fin m → ℝ),
      Pairwise (Function.onFun Disjoint p) ∧ Finset.univ.sup p = ⊤ ∧
      Pairwise (Function.onFun Disjoint q) ∧ Finset.univ.sup q = ⊤ ∧
      u.1 = ∑ i : Fin n, ∑ j : Fin m, c i j • prodStoneInd (f (p i) ⊓ g (q j)) := by
    intro u hu
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hu
    rcases hu with ⟨coeff, hcoeff⟩
    let SA : Finset α := coeff.support.image Prod.fst
    let SB : Finset β := coeff.support.image Prod.snd
    let n₀ := SA.card; let m₀ := SB.card
    let eA : Fin n₀ ≃ SA := (Fintype.equivFinOfCardEq (Fintype.card_coe SA)).symm
    let eB : Fin m₀ ≃ SB := (Fintype.equivFinOfCardEq (Fintype.card_coe SB)).symm
    let xA : Fin n₀ → α := fun i ↦ (eA i).1; let xB : Fin m₀ → β := fun j ↦ (eB j).1
    let eqvA : Fin (2 ^ n₀) ≃ (Fin n₀ → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
    let eqvB : Fin (2 ^ m₀) ≃ (Fin m₀ → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
    let p : Fin (2 ^ n₀) → α := fun i ↦ BooleanAlgebra.minterm xA (eqvA i)
    let q : Fin (2 ^ m₀) → β := fun j ↦ BooleanAlgebra.minterm xB (eqvB j)
    have hp_d : Pairwise (Function.onFun Disjoint p) := fun i₁ i₂ h ↦
      BooleanAlgebra.disjoint_minterm_of_ne xA (fun h' ↦ h (eqvA.injective h'))
    have hq_d : Pairwise (Function.onFun Disjoint q) := fun j₁ j₂ h ↦
      BooleanAlgebra.disjoint_minterm_of_ne xB (fun h' ↦ h (eqvB.injective h'))
    have hp_s : Finset.univ.sup p = ⊤ := by
      rw [← BooleanAlgebra.sup_univ_minterm xA]
      exact le_antisymm
        (Finset.sup_le fun _ _ ↦ Finset.le_sup (f := BooleanAlgebra.minterm xA) (Finset.mem_univ _))
        (Finset.sup_le fun ε _ ↦ (show BooleanAlgebra.minterm xA ε = p (eqvA.symm ε) by simp [p]) ▸
          Finset.le_sup (f := p) (Finset.mem_univ _))
    have hq_s : Finset.univ.sup q = ⊤ := by
      rw [← BooleanAlgebra.sup_univ_minterm xB]
      exact le_antisymm
        (Finset.sup_le fun _ _ ↦ Finset.le_sup (f := BooleanAlgebra.minterm xB) (Finset.mem_univ _))
        (Finset.sup_le fun ε _ ↦ (show BooleanAlgebra.minterm xB ε = q (eqvB.symm ε) by simp [q]) ▸
          Finset.le_sup (f := q) (Finset.mem_univ _))
    have ha_atom : ∀ a ∈ SA, ∀ i : Fin (2 ^ n₀), a ⊓ p i = p i ∨ a ⊓ p i = ⊥ := fun a ha i ↦ by
      let idx : Fin n₀ := eA.symm ⟨a, ha⟩
      rw [show a = xA idx by simp [xA, idx]]
      cases hval : eqvA i idx
      · exact Or.inr (disjoint_compl_right.mono_right
          (BooleanAlgebra.minterm_le_compl_of_eq_false xA hval)).eq_bot
      · exact Or.inl (inf_eq_right.mpr (BooleanAlgebra.minterm_le_of_eq_true xA hval))
    have hb_atom : ∀ b ∈ SB, ∀ j : Fin (2 ^ m₀), b ⊓ q j = q j ∨ b ⊓ q j = ⊥ := fun b hb j ↦ by
      let idx : Fin m₀ := eB.symm ⟨b, hb⟩
      rw [show b = xB idx by simp [xB, idx]]
      cases hval : eqvB j idx
      · exact Or.inr (disjoint_compl_right.mono_right
          (BooleanAlgebra.minterm_le_compl_of_eq_false xB hval)).eq_bot
      · exact Or.inl (inf_eq_right.mpr (BooleanAlgebra.minterm_le_of_eq_true xB hval))
    have hrect_ind : ∀ a ∈ SA, ∀ b ∈ SB, prodStoneInd (f a ⊓ g b) =
        ∑ i : Fin (2 ^ n₀), ∑ j : Fin (2 ^ m₀),
          (if a ⊓ p i = p i ∧ b ⊓ q j = q j then (1 : ℝ) else 0) •
            prodStoneInd (f (p i) ⊓ g (q j)) := fun a ha b hb ↦ by
      rw [prodStoneInd_rect_refine f g p q hp_d hp_s hq_d hq_s a b]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rcases ha_atom a ha i with h1 | h1 <;> rcases hb_atom b hb j with h2 | h2
      · simp [h1, h2]
      · by_cases hq0 : q j = ⊥ <;> simp [h1, h2, hq0, Ne.symm, prodStoneInd_bot]
      · by_cases hp0 : p i = ⊥ <;> simp [h1, h2, hp0, Ne.symm, prodStoneInd_bot]
      · by_cases hp0 : p i = ⊥ <;> simp [h1, h2, hp0, Ne.symm, prodStoneInd_bot]
    let c : Fin (2 ^ n₀) → Fin (2 ^ m₀) → ℝ := fun i j ↦
      ∑ ab ∈ coeff.support, if ab.1 ⊓ p i = p i ∧ ab.2 ⊓ q j = q j then coeff ab else 0
    refine ⟨2 ^ n₀, 2 ^ m₀, p, q, c, hp_d, hp_s, hq_d, hq_s, ?_⟩
    have hu_eq : u.1 = ∑ ab ∈ coeff.support, coeff ab • prodStoneInd (f ab.1 ⊓ g ab.2) := by
      have := congrArg Subtype.val hcoeff.symm
      simpa [Finsupp.sum, rectInd] using this
    rw [hu_eq]
    have hstep : ∀ ab ∈ coeff.support, coeff ab • prodStoneInd (f ab.1 ⊓ g ab.2) =
        ∑ i : Fin (2 ^ n₀), ∑ j : Fin (2 ^ m₀),
          (if ab.1 ⊓ p i = p i ∧ ab.2 ⊓ q j = q j then coeff ab else 0) •
            prodStoneInd (f (p i) ⊓ g (q j)) := fun ab hab ↦ by
      rw [hrect_ind ab.1 (Finset.mem_image_of_mem _ hab) ab.2 (Finset.mem_image_of_mem _ hab),
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ by
      ext U; simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  have hprod_nonneg : ∀ {n m : ℕ} (p : Fin n → α) (q : Fin m → β) (c : Fin n → Fin m → ℝ),
      Pairwise (Function.onFun Disjoint p) → Pairwise (Function.onFun Disjoint q) →
      (∀ U : StoneSpectrum γ,
        0 ≤ (∑ i : Fin n, ∑ j : Fin m, c i j • prodStoneInd (f (p i) ⊓ g (q j))) U) →
      0 ≤ ∑ i : Fin n, ∑ j : Fin m, c i j * (μ₁ (p i) * μ₂ (q j)) := by
    intro n m p q c hp_d hq_d hpt
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    by_cases hbot : f (p i) ⊓ g (q j) = ⊥
    · rcases hind (p i) (q j) hbot with hp0 | hq0
      · simp [hp0]
      · simp [hq0]
    · obtain ⟨U, hU⟩ := prod_exists_mem_stoneSpectrum_of_ne_bot hbot
      have hU_val :
          (∑ i' : Fin n, ∑ j' : Fin m, c i' j' • prodStoneInd (f (p i') ⊓ g (q j'))) U = c i j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prodStoneInd]
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [hU]
          · intro j' _ hj'
            have hnot : f (p i) ⊓ g (q j') ∉ U := fun hmem ↦ by
              have hgd : Disjoint (g (q j')) (g (q j)) := by
                rw [disjoint_iff, ← map_inf, disjoint_iff.mp (hq_d hj'), BotHomClass.map_bot]
              exact StoneSpectrum.bot_notMem U
                ((hgd.mono inf_le_right inf_le_right).eq_bot ▸
                  StoneSpectrum.inf_mem_iff.mpr ⟨hmem, hU⟩)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ j) h
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j' _ ↦ ?_
          have hnot : f (p i') ⊓ g (q j') ∉ U := fun hmem ↦ by
            have hfd : Disjoint (f (p i')) (f (p i)) := by
              rw [disjoint_iff, ← map_inf, disjoint_iff.mp (hp_d hi'), BotHomClass.map_bot]
            exact StoneSpectrum.bot_notMem U
              ((hfd.mono inf_le_left inf_le_left).eq_bot ▸
                StoneSpectrum.inf_mem_iff.mpr ⟨hmem, hU⟩)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ i) h
      exact mul_nonneg (hU_val ▸ hpt U) (mul_nonneg (μ₁.apply_nonneg _) (μ₂.apply_nonneg _))
  have hprod_refine : ∀ {n₁ m₁ n₂ m₂ : ℕ}
      (p₁ : Fin n₁ → α) (q₁ : Fin m₁ → β) (c₁ : Fin n₁ → Fin m₁ → ℝ)
      (p₂ : Fin n₂ → α) (q₂ : Fin m₂ → β) (c₂ : Fin n₂ → Fin m₂ → ℝ),
      Pairwise (Function.onFun Disjoint p₁) → Finset.univ.sup p₁ = ⊤ →
      Pairwise (Function.onFun Disjoint q₁) → Finset.univ.sup q₁ = ⊤ →
      Pairwise (Function.onFun Disjoint p₂) → Finset.univ.sup p₂ = ⊤ →
      Pairwise (Function.onFun Disjoint q₂) → Finset.univ.sup q₂ = ⊤ →
      ∃ (P' : Fin (n₁ * n₂) → α) (Q' : Fin (m₁ * m₂) → β)
        (d₁ d₂ : Fin (n₁ * n₂) → Fin (m₁ * m₂) → ℝ),
        Pairwise (Function.onFun Disjoint P') ∧ Finset.univ.sup P' = ⊤ ∧
        Pairwise (Function.onFun Disjoint Q') ∧ Finset.univ.sup Q' = ⊤ ∧
        (∑ i, ∑ j, c₁ i j • prodStoneInd (f (p₁ i) ⊓ g (q₁ j))) =
          ∑ r, ∑ s, d₁ r s • prodStoneInd (f (P' r) ⊓ g (Q' s)) ∧
        (∑ i, ∑ j, c₂ i j • prodStoneInd (f (p₂ i) ⊓ g (q₂ j))) =
          ∑ r, ∑ s, d₂ r s • prodStoneInd (f (P' r) ⊓ g (Q' s)) ∧
        (∑ i, ∑ j, c₁ i j * (μ₁ (p₁ i) * μ₂ (q₁ j))) =
          ∑ r, ∑ s, d₁ r s * (μ₁ (P' r) * μ₂ (Q' s)) ∧
        (∑ i, ∑ j, c₂ i j * (μ₁ (p₂ i) * μ₂ (q₂ j))) =
          ∑ r, ∑ s, d₂ r s * (μ₁ (P' r) * μ₂ (Q' s)) := by
    intro n₁ m₁ n₂ m₂ p₁ q₁ c₁ p₂ q₂ c₂ hp₁d hp₁s hq₁d hq₁s hp₂d hp₂s hq₂d hq₂s
    let eP : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
    let eQ : Fin (m₁ * m₂) ≃ Fin m₁ × Fin m₂ := finProdFinEquiv.symm
    let P' : Fin (n₁ * n₂) → α := fun r ↦ p₁ (eP r).1 ⊓ p₂ (eP r).2
    let Q' : Fin (m₁ * m₂) → β := fun s ↦ q₁ (eQ s).1 ⊓ q₂ (eQ s).2
    let d₁ : Fin (n₁ * n₂) → Fin (m₁ * m₂) → ℝ := fun r s ↦ c₁ (eP r).1 (eQ s).1
    let d₂ : Fin (n₁ * n₂) → Fin (m₁ * m₂) → ℝ := fun r s ↦ c₂ (eP r).2 (eQ s).2
    have hP'_d : Pairwise (Function.onFun Disjoint P') := fun r₁ r₂ hne ↦ by
      have hne' : eP r₁ ≠ eP r₂ := fun h ↦ hne (eP.injective h)
      by_cases h1 : (eP r₁).1 = (eP r₂).1
      · exact (hp₂d fun h2 ↦ hne' (Prod.ext h1 h2)).mono inf_le_right inf_le_right
      · exact (hp₁d h1).mono inf_le_left inf_le_left
    have hQ'_d : Pairwise (Function.onFun Disjoint Q') := fun s₁ s₂ hne ↦ by
      have hne' : eQ s₁ ≠ eQ s₂ := fun h ↦ hne (eQ.injective h)
      by_cases h1 : (eQ s₁).1 = (eQ s₂).1
      · exact (hq₂d fun h2 ↦ hne' (Prod.ext h1 h2)).mono inf_le_right inf_le_right
      · exact (hq₁d h1).mono inf_le_left inf_le_left
    have hP'_s : Finset.univ.sup P' = ⊤ := by
      refine le_antisymm _root_.le_top ?_; rw [← hp₁s]
      refine Finset.sup_le fun i₁ _ ↦ ?_
      rw [show p₁ i₁ = Finset.univ.sup fun i₂ ↦ p₁ i₁ ⊓ p₂ i₂ from by
        rw [← Finset.sup_inf_distrib_left, hp₂s, inf_top_eq]]
      exact Finset.sup_le fun i₂ _ ↦
        (show P' (eP.symm (i₁, i₂)) = p₁ i₁ ⊓ p₂ i₂ by simp only [P', Equiv.apply_symm_apply]) ▸
          Finset.le_sup (f := P') (Finset.mem_univ _)
    have hQ'_s : Finset.univ.sup Q' = ⊤ := by
      refine le_antisymm _root_.le_top ?_; rw [← hq₁s]
      refine Finset.sup_le fun j₁ _ ↦ ?_
      rw [show q₁ j₁ = Finset.univ.sup fun j₂ ↦ q₁ j₁ ⊓ q₂ j₂ from by
        rw [← Finset.sup_inf_distrib_left, hq₂s, inf_top_eq]]
      exact Finset.sup_le fun j₂ _ ↦
        (show Q' (eQ.symm (j₁, j₂)) = q₁ j₁ ⊓ q₂ j₂ by simp only [Q', Equiv.apply_symm_apply]) ▸
          Finset.le_sup (f := Q') (Finset.mem_univ _)
    have hμ₁_p₁ : ∀ i₁, μ₁ (p₁ i₁) = ∑ i₂, μ₁ (p₁ i₁ ⊓ p₂ i₂) := fun i₁ ↦ by
      conv_lhs => rw [show p₁ i₁ = Finset.univ.sup fun i₂ ↦ p₁ i₁ ⊓ p₂ i₂ from by
        rw [← Finset.sup_inf_distrib_left, hp₂s, inf_top_eq]]
      exact μ₁.map_finset_sup_disjoint _ _ fun a _ b _ h ↦ (hp₂d h).mono inf_le_right inf_le_right
    have hμ₂_q₁ : ∀ j₁, μ₂ (q₁ j₁) = ∑ j₂, μ₂ (q₁ j₁ ⊓ q₂ j₂) := fun j₁ ↦ by
      conv_lhs => rw [show q₁ j₁ = Finset.univ.sup fun j₂ ↦ q₁ j₁ ⊓ q₂ j₂ from by
        rw [← Finset.sup_inf_distrib_left, hq₂s, inf_top_eq]]
      exact μ₂.map_finset_sup_disjoint _ _ fun a _ b _ h ↦ (hq₂d h).mono inf_le_right inf_le_right
    have hμ₁_p₂ : ∀ i₂, μ₁ (p₂ i₂) = ∑ i₁, μ₁ (p₁ i₁ ⊓ p₂ i₂) := fun i₂ ↦ by
      conv_lhs => rw [show p₂ i₂ = Finset.univ.sup fun i₁ ↦ p₁ i₁ ⊓ p₂ i₂ from by
        rw [← Finset.sup_inf_distrib_right, hp₁s, top_inf_eq]]
      exact μ₁.map_finset_sup_disjoint _ _ fun a _ b _ h ↦ (hp₁d h).mono inf_le_left inf_le_left
    have hμ₂_q₂ : ∀ j₂, μ₂ (q₂ j₂) = ∑ j₁, μ₂ (q₁ j₁ ⊓ q₂ j₂) := fun j₂ ↦ by
      conv_lhs => rw [show q₂ j₂ = Finset.univ.sup fun j₁ ↦ q₁ j₁ ⊓ q₂ j₂ from by
        rw [← Finset.sup_inf_distrib_right, hq₁s, top_inf_eq]]
      exact μ₂.map_finset_sup_disjoint _ _ fun a _ b _ h ↦ (hq₁d h).mono inf_le_left inf_le_left
    refine ⟨P', Q', d₁, d₂, hP'_d, hP'_s, hQ'_d, hQ'_s, ?_, ?_, ?_, ?_⟩
    · have h1 : ∀ i₁ j₁, c₁ i₁ j₁ • prodStoneInd (f (p₁ i₁) ⊓ g (q₁ j₁)) =
          ∑ i₂, ∑ j₂, c₁ i₁ j₁ • prodStoneInd (f (p₁ i₁ ⊓ p₂ i₂) ⊓ g (q₁ j₁ ⊓ q₂ j₂)) :=
          fun i₁ j₁ ↦ by
        rw [prodStoneInd_rect_refine f g p₂ q₂ hp₂d hp₂s hq₂d hq₂s, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.smul_sum
      have hRHS : ∑ r, ∑ s, d₁ r s • prodStoneInd (f (P' r) ⊓ g (Q' s)) =
          ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂,
            c₁ i₁ j₁ • prodStoneInd (f (p₁ i₁ ⊓ p₂ i₂) ⊓ g (q₁ j₁ ⊓ q₂ j₂)) := by
        rw [Equiv.sum_comp eP (fun i : Fin n₁ × Fin n₂ ↦
          ∑ s, c₁ i.1 (eQ s).1 • prodStoneInd (f (p₁ i.1 ⊓ p₂ i.2) ⊓ g (Q' s))),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [Equiv.sum_comp eQ (fun j : Fin m₁ × Fin m₂ ↦
          c₁ i₁ j.1 • prodStoneInd (f (p₁ i₁ ⊓ p₂ i₂) ⊓ g (q₁ j.1 ⊓ q₂ j.2))),
          Fintype.sum_prod_type]
      rw [hRHS]; simp_rw [h1]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_comm]
    · have h2 : ∀ i₂ j₂, c₂ i₂ j₂ • prodStoneInd (f (p₂ i₂) ⊓ g (q₂ j₂)) =
          ∑ i₁, ∑ j₁, c₂ i₂ j₂ • prodStoneInd (f (p₁ i₁ ⊓ p₂ i₂) ⊓ g (q₁ j₁ ⊓ q₂ j₂)) :=
          fun i₂ j₂ ↦ by
        rw [prodStoneInd_rect_refine f g p₁ q₁ hp₁d hp₁s hq₁d hq₁s, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun j₁ _ ↦ by
          rw [inf_comm (p₂ i₂) (p₁ i₁), inf_comm (q₂ j₂) (q₁ j₁)]
      have hRHS : ∑ r, ∑ s, d₂ r s • prodStoneInd (f (P' r) ⊓ g (Q' s)) =
          ∑ i₂, ∑ i₁, ∑ j₂, ∑ j₁,
            c₂ i₂ j₂ • prodStoneInd (f (p₁ i₁ ⊓ p₂ i₂) ⊓ g (q₁ j₁ ⊓ q₂ j₂)) := by
        rw [Equiv.sum_comp eP (fun i : Fin n₁ × Fin n₂ ↦
          ∑ s, c₂ i.2 (eQ s).2 • prodStoneInd (f (p₁ i.1 ⊓ p₂ i.2) ⊓ g (Q' s))),
          Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Equiv.sum_comp eQ (fun j : Fin m₁ × Fin m₂ ↦
          c₂ i₂ j.2 • prodStoneInd (f (p₁ i₁ ⊓ p₂ i₂) ⊓ g (q₁ j.1 ⊓ q₂ j.2))),
          Fintype.sum_prod_type_right]
      rw [hRHS]; simp_rw [h2]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_comm]
    · have hRHS : ∑ r, ∑ s, d₁ r s * (μ₁ (P' r) * μ₂ (Q' s)) =
          ∑ i₁, ∑ i₂, ∑ j₁, ∑ j₂, c₁ i₁ j₁ * (μ₁ (p₁ i₁ ⊓ p₂ i₂) * μ₂ (q₁ j₁ ⊓ q₂ j₂)) := by
        rw [Equiv.sum_comp eP (fun i : Fin n₁ × Fin n₂ ↦
          ∑ s, c₁ i.1 (eQ s).1 * (μ₁ (p₁ i.1 ⊓ p₂ i.2) * μ₂ (Q' s))), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
        rw [Equiv.sum_comp eQ (fun j : Fin m₁ × Fin m₂ ↦
          c₁ i₁ j.1 * (μ₁ (p₁ i₁ ⊓ p₂ i₂) * μ₂ (q₁ j.1 ⊓ q₂ j.2))), Fintype.sum_prod_type]
      rw [hRHS]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [hμ₁_p₁ i₁, hμ₂_q₁ j₁, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    · have hRHS : ∑ r, ∑ s, d₂ r s * (μ₁ (P' r) * μ₂ (Q' s)) =
          ∑ i₂, ∑ i₁, ∑ j₂, ∑ j₁, c₂ i₂ j₂ * (μ₁ (p₁ i₁ ⊓ p₂ i₂) * μ₂ (q₁ j₁ ⊓ q₂ j₂)) := by
        rw [Equiv.sum_comp eP (fun i : Fin n₁ × Fin n₂ ↦
          ∑ s, c₂ i.2 (eQ s).2 * (μ₁ (p₁ i.1 ⊓ p₂ i.2) * μ₂ (Q' s))),
          Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [Equiv.sum_comp eQ (fun j : Fin m₁ × Fin m₂ ↦
          c₂ i₂ j.2 * (μ₁ (p₁ i₁ ⊓ p₂ i₂) * μ₂ (q₁ j.1 ⊓ q₂ j.2))),
          Fintype.sum_prod_type_right]
      rw [hRHS]
      refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
      rw [hμ₁_p₂ i₂, hμ₂_q₂ j₂, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
  have hL_wd : ∀ u : P, ∃ r : ℝ,
      ∀ (n m : ℕ) (p : Fin n → α) (q : Fin m → β) (c : Fin n → Fin m → ℝ),
        Pairwise (Function.onFun Disjoint p) → Finset.univ.sup p = ⊤ →
        Pairwise (Function.onFun Disjoint q) → Finset.univ.sup q = ⊤ →
        u.1.1 = ∑ i : Fin n, ∑ j : Fin m, c i j • prodStoneInd (f (p i) ⊓ g (q j)) →
        r = ∑ i : Fin n, ∑ j : Fin m, c i j * (μ₁ (p i) * μ₂ (q j)) := by
    intro u
    obtain ⟨n₀, m₀, p₀, q₀, c₀, hp₀d, hp₀s, hq₀d, hq₀s, hu₀⟩ := hprod_repr u.1 u.2
    refine ⟨∑ i, ∑ j, c₀ i j * (μ₁ (p₀ i) * μ₂ (q₀ j)), fun n m p q c hpd hps hqd hqs hu ↦ ?_⟩
    obtain ⟨P', Q', d₁, d₂, hP'd, _, hQ'd, _, heq1, heq2, hs1, hs2⟩ :=
      hprod_refine p₀ q₀ c₀ p q c hp₀d hp₀s hq₀d hq₀s hpd hps hqd hqs
    have hpt12 : ∀ U, 0 ≤ (∑ r, ∑ s, (d₂ r s - d₁ r s) • prodStoneInd (f (P' r) ⊓ g (Q' s))) U :=
      fun U ↦ by
        have hsub : (∑ r, ∑ s, (d₂ r s - d₁ r s) • prodStoneInd (f (P' r) ⊓ g (Q' s))) =
            (∑ r, ∑ s, d₂ r s • prodStoneInd (f (P' r) ⊓ g (Q' s))) -
            (∑ r, ∑ s, d₁ r s • prodStoneInd (f (P' r) ⊓ g (Q' s))) := by
          simp [sub_smul, Finset.sum_sub_distrib]
        rw [hsub, ← heq1, ← heq2, ← hu₀, ← hu, sub_self]; simp
    have hpt21 : ∀ U, 0 ≤ (∑ r, ∑ s, (d₁ r s - d₂ r s) • prodStoneInd (f (P' r) ⊓ g (Q' s))) U :=
      fun U ↦ by
        have hsub : (∑ r, ∑ s, (d₁ r s - d₂ r s) • prodStoneInd (f (P' r) ⊓ g (Q' s))) =
            (∑ r, ∑ s, d₁ r s • prodStoneInd (f (P' r) ⊓ g (Q' s))) -
            (∑ r, ∑ s, d₂ r s • prodStoneInd (f (P' r) ⊓ g (Q' s))) := by
          simp [sub_smul, Finset.sum_sub_distrib]
        rw [hsub, ← heq1, ← heq2, ← hu₀, ← hu, sub_self]; simp
    have h1 := hprod_nonneg P' Q' (fun r s ↦ d₂ r s - d₁ r s) hP'd hQ'd hpt12
    have h2 := hprod_nonneg P' Q' (fun r s ↦ d₁ r s - d₂ r s) hP'd hQ'd hpt21
    simp only [sub_mul, Finset.sum_sub_distrib] at h1 h2
    rw [hs1, hs2]; linarith
  let Lval : P → ℝ := fun u ↦ Classical.choose (hL_wd u)
  have hLval_spec : ∀ (u : P) (n m : ℕ) (p : Fin n → α) (q : Fin m → β) (c : Fin n → Fin m → ℝ),
      Pairwise (Function.onFun Disjoint p) → Finset.univ.sup p = ⊤ →
      Pairwise (Function.onFun Disjoint q) → Finset.univ.sup q = ⊤ →
      u.1.1 = ∑ i : Fin n, ∑ j : Fin m, c i j • prodStoneInd (f (p i) ⊓ g (q j)) →
      Lval u = ∑ i : Fin n, ∑ j : Fin m, c i j * (μ₁ (p i) * μ₂ (q j)) :=
    fun u ↦ Classical.choose_spec (hL_wd u)
  have hLval_add : ∀ u v : P, Lval (u + v) = Lval u + Lval v := fun u v ↦ by
    obtain ⟨n₁, m₁, p₁, q₁, c₁, hp₁d, hp₁s, hq₁d, hq₁s, hu⟩ := hprod_repr u.1 u.2
    obtain ⟨n₂, m₂, p₂, q₂, c₂, hp₂d, hp₂s, hq₂d, hq₂s, hv⟩ := hprod_repr v.1 v.2
    obtain ⟨P', Q', d₁, d₂, hP'd, hP's, hQ'd, hQ's, heq1, heq2, hs1, hs2⟩ :=
      hprod_refine p₁ q₁ c₁ p₂ q₂ c₂ hp₁d hp₁s hq₁d hq₁s hp₂d hp₂s hq₂d hq₂s
    have huv : (u + v).1.1 =
        ∑ r, ∑ s, (d₁ r s + d₂ r s) • prodStoneInd (f (P' r) ⊓ g (Q' s)) := by
      change u.1.1 + v.1.1 = _; rw [hu, hv, heq1, heq2, ← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib, ← add_smul]
    rw [hLval_spec (u + v) _ _ P' Q' _ hP'd hP's hQ'd hQ's huv,
      hLval_spec u _ _ p₁ q₁ c₁ hp₁d hp₁s hq₁d hq₁s hu,
      hLval_spec v _ _ p₂ q₂ c₂ hp₂d hp₂s hq₂d hq₂s hv, hs1, hs2]
    simp_rw [add_mul, Finset.sum_add_distrib]
  have hLval_smul : ∀ (r : ℝ) (u : P), Lval (r • u) = r * Lval u := fun r u ↦ by
    obtain ⟨n, m, p, q, c, hpd, hps, hqd, hqs, hu⟩ := hprod_repr u.1 u.2
    have hru : (r • u).1.1 = ∑ i : Fin n, ∑ j : Fin m,
        (r * c i j) • prodStoneInd (f (p i) ⊓ g (q j)) := by
      change r • u.1.1 = _; rw [hu, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul]
    rw [hLval_spec (r • u) n m p q _ hpd hps hqd hqs hru,
      hLval_spec u n m p q c hpd hps hqd hqs hu, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let L_P : E →ₗ.[ℝ] ℝ :=
    { domain := P
      toFun := { toFun := Lval, map_add' := hLval_add, map_smul' := hLval_smul } }
  let s : PointedCone ℝ E :=
    { carrier := {x : E | ∀ U : StoneSpectrum γ, 0 ≤ x.1 U}
      zero_mem' := fun _ ↦ le_refl 0
      add_mem' := fun hx hy U ↦ add_nonneg (hx U) (hy U)
      smul_mem' := fun c _ hx U ↦ mul_nonneg c.2 (hx U) }
  have hnonneg : ∀ x : L_P.domain, (x : E) ∈ s → 0 ≤ L_P x := fun x hx ↦ by
    obtain ⟨n, m, p, q, c, hpd, hps, hqd, hqs, hrepr⟩ := hprod_repr x.1 x.2
    change 0 ≤ Lval x; rw [hLval_spec x n m p q c hpd hps hqd hqs hrepr]
    exact hprod_nonneg p q c hpd hqd fun U ↦ hrepr ▸ hx U
  have hdense : ∀ y : E, ∃ x : L_P.domain, (x : E) + y ∈ s := fun y ↦ by
    obtain ⟨M, hM⟩ := prod_exists_le_const_of_mem_topSpan (-y).2
    have htop_mem : rectInd (⊤, ⊤) ∈ P := Submodule.subset_span ⟨(⊤, ⊤), rfl⟩
    refine ⟨⟨M • rectInd (⊤, ⊤), Submodule.smul_mem P M htop_mem⟩, fun U ↦ ?_⟩
    have hU := hM U; change -y.1 U ≤ M at hU
    change 0 ≤ M * (rectInd (⊤, ⊤)).1 U + y.1 U
    have htop_eq : (rectInd (⊤, ⊤)).1 U = 1 := by simp [rectInd, map_top, prodStoneInd_top]
    rw [htop_eq]; linarith
  obtain ⟨G, hG_ext, hG_nonneg⟩ := riesz_extension s L_P hnonneg hdense
  let mkE : γ → E := fun c ↦ ⟨prodStoneInd c, Submodule.subset_span ⟨c, rfl⟩⟩
  have hG_rect : ∀ (a : α) (b : β), G (rectInd (a, b)) = μ₁ a * μ₂ b := fun a b ↦ by
    have hab_P : rectInd (a, b) ∈ P := Submodule.subset_span ⟨(a, b), rfl⟩
    rw [hG_ext ⟨rectInd (a, b), hab_P⟩]
    change Lval ⟨rectInd (a, b), hab_P⟩ = μ₁ a * μ₂ b
    let p : Fin 2 → α := ![a, aᶜ]; let q : Fin 2 → β := ![b, bᶜ]
    let c : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    have hpd : Pairwise (Function.onFun Disjoint p) := fun i j hne ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hne
    have hqd : Pairwise (Function.onFun Disjoint q) := fun i j hne ↦ by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hne
    have hrepr : (rectInd (a, b)).1 =
        ∑ i : Fin 2, ∑ j : Fin 2, c i j • prodStoneInd (f (p i) ⊓ g (q j)) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [rectInd, p, q, c]
    rw [hLval_spec _ 2 2 p q c hpd (prod_sup_fin2_compl a) hqd (prod_sup_fin2_compl b) hrepr,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [p, q, c]
  refine ⟨{
    toFun := fun c ↦ G (mkE c)
    map_bot' := by rw [show mkE ⊥ = 0 from Subtype.ext prodStoneInd_bot, map_zero]
    nonneg' := fun c ↦ hG_nonneg (mkE c) fun U ↦ by
      classical simp [mkE, prodStoneInd]; split_ifs <;> norm_num
    map_sup_disjoint' := fun c₁ c₂ h ↦ by
      rw [show mkE (c₁ ⊔ c₂) = mkE c₁ + mkE c₂ from Subtype.ext (prodStoneInd_sup_disjoint h),
        map_add]
  }, ?_, fun a b ↦ hG_rect a b⟩
  change G (mkE ⊤) = 1
  have htop_eq : mkE ⊤ = rectInd (⊤, ⊤) := by ext U; simp [mkE, rectInd, map_top]
  rw [htop_eq, hG_rect ⊤ ⊤, isProb_iff.mp hμ₁, isProb_iff.mp hμ₂, mul_one]

/-- Positive witness: `uniformFinTwoCharge` admits a product probability charge on
`Set (Fin 2 × Fin 2)` along the coordinate pullback homomorphisms. -/
theorem exists_nontrivial_prod_charge :
    ∃ ω : Charge (Set (Fin 2 × Fin 2)), ω.IsProb ∧
      ∀ (s t : Set (Fin 2)), ω (s ×ˢ t) = uniformFinTwoCharge s * uniformFinTwoCharge t := by
  let f : BoundedLatticeHom (Set (Fin 2)) (Set (Fin 2 × Fin 2)) :=
    { toFun := fun s ↦ Prod.fst ⁻¹' s
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }
  let g : BoundedLatticeHom (Set (Fin 2)) (Set (Fin 2 × Fin 2)) :=
    { toFun := fun t ↦ Prod.snd ⁻¹' t
      map_sup' := fun _ _ ↦ rfl
      map_inf' := fun _ _ ↦ rfl
      map_top' := rfl
      map_bot' := rfl }
  have hind : ∀ (s t : Set (Fin 2)), f s ⊓ g t = ⊥ → s = ⊥ ∨ t = ⊥ := fun s t h ↦ by
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne.1
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne.2
    have hmem : (x, y) ∈ f s ⊓ g t := ⟨hx, hy⟩
    rw [h] at hmem
    exact hmem
  obtain ⟨ω, hωp, hω⟩ := exists_prod_charge f g hind uniformFinTwoCharge uniformFinTwoCharge
    uniformFinTwoCharge_isProb uniformFinTwoCharge_isProb
  exact ⟨ω, hωp, fun s t ↦ by rw [Set.prod_eq]; exact hω s t⟩

/-- Sharpness witness: dropping Boolean independence (`f = g = id` on `Set (Fin 2)`) makes
`ω (f a ⊓ g b) = μ₁ a * μ₂ b` impossible for two distinct Dirac probability charges. -/
theorem exists_nontrivial_no_prod_charge_without_indep :
    ∃ (f g : BoundedLatticeHom (Set (Fin 2)) (Set (Fin 2))) (μ₁ μ₂ : Charge (Set (Fin 2))),
      μ₁.IsProb ∧ μ₂.IsProb ∧
      ¬ ∃ ω : Charge (Set (Fin 2)), ω.IsProb ∧ ∀ a b, ω (f a ⊓ g b) = μ₁ a * μ₂ b := by
  refine ⟨BoundedLatticeHom.id _, BoundedLatticeHom.id _,
    pointFinTwoCharge 0, pointFinTwoCharge 1,
    pointFinTwoCharge_isProb 0, pointFinTwoCharge_isProb 1, ?_⟩
  rintro ⟨ω, -, hω⟩
  have h := hω {0} {1}
  have hbot : ({0} : Set (Fin 2)) ⊓ {1} = ⊥ := by ext x; fin_cases x <;> simp
  rw [BoundedLatticeHom.id_apply, BoundedLatticeHom.id_apply, hbot, ω.map_bot,
    pointFinTwoCharge_apply, pointFinTwoCharge_apply] at h
  norm_num at h

end Product

end Charge

end BooleanAlgebra
