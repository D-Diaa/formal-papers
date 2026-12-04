module

public import PaperLib.ModelTheory.Classification.DistalTheory
public import PaperLib.ModelTheory.Classification.Nip

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.ModelTheory.Satisfiability

/-!
# Distal Complete Theories Are NIP

This module proves Simon's theorem that every distal complete first-order theory is NIP
(`PaperLib.FirstOrder.Language.Theory.IsDistal.isNIPIn`,
`PaperLib.FirstOrder.Language.Theory.IsDistal.isNIP`, and the arbitrary-finite-variable corollary
`PaperLib.FirstOrder.Language.Theory.IsDistal.isNIPIn_of_finite`) under standard Lean axioms.

## Main results

- `PaperLib.FirstOrder.Language.Theory.IsDistal.isNIPIn`: if `L.completeTheory M` is distal for a
  nonempty `L`-structure `M`, then every partitioned formula `φ : L.Formula (Fin p ⊕ Fin q)` is
  NIP in `M`.
- `PaperLib.FirstOrder.Language.Theory.IsDistal.isNIP`: if `L.completeTheory M` is distal for a
  nonempty `L`-structure `M`, then `L.completeTheory M` is NIP.
- `PaperLib.FirstOrder.Language.Theory.IsDistal.isNIPIn_of_finite`: arbitrary finite-variable-tuple
  form of `Theory.IsDistal.isNIPIn`.

## References

- P. Simon, *Distal and non-distal NIP theories*, Ann. Pure Appl. Logic 164 (2013), 294–318,
  https://doi.org/10.1016/j.apal.2012.10.015.
- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic 44, Cambridge University Press,
  2015, Chapter 9.
-/

public section

universe u v w u₁ u₂

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

/-! ### 1. Finite and Simultaneous Hypergraph Ramsey Helpers -/

section SimultaneousRamsey

private theorem ramsey_fin_asym :
    ∀ (r c : ℕ) (m : Fin c → ℕ),
      ∃ R : ℕ, ∀ f : Finset (Fin R) → Fin c,
        ∃ (col : Fin c) (H : Finset (Fin R)),
          H.card = m col ∧ ∀ s ⊆ H, s.card = r → f s = col
  | 0, c, m => by
    rcases Nat.eq_zero_or_pos c with rfl | _
    · exact ⟨0, fun f ↦ (f ∅).elim0⟩
    · refine ⟨Finset.univ.sup m, fun f ↦ ?_⟩
      let col := f ∅
      have hle : m col ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ col)
      refine ⟨col, Finset.univ.map (Fin.castLEEmb hle), by simp, fun s _ hs0 ↦ ?_⟩
      rw [Finset.card_eq_zero.mp hs0]
  | r + 1, c, m => by
    suffices hstep : ∀ (S : ℕ) (m : Fin c → ℕ), ∑ i : Fin c, m i = S →
        ∃ R : ℕ, ∀ f : Finset (Fin R) → Fin c,
          ∃ (col : Fin c) (H : Finset (Fin R)),
            H.card = m col ∧ ∀ s ⊆ H, s.card = r + 1 → f s = col from
      hstep (∑ i : Fin c, m i) m rfl
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ihS =>
      intro m hmS
      rcases Nat.eq_zero_or_pos c with rfl | _
      · exact ⟨0, fun f ↦ (f ∅).elim0⟩
      by_cases hzero : ∃ col : Fin c, m col = 0
      · obtain ⟨col, hcol⟩ := hzero
        exact ⟨0, fun _ ↦ ⟨col, ∅, by simp [hcol], fun s hs hs1 ↦ by
          rw [Finset.subset_empty.mp hs] at hs1; simp at hs1⟩⟩
      push Not at hzero
      have hm_pos : ∀ i : Fin c, 0 < m i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
      have hrec : ∀ j : Fin c, ∃ Rj : ℕ, ∀ g : Finset (Fin Rj) → Fin c,
          ∃ (col' : Fin c) (H' : Finset (Fin Rj)),
            H'.card = Function.update m j (m j - 1) col' ∧
              ∀ s ⊆ H', s.card = r + 1 → g s = col' := by
        intro j
        have hlt : ∑ i : Fin c, Function.update m j (m j - 1) i < S := by
          rw [← hmS]
          have hsum_eq : ∑ i : Fin c, Function.update m j (m j - 1) i + 1 = ∑ i : Fin c, m i := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
              ← Finset.add_sum_erase _ m (Finset.mem_univ j)]
            have hcongr : ∑ x ∈ Finset.univ.erase j, Function.update m j (m j - 1) x =
                ∑ x ∈ Finset.univ.erase j, m x :=
              Finset.sum_congr rfl fun x hx ↦
                Function.update_of_ne (Finset.mem_erase.mp hx).1 _ _
            rw [hcongr, Function.update_self]
            have := hm_pos j; omega
          omega
        exact ihS _ hlt _ rfl
      choose Rj hRj using hrec
      obtain ⟨N, hN⟩ := ramsey_fin_asym r c (fun _ ↦ Finset.univ.sup Rj)
      refine ⟨N + 1, fun f ↦ ?_⟩
      let v₀ : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      obtain ⟨col, A, hA_card, hA_mono⟩ :=
        hN (fun s ↦ f (insert v₀ (s.map Fin.castSuccEmb)))
      have hRcol_le : Rj col ≤ A.card := hA_card ▸ Finset.le_sup (Finset.mem_univ col)
      let ι : Fin (Rj col) ↪ Fin N :=
        (Fin.castLEEmb hRcol_le).trans (A.orderEmbOfFin rfl).toEmbedding
      let ι' : Fin (Rj col) ↪ Fin (N + 1) := ι.trans Fin.castSuccEmb
      obtain ⟨col', H', hH'_card, hH'_mono⟩ := hRj col (fun s ↦ f (s.map ι'))
      let H₁ : Finset (Fin (N + 1)) := H'.map ι'
      have hv₀_not_H₁ : v₀ ∉ H₁ := fun hv ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hv
        exact (ι x).isLt.ne (congrArg Fin.val hx)
      have hH₁_mono : ∀ s ⊆ H₁, s.card = r + 1 → f s = col' := by
        intro s hs hscard
        let s' : Finset (Fin (Rj col)) := H'.filter (fun x ↦ ι' x ∈ s)
        have hs_eq : s = s'.map ι' := by
          ext y; simp only [Finset.mem_map, Finset.mem_filter, s']
          exact ⟨fun hy ↦ let ⟨x, hx, hxy⟩ := Finset.mem_map.mp (hs hy); ⟨x, ⟨hx, hxy ▸ hy⟩, hxy⟩,
            fun ⟨x, ⟨_, hx⟩, hxy⟩ ↦ hxy ▸ hx⟩
        rw [hs_eq] at hscard ⊢
        rw [Finset.card_map] at hscard
        exact hH'_mono s' (Finset.filter_subset _ _) hscard
      by_cases hcc : col' = col
      · rw [hcc] at hH'_card hH₁_mono
        refine ⟨col, insert v₀ H₁, ?_, fun s hs hscard ↦ ?_⟩
        · rw [Finset.card_insert_of_notMem hv₀_not_H₁, Finset.card_map, hH'_card,
            Function.update_self]
          have := hm_pos col; omega
        · by_cases hv : v₀ ∈ s
          · let t : Finset (Fin (N + 1)) := s.erase v₀
            have ht_sub : t ⊆ H₁ := fun y hy ↦ (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase
              hy))).resolve_left (Finset.ne_of_mem_erase hy)
            let t₀ : Finset (Fin N) := A.filter (fun z ↦ Fin.castSuccEmb z ∈ t)
            have ht_eq : t = t₀.map Fin.castSuccEmb := by
              ext y; simp only [Finset.mem_map, Finset.mem_filter, t₀]
              exact ⟨fun hy ↦ let ⟨x, _, hxy⟩ := Finset.mem_map.mp (ht_sub hy)
                  ⟨ι x, ⟨Finset.orderEmbOfFin_mem A rfl _, hxy ▸ hy⟩, hxy⟩,
                fun ⟨z, ⟨_, hz⟩, hzy⟩ ↦ hzy ▸ hz⟩
            have ht₀_card : t₀.card = r := by
              have htc : t.card = r := by
                dsimp [t]; rw [Finset.card_erase_of_mem hv, hscard]; rfl
              rwa [ht_eq, Finset.card_map] at htc
            rw [← Finset.insert_erase hv, show s.erase v₀ = t₀.map Fin.castSuccEmb from ht_eq]
            exact hA_mono t₀ (Finset.filter_subset _ _) ht₀_card
          · exact hH₁_mono s (fun y hy ↦ (Finset.mem_insert.mp (hs hy)).resolve_left
              (fun h ↦ hv (h ▸ hy))) hscard
      · refine ⟨col', H₁, ?_, hH₁_mono⟩
        rw [Finset.card_map, hH'_card, Function.update_of_ne hcc]

private theorem ramsey_fin_simul :
    ∀ (k : ℕ) (c : Fin (k + 1) → ℕ) (m : ℕ),
      ∃ R : ℕ, ∀ f : ∀ r : Fin (k + 1), Finset (Fin R) → Fin (c r),
        ∃ (H : Finset (Fin R)) (col : ∀ r : Fin (k + 1), Fin (c r)),
          H.card = m ∧ ∀ (r : Fin (k + 1)) (s : Finset (Fin R)),
            s ⊆ H → s.card = r.1 → f r s = col r
  | 0, c, m => by
    obtain ⟨R, hR⟩ := ramsey_fin_asym 0 (c 0) (fun _ ↦ m)
    refine ⟨R, fun f ↦ ?_⟩
    obtain ⟨col₀, H, hHcard, hHmono⟩ := hR (f 0)
    refine ⟨H, fun r ↦ Fin.cases col₀ (fun j ↦ j.elim0) r, hHcard, fun r s hs hscard ↦ ?_⟩
    obtain rfl : r = 0 := Fin.eq_zero r
    exact hHmono s hs hscard
  | k + 1, c, m => by
    obtain ⟨R₁, hR₁⟩ := ramsey_fin_asym (k + 1) (c (Fin.last (k + 1))) (fun _ ↦ m)
    obtain ⟨R, hR⟩ := ramsey_fin_simul k (fun r ↦ c r.castSucc) R₁
    refine ⟨R, fun f ↦ ?_⟩
    obtain ⟨H₁, col₁, hH₁card, hH₁mono⟩ := hR (fun r s ↦ f r.castSucc s)
    let e : Fin R₁ ↪o Fin R := H₁.orderEmbOfFin hH₁card
    obtain ⟨colLast, H₂, hH₂card, hH₂mono⟩ :=
      hR₁ (fun s ↦ f (Fin.last (k + 1)) (s.map e.toEmbedding))
    refine ⟨H₂.map e.toEmbedding, Fin.lastCases colLast col₁,
      by rw [Finset.card_map, hH₂card], fun r s hs hscard ↦ ?_⟩
    have hHsub : H₂.map e.toEmbedding ⊆ H₁ := fun x hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact Finset.orderEmbOfFin_mem H₁ hH₁card y
    refine Fin.lastCases
      (motive := fun r ↦ ∀ s ⊆ H₂.map e.toEmbedding, s.card = r.1 →
        f r s = Fin.lastCases colLast col₁ r) ?_ ?_ r s hs hscard
    · intro s hs hscard
      let s' : Finset (Fin R₁) := H₂.filter (fun y ↦ e y ∈ s)
      have hs_eq : s = s'.map e.toEmbedding := by
        ext x; simp only [Finset.mem_map, Finset.mem_filter, s']
        exact ⟨fun hx ↦ let ⟨y, hy, hxy⟩ := Finset.mem_map.mp (hs hx); ⟨y, ⟨hy, hxy ▸ hx⟩, hxy⟩,
          fun ⟨y, ⟨_, hy⟩, hxy⟩ ↦ hxy ▸ hy⟩
      have hs'_card : s'.card = k + 1 := by rwa [hs_eq, Finset.card_map] at hscard
      rw [hs_eq, Fin.lastCases_last]
      exact hH₂mono s' (Finset.filter_subset _ _) hs'_card
    · intro r' s hs hscard
      rw [Fin.lastCases_castSucc]
      exact hH₁mono r' s (hs.trans hHsub) hscard

private lemma ramsey_fin_predicates {ι : Type*} (F : Finset ι) (arity : ι → ℕ) (m : ℕ) :
    ∃ R : ℕ, ∀ (P : ∀ x ∈ F, (Fin (arity x) → Fin R) → Prop),
      ∃ u : Fin m → Fin R, StrictMono u ∧
        ∀ (x : ι) (hx : x ∈ F) (f g : Fin (arity x) → Fin m),
          StrictMono f → StrictMono g → (P x hx (u ∘ f) ↔ P x hx (u ∘ g)) := by
  classical
  let kMax : ℕ := F.sup arity
  let Fr : Fin (kMax + 1) → Finset ι := fun r ↦ F.filter (fun x ↦ arity x = r.1)
  let er : ∀ r : Fin (kMax + 1), (↥(Fr r) → Bool) ≃ Fin (2 ^ (Fr r).card) := fun r ↦
    Fintype.equivFinOfCardEq (by simp)
  obtain ⟨R, hR⟩ := ramsey_fin_simul kMax (fun r ↦ 2 ^ (Fr r).card) m
  refine ⟨R, fun P ↦ ?_⟩
  let color : ∀ r : Fin (kMax + 1), Finset (Fin R) → Fin (2 ^ (Fr r).card) := fun r s ↦
    if hs : s.card = r.1 then
      er r fun y ↦ decide (P y.1 (Finset.mem_filter.mp y.2).1
        (s.orderEmbOfFin (hs.trans (Finset.mem_filter.mp y.2).2.symm)))
    else er r (fun _ ↦ false)
  obtain ⟨H, col, hHcard, hHmono⟩ := hR color
  let uEmb : Fin m ↪o Fin R := H.orderEmbOfFin hHcard
  refine ⟨uEmb, uEmb.strictMono, fun x hx f g hf hg ↦ ?_⟩
  let r : Fin (kMax + 1) := ⟨arity x, Nat.lt_succ_of_le (Finset.le_sup (f := arity) hx)⟩
  let sf : Finset (Fin R) := Finset.univ.image (uEmb ∘ f)
  let sg : Finset (Fin R) := Finset.univ.image (uEmb ∘ g)
  have huf : StrictMono (uEmb ∘ f) := uEmb.strictMono.comp hf
  have hug : StrictMono (uEmb ∘ g) := uEmb.strictMono.comp hg
  have hsf_card : sf.card = r.1 := by
    rw [Finset.card_image_of_injective _ huf.injective, Finset.card_fin]
  have hsg_card : sg.card = r.1 := by
    rw [Finset.card_image_of_injective _ hug.injective, Finset.card_fin]
  have hsf_sub : sf ⊆ H := fun _ hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact Finset.orderEmbOfFin_mem H hHcard (f j)
  have hsg_sub : sg ⊆ H := fun _ hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
    exact Finset.orderEmbOfFin_mem H hHcard (g j)
  have hcol_eq : color r sf = color r sg :=
    (hHmono r sf hsf_sub hsf_card).trans (hHmono r sg hsg_sub hsg_card).symm
  simp only [color, hsf_card, hsg_card, ↓reduceDIte] at hcol_eq
  have hbit := congrFun ((er r).injective hcol_eq) ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hsf_emb : ⇑(sf.orderEmbOfFin (hsf_card.trans rfl)) = uEmb ∘ f :=
    (Finset.orderEmbOfFin_unique (hsf_card.trans rfl)
      (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) huf).symm
  have hsg_emb : ⇑(sg.orderEmbOfFin (hsg_card.trans rfl)) = uEmb ∘ g :=
    (Finset.orderEmbOfFin_unique (hsg_card.trans rfl)
      (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j)) hug).symm
  simpa only [hsf_emb, hsg_emb, decide_eq_decide] using hbit

end SimultaneousRamsey

/-! ### 2. Compactness Construction for Distal Complete Theories -/

section DistalImpliesNIP

private abbrev CutIdx : Type := (ℤ ⊕ₗ Unit) ⊕ₗ ℤ

private abbrev cutPt : CutIdx := toLex (Sum.inl (toLex (Sum.inr ())))

private abbrev DistalConst (p q : ℕ) : Type := (CutIdx × Fin p) ⊕ Fin q

private def substConstSent {L : Language.{u, v}} {α C : Type*}
    (ψ : L.Formula α) (t : α → C) : L[[C]].Sentence :=
  ((L.lhomWithConstants C).onFormula ψ).subst fun x ↦ (L.con (t x)).term

private lemma realize_substConstSent {L : Language.{u, v}} {α C : Type*}
    {M : Type w} [L[[C]].Structure M] (ψ : L.Formula α) (t : α → C) :
    M ⊨ substConstSent ψ t ↔
      @Formula.Realize L M ((L.lhomWithConstants C).reduct M) α ψ fun x ↦ (L.con (t x) : M) := by
  let _ : L.Structure M := (L.lhomWithConstants C).reduct M
  simp only [substConstSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    LHom.onFormula, LHom.realize_onBoundedFormula]
  exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize ψ v default) (funext fun _ ↦ by simp))

private def indiscSent (L : Language.{u, v}) (p q : ℕ) {k : ℕ}
    (ψ : L.Formula (Fin k × Fin p)) (f g : Fin k → CutIdx) : L[[DistalConst p q]].Sentence :=
  (substConstSent ψ fun x ↦ (Sum.inl (f x.1, x.2) : DistalConst p q)).iff
    (substConstSent ψ fun x ↦ (Sum.inl (g x.1, x.2) : DistalConst p q))

private def cutIndiscSent (L : Language.{u, v}) (p q : ℕ) {k : ℕ}
    (χ : L.Formula (Fin q ⊕ (Fin k × Fin p))) (f g : Fin k → (ℤ ⊕ₗ ℤ)) :
    L[[DistalConst p q]].Sentence :=
  (substConstSent χ (Sum.elim Sum.inr fun x ↦ Sum.inl (distalCutEmbed (f x.1), x.2))).iff
    (substConstSent χ (Sum.elim Sum.inr fun x ↦ Sum.inl (distalCutEmbed (g x.1), x.2)))

private def phiAtSent (L : Language.{u, v}) {p q : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q)) (i : CutIdx) : L[[DistalConst p q]].Sentence :=
  substConstSent φ (Sum.elim (fun r ↦ Sum.inl (i, r)) Sum.inr)

private def ipCutBase (L : Language.{u, v}) (M : Type w) [L.Structure M] (p q : ℕ) :
    L[[DistalConst p q]].Theory :=
  (L.lhomWithConstants (DistalConst p q)).onTheory (L.completeTheory M)

private def ipCutIndisc (L : Language.{u, v}) (p q : ℕ) : L[[DistalConst p q]].Theory :=
  {σ | ∃ (k : ℕ) (ψ : L.Formula (Fin k × Fin p)) (f g : Fin k → CutIdx),
    StrictMono f ∧ StrictMono g ∧ σ = indiscSent L p q ψ f g}

private def ipCutParam (L : Language.{u, v}) (p q : ℕ) : L[[DistalConst p q]].Theory :=
  {σ | ∃ (k : ℕ) (χ : L.Formula (Fin q ⊕ (Fin k × Fin p))) (f g : Fin k → (ℤ ⊕ₗ ℤ)),
    StrictMono f ∧ StrictMono g ∧ σ = cutIndiscSent L p q χ f g}

private def ipCutNeg (L : Language.{u, v}) {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q)) :
    L[[DistalConst p q]].Theory :=
  Set.range fun x : ℤ ⊕ₗ ℤ ↦ ∼(phiAtSent L φ (distalCutEmbed x))

private def ipCutTheory (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q)) : L[[DistalConst p q]].Theory :=
  ipCutBase L M p q ∪ ipCutIndisc L p q ∪ ipCutParam L p q ∪
    ({phiAtSent L φ cutPt} ∪ ipCutNeg L φ)

private lemma exists_cutPlacement (S : Finset CutIdx) (hcut : cutPt ∈ S)
    {R₁ : ℕ} (v : Fin S.card → Fin R₁) (hv : StrictMono v) :
    ∃ (pos : ↥S → Fin S.card) (idx : ↥S → Fin (2 * R₁ + 1)),
      StrictMono pos ∧ StrictMono idx ∧ (idx ⟨cutPt, hcut⟩).1 % 2 = 1 ∧
      ∀ (x : ↥S), x.1 ≠ cutPt →
        idx x = ⟨2 * (v (pos x)).1, by have := (v (pos x)).2; omega⟩ := by
  classical
  let e : Fin S.card ≃o ↥S := S.orderIsoOfFin rfl
  let pos : ↥S → Fin S.card := fun x ↦ e.symm x
  let idx : ↥S → Fin (2 * R₁ + 1) := fun x ↦
    if x.1 = cutPt then ⟨2 * (v (pos x)).1 + 1, by have := (v (pos x)).2; omega⟩
    else ⟨2 * (v (pos x)).1, by have := (v (pos x)).2; omega⟩
  refine ⟨pos, idx, e.symm.strictMono, fun x y hxy ↦ ?_, by simp [idx], fun x hx ↦ by
    simp [idx, hx]⟩
  have hlt : (v (pos x)).1 < (v (pos y)).1 := hv (e.symm.strictMono hxy)
  dsimp only [idx]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)

private lemma isFinitelySatisfiable_ipCutTheory {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] {p q : ℕ} {φ : L.Formula (Fin p ⊕ Fin q)}
    (hshat : ∀ d : ℕ, φ.HasShatteredSetOfCard M d) :
    (ipCutTheory L M φ).IsFinitelySatisfiable := by
  classical
  intro Δ hΔ
  let Δ_b := Δ.filter (· ∈ ipCutIndisc L p q)
  let Δ_c := Δ.filter (· ∈ ipCutParam L p q)
  let Δ_n := Δ.filter (· ∈ ipCutNeg L φ)
  choose kb ψb fb gb hfb hgb hσb using fun σ : ↥Δ_b ↦ (Finset.mem_filter.mp σ.2).2
  choose kc χc fc gc hfc hgc hσc using fun σ : ↥Δ_c ↦ (Finset.mem_filter.mp σ.2).2
  choose xn hσn using fun σ : ↥Δ_n ↦ (Finset.mem_filter.mp σ.2).2
  let S_b : Finset CutIdx :=
    Finset.univ.biUnion fun σ : ↥Δ_b ↦ Finset.univ.image (fb σ) ∪ Finset.univ.image (gb σ)
  let S_c : Finset CutIdx := Finset.univ.biUnion fun σ : ↥Δ_c ↦
    Finset.univ.image (distalCutEmbed ∘ fc σ) ∪ Finset.univ.image (distalCutEmbed ∘ gc σ)
  let S_n : Finset CutIdx := Finset.univ.image fun σ : ↥Δ_n ↦ distalCutEmbed (xn σ)
  let S : Finset CutIdx := insert cutPt (S_b ∪ S_c ∪ S_n)
  have hcut : cutPt ∈ S := Finset.mem_insert_self _ _
  obtain ⟨R₁, hR₁⟩ := ramsey_fin_predicates (Finset.univ : Finset ↥Δ_c) kc S.card
  obtain ⟨R₀, hR₀⟩ := ramsey_fin_predicates (Finset.univ : Finset ↥Δ_b) kb (2 * R₁ + 1)
  obtain ⟨Tset, hTcard, hTshat⟩ := hshat R₀
  let eT : Fin R₀ ≃ ↥Tset := (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
  let a₀ : Fin R₀ → Fin p → M := fun j ↦ (eT j).1
  obtain ⟨u, hu_mono, hu_ind⟩ := hR₀ (fun σ _ h ↦ (ψb σ).Realize fun x ↦ a₀ (h x.1) x.2)
  let a₁ : Fin (2 * R₁ + 1) → Fin p → M := a₀ ∘ u
  have ha₀_inj : Function.Injective a₀ := fun _ _ hij ↦ eT.injective (Subtype.ext hij)
  have ha₁_inj : Function.Injective a₁ := ha₀_inj.comp hu_mono.injective
  let U : Set (Fin p → M) := {x | ∃ j : Fin (2 * R₁ + 1), j.1 % 2 = 1 ∧ a₁ j = x}
  obtain ⟨b, hb⟩ := hTshat U (by rintro _ ⟨j, _, rfl⟩; exact (eT (u j)).2)
  have ha₁_phi : ∀ j : Fin (2 * R₁ + 1), φ.Realize (Sum.elim (a₁ j) b) ↔ j.1 % 2 = 1 := by
    intro j
    have h1 : a₁ j ∈ (Tset : Set (Fin p → M)) ∩ φ.fiber M b ↔ a₁ j ∈ φ.fiber M b :=
      and_iff_right (eT (u j)).2
    rw [← Formula.mem_fiber_iff, ← h1, hb]
    exact ⟨fun ⟨j', hj', hEq⟩ ↦ ha₁_inj hEq ▸ hj', fun hj ↦ ⟨j, hj, rfl⟩⟩
  let evenEmb : Fin R₁ → Fin (2 * R₁ + 1) := fun j ↦ ⟨2 * j.1, by have := j.2; omega⟩
  obtain ⟨v, hv_mono, hv_ind⟩ :=
    hR₁ (fun σ _ h ↦ (χc σ).Realize (Sum.elim b fun x ↦ a₁ (evenEmb (h x.1)) x.2))
  obtain ⟨pos, idx, hpos_mono, hidx_mono, hidx_cut, hidx_even⟩ :=
    exists_cutPlacement S hcut v hv_mono
  let a : CutIdx → Fin p → M := fun i ↦
    if hi : i ∈ S then a₁ (idx ⟨i, hi⟩) else fun _ ↦ Classical.arbitrary M
  let _ : (constantsOn (DistalConst p q)).Structure M :=
    constantsOn.structure (Sum.elim (fun x : CutIdx × Fin p ↦ a x.1 x.2) b)
  have hmod : M ⊨ (Δ : L[[DistalConst p q]].Theory) := by
    rw [Theory.model_iff]
    intro τ hτΔ
    rcases hΔ hτΔ with ((hbase | hind) | hparam) | (hpos_sent | hneg_sent)
    · rcases hbase with ⟨τ₀, hτ₀, rfl⟩
      exact (LHom.realize_onSentence M (L.lhomWithConstants (DistalConst p q)) τ₀).mpr hτ₀
    · let σ : ↥Δ_b := ⟨τ, Finset.mem_filter.mpr ⟨hτΔ, hind⟩⟩
      change M ⊨ σ.1
      rw [hσb σ, indiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff]
      change M ⊨ substConstSent _ _ ↔ M ⊨ substConstSent _ _
      rw [realize_substConstSent, realize_substConstSent]
      have hfb_mem : ∀ j, fb σ j ∈ S := fun j ↦
        Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
          Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      have hgb_mem : ∀ j, gb σ j ∈ S := fun j ↦
        Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
          Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      let f' : Fin (kb σ) → Fin (2 * R₁ + 1) := fun j ↦ idx ⟨fb σ j, hfb_mem j⟩
      let g' : Fin (kb σ) → Fin (2 * R₁ + 1) := fun j ↦ idx ⟨gb σ j, hgb_mem j⟩
      have hEq : ∀ (h : Fin (kb σ) → CutIdx) (hmem : ∀ j, h j ∈ S),
          (fun x : Fin (kb σ) × Fin p ↦
            (L.con (Sum.inl (h x.1, x.2) : DistalConst p q) : M)) =
            fun x ↦ a₀ ((u ∘ fun j ↦ idx ⟨h j, hmem j⟩) x.1) x.2 := fun h hmem ↦
        funext fun x ↦ by change a (h x.1) x.2 = _; simp [a, hmem x.1, a₁]
      rw [hEq (fb σ) hfb_mem, hEq (gb σ) hgb_mem]
      exact hu_ind σ (Finset.mem_univ σ) f' g'
        (fun _ _ hij ↦ hidx_mono (hfb σ hij)) (fun _ _ hij ↦ hidx_mono (hgb σ hij))
    · let σ : ↥Δ_c := ⟨τ, Finset.mem_filter.mpr ⟨hτΔ, hparam⟩⟩
      change M ⊨ σ.1
      rw [hσc σ, cutIndiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff]
      change M ⊨ substConstSent _ _ ↔ M ⊨ substConstSent _ _
      rw [realize_substConstSent, realize_substConstSent]
      have hfc_mem : ∀ j, distalCutEmbed (fc σ j) ∈ S := fun j ↦
        Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
          Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      have hgc_mem : ∀ j, distalCutEmbed (gc σ j) ∈ S := fun j ↦
        Finset.mem_insert_of_mem <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
          Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))⟩
      have hEq : ∀ (h : Fin (kc σ) → (ℤ ⊕ₗ ℤ)) (hmem : ∀ j, distalCutEmbed (h j) ∈ S),
          (fun z : Fin q ⊕ (Fin (kc σ) × Fin p) ↦
            (L.con (Sum.elim Sum.inr (fun x ↦ Sum.inl (distalCutEmbed (h x.1), x.2)) z) : M)) =
            Sum.elim b fun x ↦ a₁ (evenEmb ((v ∘ fun j ↦ pos ⟨distalCutEmbed (h j), hmem j⟩) x.1))
              x.2 := fun h hmem ↦ funext fun z ↦ by
        rcases z with s | x
        · rfl
        · change a (distalCutEmbed (h x.1)) x.2 = _
          simp only [a, hmem x.1, ↓reduceDIte]
          rw [hidx_even ⟨distalCutEmbed (h x.1), hmem x.1⟩ (distalCutEmbed_ne_cut _)]; rfl
      rw [hEq (fc σ) hfc_mem, hEq (gc σ) hgc_mem]
      exact hv_ind σ (Finset.mem_univ σ) _ _
        (fun _ _ hij ↦ hpos_mono (strictMono_distalCutEmbed (hfc σ hij)))
        (fun _ _ hij ↦ hpos_mono (strictMono_distalCutEmbed (hgc σ hij)))
    · rw [Set.mem_singleton_iff.mp hpos_sent, phiAtSent, realize_substConstSent]
      have hEq : (fun z : Fin p ⊕ Fin q ↦
          (L.con (Sum.elim (fun r ↦ Sum.inl (cutPt, r)) Sum.inr z) : M)) =
          Sum.elim (a₁ (idx ⟨cutPt, hcut⟩)) b := funext fun z ↦ by
        rcases z with r | s; · change a cutPt r = _; simp [a, hcut]
        · rfl
      rw [hEq]
      exact (ha₁_phi _).mpr hidx_cut
    · let σ : ↥Δ_n := ⟨τ, Finset.mem_filter.mpr ⟨hτΔ, hneg_sent⟩⟩
      change M ⊨ σ.1
      rw [← hσn σ, Sentence.realize_not, phiAtSent, realize_substConstSent]
      have hmem : distalCutEmbed (xn σ) ∈ S :=
        Finset.mem_insert_of_mem <| Finset.mem_union_right _ <|
          Finset.mem_image_of_mem _ (Finset.mem_univ σ)
      have hEq : (fun z : Fin p ⊕ Fin q ↦
          (L.con (Sum.elim (fun r ↦ Sum.inl (distalCutEmbed (xn σ), r)) Sum.inr z) : M)) =
          Sum.elim (a₁ (idx ⟨distalCutEmbed (xn σ), hmem⟩)) b := funext fun z ↦ by
        rcases z with r | s; · change a (distalCutEmbed (xn σ)) r = _; simp [a, hmem]
        · rfl
      rw [hEq]
      refine mt (ha₁_phi _).mp ?_
      rw [hidx_even ⟨distalCutEmbed (xn σ), hmem⟩ (distalCutEmbed_ne_cut _)]
      dsimp only
      omega
  exact Theory.Model.isSatisfiable (T := (Δ : L[[DistalConst p q]].Theory)) M

private def cutSumDown {α β : Type*} (e : α → β) : ((α ⊕ₗ Unit) ⊕ₗ α) → ((β ⊕ₗ Unit) ⊕ₗ β) :=
  fun x ↦ match ofLex x with
    | Sum.inl y => match ofLex y with
      | Sum.inl a => toLex (Sum.inl (toLex (Sum.inl (e a))))
      | Sum.inr u => toLex (Sum.inl (toLex (Sum.inr u)))
    | Sum.inr a => toLex (Sum.inr (e a))

private def pairSumDown {α β : Type*} (e : α → β) : (α ⊕ₗ α) → (β ⊕ₗ β) :=
  fun x ↦ match ofLex x with
    | Sum.inl a => toLex (Sum.inl (e a))
    | Sum.inr a => toLex (Sum.inr (e a))

private lemma strictMono_cutSumDown {α β : Type*} [LinearOrder α] [LinearOrder β]
    {e : α → β} (he : StrictMono e) : StrictMono (cutSumDown e) := by
  intro x y hxy
  rcases hx : ofLex x with x₁ | x₂ <;> rcases hy : ofLex y with y₁ | y₂ <;>
    rw [Sum.Lex.lt_def, hx, hy] at hxy
  · cases hxy with
    | inl h =>
      rcases hx₁ : ofLex x₁ with a | ⟨⟩ <;> rcases hy₁ : ofLex y₁ with b | ⟨⟩ <;>
        rw [Sum.Lex.lt_def, hx₁, hy₁] at h
      · cases h with
        | inl hab => simp only [cutSumDown, hx, hy, hx₁, hy₁]; exact Sum.Lex.inl (.inl (he hab))
      · simp only [cutSumDown, hx, hy, hx₁, hy₁]; exact Sum.Lex.inl (Sum.Lex.inl_lt_inr _ _)
      · cases h
      · cases h with | inr hunit => cases hunit
  · simp only [cutSumDown, hx, hy]
    rcases ofLex x₁ with _ | _ <;> exact Sum.Lex.inl_lt_inr _ _
  · cases hxy
  · cases hxy with | inr h => simp only [cutSumDown, hx, hy]; exact Sum.Lex.inr (he h)

private lemma strictMono_pairSumDown {α β : Type*} [LinearOrder α] [LinearOrder β]
    {e : α → β} (he : StrictMono e) : StrictMono (pairSumDown e) := by
  intro x y hxy
  rcases hx : ofLex x with a | a <;> rcases hy : ofLex y with b | b <;>
    rw [Sum.Lex.lt_def, hx, hy] at hxy
  · cases hxy with | inl hab => simp only [pairSumDown, hx, hy]; exact Sum.Lex.inl (he hab)
  · simp only [pairSumDown, hx, hy]; exact Sum.Lex.inl_lt_inr _ _
  · cases hxy
  · cases hxy with | inr hab => simp only [pairSumDown, hx, hy]; exact Sum.Lex.inr (he hab)

private lemma cutSumDown_distalCutEmbed {α β : Type*} (e : α → β) (x : α ⊕ₗ α) :
    cutSumDown e (distalCutEmbed x) = distalCutEmbed (pairSumDown e x) := by
  rcases hx : ofLex x with a | a <;> simp [cutSumDown, pairSumDown, distalCutEmbed_def, hx]

/-- **Simon's Theorem (formula level)**: if the complete theory `L.completeTheory M` of a nonempty
`L`-structure `M` is distal, then every partitioned formula `φ : L.Formula (Fin p ⊕ Fin q)` is
`NIP` in `M`. -/
theorem Theory.IsDistal.isNIPIn {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {p q : ℕ} (φ : L.Formula (Fin p ⊕ Fin q)) :
    φ.IsNIPIn M := by
  classical
  by_contra hnot
  rw [Formula.isNIPIn_iff, not_exists] at hnot
  obtain ⟨N⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    (isFinitelySatisfiable_ipCutTheory (L := L) (M := M) (φ := φ) fun d ↦ not_not.mp (hnot d))
  let _ : L.Structure N := (L.lhomWithConstants (DistalConst p q)).reduct N
  have hN_th : (N : Type (max u v)) ⊨ L.completeTheory M :=
    (LHom.onTheory_model (L.lhomWithConstants (DistalConst p q)) (L.completeTheory M)).mp
      (N.is_model.mono (Set.subset_union_left.trans
        (Set.subset_union_left.trans Set.subset_union_left)))
  have hN_dist : L.IsDistalIn (N : Type (max u v)) := Theory.isDistal_iff.mp hdist N hN_th
  let _ : LinearOrder (ULift.{max u v} ℤ) := LinearOrder.lift' ULift.down ULift.down_injective
  have _ : NoMaxOrder (ULift.{max u v} ℤ) :=
    ⟨fun x ↦ ⟨ULift.up (x.down + 1), by change x.down < x.down + 1; omega⟩⟩
  have _ : NoMinOrder (ULift.{max u v} ℤ) :=
    ⟨fun x ↦ ⟨ULift.up (x.down - 1), by change x.down - 1 < x.down; omega⟩⟩
  have _ : Nonempty (ULift.{max u v} ℤ) := ⟨ULift.up 0⟩
  let aN : CutIdx → Fin p → N := fun i r ↦ (L.con (Sum.inl (i, r) : DistalConst p q) : N)
  let bN : Fin q → N := fun s ↦ (L.con (Sum.inr s : DistalConst p q) : N)
  let down : ((ULift.{max u v} ℤ ⊕ₗ Unit) ⊕ₗ ULift.{max u v} ℤ) → CutIdx := cutSumDown ULift.down
  let downCut : (ULift.{max u v} ℤ ⊕ₗ ULift.{max u v} ℤ) → (ℤ ⊕ₗ ℤ) := pairSumDown ULift.down
  have hdown_mono : StrictMono down := strictMono_cutSumDown fun _ _ h ↦ h
  have hdownCut_mono : StrictMono downCut := strictMono_pairSumDown fun _ _ h ↦ h
  let aLift : ((ULift.{max u v} ℤ ⊕ₗ Unit) ⊕ₗ ULift.{max u v} ℤ) → Fin p → N :=
    fun z ↦ aN (down z)
  have hind0 : L.IsIndiscernibleSeq (∅ : Set N) aLift := by
    intro k f g hf hg ψ
    let ψc : L.Formula ((∅ : Set N) ⊕ (Fin k × Fin p)) := BoundedFormula.constantsVarsEquiv ψ
    let ψ₀ : L.Formula (Fin k × Fin p) :=
      ψc.relabel (Sum.elim (fun x : (∅ : Set N) ↦ False.elim x.2) id)
    have hψ_iff : ∀ w : Fin k × Fin p → N, ψ.Realize w ↔ ψ₀.Realize w := fun w ↦ by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.realize_relabel]
      exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize ψc v default)
        (funext fun z ↦ match z with | Sum.inl ⟨_, hx⟩ => False.elim hx | Sum.inr _ => rfl))
    rw [hψ_iff, hψ_iff]
    have hmem : indiscSent L p q ψ₀ (down ∘ f) (down ∘ g) ∈ ipCutTheory L M φ :=
      Set.mem_union_left _ <| Set.mem_union_left _ <| Set.mem_union_right _
        ⟨k, ψ₀, down ∘ f, down ∘ g, hdown_mono.comp hf, hdown_mono.comp hg, rfl⟩
    have hreal := Theory.realize_sentence_of_mem (M := N) (ipCutTheory L M φ) hmem
    rw [indiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff] at hreal
    change (N ⊨ substConstSent _ _ ↔ N ⊨ substConstSent _ _) at hreal
    rwa [realize_substConstSent, realize_substConstSent] at hreal
  have hindA : L.IsIndiscernibleSeq (Set.range bN) (aLift ∘ distalCutEmbed) := by
    intro k f g hf hg ψ
    let ψc : L.Formula ((Set.range bN) ⊕ (Fin k × Fin p)) := BoundedFormula.constantsVarsEquiv ψ
    let χ : L.Formula (Fin q ⊕ (Fin k × Fin p)) :=
      ψc.relabel (Sum.map (fun y : Set.range bN ↦ Classical.choose y.2) id)
    have hχ_iff : ∀ w : Fin k × Fin p → N, ψ.Realize w ↔ χ.Realize (Sum.elim bN w) := fun w ↦ by
      rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv, Formula.realize_relabel]
      exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize ψc v default)
        (funext fun z ↦ match z with
          | Sum.inl y => (Classical.choose_spec y.2).symm
          | Sum.inr _ => rfl))
    rw [hχ_iff, hχ_iff]
    have hmem : cutIndiscSent L p q χ (downCut ∘ f) (downCut ∘ g) ∈ ipCutTheory L M φ :=
      Set.mem_union_left _ <| Set.mem_union_right _
        ⟨k, χ, downCut ∘ f, downCut ∘ g, hdownCut_mono.comp hf, hdownCut_mono.comp hg, rfl⟩
    have hreal := Theory.realize_sentence_of_mem (M := N) (ipCutTheory L M φ) hmem
    rw [cutIndiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff] at hreal
    change (N ⊨ substConstSent _ _ ↔ N ⊨ substConstSent _ _) at hreal
    rw [realize_substConstSent, realize_substConstSent] at hreal
    have hEq : ∀ h : Fin k → ULift.{max u v} ℤ ⊕ₗ ULift.{max u v} ℤ,
        Sum.elim bN (fun x : Fin k × Fin p ↦ (aLift ∘ distalCutEmbed) (h x.1) x.2) =
          fun z : Fin q ⊕ (Fin k × Fin p) ↦ (L.con (Sum.elim Sum.inr
            (fun x : Fin k × Fin p ↦ Sum.inl (distalCutEmbed ((downCut ∘ h) x.1), x.2)) z :
              DistalConst p q) : N) := fun h ↦
      funext fun z ↦ by
        rcases z with s | x
        · rfl
        · simp only [Sum.elim_inr, Function.comp_apply, aLift, down,
            cutSumDown_distalCutEmbed, aN]
          rfl
    rw [hEq f, hEq g]; exact hreal
  have hindFull : L.IsIndiscernibleSeq (Set.range bN) aLift :=
    hN_dist p (ULift.{max u v} ℤ) (ULift.{max u v} ℤ) (Set.range bN) aLift hind0 hindA
  let zCut : (ULift.{max u v} ℤ ⊕ₗ Unit) ⊕ₗ ULift.{max u v} ℤ :=
    toLex (Sum.inl (toLex (Sum.inr ())))
  let zZero : (ULift.{max u v} ℤ ⊕ₗ Unit) ⊕ₗ ULift.{max u v} ℤ :=
    toLex (Sum.inl (toLex (Sum.inl (ULift.up 0))))
  let ψφ : L[[Set.range bN]].Formula (Fin 1 × Fin p) :=
    ((L.lhomWithConstants (Set.range bN)).onFormula φ).subst
      (Sum.elim (fun r ↦ Term.var (0, r)) (fun s ↦ (L.con ⟨bN s, ⟨s, rfl⟩⟩).term))
  have hψφ : ∀ z, ψφ.Realize (fun x ↦ aLift z x.2) ↔ φ.Realize (Sum.elim (aLift z) bN) := by
    intro z
    simp only [ψφ, Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
      LHom.realize_onBoundedFormula]
    exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize φ v default)
      (funext fun x ↦ by cases x <;> simp))
  have heq_phi : φ.Realize (Sum.elim (aLift zCut) bN) ↔ φ.Realize (Sum.elim (aLift zZero) bN) := by
    rw [← hψφ zCut, ← hψφ zZero]
    exact hindFull 1 (fun _ ↦ zCut) (fun _ ↦ zZero)
      (fun _ _ hij ↦ by omega) (fun _ _ hij ↦ by omega) ψφ
  have hpos_mem : phiAtSent L φ cutPt ∈ ipCutTheory L M φ :=
    Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_singleton _))
  have hpos : φ.Realize (Sum.elim (aLift zCut) bN) := by
    have h := Theory.realize_sentence_of_mem (M := N) (ipCutTheory L M φ) hpos_mem
    rw [phiAtSent, realize_substConstSent] at h
    exact (congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)).mp h
  have hneg_mem : ∼(phiAtSent L φ (distalCutEmbed (toLex (Sum.inl 0)))) ∈ ipCutTheory L M φ :=
    Set.mem_union_right _ (Set.mem_union_right _ ⟨toLex (Sum.inl 0), rfl⟩)
  have hneg : ¬ φ.Realize (Sum.elim (aLift zZero) bN) := by
    have h := Theory.realize_sentence_of_mem (M := N) (ipCutTheory L M φ) hneg_mem
    rw [Sentence.realize_not, phiAtSent, realize_substConstSent] at h
    exact fun hp ↦ h ((congrArg φ.Realize (funext fun z ↦ by cases z <;> rfl)).mpr hp)
  exact hneg (heq_phi.mp hpos)

/-! ### 3. Elementary Transfer of Shattering, Theory-Level NIP, and Finite-Tuple Form -/

private lemma hasShatteredSetOfCard_iff_exists_bit {L : Language.{u, v}} {p q d : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q)) (M : Type w) [L.Structure M] :
    φ.HasShatteredSetOfCard M d ↔
      ∃ (a : Fin d → Fin p → M) (b : (Fin d → Bool) → Fin q → M),
        ∀ (i : Fin d) (ε : Fin d → Bool),
          φ.Realize (Sum.elim (a i) (b ε)) ↔ ε i = true := by
  classical
  constructor
  · rintro ⟨S, hcard, hshat⟩
    let e : Fin d ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    have ha_inj : Function.Injective (fun i : Fin d ↦ (e i).1) :=
      fun _ _ hij ↦ e.injective (Subtype.ext hij)
    choose b hb using fun ε : Fin d → Bool ↦ hshat
      {x : Fin p → M | ∃ i : Fin d, ε i = true ∧ (e i).1 = x}
      (by rintro _ ⟨i, -, rfl⟩; exact (e i).2)
    refine ⟨fun i ↦ (e i).1, b, fun i ε ↦ ?_⟩
    have hmem : (e i).1 ∈ (S : Set (Fin p → M)) ∩ φ.fiber M (b ε) ↔ (e i).1 ∈ φ.fiber M (b ε) :=
      and_iff_right (e i).2
    rw [← Formula.mem_fiber_iff, ← hmem, hb ε]
    exact ⟨fun ⟨j, hj, hja⟩ ↦ ha_inj hja ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
  · rintro ⟨a, b, hab⟩
    have ha_inj : Function.Injective a := fun i j hij ↦ by
      by_contra hne
      have h1 := (hab i fun k ↦ decide (k = i)).mpr (decide_eq_true rfl)
      have h2 : ¬ φ.Realize (Sum.elim (a j) (b fun k ↦ decide (k = i))) := by
        rw [hab j _]; exact decide_eq_false (Ne.symm hne) ▸ Bool.false_ne_true
      exact h2 (hij ▸ h1)
    refine ⟨Finset.univ.image a,
      by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_fin],
      fun U hU ↦ ⟨b fun i ↦ decide (a i ∈ U), Set.ext fun x ↦ ?_⟩⟩
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
      Formula.mem_fiber_iff]
    refine ⟨?_, fun hxU ↦ ?_⟩
    · rintro ⟨⟨i, rfl⟩, hx⟩
      exact of_decide_eq_true ((hab i _).mp hx)
    · rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU hxU)) with ⟨i, -, rfl⟩
      exact ⟨⟨i, rfl⟩, (hab i _).mpr (decide_eq_true hxU)⟩

private noncomputable def shatterSentence {L : Language.{u, v}} {p q : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q)) (d : ℕ) : L.Sentence :=
  let K := (Fin d × Fin p) ⊕ ((Fin d → Bool) × Fin q)
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  (BoundedFormula.iInf fun pair : Fin d × (Fin d → Bool) ↦
    let atom : L.BoundedFormula Empty (Fintype.card K) :=
      BoundedFormula.relabel (Sum.elim (fun r ↦ Sum.inr (e (Sum.inl (pair.1, r))))
        (fun s ↦ Sum.inr (e (Sum.inr (pair.2, s))))) φ
    if pair.2 pair.1 then atom else ∼atom).exs

private lemma realize_shatterSentence_iff {L : Language.{u, v}} {p q d : ℕ}
    (φ : L.Formula (Fin p ⊕ Fin q)) (M : Type w) [L.Structure M] :
    M ⊨ shatterSentence φ d ↔ φ.HasShatteredSetOfCard M d := by
  rw [hasShatteredSetOfCard_iff_exists_bit]
  let K := (Fin d × Fin p) ⊕ ((Fin d → Bool) × Fin q)
  let e : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  rw [shatterSentence, Sentence.Realize, BoundedFormula.realize_exs]
  simp only [BoundedFormula.realize_iInf]
  constructor
  · rintro ⟨xs, hxs⟩
    refine ⟨fun i r ↦ xs (e (Sum.inl (i, r))), fun ε s ↦ xs (e (Sum.inr (ε, s))), fun i ε ↦ ?_⟩
    have h := hxs (i, ε)
    have hatom : (BoundedFormula.relabel (Sum.elim (fun r ↦ Sum.inr (e (Sum.inl (i, r))))
        (fun s ↦ Sum.inr (e (Sum.inr (ε, s))))) φ).Realize (default : Empty → M) xs ↔
        φ.Realize (Sum.elim (fun r ↦ xs (e (Sum.inl (i, r))))
          (fun s ↦ xs (e (Sum.inr (ε, s))))) := by
      rw [BoundedFormula.realize_relabel, Formula.Realize]
      exact iff_of_eq (by
        congr 1
        · funext z; cases z <;> rfl
        · exact Subsingleton.elim _ _)
    dsimp only at h
    split_ifs at h with hε
    · exact iff_of_true (hatom.mp h) hε
    · rw [BoundedFormula.realize_not, hatom] at h
      exact iff_of_false h hε
  · rintro ⟨a, b, hab⟩
    refine ⟨fun k ↦ Sum.elim (Function.uncurry a) (Function.uncurry b) (e.symm k),
      fun ⟨i, ε⟩ ↦ ?_⟩
    have hatom : (BoundedFormula.relabel (Sum.elim (fun r ↦ Sum.inr (e (Sum.inl (i, r))))
        (fun s ↦ Sum.inr (e (Sum.inr (ε, s))))) φ).Realize (default : Empty → M)
          (fun k ↦ Sum.elim (Function.uncurry a) (Function.uncurry b) (e.symm k)) ↔
        φ.Realize (Sum.elim (a i) (b ε)) := by
      rw [BoundedFormula.realize_relabel, Formula.Realize]
      exact iff_of_eq (by
        congr 1
        · funext z; cases z <;> simp
        · exact Subsingleton.elim _ _)
    have h := hab i ε
    dsimp only
    split_ifs with hε
    · exact hatom.mpr (h.mpr hε)
    · rw [BoundedFormula.realize_not]
      exact fun hp ↦ hε (h.mp (hatom.mp hp))

/-- **Simon's Theorem (theory level)**: if the complete theory `L.completeTheory M` of a nonempty
`L`-structure `M` is distal, then `L.completeTheory M` is `NIP`. -/
theorem Theory.IsDistal.isNIP {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal) :
    (L.completeTheory M).IsNIP := by
  rw [Theory.isNIP_iff]
  intro p q φ
  rw [Theory.isNIPFormula_iff, Theory.hasIP_iff]
  obtain ⟨d, hd⟩ := Theory.IsDistal.isNIPIn hdist φ
  intro hip
  obtain ⟨N, hStr, _, hMod, hNshat⟩ := hip d
  let _ : L.Structure N := hStr
  have hM_not : M ⊨ ∼(shatterSentence φ d) := by
    rw [Sentence.realize_not, realize_shatterSentence_iff]; exact hd
  have hN_not : N ⊨ ∼(shatterSentence φ d) := hMod.realize_of_mem _ hM_not
  rw [Sentence.realize_not, realize_shatterSentence_iff] at hN_not
  exact hN_not hNshat

/-- Arbitrary finite-variable-tuple form of `Theory.IsDistal.isNIPIn`: if `L.completeTheory M` is
distal for a nonempty `L`-structure `M`, then every partitioned formula `φ : L.Formula (α ⊕ β)`
with `[Finite α] [Finite β]` is `NIP` in `M`. -/
theorem Theory.IsDistal.isNIPIn_of_finite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M]
    (hdist : (L.completeTheory M).IsDistal)
    {α : Type u₁} {β : Type u₂} [Finite α] [Finite β]
    (φ : L.Formula (α ⊕ β)) :
    φ.IsNIPIn M := by
  classical
  let eα : Fin (Nat.card α) ≃ α := (Finite.equivFin α).symm
  let eβ : Fin (Nat.card β) ≃ β := (Finite.equivFin β).symm
  let ψ : L.Formula (Fin (Nat.card α) ⊕ Fin (Nat.card β)) := φ.relabel (Sum.map eα.symm eβ.symm)
  obtain ⟨d, hd⟩ := Theory.IsDistal.isNIPIn hdist ψ
  refine ⟨d, fun ⟨S, hScard, hSshat⟩ ↦ hd ?_⟩
  let f : (α → M) → (Fin (Nat.card α) → M) := fun a ↦ a ∘ eα
  have hf_inj : Function.Injective f := fun _ _ hEq ↦
    funext fun x ↦ by simpa [f] using congrFun hEq (eα.symm x)
  refine ⟨S.image f, by rw [Finset.card_image_of_injective _ hf_inj, hScard], fun U' hU' ↦ ?_⟩
  obtain ⟨b, hb⟩ := hSshat {a ∈ (S : Set (α → M)) | f a ∈ U'} (fun _ ha ↦ ha.1)
  refine ⟨b ∘ eβ, Set.ext fun a' ↦ ?_⟩
  simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Formula.mem_fiber_iff]
  have hreal : ∀ a : α → M, ψ.Realize (Sum.elim (f a) (b ∘ eβ)) ↔ φ.Realize (Sum.elim a b) := by
    intro a
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (funext fun z ↦ by cases z <;> simp [f]))
  constructor
  · rintro ⟨⟨a, haS, rfl⟩, hψ⟩
    have haU : a ∈ (S : Set (α → M)) ∩ φ.fiber M b := ⟨haS, (hreal a).mp hψ⟩
    rw [hb] at haU; exact haU.2
  · intro ha'U'
    rcases Finset.mem_image.mp (Finset.mem_coe.mp (hU' ha'U')) with ⟨a, haS, rfl⟩
    have haU : a ∈ (S : Set (α → M)) ∩ φ.fiber M b := hb.symm ▸ ⟨haS, ha'U'⟩
    exact ⟨⟨a, haS, rfl⟩, (hreal a).mpr haU.2⟩

end DistalImpliesNIP

end PaperLib.FirstOrder.Language
