module

public import PaperLib.Computability.Complexity.BinaryArithmetic
public import PaperLib.Computability.Complexity.SubsetSumInstance
public import PaperLib.Computability.Complexity.MaxKCover.Encoding

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset-Sum Optimization and Trimmed-List FPTAS

Defines the exact Subset-Sum optimization functional (`Computability.subsetSumOpt`), proves
feasibility and optimality bounds (`Computability.sum_le_subsetSumOpt`,
`Computability.exists_subsetSumOpt_eq`, `Computability.subsetSumOpt_le_cap`), and constructs a
deterministic polynomial-time $(1 - 1/k_{\mathrm{inv}})$ trimmed-list fully polynomial-time
approximation scheme (`Computability.subsetSumFPTAS`, `Computability.sum_subsetSumFPTAS_le`,
`Computability.subsetSumFPTAS_approx`, `Computability.computableInPolyTime_subsetSumFPTAS`)
together with a concrete non-vacuity witness (`Computability.subsetSum_witness`).

## Main declarations

- **Exact optimization**: `Computability.subsetSumOpt`, `Computability.subsetSumOpt_def`,
  `Computability.sum_le_subsetSumOpt`, `Computability.exists_subsetSumOpt_eq`,
  `Computability.subsetSumOpt_le_cap`, `Computability.subsetSumOpt_zero_cap`.
- **Trimmed-list FPTAS & guarantee**: `Computability.subsetSumFPTAS`,
  `Computability.subsetSumFPTAS_zero`, `Computability.sum_subsetSumFPTAS_le`,
  `Computability.subsetSumFPTAS_approx`.
- **Polynomial-time complexity & non-vacuity**: `Computability.encodeSubsetSumOptInput`,
  `Computability.encodeSubsetSumOptInput_def`,
  `Computability.encodeSubsetSumOptInput_injective`,
  `Computability.encodeSubsetSumOptInput_eq_iff`,
  `Computability.computableInPolyTime_subsetSumFPTAS`, `Computability.subsetSum_witness`.
-/

public section

namespace Computability
open PaperLib.Computability.Complexity.MaxKCover

section PolyTimeCombinators
private abbrev idB : List Bool → List Bool := id

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pappend {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pbinAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binAdd (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binAdd

private lemma pbinLe {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ binLe (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binLe

private lemma pbinMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea idB f) (hg : ComputableInPolyTime ea idB g) :
    ComputableInPolyTime ea idB (fun x ↦ binMul (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binMul
end PolyTimeCombinators

/-! ### Section 1: Subset-Sum Optimization and Trimmed-List FPTAS -/

/-- Exact optimal subset weight $\max \{ \sum_{i \in S} w_i \mid S \subseteq \mathrm{Fin}\,m,\;
\sum_{i \in S} w_i \le \mathrm{cap} \}$ for weights `w : Fin m → ℕ` and capacity `cap : ℕ`. -/
def subsetSumOpt {m : ℕ} (w : Fin m → ℕ) (cap : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin m))).filter fun S ↦ ∑ i ∈ S, w i ≤ cap).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩ fun S ↦ ∑ i ∈ S, w i

/-- Definitional unfolding of `Computability.subsetSumOpt`. -/
lemma subsetSumOpt_def {m : ℕ} (w : Fin m → ℕ) (cap : ℕ) :
    subsetSumOpt w cap =
      ((Finset.univ : Finset (Finset (Fin m))).filter fun S ↦ ∑ i ∈ S, w i ≤ cap).sup'
        ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
        fun S ↦ ∑ i ∈ S, w i := by rfl

/-- Every feasible subset `S` has weight at most `subsetSumOpt w cap`. -/
theorem sum_le_subsetSumOpt {m : ℕ} (w : Fin m → ℕ) (cap : ℕ) {S : Finset (Fin m)}
    (hS : ∑ i ∈ S, w i ≤ cap) : ∑ i ∈ S, w i ≤ subsetSumOpt w cap :=
  Finset.le_sup' (fun T : Finset (Fin m) ↦ ∑ i ∈ T, w i)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- There exists a feasible subset `S : Finset (Fin m)` attaining `subsetSumOpt w cap`. -/
theorem exists_subsetSumOpt_eq {m : ℕ} (w : Fin m → ℕ) (cap : ℕ) :
    ∃ S : Finset (Fin m), ∑ i ∈ S, w i ≤ cap ∧ ∑ i ∈ S, w i = subsetSumOpt w cap := by
  have hne : ((Finset.univ : Finset (Finset (Fin m))).filter
      fun S ↦ ∑ i ∈ S, w i ≤ cap).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, by simp⟩⟩
  obtain ⟨S, hmem, hEq⟩ := Finset.exists_mem_eq_sup' hne (fun T : Finset (Fin m) ↦ ∑ i ∈ T, w i)
  exact ⟨S, (Finset.mem_filter.mp hmem).2, hEq.symm⟩

/-- `subsetSumOpt w cap` is at most the capacity `cap`. -/
theorem subsetSumOpt_le_cap {m : ℕ} (w : Fin m → ℕ) (cap : ℕ) :
    subsetSumOpt w cap ≤ cap :=
  Finset.sup'_le _ _ fun _ hmem ↦ (Finset.mem_filter.mp hmem).2

/-- `subsetSumOpt` returns `0` when the capacity is `0`. -/
@[simp] theorem subsetSumOpt_zero_cap {m : ℕ} (w : Fin m → ℕ) :
    subsetSumOpt w 0 = 0 :=
  Nat.le_zero.mp (subsetSumOpt_le_cap w 0)

private def keepCand (cap q : ℕ) (last : Option ℕ) (v : ℕ) : Bool :=
  decide (v ≤ cap) && match last with | none => true | some y => decide ((q + 1) * y < q * v)

private lemma keepCand_eq_true_iff (cap q : ℕ) (last : Option ℕ) (v : ℕ) :
    keepCand cap q last v = true ↔
      v ≤ cap ∧ match last with | none => True | some y => (q + 1) * y < q * v := by
  cases last <;> simp [keepCand]

private def fptasMergeAux {m : ℕ} (cap q : ℕ) :
    ℕ → List (ℕ × Finset (Fin m)) → List (ℕ × Finset (Fin m)) →
      Option ℕ → List (ℕ × Finset (Fin m))
  | 0, _, _, _ => []
  | _ + 1, [], [], _ => []
  | n + 1, a :: as, [], last =>
    if keepCand cap q last a.1 then a :: fptasMergeAux cap q n as [] (some a.1)
    else fptasMergeAux cap q n as [] last
  | n + 1, [], b :: bs, last =>
    if keepCand cap q last b.1 then b :: fptasMergeAux cap q n [] bs (some b.1)
    else fptasMergeAux cap q n [] bs last
  | n + 1, a :: as, b :: bs, last =>
    if a.1 ≤ b.1 then
      if keepCand cap q last a.1 then a :: fptasMergeAux cap q n as (b :: bs) (some a.1)
      else fptasMergeAux cap q n as (b :: bs) last
    else
      if keepCand cap q last b.1 then b :: fptasMergeAux cap q n (a :: as) bs (some b.1)
      else fptasMergeAux cap q n (a :: as) bs last

private def fptasTableList (m : ℕ) (w : Fin m → ℕ) (cap kInv : ℕ) :
    ℕ → List (ℕ × Finset (Fin m))
  | 0 => [(0, ∅)]
  | r + 1 =>
    if h : r < m then
      let L := fptasTableList m w cap kInv r
      fptasMergeAux cap (2 * kInv * (m + 1)) (2 * L.length) L
        (L.map fun p ↦ (p.1 + w ⟨r, h⟩, insert ⟨r, h⟩ p.2)) none
    else fptasTableList m w cap kInv r

/-- Trimmed-list dynamic-programming FPTAS for Subset Sum: given `m` items with weights
`w : Fin m → ℕ`, capacity `cap`, and accuracy parameter `kInv` (relative trimming ratio
`1 / (2 * kInv * (m + 1))` for `1 ≤ kInv`), returns the feasible subset stored in the final
entry of the trimmed DP list. -/
def subsetSumFPTAS (m : ℕ) (w : Fin m → ℕ) (cap kInv : ℕ) : Finset (Fin m) :=
  ((fptasTableList m w cap kInv m).getLastD (0, ∅)).2

private lemma fptasTableList_def_eq (m : ℕ) (w : Fin m → ℕ) (cap kInv : ℕ) :
    subsetSumFPTAS m w cap kInv = ((fptasTableList m w cap kInv m).getLastD (0, ∅)).2 := rfl

/-- On `0` items, `subsetSumFPTAS` returns the empty subset `∅`. -/
@[simp] theorem subsetSumFPTAS_zero (w : Fin 0 → ℕ) (cap kInv : ℕ) :
    subsetSumFPTAS 0 w cap kInv = ∅ := by
  simp [subsetSumFPTAS, fptasTableList]

private lemma fptasMergeAux_spec {m : ℕ} (cap q : ℕ) :
    ∀ (n : ℕ) (xs ys : List (ℕ × Finset (Fin m))) (last : Option ℕ),
      xs.length + ys.length ≤ n →
      (xs.Pairwise fun a b ↦ a.1 ≤ b.1) → (ys.Pairwise fun a b ↦ a.1 ≤ b.1) →
      (∀ y, last = some y → ∀ a ∈ xs, y ≤ a.1) →
      (∀ y, last = some y → ∀ b ∈ ys, y ≤ b.1) →
      let out := fptasMergeAux cap q n xs ys last
      (∀ p ∈ out, p.1 ≤ cap ∧ (p ∈ xs ∨ p ∈ ys) ∧
        ∀ y, last = some y → y ≤ p.1 ∧ (q + 1) * y < q * p.1) ∧
      out.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ (q + 1) * a.1 < q * b.1) ∧
      (∀ c, (c ∈ xs ∨ c ∈ ys) → c.1 ≤ cap →
        (∃ y, last = some y ∧ y ≤ c.1 ∧ q * c.1 ≤ (q + 1) * y) ∨
        ∃ p ∈ out, p.1 ≤ c.1 ∧ q * c.1 ≤ (q + 1) * p.1) := by
  intro n; induction n with
  | zero =>
    intro xs ys last hlen _ _ _ _
    cases xs <;> cases ys <;> simp at hlen
    simp [fptasMergeAux]
  | succ n ih =>
    intro xs ys last hlen hxs hys hlx hly
    have hcons : ∀ (x : ℕ × Finset (Fin m)) (xs' ys' : List (ℕ × Finset (Fin m))),
        (∀ a ∈ xs', x.1 ≤ a.1) → (∀ b ∈ ys', x.1 ≤ b.1) →
        (xs'.Pairwise fun a b ↦ a.1 ≤ b.1) → (ys'.Pairwise fun a b ↦ a.1 ≤ b.1) →
        (∀ y, last = some y → ∀ a ∈ xs', y ≤ a.1) →
        (∀ y, last = some y → ∀ b ∈ ys', y ≤ b.1) →
        (∀ y, last = some y → y ≤ x.1) → xs'.length + ys'.length ≤ n →
        let stepOut := if keepCand cap q last x.1
          then x :: fptasMergeAux cap q n xs' ys' (some x.1)
          else fptasMergeAux cap q n xs' ys' last
        (∀ p ∈ stepOut, p.1 ≤ cap ∧ (p = x ∨ p ∈ xs' ∨ p ∈ ys') ∧
          ∀ y, last = some y → y ≤ p.1 ∧ (q + 1) * y < q * p.1) ∧
        stepOut.Pairwise (fun a b ↦ a.1 ≤ b.1 ∧ (q + 1) * a.1 < q * b.1) ∧
        (∀ c, (c = x ∨ c ∈ xs' ∨ c ∈ ys') → c.1 ≤ cap →
          (∃ y, last = some y ∧ y ≤ c.1 ∧ q * c.1 ≤ (q + 1) * y) ∨
          ∃ p ∈ stepOut, p.1 ≤ c.1 ∧ q * c.1 ≤ (q + 1) * p.1) := by
      intro x xs' ys' hx_xs hx_ys hxs' hys' hlx' hly' hx_lo hlen'
      dsimp only; by_cases h : keepCand cap q last x.1 = true
      · rw [ite_eq_left h]
        have h' := (keepCand_eq_true_iff cap q last x.1).mp h
        obtain ⟨ih_m, ih_p, ih_c⟩ := ih xs' ys' (some x.1) hlen' hxs' hys'
          (fun y hy a ha ↦ by cases hy; exact hx_xs a ha)
          (fun y hy b hb ↦ by cases hy; exact hx_ys b hb)
        refine ⟨fun p hp ↦ ?_, List.pairwise_cons.mpr ⟨fun p hp ↦ ?_, ih_p⟩, fun c hc hccap ↦ ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨h'.1, Or.inl rfl, fun y hy ↦ by
              subst hy; exact ⟨hx_lo y rfl, h'.2⟩⟩
          · obtain ⟨h1, h2, h3⟩ := ih_m p hp'
            have hxp := h3 x.1 rfl
            exact ⟨h1, Or.inr h2, fun y hy ↦ by
              have hxy := hx_lo y hy
              have hyx := (keepCand_eq_true_iff cap q (some y) x.1).mp (hy ▸ h)
              exact ⟨hxy.trans hxp.1, by nlinarith⟩⟩
        · have hxp := (ih_m p hp).2.2 x.1 rfl
          exact ⟨hxp.1, hxp.2⟩
        · rcases hc with hcx | hc'
          · rw [hcx]; exact Or.inr ⟨x, List.mem_cons_self .., le_rfl, by nlinarith⟩
          · rcases ih_c c hc' hccap with ⟨_, hEq, hle, hq⟩ | ⟨p, hp, hle, hq⟩
            · cases hEq; exact Or.inr ⟨x, List.mem_cons_self .., hle, hq⟩
            · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hle, hq⟩
      · rw [ite_eq_right h]
        obtain ⟨ih_m, ih_p, ih_c⟩ := ih xs' ys' last hlen' hxs' hys' hlx' hly'
        refine ⟨fun p hp ↦ let ⟨h1, h2, h3⟩ := ih_m p hp; ⟨h1, Or.inr h2, h3⟩, ih_p, ?_⟩
        rintro c (rfl | hc) hccap
        · cases hlast : last with
          | none =>
            exact absurd ((keepCand_eq_true_iff cap q none c.1).mpr ⟨hccap, trivial⟩)
              (hlast ▸ h)
          | some y =>
            have hnot : ¬ (c.1 ≤ cap ∧ (q + 1) * y < q * c.1) :=
              fun hk ↦ h ((keepCand_eq_true_iff cap q (some y) c.1).mpr hk ▸ hlast ▸ rfl)
            exact Or.inl ⟨y, rfl, hx_lo y hlast, by omega⟩
        · exact ih_c c hc hccap
    cases xs with
    | nil => cases ys with
      | nil => simp [fptasMergeAux]
      | cons b bs =>
        obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hys
        have hres := hcons b [] bs (by simp) hb .nil hbs (by simp)
          (fun y hy z hz ↦ hly y hy z (List.mem_cons_of_mem _ hz))
          (fun y hy ↦ hly y hy b (List.mem_cons_self ..))
          (by simp only [List.length_nil, List.length_cons] at hlen ⊢; omega)
        dsimp only [fptasMergeAux]
        exact ⟨fun p hp ↦ let ⟨h1, h2, h3⟩ := hres.1 p hp
          ⟨h1, h2.elim (fun r ↦ Or.inr (r ▸ List.mem_cons_self ..))
            (fun r ↦ r.elim (fun e ↦ by cases e)
              (fun e ↦ Or.inr (List.mem_cons_of_mem _ e))), h3⟩,
          hres.2.1, fun c hc hccap ↦ hres.2.2 c (hc.elim (fun e ↦ by cases e)
            (fun e ↦ (List.mem_cons.mp e).elim Or.inl (fun e' ↦ Or.inr (Or.inr e')))) hccap⟩
    | cons a as => cases ys with
      | nil =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp hxs
        have hres := hcons a as [] ha (by simp) has .nil
          (fun y hy x hx ↦ hlx y hy x (List.mem_cons_of_mem _ hx)) (by simp)
          (fun y hy ↦ hlx y hy a (List.mem_cons_self ..))
          (by simp only [List.length_nil, List.length_cons] at hlen ⊢; omega)
        dsimp only [fptasMergeAux]
        exact ⟨fun p hp ↦ let ⟨h1, h2, h3⟩ := hres.1 p hp
          ⟨h1, h2.elim (fun r ↦ Or.inl (r ▸ List.mem_cons_self ..))
            (fun r ↦ r.elim (fun e ↦ Or.inl (List.mem_cons_of_mem _ e))
              (fun e ↦ by cases e)), h3⟩,
          hres.2.1, fun c hc hccap ↦ hres.2.2 c (hc.elim
            (fun e ↦ (List.mem_cons.mp e).elim Or.inl (fun e' ↦ Or.inr (Or.inl e')))
            (fun e ↦ by cases e)) hccap⟩
      | cons b bs =>
        obtain ⟨ha, has⟩ := List.pairwise_cons.mp hxs
        obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hys
        dsimp only [fptasMergeAux]; by_cases hab : a.1 ≤ b.1
        · rw [ite_eq_left hab]
          have hres := hcons a as (b :: bs) ha (fun y hy ↦ by
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact hab
            · exact hab.trans (hb y hy')) has hys
            (fun y hy x hx ↦ hlx y hy x (List.mem_cons_of_mem _ hx)) hly
            (fun y hy ↦ hlx y hy a (List.mem_cons_self ..))
            (by simp only [List.length_cons] at hlen ⊢; omega)
          exact ⟨fun p hp ↦ let ⟨h1, h2, h3⟩ := hres.1 p hp
            ⟨h1, h2.elim (fun r ↦ Or.inl (r ▸ List.mem_cons_self ..))
              (fun r ↦ r.elim (fun e ↦ Or.inl (List.mem_cons_of_mem _ e)) Or.inr), h3⟩,
            hres.2.1, fun c hc hccap ↦ hres.2.2 c (hc.elim
              (fun e ↦ (List.mem_cons.mp e).elim Or.inl (fun e' ↦ Or.inr (Or.inl e')))
              (fun e ↦ Or.inr (Or.inr e))) hccap⟩
        · rw [ite_eq_right hab]
          have hba : b.1 ≤ a.1 := by omega
          have hres := hcons b (a :: as) bs (fun x hx ↦ by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hba
            · exact hba.trans (ha x hx')) hb hxs hbs hlx
            (fun y hy x hx ↦ hly y hy x (List.mem_cons_of_mem _ hx))
            (fun y hy ↦ hly y hy b (List.mem_cons_self ..))
            (by simp only [List.length_cons] at hlen ⊢; omega)
          exact ⟨fun p hp ↦ let ⟨h1, h2, h3⟩ := hres.1 p hp
            ⟨h1, h2.elim (fun r ↦ Or.inr (r ▸ List.mem_cons_self ..))
              (fun r ↦ r.elim Or.inl (fun e ↦ Or.inr (List.mem_cons_of_mem _ e))), h3⟩,
            hres.2.1, fun c hc hccap ↦ hres.2.2 c (hc.elim
              (fun e ↦ Or.inr (Or.inl e))
              (fun e ↦ (List.mem_cons.mp e).elim Or.inl (fun e' ↦ Or.inr (Or.inr e')))) hccap⟩

private lemma fptasTableList_inv (m : ℕ) (w : Fin m → ℕ) (cap kInv : ℕ) :
    ∀ r ≤ m,
      let L := fptasTableList m w cap kInv r
      L.Pairwise
        (fun a b ↦ a.1 ≤ b.1 ∧ (2 * kInv * (m + 1) + 1) * a.1 < 2 * kInv * (m + 1) * b.1) ∧
      (∀ p ∈ L, p.1 ≤ cap ∧ p.1 = ∑ i ∈ p.2, w i ∧ ∀ i ∈ p.2, i.1 < r) ∧
      L ≠ [] := by
  set q := 2 * kInv * (m + 1)
  intro r hr; induction r with
  | zero => simp [fptasTableList]
  | succ r ih =>
    obtain ⟨ih_pw, ih_ok, ih_ne⟩ := ih (by omega)
    have hrm : r < m := by omega
    set L := fptasTableList m w cap kInv r
    set L' := L.map fun p ↦ (p.1 + w ⟨r, hrm⟩, insert ⟨r, hrm⟩ p.2)
    have hpw1 : L.Pairwise fun a b ↦ a.1 ≤ b.1 := ih_pw.imp fun h ↦ h.1
    have hpw2 : L'.Pairwise fun a b ↦ a.1 ≤ b.1 :=
      List.pairwise_map.mpr (hpw1.imp fun h ↦ by dsimp only; omega)
    obtain ⟨hmem, hpw, hcov⟩ := fptasMergeAux_spec cap q (2 * L.length) L L' none
      (by simp [L']; omega) hpw1 hpw2 (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    have hstep : fptasTableList m w cap kInv (r + 1) =
        fptasMergeAux cap q (2 * L.length) L L' none := by simp [fptasTableList, hrm, L, L', q]
    rw [hstep]; refine ⟨hpw, fun p hp ↦ ?_, ?_⟩
    · obtain ⟨hcap, hsrc | hsrc, _⟩ := hmem p hp
      · obtain ⟨_, hsum, hlt⟩ := ih_ok p hsrc
        exact ⟨hcap, hsum, fun i hi ↦ Nat.lt_succ_of_lt (hlt i hi)⟩
      · obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hsrc
        obtain ⟨_, hsum, hlt⟩ := ih_ok p₀ hp₀
        have hnm : ⟨r, hrm⟩ ∉ p₀.2 := fun hm ↦ by
          have := hlt _ hm; dsimp only at this; omega
        refine ⟨hcap, by rw [Finset.sum_insert hnm, ← hsum, add_comm], fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi₀
        · exact Nat.lt_succ_self r
        · exact Nat.lt_succ_of_lt (hlt i hi₀)
    · obtain ⟨a, as, hEq⟩ := List.exists_cons_of_ne_nil ih_ne
      obtain ⟨hcap0, _, _⟩ := ih_ok a (hEq ▸ List.mem_cons_self ..)
      rcases hcov a (Or.inl (hEq ▸ List.mem_cons_self ..)) hcap0 with
        ⟨_, hnone, _⟩ | ⟨p, hp, _⟩
      · cases hnone
      · intro hnil; rw [hnil] at hp; cases hp

private lemma getLastD_eq_getLast_of_ne_nil {α : Type*} {L : List α} (hne : L ≠ []) (d : α) :
    L.getLastD d = L.getLast hne := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne, Option.getD_some]

private lemma le_getLastD_of_pairwise {m : ℕ} {L : List (ℕ × Finset (Fin m))}
    (hpw : L.Pairwise fun a b ↦ a.1 ≤ b.1) {p : ℕ × Finset (Fin m)} (hp : p ∈ L) :
    p.1 ≤ (L.getLastD (0, ∅)).1 := by
  induction L with
  | nil => cases hp
  | cons a as ih =>
    cases as with
    | nil =>
      rcases List.mem_cons.mp hp with rfl | h
      · exact le_rfl
      · cases h
    | cons b bs =>
      obtain ⟨ha, hbs⟩ := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hp with rfl | hmem
      · rw [getLastD_eq_getLast_of_ne_nil (List.cons_ne_nil _ (b :: bs))]
        exact ha _ (List.getLast_mem (List.cons_ne_nil _ bs))
      · exact ih hbs hmem

/-- Feasibility of `subsetSumFPTAS`: the returned subset always has total weight at most `cap`. -/
theorem sum_subsetSumFPTAS_le (m : ℕ) (w : Fin m → ℕ) (cap kInv : ℕ) :
    (∑ i ∈ subsetSumFPTAS m w cap kInv, w i) ≤ cap := by
  obtain ⟨_, hok, hne⟩ := fptasTableList_inv m w cap kInv m le_rfl
  obtain ⟨hcap, hsum, _⟩ :=
    hok _ (getLastD_eq_getLast_of_ne_nil hne (0, ∅) ▸ List.getLast_mem hne)
  rw [fptasTableList_def_eq, ← hsum]; exact hcap

private lemma one_sub_mul_le_pow (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * δ ≤ (1 - δ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have hmul : (1 - (n : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ n * (1 - δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [pow_succ]; nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (mul_nonneg h0 h0)]

/-- $(1 - 1/k_{\mathrm{inv}})$ approximation guarantee of `Computability.subsetSumFPTAS` for
every `1 ≤ kInv`. -/
theorem subsetSumFPTAS_approx (m : ℕ) (w : Fin m → ℕ) (cap kInv : ℕ) (hk : 1 ≤ kInv) :
    (1 - (kInv : ℝ)⁻¹) * (subsetSumOpt w cap : ℝ) ≤
      (∑ i ∈ subsetSumFPTAS m w cap kInv, (w i : ℝ)) := by
  set q := 2 * kInv * (m + 1)
  have hq_nat : 1 ≤ q := by dsimp only [q]; nlinarith
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set δ : ℝ := (q : ℝ)⁻¹
  have hδ0 : 0 ≤ δ := by positivity
  have h1δ : 1 ≤ 1 + δ := by linarith
  obtain ⟨T, hT_cap, hT_opt⟩ := exists_subsetSumOpt_eq w cap
  have hinv : ∀ r ≤ m, ∃ p ∈ fptasTableList m w cap kInv r,
      p.1 ≤ (∑ i ∈ T.filter (fun i : Fin m ↦ i.1 < r), w i) ∧
      ((∑ i ∈ T.filter (fun i : Fin m ↦ i.1 < r), w i : ℕ) : ℝ) ≤
        (1 + δ) ^ r * (p.1 : ℝ) := by
    intro r hr; induction r with
    | zero => refine ⟨(0, ∅), List.mem_cons_self .., Nat.zero_le _, by simp⟩
    | succ r ih =>
      obtain ⟨p, hp, hle, hrat⟩ := ih (by omega)
      have hrm : r < m := by omega
      obtain ⟨ih_pw, _, _⟩ := fptasTableList_inv m w cap kInv r (by omega)
      set L := fptasTableList m w cap kInv r
      set L' := L.map fun x ↦ (x.1 + w ⟨r, hrm⟩, insert ⟨r, hrm⟩ x.2)
      have hpw1 : L.Pairwise fun a b ↦ a.1 ≤ b.1 := ih_pw.imp fun h ↦ h.1
      have hpw2 : L'.Pairwise fun a b ↦ a.1 ≤ b.1 :=
        List.pairwise_map.mpr (hpw1.imp fun h ↦ by dsimp only; omega)
      have hcov := (fptasMergeAux_spec cap q (2 * L.length) L L' none (by simp [L']; omega)
        hpw1 hpw2 (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)).2.2
      have hstep : fptasTableList m w cap kInv (r + 1) =
          fptasMergeAux cap q (2 * L.length) L L' none := by simp [fptasTableList, hrm, L, L', q]
      rw [hstep]; set ir : Fin m := ⟨r, hrm⟩
      have hpow_ge1 : 1 ≤ (1 + δ) ^ r := one_le_pow₀ h1δ
      have hq_to_real : ∀ a b : ℕ, q * b ≤ (q + 1) * a → (b : ℝ) ≤ (1 + δ) * (a : ℝ) := by
        intro a b hab
        have hR : (q : ℝ) * (b : ℝ) ≤ ((q : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hab
        have hmul :
            (q : ℝ)⁻¹ * ((q : ℝ) * (b : ℝ)) ≤ (q : ℝ)⁻¹ * (((q : ℝ) + 1) * (a : ℝ)) :=
          mul_le_mul_of_nonneg_left hR (by positivity)
        rw [inv_mul_cancel_left₀ hq_pos.ne'] at hmul
        have hfac : (q : ℝ)⁻¹ * ((q : ℝ) + 1) = 1 + δ := by
          dsimp only [δ]; field_simp [hq_pos.ne']
        rwa [← mul_assoc, hfac] at hmul
      by_cases hir : ir ∈ T
      · have hTr_eq : (T.filter fun i : Fin m ↦ i.1 < r + 1) =
            insert ir (T.filter fun i : Fin m ↦ i.1 < r) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hiT, hilt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with h1 | h2
            · exact Or.inr ⟨hiT, h1⟩
            · exact Or.inl h2
          · rintro (hi | ⟨hiT, hilt⟩)
            · exact ⟨Fin.ext hi ▸ hir, by simp [hi, ir]⟩
            · exact ⟨hiT, Nat.lt_succ_of_lt hilt⟩
        have hnm : ir ∉ T.filter fun i : Fin m ↦ i.1 < r := by simp [ir]
        have hsum_succ : (∑ i ∈ T.filter (fun i : Fin m ↦ i.1 < r + 1), w i) =
            (∑ i ∈ T.filter (fun i : Fin m ↦ i.1 < r), w i) + w ir := by
          rw [hTr_eq, Finset.sum_insert hnm, add_comm]
        have hcand_le : p.1 + w ir ≤ cap :=
          (Nat.add_le_add_right hle (w ir)).trans (hsum_succ ▸ (Finset.sum_le_sum_of_subset
            (Finset.filter_subset _ T)).trans hT_cap)
        rcases hcov (p.1 + w ir, insert ir p.2)
            (Or.inr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hcand_le with
          ⟨_, hnone, _⟩ | ⟨p', hp', hle', hq'⟩
        · cases hnone
        · refine ⟨p', hp', hle'.trans (hsum_succ ▸ Nat.add_le_add_right hle _), ?_⟩
          rw [hsum_succ, Nat.cast_add, pow_succ]
          have h1 : ((∑ i ∈ T.filter (fun i : Fin m ↦ i.1 < r), w i : ℕ) : ℝ) + (w ir : ℝ) ≤
              (1 + δ) ^ r * ((p.1 : ℝ) + (w ir : ℝ)) := by
            nlinarith [show (0 : ℝ) ≤ w ir by positivity]
          have h2 : (1 + δ) ^ r * ((p.1 : ℝ) + (w ir : ℝ)) ≤
              (1 + δ) ^ r * ((1 + δ) * (p'.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (by simpa only [Nat.cast_add] using hq_to_real p'.1 (p.1 + w ir) hq')
              (by positivity)
          linarith [show (1 + δ) ^ r * ((1 + δ) * (p'.1 : ℝ)) =
            (1 + δ) ^ r * (1 + δ) * (p'.1 : ℝ) by ring]
      · have hTr_eq : (T.filter fun i : Fin m ↦ i.1 < r + 1) =
            T.filter fun i : Fin m ↦ i.1 < r := by
          ext i; simp only [Finset.mem_filter]
          refine ⟨fun ⟨hiT, hilt⟩ ↦ ⟨hiT, ?_⟩,
            fun ⟨hiT, hilt⟩ ↦ ⟨hiT, Nat.lt_succ_of_lt hilt⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hilt with h1 | h2
          · exact h1
          · exact absurd (show ir ∈ T from (Fin.ext h2 : i = ir) ▸ hiT) hir
        have hcand_le : p.1 ≤ cap :=
          hle.trans ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ T)).trans hT_cap)
        rcases hcov p (Or.inl hp) hcand_le with ⟨_, hnone, _⟩ | ⟨p', hp', hle', hq'⟩
        · cases hnone
        · refine ⟨p', hp', hle'.trans (hTr_eq.symm ▸ hle), ?_⟩
          rw [hTr_eq, pow_succ]
          have h2 : (1 + δ) ^ r * (p.1 : ℝ) ≤ (1 + δ) ^ r * ((1 + δ) * (p'.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hq_to_real p'.1 p.1 hq') (by positivity)
          linarith [show (1 + δ) ^ r * ((1 + δ) * (p'.1 : ℝ)) =
            (1 + δ) ^ r * (1 + δ) * (p'.1 : ℝ) by ring]
  obtain ⟨p, hp, _, hrat⟩ := hinv m le_rfl
  have hTm : (T.filter fun i : Fin m ↦ i.1 < m) = T := by ext i; simp
  rw [hTm, hT_opt] at hrat
  obtain ⟨hpw, hok, hne⟩ := fptasTableList_inv m w cap kInv m le_rfl
  have hlast_le : p.1 ≤ ((fptasTableList m w cap kInv m).getLastD (0, ∅)).1 :=
    le_getLastD_of_pairwise (hpw.imp fun h ↦ h.1) hp
  have hlast_sum :=
    (hok _ (getLastD_eq_getLast_of_ne_nil hne (0, ∅) ▸ List.getLast_mem hne)).2.1
  have hv_le : (p.1 : ℝ) ≤ ∑ i ∈ subsetSumFPTAS m w cap kInv, (w i : ℝ) := by
    rw [fptasTableList_def_eq, ← Nat.cast_sum, ← hlast_sum]; exact_mod_cast hlast_le
  have hk_pos : (0 : ℝ) < kInv := by exact_mod_cast (by omega : 0 < kInv)
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq_nat)
  have hmδ_le : (m : ℝ) * δ ≤ (kInv : ℝ)⁻¹ := by
    rw [← one_div, le_div_iff₀ hk_pos]
    have hqeq : (q : ℝ) = 2 * (kInv : ℝ) * ((m : ℝ) + 1) := by dsimp only [q]; push_cast; ring
    have hprod : (q : ℝ) * δ = 1 := mul_inv_cancel₀ hq_pos.ne'
    nlinarith [show (0 : ℝ) ≤ δ by positivity]
  have hbern := one_sub_mul_le_pow δ hδ0 hδ_le1 m
  have hprod1 : (1 - (kInv : ℝ)⁻¹) * (1 + δ) ^ m ≤ 1 := by
    have hle1 : 1 - (kInv : ℝ)⁻¹ ≤ (1 - δ) ^ m := by linarith
    have hle2 : (1 - δ) ^ m * (1 + δ) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith [sq_nonneg δ])
    nlinarith [show (0 : ℝ) ≤ (1 + δ) ^ m by positivity]
  have h1k_nn : 0 ≤ 1 - (kInv : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hk))
  have hopt_nn : 0 ≤ (subsetSumOpt w cap : ℝ) := by positivity
  have hv_nn : 0 ≤ ∑ i ∈ subsetSumFPTAS m w cap kInv, (w i : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left
    (hrat.trans (mul_le_mul_of_nonneg_left hv_le (by positivity))) h1k_nn]

/-- Canonical binary-unary input encoding `encodeProdList encodeSubsetSum unaryUnit` for the
Subset-Sum FPTAS, encoding the instance `(w, cap)` in binary and `kInv` in unary. -/
def encodeSubsetSumOptInput (inp : SubsetSumInstance × ℕ) : List (Bool ⊕ Unit) :=
  encodeProdList encodeSubsetSum unaryUnit inp

/-- Definitional unfolding of `Computability.encodeSubsetSumOptInput`. -/
lemma encodeSubsetSumOptInput_def (inp : SubsetSumInstance × ℕ) :
    encodeSubsetSumOptInput inp = encodeProdList encodeSubsetSum unaryUnit inp := by rfl

/-- Injectivity of `Computability.encodeSubsetSumOptInput`. -/
theorem encodeSubsetSumOptInput_injective : Function.Injective encodeSubsetSumOptInput := by
  rintro ⟨a₁, k₁⟩ ⟨a₂, k₂⟩ h
  have h1 : (encodeSubsetSumOptInput (a₁, k₁)).filterMap Sum.getLeft? =
      (encodeSubsetSumOptInput (a₂, k₂)).filterMap Sum.getLeft? := congrArg _ h
  have h2 : (encodeSubsetSumOptInput (a₁, k₁)).filterMap Sum.getRight? =
      (encodeSubsetSumOptInput (a₂, k₂)).filterMap Sum.getRight? := congrArg _ h
  simp only [encodeSubsetSumOptInput_def, encodeProdList_def, List.filterMap_append,
    List.filterMap_map, Function.comp_def, Sum.getLeft?_inl, Sum.getLeft?_inr,
    Sum.getRight?_inl, Sum.getRight?_inr, List.filterMap_some, List.filterMap_none,
    List.append_nil, List.nil_append] at h1 h2
  have hk : k₁ = k₂ := by
    have hl := congrArg List.length h2; rwa [length_unaryUnit, length_unaryUnit] at hl
  exact Prod.ext (encodeSubsetSum_injective h1) hk

/-- Equality characterization for `Computability.encodeSubsetSumOptInput`. -/
@[simp] lemma encodeSubsetSumOptInput_eq_iff (a₁ a₂ : SubsetSumInstance × ℕ) :
    encodeSubsetSumOptInput a₁ = encodeSubsetSumOptInput a₂ ↔ a₁ = a₂ :=
  encodeSubsetSumOptInput_injective.eq_iff

private lemma pow_fptas_len_bound {m : ℕ} (cap q : ℕ) (L : List (ℕ × Finset (Fin m)))
    (hpw : L.Pairwise fun a b ↦ a.1 ≤ b.1 ∧ (q + 1) * a.1 < q * b.1)
    (hcap : ∀ p ∈ L, p.1 ≤ cap) :
    L.length ≤ 2 + (q + 1) * ((encodeBinaryNat cap).length + 1) := by
  have hpow_step : ∀ (t : ℕ) (l : List (ℕ × Finset (Fin m))),
      l.Pairwise (fun a b ↦ (q + 1) * a.1 < q * b.1) → (∀ p ∈ l, 1 ≤ p.1) →
      ∀ a ∈ l.head?, t + 1 ≤ l.length →
        ∀ b ∈ l.getLast?, ((q + 1 : ℝ) / (q : ℝ)) ^ t * (a.1 : ℝ) ≤ (b.1 : ℝ) := by
    intro t; induction t with
    | zero =>
      intro l hpw'' _ a ha _ b hb; simp only [pow_zero, one_mul]
      cases l with
      | nil => cases ha
      | cons x xs' =>
        rw [List.head?_cons, Option.mem_some_iff] at ha; subst ha
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_some_iff] at hb
        subst hb
        rcases List.mem_cons.mp (List.getLast_mem (List.cons_ne_nil x xs')) with hEq | hmem
        · rw [hEq]
        · exact_mod_cast ((List.pairwise_cons.mp hpw'').1 _ hmem |> fun h ↦ by nlinarith :
            x.1 ≤ (List.getLast (x :: xs') (List.cons_ne_nil x xs')).1)
    | succ t ih =>
      intro l hpw'' hpos'' a ha hlen b hb
      cases l with
      | nil => simp at hlen
      | cons x xs' =>
        rw [List.head?_cons, Option.mem_some_iff] at ha; subst ha
        cases xs' with
        | nil => simp at hlen
        | cons y ys' =>
          obtain ⟨hx_rel, hys_pw⟩ := List.pairwise_cons.mp hpw''
          have hxy : (q + 1) * x.1 < q * y.1 := hx_rel y (List.mem_cons_self ..)
          have hq_pos : 0 < q := by
            have hx1 := hpos'' x (List.mem_cons_self ..)
            rcases eq_or_ne q 0 with rfl | _
            · simp at hxy
            · omega
          rw [List.getLast?_cons_cons] at hb
          have hih := ih (y :: ys') hys_pw (fun p hp ↦ hpos'' p (List.mem_cons_of_mem _ hp))
            y rfl (by simp at hlen ⊢; omega) b hb
          have hxyR : ((q + 1 : ℝ) / (q : ℝ)) * (x.1 : ℝ) ≤ (y.1 : ℝ) := by
            have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
            rw [div_mul_eq_mul_div, div_le_iff₀ hqR]
            have : ((q + 1 : ℕ) : ℝ) * (x.1 : ℝ) ≤ (q : ℝ) * (y.1 : ℝ) := by exact_mod_cast hxy.le
            push_cast at this; linarith
          calc ((q + 1 : ℝ) / (q : ℝ)) ^ (t + 1) * (x.1 : ℝ)
              = ((q + 1 : ℝ) / (q : ℝ)) ^ t * (((q + 1 : ℝ) / (q : ℝ)) * (x.1 : ℝ)) := by
                  rw [pow_succ, mul_assoc]
            _ ≤ ((q + 1 : ℝ) / (q : ℝ)) ^ t * (y.1 : ℝ) :=
                  mul_le_mul_of_nonneg_left hxyR (by positivity)
            _ ≤ (b.1 : ℝ) := hih
  cases L with
  | nil => simp
  | cons a as =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hpw
    have hpos : ∀ p ∈ as, 1 ≤ p.1 := fun p hp ↦ by
      have hrel := ha p hp
      rcases eq_or_ne p.1 0 with h0 | _ <;> [rw [h0] at hrel; skip] <;> omega
    cases as with
    | nil => simp; omega
    | cons x xs' =>
      by_contra hgt
      set Lc := (encodeBinaryNat cap).length
      have hmulLc : (q + 1) * (Lc + 1) = (q + 1) * Lc + q + 1 := by ring
      have hlen_ge : (q + 1) * Lc + 2 ≤ (x :: xs').length := by
        simp only [List.length_cons] at hgt ⊢; omega
      have hq_pos : 0 < q := by
        cases xs' with
        | nil => simp at hlen_ge
        | cons y ys' =>
          have hxy := (List.pairwise_cons.mp has).1 y (List.mem_cons_self ..)
          have hx1 := hpos x (List.mem_cons_self ..)
          rcases eq_or_ne q 0 with rfl | _ <;> [simp at hxy; omega]
      have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
      set b := (x :: xs').getLast (List.cons_ne_nil x xs')
      have hratio := hpow_step ((q + 1) * Lc + 1) (x :: xs') (has.imp fun h ↦ h.2) hpos x rfl
        hlen_ge b (List.getLast?_eq_some_getLast (List.cons_ne_nil x xs'))
      have hx1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast hpos x (List.mem_cons_self ..)
      have hbc : (b.1 : ℝ) < (2 : ℝ) ^ Lc := by
        have h1 : b.1 ≤ cap := hcap b (List.mem_cons_of_mem _ (List.getLast_mem _))
        have h2 : cap < 2 ^ Lc := by
          have h := binVal_lt_two_pow (encodeBinaryNat cap); rwa [binVal_encodeBinaryNat] at h
        exact_mod_cast h1.trans_lt h2
      have hbase : (2 : ℝ) ≤ ((q + 1 : ℝ) / (q : ℝ)) ^ (q + 1) := by
        rw [show (q + 1 : ℝ) / (q : ℝ) = 1 + (q : ℝ)⁻¹ by field_simp [hqR.ne']]
        have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q : ℝ)⁻¹ ≤ (1 + (q : ℝ)⁻¹) ^ n := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ihn =>
            push_cast; rw [pow_succ]
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity)
              (show (0 : ℝ) ≤ (q : ℝ)⁻¹ by positivity), show (0 : ℝ) ≤ (q : ℝ)⁻¹ by positivity]
        have hge2 : (2 : ℝ) ≤ 1 + ((q + 1 : ℕ) : ℝ) * (q : ℝ)⁻¹ := by
          push_cast; field_simp [hqR.ne']; linarith
        linarith [hbern (q + 1)]
      have hpow_ge : (2 : ℝ) ^ Lc ≤ ((q + 1 : ℝ) / (q : ℝ)) ^ ((q + 1) * Lc + 1) := by
        have hge1 : (1 : ℝ) ≤ (q + 1 : ℝ) / (q : ℝ) := by rw [one_le_div hqR]; linarith
        calc (2 : ℝ) ^ Lc ≤ (((q + 1 : ℝ) / (q : ℝ)) ^ (q + 1)) ^ Lc :=
              pow_le_pow_left₀ (by positivity) hbase Lc
          _ = ((q + 1 : ℝ) / (q : ℝ)) ^ ((q + 1) * Lc) := (pow_mul _ _ _).symm
          _ ≤ ((q + 1 : ℝ) / (q : ℝ)) ^ ((q + 1) * Lc + 1) := by
              rw [pow_succ]
              nlinarith
                [show (0 : ℝ) ≤ ((q + 1 : ℝ) / (q : ℝ)) ^ ((q + 1) * Lc) by positivity]
      have hge_x : ((q + 1 : ℝ) / (q : ℝ)) ^ ((q + 1) * Lc + 1) ≤ (b.1 : ℝ) := by
        nlinarith [show (0 : ℝ) ≤ ((q + 1 : ℝ) / (q : ℝ)) ^ ((q + 1) * Lc + 1) by positivity]
      linarith

private def encodeListTable {m : ℕ} (W : ℕ) (L : List (ℕ × Finset (Fin m))) : List Bool :=
  L.flatMap fun p ↦
    padBitsRight W (encodeBinaryNat p.1) ++
      (List.range m).map (fun j ↦ decide (∃ h : j < m, (⟨j, h⟩ : Fin m) ∈ p.2))

private lemma length_encodeListTable {m : ℕ} (W : ℕ) (L : List (ℕ × Finset (Fin m))) :
    (encodeListTable W L).length = L.length * (W + m) := by
  induction L with
  | nil => simp [encodeListTable]
  | cons p ps ih =>
    simp only [encodeListTable, List.flatMap_cons, List.length_append, length_padBitsRight,
      List.length_map, List.length_range, List.length_cons] at ih ⊢
    linarith

private lemma readSlice_append_drop {a b : List Bool} {k len : ℕ} (h : a.length ≤ k) :
    readSlice (a ++ b) k len = readSlice b (k - a.length) len := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [length_readSlice] at hj
  simp only [readSlice_def, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    show k + j = a.length + (k - a.length + j) by omega,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private lemma readSlice_encodeListTable {m : ℕ} (W : ℕ) (L : List (ℕ × Finset (Fin m)))
    (hL : ∀ p ∈ L, p.1 < 2 ^ W) (i : ℕ) (hi : i < L.length) :
    binVal (readSlice (encodeListTable W L) (i * (W + m)) W) = (L[i]'hi).1 ∧
    readSlice (encodeListTable W L) (i * (W + m) + W) m =
      (List.range m).map (fun j ↦ decide (∃ h : j < m, (⟨j, h⟩ : Fin m) ∈ (L[i]'hi).2)) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    let cell := padBitsRight W (encodeBinaryNat p.1) ++
      (List.range m).map (fun j ↦ decide (∃ h : j < m, (⟨j, h⟩ : Fin m) ∈ p.2))
    have hcell_len : cell.length = W + m := by simp [cell]
    have heq : encodeListTable W (p :: ps) = cell ++ encodeListTable W ps := rfl
    cases i with
    | zero =>
      simp only [Nat.zero_mul, zero_add, List.getElem_cons_zero]
      have hr1 : readSlice (cell ++ encodeListTable W ps) 0 W =
          padBitsRight W (encodeBinaryNat p.1) := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        rw [length_readSlice] at hj
        simp only [readSlice_def, List.getElem_map, List.getElem_range, zero_add,
          List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [cell]; omega : j < cell.length),
          cell, List.getElem?_append_left (by simp [hj] : j < (padBitsRight W _).length),
          List.getElem?_eq_getElem (by simp [hj] : j < (padBitsRight W _).length),
          Option.getD_some]
      have hr2 : readSlice (cell ++ encodeListTable W ps) W m =
          (List.range m).map (fun j ↦ decide (∃ h : j < m, (⟨j, h⟩ : Fin m) ∈ p.2)) := by
        refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
        rw [length_readSlice] at hj
        simp only [readSlice_def, List.getElem_map, List.getElem_range,
          List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by simp [cell]; omega : W + j < cell.length),
          cell, List.getElem?_append_right (by simp : (padBitsRight W _).length ≤ W + j),
          length_padBitsRight, Nat.add_sub_cancel_left]
        have hj_rng : j < (List.range m).length := by simp [hj]
        simp [List.getElem?_eq_getElem hj_rng]
      rw [heq, hr1, hr2, binVal_padBitsRight (by simpa using hL p (List.mem_cons_self ..)),
        binVal_encodeBinaryNat]
      exact ⟨rfl, rfl⟩
    | succ i' =>
      have hi' : i' < ps.length := by simpa using hi
      have hoff1 : (i' + 1) * (W + m) = cell.length + i' * (W + m) := by rw [hcell_len]; ring
      have hoff2 : (i' + 1) * (W + m) + W = cell.length + (i' * (W + m) + W) := by
        rw [hcell_len]; ring
      rw [heq, hoff2, hoff1,
        readSlice_append_drop (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        readSlice_append_drop (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) i' hi'

private def fptasMergeBinStep (W m : ℕ) (capBits qBits q1Bits wBit tbl : List Bool) (r : ℕ)
    (st : List Bool) : List Bool :=
  let cellW := W + m; let numOld := tbl.length / cellW
  let ptrA := ((List.range numOld).filter fun j ↦ st.getD j false).length
  let ptrB := ((List.range numOld).filter fun j ↦ st.getD (numOld + j) false).length
  let outLen := (st.length - 2 * numOld) / cellW
  let hasA := decide (ptrA < numOld); let hasB := decide (ptrB < numOld)
  let vA := readSlice tbl (ptrA * cellW) W; let sA := readSlice tbl (ptrA * cellW + W) m
  let vB := binAdd (readSlice tbl (ptrB * cellW) W) wBit
  let sB := (List.range m).map fun j ↦
    (readSlice tbl (ptrB * cellW + W) m).getD j false || decide (j = r)
  if !hasA && !hasB then st
  else
    let pickA := hasA && (!hasB || binLe vA vB)
    let candV := if pickA then vA else vB; let candS := if pickA then sA else sB
    let nextPtrA := if pickA then ptrA + 1 else ptrA
    let nextPtrB := if pickA then ptrB else ptrB + 1
    let hdr := (List.range numOld).map (fun j ↦ decide (j < nextPtrA)) ++
      (List.range numOld).map (fun j ↦ decide (j < nextPtrB))
    let outCells := readSlice st (2 * numOld) (outLen * cellW)
    let keep := binLe candV capBits && (decide (outLen = 0) ||
      !binLe (binMul qBits candV)
        (binMul q1Bits (readSlice outCells ((outLen - 1) * cellW) W)))
    let nextOut := if keep then outCells ++ padBitsRight W candV ++ padBitsRight m candS
      else outCells
    hdr ++ nextOut

private def fptasMergeBin (W m : ℕ) (capBits qBits q1Bits wBit tbl : List Bool) (r : ℕ) :
    List Bool :=
  let numOld := tbl.length / (W + m)
  let finalSt := iterTableDP (fun _ : List Bool ↦ 2 * numOld)
    (fun _ ↦ List.replicate (2 * numOld) false)
    (fun p ↦ fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r p.2) tbl
  readSlice finalSt (2 * numOld) (finalSt.length - 2 * numOld)

private lemma count_range_lt (n k : ℕ) (hk : k ≤ n) :
    ((List.range n).filter fun j ↦ decide (j < k)).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkn : k = n + 1
    · subst hkn
      rw [List.filter_eq_self.mpr fun j hj ↦
        decide_eq_true (by have := List.mem_range.mp hj; omega)]
      simp
    · simp [ih (by omega), show ¬ n < k by omega]

private lemma list_bool_ext_of_binVal {u v : List Bool} (hl : u.length = v.length)
    (hv : binVal u = binVal v) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hl
  | cons b bs ih =>
    cases v with
    | nil => simp at hl
    | cons c cs =>
      simp only [binVal_cons] at hv
      have hbc : b = c := by cases b <;> cases c <;> simp_all <;> omega
      subst hbc; congr 1; exact ih (by simpa using hl) (by omega)

private lemma fptasMergeBin_eq_encodeListTable {m : ℕ} (W cap q r : ℕ) (hr : r < m)
    (w : Fin m → ℕ) (L : List (ℕ × Finset (Fin m)))
    (hW_cap : cap < 2 ^ W) (hL_cap : ∀ p ∈ L, p.1 ≤ cap) :
    fptasMergeBin W m (encodeBinaryNat cap) (encodeBinaryNat q) (encodeBinaryNat (q + 1))
      (encodeBinaryNat (w ⟨r, hr⟩)) (encodeListTable W L) r =
    encodeListTable W (fptasMergeAux cap q (2 * L.length) L
      (L.map fun p ↦ (p.1 + w ⟨r, hr⟩, insert ⟨r, hr⟩ p.2)) none) := by
  set tbl := encodeListTable W L; set cellW := W + m
  set capBits := encodeBinaryNat cap; set qBits := encodeBinaryNat q
  set q1Bits := encodeBinaryNat (q + 1); set wBit := encodeBinaryNat (w ⟨r, hr⟩)
  set L' := L.map fun p ↦ (p.1 + w ⟨r, hr⟩, insert ⟨r, hr⟩ p.2)
  have hcellW_pos : 0 < cellW := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; exact (Nat.not_lt_zero r hr).elim
  have hnumOld : tbl.length / cellW = L.length := by
    rw [length_encodeListTable, Nat.mul_div_cancel _ hcellW_pos]
  have hL_W : ∀ p ∈ L, p.1 < 2 ^ W := fun p hp ↦ (hL_cap p hp).trans_lt hW_cap
  let mkHdr (a b : ℕ) : List Bool :=
    (List.range L.length).map (fun j ↦ decide (j < a)) ++
      (List.range L.length).map (fun j ↦ decide (j < b))
  have hhdr_len : ∀ a b, (mkHdr a b).length = 2 * L.length := fun a b ↦ by simp [mkHdr]; omega
  have hstep_sim : ∀ (k iA iB : ℕ) (acc : List (ℕ × Finset (Fin m))),
      iA ≤ L.length → iB ≤ L.length → k = (L.length - iA) + (L.length - iB) →
      (∀ p ∈ acc, p.1 < 2 ^ W) →
      let last := (acc.getLast?).map Prod.fst
      let st0 := mkHdr iA iB ++ encodeListTable W acc
      let stF := iterUnary (fun p : (List Bool × ℕ) × List Bool ↦
        fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r p.2) (fun _ ↦ st0) tbl k
      readSlice stF (2 * L.length) (stF.length - 2 * L.length) =
        encodeListTable W (acc ++ fptasMergeAux cap q k (L.drop iA) (L'.drop iB) last) := by
    intro k; induction k with
    | zero =>
      intro iA iB acc hiA hiB hk _
      have hA : iA = L.length := by omega
      have hB : iB = L.length := by omega
      subst hA; subst hB; dsimp only; simp only [iterUnary_zero, fptasMergeAux, List.append_nil]
      rw [show (mkHdr L.length L.length ++ encodeListTable W acc).length - 2 * L.length =
          (encodeListTable W acc).length by rw [List.length_append, hhdr_len]; omega,
        ← hhdr_len L.length L.length, readSlice_append_drop le_rfl, Nat.sub_self]
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [length_readSlice] at hj
      simp [readSlice_def, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    | succ k ih =>
      intro iA iB acc hiA hiB hk hacc
      set last := (acc.getLast?).map Prod.fst
      set st0 := mkHdr iA iB ++ encodeListTable W acc
      have hshift : ∀ (stepFn : List Bool → List Bool) (x s : List Bool) (n : ℕ),
          iterUnary (fun p : (List Bool × ℕ) × List Bool ↦ stepFn p.2) (fun _ ↦ s) x (n + 1) =
          iterUnary (fun p : (List Bool × ℕ) × List Bool ↦ stepFn p.2)
            (fun _ ↦ stepFn s) x n := by
        intro stepFn x s n; induction n with
        | zero => simp
        | succ n ihn => rw [iterUnary_succ, ihn]; symm; exact iterUnary_succ _ _ _ _
      dsimp only
      rw [hshift (fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r) tbl st0 k]
      have hptrA : ((List.range L.length).filter fun j ↦ st0.getD j false).length = iA := by
        rw [List.filter_congr (q := fun j ↦ decide (j < iA)) fun j hj ↦ ?_,
          count_range_lt L.length iA hiA]
        have hj' : j < L.length := List.mem_range.mp hj
        simp only [st0, mkHdr, List.append_assoc, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by simp [hj']),
          List.getElem?_eq_getElem (by simp [hj'])]
        simp
      have hptrB : ((List.range L.length).filter fun j ↦
          st0.getD (L.length + j) false).length = iB := by
        rw [List.filter_congr (q := fun j ↦ decide (j < iB)) fun j hj ↦ ?_,
          count_range_lt L.length iB hiB]
        have hj' : j < L.length := List.mem_range.mp hj
        simp only [st0, mkHdr, List.append_assoc, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
          Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [hj']),
          List.getElem?_eq_getElem (by simp [hj'])]
        simp
      have houtLen : (st0.length - 2 * L.length) / cellW = acc.length := by
        rw [show st0.length = 2 * L.length + (encodeListTable W acc).length by
          rw [List.length_append, hhdr_len], Nat.add_sub_cancel_left,
          length_encodeListTable, Nat.mul_div_cancel _ hcellW_pos]
      have houtCells : readSlice st0 (2 * L.length) (acc.length * cellW) =
          encodeListTable W acc := by
        rw [show st0 = mkHdr iA iB ++ encodeListTable W acc from rfl,
          show 2 * L.length = (mkHdr iA iB).length from (hhdr_len iA iB).symm,
          readSlice_append_drop le_rfl, Nat.sub_self]
        refine List.ext_getElem (by rw [length_readSlice, length_encodeListTable]) fun j hj _ ↦ ?_
        rw [length_readSlice] at hj
        simp [readSlice_def, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [length_encodeListTable]; exact hj)]
      have hkeep_iff : ∀ (cV : List Bool) (v : ℕ), binVal cV = v →
          ((binLe cV capBits && (decide (acc.length = 0) || !binLe (binMul qBits cV)
            (binMul q1Bits (readSlice (encodeListTable W acc) ((acc.length - 1) * cellW) W)))) =
            true ↔ keepCand cap q last v = true) := by
        intro cV v hv
        rw [keepCand_eq_true_iff]
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
          binLe_eq_decide, decide_eq_true_eq, binVal_binMul, hv, capBits, qBits, q1Bits,
          binVal_encodeBinaryNat]
        refine and_congr_right fun _ ↦ ?_
        cases hacc_eq : acc with
        | nil => simp [last, hacc_eq]
        | cons x xs =>
          have hlast_some : last = some ((x :: xs).getLast (List.cons_ne_nil x xs)).1 := by
            simp [last, hacc_eq, List.getLast?_eq_some_getLast]
          have hlv : binVal (readSlice (encodeListTable W (x :: xs))
              (((x :: xs).length - 1) * cellW) W) =
              ((x :: xs).getLast (List.cons_ne_nil x xs)).1 := by
            rw [List.getLast_eq_getElem]
            exact (readSlice_encodeListTable W (x :: xs) (hacc_eq ▸ hacc)
              ((x :: xs).length - 1) (by simp)).1
          rw [hlast_some, hlv]
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or,
            ne_eq, decide_eq_true_eq]
          exact Nat.not_le
      have hcand_cell : ∀ (cV cS : List Bool) (v : ℕ) (S : Finset (Fin m)),
          binVal cV = v → v ≤ cap →
          cS = (List.range m).map (fun j ↦ decide (∃ h : j < m, (⟨j, h⟩ : Fin m) ∈ S)) →
          encodeListTable W acc ++ padBitsRight W cV ++ padBitsRight m cS =
            encodeListTable W (acc ++ [(v, S)]) := fun cV cS v S hv hvc hcS ↦ by
        have hvW : v < 2 ^ W := hvc.trans_lt hW_cap
        have hpV : padBitsRight W cV = padBitsRight W (encodeBinaryNat v) :=
          list_bool_ext_of_binVal (by simp) (by
            rw [binVal_padBitsRight (hv ▸ hvW), binVal_padBitsRight (by simpa using hvW),
              binVal_encodeBinaryNat, hv])
        have hpS : padBitsRight m cS = cS := by
          rw [padBitsRight_def, hcS, List.take_of_length_le (by simp), List.length_map,
            List.length_range, Nat.sub_self, List.replicate_zero, List.append_nil]
        rw [hpV, hpS, hcS, List.append_assoc]; simp [encodeListTable, List.flatMap_append]
      have hsB_eq : ∀ hB : iB < L.length, ((List.range m).map fun j ↦
          (readSlice tbl (iB * cellW + W) m).getD j false || decide (j = r)) =
          (List.range m).map fun j ↦
            decide (∃ h : j < m, (⟨j, h⟩ : Fin m) ∈ insert ⟨r, hr⟩ (L[iB]'hB).2) :=
          fun hB ↦ by
        have hrdB := readSlice_encodeListTable W L hL_W iB hB
        refine List.map_congr_left fun j hj ↦ ?_
        have hjm : j < m := List.mem_range.mp hj
        rw [hrdB.2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjm]),
          Option.getD_some, List.getElem_map, List.getElem_range, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert, Fin.ext_iff]
        exact ⟨fun h ↦ ⟨hjm, h.elim (fun ⟨_, hmem⟩ ↦ Or.inr hmem) Or.inl⟩,
          fun ⟨_, h⟩ ↦ h.elim Or.inr (fun hmem ↦ Or.inl ⟨hjm, hmem⟩)⟩
      have hbranch : ∀ (iA' iB' : ℕ) (cV cS : List Bool) (cand : ℕ × Finset (Fin m))
          (xs' ys' : List (ℕ × Finset (Fin m))),
          iA' ≤ L.length → iB' ≤ L.length → k = (L.length - iA') + (L.length - iB') →
          xs' = L.drop iA' → ys' = L'.drop iB' → binVal cV = cand.1 →
          cS = (List.range m).map (fun j ↦ decide (∃ h : j < m, (⟨j, h⟩ : Fin m) ∈ cand.2)) →
          let keepB := binLe cV capBits &&
            (decide (acc.length = 0) || !binLe (binMul qBits cV)
              (binMul q1Bits (readSlice (encodeListTable W acc) ((acc.length - 1) * cellW) W)))
          let st1 := mkHdr iA' iB' ++
            if keepB then encodeListTable W acc ++ padBitsRight W cV ++ padBitsRight m cS
            else encodeListTable W acc
          let stF := iterUnary (fun p : (List Bool × ℕ) × List Bool ↦
            fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r p.2) (fun _ ↦ st1) tbl k
          readSlice stF (2 * L.length) (stF.length - 2 * L.length) =
            encodeListTable W (acc ++ if keepCand cap q last cand.1
              then cand :: fptasMergeAux cap q k xs' ys' (some cand.1)
              else fptasMergeAux cap q k xs' ys' last) := by
        intro iA' iB' cV cS cand xs' ys' hiA' hiB' hk' hxs' hys' hv hcS
        dsimp only; subst hxs'; subst hys'
        by_cases hkp : keepCand cap q last cand.1 = true
        · have hkpB := (hkeep_iff cV cand.1 hv).mpr hkp
          have hcap_le : cand.1 ≤ cap := ((keepCand_eq_true_iff cap q last cand.1).mp hkp).1
          rw [ite_eq_left hkpB, ite_eq_left hkp,
            hcand_cell cV cS cand.1 cand.2 hv hcap_le hcS]
          have hih := ih iA' iB' (acc ++ [cand]) hiA' hiB' hk' fun p hp ↦ by
            rcases List.mem_append.mp hp with h1 | h2
            · exact hacc p h1
            · rw [List.mem_singleton] at h2; subst h2; exact hcap_le.trans_lt hW_cap
          have hlast' : ((acc ++ [cand]).getLast?).map Prod.fst = some cand.1 := by simp
          rw [hlast'] at hih
          rw [hih, List.append_assoc, List.cons_append, List.nil_append]
        · have hkpB : ¬ ((binLe cV capBits && (decide (acc.length = 0) ||
              !binLe (binMul qBits cV) (binMul q1Bits (readSlice (encodeListTable W acc)
                ((acc.length - 1) * cellW) W)))) = true) :=
            fun h ↦ hkp ((hkeep_iff cV cand.1 hv).mp h)
          rw [ite_eq_right hkpB, ite_eq_right hkp]
          exact ih iA' iB' acc hiA' hiB' hk' hacc
      by_cases hA : iA < L.length <;> by_cases hB : iB < L.length
      · have hdA : L.drop iA = L[iA] :: L.drop (iA + 1) := List.drop_eq_getElem_cons hA
        have hdB : L'.drop iB = L'[iB]'(by simp [L', hB]) :: L'.drop (iB + 1) :=
          List.drop_eq_getElem_cons (by simp [L', hB])
        have hrdA := readSlice_encodeListTable W L hL_W iA hA
        have hrdB := readSlice_encodeListTable W L hL_W iB hB
        have hvA_val : binVal (readSlice tbl (iA * cellW) W) = (L[iA]'hA).1 := by
          dsimp only [tbl, cellW]; exact hrdA.1
        have hvB_eq : binVal (binAdd (readSlice tbl (iB * cellW) W) wBit) =
            (L[iB]'hB).1 + w ⟨r, hr⟩ := by rw [binVal_binAdd, hrdB.1, binVal_encodeBinaryNat]
        have hL'get : L'[iB]'(by simp [L', hB]) =
            ((L[iB]'hB).1 + w ⟨r, hr⟩, insert ⟨r, hr⟩ (L[iB]'hB).2) := by simp [L']
        rw [hdA, hdB, hL'get, fptasMergeAux]
        by_cases hcmp : (L[iA]'hA).1 ≤ (L[iB]'hB).1 + w ⟨r, hr⟩
        · have hpick : binLe (readSlice tbl (iA * cellW) W)
              (binAdd (readSlice tbl (iB * cellW) W) wBit) = true := by
            rw [binLe_eq_decide, hvA_val, hvB_eq]; exact decide_eq_true hcmp
          have hst1 : fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r st0 =
              mkHdr (iA + 1) iB ++
                if (binLe (readSlice tbl (iA * cellW) W) capBits && (decide (acc.length = 0) ||
                  !binLe (binMul qBits (readSlice tbl (iA * cellW) W))
                    (binMul q1Bits (readSlice (encodeListTable W acc)
                      ((acc.length - 1) * cellW) W)))) = true then
                  encodeListTable W acc ++ padBitsRight W (readSlice tbl (iA * cellW) W) ++
                    padBitsRight m (readSlice tbl (iA * cellW + W) m)
                else encodeListTable W acc := by
            dsimp only [cellW] at hpick
            dsimp only [fptasMergeBinStep]
            rw [hnumOld, hptrA, hptrB, houtLen, houtCells]
            simp only [decide_eq_true hA, decide_eq_true hB, Bool.not_true, Bool.and_self,
              Bool.false_eq_true, ↓reduceIte, Bool.false_or, hpick]
            rfl
          rw [hst1, ite_eq_left hcmp]
          exact hbranch (iA + 1) iB _ _ (L[iA]'hA) _ _ (by omega) hiB (by omega) rfl
            (hdB.trans (by rw [hL'get])).symm hvA_val hrdA.2
        · have hpick : binLe (readSlice tbl (iA * cellW) W)
              (binAdd (readSlice tbl (iB * cellW) W) wBit) = false := by
            rw [binLe_eq_decide, hvA_val, hvB_eq]; exact decide_eq_false hcmp
          have hst1 : fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r st0 =
              mkHdr iA (iB + 1) ++
                if (binLe (binAdd (readSlice tbl (iB * cellW) W) wBit) capBits &&
                  (decide (acc.length = 0) ||
                    !binLe (binMul qBits (binAdd (readSlice tbl (iB * cellW) W) wBit))
                      (binMul q1Bits (readSlice (encodeListTable W acc)
                        ((acc.length - 1) * cellW) W)))) = true then
                  encodeListTable W acc ++
                    padBitsRight W (binAdd (readSlice tbl (iB * cellW) W) wBit) ++
                    padBitsRight m ((List.range m).map fun j ↦
                      (readSlice tbl (iB * cellW + W) m).getD j false || decide (j = r))
                else encodeListTable W acc := by
            dsimp only [cellW] at hpick
            dsimp only [fptasMergeBinStep]
            rw [hnumOld, hptrA, hptrB, houtLen, houtCells]
            simp only [decide_eq_true hA, decide_eq_true hB, Bool.not_true, Bool.and_self,
              Bool.false_eq_true, ↓reduceIte, Bool.false_or, hpick]
            rfl
          rw [hst1, ite_eq_right hcmp]
          exact hbranch iA (iB + 1) _ _
            ((L[iB]'hB).1 + w ⟨r, hr⟩, insert ⟨r, hr⟩ (L[iB]'hB).2)
            _ _ hiA (by omega) (by omega) hdA.symm rfl hvB_eq (hsB_eq hB)
      · have hdA : L.drop iA = L[iA] :: L.drop (iA + 1) := List.drop_eq_getElem_cons hA
        have hdB : L'.drop iB = [] := List.drop_of_length_le (by simp [L']; omega)
        have hrdA := readSlice_encodeListTable W L hL_W iA hA
        have hvA_val : binVal (readSlice tbl (iA * cellW) W) = (L[iA]'hA).1 := by
          dsimp only [tbl, cellW]; exact hrdA.1
        have hst1 : fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r st0 =
            mkHdr (iA + 1) iB ++
              if (binLe (readSlice tbl (iA * cellW) W) capBits && (decide (acc.length = 0) ||
                !binLe (binMul qBits (readSlice tbl (iA * cellW) W))
                  (binMul q1Bits (readSlice (encodeListTable W acc)
                    ((acc.length - 1) * cellW) W)))) = true then
                encodeListTable W acc ++ padBitsRight W (readSlice tbl (iA * cellW) W) ++
                  padBitsRight m (readSlice tbl (iA * cellW + W) m)
              else encodeListTable W acc := by
          dsimp only [fptasMergeBinStep]
          rw [hnumOld, hptrA, hptrB, houtLen, houtCells]
          simp only [decide_eq_true hA, decide_eq_false hB, Bool.not_true, Bool.not_false,
            Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.true_and]
          rfl
        rw [hdA, hdB, fptasMergeAux, hst1]
        exact hbranch (iA + 1) iB _ _ (L[iA]'hA) _ _
          (by omega) hiB (by omega) rfl hdB.symm hvA_val hrdA.2
      · have hdA : L.drop iA = [] := List.drop_of_length_le (by omega)
        have hdB : L'.drop iB = L'[iB]'(by simp [L', hB]) :: L'.drop (iB + 1) :=
          List.drop_eq_getElem_cons (by simp [L', hB])
        have hrdB := readSlice_encodeListTable W L hL_W iB hB
        have hvB_eq : binVal (binAdd (readSlice tbl (iB * cellW) W) wBit) =
            (L[iB]'hB).1 + w ⟨r, hr⟩ := by rw [binVal_binAdd, hrdB.1, binVal_encodeBinaryNat]
        have hL'get : L'[iB]'(by simp [L', hB]) =
            ((L[iB]'hB).1 + w ⟨r, hr⟩, insert ⟨r, hr⟩ (L[iB]'hB).2) := by simp [L']
        have hst1 : fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r st0 =
            mkHdr iA (iB + 1) ++
              if (binLe (binAdd (readSlice tbl (iB * cellW) W) wBit) capBits &&
                (decide (acc.length = 0) ||
                  !binLe (binMul qBits (binAdd (readSlice tbl (iB * cellW) W) wBit))
                    (binMul q1Bits (readSlice (encodeListTable W acc)
                      ((acc.length - 1) * cellW) W)))) = true then
                encodeListTable W acc ++
                  padBitsRight W (binAdd (readSlice tbl (iB * cellW) W) wBit) ++
                  padBitsRight m ((List.range m).map fun j ↦
                    (readSlice tbl (iB * cellW + W) m).getD j false || decide (j = r))
              else encodeListTable W acc := by
          dsimp only [fptasMergeBinStep]
          rw [hnumOld, hptrA, hptrB, houtLen, houtCells]
          simp only [decide_eq_false hA, decide_eq_true hB, Bool.not_false, Bool.not_true,
            Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rfl
        rw [hdA, hdB, hL'get, fptasMergeAux, hst1]
        exact hbranch iA (iB + 1) _ _
          ((L[iB]'hB).1 + w ⟨r, hr⟩, insert ⟨r, hr⟩ (L[iB]'hB).2)
          _ _ hiA (by omega) (by omega) hdA.symm rfl hvB_eq (hsB_eq hB)
      · omega
  have hinit : mkHdr 0 0 ++ encodeListTable W ([] : List (ℕ × Finset (Fin m))) =
      List.replicate (2 * L.length) false := by
    simp [mkHdr, encodeListTable, two_mul]
  have hmain := hstep_sim (2 * L.length) 0 0 []
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (by simp)
  dsimp only [List.getLast?_nil, Option.map_none, List.drop_zero, List.nil_append] at hmain
  rw [hinit] at hmain; rw [fptasMergeBin, iterTableDP_def, hnumOld]; exact hmain

private lemma cpt_binOfUnary_eq {α αΓ : Type} {ea : α → List αΓ} {f : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea idB (fun x ↦ encodeBinaryNat (f x)) :=
  ((hf.comp computableInPolyTime_binOfUnary).comp
    computableInPolyTime_trimFalseBits).of_eq fun _ ↦ by
    dsimp only [Function.comp_apply, idB, id_eq]
    rw [trimFalseBits_eq_encodeBinaryNat, binVal_binOfUnary]

private lemma fptasMergeBinStep_length_le (W m : ℕ) (capBits qBits q1Bits wBit tbl : List Bool)
    (r : ℕ) (st : List Bool) :
    (fptasMergeBinStep W m capBits qBits q1Bits wBit tbl r st).length ≤
      max st.length (2 * (tbl.length / (W + m)) +
        ((st.length - 2 * (tbl.length / (W + m))) / (W + m)) * (W + m) + (W + m)) := by
  dsimp only [fptasMergeBinStep]
  split_ifs
  · exact le_max_left _ _
  all_goals
    simp only [List.length_append, List.length_map, List.length_range, length_readSlice,
      length_padBitsRight]
    exact le_max_of_le_right (by omega)

/-- `subsetSumFPTAS` runs in deterministic polynomial time in the binary encoding length of
`(w, cap)` plus the unary encoding length of `kInv`. -/
theorem computableInPolyTime_subsetSumFPTAS :
    ComputableInPolyTime encodeSubsetSumOptInput encodeFinsetNat
      (fun inp : SubsetSumInstance × ℕ ↦
        (subsetSumFPTAS inp.1.weights.length (fun i ↦ inp.1.weights[i])
          inp.1.target inp.2).map ⟨Fin.val, Fin.val_injective⟩) := by
  let enc := encodeSubsetSumOptInput
  have hInst : ComputableInPolyTime enc encodeSubsetSum Prod.fst := pfst
  have hm : ComputableInPolyTime enc unaryUnit (fun inp ↦ inp.1.weights.length) :=
    (hInst.comp computableInPolyTime_subsetSumNumWeights).of_eq fun inp ↦
      subsetSumNumWeights_def inp.1
  have hcapBits : ComputableInPolyTime enc idB (fun inp ↦ encodeBinaryNat inp.1.target) :=
    ((hInst.comp computableInPolyTime_subsetSumTargetBits).comp
      computableInPolyTime_trimFalseBits).of_eq fun inp ↦ by
        dsimp only [Function.comp_apply, idB, id_eq]
        rw [trimFalseBits_eq_encodeBinaryNat, binVal_subsetSumTargetBits]
  have hq : ComputableInPolyTime enc unaryUnit
      (fun inp ↦ 2 * inp.2 * (inp.1.weights.length + 1)) :=
    pmul (pmul (pconst 2) psnd) (padd hm (pconst 1))
  have hqBits := cpt_binOfUnary_eq hq
  have hq1Bits := cpt_binOfUnary_eq (padd hq (pconst 1))
  have hW : ComputableInPolyTime enc unaryUnit
      (fun inp ↦ (encodeBinaryNat inp.1.target).length + 1) :=
    padd (hcapBits.comp (computableInPolyTime_length idB)) (pconst 1)
  have hcellW : ComputableInPolyTime enc unaryUnit
      (fun inp ↦ ((encodeBinaryNat inp.1.target).length + 1) + inp.1.weights.length) :=
    padd hW hm
  have hMaxLen : ComputableInPolyTime enc unaryUnit
      (fun inp ↦ 2 + (2 * inp.2 * (inp.1.weights.length + 1) + 1) *
        ((encodeBinaryNat inp.1.target).length + 1)) :=
    padd (pconst 2) (pmul (padd hq (pconst 1)) hW)
  let encR := encodeProdList (encodeProdList enc unaryUnit) idB
  let encMS := encodeProdList (encodeProdList encR unaryUnit) idB
  have hR_fst : ComputableInPolyTime encR (encodeProdList enc unaryUnit) Prod.fst := pfst
  have hR_inp : ComputableInPolyTime encR enc (fun p ↦ p.1.1) := hR_fst.comp pfst
  have hR_r : ComputableInPolyTime encR unaryUnit (fun p ↦ p.1.2) := hR_fst.comp psnd
  have hR_tbl : ComputableInPolyTime encR idB (fun p ↦ p.2) := psnd
  have hR_numOld : ComputableInPolyTime encR unaryUnit
      (fun p ↦ p.2.length / (((encodeBinaryNat p.1.1.1.target).length + 1) +
        p.1.1.1.weights.length)) :=
    pdiv (hR_tbl.comp (computableInPolyTime_length idB)) (hR_inp.comp hcellW)
  have hMS_fst : ComputableInPolyTime encMS (encodeProdList encR unaryUnit) Prod.fst := pfst
  have hMS_ctx : ComputableInPolyTime encMS encR (fun q ↦ q.1.1) := hMS_fst.comp pfst
  have hMS_st : ComputableInPolyTime encMS idB (fun q ↦ q.2) := psnd
  have hMS_inp : ComputableInPolyTime encMS enc (fun q ↦ q.1.1.1.1) := hMS_ctx.comp hR_inp
  have hMS_r : ComputableInPolyTime encMS unaryUnit (fun q ↦ q.1.1.1.2) := hMS_ctx.comp hR_r
  have hMS_tbl : ComputableInPolyTime encMS idB (fun q ↦ q.1.1.2) := hMS_ctx.comp hR_tbl
  have hMS_W := hMS_inp.comp hW; have hMS_m := hMS_inp.comp hm
  have hMS_cellW := hMS_inp.comp hcellW; have hMS_numOld := hMS_ctx.comp hR_numOld
  have hMS_ptrA := hMS_numOld.count_lt (pgetD (pfst.comp hMS_st) psnd)
  have hMS_ptrB := hMS_numOld.count_lt
    (pgetD (pfst.comp hMS_st) (padd (pfst.comp hMS_numOld) psnd))
  have hMS_outLen := pdiv (psub (hMS_st.comp (computableInPolyTime_length idB))
    (pmul (pconst 2) hMS_numOld)) hMS_cellW
  have hMS_hasA := (hMS_ptrA.prodMk hMS_numOld).comp computableInPolyTime_lt_unary
  have hMS_hasB := (hMS_ptrB.prodMk hMS_numOld).comp computableInPolyTime_lt_unary
  have hMS_vA := ((hMS_tbl.prodMk (pmul hMS_ptrA hMS_cellW)).prodMk hMS_W).comp
    computableInPolyTime_readSlice
  have hMS_sA :=
    ((hMS_tbl.prodMk (padd (pmul hMS_ptrA hMS_cellW) hMS_W)).prodMk hMS_m).comp
      computableInPolyTime_readSlice
  have hMS_wBit : ComputableInPolyTime encMS idB
      (fun q ↦ trimFalseBits (subsetSumWeightBits q.1.1.1.1.1 q.1.1.1.2)) :=
    ((((hMS_inp.comp hInst).prodMk hMS_r).comp computableInPolyTime_subsetSumWeightBits).comp
      computableInPolyTime_trimFalseBits).of_eq fun _ ↦ rfl
  have hMS_vB := pbinAdd
    (((hMS_tbl.prodMk (pmul hMS_ptrB hMS_cellW)).prodMk hMS_W).comp
      computableInPolyTime_readSlice)
    hMS_wBit
  have hMS_sB0 :=
    ((hMS_tbl.prodMk (padd (pmul hMS_ptrB hMS_cellW) hMS_W)).prodMk hMS_m).comp
      computableInPolyTime_readSlice
  have hMS_sB := hMS_m.build_bool_list
    ((pgetD (pfst.comp hMS_sB0) psnd).or (peq psnd (pfst.comp hMS_r)))
  have hMS_pickA := hMS_hasA.and (hMS_hasB.not.or (pbinLe hMS_vA hMS_vB))
  have hMS_candV := ComputableInPolyTime.ite hMS_pickA hMS_vA hMS_vB
  have hMS_candS := ComputableInPolyTime.ite hMS_pickA hMS_sA hMS_sB
  have hMS_nPtrA := ComputableInPolyTime.ite hMS_pickA (padd hMS_ptrA (pconst 1)) hMS_ptrA
  have hMS_nPtrB := ComputableInPolyTime.ite hMS_pickA hMS_ptrB (padd hMS_ptrB (pconst 1))
  have hMS_hdr := pappend
    (hMS_numOld.build_bool_list ((psnd.prodMk (pfst.comp hMS_nPtrA)).comp
      computableInPolyTime_lt_unary))
    (hMS_numOld.build_bool_list ((psnd.prodMk (pfst.comp hMS_nPtrB)).comp
      computableInPolyTime_lt_unary))
  have hMS_outCells := ((hMS_st.prodMk (pmul (pconst 2) hMS_numOld)).prodMk
    (pmul hMS_outLen hMS_cellW)).comp computableInPolyTime_readSlice
  have hMS_lastV := ((hMS_outCells.prodMk
    (pmul (psub hMS_outLen (pconst 1)) hMS_cellW)).prodMk hMS_W).comp
      computableInPolyTime_readSlice
  have hMS_keep := (pbinLe hMS_candV (hMS_inp.comp hcapBits)).and
    ((peq hMS_outLen (pconst 0)).or
      (pbinLe (pbinMul (hMS_inp.comp hqBits) hMS_candV)
        (pbinMul (hMS_inp.comp hq1Bits) hMS_lastV)).not)
  have hMS_nextOut := ComputableInPolyTime.ite hMS_keep
    (pappend (pappend hMS_outCells
      ((hMS_W.prodMk hMS_candV).comp computableInPolyTime_padBitsRight))
      ((hMS_m.prodMk hMS_candS).comp computableInPolyTime_padBitsRight))
    hMS_outCells
  let stepM : ((((SubsetSumInstance × ℕ) × ℕ) × List Bool) × ℕ) × List Bool → List Bool :=
    fun q ↦ fptasMergeBinStep ((encodeBinaryNat q.1.1.1.1.1.target).length + 1)
      q.1.1.1.1.1.weights.length (encodeBinaryNat q.1.1.1.1.1.target)
      (encodeBinaryNat (2 * q.1.1.1.1.2 * (q.1.1.1.1.1.weights.length + 1)))
      (encodeBinaryNat (2 * q.1.1.1.1.2 * (q.1.1.1.1.1.weights.length + 1) + 1))
      (trimFalseBits (subsetSumWeightBits q.1.1.1.1.1 q.1.1.1.2))
      q.1.1.2 q.1.1.1.2 q.2
  have hMS_step : ComputableInPolyTime encMS idB stepM :=
    (ComputableInPolyTime.ite (hMS_hasA.not.and hMS_hasB.not) hMS_st
      (pappend hMS_hdr hMS_nextOut)).of_eq fun _ ↦ rfl
  let initM : ((SubsetSumInstance × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    List.replicate (2 * (p.2.length /
      (((encodeBinaryNat p.1.1.1.target).length + 1) + p.1.1.1.weights.length))) false
  let outerStep : ((SubsetSumInstance × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    fptasMergeBin ((encodeBinaryNat p.1.1.1.target).length + 1) p.1.1.1.weights.length
      (encodeBinaryNat p.1.1.1.target)
      (encodeBinaryNat (2 * p.1.1.2 * (p.1.1.1.weights.length + 1)))
      (encodeBinaryNat (2 * p.1.1.2 * (p.1.1.1.weights.length + 1) + 1))
      (trimFalseBits (subsetSumWeightBits p.1.1.1 p.1.2)) p.2 p.1.2
  have hMerge : ComputableInPolyTime encR idB outerStep := by
    have hInitM : ComputableInPolyTime encR idB initM :=
      ((pmul (pconst 2) hR_numOld).prodMk (pconst false)).comp computableInPolyTime_list_replicate
    have hMaxM := padd (pmul (pconst 2) hR_numOld)
      (pmul (pmul (pconst 2) hR_numOld) (hR_inp.comp hcellW))
    have hFinSt :=
      (pmul (pconst 2) hR_numOld).fixedWidthTableDP hInitM hMS_step hMaxM fun p j hj ↦ by
        set W := (encodeBinaryNat p.1.1.1.target).length + 1
        set cellW := W + p.1.1.1.weights.length; set numOld := p.2.length / cellW
        have hinv : ∀ k, (iterUnary stepM initM p k).length ≤ 2 * numOld + k * cellW := fun k ↦ by
          induction k with
          | zero => simp [initM, numOld, cellW, W]
          | succ k ihk =>
            rw [iterUnary_succ]
            have hbd := fptasMergeBinStep_length_le W p.1.1.1.weights.length
              (encodeBinaryNat p.1.1.1.target)
              (encodeBinaryNat (2 * p.1.1.2 * (p.1.1.1.weights.length + 1)))
              (encodeBinaryNat (2 * p.1.1.2 * (p.1.1.1.weights.length + 1) + 1))
              (trimFalseBits (subsetSumWeightBits p.1.1.1 p.1.2)) p.2 p.1.2
              (iterUnary stepM initM p k)
            have hdiv :=
              Nat.div_mul_le_self ((iterUnary stepM initM p k).length - 2 * numOld) cellW
            have hmul : (k + 1) * cellW = k * cellW + cellW := by ring
            have h1 : (iterUnary stepM initM p k).length ≤ 2 * numOld + (k + 1) * cellW := by
              omega
            have h2 : 2 * numOld + ((iterUnary stepM initM p k).length - 2 * numOld) / cellW *
                cellW + cellW ≤ 2 * numOld + (k + 1) * cellW := by omega
            exact hbd.trans (max_le h1 h2)
        change j < 2 * numOld at hj
        change (stepM ((p, j), iterUnary stepM initM p j)).length ≤
          2 * numOld + 2 * numOld * cellW
        rw [← iterUnary_succ stepM initM p j]
        have hmul : (j + 1) * cellW ≤ (2 * numOld) * cellW := Nat.mul_le_mul_right _ (by omega)
        exact (hinv (j + 1)).trans (by omega)
    refine (((hFinSt.prodMk (pmul (pconst 2) hR_numOld)).prodMk
      (psub (hFinSt.comp (computableInPolyTime_length idB))
        (pmul (pconst 2) hR_numOld))).comp
        computableInPolyTime_readSlice).of_eq fun p ↦ ?_
    have hcongr : ∀ k, iterUnary stepM initM p k =
        iterUnary (fun q : (List Bool × ℕ) × List Bool ↦
          stepM ((p, 0), q.2)) (fun _ ↦ initM p) p.2 k := fun k ↦ by
      induction k with
      | zero => rw [iterUnary_zero, iterUnary_zero]
      | succ k ihk => rw [iterUnary_succ, iterUnary_succ, ihk]
    have heq := hcongr (2 * (p.2.length /
      (((encodeBinaryNat p.1.1.1.target).length + 1) + p.1.1.1.weights.length)))
    dsimp only [Function.comp_apply, idB, id_eq, outerStep, fptasMergeBin]
    rw [iterTableDP_def, iterTableDP_def, heq]
  let initTbl : SubsetSumInstance × ℕ → List Bool := fun x ↦
    List.replicate (((encodeBinaryNat x.1.target).length + 1) + x.1.weights.length) false
  have hInitTbl : ComputableInPolyTime enc idB initTbl :=
    (hcellW.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hOuterSim : ∀ (inp : SubsetSumInstance × ℕ) (r : ℕ), r ≤ inp.1.weights.length →
      iterUnary outerStep initTbl inp r =
      encodeListTable ((encodeBinaryNat inp.1.target).length + 1)
        (fptasTableList inp.1.weights.length
          (fun i ↦ inp.1.weights[i]) inp.1.target inp.2 r) := by
    intro inp r hr; induction r with
    | zero =>
      rw [iterUnary_zero]
      simp [initTbl, fptasTableList, encodeListTable, padBitsRight_def,
        ← List.replicate_append_replicate]
    | succ r ihr =>
      rw [iterUnary_succ, ihr (by omega)]
      have hrm : r < inp.1.weights.length := by omega
      have hwt : trimFalseBits (subsetSumWeightBits inp.1 r) =
          encodeBinaryNat (inp.1.weights[r]'hrm) := by
        rw [trimFalseBits_eq_encodeBinaryNat, binVal_subsetSumWeightBits,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrm, Option.getD_some]
      have hWcap : inp.1.target < 2 ^ ((encodeBinaryNat inp.1.target).length + 1) := by
        have h := binVal_lt_two_pow (encodeBinaryNat inp.1.target)
        rw [binVal_encodeBinaryNat] at h
        exact h.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      obtain ⟨_, hok, _⟩ := fptasTableList_inv inp.1.weights.length
        (fun i ↦ inp.1.weights[i]) inp.1.target inp.2 r (by omega)
      dsimp only [outerStep]; rw [hwt]
      simpa [fptasTableList, hrm] using
        fptasMergeBin_eq_encodeListTable ((encodeBinaryNat inp.1.target).length + 1)
          inp.1.target (2 * inp.2 * (inp.1.weights.length + 1)) r hrm
          (fun i ↦ inp.1.weights[i])
          (fptasTableList inp.1.weights.length (fun i ↦ inp.1.weights[i]) inp.1.target inp.2 r)
          hWcap fun p hp ↦ (hok p hp).1
  have hFinalTbl : ComputableInPolyTime enc idB (fun inp ↦
      encodeListTable ((encodeBinaryNat inp.1.target).length + 1)
        (fptasTableList inp.1.weights.length (fun i ↦ inp.1.weights[i]) inp.1.target inp.2
          inp.1.weights.length)) := by
    refine (hm.fixedWidthTableDP hInitTbl hMerge
      (pmul hMaxLen hcellW) fun inp j hj ↦ ?_).of_eq
      fun inp ↦ by rw [iterTableDP_def]; exact hOuterSim inp inp.1.weights.length le_rfl
    have hstep := hOuterSim inp (j + 1) (by omega)
    rw [iterUnary_succ] at hstep
    change (outerStep ((inp, j), iterUnary outerStep initTbl inp j)).length ≤ _
    rw [hstep, length_encodeListTable]
    obtain ⟨hpw, hok, _⟩ := fptasTableList_inv inp.1.weights.length
      (fun i ↦ inp.1.weights[i]) inp.1.target inp.2 (j + 1) (by omega)
    exact Nat.mul_le_mul_right _ (pow_fptas_len_bound _ _ _ hpw fun p hp ↦ (hok p hp).1)
  have hNumCells := pdiv (hFinalTbl.comp (computableInPolyTime_length idB)) hcellW
  have hLastMask := ((hFinalTbl.prodMk
    (padd (pmul (psub hNumCells (pconst 1)) hcellW) hW)).prodMk hm).comp
      computableInPolyTime_readSlice
  refine
    PaperLib.Computability.Complexity.MaxKCover.ComputableInPolyTime.encodeFinsetNat_of_boolList
    hLastMask fun inp ↦ ?_
  set W := (encodeBinaryNat inp.1.target).length + 1
  set L := fptasTableList inp.1.weights.length (fun i ↦ inp.1.weights[i]) inp.1.target inp.2
    inp.1.weights.length
  obtain ⟨_, hok, hne⟩ := fptasTableList_inv inp.1.weights.length
    (fun i ↦ inp.1.weights[i]) inp.1.target inp.2 inp.1.weights.length le_rfl
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hne
  have hWcap : inp.1.target < 2 ^ W := by
    have h := binVal_lt_two_pow (encodeBinaryNat inp.1.target)
    rw [binVal_encodeBinaryNat] at h
    exact h.trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hcellW_pos : 0 < W + inp.1.weights.length := by omega
  have hnum : (encodeListTable W L).length / (W + inp.1.weights.length) = L.length := by
    rw [length_encodeListTable, Nat.mul_div_cancel _ hcellW_pos]
  have hrd := (readSlice_encodeListTable W L (fun p hp ↦ (hok p hp).1.trans_lt hWcap)
    (L.length - 1) (by omega)).2
  have hlast : L[L.length - 1]'(by omega) = L.getLastD (0, ∅) := by
    rw [getLastD_eq_getLast_of_ne_nil hne (0, ∅), List.getLast_eq_getElem]
  ext j; dsimp only [Function.comp_apply, idB, id_eq]; rw [hnum, hrd, hlast]
  simp only [mem_decodeBoolListToFinsetNat_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
    fptasTableList_def_eq]
  by_cases hjm : j < inp.1.weights.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hjm]), Option.getD_some,
      List.getElem_map, List.getElem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.2, hi⟩
    · rintro ⟨h, hmem⟩; exact ⟨⟨j, h⟩, hmem, rfl⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
    constructor
    · rintro ⟨i, _, hij⟩; exact absurd (hij ▸ i.2) hjm
    · intro h; cases h

/-- Concrete non-vacuity witness verifying positive `SubsetSum` instances, Karp reduction from
positive `Partition`, `subsetSumOpt`, and `subsetSumFPTAS`. -/
theorem subsetSum_witness :
    (⟨[3, 5, 7], 8⟩ : SubsetSumInstance) ∈ restrictedSubsetSumLanguage ∧
    (⟨[3, 5, 7], 9⟩ : SubsetSumInstance).IsPositiveInstance ∧
    (⟨[3, 5, 7], 9⟩ : SubsetSumInstance) ∉ subsetSumInstLanguage ∧
    posPartitionToSubsetSumInst [2, 3, 5] ∈ restrictedSubsetSumLanguage ∧
    subsetSumOpt ![3, 5, 7] 8 = 8 ∧
    (∑ i ∈ subsetSumFPTAS 3 ![3, 5, 7] 8 2, ![3, 5, 7] i) ≤ 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, sum_subsetSumFPTAS_le 3 ![3, 5, 7] 8 2⟩
  · rw [mem_restrictedSubsetSumLanguage_iff, SubsetSumInstance.isPositiveInstance_iff,
      mem_subsetSumInstLanguage_iff_maskedSum]
    exact ⟨⟨by decide, by decide, by decide⟩, ⟨[true, true, false], rfl, by simp⟩⟩
  · rw [SubsetSumInstance.isPositiveInstance_iff]; exact ⟨by decide, by decide, by decide⟩
  · rw [mem_subsetSumInstLanguage_iff_maskedSum]
    rintro ⟨_ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩, hm, heq⟩ <;> simp at hm
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp at heq
  · rw [posPartitionToSubsetSumInst_mem_iff, mem_posPartitionLanguage_iff,
    mem_partitionLanguage_iff]
    exact ⟨by decide, by decide, ⟨[true, true, false], rfl, by simp⟩⟩
  · exact le_antisymm (subsetSumOpt_le_cap ![3, 5, 7] 8)
      (sum_le_subsetSumOpt ![3, 5, 7] 8 (S := {0, 1}) (by decide))

end Computability
