module

public import PaperLib.Computability.Complexity.HamiltonianPath.DegreeConstrainedSubgraph
public import PaperLib.Computability.Complexity.HamiltonianPath.GadgetCorrectness
public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Unconditional Karp Reduction from Independent Set to Hamiltonian Path

Proves polynomial-time computability
(`Computability.computableInPolyTime_independentSetToHamiltonianPath`) of Garey and Johnson's
cover-testing reduction (`Computability.independentSetToHamiltonianPath`) from
`Computability.independentSetLanguage` to `Computability.finGraphHamPathLanguage` via
`Computability.independentSetToHamiltonianPath_adj_iff`, and deduces unconditional
$\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of `Computability.finGraphHamPathLanguage`,
`Computability.maxDegLeConnectedSubgraphLanguage 2`, and
`Computability.degConstrainedConnectedSubgraphLanguage` under standard Lean axioms.

## Main declarations

- `Computability.computableInPolyTime_independentSetToHamiltonianPath`,
  `Computability.polyTimeManyOneReducible_independentSet_hamiltonianPath`,
  `Computability.polyTimeManyOneReducible_threeSAT_finGraphHamPath`,
  `Computability.finGraphHamPathLanguage_isNPHard`,
  `Computability.finGraphHamPathLanguage_isNPComplete`,
  `Computability.inP_finGraphHamPathLanguage_iff_eq`,
  `Computability.maxDegLeConnectedSubgraphLanguage_two_isNPHard`,
  `Computability.maxDegLeConnectedSubgraphLanguage_two_isNPComplete`,
  `Computability.degConstrainedConnectedSubgraphLanguage_isNPHard`,
  `Computability.degConstrainedConnectedSubgraphLanguage_isNPComplete`,
  `Computability.independentSetToHamiltonianPath_yesWitness_mem`,
  `Computability.independentSetToHamiltonianPath_noWitness_not_mem`.
-/

public section

namespace Computability

/-! ### Section 1: Polynomial-Time Arithmetic, Port Incidence, and Adjacency Encoding -/

section LocalCombinators
variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {eg : γ → List γΓ}
private abbrev PTime (ea : α → List αΓ) (eb : β → List βΓ) (f : α → β) :=
  ComputableInPolyTime ea eb f

private abbrev PNat (ea : α → List αΓ) (f : α → ℕ) := PTime ea unaryUnit f

private lemma pfst [Finite αΓ] [Finite βΓ] : PTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] : PTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : PTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma pbin [Finite βΓ] {f g : α → β} (hf : PTime ea eb f)
    (hg : PTime ea eb g) {op : β × β → γ} (hop : PTime (encodeProdList eb eb) eg op) :
    PTime ea eg (fun x ↦ op (f x, g x)) := (hf.prodMk hg).comp hop

private abbrev padd {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_add_unary

private abbrev pmul {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_mul_unary

private abbrev psub {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_sub_unary

private abbrev pdiv {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_div_unary

private abbrev pmod {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_mod_unary

private abbrev ple {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_le_unary

private abbrev plt {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_lt_unary

private abbrev peq {f g : α → ℕ} (hf : PNat ea f) (hg : PNat ea g) :=
  pbin hf hg computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : PTime ea id f)
    (hg : PNat ea g) : PTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private noncomputable def edgeCountBool (I : IndependentSetInstance) : ℕ :=
  ((List.range (I.1.1 * I.1.1)).filter fun pair ↦ isEdgePairBool I.1 pair).length

private noncomputable def edgePairBool (I : IndependentSetInstance) (idx : ℕ) : ℕ :=
  ((List.range (I.1.1 * I.1.1)).filter fun x ↦
    decide (((List.range x).filter fun y ↦ isEdgePairBool I.1 y).length ≤ idx)).length - 1

private lemma list_range_split {m x : ℕ} (hx : x ≤ m) :
    List.range m = List.range x ++ (List.range (m - x)).map (· + x) := by
  refine List.ext_getElem (by simp; omega) fun k hk1 _ ↦ ?_
  rw [List.length_range] at hk1; by_cases hkx : k < x
  · rw [List.getElem_append_left (by simp [hkx]), List.getElem_range, List.getElem_range]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_range, List.getElem_map,
      List.getElem_range]; simp; omega

private lemma edgePairBool_eq (I : IndependentSetInstance) (idx : FinGraphEdgeIdx I.1) :
    edgePairBool I idx.1 = (finGraphEdges I.1)[idx] := by
  let n := I.1.1; let p_idx := (finGraphEdges I.1)[idx]
  have hp_lt : p_idx < n * n := List.mem_range.mp (List.mem_of_mem_filter (List.getElem_mem idx.2))
  have hiff : ∀ x < n * n,
      ((List.range x).filter fun y ↦ isEdgePairBool I.1 y).length ≤ idx.1 ↔ x ≤ p_idx := by
    intro x hx
    have ha_split : finGraphEdges I.1 = ((List.range x).filter (isEdgePairBool I.1)) ++
        (((List.range (n * n - x)).map (· + x)).filter (isEdgePairBool I.1)) := by
      change (List.range (n * n)).filter (isEdgePairBool I.1) = _
      rw [list_range_split hx.le, List.filter_append]
    set L₁ := (List.range x).filter (isEdgePairBool I.1)
    set L₂ := ((List.range (n * n - x)).map (· + x)).filter (isEdgePairBool I.1)
    have hget : (L₁ ++ L₂)[idx.1]'(by rw [← ha_split]; exact idx.2) = p_idx := by
      simp only [← ha_split, p_idx, Fin.getElem_fin]
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · by_contra hgt; rw [List.getElem_append_right hle] at hget
      rcases List.mem_map.mp (List.mem_of_mem_filter (hget ▸ List.getElem_mem _)) with ⟨m, _, hm⟩
      omega
    · by_contra hgt; rw [List.getElem_append_left (by omega)] at hget
      have hlt_x := List.mem_range.mp (List.mem_of_mem_filter (hget ▸ List.getElem_mem _)); omega
  have hcongr : ((List.range (n * n)).filter fun x ↦
      decide (((List.range x).filter fun y ↦ isEdgePairBool I.1 y).length ≤ idx.1)) =
      (List.range (n * n)).filter fun x ↦ decide (x ≤ p_idx) := List.filter_congr fun x hx ↦ by
    simp only [decide_eq_decide]; exact hiff x (List.mem_range.mp hx)
  dsimp only [edgePairBool]
  rw [hcongr, list_range_split (by dsimp only [n, p_idx] at hp_lt ⊢; omega : p_idx + 1 ≤ n * n),
    List.filter_append, List.filter_eq_self.mpr (fun x hx ↦
      decide_eq_true (Nat.lt_succ_iff.mp (List.mem_range.mp hx))),
    List.filter_eq_nil_iff.mpr (fun x hx ↦ by
      rcases List.mem_map.mp hx with ⟨m, _, rfl⟩; simp only [decide_eq_true_eq, not_le]; omega),
    List.append_nil, List.length_range, Nat.succ_sub_one]

private noncomputable def portVertexBool (I : IndependentSetInstance) (idx side : ℕ) : ℕ :=
  let pair := edgePairBool I idx; if side = 0 then pair / I.1.1 else pair % I.1.1

private lemma portVertexBool_eq (I : IndependentSetInstance)
    (idx : FinGraphEdgeIdx I.1) (side : Fin 2) :
    portVertexBool I idx.1 side.1 = (finGraphPortVertex I.1 idx side).1 := by
  fin_cases side
  · change (let pair := edgePairBool I idx.1; pair / I.1.1) = (finGraphEdges I.1)[idx] / I.1.1
    dsimp only; rw [edgePairBool_eq]
  · change (let pair := edgePairBool I idx.1; pair % I.1.1) = (finGraphEdges I.1)[idx] % I.1.1
    dsimp only; rw [edgePairBool_eq]

private noncomputable def isFirstPortBool (I : IndependentSetInstance) (idx side : ℕ) : Bool :=
  let v := portVertexBool I idx side
  !((List.range (idx * 2 + side)).any fun q ↦ decide (portVertexBool I (q / 2) (q % 2) = v))

private noncomputable def isLastPortBool (I : IndependentSetInstance) (idx side : ℕ) : Bool :=
  let v := portVertexBool I idx side
  !((List.range (2 * edgeCountBool I)).any fun q ↦
    decide (idx * 2 + side < q) && decide (portVertexBool I (q / 2) (q % 2) = v))

private noncomputable def isNextPortBool
    (I : IndependentSetInstance) (idx₁ side₁ idx₂ side₂ : ℕ) : Bool :=
  let p₁ := idx₁ * 2 + side₁; let p₂ := idx₂ * 2 + side₂; let v₁ := portVertexBool I idx₁ side₁
  decide (p₁ < p₂) && decide (v₁ = portVertexBool I idx₂ side₂) &&
    !((List.range p₂).any fun q ↦ decide (p₁ < q) && decide (portVertexBool I (q / 2) (q % 2) = v₁))

private noncomputable def gjMainDirAdjBool (I : IndependentSetInstance) (x y : ℕ) : Bool :=
  let c := I.1.1 - I.2; let base := 2 + (c + 1); let offX := x - base; let offY := y - base
  let idxX := offX / 12; let sideX := (offX % 12) / 6; let stepX := offX % 6
  let idxY := offY / 12; let sideY := (offY % 12) / 6; let stepY := offY % 6
  (decide (x = 0) && decide (y = 2)) || (decide (x = 2 + c) && decide (y = 1)) ||
  (decide (2 ≤ x) && decide (x < 2 + c) && decide (y = x + 1)) ||
  (decide (2 ≤ x) && decide (x < 2 + c) && decide (base ≤ y) &&
    decide (stepY = 0) && isFirstPortBool I idxY sideY) ||
  (decide (base ≤ x) && decide (2 < y) && decide (y ≤ 2 + c) &&
    decide (stepX = 5) && isLastPortBool I idxX sideX) || (decide (base ≤ x) && decide (base ≤ y) &&
    ((decide (idxX = idxY) && decide (sideX = sideY) && decide (stepX + 1 = stepY)) ||
     (decide (idxX = idxY) && !decide (sideX = sideY) &&
       ((decide (stepX = 0) && decide (stepY = 2)) ||
        (decide (stepX = 3) && decide (stepY = 5)))) ||
     (decide (stepX = 5) && decide (stepY = 0) && isNextPortBool I idxX sideX idxY sideY)))

private noncomputable def redAdjBool (I : IndependentSetInstance) (x y : ℕ) : Bool :=
  let n := I.1.1; let k := I.2; let c := n - k; let E := edgeCountBool I
  if k = 0 then decide (x ≠ y) else if n < k then false
  else if c = 0 then if E = 0 then decide (x ≠ y) else false
  else if E = 0 then decide (x ≠ y) else gjMainDirAdjBool I x y || gjMainDirAdjBool I y x

private lemma isFirstPortBool_eq (I : IndependentSetInstance)
    (idx : FinGraphEdgeIdx I.1) (side : Fin 2) :
    isFirstPortBool I idx.1 side.1 = true ↔ IsFirstFinGraphPort I.1 idx side := by
  dsimp only [isFirstPortBool]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, decide_eq_true_eq]
  refine ⟨fun hall idx' side' hlt heq ↦ ?_, fun hfirst q hq heq ↦ ?_⟩
  · have hlt' : idx'.1 * 2 + side'.1 < idx.1 * 2 + side.1 := hlt
    have hd : (idx'.1 * 2 + side'.1) / 2 = idx'.1 := by have := side'.2; omega
    have hm : (idx'.1 * 2 + side'.1) % 2 = side'.1 := by have := side'.2; omega
    refine hall (idx'.1 * 2 + side'.1) hlt' ?_
    rw [hd, hm, portVertexBool_eq, portVertexBool_eq]; exact congrArg Fin.val heq
  · have hq_lt : q < 2 * (finGraphEdges I.1).length := by have := idx.2; have := side.2; omega
    let idx' : FinGraphEdgeIdx I.1 := ⟨q / 2, Nat.div_lt_of_lt_mul hq_lt⟩
    let side' : Fin 2 := ⟨q % 2, Nat.mod_lt q (by decide)⟩
    have hlt' : finGraphPortNum idx' side' < finGraphPortNum idx side := by
      change (q / 2) * 2 + q % 2 < idx.1 * 2 + side.1; omega
    refine hfirst idx' side' hlt' (Fin.ext ?_)
    rw [← portVertexBool_eq, ← portVertexBool_eq]; exact heq

private lemma isLastPortBool_eq (I : IndependentSetInstance)
    (idx : FinGraphEdgeIdx I.1) (side : Fin 2) :
    isLastPortBool I idx.1 side.1 = true ↔ IsLastFinGraphPort I.1 idx side := by
  dsimp only [isLastPortBool]
  have hB : 2 * edgeCountBool I = 2 * (finGraphEdges I.1).length := rfl
  rw [hB]; simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, not_and]
  refine ⟨fun hall idx' side' hlt heq ↦ ?_, fun hlast q hq hgt heq ↦ ?_⟩
  · have hlt' : idx.1 * 2 + side.1 < idx'.1 * 2 + side'.1 := hlt
    have hq_lt : idx'.1 * 2 + side'.1 < 2 * (finGraphEdges I.1).length := by
      have := idx'.2; have := side'.2; omega
    have hd : (idx'.1 * 2 + side'.1) / 2 = idx'.1 := by have := side'.2; omega
    have hm : (idx'.1 * 2 + side'.1) % 2 = side'.1 := by have := side'.2; omega
    refine hall (idx'.1 * 2 + side'.1) hq_lt hlt' ?_
    rw [hd, hm, portVertexBool_eq, portVertexBool_eq]; exact congrArg Fin.val heq
  · let idx' : FinGraphEdgeIdx I.1 := ⟨q / 2, Nat.div_lt_of_lt_mul hq⟩
    let side' : Fin 2 := ⟨q % 2, Nat.mod_lt q (by decide)⟩
    have hlt' : finGraphPortNum idx side < finGraphPortNum idx' side' := by
      change idx.1 * 2 + side.1 < (q / 2) * 2 + q % 2; omega
    refine hlast idx' side' hlt' (Fin.ext ?_)
    rw [← portVertexBool_eq, ← portVertexBool_eq]; exact heq

private lemma isNextPortBool_eq (I : IndependentSetInstance)
    (idx₁ idx₂ : FinGraphEdgeIdx I.1) (side₁ side₂ : Fin 2) :
    isNextPortBool I idx₁.1 side₁.1 idx₂.1 side₂.1 = true ↔
      IsNextFinGraphPort I.1 idx₁ side₁ idx₂ side₂ := by
  dsimp only [isNextPortBool]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, not_and, portVertexBool_eq, and_assoc]
  refine and_congr_right fun _ ↦ and_congr Fin.ext_iff.symm ⟨fun hall idx' side' h1 h2 heq ↦ ?_,
    fun hnext q hq h1 heq ↦ ?_⟩
  · have h1' : idx₁.1 * 2 + side₁.1 < idx'.1 * 2 + side'.1 := h1
    have h2' : idx'.1 * 2 + side'.1 < idx₂.1 * 2 + side₂.1 := h2
    have hd : (idx'.1 * 2 + side'.1) / 2 = idx'.1 := by have := side'.2; omega
    have hm : (idx'.1 * 2 + side'.1) % 2 = side'.1 := by have := side'.2; omega
    refine hall (idx'.1 * 2 + side'.1) h2' h1' ?_
    rw [hd, hm, portVertexBool_eq]; exact congrArg Fin.val heq
  · have hq_lt : q < 2 * (finGraphEdges I.1).length := by have := idx₂.2; have := side₂.2; omega
    let idx' : FinGraphEdgeIdx I.1 := ⟨q / 2, Nat.div_lt_of_lt_mul hq_lt⟩
    let side' : Fin 2 := ⟨q % 2, Nat.mod_lt q (by decide)⟩
    have h1' : finGraphPortNum idx₁ side₁ < finGraphPortNum idx' side' := by
      change idx₁.1 * 2 + side₁.1 < (q / 2) * 2 + q % 2; omega
    have h2' : finGraphPortNum idx' side' < finGraphPortNum idx₂ side₂ := by
      change (q / 2) * 2 + q % 2 < idx₂.1 * 2 + side₂.1; omega
    refine hnext idx' side' h1' h2' (Fin.ext ?_)
    rw [← portVertexBool_eq]; exact heq

private noncomputable def gjMainDirArith (I : IndependentSetInstance) (x y : ℕ) : Prop :=
  let c := I.1.1 - I.2
  let base := 2 + (c + 1)
  (x = 0 ∧ y = 2) ∨
  (x = 2 + c ∧ y = 1) ∨
  (∃ r : ℕ, r < c ∧ x = 2 + r ∧ y = 2 + (r + 1)) ∨
  (∃ (r : ℕ) (idx : FinGraphEdgeIdx I.1) (side : Fin 2),
    r < c ∧ x = 2 + r ∧ y = base + idx.1 * 12 + side.1 * 6 ∧
      IsFirstFinGraphPort I.1 idx side) ∨
  (∃ (r : ℕ) (idx : FinGraphEdgeIdx I.1) (side : Fin 2),
    0 < r ∧ r ≤ c ∧ x = base + idx.1 * 12 + side.1 * 6 + 5 ∧ y = 2 + r ∧
      IsLastFinGraphPort I.1 idx side) ∨
  (∃ (idx₁ idx₂ : FinGraphEdgeIdx I.1) (side₁ side₂ : Fin 2) (step₁ step₂ : Fin 6),
    x = base + idx₁.1 * 12 + side₁.1 * 6 + step₁.1 ∧
    y = base + idx₂.1 * 12 + side₂.1 * 6 + step₂.1 ∧
    ((idx₁ = idx₂ ∧ side₁ = side₂ ∧ step₁.1 + 1 = step₂.1) ∨
     (idx₁ = idx₂ ∧ side₁ ≠ side₂ ∧
       ((step₁.1 = 0 ∧ step₂.1 = 2) ∨ (step₁.1 = 3 ∧ step₂.1 = 5))) ∨
     (step₁.1 = 5 ∧ step₂.1 = 0 ∧ IsNextFinGraphPort I.1 idx₁ side₁ idx₂ side₂)))

private lemma gjMainDirAdjBool_iff_arith (I : IndependentSetInstance) {x y : ℕ}
    (hx : x < 2 + (I.1.1 - I.2 + 1) + 12 * (finGraphEdges I.1).length)
    (hy : y < 2 + (I.1.1 - I.2 + 1) + 12 * (finGraphEdges I.1).length) :
    gjMainDirAdjBool I x y = true ↔ gjMainDirArith I x y := by
  let c := I.1.1 - I.2; let base := 2 + (c + 1)
  constructor
  · intro h
    simp only [gjMainDirAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, decide_eq_false_iff_not] at h
    rcases h with ((((h1 | h2) | h3) | h4) | h5) | h6
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl ⟨x - 2, by omega, by omega, by omega⟩))
    · obtain ⟨⟨⟨⟨hx2, hxc⟩, hby⟩, hst0⟩, hf⟩ := h4
      let idxY : FinGraphEdgeIdx I.1 := ⟨(y - base) / 12, by omega⟩
      let sideY : Fin 2 := ⟨((y - base) % 12) / 6, by omega⟩
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x - 2, idxY, sideY, by omega, by omega, ?_,
        (isFirstPortBool_eq I idxY sideY).mp hf⟩)))
      dsimp only [idxY, sideY, base, c] at hx hy hby hst0 ⊢; omega
    · obtain ⟨⟨⟨⟨hbx, hy2⟩, hyc⟩, hst5⟩, hl⟩ := h5
      let idxX : FinGraphEdgeIdx I.1 := ⟨(x - base) / 12, by omega⟩
      let sideX : Fin 2 := ⟨((x - base) % 12) / 6, by omega⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨y - 2, idxX, sideX, by omega, by omega, ?_,
        by omega, (isLastPortBool_eq I idxX sideX).mp hl⟩))))
      dsimp only [idxX, sideX, base, c] at hx hy hbx hst5 ⊢; omega
    · obtain ⟨⟨hbx, hby⟩, hrel⟩ := h6
      let idxX : FinGraphEdgeIdx I.1 := ⟨(x - base) / 12, by omega⟩
      let sideX : Fin 2 := ⟨((x - base) % 12) / 6, by omega⟩
      let stepX : Fin 6 := ⟨(x - base) % 6, by omega⟩
      let idxY : FinGraphEdgeIdx I.1 := ⟨(y - base) / 12, by omega⟩
      let sideY : Fin 2 := ⟨((y - base) % 12) / 6, by omega⟩
      let stepY : Fin 6 := ⟨(y - base) % 6, by omega⟩
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨idxX, idxY, sideX, sideY, stepX, stepY,
        by dsimp only [idxX, sideX, stepX, base, c] at hx hbx ⊢; omega,
        by dsimp only [idxY, sideY, stepY, base, c] at hy hby ⊢; omega, ?_⟩))))
      rcases hrel with (h1 | h2) | h3
      · exact Or.inl ⟨Fin.ext h1.1.1, Fin.ext h1.1.2, h1.2⟩
      · exact Or.inr (Or.inl ⟨Fin.ext h2.1.1, fun hne ↦ h2.1.2 (congrArg Fin.val hne), h2.2⟩)
      · exact Or.inr (Or.inr ⟨h3.1.1, h3.1.2, (isNextPortBool_eq I idxX idxY sideX sideY).mp h3.2⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨r, hr, rfl, rfl⟩ |
      ⟨r, idx, side, hr, rfl, rfl, hf⟩ | ⟨r, idx, side, hr0, hrc, rfl, rfl, hl⟩ |
      ⟨idx₁, idx₂, side₁, side₂, step₁, step₂, rfl, rfl, hrel⟩)
    · simp [gjMainDirAdjBool]
    · simp [gjMainDirAdjBool]
    · simp only [gjMainDirAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by omega, by omega⟩, by omega⟩)))
    · have := side.2
      simp only [gjMainDirAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inl (Or.inl (Or.inr ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩))
      have hd : (2 + (I.1.1 - I.2 + 1) + idx.1 * 12 + side.1 * 6 - (2 + (I.1.1 - I.2 + 1))) / 12 =
          idx.1 := by omega
      have hs :
          ((2 + (I.1.1 - I.2 + 1) + idx.1 * 12 + side.1 * 6 - (2 + (I.1.1 - I.2 + 1))) % 12) / 6 =
          side.1 := by omega
      rw [hd, hs]; exact (isFirstPortBool_eq I idx side).mpr hf
    · have := side.2
      simp only [gjMainDirAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inl (Or.inr ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩)
      have hd :
          (2 + (I.1.1 - I.2 + 1) + idx.1 * 12 + side.1 * 6 + 5 - (2 + (I.1.1 - I.2 + 1))) / 12 =
          idx.1 := by omega
      have hs : ((2 + (I.1.1 - I.2 + 1) + idx.1 * 12 + side.1 * 6 + 5 -
          (2 + (I.1.1 - I.2 + 1))) % 12) / 6 = side.1 := by omega
      rw [hd, hs]; exact (isLastPortBool_eq I idx side).mpr hl
    · have := side₁.2; have := side₂.2; have := step₁.2; have := step₂.2
      have hd1 : (2 + (I.1.1 - I.2 + 1) + idx₁.1 * 12 + side₁.1 * 6 + step₁.1 -
          (2 + (I.1.1 - I.2 + 1))) / 12 = idx₁.1 := by omega
      have hs1 : ((2 + (I.1.1 - I.2 + 1) + idx₁.1 * 12 + side₁.1 * 6 + step₁.1 -
          (2 + (I.1.1 - I.2 + 1))) % 12) / 6 = side₁.1 := by omega
      have ht1 : (2 + (I.1.1 - I.2 + 1) + idx₁.1 * 12 + side₁.1 * 6 + step₁.1 -
          (2 + (I.1.1 - I.2 + 1))) % 6 = step₁.1 := by omega
      have hd2 : (2 + (I.1.1 - I.2 + 1) + idx₂.1 * 12 + side₂.1 * 6 + step₂.1 -
          (2 + (I.1.1 - I.2 + 1))) / 12 = idx₂.1 := by omega
      have hs2 : ((2 + (I.1.1 - I.2 + 1) + idx₂.1 * 12 + side₂.1 * 6 + step₂.1 -
          (2 + (I.1.1 - I.2 + 1))) % 12) / 6 = side₂.1 := by omega
      have ht2 : (2 + (I.1.1 - I.2 + 1) + idx₂.1 * 12 + side₂.1 * 6 + step₂.1 -
          (2 + (I.1.1 - I.2 + 1))) % 6 = step₂.1 := by omega
      simp only [gjMainDirAdjBool, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, hd1, hs1, ht1, hd2, hs2, ht2, isNextPortBool_eq]
      refine Or.inr ⟨⟨by omega, by omega⟩, ?_⟩
      rcases hrel with ⟨rfl, rfl, hst⟩ | ⟨rfl, hne, hcross⟩ | ⟨h5, h0, hnext⟩
      · exact Or.inl (Or.inl ⟨⟨rfl, rfl⟩, hst⟩)
      · exact Or.inl (Or.inr ⟨⟨rfl, Fin.val_ne_of_ne hne⟩, hcross⟩)
      · exact Or.inr ⟨⟨h5, h0⟩, hnext⟩

private noncomputable abbrev encIS1 := encodeProdList encodeIndependentSet unaryUnit

private noncomputable abbrev encIS2 := encodeProdList encIS1 unaryUnit

private noncomputable abbrev encIS3 := encodeProdList encIS2 unaryUnit

private noncomputable abbrev encIS4 := encodeProdList encIS3 unaryUnit

private lemma p2_I : PTime encIS2 encodeIndependentSet (fun q ↦ q.1.1) := pfst.comp pfst

private lemma p2_x : PNat encIS2 (fun q ↦ q.1.2) := pfst.comp psnd

private lemma p3_I : PTime encIS3 encodeIndependentSet (fun r ↦ r.1.1.1) := pfst.comp p2_I

private lemma poly_graphBits : PTime encodeIndependentSet (id : List Bool → List Bool)
    (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
  computableInPolyTime_graph_independentSet.comp
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)

private lemma poly_isEdgePair {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → IndependentSetInstance} {fp : α → ℕ}
    (hI : PTime ea encodeIndependentSet fI) (hp : PNat ea fp) :
    PTime ea encodeBool (fun x ↦ isEdgePairBool (fI x).1 (fp x)) :=
  let hn := hI.comp computableInPolyTime_numVertices_independentSet
  (plt (pdiv hp hn) (pmod hp hn)).and (pgetD (hI.comp poly_graphBits) hp)

private lemma poly_edgeCount : PNat encodeIndependentSet edgeCountBool :=
  ((pmul computableInPolyTime_numVertices_independentSet
    computableInPolyTime_numVertices_independentSet).count_lt
    (poly_isEdgePair pfst psnd)).of_eq fun _ ↦ rfl

private lemma poly_edgePair : PNat encIS1 (fun q ↦ edgePairBool q.1 q.2) := by
  have hn := computableInPolyTime_numVertices_independentSet; have hrank : PNat encIS3
      (fun q ↦ ((List.range q.2).filter fun y ↦ isEdgePairBool q.1.1.1.1 y).length) :=
    psnd.count_lt (poly_isEdgePair (pfst.comp p3_I) psnd)
  exact (psub (((computableInPolyTime_id encIS1).prodMk (pfst.comp (pmul hn hn))).comp
    (psnd.count_lt (ple hrank (pfst.comp p2_x))))
    (pconst 1 : PNat encIS1 _)).of_eq fun _ ↦ rfl

private lemma poly_portVertex : PNat encIS2 (fun q ↦ portVertexBool q.1.1 q.1.2 q.2) := by
  have hpair : PNat encIS2 (fun q ↦ edgePairBool q.1.1 q.1.2) := pfst.comp poly_edgePair
  exact (ComputableInPolyTime.ite (peq psnd (pconst 0))
    (pdiv hpair (p2_I.comp computableInPolyTime_numVertices_independentSet))
    (pmod hpair (p2_I.comp computableInPolyTime_numVertices_independentSet))).of_eq fun _ ↦ by
      dsimp only [portVertexBool, Function.comp_apply]; simp only [decide_eq_true_eq]

private lemma poly_portVertex_of {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → IndependentSetInstance} {fidx fside : α → ℕ} (hI : PTime ea encodeIndependentSet fI)
    (hidx : PNat ea fidx) (hside : PNat ea fside) :
    PNat ea (fun x ↦ portVertexBool (fI x) (fidx x) (fside x)) :=
  ((hI.prodMk hidx).prodMk hside).comp poly_portVertex

private lemma poly_portFlags : PTime encIS2 encodeBool (fun q ↦ isFirstPortBool q.1.1 q.1.2 q.2) ∧
    PTime encIS2 encodeBool (fun q ↦ isLastPortBool q.1.1 q.1.2 q.2) := by
  have hv_self : PNat encIS3 (fun r ↦ portVertexBool r.1.1.1 r.1.1.2 r.1.2) :=
    pfst.comp poly_portVertex
  have hv_q := poly_portVertex_of p3_I (pdiv psnd (pconst 2)) (pmod psnd (pconst 2))
  have hpIdx := padd (pmul p2_x (pconst 2)) psnd
  exact ⟨(hpIdx.exists_lt (peq hv_q hv_self)).not.of_eq fun _ ↦ rfl,
    ((pmul (pconst 2) (p2_I.comp poly_edgeCount)).exists_lt
      ((plt (pfst.comp hpIdx) psnd).and (peq hv_q hv_self))).not.of_eq fun _ ↦ rfl⟩

private lemma poly_isNextPort :
    PTime encIS4 encodeBool (fun q ↦ isNextPortBool q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  have hI4 : PTime encIS4 encodeIndependentSet (fun q ↦ q.1.1.1.1) := pfst.comp p3_I
  have hidx1 : PNat encIS4 (fun q ↦ q.1.1.1.2) := pfst.comp (pfst.comp p2_x)
  have hside1 : PNat encIS4 (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hidx2 : PNat encIS4 (fun q ↦ q.1.2) := pfst.comp psnd
  have hp1 := padd (pmul hidx1 (pconst 2)) hside1; have hp2 := padd (pmul hidx2 (pconst 2)) psnd
  have hv1 := poly_portVertex_of hI4 hidx1 hside1; have hv2 := poly_portVertex_of hI4 hidx2 psnd
  have hvq := poly_portVertex_of (pfst.comp hI4) (pdiv psnd (pconst 2)) (pmod psnd (pconst 2))
  exact ((plt hp1 hp2).and ((peq hv1 hv2).and
    (hp2.exists_lt ((plt (pfst.comp hp1) psnd).and (peq hvq (pfst.comp hv1)))).not)).of_eq
    fun _ ↦ by simp only [isNextPortBool, Bool.and_assoc, Function.comp_apply]

private lemma poly_gjMainDirAdj :
    PTime encIS2 encodeBool (fun q ↦ gjMainDirAdjBool q.1.1 q.1.2 q.2) := by
  have hy : PNat encIS2 (fun q ↦ q.2) := psnd
  have hc := psub (p2_I.comp computableInPolyTime_numVertices_independentSet)
    (p2_I.comp computableInPolyTime_target_independentSet)
  have hbase := padd (pconst 2) (padd hc (pconst 1))
  have hoffX := psub p2_x hbase; have hoffY := psub hy hbase
  have hidxX := pdiv hoffX (pconst 12); have hsideX := pdiv (pmod hoffX (pconst 12)) (pconst 6)
  have hstepX := pmod hoffX (pconst 6)
  have hidxY := pdiv hoffY (pconst 12); have hsideY := pdiv (pmod hoffY (pconst 12)) (pconst 6)
  have hstepY := pmod hoffY (pconst 6)
  have hfirstY := ((p2_I.prodMk hidxY).prodMk hsideY).comp poly_portFlags.1
  have hlastX := ((p2_I.prodMk hidxX).prodMk hsideX).comp poly_portFlags.2; have hnextXY :=
    ((((p2_I.prodMk hidxX).prodMk hsideX).prodMk hidxY).prodMk hsideY).comp poly_isNextPort
  have hsel := (ple (pconst 2) p2_x).and (plt p2_x (padd (pconst 2) hc))
  have hc1 := (peq p2_x (pconst 0)).and (peq hy (pconst 2))
  have hc2 := (peq p2_x (padd (pconst 2) hc)).and (peq hy (pconst 1))
  have hc3 := hsel.and (peq hy (padd p2_x (pconst 1)))
  have hc4 := ((hsel.and (ple hbase hy)).and (peq hstepY (pconst 0))).and hfirstY
  have hc5 := ((((ple hbase p2_x).and (plt (pconst 2) hy)).and (ple hy (padd (pconst 2) hc))).and
    (peq hstepX (pconst 5))).and hlastX
  have hgad1 :=
    ((peq hidxX hidxY).and (peq hsideX hsideY)).and (peq (padd hstepX (pconst 1)) hstepY)
  have hgad2 := ((peq hidxX hidxY).and (peq hsideX hsideY).not).and
    (((peq hstepX (pconst 0)).and (peq hstepY (pconst 2))).or
      ((peq hstepX (pconst 3)).and (peq hstepY (pconst 5))))
  have hgad3 := ((peq hstepX (pconst 5)).and (peq hstepY (pconst 0))).and hnextXY
  have hc6 := ((ple hbase p2_x).and (ple hbase hy)).and ((hgad1.or hgad2).or hgad3)
  exact (((((hc1.or hc2).or hc3).or hc4).or hc5).or hc6).of_eq fun _ ↦ rfl

/-! ### Section 2: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

/-- `independentSetToHamiltonianPath` is computable in polynomial time from
`encodeIndependentSet` to `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_independentSetToHamiltonianPath :
    ComputableInPolyTime encodeIndependentSet SimpleGraph.encodeFinGraph
      independentSetToHamiltonianPath := by
  have hn := computableInPolyTime_numVertices_independentSet
  have hk := computableInPolyTime_target_independentSet
  have hc := psub hn hk; have hE := poly_edgeCount
  have hN : PNat encodeIndependentSet (fun I ↦ (independentSetToHamiltonianPath I).1) :=
    (ComputableInPolyTime.ite (peq hk (pconst 0)) (pconst 3)
      (ComputableInPolyTime.ite (plt hn hk) (pconst 2) (ComputableInPolyTime.ite (peq hc (pconst 0))
          (ComputableInPolyTime.ite (peq hE (pconst 0)) (pconst 3) (pconst 2))
          (ComputableInPolyTime.ite (peq hE (pconst 0)) (pconst 3)
            (padd (padd (pconst 2) (padd hc (pconst 1))) (pmul (pconst 12) hE)))))).of_eq fun x ↦ by
      have hE_eq : edgeCountBool x = (finGraphEdges x.1).length := rfl
      rw [independentSetToHamiltonianPath_card]; dsimp only; simp only [hE_eq]
      split_ifs <;> simp only [decide_eq_true_eq] at * <;> contradiction
  have hy2 : PNat encIS2 (fun q ↦ q.2) := psnd; have hne2 := (peq p2_x hy2).not
  have hsymDir := poly_gjMainDirAdj.or (((p2_I.prodMk hy2).prodMk p2_x).comp poly_gjMainDirAdj)
  have hadj2 : PTime encIS2 encodeBool (fun q ↦ redAdjBool q.1.1 q.1.2 q.2) :=
    (ComputableInPolyTime.ite (peq (p2_I.comp hk) (pconst 0)) hne2
      (ComputableInPolyTime.ite (plt (p2_I.comp hn) (p2_I.comp hk)) (pconst false)
        (ComputableInPolyTime.ite (peq (p2_I.comp hc) (pconst 0))
          (ComputableInPolyTime.ite (peq (p2_I.comp hE) (pconst 0)) hne2 (pconst false))
          (ComputableInPolyTime.ite (peq (p2_I.comp hE) (pconst 0)) hne2 hsymDir)))).of_eq
      fun _ ↦ by
        dsimp only [redAdjBool, Function.comp_apply]
        split_ifs <;> simp only [decide_eq_true_eq] at * <;> first | rfl | contradiction
  have hadj_eq : ∀ (I : IndependentSetInstance) (u v : Fin (independentSetToHamiltonianPath I).1),
      (independentSetToHamiltonianPath I).2.Adj u v ↔ redAdjBool I u.1 v.1 = true := by
    intro I u v
    rw [independentSetToHamiltonianPath_adj_iff]
    dsimp only [redAdjBool]
    have hE_eq : edgeCountBool I = (finGraphEdges I.1).length := rfl
    simp only [hE_eq]
    by_cases hk0 : I.2 = 0
    · simp [hk0]
    · simp only [hk0, ↓reduceIte]
      by_cases hnk : I.1.1 < I.2
      · simp [hnk]
      · simp only [hnk, ↓reduceIte]
        by_cases hc0 : I.1.1 - I.2 = 0
        · simp only [hc0, ↓reduceIte]
          by_cases hE0 : (finGraphEdges I.1).length = 0 <;> simp [hE0]
        · simp only [hc0, ↓reduceIte]
          by_cases hE0 : (finGraphEdges I.1).length = 0
          · simp [hE0]
          · simp only [hE0, ↓reduceIte, Bool.or_eq_true]
            have hN_eq : (independentSetToHamiltonianPath I).1 =
                2 + (I.1.1 - I.2 + 1) + 12 * (finGraphEdges I.1).length := by
              rw [independentSetToHamiltonianPath_card]; dsimp only; simp [hk0, hnk, hc0, hE0]
            have hu : u.1 < 2 + (I.1.1 - I.2 + 1) + 12 * (finGraphEdges I.1).length :=
              hN_eq ▸ u.2
            have hv : v.1 < 2 + (I.1.1 - I.2 + 1) + 12 * (finGraphEdges I.1).length :=
              hN_eq ▸ v.2
            exact or_congr (gjMainDirAdjBool_iff_arith I hu hv).symm
              (gjMainDirAdjBool_iff_arith I hv hu).symm
  refine (hN.build_flatMap_bool ((pfst.comp hN).build_bool_list hadj2)).of_encode_eq fun I ↦ ?_
  classical
  rw [SimpleGraph.encodeFinGraph_def]
  dsimp only [Function.comp_apply]
  have hr_eq : ∀ m, List.range m = (List.finRange m).map Fin.val := fun m ↦
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hr_eq, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ ↦ ?_
  exact Bool.eq_iff_iff.mpr (Iff.trans decide_eq_true_iff (hadj_eq I u v))

/-- Unconditional polynomial-time Karp reduction from `independentSetLanguage` to
`finGraphHamPathLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_hamiltonianPath :
    PolyTimeManyOneReducible encodeIndependentSet SimpleGraph.encodeFinGraph
      independentSetLanguage finGraphHamPathLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨independentSetToHamiltonianPath,
    computableInPolyTime_independentSetToHamiltonianPath,
    fun I ↦ (independentSetToHamiltonianPath_mem_iff I).symm⟩

/-- Unconditional polynomial-time Karp reduction from `threeSATLanguage` to
`finGraphHamPathLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_finGraphHamPath :
    PolyTimeManyOneReducible encodeThreeSAT SimpleGraph.encodeFinGraph
      threeSATLanguage finGraphHamPathLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_hamiltonianPath

/-- **Karp–Garey–Johnson Theorem**: `finGraphHamPathLanguage` is unconditionally
$\mathrm{NP}$-hard under standard Lean axioms. -/
theorem finGraphHamPathLanguage_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph finGraphHamPathLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_finGraphHamPath

/-- `finGraphHamPathLanguage` is unconditionally $\mathrm{NP}$-complete under standard Lean
axioms. -/
theorem finGraphHamPathLanguage_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph finGraphHamPathLanguage :=
  isNPComplete_iff.mpr ⟨finGraphHamPathLanguage_inNP, finGraphHamPathLanguage_isNPHard⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion**: `finGraphHamPathLanguage` belongs to
`InP SimpleGraph.encodeFinGraph` iff $\mathrm{P} = \mathrm{NP}$ on finite graphs. -/
theorem inP_finGraphHamPathLanguage_iff_eq :
    InP SimpleGraph.encodeFinGraph finGraphHamPathLanguage ↔
      {S : Set SimpleGraph.FinGraph | InP SimpleGraph.encodeFinGraph S} =
        {S : Set SimpleGraph.FinGraph | InNP SimpleGraph.encodeFinGraph S} :=
  finGraphHamPathLanguage_isNPComplete.inP_iff_eq

/-- `maxDegLeConnectedSubgraphLanguage 2` is unconditionally $\mathrm{NP}$-hard under standard
Lean axioms. -/
theorem maxDegLeConnectedSubgraphLanguage_two_isNPHard :
    IsNPHard SimpleGraph.encodeFinGraph (maxDegLeConnectedSubgraphLanguage 2) := by
  rw [maxDegLeConnectedSubgraphLanguage_two_eq_finGraphHamPathLanguage]
  exact finGraphHamPathLanguage_isNPHard

/-- `maxDegLeConnectedSubgraphLanguage 2` is unconditionally $\mathrm{NP}$-complete under
standard Lean axioms. -/
theorem maxDegLeConnectedSubgraphLanguage_two_isNPComplete :
    IsNPComplete SimpleGraph.encodeFinGraph (maxDegLeConnectedSubgraphLanguage 2) := by
  rw [maxDegLeConnectedSubgraphLanguage_two_eq_finGraphHamPathLanguage]
  exact finGraphHamPathLanguage_isNPComplete

/-- `degConstrainedConnectedSubgraphLanguage` is unconditionally $\mathrm{NP}$-hard under
standard Lean axioms. -/
theorem degConstrainedConnectedSubgraphLanguage_isNPHard :
    IsNPHard encodeDegConstrainedSubgraph degConstrainedConnectedSubgraphLanguage :=
  isNPHard_degConstrainedConnectedSubgraph_of_hamiltonianPath finGraphHamPathLanguage_isNPHard

/-- `degConstrainedConnectedSubgraphLanguage` is unconditionally $\mathrm{NP}$-complete under
standard Lean axioms. -/
theorem degConstrainedConnectedSubgraphLanguage_isNPComplete :
    IsNPComplete encodeDegConstrainedSubgraph degConstrainedConnectedSubgraphLanguage :=
  isNPComplete_iff.mpr
    ⟨degConstrainedConnectedSubgraphLanguage_inNP, degConstrainedConnectedSubgraphLanguage_isNPHard⟩

/-- Concrete positive witness: `independentSetToHamiltonianPath yesWitnessIndependentSet`
admits a Hamiltonian path. -/
theorem independentSetToHamiltonianPath_yesWitness_mem :
    independentSetToHamiltonianPath yesWitnessIndependentSet ∈ finGraphHamPathLanguage :=
  (independentSetToHamiltonianPath_mem_iff yesWitnessIndependentSet).mpr
    yesWitnessIndependentSet_mem

/-- Concrete negative witness: `independentSetToHamiltonianPath noWitnessIndependentSet`
admits no Hamiltonian path. -/
theorem independentSetToHamiltonianPath_noWitness_not_mem :
    independentSetToHamiltonianPath noWitnessIndependentSet ∉ finGraphHamPathLanguage :=
  fun h ↦ noWitnessIndependentSet_not_mem
    ((independentSetToHamiltonianPath_mem_iff noWitnessIndependentSet).mp h)

end Computability
