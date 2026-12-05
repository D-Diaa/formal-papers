module

public import PaperLib.Dynamics.Hyperbolic.NewhouseThickness.Basic

/-!
# Symmetric Middle-`α` Cantor Sets and Exact Newhouse Thickness Formulas

Construction and Newhouse thickness analysis of symmetric middle-`α` Cantor sets
$C_\alpha \subset [0, 1]$ ($\alpha \in (0, 1)$) with contraction factor
$\beta = (1 - \alpha)/2 \in (0, 1/2)$:

1. **Contractions, stages, binary word maps, cylinders, and central gaps**: `middleAlphaRatio`,
   `middleAlphaLeft`, `middleAlphaRight`, `preMiddleAlphaSet`, `middleAlphaCantorSet`,
   `middleAlphaWordMap`, `middleAlphaCylinder`, and `middleAlphaWordGap`, with affine expansion,
   word-append functoriality, and reflection equivariance under $x \mapsto 1 - x$.
2. **Cantor structure, self-similarity, symmetry, and middle-thirds specialization**:
   `isCantorSet_middleAlphaCantorSet`, $\inf C_\alpha = 0$, $\sup C_\alpha = 1$,
   $C_\alpha = T_{\alpha, 0}(C_\alpha) \cup T_{\alpha, 1}(C_\alpha)$, $(1 - \cdot)(C_\alpha) =
   C_\alpha$, and $C_{1/3} = \mathrm{cantorSet}$.
3. **Classification of bounded gaps and cylinder sections**: bijective correspondence $w \mapsto
   G_w$ with bounded gaps of $C_\alpha$, exact length $|G_w| = \alpha \beta^{|w|}$, cylinder
   section identity $C_\alpha \cap I_w = S_w(C_\alpha)$, and flanking cylinder gap-length bounds
   $\le \alpha \beta^{|w|+1} < \alpha \beta^{|w|}$.
4. **Exact bridge endpoints, local thickness, global Newhouse thickness, and benchmarks**: exact
   right/left bridge endpoints at $G_w$, uniform local and global thickness
   $(1 - \alpha)/(2\alpha)$, specializations $\tau(\mathrm{cantorSet}) = 1$, $\tau(C_{1/5}) = 2$,
   $\tau(C_{1/2}) = 1/2$, and realization of every $t > 0$ via $\alpha = 1/(2t + 1)$.

Formalized under standard Lean axioms.

## Main declarations

- Contractions, stages & symbolic cylinders: `PaperLib.Dynamics.middleAlphaRatio`,
  `PaperLib.Dynamics.middleAlphaRatio_pos`, `PaperLib.Dynamics.middleAlphaRatio_lt_half`,
  `PaperLib.Dynamics.middleAlphaRatio_mem_Ioo`, `PaperLib.Dynamics.middleAlphaLeft`,
  `PaperLib.Dynamics.middleAlphaRight`, `PaperLib.Dynamics.preMiddleAlphaSet`,
  `PaperLib.Dynamics.middleAlphaCantorSet`, `PaperLib.Dynamics.middleAlphaWordMap`,
  `PaperLib.Dynamics.middleAlphaWordMap_eq_affine`, `PaperLib.Dynamics.middleAlphaCylinder`,
  `PaperLib.Dynamics.middleAlphaWordGap`.
- Theorem `thm:nt-middle-alpha-thickness` (1): `PaperLib.Dynamics.zero_mem_middleAlphaCantorSet`,
  `PaperLib.Dynamics.one_mem_middleAlphaCantorSet`,
  `PaperLib.Dynamics.middleAlphaCantorSet_subset_unitInterval`,
  `PaperLib.Dynamics.csInf_middleAlphaCantorSet`, `PaperLib.Dynamics.csSup_middleAlphaCantorSet`,
  `PaperLib.Dynamics.middleAlphaCantorSet_symm`,
  `PaperLib.Dynamics.isCantorSet_middleAlphaCantorSet`,
  `PaperLib.Dynamics.middleAlphaCantorSet_eq_union`,
  `PaperLib.Dynamics.preMiddleAlphaSet_one_third_eq_preCantorSet`,
  `PaperLib.Dynamics.middleAlphaCantorSet_one_third_eq_cantorSet`,
  `PaperLib.Dynamics.cantorSet_symm`.
- Theorem `thm:nt-middle-alpha-thickness` (2): `PaperLib.Dynamics.middleAlphaWordGap_length`,
  `PaperLib.Dynamics.boundedGap_middleAlphaWordGap`,
  `PaperLib.Dynamics.middleAlphaWordGap_injective`,
  `PaperLib.Dynamics.boundedGap_middleAlphaCantorSet_iff`,
  `PaperLib.Dynamics.existsUnique_word_of_boundedGap_middleAlphaCantorSet`,
  `PaperLib.Dynamics.middleAlphaCantorSet_inter_cylinder`,
  `PaperLib.Dynamics.exists_append_of_boundedGap_subset_middleAlphaCylinder`,
  `PaperLib.Dynamics.gap_length_le_of_boundedGap_subset_middleAlphaCylinder`,
  `PaperLib.Dynamics.gap_length_le_of_boundedGap_middleAlpha_left_flank`,
  `PaperLib.Dynamics.gap_length_le_of_boundedGap_middleAlpha_right_flank`,
  `PaperLib.Dynamics.gap_length_lt_of_boundedGap_middleAlpha_left_flank`,
  `PaperLib.Dynamics.gap_length_lt_of_boundedGap_middleAlpha_right_flank`.
- Theorem `thm:nt-middle-alpha-thickness` (3):
  `PaperLib.Dynamics.rightBridgeEndpoint_middleAlphaWordGap`,
  `PaperLib.Dynamics.leftBridgeEndpoint_middleAlphaWordGap`,
  `PaperLib.Dynamics.localThickness_middleAlphaCantorSet`,
  `PaperLib.Dynamics.thickness_middleAlphaCantorSet`, `PaperLib.Dynamics.localThickness_cantorSet`,
  `PaperLib.Dynamics.thickness_cantorSet`,
  `PaperLib.Dynamics.thickness_middleAlphaCantorSet_one_fifth`,
  `PaperLib.Dynamics.thickness_middleAlphaCantorSet_one_half`,
  `PaperLib.Dynamics.exists_middleAlphaCantorSet_thickness_eq`.
-/

public section

open Filter Set Topology

namespace PaperLib.Dynamics

/-! ### Section 1: Contractions, Stages, Binary Word Maps, Cylinders, and Central Gaps -/

section Definitions

/-- Contraction ratio $\beta = (1 - \alpha)/2$ of the symmetric middle-`α` Cantor construction. -/
noncomputable def middleAlphaRatio (α : ℝ) : ℝ := (1 - α) / 2

@[grind =] lemma middleAlphaRatio_def (α : ℝ) : middleAlphaRatio α = (1 - α) / 2 := by rfl

@[simp, grind =] theorem one_sub_two_mul_middleAlphaRatio (α : ℝ) :
    1 - 2 * middleAlphaRatio α = α := by rw [middleAlphaRatio_def]; ring

@[simp, grind =] theorem middleAlphaRatio_zero : middleAlphaRatio 0 = 2⁻¹ := by
  rw [middleAlphaRatio_def]; norm_num

@[simp, grind =] theorem middleAlphaRatio_one : middleAlphaRatio 1 = 0 := by
  rw [middleAlphaRatio_def]; norm_num

@[simp, grind =] theorem middleAlphaRatio_one_third : middleAlphaRatio 3⁻¹ = 3⁻¹ := by
  rw [middleAlphaRatio_def]; norm_num

@[simp, grind =] theorem middleAlphaRatio_one_half : middleAlphaRatio 2⁻¹ = 4⁻¹ := by
  rw [middleAlphaRatio_def]; norm_num

@[simp, grind =] theorem middleAlphaRatio_one_fifth : middleAlphaRatio 5⁻¹ = 2 / 5 := by
  rw [middleAlphaRatio_def]; norm_num

@[simp, grind =] theorem middleAlphaRatio_pos_iff {α : ℝ} : 0 < middleAlphaRatio α ↔ α < 1 := by
  rw [middleAlphaRatio_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

@[simp, grind =] theorem middleAlphaRatio_lt_half_iff {α : ℝ} :
    middleAlphaRatio α < 2⁻¹ ↔ 0 < α := by
  rw [middleAlphaRatio_def]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `α ∈ (0, 1)`, the contraction ratio `middleAlphaRatio α = (1 - α) / 2` is positive. -/
theorem middleAlphaRatio_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : 0 < middleAlphaRatio α :=
  middleAlphaRatio_pos_iff.mpr hα.2

/-- For `α ∈ (0, 1)`, the contraction ratio satisfies `middleAlphaRatio α < 1 / 2`. -/
theorem middleAlphaRatio_lt_half {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : middleAlphaRatio α < 1 / 2 := by
  rw [one_div]; exact middleAlphaRatio_lt_half_iff.mpr hα.1

/-- For `α ∈ (0, 1)`, `middleAlphaRatio α ∈ (0, 1 / 2)`. -/
theorem middleAlphaRatio_mem_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    middleAlphaRatio α ∈ Set.Ioo 0 (1 / 2) :=
  ⟨middleAlphaRatio_pos hα, middleAlphaRatio_lt_half hα⟩

/-- For `α ∈ (0, 1)`, `middleAlphaRatio α < 1`. -/
theorem middleAlphaRatio_lt_one {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : middleAlphaRatio α < 1 :=
  (middleAlphaRatio_lt_half hα).trans (by norm_num)

/-- For `α ∈ (0, 1)`, `middleAlphaRatio α ≠ 0`. -/
theorem middleAlphaRatio_ne_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 1) : middleAlphaRatio α ≠ 0 :=
  (middleAlphaRatio_pos hα).ne'

/-- For `α ∈ (0, 1)`, `middleAlphaRatio α < 1 - middleAlphaRatio α`. -/
theorem middleAlphaRatio_lt_one_sub {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    middleAlphaRatio α < 1 - middleAlphaRatio α := by linarith [middleAlphaRatio_lt_half hα]

/-- Left contraction $T_{\alpha, 0}(x) = \beta x$ of the symmetric middle-`α` construction. -/
noncomputable def middleAlphaLeft (α x : ℝ) : ℝ := middleAlphaRatio α * x

@[grind =] lemma middleAlphaLeft_def (α x : ℝ) :
    middleAlphaLeft α x = middleAlphaRatio α * x := by rfl

@[simp, grind =] theorem middleAlphaLeft_zero (α : ℝ) : middleAlphaLeft α 0 = 0 := by
  rw [middleAlphaLeft_def, mul_zero]

@[simp, grind =] theorem middleAlphaLeft_one (α : ℝ) :
    middleAlphaLeft α 1 = middleAlphaRatio α := by rw [middleAlphaLeft_def, mul_one]

/-- Right contraction $T_{\alpha, 1}(x) = \beta x + (1 - \beta)$ of the symmetric middle-`α`
construction. -/
noncomputable def middleAlphaRight (α x : ℝ) : ℝ :=
  middleAlphaRatio α * x + (1 - middleAlphaRatio α)

@[grind =] lemma middleAlphaRight_def (α x : ℝ) :
    middleAlphaRight α x = middleAlphaRatio α * x + (1 - middleAlphaRatio α) := by rfl

@[simp, grind =] theorem middleAlphaRight_zero (α : ℝ) :
    middleAlphaRight α 0 = 1 - middleAlphaRatio α := by
  rw [middleAlphaRight_def, mul_zero, zero_add]

@[simp, grind =] theorem middleAlphaRight_one (α : ℝ) : middleAlphaRight α 1 = 1 := by
  rw [middleAlphaRight_def]; ring

/-- Reflection conjugation $1 - T_{\alpha, 0}(x) = T_{\alpha, 1}(1 - x)$. -/
theorem one_sub_middleAlphaLeft (α x : ℝ) :
    1 - middleAlphaLeft α x = middleAlphaRight α (1 - x) := by
  rw [middleAlphaLeft_def, middleAlphaRight_def]; ring

/-- Reflection conjugation $1 - T_{\alpha, 1}(x) = T_{\alpha, 0}(1 - x)$. -/
theorem one_sub_middleAlphaRight (α x : ℝ) :
    1 - middleAlphaRight α x = middleAlphaLeft α (1 - x) := by
  rw [middleAlphaLeft_def, middleAlphaRight_def]; ring

/-- Stage-$n$ compact union $E_\alpha^{(n)}$ of the symmetric middle-`α` Cantor construction. -/
noncomputable def preMiddleAlphaSet (α : ℝ) : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 => middleAlphaLeft α '' preMiddleAlphaSet α n ∪
      middleAlphaRight α '' preMiddleAlphaSet α n

@[simp, grind =] theorem preMiddleAlphaSet_zero (α : ℝ) :
    preMiddleAlphaSet α 0 = Set.Icc 0 1 := by rfl

@[simp, grind =] theorem preMiddleAlphaSet_succ (α : ℝ) (n : ℕ) :
    preMiddleAlphaSet α (n + 1) =
      middleAlphaLeft α '' preMiddleAlphaSet α n ∪
        middleAlphaRight α '' preMiddleAlphaSet α n := by rfl

/-- The symmetric middle-`α` Cantor set $C_\alpha = \bigcap_{n \in \mathbb{N}} E_\alpha^{(n)}$. -/
noncomputable def middleAlphaCantorSet (α : ℝ) : Set ℝ := ⋂ n, preMiddleAlphaSet α n

lemma middleAlphaCantorSet_def (α : ℝ) :
    middleAlphaCantorSet α = ⋂ n, preMiddleAlphaSet α n := by rfl

@[grind =] theorem mem_middleAlphaCantorSet_iff {α x : ℝ} :
    x ∈ middleAlphaCantorSet α ↔ ∀ n : ℕ, x ∈ preMiddleAlphaSet α n := Set.mem_iInter

/-- Iterated contraction $S_w : \mathbb{R} \to \mathbb{R}$ associated to a binary word
`w : List Bool`. -/
noncomputable def middleAlphaWordMap (α : ℝ) : List Bool → ℝ → ℝ
  | [] => id
  | false :: w => middleAlphaLeft α ∘ middleAlphaWordMap α w
  | true :: w => middleAlphaRight α ∘ middleAlphaWordMap α w

@[simp, grind =] theorem middleAlphaWordMap_nil (α : ℝ) : middleAlphaWordMap α [] = id := by rfl

@[simp, grind =] theorem middleAlphaWordMap_cons_false (α : ℝ) (w : List Bool) :
    middleAlphaWordMap α (false :: w) = middleAlphaLeft α ∘ middleAlphaWordMap α w := by rfl

@[simp, grind =] theorem middleAlphaWordMap_cons_true (α : ℝ) (w : List Bool) :
    middleAlphaWordMap α (true :: w) = middleAlphaRight α ∘ middleAlphaWordMap α w := by rfl

@[simp, grind =] theorem middleAlphaWordMap_append (α : ℝ) (w₁ w₂ : List Bool) :
    middleAlphaWordMap α (w₁ ++ w₂) = middleAlphaWordMap α w₁ ∘ middleAlphaWordMap α w₂ := by
  induction w₁ with
  | nil => rfl
  | cons b w₁ ih => cases b <;> simp [ih, Function.comp_assoc]

/-- Affine expansion $S_w(x) = \beta^{|w|} x + S_w(0)$ of `middleAlphaWordMap`. -/
theorem middleAlphaWordMap_eq_affine (α : ℝ) (w : List Bool) (x : ℝ) :
    middleAlphaWordMap α w x = (middleAlphaRatio α) ^ w.length * x + middleAlphaWordMap α w 0 := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp only [middleAlphaWordMap_cons_false, middleAlphaWordMap_cons_true,
      Function.comp_apply, List.length_cons, ih, middleAlphaLeft_def, middleAlphaRight_def] <;> ring

/-- Difference identity $S_w(x) - S_w(y) = \beta^{|w|}(x - y)$ for `middleAlphaWordMap`. -/
theorem middleAlphaWordMap_sub (α : ℝ) (w : List Bool) (x y : ℝ) :
    middleAlphaWordMap α w x - middleAlphaWordMap α w y =
      (middleAlphaRatio α) ^ w.length * (x - y) := by
  rw [middleAlphaWordMap_eq_affine α w x, middleAlphaWordMap_eq_affine α w y]; ring

/-- Right cylinder endpoint formula $S_w(1) = S_w(0) + \beta^{|w|}$. -/
theorem middleAlphaWordMap_one_eq (α : ℝ) (w : List Bool) :
    middleAlphaWordMap α w 1 = middleAlphaWordMap α w 0 + (middleAlphaRatio α) ^ w.length := by
  rw [middleAlphaWordMap_eq_affine]; ring

/-- Reflection equivariance $1 - S_w(x) = S_{\overline{w}}(1 - x)$, where $\overline{w}$ negates
each bit of `w`. -/
theorem one_sub_middleAlphaWordMap (α : ℝ) (w : List Bool) (x : ℝ) :
    1 - middleAlphaWordMap α w x = middleAlphaWordMap α (w.map Bool.not) (1 - x) := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [one_sub_middleAlphaLeft, one_sub_middleAlphaRight, ih]

/-- Level-$|w|$ closed cylinder interval $I_w = [S_w(0), S_w(1)]$ of the symmetric middle-`α`
construction. -/
noncomputable def middleAlphaCylinder (α : ℝ) (w : List Bool) : Set ℝ :=
  Set.Icc (middleAlphaWordMap α w 0) (middleAlphaWordMap α w 1)

lemma middleAlphaCylinder_def (α : ℝ) (w : List Bool) :
    middleAlphaCylinder α w =
      Set.Icc (middleAlphaWordMap α w 0) (middleAlphaWordMap α w 1) := by rfl

@[simp, grind =] theorem mem_middleAlphaCylinder_iff {α : ℝ} {w : List Bool} {x : ℝ} :
    x ∈ middleAlphaCylinder α w ↔
      middleAlphaWordMap α w 0 ≤ x ∧ x ≤ middleAlphaWordMap α w 1 := Iff.rfl

@[simp, grind =] theorem middleAlphaCylinder_nil (α : ℝ) : middleAlphaCylinder α [] = Set.Icc 0 1 :=
  by rw [middleAlphaCylinder_def]; simp

/-- Left sub-cylinder $I_{w 0} = [S_w(0), S_w(\beta)]$. -/
theorem middleAlphaCylinder_append_false (α : ℝ) (w : List Bool) :
    middleAlphaCylinder α (w ++ [false]) =
      Set.Icc (middleAlphaWordMap α w 0) (middleAlphaWordMap α w (middleAlphaRatio α)) := by
  rw [middleAlphaCylinder_def]; simp

/-- Right sub-cylinder $I_{w 1} = [S_w(1 - \beta), S_w(1)]$. -/
theorem middleAlphaCylinder_append_true (α : ℝ) (w : List Bool) :
    middleAlphaCylinder α (w ++ [true]) =
      Set.Icc (middleAlphaWordMap α w (1 - middleAlphaRatio α)) (middleAlphaWordMap α w 1) := by
  rw [middleAlphaCylinder_def]; simp

/-- Central bounded-gap endpoint pair $G_w = (S_w(\beta), S_w(1 - \beta))$ indexed by `w`. -/
noncomputable def middleAlphaWordGap (α : ℝ) (w : List Bool) : ℝ × ℝ :=
  (middleAlphaWordMap α w (middleAlphaRatio α), middleAlphaWordMap α w (1 - middleAlphaRatio α))

lemma middleAlphaWordGap_def (α : ℝ) (w : List Bool) :
    middleAlphaWordGap α w =
      (middleAlphaWordMap α w (middleAlphaRatio α),
       middleAlphaWordMap α w (1 - middleAlphaRatio α)) := by rfl

@[simp, grind =] theorem middleAlphaWordGap_fst (α : ℝ) (w : List Bool) :
    (middleAlphaWordGap α w).1 = middleAlphaWordMap α w (middleAlphaRatio α) := by rfl

@[simp, grind =] theorem middleAlphaWordGap_snd (α : ℝ) (w : List Bool) :
    (middleAlphaWordGap α w).2 = middleAlphaWordMap α w (1 - middleAlphaRatio α) := by rfl

/-- Root central gap $G_{[]} = (\beta, 1 - \beta)$. -/
theorem middleAlphaWordGap_nil (α : ℝ) :
    middleAlphaWordGap α [] = (middleAlphaRatio α, 1 - middleAlphaRatio α) := by
  rw [middleAlphaWordGap_def]; simp

/-- Exact length $(G_w)_2 - (G_w)_1 = \alpha \beta^{|w|}$ of `middleAlphaWordGap α w`. -/
theorem middleAlphaWordGap_length (α : ℝ) (w : List Bool) :
    (middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1 =
      α * (middleAlphaRatio α) ^ w.length := by
  rw [middleAlphaWordGap_fst, middleAlphaWordGap_snd, middleAlphaWordMap_sub]
  have h : 1 - middleAlphaRatio α - middleAlphaRatio α = α := by rw [middleAlphaRatio_def]; ring
  rw [h, mul_comm]

theorem one_sub_middleAlphaWordGap_fst (α : ℝ) (w : List Bool) :
    1 - (middleAlphaWordGap α w).1 = (middleAlphaWordGap α (w.map Bool.not)).2 := by
  simp [one_sub_middleAlphaWordMap]

theorem one_sub_middleAlphaWordGap_snd (α : ℝ) (w : List Bool) :
    1 - (middleAlphaWordGap α w).2 = (middleAlphaWordGap α (w.map Bool.not)).1 := by
  rw [middleAlphaWordGap_snd, one_sub_middleAlphaWordMap, middleAlphaWordGap_fst, sub_sub_cancel]

end Definitions

/-! ### Section 2: Monotonicity, Cylinders, Cantor Structure, Self-Similarity, and `α = 1 / 3` -/

section CantorStructure

private lemma zero_mem_preMiddleAlphaSet (α : ℝ) (n : ℕ) : (0 : ℝ) ∈ preMiddleAlphaSet α n := by
  induction n with
  | zero => simp
  | succ n ih => exact Or.inl ⟨0, ih, middleAlphaLeft_zero α⟩

private lemma one_mem_preMiddleAlphaSet (α : ℝ) (n : ℕ) : (1 : ℝ) ∈ preMiddleAlphaSet α n := by
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, middleAlphaRight_one α⟩

/-- `0` belongs to `middleAlphaCantorSet α`. -/
@[simp, grind .] theorem zero_mem_middleAlphaCantorSet {α : ℝ} : (0 : ℝ) ∈ middleAlphaCantorSet α :=
  mem_middleAlphaCantorSet_iff.mpr (zero_mem_preMiddleAlphaSet α)

/-- `1` belongs to `middleAlphaCantorSet α`. -/
@[simp, grind .] theorem one_mem_middleAlphaCantorSet {α : ℝ} : (1 : ℝ) ∈ middleAlphaCantorSet α :=
  mem_middleAlphaCantorSet_iff.mpr (one_mem_preMiddleAlphaSet α)

/-- `middleAlphaCantorSet α` is contained in `[0, 1]`. -/
theorem middleAlphaCantorSet_subset_unitInterval {α : ℝ} :
    middleAlphaCantorSet α ⊆ Set.Icc 0 1 := Set.iInter_subset (preMiddleAlphaSet α) 0

/-- `sInf (middleAlphaCantorSet α) = 0`. -/
@[simp, grind =] theorem csInf_middleAlphaCantorSet {α : ℝ} : sInf (middleAlphaCantorSet α) = 0 :=
  IsLeast.csInf_eq ⟨zero_mem_middleAlphaCantorSet,
    fun _ hx ↦ (middleAlphaCantorSet_subset_unitInterval hx).1⟩

/-- `sSup (middleAlphaCantorSet α) = 1`. -/
@[simp, grind =] theorem csSup_middleAlphaCantorSet {α : ℝ} : sSup (middleAlphaCantorSet α) = 1 :=
  IsGreatest.csSup_eq ⟨one_mem_middleAlphaCantorSet,
    fun _ hx ↦ (middleAlphaCantorSet_subset_unitInterval hx).2⟩

private lemma preMiddleAlphaSet_symm (α : ℝ) (n : ℕ) :
    (fun x ↦ 1 - x) '' preMiddleAlphaSet α n = preMiddleAlphaSet α n := by
  induction n with
  | zero =>
    ext y; simp only [preMiddleAlphaSet_zero, Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨_, ⟨hx0, hx1⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy0, hy1⟩ ↦ ⟨1 - y, ⟨by linarith [hy1], by linarith [hy0]⟩, by ring⟩⟩
  | succ n ih =>
    rw [preMiddleAlphaSet_succ, Set.image_union, ← Set.image_comp, ← Set.image_comp,
      show ((fun x ↦ 1 - x) ∘ middleAlphaLeft α) = middleAlphaRight α ∘ (fun x ↦ 1 - x) from
        funext (one_sub_middleAlphaLeft α),
      show ((fun x ↦ 1 - x) ∘ middleAlphaRight α) = middleAlphaLeft α ∘ (fun x ↦ 1 - x) from
        funext (one_sub_middleAlphaRight α),
      Set.image_comp, Set.image_comp, ih, Set.union_comm]

/-- Midpoint reflection symmetry $(x \mapsto 1 - x)(C_\alpha) = C_\alpha$. -/
@[simp, grind =] theorem middleAlphaCantorSet_symm {α : ℝ} :
    (fun x ↦ 1 - x) '' middleAlphaCantorSet α = middleAlphaCantorSet α := by
  rw [middleAlphaCantorSet_def,
    Set.image_iInter (Function.Involutive.bijective (fun x : ℝ ↦ sub_sub_cancel 1 x))]
  exact iInter_congr (preMiddleAlphaSet_symm α)

/-- At `α = 1 / 3`, stage `n` of `preMiddleAlphaSet` coincides with `preCantorSet n`. -/
theorem preMiddleAlphaSet_one_third_eq_preCantorSet (n : ℕ) :
    preMiddleAlphaSet (1 / 3) n = preCantorSet n := by
  have hL : middleAlphaLeft (1 / 3) = (· / 3) := by
    funext x; rw [middleAlphaLeft_def, middleAlphaRatio_def]; ring
  have hR : middleAlphaRight (1 / 3) = (fun x ↦ (2 + x) / 3) := by
    funext x; rw [middleAlphaRight_def, middleAlphaRatio_def]; ring
  induction n with
  | zero => rfl
  | succ n ih => rw [preMiddleAlphaSet_succ, preCantorSet_succ, ih, hL, hR]

/-- At `α = 1 / 3`, `middleAlphaCantorSet (1 / 3)` coincides with `cantorSet`. -/
theorem middleAlphaCantorSet_one_third_eq_cantorSet :
    middleAlphaCantorSet (1 / 3) = cantorSet := by
  simp_rw [middleAlphaCantorSet_def, cantorSet, preMiddleAlphaSet_one_third_eq_preCantorSet]

/-- Reflection symmetry $(x \mapsto 1 - x)(\mathrm{cantorSet}) = \mathrm{cantorSet}$. -/
theorem cantorSet_symm : (fun x ↦ 1 - x) '' cantorSet = cantorSet := by
  rw [← middleAlphaCantorSet_one_third_eq_cantorSet, middleAlphaCantorSet_symm]

/-- For `α ∈ (0, 1)`, `middleAlphaLeft α` is strictly increasing. -/
theorem strictMono_middleAlphaLeft {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMono (middleAlphaLeft α) := fun _ _ hxy ↦ by
  rw [middleAlphaLeft_def, middleAlphaLeft_def]
  exact mul_lt_mul_of_pos_left hxy (middleAlphaRatio_pos hα)

/-- For `α ∈ (0, 1)`, `middleAlphaRight α` is strictly increasing. -/
theorem strictMono_middleAlphaRight {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    StrictMono (middleAlphaRight α) := fun _ _ hxy ↦ by
  rw [middleAlphaRight_def, middleAlphaRight_def]
  linarith [mul_lt_mul_of_pos_left hxy (middleAlphaRatio_pos hα)]

/-- For `α ∈ (0, 1)` and any word `w`, `middleAlphaWordMap α w` is strictly increasing. -/
theorem strictMono_middleAlphaWordMap {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) :
    StrictMono (middleAlphaWordMap α w) := fun x y hxy ↦ by
  rw [middleAlphaWordMap_eq_affine α w x, middleAlphaWordMap_eq_affine α w y]
  linarith [mul_lt_mul_of_pos_left hxy (pow_pos (middleAlphaRatio_pos hα) w.length)]

theorem middleAlphaWordMap_image_Icc {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) (a b : ℝ) :
    middleAlphaWordMap α w '' Set.Icc a b =
      Set.Icc (middleAlphaWordMap α w a) (middleAlphaWordMap α w b) := by
  have hr : 0 < (middleAlphaRatio α) ^ w.length := pow_pos (middleAlphaRatio_pos hα) w.length
  ext y; simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨x, ⟨hax, hxb⟩, hy⟩ ↦ ⟨hy ▸ (strictMono_middleAlphaWordMap hα w).monotone hax,
    hy ▸ (strictMono_middleAlphaWordMap hα w).monotone hxb⟩, fun ⟨hay, hyb⟩ ↦ ?_⟩
  refine ⟨(y - middleAlphaWordMap α w 0) / (middleAlphaRatio α) ^ w.length, ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ hr]; linarith [middleAlphaWordMap_eq_affine α w a, hay]
  · rw [div_le_iff₀ hr]; linarith [middleAlphaWordMap_eq_affine α w b, hyb]
  · rw [middleAlphaWordMap_eq_affine]; field_simp [hr.ne']; ring

theorem middleAlphaWordMap_image_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) (a b : ℝ) :
    middleAlphaWordMap α w '' Set.Ioo a b =
      Set.Ioo (middleAlphaWordMap α w a) (middleAlphaWordMap α w b) := by
  have hr : 0 < (middleAlphaRatio α) ^ w.length := pow_pos (middleAlphaRatio_pos hα) w.length
  ext y; simp only [Set.mem_image, Set.mem_Ioo]
  refine ⟨fun ⟨x, ⟨hax, hxb⟩, hy⟩ ↦ ⟨hy ▸ strictMono_middleAlphaWordMap hα w hax,
    hy ▸ strictMono_middleAlphaWordMap hα w hxb⟩, fun ⟨hay, hyb⟩ ↦ ?_⟩
  refine ⟨(y - middleAlphaWordMap α w 0) / (middleAlphaRatio α) ^ w.length, ⟨?_, ?_⟩, ?_⟩
  · rw [lt_div_iff₀ hr]; linarith [middleAlphaWordMap_eq_affine α w a, hay]
  · rw [div_lt_iff₀ hr]; linarith [middleAlphaWordMap_eq_affine α w b, hyb]
  · rw [middleAlphaWordMap_eq_affine]; field_simp [hr.ne']; ring

theorem middleAlphaCylinder_eq_image_unitInterval {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) :
    middleAlphaCylinder α w = middleAlphaWordMap α w '' Set.Icc 0 1 :=
  (middleAlphaWordMap_image_Icc hα w 0 1).symm

private lemma middleAlphaLeft_image_unitInterval {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    middleAlphaLeft α '' Set.Icc 0 1 = Set.Icc 0 (middleAlphaRatio α) := by
  simpa using middleAlphaWordMap_image_Icc hα [false] 0 1

private lemma middleAlphaRight_image_unitInterval {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    middleAlphaRight α '' Set.Icc 0 1 = Set.Icc (1 - middleAlphaRatio α) 1 := by
  simpa using middleAlphaWordMap_image_Icc hα [true] 0 1

/-- For `α ∈ (0, 1)`, the stages `preMiddleAlphaSet α` are decreasing (`Antitone`). -/
theorem preMiddleAlphaSet_antitone {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Antitone (preMiddleAlphaSet α) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
    rw [preMiddleAlphaSet_succ, preMiddleAlphaSet_zero, middleAlphaLeft_image_unitInterval hα,
      middleAlphaRight_image_unitInterval hα]
    rintro x (hx | hx) <;> exact ⟨by linarith [hx.1, middleAlphaRatio_lt_half hα],
      by linarith [hx.2, middleAlphaRatio_pos hα, middleAlphaRatio_lt_half hα]⟩
  | succ n ih =>
    exact Set.union_subset_union (Set.image_mono ih) (Set.image_mono ih)

/-- Stage `n` of `preMiddleAlphaSet α` is the union of all level-`n` cylinders. -/
theorem preMiddleAlphaSet_eq_biUnion_cylinder {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (n : ℕ) :
    preMiddleAlphaSet α n = ⋃ (w : List Bool) (_ : w.length = n), middleAlphaCylinder α w := by
  induction n with
  | zero =>
    ext x; simp only [preMiddleAlphaSet_zero, List.length_eq_zero_iff, Set.iUnion_iUnion_eq_left,
      middleAlphaCylinder_nil]
  | succ n ih =>
    ext x; simp only [preMiddleAlphaSet_succ, ih, Set.image_iUnion, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨w, rfl, hxw⟩ | ⟨w, rfl, hxw⟩)
      · refine ⟨false :: w, rfl, ?_⟩
        rw [middleAlphaCylinder_eq_image_unitInterval hα] at hxw ⊢
        rcases hxw with ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
      · refine ⟨true :: w, rfl, ?_⟩
        rw [middleAlphaCylinder_eq_image_unitInterval hα] at hxw ⊢
        rcases hxw with ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨w, hwlen, hxw⟩
      cases w with
      | nil => simp at hwlen
      | cons b u =>
        rw [middleAlphaCylinder_eq_image_unitInterval hα] at hxw
        rcases hxw with ⟨y, hy, rfl⟩
        have hy_mem : middleAlphaWordMap α u y ∈ middleAlphaCylinder α u :=
          (middleAlphaCylinder_eq_image_unitInterval hα u).symm ▸
            (⟨y, hy, rfl⟩ : middleAlphaWordMap α u y ∈ middleAlphaWordMap α u '' Set.Icc 0 1)
        cases b <;> [exact Or.inl ⟨u, Nat.succ.inj hwlen, _, hy_mem, rfl⟩;
          exact Or.inr ⟨u, Nat.succ.inj hwlen, _, hy_mem, rfl⟩]

theorem middleAlphaCylinder_subset_unitInterval {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) :
    middleAlphaCylinder α w ⊆ Set.Icc 0 1 := by
  refine (Set.subset_iUnion₂ (s := fun u (_ : u.length = w.length) ↦ middleAlphaCylinder α u) w
    rfl).trans ?_
  rw [← preMiddleAlphaSet_eq_biUnion_cylinder hα w.length, ← preMiddleAlphaSet_zero α]
  exact preMiddleAlphaSet_antitone hα (Nat.zero_le w.length)

private lemma middleAlphaWordGap_Ioo_subset_cylinder {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) :
    Set.Ioo (middleAlphaWordGap α w).1 (middleAlphaWordGap α w).2 ⊆ middleAlphaCylinder α w :=
  fun _ hz ↦ ⟨(strictMono_middleAlphaWordMap hα w (middleAlphaRatio_pos hα)).le.trans hz.1.le,
    hz.2.le.trans (strictMono_middleAlphaWordMap hα w (by linarith [middleAlphaRatio_pos hα])).le⟩

theorem middleAlphaCylinder_append {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w₁ w₂ : List Bool) :
    middleAlphaCylinder α (w₁ ++ w₂) = middleAlphaWordMap α w₁ '' middleAlphaCylinder α w₂ := by
  rw [middleAlphaCylinder_def, middleAlphaCylinder_def, middleAlphaWordMap_image_Icc hα w₁]; simp

private lemma middleAlphaCylinder_cons_subset {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (b : Bool)
    (u : List Bool) :
    middleAlphaCylinder α (b :: u) ⊆ middleAlphaCylinder α [b] := by
  rw [show b :: u = [b] ++ u from rfl, middleAlphaCylinder_append hα [b] u,
    middleAlphaCylinder_eq_image_unitInterval hα [b]]
  exact Set.image_mono (middleAlphaCylinder_subset_unitInterval hα u)

private lemma middleAlphaCylinder_cons_false_subset {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (u : List Bool) : middleAlphaCylinder α (false :: u) ⊆ Set.Icc 0 (middleAlphaRatio α) := by
  simpa [middleAlphaCylinder_def] using middleAlphaCylinder_cons_subset hα false u

private lemma middleAlphaCylinder_cons_true_subset {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (u : List Bool) : middleAlphaCylinder α (true :: u) ⊆ Set.Icc (1 - middleAlphaRatio α) 1 := by
  simpa [middleAlphaCylinder_def] using middleAlphaCylinder_cons_subset hα true u

private lemma middleAlphaWordGap_cons_Ioo {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (b : Bool)
    (u : List Bool) :
    Set.Ioo (middleAlphaWordGap α (b :: u)).1 (middleAlphaWordGap α (b :: u)).2 =
      middleAlphaWordMap α [b] ''
        Set.Ioo (middleAlphaWordGap α u).1 (middleAlphaWordGap α u).2 := by
  rw [middleAlphaWordMap_image_Ioo hα [b], middleAlphaWordGap_fst, middleAlphaWordGap_snd,
    middleAlphaWordGap_fst, middleAlphaWordGap_snd, show b :: u = [b] ++ u from rfl,
    middleAlphaWordMap_append]; rfl

private lemma bijective_middleAlphaLeft {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Function.Bijective (middleAlphaLeft α) :=
  ⟨(strictMono_middleAlphaLeft hα).injective, fun y ↦ ⟨y / middleAlphaRatio α, by
    rw [middleAlphaLeft_def, mul_div_cancel₀ _ (middleAlphaRatio_ne_zero hα)]⟩⟩

private lemma bijective_middleAlphaRight {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Function.Bijective (middleAlphaRight α) :=
  ⟨(strictMono_middleAlphaRight hα).injective, fun y ↦
    ⟨(y - (1 - middleAlphaRatio α)) / middleAlphaRatio α, by
      rw [middleAlphaRight_def, mul_div_cancel₀ _ (middleAlphaRatio_ne_zero hα)]; ring⟩⟩

/-- Self-similarity identity $C_\alpha = T_{\alpha, 0}(C_\alpha) \cup T_{\alpha, 1}(C_\alpha)$ for
`α ∈ (0, 1)`. -/
theorem middleAlphaCantorSet_eq_union {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    middleAlphaCantorSet α =
      middleAlphaLeft α '' middleAlphaCantorSet α ∪
        middleAlphaRight α '' middleAlphaCantorSet α := by
  rw [middleAlphaCantorSet_def, Set.image_iInter (bijective_middleAlphaLeft hα),
    Set.image_iInter (bijective_middleAlphaRight hα)]
  simp_rw [← Function.comp_def,
    ← Set.iInter_union_of_antitone
      (Set.monotone_image.comp_antitone (preMiddleAlphaSet_antitone hα))
      (Set.monotone_image.comp_antitone (preMiddleAlphaSet_antitone hα)),
    Function.comp_def, ← preMiddleAlphaSet_succ]
  exact ((preMiddleAlphaSet_antitone hα).iInter_nat_add 1).symm

/-- For `α ∈ (0, 1)` and any word `w`, `middleAlphaWordMap α w` maps `middleAlphaCantorSet α` into
itself. -/
theorem middleAlphaWordMap_mem_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) {x : ℝ} (hx : x ∈ middleAlphaCantorSet α) :
    middleAlphaWordMap α w x ∈ middleAlphaCantorSet α := by
  induction w with
  | nil => simpa using hx
  | cons b w ih =>
    rw [middleAlphaCantorSet_eq_union hα]
    cases b <;> [exact Or.inl ⟨_, ih, rfl⟩; exact Or.inr ⟨_, ih, rfl⟩]

theorem middleAlphaWordMap_zero_mem_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) : middleAlphaWordMap α w 0 ∈ middleAlphaCantorSet α :=
  middleAlphaWordMap_mem_middleAlphaCantorSet hα w zero_mem_middleAlphaCantorSet

theorem middleAlphaWordMap_one_mem_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) : middleAlphaWordMap α w 1 ∈ middleAlphaCantorSet α :=
  middleAlphaWordMap_mem_middleAlphaCantorSet hα w one_mem_middleAlphaCantorSet

/-- Complement decomposition $[0, 1] \setminus E_\alpha^{(n)} = \bigcup_{|w| < n} G_w$ for
`α ∈ (0, 1)`. -/
theorem unitInterval_sdiff_preMiddleAlphaSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (n : ℕ) :
    Set.Icc 0 1 \ preMiddleAlphaSet α n =
      ⋃ (w : List Bool) (_ : w.length < n),
        Set.Ioo (middleAlphaWordGap α w).1 (middleAlphaWordGap α w).2 := by
  have hβsub := middleAlphaRatio_lt_one_sub hα
  have hIL := middleAlphaLeft_image_unitInterval hα
  have hIR := middleAlphaRight_image_unitInterval hα
  induction n with
  | zero => simp
  | succ n ih =>
    have hsubL : middleAlphaLeft α '' preMiddleAlphaSet α n ⊆ Set.Icc 0 (middleAlphaRatio α) :=
      (Set.image_mono (preMiddleAlphaSet_antitone hα (Nat.zero_le n))).trans hIL.subset
    have hsubR : middleAlphaRight α '' preMiddleAlphaSet α n ⊆
        Set.Icc (1 - middleAlphaRatio α) 1 :=
      (Set.image_mono (preMiddleAlphaSet_antitone hα (Nat.zero_le n))).trans hIR.subset
    ext x; simp only [Set.mem_sdiff, preMiddleAlphaSet_succ, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨hx01, hnmem⟩; push Not at hnmem
      rcases lt_or_ge (middleAlphaRatio α) x with hgtβ | hleβ
      · rcases lt_or_ge x (1 - middleAlphaRatio α) with hlt1β | hge1β
        · exact ⟨[], Nat.zero_lt_succ n, by simpa [middleAlphaWordGap_nil] using ⟨hgtβ, hlt1β⟩⟩
        · obtain ⟨y, hy01, rfl⟩ : x ∈ middleAlphaRight α '' Set.Icc 0 1 :=
            hIR.symm ▸ ⟨hge1β, hx01.2⟩
          have hy_sdiff : y ∈ Set.Icc 0 1 \ preMiddleAlphaSet α n :=
            ⟨hy01, fun hyE ↦ hnmem.2 ⟨y, hyE, rfl⟩⟩
          rw [ih, Set.mem_iUnion₂] at hy_sdiff; rcases hy_sdiff with ⟨w, hwlen, hyw⟩
          exact ⟨true :: w, Nat.succ_lt_succ hwlen,
            strictMono_middleAlphaRight hα hyw.1, strictMono_middleAlphaRight hα hyw.2⟩
      · obtain ⟨y, hy01, rfl⟩ : x ∈ middleAlphaLeft α '' Set.Icc 0 1 := hIL.symm ▸ ⟨hx01.1, hleβ⟩
        have hy_sdiff : y ∈ Set.Icc 0 1 \ preMiddleAlphaSet α n :=
          ⟨hy01, fun hyE ↦ hnmem.1 ⟨y, hyE, rfl⟩⟩
        rw [ih, Set.mem_iUnion₂] at hy_sdiff; rcases hy_sdiff with ⟨w, hwlen, hyw⟩
        exact ⟨false :: w, Nat.succ_lt_succ hwlen,
          strictMono_middleAlphaLeft hα hyw.1, strictMono_middleAlphaLeft hα hyw.2⟩
    · rintro ⟨w, hwlen, hxw⟩
      refine ⟨middleAlphaCylinder_subset_unitInterval hα w
        (middleAlphaWordGap_Ioo_subset_cylinder hα w hxw), ?_⟩
      cases w with
      | nil =>
        simp only [middleAlphaWordGap_nil, Set.mem_Ioo] at hxw
        rintro (hxL | hxR) <;> [linarith [(hsubL hxL).2, hxw.1]; linarith [(hsubR hxR).1, hxw.2]]
      | cons b u =>
        have hulen : u.length < n := Nat.lt_of_succ_lt_succ hwlen
        rcases (middleAlphaWordGap_cons_Ioo hα b u ▸ hxw) with ⟨y, hyu, rfl⟩
        have hynE : y ∉ preMiddleAlphaSet α n := fun hyE ↦
          (ih.symm ▸ Set.mem_iUnion₂.mpr ⟨u, hulen, hyu⟩ :
            y ∈ Set.Icc 0 1 \ preMiddleAlphaSet α n).2 hyE
        cases b
        · have hxI := middleAlphaCylinder_cons_false_subset hα u
            (middleAlphaWordGap_Ioo_subset_cylinder hα _ hxw)
          rintro (⟨z, hzE, hz_eq⟩ | hxR)
          · exact hynE ((strictMono_middleAlphaWordMap hα [false]).injective hz_eq ▸ hzE)
          · linarith [(hsubR hxR).1, hxI.2]
        · have hxI := middleAlphaCylinder_cons_true_subset hα u
            (middleAlphaWordGap_Ioo_subset_cylinder hα _ hxw)
          rintro (hxL | ⟨z, hzE, hz_eq⟩)
          · linarith [(hsubL hxL).2, hxI.1]
          · exact hynE ((strictMono_middleAlphaWordMap hα [true]).injective hz_eq ▸ hzE)

/-- Full complement decomposition $[0, 1] \setminus C_\alpha = \bigcup_{w \in \{0, 1\}^*} G_w$ for
`α ∈ (0, 1)`. -/
theorem unitInterval_sdiff_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Set.Icc 0 1 \ middleAlphaCantorSet α =
      ⋃ w : List Bool, Set.Ioo (middleAlphaWordGap α w).1 (middleAlphaWordGap α w).2 := by
  ext x; simp only [Set.mem_sdiff, mem_middleAlphaCantorSet_iff, not_forall, Set.mem_iUnion]
  constructor
  · rintro ⟨hx01, n, hxn⟩
    have hmem : x ∈ Set.Icc 0 1 \ preMiddleAlphaSet α n := ⟨hx01, hxn⟩
    rw [unitInterval_sdiff_preMiddleAlphaSet hα n, Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨w, _, hxw⟩; exact ⟨w, hxw⟩
  · rintro ⟨w, hxw⟩
    have hmem : x ∈ Set.Icc 0 1 \ preMiddleAlphaSet α (w.length + 1) :=
      (unitInterval_sdiff_preMiddleAlphaSet hα (w.length + 1)).symm ▸
        Set.mem_iUnion₂.mpr ⟨w, Nat.lt_succ_self _, hxw⟩
    exact ⟨hmem.1, w.length + 1, hmem.2⟩

private lemma isClosed_preMiddleAlphaSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (n : ℕ) :
    IsClosed (preMiddleAlphaSet α n) := by
  let f := Homeomorph.mulLeft₀ (middleAlphaRatio α) (middleAlphaRatio_ne_zero hα)
  let g := f.trans (Homeomorph.addRight (1 - middleAlphaRatio α))
  have hf : middleAlphaLeft α = ⇑f := funext fun _ ↦ rfl
  have hg : middleAlphaRight α = ⇑g := funext fun _ ↦ rfl
  induction n with
  | zero => exact isClosed_Icc
  | succ n ih =>
    rw [preMiddleAlphaSet_succ, hf, hg]
    exact (f.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih).union
      (g.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih)

/-- For `α ∈ (0, 1)`, `middleAlphaCantorSet α` is a Cantor set in `ℝ`. -/
theorem isCantorSet_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Descriptive.IsCantorSet (middleAlphaCantorSet α) := by
  have hclosed : IsClosed (middleAlphaCantorSet α) :=
    isClosed_iInter (isClosed_preMiddleAlphaSet hα)
  have hcompact : IsCompact (middleAlphaCantorSet α) :=
    isCompact_Icc.of_isClosed_subset hclosed middleAlphaCantorSet_subset_unitInterval
  have hβ0 := middleAlphaRatio_pos hα
  have hβ1 := middleAlphaRatio_lt_one hα
  refine Descriptive.isCantorSet_iff.mpr ⟨⟨0, zero_mem_middleAlphaCantorSet⟩, hcompact,
    ⟨hclosed, preperfect_iff_nhds.mpr fun x hx U hU ↦ ?_⟩, fun t ht hpre x hx y hy ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hβ1
    have hxn : x ∈ preMiddleAlphaSet α n := mem_middleAlphaCantorSet_iff.mp hx n
    rw [preMiddleAlphaSet_eq_biUnion_cylinder hα n, Set.mem_iUnion₂] at hxn
    rcases hxn with ⟨w, rfl, hxw⟩
    by_cases hxeq : x = middleAlphaWordMap α w 0
    · refine ⟨middleAlphaWordMap α w 1, ⟨hball ?_,
        middleAlphaWordMap_one_mem_middleAlphaCantorSet hα w⟩,
        hxeq ▸ (strictMono_middleAlphaWordMap hα w zero_lt_one).ne'⟩
      rw [Metric.mem_ball, Real.dist_eq, hxeq, middleAlphaWordMap_sub, abs_of_pos]
      · simpa using hn
      · exact mul_pos (pow_pos hβ0 w.length) (sub_pos.mpr zero_lt_one)
    · refine ⟨middleAlphaWordMap α w 0, ⟨hball ?_,
        middleAlphaWordMap_zero_mem_middleAlphaCantorSet hα w⟩, Ne.symm hxeq⟩
      have hdist : |middleAlphaWordMap α w 0 - x| ≤ (middleAlphaRatio α) ^ w.length :=
        abs_sub_le_iff.mpr ⟨by linarith [hxw.1, pow_pos hβ0 w.length],
          by linarith [hxw.2, middleAlphaWordMap_one_eq α w]⟩
      rw [Metric.mem_ball, Real.dist_eq]; exact hdist.trans_lt hn
  · by_contra hne
    have hsubIcc : ∀ a b : ℝ, a ∈ t → b ∈ t → a < b → False := fun a b ha hb hab ↦ by
      have hIcc : Set.Icc a b ⊆ middleAlphaCantorSet α :=
        fun z hz ↦ ht (hpre.ordConnected.out ha hb hz)
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr hab)) hβ1
      set m := (a + b) / 2 with hm_def
      have hm : m ∈ preMiddleAlphaSet α n :=
        mem_middleAlphaCantorSet_iff.mp (hIcc ⟨by linarith, by linarith⟩) n
      rw [preMiddleAlphaSet_eq_biUnion_cylinder hα n, Set.mem_iUnion₂] at hm
      rcases hm with ⟨w, rfl, hmw⟩
      set c := middleAlphaWordMap α w (1 / 2)
      have hc_gap : c ∈ Set.Ioo (middleAlphaWordGap α w).1 (middleAlphaWordGap α w).2 :=
        ⟨strictMono_middleAlphaWordMap hα w (middleAlphaRatio_lt_half hα),
         strictMono_middleAlphaWordMap hα w (by linarith [middleAlphaRatio_lt_half hα])⟩
      have hc_cyl : middleAlphaWordMap α w 0 ≤ c ∧ c ≤ middleAlphaWordMap α w 1 :=
        ⟨(strictMono_middleAlphaWordMap hα w (by norm_num : (0 : ℝ) < 1 / 2)).le,
         (strictMono_middleAlphaWordMap hα w (by norm_num : (1 / 2 : ℝ) < 1)).le⟩
      have hmw_bounds : middleAlphaWordMap α w 0 ≤ m ∧ m ≤ middleAlphaWordMap α w 1 := hmw
      have hlen := middleAlphaWordMap_one_eq α w
      have hc_Icc : c ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
      have hcomp : c ∈ Set.Icc 0 1 \ middleAlphaCantorSet α :=
        (unitInterval_sdiff_middleAlphaCantorSet hα).symm ▸ Set.mem_iUnion.mpr ⟨w, hc_gap⟩
      exact hcomp.2 (hIcc hc_Icc)
    exact (lt_or_gt_of_ne hne).elim (hsubIcc x y hx hy) (hsubIcc y x hy hx)

end CantorStructure

/-! ### Section 3: Classification of Bounded Gaps and Cylinder Sections -/

section BoundedGapClassification

theorem middleAlphaWordGap_fst_eq (α : ℝ) (w : List Bool) :
    (middleAlphaWordGap α w).1 = middleAlphaWordMap α (w ++ [false]) 1 := by simp

theorem middleAlphaWordGap_snd_eq (α : ℝ) (w : List Bool) :
    (middleAlphaWordGap α w).2 = middleAlphaWordMap α (w ++ [true]) 0 := by simp

/-- Every word gap `middleAlphaWordGap α w` is a bounded gap of `middleAlphaCantorSet α` for
`α ∈ (0, 1)`. -/
theorem boundedGap_middleAlphaWordGap {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) :
    BoundedGap (middleAlphaCantorSet α) (middleAlphaWordGap α w).1 (middleAlphaWordGap α w).2 := by
  have hlen : 0 < (middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1 := by
    rw [middleAlphaWordGap_length]
    exact mul_pos hα.1 (pow_pos (middleAlphaRatio_pos hα) w.length)
  refine boundedGap_iff.mpr ⟨sub_pos.mp hlen,
    middleAlphaWordGap_fst_eq α w ▸
      middleAlphaWordMap_one_mem_middleAlphaCantorSet hα (w ++ [false]),
    middleAlphaWordGap_snd_eq α w ▸
      middleAlphaWordMap_zero_mem_middleAlphaCantorSet hα (w ++ [true]),
    Set.disjoint_left.mpr fun x hx hxC ↦ ?_⟩
  have hcomp : x ∈ Set.Icc 0 1 \ middleAlphaCantorSet α :=
    (unitInterval_sdiff_middleAlphaCantorSet hα).symm ▸ Set.mem_iUnion.mpr ⟨w, hx⟩
  exact hcomp.2 hxC

private lemma disjoint_middleAlphaWordGap_nil_cons {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (b : Bool)
    (u : List Bool) :
    Disjoint (Set.Ioo (middleAlphaWordGap α []).1 (middleAlphaWordGap α []).2)
      (Set.Ioo (middleAlphaWordGap α (b :: u)).1 (middleAlphaWordGap α (b :: u)).2) := by
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  simp only [middleAlphaWordGap_nil, Set.mem_Ioo] at hx1
  cases b <;> [linarith [(middleAlphaCylinder_cons_false_subset hα u
      (middleAlphaWordGap_Ioo_subset_cylinder hα _ hx2)).2, hx1.1];
    linarith [(middleAlphaCylinder_cons_true_subset hα u
      (middleAlphaWordGap_Ioo_subset_cylinder hα _ hx2)).1, hx1.2]]

private lemma disjoint_middleAlphaWordGap_false_true {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (u₁ u₂ : List Bool) :
    Disjoint (Set.Ioo (middleAlphaWordGap α (false :: u₁)).1
        (middleAlphaWordGap α (false :: u₁)).2)
      (Set.Ioo (middleAlphaWordGap α (true :: u₂)).1
        (middleAlphaWordGap α (true :: u₂)).2) :=
  Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    linarith [middleAlphaRatio_lt_one_sub hα,
      (middleAlphaCylinder_cons_false_subset hα u₁
        (middleAlphaWordGap_Ioo_subset_cylinder hα _ hx1)).2,
      (middleAlphaCylinder_cons_true_subset hα u₂
        (middleAlphaWordGap_Ioo_subset_cylinder hα _ hx2)).1]

private lemma disjoint_middleAlphaWordGap_of_ne {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∀ {w₁ w₂ : List Bool}, w₁ ≠ w₂ →
      Disjoint (Set.Ioo (middleAlphaWordGap α w₁).1 (middleAlphaWordGap α w₁).2)
        (Set.Ioo (middleAlphaWordGap α w₂).1 (middleAlphaWordGap α w₂).2)
  | [], [], hne => absurd rfl hne
  | [], b :: u, _ => disjoint_middleAlphaWordGap_nil_cons hα b u
  | b :: u, [], _ => (disjoint_middleAlphaWordGap_nil_cons hα b u).symm
  | false :: u₁, true :: u₂, _ => disjoint_middleAlphaWordGap_false_true hα u₁ u₂
  | true :: u₁, false :: u₂, _ => (disjoint_middleAlphaWordGap_false_true hα u₂ u₁).symm
  | false :: u₁, false :: u₂, hne => by
    rw [middleAlphaWordGap_cons_Ioo hα false u₁, middleAlphaWordGap_cons_Ioo hα false u₂]
    exact Set.disjoint_image_of_injective (strictMono_middleAlphaWordMap hα [false]).injective
      (disjoint_middleAlphaWordGap_of_ne hα fun h ↦ hne (congrArg (List.cons false) h))
  | true :: u₁, true :: u₂, hne => by
    rw [middleAlphaWordGap_cons_Ioo hα true u₁, middleAlphaWordGap_cons_Ioo hα true u₂]
    exact Set.disjoint_image_of_injective (strictMono_middleAlphaWordMap hα [true]).injective
      (disjoint_middleAlphaWordGap_of_ne hα fun h ↦ hne (congrArg (List.cons true) h))

/-- For `α ∈ (0, 1)`, the word-gap map `w ↦ middleAlphaWordGap α w` is injective. -/
theorem middleAlphaWordGap_injective {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    Function.Injective (middleAlphaWordGap α) := fun w₁ w₂ heq ↦ by
  by_contra hne
  have hlt := (boundedGap_middleAlphaWordGap hα w₁).lt
  set m := ((middleAlphaWordGap α w₁).1 + (middleAlphaWordGap α w₁).2) / 2 with hm_def
  have hm1 : m ∈ Set.Ioo (middleAlphaWordGap α w₁).1 (middleAlphaWordGap α w₁).2 :=
    ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.mp (disjoint_middleAlphaWordGap_of_ne hα hne) hm1 (heq ▸ hm1)

/-- Complete characterization of bounded gaps of `middleAlphaCantorSet α` (`α ∈ (0, 1)`): `(a, b)`
is a bounded gap if and only if `(a, b) = middleAlphaWordGap α w` for some binary word `w`. -/
theorem boundedGap_middleAlphaCantorSet_iff {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {a b : ℝ} :
    BoundedGap (middleAlphaCantorSet α) a b ↔
      ∃ w : List Bool, middleAlphaWordGap α w = (a, b) := by
  constructor
  · intro hgap
    set m := (a + b) / 2 with hm_def
    have hm_ab : m ∈ Set.Ioo a b := ⟨by linarith [hgap.lt], by linarith [hgap.lt]⟩
    have ha01 := middleAlphaCantorSet_subset_unitInterval hgap.left_mem
    have hb01 := middleAlphaCantorSet_subset_unitInterval hgap.right_mem
    have hm_sdiff : m ∈ Set.Icc 0 1 \ middleAlphaCantorSet α :=
      ⟨⟨by linarith [ha01.1, hm_ab.1], by linarith [hb01.2, hm_ab.2]⟩, hgap.notMem_of_mem hm_ab⟩
    rw [unitInterval_sdiff_middleAlphaCantorSet hα, Set.mem_iUnion] at hm_sdiff
    rcases hm_sdiff with ⟨w, hmw⟩
    obtain ⟨ha_eq, hb_eq⟩ := (boundedGap_middleAlphaWordGap hα w).eq_of_mem_inter hgap hmw hm_ab
    exact ⟨w, Prod.ext ha_eq hb_eq⟩
  · rintro ⟨w, hweq⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hweq; exact boundedGap_middleAlphaWordGap hα w

/-- Every bounded gap `(a, b)` of `middleAlphaCantorSet α` (`α ∈ (0, 1)`) arises from a unique
binary word `w : List Bool`. -/
theorem existsUnique_word_of_boundedGap_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {a b : ℝ} (hgap : BoundedGap (middleAlphaCantorSet α) a b) :
    ∃! w : List Bool, middleAlphaWordGap α w = (a, b) := by
  obtain ⟨w, hw⟩ := (boundedGap_middleAlphaCantorSet_iff hα).mp hgap
  exact ⟨w, hw, fun _ hw' ↦ middleAlphaWordGap_injective hα (hw'.trans hw.symm)⟩

private lemma middleAlphaCantorSet_inter_cylinder_singleton {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (b : Bool) :
    middleAlphaCantorSet α ∩ middleAlphaCylinder α [b] =
      middleAlphaWordMap α [b] '' middleAlphaCantorSet α := by
  have hβsub := middleAlphaRatio_lt_one_sub hα
  refine Subset.antisymm (fun x ⟨hxC, hxI⟩ ↦ ?_) (fun x ⟨y, hyC, hxy⟩ ↦ ?_)
  · rw [middleAlphaCantorSet_eq_union hα] at hxC
    cases b
    · rcases hxC with hxL | ⟨y, hyC, rfl⟩
      · simpa using hxL
      · have hge : 1 - middleAlphaRatio α ≤ middleAlphaRight α y := by
          simpa using (strictMono_middleAlphaRight hα).monotone
            (middleAlphaCantorSet_subset_unitInterval hyC).1
        simp only [mem_middleAlphaCylinder_iff, middleAlphaWordMap_cons_false,
          middleAlphaWordMap_nil, Function.comp_apply, id_eq, middleAlphaLeft_one] at hxI
        linarith [hxI.2]
    · rcases hxC with ⟨y, hyC, rfl⟩ | hxR
      · have hle : middleAlphaLeft α y ≤ middleAlphaRatio α := by
          simpa using (strictMono_middleAlphaLeft hα).monotone
            (middleAlphaCantorSet_subset_unitInterval hyC).2
        simp only [mem_middleAlphaCylinder_iff, middleAlphaWordMap_cons_true,
          middleAlphaWordMap_nil, Function.comp_apply, id_eq, middleAlphaRight_zero] at hxI
        linarith [hxI.1]
      · simpa using hxR
  · have hy01 := middleAlphaCantorSet_subset_unitInterval hyC
    exact ⟨hxy ▸ middleAlphaWordMap_mem_middleAlphaCantorSet hα [b] hyC,
      hxy ▸ (strictMono_middleAlphaWordMap hα [b]).monotone hy01.1,
      hxy ▸ (strictMono_middleAlphaWordMap hα [b]).monotone hy01.2⟩

/-- Cylinder section identity $C_\alpha \cap I_w = S_w(C_\alpha)$ for `α ∈ (0, 1)` and any binary
word `w`. -/
theorem middleAlphaCantorSet_inter_cylinder {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) :
    middleAlphaCantorSet α ∩ middleAlphaCylinder α w =
      middleAlphaWordMap α w '' middleAlphaCantorSet α := by
  induction w with
  | nil =>
    rw [middleAlphaCylinder_nil, middleAlphaWordMap_nil, Set.image_id,
      Set.inter_eq_left.mpr middleAlphaCantorSet_subset_unitInterval]
  | cons b u ih =>
    calc middleAlphaCantorSet α ∩ middleAlphaCylinder α (b :: u)
        = (middleAlphaCantorSet α ∩ middleAlphaCylinder α [b]) ∩
            middleAlphaCylinder α (b :: u) := by
          rw [Set.inter_assoc, Set.inter_eq_right.mpr (middleAlphaCylinder_cons_subset hα b u)]
      _ = (middleAlphaWordMap α [b] '' middleAlphaCantorSet α) ∩
            (middleAlphaWordMap α [b] '' middleAlphaCylinder α u) := by
          rw [middleAlphaCantorSet_inter_cylinder_singleton hα b,
            show b :: u = [b] ++ u from rfl, middleAlphaCylinder_append hα [b] u]
      _ = middleAlphaWordMap α [b] '' (middleAlphaCantorSet α ∩ middleAlphaCylinder α u) :=
          (Set.image_inter (strictMono_middleAlphaWordMap hα [b]).injective).symm
      _ = middleAlphaWordMap α (b :: u) '' middleAlphaCantorSet α := by
          rw [ih, ← Set.image_comp, ← middleAlphaWordMap_append]; rfl

/-- Every bounded gap `(c, d)` of `middleAlphaCantorSet α` (`α ∈ (0, 1)`) contained in
`middleAlphaCylinder α w` has the form `middleAlphaWordGap α (w ++ v)` for some suffix `v`. -/
theorem exists_append_of_boundedGap_subset_middleAlphaCylinder {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) {c d : ℝ} (hgap : BoundedGap (middleAlphaCantorSet α) c d)
    (hc : middleAlphaWordMap α w 0 ≤ c) (hd : d ≤ middleAlphaWordMap α w 1) :
    ∃ v : List Bool, middleAlphaWordGap α (w ++ v) = (c, d) := by
  set m := (c + d) / 2 with hm_def
  have hm_cd : m ∈ Set.Ioo c d := ⟨by linarith [hgap.lt], by linarith [hgap.lt]⟩
  have hm_cyl : m ∈ Set.Ioo (middleAlphaWordMap α w 0) (middleAlphaWordMap α w 1) :=
    ⟨hc.trans_lt hm_cd.1, hm_cd.2.trans_le hd⟩
  rw [← middleAlphaWordMap_image_Ioo hα w 0 1] at hm_cyl; rcases hm_cyl with ⟨y, hy01, hmy⟩
  have hy_sdiff : y ∈ Set.Icc 0 1 \ middleAlphaCantorSet α :=
    ⟨⟨hy01.1.le, hy01.2.le⟩, fun hyC ↦
      hgap.notMem_of_mem hm_cd (hmy ▸ middleAlphaWordMap_mem_middleAlphaCantorSet hα w hyC)⟩
  rw [unitInterval_sdiff_middleAlphaCantorSet hα, Set.mem_iUnion] at hy_sdiff
  rcases hy_sdiff with ⟨v, hyv⟩
  have hm_wv : m ∈ Set.Ioo (middleAlphaWordGap α (w ++ v)).1 (middleAlphaWordGap α (w ++ v)).2 := by
    simp only [middleAlphaWordGap_fst, middleAlphaWordGap_snd, middleAlphaWordMap_append,
      Function.comp_apply, ← hmy]
    exact ⟨strictMono_middleAlphaWordMap hα w hyv.1, strictMono_middleAlphaWordMap hα w hyv.2⟩
  obtain ⟨hc_eq, hd_eq⟩ :=
    (boundedGap_middleAlphaWordGap hα (w ++ v)).eq_of_mem_inter hgap hm_wv hm_cd
  exact ⟨v, Prod.ext hc_eq hd_eq⟩

/-- Every bounded gap `(c, d)` of `middleAlphaCantorSet α` (`α ∈ (0, 1)`) contained in
`middleAlphaCylinder α w` has length `d - c ≤ α * (middleAlphaRatio α) ^ w.length`. -/
theorem gap_length_le_of_boundedGap_subset_middleAlphaCylinder {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) {c d : ℝ} (hgap : BoundedGap (middleAlphaCantorSet α) c d)
    (hc : middleAlphaWordMap α w 0 ≤ c) (hd : d ≤ middleAlphaWordMap α w 1) :
    d - c ≤ α * (middleAlphaRatio α) ^ w.length := by
  obtain ⟨v, hv⟩ := exists_append_of_boundedGap_subset_middleAlphaCylinder hα w hgap hc hd
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hv
  rw [middleAlphaWordGap_length, List.length_append]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (middleAlphaRatio_pos hα).le (middleAlphaRatio_lt_one hα).le
      (Nat.le_add_right w.length v.length)) hα.1.le

/-- Any bounded gap `(c, d)` of `middleAlphaCantorSet α` (`α ∈ (0, 1)`) contained in the left
flanking cylinder `[S_w(0), S_w(β)]` satisfies `d - c ≤ α * (middleAlphaRatio α) ^ (w.length + 1)`.
-/
theorem gap_length_le_of_boundedGap_middleAlpha_left_flank {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) {c d : ℝ} (hgap : BoundedGap (middleAlphaCantorSet α) c d)
    (hc : middleAlphaWordMap α w 0 ≤ c) (hd : d ≤ middleAlphaWordMap α w (middleAlphaRatio α)) :
    d - c ≤ α * (middleAlphaRatio α) ^ (w.length + 1) := by
  simpa using gap_length_le_of_boundedGap_subset_middleAlphaCylinder hα (w ++ [false]) hgap
    (by simpa using hc) (by simpa using hd)

/-- Any bounded gap `(c, d)` of `middleAlphaCantorSet α` (`α ∈ (0, 1)`) contained in the right
flanking cylinder `[S_w(1 - β), S_w(1)]` satisfies
`d - c ≤ α * (middleAlphaRatio α) ^ (w.length + 1)`. -/
theorem gap_length_le_of_boundedGap_middleAlpha_right_flank {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) {c d : ℝ} (hgap : BoundedGap (middleAlphaCantorSet α) c d)
    (hc : middleAlphaWordMap α w (1 - middleAlphaRatio α) ≤ c)
    (hd : d ≤ middleAlphaWordMap α w 1) :
    d - c ≤ α * (middleAlphaRatio α) ^ (w.length + 1) := by
  simpa using gap_length_le_of_boundedGap_subset_middleAlphaCylinder hα (w ++ [true]) hgap
    (by simpa using hc) (by simpa using hd)

/-- Strict bound `d - c < α * (middleAlphaRatio α) ^ w.length` for bounded gaps in the left
flanking cylinder `[S_w(0), S_w(β)]`. -/
theorem gap_length_lt_of_boundedGap_middleAlpha_left_flank {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) {c d : ℝ} (hgap : BoundedGap (middleAlphaCantorSet α) c d)
    (hc : middleAlphaWordMap α w 0 ≤ c) (hd : d ≤ middleAlphaWordMap α w (middleAlphaRatio α)) :
    d - c < α * (middleAlphaRatio α) ^ w.length :=
  (gap_length_le_of_boundedGap_middleAlpha_left_flank hα w hgap hc hd).trans_lt
    (mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ (middleAlphaRatio_pos hα) (middleAlphaRatio_lt_one hα)
        (Nat.lt_succ_self w.length)) hα.1)

/-- Strict bound `d - c < α * (middleAlphaRatio α) ^ w.length` for bounded gaps in the right
flanking cylinder `[S_w(1 - β), S_w(1)]`. -/
theorem gap_length_lt_of_boundedGap_middleAlpha_right_flank {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) {c d : ℝ} (hgap : BoundedGap (middleAlphaCantorSet α) c d)
    (hc : middleAlphaWordMap α w (1 - middleAlphaRatio α) ≤ c)
    (hd : d ≤ middleAlphaWordMap α w 1) :
    d - c < α * (middleAlphaRatio α) ^ w.length :=
  (gap_length_le_of_boundedGap_middleAlpha_right_flank hα w hgap hc hd).trans_lt
    (mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ (middleAlphaRatio_pos hα) (middleAlphaRatio_lt_one hα)
        (Nat.lt_succ_self w.length)) hα.1)

end BoundedGapClassification

/-! ### Section 4: Exact Bridge Endpoints, Local Thickness, Global Thickness, and Benchmarks -/

section ThicknessFormulas

private lemma middleAlphaWordMap_replicate_true_one (α : ℝ) (k : ℕ) :
    middleAlphaWordMap α (List.replicate k true) 1 = 1 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

private lemma word_eq_replicate_true_or_append_false_replicate_true (w : List Bool) :
    (∃ k : ℕ, w = List.replicate k true) ∨
      ∃ (v : List Bool) (k : ℕ), w = v ++ [false] ++ List.replicate k true := by
  induction w with
  | nil => exact Or.inl ⟨0, rfl⟩
  | cons b u ih =>
    rcases ih with ⟨k, rfl⟩ | ⟨v, k, rfl⟩
    · cases b <;> [exact Or.inr ⟨[], k, rfl⟩; exact Or.inl ⟨k + 1, rfl⟩]
    · exact Or.inr ⟨b :: v, k, rfl⟩

/-- Exact right bridge endpoint $e_{\ge}^+(C_\alpha, b_w, b_w - a_w) = S_w(1)$ at the right
endpoint $b_w$ of `middleAlphaWordGap α w` (`α ∈ (0, 1)`). -/
theorem rightBridgeEndpoint_middleAlphaWordGap {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) :
    rightBridgeEndpoint (middleAlphaCantorSet α) (middleAlphaWordGap α w).2
        ((middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1) =
      middleAlphaWordMap α w 1 := by
  have hK := isCantorSet_middleAlphaCantorSet hα
  have hβ0 := middleAlphaRatio_pos hα
  have hβ1 := middleAlphaRatio_lt_one hα
  rw [rightBridgeEndpoint_def]
  refine le_antisymm
    (csInf_le (rightStoppingSet_bddBelow hK.isCompact hK.nonempty _ _) ?_)
    (le_csInf (rightStoppingSet_nonempty _ _ _) fun x hx ↦ ?_)
  · rw [mem_rightStoppingSet_iff]
    rcases word_eq_replicate_true_or_append_false_replicate_true w with ⟨k, rfl⟩ | ⟨v, k, hweq⟩
    · exact Or.inl (by rw [middleAlphaWordMap_replicate_true_one, csSup_middleAlphaCantorSet])
    · refine Or.inr ?_
      have hSw1 : middleAlphaWordMap α w 1 = (middleAlphaWordGap α v).1 := by
        rw [hweq, middleAlphaWordMap_append, Function.comp_apply,
          middleAlphaWordMap_replicate_true_one, middleAlphaWordGap_fst_eq]
      have hb_lt : (middleAlphaWordGap α w).2 < middleAlphaWordMap α w 1 :=
        strictMono_middleAlphaWordMap hα w (by linarith)
      have hv_len : v.length ≤ w.length := by simp [hweq]
      have hlen_le : (middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1 ≤
          (middleAlphaWordGap α v).2 - (middleAlphaWordGap α v).1 := by
        rw [middleAlphaWordGap_length α w, middleAlphaWordGap_length α v]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hβ0.le hβ1.le hv_len) hα.1.le
      rw [hSw1] at hb_lt ⊢
      exact ⟨hb_lt, (middleAlphaWordGap α v).2, boundedGap_middleAlphaWordGap hα v, hlen_le⟩
  · rcases mem_rightStoppingSet_iff.mp hx with rfl | ⟨hbx, d, hgap, hlen⟩
    · rw [csSup_middleAlphaCantorSet]
      exact (middleAlphaCylinder_subset_unitInterval hα w
        ⟨(strictMono_middleAlphaWordMap hα w zero_lt_one).le, le_rfl⟩).2
    · by_contra hlt; push Not at hlt
      have hd_le : d ≤ middleAlphaWordMap α w 1 := by
        by_contra hd_gt
        exact hgap.notMem_of_mem ⟨hlt, not_le.mp hd_gt⟩
          (middleAlphaWordMap_one_mem_middleAlphaCantorSet hα w)
      have hlt_len : d - x < (middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1 := by
        rw [middleAlphaWordGap_length α w]
        exact gap_length_lt_of_boundedGap_middleAlpha_right_flank hα w hgap hbx.le hd_le
      linarith

/-- Exact left bridge endpoint $e_{\ge}^-(C_\alpha, a_w, b_w - a_w) = S_w(0)$ at the left endpoint
$a_w$ of `middleAlphaWordGap α w` (`α ∈ (0, 1)`). -/
theorem leftBridgeEndpoint_middleAlphaWordGap {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (w : List Bool) :
    leftBridgeEndpoint (middleAlphaCantorSet α) (middleAlphaWordGap α w).1
        ((middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1) =
      middleAlphaWordMap α w 0 := by
  have hK := isCantorSet_middleAlphaCantorSet hα
  have hKneg := isCantorSet_neg_image_iff.mpr hK
  have hsym : (fun y : ℝ ↦ y + 1) '' (Neg.neg '' middleAlphaCantorSet α) =
      middleAlphaCantorSet α := by
    have hcomp : ((fun y : ℝ ↦ y + 1) ∘ Neg.neg) = (fun x : ℝ ↦ 1 - x) := by
      funext x; simp only [Function.comp_apply]; ring
    rw [← Set.image_comp, hcomp, middleAlphaCantorSet_symm]
  have h1a := one_sub_middleAlphaWordGap_fst α w
  have hlen : (middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1 =
      (middleAlphaWordGap α (w.map Bool.not)).2 -
        (middleAlphaWordGap α (w.map Bool.not)).1 := by
    rw [middleAlphaWordGap_length, middleAlphaWordGap_length, List.length_map]
  have hr := rightBridgeEndpoint_middleAlphaWordGap hα (w.map Bool.not)
  rw [← hsym, ← hlen, ← h1a] at hr
  have haff := rightBridgeEndpoint_affine_image_of_pos hKneg.isCompact hKneg.nonempty
    zero_lt_one 1 (-(middleAlphaWordGap α w).1)
    ((middleAlphaWordGap α w).2 - (middleAlphaWordGap α w).1)
  simp only [one_mul, show -(middleAlphaWordGap α w).1 + 1 = 1 - (middleAlphaWordGap α w).1 by
    ring] at haff
  rw [haff, rightBridgeEndpoint_neg_image hK.isCompact hK.nonempty, neg_neg] at hr
  have hSw'1 : middleAlphaWordMap α (w.map Bool.not) 1 = 1 - middleAlphaWordMap α w 0 := by
    simpa using (one_sub_middleAlphaWordMap α w 0).symm
  linarith

private lemma localThickness_middleAlphaWordGap_snd {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) :
    localThickness (middleAlphaCantorSet α) (middleAlphaWordGap α w).2 = (1 - α) / (2 * α) := by
  have hgap := boundedGap_middleAlphaWordGap hα w
  have hpow : (middleAlphaRatio α) ^ w.length ≠ 0 :=
    pow_ne_zero w.length (middleAlphaRatio_ne_zero hα)
  rw [localThickness_of_boundedGap_right hgap, rightBridgeEndpoint_middleAlphaWordGap hα w,
    middleAlphaWordGap_length, middleAlphaWordGap_snd, middleAlphaWordMap_sub, sub_sub_cancel]
  field_simp [hα.1.ne', hpow]; rw [middleAlphaRatio_def]; ring

private lemma localThickness_middleAlphaWordGap_fst {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (w : List Bool) :
    localThickness (middleAlphaCantorSet α) (middleAlphaWordGap α w).1 = (1 - α) / (2 * α) := by
  have hK := isCantorSet_middleAlphaCantorSet hα
  have haff := localThickness_affine_image hK (neg_ne_zero.mpr one_ne_zero) 1
    (middleAlphaWordGap α w).1
  have himg : (fun x : ℝ ↦ (-1) * x + 1) '' middleAlphaCantorSet α = middleAlphaCantorSet α := by
    have hfun : (fun x : ℝ ↦ (-1) * x + 1) = (fun x : ℝ ↦ 1 - x) := by funext x; ring
    rw [hfun, middleAlphaCantorSet_symm]
  have hpt : (-1 : ℝ) * (middleAlphaWordGap α w).1 + 1 =
      (middleAlphaWordGap α (w.map Bool.not)).2 := by linarith [one_sub_middleAlphaWordGap_fst α w]
  rw [himg, hpt, localThickness_middleAlphaWordGap_snd hα] at haff
  exact haff.symm

/-- Every bounded-gap endpoint `u` of `middleAlphaCantorSet α` (`α ∈ (0, 1)`) has exact local
thickness `(1 - α) / (2 * α)`. -/
theorem localThickness_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {u : ℝ}
    (hu : IsBoundedGapEndpoint (middleAlphaCantorSet α) u) :
    localThickness (middleAlphaCantorSet α) u = (1 - α) / (2 * α) := by
  rcases isBoundedGapEndpoint_iff.mp hu with hL | hR
  · obtain ⟨b, hgap⟩ := isLeftGapEndpoint_iff.mp hL
    obtain ⟨w, hw⟩ := (boundedGap_middleAlphaCantorSet_iff hα).mp hgap
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hw
    exact localThickness_middleAlphaWordGap_fst hα w
  · obtain ⟨a, hgap⟩ := isRightGapEndpoint_iff.mp hR
    obtain ⟨w, hw⟩ := (boundedGap_middleAlphaCantorSet_iff hα).mp hgap
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hw
    exact localThickness_middleAlphaWordGap_snd hα w

/-- Exact Newhouse thickness $\tau(C_\alpha) = (1 - \alpha)/(2\alpha)$ of the symmetric middle-`α`
Cantor set for `α ∈ (0, 1)`. -/
theorem thickness_middleAlphaCantorSet {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    thickness (middleAlphaCantorSet α) = (1 - α) / (2 * α) := by
  have hK := isCantorSet_middleAlphaCantorSet hα
  have hu₀ : IsBoundedGapEndpoint (middleAlphaCantorSet α) (middleAlphaWordGap α []).2 :=
    isBoundedGapEndpoint_iff.mpr (Or.inr (isRightGapEndpoint_iff.mpr
      ⟨(middleAlphaWordGap α []).1, boundedGap_middleAlphaWordGap hα []⟩))
  refine le_antisymm ?_ ((le_thickness_iff hK).mpr fun u hu ↦
    (localThickness_middleAlphaCantorSet hα hu).ge)
  calc thickness (middleAlphaCantorSet α)
      ≤ localThickness (middleAlphaCantorSet α) (middleAlphaWordGap α []).2 :=
        thickness_le_localThickness hK hu₀
    _ = (1 - α) / (2 * α) := localThickness_middleAlphaCantorSet hα hu₀

/-- Every bounded-gap endpoint `u` of the classical middle-thirds `cantorSet` has local thickness
`1`. -/
theorem localThickness_cantorSet {u : ℝ} (hu : IsBoundedGapEndpoint cantorSet u) :
    localThickness cantorSet u = 1 := by
  rw [← middleAlphaCantorSet_one_third_eq_cantorSet] at hu ⊢
  rw [localThickness_middleAlphaCantorSet (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioo 0 1) hu]; norm_num

/-- The classical middle-thirds Cantor set has Newhouse thickness `1`. -/
@[simp, grind =] theorem thickness_cantorSet : thickness cantorSet = 1 := by
  rw [← middleAlphaCantorSet_one_third_eq_cantorSet,
    thickness_middleAlphaCantorSet (by norm_num : (1 / 3 : ℝ) ∈ Set.Ioo 0 1)]; norm_num

/-- The symmetric middle-fifths Cantor set $C_{1/5}$ has Newhouse thickness `2`. -/
theorem thickness_middleAlphaCantorSet_one_fifth :
    thickness (middleAlphaCantorSet (1 / 5)) = 2 := by
  rw [thickness_middleAlphaCantorSet (by norm_num : (1 / 5 : ℝ) ∈ Set.Ioo 0 1)]; norm_num

/-- The symmetric middle-halves Cantor set $C_{1/2}$ has Newhouse thickness `1 / 2`. -/
theorem thickness_middleAlphaCantorSet_one_half :
    thickness (middleAlphaCantorSet (1 / 2)) = 1 / 2 := by
  rw [thickness_middleAlphaCantorSet (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)]; norm_num

/-- Every positive real $t > 0$ is realized as the Newhouse thickness of
`middleAlphaCantorSet (1 / (2 * t + 1))` with `1 / (2 * t + 1) ∈ (0, 1)`. -/
theorem exists_middleAlphaCantorSet_thickness_eq {t : ℝ} (ht : 0 < t) :
    (1 / (2 * t + 1) : ℝ) ∈ Set.Ioo 0 1 ∧
      thickness (middleAlphaCantorSet (1 / (2 * t + 1))) = t := by
  have hden : 0 < 2 * t + 1 := by positivity
  have hα : (1 / (2 * t + 1) : ℝ) ∈ Set.Ioo 0 1 :=
    ⟨div_pos zero_lt_one hden, (div_lt_one hden).mpr (by linarith)⟩
  refine ⟨hα, ?_⟩
  rw [thickness_middleAlphaCantorSet hα]; field_simp [hden.ne']; ring

end ThicknessFormulas

end PaperLib.Dynamics
