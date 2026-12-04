module

public import PaperLib.Analysis.AnalyticOMinimality.RealExpansion
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.ModelTheory.ElementarySubstructures

import PaperLib.Analysis.AnalyticOMinimality.AnalyticCubeSkolem
import PaperLib.Analysis.AnalyticOMinimality.PolynomialRootTerms
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Basic.Sign.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Quantifier Elimination and Term Skolemization for $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$

Proves quantifier elimination for the complete theory
`realExpansionTheory (anPowerFamily ⊥)` of $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$, uniform
finite term-function Skolemization for quantifier-free definable sets and arbitrary first-order
formulas, and elementarity of every substructure of a model of
`realExpansionTheory (anPowerFamily ⊥)`.

The key geometric step reduces existential projection of any `IsQFDefinableIn (anPowerFamily ⊥)`
set on $\mathbb{R}^{n+k}$ to `Real.exists_termFun_cube_skolem` by flattening nested term
evaluations into compact coordinates via the canonical `Bool × [-1, 1]` encoding
(`v ↦ if b then v⁻¹ else v`).

## Main declarations

- `Real.exists_termFun_skolem_anPower_bot`: finite `anPowerFamily ⊥`-term Skolemization for
  every quantifier-free definable subset of $\mathbb{R}^{n+k}$.
- `Real.isQFDefinableIn_proj_anPower_bot`: closure of `IsQFDefinableIn (anPowerFamily ⊥)` under
  existential coordinate projection.
- `Real.isQFDefinableIn_realize_anPower_bot`: every bounded formula in
  `realExpansion (anPowerFamily ⊥)` realizes a quantifier-free definable subset of $\mathbb{R}$.
- `Real.hasQuantifierElimination_realExpansionTheory_anPower_bot`: quantifier elimination for
  `realExpansionTheory (anPowerFamily ⊥)`.
- `Real.exists_term_skolem_anPower_bot`: finite term Skolemization across all models of
  `realExpansionTheory (anPowerFamily ⊥)`.
- `Real.isElementary_substructure_anPower_bot`: every substructure of a model of
  `realExpansionTheory (anPowerFamily ⊥)` is elementary.
-/

@[expose] public section

namespace Real

open Set FirstOrder FirstOrder.Language

/-! ### 1. Canonical Compact Coordinates `Bool × [-1, 1]` -/

section CompactCoords

/-- Validity predicate for the canonical `Bool × [-1, 1]` compactification of `ℝ`:
`b = false` represents `v ∈ [-1, 1]` directly; `b = true` represents `v⁻¹` for
`v ∈ (-1, 1) \ {0}` (so `|v⁻¹| > 1`). -/
private def ValidCoord (b : Bool) (v : ℝ) : Prop :=
  v ∈ Icc (-1 : ℝ) 1 ∧ (b = true → -1 < v ∧ v < 1 ∧ v ≠ 0)

/-- Numerator in the rational representation `decodeCoord b v = coordNum b v / coordDen b v`. -/
private def coordNum (b : Bool) (v : ℝ) : ℝ := if b then 1 else v

/-- Denominator in the rational representation `decodeCoord b v = coordNum b v / coordDen b v`. -/
private def coordDen (b : Bool) (v : ℝ) : ℝ := if b then v else 1

/-- Decoding map `Bool × ℝ → ℝ` sending `(false, v) ↦ v` and `(true, v) ↦ v⁻¹`. -/
private noncomputable def decodeCoord (b : Bool) (v : ℝ) : ℝ := if b then v⁻¹ else v

/-- Coordinatewise decoding `decodeVec b v i = decodeCoord (b i) (v i)`. -/
private noncomputable def decodeVec {m : ℕ} (b : Fin m → Bool)
    (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ decodeCoord (b i) (v i)

/-- Canonical chart bit for `x : ℝ`: `true` iff `|x| > 1`. -/
private noncomputable def encodeBit (x : ℝ) : Bool := by
  classical exact decide (1 < |x|)

/-- Canonical compact coordinate for `x : ℝ`: `x⁻¹` if `|x| > 1`, else `x`. -/
private noncomputable def encodeVal (x : ℝ) : ℝ := by
  classical exact if 1 < |x| then x⁻¹ else x

private lemma coordDen_ne_zero {b : Bool} {v : ℝ} (hv : ValidCoord b v) :
    coordDen b v ≠ 0 := by
  cases b
  · simp [coordDen]
  · exact (hv.2 rfl).2.2

private lemma decodeCoord_eq_div (b : Bool) (v : ℝ) :
    decodeCoord b v = coordNum b v / coordDen b v := by
  cases b <;> simp [decodeCoord, coordNum, coordDen]

private lemma encode_valid (x : ℝ) : ValidCoord (encodeBit x) (encodeVal x) := by
  classical
  by_cases hx : 1 < |x|
  · have hx0 : x ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hx; linarith
    have habs : |x⁻¹| < 1 := by
      rw [abs_inv]
      exact (inv_lt_one_iff₀.2 (Or.inr hx))
    have hlt : -1 < x⁻¹ ∧ x⁻¹ < 1 := abs_lt.1 habs
    have hinv0 : x⁻¹ ≠ 0 := inv_ne_zero hx0
    refine ⟨?_, ?_⟩
    · simp only [encodeVal, hx, ↓reduceIte]; exact ⟨hlt.1.le, hlt.2.le⟩
    · intro _; simp only [encodeVal, hx, ↓reduceIte]; exact ⟨hlt.1, hlt.2, hinv0⟩
  · have hle : |x| ≤ 1 := not_lt.1 hx
    refine ⟨?_, ?_⟩
    · simp only [encodeVal, hx, ↓reduceIte]; exact abs_le.1 hle
    · intro htrue
      simp only [encodeBit, decide_eq_true_eq] at htrue
      exact (hx htrue).elim

private lemma encodeVal_mem_Icc (x : ℝ) : encodeVal x ∈ Icc (-1 : ℝ) 1 :=
  (encode_valid x).1

private lemma decode_encode (x : ℝ) : decodeCoord (encodeBit x) (encodeVal x) = x := by
  classical
  by_cases hx : 1 < |x|
  · simp [decodeCoord, encodeBit, encodeVal, hx]
  · simp [decodeCoord, encodeBit, encodeVal, hx]

private lemma decodeCoord_mem_Icc_iff {b : Bool} {v : ℝ} (hv : ValidCoord b v) :
    decodeCoord b v ∈ Icc (-1 : ℝ) 1 ↔ b = false := by
  cases b
  · simp [decodeCoord, hv.1]
  · simp only [decodeCoord, ↓reduceIte, Bool.true_eq_false, iff_false]
    intro hmem
    have hlt : -1 < v ∧ v < 1 ∧ v ≠ 0 := hv.2 rfl
    have hvabs_pos : 0 < |v| := abs_pos.2 hlt.2.2
    have hvabs_lt : |v| < 1 := abs_lt.2 ⟨hlt.1, hlt.2.1⟩
    have h1 : 1 < |v⁻¹| := by
      rw [abs_inv]
      exact one_lt_inv_iff₀.2 ⟨hvabs_pos, hvabs_lt⟩
    have h2 : |v⁻¹| ≤ 1 := abs_le.2 hmem
    linarith

private lemma decodeCoord_pos_iff (b : Bool) (v : ℝ) : 0 < decodeCoord b v ↔ 0 < v := by
  cases b
  · simp [decodeCoord]
  · simp [decodeCoord]

private lemma decodeCoord_nonpos_iff (b : Bool) (v : ℝ) : decodeCoord b v ≤ 0 ↔ v ≤ 0 := by
  cases b
  · simp [decodeCoord]
  · simp [decodeCoord, inv_nonpos]

private lemma sign_decodeCoord (b : Bool) (v : ℝ) :
    SignType.sign (decodeCoord b v) = SignType.sign v := by
  cases b
  · rfl
  · simp only [decodeCoord, ↓reduceIte]
    rcases lt_trichotomy v 0 with hneg | rfl | hpos
    · rw [_root_.sign_neg (inv_lt_zero.2 hneg), _root_.sign_neg hneg]
    · simp
    · rw [_root_.sign_pos (inv_pos.2 hpos), _root_.sign_pos hpos]

private lemma isTermFun_decodeCoord {n : ℕ} (b : Bool) {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun (anPowerFamily ⊥) f) :
    IsTermFun (anPowerFamily ⊥) (fun x ↦ decodeCoord b (f x)) := by
  cases b
  · simpa [decodeCoord] using hf
  · simpa [decodeCoord] using isTermFun_inv hf

private lemma decodeVec_append {n k : ℕ} (b₁ : Fin n → Bool) (b₂ : Fin k → Bool)
    (v₁ : Fin n → ℝ) (v₂ : Fin k → ℝ) :
    decodeVec (Fin.append b₁ b₂) (Fin.append v₁ v₂) =
      Fin.append (decodeVec b₁ v₁) (decodeVec b₂ v₂) := by
  ext m
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
  · simp [decodeVec, Fin.append_left]
  · simp [decodeVec, Fin.append_right]

end CompactCoords

/-! ### 2. Analytic Sign-Definable Predicates on Cubes -/

section AnalyticSignDef

/-- A predicate on `ℝ^n × ℝ^q` is *analytic sign-definable on the unit cube* if on
`[-1, 1]^n × [-1, 1]^q` it depends only on the signs of finitely many functions real-analytic on
a neighborhood of `[-1, 1]^n × [-1, 1]^q`. -/
private def IsAnalyticSignDef {n q : ℕ}
    (P : (Fin n → ℝ) → (Fin q → ℝ) → Prop) : Prop :=
  ∃ (s : ℕ) (H : Fin s → (Fin n → ℝ) × (Fin q → ℝ) → ℝ)
    (Φ : (Fin s → SignType) → Prop),
    (∀ i, AnalyticOnNhd ℝ (H i) (unitCube n ×ˢ unitCube q)) ∧
    ∀ u ∈ unitCube n, ∀ w ∈ unitCube q,
      P u w ↔ Φ (fun i ↦ SignType.sign (H i (u, w)))

private lemma analyticOnNhd_fst_coord {n q : ℕ} (i : Fin n) :
    AnalyticOnNhd ℝ (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ p.1 i)
      (unitCube n ×ˢ unitCube q) := by
  let L : ((Fin n → ℝ) × (Fin q → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin q → ℝ))
  exact fun p _ ↦ L.analyticAt p

private lemma analyticOnNhd_snd_coord {n q : ℕ} (l : Fin q) :
    AnalyticOnNhd ℝ (fun p : (Fin n → ℝ) × (Fin q → ℝ) ↦ p.2 l)
      (unitCube n ×ˢ unitCube q) := by
  let L : ((Fin n → ℝ) × (Fin q → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin q → ℝ))
  exact fun p _ ↦ L.analyticAt p

private lemma analyticOnNhd_coordNum {n q : ℕ} (b : Bool)
    {h : (Fin n → ℝ) × (Fin q → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (unitCube n ×ˢ unitCube q)) :
    AnalyticOnNhd ℝ (fun p ↦ coordNum b (h p)) (unitCube n ×ˢ unitCube q) := by
  cases b
  · simpa [coordNum] using hh
  · simpa [coordNum] using (analyticOnNhd_const (v := (1 : ℝ)))

private lemma analyticOnNhd_coordDen {n q : ℕ} (b : Bool)
    {h : (Fin n → ℝ) × (Fin q → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (unitCube n ×ˢ unitCube q)) :
    AnalyticOnNhd ℝ (fun p ↦ coordDen b (h p)) (unitCube n ×ˢ unitCube q) := by
  cases b
  · simpa [coordDen] using (analyticOnNhd_const (v := (1 : ℝ)))
  · simpa [coordDen] using hh

private lemma isAnalyticSignDef_true {n q : ℕ} :
    IsAnalyticSignDef (fun (_ : Fin n → ℝ) (_ : Fin q → ℝ) ↦ True) :=
  ⟨0, Fin.elim0, fun _ ↦ True, fun i ↦ Fin.elim0 i, fun _ _ _ _ ↦ Iff.rfl⟩

private lemma isAnalyticSignDef_of_sign {n q : ℕ}
    {h : (Fin n → ℝ) × (Fin q → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (unitCube n ×ˢ unitCube q)) (ψ : SignType → Prop) :
    IsAnalyticSignDef (fun u w ↦ ψ (SignType.sign (h (u, w)))) :=
  ⟨1, fun _ ↦ h, fun σ ↦ ψ (σ 0), fun _ ↦ hh, fun _ _ _ _ ↦ Iff.rfl⟩

private lemma isAnalyticSignDef_iff_on {n q : ℕ}
    {P Q : (Fin n → ℝ) → (Fin q → ℝ) → Prop}
    (hP : IsAnalyticSignDef P)
    (hPQ : ∀ u ∈ unitCube n, ∀ w ∈ unitCube q, P u w ↔ Q u w) :
    IsAnalyticSignDef Q := by
  rcases hP with ⟨s, H, Φ, hH, hspec⟩
  exact ⟨s, H, Φ, hH, fun u hu w hw ↦ (hPQ u hu w hw).symm.trans (hspec u hu w hw)⟩

private lemma isAnalyticSignDef_eq_zero {n q : ℕ}
    {h : (Fin n → ℝ) × (Fin q → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (unitCube n ×ˢ unitCube q)) :
    IsAnalyticSignDef (fun u w ↦ h (u, w) = 0) :=
  isAnalyticSignDef_iff_on (isAnalyticSignDef_of_sign hh (· = 0)) fun _ _ _ _ ↦
    _root_.sign_eq_zero_iff

private lemma isAnalyticSignDef_ne_zero {n q : ℕ}
    {h : (Fin n → ℝ) × (Fin q → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (unitCube n ×ˢ unitCube q)) :
    IsAnalyticSignDef (fun u w ↦ h (u, w) ≠ 0) :=
  isAnalyticSignDef_iff_on (isAnalyticSignDef_of_sign hh (· ≠ 0)) fun _ _ _ _ ↦
    _root_.sign_ne_zero

private lemma isAnalyticSignDef_pos {n q : ℕ}
    {h : (Fin n → ℝ) × (Fin q → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (unitCube n ×ˢ unitCube q)) :
    IsAnalyticSignDef (fun u w ↦ 0 < h (u, w)) :=
  isAnalyticSignDef_iff_on (isAnalyticSignDef_of_sign hh (· = 1)) fun _ _ _ _ ↦
    _root_.sign_eq_one_iff

private lemma isAnalyticSignDef_nonpos {n q : ℕ}
    {h : (Fin n → ℝ) × (Fin q → ℝ) → ℝ}
    (hh : AnalyticOnNhd ℝ h (unitCube n ×ˢ unitCube q)) :
    IsAnalyticSignDef (fun u w ↦ h (u, w) ≤ 0) :=
  isAnalyticSignDef_iff_on (isAnalyticSignDef_of_sign hh (· ≤ 0)) fun _ _ _ _ ↦
    _root_.sign_nonpos_iff

private lemma isAnalyticSignDef_combine {n q : ℕ} (op : Prop → Prop → Prop)
    {P₁ P₂ : (Fin n → ℝ) → (Fin q → ℝ) → Prop}
    (h₁ : IsAnalyticSignDef P₁) (h₂ : IsAnalyticSignDef P₂) :
    IsAnalyticSignDef (fun u w ↦ op (P₁ u w) (P₂ u w)) := by
  rcases h₁ with ⟨s₁, H₁, Φ₁, hH₁, hspec₁⟩
  rcases h₂ with ⟨s₂, H₂, Φ₂, hH₂, hspec₂⟩
  refine ⟨s₁ + s₂, Fin.append H₁ H₂,
    fun σ ↦ op (Φ₁ (σ ∘ Fin.castAdd s₂)) (Φ₂ (σ ∘ Fin.natAdd s₁)), ?_, ?_⟩
  · intro i
    induction i using Fin.addCases with
    | left i₁ => simpa [Fin.append_left] using hH₁ i₁
    | right i₂ => simpa [Fin.append_right] using hH₂ i₂
  · intro u hu w hw
    have h1 : (fun i₁ ↦ SignType.sign (Fin.append H₁ H₂ (Fin.castAdd s₂ i₁) (u, w))) =
        fun i₁ ↦ SignType.sign (H₁ i₁ (u, w)) := by
      ext i₁; simp [Fin.append_left]
    have h2 : (fun i₂ ↦ SignType.sign (Fin.append H₁ H₂ (Fin.natAdd s₁ i₂) (u, w))) =
        fun i₂ ↦ SignType.sign (H₂ i₂ (u, w)) := by
      ext i₂; simp [Fin.append_right]
    simp only [Function.comp_def, h1, h2]
    rw [hspec₁ u hu w hw, hspec₂ u hu w hw]

private lemma isAnalyticSignDef_and {n q : ℕ}
    {P₁ P₂ : (Fin n → ℝ) → (Fin q → ℝ) → Prop}
    (h₁ : IsAnalyticSignDef P₁) (h₂ : IsAnalyticSignDef P₂) :
    IsAnalyticSignDef (fun u w ↦ P₁ u w ∧ P₂ u w) :=
  isAnalyticSignDef_combine And h₁ h₂

private lemma isAnalyticSignDef_or {n q : ℕ}
    {P₁ P₂ : (Fin n → ℝ) → (Fin q → ℝ) → Prop}
    (h₁ : IsAnalyticSignDef P₁) (h₂ : IsAnalyticSignDef P₂) :
    IsAnalyticSignDef (fun u w ↦ P₁ u w ∨ P₂ u w) :=
  isAnalyticSignDef_combine Or h₁ h₂

private lemma isAnalyticSignDef_forall_fin {n q m : ℕ}
    {P : Fin m → (Fin n → ℝ) → (Fin q → ℝ) → Prop}
    (hP : ∀ i, IsAnalyticSignDef (P i)) :
    IsAnalyticSignDef (fun u w ↦ ∀ i : Fin m, P i u w) := by
  induction m with
  | zero =>
    exact isAnalyticSignDef_iff_on isAnalyticSignDef_true fun _ _ _ _ ↦
      ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩
  | succ m ih =>
    have hrest := ih (fun i ↦ hP (Fin.castSucc i))
    have hlast := hP (Fin.last m)
    refine isAnalyticSignDef_iff_on (isAnalyticSignDef_and hrest hlast) fun u _ w _ ↦ ?_
    constructor
    · rintro ⟨hr, hl⟩ i
      exact Fin.lastCases hl hr i
    · intro hall
      exact ⟨fun i ↦ hall (Fin.castSucc i), hall (Fin.last m)⟩

private lemma isAnalyticSignDef_validCoord_fst {n q : ℕ} (b : Bool) (i : Fin n) :
    IsAnalyticSignDef (fun (u : Fin n → ℝ) (_ : Fin q → ℝ) ↦ ValidCoord b (u i)) := by
  cases b
  · refine isAnalyticSignDef_iff_on isAnalyticSignDef_true fun u hu _ _ ↦ ?_
    exact ⟨fun _ ↦ ⟨hu i (mem_univ i), by simp⟩, fun _ ↦ trivial⟩
  · have hcoord := analyticOnNhd_fst_coord (n := n) (q := q) i
    have h1 := isAnalyticSignDef_pos (hcoord.add (analyticOnNhd_const (v := (1 : ℝ))))
    have h2 := isAnalyticSignDef_pos ((analyticOnNhd_const (v := (1 : ℝ))).sub hcoord)
    have h3 := isAnalyticSignDef_ne_zero hcoord
    refine isAnalyticSignDef_iff_on (isAnalyticSignDef_and (isAnalyticSignDef_and h1 h2) h3) ?_
    intro u hu _ _
    simp only [ValidCoord, true_imp_iff, Pi.add_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      exact ⟨hu i (mem_univ i), by linarith, by linarith, hc⟩
    · rintro ⟨_, ha, hb, hc⟩
      exact ⟨⟨by linarith, by linarith⟩, hc⟩

private lemma isAnalyticSignDef_validCoord_snd {n q : ℕ} (b : Bool) (l : Fin q) :
    IsAnalyticSignDef (fun (_ : Fin n → ℝ) (w : Fin q → ℝ) ↦ ValidCoord b (w l)) := by
  cases b
  · refine isAnalyticSignDef_iff_on isAnalyticSignDef_true fun _ _ w hw ↦ ?_
    exact ⟨fun _ ↦ ⟨hw l (mem_univ l), by simp⟩, fun _ ↦ trivial⟩
  · have hcoord := analyticOnNhd_snd_coord (n := n) (q := q) l
    have h1 := isAnalyticSignDef_pos (hcoord.add (analyticOnNhd_const (v := (1 : ℝ))))
    have h2 := isAnalyticSignDef_pos ((analyticOnNhd_const (v := (1 : ℝ))).sub hcoord)
    have h3 := isAnalyticSignDef_ne_zero hcoord
    refine isAnalyticSignDef_iff_on (isAnalyticSignDef_and (isAnalyticSignDef_and h1 h2) h3) ?_
    intro _ _ w hw
    simp only [ValidCoord, true_imp_iff, Pi.add_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      exact ⟨hw l (mem_univ l), by linarith, by linarith, hc⟩
    · rintro ⟨_, ha, hb, hc⟩
      exact ⟨⟨by linarith, by linarith⟩, hc⟩

private lemma isAnalyticSignDef_comp_snd {n q₁ q₂ : ℕ}
    {P : (Fin n → ℝ) → (Fin q₁ → ℝ) → Prop} (hP : IsAnalyticSignDef P)
    (σ : Fin q₁ → Fin q₂) :
    IsAnalyticSignDef (fun u (w : Fin q₂ → ℝ) ↦ P u (w ∘ σ)) := by
  rcases hP with ⟨s, H, Φ, hH, hspec⟩
  let L :
      ((Fin n → ℝ) × (Fin q₂ → ℝ)) →L[ℝ] ((Fin n → ℝ) × (Fin q₁ → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ (p.1, p.2 ∘ σ)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  refine ⟨s, fun i p ↦ H i (L p), Φ, ?_, ?_⟩
  · intro i p hp
    have hmem : L p ∈ unitCube n ×ˢ unitCube q₁ :=
      ⟨hp.1, fun l _ ↦ hp.2 (σ l) (mem_univ _)⟩
    exact (hH i (L p) hmem).comp (L.analyticAt p)
  · intro u hu w hw
    exact hspec u hu (w ∘ σ) (fun l _ ↦ hw (σ l) (mem_univ _))

private lemma isAnalyticSignDef_repartition {n k Q : ℕ}
    {P : (Fin (n + k) → ℝ) → (Fin Q → ℝ) → Prop} (hP : IsAnalyticSignDef P) :
    IsAnalyticSignDef (fun (u : Fin n → ℝ) (v : Fin (k + Q) → ℝ) ↦
      P (Fin.append u (v ∘ Fin.castAdd Q)) (v ∘ Fin.natAdd k)) := by
  rcases hP with ⟨s, H, Φ, hH, hspec⟩
  let L :
      ((Fin n → ℝ) × (Fin (k + Q) → ℝ)) →L[ℝ] ((Fin (n + k) → ℝ) × (Fin Q → ℝ)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun p ↦ (Fin.append p.1 (p.2 ∘ Fin.castAdd Q), p.2 ∘ Fin.natAdd k)
        map_add' := fun p₁ p₂ ↦ by
          ext j
          · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) j <;>
              simp [Fin.append_left, Fin.append_right]
          · rfl
        map_smul' := fun c p ↦ by
          ext j
          · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) j <;>
              simp [Fin.append_left, Fin.append_right]
          · rfl }
  refine ⟨s, fun i p ↦ H i (L p), Φ, ?_, ?_⟩
  · intro i p hp
    have hmem : L p ∈ unitCube (n + k) ×ˢ unitCube Q := by
      refine ⟨fun m _ ↦ ?_, fun l _ ↦ hp.2 (Fin.natAdd k l) (mem_univ _)⟩
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
      · simpa [L, Fin.append_left] using hp.1 i (mem_univ i)
      · simpa [L, Fin.append_right] using hp.2 (Fin.castAdd Q j) (mem_univ _)
    exact (hH i (L p) hmem).comp (L.analyticAt p)
  · intro u hu v hv
    have hu' : Fin.append u (v ∘ Fin.castAdd Q) ∈ unitCube (n + k) := by
      intro m _
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
      · simpa [Fin.append_left] using hu i (mem_univ i)
      · simpa [Fin.append_right] using hv (Fin.castAdd Q j) (mem_univ _)
    have hv' : v ∘ Fin.natAdd k ∈ unitCube Q := fun l _ ↦ hv (Fin.natAdd k l) (mem_univ _)
    exact hspec _ hu' _ hv'

end AnalyticSignDef

/-! ### 3. Compact Graph Flattening for `IsTermFun (anPowerFamily ⊥)` -/

section GraphFlattening

/-- Graph predicate for an auxiliary evaluation vector `aux : ℝ^N → ℝ^q` in compact
coordinates `(b_p, u)` and `(b_z, w)`. -/
private def GraphPred {N q : ℕ} (aux : (Fin N → ℝ) → (Fin q → ℝ))
    (b_p : Fin N → Bool) (b_z : Fin q → Bool)
    (u : Fin N → ℝ) (w : Fin q → ℝ) : Prop :=
  (∀ i, ValidCoord (b_p i) (u i)) ∧
  (∀ l, ValidCoord (b_z l) (w l)) ∧
  decodeVec b_z w = aux (decodeVec b_p u)

private lemma rpow_rat_pos_iff (q : ℚ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y = x ^ (q : ℝ) ↔
      if 0 ≤ q.num then y ^ q.den = x ^ q.num.toNat
      else y ^ q.den * x ^ (-q.num).toNat = 1 := by
  have hd_pos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hd_ne : (q.den : ℝ) ≠ 0 := hd_pos.ne'
  rw [Rat.cast_def]
  split_ifs with hnum
  · have hm : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum
    constructor
    · intro h
      rw [h, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
        div_mul_cancel₀ _ hd_ne, hm]
    · intro h
      have h1 : (y ^ (q.den : ℝ)) ^ (q.den : ℝ)⁻¹ =
          (x ^ ((q.num.toNat : ℕ) : ℝ)) ^ (q.den : ℝ)⁻¹ :=
        congrArg (· ^ (q.den : ℝ)⁻¹) (by simpa only [Real.rpow_natCast] using h)
      rw [← Real.rpow_mul hy.le, ← Real.rpow_mul hx.le, mul_inv_cancel₀ hd_ne,
        Real.rpow_one, hm, ← div_eq_mul_inv] at h1
      exact h1
  · have hneg : 0 ≤ -q.num := by omega
    have hm : (((-q.num).toNat : ℕ) : ℝ) = -(q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hneg
    have hq_eq :
        (q.num : ℝ) / (q.den : ℝ) = -(((-q.num).toNat : ℕ) : ℝ) / (q.den : ℝ) := by
      rw [hm, neg_neg]
    constructor
    · intro h
      rw [h, hq_eq, neg_div, Real.rpow_neg hx.le, inv_pow, ← Real.rpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul hx.le, div_mul_cancel₀ _ hd_ne,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hx _).ne']
    · intro h
      have hxp : 0 < x ^ (-q.num).toNat := pow_pos hx _
      have hy_pow : y ^ q.den = (x ^ (-q.num).toNat)⁻¹ :=
        eq_inv_of_mul_eq_one_left h
      have h1 : (y ^ (q.den : ℝ)) ^ (q.den : ℝ)⁻¹ =
          ((x ^ ((-q.num).toNat : ℕ))⁻¹) ^ (q.den : ℝ)⁻¹ :=
        congrArg (· ^ (q.den : ℝ)⁻¹) (by simpa only [Real.rpow_natCast] using hy_pow)
      rw [← Real.rpow_mul hy.le, mul_inv_cancel₀ hd_ne, Real.rpow_one,
        Real.inv_rpow hxp.le, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
        ← div_eq_mul_inv] at h1
      rw [hq_eq, neg_div, Real.rpow_neg hx.le]
      exact h1

/-- Every `anPowerFamily ⊥`-term function admits a compact graph flattening whose graph predicate
in canonical `Bool × [-1, 1]` coordinates is analytic sign-definable for every bit assignment. -/
private theorem exists_graph_flatten_termFun {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (hf : IsTermFun (anPowerFamily ⊥) f) :
    ∃ (q : ℕ) (out : Fin q) (aux : (Fin N → ℝ) → (Fin q → ℝ)),
      (∀ p, aux p out = f p) ∧
      ∀ (b_p : Fin N → Bool) (b_z : Fin q → Bool),
        IsAnalyticSignDef (GraphPred aux b_p b_z) := by
  classical
  induction hf with
  | proj j =>
    refine ⟨1, 0, fun p _ ↦ p j, fun _ ↦ rfl, fun b_p b_z ↦ ?_⟩
    have hvu := isAnalyticSignDef_forall_fin fun i ↦
      isAnalyticSignDef_validCoord_fst (q := 1) (b_p i) i
    have hvw := isAnalyticSignDef_forall_fin fun l ↦
      isAnalyticSignDef_validCoord_snd (n := N) (b_z l) l
    have hnum_w := analyticOnNhd_coordNum (b_z 0) (analyticOnNhd_snd_coord (n := N) (q := 1) 0)
    have hden_w := analyticOnNhd_coordDen (b_z 0) (analyticOnNhd_snd_coord (n := N) (q := 1) 0)
    have hnum_u := analyticOnNhd_coordNum (b_p j) (analyticOnNhd_fst_coord (n := N) (q := 1) j)
    have hden_u := analyticOnNhd_coordDen (b_p j) (analyticOnNhd_fst_coord (n := N) (q := 1) j)
    have heq := isAnalyticSignDef_eq_zero ((hnum_w.mul hden_u).sub (hnum_u.mul hden_w))
    refine isAnalyticSignDef_iff_on (isAnalyticSignDef_and (isAnalyticSignDef_and hvu hvw) heq) ?_
    intro u _ w _
    simp only [GraphPred, Pi.sub_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨hu, hw⟩, hmul⟩
      refine ⟨hu, hw, funext fun l ↦ ?_⟩
      rw [Subsingleton.elim l 0]
      change decodeCoord (b_z 0) (w 0) = decodeCoord (b_p j) (u j)
      rw [decodeCoord_eq_div, decodeCoord_eq_div,
        div_eq_div_iff (coordDen_ne_zero (hw 0)) (coordDen_ne_zero (hu j))]
      exact hmul
    · rintro ⟨hu, hw, hvec⟩
      refine ⟨⟨hu, hw⟩, ?_⟩
      have h0 : decodeCoord (b_z 0) (w 0) = decodeCoord (b_p j) (u j) := congrFun hvec 0
      rw [decodeCoord_eq_div, decodeCoord_eq_div,
        div_eq_div_iff (coordDen_ne_zero (hw 0)) (coordDen_ne_zero (hu j))] at h0
      exact h0
  | const r =>
    refine ⟨1, 0, fun _ _ ↦ r, fun _ ↦ rfl, fun b_p b_z ↦ ?_⟩
    have hvu := isAnalyticSignDef_forall_fin fun i ↦
      isAnalyticSignDef_validCoord_fst (q := 1) (b_p i) i
    have hvw := isAnalyticSignDef_forall_fin fun l ↦
      isAnalyticSignDef_validCoord_snd (n := N) (b_z l) l
    have hnum_w := analyticOnNhd_coordNum (b_z 0) (analyticOnNhd_snd_coord (n := N) (q := 1) 0)
    have hden_w := analyticOnNhd_coordDen (b_z 0) (analyticOnNhd_snd_coord (n := N) (q := 1) 0)
    have heq := isAnalyticSignDef_eq_zero (hnum_w.sub ((analyticOnNhd_const (v := r)).mul hden_w))
    refine isAnalyticSignDef_iff_on (isAnalyticSignDef_and (isAnalyticSignDef_and hvu hvw) heq) ?_
    intro u _ w _
    simp only [GraphPred, Pi.sub_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨hu, hw⟩, hmul⟩
      refine ⟨hu, hw, funext fun l ↦ ?_⟩
      rw [Subsingleton.elim l 0]
      change decodeCoord (b_z 0) (w 0) = r
      rw [decodeCoord_eq_div, div_eq_iff (coordDen_ne_zero (hw 0))]
      exact hmul
    · rintro ⟨hu, hw, hvec⟩
      refine ⟨⟨hu, hw⟩, ?_⟩
      have h0 : decodeCoord (b_z 0) (w 0) = r := congrFun hvec 0
      rw [decodeCoord_eq_div, div_eq_iff (coordDen_ne_zero (hw 0))] at h0
      exact h0
  | @add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨q₁, out₁, aux₁, hout₁, hgraph₁⟩ := ih₁
    obtain ⟨q₂, out₂, aux₂, hout₂, hgraph₂⟩ := ih₂
    let Q := q₁ + q₂
    let aux : (Fin N → ℝ) → (Fin (Q + 1) → ℝ) := fun p ↦
      Fin.snoc (Fin.append (aux₁ p) (aux₂ p)) (f₁ p + f₂ p)
    refine ⟨Q + 1, Fin.last Q, aux, fun p ↦ by simp [aux], fun b_p b_z ↦ ?_⟩
    let σ₁ : Fin q₁ → Fin (Q + 1) := fun l ↦ Fin.castSucc (Fin.castAdd q₂ l)
    let σ₂ : Fin q₂ → Fin (Q + 1) := fun l ↦ Fin.castSucc (Fin.natAdd q₁ l)
    have hP₁ := isAnalyticSignDef_comp_snd (hgraph₁ b_p (b_z ∘ σ₁)) σ₁
    have hP₂ := isAnalyticSignDef_comp_snd (hgraph₂ b_p (b_z ∘ σ₂)) σ₂
    have hv₀ := isAnalyticSignDef_validCoord_snd (n := N) (b_z (Fin.last Q)) (Fin.last Q)
    have hn₀ := analyticOnNhd_coordNum (b_z (Fin.last Q))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q))
    have hd₀ := analyticOnNhd_coordDen (b_z (Fin.last Q))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q))
    have hn₁ := analyticOnNhd_coordNum (b_z (σ₁ out₁))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₁ out₁))
    have hd₁ := analyticOnNhd_coordDen (b_z (σ₁ out₁))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₁ out₁))
    have hn₂ := analyticOnNhd_coordNum (b_z (σ₂ out₂))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₂ out₂))
    have hd₂ := analyticOnNhd_coordDen (b_z (σ₂ out₂))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₂ out₂))
    have heq := isAnalyticSignDef_eq_zero
      (((hn₀.mul hd₁).mul hd₂).sub (((hn₁.mul hd₂).add (hn₂.mul hd₁)).mul hd₀))
    refine isAnalyticSignDef_iff_on
      (isAnalyticSignDef_and (isAnalyticSignDef_and (isAnalyticSignDef_and hP₁ hP₂) hv₀) heq) ?_
    intro u _ w _
    simp only [GraphPred, Pi.sub_apply, Pi.add_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨⟨⟨hu, hw₁, heq₁⟩, _, hw₂, heq₂⟩, hw₀⟩, hpoly⟩
      have hw : ∀ l : Fin (Q + 1), ValidCoord (b_z l) (w l) := fun l ↦
        Fin.lastCases hw₀ (Fin.addCases hw₁ hw₂) l
      refine ⟨hu, hw, funext fun l ↦ ?_⟩
      refine Fin.lastCases ?_ (Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_)) l
      · dsimp only [decodeVec, aux]
        rw [Fin.snoc_last, ← hout₁, ← hout₂, ← congrFun heq₁ out₁, ← congrFun heq₂ out₂]
        change decodeCoord (b_z (Fin.last Q)) (w (Fin.last Q)) =
          decodeCoord (b_z (σ₁ out₁)) (w (σ₁ out₁)) +
          decodeCoord (b_z (σ₂ out₂)) (w (σ₂ out₂))
        rw [decodeCoord_eq_div, decodeCoord_eq_div, decodeCoord_eq_div]
        have hd0 := coordDen_ne_zero hw₀
        have hd1 := coordDen_ne_zero (hw₁ out₁)
        have hd2 := coordDen_ne_zero (hw₂ out₂)
        dsimp only [Function.comp_apply] at hd1 hd2
        field_simp [hd0, hd1, hd2]
        linarith
      · dsimp only [decodeVec, aux]
        rw [Fin.snoc_castSucc, Fin.append_left]
        exact congrFun heq₁ i₁
      · dsimp only [decodeVec, aux]
        rw [Fin.snoc_castSucc, Fin.append_right]
        exact congrFun heq₂ i₂
    · rintro ⟨hu, hw, hvec⟩
      have heq₁ : decodeVec (b_z ∘ σ₁) (w ∘ σ₁) = aux₁ (decodeVec b_p u) := by
        ext i₁
        have h1 := congrFun hvec (σ₁ i₁)
        dsimp only [decodeVec, aux, σ₁] at h1 ⊢
        rwa [Fin.snoc_castSucc, Fin.append_left] at h1
      have heq₂ : decodeVec (b_z ∘ σ₂) (w ∘ σ₂) = aux₂ (decodeVec b_p u) := by
        ext i₂
        have h2 := congrFun hvec (σ₂ i₂)
        dsimp only [decodeVec, aux, σ₂] at h2 ⊢
        rwa [Fin.snoc_castSucc, Fin.append_right] at h2
      refine ⟨⟨⟨⟨hu, fun i₁ ↦ hw (σ₁ i₁), heq₁⟩, ⟨hu, fun i₂ ↦ hw (σ₂ i₂), heq₂⟩⟩,
        hw (Fin.last Q)⟩, ?_⟩
      have hlast : decodeCoord (b_z (Fin.last Q)) (w (Fin.last Q)) =
          decodeCoord (b_z (σ₁ out₁)) (w (σ₁ out₁)) +
          decodeCoord (b_z (σ₂ out₂)) (w (σ₂ out₂)) := by
        have h1 := congrFun hvec (Fin.last Q)
        simp only [decodeVec, aux, Fin.snoc_last] at h1
        rw [h1, ← hout₁, ← hout₂, ← congrFun heq₁ out₁, ← congrFun heq₂ out₂]
        rfl
      rw [decodeCoord_eq_div, decodeCoord_eq_div, decodeCoord_eq_div] at hlast
      have hd0 := coordDen_ne_zero (hw (Fin.last Q))
      have hd1 := coordDen_ne_zero (hw (σ₁ out₁))
      have hd2 := coordDen_ne_zero (hw (σ₂ out₂))
      field_simp [hd0, hd1, hd2] at hlast
      linarith
  | @mul f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨q₁, out₁, aux₁, hout₁, hgraph₁⟩ := ih₁
    obtain ⟨q₂, out₂, aux₂, hout₂, hgraph₂⟩ := ih₂
    let Q := q₁ + q₂
    let aux : (Fin N → ℝ) → (Fin (Q + 1) → ℝ) := fun p ↦
      Fin.snoc (Fin.append (aux₁ p) (aux₂ p)) (f₁ p * f₂ p)
    refine ⟨Q + 1, Fin.last Q, aux, fun p ↦ by simp [aux], fun b_p b_z ↦ ?_⟩
    let σ₁ : Fin q₁ → Fin (Q + 1) := fun l ↦ Fin.castSucc (Fin.castAdd q₂ l)
    let σ₂ : Fin q₂ → Fin (Q + 1) := fun l ↦ Fin.castSucc (Fin.natAdd q₁ l)
    have hP₁ := isAnalyticSignDef_comp_snd (hgraph₁ b_p (b_z ∘ σ₁)) σ₁
    have hP₂ := isAnalyticSignDef_comp_snd (hgraph₂ b_p (b_z ∘ σ₂)) σ₂
    have hv₀ := isAnalyticSignDef_validCoord_snd (n := N) (b_z (Fin.last Q)) (Fin.last Q)
    have hn₀ := analyticOnNhd_coordNum (b_z (Fin.last Q))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q))
    have hd₀ := analyticOnNhd_coordDen (b_z (Fin.last Q))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q))
    have hn₁ := analyticOnNhd_coordNum (b_z (σ₁ out₁))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₁ out₁))
    have hd₁ := analyticOnNhd_coordDen (b_z (σ₁ out₁))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₁ out₁))
    have hn₂ := analyticOnNhd_coordNum (b_z (σ₂ out₂))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₂ out₂))
    have hd₂ := analyticOnNhd_coordDen (b_z (σ₂ out₂))
      (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (σ₂ out₂))
    have heq := isAnalyticSignDef_eq_zero
      (((hn₀.mul hd₁).mul hd₂).sub ((hn₁.mul hn₂).mul hd₀))
    refine isAnalyticSignDef_iff_on
      (isAnalyticSignDef_and (isAnalyticSignDef_and (isAnalyticSignDef_and hP₁ hP₂) hv₀) heq) ?_
    intro u _ w _
    simp only [GraphPred, Pi.sub_apply, sub_eq_zero]
    constructor
    · rintro ⟨⟨⟨⟨hu, hw₁, heq₁⟩, _, hw₂, heq₂⟩, hw₀⟩, hpoly⟩
      have hw : ∀ l : Fin (Q + 1), ValidCoord (b_z l) (w l) := fun l ↦
        Fin.lastCases hw₀ (Fin.addCases hw₁ hw₂) l
      refine ⟨hu, hw, funext fun l ↦ ?_⟩
      refine Fin.lastCases ?_ (Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_)) l
      · dsimp only [decodeVec, aux]
        rw [Fin.snoc_last, ← hout₁, ← hout₂, ← congrFun heq₁ out₁, ← congrFun heq₂ out₂]
        change decodeCoord (b_z (Fin.last Q)) (w (Fin.last Q)) =
          decodeCoord (b_z (σ₁ out₁)) (w (σ₁ out₁)) *
          decodeCoord (b_z (σ₂ out₂)) (w (σ₂ out₂))
        rw [decodeCoord_eq_div, decodeCoord_eq_div, decodeCoord_eq_div]
        have hd0 := coordDen_ne_zero hw₀
        have hd1 := coordDen_ne_zero (hw₁ out₁)
        have hd2 := coordDen_ne_zero (hw₂ out₂)
        dsimp only [Function.comp_apply] at hd1 hd2
        field_simp [hd0, hd1, hd2]
        linarith
      · dsimp only [decodeVec, aux]
        rw [Fin.snoc_castSucc, Fin.append_left]
        exact congrFun heq₁ i₁
      · dsimp only [decodeVec, aux]
        rw [Fin.snoc_castSucc, Fin.append_right]
        exact congrFun heq₂ i₂
    · rintro ⟨hu, hw, hvec⟩
      have heq₁ : decodeVec (b_z ∘ σ₁) (w ∘ σ₁) = aux₁ (decodeVec b_p u) := by
        ext i₁
        have h1 := congrFun hvec (σ₁ i₁)
        dsimp only [decodeVec, aux, σ₁] at h1 ⊢
        rwa [Fin.snoc_castSucc, Fin.append_left] at h1
      have heq₂ : decodeVec (b_z ∘ σ₂) (w ∘ σ₂) = aux₂ (decodeVec b_p u) := by
        ext i₂
        have h2 := congrFun hvec (σ₂ i₂)
        dsimp only [decodeVec, aux, σ₂] at h2 ⊢
        rwa [Fin.snoc_castSucc, Fin.append_right] at h2
      refine ⟨⟨⟨⟨hu, fun i₁ ↦ hw (σ₁ i₁), heq₁⟩, ⟨hu, fun i₂ ↦ hw (σ₂ i₂), heq₂⟩⟩,
        hw (Fin.last Q)⟩, ?_⟩
      have hlast : decodeCoord (b_z (Fin.last Q)) (w (Fin.last Q)) =
          decodeCoord (b_z (σ₁ out₁)) (w (σ₁ out₁)) *
          decodeCoord (b_z (σ₂ out₂)) (w (σ₂ out₂)) := by
        have h1 := congrFun hvec (Fin.last Q)
        simp only [decodeVec, aux, Fin.snoc_last] at h1
        rw [h1, ← hout₁, ← hout₂, ← congrFun heq₁ out₁, ← congrFun heq₂ out₂]
        rfl
      rw [decodeCoord_eq_div, decodeCoord_eq_div, decodeCoord_eq_div] at hlast
      have hd0 := coordDen_ne_zero (hw (Fin.last Q))
      have hd1 := coordDen_ne_zero (hw (σ₁ out₁))
      have hd2 := coordDen_ne_zero (hw (σ₂ out₂))
      field_simp [hd0, hd1, hd2] at hlast
      linarith
  | @apply k g hg args _ ih =>
    choose q_arg out_arg aux_arg hout_arg hgraph_arg using ih
    let PackIdx := Σ j : Fin k, Fin (q_arg j)
    let Q := Fintype.card PackIdx
    let ePack : PackIdx ≃ Fin Q := Fintype.equivFin PackIdx
    let aux : (Fin N → ℝ) → (Fin (Q + 1) → ℝ) := fun p ↦
      Fin.snoc (fun l ↦ let ⟨j, r⟩ := ePack.symm l; aux_arg j p r) (g (fun j ↦ args j p))
    refine ⟨Q + 1, Fin.last Q, aux, fun p ↦ by simp [aux], fun b_p b_z ↦ ?_⟩
    let σ_arg : ∀ j : Fin k, Fin (q_arg j) → Fin (Q + 1) := fun j r ↦
      Fin.castSucc (ePack ⟨j, r⟩)
    let outIdx : Fin k → Fin (Q + 1) := fun j ↦ σ_arg j (out_arg j)
    have hvu := isAnalyticSignDef_forall_fin fun i ↦
      isAnalyticSignDef_validCoord_fst (q := Q + 1) (b_p i) i
    have hP_args := isAnalyticSignDef_forall_fin fun j ↦
      isAnalyticSignDef_comp_snd (hgraph_arg j b_p (b_z ∘ σ_arg j)) (σ_arg j)
    have hv₀ := isAnalyticSignDef_validCoord_snd (n := N) (b_z (Fin.last Q)) (Fin.last Q)
    have hstep : ∃ E : (Fin N → ℝ) → (Fin (Q + 1) → ℝ) → Prop,
        IsAnalyticSignDef E ∧
        ∀ u ∈ unitCube N, ∀ w ∈ unitCube (Q + 1),
          (∀ l, ValidCoord (b_z l) (w l)) →
          (E u w ↔ decodeCoord (b_z (Fin.last Q)) (w (Fin.last Q)) =
            g (fun j ↦ decodeCoord (b_z (outIdx j)) (w (outIdx j)))) := by
      rcases hg with ⟨G, hG_an, rfl⟩ | hg_pow
      · -- Case 5a: `g ∈ restrictedAnalyticFamily k`.
        by_cases hfalse : ∀ j : Fin k, b_z (outIdx j) = false
        · let argCLM : ((Fin N → ℝ) × (Fin (Q + 1) → ℝ)) →L[ℝ] (Fin k → ℝ) :=
            LinearMap.toContinuousLinearMap
              { toFun := fun p j ↦ p.2 (outIdx j)
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }
          have hG_comp :
              AnalyticOnNhd ℝ (fun p : (Fin N → ℝ) × (Fin (Q + 1) → ℝ) ↦ G (argCLM p))
                (unitCube N ×ˢ unitCube (Q + 1)) := fun p hp ↦
            (hG_an (argCLM p) fun j _ ↦ hp.2 (outIdx j) (mem_univ _)).comp (argCLM.analyticAt p)
          have hn₀ := analyticOnNhd_coordNum (b_z (Fin.last Q))
            (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q))
          have hd₀ := analyticOnNhd_coordDen (b_z (Fin.last Q))
            (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q))
          refine ⟨_, isAnalyticSignDef_eq_zero (hn₀.sub (hG_comp.mul hd₀)),
            fun u _ w hw_cube hw_val ↦ ?_⟩
          have harg_eq : (fun j ↦ decodeCoord (b_z (outIdx j)) (w (outIdx j))) =
              argCLM (u, w) := by
            ext j; simp [argCLM, decodeCoord, hfalse j]
          have harg_mem : argCLM (u, w) ∈ unitCube k := fun j _ ↦ hw_cube (outIdx j) (mem_univ _)
          rw [harg_eq, indicator_of_mem harg_mem, decodeCoord_eq_div, Pi.sub_apply, sub_eq_zero,
            div_eq_iff (coordDen_ne_zero (hw_val (Fin.last Q)))]
        · have hn₀ := analyticOnNhd_coordNum (b_z (Fin.last Q))
            (analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q))
          refine ⟨_, isAnalyticSignDef_eq_zero hn₀, fun u _ w _ hw_val ↦ ?_⟩
          push Not at hfalse
          obtain ⟨j₀, hj₀⟩ := hfalse
          have hnot_mem : (fun j ↦ decodeCoord (b_z (outIdx j)) (w (outIdx j))) ∉ unitCube k := by
            intro hmem
            have hj := hmem j₀ (mem_univ j₀)
            exact hj₀ ((decodeCoord_mem_Icc_iff (hw_val (outIdx j₀))).1 hj)
          rw [indicator_of_notMem hnot_mem, decodeCoord_eq_div,
            div_eq_zero_iff]
          exact ⟨Or.inl, fun h ↦ h.resolve_right (coordDen_ne_zero (hw_val (Fin.last Q)))⟩
      · -- Case 5b: `g ∈ powerFunctionFamily ⊥ k`.
        rcases k with _ | _ | k
        · exact hg_pow.elim
        · rcases hg_pow with ⟨r, hr, rfl⟩
          have hr_rat : r ∈ (Rat.castHom ℝ).fieldRange :=
            (bot_le : (⊥ : Subfield ℝ) ≤ (Rat.castHom ℝ).fieldRange) hr
          obtain ⟨q_rat, rfl⟩ := hr_rat
          have hw₀_an := analyticOnNhd_snd_coord (n := N) (q := Q + 1) (Fin.last Q)
          have hw₁_an := analyticOnNhd_snd_coord (n := N) (q := Q + 1) (outIdx 0)
          have hn₀ := analyticOnNhd_coordNum (b_z (Fin.last Q)) hw₀_an
          have hd₀ := analyticOnNhd_coordDen (b_z (Fin.last Q)) hw₀_an
          have hn₁ := analyticOnNhd_coordNum (b_z (outIdx 0)) hw₁_an
          have hd₁ := analyticOnNhd_coordDen (b_z (outIdx 0)) hw₁_an
          have hbranch_nonpos :=
            isAnalyticSignDef_and (isAnalyticSignDef_nonpos hw₁_an) (isAnalyticSignDef_eq_zero hn₀)
          have hpoly_an :
              AnalyticOnNhd ℝ
                (fun p : (Fin N → ℝ) × (Fin (Q + 1) → ℝ) ↦
                  if 0 ≤ q_rat.num then
                    (coordNum (b_z (Fin.last Q)) (p.2 (Fin.last Q))) ^ q_rat.den *
                      (coordDen (b_z (outIdx 0)) (p.2 (outIdx 0))) ^ q_rat.num.toNat -
                    (coordNum (b_z (outIdx 0)) (p.2 (outIdx 0))) ^ q_rat.num.toNat *
                      (coordDen (b_z (Fin.last Q)) (p.2 (Fin.last Q))) ^ q_rat.den
                  else
                    (coordNum (b_z (Fin.last Q)) (p.2 (Fin.last Q))) ^ q_rat.den *
                      (coordNum (b_z (outIdx 0)) (p.2 (outIdx 0))) ^ (-q_rat.num).toNat -
                    (coordDen (b_z (Fin.last Q)) (p.2 (Fin.last Q))) ^ q_rat.den *
                      (coordDen (b_z (outIdx 0)) (p.2 (outIdx 0))) ^ (-q_rat.num).toNat)
                (unitCube N ×ˢ unitCube (Q + 1)) := by
            split_ifs
            · exact ((hn₀.pow _).mul (hd₁.pow _)).sub ((hn₁.pow _).mul (hd₀.pow _))
            · exact ((hn₀.pow _).mul (hn₁.pow _)).sub ((hd₀.pow _).mul (hd₁.pow _))
          have hbranch_pos :=
            isAnalyticSignDef_and (isAnalyticSignDef_pos hw₁_an)
              (isAnalyticSignDef_and (isAnalyticSignDef_pos hw₀_an)
                (isAnalyticSignDef_eq_zero hpoly_an))
          refine ⟨_, isAnalyticSignDef_or hbranch_nonpos hbranch_pos, fun u _ w _ hw_val ↦ ?_⟩
          set x₁ := decodeCoord (b_z (outIdx 0)) (w (outIdx 0))
          set x₀ := decodeCoord (b_z (Fin.last Q)) (w (Fin.last Q))
          have hd0_ne : coordDen (b_z (Fin.last Q)) (w (Fin.last Q)) ≠ 0 :=
            coordDen_ne_zero (hw_val (Fin.last Q))
          have hd1_ne : coordDen (b_z (outIdx 0)) (w (outIdx 0)) ≠ 0 :=
            coordDen_ne_zero (hw_val (outIdx 0))
          have hx₀_div : x₀ = coordNum (b_z (Fin.last Q)) (w (Fin.last Q)) /
              coordDen (b_z (Fin.last Q)) (w (Fin.last Q)) := decodeCoord_eq_div _ _
          have hx₁_div : x₁ = coordNum (b_z (outIdx 0)) (w (outIdx 0)) /
              coordDen (b_z (outIdx 0)) (w (outIdx 0)) := decodeCoord_eq_div _ _
          change (w (outIdx 0) ≤ 0 ∧ coordNum (b_z (Fin.last Q)) (w (Fin.last Q)) = 0) ∨
              (0 < w (outIdx 0) ∧ 0 < w (Fin.last Q) ∧ _) ↔
              x₀ = powerUnaryFun (q_rat : ℝ) (fun j ↦ decodeCoord (b_z (outIdx j)) (w (outIdx j)))
          have hpow_def :
              powerUnaryFun (q_rat : ℝ) (fun j ↦ decodeCoord (b_z (outIdx j)) (w (outIdx j))) =
                if 0 < x₁ then x₁ ^ (q_rat : ℝ) else 0 := rfl
          rw [hpow_def]
          by_cases hx₁_pos : 0 < x₁
          · have hw₁_pos : 0 < w (outIdx 0) := (decodeCoord_pos_iff _ _).1 hx₁_pos
            simp only [hx₁_pos, ↓reduceIte, not_le.2 hw₁_pos, false_and, false_or, hw₁_pos,
              true_and]
            constructor
            · rintro ⟨hw₀_pos, hpoly⟩
              have hx₀_pos : 0 < x₀ := (decodeCoord_pos_iff _ _).2 hw₀_pos
              rw [rpow_rat_pos_iff q_rat hx₁_pos hx₀_pos]
              split_ifs at hpoly ⊢
              · rw [sub_eq_zero] at hpoly
                rw [hx₀_div, hx₁_div, div_pow, div_pow,
                  div_eq_div_iff (pow_ne_zero _ hd0_ne) (pow_ne_zero _ hd1_ne)]
                exact hpoly
              · rw [sub_eq_zero] at hpoly
                rw [hx₀_div, hx₁_div, div_pow, div_pow, div_mul_div_comm,
                  div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hd0_ne) (pow_ne_zero _ hd1_ne))]
                exact hpoly
            · intro hx₀_eq
              have hx₀_pos : 0 < x₀ := hx₀_eq.symm ▸ Real.rpow_pos_of_pos hx₁_pos _
              refine ⟨(decodeCoord_pos_iff _ _).1 hx₀_pos, ?_⟩
              have hrat := (rpow_rat_pos_iff q_rat hx₁_pos hx₀_pos).1 hx₀_eq
              split_ifs at hrat ⊢
              · rw [hx₀_div, hx₁_div, div_pow, div_pow,
                  div_eq_div_iff (pow_ne_zero _ hd0_ne) (pow_ne_zero _ hd1_ne)] at hrat
                exact sub_eq_zero.2 hrat
              · rw [hx₀_div, hx₁_div, div_pow, div_pow, div_mul_div_comm,
                  div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hd0_ne) (pow_ne_zero _ hd1_ne))]
                  at hrat
                exact sub_eq_zero.2 hrat
          · have hw₁_nonpos : w (outIdx 0) ≤ 0 :=
              (decodeCoord_nonpos_iff _ _).1 (not_lt.1 hx₁_pos)
            simp only [hx₁_pos, ↓reduceIte, hw₁_nonpos, true_and, not_lt.2 hw₁_nonpos, false_and,
              or_false]
            rw [hx₀_div, div_eq_zero_iff]
            exact ⟨Or.inl, fun h ↦ h.resolve_right hd0_ne⟩
        · exact hg_pow.elim
    obtain ⟨E, hE_an, hE_spec⟩ := hstep
    refine isAnalyticSignDef_iff_on
      (isAnalyticSignDef_and
        (isAnalyticSignDef_and (isAnalyticSignDef_and hvu hP_args) hv₀) hE_an) ?_
    intro u hu w hw_cube
    simp only [GraphPred]
    constructor
    · rintro ⟨⟨⟨hu_val, hargs_ok⟩, hw₀⟩, hE⟩
      have hw_val : ∀ l : Fin (Q + 1), ValidCoord (b_z l) (w l) := fun l ↦
        Fin.lastCases hw₀ (fun l' ↦ by
          rcases hl : ePack.symm l' with ⟨j, r⟩
          have hl' : l' = ePack ⟨j, r⟩ := by rw [← hl, Equiv.apply_symm_apply]
          rw [hl']
          exact (hargs_ok j).2.1 r) l
      have hlast_eq := (hE_spec u hu w hw_cube hw_val).1 hE
      refine ⟨hu_val, hw_val, funext fun l ↦ ?_⟩
      refine Fin.lastCases ?_ (fun l' ↦ ?_) l
      · dsimp only [decodeVec, aux]
        rw [Fin.snoc_last, hlast_eq]
        congr 1; ext j
        have hj := congrFun (hargs_ok j).2.2 (out_arg j)
        simpa [decodeVec, outIdx, σ_arg, hout_arg] using hj
      · rcases hl : ePack.symm l' with ⟨j, r⟩
        have hl' : l' = ePack ⟨j, r⟩ := by rw [← hl, Equiv.apply_symm_apply]
        have hj := congrFun (hargs_ok j).2.2 r
        simpa [decodeVec, aux, σ_arg, hl, hl'] using hj
    · rintro ⟨hu_val, hw_val, hvec⟩
      have hargs_ok : ∀ j : Fin k,
          GraphPred (aux_arg j) b_p (b_z ∘ σ_arg j) u (w ∘ σ_arg j) := fun j ↦ by
        refine ⟨hu_val, fun r ↦ hw_val (σ_arg j r), funext fun r ↦ ?_⟩
        simpa [decodeVec, aux, σ_arg] using congrFun hvec (σ_arg j r)
      refine ⟨⟨⟨hu_val, hargs_ok⟩, hw_val (Fin.last Q)⟩, ?_⟩
      rw [hE_spec u hu w hw_cube hw_val]
      have hlast := congrFun hvec (Fin.last Q)
      simp only [decodeVec, aux, Fin.snoc_last] at hlast
      rw [hlast]
      congr 1; ext j
      have hj := congrFun (hargs_ok j).2.2 (out_arg j)
      simpa [decodeVec, outIdx, σ_arg, hout_arg] using hj.symm

end GraphFlattening

/-! ### 4. Sign Representation and Global Term Skolemization for `anPowerFamily ⊥` -/

section GlobalSkolem

/-- Every `IsQFDefinableIn (anPowerFamily ⊥)` set is determined by the signs of finitely many
`anPowerFamily ⊥`-term functions. -/
private lemma exists_sign_rep_of_isQFDefinableIn {N : ℕ} {A : Set (Fin N → ℝ)}
    (hA : IsQFDefinableIn (anPowerFamily ⊥) A) :
    ∃ (r : ℕ) (F : Fin r → (Fin N → ℝ) → ℝ) (Φ : (Fin r → SignType) → Prop),
      (∀ i, IsTermFun (anPowerFamily ⊥) (F i)) ∧
      ∀ p : Fin N → ℝ, p ∈ A ↔ Φ (fun i ↦ SignType.sign (F i p)) := by
  induction hA with
  | @sublevel f g hf hg =>
    refine ⟨1, fun _ p ↦ g p - f p, fun σ ↦ 0 ≤ σ 0, fun _ ↦ isTFun_sub hg hf, fun p ↦ ?_⟩
    simp [mem_basicSublevelSet_iff, _root_.sign_nonneg_iff, sub_nonneg]
  | empty =>
    exact ⟨0, Fin.elim0, fun _ ↦ False, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩
  | univ =>
    exact ⟨0, Fin.elim0, fun _ ↦ True, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩
  | compl _ ih =>
    rcases ih with ⟨r, F, Φ, hF, hspec⟩
    exact ⟨r, F, fun σ ↦ ¬ Φ σ, hF, fun p ↦ by simp [hspec p]⟩
  | union _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, F₁, Φ₁, hF₁, hspec₁⟩
    rcases ih₂ with ⟨r₂, F₂, Φ₂, hF₂, hspec₂⟩
    refine ⟨r₁ + r₂, Fin.append F₁ F₂,
      fun σ ↦ Φ₁ (σ ∘ Fin.castAdd r₂) ∨ Φ₂ (σ ∘ Fin.natAdd r₁), ?_, fun p ↦ ?_⟩
    · intro i
      induction i using Fin.addCases with
      | left i₁ => simpa [Fin.append_left] using hF₁ i₁
      | right i₂ => simpa [Fin.append_right] using hF₂ i₂
    · have h1 : (fun i₁ ↦ SignType.sign (Fin.append F₁ F₂ (Fin.castAdd r₂ i₁) p)) =
          fun i₁ ↦ SignType.sign (F₁ i₁ p) := by ext i₁; simp [Fin.append_left]
      have h2 : (fun i₂ ↦ SignType.sign (Fin.append F₁ F₂ (Fin.natAdd r₁ i₂) p)) =
          fun i₂ ↦ SignType.sign (F₂ i₂ p) := by ext i₂; simp [Fin.append_right]
      simp only [mem_union, hspec₁ p, hspec₂ p, Function.comp_def, h1, h2]
  | inter _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨r₁, F₁, Φ₁, hF₁, hspec₁⟩
    rcases ih₂ with ⟨r₂, F₂, Φ₂, hF₂, hspec₂⟩
    refine ⟨r₁ + r₂, Fin.append F₁ F₂,
      fun σ ↦ Φ₁ (σ ∘ Fin.castAdd r₂) ∧ Φ₂ (σ ∘ Fin.natAdd r₁), ?_, fun p ↦ ?_⟩
    · intro i
      induction i using Fin.addCases with
      | left i₁ => simpa [Fin.append_left] using hF₁ i₁
      | right i₂ => simpa [Fin.append_right] using hF₂ i₂
    · have h1 : (fun i₁ ↦ SignType.sign (Fin.append F₁ F₂ (Fin.castAdd r₂ i₁) p)) =
          fun i₁ ↦ SignType.sign (F₁ i₁ p) := by ext i₁; simp [Fin.append_left]
      have h2 : (fun i₂ ↦ SignType.sign (Fin.append F₁ F₂ (Fin.natAdd r₁ i₂) p)) =
          fun i₂ ↦ SignType.sign (F₂ i₂ p) := by ext i₂; simp [Fin.append_right]
      simp only [mem_inter_iff, hspec₁ p, hspec₂ p, Function.comp_def, h1, h2]

/-- **Global Term-Function Skolemization for $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$**:
for every quantifier-free definable subset $A \subseteq \mathbb{R}^{n+k}$ in `anPowerFamily ⊥`,
there exist finitely many `anPowerFamily ⊥`-term functions $w_m : \mathbb{R}^n \to \mathbb{R}^k$
witnessing existential projection along `Fin.append`. -/
theorem exists_termFun_skolem_anPower_bot {n k : ℕ} {A : Set (Fin (n + k) → ℝ)}
    (hA : IsQFDefinableIn (anPowerFamily ⊥) A) :
    ∃ (M : ℕ) (w : Fin M → Fin k → (Fin n → ℝ) → ℝ),
      (∀ m j, IsTermFun (anPowerFamily ⊥) (w m j)) ∧
      (∀ x : Fin n → ℝ, ∀ y : Fin k → ℝ,
        Fin.append x y ∈ A →
          ∃ m : Fin M, Fin.append x (fun j ↦ w m j x) ∈ A) := by
  classical
  obtain ⟨r, F, Φ, hF, hA_spec⟩ := exists_sign_rep_of_isQFDefinableIn hA
  choose q_i out_i aux_i hout_i hgraph_i using
    fun i : Fin r ↦ exists_graph_flatten_termFun (hF i)
  let PackIdx := Σ i : Fin r, Fin (q_i i)
  let Q := Fintype.card PackIdx
  let ePack : PackIdx ≃ Fin Q := Fintype.equivFin PackIdx
  let auxAll : (Fin (n + k) → ℝ) → (Fin Q → ℝ) := fun p l ↦
    let ⟨i, s⟩ := ePack.symm l
    aux_i i p s
  let outAll : Fin r → Fin Q := fun i ↦ ePack ⟨i, out_i i⟩
  have houtAll : ∀ i p, auxAll p (outAll i) = F i p := fun i p ↦ by
    simp [auxAll, outAll, hout_i]
  have hgraphAll : ∀ (b_p : Fin (n + k) → Bool) (b_z : Fin Q → Bool),
      IsAnalyticSignDef (GraphPred auxAll b_p b_z) := by
    intro b_p b_z
    let σ_i : ∀ i : Fin r, Fin (q_i i) → Fin Q := fun i s ↦ ePack ⟨i, s⟩
    have hvu := isAnalyticSignDef_forall_fin fun j ↦
      isAnalyticSignDef_validCoord_fst (q := Q) (b_p j) j
    have hP := isAnalyticSignDef_forall_fin fun i ↦
      isAnalyticSignDef_comp_snd (hgraph_i i b_p (b_z ∘ σ_i i)) (σ_i i)
    refine isAnalyticSignDef_iff_on (isAnalyticSignDef_and hvu hP) fun u _ w _ ↦ ?_
    simp only [GraphPred]
    constructor
    · rintro ⟨hu, hall⟩
      refine ⟨hu, fun l ↦ ?_, funext fun l ↦ ?_⟩
      · rcases hl : ePack.symm l with ⟨i, s⟩
        have hl' : l = ePack ⟨i, s⟩ := by rw [← hl, Equiv.apply_symm_apply]
        rw [hl']
        exact (hall i).2.1 s
      · rcases hl : ePack.symm l with ⟨i, s⟩
        have hl' : l = ePack ⟨i, s⟩ := by rw [← hl, Equiv.apply_symm_apply]
        simpa [decodeVec, auxAll, σ_i, hl, hl'] using congrFun (hall i).2.2 s
    · rintro ⟨hu, hw, hvec⟩
      refine ⟨hu, fun i ↦ ⟨hu, fun s ↦ hw (σ_i i s), funext fun s ↦ ?_⟩⟩
      simpa [decodeVec, auxAll, σ_i] using congrFun hvec (σ_i i s)
  -- Branch over all bit assignments `(b_x, b_y, b_z)`.
  let Bits := (Fin n → Bool) × (Fin k → Bool) × (Fin Q → Bool)
  have hbranch : ∀ b : Bits,
      ∃ (M_b : ℕ) (v_b : Fin M_b → Fin (k + Q) → (Fin n → ℝ) → ℝ),
        (∀ m j, IsTermFun (anPowerFamily ⊥) (v_b m j)) ∧
        (∀ u ∈ unitCube n, ∀ v ∈ unitCube (k + Q),
          GraphPred auxAll (Fin.append b.1 b.2.1) b.2.2
            (Fin.append u (v ∘ Fin.castAdd Q)) (v ∘ Fin.natAdd k) →
          Φ (fun i ↦ SignType.sign (v (Fin.natAdd k (outAll i)))) →
          ∃ m : Fin M_b,
            (fun j ↦ v_b m j u) ∈ unitCube (k + Q) ∧
            GraphPred auxAll (Fin.append b.1 b.2.1) b.2.2
              (Fin.append u ((fun j ↦ v_b m j u) ∘ Fin.castAdd Q))
              ((fun j ↦ v_b m j u) ∘ Fin.natAdd k) ∧
            Φ (fun i ↦ SignType.sign (v_b m (Fin.natAdd k (outAll i)) u))) := by
    intro b
    have hP_graph := isAnalyticSignDef_repartition (hgraphAll (Fin.append b.1 b.2.1) b.2.2)
    have hP_phi : IsAnalyticSignDef
        (fun (_ : Fin n → ℝ) (v : Fin (k + Q) → ℝ) ↦
          Φ (fun i ↦ SignType.sign (v (Fin.natAdd k (outAll i))))) :=
      ⟨r, fun i p ↦ p.2 (Fin.natAdd k (outAll i)), Φ,
        fun i ↦ analyticOnNhd_snd_coord (Fin.natAdd k (outAll i)), fun _ _ _ _ ↦ Iff.rfl⟩
    obtain ⟨s, H, Ψ, hH_an, hH_spec⟩ := isAnalyticSignDef_and hP_graph hP_phi
    obtain ⟨M_b, v_b, hv_term, hv_spec⟩ := exists_termFun_cube_skolem H hH_an
    refine ⟨M_b, v_b, hv_term, fun u hu v hv hgr hphi ↦ ?_⟩
    obtain ⟨m, hv'_cube, hsigns⟩ := hv_spec u hu v hv
    refine ⟨m, hv'_cube, ?_⟩
    have h1 : Ψ (fun i ↦ SignType.sign (H i (u, v))) := (hH_spec u hu v hv).1 ⟨hgr, hphi⟩
    have h2 : Ψ (fun i ↦ SignType.sign (H i (u, fun j ↦ v_b m j u))) := by
      simpa [hsigns] using h1
    exact (hH_spec u hu (fun j ↦ v_b m j u) hv'_cube).2 h2
  choose M_b v_b hv_b_term hv_b_spec using hbranch
  let encTerm : (Fin n → Bool) → Fin n → (Fin n → ℝ) → ℝ := fun b_x i x ↦
    decodeCoord (b_x i) (x i)
  have hencTerm_term : ∀ b_x i, IsTermFun (anPowerFamily ⊥) (encTerm b_x i) := fun b_x i ↦
    isTermFun_decodeCoord (b_x i) (IsTermFun.proj i)
  let WIdx := Σ b : Bits, Fin (M_b b)
  let eW : WIdx ≃ Fin (Fintype.card WIdx) := Fintype.equivFin WIdx
  let w : Fin (Fintype.card WIdx) → Fin k → (Fin n → ℝ) → ℝ := fun idx j x ↦
    let ⟨b, m⟩ := eW.symm idx
    decodeCoord (b.2.1 j) (v_b b m (Fin.castAdd Q j) (fun i ↦ encTerm b.1 i x))
  have hw_term : ∀ idx j, IsTermFun (anPowerFamily ⊥) (w idx j) := by
    intro idx j
    rcases hidx : eW.symm idx with ⟨b, m⟩
    have hEq : w idx j = fun x ↦
        decodeCoord (b.2.1 j) (v_b b m (Fin.castAdd Q j) (fun i ↦ encTerm b.1 i x)) := by
      funext x; simp [w, hidx]
    rw [hEq]
    exact isTermFun_decodeCoord (b.2.1 j)
      (isTFun_comp (hv_b_term b m (Fin.castAdd Q j)) (hencTerm_term b.1))
  refine ⟨Fintype.card WIdx, w, hw_term, fun x y hxy ↦ ?_⟩
  let z : Fin Q → ℝ := auxAll (Fin.append x y)
  let b_x : Fin n → Bool := fun i ↦ encodeBit (x i)
  let b_y : Fin k → Bool := fun j ↦ encodeBit (y j)
  let b_z : Fin Q → Bool := fun l ↦ encodeBit (z l)
  let b : Bits := (b_x, b_y, b_z)
  let u : Fin n → ℝ := fun i ↦ encodeVal (x i)
  let v_y : Fin k → ℝ := fun j ↦ encodeVal (y j)
  let v_z : Fin Q → ℝ := fun l ↦ encodeVal (z l)
  let v : Fin (k + Q) → ℝ := Fin.append v_y v_z
  have hu_cube : u ∈ unitCube n := fun i _ ↦ encodeVal_mem_Icc (x i)
  have hv_cube : v ∈ unitCube (k + Q) := by
    intro m _
    induction m using Fin.addCases with
    | left j => simpa [v, Fin.append_left] using encodeVal_mem_Icc (y j)
    | right l => simpa [v, Fin.append_right] using encodeVal_mem_Icc (z l)
  have hu_enc : (fun i ↦ encTerm b_x i x) = u := by
    ext i
    simp only [encTerm, b_x, u, decodeCoord, encodeBit, encodeVal]
    by_cases h1 : 1 < |x i| <;> simp [h1]
  have hdec_u : decodeVec b_x u = x := funext fun i ↦ decode_encode (x i)
  have hdec_vy : decodeVec b_y v_y = y := funext fun j ↦ decode_encode (y j)
  have hdec_vz : decodeVec b_z v_z = z := funext fun l ↦ decode_encode (z l)
  have hgr_uv : GraphPred auxAll (Fin.append b_x b_y) b_z
      (Fin.append u (v ∘ Fin.castAdd Q)) (v ∘ Fin.natAdd k) := by
    have hv1 : v ∘ Fin.castAdd Q = v_y := funext (Fin.append_left v_y v_z)
    have hv2 : v ∘ Fin.natAdd k = v_z := funext (Fin.append_right v_y v_z)
    rw [hv1, hv2]
    refine ⟨fun m ↦ ?_, fun l ↦ encode_valid (z l), ?_⟩
    · induction m using Fin.addCases with
      | left i => simpa [Fin.append_left] using encode_valid (x i)
      | right j => simpa [Fin.append_right] using encode_valid (y j)
    · rw [hdec_vz, decodeVec_append, hdec_u, hdec_vy]
  have hphi_uv : Φ (fun i ↦ SignType.sign (v (Fin.natAdd k (outAll i)))) := by
    have hsign_eq : (fun i ↦ SignType.sign (v (Fin.natAdd k (outAll i)))) =
        fun i ↦ SignType.sign (F i (Fin.append x y)) := by
      ext i
      have h1 : v (Fin.natAdd k (outAll i)) = v_z (outAll i) := Fin.append_right v_y v_z _
      rw [h1, ← sign_decodeCoord (b_z (outAll i))]
      have h2 : decodeCoord (b_z (outAll i)) (v_z (outAll i)) = z (outAll i) :=
        congrFun hdec_vz (outAll i)
      rw [h2]; dsimp only [z]; rw [houtAll]
    rw [hsign_eq]
    exact (hA_spec (Fin.append x y)).1 hxy
  obtain ⟨m, _, hgr', hphi'⟩ := hv_b_spec b u hu_cube v hv_cube hgr_uv hphi_uv
  refine ⟨eW ⟨b, m⟩, ?_⟩
  let y' : Fin k → ℝ := fun j ↦ w (eW ⟨b, m⟩) j x
  have hy'_eq : y' = decodeVec b_y ((fun j ↦ v_b b m j u) ∘ Fin.castAdd Q) := by
    ext j
    simp [y', w, decodeVec, b, hu_enc]
  have hdec_z' : decodeVec b_z ((fun j ↦ v_b b m j u) ∘ Fin.natAdd k) =
      auxAll (Fin.append x y') := by
    have h1 := hgr'.2.2
    rw [decodeVec_append, hdec_u, ← hy'_eq] at h1
    exact h1
  rw [hA_spec]
  have hsign_eq' : (fun i ↦ SignType.sign (F i (Fin.append x y'))) =
      fun i ↦ SignType.sign (v_b b m (Fin.natAdd k (outAll i)) u) := by
    ext i
    rw [← houtAll, ← congrFun hdec_z' (outAll i)]
    exact sign_decodeCoord (b_z (outAll i)) (v_b b m (Fin.natAdd k (outAll i)) u)
  rw [hsign_eq']
  exact hphi'

end GlobalSkolem

/-! ### 5. Quantifier Elimination and Elementary Substructures -/

section QEAndSubstructures

private lemma isQFDefinableIn_comp_termFun {F : Real.FunctionFamily} {n m : ℕ}
    {A : Set (Fin m → ℝ)} (hA : IsQFDefinableIn F A)
    {g : Fin m → (Fin n → ℝ) → ℝ} (hg : ∀ i, IsTermFun F (g i)) :
    IsQFDefinableIn F {x : Fin n → ℝ | (fun i ↦ g i x) ∈ A} := by
  induction hA with
  | sublevel hf₁ hf₂ =>
    exact IsQFDefinableIn.sublevel (isTFun_comp hf₁ hg) (isTFun_comp hf₂ hg)
  | empty => exact IsQFDefinableIn.empty.of_eq (by ext; simp)
  | univ => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | compl _ ih => exact ih.compl.of_eq (by ext; simp)
  | union _ _ ih₁ ih₂ => exact (ih₁.union ih₂).of_eq (by ext; simp)
  | inter _ _ ih₁ ih₂ => exact (ih₁.inter ih₂).of_eq (by ext; simp)

private lemma isQFDefinableIn_iUnion_fin {F : Real.FunctionFamily} {n M : ℕ}
    {S : Fin M → Set (Fin n → ℝ)} (hS : ∀ m, IsQFDefinableIn F (S m)) :
    IsQFDefinableIn F (⋃ m : Fin M, S m) := by
  induction M with
  | zero =>
    exact IsQFDefinableIn.empty.of_eq (by ext x; simp)
  | succ M ih =>
    have hrest := ih (fun m ↦ hS (Fin.castSucc m))
    have hlast := hS (Fin.last M)
    refine (hrest.union hlast).of_eq ?_
    ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨m, hm⟩ | h)
      · exact ⟨Fin.castSucc m, hm⟩
      · exact ⟨Fin.last M, h⟩
    · rintro ⟨m, hm⟩
      induction m using Fin.lastCases with
      | last => exact Or.inr hm
      | cast j => exact Or.inl ⟨j, hm⟩

/-- Existential coordinate projection preserves `IsQFDefinableIn (anPowerFamily ⊥)`. -/
theorem isQFDefinableIn_proj_anPower_bot {n k : ℕ} {A : Set (Fin (n + k) → ℝ)}
    (hA : IsQFDefinableIn (anPowerFamily ⊥) A) :
    IsQFDefinableIn (anPowerFamily ⊥)
      {x : Fin n → ℝ | ∃ y : Fin k → ℝ, Fin.append x y ∈ A} := by
  obtain ⟨M, w, hw_term, hw_spec⟩ := exists_termFun_skolem_anPower_bot hA
  have hpiece : ∀ m : Fin M,
      IsQFDefinableIn (anPowerFamily ⊥)
        {x : Fin n → ℝ | Fin.append x (fun j ↦ w m j x) ∈ A} := by
    intro m
    let g : Fin (n + k) → (Fin n → ℝ) → ℝ := fun l x ↦
      Fin.append x (fun j ↦ w m j x) l
    have hg : ∀ l, IsTermFun (anPowerFamily ⊥) (g l) := fun l ↦ by
      induction l using Fin.addCases with
      | left i => simpa [g, Fin.append_left] using IsTermFun.proj i
      | right j => simpa [g, Fin.append_right] using hw_term m j
    exact isQFDefinableIn_comp_termFun hA hg
  refine (isQFDefinableIn_iUnion_fin hpiece).of_eq ?_
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  exact ⟨fun ⟨m, hm⟩ ↦ ⟨fun j ↦ w m j x, hm⟩, fun ⟨y, hy⟩ ↦ hw_spec x y hy⟩

private lemma isTermFun_of_term_fin_sum {F : Real.FunctionFamily} {k n : ℕ}
    (t : (realExpansion F).Term (Fin k ⊕ Fin n)) :
    IsTermFun F (fun z : Fin (k + n) → ℝ ↦
      t.realize (Sum.elim (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k))) := by
  let σ : Fin k ⊕ Fin n → Fin (k + n) := Sum.elim (Fin.castAdd n) (Fin.natAdd k)
  refine isTermFun_iff_exists_term.mpr ⟨t.relabel σ, fun z ↦ ?_⟩
  rw [Term.realize_relabel]
  congr 1
  ext (i | j) <;> simp [σ]

/-- Every bounded formula of `realExpansion (anPowerFamily ⊥)` realizes a quantifier-free
definable subset of $\mathbb{R}^{k+n}$. -/
theorem isQFDefinableIn_realize_anPower_bot {k : ℕ} :
    ∀ {n : ℕ} (φ : (realExpansion (anPowerFamily ⊥)).BoundedFormula (Fin k) n),
      IsQFDefinableIn (anPowerFamily ⊥)
        {z : Fin (k + n) → ℝ | φ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
  | _, .falsum =>
    IsQFDefinableIn.empty.of_eq (by ext; simp [BoundedFormula.Realize])
  | _, .equal t₁ t₂ =>
    (IsQFDefinableIn.eqLocus (isTermFun_of_term_fin_sum t₁)
      (isTermFun_of_term_fin_sum t₂)).of_eq (by ext z; simp [BoundedFormula.Realize])
  | _, .rel r ts => by
    cases r
    exact (IsQFDefinableIn.sublevel (isTermFun_of_term_fin_sum (ts 0))
      (isTermFun_of_term_fin_sum (ts 1))).of_eq
      (by ext z; simp only [mem_basicSublevelSet_iff, mem_ofPred_eq]; rfl)
  | _, .imp φ₁ φ₂ =>
    ((isQFDefinableIn_realize_anPower_bot φ₁).compl.union
      (isQFDefinableIn_realize_anPower_bot φ₂)).of_eq
      (by ext z; simp [imp_iff_not_or])
  | n, .all φ => by
    have hIH := (isQFDefinableIn_realize_anPower_bot φ).compl
    let A : Set (Fin ((k + n) + 1) → ℝ) := {w | w ∈ {z : Fin (k + (n + 1)) → ℝ |
      φ.Realize (z ∘ Fin.castAdd (n + 1)) (z ∘ Fin.natAdd k)}ᶜ}
    have hA : IsQFDefinableIn (anPowerFamily ⊥) A := by
      have hcast := hIH.preimage_coord (Fin.cast (Nat.add_assoc k n 1))
      exact hcast.of_eq (by ext w; simp [A])
    have hproj := (isQFDefinableIn_proj_anPower_bot hA).compl
    refine hproj.of_eq ?_
    ext z
    simp only [mem_compl_iff, mem_ofPred_eq, not_exists, not_not, BoundedFormula.realize_all, A]
    have hstep : ∀ a : ℝ,
        φ.Realize (Fin.append (m := k + n) (n := 1) z ![a] ∘ Fin.castAdd (n + 1))
          (Fin.append (m := k + n) (n := 1) z ![a] ∘ Fin.natAdd k) ↔
        φ.Realize (z ∘ Fin.castAdd n) (Fin.snoc (z ∘ Fin.natAdd k) a) := fun a ↦ by
      have h1 : Fin.append (m := k + n) (n := 1) z ![a] ∘ Fin.castAdd (n + 1) =
          z ∘ Fin.castAdd n := by
        ext i
        change Fin.append z ![a] (Fin.castAdd 1 (Fin.castAdd n i)) = z (Fin.castAdd n i)
        exact Fin.append_left z ![a] (Fin.castAdd n i)
      have h2 : Fin.append (m := k + n) (n := 1) z ![a] ∘ Fin.natAdd k =
          Fin.snoc (z ∘ Fin.natAdd k) a := by
        ext j
        induction j using Fin.lastCases with
        | last =>
          simp only [Function.comp_apply, Fin.snoc_last]
          have hidx : (Fin.natAdd k (Fin.last n) : Fin ((k + n) + 1)) =
              Fin.natAdd (k + n) (0 : Fin 1) := Fin.ext (by simp)
          rw [hidx, Fin.append_right]
          rfl
        | cast i =>
          simp only [Function.comp_apply, Fin.snoc_castSucc]
          have hidx : (Fin.natAdd k i.castSucc : Fin ((k + n) + 1)) =
              Fin.castAdd 1 (Fin.natAdd k i) := Fin.ext (by simp)
          rw [hidx, Fin.append_left]
      rw [h1, h2]
    constructor
    · intro h a
      exact (hstep a).1 (h ![a])
    · intro h y
      have hy : y = ![y 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
      rw [hy]
      exact (hstep (y 0)).2 (h (y 0))

/-- **Quantifier Elimination for $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$**:
the complete theory `realExpansionTheory (anPowerFamily ⊥)` eliminates quantifiers. -/
theorem hasQuantifierElimination_realExpansionTheory_anPower_bot :
    (realExpansionTheory (anPowerFamily ⊥)).HasQuantifierElimination := by
  rw [realExpansionTheory_def, ← Structure.hasQuantifierElimination_iff_completeTheory,
    Structure.hasQuantifierElimination_iff_fin]
  intro k n φ
  let S : Set (Fin (k + n) → ℝ) := {z | φ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
  have hS : IsQFDefinableIn (anPowerFamily ⊥) S := isQFDefinableIn_realize_anPower_bot φ
  obtain ⟨ψ₀, hψ₀, hEq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hS)
  let g : Fin (k + n) → Fin k ⊕ Fin n := Fin.addCases Sum.inl Sum.inr
  let ψ : (realExpansion (anPowerFamily ⊥)).BoundedFormula (Fin k) n :=
    (BoundedFormula.relabel g ψ₀).castLE (Nat.add_zero n).le
  refine ⟨ψ, (BoundedFormula.IsQF.relabel hψ₀ g).castLE, fun v xs ↦ ?_⟩
  have hmem : Fin.append v xs ∈ S ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    simpa only [mem_ofPred_eq] using Set.ext_iff.mp hEq (Fin.append v xs)
  have hS_app : Fin.append v xs ∈ S ↔ φ.Realize v xs := by
    change φ.Realize (Fin.append v xs ∘ Fin.castAdd n) (Fin.append v xs ∘ Fin.natAdd k) ↔ _
    rw [show Fin.append v xs ∘ Fin.castAdd n = v from funext (Fin.append_left v xs),
      show Fin.append v xs ∘ Fin.natAdd k = xs from funext (Fin.append_right v xs)]
  have hrel : ψ.Realize v xs ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    dsimp only [ψ]
    have hcomp : Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ g =
        Fin.append v xs := by
      ext u
      induction u using Fin.addCases with
      | left i => simp [g]
      | right j => simp [g]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
      Formula.Realize, hcomp]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  exact hS_app.symm.trans (hmem.trans hrel.symm)

private lemma realize_relabel_sumInr_fin {L : Language} {N : Type*} [L.Structure N] {m : ℕ}
    (ψ : L.Formula (Fin m)) (v : Empty → N) (z : Fin m → N) :
    (BoundedFormula.relabel (Sum.inr : Fin m → Empty ⊕ Fin m) ψ).Realize v z ↔
      ψ.Realize z := by
  rw [BoundedFormula.realize_relabel, Formula.Realize]
  have h1 : Sum.elim v (z ∘ Fin.castAdd 0) ∘
      (Sum.inr : Fin m → Empty ⊕ Fin m) = z := by
    ext i; rfl
  rw [h1]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

private lemma realize_foldr_sup_formula {L : Language} {N : Type*} [L.Structure N]
    {α : Type*} {ι : Type*} (θ : ι → L.Formula α) (l : List ι) (v : α → N) :
    (l.foldr (fun m acc ↦ θ m ⊔ acc) ⊥).Realize v ↔ ∃ m ∈ l, (θ m).Realize v := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, Formula.realize_sup, ih, List.mem_cons, exists_eq_or_imp]

private lemma realize_subst_snoc {L : Language} {N : Type*} [L.Structure N] {n : ℕ}
    (t : L.Term (Fin n)) (x : Fin n → N) (a : N) :
    (fun j ↦ Term.realize (Fin.snoc x a)
      (Fin.snoc (α := fun _ ↦ L.Term (Fin (n + 1)))
        (fun i : Fin n ↦ Term.var (Fin.castSucc i))
        (t.relabel Fin.castSucc) j)) =
      Fin.snoc x (t.realize x) := by
  ext j
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last, Term.realize_relabel]
    congr 1; ext i; simp
  | cast i =>
    simp

/-- **Model-Uniform Term Skolemization for $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$**:
every formula `φ(x₀, ..., x_{n-1}, y)` in `realExpansion (anPowerFamily ⊥)` admits finitely many
terms `t_m(x)` that witness existential quantification in EVERY model of
`realExpansionTheory (anPowerFamily ⊥)`. -/
theorem exists_term_skolem_anPower_bot {n : ℕ}
    (φ : (realExpansion (anPowerFamily ⊥)).BoundedFormula Empty (n + 1)) :
    ∃ (M : ℕ) (t : Fin M → (realExpansion (anPowerFamily ⊥)).Term (Fin n)),
      ∀ {N : Type*} [(realExpansion (anPowerFamily ⊥)).Structure N]
        [N ⊨ realExpansionTheory (anPowerFamily ⊥)]
        (x : Fin n → N) (a : N),
        φ.Realize default (Fin.snoc x a) →
          ∃ m : Fin M, φ.Realize default (Fin.snoc x ((t m).realize x)) := by
  classical
  let L₀ := realExpansion (anPowerFamily ⊥)
  let φ₀ : L₀.BoundedFormula (Fin 0) (n + 1) :=
    (φ.relabel (Empty.elim : Empty → Fin 0 ⊕ Fin 0)).castLE (Nat.zero_add (n + 1)).le
  have hφ₀_real : ∀ (z : Fin (n + 1) → ℝ),
      φ₀.Realize Fin.elim0 z ↔ φ.Realize Empty.elim z := fun z ↦ by
    dsimp only [φ₀]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.zero_add (n + 1)), BoundedFormula.realize_relabel]
    refine iff_of_eq (congrArg₂ φ.Realize (funext fun e ↦ e.elim) ?_)
    ext i
    exact congrArg z (Fin.ext (by simp))
  have hS : IsQFDefinableIn (anPowerFamily ⊥)
      {z : Fin (n + 1) → ℝ | φ.Realize Empty.elim z} := by
    have h1 := (isQFDefinableIn_realize_anPower_bot φ₀).preimage_coord
      (Fin.cast (Nat.zero_add (n + 1)))
    refine h1.of_eq ?_
    ext z
    simp only [mem_ofPred_eq]
    have hL : (z ∘ Fin.cast (Nat.zero_add (n + 1))) ∘ Fin.castAdd (n + 1) = Fin.elim0 :=
      funext fun i ↦ Fin.elim0 i
    have hR : (z ∘ Fin.cast (Nat.zero_add (n + 1))) ∘ Fin.natAdd 0 = z := by
      ext i; exact congrArg z (Fin.ext (by simp))
    rw [hL, hR, hφ₀_real]
  obtain ⟨M, w, hw_term, hw_spec⟩ := exists_termFun_skolem_anPower_bot (n := n) (k := 1) hS
  choose t ht using fun m : Fin M ↦ isTermFun_iff_exists_term.mp (hw_term m 0)
  obtain ⟨ψ, _, hψ_eq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hS)
  have hψ_iff_R : ∀ z : Fin (n + 1) → ℝ, ψ.Realize z ↔ φ.Realize Empty.elim z := fun z ↦
    (Set.ext_iff.mp hψ_eq z).symm
  -- Sentence 1: `∀ z, φ(z) ↔ ψ(z)`.
  let ψ_bd : L₀.BoundedFormula Empty (n + 1) :=
    BoundedFormula.relabel (Sum.inr : Fin (n + 1) → Empty ⊕ Fin (n + 1)) ψ
  let σ_eq : L₀.Sentence := (φ.iff ψ_bd).alls
  have hσ_eq_R : ℝ ⊨ σ_eq := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro z
    rw [BoundedFormula.realize_iff, realize_relabel_sumInr_fin]
    exact (iff_of_eq (congrArg (fun v ↦ φ.Realize v z) (Subsingleton.elim _ _))).trans
      (hψ_iff_R z).symm
  -- Sentence 2: `∀ z, ψ(z) → ⋁_m ψ(init z, t_m(init z))`.
  let sub : Fin M → Fin (n + 1) → L₀.Term (Fin (n + 1)) := fun m ↦
    Fin.snoc (fun i : Fin n ↦ Term.var (Fin.castSucc i)) ((t m).relabel Fin.castSucc)
  let disj : L₀.Formula (Fin (n + 1)) :=
    (List.finRange M).foldr (fun m acc ↦ (ψ.subst (sub m)) ⊔ acc) ⊥
  let σ_sk : L₀.Sentence :=
    (BoundedFormula.relabel (Sum.inr : Fin (n + 1) → Empty ⊕ Fin (n + 1)) (ψ.imp disj)).alls
  have hσ_sk_R : ℝ ⊨ σ_sk := by
    rw [Sentence.Realize, BoundedFormula.realize_alls]
    intro z
    rw [realize_relabel_sumInr_fin, Formula.realize_imp, realize_foldr_sup_formula]
    intro hψz
    have hz_eq : Fin.append (Fin.init z) ![z (Fin.last n)] = z := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change Fin.append (Fin.init z) ![z (Fin.last n)] (Fin.natAdd n 0) = z (Fin.last n)
        rw [Fin.append_right]; rfl
      · change Fin.append (Fin.init z) ![z (Fin.last n)] (Fin.castAdd 1 i) = z (Fin.castSucc i)
        rw [Fin.append_left]; rfl
    have hmem : Fin.append (Fin.init z) ![z (Fin.last n)] ∈
        {z : Fin (n + 1) → ℝ | φ.Realize Empty.elim z} := by
      rw [hz_eq]; exact (hψ_iff_R z).1 hψz
    obtain ⟨m, hm⟩ := hw_spec (Fin.init z) ![z (Fin.last n)] hmem
    refine ⟨m, List.mem_finRange m, ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize,
      ← Fin.snoc_init_self z]
    have hsub_R := realize_subst_snoc (t m) (Fin.init z) (z (Fin.last n))
    change ψ.Realize (fun j ↦ (sub m j).realize (Fin.snoc (Fin.init z) (z (Fin.last n))))
    rw [show (fun j ↦ (sub m j).realize (Fin.snoc (Fin.init z) (z (Fin.last n)))) =
        Fin.snoc (Fin.init z) ((t m).realize (Fin.init z)) from hsub_R]
    have hw_eq : Fin.snoc (Fin.init z) ((t m).realize (Fin.init z)) =
        Fin.append (Fin.init z) (fun j ↦ w m j (Fin.init z)) := by
      ext j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · change Fin.snoc (Fin.init z) ((t m).realize (Fin.init z)) (Fin.last n) =
          Fin.append (Fin.init z) (fun j ↦ w m j (Fin.init z)) (Fin.natAdd n 0)
        rw [Fin.snoc_last, Fin.append_right, ht m]
      · change Fin.snoc (Fin.init z) ((t m).realize (Fin.init z)) (Fin.castSucc i) =
          Fin.append (Fin.init z) (fun j ↦ w m j (Fin.init z)) (Fin.castAdd 1 i)
        rw [Fin.snoc_castSucc, Fin.append_left]
    rw [hw_eq]
    exact (hψ_iff_R _).2 hm
  refine ⟨M, t, fun {N} _ hN x a hφ ↦ ?_⟩
  have hσ_eq_N : N ⊨ σ_eq := hN.realize_of_mem σ_eq hσ_eq_R
  have hσ_sk_N : N ⊨ σ_sk := hN.realize_of_mem σ_sk hσ_sk_R
  have heq_N : ∀ z : Fin (n + 1) → N, φ.Realize default z ↔ ψ.Realize z := fun z ↦ by
    have h := (BoundedFormula.realize_alls.1 hσ_eq_N) z
    rw [BoundedFormula.realize_iff, realize_relabel_sumInr_fin] at h
    exact (iff_of_eq (congrArg (fun v ↦ φ.Realize v z) (Subsingleton.elim _ _))).trans h
  have hψ_xa : ψ.Realize (Fin.snoc x a) := (heq_N (Fin.snoc x a)).1 hφ
  have hsk := (BoundedFormula.realize_alls.1 hσ_sk_N) (Fin.snoc x a)
  rw [realize_relabel_sumInr_fin, Formula.realize_imp, realize_foldr_sup_formula] at hsk
  obtain ⟨m, _, hm⟩ := hsk hψ_xa
  rw [Formula.Realize, BoundedFormula.realize_subst, ← Formula.Realize] at hm
  have hsub_N := realize_subst_snoc (t m) x a
  change ψ.Realize (fun j ↦ (sub m j).realize (Fin.snoc x a)) at hm
  rw [show (fun j ↦ (sub m j).realize (Fin.snoc x a)) =
      Fin.snoc x ((t m).realize x) from hsub_N] at hm
  exact ⟨m, (heq_N _).2 hm⟩

/-- **Substructure Elementarity for $\mathbb{R}_{\mathrm{an}}^{\mathbb{Q}}$**:
every `realExpansion (anPowerFamily ⊥)`-substructure of a model of
`realExpansionTheory (anPowerFamily ⊥)` is elementary. -/
theorem isElementary_substructure_anPower_bot {N : Type*}
    [(realExpansion (anPowerFamily ⊥)).Structure N]
    [N ⊨ realExpansionTheory (anPowerFamily ⊥)]
    (S : (realExpansion (anPowerFamily ⊥)).Substructure N) :
    S.IsElementary :=
  S.isElementary_of_exists fun _ φ x a hφ ↦ by
    obtain ⟨M, t, ht⟩ := exists_term_skolem_anPower_bot φ
    obtain ⟨m, hm⟩ := ht ((↑) ∘ x) a hφ
    refine ⟨(t m).realize x, ?_⟩
    simpa [realize_term_substructure] using hm

end QEAndSubstructures

end Real

end
