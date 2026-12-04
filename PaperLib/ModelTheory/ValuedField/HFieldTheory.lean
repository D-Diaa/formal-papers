module

public import Mathlib.FieldTheory.Differential.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Valued Differential Fields, Asymptotic Couples, and $H$-Fields

This module develops the general algebraic and model-theoretic foundations of valued differential
fields, Rosenlicht asymptotic couples, and $H$-fields:

1. **Asymptotic dominance relations (`ValuationSubring.AsympDom`, `AsympStrictDom`, `AsympEquiv`,
   `AsympSim`, `HasSmallDerivation`)**: preorder, ultrametric, and multiplicative laws on any
   valuation subring $\mathcal{O}$ of a field $K$, equivalence-relation and group properties of
   asymptotic similarity $\sim$ on $K \setminus \{0\}$, and continuity of small derivations
   ($\partial \mathcal{o} \subseteq \mathcal{o} \implies \partial \mathcal{O} \subseteq
   \mathcal{O}$).
2. **Asymptotic couples (`AsymptoticCouple`)**: Rosenlicht's axioms on $(\Gamma, \psi)$, separation
   $\Psi < (\Gamma^{>0})'$, $H$-type monotonicity, gaps, groundedness, and gap/grounded obstructions
   to asymptotic integration.
3. **Ordered differential fields and $H$-fields (`Differential.constantSubring`,
   `constantSubfield`, `convexValuationSubring`, `IsHField`, `IsLiouvilleClosedHField`)**: convex
   valuation subring over the constant subfield, L'Hôpital-type asymptotic differentiation rules
   ($f \prec g \prec 1 \implies f' \prec g'$, $f \preceq g \prec 1 \implies f' \preceq g'$), and
   smallness + super-polynomial exponential growth ($f' = f \ne 0 \implies x^n \prec f$) whenever an
   element $x > C$ satisfies $x' = 1$.
4. **First-order languages (`FirstOrder.Language.orderedDiffRing`,
   `FirstOrder.Language.orderedValuedDiffRing`)**: canonical languages and structure/embedding
   constructors for ordered differential fields and ordered valued differential fields.

## Main declarations

* `ValuationSubring.AsympDom`, `ValuationSubring.AsympStrictDom`, `ValuationSubring.AsympEquiv`,
  `ValuationSubring.AsympSim`, `ValuationSubring.HasSmallDerivation`,
  `ValuationSubring.deriv_mem_of_hasSmallDerivation`
* `AsymptoticCouple`, `AsymptoticCouple.IsHType`, `AsymptoticCouple.HasGap`,
  `AsymptoticCouple.IsGrounded`, `AsymptoticCouple.HasAsymptoticIntegration`,
  `AsymptoticCouple.not_hasGap_of_hasAsymptoticIntegration`
* `Differential.constantSubring`, `Differential.constantSubfield`,
  `Differential.convexValuationSubring`, `Differential.IsHField`,
  `Differential.IsLiouvilleClosedHField`, `Differential.IsHField.asympDom_deriv`,
  `Differential.IsHField.pow_asympStrictDom_of_deriv_eq_self`
* `FirstOrder.Language.orderedDiffRing`, `FirstOrder.Language.orderedValuedDiffRing`,
  `FirstOrder.structureOfOrderedDiffField`, `FirstOrder.structureOfOrderedValuedDiffField`,
  `FirstOrder.embeddingOfOrderedValuedDiffHom`
-/

public section

open scoped Differential

/-! ### 1. Asymptotic dominance relations and small derivations on valuation subrings -/

namespace ValuationSubring

section Dominance

variable {K : Type*} [Field K] (O : ValuationSubring K)

/-- Asymptotic dominance `a ≼ b` with respect to `O : ValuationSubring K` (`O a ⊆ O b`). -/
def AsympDom (a b : K) : Prop :=
  O.valuation a ≤ O.valuation b

/-- Strict asymptotic dominance `a ≺ b` with respect to `O : ValuationSubring K`. -/
def AsympStrictDom (a b : K) : Prop :=
  O.valuation a < O.valuation b

/-- Asymptotic equivalence `a ≍ b` with respect to `O : ValuationSubring K`. -/
def AsympEquiv (a b : K) : Prop :=
  O.valuation a = O.valuation b

/-- Asymptotic similarity `a ~ b` (`a - b ≺ a`) with respect to `O : ValuationSubring K`. -/
def AsympSim (a b : K) : Prop :=
  O.AsympStrictDom (a - b) a

theorem asympDom_iff_valuation_le {a b : K} : O.AsympDom a b ↔ O.valuation a ≤ O.valuation b :=
  Iff.rfl

theorem asympStrictDom_iff_valuation_lt {a b : K} :
    O.AsympStrictDom a b ↔ O.valuation a < O.valuation b :=
  Iff.rfl

theorem asympEquiv_iff_valuation_eq {a b : K} :
    O.AsympEquiv a b ↔ O.valuation a = O.valuation b :=
  Iff.rfl

theorem asympSim_iff {a b : K} : O.AsympSim a b ↔ O.AsympStrictDom (a - b) a :=
  Iff.rfl

@[simp]
theorem asympDom_one_iff {a : K} : O.AsympDom a 1 ↔ a ∈ O := by
  rw [asympDom_iff_valuation_le, map_one, valuation_le_one_iff]

theorem asympDom_iff_div_mem {a b : K} (hb : b ≠ 0) : O.AsympDom a b ↔ a / b ∈ O := by
  have hb_val : O.valuation b ≠ 0 := (Valuation.ne_zero_iff O.valuation).mpr hb
  rw [asympDom_iff_valuation_le, ← valuation_le_one_iff, map_div₀,
    div_le_one₀ (zero_lt_iff.mpr hb_val)]

theorem asympStrictDom_iff_dom_and_not_dom {a b : K} :
    O.AsympStrictDom a b ↔ O.AsympDom a b ∧ ¬ O.AsympDom b a :=
  lt_iff_le_not_ge

theorem asympEquiv_iff_dom_and_dom {a b : K} :
    O.AsympEquiv a b ↔ O.AsympDom a b ∧ O.AsympDom b a :=
  le_antisymm_iff

theorem asympStrictDom_one_iff {a : K} :
    O.AsympStrictDom a 1 ↔ a = 0 ∨ a⁻¹ ∉ O := by
  by_cases ha : a = 0
  · subst ha
    simp [asympStrictDom_iff_valuation_lt]
  · have ha_val : O.valuation a ≠ 0 := (Valuation.ne_zero_iff O.valuation).mpr ha
    have ha_pos : 0 < O.valuation a := zero_lt_iff.mpr ha_val
    rw [asympStrictDom_iff_valuation_lt, map_one, ← valuation_le_one_iff, map_inv₀]
    refine ⟨fun h ↦ Or.inr fun hle ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (1 : O.ValueGroup) ≤ O.valuation a := by
        simpa [inv_mul_cancel₀ ha_val] using mul_le_mul_of_nonneg_right hle ha_pos.le
      exact not_lt_of_ge h1 h
    · rcases h with rfl | hnot
      · exact (ha rfl).elim
      · contrapose! hnot
        simpa [mul_inv_cancel₀ ha_val] using
          mul_le_mul_of_nonneg_right hnot (inv_pos.mpr ha_pos).le

theorem asympDom_refl (a : K) : O.AsympDom a a := le_rfl

theorem asympDom_trans {a b c : K} (hab : O.AsympDom a b) (hbc : O.AsympDom b c) :
    O.AsympDom a c :=
  le_trans hab hbc

theorem asympDom_total (a b : K) : O.AsympDom a b ∨ O.AsympDom b a :=
  le_total (O.valuation a) (O.valuation b)

theorem asympStrictDom_irrefl (a : K) : ¬ O.AsympStrictDom a a := lt_irrefl _

theorem asympStrictDom_trans {a b c : K} (hab : O.AsympStrictDom a b)
    (hbc : O.AsympStrictDom b c) : O.AsympStrictDom a c :=
  lt_trans hab hbc

theorem asympStrictDom_of_strictDom_of_dom {a b c : K} (hab : O.AsympStrictDom a b)
    (hbc : O.AsympDom b c) : O.AsympStrictDom a c :=
  lt_of_lt_of_le hab hbc

theorem asympStrictDom_of_dom_of_strictDom {a b c : K} (hab : O.AsympDom a b)
    (hbc : O.AsympStrictDom b c) : O.AsympStrictDom a c :=
  lt_of_le_of_lt hab hbc

theorem asympEquiv_refl (a : K) : O.AsympEquiv a a := Eq.refl (O.valuation a)

theorem asympEquiv_symm {a b : K} (h : O.AsympEquiv a b) : O.AsympEquiv b a := h.symm

theorem asympEquiv_trans {a b c : K} (hab : O.AsympEquiv a b) (hbc : O.AsympEquiv b c) :
    O.AsympEquiv a c :=
  hab.trans hbc

@[simp]
theorem asympDom_zero_left (a : K) : O.AsympDom 0 a := by
  simp [asympDom_iff_valuation_le]

@[simp]
theorem asympDom_zero_right_iff {a : K} : O.AsympDom a 0 ↔ a = 0 := by
  simp [asympDom_iff_valuation_le]

@[simp]
theorem asympStrictDom_zero_left_iff {a : K} : O.AsympStrictDom 0 a ↔ a ≠ 0 := by
  rw [asympStrictDom_iff_valuation_lt, map_zero, zero_lt_iff, Valuation.ne_zero_iff]

@[simp]
theorem not_asympStrictDom_zero_right (a : K) : ¬ O.AsympStrictDom a 0 := by
  simp [asympStrictDom_iff_valuation_lt]

@[simp]
theorem asympEquiv_zero_right_iff {a : K} : O.AsympEquiv a 0 ↔ a = 0 := by
  simp [asympEquiv_iff_valuation_eq]

@[simp]
theorem asympDom_neg_left {a b : K} : O.AsympDom (-a) b ↔ O.AsympDom a b := by
  simp [asympDom_iff_valuation_le]

@[simp]
theorem asympDom_neg_right {a b : K} : O.AsympDom a (-b) ↔ O.AsympDom a b := by
  simp [asympDom_iff_valuation_le]

theorem asympDom_mul_right {a b : K} (h : O.AsympDom a b) (c : K) :
    O.AsympDom (a * c) (b * c) := by
  rw [asympDom_iff_valuation_le, map_mul, map_mul]
  exact mul_le_mul_of_nonneg_right h zero_le

theorem asympDom_mul {a₁ b₁ a₂ b₂ : K} (h₁ : O.AsympDom a₁ b₁) (h₂ : O.AsympDom a₂ b₂) :
    O.AsympDom (a₁ * a₂) (b₁ * b₂) := by
  rw [asympDom_iff_valuation_le, map_mul, map_mul]
  exact mul_le_mul h₁ h₂ zero_le zero_le

theorem asympStrictDom_mul_right_iff {a b c : K} (hc : c ≠ 0) :
    O.AsympStrictDom (a * c) (b * c) ↔ O.AsympStrictDom a b := by
  have hc_pos : 0 < O.valuation c := zero_lt_iff.mpr ((Valuation.ne_zero_iff O.valuation).mpr hc)
  rw [asympStrictDom_iff_valuation_lt, asympStrictDom_iff_valuation_lt, map_mul, map_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ mul_lt_mul_of_pos_right h hc_pos⟩
  simpa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos)] using
    mul_lt_mul_of_pos_right h (inv_pos.mpr hc_pos)

theorem asympDom_add {a b c : K} (ha : O.AsympDom a c) (hb : O.AsympDom b c) :
    O.AsympDom (a + b) c :=
  (O.valuation.map_add a b).trans (max_le ha hb)

theorem asympStrictDom_add {a b c : K} (ha : O.AsympStrictDom a c) (hb : O.AsympStrictDom b c) :
    O.AsympStrictDom (a + b) c :=
  lt_of_le_of_lt (O.valuation.map_add a b) (max_lt ha hb)

theorem asympEquiv_of_asympStrictDom_sub {a b : K} (h : O.AsympStrictDom (a - b) a) :
    O.AsympEquiv a b := by
  apply le_antisymm
  · by_contra! hlt
    have heq : a = (a - b) + b := by ring
    have hle : O.valuation a ≤ max (O.valuation (a - b)) (O.valuation b) := by
      conv_lhs => rw [heq]
      exact O.valuation.map_add _ _
    exact not_lt_of_ge hle (max_lt h hlt)
  · have hb_eq : b = a - (a - b) := by ring
    calc
      O.valuation b = O.valuation (a + -(a - b)) := by rw [← sub_eq_add_neg, ← hb_eq]
      _ ≤ max (O.valuation a) (O.valuation (-(a - b))) := O.valuation.map_add _ _
      _ = max (O.valuation a) (O.valuation (a - b)) := by rw [Valuation.map_neg]
      _ = O.valuation a := max_eq_left (le_of_lt h)

/-- If `a ~ b` (`a - b ≺ a`), then `a ≠ 0`, `b ≠ 0`, and `a ≍ b`. -/
theorem ne_zero_and_asympEquiv_of_asympSim {a b : K} (h : O.AsympSim a b) :
    a ≠ 0 ∧ b ≠ 0 ∧ O.AsympEquiv a b := by
  have ha : a ≠ 0 := fun ha0 ↦ O.not_asympStrictDom_zero_right _ (ha0 ▸ h)
  have heq : O.AsympEquiv a b := O.asympEquiv_of_asympStrictDom_sub h
  have hb : b ≠ 0 := fun hb0 ↦ ha (O.asympEquiv_zero_right_iff.mp (hb0 ▸ heq))
  exact ⟨ha, hb, heq⟩

/-- Reflexivity of asymptotic similarity on nonzero elements. -/
theorem asympSim_refl {a : K} (ha : a ≠ 0) : O.AsympSim a a := by
  rw [asympSim_iff, sub_self, asympStrictDom_zero_left_iff]
  exact ha

/-- Symmetry of asymptotic similarity. -/
theorem asympSim_symm {a b : K} (h : O.AsympSim a b) : O.AsympSim b a := by
  obtain ⟨_, _, heq⟩ := O.ne_zero_and_asympEquiv_of_asympSim h
  rw [asympSim_iff, asympStrictDom_iff_valuation_lt, ← neg_sub, Valuation.map_neg, ← heq]
  exact h

/-- Transitivity of asymptotic similarity. -/
theorem asympSim_trans {a b c : K} (hab : O.AsympSim a b) (hbc : O.AsympSim b c) :
    O.AsympSim a c := by
  obtain ⟨_, _, heq⟩ := O.ne_zero_and_asympEquiv_of_asympSim hab
  have hbc' : O.AsympStrictDom (b - c) a := by
    rw [asympStrictDom_iff_valuation_lt, heq]
    exact hbc
  have hsum : a - c = (a - b) + (b - c) := by ring
  rw [asympSim_iff, hsum]
  exact O.asympStrictDom_add hab hbc'

/-- Multiplicativity of asymptotic similarity. -/
theorem asympSim_mul {a₁ b₁ a₂ b₂ : K} (h₁ : O.AsympSim a₁ b₁) (h₂ : O.AsympSim a₂ b₂) :
    O.AsympSim (a₁ * a₂) (b₁ * b₂) := by
  obtain ⟨ha₁, hb₁, heq₁⟩ := O.ne_zero_and_asympEquiv_of_asympSim h₁
  obtain ⟨ha₂, _, _⟩ := O.ne_zero_and_asympEquiv_of_asympSim h₂
  have hdecomp : a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + (a₂ - b₂) * b₁ := by ring
  rw [asympSim_iff, hdecomp]
  refine O.asympStrictDom_add ?_ ?_
  · exact (O.asympStrictDom_mul_right_iff ha₂).mpr h₁
  · have h2b : O.AsympStrictDom ((a₂ - b₂) * b₁) (a₂ * b₁) :=
      (O.asympStrictDom_mul_right_iff hb₁).mpr h₂
    rw [asympStrictDom_iff_valuation_lt, map_mul, map_mul, heq₁, mul_comm (O.valuation b₁)]
    simpa [asympStrictDom_iff_valuation_lt, map_mul] using h2b

/-- Inversion compatibility of asymptotic similarity. -/
theorem asympSim_inv {a b : K} (h : O.AsympSim a b) : O.AsympSim a⁻¹ b⁻¹ := by
  obtain ⟨ha, hb, heq⟩ := O.ne_zero_and_asympEquiv_of_asympSim h
  have hdiff : a⁻¹ - b⁻¹ = -(a - b) * (a⁻¹ * b⁻¹) := by field_simp; ring
  rw [asympSim_iff, hdiff, asympStrictDom_iff_valuation_lt, map_mul, Valuation.map_neg, map_mul,
    map_inv₀, map_inv₀, ← heq]
  have ha_pos : 0 < O.valuation a := zero_lt_iff.mpr ((Valuation.ne_zero_iff O.valuation).mpr ha)
  have hinv_pos : 0 < (O.valuation a)⁻¹ := inv_pos.mpr ha_pos
  calc
    O.valuation (a - b) * ((O.valuation a)⁻¹ * (O.valuation a)⁻¹)
      = (O.valuation (a - b) * (O.valuation a)⁻¹) * (O.valuation a)⁻¹ := (mul_assoc _ _ _).symm
    _ < (O.valuation a * (O.valuation a)⁻¹) * (O.valuation a)⁻¹ :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hinv_pos) hinv_pos
    _ = (O.valuation a)⁻¹ := by rw [mul_inv_cancel₀ (ne_of_gt ha_pos), one_mul]

/-- Small-derivation condition `∂𝔬 ⊆ 𝔬` (`x ≺ 1 → x′ ≺ 1`) on `(K, O)`. -/
def HasSmallDerivation [Differential K] : Prop :=
  ∀ x : K, O.AsympStrictDom x 1 → O.AsympStrictDom (x′) 1

/-- Unfolding characterization of `ValuationSubring.HasSmallDerivation`. -/
@[simp]
theorem hasSmallDerivation_iff [Differential K] :
    O.HasSmallDerivation ↔ ∀ x : K, O.AsympStrictDom x 1 → O.AsympStrictDom (x′) 1 := by rfl

/-- Continuity of small derivations: if `∂𝔬 ⊆ 𝔬`, then `∂𝒪 ⊆ 𝒪` (`x ∈ O → x′ ∈ O`). -/
theorem deriv_mem_of_hasSmallDerivation [Differential K] (hsmall : O.HasSmallDerivation) {x : K}
    (hx : x ∈ O) : x′ ∈ O := by
  by_contra hx'
  have hx'0 : x′ ≠ 0 := fun h0 ↦ hx' (h0 ▸ O.zero_mem)
  let e : K := (x′)⁻¹
  have he_strict : O.AsympStrictDom e 1 := by
    rw [asympStrictDom_one_iff]
    exact Or.inr (by simpa [e] using hx')
  have he_mem : e ∈ O := O.asympDom_one_iff.mp (le_of_lt he_strict)
  have hex_strict : O.AsympStrictDom (e * x) 1 := by
    have hmul : O.AsympStrictDom (e * x) (1 * x) := by
      by_cases hx0 : x = 0
      · subst hx0; exact (hx' (by simp)).elim
      · exact (O.asympStrictDom_mul_right_iff hx0).mpr he_strict
    exact O.asympStrictDom_of_strictDom_of_dom (by simpa using hmul) (O.asympDom_one_iff.mpr hx)
  have hd_ex : O.AsympStrictDom ((e * x)′) 1 := hsmall (e * x) hex_strict
  have hd_e : O.AsympStrictDom (e′) 1 := hsmall e he_strict
  have hd_e_x : O.AsympStrictDom (e′ * x) 1 := by
    by_cases hx0 : x = 0
    · subst hx0; simp [asympStrictDom_iff_valuation_lt]
    · exact O.asympStrictDom_of_strictDom_of_dom
        (by simpa using (O.asympStrictDom_mul_right_iff hx0).mpr hd_e)
        (O.asympDom_one_iff.mpr hx)
  have hleib : (e * x)′ = x * e′ + e * x′ := by
    have h := Derivation.leibniz (Differential.deriv (R := K)) e x
    change (e * x)′ = e • x′ + x • e′ at h
    rw [h, smul_eq_mul, smul_eq_mul, add_comm]
  have hone : (1 : K) = (e * x)′ + -(e′ * x) := by
    have hex1 : e * x′ = 1 := inv_mul_cancel₀ hx'0
    rw [hleib, hex1]
    ring
  have hone_strict : O.AsympStrictDom 1 1 := by
    conv_lhs => rw [hone]
    refine O.asympStrictDom_add hd_ex ?_
    rwa [asympStrictDom_iff_valuation_lt, Valuation.map_neg]
  exact O.asympStrictDom_irrefl 1 hone_strict

/-- Dominance form of small-derivation continuity: `x ≼ 1 → x′ ≼ 1`. -/
theorem asympDom_deriv_one_of_hasSmallDerivation [Differential K] (hsmall : O.HasSmallDerivation)
    {x : K} (hx : O.AsympDom x 1) : O.AsympDom (x′) 1 :=
  O.asympDom_one_iff.mpr (O.deriv_mem_of_hasSmallDerivation hsmall (O.asympDom_one_iff.mp hx))

end Dominance

end ValuationSubring

/-! ### 2. Rosenlicht asymptotic couples -/

/-- A Rosenlicht asymptotic couple `(Γ, ψ)` on a linearly ordered additive commutative group `Γ`. -/
structure AsymptoticCouple (Γ : Type*) [AddCommGroup Γ] [LinearOrder Γ] where
  /-- Logarithmic-derivative valuation map `ψ : Γ \ {0} → Γ`. -/
  psi : {γ : Γ // γ ≠ 0} → Γ
  /-- Symmetry axiom `ψ(-γ) = ψ(γ)`. -/
  psi_neg : ∀ (γ : Γ) (hγ : γ ≠ 0), psi ⟨-γ, neg_ne_zero.mpr hγ⟩ = psi ⟨γ, hγ⟩
  /-- Ultrametric axiom `min (ψ α) (ψ β) ≤ ψ(α + β)`. -/
  psi_add_ge_min : ∀ (α β : Γ) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α + β ≠ 0),
    min (psi ⟨α, hα⟩) (psi ⟨β, hβ⟩) ≤ psi ⟨α + β, hαβ⟩
  /-- Rosenlicht bound `ψ(α) < β + ψ(β)` for all `α ≠ 0` and `β > 0`. -/
  psi_lt_add_psi_of_pos : ∀ (α β : Γ) (hα : α ≠ 0) (hβ : β ≠ 0),
    0 < β → psi ⟨α, hα⟩ < β + psi ⟨β, hβ⟩

namespace AsymptoticCouple

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]

/-- The value set `Ψ = {ψ(γ) | γ ≠ 0}` of logarithmic derivatives. -/
def psiSet (C : AsymptoticCouple Γ) : Set Γ :=
  Set.range C.psi

/-- The derivative set `(Γ^{>0})′ = {β + ψ(β) | β > 0}`. -/
def derivPosSet (C : AsymptoticCouple Γ) : Set Γ :=
  {δ : Γ | ∃ (β : Γ) (hβ : 0 < β), δ = β + C.psi ⟨β, ne_of_gt hβ⟩}

/-- `C` is of `H`-type (`H`-asymptotic couple) if `ψ` is antitone on `Γ^{>0}`. -/
def IsHType (C : AsymptoticCouple Γ) : Prop :=
  ∀ (α β : Γ) (hα : 0 < α) (hβ : 0 < β), α ≤ β → C.psi ⟨β, ne_of_gt hβ⟩ ≤ C.psi ⟨α, ne_of_gt hα⟩

/-- `γ ∈ Γ` is a gap in `C` if `Ψ < γ < (Γ^{>0})′`. -/
def HasGap (C : AsymptoticCouple Γ) (γ : Γ) : Prop :=
  (∀ p ∈ C.psiSet, p < γ) ∧ (∀ d ∈ C.derivPosSet, γ < d)

/-- `C` is grounded if `Ψ` has a largest element. -/
def IsGrounded (C : AsymptoticCouple Γ) : Prop :=
  ∃ m ∈ C.psiSet, ∀ p ∈ C.psiSet, p ≤ m

/-- `C` has asymptotic integration if every element of `Γ` has the form `α + ψ(α)` (`α ≠ 0`). -/
def HasAsymptoticIntegration (C : AsymptoticCouple Γ) : Prop :=
  ∀ γ : Γ, ∃ (α : Γ) (hα : α ≠ 0), γ = α + C.psi ⟨α, hα⟩

/-- Strict separation `Ψ < (Γ^{>0})′` in every asymptotic couple. -/
theorem psiSet_lt_derivPosSet (C : AsymptoticCouple Γ) {p d : Γ} (hp : p ∈ C.psiSet)
    (hd : d ∈ C.derivPosSet) : p < d := by
  rcases hp with ⟨⟨α, hα⟩, rfl⟩
  rcases hd with ⟨β, hβ, rfl⟩
  exact C.psi_lt_add_psi_of_pos α β hα (ne_of_gt hβ) hβ

/-- An asymptotic couple with asymptotic integration has no gap. -/
theorem not_hasGap_of_hasAsymptoticIntegration [IsOrderedAddMonoid Γ] (C : AsymptoticCouple Γ)
    (hint : C.HasAsymptoticIntegration) (γ : Γ) : ¬ C.HasGap γ := by
  rintro ⟨hlow, hhigh⟩
  obtain ⟨α, hα, rfl⟩ := hint γ
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hlt : α + C.psi ⟨α, hα⟩ < C.psi ⟨α, hα⟩ := by
      simpa using add_lt_add_right hneg (C.psi ⟨α, hα⟩)
    exact lt_irrefl _ (hlt.trans (hlow _ ⟨⟨α, hα⟩, rfl⟩))
  · exact lt_irrefl _ (hhigh _ ⟨α, hpos, rfl⟩)

/-- No asymptotic couple with asymptotic integration is grounded. -/
theorem not_isGrounded_of_hasAsymptoticIntegration [IsOrderedAddMonoid Γ]
    (C : AsymptoticCouple Γ) (hint : C.HasAsymptoticIntegration) : ¬ C.IsGrounded := by
  rintro ⟨m, hm, hmax⟩
  obtain ⟨α, hα, heq⟩ := hint m
  rcases lt_or_gt_of_ne hα with hneg | hpos
  · have hlt : α + C.psi ⟨α, hα⟩ < C.psi ⟨α, hα⟩ := by
      simpa using add_lt_add_right hneg (C.psi ⟨α, hα⟩)
    rw [← heq] at hlt
    exact not_lt_of_ge (hmax _ ⟨⟨α, hα⟩, rfl⟩) hlt
  · exact ne_of_lt (C.psiSet_lt_derivPosSet hm ⟨α, hpos, heq⟩) rfl

end AsymptoticCouple

/-! ### 3. Ordered differential fields, convex valuation subrings, and $H$-fields -/

namespace Differential

/-- The constant subring `{c ∈ R | c′ = 0}` of a commutative differential ring `R`. -/
def constantSubring (R : Type*) [CommRing R] [Differential R] : Subring R where
  carrier := {c : R | c′ = 0}
  mul_mem' {a b} ha hb := by
    change (a * b)′ = 0
    have h := Derivation.leibniz (Differential.deriv (R := R)) a b
    change (a * b)′ = a • b′ + b • a′ at h
    rw [h, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := Derivation.map_one_eq_zero (Differential.deriv (R := R))
  add_mem' {a b} ha hb := by
    change (a + b)′ = 0
    rw [map_add, ha, hb, add_zero]
  zero_mem' := map_zero (Differential.deriv (R := R))
  neg_mem' {a} ha := by
    change (-a)′ = 0
    rw [map_neg, ha, neg_zero]

@[simp]
theorem mem_constantSubring_iff {R : Type*} [CommRing R] [Differential R] {c : R} :
    c ∈ constantSubring R ↔ c′ = 0 :=
  Iff.rfl

/-- The constant subfield `{c ∈ K | c′ = 0}` of a differential field `K`. -/
def constantSubfield (K : Type*) [Field K] [Differential K] : Subfield K where
  __ := constantSubring K
  inv_mem' {a} ha := by
    by_cases ha0 : a = 0
    · subst ha0; simp
    · change (a⁻¹)′ = 0
      have h1 : (a * a⁻¹)′ = 0 := by
        rw [mul_inv_cancel₀ ha0]
        exact Derivation.map_one_eq_zero (Differential.deriv (R := K))
      have hleib := Derivation.leibniz (Differential.deriv (R := K)) a a⁻¹
      change (a * a⁻¹)′ = a • (a⁻¹)′ + a⁻¹ • a′ at hleib
      change a′ = 0 at ha
      rw [h1, ha, smul_zero, add_zero, smul_eq_mul] at hleib
      exact (mul_eq_zero.mp hleib.symm).resolve_left ha0

@[simp]
theorem mem_constantSubfield_iff {K : Type*} [Field K] [Differential K] {c : K} :
    c ∈ constantSubfield K ↔ c′ = 0 :=
  Iff.rfl

/-- The convex valuation subring `{f ∈ K | ∃ c ∈ C, |f| ≤ c}` of a linearly ordered differential
field `K` over its constant subfield `C`. -/
def convexValuationSubring (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Differential K] : ValuationSubring K where
  carrier := {f : K | ∃ c ∈ constantSubfield K, |f| ≤ c}
  mul_mem' {a b} := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦
    ⟨c₁ * c₂, (constantSubfield K).mul_mem hc₁ hc₂, by
      rw [abs_mul]
      exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)⟩
  one_mem' := ⟨1, (constantSubfield K).one_mem, by simp⟩
  add_mem' {a b} := fun ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩ ↦
    ⟨c₁ + c₂, (constantSubfield K).add_mem hc₁ hc₂, (abs_add_le a b).trans (add_le_add h₁ h₂)⟩
  zero_mem' := ⟨0, (constantSubfield K).zero_mem, by simp⟩
  neg_mem' {a} := fun ⟨c, hc, h⟩ ↦ ⟨c, hc, by rwa [abs_neg]⟩
  mem_or_inv_mem' a := by
    rcases le_or_gt |a| 1 with hle | hgt
    · exact Or.inl ⟨1, (constantSubfield K).one_mem, hle⟩
    · refine Or.inr ⟨1, (constantSubfield K).one_mem, ?_⟩
      rw [abs_inv]
      exact inv_le_one_of_one_le₀ (le_of_lt hgt)

@[simp]
theorem mem_convexValuationSubring_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Differential K] {f : K} :
    f ∈ convexValuationSubring K ↔ ∃ c ∈ constantSubfield K, |f| ≤ c :=
  Iff.rfl

/-- Characterization of infinitesimals `f ≺ 1` with respect to `convexValuationSubring K`:
`f ≺ 1` holds iff `|f| < c` for every positive constant `c ∈ constantSubfield K`. -/
theorem asympStrictDom_one_convexValuationSubring_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Differential K] {f : K} :
    (convexValuationSubring K).AsympStrictDom f 1 ↔
      ∀ c ∈ constantSubfield K, 0 < c → |f| < c := by
  rw [ValuationSubring.asympStrictDom_one_iff]
  refine ⟨fun h c hc hcpos ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | hnot
    · simpa using hcpos
    · by_contra! hge
      apply hnot
      refine ⟨c⁻¹, (constantSubfield K).inv_mem hc, ?_⟩
      rw [abs_inv]
      exact inv_anti₀ hcpos hge
  · by_cases hf0 : f = 0
    · exact Or.inl hf0
    · refine Or.inr fun ⟨B, hB_mem, hB_le⟩ ↦ ?_
      have hinv_pos : 0 < |f|⁻¹ := inv_pos.mpr (abs_pos.mpr hf0)
      rw [abs_inv] at hB_le
      have hB_pos : 0 < B := lt_of_lt_of_le hinv_pos hB_le
      have hlt : |f| < B⁻¹ := h B⁻¹ ((constantSubfield K).inv_mem hB_mem) (inv_pos.mpr hB_pos)
      have hge : B⁻¹ ≤ |f| := by
        simpa using inv_anti₀ hinv_pos hB_le
      exact not_lt_of_ge hge hlt

/-- Predicate stating that a linearly ordered differential field `K` is an $H$-field:
(H1) `f > C → f′ > 0`, and (H2) `𝒪_K = C + 𝔬_K`. -/
structure IsHField (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Differential K] : Prop where
  /-- Monotonicity on infinite elements: if `f > c` for all constants `c`, then `0 < f′`. -/
  deriv_pos_of_gt_const : ∀ f : K, (∀ c ∈ constantSubfield K, c < f) → 0 < f′
  /-- Residue decomposition: every bounded element differs from a constant by an infinitesimal. -/
  exists_const_sub_infinitesimal : ∀ f ∈ convexValuationSubring K,
    ∃ c ∈ constantSubfield K, (convexValuationSubring K).AsympStrictDom (f - c) 1

/-- Predicate stating that a linearly ordered differential field `K` is a Liouville-closed
$H$-field: an $H$-field that is real closed (positive elements are squares and odd-degree
polynomials have roots) and closed under integration and exponential integration. -/
structure IsLiouvilleClosedHField (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Differential K] : Prop extends IsHField K where
  /-- Every non-negative element in `K` has a square root in `K`. -/
  exists_sq_eq_of_nonneg : ∀ a : K, 0 ≤ a → ∃ b : K, b ^ 2 = a
  /-- Every monic polynomial of odd degree over `K` has a root in `K`. -/
  exists_root_of_odd_natDegree : ∀ P : Polynomial K, Odd P.natDegree → ∃ x : K, P.eval x = 0
  /-- Integration closure: every `a ∈ K` has an antiderivative `y′ = a`. -/
  exists_antideriv : ∀ a : K, ∃ y : K, y′ = a
  /-- Exponential integration closure: every `a ∈ K` has `y ≠ 0` with `y′ = a * y`. -/
  exists_exp_integral : ∀ a : K, ∃ y : K, y ≠ 0 ∧ y′ = a * y

namespace IsHField

section Rules

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Differential K]

/-- In any $H$-field, every positive infinitesimal `0 < ε ≺ 1` has strictly negative derivative
`ε′ < 0`. -/
theorem deriv_neg_of_pos_infinitesimal (hH : IsHField K) {ε : K} (hpos : 0 < ε)
    (hinf : (convexValuationSubring K).AsympStrictDom ε 1) : ε′ < 0 := by
  have hgt : ∀ c ∈ constantSubfield K, c < ε⁻¹ := by
    intro c hc
    rcases le_or_gt c 0 with hc0 | hcpos
    · exact lt_of_le_of_lt hc0 (inv_pos.mpr hpos)
    · have hlt := (asympStrictDom_one_convexValuationSubring_iff.mp hinf) c⁻¹
        ((constantSubfield K).inv_mem hc) (inv_pos.mpr hcpos)
      rw [abs_of_pos hpos] at hlt
      simpa using inv_strictAnti₀ hpos hlt
  have hd_inv : 0 < (ε⁻¹)′ := hH.deriv_pos_of_gt_const ε⁻¹ hgt
  have h0 : ε ≠ 0 := ne_of_gt hpos
  have h1 : (ε * ε⁻¹)′ = 0 := by
    rw [mul_inv_cancel₀ h0]
    exact Derivation.map_one_eq_zero (Differential.deriv (R := K))
  have hleib := Derivation.leibniz (Differential.deriv (R := K)) ε ε⁻¹
  change (ε * ε⁻¹)′ = ε • (ε⁻¹)′ + ε⁻¹ • ε′ at hleib
  rw [h1, smul_eq_mul, smul_eq_mul] at hleib
  have heq : ε′ = -(ε ^ 2 * (ε⁻¹)′) := by
    apply mul_left_cancel₀ (inv_ne_zero h0)
    calc
      ε⁻¹ * ε′ = -(ε * (ε⁻¹)′) := by linear_combination -hleib
      _ = ε⁻¹ * -(ε ^ 2 * (ε⁻¹)′) := by field_simp
  rw [heq, neg_lt_zero]
  exact mul_pos (sq_pos_of_pos hpos) hd_inv

omit [LinearOrder K] [IsStrictOrderedRing K] in
private lemma deriv_const_mul {c f : K} (hc : c ∈ constantSubfield K) :
    (c * f)′ = c * f′ := by
  have hleib := Derivation.leibniz (Differential.deriv (R := K)) c f
  change (c * f)′ = c • f′ + f • c′ at hleib
  change c′ = 0 at hc
  rw [hleib, hc, smul_zero, add_zero, smul_eq_mul]

/-- L'Hôpital strict dominance rule in $H$-fields: if `f ≺ g ≺ 1`, then `f′ ≺ g′`. -/
theorem asympStrictDom_deriv (hH : IsHField K) {f g : K}
    (hfg : (convexValuationSubring K).AsympStrictDom f g)
    (hg1 : (convexValuationSubring K).AsympStrictDom g 1) :
    (convexValuationSubring K).AsympStrictDom (f′) (g′) := by
  have hg0 : g ≠ 0 := fun h0 ↦ (convexValuationSubring K).not_asympStrictDom_zero_right f (h0 ▸ hfg)
  suffices hpos_case : ∀ {u v : K}, 0 < v →
      (convexValuationSubring K).AsympStrictDom u v →
      (convexValuationSubring K).AsympStrictDom v 1 →
      (convexValuationSubring K).AsympStrictDom (u′) (v′) by
    rcases lt_or_gt_of_ne hg0 with hg_neg | hg_pos
    · have hfg' : (convexValuationSubring K).AsympStrictDom f (-g) := by
        rwa [ValuationSubring.asympStrictDom_iff_valuation_lt, Valuation.map_neg]
      have hg1' : (convexValuationSubring K).AsympStrictDom (-g) 1 := by
        rwa [ValuationSubring.asympStrictDom_iff_valuation_lt, Valuation.map_neg]
      have hd := hpos_case (neg_pos.mpr hg_neg) hfg' hg1'
      rwa [map_neg, ValuationSubring.asympStrictDom_iff_valuation_lt, Valuation.map_neg] at hd
    · exact hpos_case hg_pos hfg hg1
  intro u v hv_pos huv hv1
  have hv0 : v ≠ 0 := ne_of_gt hv_pos
  have hv'_neg : v′ < 0 := hH.deriv_neg_of_pos_infinitesimal hv_pos hv1
  have hv'0 : v′ ≠ 0 := ne_of_lt hv'_neg
  have hdiv_strict : (convexValuationSubring K).AsympStrictDom (u / v) 1 := by
    have hmul := ((convexValuationSubring K).asympStrictDom_mul_right_iff (inv_ne_zero hv0)).mpr huv
    simpa [div_eq_mul_inv, mul_inv_cancel₀ hv0] using hmul
  suffices hquot : (convexValuationSubring K).AsympStrictDom (u′ / v′) 1 by
    have hmul := ((convexValuationSubring K).asympStrictDom_mul_right_iff hv'0).mpr hquot
    simpa [div_mul_cancel₀ _ hv'0] using hmul
  rw [asympStrictDom_one_convexValuationSubring_iff]
  intro M hM hM_pos
  have huv_lt : |u / v| < M :=
    (asympStrictDom_one_convexValuationSubring_iff.mp hdiv_strict) M hM hM_pos
  rw [abs_div, abs_of_pos hv_pos, div_lt_iff₀ hv_pos] at huv_lt
  have hMv_inf : (convexValuationSubring K).AsympStrictDom (M * v) 1 := by
    rw [asympStrictDom_one_convexValuationSubring_iff]
    intro c hc hc_pos
    have hv_lt : |v| < c / M := (asympStrictDom_one_convexValuationSubring_iff.mp hv1) (c / M)
      ((constantSubfield K).div_mem hc hM) (div_pos hc_pos hM_pos)
    rw [abs_mul, abs_of_pos hM_pos]
    exact (lt_div_iff₀' hM_pos).mp hv_lt
  have hu_inf : (convexValuationSubring K).AsympStrictDom u 1 :=
    (convexValuationSubring K).asympStrictDom_trans huv hv1
  have hminus_pos : 0 < M * v - u := sub_pos.mpr ((abs_lt.mp huv_lt).2)
  have hplus_pos : 0 < M * v + u := by linarith [(abs_lt.mp huv_lt).1]
  have hminus_inf : (convexValuationSubring K).AsympStrictDom (M * v - u) 1 := by
    rw [sub_eq_add_neg]
    refine (convexValuationSubring K).asympStrictDom_add hMv_inf ?_
    rwa [ValuationSubring.asympStrictDom_iff_valuation_lt, Valuation.map_neg]
  have hplus_inf : (convexValuationSubring K).AsympStrictDom (M * v + u) 1 :=
    (convexValuationSubring K).asympStrictDom_add hMv_inf hu_inf
  have hd_minus : (M * v - u)′ < 0 := hH.deriv_neg_of_pos_infinitesimal hminus_pos hminus_inf
  have hd_plus : (M * v + u)′ < 0 := hH.deriv_neg_of_pos_infinitesimal hplus_pos hplus_inf
  rw [map_sub, deriv_const_mul hM] at hd_minus
  rw [map_add, deriv_const_mul hM] at hd_plus
  rw [abs_div, abs_of_neg hv'_neg, div_lt_iff₀ (neg_pos.mpr hv'_neg), abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- L'Hôpital dominance rule in $H$-fields: if `f ≼ g ≺ 1`, then `f′ ≼ g′`. -/
theorem asympDom_deriv (hH : IsHField K) {f g : K}
    (hfg : (convexValuationSubring K).AsympDom f g)
    (hg1 : (convexValuationSubring K).AsympStrictDom g 1) :
    (convexValuationSubring K).AsympDom (f′) (g′) := by
  by_cases hg0 : g = 0
  · subst hg0
    obtain rfl : f = 0 := (convexValuationSubring K).asympDom_zero_right_iff.mp hfg
    simp
  · have hmem : f / g ∈ convexValuationSubring K :=
      ((convexValuationSubring K).asympDom_iff_div_mem hg0).mp hfg
    obtain ⟨c, hc, hε⟩ := hH.exists_const_sub_infinitesimal (f / g) hmem
    let h : K := (f / g - c) * g
    have hf_eq : f = c * g + h := by simp [h, sub_mul, div_mul_cancel₀ _ hg0]
    have hh_strict : (convexValuationSubring K).AsympStrictDom h g := by
      simpa [h] using ((convexValuationSubring K).asympStrictDom_mul_right_iff hg0).mpr hε
    have hh'_strict : (convexValuationSubring K).AsympStrictDom (h′) (g′) :=
      hH.asympStrictDom_deriv hh_strict hg1
    have hcg'_dom : (convexValuationSubring K).AsympDom ((c * g)′) (g′) := by
      rw [deriv_const_mul hc]
      have hc_dom : (convexValuationSubring K).AsympDom c 1 :=
        (convexValuationSubring K).asympDom_one_iff.mpr ⟨|c|, ?_, le_rfl⟩
      · simpa using (convexValuationSubring K).asympDom_mul_right hc_dom (g′)
      · rcases le_total c 0 with hle | hge
        · rw [abs_of_nonpos hle]; exact (constantSubfield K).neg_mem hc
        · rwa [abs_of_nonneg hge]
    rw [hf_eq, map_add]
    exact (convexValuationSubring K).asympDom_add hcg'_dom (le_of_lt hh'_strict)

/-- Every $H$-field containing an infinite element `x > C` with `x′ = 1` has small derivation
(`ε ≺ 1 → ε′ ≺ 1`). -/
theorem hasSmallDerivation_of_exists_gt_const_deriv_one (hH : IsHField K) {x : K}
    (hx_gt : ∀ c ∈ constantSubfield K, c < x) (hx' : x′ = 1) :
    (convexValuationSubring K).HasSmallDerivation := by
  intro ε hε
  by_cases hε0 : ε = 0
  · subst hε0; simp [ValuationSubring.asympStrictDom_iff_valuation_lt]
  · suffices hpos_case : ∀ {u : K}, 0 < u → (convexValuationSubring K).AsympStrictDom u 1 →
        (convexValuationSubring K).AsympStrictDom (u′) 1 by
      rcases lt_or_gt_of_ne hε0 with hneg | hpos
      · have h1 := hpos_case (neg_pos.mpr hneg) (by
          rwa [ValuationSubring.asympStrictDom_iff_valuation_lt, Valuation.map_neg])
        rwa [map_neg, ValuationSubring.asympStrictDom_iff_valuation_lt, Valuation.map_neg] at h1
      · exact hpos_case hpos hε
    intro u hu_pos hu_inf
    have hu'_neg : u′ < 0 := hH.deriv_neg_of_pos_infinitesimal hu_pos hu_inf
    by_contra hnot
    rw [ValuationSubring.asympStrictDom_one_iff, not_or] at hnot
    have hmem : (u′)⁻¹ ∈ convexValuationSubring K := not_not.mp hnot.2
    obtain ⟨B, hB_mem, hB_le⟩ := hmem
    have hinv_pos : 0 < |(u′)⁻¹| := abs_pos.mpr (inv_ne_zero (ne_of_lt hu'_neg))
    have hB_pos : 0 < B := lt_of_lt_of_le hinv_pos hB_le
    rw [abs_inv, abs_of_neg hu'_neg] at hB_le
    have h2Bu' : 2 * B * u′ ≤ -2 := by
      have h1 : 1 ≤ B * (-u′) := (inv_le_iff_one_le_mul₀ (neg_pos.mpr hu'_neg)).mp hB_le
      linarith
    have h2_mem : (2 : K) ∈ constantSubfield K := by
      rw [← one_add_one_eq_two]
      exact (constantSubfield K).add_mem (constantSubfield K).one_mem (constantSubfield K).one_mem
    have h2B_mem : 2 * B ∈ constantSubfield K := (constantSubfield K).mul_mem h2_mem hB_mem
    let y : K := x + (2 * B) * u
    have hy_gt : ∀ c ∈ constantSubfield K, c < y := by
      intro c hc
      have hu_small : |u| < (2 * B)⁻¹ :=
        (asympStrictDom_one_convexValuationSubring_iff.mp hu_inf) (2 * B)⁻¹
          ((constantSubfield K).inv_mem h2B_mem) (inv_pos.mpr (by linarith))
      rw [abs_of_pos hu_pos] at hu_small
      have hprod_lt : (2 * B) * u < 1 := by
        have := mul_lt_mul_of_pos_left hu_small (by linarith : 0 < 2 * B)
        rwa [mul_inv_cancel₀ (by linarith)] at this
      have hx_c1 : c + 1 < x := hx_gt (c + 1)
        ((constantSubfield K).add_mem hc (constantSubfield K).one_mem)
      have hprod_pos : 0 < (2 * B) * u := mul_pos (by linarith) hu_pos
      dsimp only [y]
      linarith
    have hy'_pos : 0 < y′ := hH.deriv_pos_of_gt_const y hy_gt
    have hy'_eq : y′ = 1 + 2 * B * u′ := by
      dsimp only [y]
      rw [map_add, hx', deriv_const_mul h2B_mem]
    linarith

/-- In any $H$-field containing `x > C` with `x′ = 1`, `f ≼ 1` implies `f′ ≺ 1`. -/
theorem asympStrictDom_deriv_of_asympDom_one (hH : IsHField K) {x : K}
    (hx_gt : ∀ c ∈ constantSubfield K, c < x) (hx' : x′ = 1) {f : K}
    (hf : (convexValuationSubring K).AsympDom f 1) :
    (convexValuationSubring K).AsympStrictDom (f′) 1 := by
  have hsmall := hH.hasSmallDerivation_of_exists_gt_const_deriv_one hx_gt hx'
  obtain ⟨c, hc, hε⟩ := hH.exists_const_sub_infinitesimal f
    ((convexValuationSubring K).asympDom_one_iff.mp hf)
  have hf_eq : f = c + (f - c) := by ring
  have hc'0 : c′ = 0 := hc
  rw [hf_eq, map_add, hc'0, zero_add]
  exact hsmall (f - c) hε

private lemma deriv_pow_of_deriv_one {x : K} (hx' : x′ = 1) :
    ∀ m : ℕ, (x ^ (m + 1))′ = (m + 1 : K) * x ^ m
  | 0 => by simp [hx']
  | m + 1 => by
    have ih := deriv_pow_of_deriv_one hx' m
    have hpow : x ^ (m + 2) = x ^ (m + 1) * x := pow_succ x (m + 1)
    have hleib := Derivation.leibniz (Differential.deriv (R := K)) (x ^ (m + 1)) x
    change (x ^ (m + 1) * x)′ = x ^ (m + 1) • x′ + x • (x ^ (m + 1))′ at hleib
    rw [hpow, hleib, hx', ih, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

/-- Super-polynomial growth of nonzero solutions of `f′ = f` in any $H$-field containing `x > C`
with `x′ = 1`: for every `n : ℕ`, `x ^ n ≺ f`. -/
theorem pow_asympStrictDom_of_deriv_eq_self (hH : IsHField K) {x : K}
    (hx_gt : ∀ c ∈ constantSubfield K, c < x) (hx' : x′ = 1) {f : K} (hf' : f′ = f)
    (hf0 : f ≠ 0) (n : ℕ) :
    (convexValuationSubring K).AsympStrictDom (x ^ n) f := by
  have hx_pos : 0 < x := hx_gt 0 (constantSubfield K).zero_mem
  have hx0 : x ≠ 0 := ne_of_gt hx_pos
  have hx_gt_one : 1 < x := hx_gt 1 (constantSubfield K).one_mem
  have hpow_strict : (convexValuationSubring K).AsympStrictDom (x ^ n) (x ^ (n + 1)) := by
    have hinv_inf : (convexValuationSubring K).AsympStrictDom x⁻¹ 1 := by
      rw [asympStrictDom_one_convexValuationSubring_iff]
      intro c hc hc_pos
      have hx_c : c⁻¹ < x := hx_gt c⁻¹ ((constantSubfield K).inv_mem hc)
      rw [abs_of_pos (inv_pos.mpr hx_pos)]
      simpa using inv_strictAnti₀ (inv_pos.mpr hc_pos) hx_c
    have hmul := ((convexValuationSubring K).asympStrictDom_mul_right_iff
      (pow_ne_zero (n + 1) hx0)).mpr hinv_inf
    have hsimp : x⁻¹ * x ^ (n + 1) = x ^ n := by rw [pow_succ', inv_mul_cancel_left₀ hx0]
    simpa [hsimp] using hmul
  suffices hsucc : (convexValuationSubring K).AsympStrictDom (x ^ (n + 1)) f from
    (convexValuationSubring K).asympStrictDom_trans hpow_strict hsucc
  suffices hpos_f : ∀ {g : K}, 0 < g → g′ = g →
      (convexValuationSubring K).AsympStrictDom (x ^ (n + 1)) g by
    rcases lt_or_gt_of_ne hf0 with hneg | hpos
    · have h1 := hpos_f (neg_pos.mpr hneg) (by rw [map_neg, hf'])
      rwa [ValuationSubring.asympStrictDom_iff_valuation_lt, Valuation.map_neg] at h1
    · exact hpos_f hpos hf'
  intro g hg_pos hg'
  by_contra hnot
  have hu_dom : (convexValuationSubring K).AsympDom (g / x ^ (n + 1)) 1 := by
    have hd : ¬ (convexValuationSubring K).valuation (x ^ (n + 1)) <
        (convexValuationSubring K).valuation g := hnot
    have hle : (convexValuationSubring K).valuation g ≤
        (convexValuationSubring K).valuation (x ^ (n + 1)) := not_lt.mp hd
    exact (convexValuationSubring K).asympDom_one_iff.mpr
      (((convexValuationSubring K).asympDom_iff_div_mem (pow_ne_zero (n + 1) hx0)).mp hle)
  let u : K := g / x ^ (n + 1)
  have hu_pos : 0 < u := div_pos hg_pos (pow_pos hx_pos (n + 1))
  have hu'_strict : (convexValuationSubring K).AsympStrictDom (u′) 1 :=
    hH.asympStrictDom_deriv_of_asympDom_one hx_gt hx' hu_dom
  have hu_mul : u * x ^ (n + 1) = g := div_mul_cancel₀ g (pow_ne_zero (n + 1) hx0)
  have hleib := Derivation.leibniz (Differential.deriv (R := K)) u (x ^ (n + 1))
  change (u * x ^ (n + 1))′ = u • (x ^ (n + 1))′ + x ^ (n + 1) • u′ at hleib
  rw [hu_mul, hg', deriv_pow_of_deriv_one hx' n, smul_eq_mul, smul_eq_mul] at hleib
  have hu'_eq : u′ = u * (1 - (n + 1 : K) * x⁻¹) := by
    apply mul_left_cancel₀ (pow_ne_zero (n + 1) hx0)
    calc
      x ^ (n + 1) * u′ = g - u * ((n + 1 : K) * x ^ n) := by linear_combination -hleib
      _ = u * x ^ (n + 1) - u * ((n + 1 : K) * x ^ n) := by rw [hu_mul]
      _ = x ^ (n + 1) * (u * (1 - (n + 1 : K) * x⁻¹)) := by
          rw [pow_succ x n]
          field_simp
  have hnat_const : (2 * (n + 1) : K) ∈ constantSubfield K := by
    have hnat : ∀ k : ℕ, (k : K) ∈ constantSubfield K := fun k ↦ by
      induction k with
      | zero => rw [Nat.cast_zero]; exact (constantSubfield K).zero_mem
      | succ m ih =>
        rw [Nat.cast_succ]
        exact (constantSubfield K).add_mem ih (constantSubfield K).one_mem
    simpa [Nat.cast_mul] using hnat (2 * (n + 1))
  have hx_big : (2 * (n + 1) : K) < x := hx_gt _ hnat_const
  have hfac_gt_half : (2 : K)⁻¹ < 1 - (n + 1 : K) * x⁻¹ := by
    have hmul_lt : (n + 1 : K) * x⁻¹ < (2 : K)⁻¹ := by
      rw [← div_eq_mul_inv, div_lt_iff₀ hx_pos]
      have : (2 : K)⁻¹ * x = x / 2 := by ring
      linarith
    linarith
  have hfac_pos : 0 < 1 - (n + 1 : K) * x⁻¹ := lt_trans (by norm_num) hfac_gt_half
  have hu'_pos : 0 < u′ := by rw [hu'_eq]; exact mul_pos hu_pos hfac_pos
  have hu_inf : (convexValuationSubring K).AsympStrictDom u 1 := by
    rw [asympStrictDom_one_convexValuationSubring_iff]
    intro c hc hc_pos
    have h2_mem : (2 : K) ∈ constantSubfield K := by
      rw [← one_add_one_eq_two]
      exact (constantSubfield K).add_mem (constantSubfield K).one_mem (constantSubfield K).one_mem
    have hc2_mem : c / 2 ∈ constantSubfield K := (constantSubfield K).div_mem hc h2_mem
    have hu'_lt : |u′| < c / 2 :=
      (asympStrictDom_one_convexValuationSubring_iff.mp hu'_strict) (c / 2) hc2_mem (by linarith)
    rw [abs_of_pos hu'_pos, hu'_eq] at hu'_lt
    rw [abs_of_pos hu_pos]
    have hhalf : u * (2 : K)⁻¹ < u * (1 - (n + 1 : K) * x⁻¹) :=
      mul_lt_mul_of_pos_left hfac_gt_half hu_pos
    linarith
  exact not_lt_of_gt hu'_pos (hH.deriv_neg_of_pos_infinitesimal hu_pos hu_inf)

end Rules

end IsHField

end Differential

/-! ### 4. First-order languages of ordered and valued differential rings -/

namespace FirstOrder

/-- Function symbols `{0, 1, -, ∂, +, *}` of differential rings. -/
inductive DiffRingFunc : ℕ → Type
  /-- Constant `0`. -/
  | zero : DiffRingFunc 0
  /-- Constant `1`. -/
  | one : DiffRingFunc 0
  /-- Unary negation `-`. -/
  | neg : DiffRingFunc 1
  /-- Unary derivation `∂`. -/
  | deriv : DiffRingFunc 1
  /-- Binary addition `+`. -/
  | add : DiffRingFunc 2
  /-- Binary multiplication `*`. -/
  | mul : DiffRingFunc 2
  deriving DecidableEq

/-- Binary relation symbol `≤` of ordered rings. -/
inductive OrderedRingRel : ℕ → Type
  /-- Binary order relation `≤`. -/
  | le : OrderedRingRel 2
  deriving DecidableEq

/-- Binary relation symbols `{≤, ≼}` of ordered valued differential rings. -/
inductive ValuedOrderedRingRel : ℕ → Type
  /-- Binary order relation `≤`. -/
  | le : ValuedOrderedRingRel 2
  /-- Binary asymptotic dominance relation `≼`. -/
  | asympDom : ValuedOrderedRingRel 2
  deriving DecidableEq

/-- The first-order language `ℒ_ODF = {0, 1, -, ∂, +, *, ≤}` of ordered differential rings. -/
abbrev Language.orderedDiffRing : Language where
  Functions := DiffRingFunc
  Relations := OrderedRingRel

/-- The first-order language `ℒ_OVDR = {0, 1, -, ∂, +, *, ≤, ≼}` of ordered valued differential
rings. -/
abbrev Language.orderedValuedDiffRing : Language where
  Functions := DiffRingFunc
  Relations := ValuedOrderedRingRel

/-- Canonical `Language.orderedDiffRing`-structure on an ordered differential ring `R`. -/
@[instance_reducible]
def structureOfOrderedDiffField (R : Type*) [CommRing R] [Preorder R] [Differential R] :
    Language.orderedDiffRing.Structure R where
  funMap := fun {n} f v =>
    match n, f with
    | _, .zero => 0
    | _, .one => 1
    | _, .neg => -(v 0)
    | _, .deriv => (v 0)′
    | _, .add => v 0 + v 1
    | _, .mul => v 0 * v 1
  RelMap := fun {n} r v =>
    match n, r with
    | _, .le => v 0 ≤ v 1

/-- Canonical `Language.orderedValuedDiffRing`-structure on an ordered differential field `K`
equipped with a valuation subring `O`. -/
@[instance_reducible]
def structureOfOrderedValuedDiffField (K : Type*) [Field K] [Preorder K] [Differential K]
    (O : ValuationSubring K) : Language.orderedValuedDiffRing.Structure K where
  funMap := fun {n} f v =>
    match n, f with
    | _, .zero => 0
    | _, .one => 1
    | _, .neg => -(v 0)
    | _, .deriv => (v 0)′
    | _, .add => v 0 + v 1
    | _, .mul => v 0 * v 1
  RelMap := fun {n} r v =>
    match n, r with
    | _, .le => v 0 ≤ v 1
    | _, .asympDom => O.AsympDom (v 0) (v 1)

/-- Any injective ring homomorphism between ordered valued differential fields commuting with `∂`
and preserving/reflecting `≤` and `≼` defines a `Language.orderedValuedDiffRing`-embedding. -/
def embeddingOfOrderedValuedDiffHom {K₁ K₂ : Type*} [Field K₁] [Preorder K₁] [Differential K₁]
    [Field K₂] [Preorder K₂] [Differential K₂] (O₁ : ValuationSubring K₁)
    (O₂ : ValuationSubring K₂) (ι : K₁ →+* K₂) (hι_inj : Function.Injective ι)
    (hderiv : ∀ x : K₁, ι (x′) = (ι x)′) (hle : ∀ x y : K₁, ι x ≤ ι y ↔ x ≤ y)
    (hdom : ∀ x y : K₁, O₂.AsympDom (ι x) (ι y) ↔ O₁.AsympDom x y) :
    @Language.Embedding Language.orderedValuedDiffRing K₁ K₂
      (structureOfOrderedValuedDiffField K₁ O₁) (structureOfOrderedValuedDiffField K₂ O₂) := by
  let _ : Language.orderedValuedDiffRing.Structure K₁ := structureOfOrderedValuedDiffField K₁ O₁
  let _ : Language.orderedValuedDiffRing.Structure K₂ := structureOfOrderedValuedDiffField K₂ O₂
  exact
    { toFun := ι
      inj' := hι_inj
      map_fun' := fun {n} f v ↦ by
        cases f with
        | zero => exact map_zero ι
        | one => exact map_one ι
        | neg => exact map_neg ι (v 0)
        | deriv => exact hderiv (v 0)
        | add => exact map_add ι (v 0) (v 1)
        | mul => exact map_mul ι (v 0) (v 1)
      map_rel' := fun {n} r v ↦ by
        cases r with
        | le => exact hle (v 0) (v 1)
        | asympDom => exact hdom (v 0) (v 1) }

end FirstOrder
