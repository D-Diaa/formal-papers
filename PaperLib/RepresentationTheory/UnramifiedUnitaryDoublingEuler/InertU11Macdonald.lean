module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.UnramifiedUnitaryDoublingEuler.SphericalMatrixCoeff

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Basic
import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Inert $U(1, 1)(E/F)$ Iwasawa Decomposition, Hecke Action, and Macdonald Formula

This module establishes the Borel Iwasawa decomposition, compact open subgroup structure,
explicit Hecke action on the normalized unramified principal series vector, and the exact
Macdonald spherical matrix-coefficient formula for $U(1, 1)(E/F)$ over an unramified quadratic
extension $E/F$ of non-Archimedean local fields (valid in all residue characteristics, including
$2$), proved unconditionally from standard Lean axioms:

1. **Borel subgroup and Iwasawa decomposition**: constructs `UnitaryDoubling.inertU11Borel`,
   diagonal character `UnitaryDoubling.inertU11BorelDiagHom`, and proves
   `UnitaryDoubling.exists_inertU11_borel_iwasawa` ($U(J_2) = B_2 \cdot K_2$).
2. **Topological and smooth-representation bridge**: proves `inertU11OpenCompact` is a compact
   open subgroup (`isCompact_inertU11OpenCompact`) and lifts the normalized spherical vector
   `inertU11SphericalVec` to `smoothRep`, constructing a normalized $K_2$-invariant smooth dual
   functional via `exists_sphericalDual_of_invariants_linearMap`.
3. **Explicit Hecke action and Macdonald formula**: evaluates $T_{g_k} f_\alpha^0$ via the
   exact double-coset decomposition (`SphericalMatrixCoeff`) and ideal filtration on
   $\mathcal{O}_F / \mathfrak{m}_F^{2k-1}$, proving `inertU11_macdonald_formula` and
   `inertU11_macdonald_closed_form`, plus a dyadic $p = 2$ non-vacuity witness over
   $\mathbb{Q}_2(\sqrt{5})/\mathbb{Q}_2$.
-/

public section

open Matrix ValuativeRel IsNonarchimedeanLocalField
open UnitarySimilitude PaperLib.UnitarySiegelEisenstein Representation

namespace UnitaryDoubling

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> [left; right] <;> rfl

private lemma normalizedValuation_eq_one_of_mem_integer {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (x : Kˣ) (hx1 : (x : K) ∈ 𝒪[K])
    (hx2 : ((x⁻¹ : Kˣ) : K) ∈ 𝒪[K]) : TauCeti.normalizedValuation K x = 1 := by
  rw [TauCeti.normalizedValuation_eq_one_iff]
  let u : 𝒪[K]ˣ := ⟨⟨x, hx1⟩, ⟨(x⁻¹ : Kˣ), hx2⟩, Subtype.ext x.mul_inv, Subtype.ext x.inv_mul⟩
  exact (Valuation.integer.integers (valuation K)).one_of_isUnit u.isUnit

/-! ### Section 1: Inert $U(1, 1)$ Borel Subgroup, Iwasawa Decomposition, and Spherical Vector -/

section InertU11Borel

/-- Upper-triangular Borel subgroup $B_2 \le U(J_2)$ where $J_2 = \begin{pmatrix} 0 & 1 \\
-1 & 0 \end{pmatrix}$. -/
def inertU11Borel (E : Type*) [Field E] [StarRing E] :
    Subgroup (U (canonicalInertSkewForm 2 E 1).val) where
  carrier := {b | b.1.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1.val * b.1.val) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  inv_mem' {b} hb := by
    change b.1.val 1 0 = 0 at hb
    change (b⁻¹).1.val 1 0 = 0
    rw [inertU11_inv_val b]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hb, star_zero, neg_zero]

@[simp, grind =] theorem mem_inertU11Borel_iff {E : Type*} [Field E] [StarRing E]
    (b : U (canonicalInertSkewForm 2 E 1).val) :
    b ∈ inertU11Borel E ↔ b.1.val 1 0 = 0 := by rfl

/-- In `inertU11Borel E`, the diagonal entries satisfy $a d^\star = 1$. -/
theorem inertU11Borel_diag_mul_star {E : Type*} [Field E] [StarRing E]
    (b : inertU11Borel E) :
    b.1.1.val 0 0 * star (b.1.1.val 1 1) = 1 := by
  have hrel := inertU11_entry_relations b.1
  have hb10 : b.1.1.val 1 0 = 0 := (mem_inertU11Borel_iff b.1).mp b.2
  have h00 := hrel.1
  rw [hb10, star_zero, mul_zero, sub_zero] at h00
  exact h00

/-- Every element of `inertU11Borel E` has nonzero upper-left entry. -/
theorem inertU11Borel_diag_ne_zero {E : Type*} [Field E] [StarRing E]
    (b : inertU11Borel E) : b.1.1.val 0 0 ≠ 0 := by
  intro h
  have h1 := inertU11Borel_diag_mul_star b
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- Diagonal character `b ↦ b_{0, 0}` on the upper-triangular Borel $B_2 \le U(J_2)$. -/
def inertU11BorelDiagHom (E : Type*) [Field E] [StarRing E] :
    inertU11Borel E →* Eˣ where
  toFun b := Units.mk0 (b.1.1.val 0 0) (inertU11Borel_diag_ne_zero b)
  map_one' := Units.ext rfl
  map_mul' a b := Units.ext <| by
    change (a.1.1.val * b.1.1.val) 0 0 = a.1.1.val 0 0 * b.1.1.val 0 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, (mem_inertU11Borel_iff b.1).mp b.2, mul_zero, add_zero]

@[simp, grind =] theorem inertU11BorelDiagHom_coe {E : Type*} [Field E] [StarRing E]
    (b : inertU11Borel E) :
    (inertU11BorelDiagHom E b : E) = b.1.1.val 0 0 := by rfl

/-- **Borel Iwasawa decomposition** $U(J_2) = B_2 \cdot K_2$ for $U(1, 1)(E/F)$ over an
unramified quadratic extension $E/F$ (valid in all residue characteristics, including $2$). -/
theorem exists_inertU11_borel_iwasawa {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    (g : U (canonicalInertSkewForm 2 E 1).val) :
    ∃ b ∈ inertU11Borel E, ∃ k ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val,
      g = b * k := by
  have hrel := inertU11_entry_relations g
  set c : E := g.1.val 1 0
  set d : E := g.1.val 1 1
  by_cases hd0 : d = 0
  · let k₀ := inertU11Weyl E
    have hk₀ : k₀ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
      inertU11Weyl_mem_compact E
    refine ⟨g * k₀, ?_, k₀⁻¹, (inertUnitaryCompact _).inv_mem hk₀, (mul_inv_cancel_right g k₀).symm⟩
    rw [mem_inertU11Borel_iff]
    change (g.1.val * k₀.1.val) 1 0 = 0
    rw [inertU11Weyl_coe, Matrix.mul_apply, Fin.sum_univ_two]
    simp [d, hd0]
  · have hcd_star : star c * d = star d * c := by
      have hcd : c * star d = d * star c := hrel.2.2.2.1
      have := congrArg star hcd
      rw [star_mul, star_mul, star_star, star_star] at this
      calc star c * d = d * star c := mul_comm _ _
        _ = c * star d := this
        _ = star d * c := mul_comm _ _
    by_cases hmem : c * d⁻¹ ∈ 𝒪[E]
    · have hstar_ratio : star (c * d⁻¹) = c * d⁻¹ := by
        rw [star_mul, star_inv₀]
        have hsd : star d ≠ 0 := fun hs ↦ hd0 (by simpa using congrArg star hs)
        apply mul_right_cancel₀ (mul_ne_zero hsd hd0)
        calc ((star d)⁻¹ * star c) * (star d * d)
            = ((star d)⁻¹ * star d) * (star c * d) := by ring
          _ = 1 * (star d * c) := by rw [inv_mul_cancel₀ hsd, hcd_star]
          _ = (c * d⁻¹) * (star d * d) := by
              rw [one_mul]
              calc star d * c = c * star d * (d⁻¹ * d) := by
                    rw [inv_mul_cancel₀ hd0, mul_one, mul_comm]
                _ = (c * d⁻¹) * (star d * d) := by ring
      obtain ⟨t, ht⟩ := exists_eq_algebraMap_of_gal_eq σ hσ (by rwa [← hstar])
      have ht_int : t ∈ 𝒪[F] := (algebraMap_mem_integerRing_iff t).mp (ht ▸ hmem)
      let w := inertU11Weyl E
      let k₀ : U (canonicalInertSkewForm 2 E 1).val := w * inertU11Unipotent σ hstar t * w⁻¹
      have hw : w ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
        inertU11Weyl_mem_compact E
      have hk₀ : k₀ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
        (inertUnitaryCompact _).mul_mem
          ((inertUnitaryCompact _).mul_mem hw (inertU11Unipotent_mem_compact σ hstar ht_int))
          ((inertUnitaryCompact _).inv_mem hw)
      have hw_inv : (w⁻¹).1.val = !![0, (-1 : E); 1, 0] := by
        rw [inertU11_inv_val w, inertU11Weyl_coe]
        ext i j; rcases fin2_cases i with rfl | rfl <;>
          rcases fin2_cases j with rfl | rfl <;> simp [star_zero, star_one]
      have hk₀_coe : k₀.1.val = !![1, 0; -(algebraMap F E t), 1] := by
        change (w.1.val * (inertU11Unipotent σ hstar t).1.val) * (w⁻¹).1.val = _
        rw [inertU11Weyl_coe, inertU11Unipotent_coe, hw_inv]
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Matrix.of_apply]
      refine ⟨g * k₀, ?_, k₀⁻¹, (inertUnitaryCompact _).inv_mem hk₀,
        (mul_inv_cancel_right g k₀).symm⟩
      rw [mem_inertU11Borel_iff]
      change (g.1.val * k₀.1.val) 1 0 = 0
      rw [hk₀_coe, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg]
      change c + -(d * algebraMap F E t) = 0
      rw [ht, mul_comm d, mul_assoc, inv_mul_cancel₀ hd0, mul_one, add_neg_cancel]
    · have hc0 : c ≠ 0 := by
        intro hc
        apply hmem
        rw [hc, zero_mul]
        exact (𝒪[E]).zero_mem
      have hgt : 1 < valuation E (c * d⁻¹) := by
        rw [Valuation.mem_integer_iff] at hmem
        exact lt_of_not_ge hmem
      have hdc_int : -(d * c⁻¹) ∈ 𝒪[E] := by
        apply (𝒪[E]).neg_mem
        rw [Valuation.mem_integer_iff]
        have hinv : (c * d⁻¹)⁻¹ = d * c⁻¹ := by
          rw [_root_.mul_inv_rev, inv_inv, mul_comm]
        rw [← hinv, map_inv₀]
        exact (inv_lt_one_of_one_lt₀ hgt).le
      have hstar_ratio : star (-(d * c⁻¹)) = -(d * c⁻¹) := by
        rw [star_neg, star_mul, star_inv₀]
        congr 1
        have hsc : star c ≠ 0 := fun hs ↦ hc0 (by simpa using congrArg star hs)
        apply mul_right_cancel₀ (mul_ne_zero hsc hc0)
        calc ((star c)⁻¹ * star d) * (star c * c)
            = ((star c)⁻¹ * star c) * (star d * c) := by ring
          _ = 1 * (star c * d) := by rw [inv_mul_cancel₀ hsc, ← hcd_star]
          _ = (d * c⁻¹) * (star c * c) := by
              rw [one_mul]
              calc star c * d = d * star c * (c⁻¹ * c) := by
                    rw [inv_mul_cancel₀ hc0, mul_one, mul_comm]
                _ = (d * c⁻¹) * (star c * c) := by ring
      obtain ⟨t, ht⟩ := exists_eq_algebraMap_of_gal_eq σ hσ (by rwa [← hstar])
      have ht_int : t ∈ 𝒪[F] := (algebraMap_mem_integerRing_iff t).mp (ht ▸ hdc_int)
      let k₀ : U (canonicalInertSkewForm 2 E 1).val :=
        inertU11Unipotent σ hstar t * inertU11Weyl E
      have hk₀ : k₀ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
        (inertUnitaryCompact _).mul_mem
          (inertU11Unipotent_mem_compact σ hstar ht_int) (inertU11Weyl_mem_compact E)
      have hk₀_coe : k₀.1.val = !![-(algebraMap F E t), 1; -1, 0] := by
        change (inertU11Unipotent σ hstar t).1.val * (inertU11Weyl E).1.val = _
        rw [inertU11Unipotent_coe, inertU11Weyl_coe]
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
          simp [Matrix.of_apply]
      refine ⟨g * k₀, ?_, k₀⁻¹, (inertUnitaryCompact _).inv_mem hk₀,
        (mul_inv_cancel_right g k₀).symm⟩
      rw [mem_inertU11Borel_iff]
      change (g.1.val * k₀.1.val) 1 0 = 0
      rw [hk₀_coe, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one]
      change -(c * algebraMap F E t) + -d = 0
      rw [ht, mul_neg, neg_neg, mul_comm c, mul_assoc, inv_mul_cancel₀ hc0, mul_one, add_neg_cancel]

/-- Unramified Borel character $\chi_\alpha(\mathrm{diag}(a, a^{\star-1})) = \alpha^{v_E(a)}$. -/
noncomputable def inertU11BorelChar (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] (α : ℂˣ) : Eˣ →* ℂˣ where
  toFun x := α ^ Multiplicative.toAdd (TauCeti.normalizedValuation E x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, toAdd_mul, _root_.zpow_add]

@[simp, grind =] theorem inertU11BorelChar_apply (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (α : ℂˣ) (x : Eˣ) :
    (inertU11BorelChar E α x : ℂ) =
      (α : ℂ) ^ Multiplicative.toAdd (TauCeti.normalizedValuation E x) := by
  change ((α ^ Multiplicative.toAdd (TauCeti.normalizedValuation E x) : ℂˣ) : ℂ) = _
  rw [Units.val_zpow_eq_zpow_val]

/-- Square-root modulus character $\delta_{B_2}^{1/2}(\mathrm{diag}(a, a^{\star-1})) =
|N_{E/F}(a)|_F^{1/2} = q_F^{-v_E(a)}$ in $\mathbb{C}^\times$. -/
noncomputable def inertU11BorelModulus (F E : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] : Eˣ →* ℂˣ where
  toFun x := Units.mk0
    ((Nat.card 𝓀[F] : ℂ) ^ (-Multiplicative.toAdd (TauCeti.normalizedValuation E x)))
    (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'))
  map_one' := Units.ext <| by simp
  map_mul' x y := Units.ext <| by
    have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
    simp only [Units.val_mul, Units.val_mk0, map_mul, toAdd_mul, neg_add, zpow_add₀ hq]

@[simp, grind =] theorem inertU11BorelModulus_apply (F E : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] (x : Eˣ) :
    (inertU11BorelModulus F E x : ℂ) =
      (Nat.card 𝓀[F] : ℂ) ^ (-Multiplicative.toAdd (TauCeti.normalizedValuation E x)) := by
  rfl

/-- Unramifiedness of `(inertU11BorelModulus F E, inertU11BorelChar E α)` on $B_2 \cap K_2$. -/
theorem inertU11PrincipalSeries_unramified {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsAlgebraic F E] [StarRing E] (σ : E ≃ₐ[F] E)
    (hstar : ∀ z : E, star z = σ z) (α : ℂˣ)
    (m : (inertU11Borel E ⊓ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
      Subgroup (U (canonicalInertSkewForm 2 E 1).val))) :
    inertU11BorelModulus F E (inertU11BorelDiagHom E ⟨m.1, m.2.1⟩) *
      inertU11BorelChar E α (inertU11BorelDiagHom E ⟨m.1, m.2.1⟩) = 1 := by
  have hstar_mem : ∀ w : E, w ∈ 𝒪[E] → star w ∈ 𝒪[E] := fun w hw ↦ by
    rw [hstar, Valuation.mem_integer_iff, AlgEquiv.valuation_eq]; exact hw
  have hm := (mem_inertU11Compact_iff_entries hstar_mem).mp m.2.2
  have hdiag : inertU11BorelDiagHom E ⟨m.1, m.2.1⟩ = 1 ∨
      TauCeti.normalizedValuation E (inertU11BorelDiagHom E ⟨m.1, m.2.1⟩) = 1 := by
    right
    let d₀ := inertU11BorelDiagHom E ⟨m.1, m.2.1⟩
    have h00_int : (d₀ : E) ∈ 𝒪[E] := hm 0 0
    have h11_int : star (m.1.1.val 1 1) ∈ 𝒪[E] := hstar_mem _ (hm 1 1)
    have hmul : (d₀ : E) * star (m.1.1.val 1 1) = 1 :=
      inertU11Borel_diag_mul_star ⟨m.1, m.2.1⟩
    have hinv_int : ((d₀⁻¹ : Eˣ) : E) ∈ 𝒪[E] := by
      have heq : ((d₀⁻¹ : Eˣ) : E) = star (m.1.1.val 1 1) := by
        apply mul_left_cancel₀ (Units.ne_zero d₀)
        rw [hmul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero d₀)]
      rw [heq]; exact h11_int
    exact normalizedValuation_eq_one_of_mem_integer d₀ h00_int hinv_int
  have hv : TauCeti.normalizedValuation E (inertU11BorelDiagHom E ⟨m.1, m.2.1⟩) = 1 := by
    rcases hdiag with h1 | h1
    · rw [h1, map_one]
    · exact h1
  apply Units.ext
  rw [Units.val_mul, inertU11BorelModulus_apply, inertU11BorelChar_apply, hv, toAdd_one, neg_zero,
    zpow_zero, zpow_zero, mul_one, Units.val_one]

/-- `inertUnitaryCompact J₂` bundled as an `OpenSubgroup` of `U J₂`. -/
noncomputable def inertU11OpenCompact (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [StarRing E] :
    OpenSubgroup (U (canonicalInertSkewForm 2 E 1).val) where
  toSubgroup := inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val
  isOpen' := by
    have hsub : (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
        Set (U (canonicalInertSkewForm 2 E 1).val)) =
        Subtype.val ⁻¹' (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[E] :
          Set (GL (Fin 2) E)) := by
      ext g
      exact mem_inertUnitaryCompact_iff
    change IsOpen (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :
        Set (U (canonicalInertSkewForm 2 E 1).val))
    rw [hsub]
    exact (Matrix.GeneralLinearGroup.isOpen_integralSubgroup 2).preimage continuous_subtype_val

@[simp, grind =] theorem inertU11OpenCompact_toSubgroup (E : Type*) [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [StarRing E] :
    (inertU11OpenCompact E).toSubgroup =
      inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val := by rfl

/-- The normalized $K_2$-spherical vector $f_\alpha^0 \in
\mathrm{Ind}_{B_2}^{U(J_2)}(\delta_{B_2}^{1/2} \chi_\alpha)^{K_2}$. -/
noncomputable def inertU11SphericalVec {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) :
    invariants ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).comp
      (inertU11OpenCompact E).toSubgroup.subtype) :=
  let v := normalizedSphericalVector (inertU11Borel E) (inertU11BorelDiagHom E)
    (inertU11BorelModulus F E) (inertU11BorelChar E α)
    (inertU11OpenCompact E).toSubgroup
    (exists_inertU11_borel_iwasawa σ hσ hstar)
    (inertU11PrincipalSeries_unramified σ hstar α)
  ⟨v.1, by
    change v.1 ∈ invariants ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).comp
      (inertU11OpenCompact E).toSubgroup.subtype)
    rw [← parabolicIndInvariantsK_def]
    exact v.2⟩

/-- Normalization of the inert spherical vector at the identity: $f_\alpha^0(1) = 1$. -/
theorem inertU11SphericalVec_apply_one {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) :
    ((inertU11SphericalVec σ hσ hstar α).1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) 1 = 1 := by
  dsimp only [inertU11SphericalVec]
  exact normalizedSphericalVector_apply_one (inertU11Borel E) (inertU11BorelDiagHom E)
    (inertU11BorelModulus F E) (inertU11BorelChar E α) (inertU11OpenCompact E).toSubgroup
    (exists_inertU11_borel_iwasawa σ hσ hstar) (inertU11PrincipalSeries_unramified σ hstar α)

/-- Borel-Iwasawa evaluation of the inert spherical vector:
$f_\alpha^0(b k) = q_F^{-v_E(b_{0,0})} \alpha^{v_E(b_{0,0})}$. -/
theorem inertU11SphericalVec_apply_borel_mul {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ)
    (b : inertU11Borel E) (k : inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) :
    ((inertU11SphericalVec σ hσ hstar α).1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
      ((b : U (canonicalInertSkewForm 2 E 1).val) * (k : U (canonicalInertSkewForm 2 E 1).val)) =
      (Nat.card 𝓀[F] : ℂ) ^ (-Multiplicative.toAdd
        (TauCeti.normalizedValuation E (inertU11BorelDiagHom E b))) *
        (α : ℂ) ^ Multiplicative.toAdd
          (TauCeti.normalizedValuation E (inertU11BorelDiagHom E b)) := by
  let k' : (inertU11OpenCompact E).toSubgroup :=
    ⟨k.1, by rw [inertU11OpenCompact_toSubgroup E]; exact k.2⟩
  dsimp only [inertU11SphericalVec]
  have hmul := normalizedSphericalVector_apply_mul (inertU11Borel E) (inertU11BorelDiagHom E)
    (inertU11BorelModulus F E) (inertU11BorelChar E α) (inertU11OpenCompact E).toSubgroup
    (exists_inertU11_borel_iwasawa σ hσ hstar) (inertU11PrincipalSeries_unramified σ hstar α) b k'
  change ((normalizedSphericalVector (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (inertU11BorelChar E α) (inertU11OpenCompact E).toSubgroup
      (exists_inertU11_borel_iwasawa σ hσ hstar)
      (inertU11PrincipalSeries_unramified σ hstar α)).1 :
      U (canonicalInertSkewForm 2 E 1).val → ℂ) ((b : U _) * (k' : U _)) = _
  rw [hmul, Units.val_mul, inertU11BorelModulus_apply, inertU11BorelChar_apply]

end InertU11Borel

/-! ### Section 2: Compact Open Subgroup Structure and Smooth Dual Pairing -/

section InertU11TopologyAndSmoothDual

/-- When involution `star` agrees with a continuous Galois automorphism `σ` (such as Frobenius of
an unramified quadratic local field), `U(J₂)` is a closed subgroup of `GL₂(E)`. -/
theorem isClosed_inertU11 {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsAlgebraic F E] [StarRing E] (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z) :
    IsClosed (U (canonicalInertSkewForm 2 E 1).val : Set (GL (Fin 2) E)) := by
  let _ : ContinuousStar E := ⟨by
    have hcont : Continuous σ := AlgEquiv.continuous_of_valuativeExtension σ
    convert hcont using 1
    funext z; exact hstar z⟩
  have hset : (U (canonicalInertSkewForm 2 E 1).val : Set (GL (Fin 2) E)) =
      (fun g : GL (Fin 2) E ↦
        g.val * (canonicalInertSkewForm 2 E 1).val * g.valᴴ) ⁻¹'
        {(canonicalInertSkewForm 2 E 1).val} := by
    ext g
    exact mem_U_iff
  rw [hset]
  have hcont : Continuous fun g : GL (Fin 2) E ↦
      g.val * (canonicalInertSkewForm 2 E 1).val * g.valᴴ :=
    ((Units.continuous_val.mul continuous_const).mul Units.continuous_val.matrix_conjTranspose)
  exact isClosed_singleton.preimage hcont

/-- Compactness of `inertU11OpenCompact E` inside `U(J₂)`. -/
theorem isCompact_inertU11OpenCompact {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsAlgebraic F E] [StarRing E] (σ : E ≃ₐ[F] E) (hstar : ∀ z : E, star z = σ z) :
    IsCompact (inertU11OpenCompact E : Set (U (canonicalInertSkewForm 2 E 1).val)) := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff]
  have himg : Subtype.val '' ((inertU11OpenCompact E :
      OpenSubgroup (U (canonicalInertSkewForm 2 E 1).val)) :
        Set (U (canonicalInertSkewForm 2 E 1).val)) =
      (U (canonicalInertSkewForm 2 E 1).val : Set (GL (Fin 2) E)) ∩
        (Matrix.GeneralLinearGroup.integralSubgroup (Fin 2) 𝒪[E] : Set (GL (Fin 2) E)) := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (mem_inertUnitaryCompact_iff).mp hx⟩
    · rintro ⟨hg1, hg2⟩
      exact ⟨⟨g, hg1⟩, (mem_inertUnitaryCompact_iff).mpr hg2, rfl⟩
  change IsCompact (Subtype.val '' ((inertU11OpenCompact E :
      OpenSubgroup (U (canonicalInertSkewForm 2 E 1).val)) :
        Set (U (canonicalInertSkewForm 2 E 1).val)))
  rw [himg]
  exact (Matrix.GeneralLinearGroup.isCompact_integralSubgroup 2).inter_left
    (isClosed_inertU11 σ hstar)

/-- Restriction of `inertU11SphericalVec` to `parabolicInd.smoothRep`. -/
noncomputable def inertU11SmoothSphericalVec {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) :
    invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.comp
        (inertU11OpenCompact E).toSubgroup.subtype) :=
  let v := inertU11SphericalVec σ hσ hstar α
  have hv_sm : v.1 ∈ (parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothSubmodule :=
    (mem_smoothSubmodule_iff).mpr
      ⟨inertU11OpenCompact E, fun k hk ↦ (mem_invariants _ v.1).mp v.2 ⟨k, hk⟩⟩
  ⟨⟨v.1, hv_sm⟩, (mem_invariants _ _).mpr fun k ↦ Subtype.ext ((mem_invariants _ v.1).mp v.2 k)⟩

@[simp, grind =] theorem coe_inertU11SmoothSphericalVec {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) :
    ((inertU11SmoothSphericalVec σ hσ hstar α).1 : parabolicIndSubmodule
        (inertU11Borel E) (inertU11BorelDiagHom E) (inertU11BorelModulus F E)
        (charRep (inertU11BorelChar E α))) =
      (inertU11SphericalVec σ hσ hstar α).1 := by rfl

/-- Existence of a $K_2$-invariant smooth dual vector normalizing `inertU11SmoothSphericalVec`. -/
theorem inertU11_exists_sphericalDual {F E : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
    [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) :
    ∃ φ : invariants
        ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
            (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
          (inertU11OpenCompact E).toSubgroup.subtype),
      (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1 := by
  let ρ₀ := parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
    (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))
  let ψ : invariants (ρ₀.smoothRep.comp (inertU11OpenCompact E).toSubgroup.subtype) →ₗ[ℂ] ℂ :=
    { toFun w := (w.1.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) 1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hex := exists_sphericalDual_of_invariants_linearMap (ρ := ρ₀.smoothRep)
    ρ₀.isSmooth_smoothRep (inertU11OpenCompact E) (isCompact_inertU11OpenCompact σ hstar) ψ
  rcases hex with ⟨φ, hφ⟩
  refine ⟨φ, ?_⟩
  exact (hφ (inertU11SmoothSphericalVec σ hσ hstar α)).trans
    (inertU11SphericalVec_apply_one σ hσ hstar α)

end InertU11TopologyAndSmoothDual

/-! ### Section 3: Explicit Hecke Action and Inert $U(1, 1)$ Macdonald Formula -/

section InertU11HeckeAndMacdonald

section PointwiseEvaluations

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] in
private lemma inertU11_unipotent_mul_cartan_mem_borel (σ : E ≃ₐ[F] E)
    (hstar : ∀ z : E, star z = σ z) (π : Fˣ) (x : F) (k : ℕ) :
    inertU11Unipotent σ hstar x * inertU11CartanDiag σ hstar π (k : ℤ) ∈ inertU11Borel E := by
  rw [mem_inertU11Borel_iff]
  change ((inertU11Unipotent σ hstar x).1.val *
    (inertU11CartanDiag σ hstar π (k : ℤ)).1.val) 1 0 = 0
  rw [inertU11Unipotent_coe, inertU11CartanDiag_coe, Matrix.mul_apply, Fin.sum_univ_two]
  simp

/-- Pointwise evaluation of $f_\alpha^0(u(x) g_k) = q_F^{-k} \alpha^k$. -/
theorem inertU11SphericalVec_unipotent_cartan (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) (x : F) (k : ℕ) :
    ((inertU11SphericalVec σ hσ hstar α).1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
      (inertU11Unipotent σ hstar x * inertU11CartanDiag σ hstar π (k : ℤ)) =
      (Nat.card 𝓀[F] : ℂ) ^ (-(k : ℤ)) * (α : ℂ) ^ (k : ℤ) := by
  let b : inertU11Borel E :=
    ⟨inertU11Unipotent σ hstar x * inertU11CartanDiag σ hstar π (k : ℤ),
      inertU11_unipotent_mul_cartan_mem_borel σ hstar π x k⟩
  have hmul : inertU11Unipotent σ hstar x * inertU11CartanDiag σ hstar π (k : ℤ) =
      (b : U (canonicalInertSkewForm 2 E 1).val) *
        ((1 : inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) :
          U (canonicalInertSkewForm 2 E 1).val) :=
    (mul_one _).symm
  rw [hmul, inertU11SphericalVec_apply_borel_mul]
  have hb00 : (inertU11BorelDiagHom E b : E) = (algebraMap F E (π : F)) ^ (k : ℤ) := by
    rw [inertU11BorelDiagHom_coe]
    change ((inertU11Unipotent σ hstar x).1.val *
      (inertU11CartanDiag σ hstar π (k : ℤ)).1.val) 0 0 = _
    rw [inertU11Unipotent_coe, inertU11CartanDiag_coe, Matrix.mul_apply, Fin.sum_univ_two]
    simp
  have hdiag : inertU11BorelDiagHom E b =
      (Units.map (algebraMap F E : F →* E) π) ^ (k : ℤ) := Units.ext <| by
    rw [hb00, Units.val_zpow_eq_zpow_val]; rfl
  have hπE : TauCeti.normalizedValuation E (Units.map (algebraMap F E : F →* E) π) =
      Multiplicative.ofAdd 1 := by
    rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
  have hval : Multiplicative.toAdd (TauCeti.normalizedValuation E (inertU11BorelDiagHom E b)) =
      (k : ℤ) := by
    rw [hdiag, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπE, toAdd_ofAdd]
  rw [hval]

/-- Pointwise evaluation of $f_\alpha^0(w u(\pi_F y) g_k)$ when $y \in \mathfrak{m}_F^{2k-1}$:
equals $q_F^k \alpha^{-k}$. -/
theorem inertU11SphericalVec_weyl_unipotent_cartan_mem (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {k : ℕ} (hk : 1 ≤ k)
    {y : 𝒪[F]} (hy : y ∈ 𝓂[F] ^ (2 * k - 1)) :
    ((inertU11SphericalVec σ hσ hstar α).1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
      (inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y : F)) *
        inertU11CartanDiag σ hstar π (k : ℤ)) =
      (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * (α : ℂ) ^ (-(k : ℤ)) := by
  obtain ⟨ϖF, hϖF, hϖF_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
  have hmax : 𝓂[F] ^ (2 * k - 1) = Ideal.span {ϖF ^ (2 * k - 1)} := by
    rw [hϖF.maximalIdeal_eq, Ideal.span_singleton_pow]
  rw [hmax, Ideal.mem_span_singleton] at hy
  obtain ⟨y₀, hy₀⟩ := hy
  have hy_eq : (y : F) = (π : F) ^ (2 * k - 1) * (y₀ : F) := by
    have := congrArg Subtype.val hy₀
    simpa [hϖF_eq] using this
  let r₀ : U (canonicalInertSkewForm 2 E 1).val :=
    inertU11Unipotent σ hstar (-(y₀ : F)) * inertU11Weyl E
  let k₀ : U (canonicalInertSkewForm 2 E 1).val := r₀⁻¹
  have hr₀_mem : r₀ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
    (inertUnitaryCompact _).mul_mem
      (inertU11Unipotent_mem_compact σ hstar ((𝒪[F]).neg_mem y₀.2))
      (inertU11Weyl_mem_compact E)
  have hk₀_mem : k₀ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
    (inertUnitaryCompact _).inv_mem hr₀_mem
  let b₀ : U (canonicalInertSkewForm 2 E 1).val :=
    inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y : F)) *
      inertU11CartanDiag σ hstar π (k : ℤ) * r₀
  have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
  have hb₀_coe : b₀.1.val =
      !![-((algebraMap F E (π : F)) ^ (-(k : ℤ))), 0; 0,
        -((algebraMap F E (π : F)) ^ (k : ℤ))] := by
    have hr₀_coe : r₀.1.val = !![algebraMap F E (y₀ : F), 1; (-1 : E), 0] := by
      change (inertU11Unipotent σ hstar (-(y₀ : F))).1.val * (inertU11Weyl E).1.val = _
      rw [inertU11Unipotent_coe, inertU11Weyl_coe, map_neg]
      ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
        simp [Matrix.of_apply]
    change (((inertU11Weyl E).1.val *
        (inertU11Unipotent σ hstar ((π : F) * (y : F))).1.val) *
      (inertU11CartanDiag σ hstar π (k : ℤ)).1.val) * r₀.1.val = _
    rw [inertU11Weyl_coe, inertU11Unipotent_coe, inertU11CartanDiag_coe, hr₀_coe, hy_eq]
    have hpow : algebraMap F E ((π : F) * ((π : F) ^ (2 * k - 1) * (y₀ : F))) *
        (algebraMap F E (π : F)) ^ (-(k : ℤ)) =
        (algebraMap F E (π : F)) ^ (k : ℤ) * algebraMap F E (y₀ : F) := by
      rw [map_mul, map_mul, map_pow]
      have hk0 : 2 * k = (2 * k - 1) + 1 := by omega
      calc (algebraMap F E (π : F) *
            ((algebraMap F E (π : F)) ^ (2 * k - 1) * algebraMap F E (y₀ : F))) *
            (algebraMap F E (π : F)) ^ (-(k : ℤ))
          = ((algebraMap F E (π : F)) ^ ((2 * k : ℕ) : ℤ) *
              (algebraMap F E (π : F)) ^ (-(k : ℤ))) * algebraMap F E (y₀ : F) := by
              conv_rhs => rw [zpow_natCast, hk0, pow_succ']
              ring
        _ = (algebraMap F E (π : F)) ^ (k : ℤ) * algebraMap F E (y₀ : F) := by
            rw [← zpow_add₀ hπ_ne, show (↑(2 * k) + -(k : ℤ) : ℤ) = k by omega]
    ext i j
    rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.diagonal_apply, ↓reduceIte, mul_zero,
        add_zero, zero_add, mul_one, zero_ne_one, one_ne_zero]
    · simp
    · simp
    · linear_combination hpow
    · simp
  have hb₀_mem : b₀ ∈ inertU11Borel E := by rw [mem_inertU11Borel_iff, hb₀_coe]; simp
  have hprod : inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y : F)) *
      inertU11CartanDiag σ hstar π (k : ℤ) = b₀ * k₀ := by
    dsimp [b₀, k₀]; exact (mul_inv_cancel_right _ r₀).symm
  rw [hprod]
  let b' : inertU11Borel E := ⟨b₀, hb₀_mem⟩
  let k' : inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val := ⟨k₀, hk₀_mem⟩
  change ((inertU11SphericalVec σ hσ hstar α).1 : U _ → ℂ)
    ((b' : U (canonicalInertSkewForm 2 E 1).val) *
      (k' : U (canonicalInertSkewForm 2 E 1).val)) = _
  rw [inertU11SphericalVec_apply_borel_mul]
  let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
  have hdiag : inertU11BorelDiagHom E b' = (-1 : Eˣ) * πE ^ (-(k : ℤ)) := Units.ext <| by
    rw [inertU11BorelDiagHom_coe, hb₀_coe, Units.val_mul, Units.val_neg, Units.val_one,
      neg_one_mul, Units.val_zpow_eq_zpow_val]
    rfl
  have hneg1 : TauCeti.normalizedValuation E (-1 : Eˣ) = 1 :=
    normalizedValuation_eq_one_of_mem_integer (-1 : Eˣ)
      ((𝒪[E]).neg_mem (𝒪[E]).one_mem) ((𝒪[E]).neg_mem (𝒪[E]).one_mem)
  have hπE : TauCeti.normalizedValuation E πE = Multiplicative.ofAdd 1 := by
    rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
  have hval : Multiplicative.toAdd (TauCeti.normalizedValuation E
      (inertU11BorelDiagHom E b')) = -(k : ℤ) := by
    rw [hdiag, map_mul, hneg1, one_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπE,
      toAdd_ofAdd]
  rw [hval, neg_neg]

/-- Pointwise evaluation of $f_\alpha^0(w u(\pi_F y) g_k)$ when $y = \varpi_F^j u$ with
$0 \le j \le 2k - 2$ and $u \in \mathcal{O}_F^\times$: equals $q_F^{-(k-1-j)} \alpha^{k-1-j}$. -/
theorem inertU11SphericalVec_weyl_unipotent_cartan_val (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {k j : ℕ} (hj : j < 2 * k - 1)
    {ϖF : 𝒪[F]} (hϖF_eq : (ϖF : F) = (π : F)) {y u : 𝒪[F]} (hu : IsUnit u)
    (hy : y = ϖF ^ j * u) :
    ((inertU11SphericalVec σ hσ hstar α).1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
      (inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y : F)) *
        inertU11CartanDiag σ hstar π (k : ℤ)) =
      (Nat.card 𝓀[F] : ℂ) ^ (-((k : ℤ) - 1 - (j : ℤ))) *
        (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) := by
  obtain ⟨u₀, hu₀⟩ := hu
  have hu_inv : (u : F) * ((u₀⁻¹ : 𝒪[F]ˣ) : F) = 1 := by
    have := congrArg Subtype.val u₀.mul_inv
    simpa [hu₀] using this
  let e : ℕ := 2 * k - 1 - j
  have he1 : 1 ≤ e := by omega
  have hπ_int : (π : F) ∈ 𝒪[F] := by
    rw [TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg,
      (TauCeti.isUniformizer_def π).mp hπ, toAdd_ofAdd]; omega
  let t : F := ((u₀⁻¹ : 𝒪[F]ˣ) : F) * (π : F) ^ e
  have ht_int : t ∈ 𝒪[F] :=
    (𝒪[F]).mul_mem (u₀⁻¹ : 𝒪[F]ˣ).1.2 ((𝒪[F]).pow_mem hπ_int e)
  let w := inertU11Weyl E
  let k₀ : U (canonicalInertSkewForm 2 E 1).val := w * inertU11Unipotent σ hstar t * w⁻¹
  have hw_mem : w ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
    inertU11Weyl_mem_compact E
  have hk₀_mem : k₀ ∈ inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
    (inertUnitaryCompact _).mul_mem
      ((inertUnitaryCompact _).mul_mem hw_mem (inertU11Unipotent_mem_compact σ hstar ht_int))
      ((inertUnitaryCompact _).inv_mem hw_mem)
  have hw_inv : (w⁻¹).1.val = !![0, (-1 : E); 1, 0] := by
    rw [inertU11_inv_val w, inertU11Weyl_coe]
    ext r s; rcases fin2_cases r with rfl | rfl <;>
      rcases fin2_cases s with rfl | rfl <;> simp [star_zero, star_one]
  have hk₀_coe : k₀.1.val = !![1, 0; -(algebraMap F E t), 1] := by
    change (w.1.val * (inertU11Unipotent σ hstar t).1.val) * (w⁻¹).1.val = _
    rw [inertU11Weyl_coe, inertU11Unipotent_coe, hw_inv]
    ext r s; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases s with rfl | rfl <;>
      simp [Matrix.of_apply]
  let b₀ : U (canonicalInertSkewForm 2 E 1).val :=
    inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y : F)) *
      inertU11CartanDiag σ hstar π (k : ℤ) * k₀
  have hyF : (y : F) = (π : F) ^ j * (u : F) := by
    have := congrArg Subtype.val hy
    simpa [hϖF_eq] using this
  have hπ_ne : algebraMap F E (π : F) ≠ 0 := (map_ne_zero _).mpr (Units.ne_zero π)
  have ht_mul_zero : -(algebraMap F E (π : F) ^ (k : ℤ)) +
      (-(algebraMap F E ((π : F) * (y : F))) * (algebraMap F E (π : F) ^ (-(k : ℤ)))) *
        (-(algebraMap F E t)) = 0 := by
    have hej : j + 1 + e = 2 * k := by omega
    have h1 : algebraMap F E ((π : F) * (y : F)) * (algebraMap F E (π : F) ^ (-(k : ℤ))) *
        algebraMap F E t = algebraMap F E (π : F) ^ (k : ℤ) := by
      dsimp [t]
      rw [hyF, map_mul, map_mul, map_mul, map_pow, map_pow]
      have huE : algebraMap F E (u : F) * algebraMap F E ((u₀⁻¹ : 𝒪[F]ˣ) : F) = 1 := by
        rw [← map_mul, hu_inv, map_one]
      calc (algebraMap F E (π : F) * ((algebraMap F E (π : F)) ^ j * algebraMap F E (u : F))) *
            (algebraMap F E (π : F)) ^ (-(k : ℤ)) *
            (algebraMap F E ((u₀⁻¹ : 𝒪[F]ˣ) : F) * (algebraMap F E (π : F)) ^ e)
          = ((algebraMap F E (π : F) ^ ((1 + j + e : ℕ) : ℤ) *
              (algebraMap F E (π : F)) ^ (-(k : ℤ))) *
              (algebraMap F E (u : F) * algebraMap F E ((u₀⁻¹ : 𝒪[F]ˣ) : F))) := by
              rw [zpow_natCast]; simp [pow_add]; ring
        _ = algebraMap F E (π : F) ^ (k : ℤ) := by
            rw [huE, mul_one, ← zpow_add₀ hπ_ne,
              show ((↑(1 + j + e) + -(k : ℤ) : ℤ)) = k by omega]
    linear_combination h1
  have hb₀_00 : b₀.1.val 0 0 =
      -(algebraMap F E ((u₀⁻¹ : 𝒪[F]ˣ) : F)) * (algebraMap F E (π : F)) ^ ((k : ℤ) - 1 -
        (j : ℤ)) := by
    change (((inertU11Weyl E).1.val *
        (inertU11Unipotent σ hstar ((π : F) * (y : F))).1.val) *
      (inertU11CartanDiag σ hstar π (k : ℤ)).1.val * k₀.1.val) 0 0 = _
    rw [inertU11Weyl_coe, inertU11Unipotent_coe, inertU11CartanDiag_coe, hk₀_coe]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul,
      zero_add, mul_one, mul_neg]
    dsimp [t]
    rw [map_mul, map_pow, ← zpow_natCast]
    calc -((1 * (algebraMap F E (π : F)) ^ (-(k : ℤ))) *
          (algebraMap F E ((u₀⁻¹ : 𝒪[F]ˣ) : F) * (algebraMap F E (π : F)) ^ (e : ℤ)))
        = -(algebraMap F E ((u₀⁻¹ : 𝒪[F]ˣ) : F)) *
            ((algebraMap F E (π : F)) ^ (e : ℤ) * (algebraMap F E (π : F)) ^ (-(k : ℤ))) := by
            ring
      _ = -(algebraMap F E ((u₀⁻¹ : 𝒪[F]ˣ) : F)) *
            (algebraMap F E (π : F)) ^ ((k : ℤ) - 1 - (j : ℤ)) := by
            rw [← zpow_add₀ hπ_ne, show (e : ℤ) + -(k : ℤ) = (k : ℤ) - 1 - (j : ℤ) by omega]
  have hb₀_mem : b₀ ∈ inertU11Borel E := by
    rw [mem_inertU11Borel_iff]
    change (((inertU11Weyl E).1.val *
        (inertU11Unipotent σ hstar ((π : F) * (y : F))).1.val) *
      (inertU11CartanDiag σ hstar π (k : ℤ)).1.val * k₀.1.val) 1 0 = 0
    rw [inertU11Weyl_coe, inertU11Unipotent_coe, inertU11CartanDiag_coe, hk₀_coe]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.diagonal_apply, ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul,
      add_zero, zero_add, mul_one]
    linear_combination ht_mul_zero
  have hprod : inertU11Weyl E * inertU11Unipotent σ hstar ((π : F) * (y : F)) *
      inertU11CartanDiag σ hstar π (k : ℤ) = b₀ * k₀⁻¹ := (mul_inv_cancel_right _ k₀).symm
  rw [hprod]
  let b' : inertU11Borel E := ⟨b₀, hb₀_mem⟩
  let k' : inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val :=
    ⟨k₀⁻¹, (inertUnitaryCompact _).inv_mem hk₀_mem⟩
  change ((inertU11SphericalVec σ hσ hstar α).1 : U _ → ℂ)
    ((b' : U (canonicalInertSkewForm 2 E 1).val) *
      (k' : U (canonicalInertSkewForm 2 E 1).val)) = _
  rw [inertU11SphericalVec_apply_borel_mul]
  let uE : Eˣ := Units.map ((algebraMap F E : F →* E).comp (𝒪[F]).subtype.toMonoidHom) u₀⁻¹
  let πE : Eˣ := Units.map (algebraMap F E : F →* E) π
  have hdiag : inertU11BorelDiagHom E b' = (-1 : Eˣ) * uE * πE ^ ((k : ℤ) - 1 - (j : ℤ)) :=
    Units.ext <| by
      rw [inertU11BorelDiagHom_coe, hb₀_00, Units.val_mul, Units.val_mul, Units.val_neg,
        Units.val_one, neg_one_mul, Units.val_zpow_eq_zpow_val]
      rfl
  have hneg1 : TauCeti.normalizedValuation E (-1 : Eˣ) = 1 :=
    normalizedValuation_eq_one_of_mem_integer (-1 : Eˣ)
      ((𝒪[E]).neg_mem (𝒪[E]).one_mem) ((𝒪[E]).neg_mem (𝒪[E]).one_mem)
  have huE_val : TauCeti.normalizedValuation E uE = 1 := by
    have hu₁ : (u₀⁻¹ : 𝒪[F]ˣ).1.1 ∈ 𝒪[F] := (u₀⁻¹ : 𝒪[F]ˣ).1.2
    have hu₂ : (u₀ : 𝒪[F]ˣ).1.1 ∈ 𝒪[F] := (u₀ : 𝒪[F]ˣ).1.2
    refine normalizedValuation_eq_one_of_mem_integer uE
      ((algebraMap_mem_integerRing_iff _).mpr hu₁) ?_
    have hinv : ((uE⁻¹ : Eˣ) : E) = algebraMap F E ((u₀ : 𝒪[F]ˣ) : F) := by
      change (Units.map ((algebraMap F E : F →* E).comp (𝒪[F]).subtype.toMonoidHom) (u₀⁻¹)⁻¹ :
        E) = _
      rw [inv_inv]; rfl
    rw [hinv]; exact (algebraMap_mem_integerRing_iff _).mpr hu₂
  have hπE_val : TauCeti.normalizedValuation E πE = Multiplicative.ofAdd 1 := by
    rw [TauCeti.IsUnramified.normalizedValuation_algebraMap, (TauCeti.isUniformizer_def π).mp hπ]
  have hval_diag : TauCeti.normalizedValuation E (inertU11BorelDiagHom E b') =
      TauCeti.normalizedValuation E (πE ^ ((k : ℤ) - 1 - (j : ℤ))) := by
    rw [hdiag, map_mul, map_mul, hneg1, huE_val, one_mul, one_mul]
  have hval : Multiplicative.toAdd (TauCeti.normalizedValuation E
      (inertU11BorelDiagHom E b')) = (k : ℤ) - 1 - (j : ℤ) := by
    rw [hval_diag, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hπE_val, toAdd_ofAdd]
  rw [hval]

end PointwiseEvaluations

section IdealFiltrationCounting

private lemma card_quotient_ideal_factor_ker {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {N j : ℕ} (hj : j ≤ N) :
    Nat.card (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := 𝓂[F]) hj))) =
      Nat.card 𝓀[F] ^ (N - j) := by
  let f : (𝒪[F] ⧸ 𝓂[F] ^ N) →+* (𝒪[F] ⧸ 𝓂[F] ^ j) :=
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hj)
  have hf_surj : Function.Surjective f := fun q ↦
    ⟨Ideal.Quotient.mk (𝓂[F] ^ N) q.out, by rw [Ideal.Quotient.factor_mk, Ideal.Quotient.mk_out]⟩
  have hmul : Nat.card f.toAddMonoidHom.ker * f.toAddMonoidHom.ker.index =
      Nat.card (𝒪[F] ⧸ 𝓂[F] ^ N) := AddSubgroup.card_mul_index _
  have hindex : f.toAddMonoidHom.ker.index = Nat.card (𝒪[F] ⧸ 𝓂[F] ^ j) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f.toAddMonoidHom hf_surj).toEquiv
  rw [hindex, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow j,
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow N,
    show Nat.card 𝓀[F] ^ N = Nat.card 𝓀[F] ^ (N - j) * Nat.card 𝓀[F] ^ j by
      rw [← pow_add, Nat.sub_add_cancel hj]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.card_pos (α := 𝓀[F])) j) hmul

/-- Decomposition of a sum over `𝒪[F] ⧸ 𝓂[F] ^ N` (for `1 ≤ N`) into `y = 0` and level sets
`y.out ∈ 𝓂[F] ^ j \ 𝓂[F] ^ (j + 1)` (`0 ≤ j < N`), when the summand depends only on `y = 0` and
on the valuation index `j` of `y.out`. -/
private lemma sum_quotient_maximalIdeal_pow_eq {F : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {N : ℕ} (_hN : 1 ≤ N)
    {ϖF : 𝒪[F]} (hϖF : Irreducible ϖF) [Fintype (𝒪[F] ⧸ 𝓂[F] ^ N)]
    (g : (𝒪[F] ⧸ 𝓂[F] ^ N) → ℂ) (cZero : ℂ) (cLayer : ℕ → ℂ)
    (hcZero : ∀ y : 𝒪[F] ⧸ 𝓂[F] ^ N, y.out ∈ 𝓂[F] ^ N → g y = cZero)
    (hcLayer : ∀ j < N, ∀ y : 𝒪[F] ⧸ 𝓂[F] ^ N, ∀ u : 𝒪[F],
      IsUnit u → y.out = ϖF ^ j * u → g y = cLayer j) :
    ∑ y : 𝒪[F] ⧸ 𝓂[F] ^ N, g y =
      cZero + ∑ j ∈ Finset.range N,
        ((Nat.card 𝓀[F] - 1 : ℂ) * (Nat.card 𝓀[F] : ℂ) ^ (N - j - 1)) * cLayer j := by
  classical
  let fil (j : ℕ) : Finset (𝒪[F] ⧸ 𝓂[F] ^ N) := Finset.univ.filter fun y ↦ y.out ∈ 𝓂[F] ^ j
  have hmem_fil : ∀ (j : ℕ) (y : 𝒪[F] ⧸ 𝓂[F] ^ N), y ∈ fil j ↔ y.out ∈ 𝓂[F] ^ j := fun j y ↦ by
    simp [fil]
  have hfil_card : ∀ (j : ℕ) (hj : j ≤ N), (fil j).card = Nat.card 𝓀[F] ^ (N - j) := by
    intro j hj
    let kerSet := RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := 𝓂[F]) hj))
    have hmem_ker : ∀ y : 𝒪[F] ⧸ 𝓂[F] ^ N, y ∈ kerSet ↔ y.out ∈ 𝓂[F] ^ j := fun y ↦ by
      change Ideal.Quotient.factor _ y = 0 ↔ _
      conv_lhs => rw [← Ideal.Quotient.mk_out y, Ideal.Quotient.factor_mk]
      exact Ideal.Quotient.eq_zero_iff_mem
    rw [← Fintype.card_coe (fil j), ← Nat.card_eq_fintype_card,
      ← card_quotient_ideal_factor_ker hj]
    exact Nat.card_congr ⟨fun x ↦ ⟨x.1, (hmem_ker x.1).mpr ((hmem_fil j x.1).mp x.2)⟩,
      fun x ↦ ⟨x.1, (hmem_fil j x.1).mpr ((hmem_ker x.1).mp x.2)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hfil_sub : ∀ j : ℕ, fil (j + 1) ⊆ fil j := fun j y hy ↦ by
    rw [hmem_fil] at hy ⊢; exact Ideal.pow_le_pow_right (Nat.le_succ j) hy
  have hfil0 : fil 0 = Finset.univ := by ext y; simp [fil, pow_zero]
  have hfilN : fil N = {0} := by
    ext y; simp only [fil, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by rwa [← Ideal.Quotient.mk_out y, Ideal.Quotient.eq_zero_iff_mem],
      fun h ↦ by subst h; rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_out]⟩
  have hfil_split : ∀ m : ℕ,
      (∑ y ∈ Finset.univ \ fil m, g y) =
        ∑ j ∈ Finset.range m, ∑ y ∈ fil j \ fil (j + 1), g y := by
    intro m
    induction m with
    | zero => simp [hfil0]
    | succ m ih =>
      have hdecomp : Finset.univ \ fil (m + 1) = (Finset.univ \ fil m) ∪ (fil m \ fil (m + 1)) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun hy ↦ by by_cases h : y ∈ fil m <;> [exact Or.inr ⟨h, hy⟩; exact Or.inl h],
          fun h ↦ h.elim (fun h1 h2 ↦ h1 (hfil_sub m h2)) And.right⟩
      have hdisj : Disjoint (Finset.univ \ fil m) (fil m \ fil (m + 1)) :=
        Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
      rw [hdecomp, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
  have hsplit_all : ∑ y : 𝒪[F] ⧸ 𝓂[F] ^ N, g y =
      (∑ y ∈ fil N, g y) + ∑ j ∈ Finset.range N, ∑ y ∈ fil j \ fil (j + 1), g y := by
    have hunion : fil N ∪ (Finset.univ \ fil N) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [← hfil_split N, ← Finset.sum_union disjoint_sdiff_self_right, hunion]
  rw [hsplit_all]
  congr 1
  · rw [hfilN, Finset.sum_singleton]
    exact hcZero 0 (by rw [← Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.mk_out])
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hterm : ∀ y ∈ fil j \ fil (j + 1), g y = cLayer j := by
      intro y hy
      rw [Finset.mem_sdiff, hmem_fil j, hmem_fil (j + 1)] at hy
      rcases hy with ⟨hyj, hyj1⟩
      have hy_j : y.out ∈ Ideal.span {ϖF ^ j} := by
        rwa [← Ideal.span_singleton_pow, ← hϖF.maximalIdeal_eq]
      have hy_j1 : y.out ∉ Ideal.span {ϖF ^ (j + 1)} := by
        rwa [← Ideal.span_singleton_pow, ← hϖF.maximalIdeal_eq]
      rw [Ideal.mem_span_singleton] at hy_j hy_j1
      obtain ⟨u, hu⟩ := hy_j
      have hu_nmem : u ∉ 𝓂[F] := by
        intro hum
        rw [hϖF.maximalIdeal_eq, Ideal.mem_span_singleton] at hum
        obtain ⟨v, hv⟩ := hum
        exact hy_j1 ⟨v, by rw [hu, hv, pow_succ, mul_assoc]⟩
      exact hcLayer j hj y u (IsLocalRing.notMem_maximalIdeal.mp hu_nmem) hu
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_sdiff : (fil j \ fil (j + 1)).card =
        Nat.card 𝓀[F] ^ (N - j) - Nat.card 𝓀[F] ^ (N - (j + 1)) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hfil_sub j),
        hfil_card j (Nat.le_of_succ_le hj), hfil_card (j + 1) hj]
    have hpow_nat : Nat.card 𝓀[F] ^ (N - j) =
        Nat.card 𝓀[F] * Nat.card 𝓀[F] ^ (N - (j + 1)) := by
      rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ']
    have hdiff_nat : Nat.card 𝓀[F] ^ (N - j) - Nat.card 𝓀[F] ^ (N - (j + 1)) =
        (Nat.card 𝓀[F] - 1) * Nat.card 𝓀[F] ^ (N - (j + 1)) := by
      rw [hpow_nat, Nat.sub_mul, one_mul]
    rw [hcard_sdiff, hdiff_nat, Nat.cast_mul, Nat.cast_sub (Nat.card_pos (α := 𝓀[F])),
      Nat.cast_pow, Nat.cast_one, show N - (j + 1) = N - j - 1 by omega]

end IdealFiltrationCounting

section HeckeEigenvalueAndMacdonald

variable {F E : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [ValuativeExtension F E]
  [Algebra.IsQuadraticExtension F E] [TauCeti.IsUnramified F E] [StarRing E]

/-- **Exact inert $U(1, 1)$ spherical Hecke eigenvalue** on `inertU11SphericalVec` for $k \ge 1$:
$$T_{g_k} f_\alpha^0 = \Big( q_F^k (\alpha^k + \alpha^{-k}) +
(q_F - 1) q_F^{k-1} \sum_{j=0}^{2k-2} \alpha^{k - 1 - j} \Big) f_\alpha^0.$$ -/
theorem inertU11_hecke_single_smul_sphericalVec (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {k : ℕ} (hk : 1 ≤ k) :
    let K₂ := (inertU11OpenCompact E).toSubgroup
    let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val)) K₂ K₂ :=
      OpenSubgroup.isHeckeTriple_top (inertU11OpenCompact E) (isCompact_inertU11OpenCompact σ hstar)
    let D := HeckeCoset.mk K₂ K₂ ⟨inertU11CartanDiag σ hstar π (k : ℤ), Submonoid.mem_top _⟩
    HeckeCosetModule.single ℂ D 1 • inertU11SphericalVec σ hσ hstar α =
      ((Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
        ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
          ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) •
        inertU11SphericalVec σ hσ hstar α := by
  classical
  intro K₂ _ D
  let v := inertU11SphericalVec σ hσ hstar α
  let g_k := inertU11CartanDiag σ hstar π (k : ℤ)
  have hv_right : ∀ (k₀ : K₂) (g : U (canonicalInertSkewForm 2 E 1).val),
      (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
        (g * (k₀ : U (canonicalInertSkewForm 2 E 1).val)) =
        (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) g := fun k₀ g ↦ by
    have hk₀ : (parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
        (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))
        (k₀ : U (canonicalInertSkewForm 2 E 1).val) v.1 :
        U (canonicalInertSkewForm 2 E 1).val → ℂ) g =
        (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) g :=
      congrFun (congrArg Subtype.val ((mem_invariants _ v.1).mp v.2 k₀)) g
    rwa [coe_parabolicInd_apply] at hk₀
  have huniq : ∀ w : invariants ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).comp K₂.subtype),
      w = ((w.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) 1) • v := fun w ↦ by
    let w' : parabolicIndInvariantsK (inertU11Borel E) (inertU11BorelDiagHom E)
        (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α)) K₂ :=
      ⟨w.1, by rw [parabolicIndInvariantsK_def]; exact w.2⟩
    have hw := sphericalVector_unique (inertU11Borel E) (inertU11BorelDiagHom E)
      (inertU11BorelModulus F E) (inertU11BorelChar E α) K₂
      (exists_inertU11_borel_iwasawa σ hσ hstar)
      (inertU11PrincipalSeries_unramified σ hstar α) w'
    have hw_sub := congrArg (fun x : parabolicIndInvariantsK (inertU11Borel E)
        (inertU11BorelDiagHom E) (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))
        K₂ ↦ (x : parabolicIndSubmodule (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α)))) hw
    have hv_eq : (inertU11SphericalVec σ hσ hstar α).1 =
        (normalizedSphericalVector (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (inertU11BorelChar E α) K₂
          (exists_inertU11_borel_iwasawa σ hσ hstar)
          (inertU11PrincipalSeries_unramified σ hstar α)).1 := by
      dsimp only [inertU11SphericalVec]
    rw [Submodule.coe_smul] at hw_sub
    apply Subtype.ext
    rw [Submodule.coe_smul, hv_eq]
    exact hw_sub
  rw [huniq (HeckeCosetModule.single ℂ D 1 • v)]
  congr 1
  let _ : Fintype (DoubleCoset.DecompQuotient K₂ K₂ g_k) :=
    IsHeckeTriple.instFintypeDecompQuotientValMemSubmonoid ⟨g_k, Submonoid.mem_top g_k⟩
  have hrep : ((HeckeCosetModule.single ℂ D 1 • v).1 :
      U (canonicalInertSkewForm 2 E 1).val → ℂ) 1 =
      ∑ i : DoubleCoset.DecompQuotient K₂ K₂ g_k,
        (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) ((i.out : _) * g_k) := by
    let q₁ : HeckeCoset (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val)) ⊥ K₂ := 1
    have hD_mk : HeckeCoset.mk K₂ K₂ D.rep = HeckeCoset.mk K₂ K₂ ⟨g_k, Submonoid.mem_top g_k⟩ :=
      HeckeCoset.mk_rep D
    have hq₁_mk : HeckeCoset.mk ⊥ K₂ q₁.rep = HeckeCoset.mk ⊥ K₂ ⟨1, Submonoid.mem_top 1⟩ :=
      (HeckeCoset.mk_rep q₁).trans HeckeCoset.one_bot_def
    rw [coe_hecke_single_smul_invariants D 1 v, one_smul,
      HeckeCoset.smulOrbit_congr_left q₁.rep hD_mk,
      HeckeCoset.smulOrbit_congr ⟨g_k, Submonoid.mem_top g_k⟩ hq₁_mk,
      HeckeCoset.smulOrbit_eq_image,
      Finset.sum_image (fun _ _ _ _ heq ↦
        HeckeCoset.smulOrbit_map_injective ⟨g_k, Submonoid.mem_top g_k⟩ _ heq)]
    simp only [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let x₀ : (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val)) :=
      ⟨1 * (i.out : U (canonicalInertSkewForm 2 E 1).val) * g_k, Submonoid.mem_top _⟩
    let q := HeckeCoset.mk ⊥ K₂ x₀
    have hmem : (q.rep : U (canonicalInertSkewForm 2 E 1).val) ∈
        DoubleCoset.doubleCoset (x₀ : U (canonicalInertSkewForm 2 E 1).val)
          ((⊥ : Subgroup (U (canonicalInertSkewForm 2 E 1).val)) : Set _) K₂ :=
      HeckeCoset.rep_mk_mem_doubleCoset (H₁ := ⊥) (H₂ := K₂) x₀
    obtain ⟨e₁, he₁, k₂, hk₂, hq_eq⟩ := DoubleCoset.mem_doubleCoset.mp hmem
    rw [SetLike.mem_coe, Subgroup.mem_bot] at he₁
    subst he₁
    have hx₀_eq : (x₀ : U (canonicalInertSkewForm 2 E 1).val) = (i.out : U _) * g_k := by
      change 1 * (i.out : U _) * g_k = _; rw [one_mul]
    rw [one_mul, hx₀_eq] at hq_eq
    rw [coe_parabolicInd_apply, one_mul]
    change (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) (q.rep : U _) = _
    rw [hq_eq]
    exact hv_right ⟨k₂, hk₂⟩ _
  rw [hrep]
  have heq_rep : ∀ s : (𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) ⊕ (𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1)),
      (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
        (((inertU11DecompQuotientEquiv σ hσ hstar hπ hk s).out : _) * g_k) =
      (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
        ((inertU11CosetRep σ hstar π hπ k s : U (canonicalInertSkewForm 2 E 1).val) * g_k) := by
    intro s
    let r : K₂ := ⟨(inertU11CosetRep σ hstar π hπ k s).1, by
      dsimp only [K₂]; rw [inertU11OpenCompact_toSubgroup E]
      exact (inertU11CosetRep σ hstar π hπ k s).2⟩
    let i : DoubleCoset.DecompQuotient K₂ K₂ g_k :=
      inertU11DecompQuotientEquiv σ hσ hstar hπ hk s
    have hi_eq : i = QuotientGroup.mk r := by
      dsimp [i]
      rw [inertU11DecompQuotientEquiv_apply]
      rfl
    have hmk : (QuotientGroup.mk i.out : DoubleCoset.DecompQuotient K₂ K₂ g_k) =
        QuotientGroup.mk r := (Quotient.out_eq i).trans hi_eq
    rw [QuotientGroup.eq] at hmk
    have hconj : g_k⁻¹ * ((i.out : U _)⁻¹ * (r : U _)) * g_k ∈ K₂ := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
        ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv] at hmk
      exact hmk
    have hin : (i.out : U _) * g_k = (r : U _) * g_k *
        ((g_k⁻¹ * ((r : U _)⁻¹ * (i.out : U _)) * g_k)) := by
      group
    have hkinv : (g_k⁻¹ * ((r : U _)⁻¹ * (i.out : U _)) * g_k) ∈ K₂ := by
      have hinv := K₂.inv_mem hconj
      convert hinv using 1; group
    change (v.1 : U _ → ℂ) ((i.out : U _) * g_k) = _
    rw [hin]
    exact hv_right ⟨_, hkinv⟩ _
  let _ : Finite (𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) := Nat.finite_of_card_ne_zero <| by
    rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (2 * k)]
    exact (pow_pos (Nat.card_pos (α := 𝓀[F])) (2 * k)).ne'
  let _ : Finite (𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1)) := Nat.finite_of_card_ne_zero <| by
    rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (2 * k - 1)]
    exact (pow_pos (Nat.card_pos (α := 𝓀[F])) (2 * k - 1)).ne'
  let _ : Fintype (𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) := Fintype.ofFinite _
  let _ : Fintype (𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1)) := Fintype.ofFinite _
  let _ : Fintype (DoubleCoset.DecompQuotient
      (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)
      (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) g_k) :=
    Fintype.ofEquiv _ (inertU11DecompQuotientEquiv σ hσ hstar hπ hk)
  have hsum_eq : ∑ i : DoubleCoset.DecompQuotient K₂ K₂ g_k,
      (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) ((i.out : _) * g_k) =
      ∑ s : (𝒪[F] ⧸ 𝓂[F] ^ (2 * k)) ⊕ (𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1)),
        (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
          ((inertU11CosetRep σ hstar π hπ k s : U (canonicalInertSkewForm 2 E 1).val) * g_k) := by
    have hsub : ∑ i : DoubleCoset.DecompQuotient K₂ K₂ g_k,
        (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) ((i.out : _) * g_k) =
        ∑ i : DoubleCoset.DecompQuotient (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val)
            (inertUnitaryCompact (canonicalInertSkewForm 2 E 1).val) g_k,
          (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) ((i.out : _) * g_k) := by
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      congr 1
      exact Subsingleton.elim _ _
    rw [hsub]
    exact (Fintype.sum_equiv (inertU11DecompQuotientEquiv σ hσ hstar hπ hk)
      (fun s ↦ (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
        ((inertU11CosetRep σ hstar π hπ k s : U (canonicalInertSkewForm 2 E 1).val) * g_k))
      (fun i ↦ (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ) ((i.out : _) * g_k))
      (fun s ↦ (heq_rep s).symm)).symm
  rw [hsum_eq, Fintype.sum_sum_type]
  have hsum_inl : ∑ x : 𝒪[F] ⧸ 𝓂[F] ^ (2 * k),
      (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
        ((inertU11CosetRep σ hstar π hπ k (Sum.inl x) : U (canonicalInertSkewForm 2 E 1).val) *
          g_k) =
      (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * (α : ℂ) ^ (k : ℤ) := by
    have hterm : ∀ x : 𝒪[F] ⧸ 𝓂[F] ^ (2 * k),
        (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
          ((inertU11CosetRep σ hstar π hπ k (Sum.inl x) :
            U (canonicalInertSkewForm 2 E 1).val) * g_k) =
        (Nat.card 𝓀[F] : ℂ) ^ (-(k : ℤ)) * (α : ℂ) ^ (k : ℤ) := fun x ↦ by
      rw [inertU11CosetRep_inl]
      exact inertU11SphericalVec_unipotent_cartan σ hσ hstar α hπ (x.out : F) k
    rw [Finset.sum_congr rfl fun x _ ↦ hterm x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card,
      TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (2 * k), Nat.cast_pow]
    have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
    calc (Nat.card 𝓀[F] : ℂ) ^ (2 * k) *
          ((Nat.card 𝓀[F] : ℂ) ^ (-(k : ℤ)) * (α : ℂ) ^ (k : ℤ))
        = ((Nat.card 𝓀[F] : ℂ) ^ ((2 * k : ℕ) : ℤ) *
            (Nat.card 𝓀[F] : ℂ) ^ (-(k : ℤ))) * (α : ℂ) ^ (k : ℤ) := by
            rw [← zpow_natCast (Nat.card 𝓀[F] : ℂ) (2 * k)]; ring
      _ = (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * (α : ℂ) ^ (k : ℤ) := by
          rw [← zpow_add₀ hq_ne, show (↑(2 * k) + -(k : ℤ) : ℤ) = k by omega]
  obtain ⟨ϖF, hϖF, hϖF_eq⟩ := (TauCeti.isUniformizer_iff_exists_irreducible F π).mp hπ
  have hsum_inr : ∑ y : 𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1),
      (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
        ((inertU11CosetRep σ hstar π hπ k (Sum.inr y) : U (canonicalInertSkewForm 2 E 1).val) *
          g_k) =
      (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * (α : ℂ) ^ (-(k : ℤ)) +
        ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
          ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) := by
    have hk_sub : 1 ≤ 2 * k - 1 := by omega
    have hlayer := sum_quotient_maximalIdeal_pow_eq (F := F) hk_sub hϖF
      (fun y : 𝒪[F] ⧸ 𝓂[F] ^ (2 * k - 1) ↦
        (v.1 : U (canonicalInertSkewForm 2 E 1).val → ℂ)
          ((inertU11CosetRep σ hstar π hπ k (Sum.inr y) :
            U (canonicalInertSkewForm 2 E 1).val) * g_k))
      ((Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * (α : ℂ) ^ (-(k : ℤ)))
      (fun j ↦ (Nat.card 𝓀[F] : ℂ) ^ (-((k : ℤ) - 1 - (j : ℤ))) *
        (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)))
      (fun y hy ↦ by
        rw [inertU11CosetRep_inr]
        exact inertU11SphericalVec_weyl_unipotent_cartan_mem σ hσ hstar α hπ hk hy)
      (fun j hj y u hu hy ↦ by
        rw [inertU11CosetRep_inr]
        exact inertU11SphericalVec_weyl_unipotent_cartan_val σ hσ hstar α hπ hj hϖF_eq hu hy)
    rw [hlayer]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
    calc ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (2 * k - 1 - j - 1) *
          ((Nat.card 𝓀[F] : ℂ) ^ (-((k : ℤ) - 1 - (j : ℤ))) *
            (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)))
        = ((Nat.card 𝓀[F] : ℂ) - 1) *
            ((Nat.card 𝓀[F] : ℂ) ^ ((2 * k - 1 - j - 1 : ℕ) : ℤ) *
              (Nat.card 𝓀[F] : ℂ) ^ (-((k : ℤ) - 1 - (j : ℤ)))) *
            (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) := by
            rw [zpow_natCast]; ring
      _ = ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
            (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) := by
          rw [← zpow_add₀ hq_ne, show (↑(2 * k - 1 - j - 1) + -((k : ℤ) - 1 - ↑j) : ℤ) =
            (k : ℤ) - 1 by omega]
  rw [hsum_inl, hsum_inr]
  ring

/-- Cleared-denominator polynomial identity connecting the Hecke eigenvalue sum to the Macdonald
numerator `(q_F α - 1) α^k + (α - q_F) α^(-k)`. -/
theorem inertU11_heckeEigenvalue_mul_sub_one (q : ℂ) (α : ℂˣ) {k : ℕ} (hk : 1 ≤ k) :
    ((α : ℂ) - 1) * (q ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
        (q - 1) * q ^ ((k : ℤ) - 1) *
          ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) =
      q ^ ((k : ℤ) - 1) * ((q * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
        ((α : ℂ) - q) * (α : ℂ) ^ (-(k : ℤ))) := by
  have hα : (α : ℂ) ≠ 0 := Units.ne_zero α
  have htel : ((α : ℂ) - 1) *
      ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) =
      (α : ℂ) ^ (k : ℤ) - (α : ℂ) * (α : ℂ) ^ (-(k : ℤ)) := by
    have hsplit : ((α : ℂ) - 1) *
        ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) =
        (∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - (j : ℤ))) -
          (∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]; simp only [one_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (k : ℤ) - (j : ℤ) = 1 + ((k : ℤ) - 1 - (j : ℤ)) by omega, zpow_add₀ hα, zpow_one]
    have hm1 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
    have hs1 : ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - (j : ℤ)) =
        (α : ℂ) ^ (k : ℤ) + ∑ j ∈ Finset.range (2 * k - 2),
          (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) := by
      rw [hm1, Finset.sum_range_succ', add_comm]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by congr 1; push_cast; omega
    have hs2 : ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)) =
        (∑ j ∈ Finset.range (2 * k - 2), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) +
          (α : ℂ) * (α : ℂ) ^ (-(k : ℤ)) := by
      rw [hm1, Finset.sum_range_succ]; congr 1; rw [← zpow_one_add₀ hα]; congr 1; omega
    rw [hsplit, hs1, hs2]; ring
  have hqk : q ^ (k : ℤ) = q * q ^ ((k : ℤ) - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [show (m.succ : ℤ) - 1 = m by omega, zpow_natCast, zpow_natCast, pow_succ']
  calc ((α : ℂ) - 1) * (q ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
        (q - 1) * q ^ ((k : ℤ) - 1) *
          ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ)))
      = ((α : ℂ) - 1) * q ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
          (q - 1) * q ^ ((k : ℤ) - 1) *
            (((α : ℂ) - 1) *
              ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) := by ring
    _ = ((α : ℂ) - 1) * (q * q ^ ((k : ℤ) - 1)) *
          ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
          (q - 1) * q ^ ((k : ℤ) - 1) * ((α : ℂ) ^ (k : ℤ) - (α : ℂ) * (α : ℂ) ^ (-(k : ℤ))) := by
          rw [htel, ← hqk]
    _ = q ^ ((k : ℤ) - 1) * ((q * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
          ((α : ℂ) - q) * (α : ℂ) ^ (-(k : ℤ))) := by ring

/-- **Abstract inert $U(1, 1)$ Macdonald formula from spherical Hecke eigenvalues**: for any
representation `(ρ, v, φ)` of `U(J₂)` whose spherical vector `v` satisfies `φ v = 1` and has
the unramified principal-series Hecke eigenvalue at `g_k`, `smoothMatrixCoeff ρ v φ g_k` obeys
the cleared-denominator Macdonald formula. -/
theorem inertU11_macdonald_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (U (canonicalInertSkewForm 2 E 1).val) V)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z) (α : ℂˣ)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (v : invariants (ρ.comp (inertU11OpenCompact E).toSubgroup.subtype))
    (φ : invariants (ρ.smoothDual.comp (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) (k : ℕ)
    (heig : k = 0 ∨
      let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val))
          (inertU11OpenCompact E).toSubgroup (inertU11OpenCompact E).toSubgroup :=
        OpenSubgroup.isHeckeTriple_top (inertU11OpenCompact E)
          (isCompact_inertU11OpenCompact σ hstar)
      let D := HeckeCoset.mk (inertU11OpenCompact E).toSubgroup
        (inertU11OpenCompact E).toSubgroup
        ⟨inertU11CartanDiag σ hstar π (k : ℤ), Submonoid.mem_top _⟩
      HeckeCosetModule.single ℂ D 1 • v =
        ((Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
          ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
            ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) • v) :
    ((α : ℂ) - 1) * (((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ)) *
        smoothMatrixCoeff ρ v.1 φ.1 (inertU11CartanDiag σ hstar π (k : ℤ)) =
      ((Nat.card 𝓀[F] : ℂ) * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
        ((α : ℂ) - (Nat.card 𝓀[F] : ℂ)) * (α : ℂ) ^ (-(k : ℤ)) := by
  by_cases hk : k = 0
  · subst hk
    have h1 : inertU11CartanDiag σ hstar π ((0 : ℕ) : ℤ) = 1 := by
      apply Subtype.ext; apply Units.ext
      rw [inertU11CartanDiag_coe]; ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;> simp
    rw [h1, smoothMatrixCoeff_apply, map_one, one_apply_eq_self, hφ1, mul_one]
    simp only [CharP.cast_eq_zero, zpow_zero, neg_zero]
    ring
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    rcases heig with rfl | heig
    · exact absurd rfl hk
    let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val))
        (inertU11OpenCompact E).toSubgroup (inertU11OpenCompact E).toSubgroup :=
      OpenSubgroup.isHeckeTriple_top (inertU11OpenCompact E) (isCompact_inertU11OpenCompact σ hstar)
    let D := HeckeCoset.mk (inertU11OpenCompact E).toSubgroup (inertU11OpenCompact E).toSubgroup
      ⟨inertU11CartanDiag σ hstar π (k : ℤ), Submonoid.mem_top _⟩
    have hpair := hecke_single_smul_pairing_of_mem_invariants ρ (inertU11OpenCompact E)
      (isCompact_inertU11OpenCompact σ hstar) v φ (inertU11CartanDiag σ hstar π (k : ℤ))
    dsimp only at hpair
    rw [heig] at hpair
    change (φ.1 : Module.Dual ℂ V) (_ • v.1) = _ at hpair
    rw [map_smul, hφ1, smul_eq_mul, mul_one] at hpair
    have hdeg := inertU11_doubleCoset_degree σ hσ hstar hπ k
    simp only [hk, ↓reduceIte] at hdeg
    have hdegC : (D.degree : ℂ) =
        ((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) ^ (2 * k - 1) := by
      change ((HeckeCoset.mk (inertUnitaryCompact _) (inertUnitaryCompact _) _).degree : ℂ) = _
      rw [hdeg]; push_cast; rfl
    rw [hdegC] at hpair
    have hq_ne : (Nat.card 𝓀[F] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := 𝓀[F])).ne'
    have hqk_ne : (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) ≠ 0 := zpow_ne_zero _ hq_ne
    have hpow2k : (Nat.card 𝓀[F] : ℂ) ^ (2 * k - 1) =
        (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ hq_ne]
      congr 1; omega
    have hmul : ((α : ℂ) - 1) * (((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) ^ (2 * k - 1) *
          smoothMatrixCoeff ρ v.1 φ.1 (inertU11CartanDiag σ hstar π (k : ℤ))) =
        (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
          (((Nat.card 𝓀[F] : ℂ) * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
            ((α : ℂ) - (Nat.card 𝓀[F] : ℂ)) * (α : ℂ) ^ (-(k : ℤ))) := by
      rw [← hpair, inertU11_heckeEigenvalue_mul_sub_one (Nat.card 𝓀[F] : ℂ) α hk1]
    apply mul_left_cancel₀ hqk_ne
    calc (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
          (((α : ℂ) - 1) * (((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ)) *
            smoothMatrixCoeff ρ v.1 φ.1 (inertU11CartanDiag σ hstar π (k : ℤ)))
        = ((α : ℂ) - 1) * (((Nat.card 𝓀[F] : ℂ) + 1) *
            ((Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ)) *
            smoothMatrixCoeff ρ v.1 φ.1 (inertU11CartanDiag σ hstar π (k : ℤ))) := by ring
      _ = ((α : ℂ) - 1) * (((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) ^ (2 * k - 1) *
            smoothMatrixCoeff ρ v.1 φ.1 (inertU11CartanDiag σ hstar π (k : ℤ))) := by
            rw [← hpow2k]
      _ = (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
            (((Nat.card 𝓀[F] : ℂ) * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
              ((α : ℂ) - (Nat.card 𝓀[F] : ℂ)) * (α : ℂ) ^ (-(k : ℤ))) := hmul

private lemma inertU11_hecke_single_smul_smoothSphericalVec (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π) {k : ℕ} (hk : 1 ≤ k) :
    let K₂ := (inertU11OpenCompact E).toSubgroup
    let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val)) K₂ K₂ :=
      OpenSubgroup.isHeckeTriple_top (inertU11OpenCompact E) (isCompact_inertU11OpenCompact σ hstar)
    let D := HeckeCoset.mk K₂ K₂ ⟨inertU11CartanDiag σ hstar π (k : ℤ), Submonoid.mem_top _⟩
    HeckeCosetModule.single ℂ D 1 • inertU11SmoothSphericalVec σ hσ hstar α =
      ((Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) * ((α : ℂ) ^ (k : ℤ) + (α : ℂ) ^ (-(k : ℤ))) +
        ((Nat.card 𝓀[F] : ℂ) - 1) * (Nat.card 𝓀[F] : ℂ) ^ ((k : ℤ) - 1) *
          ∑ j ∈ Finset.range (2 * k - 1), (α : ℂ) ^ ((k : ℤ) - 1 - (j : ℤ))) •
        inertU11SmoothSphericalVec σ hσ hstar α := by
  intro K₂ _ D
  have hsmul := inertU11_hecke_single_smul_sphericalVec σ hσ hstar α hπ hk
  apply Subtype.ext; apply Subtype.ext
  have hcoe : ((HeckeCosetModule.single ℂ D 1 • inertU11SmoothSphericalVec σ hσ hstar α).1 :
      parabolicIndSubmodule (inertU11Borel E) (inertU11BorelDiagHom E)
        (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))) =
      ((HeckeCosetModule.single ℂ D 1 • inertU11SphericalVec σ hσ hstar α).1 :
        parabolicIndSubmodule (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))) := by
    rw [coe_hecke_single_smul_invariants_decomp, coe_hecke_single_smul_invariants_decomp]
    push_cast; rfl
  exact hcoe.trans (congrArg Subtype.val hsmul)

/-- **Cleared-denominator Macdonald formula for the unramified $U(1, 1)(E/F)$ spherical
matrix coefficient** (valid for ALL $\alpha \in \mathbb{C}^\times$, including $\alpha = \pm 1$,
and ALL $k \in \mathbb{N}$):
$$(\alpha - 1)(q_F + 1) q_F^k \, \Phi_\alpha(g_k) =
(q_F \alpha - 1)\alpha^k + (\alpha - q_F)\alpha^{-k}.$$ -/
theorem inertU11_macdonald_formula (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) (α : ℂˣ) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1) (k : ℕ) :
    ((α : ℂ) - 1) * (((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ)) *
        smoothMatrixCoeff
          (parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
            (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep
          (inertU11SmoothSphericalVec σ hσ hstar α).1 φ.1
          (inertU11CartanDiag σ hstar π (k : ℤ)) =
      ((Nat.card 𝓀[F] : ℂ) * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
        ((α : ℂ) - (Nat.card 𝓀[F] : ℂ)) * (α : ℂ) ^ (-(k : ℤ)) := by
  let ρ := parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
    (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))
  refine inertU11_macdonald_of_eigen ρ.smoothRep σ hσ hstar α hπ
    (inertU11SmoothSphericalVec σ hσ hstar α) φ hφ1 k ?_
  by_cases hk : k = 0
  · exact Or.inl hk
  · exact Or.inr (inertU11_hecke_single_smul_smoothSphericalVec σ hσ hstar α hπ
      (Nat.one_le_iff_ne_zero.mpr hk))

/-- **Closed-form Macdonald formula for $\alpha \ne 1$**:
$$\Phi_\alpha(g_k) = \frac{1}{(q_F + 1) q_F^k}
\frac{(q_F \alpha - 1)\alpha^k + (\alpha - q_F)\alpha^{-k}}{\alpha - 1}.$$ -/
theorem inertU11_macdonald_closed_form (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1)
    (hstar : ∀ z : E, star z = σ z) {α : ℂˣ} (hα : (α : ℂ) ≠ 1) {π : Fˣ}
    (hπ : TauCeti.IsUniformizer (K := F) π)
    (φ : invariants
      ((parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
          (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep.smoothDual.comp
        (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ _) (inertU11SmoothSphericalVec σ hσ hstar α).1 = 1) (k : ℕ) :
    ((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) ^ (k : ℤ) *
        smoothMatrixCoeff
          (parabolicInd (inertU11Borel E) (inertU11BorelDiagHom E)
            (inertU11BorelModulus F E) (charRep (inertU11BorelChar E α))).smoothRep
          (inertU11SmoothSphericalVec σ hσ hstar α).1 φ.1
          (inertU11CartanDiag σ hstar π (k : ℤ)) =
      (((Nat.card 𝓀[F] : ℂ) * (α : ℂ) - 1) * (α : ℂ) ^ (k : ℤ) +
        ((α : ℂ) - (Nat.card 𝓀[F] : ℂ)) * (α : ℂ) ^ (-(k : ℤ))) / ((α : ℂ) - 1) := by
  have h := inertU11_macdonald_formula σ hσ hstar α hπ φ hφ1 k
  rw [eq_div_iff (sub_ne_zero.mpr hα)]
  linear_combination h

private lemma inertU11_macdonald_k1_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (U (canonicalInertSkewForm 2 E 1).val) V)
    (σ : E ≃ₐ[F] E) (hσ : σ ≠ 1) (hstar : ∀ z : E, star z = σ z)
    {π : Fˣ} (hπ : TauCeti.IsUniformizer (K := F) π)
    (v : invariants (ρ.comp (inertU11OpenCompact E).toSubgroup.subtype))
    (φ : invariants (ρ.smoothDual.comp (inertU11OpenCompact E).toSubgroup.subtype))
    (hφ1 : (φ.1 : Module.Dual ℂ V) v.1 = 1) {c : ℂ}
    (heig :
      let K₂ := (inertU11OpenCompact E).toSubgroup
      let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val)) K₂ K₂ :=
        OpenSubgroup.isHeckeTriple_top (inertU11OpenCompact E)
          (isCompact_inertU11OpenCompact σ hstar)
      let D := HeckeCoset.mk K₂ K₂ ⟨inertU11CartanDiag σ hstar π 1, Submonoid.mem_top _⟩
      HeckeCosetModule.single ℂ D 1 • v = c • v) :
    ((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) *
      smoothMatrixCoeff ρ v.1 φ.1 (inertU11CartanDiag σ hstar π 1) = c := by
  let _ : IsHeckeTriple (⊤ : Submonoid (U (canonicalInertSkewForm 2 E 1).val))
      (inertU11OpenCompact E).toSubgroup (inertU11OpenCompact E).toSubgroup :=
    OpenSubgroup.isHeckeTriple_top _ (isCompact_inertU11OpenCompact σ hstar)
  let D := HeckeCoset.mk (inertU11OpenCompact E).toSubgroup (inertU11OpenCompact E).toSubgroup
    ⟨inertU11CartanDiag σ hstar π 1, Submonoid.mem_top _⟩
  have hpair := hecke_single_smul_pairing_of_mem_invariants ρ (inertU11OpenCompact E)
    (isCompact_inertU11OpenCompact σ hstar) v φ (inertU11CartanDiag σ hstar π 1)
  dsimp only at hpair
  rw [heig] at hpair
  change (φ.1 : Module.Dual ℂ V) (c • v.1) = _ at hpair
  rw [map_smul, hφ1, smul_eq_mul, mul_one] at hpair
  have hdeg := inertU11_doubleCoset_degree σ hσ hstar hπ 1
  have hdegC : (D.degree : ℂ) = ((Nat.card 𝓀[F] : ℂ) + 1) * (Nat.card 𝓀[F] : ℂ) := by
    change ((HeckeCoset.mk (inertUnitaryCompact _) (inertUnitaryCompact _)
      ⟨inertU11CartanDiag σ hstar π ((1 : ℕ) : ℤ), Submonoid.mem_top _⟩).degree : ℂ) = _
    rw [hdeg]; simp
  rw [hdegC] at hpair
  exact hpair.symm

end HeckeEigenvalueAndMacdonald

section Witnesses

private lemma dyadicSqrtFive_frobenius_involutive (x : TauCeti.DyadicSqrtFive) :
    TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
      (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x) = x := by
  obtain ⟨a, b, rfl⟩ := TauCeti.DyadicSqrtFive.exists_eq_add_mul_sqrtFive x
  simp [map_add, map_mul, AlgEquiv.commutes, TauCeti.DyadicSqrtFive.frobeniusAlgEquiv_sqrtFive]

@[instance_reducible] private noncomputable def dyadicSqrtFiveStarRing :
    StarRing TauCeti.DyadicSqrtFive where
  star := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
  star_involutive := dyadicSqrtFive_frobenius_involutive
  star_mul a b := by rw [map_mul, mul_comm]
  star_add := map_add _

/-- Concrete dyadic ($p = 2$, residue characteristic $2$) non-vacuity witness for the
unramified $U(1, 1)$ Macdonald formula over $\mathbb{Q}_2(\sqrt{5})/\mathbb{Q}_2$ at $k = 1$
and $q_F = 2$, including the unconditional evaluation $\Phi_1(g_1) = 5/6$ at $\alpha = 1$. -/
theorem witness_inertU11_macdonald_dyadic (α : ℂˣ) :
    ∃ (starE : StarRing TauCeti.DyadicSqrtFive)
      (hstar : ∀ x : TauCeti.DyadicSqrtFive, @Star.star _ starE.toStar x =
        TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x),
      let _ := starE
      let σ := TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive)
      let π₂ : ℚ_[2]ˣ := Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)
      ∃ φ : invariants
          ((parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
              (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
              (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
              (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive α))).smoothRep.smoothDual.comp
            (inertU11OpenCompact TauCeti.DyadicSqrtFive).toSubgroup.subtype),
        (φ.1 : Module.Dual ℂ _)
          (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar α).1 = 1 ∧
        ((α : ℂ) - 1) * (6 : ℂ) * smoothMatrixCoeff
            (parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
              (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
              (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
              (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive α))).smoothRep
            (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar α).1 φ.1
            (inertU11CartanDiag σ hstar π₂ 1) =
          (2 * (α : ℂ) - 1) * (α : ℂ) + ((α : ℂ) - 2) * (α : ℂ)⁻¹ ∧
        ((α : ℂ) = 1 → smoothMatrixCoeff
            (parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
              (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
              (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
              (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive α))).smoothRep
            (inertU11SmoothSphericalVec σ dyadic_frobenius_ne_one hstar α).1 φ.1
            (inertU11CartanDiag σ hstar π₂ 1) = 5 / 6) := by
  let _ : StarRing TauCeti.DyadicSqrtFive := dyadicSqrtFiveStarRing
  have hstar_eq : ∀ x : TauCeti.DyadicSqrtFive,
      @Star.star _ dyadicSqrtFiveStarRing.toStar x =
        TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive) x := fun _ ↦ rfl
  refine ⟨dyadicSqrtFiveStarRing, hstar_eq, ?_⟩
  have hπ : TauCeti.IsUniformizer (K := ℚ_[2])
      (Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)) :=
    TauCeti.Padic.isUniformizer_natCast_self 2
  have hq : (Nat.card 𝓀[ℚ_[2]] : ℂ) = 2 := by rw [Padic.natCard_residueField]; norm_num
  have hex_φ := inertU11_exists_sphericalDual
    (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive))
    dyadic_frobenius_ne_one hstar_eq α
  rcases hex_φ with ⟨φ, hφ1⟩
  let s₀ := smoothMatrixCoeff
    (parabolicInd (inertU11Borel TauCeti.DyadicSqrtFive)
      (inertU11BorelDiagHom TauCeti.DyadicSqrtFive)
      (inertU11BorelModulus ℚ_[2] TauCeti.DyadicSqrtFive)
      (charRep (inertU11BorelChar TauCeti.DyadicSqrtFive α))).smoothRep
    (inertU11SmoothSphericalVec
      (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive))
      dyadic_frobenius_ne_one hstar_eq α).1 φ.1
    (inertU11CartanDiag
      (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive))
      hstar_eq (Units.mk0 ((2 : ℕ) : ℚ_[2]) (Nat.cast_ne_zero.mpr two_ne_zero)) 1)
  refine ⟨φ, hφ1, ?_, ?_⟩
  · have hm := inertU11_macdonald_formula
      (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive))
      dyadic_frobenius_ne_one hstar_eq α hπ φ hφ1 1
    have h1 : (((Nat.card 𝓀[ℚ_[2]] : ℂ) + 1) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ ((1 : ℕ) : ℤ)) = 6 := by
      rw [hq]; norm_num
    have h2 : ((Nat.card 𝓀[ℚ_[2]] : ℂ) * (α : ℂ) - 1) * (α : ℂ) ^ ((1 : ℕ) : ℤ) +
        ((α : ℂ) - (Nat.card 𝓀[ℚ_[2]] : ℂ)) * (α : ℂ) ^ (-((1 : ℕ) : ℤ)) =
        (2 * (α : ℂ) - 1) * (α : ℂ) + ((α : ℂ) - 2) * (α : ℂ)⁻¹ := by
      rw [hq]; simp
    calc ((α : ℂ) - 1) * (6 : ℂ) * s₀
        = ((α : ℂ) - 1) * (((Nat.card 𝓀[ℚ_[2]] : ℂ) + 1) *
            (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ ((1 : ℕ) : ℤ)) * s₀ := by rw [← h1]
      _ = ((Nat.card 𝓀[ℚ_[2]] : ℂ) * (α : ℂ) - 1) * (α : ℂ) ^ ((1 : ℕ) : ℤ) +
            ((α : ℂ) - (Nat.card 𝓀[ℚ_[2]] : ℂ)) * (α : ℂ) ^ (-((1 : ℕ) : ℤ)) := hm
      _ = (2 * (α : ℂ) - 1) * (α : ℂ) + ((α : ℂ) - 2) * (α : ℂ)⁻¹ := h2
  · intro hα1
    have hsm := inertU11_hecke_single_smul_smoothSphericalVec
      (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive))
      dyadic_frobenius_ne_one hstar_eq α hπ (k := 1) le_rfl
    have hval : ((Nat.card 𝓀[ℚ_[2]] : ℂ) ^ ((1 : ℕ) : ℤ) *
          ((α : ℂ) ^ ((1 : ℕ) : ℤ) + (α : ℂ) ^ (-((1 : ℕ) : ℤ))) +
          ((Nat.card 𝓀[ℚ_[2]] : ℂ) - 1) * (Nat.card 𝓀[ℚ_[2]] : ℂ) ^ (((1 : ℕ) : ℤ) - 1) *
            ∑ j ∈ Finset.range (2 * 1 - 1), (α : ℂ) ^ (((1 : ℕ) : ℤ) - 1 - (j : ℤ))) =
        5 := by rw [hq, hα1]; simp; norm_num
    rw [hval] at hsm
    have h1 := inertU11_macdonald_k1_of_eigen _
      (TauCeti.frobeniusAlgEquiv (K := ℚ_[2]) (L := TauCeti.DyadicSqrtFive))
      dyadic_frobenius_ne_one hstar_eq hπ _ φ hφ1 hsm
    have hL : ((Nat.card 𝓀[ℚ_[2]] : ℂ) + 1) * (Nat.card 𝓀[ℚ_[2]] : ℂ) = 6 := by rw [hq]; norm_num
    apply mul_left_cancel₀ (by norm_num : (6 : ℂ) ≠ 0)
    calc (6 : ℂ) * s₀ = ((Nat.card 𝓀[ℚ_[2]] : ℂ) + 1) * (Nat.card 𝓀[ℚ_[2]] : ℂ) * s₀ := by
          rw [← hL]
      _ = 5 := h1
      _ = 6 * (5 / 6) := by norm_num

end Witnesses

end InertU11HeckeAndMacdonald

end UnitaryDoubling
