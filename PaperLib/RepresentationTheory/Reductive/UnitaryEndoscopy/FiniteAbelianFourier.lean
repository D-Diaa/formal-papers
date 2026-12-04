module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

/-!
# Finite-Abelian Complex Character Orthogonality, Dual Cardinality, and Fourier Inversion

Develops the complex character group `AddChar (Additive D) ℂ` (equivalently `D →* ℂˣ`) for an
arbitrary finite commutative group `D`, proving first and second orthogonality relations,
existence of separating characters via `CharacterModule`, exact dual cardinality
`Fintype.card (AddChar (Additive D) ℂ) = Fintype.card D`, exact Fourier inversion, and the
Plancherel identity, all unconditionally under standard Lean axioms.
-/

public section

namespace PaperLib.UnitaryEndoscopy

/-! ### Part 1: Finite-Abelian Group Character Orthogonality & Fourier Inversion -/

section FiniteAbelianFourier

/-- Canonical equivalence between complex multiplicative characters `D →* ℂˣ` and additive
characters `AddChar (Additive D) ℂ` for any commutative group `D`. -/
def homUnitsEquivAddChar (D : Type*) [CommGroup D] :
    (D →* ℂˣ) ≃ AddChar (Additive D) ℂ where
  toFun χ :=
    { toFun := fun a ↦ (χ (Additive.toMul a) : ℂ)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y ↦ by simp }
  invFun ψ :=
    { toFun := fun d ↦
        ⟨ψ (Additive.ofMul d), ψ (Additive.ofMul d⁻¹),
          by rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one,
            AddChar.map_zero_eq_one],
          by rw [← AddChar.map_add_eq_mul, ← ofMul_mul, inv_mul_cancel, ofMul_one,
            AddChar.map_zero_eq_one]⟩
      map_one' := Units.ext (by simp)
      map_mul' := fun x y ↦ Units.ext (by
        change ψ (Additive.ofMul (x * y)) = ψ (Additive.ofMul x) * ψ (Additive.ofMul y)
        rw [ofMul_mul, AddChar.map_add_eq_mul]) }
  left_inv χ := by
    ext d
    rfl
  right_inv ψ := by
    ext a
    rfl

@[simp]
theorem homUnitsEquivAddChar_apply {D : Type*} [CommGroup D] (χ : D →* ℂˣ) (d : D) :
    homUnitsEquivAddChar D χ (Additive.ofMul d) = (χ d : ℂ) := by rfl

@[simp]
theorem homUnitsEquivAddChar_symm_apply {D : Type*} [CommGroup D]
    (ψ : AddChar (Additive D) ℂ) (d : D) :
    ((homUnitsEquivAddChar D).symm ψ d : ℂ) = ψ (Additive.ofMul d) := by rfl

theorem homUnitsEquivAddChar_one {D : Type*} [CommGroup D] :
    homUnitsEquivAddChar D 1 = 0 := by
  ext a
  rfl

theorem homUnitsEquivAddChar_mul {D : Type*} [CommGroup D] (χ₁ χ₂ : D →* ℂˣ) :
    homUnitsEquivAddChar D (χ₁ * χ₂) =
      homUnitsEquivAddChar D χ₁ + homUnitsEquivAddChar D χ₂ := by
  ext a
  rfl

theorem homUnitsEquivAddChar_inv {D : Type*} [CommGroup D] (χ : D →* ℂˣ) :
    homUnitsEquivAddChar D χ⁻¹ = -homUnitsEquivAddChar D χ := by
  ext a
  have h1 : (χ (Additive.toMul a) : ℂ) * ((χ (Additive.toMul a))⁻¹ : ℂˣ) = 1 := by
    exact_mod_cast Units.mul_inv (χ (Additive.toMul a))
  have h2 : (homUnitsEquivAddChar D χ) a * (homUnitsEquivAddChar D χ) (-a) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  exact mul_left_cancel₀ (Units.ne_zero _) (h1.trans h2.symm)

/-- The complex character group `D →* ℂˣ` of any finite abelian group `D` is finite. -/
theorem finite_hom_complexUnits (D : Type*) [CommGroup D] [Finite D] :
    Finite (D →* ℂˣ) :=
  Finite.of_equiv (AddChar (Additive D) ℂ) (homUnitsEquivAddChar D).symm

/-- Every complex character value on a finite abelian group lies on the unit circle. -/
theorem norm_addChar_apply_eq_one {D : Type*} [CommGroup D] [Finite D]
    (ψ : AddChar (Additive D) ℂ) (d : D) :
    ‖ψ (Additive.ofMul d)‖ = 1 := by
  let _ : Fintype D := Fintype.ofFinite D
  have hpow : (ψ (Additive.ofMul d)) ^ Fintype.card D = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, ← ofMul_pow, pow_card_eq_one, ofMul_one,
      AddChar.map_zero_eq_one]
  have hnorm_pow : ‖ψ (Additive.ofMul d)‖ ^ Fintype.card D = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hpos : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨1⟩
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnorm_pow

/-- Complex conjugation of a character on a finite abelian group equals inversion. -/
theorem star_addChar_apply {D : Type*} [CommGroup D] [Finite D]
    (ψ : AddChar (Additive D) ℂ) (d : D) :
    starRingEnd ℂ (ψ (Additive.ofMul d)) = ψ (Additive.ofMul d⁻¹) := by
  have hmul_star : ψ (Additive.ofMul d) * starRingEnd ℂ (ψ (Additive.ofMul d)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addChar_apply_eq_one]
    norm_num
  have hmul_inv : ψ (Additive.ofMul d) * ψ (Additive.ofMul d⁻¹) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one,
      AddChar.map_zero_eq_one]
  have hne : ψ (Additive.ofMul d) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul_inv
    exact zero_ne_one hmul_inv
  exact mul_left_cancel₀ hne (hmul_star.trans hmul_inv.symm)

/-- **First Orthogonality Relation**: the sum of a character `ψ` over a finite abelian group `D`
equals `|D|` if `ψ = 0` and `0` otherwise. -/
theorem sum_char_apply_eq_ite {D : Type*} [CommGroup D] [Fintype D]
    (ψ : AddChar (Additive D) ℂ) :
    ∑ d : D, ψ (Additive.ofMul d) = if ψ = 0 then (Fintype.card D : ℂ) else 0 := by
  by_cases hψ : ψ = 0
  · subst hψ
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hψ]
    have hex : ∃ d₀ : D, ψ (Additive.ofMul d₀) ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hψ
      ext a
      exact hall (Additive.toMul a)
    obtain ⟨d₀, hd₀⟩ := hex
    have hshift : ψ (Additive.ofMul d₀) * (∑ d : D, ψ (Additive.ofMul d)) =
        ∑ d : D, ψ (Additive.ofMul d) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft d₀) _ _ fun d ↦ ?_
      change ψ (Additive.ofMul d₀) * ψ (Additive.ofMul d) = ψ (Additive.ofMul (d₀ * d))
      rw [ofMul_mul, AddChar.map_add_eq_mul]
    have hmul : (ψ (Additive.ofMul d₀) - 1) * (∑ d : D, ψ (Additive.ofMul d)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hd₀)

private noncomputable def ratAddCircleToReal : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    (Rat.castHom ℝ).toAddMonoidHom fun x hx ↦ by
      rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨n, rfl⟩
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩

private theorem ratAddCircleToReal_injective : Function.Injective ratAddCircleToReal := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine QuotientAddGroup.induction_on x (fun q hq ↦ ?_) hx
  change (QuotientAddGroup.mk (s := AddSubgroup.zmultiples (1 : ℝ)) (q : ℝ)) = 0 at hq
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hq
  rcases hq with ⟨n, hn⟩
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine ⟨n, Rat.cast_injective (α := ℝ) ?_⟩
  simpa using hn

private theorem addCircle_toCircle_eq_one_iff (x : AddCircle (1 : ℝ)) :
    (AddCircle.toCircle x : ℂ) = 1 ↔ x = 0 := by
  refine QuotientAddGroup.induction_on x fun r ↦ ?_
  change (AddCircle.toCircle (r : AddCircle (1 : ℝ)) : ℂ) = 1 ↔
    (r : AddCircle (1 : ℝ)) = 0
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_eq_one_iff,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hrc : (r : ℂ) = (n : ℂ) := by
      apply mul_left_cancel₀ h2pi
      push_cast at hn ⊢
      linear_combination hn
    have hr : r = (n : ℝ) := by exact_mod_cast hrc
    simp [hr]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hr : r = (n : ℝ) := by simpa using hn.symm
    rw [hr]
    push_cast
    ring

/-- **Character Separation**: for every nontrivial element `d ≠ 1` in a commutative group `D`,
there exists a complex character `ψ : AddChar (Additive D) ℂ` with `ψ (Additive.ofMul d) ≠ 1`. -/
theorem exists_char_ne_one {D : Type*} [CommGroup D] {d : D} (hd : d ≠ 1) :
    ∃ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul d) ≠ 1 := by
  have hd0 : Additive.ofMul d ≠ (0 : Additive D) := fun h ↦ hd (Additive.ofMul.injective h)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hd0
  let ψ : AddChar (Additive D) ℂ :=
    { toFun := fun a ↦ (AddCircle.toCircle (ratAddCircleToReal (c a)) : ℂ)
      map_zero_eq_one' := by
        simp [AddCircle.toCircle_zero]
      map_add_eq_mul' := fun x y ↦ by
        simp [map_add, AddCircle.toCircle_add] }
  refine ⟨ψ, fun h1 ↦ hc ?_⟩
  have hreal : ratAddCircleToReal (c (Additive.ofMul d)) = 0 :=
    (addCircle_toCircle_eq_one_iff _).mp h1
  exact ratAddCircleToReal_injective (by simpa using hreal)

/-- **Second Orthogonality Relation**: the sum of `ψ (Additive.ofMul d)` over all complex
characters `ψ` of a finite abelian group `D` equals `|D̂|` if `d = 1` and `0` otherwise. -/
theorem sum_dual_apply_eq_ite {D : Type*} [CommGroup D] [Finite D] [DecidableEq D] (d : D) :
    ∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul d) =
      if d = 1 then (Fintype.card (AddChar (Additive D) ℂ) : ℂ) else 0 := by
  by_cases hd : d = 1
  · subst hd
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
    obtain ⟨ψ₀, hψ₀⟩ := exists_char_ne_one hd
    have hshift : ψ₀ (Additive.ofMul d) * (∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul d)) =
        ∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul d) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft ψ₀) _ _ fun ψ ↦ ?_
      change ψ₀ (Additive.ofMul d) * ψ (Additive.ofMul d) = (ψ₀ + ψ) (Additive.ofMul d)
      rfl
    have hmul : (ψ₀ (Additive.ofMul d) - 1) *
        (∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul d)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hψ₀)

/-- **Dual Cardinality Theorem**: for every finite abelian group `D`,
`|AddChar (Additive D) ℂ| = |D|`. -/
theorem card_addChar_eq_card (D : Type*) [CommGroup D] [Fintype D] :
    Fintype.card (AddChar (Additive D) ℂ) = Fintype.card D := by
  classical
  have hdouble : (Fintype.card (AddChar (Additive D) ℂ) : ℂ) = (Fintype.card D : ℂ) := by
    calc (Fintype.card (AddChar (Additive D) ℂ) : ℂ)
        = ∑ d : D, (if d = 1 then (Fintype.card (AddChar (Additive D) ℂ) : ℂ) else 0) := by
            simp
      _ = ∑ d : D, ∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul d) := by
            refine Finset.sum_congr rfl fun d _ ↦ (sum_dual_apply_eq_ite d).symm
      _ = ∑ ψ : AddChar (Additive D) ℂ, ∑ d : D, ψ (Additive.ofMul d) := Finset.sum_comm
      _ = ∑ ψ : AddChar (Additive D) ℂ, (if ψ = 0 then (Fintype.card D : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun ψ _ ↦ sum_char_apply_eq_ite ψ
      _ = (Fintype.card D : ℂ) := by simp
  exact Nat.cast_injective hdouble

/-- **Finite-Abelian Fourier Inversion**: every function `F : D → ℂ` on a finite abelian group
`D` is recovered from its Fourier transform by averaging over all characters. -/
theorem finiteAbelian_fourier_inversion {D : Type*} [CommGroup D] [Fintype D]
    (F : D → ℂ) (d : D) :
    (Fintype.card D : ℂ)⁻¹ *
      ∑ ψ : AddChar (Additive D) ℂ,
        ψ (Additive.ofMul d⁻¹) * (∑ x : D, ψ (Additive.ofMul x) * F x) = F d := by
  classical
  have hcard_ne : (Fintype.card D : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  have hsum : ∑ ψ : AddChar (Additive D) ℂ,
      ψ (Additive.ofMul d⁻¹) * (∑ x : D, ψ (Additive.ofMul x) * F x) =
      (Fintype.card D : ℂ) * F d := by
    calc ∑ ψ : AddChar (Additive D) ℂ,
          ψ (Additive.ofMul d⁻¹) * (∑ x : D, ψ (Additive.ofMul x) * F x)
        = ∑ ψ : AddChar (Additive D) ℂ,
            ∑ x : D, ψ (Additive.ofMul (d⁻¹ * x)) * F x := by
            refine Finset.sum_congr rfl fun ψ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [ofMul_mul, AddChar.map_add_eq_mul, mul_assoc]
      _ = ∑ x : D, ∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul (d⁻¹ * x)) * F x :=
            Finset.sum_comm
      _ = ∑ x : D, (∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul (d⁻¹ * x))) * F x := by
            refine Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ x : D, (if d⁻¹ * x = 1 then (Fintype.card D : ℂ) else 0) * F x := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [sum_dual_apply_eq_ite, card_addChar_eq_card]
      _ = ∑ x : D, (if x = d then (Fintype.card D : ℂ) * F x else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hxd : x = d
            · subst hxd; simp
            · have hne : d⁻¹ * x ≠ 1 := fun h ↦ hxd (by
                calc x = d * (d⁻¹ * x) := by group
                  _ = d := by rw [h, mul_one])
              simp [hxd, hne]
      _ = (Fintype.card D : ℂ) * F d := by simp
  rw [hsum, inv_mul_cancel_left₀ hcard_ne]

/-- **Finite-Abelian Plancherel / Parseval Identity**: for every `F : D → ℂ` on a finite
abelian group `D`, the $\ell^2$-energy of the Fourier transform equals `|D|` times the
$\ell^2$-energy of `F`. -/
theorem finiteAbelian_plancherel {D : Type*} [CommGroup D] [Fintype D] (F : D → ℂ) :
    ∑ ψ : AddChar (Additive D) ℂ, ‖∑ x : D, ψ (Additive.ofMul x) * F x‖ ^ 2 =
      (Fintype.card D : ℝ) * ∑ x : D, ‖F x‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hnormSq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hnormSq]
  calc ∑ ψ : AddChar (Additive D) ℂ,
        (∑ x : D, ψ (Additive.ofMul x) * F x) *
          starRingEnd ℂ (∑ y : D, ψ (Additive.ofMul y) * F y)
      = ∑ ψ : AddChar (Additive D) ℂ,
          ∑ x : D, ∑ y : D,
            ψ (Additive.ofMul (x * y⁻¹)) * (F x * starRingEnd ℂ (F y)) := by
          refine Finset.sum_congr rfl fun ψ _ ↦ ?_
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [map_mul, star_addChar_apply, ofMul_mul, AddChar.map_add_eq_mul]
          ring
    _ = ∑ x : D, ∑ y : D,
          (∑ ψ : AddChar (Additive D) ℂ, ψ (Additive.ofMul (x * y⁻¹))) *
            (F x * starRingEnd ℂ (F y)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ x : D, ∑ y : D,
          (if x = y then (Fintype.card D : ℂ) * (F x * starRingEnd ℂ (F y)) else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [sum_dual_apply_eq_ite, card_addChar_eq_card]
          by_cases hxy : x = y
          · subst hxy; simp
          · have hne : x * y⁻¹ ≠ 1 := fun h ↦ hxy (mul_inv_eq_one.mp h)
            simp [hxy, hne]
    _ = (Fintype.card D : ℂ) * ∑ x : D, F x * starRingEnd ℂ (F x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by simp

end FiniteAbelianFourier


end PaperLib.UnitaryEndoscopy
end
