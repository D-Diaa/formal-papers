module

public import PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.CongruenceQuotientsExpansion
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.SelbergKloostermanSpectralGap

open scoped MatrixGroups BigOperators
open PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.CongruenceQuotientsExpansion

/-! ### Section 1: Classical Kloosterman Sums, Twisted Multiplicativity, and Fourth-Moment Bound -/

/-- The standard additive character `x ↦ exp(2πi · x.val / c)` on `ZMod c`. -/
noncomputable def addCharExp (c : ℕ) (x : ZMod c) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (c : ℂ))

/-- Auxiliary helper declaration. -/
lemma addCharExp_zero (c : ℕ) : addCharExp c 0 = 1 := by
  simp [addCharExp]

/-- Auxiliary helper declaration. -/
lemma norm_addCharExp (c : ℕ) (x : ZMod c) : ‖addCharExp c x‖ = 1 := by
  unfold addCharExp
  have h : (2 * Real.pi * Complex.I * (x.val : ℂ) / (c : ℂ)) =
      (((2 * Real.pi * (x.val : ℝ) / (c : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Auxiliary helper declaration. -/
lemma addCharExp_add {c : ℕ} [NeZero c] (x y : ZMod c) :
    addCharExp c (x + y) = addCharExp c x * addCharExp c y := by
  unfold addCharExp
  rw [← Complex.exp_add]
  have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hdiv : (x.val : ℂ) + (y.val : ℂ) =
      ((x + y).val : ℂ) + (c : ℂ) * (((x.val + y.val) / c : ℕ) : ℂ) := by
    rw [ZMod.val_add]
    exact_mod_cast (Nat.mod_add_div (x.val + y.val) c).symm
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (c : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (c : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (c : ℂ) +
        (((x.val + y.val) / c : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc 2 * (Real.pi : ℂ) * Complex.I * (x.val : ℂ) / (c : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) / (c : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℂ) + (y.val : ℂ)) / (c : ℂ) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            (((x + y).val : ℂ) + (c : ℂ) * (((x.val + y.val) / c : ℕ) : ℂ)) / (c : ℂ) := by
          rw [hdiv]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((x + y).val : ℂ) / (c : ℂ) +
            (((x.val + y.val) / c : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          rw [mul_add, add_div]
          congr 1
          rw [mul_div_assoc, mul_comm (c : ℂ), mul_div_cancel_right₀ _ hc, mul_comm]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-- Auxiliary helper declaration. -/
lemma addCharExp_neg {c : ℕ} [NeZero c] (x : ZMod c) :
    addCharExp c (-x) = star (addCharExp c x) := by
  have h1 : addCharExp c x * addCharExp c (-x) = 1 := by
    rw [← addCharExp_add, add_neg_cancel, addCharExp_zero]
  have h2 : addCharExp c x * star (addCharExp c x) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_addCharExp]
    simp
  have hne : addCharExp c x ≠ 0 := by
    intro h
    have := norm_addCharExp c x
    simp [h] at this
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- Auxiliary helper declaration. -/
lemma sum_addCharExp_eq_ite {c : ℕ} [NeZero c] (a : ZMod c) :
    (∑ x : ZMod c, addCharExp c (a * x)) = if a = 0 then (c : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [addCharExp_zero, ZMod.card]
  · rw [ite_eq_right ha]
    have hne : addCharExp c a ≠ 1 := by
      intro h1
      rw [addCharExp, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨n, hn⟩
      have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (a.val : ℂ) / (c : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℂ) / (c : ℂ))
            = 2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (c : ℂ) := by ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
          _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
      have hmul : (a.val : ℂ) = (n : ℂ) * (c : ℂ) := by
        rwa [div_eq_iff hc0] at hdiv
      have hint : (a.val : ℤ) = n * (c : ℤ) := by
        exact_mod_cast hmul
      have hlt : (a.val : ℤ) < (c : ℤ) := by
        exact_mod_cast ZMod.val_lt a
      have hpos : (0 : ℤ) < (a.val : ℤ) := by
        exact_mod_cast Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      rcases le_or_gt n 0 with hn0 | hn1
      · nlinarith
      · nlinarith
    have hshift : addCharExp c a * (∑ x : ZMod c, addCharExp c (a * x)) =
        ∑ x : ZMod c, addCharExp c (a * x) := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod c, addCharExp c a * addCharExp c (a * x)
          = ∑ x : ZMod c, addCharExp c (a * (x + 1)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← addCharExp_add, mul_add, mul_one, add_comm]
        _ = ∑ x : ZMod c, addCharExp c (a * x) :=
            Equiv.sum_comp (Equiv.addRight (1 : ZMod c)) (fun x => addCharExp c (a * x))
    have hzero : (addCharExp c a - 1) * (∑ x : ZMod c, addCharExp c (a * x)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Classical Kloosterman sum `S(m, n; c) = ∑_{x ∈ (ℤ/cℤ)ˣ} e_c(m x + n x⁻¹)`. -/
noncomputable def kloostermanSum (c : ℕ) [NeZero c] (m n : ZMod c) : ℂ :=
  ∑ x : (ZMod c)ˣ, addCharExp c (m * (x : ZMod c) + n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- Symmetry of Kloosterman sums: `S(m, n; c) = S(n, m; c)`. -/
theorem kloostermanSum_comm (c : ℕ) [NeZero c] (m n : ZMod c) :
    kloostermanSum c m n = kloostermanSum c n m := by
  unfold kloostermanSum
  refine Fintype.sum_equiv (Equiv.inv (ZMod c)ˣ) _ _ (fun x => ?_)
  simp [add_comm]

/-- Kloosterman sums are real-valued: `star (S(m, n; c)) = S(m, n; c)`. -/
theorem kloostermanSum_conj (c : ℕ) [NeZero c] (m n : ZMod c) :
    star (kloostermanSum c m n) = kloostermanSum c m n := by
  unfold kloostermanSum
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (-1 : (ZMod c)ˣ)) _ _ (fun x => ?_)
  rw [← addCharExp_neg]
  congr 1
  simp
  ring

/-- Unit-scaling invariance: `S(u m, n; c) = S(m, u n; c)` for `u ∈ (ℤ/cℤ)ˣ`. -/
theorem kloostermanSum_mul_unit (c : ℕ) [NeZero c] (u : (ZMod c)ˣ) (m n : ZMod c) :
    kloostermanSum c ((u : ZMod c) * m) n = kloostermanSum c m ((u : ZMod c) * n) := by
  unfold kloostermanSum
  refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ (fun x => ?_)
  congr 1
  change (u : ZMod c) * m * (x : ZMod c) + n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) =
    m * ((u * x : (ZMod c)ˣ) : ZMod c) + (u : ZMod c) * n * (((u * x)⁻¹ : (ZMod c)ˣ) : ZMod c)
  rw [mul_inv_rev]
  simp only [Units.val_mul]
  have hu : (u : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := Units.mul_inv u
  calc (u : ZMod c) * m * (x : ZMod c) + n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)
      = m * ((u : ZMod c) * (x : ZMod c)) +
          n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) * ((u : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
        rw [hu]; ring
    _ = m * ((u : ZMod c) * (x : ZMod c)) +
          (u : ZMod c) * n * (((x⁻¹ : (ZMod c)ˣ) : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
        ring

/-- Trivial bound for Kloosterman sums: `‖S(m, n; c)‖ ≤ φ(c)`. -/
theorem norm_kloostermanSum_le_totient (c : ℕ) [NeZero c] (m n : ZMod c) :
    ‖kloostermanSum c m n‖ ≤ (c.totient : ℝ) := by
  unfold kloostermanSum
  refine (norm_sum_le _ _).trans_eq ?_
  simp [norm_addCharExp, ZMod.card_units_eq_totient]

/-- Ramanujan sum specialization at prime modulus `p`: `S(m, 0; p) = p - 1` if `m = 0`,
    else `-1`. -/
theorem kloostermanSum_prime_zero_right (p : ℕ) [Fact p.Prime] (m : ZMod p) :
    kloostermanSum p m 0 = if m = 0 then ((p : ℂ) - 1) else -1 := by
  unfold kloostermanSum
  simp only [zero_mul, add_zero]
  have hsum : (∑ x : (ZMod p)ˣ, addCharExp p (m * (x : ZMod p))) + addCharExp p (m * 0) =
      ∑ x : ZMod p, addCharExp p (m * x) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    refine Finset.sum_bij (fun x _ => (x : ZMod p)) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h
      exact Units.ext h
    · intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      exact ⟨Units.mk0 y hy0, Finset.mem_univ _, rfl⟩
    · intro x _
      rfl
  rw [mul_zero, addCharExp_zero, sum_addCharExp_eq_ite] at hsum
  split_ifs at hsum ⊢ <;> linear_combination hsum

/-- Twisted multiplicativity of Kloosterman sums for coprime moduli `c₁, c₂`. -/
theorem kloostermanSum_mul_of_coprime (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂]
    (h : c₁.Coprime c₂) (m n : ℤ) :
    kloostermanSum (c₁ * c₂) (m : ZMod (c₁ * c₂)) (n : ZMod (c₁ * c₂)) =
      kloostermanSum c₁ ((m : ZMod c₁) * ((ZMod.unitOfCoprime c₂ h.symm)⁻¹ : (ZMod c₁)ˣ))
        ((n : ZMod c₁) * ((ZMod.unitOfCoprime c₂ h.symm)⁻¹ : (ZMod c₁)ˣ)) *
      kloostermanSum c₂ ((m : ZMod c₂) * ((ZMod.unitOfCoprime c₁ h)⁻¹ : (ZMod c₂)ˣ))
        ((n : ZMod c₂) * ((ZMod.unitOfCoprime c₁ h)⁻¹ : (ZMod c₂)ˣ)) := by
  let u₁ : (ZMod c₁)ˣ := (ZMod.unitOfCoprime c₂ h.symm)⁻¹
  let u₂ : (ZMod c₂)ˣ := (ZMod.unitOfCoprime c₁ h)⁻¹
  have hchar : ∀ z : ZMod (c₁ * c₂),
      addCharExp (c₁ * c₂) z =
        addCharExp c₁ ((ZMod.chineseRemainder h z).1 * (u₁ : ZMod c₁)) *
        addCharExp c₂ ((ZMod.chineseRemainder h z).2 * (u₂ : ZMod c₂)) := by
    intro z
    set a₁ : ℕ := ((ZMod.chineseRemainder h z).1 * (u₁ : ZMod c₁)).val
    set a₂ : ℕ := ((ZMod.chineseRemainder h z).2 * (u₂ : ZMod c₂)).val
    set w : ℕ := a₁ * c₂ + a₂ * c₁
    have hw : (w : ZMod (c₁ * c₂)) = z := by
      apply (ZMod.chineseRemainder h).injective
      rw [map_natCast]
      ext
      · change (w : ZMod c₁) = (ZMod.chineseRemainder h z).1
        simp only [w, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
        rw [ZMod.natCast_zmod_val, mul_assoc, ← ZMod.coe_unitOfCoprime c₂ h.symm, ← Units.val_mul]
        simp only [u₁, inv_mul_cancel, Units.val_one, mul_one]
      · change (w : ZMod c₂) = (ZMod.chineseRemainder h z).2
        simp only [w, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
        rw [ZMod.natCast_zmod_val, mul_assoc, ← ZMod.coe_unitOfCoprime c₁ h, ← Units.val_mul]
        simp only [u₂, inv_mul_cancel, Units.val_one, mul_one]
    have hmod : w % (c₁ * c₂) = z.val := by
      rw [← hw, ZMod.val_natCast]
    have hwC : (a₁ : ℂ) * (c₂ : ℂ) + (a₂ : ℂ) * (c₁ : ℂ) =
        (z.val : ℂ) + (c₁ : ℂ) * (c₂ : ℂ) * ((w / (c₁ * c₂) : ℕ) : ℂ) := by
      have hnat : a₁ * c₂ + a₂ * c₁ = z.val + c₁ * c₂ * (w / (c₁ * c₂)) := by
        rw [← hmod]
        exact (Nat.mod_add_div w (c₁ * c₂)).symm
      exact_mod_cast hnat
    have hc₁ : (c₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₁)
    have hc₂ : (c₂ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c₂)
    unfold addCharExp
    rw [← Complex.exp_add]
    have hexp :
        2 * ↑Real.pi * Complex.I * (a₁ : ℂ) / (c₁ : ℂ) +
          2 * ↑Real.pi * Complex.I * (a₂ : ℂ) / (c₂ : ℂ) =
        2 * ↑Real.pi * Complex.I * (z.val : ℂ) / ((c₁ * c₂ : ℕ) : ℂ) +
          ((w / (c₁ * c₂) : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast
      have h1 : (a₁ : ℂ) / (c₁ : ℂ) + (a₂ : ℂ) / (c₂ : ℂ) =
          (z.val : ℂ) / ((c₁ : ℂ) * (c₂ : ℂ)) + ((w / (c₁ * c₂) : ℕ) : ℂ) := by
        field_simp [hc₁, hc₂]
        linear_combination hwC
      calc
        2 * ↑Real.pi * Complex.I * (a₁ : ℂ) / (c₁ : ℂ) +
            2 * ↑Real.pi * Complex.I * (a₂ : ℂ) / (c₂ : ℂ)
          = 2 * ↑Real.pi * Complex.I * ((a₁ : ℂ) / (c₁ : ℂ) + (a₂ : ℂ) / (c₂ : ℂ)) := by ring
        _ = 2 * ↑Real.pi * Complex.I *
              ((z.val : ℂ) / ((c₁ : ℂ) * (c₂ : ℂ)) + ((w / (c₁ * c₂) : ℕ) : ℂ)) := by rw [h1]
        _ = 2 * ↑Real.pi * Complex.I * (z.val : ℂ) / ((c₁ : ℂ) * (c₂ : ℂ)) +
              ((w / (c₁ * c₂) : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
    rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  let e : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits
  unfold kloostermanSum
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun p : (ZMod c₁)ˣ × (ZMod c₂)ˣ =>
    addCharExp c₁ ((m : ZMod c₁) * (u₁ : ZMod c₁) * (p.1 : ZMod c₁) +
      (n : ZMod c₁) * (u₁ : ZMod c₁) * ((p.1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁)) *
    addCharExp c₂ ((m : ZMod c₂) * (u₂ : ZMod c₂) * (p.2 : ZMod c₂) +
      (n : ZMod c₂) * (u₂ : ZMod c₂) * ((p.2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂)))]
  refine Fintype.sum_equiv e.toEquiv _ _ (fun x => ?_)
  rw [hchar]
  have h1 : (ZMod.chineseRemainder h ((m : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) +
      (n : ZMod (c₁ * c₂)) * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))).1 * (u₁ : ZMod c₁) =
      (m : ZMod c₁) * (u₁ : ZMod c₁) * ((e x).1 : ZMod c₁) +
      (n : ZMod c₁) * (u₁ : ZMod c₁) * (((e x).1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) := by
    simp only [map_add, map_mul, map_intCast, Prod.fst_add, Prod.fst_mul, Prod.fst_intCast]
    have hx : (ZMod.chineseRemainder h (x : ZMod (c₁ * c₂))).1 = ((e x).1 : ZMod c₁) := rfl
    have hxinv : (ZMod.chineseRemainder h ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).1 =
        (((e x).1⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) := rfl
    rw [hx, hxinv]
    ring
  have h2 : (ZMod.chineseRemainder h ((m : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) +
      (n : ZMod (c₁ * c₂)) * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))).2 * (u₂ : ZMod c₂) =
      (m : ZMod c₂) * (u₂ : ZMod c₂) * ((e x).2 : ZMod c₂) +
      (n : ZMod c₂) * (u₂ : ZMod c₂) * (((e x).2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) := by
    simp only [map_add, map_mul, map_intCast, Prod.snd_add, Prod.snd_mul, Prod.snd_intCast]
    have hx : (ZMod.chineseRemainder h (x : ZMod (c₁ * c₂))).2 = ((e x).2 : ZMod c₂) := rfl
    have hxinv : (ZMod.chineseRemainder h ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).2 =
        (((e x).2⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) := rfl
    rw [hx, hxinv]
    ring
  rw [h1, h2]
  rfl

private abbrev kloostermanQuadruples (p : ℕ) [NeZero p] :
    Finset ((ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ) :=
  Finset.univ.filter fun q =>
    (q.1 : ZMod p) + (q.2.1 : ZMod p) = (q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p) ∧
    ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
      ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)

private lemma sum_norm_kloostermanSum_pow_four_eq {p : ℕ} [Fact p.Prime] :
    (∑ u : ZMod p, ∑ v : ZMod p, ‖kloostermanSum p u v‖ ^ 4) =
      (p : ℝ) ^ 2 * ((kloostermanQuadruples p).card : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm4 : ∀ z : ℂ, (‖z‖ : ℂ) ^ 4 = star z * star z * z * z := by
    intro z
    have h2 : (‖z‖ : ℂ) ^ 2 = z * star z := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
    calc (‖z‖ : ℂ) ^ 4
        = (‖z‖ : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 := by ring
      _ = (z * star z) * (z * star z) := by rw [h2]
      _ = star z * star z * z * z := by ring
  have hterm : ∀ u v : ZMod p,
      (‖kloostermanSum p u v‖ : ℂ) ^ 4 =
        ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          addCharExp p (((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) -
            (q.2.2.2 : ZMod p)) * u) *
          addCharExp p ((((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) * v) := by
    intro u v
    rw [hnorm4, kloostermanSum, star_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
      Finset.sum_congr rfl fun x3 _ => Finset.sum_congr rfl fun x4 _ => ?_
    rw [← addCharExp_neg, ← addCharExp_neg, ← addCharExp_add, ← addCharExp_add, ← addCharExp_add,
      ← addCharExp_add]
    congr 1
    ring
  simp_rw [hterm]
  have hsub : ∀ a b c d : ZMod p, a + b - c - d = 0 ↔ a + b = c + d := fun a b c d => by
    rw [sub_sub, sub_eq_zero]
  calc
    (∑ u : ZMod p, ∑ v : ZMod p,
        ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          addCharExp p (((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) -
            (q.2.2.2 : ZMod p)) * u) *
          addCharExp p ((((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) * v))
      = ∑ u : ZMod p, ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ, ∑ v : ZMod p,
          addCharExp p (((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) -
            (q.2.2.2 : ZMod p)) * u) *
          addCharExp p ((((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) * v) := by
        refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
    _ = ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ, ∑ u : ZMod p, ∑ v : ZMod p,
          addCharExp p (((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) -
            (q.2.2.2 : ZMod p)) * u) *
          addCharExp p ((((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) * v) :=
        Finset.sum_comm
    _ = ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          (∑ u : ZMod p, addCharExp p (((q.1 : ZMod p) + (q.2.1 : ZMod p) - (q.2.2.1 : ZMod p) -
            (q.2.2.2 : ZMod p)) * u)) *
          (∑ v : ZMod p, addCharExp p ((((q.1⁻¹ : (ZMod p)ˣ) : ZMod p)
              + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) -
            ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) - ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)) * v)) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = ∑ q : (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ,
          if (q.1 : ZMod p) + (q.2.1 : ZMod p) = (q.2.2.1 : ZMod p) + (q.2.2.2 : ZMod p) ∧
             ((q.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) =
               ((q.2.2.1⁻¹ : (ZMod p)ˣ) : ZMod p) + ((q.2.2.2⁻¹ : (ZMod p)ˣ) : ZMod p)
          then (p : ℂ) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [sum_addCharExp_eq_ite, hsub]
        split_ifs <;> first | (ring; done) | (exfalso; tauto)
    _ = (p : ℂ) ^ 2 * ((kloostermanQuadruples p).card : ℂ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma card_kloostermanQuadruples_le {p : ℕ} [Fact p.Prime] :
    (kloostermanQuadruples p).card ≤ 3 * (p - 1) ^ 2 := by
  let negOne : (ZMod p)ˣ := ⟨-1, -1, by simp, by simp⟩
  let f₁ : (ZMod p)ˣ × (ZMod p)ˣ → (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ :=
    fun ab => (ab.1, negOne * ab.1, ab.2, negOne * ab.2)
  let f₂ : (ZMod p)ˣ × (ZMod p)ˣ → (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ :=
    fun ab => (ab.1, ab.2, ab.1, ab.2)
  let f₃ : (ZMod p)ˣ × (ZMod p)ˣ → (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ × (ZMod p)ˣ :=
    fun ab => (ab.1, ab.2, ab.2, ab.1)
  have hsub : kloostermanQuadruples p ⊆
      (Finset.univ.image f₁ ∪ Finset.univ.image f₂) ∪ Finset.univ.image f₃ := by
    intro ⟨x₁, x₂, x₃, x₄⟩ hq
    simp only [kloostermanQuadruples, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨h1, h2⟩
    simp only [Units.val_inv_eq_inv_val] at h2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    by_cases hsum : (x₁ : ZMod p) + (x₂ : ZMod p) = 0
    · left; left
      refine ⟨x₁, x₃, ?_⟩
      have hx₂ : x₂ = negOne * x₁ := by
        ext
        simp [negOne]
        linear_combination hsum
      have hx₄ : x₄ = negOne * x₃ := by
        ext
        simp [negOne]
        linear_combination hsum - h1
      simp [f₁, hx₂, hx₄]
    · have hprod : (x₁ : ZMod p) * (x₂ : ZMod p) = (x₃ : ZMod p) * (x₄ : ZMod p) := by
        have hmul : ((x₁ : ZMod p) + (x₂ : ZMod p)) * ((x₃ : ZMod p) * (x₄ : ZMod p)) =
            ((x₃ : ZMod p) + (x₄ : ZMod p)) * ((x₁ : ZMod p) * (x₂ : ZMod p)) := by
          calc ((x₁ : ZMod p) + (x₂ : ZMod p)) * ((x₃ : ZMod p) * (x₄ : ZMod p))
              = ((x₁ : ZMod p)⁻¹ + (x₂ : ZMod p)⁻¹) *
                  ((x₁ : ZMod p) * (x₂ : ZMod p) * (x₃ : ZMod p) * (x₄ : ZMod p)) := by
                field_simp [x₁.ne_zero, x₂.ne_zero]; ring
            _ = ((x₃ : ZMod p)⁻¹ + (x₄ : ZMod p)⁻¹) *
                  ((x₁ : ZMod p) * (x₂ : ZMod p) * (x₃ : ZMod p) * (x₄ : ZMod p)) := by
                rw [h2]
            _ = ((x₃ : ZMod p) + (x₄ : ZMod p)) * ((x₁ : ZMod p) * (x₂ : ZMod p)) := by
                field_simp [x₃.ne_zero, x₄.ne_zero]; ring
        rw [← h1] at hmul
        exact (mul_left_cancel₀ hsum hmul).symm
      have hquad : ((x₃ : ZMod p) - (x₁ : ZMod p)) * ((x₃ : ZMod p) - (x₂ : ZMod p)) = 0 := by
        linear_combination -(x₃ : ZMod p) * h1 + hprod
      rcases mul_eq_zero.mp hquad with h31 | h32
      · left; right
        refine ⟨x₁, x₂, ?_⟩
        have hx₃ : x₃ = x₁ := by ext; linear_combination h31
        have hx₄ : x₄ = x₂ := by ext; linear_combination -h1 - h31
        simp [f₂, hx₃, hx₄]
      · right
        refine ⟨x₁, x₂, ?_⟩
        have hx₃ : x₃ = x₂ := by ext; linear_combination h32
        have hx₄ : x₄ = x₁ := by ext; linear_combination -h1 - h32
        simp [f₃, hx₃, hx₄]
  have hcard : Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) = (p - 1) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card_units_eq_totient, Nat.totient_prime Fact.out, sq]
  calc (kloostermanQuadruples p).card
      ≤ ((Finset.univ.image f₁ ∪ Finset.univ.image f₂) ∪ Finset.univ.image f₃).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.image f₁ ∪ Finset.univ.image f₂).card + (Finset.univ.image f₃).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ.image f₁).card + (Finset.univ.image f₂).card + (Finset.univ.image f₃).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card +
        (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card +
        (Finset.univ : Finset ((ZMod p)ˣ × (ZMod p)ˣ)).card :=
        Nat.add_le_add (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
          Finset.card_image_le
    _ = 3 * (p - 1) ^ 2 := by
        simp only [Finset.card_univ, hcard]
        ring

/-- Kloosterman's fourth-moment bound at prime modulus `p`: `‖S(m, n; p)‖⁴ ≤ 2 p³` whenever
`(m, n) ≠ (0, 0)`. -/
theorem norm_kloostermanSum_prime_pow_four_le (p : ℕ) [Fact p.Prime]
    (m n : ZMod p) (hmn : m ≠ 0 ∨ n ≠ 0) :
    ‖kloostermanSum p m n‖ ^ 4 ≤ 2 * (p : ℝ) ^ 3 := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  by_cases hm : m = 0
  · subst hm
    have hn : n ≠ 0 := hmn.resolve_left (not_not.mpr rfl)
    rw [kloostermanSum_comm, kloostermanSum_prime_zero_right, ite_eq_right hn]
    have hpow : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := by gcongr
    norm_num
    linarith
  by_cases hn : n = 0
  · subst hn
    rw [kloostermanSum_prime_zero_right, ite_eq_right hm]
    have hpow : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := by gcongr
    norm_num
    linarith
  let g : (ZMod p)ˣ → ZMod p × ZMod p :=
    fun u => ((u : ZMod p) * m, ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * n)
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ h
    have h1 : (u₁ : ZMod p) * m = (u₂ : ZMod p) * m := congr_arg Prod.fst h
    exact Units.ext (mul_right_cancel₀ hm h1)
  have hg_eq : ∀ u : (ZMod p)ˣ, kloostermanSum p (g u).1 (g u).2 = kloostermanSum p m n := by
    intro u
    dsimp [g]
    rw [kloostermanSum_mul_unit, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]
  let S : Finset (ZMod p × ZMod p) := Finset.univ.image g
  have h0_not_mem : ((0 : ZMod p), (0 : ZMod p)) ∉ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro u hu
    have h1 : (u : ZMod p) * m = 0 := congr_arg Prod.fst hu
    exact absurd (mul_eq_zero.mp h1) (not_or.mpr ⟨u.ne_zero, hm⟩)
  let f : ZMod p × ZMod p → ℝ := fun x => ‖kloostermanSum p x.1 x.2‖ ^ 4
  have hsum_le : ∑ x ∈ insert (0, 0) S, f x ≤ ∑ x : ZMod p × ZMod p, f x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have hsum_univ : ∑ x : ZMod p × ZMod p, f x =
      ∑ u : ZMod p, ∑ v : ZMod p, ‖kloostermanSum p u v‖ ^ 4 := by
    rw [Fintype.sum_prod_type]
  have hsum_insert : ∑ x ∈ insert (0, 0) S, f x =
      ((p : ℝ) - 1) ^ 4 + ((p : ℝ) - 1) * ‖kloostermanSum p m n‖ ^ 4 := by
    rw [Finset.sum_insert h0_not_mem]
    have h0 : f (0, 0) = ((p : ℝ) - 1) ^ 4 := by
      simp only [f, kloostermanSum_prime_zero_right, ↓reduceIte]
      have hcast : ((p : ℂ) - 1) = (((p : ℝ) - 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hp1)]
    have hS : ∑ x ∈ S, f x = ((p : ℝ) - 1) * ‖kloostermanSum p m n‖ ^ 4 := by
      rw [Finset.sum_image (fun a _ b _ h => hg_inj h)]
      simp only [f, hg_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [h0, hS]
  have hsum_upper : ∑ u : ZMod p, ∑ v : ZMod p, ‖kloostermanSum p u v‖ ^ 4 ≤
      3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 := by
    rw [sum_norm_kloostermanSum_pow_four_eq]
    have hcard : ((kloostermanQuadruples p).card : ℝ) ≤ 3 * ((p : ℝ) - 1) ^ 2 := by
      have h1 : ((kloostermanQuadruples p).card : ℝ) ≤ ((3 * (p - 1) ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast card_kloostermanQuadruples_le (p := p)
      push_cast at h1
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h1
      exact h1
    nlinarith [sq_nonneg (p : ℝ)]
  have hcomb : ((p : ℝ) - 1) ^ 4 + ((p : ℝ) - 1) * ‖kloostermanSum p m n‖ ^ 4 ≤
      3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) ^ 2 := by
    linarith
  have hdiv : ((p : ℝ) - 1) ^ 3 + ‖kloostermanSum p m n‖ ^ 4 ≤
      3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) := by
    apply le_of_mul_le_mul_left _ hp1
    nlinarith
  linarith [show 3 * (p : ℝ) ^ 2 * ((p : ℝ) - 1) - ((p : ℝ) - 1) ^ 3 =
      2 * (p : ℝ) ^ 3 - 3 * (p : ℝ) + 1 by ring]

/-- Kloosterman's subtrivial `O(p^{3/4})` bound at prime modulus `p`. -/
theorem norm_kloostermanSum_prime_le (p : ℕ) [Fact p.Prime]
    (m n : ZMod p) (hmn : m ≠ 0 ∨ n ≠ 0) :
    ‖kloostermanSum p m n‖ ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have h := norm_kloostermanSum_prime_pow_four_le p m n hmn
  have h1 : (‖kloostermanSum p m n‖ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) ≤
      (2 * (p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hlhs : (‖kloostermanSum p m n‖ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) = ‖kloostermanSum p m n‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_one]
  have hrhs : (2 * (p : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 4) =
      (2 : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (Nat.cast_nonneg p)]
    norm_num
  linarith

/-- Subtrivial `O(τ(c) c^{3/4})` Kloosterman bound for squarefree moduli `c` with no prime
factor dividing both `m` and `n`. -/
theorem norm_kloostermanSum_squarefree_le (c : ℕ) [NeZero c] (m n : ℤ)
    (hc : Squarefree c)
    (hmn : ∀ p ∈ c.primeFactors, ¬((p : ℤ) ∣ m) ∨ ¬((p : ℤ) ∣ n)) :
    ‖kloostermanSum c (m : ZMod c) (n : ZMod c)‖ ≤
      (c.divisors.card : ℝ) * (c : ℝ) ^ ((3 : ℝ) / 4) := by
  refine Nat.strongRecOn
    (motive := fun c => ∀ [NeZero c] (m n : ℤ), Squarefree c →
      (∀ p ∈ c.primeFactors, ¬((p : ℤ) ∣ m) ∨ ¬((p : ℤ) ∣ n)) →
      ‖kloostermanSum c (m : ZMod c) (n : ZMod c)‖ ≤
        (c.divisors.card : ℝ) * (c : ℝ) ^ ((3 : ℝ) / 4))
    c ?_ m n hc hmn
  intro c ih _ m n hc hmn
  by_cases hc1 : c = 1
  · subst hc1
    calc
      ‖kloostermanSum 1 (m : ZMod 1) (n : ZMod 1)‖ ≤ (Nat.totient 1 : ℝ) :=
        norm_kloostermanSum_le_totient 1 _ _
      _ = ((1 : ℕ).divisors.card : ℝ) * ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by simp
  · obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hc1
    obtain ⟨d, rfl⟩ := hpc
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hd0 : d ≠ 0 := right_ne_zero_of_mul (NeZero.ne (p * d))
    have : NeZero d := ⟨hd0⟩
    have hpd : ¬ p ∣ d := by
      rintro ⟨e, rfl⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hc p ⟨e, by ring⟩))
    have hcop : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
    have hsqd : Squarefree d := hc.squarefree_of_dvd (dvd_mul_left d p)
    have hdl : d < p * d := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hd0) hp.one_lt
    rw [kloostermanSum_mul_of_coprime p d hcop m n, norm_mul]
    set u₁ : (ZMod p)ˣ := (ZMod.unitOfCoprime d hcop.symm)⁻¹
    set u₂ : (ZMod d)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹
    have hp_mem : p ∈ (p * d).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p d, NeZero.ne (p * d)⟩
    have hmn_p : (m : ZMod p) * (u₁ : ZMod p) ≠ 0 ∨ (n : ZMod p) * (u₁ : ZMod p) ≠ 0 := by
      rcases hmn p hp_mem with hm | hn
      · left
        refine mul_ne_zero ?_ u₁.ne_zero
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      · right
        refine mul_ne_zero ?_ u₁.ne_zero
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hbound_p :
        ‖kloostermanSum p ((m : ZMod p) * (u₁ : ZMod p)) ((n : ZMod p) * (u₁ : ZMod p))‖ ≤
          (p.divisors.card : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 := norm_kloostermanSum_prime_le p _ _ hmn_p
      have h2 : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (p.divisors.card : ℝ) := by
        rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
        push_cast
        calc
          (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    set k : ℤ := ((u₂ : ZMod d).val : ℤ)
    have hk_eq : (k : ZMod d) = (u₂ : ZMod d) := by
      simp [k]
    have hmn_d : ∀ q ∈ d.primeFactors, ¬((q : ℤ) ∣ m * k) ∨ ¬((q : ℤ) ∣ n * k) := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
      have : Fact q.Prime := ⟨hq_prime⟩
      have hq_mem : q ∈ (p * d).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_mul_of_dvd_right hq_dvd p, NeZero.ne (p * d)⟩
      have hk_ne : (k : ZMod q) ≠ 0 := by
        intro hkq
        have h1 :
            (ZMod.castHom hq_dvd (ZMod q)) ((u₂ : ZMod d) * ((u₂⁻¹ : (ZMod d)ˣ) : ZMod d)) = 1 := by
          rw [Units.mul_inv, map_one]
        rw [map_mul, ← hk_eq, map_intCast, hkq, zero_mul] at h1
        exact zero_ne_one h1
      rcases hmn q hq_mem with hm | hn
      · left
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
        refine mul_ne_zero ?_ hk_ne
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      · right
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul]
        refine mul_ne_zero ?_ hk_ne
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hbound_d :
        ‖kloostermanSum d ((m : ZMod d) * (u₂ : ZMod d)) ((n : ZMod d) * (u₂ : ZMod d))‖ ≤
          (d.divisors.card : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 4) := by
      have h := ih d hdl (m * k) (n * k) hsqd hmn_d
      simpa [Int.cast_mul, hk_eq] using h
    calc
      ‖kloostermanSum p ((m : ZMod p) * (u₁ : ZMod p)) ((n : ZMod p) * (u₁ : ZMod p))‖ *
          ‖kloostermanSum d ((m : ZMod d) * (u₂ : ZMod d)) ((n : ZMod d) * (u₂ : ZMod d))‖
        ≤ ((p.divisors.card : ℝ) * (p : ℝ) ^ ((3 : ℝ) / 4)) *
            ((d.divisors.card : ℝ) * (d : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul hbound_p hbound_d (norm_nonneg _) (by positivity)
      _ = ((p.divisors.card * d.divisors.card : ℕ) : ℝ) *
            ((p : ℝ) ^ ((3 : ℝ) / 4) * (d : ℝ) ^ ((3 : ℝ) / 4)) := by
          push_cast; ring
      _ = ((p * d).divisors.card : ℝ) * ((p * d : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← hcop.card_divisors_mul, ← Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg d),
            Nat.cast_mul]

/-! ### Section 2: Chinese Remainder Decomposition of `SL(2, ZMod N)` and Spectral Gap Transfer -/

/-- Chinese Remainder group isomorphism `SL(2, ZMod (m * n)) ≃* SL(2, ZMod m) × SL(2, ZMod n)`
for coprime moduli `m, n`. -/
def sl2ChineseRemainder {m n : ℕ} (h : m.Coprime n) :
    SL(2, ZMod (m * n)) ≃* SL(2, ZMod m) × SL(2, ZMod n) where
  toFun A :=
    (Matrix.SpecialLinearGroup.map
        ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom) A,
     Matrix.SpecialLinearGroup.map
        ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom) A)
  invFun P :=
    Matrix.SpecialLinearGroup.map (ZMod.chineseRemainder h).symm.toRingHom
      ⟨Matrix.of fun i j => (P.1.1 i j, P.2.1 i j), by
        rw [Matrix.det_fin_two]
        have h1 := P.1.2
        have h2 := P.2.2
        rw [Matrix.det_fin_two] at h1 h2
        ext
        · exact h1
        · exact h2⟩
  left_inv A := by
    ext i j
    change (ZMod.chineseRemainder h).symm ((ZMod.chineseRemainder h) (A.1 i j)) = A.1 i j
    exact (ZMod.chineseRemainder h).symm_apply_apply (A.1 i j)
  right_inv P := by
    apply Prod.ext
    · ext i j
      exact congrArg Prod.fst ((ZMod.chineseRemainder h).apply_symm_apply (P.1.1 i j, P.2.1 i j))
    · ext i j
      exact congrArg Prod.snd ((ZMod.chineseRemainder h).apply_symm_apply (P.1.1 i j, P.2.1 i j))
  map_mul' A B := by
    apply Prod.ext <;> simp [map_mul]

/-- Compatibility of `sl2ChineseRemainder` with `modReduction`. -/
theorem sl2ChineseRemainder_modReduction (m n : ℕ) (h : m.Coprime n) (g : SL(2, ℤ)) :
    sl2ChineseRemainder h (modReduction (m * n) g) = (modReduction m g, modReduction n g) := by
  apply Prod.ext
  · ext i j
    change ((RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom)
      ((g.1 i j : ℤ) : ZMod (m * n)) = (g.1 i j : ZMod m)
    exact map_intCast _ (g.1 i j)
  · ext i j
    change ((RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder h).toRingHom)
      ((g.1 i j : ℤ) : ZMod (m * n)) = (g.1 i j : ZMod n)
    exact map_intCast _ (g.1 i j)

/-- For coprime `m, n`, the principal congruence subgroup of level `m * n` is the intersection
of the principal congruence subgroups of levels `m` and `n`. -/
theorem principalCongruence_mul_of_coprime (m n : ℕ) (h : m.Coprime n) :
    principalCongruence (m * n) = principalCongruence m ⊓ principalCongruence n := by
  ext g
  simp only [Subgroup.mem_inf, mem_principalCongruence_iff]
  constructor
  · intro hg
    constructor <;> intro i j
    · have h' := congrArg (fun x => (ZMod.chineseRemainder h x).1) (hg i j)
      split_ifs at h' ⊢ <;> simpa using h'
    · have h' := congrArg (fun x => (ZMod.chineseRemainder h x).2) (hg i j)
      split_ifs at h' ⊢ <;> simpa using h'
  · rintro ⟨hm, hn⟩ i j
    apply (ZMod.chineseRemainder h).injective
    apply Prod.ext
    · have h' := hm i j
      split_ifs at h' ⊢ <;> simpa using h'
    · have h' := hn i j
      split_ifs at h' ⊢ <;> simpa using h'

/-- Strong approximation / Chinese Remainder surjectivity for `SL(2, ℤ)` onto
`SL(2, ZMod m) × SL(2, ZMod n)` for coprime `m, n`. -/
theorem modReduction_prod_surjective (m n : ℕ) (h : m.Coprime n) :
    Function.Surjective (fun g : SL(2, ℤ) => (modReduction m g, modReduction n g)) := by
  intro p
  obtain ⟨g, hg⟩ := modReduction_surjective (m * n) ((sl2ChineseRemainder h).symm p)
  exact ⟨g, by dsimp only; rw [← sl2ChineseRemainder_modReduction m n h g, hg,
      MulEquiv.apply_symm_apply]⟩

/-- Equivariant quotient spectral gap transfer: a `G`-equivariant map `π : X → Y` between finite
`G`-sets with constant positive fiber size `k` transfers `HasSpectralGap X S lam` to
`HasSpectralGap Y S lam`. -/
theorem hasSpectralGap_of_surjective_equivariant {G X Y : Type*} [Group G]
    [MulAction G X] [MulAction G Y] [Fintype X] [Fintype Y] [DecidableEq Y]
    (π : X → Y) (hπ : ∀ g : G, ∀ x : X, π (g • x) = g • π x)
    (k : ℕ) (hk : 0 < k) (hfib : ∀ y : Y, (Finset.univ.filter fun x => π x = y).card = k)
    (S : Finset G) (lam : ℝ) (hgap : HasSpectralGap X S lam) :
    HasSpectralGap Y S lam := by
  have hfiber : ∀ {α : Type} [AddCommMonoid α] (g : Y → α),
      (∑ x : X, g (π x)) = k • ∑ y : Y, g y := by
    intro α _ g
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t
        := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    calc ∑ x ∈ Finset.univ.filter (fun x => π x = y), g (π x)
        = ∑ _x ∈ Finset.univ.filter (fun x => π x = y), g y := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2]
      _ = k • g y := by
          rw [Finset.sum_const, hfib y]
  unfold HasSpectralGap at hgap ⊢
  refine ⟨hgap.1, fun f hf => ?_⟩
  have hsum : (∑ x : X, (f ∘ π) x) = 0 := by
    change (∑ x : X, f (π x)) = 0
    rw [hfiber f, hf, smul_zero]
  have hnorm : (∑ x : X, ‖(f ∘ π) x‖ ^ 2) = (k : ℝ) * (∑ y : Y, ‖f y‖ ^ 2) := by
    change (∑ x : X, ‖f (π x)‖ ^ 2) = (k : ℝ) * (∑ y : Y, ‖f y‖ ^ 2)
    rw [hfiber (fun y => ‖f y‖ ^ 2), nsmul_eq_mul]
  have henergy : dirichletEnergy S (f ∘ π) = (k : ℝ) * dirichletEnergy S f := by
    unfold dirichletEnergy
    simp_rw [Function.comp_apply, hπ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hfiber (fun y => ‖f (s • y) - f y‖ ^ 2), nsmul_eq_mul]
  have hspec := hgap.2 (f ∘ π) hsum
  rw [hnorm, henergy] at hspec
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  nlinarith

/-- Direct-product spectral gap transfer: the Cartesian product `Q₁ × Q₂` with generating set
`(T₁ × {1}) ∪ ({1} × T₂)` inherits spectral gap `min lam₁ lam₂`. -/
theorem hasSpectralGap_prod {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₁] [DecidableEq Q₂]
    (T₁ : Finset Q₁) (T₂ : Finset Q₂) (lam₁ lam₂ : ℝ)
    (h₁ : HasSpectralGap Q₁ T₁ lam₁) (h₂ : HasSpectralGap Q₂ T₂ lam₂) :
    HasSpectralGap (Q₁ × Q₂)
      (T₁.image (MonoidHom.inl Q₁ Q₂) ∪ T₂.image (MonoidHom.inr Q₁ Q₂)) (min lam₁ lam₂) := by
  unfold HasSpectralGap dirichletEnergy at *
  refine ⟨lt_min h₁.1 h₂.1, fun f hf => ?_⟩
  have hN₁_pos : (0 : ℝ) < (Fintype.card Q₁ : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Q₁)
  have hN₁_ne : (Fintype.card Q₁ : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Q₁)).ne'
  -- Mean-deviation Pythagorean identity on Q₁
  have hpyth : ∀ (z : Q₁ → ℂ),
      let μ := (Fintype.card Q₁ : ℂ)⁻¹ * ∑ x : Q₁, z x
      ∑ x : Q₁, ‖z x‖ ^ 2 =
        (Fintype.card Q₁ : ℝ) * ‖μ‖ ^ 2 + ∑ x : Q₁, ‖z x - μ‖ ^ 2 := by
    intro z μ
    have hsum0 : ∑ x : Q₁, (z x - μ) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp [μ]
      rw [← mul_assoc, mul_inv_cancel₀ hN₁_ne, one_mul, sub_self]
    have hpt : ∀ x : Q₁,
        ‖z x‖ ^ 2 = ‖μ‖ ^ 2 + ‖z x - μ‖ ^ 2 + 2 * ((z x - μ) * starRingEnd ℂ μ).re := by
      intro x
      have hzx : z x = (z x - μ) + μ := by ring
      conv_lhs => rw [hzx]
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      ring
    calc
      ∑ x : Q₁, ‖z x‖ ^ 2
          = ∑ x : Q₁, (‖μ‖ ^ 2 + ‖z x - μ‖ ^ 2 + 2 * ((z x - μ) * starRingEnd ℂ μ).re) :=
        Finset.sum_congr rfl fun x _ => hpt x
      _ = (∑ _x : Q₁, ‖μ‖ ^ 2) + (∑ x : Q₁, ‖z x - μ‖ ^ 2) +
            2 * ∑ x : Q₁, ((z x - μ) * starRingEnd ℂ μ).re := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = (Fintype.card Q₁ : ℝ) * ‖μ‖ ^ 2 + ∑ x : Q₁, ‖z x - μ‖ ^ 2 := by
        have hcross : ∑ x : Q₁, ((z x - μ) * starRingEnd ℂ μ).re = 0 := by
          rw [← Complex.re_sum, ← Finset.sum_mul, hsum0, zero_mul, Complex.zero_re]
        rw [hcross, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  let fbar : Q₂ → ℂ := fun y => (Fintype.card Q₁ : ℂ)⁻¹ * ∑ x : Q₁, f (x, y)
  let g : Q₁ × Q₂ → ℂ := fun p => f p - fbar p.2
  -- Mean-zero properties
  have hg_sum : ∀ y : Q₂, ∑ x : Q₁, g (x, y) = 0 := by
    intro y
    change ∑ x : Q₁, (f (x, y) - fbar y) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [fbar]
    rw [← mul_assoc, mul_inv_cancel₀ hN₁_ne, one_mul, sub_self]
  have hfbar_sum : ∑ y : Q₂, fbar y = 0 := by
    dsimp [fbar]
    rw [← Finset.mul_sum]
    have htot : ∑ y : Q₂, ∑ x : Q₁, f (x, y) = 0 := by
      rw [Finset.sum_comm, ← Fintype.sum_prod_type']
      exact hf
    rw [htot, mul_zero]
  -- L² decomposition of f
  have hL2 : ∑ p : Q₁ × Q₂, ‖f p‖ ^ 2 =
      (Fintype.card Q₁ : ℝ) * (∑ y : Q₂, ‖fbar y‖ ^ 2) +
        ∑ y : Q₂, ∑ x : Q₁, ‖g (x, y)‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    have hterm : ∀ y : Q₂, ∑ x : Q₁, ‖f (x, y)‖ ^ 2 =
        (Fintype.card Q₁ : ℝ) * ‖fbar y‖ ^ 2 + ∑ x : Q₁, ‖g (x, y)‖ ^ 2 :=
      fun y => hpyth (fun x => f (x, y))
    simp_rw [hterm, Finset.sum_add_distrib, Finset.mul_sum]
  -- Split the Dirichlet sum over T₁.image inl ∪ T₂.image inr
  have hdir_split :
      ∑ s ∈ T₁.image (MonoidHom.inl Q₁ Q₂) ∪ T₂.image (MonoidHom.inr Q₁ Q₂),
        ∑ p : Q₁ × Q₂, ‖f (s • p) - f p‖ ^ 2 =
      (∑ s₁ ∈ T₁, ∑ p : Q₁ × Q₂, ‖f (((s₁, (1 : Q₂)) : Q₁ × Q₂) • p) - f p‖ ^ 2) +
      (∑ s₂ ∈ T₂, ∑ p : Q₁ × Q₂, ‖f ((((1 : Q₁), s₂) : Q₁ × Q₂) • p) - f p‖ ^ 2) := by
    have hunion := Finset.sum_union_inter
      (s₁ := T₁.image (MonoidHom.inl Q₁ Q₂))
      (s₂ := T₂.image (MonoidHom.inr Q₁ Q₂))
      (f := fun s => ∑ p : Q₁ × Q₂, ‖f (s • p) - f p‖ ^ 2)
    have hinter :
        ∑ s ∈ T₁.image (MonoidHom.inl Q₁ Q₂) ∩ T₂.image (MonoidHom.inr Q₁ Q₂),
          ∑ p : Q₁ × Q₂, ‖f (s • p) - f p‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      rcases Finset.mem_inter.mp hs with ⟨hs₁, hs₂⟩
      rcases Finset.mem_image.mp hs₁ with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨b, _, hab⟩
      have ha : a = 1 := (Prod.mk.inj hab).1.symm
      subst ha
      rw [map_one]
      simp
    have hlinj : Function.Injective (MonoidHom.inl Q₁ Q₂) := fun a b h => (Prod.mk.inj h).1
    have hrinj : Function.Injective (MonoidHom.inr Q₁ Q₂) := fun a b h => (Prod.mk.inj h).2
    rw [hinter, add_zero, Finset.sum_image (fun a _ b _ h => hlinj h),
        Finset.sum_image (fun a _ b _ h => hrinj h)] at hunion
    exact hunion
  -- Bound the T₁ part using h₁ on each slice g(·, y)
  have hpart1 :
      lam₁ * (∑ y : Q₂, ∑ x : Q₁, ‖g (x, y)‖ ^ 2) ≤
        (∑ s₁ ∈ T₁, ∑ p : Q₁ × Q₂, ‖f (((s₁, (1 : Q₂)) : Q₁ × Q₂) • p) - f p‖ ^ 2) / 2 := by
    have hslice : ∀ y : Q₂,
        lam₁ * ∑ x : Q₁, ‖g (x, y)‖ ^ 2 ≤
          (∑ s₁ ∈ T₁, ∑ x : Q₁, ‖g (s₁ • x, y) - g (x, y)‖ ^ 2) / 2 :=
      fun y => h₁.2 (fun x => g (x, y)) (hg_sum y)
    have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hslice y
    rw [← Finset.mul_sum, ← Finset.sum_div] at hsum
    refine hsum.trans_eq ?_
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hdiff : g (s₁ • x, y) - g (x, y) = f (((s₁, (1 : Q₂)) : Q₁ × Q₂) • (x, y)) - f (x, y) := by
      simp [g, smul_eq_mul]
    rw [hdiff]
  -- Bound the T₂ part using h₂ on fbar and hpyth for Jensen
  have hpart2 :
      lam₂ * ((Fintype.card Q₁ : ℝ) * ∑ y : Q₂, ‖fbar y‖ ^ 2) ≤
        (∑ s₂ ∈ T₂, ∑ p : Q₁ × Q₂, ‖f ((((1 : Q₁), s₂) : Q₁ × Q₂) • p) - f p‖ ^ 2) / 2 := by
    have h2bar :
        lam₂ * ∑ y : Q₂, ‖fbar y‖ ^ 2 ≤
          (∑ s₂ ∈ T₂, ∑ y : Q₂, ‖fbar (s₂ • y) - fbar y‖ ^ 2) / 2 :=
      h₂.2 fbar hfbar_sum
    have h2scaled :
        lam₂ * ((Fintype.card Q₁ : ℝ) * ∑ y : Q₂, ‖fbar y‖ ^ 2) ≤
          (∑ s₂ ∈ T₂, ∑ y : Q₂, (Fintype.card Q₁ : ℝ) * ‖fbar (s₂ • y) - fbar y‖ ^ 2) / 2 := by
      have hmul := mul_le_mul_of_nonneg_left h2bar hN₁_pos.le
      calc
        lam₂ * ((Fintype.card Q₁ : ℝ) * ∑ y : Q₂, ‖fbar y‖ ^ 2)
            = (Fintype.card Q₁ : ℝ) * (lam₂ * ∑ y : Q₂, ‖fbar y‖ ^ 2) := by ring
        _ ≤ (Fintype.card Q₁ : ℝ) *
              ((∑ s₂ ∈ T₂, ∑ y : Q₂, ‖fbar (s₂ • y) - fbar y‖ ^ 2) / 2) := hmul
        _ = (∑ s₂ ∈ T₂, ∑ y : Q₂, (Fintype.card Q₁ : ℝ) * ‖fbar (s₂ • y) - fbar y‖ ^ 2) / 2 := by
          rw [mul_div_assoc', Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    refine h2scaled.trans ?_
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    refine Finset.sum_le_sum fun s₂ _ => ?_
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_le_sum fun y _ => ?_
    have hpy := hpyth (fun x => f (x, s₂ • y) - f (x, y))
    have hμ : (Fintype.card Q₁ : ℂ)⁻¹ * ∑ x : Q₁, (f (x, s₂ • y) - f (x, y)) =
        fbar (s₂ • y) - fbar y := by
      dsimp [fbar]
      rw [Finset.sum_sub_distrib, mul_sub]
    have hnonneg : 0 ≤ ∑ x : Q₁, ‖(f (x, s₂ • y) - f (x, y)) - (fbar (s₂ • y) - fbar y)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : (Fintype.card Q₁ : ℝ) * ‖fbar (s₂ • y) - fbar y‖ ^ 2 ≤
        ∑ x : Q₁, ‖f (x, s₂ • y) - f (x, y)‖ ^ 2 := by
      dsimp only at hpy
      rw [hμ] at hpy
      linarith
    refine hle.trans_eq ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [smul_eq_mul]
  -- Combine the two bounds
  have hnonneg1 : 0 ≤ ∑ y : Q₂, ∑ x : Q₁, ‖g (x, y)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnonneg2 : 0 ≤ (Fintype.card Q₁ : ℝ) * ∑ y : Q₂, ‖fbar y‖ ^ 2 :=
    mul_nonneg hN₁_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hL2, hdir_split, mul_add, add_div]
  have hm1 : min lam₁ lam₂ * (∑ y : Q₂, ∑ x : Q₁, ‖g (x, y)‖ ^ 2) ≤
      lam₁ * (∑ y : Q₂, ∑ x : Q₁, ‖g (x, y)‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hnonneg1
  have hm2 : min lam₁ lam₂ * ((Fintype.card Q₁ : ℝ) * ∑ y : Q₂, ‖fbar y‖ ^ 2) ≤
      lam₂ * ((Fintype.card Q₁ : ℝ) * ∑ y : Q₂, ‖fbar y‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hnonneg2
  linarith

/-- Word-length spectral gap comparison: if every `s ∈ S₁` is a product of at most `L` elements
of `S₂` (with `0 < L` and `S₁` nonempty), then `HasSpectralGap X S₁ lam` implies
`HasSpectralGap X S₂ (lam / (L² · |S₁|))`. -/
theorem hasSpectralGap_of_generating_words {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    (S₁ S₂ : Finset G) (L : ℕ) (hL : 0 < L) (hS₁ : S₁.Nonempty)
    (hwords : ∀ s ∈ S₁, ∃ w : List G, w.length ≤ L ∧ (∀ t ∈ w, t ∈ S₂) ∧ w.prod = s)
    (lam : ℝ) (hgap : HasSpectralGap X S₁ lam) :
    HasSpectralGap X S₂ (lam / ((L : ℝ) ^ 2 * (S₁.card : ℝ))) := by
  rcases hgap with ⟨hlam, hgap⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hS₁_pos : (0 : ℝ) < (S₁.card : ℝ) := Nat.cast_pos.mpr hS₁.card_pos
  have hden_pos : (0 : ℝ) < (L : ℝ) ^ 2 * (S₁.card : ℝ) := by positivity
  refine ⟨div_pos hlam hden_pos, ?_⟩
  intro f hf
  unfold dirichletEnergy at hgap ⊢
  have h1 := hgap f hf
  set E₂ : ℝ := ∑ t ∈ S₂, ∑ x : X, ‖f (t • x) - f x‖ ^ 2
  have hE₂_nonneg : 0 ≤ E₂ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_single : ∀ t ∈ S₂, ∑ x : X, ‖f (t • x) - f x‖ ^ 2 ≤ E₂ := fun t ht =>
    Finset.single_le_sum (f := fun s => ∑ x : X, ‖f (s • x) - f x‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ht
  have hword : ∀ (w : List G), (∀ t ∈ w, t ∈ S₂) →
      ∑ x : X, ‖f (w.prod • x) - f x‖ ^ 2 ≤ (w.length : ℝ) ^ 2 * E₂ := by
    intro w
    induction w with
    | nil =>
      intro _
      simp
    | cons t w' ih =>
      intro hw
      have ht : t ∈ S₂ := hw t (List.mem_cons_self ..)
      have hw' : ∀ u ∈ w', u ∈ S₂ := fun u hu => hw u (List.mem_cons_of_mem t hu)
      have ih' := ih hw'
      have ht_le : ∑ x : X, ‖f (t • (w'.prod • x)) - f (w'.prod • x)‖ ^ 2 ≤ E₂ := by
        have htrans : ∑ x : X, ‖f (t • (w'.prod • x)) - f (w'.prod • x)‖ ^ 2 =
            ∑ y : X, ‖f (t • y) - f y‖ ^ 2 :=
          Fintype.sum_equiv (MulAction.toPerm w'.prod) _ _ (fun _ => rfl)
        rw [htrans]
        exact h_single t ht
      by_cases hlen : w'.length = 0
      · have hw'_nil : w' = [] := List.eq_nil_of_length_eq_zero hlen
        subst hw'_nil
        simpa [one_smul] using ht_le
      · have hn_pos : (0 : ℝ) < (w'.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen)
        have hpt : ∀ x : X, ‖f ((t :: w').prod • x) - f x‖ ^ 2 ≤
            ((w'.length : ℝ) + 1) * ‖f (t • (w'.prod • x)) - f (w'.prod • x)‖ ^ 2 +
            (((w'.length : ℝ) + 1) / (w'.length : ℝ)) * ‖f (w'.prod • x) - f x‖ ^ 2 := by
          intro x
          have hmul : (t :: w').prod • x = t • (w'.prod • x) := by
            simp [List.prod_cons, mul_smul]
          rw [hmul]
          set a : ℝ := ‖f (t • (w'.prod • x)) - f (w'.prod • x)‖
          set b : ℝ := ‖f (w'.prod • x) - f x‖
          have htri : ‖f (t • (w'.prod • x)) - f x‖ ≤ a + b := by
            have hsub : f (t • (w'.prod • x)) - f x =
                (f (t • (w'.prod • x)) - f (w'.prod • x)) + (f (w'.prod • x) - f x) := by ring
            rw [hsub]
            exact norm_add_le _ _
          have hsq1 : ‖f (t • (w'.prod • x)) - f x‖ ^ 2 ≤ (a + b) ^ 2 := by
            nlinarith [norm_nonneg (f (t • (w'.prod • x)) - f x)]
          have hsq2 : (a + b) ^ 2 ≤
              ((w'.length : ℝ) + 1) * a ^ 2 + (((w'.length : ℝ) + 1) / (w'.length : ℝ)) * b ^ 2
                  := by
            have hdiff : ((w'.length : ℝ) + 1) * a ^ 2 +
                (((w'.length : ℝ) + 1) / (w'.length : ℝ)) * b ^ 2 - (a + b) ^ 2 =
                ((w'.length : ℝ) * a - b) ^ 2 / (w'.length : ℝ) := by
              field_simp [hn_pos.ne']
              ring
            linarith [div_nonneg (sq_nonneg ((w'.length : ℝ) * a - b)) hn_pos.le]
          exact hsq1.trans hsq2
        calc ∑ x : X, ‖f ((t :: w').prod • x) - f x‖ ^ 2
            ≤ ∑ x : X, (((w'.length : ℝ) + 1) * ‖f (t • (w'.prod • x)) - f (w'.prod • x)‖ ^ 2 +
                (((w'.length : ℝ) + 1) / (w'.length : ℝ)) * ‖f (w'.prod • x) - f x‖ ^ 2) :=
              Finset.sum_le_sum fun x _ => hpt x
          _ = ((w'.length : ℝ) + 1) * (∑ x : X, ‖f (t • (w'.prod • x)) - f (w'.prod • x)‖ ^ 2) +
              (((w'.length : ℝ) + 1) / (w'.length : ℝ)) * (∑ x : X,
                  ‖f (w'.prod • x) - f x‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ ≤ ((w'.length : ℝ) + 1) * E₂ +
              (((w'.length : ℝ) + 1) / (w'.length : ℝ)) * ((w'.length : ℝ) ^ 2 * E₂) := by
              gcongr
          _ = (((t :: w').length : ℝ) ^ 2) * E₂ := by
              simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
              field_simp [hn_pos.ne']
              ring
  have hS₁_le : ∑ s ∈ S₁, ∑ x : X, ‖f (s • x) - f x‖ ^ 2 ≤
      ((L : ℝ) ^ 2 * (S₁.card : ℝ)) * E₂ := by
    calc ∑ s ∈ S₁, ∑ x : X, ‖f (s • x) - f x‖ ^ 2
        ≤ ∑ _s ∈ S₁, (L : ℝ) ^ 2 * E₂ := by
          refine Finset.sum_le_sum fun s hs => ?_
          rcases hwords s hs with ⟨w, hwlen, hwmem, hwprod⟩
          rw [← hwprod]
          calc ∑ x : X, ‖f (w.prod • x) - f x‖ ^ 2
              ≤ (w.length : ℝ) ^ 2 * E₂ := hword w hwmem
            _ ≤ (L : ℝ) ^ 2 * E₂ := by
                have hlen_cast : (w.length : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hwlen
                gcongr
      _ = ((L : ℝ) ^ 2 * (S₁.card : ℝ)) * E₂ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  rw [div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  linarith

/-! ### Section 3: Uniform Congruence Spectral Gap for `SL(2, ℤ) ⋉ ℤ²` on `(ℤ/Nℤ)²` -/

/-- The affine modular group `SL(2, ℤ) ⋉ ℤ²`, acting on `(ℤ/Nℤ)²` by congruence affine
transformations `(A, b) • v = (A mod N) v + (b mod N)`. -/
@[ext]
structure AffineSL2Z where
  /-- The linear part in `SL(2, ℤ)`. -/
  lin : SL(2, ℤ)
  /-- The translation part in `ℤ²`. -/
  trans : ℤ × ℤ
  deriving DecidableEq

instance : Group AffineSL2Z where
  one := ⟨1, (0, 0)⟩
  mul g₁ g₂ :=
    ⟨g₁.lin * g₂.lin,
      (g₁.trans.1 + (g₁.lin.1 0 0 * g₂.trans.1 + g₁.lin.1 0 1 * g₂.trans.2),
       g₁.trans.2 + (g₁.lin.1 1 0 * g₂.trans.1 + g₁.lin.1 1 1 * g₂.trans.2))⟩
  inv g :=
    ⟨g.lin⁻¹,
      (-((g.lin⁻¹).1 0 0 * g.trans.1 + (g.lin⁻¹).1 0 1 * g.trans.2),
       -((g.lin⁻¹).1 1 0 * g.trans.1 + (g.lin⁻¹).1 1 1 * g.trans.2))⟩
  mul_assoc a b c := by
    apply AffineSL2Z.ext
    · exact mul_assoc a.lin b.lin c.lin
    · apply Prod.ext
      · change a.trans.1 + (a.lin.1 0 0 * b.trans.1 + a.lin.1 0 1 * b.trans.2) +
          ((a.lin * b.lin).1 0 0 * c.trans.1 + (a.lin * b.lin).1 0 1 * c.trans.2) =
          a.trans.1 + (a.lin.1 0 0 * (b.trans.1 + (b.lin.1 0 0 * c.trans.1 +
            b.lin.1 0 1 * c.trans.2)) + a.lin.1 0 1 * (b.trans.2 + (b.lin.1 1 0 * c.trans.1 +
            b.lin.1 1 1 * c.trans.2)))
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      · change a.trans.2 + (a.lin.1 1 0 * b.trans.1 + a.lin.1 1 1 * b.trans.2) +
          ((a.lin * b.lin).1 1 0 * c.trans.1 + (a.lin * b.lin).1 1 1 * c.trans.2) =
          a.trans.2 + (a.lin.1 1 0 * (b.trans.1 + (b.lin.1 0 0 * c.trans.1 +
            b.lin.1 0 1 * c.trans.2)) + a.lin.1 1 1 * (b.trans.2 + (b.lin.1 1 0 * c.trans.1 +
            b.lin.1 1 1 * c.trans.2)))
        simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        ring
  one_mul a := by
    apply AffineSL2Z.ext
    · exact one_mul a.lin
    · apply Prod.ext
      · change 0 + ((1 : SL(2, ℤ)).1 0 0 * a.trans.1 + (1 : SL(2, ℤ)).1 0 1 * a.trans.2) =
          a.trans.1
        simp
      · change 0 + ((1 : SL(2, ℤ)).1 1 0 * a.trans.1 + (1 : SL(2, ℤ)).1 1 1 * a.trans.2) =
          a.trans.2
        simp
  mul_one a := by
    apply AffineSL2Z.ext
    · exact mul_one a.lin
    · apply Prod.ext
      · change a.trans.1 + (a.lin.1 0 0 * 0 + a.lin.1 0 1 * 0) = a.trans.1
        ring
      · change a.trans.2 + (a.lin.1 1 0 * 0 + a.lin.1 1 1 * 0) = a.trans.2
        ring
  inv_mul_cancel a := by
    apply AffineSL2Z.ext
    · exact inv_mul_cancel a.lin
    · apply Prod.ext
      · change -((a.lin⁻¹).1 0 0 * a.trans.1 + (a.lin⁻¹).1 0 1 * a.trans.2) +
          ((a.lin⁻¹).1 0 0 * a.trans.1 + (a.lin⁻¹).1 0 1 * a.trans.2) = 0
        ring
      · change -((a.lin⁻¹).1 1 0 * a.trans.1 + (a.lin⁻¹).1 1 1 * a.trans.2) +
          ((a.lin⁻¹).1 1 0 * a.trans.1 + (a.lin⁻¹).1 1 1 * a.trans.2) = 0
        ring

instance (N : ℕ) : MulAction AffineSL2Z (ZMod N × ZMod N) where
  smul g v :=
    ((g.lin.1 0 0 : ZMod N) * v.1 + (g.lin.1 0 1 : ZMod N) * v.2 + (g.trans.1 : ZMod N),
     (g.lin.1 1 0 : ZMod N) * v.1 + (g.lin.1 1 1 : ZMod N) * v.2 + (g.trans.2 : ZMod N))
  one_smul v := by
    apply Prod.ext
    · change (((1 : SL(2, ℤ)).1 0 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 0 1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.1
      simp
    · change (((1 : SL(2, ℤ)).1 1 0 : ℤ) : ZMod N) * v.1 +
        (((1 : SL(2, ℤ)).1 1 1 : ℤ) : ZMod N) * v.2 + ((0 : ℤ) : ZMod N) = v.2
      simp
  mul_smul g₁ g₂ v := by
    apply Prod.ext
    · change (((g₁.lin * g₂.lin).1 0 0 : ℤ) : ZMod N) * v.1 +
        (((g₁.lin * g₂.lin).1 0 1 : ℤ) : ZMod N) * v.2 +
        ((g₁.trans.1 + (g₁.lin.1 0 0 * g₂.trans.1 + g₁.lin.1 0 1 * g₂.trans.2) : ℤ) : ZMod N) =
        (g₁.lin.1 0 0 : ZMod N) * ((g₂.lin.1 0 0 : ZMod N) * v.1 +
          (g₂.lin.1 0 1 : ZMod N) * v.2 + (g₂.trans.1 : ZMod N)) +
        (g₁.lin.1 0 1 : ZMod N) * ((g₂.lin.1 1 0 : ZMod N) * v.1 +
          (g₂.lin.1 1 1 : ZMod N) * v.2 + (g₂.trans.2 : ZMod N)) +
        (g₁.trans.1 : ZMod N)
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast; ring
    · change (((g₁.lin * g₂.lin).1 1 0 : ℤ) : ZMod N) * v.1 +
        (((g₁.lin * g₂.lin).1 1 1 : ℤ) : ZMod N) * v.2 +
        ((g₁.trans.2 + (g₁.lin.1 1 0 * g₂.trans.1 + g₁.lin.1 1 1 * g₂.trans.2) : ℤ) : ZMod N) =
        (g₁.lin.1 1 0 : ZMod N) * ((g₂.lin.1 0 0 : ZMod N) * v.1 +
          (g₂.lin.1 0 1 : ZMod N) * v.2 + (g₂.trans.1 : ZMod N)) +
        (g₁.lin.1 1 1 : ZMod N) * ((g₂.lin.1 1 0 : ZMod N) * v.1 +
          (g₂.lin.1 1 1 : ZMod N) * v.2 + (g₂.trans.2 : ZMod N)) +
        (g₁.trans.2 : ZMod N)
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
      push_cast; ring

/-- The symmetric 8-element Margulis–Gabber–Galil generating set of `SL(2, ℤ) ⋉ ℤ²` consisting
of the elementary shears `T₁^{±1}, T₂^{±1}` and unit translations `(±1, 0), (0, ±1)`. -/
def affineGenSet : Finset AffineSL2Z :=
  {⟨⟨!![1, 1; 0, 1], by decide⟩, (0, 0)⟩, ⟨⟨!![1, 1; 0, 1], by decide⟩, (0, 0)⟩⁻¹,
   ⟨⟨!![1, 0; 1, 1], by decide⟩, (0, 0)⟩, ⟨⟨!![1, 0; 1, 1], by decide⟩, (0, 0)⟩⁻¹,
   ⟨1, (1, 0)⟩, ⟨1, (1, 0)⟩⁻¹,
   ⟨1, (0, 1)⟩, ⟨1, (0, 1)⟩⁻¹}

/-- The Margulis–Gabber–Galil generating set `affineGenSet` is symmetric. -/
theorem isSymmetricSet_affineGenSet : IsSymmetricSet affineGenSet := by
  intro g hg
  simp only [affineGenSet, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The 2D discrete Fourier transform on `(ℤ/Nℤ)²`. -/
noncomputable def dft2D (N : ℕ) [NeZero N] (f : ZMod N × ZMod N → ℂ)
    (k : ZMod N × ZMod N) : ℂ :=
  ∑ v : ZMod N × ZMod N, f v * addCharExp N (-(k.1 * v.1 + k.2 * v.2))

/-- Auxiliary helper declaration. -/
lemma plancherel_dft2D {N : ℕ} [NeZero N] (f : ZMod N × ZMod N → ℂ) :
    (∑ k : ZMod N × ZMod N, ‖dft2D N f k‖ ^ 2) =
      (N : ℝ) ^ 2 * ∑ v : ZMod N × ZMod N, ‖f v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    rfl
  have hchar (k v w : ZMod N × ZMod N) :
      addCharExp N (-(k.1 * v.1 + k.2 * v.2)) *
        star (addCharExp N (-(k.1 * w.1 + k.2 * w.2))) =
        addCharExp N ((w.1 - v.1) * k.1) * addCharExp N ((w.2 - v.2) * k.2) := by
    rw [← addCharExp_neg, neg_neg, ← addCharExp_add, ← addCharExp_add]
    congr 1
    ring
  simp_rw [hsq]
  calc
    ∑ k : ZMod N × ZMod N, dft2D N f k * star (dft2D N f k)
      = ∑ k : ZMod N × ZMod N, ∑ v : ZMod N × ZMod N, ∑ w : ZMod N × ZMod N,
          f v * star (f w) *
            (addCharExp N ((w.1 - v.1) * k.1) * addCharExp N ((w.2 - v.2) * k.2)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [dft2D, star_sum, star_mul', Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        rw [mul_mul_mul_comm, hchar]
    _ = ∑ v : ZMod N × ZMod N, ∑ w : ZMod N × ZMod N,
          f v * star (f w) *
            ∑ k : ZMod N × ZMod N,
              addCharExp N ((w.1 - v.1) * k.1) * addCharExp N ((w.2 - v.2) * k.2) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ v : ZMod N × ZMod N, ∑ w : ZMod N × ZMod N,
          f v * star (f w) * (if w = v then (N : ℂ) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        congr 1
        rw [Fintype.sum_prod_type]
        dsimp only
        rw [← Finset.sum_mul_sum, sum_addCharExp_eq_ite, sum_addCharExp_eq_ite]
        by_cases h1 : w.1 = v.1 <;> by_cases h2 : w.2 = v.2
        · have hwv : w = v := Prod.ext h1 h2
          simp [hwv, sq]
        · have hwv : w ≠ v := fun h => h2 (congrArg Prod.snd h)
          simp [hwv, sub_eq_zero, h2]
        · have hwv : w ≠ v := fun h => h1 (congrArg Prod.fst h)
          simp [hwv, sub_eq_zero, h1]
        · have hwv : w ≠ v := fun h => h1 (congrArg Prod.fst h)
          simp [hwv, sub_eq_zero, h1]
    _ = (N : ℂ) ^ 2 * ∑ v : ZMod N × ZMod N, f v * star (f v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring

/-- Auxiliary helper declaration. -/
def balancedRep (N : ℕ) (x : ZMod N) : ℤ :=
  if 2 * x.val ≤ N then (x.val : ℤ) else (x.val : ℤ) - (N : ℤ)

/-- Auxiliary helper declaration. -/
abbrev inSmallBox (N : ℕ) (k : ZMod N × ZMod N) : Prop :=
  k ≠ 0 ∧ 4 * |balancedRep N k.1| < (N : ℤ) ∧ 4 * |balancedRep N k.2| < (N : ℤ)

/-- Auxiliary helper declaration. -/
noncomputable def shearEnergy {N : ℕ} [NeZero N] (g : ZMod N × ZMod N → ℝ) : ℝ :=
  ∑ k : ZMod N × ZMod N,
    ((g (k.1, k.2 + k.1) - g k) ^ 2 + (g (k.1, k.2 - k.1) - g k) ^ 2 +
     (g (k.1 + k.2, k.2) - g k) ^ 2 + (g (k.1 - k.2, k.2) - g k) ^ 2)

/-- Auxiliary helper declaration. -/
lemma dft2D_sub {N : ℕ} [NeZero N] (f g : ZMod N × ZMod N → ℂ)
    (k : ZMod N × ZMod N) :
    dft2D N (fun v => f v - g v) k = dft2D N f k - dft2D N g k := by
  simp [dft2D, sub_mul, Finset.sum_sub_distrib]

/-- Auxiliary helper declaration. -/
lemma norm_addCharExp_neg_sub_one {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖addCharExp N (-x) - 1‖ = ‖addCharExp N x - 1‖ := by
  rw [addCharExp_neg]
  have h : star (addCharExp N x) - 1 = star (addCharExp N x - 1) := by simp
  rw [h, norm_star]

/-- Auxiliary helper declaration. -/
lemma norm_addCharExp_sub_one_sq_ge_two {N : ℕ} [NeZero N] (x : ZMod N)
    (hx : (N : ℤ) ≤ 4 * |balancedRep N x|) :
    2 ≤ ‖addCharExp N x - 1‖ ^ 2 := by
  set θ : ℝ := 2 * Real.pi * (x.val : ℝ) / (N : ℝ)
  have hchar : addCharExp N x = Complex.exp ((θ : ℂ) * Complex.I) := by
    unfold addCharExp
    congr 1
    simp only [θ]
    push_cast
    ring
  have hnorm : ‖addCharExp N x - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
    rw [hchar, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [hnorm]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hxlt : x.val < N := ZMod.val_lt x
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hbounds : (N : ℝ) ≤ 4 * (x.val : ℝ) ∧ 4 * (x.val : ℝ) ≤ 3 * (N : ℝ) := by
    unfold balancedRep at hx
    split_ifs at hx with hle
    · have h1 : (0 : ℤ) ≤ (x.val : ℤ) := Int.natCast_nonneg _
      rw [abs_of_nonneg h1] at hx
      constructor
      · exact_mod_cast hx
      · have h2 : (2 * x.val : ℕ) ≤ N := hle
        have h3 : (2 : ℝ) * (x.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
        linarith
    · have h1 : (x.val : ℤ) - (N : ℤ) ≤ 0 := by omega
      rw [abs_of_nonpos h1] at hx
      have h2 : (N : ℤ) ≤ 4 * ((N : ℤ) - (x.val : ℤ)) := by linarith
      constructor
      · have h3 : (N : ℝ) < 2 * (x.val : ℝ) := by
          have : N < 2 * x.val := Nat.lt_of_not_ge hle
          exact_mod_cast this
        linarith
      · have h3 : (4 : ℝ) * (x.val : ℝ) ≤ 3 * (N : ℝ) := by
          have : 4 * (x.val : ℤ) ≤ 3 * (N : ℤ) := by linarith
          exact_mod_cast this
        exact h3
  have hθ1 : Real.pi / 2 ≤ θ := by
    rw [le_div_iff₀ hNpos]
    nlinarith [hbounds.1, hpi]
  have hθ2 : θ ≤ Real.pi + Real.pi / 2 := by
    rw [div_le_iff₀ hNpos]
    nlinarith [hbounds.2, hpi]
  have hcos : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hθ1 hθ2
  linarith

/-- Auxiliary helper declaration. -/
lemma dft2D_smul_eq {N : ℕ} [NeZero N] (s : AffineSL2Z)
    (f : ZMod N × ZMod N → ℂ) (k : ZMod N × ZMod N) :
    dft2D N (fun v => f (s • v)) k =
      ∑ v : ZMod N × ZMod N,
        f v * addCharExp N (-(k.1 * (s⁻¹ • v).1 + k.2 * (s⁻¹ • v).2)) := by
  unfold dft2D
  rw [← Equiv.sum_comp (MulAction.toPerm s⁻¹)]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [MulAction.toPerm_apply]

end PaperLib.GroupTheory.Kazhdan.PropertyTauSL2ZFdn.SelbergKloostermanSpectralGap
