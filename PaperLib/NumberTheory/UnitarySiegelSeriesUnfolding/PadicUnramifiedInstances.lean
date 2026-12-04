module

public import PaperLib.NumberTheory.UnitarySiegelSeriesUnfolding.HermitianLocalAlgebra
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.NumberTheory.Padics.Hensel

/-!
# Concrete $p$-Adic Unramified Quadratic Étale Instances and Additive Character

This module constructs concrete $p$-adic local field instantiations of
`UnitarySiegel.UnramifiedQuadEtale` in both the split and inert regimes, together with the
canonical unramified $p$-adic additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$
of conductor $\mathbb{Z}_p$.

## Main Definitions and Results

* `UnitarySiegel.padicIntQuotSpanEquiv`: Canonical ring isomorphism
  $\mathbb{Z}_p / (p) \simeq \mathbb{Z}/p\mathbb{Z}$.
* `UnitarySiegel.padicSplitUnramified`: Concrete split unramified quadratic étale datum
  $(\mathbb{Q}_p \times \mathbb{Q}_p)/\mathbb{Q}_p$ for every prime $p$.
* `UnitarySiegel.padicIntThree_exists_sq_eq`: Hensel square-root lifting in $\mathbb{Z}_3$ for
  principal units $u \equiv 1 \pmod 3$.
* `UnitarySiegel.padicInertThreeUnramified`: Concrete inert unramified quadratic étale datum
  $\mathbb{Q}_3(\sqrt{-1})/\mathbb{Q}_3$.
* `UnitarySiegel.padicAddChar`: Canonical unramified $p$-adic additive character
  $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$ trivial on $\mathbb{Z}_p$ with
  $\psi_p(p^{-1}) = \exp(2\pi i / p) \neq 1$.

All theorems are proved under standard Lean axioms.
-/

public section

namespace UnitarySiegel

/-! ### Section 1: Residue Ring of $\mathbb{Z}_p$ and Concrete Split Unramified Instance -/

/-- Canonical ring isomorphism `ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])} ≃+* ZMod p`. -/
noncomputable def padicIntQuotSpanEquiv (p : ℕ) [Fact p.Prime] :
    (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) ≃+* ZMod p :=
  (Ideal.quotientEquivAlgOfEq ℤ_[p]
    (PadicInt.irreducible_p (p := p)).maximalIdeal_eq.symm).toRingEquiv.trans
      (PadicInt.residueField (p := p))

/-- The residue ring `ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}` is finite. -/
theorem padicIntQuotSpan_finite (p : ℕ) [Fact p.Prime] :
    Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv (ZMod p) (padicIntQuotSpanEquiv p).symm.toEquiv

/-- The residue ring `ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}` has cardinality `p`. -/
theorem padicIntQuotSpan_card (p : ℕ) [Fact p.Prime] :
    Nat.card (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (padicIntQuotSpanEquiv p).toEquiv, Nat.card_zmod]

private theorem swapProd_padicInt_quadSign_eq_one (p : ℕ) [Fact p.Prime] :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    ∀ U : UnramifiedQuadEtale ℤ_[p] ℚ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]),
      U.quadSign = 1 := by
  let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
  have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
  dsimp only
  intro U
  rcases U.quadSign_eq with h | h
  · exact h
  · exfalso
    have : IsDomain (SwapProd ℤ_[p]) := U.inert_isDomain h
    have hmul : (⟨1, 0⟩ : SwapProd ℤ_[p]) * ⟨0, 1⟩ = 0 := by ext <;> simp
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact one_ne_zero (congrArg SwapProd.fst h1)
    · exact one_ne_zero (congrArg SwapProd.snd h2)

/-- Concrete split unramified quadratic étale datum `SwapProd ℚ_[p] / ℚ_[p]` over `ℤ_[p]` for any
prime `p`. -/
noncomputable def padicSplitUnramified (p : ℕ) [Fact p.Prime] :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    UnramifiedQuadEtale ℤ_[p] ℚ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
  let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
  have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
  let _ : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p])}) := padicIntQuotSpan_finite p
  let U : UnramifiedQuadEtale ℤ_[p] ℚ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
    UnramifiedQuadEtale.split ℤ_[p] ℚ_[p] (p : ℤ_[p]) PadicInt.irreducible_p
  { U with
    ϖ := (p : ℤ_[p])
    hϖ := PadicInt.irreducible_p
    finiteRes := padicIntQuotSpan_finite p
    inert_irr := fun h ↦ absurd ((swapProd_padicInt_quadSign_eq_one p U).symm.trans h)
      (by norm_num) }

/-- The uniformizer of `padicSplitUnramified p` is `(p : ℤ_[p])`. -/
@[simp] theorem padicSplitUnramified_varpi (p : ℕ) [Fact p.Prime] :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    (padicSplitUnramified p).ϖ = (p : ℤ_[p]) := by
  rfl

/-- The quadratic sign of `padicSplitUnramified p` is `1`. -/
@[simp] theorem padicSplitUnramified_quadSign (p : ℕ) [Fact p.Prime] :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    (padicSplitUnramified p).quadSign = 1 :=
  swapProd_padicInt_quadSign_eq_one p (padicSplitUnramified p)

/-- The residue field cardinality of `padicSplitUnramified p` is `p`. -/
@[simp] theorem padicSplitUnramified_resCard (p : ℕ) [Fact p.Prime] :
    let _ : Algebra (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) := SwapProd.algebra ℤ_[p] ℚ_[p]
    have _ : IsScalarTower ℤ_[p] (SwapProd ℤ_[p]) (SwapProd ℚ_[p]) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ SwapProd.ext rfl rfl
    (padicSplitUnramified p).resCard = p := by
  exact padicIntQuotSpan_card p

/-! ### Section 2: Concrete Inert Unramified Instance over $\mathbb{Q}_3$ -/

/-- `2` is a unit in `ℤ_[3]`. -/
theorem isUnit_two_padicIntThree : IsUnit (2 : ℤ_[3]) := by
  by_contra hnu
  have hmem : (2 : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] :=
    (IsLocalRing.mem_maximalIdeal _).2 hnu
  have h0 : PadicInt.toZMod (2 : ℤ_[3]) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact hmem
  have h2 : (2 : ZMod 3) = 0 := by
    rw [← map_ofNat (PadicInt.toZMod (p := 3)) 2]
    exact h0
  exact absurd h2 (by decide)

/-- `-1` is a unit in `ℤ_[3]`. -/
theorem isUnit_neg_one_padicIntThree : IsUnit (-1 : ℤ_[3]) :=
  isUnit_one.neg

/-- `-1` is a non-square modulo `(3 : ℤ_[3])`. -/
theorem not_isSquare_neg_one_quot_padicIntThree :
    ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {(3 : ℤ_[3])}) (-1)) := by
  rintro ⟨y, hy⟩
  have hmap := congrArg (padicIntQuotSpanEquiv 3) hy
  rw [map_mul, map_neg, map_one, map_neg, map_one] at hmap
  have hno : ∀ z : ZMod 3, z * z ≠ -1 := by decide
  exact hno (padicIntQuotSpanEquiv 3 y) hmap.symm

/-- Hensel square root in `ℤ_[3]`: every `u : ℤ_[3]` with `u ≡ 1 (mod 3)` is a square in
`ℤ_[3]`. -/
theorem padicIntThree_exists_sq_eq {u : ℤ_[3]} (hu : PadicInt.toZMod u = 1) :
    ∃ a : ℤ_[3], a ^ 2 = u := by
  let F : Polynomial ℤ_[3] := Polynomial.X ^ 2 - Polynomial.C u
  have hFa : F.aeval (1 : ℤ_[3]) = 1 - u := by
    simp [F]
  have hFderiv : F.derivative.aeval (1 : ℤ_[3]) = 2 := by
    simp [F, Polynomial.derivative_sub, Polynomial.derivative_pow]
  have hnorm_two : ‖(2 : ℤ_[3])‖ = 1 :=
    PadicInt.isUnit_iff.mp isUnit_two_padicIntThree
  have hmem : (1 - u : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_one, hu, sub_self]
  have hnorm_lt : ‖(1 - u : ℤ_[3])‖ < 1 := by
    by_contra hge
    push Not at hge
    have heq : ‖(1 - u : ℤ_[3])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) hge
    exact (IsLocalRing.mem_maximalIdeal _).1 hmem (PadicInt.isUnit_iff.mpr heq)
  have hhensel : ‖F.aeval (1 : ℤ_[3])‖ < ‖F.derivative.aeval (1 : ℤ_[3])‖ ^ 2 := by
    rw [hFa, hFderiv, hnorm_two, one_pow]
    exact hnorm_lt
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
  refine ⟨z, ?_⟩
  have hz' : z ^ 2 - u = 0 := by simpa [F] using hz
  exact sub_eq_zero.mp hz'

/-- Norm surjectivity `QuadraticAlgebra ℤ_[3] (-1) 0 → ℤ_[3]` on units: every unit in `ℤ_[3]` is
a sum of two squares in `ℤ_[3]`. -/
theorem padicIntThree_norm_surj_units (u : ℤ_[3]ˣ) :
    ∃ z : QuadraticAlgebra ℤ_[3] (-1) 0, z.norm = (u : ℤ_[3]) := by
  have hu_ne : PadicInt.toZMod (u : ℤ_[3]) ≠ 0 := by
    intro h0
    have hmem : (u : ℤ_[3]) ∈ IsLocalRing.maximalIdeal ℤ_[3] := by
      rw [← PadicInt.ker_toZMod]
      exact h0
    exact (IsLocalRing.mem_maximalIdeal _).1 hmem u.isUnit
  have hcases : PadicInt.toZMod (u : ℤ_[3]) = 1 ∨ PadicInt.toZMod (u : ℤ_[3]) = 2 := by
    have hZ3 : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    exact hZ3 _ hu_ne
  rcases hcases with h1 | h2
  · obtain ⟨a, ha⟩ := padicIntThree_exists_sq_eq h1
    refine ⟨⟨a, 0⟩, ?_⟩
    rw [QuadraticAlgebra.norm_def]
    linear_combination ha
  · have hu1 : PadicInt.toZMod ((u : ℤ_[3]) - 1) = 1 := by
      rw [map_sub, map_one, h2]
      decide
    obtain ⟨a, ha⟩ := padicIntThree_exists_sq_eq hu1
    refine ⟨⟨a, 1⟩, ?_⟩
    rw [QuadraticAlgebra.norm_def]
    linear_combination ha

private theorem quadAlg_padicIntThree_quadSign_eq_neg_one :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
        (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    ∀ U : UnramifiedQuadEtale ℤ_[3] ℚ_[3]
      (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0),
      U.quadSign = -1 := by
  let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
  have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
      (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  dsimp only
  intro U
  rcases U.quadSign_eq with h | h
  · exfalso
    obtain ⟨eO, -, -⟩ := U.split_compat h
    let z : QuadraticAlgebra ℤ_[3] (-1) 0 := eO.symm ⟨1, 0⟩
    have hsum : z + star z = 1 := by
      have : eO (z + star z) = eO 1 := by
        simp only [z, map_add, map_star, StarAlgEquiv.apply_symm_apply, map_one]
        ext <;> simp
      exact eO.injective this
    have hprod : z * star z = 0 := by
      have : eO (z * star z) = eO 0 := by
        simp only [z, map_mul, map_star, StarAlgEquiv.apply_symm_apply, map_zero]
        ext <;> simp
      exact eO.injective this
    have hre_sum : 2 * z.re = 1 := by
      have h1 := congrArg QuadraticAlgebra.re hsum
      simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.re_star, QuadraticAlgebra.re_one] at h1
      linear_combination h1
    have hre_prod : z.re ^ 2 + z.im ^ 2 = 0 := by
      have h2 := congrArg QuadraticAlgebra.re hprod
      simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star,
        QuadraticAlgebra.re_zero] at h2
      linear_combination h2
    have hsq : (2 * z.im) ^ 2 = -1 := by
      linear_combination 4 * hre_prod - (2 * z.re + 1) * hre_sum
    have hmod : PadicInt.toZMod (2 * z.im) * PadicInt.toZMod (2 * z.im) = -1 := by
      have h3 := congrArg (PadicInt.toZMod (p := 3)) hsq
      simpa only [sq, map_mul, map_neg, map_one] using h3
    have hno : ∀ w : ZMod 3, w * w ≠ -1 := by decide
    exact hno (PadicInt.toZMod (2 * z.im)) hmod
  · exact h

/-- Concrete inert unramified quadratic étale datum
`QuadraticAlgebra ℚ_[3] (-1) 0 / ℚ_[3]` over `ℤ_[3]`. -/
noncomputable def padicInertThreeUnramified :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
        (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    UnramifiedQuadEtale ℤ_[3] ℚ_[3]
      (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
  let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
  have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
      (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
  let _ : Finite (ℤ_[3] ⧸ Ideal.span {(3 : ℤ_[3])}) := padicIntQuotSpan_finite 3
  let U : UnramifiedQuadEtale ℤ_[3] ℚ_[3]
      (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
    UnramifiedQuadEtale.inertQuadratic ℤ_[3] ℚ_[3] (3 : ℤ_[3]) PadicInt.irreducible_p
      (-1 : ℤ_[3]) isUnit_two_padicIntThree isUnit_neg_one_padicIntThree
      not_isSquare_neg_one_quot_padicIntThree padicIntThree_norm_surj_units
  { U with
    ϖ := (3 : ℤ_[3])
    hϖ := PadicInt.irreducible_p
    finiteRes := padicIntQuotSpan_finite 3
    inert_irr := fun h ↦ by
      have hassoc : Associated U.ϖ (3 : ℤ_[3]) := by
        rw [← Ideal.span_singleton_eq_span_singleton, ← U.hϖ.maximalIdeal_eq]
        simpa only [Nat.cast_ofNat] using (PadicInt.irreducible_p (p := 3)).maximalIdeal_eq
      rcases hassoc with ⟨u, hu⟩
      have hmap : algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (3 : ℤ_[3]) =
          algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) U.ϖ *
            algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (u : ℤ_[3]) := by
        rw [← map_mul, hu]
      have hunit : IsUnit (algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (u : ℤ_[3])) :=
        u.isUnit.map _
      have hassocE : Associated (algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) U.ϖ)
          (algebraMap ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0) (3 : ℤ_[3])) := by
        rcases hunit with ⟨v, hv⟩
        exact ⟨v, by rw [hv, ← hmap]⟩
      exact hassocE.irreducible (U.inert_irr h) }

/-- The uniformizer of `padicInertThreeUnramified` is `(3 : ℤ_[3])`. -/
@[simp] theorem padicInertThreeUnramified_varpi :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
        (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    padicInertThreeUnramified.ϖ = (3 : ℤ_[3]) := by
  rfl

/-- The quadratic sign of `padicInertThreeUnramified` is `-1`. -/
@[simp] theorem padicInertThreeUnramified_quadSign :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
        (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    padicInertThreeUnramified.quadSign = -1 :=
  quadAlg_padicIntThree_quadSign_eq_neg_one padicInertThreeUnramified

/-- The residue field cardinality of `padicInertThreeUnramified` is `3`. -/
@[simp] theorem padicInertThreeUnramified_resCard :
    let _ : Algebra (QuadraticAlgebra ℤ_[3] (-1) 0) (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      UnramifiedQuadEtale.quadAlgBaseChange ℤ_[3] ℚ_[3] (-1)
    have _ : IsScalarTower ℤ_[3] (QuadraticAlgebra ℤ_[3] (-1) 0)
        (QuadraticAlgebra ℚ_[3] (-1) 0) :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ QuadraticAlgebra.ext rfl (map_zero _).symm
    padicInertThreeUnramified.resCard = 3 := by
  exact padicIntQuotSpan_card 3

/-! ### Section 3: Canonical Unramified $p$-Adic Additive Character -/

private theorem padic_exists_pow_mul_norm_le_one (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    ∃ k : ℕ, ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · refine ⟨(-x.valuation).toNat, ?_⟩
    rw [norm_mul, norm_pow, Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx]
    have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
    rw [inv_pow, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hp_pos.ne']
    have hexp : -(((-x.valuation).toNat : ℤ)) + -x.valuation ≤ 0 := by omega
    calc (p : ℝ) ^ (-(((-x.valuation).toNat : ℤ)) + -x.valuation)
        ≤ (p : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ hp hexp
      _ = 1 := zpow_zero _

private theorem padic_stdAddChar_shift (p : ℕ) [Fact p.Prime] (k m : ℕ) (a : ℤ_[p]) :
    let _ : NeZero (p ^ (k + m)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ZMod.stdAddChar (PadicInt.toZModPow (k + m) ((p : ℤ_[p]) ^ m * a)) =
      ZMod.stdAddChar (PadicInt.toZModPow k a) := by
  dsimp only
  let _ : NeZero (p ^ (k + m)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  set z : ZMod (p ^ (k + m)) := PadicInt.toZModPow (k + m) a
  have hsub_km : a - (z.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ (k + m)} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val]
    exact sub_self _
  have hsub_k : a - (z.val : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} :=
    Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (Nat.le_add_right k m)) hsub_km
  have hk_eq : PadicInt.toZModPow k a = ((z.val : ℤ) : ZMod (p ^ k)) := by
    have h0 : PadicInt.toZModPow k (a - (z.val : ℤ_[p])) = 0 := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow]
      exact hsub_k
    rw [map_sub, map_natCast, sub_eq_zero] at h0
    simpa using h0
  have hkm_eq : PadicInt.toZModPow (k + m) ((p : ℤ_[p]) ^ m * a) =
      (((p ^ m * z.val : ℕ) : ℤ) : ZMod (p ^ (k + m))) := by
    rw [map_mul, map_pow, map_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [hkm_eq, hk_eq, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe]
  congr 1
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let n : ℕ := z.val
  have hden : ((p ^ (k + m) : ℕ) : ℂ) = (p : ℂ) ^ k * (p : ℂ) ^ m := by
    rw [pow_add]
    push_cast
    rfl
  change 2 * (Real.pi : ℂ) * Complex.I * (((p ^ m * n : ℕ) : ℤ) : ℂ) / ((p ^ (k + m) : ℕ) : ℂ) =
    2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) / ((p ^ k : ℕ) : ℂ)
  rw [hden]
  push_cast
  field_simp [hpC]

private theorem padic_stdAddChar_indep (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} {k₁ k₂ : ℕ}
    (h₁ : ‖(p : ℚ_[p]) ^ k₁ * x‖ ≤ 1) (h₂ : ‖(p : ℚ_[p]) ^ k₂ * x‖ ≤ 1) :
    let _ : NeZero (p ^ k₁) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    let _ : NeZero (p ^ k₂) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ZMod.stdAddChar (PadicInt.toZModPow k₁ (Padic.lift ((p : ℚ_[p]) ^ k₁ * x) h₁)) =
      ZMod.stdAddChar (PadicInt.toZModPow k₂ (Padic.lift ((p : ℚ_[p]) ^ k₂ * x) h₂)) := by
  dsimp only
  let _ : NeZero (p ^ k₁) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let _ : NeZero (p ^ k₂) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hstep : ∀ {k m : ℕ} (hk : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1)
      (hkm : ‖(p : ℚ_[p]) ^ (k + m) * x‖ ≤ 1),
      let _ : NeZero (p ^ (k + m)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      ZMod.stdAddChar (PadicInt.toZModPow (k + m) (Padic.lift ((p : ℚ_[p]) ^ (k + m) * x) hkm)) =
        ZMod.stdAddChar (PadicInt.toZModPow k (Padic.lift ((p : ℚ_[p]) ^ k * x) hk)) := by
    intro k m hk hkm
    have hlift : Padic.lift ((p : ℚ_[p]) ^ (k + m) * x) hkm =
        (p : ℤ_[p]) ^ m * Padic.lift ((p : ℚ_[p]) ^ k * x) hk := by
      apply Subtype.ext
      change (p : ℚ_[p]) ^ (k + m) * x = (p : ℚ_[p]) ^ m * ((p : ℚ_[p]) ^ k * x)
      rw [pow_add]
      ring
    rw [hlift]
    exact padic_stdAddChar_shift p k m _
  rcases le_total k₁ k₂ with hle | hle
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (hstep h₁ h₂).symm
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact hstep h₂ h₁

/-- Canonical unramified $p$-adic additive character $\psi_p : \mathbb{Q}_p \to \mathbb{C}^\times$
of conductor $\mathbb{Z}_p$, defined by
$\psi_p(x) = \exp(2\pi i \cdot ((p^k x) \bmod p^k) / p^k)$ for any $k \in \mathbb{N}$ with
$p^k x \in \mathbb{Z}_p$. -/
noncomputable def padicAddChar (p : ℕ) [Fact p.Prime] : AddChar ℚ_[p] ℂ where
  toFun x :=
    let k := (padic_exists_pow_mul_norm_le_one p x).choose
    let hk := (padic_exists_pow_mul_norm_le_one p x).choose_spec
    let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ZMod.stdAddChar (PadicInt.toZModPow k (Padic.lift ((p : ℚ_[p]) ^ k * x) hk))
  map_zero_eq_one' := by
    dsimp only
    have h0 : ‖(p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])‖ ≤ 1 := by simp
    rw [padic_stdAddChar_indep p _ h0]
    have hlift : Padic.lift ((p : ℚ_[p]) ^ 0 * (0 : ℚ_[p])) h0 = 0 := by
      apply Subtype.ext; simp
    rw [hlift, map_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    dsimp only
    set kx := (padic_exists_pow_mul_norm_le_one p x).choose
    set ky := (padic_exists_pow_mul_norm_le_one p y).choose
    let k := max kx ky
    have hp_le : ‖(p : ℚ_[p])‖ ≤ 1 := by
      rw [Padic.norm_p]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
    have hkx' : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show kx ≤ k from le_max_left kx ky)
      rw [hm, add_comm, pow_add, mul_assoc, norm_mul, norm_pow]
      calc ‖(p : ℚ_[p])‖ ^ m * ‖(p : ℚ_[p]) ^ kx * x‖
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hp_le)
            (padic_exists_pow_mul_norm_le_one p x).choose_spec (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hky' : ‖(p : ℚ_[p]) ^ k * y‖ ≤ 1 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show ky ≤ k from le_max_right kx ky)
      rw [hm, add_comm, pow_add, mul_assoc, norm_mul, norm_pow]
      calc ‖(p : ℚ_[p])‖ ^ m * ‖(p : ℚ_[p]) ^ ky * y‖
          ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hp_le)
            (padic_exists_pow_mul_norm_le_one p y).choose_spec (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hkxy' : ‖(p : ℚ_[p]) ^ k * (x + y)‖ ≤ 1 := by
      rw [mul_add]
      exact le_trans (Padic.nonarchimedean _ _) (max_le hkx' hky')
    rw [padic_stdAddChar_indep p _ hkxy', padic_stdAddChar_indep p _ hkx',
      padic_stdAddChar_indep p _ hky']
    have hlift : Padic.lift ((p : ℚ_[p]) ^ k * (x + y)) hkxy' =
        Padic.lift ((p : ℚ_[p]) ^ k * x) hkx' + Padic.lift ((p : ℚ_[p]) ^ k * y) hky' := by
      apply Subtype.ext
      change (p : ℚ_[p]) ^ k * (x + y) = (p : ℚ_[p]) ^ k * x + (p : ℚ_[p]) ^ k * y
      exact mul_add _ _ _
    rw [hlift, map_add, AddChar.map_add_eq_mul]

/-- Evaluation formula for `padicAddChar p x` at any exponent `k` with `‖p^k * x‖ ≤ 1`. -/
theorem padicAddChar_apply_of_norm_le_one (p : ℕ) [Fact p.Prime] {x : ℚ_[p]} {k : ℕ}
    (hk : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1) :
    let _ : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    padicAddChar p x =
      ZMod.stdAddChar (PadicInt.toZModPow k (Padic.lift ((p : ℚ_[p]) ^ k * x) hk)) :=
  padic_stdAddChar_indep p _ hk

/-- `padicAddChar p` is trivial on coerced elements of `ℤ_[p]`. -/
@[simp] theorem padicAddChar_coe_padicInt (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    padicAddChar p (a : ℚ_[p]) = 1 := by
  have h0 : ‖(p : ℚ_[p]) ^ 0 * (a : ℚ_[p])‖ ≤ 1 := by
    simpa using PadicInt.norm_le_one a
  rw [padicAddChar_apply_of_norm_le_one p h0]
  have hsub : Subsingleton (ZMod (p ^ 0)) := by
    rw [pow_zero]
    infer_instance
  have hzero : PadicInt.toZModPow 0 (Padic.lift ((p : ℚ_[p]) ^ 0 * (a : ℚ_[p])) h0) = 0 :=
    Subsingleton.elim _ _
  rw [hzero, AddChar.map_zero_eq_one]

/-- `padicAddChar p` is trivial on `ℤ_[p]`. -/
theorem padicAddChar_of_padicInt (p : ℕ) [Fact p.Prime] (a : ℤ_[p]) :
    padicAddChar p (algebraMap ℤ_[p] ℚ_[p] a) = 1 :=
  padicAddChar_coe_padicInt p a

/-- Exact value `padicAddChar p ((p : ℚ_[p])⁻¹) = exp (2πi / p)`. -/
theorem padicAddChar_inv_p (p : ℕ) [Fact p.Prime] :
    padicAddChar p ((p : ℚ_[p])⁻¹) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have h1 : ‖(p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹‖ ≤ 1 := by
    rw [pow_one, mul_inv_cancel₀ hpQ, norm_one]
  rw [padicAddChar_apply_of_norm_le_one p h1]
  have hlift : Padic.lift ((p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹) h1 = 1 := by
    apply Subtype.ext
    change (p : ℚ_[p]) ^ 1 * (p : ℚ_[p])⁻¹ = 1
    rw [pow_one, mul_inv_cancel₀ hpQ]
  rw [hlift, map_one]
  have hcast : (1 : ZMod (p ^ 1)) = ((1 : ℤ) : ZMod (p ^ 1)) := by simp
  rw [hcast, ZMod.stdAddChar_coe]
  simp

/-- `padicAddChar p` is nontrivial at `p⁻¹`, so its conductor is precisely `ℤ_[p]`. -/
theorem padicAddChar_inv_p_ne_one (p : ℕ) [Fact p.Prime] :
    padicAddChar p ((p : ℚ_[p])⁻¹) ≠ 1 := by
  rw [padicAddChar_inv_p, Ne, Complex.exp_eq_one_iff]
  rintro ⟨n, hn⟩
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmul : (2 : ℂ) * Real.pi * Complex.I = n * (2 * Real.pi * Complex.I) * p := by
    exact (div_eq_iff hpC).mp hn
  have h1 : (1 : ℂ) = (n : ℂ) * (p : ℂ) := by
    apply mul_left_cancel₀ h2piI
    linear_combination hmul
  have hint : (1 : ℤ) = n * (p : ℤ) := by exact_mod_cast h1
  have hdvd : (p : ℤ) ∣ 1 := ⟨n, by linarith⟩
  have hp_le : p ≤ 1 := by
    have : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
    exact Nat.le_of_dvd Nat.one_pos this
  exact absurd hp_le (not_le.mpr (Fact.out : p.Prime).one_lt)

end UnitarySiegel
