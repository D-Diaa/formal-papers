module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.JacobianSmooth

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Characteristic-`p` Poonen Bertini Counting

This module builds the quantitative counting engine for Poonen's Bertini hypersurface
theorem over finite fields, proved under standard Lean axioms:

1. **Characteristic-`p` Poonen ansatz** (`PoonenSpace`, `poonenPerturb`, `poonenPoly`):
   perturbation of an arbitrary base homogeneous polynomial `F₀` by `p`-th-power terms,
   establishing homogeneity (`poonenPerturb_isHomogeneous`, `poonenPoly_isHomogeneous`),
   ideal membership (`poonenPerturb_mem_ideal`), additivity (`poonenPerturb_add`), and
   first-order jet vanishing and preservation (`pderiv_dehomogenize_poonenPerturb_mem`,
   `pderiv_dehomogenize_poonenPoly_sub_mem`).
2. **Medium-degree exact coset bound** (`card_medium_bad_mul_le`): exact fiber count for closed
   points of degree `≤ D - dG' ℓ₀` via Frobenius surjectivity on finite residue fields.
3. **High-degree sequential-reveal bound** (`card_high_bad_mul_le`): coordinatewise splitting of
   `PoonenSpace` combined with `card_minimalPrimes_le_bezout` and degree-filtration dimension
   bounds (`finrank_filtration_ge_of_not_finite` / `finrank_filtration_ge_of_finite`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Bertini.PoonenQ`, `PaperLib.AlgebraicGeometry.Bertini.PoonenB`,
  `PaperLib.AlgebraicGeometry.Bertini.PoonenSpace`: parameter spaces for the Poonen ansatz.
* `PaperLib.AlgebraicGeometry.Bertini.poonenPerturb`,
  `PaperLib.AlgebraicGeometry.Bertini.poonenPerturbHom`: characteristic-`p` perturbation form
  and its `AddMonoidHom` packaging.
* `PaperLib.AlgebraicGeometry.Bertini.poonenPoly`: perturbed polynomial
  `F₀ + poonenPerturb p D dG' G' ω` for an arbitrary base polynomial `F₀`.

## Main results

* `PaperLib.AlgebraicGeometry.Bertini.finite_poonenSpace`: finiteness of `PoonenSpace` over a
  finite field.
* `PaperLib.AlgebraicGeometry.Bertini.poonenPerturb_isHomogeneous`,
  `PaperLib.AlgebraicGeometry.Bertini.poonenPoly_isHomogeneous`: homogeneity of degree `p * D`.
* `PaperLib.AlgebraicGeometry.Bertini.pderiv_dehomogenize_poonenPerturb_mem`,
  `PaperLib.AlgebraicGeometry.Bertini.pderiv_dehomogenize_poonenPoly_sub_mem`: affine gradient
  vanishing of the perturbation and jet preservation for `poonenPoly` relative to `F₀`.
* `PaperLib.AlgebraicGeometry.Bertini.card_medium_bad_mul_le`: medium-degree bad-locus bound.
* `PaperLib.AlgebraicGeometry.Bertini.card_high_bad_mul_le`: high-degree bad-locus bound.

## References

* B. Poonen (2004), *Bertini theorems over finite fields*, Annals of Mathematics **160**,
  1099–1127, `doi:10.4007/annals.2004.160.1099`.
-/

namespace PaperLib.AlgebraicGeometry.Bertini

open MvPolynomial AlgebraicGeometry.Parahoric

universe u

/-! ### Characteristic-`p` Poonen Ansatz and Medium/High-Degree Counts -/

/-- The `Q`-coordinate space of the Poonen perturbation ansatz. -/
public abbrev PoonenQ (k : Type u) [Field k] {L : ℕ} (M D : ℕ) (dG' : Fin L → ℕ) :=
  ∀ ℓ : Fin L, homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ)

/-- The `B`-coordinate space of the Poonen perturbation ansatz. -/
public abbrev PoonenB (k : Type u) [Field k] {L : ℕ} (M D : ℕ) (dG' : Fin L → ℕ) :=
  ∀ ℓ : Fin L, Fin (M + 1) → Fin M → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ)

/-- The full parameter space `Ω = PoonenQ × PoonenB` of the Poonen ansatz. -/
public abbrev PoonenSpace (k : Type u) [Field k] {L : ℕ} (M D : ℕ) (dG' : Fin L → ℕ) :=
  PoonenQ k M D dG' × PoonenB k M D dG'

private abbrev HighBadRest (k : Type u) [Field k] {M c L : ℕ} (D : ℕ) (dG' : Fin L → ℕ)
    (r : Fin (M + 1)) (col : Fin c ↪ Fin M) (ℓ₀ : Fin L) :=
  {ω : PoonenSpace k M D dG' //
    ω.1 ℓ₀ = 0 ∧ ∀ s : Fin (M - c), ω.2 ℓ₀ r (compEmb col s) = 0}

section PoonenAnsatz

variable {k : Type u} [Field k]

private theorem finite_homogComp [Finite k] (M d : ℕ) :
    Finite (homogeneousSubmodule (Fin M) k d) := by
  have _ : Module.Finite k (homogeneousSubmodule (Fin M) k d) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (R := k) (σ := Fin M) d)
  exact Module.finite_of_finite k

/-- Every Poonen parameter space over a finite field is finite. -/
public theorem finite_poonenSpace [Finite k] {M L D : ℕ} {dG' : Fin L → ℕ} :
    Finite (PoonenSpace k M D dG') := by
  have _ : ∀ ℓ, Finite (homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ)) :=
    fun ℓ => finite_homogComp (M + 1) _
  have _ : ∀ ℓ, Finite (homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ)) :=
    fun ℓ => finite_homogComp (M + 1) _
  infer_instance

/-- The characteristic-`p` Poonen perturbation polynomial determined by `ω ∈ PoonenSpace`. -/
public noncomputable def poonenPerturb {M L : ℕ} (p D : ℕ) (dG' : Fin L → ℕ)
    (G' : Fin L → MvPolynomial (Fin (M + 1)) k) (ω : PoonenSpace k M D dG') :
    MvPolynomial (Fin (M + 1)) k :=
  ∑ ℓ : Fin L, (G' ℓ) ^ p *
    ((ω.1 ℓ).1 ^ p +
      ∑ r' : Fin (M + 1), ∑ j : Fin M,
        (ω.2 ℓ r' j).1 ^ p * X (r'.succAbove j) * X r' ^ (p - 1))

/-- The perturbed Poonen polynomial `F₀ + poonenPerturb p D dG' G' ω` for an arbitrary base
polynomial `F₀`. -/
public noncomputable def poonenPoly {M L : ℕ} (p D : ℕ) (F₀ : MvPolynomial (Fin (M + 1)) k)
    (dG' : Fin L → ℕ) (G' : Fin L → MvPolynomial (Fin (M + 1)) k) (ω : PoonenSpace k M D dG') :
    MvPolynomial (Fin (M + 1)) k :=
  F₀ + poonenPerturb p D dG' G' ω

/-- Unfolding identity for `poonenPoly`. -/
public theorem poonenPoly_def {M L : ℕ} (p D : ℕ) (F₀ : MvPolynomial (Fin (M + 1)) k)
    (dG' : Fin L → ℕ) (G' : Fin L → MvPolynomial (Fin (M + 1)) k) (ω : PoonenSpace k M D dG') :
    poonenPoly p D F₀ dG' G' ω = F₀ + poonenPerturb p D dG' G' ω :=
  (rfl)

/-- Every `poonenPerturb p D dG' G' ω` is homogeneous of degree `p * D` when `1 ≤ p` and
`dG' ℓ + 1 ≤ D` for all `ℓ`. -/
public theorem poonenPerturb_isHomogeneous {M L : ℕ} {p D : ℕ} (hp : 1 ≤ p)
    {dG' : Fin L → ℕ} (hD : ∀ ℓ, dG' ℓ + 1 ≤ D)
    {G' : Fin L → MvPolynomial (Fin (M + 1)) k} (hG' : ∀ ℓ, (G' ℓ).IsHomogeneous (dG' ℓ))
    (ω : PoonenSpace k M D dG') :
    (poonenPerturb p D dG' G' ω).IsHomogeneous (p * D) := by
  refine IsHomogeneous.sum _ _ _ fun ℓ _ => ?_
  have hQ : ((ω.1 ℓ).1 ^ p).IsHomogeneous (p * (D - dG' ℓ)) := by
    have h := (ω.1 ℓ).2.pow p
    rwa [mul_comm] at h
  have hB : (∑ r' : Fin (M + 1), ∑ j : Fin M,
      (ω.2 ℓ r' j).1 ^ p * X (r'.succAbove j) * X r' ^ (p - 1)).IsHomogeneous
      (p * (D - dG' ℓ)) := by
    refine IsHomogeneous.sum _ _ _ fun r' _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
    have h1 := ((ω.2 ℓ r' j).2.pow p).mul (isHomogeneous_X k (r'.succAbove j))
    have h2 := h1.mul (isHomogeneous_X_pow (R := k) r' (p - 1))
    have hdeg : (D - 1 - dG' ℓ) * p + 1 + (p - 1) = p * (D - dG' ℓ) := by
      have hℓ := hD ℓ
      have hsub : D - dG' ℓ = (D - 1 - dG' ℓ) + 1 := by omega
      rw [hsub, Nat.mul_add, mul_one, mul_comm p]
      omega
    rwa [hdeg] at h2
  have hGpow : ((G' ℓ) ^ p).IsHomogeneous (p * dG' ℓ) := by
    have h := (hG' ℓ).pow p
    rwa [mul_comm] at h
  have hmul := hGpow.mul (hQ.add hB)
  have htot : p * dG' ℓ + p * (D - dG' ℓ) = p * D := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by have := hD ℓ; omega)]
  rwa [htot] at hmul

/-- Every `poonenPoly p D F₀ dG' G' ω` is homogeneous of degree `p * D` when `F₀` has degree
`p * D`, `1 ≤ p`, and `dG' ℓ + 1 ≤ D` for all `ℓ`. -/
public theorem poonenPoly_isHomogeneous {M L : ℕ} {p D : ℕ} (hp : 1 ≤ p)
    {F₀ : MvPolynomial (Fin (M + 1)) k} (hF₀ : F₀.IsHomogeneous (p * D))
    {dG' : Fin L → ℕ} (hD : ∀ ℓ, dG' ℓ + 1 ≤ D)
    {G' : Fin L → MvPolynomial (Fin (M + 1)) k} (hG' : ∀ ℓ, (G' ℓ).IsHomogeneous (dG' ℓ))
    (ω : PoonenSpace k M D dG') :
    (poonenPoly p D F₀ dG' G' ω).IsHomogeneous (p * D) := by
  rw [poonenPoly_def]
  exact hF₀.add (poonenPerturb_isHomogeneous hp hD hG' ω)

/-- Every `poonenPerturb p D dG' G' ω` lies in any ideal `I` containing all `G' ℓ` whenever
`1 ≤ p`. -/
public theorem poonenPerturb_mem_ideal {M L : ℕ} {p D : ℕ} (hp : 1 ≤ p)
    {dG' : Fin L → ℕ} {G' : Fin L → MvPolynomial (Fin (M + 1)) k}
    (I : Ideal (MvPolynomial (Fin (M + 1)) k)) (hG' : ∀ ℓ, G' ℓ ∈ I)
    (ω : PoonenSpace k M D dG') :
    poonenPerturb p D dG' G' ω ∈ I := by
  refine I.sum_mem fun ℓ _ => I.mul_mem_right _ ?_
  obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [hp', pow_succ]
  exact I.mul_mem_left _ (hG' ℓ)

/-- At `ω = 0`, `poonenPerturb p D dG' G' 0` vanishes whenever `1 ≤ p`. -/
public theorem poonenPerturb_zero {M L : ℕ} {p D : ℕ} (hp : 1 ≤ p)
    (dG' : Fin L → ℕ) (G' : Fin L → MvPolynomial (Fin (M + 1)) k) :
    poonenPerturb p D dG' G' 0 = 0 := by
  simp [poonenPerturb, zero_pow (by omega : p ≠ 0)]

/-- In characteristic `p`, `poonenPerturb p D dG' G'` is additive in `ω ∈ PoonenSpace`. -/
public theorem poonenPerturb_add {M L : ℕ} {p D : ℕ} [CharP k p] [Fact p.Prime]
    (dG' : Fin L → ℕ) (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (ω₁ ω₂ : PoonenSpace k M D dG') :
    poonenPerturb p D dG' G' (ω₁ + ω₂) =
      poonenPerturb p D dG' G' ω₁ + poonenPerturb p D dG' G' ω₂ := by
  unfold poonenPerturb
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [← mul_add]
  congr 1
  change ((ω₁.1 ℓ).1 + (ω₂.1 ℓ).1) ^ p +
      ∑ r' : Fin (M + 1), ∑ j : Fin M,
        ((ω₁.2 ℓ r' j).1 + (ω₂.2 ℓ r' j).1) ^ p * X (r'.succAbove j) * X r' ^ (p - 1) = _
  rw [add_pow_char]
  have hsum : (∑ r' : Fin (M + 1), ∑ j : Fin M,
      ((ω₁.2 ℓ r' j).1 + (ω₂.2 ℓ r' j).1) ^ p * X (r'.succAbove j) * X r' ^ (p - 1)) =
      (∑ r' : Fin (M + 1), ∑ j : Fin M,
        (ω₁.2 ℓ r' j).1 ^ p * X (r'.succAbove j) * X r' ^ (p - 1)) +
      (∑ r' : Fin (M + 1), ∑ j : Fin M,
        (ω₂.2 ℓ r' j).1 ^ p * X (r'.succAbove j) * X r' ^ (p - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_pow_char]
    ring
  rw [hsum]
  ring

/-- `poonenPerturb` packaged as an additive group homomorphism. -/
public noncomputable def poonenPerturbHom {M L : ℕ} (p D : ℕ) [CharP k p] [Fact p.Prime]
    (dG' : Fin L → ℕ) (G' : Fin L → MvPolynomial (Fin (M + 1)) k) :
    PoonenSpace k M D dG' →+ MvPolynomial (Fin (M + 1)) k where
  toFun := poonenPerturb p D dG' G'
  map_zero' := poonenPerturb_zero (Nat.Prime.one_le Fact.out) dG' G'
  map_add' := poonenPerturb_add dG' G'

/-- Evaluation of `poonenPerturbHom` at `ω` equals `poonenPerturb`. -/
@[simp]
public theorem poonenPerturbHom_apply {M L : ℕ} (p D : ℕ) [CharP k p] [Fact p.Prime]
    (dG' : Fin L → ℕ) (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (ω : PoonenSpace k M D dG') :
    poonenPerturbHom p D dG' G' ω = poonenPerturb p D dG' G' ω :=
  (rfl)

/-- At any ideal `m` containing every `TauCeti.dehomogenize r (G' ℓ)`, every affine partial
derivative of `TauCeti.dehomogenize r (poonenPerturb p D dG' G' ω)` lies in `m`. -/
public theorem pderiv_dehomogenize_poonenPerturb_mem {M L : ℕ} {p D : ℕ} [CharP k p]
    [Fact p.Prime] {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (m : Ideal (MvPolynomial (Fin M) k))
    (hG'm : ∀ ℓ, TauCeti.dehomogenize r (G' ℓ) ∈ m)
    (ω : PoonenSpace k M D dG') (j : Fin M) :
    pderiv j (TauCeti.dehomogenize r (poonenPerturb p D dG' G' ω)) ∈ m := by
  have hpow0 : ∀ (f : MvPolynomial (Fin M) k), pderiv j (f ^ p) = 0 := fun f => by
    rw [pderiv_pow, CharP.cast_eq_zero (MvPolynomial (Fin M) k) p, zero_mul, zero_mul]
  unfold poonenPerturb
  rw [map_sum, map_sum]
  refine m.sum_mem fun ℓ _ => ?_
  rw [map_mul, map_pow, Derivation.leibniz, hpow0, smul_zero, add_zero, smul_eq_mul]
  refine m.mul_mem_right _ ?_
  have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
  obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rw [hp', pow_succ]
  exact m.mul_mem_left _ (hG'm ℓ)

/-- At any ideal `m` containing every `TauCeti.dehomogenize r (G' ℓ)`, the affine gradient of
`poonenPoly p D F₀ dG' G' ω` agrees with that of `F₀` modulo `m`. -/
public theorem pderiv_dehomogenize_poonenPoly_sub_mem {M L : ℕ} {p D : ℕ} [CharP k p]
    [Fact p.Prime] (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (m : Ideal (MvPolynomial (Fin M) k))
    (hG'm : ∀ ℓ, TauCeti.dehomogenize r (G' ℓ) ∈ m)
    (ω : PoonenSpace k M D dG') (j : Fin M) :
    pderiv j (TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω)) -
      pderiv j (TauCeti.dehomogenize r F₀) ∈ m := by
  rw [poonenPoly_def, map_add, map_add, add_sub_cancel_left]
  exact pderiv_dehomogenize_poonenPerturb_mem G' r m hG'm ω j

/-- Single-coordinate injection into the `Q ℓ₀` slot of `PoonenSpace`. -/
private noncomputable def singleQ {M L D : ℕ} {dG' : Fin L → ℕ} (ℓ₀ : Fin L)
    (q : homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)) :
    PoonenSpace k M D dG' :=
  (fun ℓ => if h : ℓ = ℓ₀ then h ▸ q else 0, 0)

/-- Single-coordinate injection into the `B ℓ₀ r j₀` slot of `PoonenSpace`. -/
private noncomputable def singleB {M L D : ℕ} {dG' : Fin L → ℕ} (ℓ₀ : Fin L)
    (r : Fin (M + 1)) (j₀ : Fin M)
    (b : homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)) :
    PoonenSpace k M D dG' :=
  (0, fun ℓ r' j => if h : ℓ = ℓ₀ ∧ r' = r ∧ j = j₀ then h.1 ▸ b else 0)

private theorem poonenPerturb_singleQ {M L : ℕ} {p D : ℕ} (hp : 1 ≤ p)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k) (ℓ₀ : Fin L)
    (q : homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)) :
    poonenPerturb p D dG' G' (singleQ ℓ₀ q) = (G' ℓ₀) ^ p * q.1 ^ p := by
  have hp0 : p ≠ 0 := by omega
  unfold poonenPerturb singleQ
  rw [Finset.sum_eq_single ℓ₀]
  · simp [zero_pow hp0]
  · intro ℓ _ hne
    simp [hne, zero_pow hp0]
  · intro h; exact absurd (Finset.mem_univ ℓ₀) h

private theorem poonenPerturb_singleB {M L : ℕ} {p D : ℕ} (hp : 1 ≤ p)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k) (ℓ₀ : Fin L)
    (r : Fin (M + 1)) (j₀ : Fin M)
    (b : homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)) :
    poonenPerturb p D dG' G' (singleB ℓ₀ r j₀ b) =
      (G' ℓ₀) ^ p * (b.1 ^ p * X (r.succAbove j₀) * X r ^ (p - 1)) := by
  have hp0 : p ≠ 0 := by omega
  unfold poonenPerturb singleB
  rw [Finset.sum_eq_single ℓ₀]
  · simp only [Pi.zero_apply, ZeroMemClass.coe_zero, zero_pow hp0, zero_add]
    congr 1
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne; simp [hne, zero_pow hp0]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    · intro r' _ hne
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hne, zero_pow hp0]
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro ℓ _ hne
    have hzero : (∑ r' : Fin (M + 1), ∑ j : Fin M,
        ((if h : ℓ = ℓ₀ ∧ r' = r ∧ j = j₀ then h.1 ▸ b else 0 :
            homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ)).1 ^ p *
          X (r'.succAbove j) * X r' ^ (p - 1))) = 0 :=
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun j _ => by simp [hne, zero_pow hp0]
    simp [hzero, zero_pow hp0]
  · intro h; exact absurd (Finset.mem_univ ℓ₀) h

private theorem dehomogenize_poonenPerturb_singleB {M L : ℕ} {p D : ℕ} (hp : 1 ≤ p)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k) (ℓ₀ : Fin L)
    (r : Fin (M + 1)) (j₀ : Fin M)
    (b : homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)) :
    TauCeti.dehomogenize r (poonenPerturb p D dG' G' (singleB ℓ₀ r j₀ b)) =
      TauCeti.dehomogenize r (G' ℓ₀) ^ p * TauCeti.dehomogenize r b.1 ^ p * X j₀ := by
  rw [poonenPerturb_singleB hp]
  simp only [map_mul, map_pow, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
    Fin.insertNth_apply_same, one_pow, mul_one]
  ring

private theorem jacobianMinor_snoc_extendEmb_add {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin M) k) (g₁ g₂ : MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (s : Fin (M - c)) :
    jacobianMinor (Fin.snoc fs (g₁ + g₂)) (extendEmb col s) =
      jacobianMinor (Fin.snoc fs g₁) (extendEmb col s) +
        jacobianMinor (Fin.snoc fs g₂) (extendEmb col s) := by
  rw [jacobianMinor_snoc_extendEmb, jacobianMinor_snoc_extendEmb, jacobianMinor_snoc_extendEmb]
  simp only [map_add, add_mul, Finset.sum_add_distrib]
  ring

private theorem jacobianMinor_snoc_extendEmb_zero {M c : ℕ}
    (fs : Fin c → MvPolynomial (Fin M) k) (col : Fin c ↪ Fin M) (s : Fin (M - c)) :
    jacobianMinor (Fin.snoc fs 0) (extendEmb col s) = 0 := by
  rw [jacobianMinor_snoc_extendEmb]
  simp

private theorem jacobianMinor_snoc_extendEmb_singleQ {M c L : ℕ} {p D : ℕ} [CharP k p]
    [Fact p.Prime] {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (ℓ₀ : Fin L) (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (s : Fin (M - c))
    (q : homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)) :
    jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
      (poonenPerturb p D dG' G' (singleQ ℓ₀ q)))) (extendEmb col s) = 0 := by
  rw [poonenPerturb_singleQ (Nat.Prime.one_le Fact.out), map_mul, map_pow, map_pow, ← mul_pow,
    jacobianMinor_snoc_extendEmb]
  simp

private theorem jacobianMinor_snoc_extendEmb_singleB {M c L : ℕ} {p D : ℕ} [CharP k p]
    [Fact p.Prime] {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (ℓ₀ : Fin L) (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (s s' : Fin (M - c))
    (b : homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)) :
    jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
      (poonenPerturb p D dG' G' (singleB ℓ₀ r (compEmb col s') b)))) (extendEmb col s) =
      if s = s' then
        TauCeti.dehomogenize r (G' ℓ₀) ^ p * jacobianMinor fs col *
          TauCeti.dehomogenize r b.1 ^ p
      else 0 := by
  rw [dehomogenize_poonenPerturb_singleB (Nat.Prime.one_le Fact.out), ← mul_pow,
    jacobianMinor_snoc_extendEmb]
  have hcol0 : ∀ a : Fin c, pderiv (col a)
      ((TauCeti.dehomogenize r (G' ℓ₀) * TauCeti.dehomogenize r b.1) ^ p *
        X (compEmb col s')) = 0 := fun a => by
    rw [pderiv_pow_char_mul_X, ite_eq_right (compEmb_ne col s' a).symm]
  split_ifs with hss
  · subst hss
    have hcomp : pderiv (compEmb col s)
        ((TauCeti.dehomogenize r (G' ℓ₀) * TauCeti.dehomogenize r b.1) ^ p *
          X (compEmb col s)) =
        (TauCeti.dehomogenize r (G' ℓ₀) * TauCeti.dehomogenize r b.1) ^ p := by
      rw [pderiv_pow_char_mul_X, ite_eq_left rfl]
    simp only [hcomp, hcol0, zero_mul, Finset.sum_const_zero, add_zero]
    rw [mul_pow]
    ring
  · have hcomp : pderiv (compEmb col s)
        ((TauCeti.dehomogenize r (G' ℓ₀) * TauCeti.dehomogenize r b.1) ^ p *
          X (compEmb col s')) = 0 := by
      rw [pderiv_pow_char_mul_X, ite_eq_right (fun h => hss ((compEmb col).injective h))]
    simp [hcomp, hcol0]

/-- **Medium-degree exact coset bound**: at any maximal ideal `m` of degree `e ≤ D - dG' ℓ₀`
where `jacobianMinor fs col ∉ m` and `TauCeti.dehomogenize r (G' ℓ₀) ∉ m`, the proportion of
parameters `ω ∈ PoonenSpace` for which `poonenPoly p D F₀ dG' G' ω` vanishes and fails
smoothness at `m` is at most `q ^ (-(M - c + 1) * e)`. -/
public theorem card_medium_bad_mul_le [Finite k] {M c L : ℕ} {p D : ℕ} [CharP k p]
    [Fact p.Prime] (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (m : Ideal (MvPolynomial (Fin M) k)) [hm : m.IsMaximal]
    (hjac : jacobianMinor fs col ∉ m) (hG' : TauCeti.dehomogenize r (G' ℓ₀) ∉ m)
    (hdeg : Module.finrank k (MvPolynomial (Fin M) k ⧸ m) ≤ D - dG' ℓ₀)
    (hD : dG' ℓ₀ + 1 ≤ D) :
    Nat.card {ω : PoonenSpace k M D dG' //
      TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω) ∈ m ∧
      ¬ IsSmoothAtPoint (Fin.snoc fs (TauCeti.dehomogenize r
          (poonenPoly p D F₀ dG' G' ω))) m} *
      Nat.card k ^ ((M - c + 1) * Module.finrank k (MvPolynomial (Fin M) k ⧸ m)) ≤
      Nat.card (PoonenSpace k M D dG') := by
  let κ := MvPolynomial (Fin M) k ⧸ m
  let _ : Field κ := Ideal.Quotient.field m
  have _ : Module.Finite k κ := finite_quotient_of_isMaximal m
  have _ : Finite κ := Module.finite_of_finite k
  have _ : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  let d := M - c
  let π := Ideal.Quotient.mk m
  have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
  let Φ : PoonenSpace k M D dG' →+ κ × (Fin d → κ) :=
    { toFun := fun ω =>
        let g := TauCeti.dehomogenize r (poonenPerturb p D dG' G' ω)
        (π g, fun s => π (jacobianMinor (Fin.snoc fs g) (extendEmb col s)))
      map_zero' := by
        ext
        · simp [poonenPerturb_zero hp]
        · simp [poonenPerturb_zero hp, jacobianMinor_snoc_extendEmb_zero]
      map_add' := fun ω₁ ω₂ => by
        ext
        · simp [poonenPerturb_add]
        · simp [poonenPerturb_add, jacobianMinor_snoc_extendEmb_add] }
  let g₀ := TauCeti.dehomogenize r F₀
  let c₀ : κ × (Fin d → κ) :=
    (-(π g₀), fun s => -(π (jacobianMinor (Fin.snoc fs g₀) (extendEmb col s))))
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨y, z⟩
    have hfrob_surj : Function.Surjective (frobenius κ p) :=
      Finite.surjective_of_injective (frobenius_inj κ p)
    have hg'_ne : π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p ≠ 0 := by
      refine pow_ne_zero p ?_
      intro h0
      exact hG' (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hjac_ne : π (jacobianMinor fs col) ≠ 0 := fun h0 =>
      hjac (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hB_pick : ∀ s : Fin d,
        ∃ b : homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀),
          π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p *
            π (TauCeti.dehomogenize r b.1) ^ p * π (jacobianMinor fs col) = z s := by
      intro s
      obtain ⟨w, hw⟩ := hfrob_surj
        (z s / (π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p * π (jacobianMinor fs col)))
      have hsurj_B :
          (degreeLE M k (D - 1 - dG' ℓ₀)).map (Ideal.Quotient.mkₐ k m).toLinearMap = ⊤ :=
        surjective_mk_degreeLE_of_finrank_le (by omega)
      have hw_mem : w ∈ (degreeLE M k (D - 1 - dG' ℓ₀)).map
          (Ideal.Quotient.mkₐ k m).toLinearMap := by
        rw [hsurj_B]; trivial
      obtain ⟨pB, hpB, hpw⟩ := Submodule.mem_map.mp hw_mem
      let b := (dehomogenizeEquivDegreeLE (k := k) M r (D - 1 - dG' ℓ₀)).symm ⟨pB, hpB⟩
      have hb_dehom : TauCeti.dehomogenize r b.1 = pB := by
        rw [← dehomogenizeEquivDegreeLE_apply r (D - 1 - dG' ℓ₀) b]
        exact congrArg Subtype.val
          ((dehomogenizeEquivDegreeLE (k := k) M r (D - 1 - dG' ℓ₀)).apply_symm_apply ⟨pB, hpB⟩)
      refine ⟨b, ?_⟩
      have hwb : π (TauCeti.dehomogenize r b.1) = w := by rw [hb_dehom]; exact hpw
      rw [hwb]
      have hw' : w ^ p =
          z s / (π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p * π (jacobianMinor fs col)) := hw
      rw [hw']
      have hprod_ne :
          π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p * π (jacobianMinor fs col) ≠ 0 :=
        mul_ne_zero hg'_ne hjac_ne
      field_simp [hprod_ne]
    choose b hb using hB_pick
    let ωB : PoonenSpace k M D dG' := ∑ s : Fin d, singleB ℓ₀ r (compEmb col s) (b s)
    let y' : κ := y - (Φ ωB).1
    obtain ⟨wQ, hwQ⟩ := hfrob_surj (y' / π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p)
    have hsurj_Q :
        (degreeLE M k (D - dG' ℓ₀)).map (Ideal.Quotient.mkₐ k m).toLinearMap = ⊤ :=
      surjective_mk_degreeLE_of_finrank_le (by omega)
    have hwQ_mem :
        wQ ∈ (degreeLE M k (D - dG' ℓ₀)).map (Ideal.Quotient.mkₐ k m).toLinearMap := by
      rw [hsurj_Q]; trivial
    obtain ⟨pQ, hpQ, hpwQ⟩ := Submodule.mem_map.mp hwQ_mem
    let q := (dehomogenizeEquivDegreeLE (k := k) M r (D - dG' ℓ₀)).symm ⟨pQ, hpQ⟩
    have hq_dehom : TauCeti.dehomogenize r q.1 = pQ := by
      rw [← dehomogenizeEquivDegreeLE_apply r (D - dG' ℓ₀) q]
      exact congrArg Subtype.val
        ((dehomogenizeEquivDegreeLE (k := k) M r (D - dG' ℓ₀)).apply_symm_apply ⟨pQ, hpQ⟩)
    refine ⟨singleQ ℓ₀ q + ωB, ?_⟩
    rw [map_add]
    have hQ1 : (Φ (singleQ ℓ₀ q)).1 = y' := by
      change π (TauCeti.dehomogenize r (poonenPerturb p D dG' G' (singleQ ℓ₀ q))) = y'
      rw [poonenPerturb_singleQ hp, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hq_dehom]
      have hq' : π pQ = wQ := hpwQ
      rw [hq']
      have hwQ' : wQ ^ p = y' / π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p := hwQ
      rw [hwQ', mul_div_cancel₀ _ hg'_ne]
    have hQ2 : (Φ (singleQ ℓ₀ q)).2 = 0 := by
      ext s
      change π (jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
        (poonenPerturb p D dG' G' (singleQ ℓ₀ q)))) (extendEmb col s)) = 0
      rw [jacobianMinor_snoc_extendEmb_singleQ, map_zero]
    have hB2 : (Φ ωB).2 = z := by
      ext s
      have hadd_sum : Φ ωB = ∑ s' : Fin d, Φ (singleB ℓ₀ r (compEmb col s') (b s')) :=
        map_sum Φ _ _
      rw [hadd_sum, Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single s]
      · change π (jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
          (poonenPerturb p D dG' G' (singleB ℓ₀ r (compEmb col s) (b s)))))
          (extendEmb col s)) = z s
        rw [jacobianMinor_snoc_extendEmb_singleB, ite_eq_left rfl, map_mul, map_mul, map_pow,
          map_pow]
        have hcomm : π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p * π (jacobianMinor fs col) *
            π (TauCeti.dehomogenize r (b s).1) ^ p =
            π (TauCeti.dehomogenize r (G' ℓ₀)) ^ p *
            π (TauCeti.dehomogenize r (b s).1) ^ p * π (jacobianMinor fs col) := by ring
        rw [hcomm]
        exact hb s
      · intro s' _ hne
        change π (jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
          (poonenPerturb p D dG' G' (singleB ℓ₀ r (compEmb col s') (b s')))))
          (extendEmb col s)) = 0
        rw [jacobianMinor_snoc_extendEmb_singleB, ite_eq_right hne.symm, map_zero]
      · intro h; exact absurd (Finset.mem_univ s) h
    ext
    · simp [hQ1, y']
    · simp [hQ2, hB2]
  have _ : Finite (PoonenSpace k M D dG') := finite_poonenSpace
  have hsub_inj : Function.Injective (fun x : {ω : PoonenSpace k M D dG' //
      TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω) ∈ m ∧
      ¬ IsSmoothAtPoint (Fin.snoc fs (TauCeti.dehomogenize r
          (poonenPoly p D F₀ dG' G' ω))) m} =>
      (⟨x.1, by
        ext
        · have hmem := x.2.1
          rw [poonenPoly_def, map_add] at hmem
          have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          rw [map_add] at h0
          exact eq_neg_of_add_eq_zero_right h0
        · rename_i s
          have hnot : jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
              (poonenPoly p D F₀ dG' G' x.1))) (extendEmb col s) ∈ m := by
            by_contra hnm
            exact x.2.2 ((isSmoothAtPoint_iff _ _).mpr ⟨extendEmb col s, hnm⟩)
          rw [poonenPoly_def, map_add, jacobianMinor_snoc_extendEmb_add] at hnot
          have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hnot
          rw [map_add] at h0
          exact eq_neg_of_add_eq_zero_right h0⟩ :
      {ω : PoonenSpace k M D dG' // Φ ω = c₀})) :=
    fun _ _ h => Subtype.ext (congrArg
      (fun y : {ω : PoonenSpace k M D dG' // Φ ω = c₀} => y.1) h)
  have hcard_le := Nat.card_le_card_of_injective _ hsub_inj
  have hfib := card_fiber_mul_card_of_surjective Φ hΦ_surj c₀
  have hcard_target : Nat.card (κ × (Fin d → κ)) =
      Nat.card k ^ ((d + 1) * Module.finrank k κ) := by
    have hcard_κ : Nat.card κ = Nat.card k ^ Module.finrank k κ := by
      have e : κ ≃ₗ[k] (Fin (Module.finrank k κ) → k) :=
        (Module.finBasis k κ).equivFun
      rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, hcard_κ, ← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hcard_target] at hfib
  exact (Nat.mul_le_mul_right _ hcard_le).trans hfib.le

private noncomputable def highBadCombine {M c L D : ℕ} {dG' : Fin L → ℕ}
    (r : Fin (M + 1)) (col : Fin c ↪ Fin M) (ℓ₀ : Fin L) :
    HighBadRest k D dG' r col ℓ₀ ×
      (Fin (M - c) → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)) ×
      homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀) ≃
      PoonenSpace k M D dG' := by
  classical
  let d := M - c
  let V_B := homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)
  have hsumB_fst : ∀ b : Fin d → V_B,
      (∑ s : Fin d, singleB ℓ₀ r (compEmb col s) (b s)).1 = 0 := fun b => by
    rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun _ _ => rfl
  have hsumB_snd : ∀ (b : Fin d → V_B) ℓ r' j,
      (∑ s : Fin d, singleB ℓ₀ r (compEmb col s) (b s)).2 ℓ r' j =
        if h : ℓ = ℓ₀ ∧ r' = r ∧ j ∈ Set.range (compEmb col) then
          h.1 ▸ b h.2.2.choose
        else 0 := fun b ℓ r' j => by
    rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl, hmem⟩ := h
      let s₀ := hmem.choose
      have hs₀ : compEmb col s₀ = j := hmem.choose_spec
      rw [Finset.sum_eq_single s₀]
      · dsimp only [singleB]
        rw [dite_eq_left ⟨rfl, rfl, hs₀.symm⟩]
      · intro s _ hne
        dsimp only [singleB]
        have hnot : ¬ (ℓ = ℓ ∧ r' = r' ∧ j = compEmb col s) := fun h' =>
          hne ((compEmb col).injective (hs₀.trans h'.2.2)).symm
        rw [dite_eq_right hnot]
      · intro hn; exact absurd (Finset.mem_univ s₀) hn
    · refine Finset.sum_eq_zero fun s _ => ?_
      have hnot : ¬ (ℓ = ℓ₀ ∧ r' = r ∧ j = compEmb col s) := fun h' =>
        h ⟨h'.1, h'.2.1, ⟨s, h'.2.2.symm⟩⟩
      dsimp only [singleB]
      rw [dite_eq_right hnot]
  exact
    { toFun := fun x => x.1.1 + singleQ ℓ₀ x.2.2 +
        ∑ s : Fin d, singleB ℓ₀ r (compEmb col s) (x.2.1 s)
      invFun := fun ω =>
        (⟨(fun ℓ => if ℓ = ℓ₀ then 0 else ω.1 ℓ,
           fun ℓ r' j =>
             if ℓ = ℓ₀ ∧ r' = r ∧ j ∈ Set.range (compEmb col) then 0
             else ω.2 ℓ r' j),
          ⟨by simp, fun s => by simp⟩⟩,
         fun s => ω.2 ℓ₀ r (compEmb col s), ω.1 ℓ₀)
      left_inv := fun ⟨⟨ω₀, hω₁, hω₂⟩, b, q⟩ => by
        refine Prod.ext (Subtype.ext (Prod.ext (funext fun ℓ => ?_)
          (funext fun ℓ => funext fun r' => funext fun j => ?_)))
          (Prod.ext (funext fun s => ?_) ?_)
        · simp only [Prod.fst_add, Pi.add_apply, hsumB_fst, Pi.zero_apply, add_zero, singleQ]
          split_ifs with h
          · subst h; exact hω₁.symm
          · simp
        · simp only [Prod.snd_add, Pi.add_apply, singleQ, add_zero, hsumB_snd]
          split_ifs with h
          · obtain ⟨rfl, rfl, hmem⟩ := h
            rw [← hmem.choose_spec]
            exact (hω₂ _).symm
          · simp
        · simp only [Prod.snd_add, Pi.add_apply, singleQ, add_zero, hsumB_snd, hω₂ s, zero_add]
          split_ifs with h
          · exact congrArg b ((compEmb col).injective h.2.2.choose_spec)
          · exact absurd ⟨trivial, trivial, ⟨s, rfl⟩⟩ h
        · simp [singleQ, hω₁, hsumB_fst]
      right_inv := fun ω => Prod.ext (funext fun ℓ => by
        simp only [Prod.fst_add, Pi.add_apply, hsumB_fst, Pi.zero_apply, add_zero, singleQ]
        split_ifs with h
        · subst h; simp
        · simp) (funext fun ℓ => funext fun r' => funext fun j => by
        simp only [Prod.snd_add, Pi.add_apply, singleQ, add_zero, hsumB_snd]
        split_ifs with h
        · obtain ⟨rfl, rfl, hmem⟩ := h
          simp [hmem.choose_spec]
        · simp) }

private noncomputable def highBadJBase {M c L : ℕ} {p D : ℕ}
    (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (ω₀ : HighBadRest k D dG' r col ℓ₀) (s : Fin (M - c))
    (bs : homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)) :
    MvPolynomial (Fin M) k :=
  jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
      (poonenPoly p D F₀ dG' G' ω₀.1))) (extendEmb col s) +
    TauCeti.dehomogenize r (G' ℓ₀) ^ p * jacobianMinor fs col *
      TauCeti.dehomogenize r bs.1 ^ p

private noncomputable def highBadEqns {M c L : ℕ} {p D : ℕ}
    (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (ω₀ : HighBadRest k D dG' r col ℓ₀)
    (b : Fin (M - c) → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀))
    (s : ℕ) (hs : s ≤ M - c) (i : Fin (c + s)) : MvPolynomial (Fin M) k :=
  if hi : i.1 < c then fs ⟨i.1, hi⟩
  else highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ ⟨i.1 - c, by omega⟩
    (b ⟨i.1 - c, by omega⟩)

private noncomputable def highBadIdeal {M c L : ℕ} {p D : ℕ}
    (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (ω₀ : HighBadRest k D dG' r col ℓ₀)
    (b : Fin (M - c) → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀))
    (s : ℕ) (hs : s ≤ M - c) :
    Ideal (Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀))) :=
  Ideal.span (Set.range fun i : Fin (c + s) =>
    algebraMap (MvPolynomial (Fin M) k)
      (Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀)))
      (highBadEqns (p := p) F₀ G' r fs col ℓ₀ ω₀ b s hs i))

private theorem highBad_g_combine {M c L : ℕ} {p D : ℕ} [CharP k p] [Fact p.Prime]
    (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (ω₀ : HighBadRest k D dG' r col ℓ₀)
    (b : Fin (M - c) → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀))
    (q : homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)) :
    TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) =
      TauCeti.dehomogenize r
        (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, 0))) +
        TauCeti.dehomogenize r (G' ℓ₀) ^ p * TauCeti.dehomogenize r q.1 ^ p := by
  have hp : 1 ≤ p := Nat.Prime.one_le Fact.out
  have hadd : highBadCombine r col ℓ₀ (ω₀, b, q) =
      highBadCombine r col ℓ₀ (ω₀, b, 0) + singleQ ℓ₀ q := by
    have hq0 : singleQ (k := k) (M := M) (D := D) (dG' := dG') ℓ₀ 0 = 0 :=
      Prod.ext (funext fun ℓ => by
        by_cases h : ℓ = ℓ₀
        · subst h; simp [singleQ]
        · simp [singleQ, h]) rfl
    change ω₀.1 + singleQ ℓ₀ q + ∑ s, singleB ℓ₀ r (compEmb col s) (b s) =
      ω₀.1 + singleQ ℓ₀ 0 + (∑ s, singleB ℓ₀ r (compEmb col s) (b s)) + singleQ ℓ₀ q
    rw [hq0, add_zero, add_right_comm]
  rw [hadd, poonenPoly_def, poonenPoly_def, poonenPerturb_add, poonenPerturb_singleQ hp,
    ← add_assoc, map_add, map_mul, map_pow, map_pow]

private theorem highBad_J_combine {M c L : ℕ} {p D : ℕ} [CharP k p] [Fact p.Prime]
    (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (ω₀ : HighBadRest k D dG' r col ℓ₀)
    (b : Fin (M - c) → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀))
    (q : homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀))
    (s : Fin (M - c)) :
    jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
      (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q)))))
      (extendEmb col s) =
      highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ s (b s) := by
  let R := MvPolynomial (Fin M) k
  have hdecomp : TauCeti.dehomogenize r
      (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) =
      TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω₀.1) +
      TauCeti.dehomogenize r (poonenPerturb p D dG' G' (singleQ ℓ₀ q)) +
      ∑ s' : Fin (M - c), TauCeti.dehomogenize r
        (poonenPerturb p D dG' G' (singleB ℓ₀ r (compEmb col s') (b s'))) := by
    change TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G'
      (ω₀.1 + singleQ ℓ₀ q + ∑ s', singleB ℓ₀ r (compEmb col s') (b s'))) = _
    rw [poonenPoly_def, poonenPoly_def, poonenPerturb_add, poonenPerturb_add]
    have hsumP :
        poonenPerturb p D dG' G' (∑ s' : Fin (M - c), singleB ℓ₀ r (compEmb col s') (b s')) =
        ∑ s' : Fin (M - c), poonenPerturb p D dG' G' (singleB ℓ₀ r (compEmb col s') (b s')) :=
      map_sum (poonenPerturbHom p D dG' G') _ _
    rw [hsumP, ← add_assoc, ← add_assoc, map_add, map_add, map_sum]
  rw [hdecomp, jacobianMinor_snoc_extendEmb_add, jacobianMinor_snoc_extendEmb_add,
    jacobianMinor_snoc_extendEmb_singleQ, add_zero]
  have hsumJ : jacobianMinor (Fin.snoc fs (∑ s' : Fin (M - c), TauCeti.dehomogenize r
      (poonenPerturb p D dG' G' (singleB ℓ₀ r (compEmb col s') (b s'))))) (extendEmb col s) =
      ∑ s' : Fin (M - c), jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
        (poonenPerturb p D dG' G' (singleB ℓ₀ r (compEmb col s') (b s')))))
        (extendEmb col s) := by
    let φJ : R →+ R :=
      { toFun := fun g => jacobianMinor (Fin.snoc fs g) (extendEmb col s)
        map_zero' := jacobianMinor_snoc_extendEmb_zero fs col s
        map_add' := fun g₁ g₂ => jacobianMinor_snoc_extendEmb_add fs g₁ g₂ col s }
    exact map_sum φJ _ _
  rw [hsumJ, Finset.sum_eq_single s]
  · rw [jacobianMinor_snoc_extendEmb_singleB, ite_eq_left rfl]
    rfl
  · intro s' _ hne
    rw [jacobianMinor_snoc_extendEmb_singleB, ite_eq_right hne.symm]
  · intro hn; exact absurd (Finset.mem_univ s) hn

private theorem highBadIdeal_succ {M c L : ℕ} {p D : ℕ}
    (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (ω₀ : HighBadRest k D dG' r col ℓ₀)
    (b : Fin (M - c) → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀))
    (s : Fin (M - c)) :
    highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b (s.1 + 1) s.2 =
      highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b s.1 s.2.le ⊔
        Ideal.span {(algebraMap (MvPolynomial (Fin M) k)
          (Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀)))
          (highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ s (b s)))} := by
  let R := MvPolynomial (Fin M) k
  let L_u := Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀))
  apply le_antisymm
  · rw [highBadIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i.1 < c + s.1
    · refine Ideal.mem_sup_left (Ideal.subset_span ⟨⟨i.1, hi⟩, ?_⟩)
      congr 1
    · have heq : i.1 = c + s.1 := by omega
      refine Ideal.mem_sup_right (Ideal.subset_span ?_)
      change algebraMap R L_u
        (highBadEqns (p := p) F₀ G' r fs col ℓ₀ ω₀ b (s.1 + 1) s.2 i) = _
      congr 1
      dsimp only [highBadEqns]
      rw [dite_eq_right (by omega)]
      have hfin : (⟨i.1 - c, by omega⟩ : Fin (M - c)) = s := Fin.ext (by dsimp; omega)
      rw [hfin]
  · refine sup_le ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · rw [highBadIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Ideal.subset_span ⟨⟨i.1, by omega⟩, ?_⟩
      congr 1
    · refine Ideal.subset_span ⟨⟨c + s.1, by omega⟩, ?_⟩
      dsimp only [highBadEqns]
      rw [dite_eq_right (by omega)]
      have hfin : (⟨c + s.1 - c, by omega⟩ : Fin (M - c)) = s := Fin.ext (by dsimp; omega)
      rw [hfin]

private theorem highBad_card_minimalPrimes_le {M c L : ℕ} {p D : ℕ} [CharP k p] [Fact p.Prime]
    (hc : c ≤ M) (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (hdeg_poly : ∀ ω : PoonenSpace k M D dG',
      (TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω)).totalDegree ≤ p * D)
    (hdim_fs : ∀ j : Fin (c + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸ Ideal.span (Set.range fun i : Fin j.1 =>
        fs ⟨i.1, by omega⟩)) ≤ ((M - j.1 : ℕ) : WithBot ℕ∞))
    (ω₀ : HighBadRest k D dG' r col ℓ₀)
    (b : Fin (M - c) → homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀))
    (s : ℕ) (hs : s ≤ M - c)
    (hdim_s : ∀ j : Fin (s + 1),
      ringKrullDim (Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀)) ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j.1 (by omega)) ≤
          ((M - c - j.1 : ℕ) : WithBot ℕ∞)) :
    Nat.card (minimalPrimes
      (Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀)) ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b s hs)) ≤
      (∏ i : Fin c, max 1 (fs i).totalDegree) *
        (max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)) ^ (M - c) := by
  let R := MvPolynomial (Fin M) k
  let u := jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀)
  let L_u := Localization.Away u
  let C_f := ∏ i : Fin c, max 1 (fs i).totalDegree
  let B_J := max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)
  let δ : Fin (c + s) → ℕ := fun i =>
    if hi : i.1 < c then max 1 (fs ⟨i.1, hi⟩).totalDegree else B_J
  have hbez := card_minimalPrimes_le_bezout (show c + s ≤ M by omega) u
    (highBadEqns (p := p) F₀ G' r fs col ℓ₀ ω₀ b s hs) δ
    (fun i => by
      dsimp only [highBadEqns, δ]
      split_ifs with hi
      · exact le_max_right _ _
      · let j : Fin (M - c) := ⟨i.1 - c, by omega⟩
        rw [← highBad_J_combine (p := p) F₀ G' r fs col ℓ₀ ω₀ b 0 j]
        exact ((totalDegree_jacobianMinor_snoc_le fs _ _).trans
          (Nat.add_le_add_left (hdeg_poly _) _)).trans (le_max_right _ _))
    (fun j => by
      by_cases hjc : j.1 ≤ c
      · have heq : (fun i : Fin j.1 => algebraMap R L_u
            (highBadEqns (p := p) F₀ G' r fs col ℓ₀ ω₀ b s hs
              ⟨i.1, by omega⟩)) =
            (fun i : Fin j.1 => algebraMap R L_u (fs ⟨i.1, by omega⟩)) := by
          funext i
          congr 1
          dsimp only [highBadEqns]
          rw [dite_eq_left (by omega)]
        rw [heq]
        exact (ringKrullDim_localization_quot_le u _).trans (hdim_fs ⟨j.1, by omega⟩)
      · let j' : Fin (s + 1) := ⟨j.1 - c, by omega⟩
        have hI_eq : Ideal.span (Set.range fun i : Fin j.1 =>
            algebraMap R L_u (highBadEqns (p := p) F₀ G' r fs col ℓ₀ ω₀ b s hs
              ⟨i.1, by omega⟩)) =
            highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j'.1 (by omega) := by
          dsimp only [highBadIdeal]
          apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, rfl⟩
          · refine Ideal.subset_span ⟨⟨i.1, by dsimp [j']; omega⟩, ?_⟩
            congr 1
          · refine Ideal.subset_span ⟨⟨i.1, by dsimp [j']; omega⟩, ?_⟩
            congr 1
        rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hI_eq)]
        have hsub : M - c - j'.1 = M - j.1 := by dsimp [j']; omega
        simpa [hsub] using hdim_s j')
  have hprod : (∏ i : Fin (c + s), δ i) = C_f * B_J ^ s := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => by dsimp only [δ]; simp [i.2]
    · calc ∏ i : Fin s, δ (Fin.natAdd c i)
          = ∏ _i : Fin s, B_J := Finset.prod_congr rfl fun i _ => by
              dsimp only [δ]; rw [dite_eq_right (by simp)]
        _ = B_J ^ s := by simp
  rw [hprod] at hbez
  exact hbez.trans (Nat.mul_le_mul_left C_f (Nat.pow_le_pow_right (le_max_left 1 _) hs))

private theorem card_highBad_step_mul_le [Finite k] {M c L : ℕ} {p D : ℕ} [CharP k p]
    [Fact p.Prime] (hc : c ≤ M) (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (K : ℕ) (hK : K ≤ D - 1 - dG' ℓ₀)
    (hdeg_poly : ∀ ω : PoonenSpace k M D dG',
      (TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω)).totalDegree ≤ p * D)
    (hdim_fs : ∀ j : Fin (c + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸ Ideal.span (Set.range fun i : Fin j.1 =>
        fs ⟨i.1, by omega⟩)) ≤ ((M - j.1 : ℕ) : WithBot ℕ∞))
    (s : Fin (M - c)) :
    let d := M - c
    let V_B := homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)
    let V_Q := homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)
    let L_u := Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀))
    Nat.card {x : HighBadRest k D dG' r col ℓ₀ × (Fin d → V_B) × V_Q //
      (∀ j : Fin (s.1 + 1),
        ringKrullDim (L_u ⧸
          highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 j.1 (by omega)) ≤
          ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
      ¬ ringKrullDim (L_u ⧸
          highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 (s.1 + 1) s.2) ≤
          ((d - (s.1 + 1) : ℕ) : WithBot ℕ∞)} *
      Nat.card k ^ (K + 1) ≤
      (∏ i : Fin c, max 1 (fs i).totalDegree) *
        (max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)) ^ d *
        Nat.card (HighBadRest k D dG' r col ℓ₀ × (Fin d → V_B) × V_Q) := by
  classical
  let R := MvPolynomial (Fin M) k
  let d := M - c
  let g'₀ : R := TauCeti.dehomogenize r (G' ℓ₀)
  let u : R := jacobianMinor fs col * g'₀
  let L_u := Localization.Away u
  let C_f := ∏ i : Fin c, max 1 (fs i).totalDegree
  let B_J := max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)
  let V_Q := homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)
  let V_B := homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)
  let Ω_rest := HighBadRest k D dG' r col ℓ₀
  have _ : Finite (PoonenSpace k M D dG') := finite_poonenSpace
  have _ : Finite V_Q := finite_homogComp (M + 1) _
  have _ : Finite V_B := finite_homogComp (M + 1) _
  let eSplit : (Ω_rest × ({i : Fin d // i ≠ s} → V_B) × V_Q) × V_B ≃
      Ω_rest × (Fin d → V_B) × V_Q :=
    { toFun := fun ⟨⟨ω₀, b', q⟩, bs⟩ =>
        (ω₀, (Equiv.piSplitAt s (fun _ => V_B)).symm (bs, b'), q)
      invFun := fun ⟨ω₀, b, q⟩ =>
        ((ω₀, (Equiv.piSplitAt s (fun _ => V_B) b).2, q),
         (Equiv.piSplitAt s (fun _ => V_B) b).1)
      left_inv := fun ⟨⟨ω₀, b', q⟩, bs⟩ => by
        dsimp only
        rw [Equiv.apply_symm_apply]
      right_inv := fun ⟨ω₀, b, q⟩ => by
        dsimp only
        rw [Prod.mk.eta, Equiv.symm_apply_apply] }
  dsimp only
  rw [Nat.card_congr (Equiv.subtypeEquiv eSplit (fun _ => Iff.rfl)).symm,
    ← Nat.card_congr eSplit]
  refine card_prod_mul_le _ (C_f * B_J ^ d) (Nat.card k ^ (K + 1)) fun ⟨ω₀, b', q⟩ => ?_
  let b0 : Fin d → V_B := (Equiv.piSplitAt s (fun _ => V_B)).symm (0, b')
  have hI_eq_s : ∀ (bs : V_B) (t : ℕ) (ht : t ≤ s.1),
      highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀
        ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs, b')) t (by omega) =
      highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b0 t (by omega) :=
    fun bs t ht => by
      dsimp only [highBadIdeal]
      congr 1; ext x; simp only [Set.mem_range]
      refine exists_congr fun i => ?_
      dsimp only [highBadEqns]
      split_ifs with hi
      · rfl
      · have hne : (⟨i.1 - c, by omega⟩ : Fin d) ≠ s := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp [b0, Equiv.piSplitAt_symm_apply, hne]
  by_cases hpre : ∀ j : Fin (s.1 + 1),
      ringKrullDim (L_u ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b0 j.1 (by omega)) ≤
        ((d - j.1 : ℕ) : WithBot ℕ∞)
  · let I_s := highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b0 s.1 s.2.le
    let A_s := L_u ⧸ I_s
    let Smin : Finset (Ideal A_s) := (minimalPrimes.finite_of_isNoetherianRing A_s).toFinset
    have hSmin_card : Smin.card ≤ C_f * B_J ^ d := by
      have h := highBad_card_minimalPrimes_le hc F₀ G' r fs col ℓ₀ hdeg_poly hdim_fs
        ω₀ b0 s.1 s.2.le hpre
      rwa [← Set.ncard_eq_toFinset_card _ (minimalPrimes.finite_of_isNoetherianRing A_s),
        ← Nat.card_coe_set_eq]
    let f_s : R →+* A_s := (Ideal.Quotient.mk I_s).comp (algebraMap R L_u)
    let T_bad := {bs : V_B //
      (∀ j : Fin (s.1 + 1),
        ringKrullDim (L_u ⧸ highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀
          ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs, b')) j.1 (by omega)) ≤
          ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
      ¬ ringKrullDim (L_u ⧸ highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀
          ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs, b')) (s.1 + 1) s.2) ≤
          ((d - (s.1 + 1) : ℕ) : WithBot ℕ∞)}
    let T_union := {bs : V_B // ∃ Q ∈ Smin, ¬ Q.IsMaximal ∧
      highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ s bs ∈ Q.comap f_s}
    let emb : T_bad → T_union := fun bs =>
      ⟨bs.1, by
        by_contra hnot
        push Not at hnot
        apply bs.2.2
        have heq1 := highBadIdeal_succ (p := p) F₀ G' r fs col ℓ₀ ω₀
          ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs.1, b')) s
        rw [hI_eq_s bs.1 s.1 le_rfl] at heq1
        have hbs_at : ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs.1, b')) s = bs.1 := by
          simp [Equiv.piSplitAt_symm_apply]
        rw [hbs_at] at heq1
        let eQ : (A_s ⧸ Ideal.span {f_s (highBadJBase (p := p) F₀ G' r fs col ℓ₀
            ω₀ s bs.1)}) ≃+*
            (L_u ⧸ highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀
              ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs.1, b')) (s.1 + 1) s.2) :=
          (Ideal.quotEquivOfEq (by
            rw [Ideal.map_span, Set.image_singleton]; rfl)).trans
            ((DoubleQuot.quotQuotEquivQuotSup _ _).trans (Ideal.quotEquivOfEq heq1.symm))
        rw [← ringKrullDim_eq_of_ringEquiv eQ]
        have hdim_s : ringKrullDim A_s ≤ (((d - (s.1 + 1)) + 1 : ℕ) : WithBot ℕ∞) := by
          have h := hpre ⟨s.1, Nat.lt_succ_self s.1⟩
          rwa [show d - s.1 = (d - (s.1 + 1)) + 1 by omega] at h
        exact ringKrullDim_quotient_span_le_of_notMem_posDim hdim_s
          (f_s (highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ s bs.1))
          fun Q hQ hnotMax => hnot Q ((Set.Finite.mem_toFinset _).mpr hQ) hnotMax⟩
    have hsub_inj : Function.Injective emb := fun _ _ h =>
      Subtype.ext (congrArg (fun y : T_union => y.1) h)
    have hQ_bound : ∀ Q ∈ Smin,
        Nat.card {bs : V_B // ¬ Q.IsMaximal ∧
          highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ s bs ∈ Q.comap f_s} *
          Nat.card k ^ (K + 1) ≤ Nat.card V_B := fun Q hQ => by
      by_cases hmax : Q.IsMaximal
      · have hempty : IsEmpty {bs : V_B // ¬ Q.IsMaximal ∧
            highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ s bs ∈ Q.comap f_s} :=
          ⟨fun x => x.2.1 hmax⟩
        rw [Nat.card_eq_zero.mpr (Or.inl hempty), zero_mul]
        exact Nat.zero_le _
      · have hQmin : Q ∈ minimalPrimes A_s := (Set.Finite.mem_toFinset _).mp hQ
        have _ : Q.IsPrime := hQmin.1.1
        have _ : (Q.comap f_s).IsPrime := Ideal.IsPrime.comap f_s
        have hinf := not_finite_quotient_of_not_isMaximal_localization u I_s Q hmax
        have hfin_ge := finrank_filtration_ge_of_not_finite (Q := Q.comap f_s)
          (Ideal.IsPrime.comap f_s).ne_top hinf K
        have hu_notP : u ∉ Q.comap f_s := fun huP =>
          hQmin.1.1.ne_top (Q.eq_top_of_isUnit_mem huP
            ((IsLocalization.Away.algebraMap_isUnit (S := L_u) u).map (Ideal.Quotient.mk I_s)))
        have hcu_notP : g'₀ ^ p * jacobianMinor fs col ∉ Q.comap f_s :=
          (Ideal.IsPrime.comap f_s).mul_notMem
            (fun hpow => hu_notP (Ideal.mul_mem_left _ _
              ((Ideal.IsPrime.comap f_s).mem_of_pow_mem p hpow)))
            (fun hjac => hu_notP (Ideal.mul_mem_right _ _ hjac))
        let T_Q1 := {bs : V_B // ¬ Q.IsMaximal ∧
          highBadJBase (p := p) F₀ G' r fs col ℓ₀ ω₀ s bs ∈ Q.comap f_s}
        let T_Q2 := {bs : V_B //
          jacobianMinor (Fin.snoc fs (TauCeti.dehomogenize r
            (poonenPoly p D F₀ dG' G' ω₀.1))) (extendEmb col s) +
            (g'₀ ^ p * jacobianMinor fs col) * TauCeti.dehomogenize r bs.1 ^ p ∈ Q.comap f_s}
        have hle1 : Nat.card T_Q1 ≤ Nat.card T_Q2 :=
          Nat.card_le_card_of_injective (fun (x : T_Q1) => (⟨x.1, x.2.2⟩ : T_Q2))
            (fun _ _ h => Subtype.ext (congrArg (fun y : T_Q2 => y.1) h))
        exact (Nat.mul_le_mul_right _ hle1).trans
          (card_homog_p_pow_mem_prime_mul_le r hK (Q.comap f_s) hfin_ge _ _ hcu_notP)
    calc Nat.card T_bad * Nat.card k ^ (K + 1)
        ≤ Nat.card T_union * Nat.card k ^ (K + 1) :=
          Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective emb hsub_inj)
      _ ≤ Smin.card * Nat.card V_B := card_biUnion_mul_le Smin _ (Nat.card V_B) _ hQ_bound
      _ ≤ C_f * B_J ^ d * Nat.card V_B := Nat.mul_le_mul_right _ hSmin_card
  · have hempty : IsEmpty {bs : V_B //
        (∀ j : Fin (s.1 + 1),
          ringKrullDim (L_u ⧸ highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀
            ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs, b')) j.1 (by omega)) ≤
            ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
        ¬ ringKrullDim (L_u ⧸ highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀
            ((Equiv.piSplitAt s (fun _ => V_B)).symm (bs, b')) (s.1 + 1) s.2) ≤
            ((d - (s.1 + 1) : ℕ) : WithBot ℕ∞)} :=
      ⟨fun ⟨bs, hbs⟩ => hpre fun j => by
        have h := hbs.1 j
        have heq := hI_eq_s bs j.1 (Nat.lt_succ_iff.mp j.2)
        rwa [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq heq)] at h⟩
    exact (Nat.mul_le_mul_right _ (Nat.card_eq_zero.mpr (Or.inl hempty)).le).trans
      (by rw [zero_mul]; exact Nat.zero_le _)

private theorem card_highBad_final_mul_le [Finite k] {M c L : ℕ} {p D : ℕ} [CharP k p]
    [Fact p.Prime] (hc : c ≤ M) (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (K : ℕ) (hK : K ≤ D - 1 - dG' ℓ₀) (hD : dG' ℓ₀ + 1 ≤ D)
    (hdeg_poly : ∀ ω : PoonenSpace k M D dG',
      (TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω)).totalDegree ≤ p * D)
    (hdim_fs : ∀ j : Fin (c + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸ Ideal.span (Set.range fun i : Fin j.1 =>
        fs ⟨i.1, by omega⟩)) ≤ ((M - j.1 : ℕ) : WithBot ℕ∞)) :
    let d := M - c
    let V_B := homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)
    let V_Q := homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)
    let L_u := Localization.Away (jacobianMinor fs col * TauCeti.dehomogenize r (G' ℓ₀))
    Nat.card {x : HighBadRest k D dG' r col ℓ₀ × (Fin d → V_B) × V_Q //
      (∀ j : Fin (d + 1),
        ringKrullDim (L_u ⧸
          highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 j.1 (by omega)) ≤
          ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
      ∃ Q ∈ minimalPrimes (L_u ⧸
          highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 d le_rfl),
        let f_d := (Ideal.Quotient.mk
          (highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 d le_rfl)).comp
            (algebraMap (MvPolynomial (Fin M) k) L_u)
        K < Module.finrank k (MvPolynomial (Fin M) k ⧸ Q.comap f_d) ∧
        TauCeti.dehomogenize r
          (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ x)) ∈ Q.comap f_d} *
      Nat.card k ^ (K + 1) ≤
      (∏ i : Fin c, max 1 (fs i).totalDegree) *
        (max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)) ^ d *
        Nat.card (HighBadRest k D dG' r col ℓ₀ × (Fin d → V_B) × V_Q) := by
  classical
  let d := M - c
  let V_Q := homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)
  let V_B := homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)
  let Ω_rest := HighBadRest k D dG' r col ℓ₀
  have _ : Finite (PoonenSpace k M D dG') := finite_poonenSpace
  have _ : Finite V_Q := finite_homogComp (M + 1) _
  have _ : Finite V_B := finite_homogComp (M + 1) _
  let R := MvPolynomial (Fin M) k
  let g'₀ : R := TauCeti.dehomogenize r (G' ℓ₀)
  let u : R := jacobianMinor fs col * g'₀
  let L_u := Localization.Away u
  let C_f := ∏ i : Fin c, max 1 (fs i).totalDegree
  let B_J := max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)
  let eQ : (Ω_rest × (Fin d → V_B)) × V_Q ≃ Ω_rest × (Fin d → V_B) × V_Q :=
    Equiv.prodAssoc _ _ _
  dsimp only
  rw [Nat.card_congr (Equiv.subtypeEquiv eQ (fun _ => Iff.rfl)).symm, ← Nat.card_congr eQ]
  refine card_prod_mul_le _ (C_f * B_J ^ d) (Nat.card k ^ (K + 1)) fun ⟨ω₀, b⟩ => ?_
  by_cases hall : ∀ j : Fin (d + 1),
      ringKrullDim (L_u ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j.1 (by omega)) ≤
        ((d - j.1 : ℕ) : WithBot ℕ∞)
  · let I_d := highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b d le_rfl
    let A_d := L_u ⧸ I_d
    let Smin : Finset (Ideal A_d) := (minimalPrimes.finite_of_isNoetherianRing A_d).toFinset
    have hSmin_card : Smin.card ≤ C_f * B_J ^ d := by
      have h := highBad_card_minimalPrimes_le hc F₀ G' r fs col ℓ₀ hdeg_poly hdim_fs
        ω₀ b d le_rfl hall
      rwa [← Set.ncard_eq_toFinset_card _ (minimalPrimes.finite_of_isNoetherianRing A_d),
        ← Nat.card_coe_set_eq]
    let f_d : R →+* A_d := (Ideal.Quotient.mk I_d).comp (algebraMap R L_u)
    let T_fin := {q : V_Q //
      (∀ j : Fin (d + 1),
        ringKrullDim (L_u ⧸
          highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j.1 (by omega)) ≤
          ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
      ∃ Q ∈ minimalPrimes A_d, K < Module.finrank k (R ⧸ Q.comap f_d) ∧
        TauCeti.dehomogenize r
          (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) ∈ Q.comap f_d}
    let T_union := {q : V_Q // ∃ Q ∈ Smin, K < Module.finrank k (R ⧸ Q.comap f_d) ∧
      TauCeti.dehomogenize r
        (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) ∈ Q.comap f_d}
    let emb : T_fin → T_union := fun q =>
      ⟨q.1, by
        obtain ⟨Q, hQmin, hKQ, hgq⟩ := q.2.2
        exact ⟨Q, (Set.Finite.mem_toFinset _).mpr hQmin, hKQ, hgq⟩⟩
    have hsub_inj : Function.Injective emb := fun _ _ h =>
      Subtype.ext (congrArg (fun y : T_union => y.1) h)
    have hQ_bound : ∀ Q ∈ Smin,
        Nat.card {q : V_Q // K < Module.finrank k (R ⧸ Q.comap f_d) ∧
          TauCeti.dehomogenize r
            (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) ∈ Q.comap f_d} *
          Nat.card k ^ (K + 1) ≤ Nat.card V_Q := fun Q hQ => by
      by_cases hKlt : K < Module.finrank k (R ⧸ Q.comap f_d)
      · have hQmin : Q ∈ minimalPrimes A_d := (Set.Finite.mem_toFinset _).mp hQ
        have _ : Q.IsPrime := hQmin.1.1
        have _ : (Q.comap f_d).IsPrime := Ideal.IsPrime.comap f_d
        have hfin_ge : K + 1 ≤ Module.finrank k
            ((degreeLE M k K).map (Ideal.Quotient.mkₐ k (Q.comap f_d)).toLinearMap) := by
          by_cases hfin : Module.Finite k (R ⧸ Q.comap f_d)
          · have h := finrank_filtration_ge_of_finite (Q := Q.comap f_d)
              (Ideal.IsPrime.comap f_d).ne_top K
            exact (le_min le_rfl hKlt).trans h
          · exact finrank_filtration_ge_of_not_finite (Q := Q.comap f_d)
              (Ideal.IsPrime.comap f_d).ne_top hfin K
        have hu_notP : u ∉ Q.comap f_d := fun huP =>
          hQmin.1.1.ne_top (Q.eq_top_of_isUnit_mem huP
            ((IsLocalization.Away.algebraMap_isUnit (S := L_u) u).map (Ideal.Quotient.mk I_d)))
        have hg'_notP : g'₀ ^ p ∉ Q.comap f_d := fun hpow =>
          hu_notP (Ideal.mul_mem_left _ _ ((Ideal.IsPrime.comap f_d).mem_of_pow_mem p hpow))
        let T_Q1 := {q : V_Q // K < Module.finrank k (R ⧸ Q.comap f_d) ∧
          TauCeti.dehomogenize r
            (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) ∈ Q.comap f_d}
        let T_Q2 := {q : V_Q //
          TauCeti.dehomogenize r
            (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, 0))) +
            g'₀ ^ p * TauCeti.dehomogenize r q.1 ^ p ∈ Q.comap f_d}
        have hle1 : Nat.card T_Q1 ≤ Nat.card T_Q2 :=
          Nat.card_le_card_of_injective
            (fun (x : T_Q1) => (⟨x.1, by
              have h := x.2.2
              rwa [highBad_g_combine] at h⟩ : T_Q2))
            (fun _ _ h => Subtype.ext (congrArg (fun y : T_Q2 => y.1) h))
        exact (Nat.mul_le_mul_right _ hle1).trans
          (card_homog_p_pow_mem_prime_mul_le r (by omega) (Q.comap f_d) hfin_ge _ _ hg'_notP)
      · have hempty : IsEmpty {q : V_Q // K < Module.finrank k (R ⧸ Q.comap f_d) ∧
            TauCeti.dehomogenize r
              (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) ∈
              Q.comap f_d} :=
          ⟨fun x => hKlt x.2.1⟩
        rw [Nat.card_eq_zero.mpr (Or.inl hempty), zero_mul]
        exact Nat.zero_le _
    calc Nat.card T_fin * Nat.card k ^ (K + 1)
        ≤ Nat.card T_union * Nat.card k ^ (K + 1) :=
          Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective emb hsub_inj)
      _ ≤ Smin.card * Nat.card V_Q := card_biUnion_mul_le Smin _ (Nat.card V_Q) _ hQ_bound
      _ ≤ C_f * B_J ^ d * Nat.card V_Q := Nat.mul_le_mul_right _ hSmin_card
  · have hempty : IsEmpty {q : V_Q //
        (∀ j : Fin (d + 1),
          ringKrullDim (L_u ⧸
            highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j.1 (by omega)) ≤
            ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
        ∃ Q ∈ minimalPrimes (L_u ⧸
            highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b d le_rfl),
          let f_d := (Ideal.Quotient.mk
            (highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b d le_rfl)).comp
              (algebraMap R L_u)
          K < Module.finrank k (R ⧸ Q.comap f_d) ∧
          TauCeti.dehomogenize r
            (poonenPoly p D F₀ dG' G' (highBadCombine r col ℓ₀ (ω₀, b, q))) ∈ Q.comap f_d} :=
      ⟨fun x => hall x.2.1⟩
    exact (Nat.mul_le_mul_right _ (Nat.card_eq_zero.mpr (Or.inl hempty)).le).trans
      (by rw [zero_mul]; exact Nat.zero_le _)

/-- **High-degree sequential-reveal bound**: for any chart `r`, column choice `col`, generator
`ℓ₀`, and threshold `K ≤ D - 1 - dG' ℓ₀`, the proportion of `ω ∈ PoonenSpace` with a closed
point of degree `> K` on `W ∩ V(poonenPoly p D F₀ dG' G' ω)` where `jacobianMinor fs col` and
`TauCeti.dehomogenize r (G' ℓ₀)` are nonzero and smoothness fails is `O((pD)^d q^{-(K+1)})`. -/
public theorem card_high_bad_mul_le [Finite k] {M c L : ℕ} {p D : ℕ} [CharP k p] [Fact p.Prime]
    (hc : c ≤ M) (F₀ : MvPolynomial (Fin (M + 1)) k)
    {dG' : Fin L → ℕ} (G' : Fin L → MvPolynomial (Fin (M + 1)) k)
    (r : Fin (M + 1)) (fs : Fin c → MvPolynomial (Fin M) k)
    (col : Fin c ↪ Fin M) (ℓ₀ : Fin L)
    (K : ℕ) (hK : K ≤ D - 1 - dG' ℓ₀) (hD : dG' ℓ₀ + 1 ≤ D)
    (hdeg_poly : ∀ ω : PoonenSpace k M D dG',
      (TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω)).totalDegree ≤ p * D)
    (hdim_fs : ∀ j : Fin (c + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸ Ideal.span (Set.range fun i : Fin j.1 =>
        fs ⟨i.1, by omega⟩)) ≤ ((M - j.1 : ℕ) : WithBot ℕ∞)) :
    Nat.card {ω : PoonenSpace k M D dG' //
      ∃ m : Ideal (MvPolynomial (Fin M) k),
        m.IsMaximal ∧
        (∀ i : Fin c, fs i ∈ m) ∧
        jacobianMinor fs col ∉ m ∧
        TauCeti.dehomogenize r (G' ℓ₀) ∉ m ∧
        K < Module.finrank k (MvPolynomial (Fin M) k ⧸ m) ∧
        TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω) ∈ m ∧
        ¬ IsSmoothAtPoint (Fin.snoc fs (TauCeti.dehomogenize r
            (poonenPoly p D F₀ dG' G' ω))) m} *
      Nat.card k ^ (K + 1) ≤
      (M - c + 1) * (∏ i : Fin c, max 1 (fs i).totalDegree) *
        (max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)) ^ (M - c) *
        Nat.card (PoonenSpace k M D dG') := by
  classical
  have _ : Finite (PoonenSpace k M D dG') := finite_poonenSpace
  let R := MvPolynomial (Fin M) k
  let d := M - c
  let V_Q := homogeneousSubmodule (Fin (M + 1)) k (D - dG' ℓ₀)
  let V_B := homogeneousSubmodule (Fin (M + 1)) k (D - 1 - dG' ℓ₀)
  let Ω_rest := HighBadRest k D dG' r col ℓ₀
  have _ : Finite V_Q := finite_homogComp (M + 1) _
  have _ : Finite V_B := finite_homogComp (M + 1) _
  let C_f := ∏ i : Fin c, max 1 (fs i).totalDegree
  let B_J := max 1 ((∑ i : Fin c, (fs i).totalDegree) + p * D)
  let g'₀ : R := TauCeti.dehomogenize r (G' ℓ₀)
  let u : R := jacobianMinor fs col * g'₀
  let L_u := Localization.Away u
  let combine := highBadCombine (k := k) (D := D) (dG' := dG') r col ℓ₀
  let gPoly : PoonenSpace k M D dG' → R := fun ω =>
    TauCeti.dehomogenize r (poonenPoly p D F₀ dG' G' ω)
  let StepBad : Fin d → Ω_rest × (Fin d → V_B) × V_Q → Prop := fun s x =>
    (∀ j : Fin (s.1 + 1),
      ringKrullDim (L_u ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 j.1 (by omega)) ≤
        ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
    ¬ ringKrullDim (L_u ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 (s.1 + 1) s.2) ≤
        ((d - (s.1 + 1) : ℕ) : WithBot ℕ∞)
  let FinalBad : Ω_rest × (Fin d → V_B) × V_Q → Prop := fun x =>
    (∀ j : Fin (d + 1),
      ringKrullDim (L_u ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 j.1 (by omega)) ≤
        ((d - j.1 : ℕ) : WithBot ℕ∞)) ∧
    ∃ Q ∈ minimalPrimes (L_u ⧸
        highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 d le_rfl),
      let P_Q := Q.comap ((Ideal.Quotient.mk
        (highBadIdeal (p := p) F₀ G' r fs col ℓ₀ x.1 x.2.1 d le_rfl)).comp
          (algebraMap R L_u))
      K < Module.finrank k (R ⧸ P_Q) ∧ gPoly (combine x) ∈ P_Q
  let AllBad : Option (Fin d) → Ω_rest × (Fin d → V_B) × V_Q → Prop :=
    Option.elim' FinalBad StepBad
  have himp : ∀ x : Ω_rest × (Fin d → V_B) × V_Q,
      (∃ m : Ideal R, m.IsMaximal ∧ (∀ i : Fin c, fs i ∈ m) ∧
        jacobianMinor fs col ∉ m ∧ g'₀ ∉ m ∧ K < Module.finrank k (R ⧸ m) ∧
        gPoly (combine x) ∈ m ∧ ¬ IsSmoothAtPoint (Fin.snoc fs (gPoly (combine x))) m) →
      ∃ idx ∈ (Finset.univ : Finset (Option (Fin d))), AllBad idx x := by
    rintro ⟨ω₀, b, q⟩ ⟨m, hm, hfsm, hjacm, hg'm, hKm, hgm, hnotsm⟩
    by_cases hall : ∀ j : Fin (d + 1),
        ringKrullDim (L_u ⧸
          highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j.1 (by omega)) ≤
          ((d - j.1 : ℕ) : WithBot ℕ∞)
    · refine ⟨none, Finset.mem_univ _, hall, ?_⟩
      let I_d := highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b d le_rfl
      have hu_notm : u ∉ m := hm.isPrime.mul_notMem hjacm hg'm
      have hdisj : Disjoint (Submonoid.powers u : Set R) (m : Set R) :=
        Set.disjoint_left.mpr fun _ ⟨n, hn⟩ hmem => by
          change u ^ n = _ at hn
          rw [← hn] at hmem
          exact hu_notm (hm.isPrime.mem_of_pow_mem n hmem)
      let P_L := Ideal.map (algebraMap R L_u) m
      have hPL_prime : P_L.IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint (.powers u) L_u m hm.isPrime hdisj
      have hPL_comap : P_L.comap (algebraMap R L_u) = m :=
        IsLocalization.under_map_of_isPrime_disjoint (.powers u) L_u hm.isPrime hdisj
      have hId_le : I_d ≤ P_L := by
        dsimp only [I_d, highBadIdeal]
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        refine Ideal.mem_map_of_mem _ ?_
        dsimp only [highBadEqns]
        split_ifs with hi
        · exact hfsm ⟨i.1, hi⟩
        · rw [← highBad_J_combine (p := p) F₀ G' r fs col ℓ₀ ω₀ b q
            ⟨i.1 - c, by omega⟩]
          by_contra hnm
          exact hnotsm ((isSmoothAtPoint_iff _ _).mpr ⟨extendEmb col ⟨i.1 - c, by omega⟩, hnm⟩)
      let Q_m : Ideal (L_u ⧸ I_d) := P_L.map (Ideal.Quotient.mk I_d)
      have hQm_prime : Q_m.IsPrime :=
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      have hQm_min : Q_m ∈ minimalPrimes (L_u ⧸ I_d) := by
        obtain ⟨Q₀, hQ₀min, hQ₀le⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Q_m) bot_le
        have hdim0 : ringKrullDim (L_u ⧸ I_d) ≤ (0 : WithBot ℕ∞) := by
          simpa using hall ⟨d, Nat.lt_succ_self d⟩
        have heq : Q₀ = Q_m := by
          by_contra hne
          have hlt : (⟨Q₀, hQ₀min.1.1⟩ : PrimeSpectrum (L_u ⧸ I_d)) < ⟨Q_m, hQm_prime⟩ :=
            lt_of_le_of_ne hQ₀le fun h => hne (congrArg PrimeSpectrum.asIdeal h)
          let l : LTSeries (PrimeSpectrum (L_u ⧸ I_d)) :=
            { length := 1
              toFun := ![⟨Q₀, hQ₀min.1.1⟩, ⟨Q_m, hQm_prime⟩]
              step := fun i => by fin_cases i; exact hlt }
          have hl_le : (l.length : WithBot ℕ∞) ≤ ringKrullDim (L_u ⧸ I_d) :=
            le_iSup (fun s : LTSeries (PrimeSpectrum (L_u ⧸ I_d)) => (s.length : WithBot ℕ∞)) l
          have h1 : ((1 : ℕ) : WithBot ℕ∞) ≤ ((0 : ℕ) : WithBot ℕ∞) := hl_le.trans hdim0
          exact absurd (show 1 ≤ 0 by exact_mod_cast h1) (by decide)
        rwa [← heq]
      have hQm_comap : Q_m.comap ((Ideal.Quotient.mk I_d).comp (algebraMap R L_u)) = m := by
        rw [← Ideal.comap_comap]
        have h1 : Q_m.comap (Ideal.Quotient.mk I_d) = P_L := by
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hId_le]
        rw [h1, hPL_comap]
      exact ⟨Q_m, hQm_min, by rwa [hQm_comap], by rwa [hQm_comap]⟩
    · push Not at hall
      let badSet : Set ℕ := {j | ∃ hj : j ≤ d,
        ¬ ringKrullDim (L_u ⧸
            highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j hj) ≤
          ((d - j : ℕ) : WithBot ℕ∞)}
      have hne : badSet.Nonempty := by
        obtain ⟨j, hj⟩ := hall
        exact ⟨j.1, Nat.lt_succ_iff.mp j.2, not_le.mpr hj⟩
      let j₀ := Nat.find hne
      obtain ⟨hj₀_le, hj₀_bad⟩ := Nat.find_spec hne
      have hj₀_pos : 0 < j₀ := by
        by_contra h0
        have hj0 : j₀ = 0 := by omega
        apply hj₀_bad
        have hI0 : highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j₀ hj₀_le =
            Ideal.span (Set.range fun i : Fin c => algebraMap R L_u (fs i)) := by
          dsimp only [highBadIdeal]
          apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, rfl⟩
          · refine Ideal.subset_span ⟨⟨i.1, by omega⟩, ?_⟩
            dsimp only [highBadEqns]; rw [dite_eq_left (by omega)]
          · refine Ideal.subset_span ⟨⟨i.1, by omega⟩, ?_⟩
            dsimp only [highBadEqns]; rw [dite_eq_left i.2]
        have h0le := (ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hI0)).le.trans
          ((ringKrullDim_localization_quot_le u fs).trans (hdim_fs ⟨c, Nat.lt_succ_self c⟩))
        have hd_eq : d - j₀ = M - c := by dsimp [d]; omega
        rw [hd_eq]
        exact h0le
      let s₀ : Fin d := ⟨j₀ - 1, by omega⟩
      have hs0_succ : s₀.1 + 1 = j₀ := by dsimp [s₀]; omega
      refine ⟨some s₀, Finset.mem_univ _, fun j => ?_, ?_⟩
      · by_contra hlt
        have hjlt : j.1 < j₀ := by have := j.2; dsimp [s₀] at this; omega
        exact Nat.find_min hne hjlt ⟨by omega, hlt⟩
      · have hI_eq : highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b (s₀.1 + 1) s₀.2 =
            highBadIdeal (p := p) F₀ G' r fs col ℓ₀ ω₀ b j₀ hj₀_le := by
          congr 1
        rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq hI_eq), hs0_succ]
        exact hj₀_bad
  have hAll_bound := card_biUnion_mul_le (Finset.univ : Finset (Option (Fin d))) AllBad
    (C_f * B_J ^ d * Nat.card (Ω_rest × (Fin d → V_B) × V_Q)) (Nat.card k ^ (K + 1))
    (fun idx _ => by
      cases idx with
      | none => exact card_highBad_final_mul_le hc F₀ G' r fs col ℓ₀ K hK hD hdeg_poly hdim_fs
      | some s => exact card_highBad_step_mul_le hc F₀ G' r fs col ℓ₀ K hK hdeg_poly hdim_fs s)
  let T_src := {ω : PoonenSpace k M D dG' //
      ∃ m : Ideal R, m.IsMaximal ∧ (∀ i : Fin c, fs i ∈ m) ∧
        jacobianMinor fs col ∉ m ∧ g'₀ ∉ m ∧ K < Module.finrank k (R ⧸ m) ∧
        gPoly ω ∈ m ∧ ¬ IsSmoothAtPoint (Fin.snoc fs (gPoly ω)) m}
  let T_dst := {x : Ω_rest × (Fin d → V_B) × V_Q //
        ∃ idx ∈ (Finset.univ : Finset (Option (Fin d))), AllBad idx x}
  have hmain_le : Nat.card T_src ≤ Nat.card T_dst := by
    rw [Nat.card_congr (Equiv.subtypeEquiv combine (fun _ => Iff.rfl)).symm]
    exact Nat.card_le_card_of_injective
      (fun (x : {x : Ω_rest × (Fin d → V_B) × V_Q // _}) => (⟨x.1, himp x.1 x.2⟩ : T_dst))
      (fun _ _ h => Subtype.ext (congrArg (fun y : T_dst => y.1) h))
  calc Nat.card T_src * Nat.card k ^ (K + 1)
      ≤ Nat.card T_dst * Nat.card k ^ (K + 1) := Nat.mul_le_mul_right _ hmain_le
    _ ≤ (Finset.univ : Finset (Option (Fin d))).card *
          (C_f * B_J ^ d * Nat.card (Ω_rest × (Fin d → V_B) × V_Q)) := hAll_bound
    _ = (M - c + 1) * C_f * B_J ^ d * Nat.card (PoonenSpace k M D dG') := by
          rw [Nat.card_congr combine]
          simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
          ring

end PoonenAnsatz

section NonVacuity

-- Unconditional non-vacuity witness for homogeneity and jet preservation over `ZMod 2`.
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let φ : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] ZMod 2 :=
      MvPolynomial.aeval (fun _ : Fin 2 => (0 : ZMod 2))
    let m : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := RingHom.ker φ.toRingHom
    let F₀ : MvPolynomial (Fin 3) (ZMod 2) := X 2 ^ 4
    let G' : Fin 1 → MvPolynomial (Fin 3) (ZMod 2) := ![X 0]
    let ω : PoonenSpace (ZMod 2) 2 2 ![1] := 0
    (poonenPoly 2 2 F₀ ![1] G' ω).IsHomogeneous 4 ∧
      pderiv (0 : Fin 2) (TauCeti.dehomogenize 2 (poonenPoly 2 2 F₀ ![1] G' ω)) -
        pderiv (0 : Fin 2) (TauCeti.dehomogenize 2 F₀) ∈ m := by
  intro _ φ m F₀ G' ω
  have hF₀ : F₀.IsHomogeneous (2 * 2) := isHomogeneous_X_pow (R := ZMod 2) 2 4
  have hD : ∀ ℓ : Fin 1, ((![1] : Fin 1 → ℕ) ℓ) + 1 ≤ 2 := fun ℓ => by fin_cases ℓ; decide
  have hG' : ∀ ℓ : Fin 1, (G' ℓ).IsHomogeneous ((![1] : Fin 1 → ℕ) ℓ) := fun ℓ => by
    fin_cases ℓ; exact isHomogeneous_X (ZMod 2) 0
  have hG'm : ∀ ℓ : Fin 1, TauCeti.dehomogenize (2 : Fin 3) (G' ℓ) ∈ m := fun ℓ => by
    fin_cases ℓ
    change φ (TauCeti.dehomogenize (2 : Fin 3) (X (0 : Fin 3))) = 0
    rw [show (0 : Fin 3) = (2 : Fin 3).succAbove 0 by decide, TauCeti.dehomogenize_X,
      Fin.insertNth_apply_succAbove]
    simp [φ]
  exact ⟨poonenPoly_isHomogeneous (by decide) hF₀ hD hG' ω,
    pderiv_dehomogenize_poonenPoly_sub_mem F₀ G' 2 m hG'm ω 0⟩

-- Unconditional non-vacuity witness for `card_medium_bad_mul_le` and `card_high_bad_mul_le`.
example :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let φ : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] ZMod 2 :=
      MvPolynomial.aeval (fun _ : Fin 2 => (0 : ZMod 2))
    let m : Ideal (MvPolynomial (Fin 2) (ZMod 2)) := RingHom.ker φ.toRingHom
    let F₀ : MvPolynomial (Fin 3) (ZMod 2) := X 2 ^ 4
    let G' : Fin 1 → MvPolynomial (Fin 3) (ZMod 2) := ![1]
    let fs : Fin 1 → MvPolynomial (Fin 2) (ZMod 2) := ![X 0]
    let col : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
    Nat.card {ω : PoonenSpace (ZMod 2) 2 2 ![0] //
      TauCeti.dehomogenize 2 (poonenPoly 2 2 F₀ ![0] G' ω) ∈ m ∧
      ¬ IsSmoothAtPoint (Fin.snoc fs (TauCeti.dehomogenize 2
          (poonenPoly 2 2 F₀ ![0] G' ω))) m} *
      Nat.card (ZMod 2) ^ ((2 - 1 + 1) *
        Module.finrank (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ m)) ≤
      Nat.card (PoonenSpace (ZMod 2) 2 2 ![0]) ∧
    Nat.card {ω : PoonenSpace (ZMod 2) 2 2 ![0] //
      ∃ m' : Ideal (MvPolynomial (Fin 2) (ZMod 2)),
        m'.IsMaximal ∧ (∀ i : Fin 1, fs i ∈ m') ∧ jacobianMinor fs col ∉ m' ∧
        TauCeti.dehomogenize 2 (G' 0) ∉ m' ∧
        0 < Module.finrank (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ m') ∧
        TauCeti.dehomogenize 2 (poonenPoly 2 2 F₀ ![0] G' ω) ∈ m' ∧
        ¬ IsSmoothAtPoint (Fin.snoc fs (TauCeti.dehomogenize 2
            (poonenPoly 2 2 F₀ ![0] G' ω))) m'} *
      Nat.card (ZMod 2) ^ (0 + 1) ≤
      (2 - 1 + 1) * (∏ i : Fin 1, max 1 (fs i).totalDegree) *
        (max 1 ((∑ i : Fin 1, (fs i).totalDegree) + 2 * 2)) ^ (2 - 1) *
        Nat.card (PoonenSpace (ZMod 2) 2 2 ![0]) := by
  intro _ φ m F₀ G' fs col
  have hsurj : Function.Surjective φ := fun a => ⟨C a, MvPolynomial.aeval_C _ a⟩
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective φ.toRingHom hsurj
  have h1_not : (1 : MvPolynomial (Fin 2) (ZMod 2)) ∉ m := fun hm1 =>
    hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hm1 isUnit_one)
  have hjac : jacobianMinor fs col ∉ m := by
    have h1 : jacobianMinor fs col = 1 := by
      rw [jacobianMinor_one]
      change pderiv (0 : Fin 2) (X 0) = 1
      simp
    rwa [h1]
  have hG' : TauCeti.dehomogenize (2 : Fin 3) (G' 0) ∉ m := by
    change TauCeti.dehomogenize (2 : Fin 3) (1 : MvPolynomial (Fin 3) (ZMod 2)) ∉ m
    rwa [map_one]
  have hdeg : Module.finrank (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ m) ≤
      2 - (![0] : Fin 1 → ℕ) 0 := by
    have e := (Ideal.quotientKerAlgEquivOfSurjective hsurj).toLinearEquiv
    change Module.finrank (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2) ⧸ RingHom.ker φ) ≤ _
    rw [e.finrank_eq, Module.finrank_self]; decide
  have hF₀ : F₀.IsHomogeneous (2 * 2) := isHomogeneous_X_pow (R := ZMod 2) 2 4
  have hD : ∀ ℓ : Fin 1, ((![0] : Fin 1 → ℕ) ℓ) + 1 ≤ 2 := fun ℓ => by fin_cases ℓ; decide
  have hG'hom : ∀ ℓ : Fin 1, (G' ℓ).IsHomogeneous ((![0] : Fin 1 → ℕ) ℓ) := fun ℓ => by
    fin_cases ℓ; exact isHomogeneous_one (Fin 3) (ZMod 2)
  have hdeg_poly : ∀ ω : PoonenSpace (ZMod 2) 2 2 ![0],
      (TauCeti.dehomogenize 2 (poonenPoly 2 2 F₀ ![0] G' ω)).totalDegree ≤ 2 * 2 := fun ω =>
    (TauCeti.totalDegree_dehomogenize_le 2 _).trans
      (poonenPoly_isHomogeneous (by decide) hF₀ hD hG'hom ω).totalDegree_le
  have hdim_fs : ∀ j : Fin 2,
      ringKrullDim (MvPolynomial (Fin 2) (ZMod 2) ⧸ Ideal.span (Set.range fun i : Fin j.1 =>
        fs ⟨i.1, by omega⟩)) ≤ ((2 - j.1 : ℕ) : WithBot ℕ∞) := fun j => by
    fin_cases j
    · have hbot : Ideal.span (Set.range fun i : Fin 0 => fs ⟨i.1, by omega⟩) = ⊥ := by
        rw [Ideal.span_eq_bot]; rintro _ ⟨i, _⟩; exact Fin.elim0 i
      rw [hbot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_fin]
      simp
    · have hspan : Ideal.span (Set.range fun i : Fin 1 => fs ⟨i.1, by omega⟩) =
          Ideal.span {(X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2))} := by
        congr 1; ext x; simp [fs]
      rw [hspan]
      refine ringKrullDim_quotient_span_le_of_notMem_posDim (d := 1) ?_ _ fun Q hQ _ => ?_
      · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_fin]
      · have hQbot : Q = ⊥ := le_antisymm (hQ.2 ⟨Ideal.isPrime_bot, bot_le⟩ bot_le) bot_le
        subst hQbot
        exact (Ideal.mem_bot (R := MvPolynomial (Fin 2) (ZMod 2))).not.mpr (X_ne_zero 0)
  exact ⟨card_medium_bad_mul_le F₀ G' 2 fs col 0 m hjac hG' hdeg (by decide),
    card_high_bad_mul_le (by decide) F₀ G' 2 fs col 0 0 (by decide) (by decide) hdeg_poly hdim_fs⟩

end NonVacuity

end PaperLib.AlgebraicGeometry.Bertini
