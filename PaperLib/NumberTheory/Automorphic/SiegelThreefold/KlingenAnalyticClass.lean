/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.Summary
public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.LambdaTorsionFiniteness
public import PaperLib.NumberTheory.ModularityLifting.IwasawaAlgebraBridges
public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants

import Mathlib.RingTheory.Length
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Abelian CM Minus-Part Analytic Class-Number Formula and Global $\sum \lambda$-Equality

For a finite abelian CM Galois group $G$ of order $2 d$ with complex conjugation $c \in G$
($c^2 = 1$, $c \ne 1$) and an odd prime $\ell \nmid 2 \lvert G \rvert$ (in particular
$\ell \ge 11$), this module formalizes the odd-character decomposition
$\widehat{G}^- = \{\psi : G \to^* \mathcal{O}^\times \mid \psi(c) = -1\}$ and orthogonal
idempotents $e_\psi = \lvert G \rvert^{-1} \sum_{g \in G} \psi(g^{-1}) g \in \mathcal{O}[G]$,
proves exact $\ell$-adic unit cancellation of the Hasse unit index $Q_E \in \{1, 2\}$, the
root-of-unity factor $w_E$, and Sinnott's $2^b$ index defect in the minus-part analytic
class-number formula, extracts the unconditional global $\sum_{\psi \in \widehat{G}^-}
\lambda(X_\infty^\psi) = \sum_{\psi \in \widehat{G}^-} \lambda(f_\psi)$ equality from Iwasawa's
asymptotic valuation growth formula and Ferrero–Washington $\mu = 0$ vanishing, and upgrades
characterwise characteristic-ideal divisibility to exact per-character Main Conjecture equality
with certified finite length (W. Sinnott, *Ann. of Math.* (2) **108** (1978), 107–134;
B. Mazur and A. Wiles, *Invent. Math.* **76** (1984), 179–330; A. Wiles, *Ann. of Math.* (2)
**131** (1990), 493–540; L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM
**83**, Springer, 1997, Ch. 4, 7, 8, & 13).
-/

public section

open IsLocalRing PowerSeries
open scoped BigOperators Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Abelian CM Character Partition, Orthogonal Idempotents, and Isotypic Decomposition -/

section AbelianCMCharacters

private lemma cmClassFormula_inv_mul_unit {O : Type*} [CommRing O] {a : O} (ha : IsUnit a) :
    ((ha.unit⁻¹ : Oˣ) : O) * a = 1 := by
  calc ((ha.unit⁻¹ : Oˣ) : O) * a
      = ((ha.unit⁻¹ : Oˣ) : O) * (ha.unit : O) := by rw [ha.unit_spec]
    _ = ((ha.unit⁻¹ * ha.unit : Oˣ) : O) := (Units.val_mul _ _).symm
    _ = 1 := by rw [inv_mul_cancel, Units.val_one]

/-- Odd CM characters `Ĝ⁻ = {ψ : G →* Oˣ | ψ c = -1}` relative to complex conjugation `c ∈ G`. -/
def cmClassFormulaOddChars (G : Type*) [Group G] (c : G) (O : Type*) [CommRing O] :
    Set (G →* Oˣ) :=
  {ψ : G →* Oˣ | ψ c = -1}

/-- Even CM characters `Ĝ⁺ = {ψ : G →* Oˣ | ψ c = 1}` relative to complex conjugation `c ∈ G`. -/
def cmClassFormulaEvenChars (G : Type*) [Group G] (c : G) (O : Type*) [CommRing O] :
    Set (G →* Oˣ) :=
  {ψ : G →* Oˣ | ψ c = 1}

/-- Finset of odd CM characters `Ĝ⁻`. -/
def cmClassFormulaOddCharsFinset (G : Type*) [Group G] (c : G) (O : Type*) [CommRing O]
    [Fintype (G →* Oˣ)] [DecidableEq Oˣ] : Finset (G →* Oˣ) :=
  Finset.univ.filter fun ψ ↦ ψ c = -1

/-- Finset of even CM characters `Ĝ⁺`. -/
def cmClassFormulaEvenCharsFinset (G : Type*) [Group G] (c : G) (O : Type*) [CommRing O]
    [Fintype (G →* Oˣ)] [DecidableEq Oˣ] : Finset (G →* Oˣ) :=
  Finset.univ.filter fun ψ ↦ ψ c = 1

@[simp]
theorem cmClassFormula_mem_oddCharsFinset {G O : Type*} [Group G] [CommRing O]
    [Fintype (G →* Oˣ)] [DecidableEq Oˣ] {c : G} {ψ : G →* Oˣ} :
    ψ ∈ cmClassFormulaOddCharsFinset G c O ↔ ψ c = -1 := by
  simp [cmClassFormulaOddCharsFinset]

@[simp]
theorem cmClassFormula_mem_evenCharsFinset {G O : Type*} [Group G] [CommRing O]
    [Fintype (G →* Oˣ)] [DecidableEq Oˣ] {c : G} {ψ : G →* Oˣ} :
    ψ ∈ cmClassFormulaEvenCharsFinset G c O ↔ ψ c = 1 := by
  simp [cmClassFormulaEvenCharsFinset]

/-- Over an integral domain `O`, every character `ψ : G →* Oˣ` takes value `1` or `-1` on an
involution `c ∈ G` (`c^2 = 1`). -/
theorem cmClassFormula_apply_conj_eq_one_or_neg_one {G O : Type*} [Group G] [CommRing O]
    [IsDomain O] {c : G} (hc2 : c ^ 2 = 1) (ψ : G →* Oˣ) :
    ψ c = 1 ∨ ψ c = -1 := by
  have hsq : ((ψ c : Oˣ) : O) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hc2, map_one, Units.val_one]
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext (by simpa using hneg))

/-- When `(2 : O) ≠ 0`, `Ĝ⁺` and `Ĝ⁻` are disjoint and partition `G →* Oˣ`. -/
theorem cmClassFormula_odd_even_partition {G O : Type*} [Group G] [CommRing O] [IsDomain O]
    [Fintype (G →* Oˣ)] [DecidableEq (G →* Oˣ)] [DecidableEq Oˣ] {c : G} (hc2 : c ^ 2 = 1)
    (h2 : (2 : O) ≠ 0) :
    Disjoint (cmClassFormulaEvenCharsFinset G c O) (cmClassFormulaOddCharsFinset G c O) ∧
      cmClassFormulaEvenCharsFinset G c O ∪ cmClassFormulaOddCharsFinset G c O = Finset.univ := by
  refine ⟨Finset.disjoint_left.mpr fun ψ heven hodd ↦ ?_, ?_⟩
  · rw [cmClassFormula_mem_evenCharsFinset] at heven
    rw [cmClassFormula_mem_oddCharsFinset] at hodd
    have h1 : (1 : O) = -1 := by
      have := congrArg Units.val (heven.symm.trans hodd)
      simpa using this
    exact h2 (by linear_combination h1)
  · ext ψ
    simp only [Finset.mem_union, cmClassFormula_mem_evenCharsFinset,
      cmClassFormula_mem_oddCharsFinset, Finset.mem_univ, iff_true]
    exact cmClassFormula_apply_conj_eq_one_or_neg_one hc2 ψ

/-- **Exact odd-character cardinality** `|Ĝ⁻| = d` whenever `|Ĝ| = 2 d` and an odd character
exists. -/
theorem cmClassFormula_card_oddChars_of_exists_odd {G O : Type*} [CommGroup G] [CommRing O]
    [IsDomain O] [Fintype (G →* Oˣ)] [DecidableEq Oˣ] {c : G}
    (hc2 : c ^ 2 = 1) (h2 : (2 : O) ≠ 0) {d : ℕ} (hcard : Fintype.card (G →* Oˣ) = 2 * d)
    (hodd_ex : ∃ ψ₀ : G →* Oˣ, ψ₀ c = -1) :
    (cmClassFormulaOddCharsFinset G c O).card = d ∧
      (cmClassFormulaEvenCharsFinset G c O).card = d := by
  classical
  obtain ⟨ψ₀, hψ₀⟩ := hodd_ex
  obtain ⟨hdisj, hunion⟩ := cmClassFormula_odd_even_partition (G := G) (O := O) hc2 h2
  have hsum : (cmClassFormulaEvenCharsFinset G c O).card +
      (cmClassFormulaOddCharsFinset G c O).card = 2 * d := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcard]
  have heq_card : (cmClassFormulaEvenCharsFinset G c O).card =
      (cmClassFormulaOddCharsFinset G c O).card := by
    refine Finset.card_bij (fun ψ _ ↦ ψ₀ * ψ) ?_ ?_ ?_
    · intro ψ hψ
      rw [cmClassFormula_mem_evenCharsFinset] at hψ
      rw [cmClassFormula_mem_oddCharsFinset, MonoidHom.mul_apply, hψ₀, hψ, mul_one]
    · intro ψ₁ _ ψ₂ _ heq
      exact mul_left_cancel heq
    · intro ψ hψ
      rw [cmClassFormula_mem_oddCharsFinset] at hψ
      refine ⟨ψ₀⁻¹ * ψ, ?_, by ext g; simp⟩
      rw [cmClassFormula_mem_evenCharsFinset, MonoidHom.mul_apply, MonoidHom.inv_apply, hψ₀, hψ]
      simp
  exact ⟨by omega, by omega⟩

/-- **Odd-character cardinality under `HasEnoughRootsOfUnity`**: for a finite abelian CM group `G`
of order `2 d` (`c^2 = 1`, `c ≠ 1`) over an integral domain `O` with `(2 : O) ≠ 0` and enough
`Monoid.exponent G`-th roots of unity, `|Ĝ⁻| = d` and `|Ĝ⁺| = d`. -/
theorem cmClassFormula_card_oddChars_eq_half {G O : Type*} [CommGroup G] [Fintype G] [CommRing O]
    [IsDomain O] [HasEnoughRootsOfUnity O (Monoid.exponent G)] [Fintype (G →* Oˣ)]
    [DecidableEq Oˣ] {c : G} (hc2 : c ^ 2 = 1) (hcne : c ≠ 1)
    (h2 : (2 : O) ≠ 0) {d : ℕ} (hG : Fintype.card G = 2 * d) :
    (cmClassFormulaOddCharsFinset G c O).card = d ∧
      (cmClassFormulaEvenCharsFinset G c O).card = d := by
  have hcard : Fintype.card (G →* Oˣ) = 2 * d := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G O,
      Nat.card_eq_fintype_card, hG]
  obtain ⟨ψ₀, hψ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G O hcne
  have hodd : ψ₀ c = -1 := (cmClassFormula_apply_conj_eq_one_or_neg_one hc2 ψ₀).resolve_left hψ₀
  exact cmClassFormula_card_oddChars_of_exists_odd hc2 h2 hcard ⟨ψ₀, hodd⟩

/-- **First character orthogonality**: for any nontrivial character `ψ ≠ 1` of a finite group `G`
into an integral domain `O`, `∑_{g ∈ G} ψ(g) = 0`. -/
theorem cmClassFormula_sum_char_eq_zero {G O : Type*} [Group G] [Fintype G] [CommRing O]
    [IsDomain O] {ψ : G →* Oˣ} (hψ : ψ ≠ 1) :
    ∑ g : G, ((ψ g : Oˣ) : O) = 0 := by
  have hex : ∃ g₀ : G, ψ g₀ ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (MonoidHom.ext h)
  obtain ⟨g₀, hg₀⟩ := hex
  have hmul : ((ψ g₀ : Oˣ) : O) * (∑ g : G, ((ψ g : Oˣ) : O)) = ∑ g : G, ((ψ g : Oˣ) : O) := by
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft g₀) (fun g ↦ ((ψ g : Oˣ) : O))).symm.trans ?_ |>.symm
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    simp [Equiv.coe_mulLeft, map_mul]
  have hne : ((ψ g₀ : Oˣ) : O) - 1 ≠ 0 := fun h0 ↦
    hg₀ (Units.ext (sub_eq_zero.mp h0))
  exact (mul_eq_zero.mp (by linear_combination hmul :
    (((ψ g₀ : Oˣ) : O) - 1) * (∑ g : G, ((ψ g : Oˣ) : O)) = 0)).resolve_left hne

/-- **Second character orthogonality**: if `g ∈ G` is separated from `1` by some `ψ₀ : G →* Oˣ`,
then `∑_{ψ ∈ Ĝ} ψ(g) = 0` in the integral domain `O`. -/
theorem cmClassFormula_sum_dual_eq_zero {G O : Type*} [CommGroup G] [CommRing O] [IsDomain O]
    [Fintype (G →* Oˣ)] {g : G} (hsep : ∃ ψ₀ : G →* Oˣ, ψ₀ g ≠ 1) :
    ∑ ψ : G →* Oˣ, ((ψ g : Oˣ) : O) = 0 := by
  obtain ⟨ψ₀, hψ₀⟩ := hsep
  have hmul : ((ψ₀ g : Oˣ) : O) * (∑ ψ : G →* Oˣ, ((ψ g : Oˣ) : O)) =
      ∑ ψ : G →* Oˣ, ((ψ g : Oˣ) : O) := by
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft ψ₀) (fun ψ : G →* Oˣ ↦ ((ψ g : Oˣ) : O))).symm.trans
      ?_ |>.symm
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp [Equiv.coe_mulLeft, MonoidHom.mul_apply]
  have hne : ((ψ₀ g : Oˣ) : O) - 1 ≠ 0 := fun h0 ↦ hψ₀ (Units.ext (sub_eq_zero.mp h0))
  exact (mul_eq_zero.mp (by linear_combination hmul :
    (((ψ₀ g : Oˣ) : O) - 1) * (∑ ψ : G →* Oˣ, ((ψ g : Oˣ) : O)) = 0)).resolve_left hne

/-! #### Orthogonal Group-Ring Idempotents in `MonoidAlgebra O G` -/

/-- The **character idempotent** `e_ψ = |G|⁻¹ ∑_{g ∈ G} ψ(g⁻¹) g ∈ O[G]`. -/
noncomputable def cmClassFormulaCharIdem {G O : Type*} [Group G] [Fintype G] [CommRing O]
    (hcard : IsUnit (Fintype.card G : O)) (ψ : G →* Oˣ) : MonoidAlgebra O G :=
  ((hcard.unit⁻¹ : Oˣ) : O) • ∑ g : G, MonoidAlgebra.single g (((ψ g⁻¹ : Oˣ) : O))

/-- The **CM minus-part idempotent** `e⁻ = (1 - c) / 2 ∈ O[G]`. -/
noncomputable def cmClassFormulaMinusIdem {G O : Type*} [Group G] [CommRing O]
    (h2 : IsUnit (2 : O)) (c : G) : MonoidAlgebra O G :=
  ((h2.unit⁻¹ : Oˣ) : O) • (1 - MonoidAlgebra.single c 1)

/-- The **CM plus-part idempotent** `e⁺ = (1 + c) / 2 ∈ O[G]`. -/
noncomputable def cmClassFormulaPlusIdem {G O : Type*} [Group G] [CommRing O]
    (h2 : IsUnit (2 : O)) (c : G) : MonoidAlgebra O G :=
  ((h2.unit⁻¹ : Oˣ) : O) • (1 + MonoidAlgebra.single c 1)

/-- Eigenvalue action of a group element `g ∈ G` on `e_ψ`: `[g] * e_ψ = ψ(g) • e_ψ`. -/
theorem cmClassFormula_single_mul_charIdem {G O : Type*} [CommGroup G] [Fintype G] [CommRing O]
    (hcard : IsUnit (Fintype.card G : O)) (ψ : G →* Oˣ) (g : G) :
    MonoidAlgebra.single g (1 : O) * cmClassFormulaCharIdem hcard ψ =
      ((ψ g : Oˣ) : O) • cmClassFormulaCharIdem hcard ψ := by
  dsimp only [cmClassFormulaCharIdem]
  rw [mul_smul_comm, smul_comm ((ψ g : Oˣ) : O)]
  congr 1
  rw [Finset.mul_sum, Finset.smul_sum]
  refine (Equiv.sum_comp (Equiv.mulLeft g⁻¹)
    (fun h : G ↦ MonoidAlgebra.single g 1 * MonoidAlgebra.single h (((ψ h⁻¹ : Oˣ) : O)))).symm.trans
      ?_
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Equiv.coe_mulLeft, MonoidAlgebra.single_mul_single, one_mul,
    mul_inv_cancel_left, MonoidAlgebra.smul_single, smul_eq_mul]
  congr 1
  rw [mul_inv_rev, inv_inv, map_mul, Units.val_mul, mul_comm]

/-- **Idempotence** `e_ψ * e_ψ = e_ψ` in `O[G]`. -/
theorem cmClassFormula_charIdem_mul_self {G O : Type*} [CommGroup G] [Fintype G] [CommRing O]
    (hcard : IsUnit (Fintype.card G : O)) (ψ : G →* Oˣ) :
    cmClassFormulaCharIdem hcard ψ * cmClassFormulaCharIdem hcard ψ =
      cmClassFormulaCharIdem hcard ψ := by
  conv_lhs => arg 1; rw [cmClassFormulaCharIdem]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ g : G,
      MonoidAlgebra.single g (((ψ g⁻¹ : Oˣ) : O)) * cmClassFormulaCharIdem hcard ψ =
        cmClassFormulaCharIdem hcard ψ := fun g ↦ by
    have h1 : MonoidAlgebra.single g (((ψ g⁻¹ : Oˣ) : O)) =
        ((ψ g⁻¹ : Oˣ) : O) • MonoidAlgebra.single g (1 : O) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, smul_mul_assoc, cmClassFormula_single_mul_charIdem, smul_smul, ← Units.val_mul,
      ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_smul]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul O, smul_smul,
    cmClassFormula_inv_mul_unit hcard, one_smul]

/-- **Orthogonality** `e_{ψ₁} * e_{ψ₂} = 0` for `ψ₁ ≠ ψ₂` in `O[G]`. -/
theorem cmClassFormula_charIdem_mul_ne {G O : Type*} [CommGroup G] [Fintype G] [CommRing O]
    [IsDomain O] (hcard : IsUnit (Fintype.card G : O)) {ψ₁ ψ₂ : G →* Oˣ} (hne : ψ₁ ≠ ψ₂) :
    cmClassFormulaCharIdem hcard ψ₁ * cmClassFormulaCharIdem hcard ψ₂ = 0 := by
  conv_lhs => arg 1; rw [cmClassFormulaCharIdem]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hterm : ∀ g : G,
      MonoidAlgebra.single g (((ψ₁ g⁻¹ : Oˣ) : O)) * cmClassFormulaCharIdem hcard ψ₂ =
        (((ψ₁⁻¹ * ψ₂) g : Oˣ) : O) • cmClassFormulaCharIdem hcard ψ₂ := fun g ↦ by
    have h1 : MonoidAlgebra.single g (((ψ₁ g⁻¹ : Oˣ) : O)) =
        ((ψ₁ g⁻¹ : Oˣ) : O) • MonoidAlgebra.single g (1 : O) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1, smul_mul_assoc, cmClassFormula_single_mul_charIdem, smul_smul]
    simp [MonoidHom.mul_apply, MonoidHom.inv_apply]
  simp_rw [hterm]
  rw [← Finset.sum_smul, cmClassFormula_sum_char_eq_zero (ψ := ψ₁⁻¹ * ψ₂)
    (fun h1 ↦ hne (inv_mul_eq_one.mp h1)), zero_smul, smul_zero]

private lemma cmClassFormula_coeff_finset_sum {ι R M : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MonoidAlgebra R M) (m : M) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha, MonoidAlgebra.coeff_add]

/-- **Completeness of character idempotents**: `∑_{ψ ∈ Ĝ} e_ψ = 1` in `O[G]` whenever
`|Ĝ| = |G|` and characters separate points of `G`. -/
theorem cmClassFormula_sum_charIdem {G O : Type*} [CommGroup G] [Fintype G] [CommRing O]
    [IsDomain O] [Fintype (G →* Oˣ)] (hcard : IsUnit (Fintype.card G : O))
    (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1) :
    ∑ ψ : G →* Oˣ, cmClassFormulaCharIdem hcard ψ = 1 := by
  classical
  ext g
  simp only [cmClassFormulaCharIdem, cmClassFormula_coeff_finset_sum, MonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    MonoidAlgebra.one_def]
  have hinner : ∀ ψ : G →* Oˣ,
      (∑ h : G, if h = g then ((ψ h⁻¹ : Oˣ) : O) else 0) = ((ψ g⁻¹ : Oˣ) : O) := fun ψ ↦ by
    rw [Finset.sum_ite_eq' Finset.univ g, ite_eq_left (Finset.mem_univ g)]
  simp_rw [hinner, ← Finset.mul_sum]
  by_cases hg : g = 1
  · subst hg
    simp only [inv_one, map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, hdual_card, ite_true, cmClassFormula_inv_mul_unit hcard]
  · rw [ite_eq_right (Ne.symm hg),
      cmClassFormula_sum_dual_eq_zero (hsep g⁻¹ (inv_ne_one.mpr hg)), mul_zero]

/-- Basic algebraic identities for the CM minus/plus idempotents `e⁻` and `e⁺`. -/
theorem cmClassFormula_minus_plus_idem_algebra {G O : Type*} [Group G] [CommRing O]
    (h2 : IsUnit (2 : O)) {c : G} (hc2 : c ^ 2 = 1) :
    cmClassFormulaMinusIdem h2 c * cmClassFormulaMinusIdem h2 c =
        cmClassFormulaMinusIdem h2 c ∧
      cmClassFormulaPlusIdem h2 c * cmClassFormulaPlusIdem h2 c =
        cmClassFormulaPlusIdem h2 c ∧
      cmClassFormulaMinusIdem h2 c * cmClassFormulaPlusIdem h2 c = 0 ∧
      cmClassFormulaMinusIdem h2 c + cmClassFormulaPlusIdem h2 c = 1 := by
  have hc_sq : MonoidAlgebra.single c (1 : O) * MonoidAlgebra.single c (1 : O) = 1 := by
    rw [MonoidAlgebra.single_mul_single, ← sq, hc2, mul_one, MonoidAlgebra.one_def]
  have h2inv : ((h2.unit⁻¹ : Oˣ) : O) * (2 : O) = 1 := cmClassFormula_inv_mul_unit h2
  have h2smul : ∀ x : MonoidAlgebra O G, ((h2.unit⁻¹ : Oˣ) : O) • ((2 : O) • x) = x := fun x ↦ by
    rw [smul_smul, h2inv, one_smul]
  dsimp only [cmClassFormulaMinusIdem, cmClassFormulaPlusIdem]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm]
    have hmul : (1 - MonoidAlgebra.single c (1 : O)) * (1 - MonoidAlgebra.single c (1 : O)) =
        (2 : O) • (1 - MonoidAlgebra.single c (1 : O)) := by
      simp only [mul_sub, sub_mul, one_mul, mul_one, hc_sq, two_smul]
      abel
    rw [hmul, ← smul_assoc, smul_eq_mul, mul_assoc, h2inv, mul_one]
  · rw [smul_mul_smul_comm]
    have hmul : (1 + MonoidAlgebra.single c (1 : O)) * (1 + MonoidAlgebra.single c (1 : O)) =
        (2 : O) • (1 + MonoidAlgebra.single c (1 : O)) := by
      simp only [mul_add, add_mul, one_mul, mul_one, hc_sq, two_smul]
      abel
    rw [hmul, ← smul_assoc, smul_eq_mul, mul_assoc, h2inv, mul_one]
  · rw [smul_mul_smul_comm]
    have hmul : (1 - MonoidAlgebra.single c (1 : O)) *
        (1 + MonoidAlgebra.single c (1 : O)) = 0 := by
      simp only [mul_add, sub_mul, one_mul, mul_one, hc_sq]
      abel
    rw [hmul, smul_zero]
  · rw [← smul_add]
    have hadd : (1 - MonoidAlgebra.single c (1 : O)) + (1 + MonoidAlgebra.single c (1 : O)) =
        (2 : O) • (1 : MonoidAlgebra O G) := by
      rw [two_smul]; abel
    rw [hadd, h2smul]

/-- `e⁻` fixes every odd character idempotent (`ψ c = -1`) and annihilates every even character
idempotent (`ψ c = 1`). -/
theorem cmClassFormula_minusIdem_mul_charIdem {G O : Type*} [CommGroup G] [Fintype G] [CommRing O]
    (hcard : IsUnit (Fintype.card G : O)) (h2 : IsUnit (2 : O)) {c : G} (ψ : G →* Oˣ) :
    (ψ c = -1 → cmClassFormulaMinusIdem h2 c * cmClassFormulaCharIdem hcard ψ =
        cmClassFormulaCharIdem hcard ψ) ∧
      (ψ c = 1 → cmClassFormulaMinusIdem h2 c * cmClassFormulaCharIdem hcard ψ = 0) := by
  have h2inv : ((h2.unit⁻¹ : Oˣ) : O) * (2 : O) = 1 := cmClassFormula_inv_mul_unit h2
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · dsimp only [cmClassFormulaMinusIdem]
    rw [smul_mul_assoc, sub_mul, one_mul, cmClassFormula_single_mul_charIdem, hodd, Units.val_neg,
      Units.val_one, neg_smul, one_smul, sub_neg_eq_add, ← two_smul O, smul_smul, h2inv, one_smul]
  · dsimp only [cmClassFormulaMinusIdem]
    rw [smul_mul_assoc, sub_mul, one_mul, cmClassFormula_single_mul_charIdem, heven, Units.val_one,
      one_smul, sub_self, smul_zero]

/-- **Odd-character resolution of the minus idempotent**:
`∑_{ψ ∈ Ĝ⁻} e_ψ = e⁻` in `O[G]`. -/
theorem cmClassFormula_sum_oddChars_charIdem {G O : Type*} [CommGroup G] [Fintype G] [CommRing O]
    [IsDomain O] [Fintype (G →* Oˣ)] [DecidableEq Oˣ]
    (hcard : IsUnit (Fintype.card G : O)) (h2 : IsUnit (2 : O)) {c : G} (hc2 : c ^ 2 = 1)
    (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1) :
    ∑ ψ ∈ cmClassFormulaOddCharsFinset G c O, cmClassFormulaCharIdem hcard ψ =
      cmClassFormulaMinusIdem h2 c := by
  classical
  have hsum1 := cmClassFormula_sum_charIdem hcard hdual_card hsep
  have hmul := congrArg (cmClassFormulaMinusIdem h2 c * ·) hsum1
  rw [mul_one, Finset.mul_sum] at hmul
  rw [← hmul]
  obtain ⟨hdisj, hunion⟩ := cmClassFormula_odd_even_partition (G := G) (O := O) hc2 h2.ne_zero
  rw [← hunion, Finset.sum_union hdisj]
  have heven0 : ∑ ψ ∈ cmClassFormulaEvenCharsFinset G c O,
      cmClassFormulaMinusIdem h2 c * cmClassFormulaCharIdem hcard ψ = 0 :=
    Finset.sum_eq_zero fun ψ hψ ↦
      (cmClassFormula_minusIdem_mul_charIdem hcard h2 ψ).2
        (cmClassFormula_mem_evenCharsFinset.mp hψ)
  rw [heven0, zero_add]
  refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
  exact ((cmClassFormula_minusIdem_mul_charIdem hcard h2 ψ).1
    (cmClassFormula_mem_oddCharsFinset.mp hψ)).symm

/-! #### Finite-Module Minus-Part Isotypic Decomposition and Valuation Additivity -/

/-- The minus-part projector `x ↦ 2⁻¹ • (x - c • x)` on an `O`-module `M` with a commuting
`G`-action. -/
noncomputable def cmClassFormulaMinusProjector {G O M : Type*} [Group G] [CommRing O]
    [AddCommGroup M] [Module O M] [DistribMulAction G M] [SMulCommClass G O M]
    (h2 : IsUnit (2 : O)) (c : G) : M →ₗ[O] M where
  toFun x := ((h2.unit⁻¹ : Oˣ) : O) • (x - c • x)
  map_add' x y := by
    rw [← smul_add ((h2.unit⁻¹ : Oˣ) : O), smul_add c x y]
    congr 1; abel
  map_smul' r x := by
    simp only [RingHom.id_apply]
    rw [smul_comm c r, ← smul_sub, smul_comm r ((h2.unit⁻¹ : Oˣ) : O)]

theorem cmClassFormula_minusProjector_apply {G O M : Type*} [Group G] [CommRing O]
    [AddCommGroup M] [Module O M] [DistribMulAction G M] [SMulCommClass G O M]
    (h2 : IsUnit (2 : O)) (c : G) (x : M) :
    cmClassFormulaMinusProjector h2 c x = ((h2.unit⁻¹ : Oˣ) : O) • (x - c • x) := by
  rw [cmClassFormulaMinusProjector]; rfl

theorem cmClassFormula_minusProjector_smul_conj {G O M : Type*} [Group G] [CommRing O]
    [AddCommGroup M] [Module O M] [DistribMulAction G M] [SMulCommClass G O M]
    (h2 : IsUnit (2 : O)) {c : G} (hc2 : c ^ 2 = 1) (x : M) :
    c • cmClassFormulaMinusProjector h2 c x = -cmClassFormulaMinusProjector h2 c x := by
  rw [cmClassFormula_minusProjector_apply, smul_comm c ((h2.unit⁻¹ : Oˣ) : O), smul_sub,
    smul_smul, ← sq, hc2, one_smul, ← neg_sub, smul_neg]

theorem cmClassFormula_minusProjector_idem {G O M : Type*} [Group G] [CommRing O]
    [AddCommGroup M] [Module O M] [DistribMulAction G M] [SMulCommClass G O M]
    (h2 : IsUnit (2 : O)) {c : G} (hc2 : c ^ 2 = 1) (x : M) :
    cmClassFormulaMinusProjector h2 c (cmClassFormulaMinusProjector h2 c x) =
      cmClassFormulaMinusProjector h2 c x := by
  rw [cmClassFormula_minusProjector_apply, cmClassFormula_minusProjector_smul_conj h2 hc2,
    sub_neg_eq_add, ← two_smul O, smul_smul, cmClassFormula_inv_mul_unit h2, one_smul]

/-- Orthogonal projection relations for `Iwasawa.isotypicProjector` on any `O[G]`-module `M`. -/
theorem cmClassFormula_isotypicProjector_comp_ne {G O M : Type*} [CommGroup G] [Fintype G]
    [CommRing O] [IsDomain O] [AddCommGroup M] [Module O M] [DistribMulAction G M]
    [SMulCommClass G O M] (hcard : IsUnit (Nat.card G : O)) {ψ₁ ψ₂ : G →* Oˣ} (hne : ψ₁ ≠ ψ₂)
    (x : M) :
    Iwasawa.isotypicProjector hcard ψ₁ (Iwasawa.isotypicProjector hcard ψ₂ x) = 0 := by
  rw [Iwasawa.isotypicProjector_apply]
  have hterm : ∀ g : G, (((ψ₁ g)⁻¹ : Oˣ) : O) • (g • Iwasawa.isotypicProjector hcard ψ₂ x) =
      ((((ψ₁⁻¹ * ψ₂) g : Oˣ) : O)) • Iwasawa.isotypicProjector hcard ψ₂ x := fun g ↦ by
    rw [Iwasawa.isotypicProjector_smul, smul_smul]
    simp [MonoidHom.mul_apply, MonoidHom.inv_apply]
  simp_rw [hterm]
  rw [← Finset.sum_smul, cmClassFormula_sum_char_eq_zero (ψ := ψ₁⁻¹ * ψ₂)
    (fun h1 ↦ hne (inv_mul_eq_one.mp h1)), zero_smul, smul_zero]

/-- Completeness of `Iwasawa.isotypicProjector` on `M`: `∑_{ψ ∈ Ĝ} e_ψ(x) = x`. -/
theorem cmClassFormula_sum_isotypicProjector {G O M : Type*} [CommGroup G] [Fintype G] [CommRing O]
    [IsDomain O] [Fintype (G →* Oˣ)] [AddCommGroup M] [Module O M] [DistribMulAction G M]
    [SMulCommClass G O M] (hcard : IsUnit (Nat.card G : O))
    (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1) (x : M) :
    ∑ ψ : G →* Oˣ, Iwasawa.isotypicProjector hcard ψ x = x := by
  simp_rw [Iwasawa.isotypicProjector_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  have hinner : ∀ g : G,
      ∑ ψ : G →* Oˣ, (((ψ g)⁻¹ : Oˣ) : O) • (g • x) =
        (∑ ψ : G →* Oˣ, ((ψ g⁻¹ : Oˣ) : O)) • (g • x) := fun g ↦ by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    simp [map_inv]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (1 : G)]
  · simp only [inv_one, map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, one_smul]
    rw [smul_smul, hdual_card, ← Nat.card_eq_fintype_card,
      cmClassFormula_inv_mul_unit hcard, one_smul]
  · intro g _ hg
    rw [cmClassFormula_sum_dual_eq_zero (hsep g⁻¹ (inv_ne_one.mpr hg)), zero_smul]
  · intro h; exact absurd (Finset.mem_univ 1) h

/-- **Minus-part isotypic decomposition** `M⁻ ≃ₗ[O] ∏_{ψ ∈ Ĝ⁻} M^ψ` for any `O`-module `M` with
a commuting `G`-action. -/
noncomputable def cmClassFormulaMinusPartEquivPi {G O M : Type*} [CommGroup G] [Fintype G]
    [CommRing O] [IsDomain O] [Fintype (G →* Oˣ)] [DecidableEq Oˣ]
    [AddCommGroup M] [Module O M] [DistribMulAction G M] [SMulCommClass G O M]
    (hcard : IsUnit (Nat.card G : O)) (h2 : IsUnit (2 : O)) {c : G} (hc2 : c ^ 2 = 1)
    (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1) :
    LinearMap.range (cmClassFormulaMinusProjector (M := M) h2 c) ≃ₗ[O]
      ∀ ψ : {ψ : G →* Oˣ // ψ ∈ cmClassFormulaOddCharsFinset G c O},
        LinearMap.range (Iwasawa.isotypicProjector (M := M) hcard ψ.1) := by
  classical
  have hodd_in_minus : ∀ (ψ : {ψ : G →* Oˣ // ψ ∈ cmClassFormulaOddCharsFinset G c O})
      (y : LinearMap.range (Iwasawa.isotypicProjector (M := M) hcard ψ.1)),
      (y : M) ∈ LinearMap.range (cmClassFormulaMinusProjector (M := M) h2 c) := by
    rintro ψ ⟨_, ⟨z, rfl⟩⟩
    refine ⟨Iwasawa.isotypicProjector hcard ψ.1 z, ?_⟩
    rw [cmClassFormula_minusProjector_apply, Iwasawa.isotypicProjector_smul,
      cmClassFormula_mem_oddCharsFinset.mp ψ.2, Units.val_neg, Units.val_one, neg_smul, one_smul,
      sub_neg_eq_add, ← two_smul O, smul_smul, cmClassFormula_inv_mul_unit h2, one_smul]
  refine LinearEquiv.ofLinearMap
    { toFun := fun x ψ ↦ ⟨Iwasawa.isotypicProjector hcard ψ.1 x.1, ⟨x.1, rfl⟩⟩
      map_add' := fun x y ↦ funext fun ψ ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun r x ↦ funext fun ψ ↦ Subtype.ext (map_smul _ r x.1) }
    { toFun := fun f ↦
        ⟨∑ ψ : {ψ : G →* Oˣ // ψ ∈ cmClassFormulaOddCharsFinset G c O}, (f ψ : M),
          Submodule.sum_mem _ fun ψ _ ↦ hodd_in_minus ψ (f ψ)⟩
      map_add' := fun f g ↦ Subtype.ext (by simp [Finset.sum_add_distrib])
      map_smul' := fun r f ↦ Subtype.ext (by simp [Finset.smul_sum]) }
    ?_ ?_
  · refine LinearMap.ext fun f ↦ funext fun ψ ↦ Subtype.ext ?_
    change Iwasawa.isotypicProjector hcard ψ.1
        (∑ φ : {ψ : G →* Oˣ // ψ ∈ cmClassFormulaOddCharsFinset G c O}, (f φ : M)) = (f ψ : M)
    rw [map_sum, Finset.sum_eq_single ψ]
    · obtain ⟨z, hz⟩ := (f ψ).2
      rw [← hz, Iwasawa.isotypicProjector_idem]
    · intro φ _ hne
      obtain ⟨z, hz⟩ := (f φ).2
      rw [← hz]
      exact cmClassFormula_isotypicProjector_comp_ne hcard (fun h ↦ hne (Subtype.ext h.symm)) z
    · intro h; exact absurd (Finset.mem_univ ψ) h
  · refine LinearMap.ext fun x ↦ Subtype.ext ?_
    change ∑ ψ : {ψ : G →* Oˣ // ψ ∈ cmClassFormulaOddCharsFinset G c O},
        Iwasawa.isotypicProjector hcard ψ.1 x.1 = x.1
    obtain ⟨z, hz⟩ := x.2
    have hsum := cmClassFormula_sum_isotypicProjector (M := M) hcard hdual_card hsep x.1
    conv_rhs => rw [← hsum]
    obtain ⟨hdisj, hunion⟩ := cmClassFormula_odd_even_partition (G := G) (O := O) hc2 h2.ne_zero
    rw [← hunion, Finset.sum_union hdisj]
    have heven0 : ∑ ψ ∈ cmClassFormulaEvenCharsFinset G c O,
        Iwasawa.isotypicProjector hcard ψ x.1 = 0 := by
      refine Finset.sum_eq_zero fun ψ hψ ↦ ?_
      have hx_c : c • x.1 = -x.1 := by
        rw [← hz]; exact cmClassFormula_minusProjector_smul_conj h2 hc2 z
      have hcomm : c • Iwasawa.isotypicProjector hcard ψ x.1 =
          Iwasawa.isotypicProjector hcard ψ (c • x.1) := by
        rw [Iwasawa.isotypicProjector_apply, Iwasawa.isotypicProjector_apply,
          smul_comm c ((hcard.unit⁻¹ : Oˣ) : O)]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [smul_comm c (((ψ g)⁻¹ : Oˣ) : O), smul_smul, smul_smul, mul_comm c g]
      have h1 : Iwasawa.isotypicProjector hcard ψ x.1 =
          -Iwasawa.isotypicProjector hcard ψ x.1 := by
        calc Iwasawa.isotypicProjector hcard ψ x.1
            = ((ψ c : Oˣ) : O) • Iwasawa.isotypicProjector hcard ψ x.1 := by
              rw [cmClassFormula_mem_evenCharsFinset.mp hψ, Units.val_one, one_smul]
          _ = c • Iwasawa.isotypicProjector hcard ψ x.1 :=
              (Iwasawa.isotypicProjector_smul hcard ψ c x.1).symm
          _ = Iwasawa.isotypicProjector hcard ψ (c • x.1) := hcomm
          _ = -Iwasawa.isotypicProjector hcard ψ x.1 := by rw [hx_c, map_neg]
      have h2x : (2 : O) • Iwasawa.isotypicProjector hcard ψ x.1 = 0 := by
        rw [two_smul]
        exact eq_neg_iff_add_eq_zero.mp h1
      have hmul := congrArg (((h2.unit⁻¹ : Oˣ) : O) • ·) h2x
      rw [smul_smul, cmClassFormula_inv_mul_unit h2, one_smul, smul_zero] at hmul
      exact hmul
    rw [heven0, zero_add]
    exact Finset.sum_coe_sort (cmClassFormulaOddCharsFinset G c O)
      (fun ψ ↦ Iwasawa.isotypicProjector hcard ψ x.1)

/-- **Exact minus-part cardinality factorization**:
`|M⁻| = ∏_{ψ ∈ Ĝ⁻} |M^ψ|` for any finite `O[G]`-module `M`. -/
theorem cmClassFormula_natCard_minusPart_eq_prod {G O M : Type*} [CommGroup G] [Fintype G]
    [CommRing O] [IsDomain O] [Fintype (G →* Oˣ)] [DecidableEq Oˣ]
    [AddCommGroup M] [Module O M] [DistribMulAction G M] [SMulCommClass G O M]
    (hcard : IsUnit (Nat.card G : O)) (h2 : IsUnit (2 : O)) {c : G} (hc2 : c ^ 2 = 1)
    (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1) :
    Nat.card (LinearMap.range (cmClassFormulaMinusProjector (M := M) h2 c)) =
      ∏ ψ ∈ cmClassFormulaOddCharsFinset G c O,
        Nat.card (LinearMap.range (Iwasawa.isotypicProjector (M := M) hcard ψ)) := by
  let e := cmClassFormulaMinusPartEquivPi (M := M) hcard h2 hc2 hdual_card hsep
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  exact Finset.prod_coe_sort (cmClassFormulaOddCharsFinset G c O)
    (fun ψ ↦ Nat.card (LinearMap.range (Iwasawa.isotypicProjector (M := M) hcard ψ)))

/-- Additivity of `padicValNat ℓ` on finite products of nonzero natural numbers. -/
theorem cmClassFormula_padicValNat_finset_prod {ι : Type*} (ℓ : ℕ) [Fact ℓ.Prime] (s : Finset ι)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat ℓ (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat ℓ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Nat.padicValNat_def]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : ∏ i ∈ s, f i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Nat.padicValNat_def, Nat.multiplicity_mul ha0 hs0, ← Nat.padicValNat_def,
      ← Nat.padicValNat_def, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- **Exact `ℓ`-adic valuation additivity across odd characters**:
`v_ℓ(|M⁻|) = ∑_{ψ ∈ Ĝ⁻} v_ℓ(|M^ψ|)` for any finite `O[G]`-module `M`. -/
theorem cmClassFormula_padicValNat_minusPart_eq_sum (ℓ : ℕ) [Fact ℓ.Prime] {G O M : Type*}
    [CommGroup G] [Fintype G] [CommRing O] [IsDomain O] [Fintype (G →* Oˣ)]
    [DecidableEq Oˣ] [AddCommGroup M] [Module O M] [DistribMulAction G M]
    [SMulCommClass G O M] [Finite M] (hcard : IsUnit (Nat.card G : O)) (h2 : IsUnit (2 : O))
    {c : G} (hc2 : c ^ 2 = 1) (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1) :
    padicValNat ℓ (Nat.card (LinearMap.range (cmClassFormulaMinusProjector (M := M) h2 c))) =
      ∑ ψ ∈ cmClassFormulaOddCharsFinset G c O,
        padicValNat ℓ
          (Nat.card (LinearMap.range (Iwasawa.isotypicProjector (M := M) hcard ψ))) := by
  rw [cmClassFormula_natCard_minusPart_eq_prod hcard h2 hc2 hdual_card hsep]
  exact cmClassFormula_padicValNat_finset_prod ℓ _ _ fun ψ _ ↦ Nat.card_pos.ne'

end AbelianCMCharacters

/-! ### 2. Hasse Unit Index, Roots-of-Unity Cancellation, and Minus-Part Class-Number Identity -/

section AnalyticClassNumberFormula

/-- **Hasse unit index `Q_E ∈ {1, 2}` is an exact `ℓ`-adic unit** for every odd prime `ℓ ≠ 2`
(in particular for every `ℓ ≥ 11`). -/
theorem cmClassFormula_isUnit_hasseIndex {ℓ Q : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (hQ : Q = 1 ∨ Q = 2) :
    IsUnit (Q : ℤ_[ℓ]) ∧ padicValNat ℓ Q = 0 := by
  have hnot2 : ¬ ℓ ∣ 2 := fun h ↦ hodd ((Nat.prime_two.eq_one_or_self_of_dvd ℓ h).resolve_left
    hℓ.out.ne_one)
  rcases hQ with rfl | rfl
  · exact ⟨by simp, by simp [Nat.padicValNat_def]⟩
  · refine ⟨PadicInt.isUnit_two hodd, ?_⟩
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hnot2

/-- **Root-of-unity factor `w_E` (or any integer coprime to `ℓ`) is an exact `ℓ`-adic unit** with
zero `ℓ`-adic valuation. -/
theorem cmClassFormula_isUnit_of_not_dvd {ℓ w : ℕ} [hℓ : Fact ℓ.Prime] (hw : ¬ ℓ ∣ w) :
    IsUnit (w : ℤ_[ℓ]) ∧ padicValNat ℓ w = 0 := by
  refine ⟨PadicInt.isUnit_natCast_of_coprime (hℓ.out.coprime_iff_not_dvd.mpr hw), ?_⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hw

/-- If `w ∣ M` and `ℓ ∤ M`, then `w` is an `ℓ`-adic unit with `v_ℓ(w) = 0`. -/
theorem cmClassFormula_isUnit_of_dvd_coprime {ℓ w M : ℕ} [Fact ℓ.Prime] (hwM : w ∣ M)
    (hM : ¬ ℓ ∣ M) :
    IsUnit (w : ℤ_[ℓ]) ∧ padicValNat ℓ w = 0 :=
  cmClassFormula_isUnit_of_not_dvd fun h ↦ hM (h.trans hwM)

/-- **Sinnott's `2^b` ramification defect has zero `ℓ`-adic valuation** for every odd prime `ℓ ≠ 2`
and every number of ramified primes `g`. -/
theorem cmClassFormula_padicValNat_sinnottTwoFactor {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (g : ℕ) :
    IsUnit ((PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex.sinnottTwoFactor
      g : ℕ) : ℤ_[ℓ]) ∧
      padicValNat ℓ
        (PaperLib.NumberTheory.Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex.sinnottTwoFactor
          g) = 0 := by
  have hcop :=
    Iwasawa.SinnottCyclotomicUnits.CircularUnitIndex.sinnottTwoFactor_coprime_odd_prime
      hℓ.out hodd g
  exact cmClassFormula_isUnit_of_not_dvd (hℓ.out.coprime_iff_not_dvd.mp hcop)

/-- **Minus-part analytic class-number valuation identity (integer factorization form)**: for any
odd prime `ℓ ≠ 2`, if `2^r * (∏_{ψ ∈ S} h ψ) * u₁ = Q * w * (∏_{ψ ∈ S} b ψ) * u₂` with
`Q ∈ {1, 2}`, `ℓ ∤ w`, `ℓ ∤ u₁`, `ℓ ∤ u₂`, and nonzero factors, then
`∑_{ψ ∈ S} v_ℓ(h ψ) = ∑_{ψ ∈ S} v_ℓ(b ψ)`. -/
theorem cmClassFormula_valuation_sum_eq_of_nat_prod {ι : Type*} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) (S : Finset ι) {r Q w u₁ u₂ : ℕ} {h b : ι → ℕ}
    (hQ : Q = 1 ∨ Q = 2) (hw : ¬ ℓ ∣ w) (hu₁ : ¬ ℓ ∣ u₁) (hu₂ : ¬ ℓ ∣ u₂)
    (hh0 : ∀ ψ ∈ S, h ψ ≠ 0) (hb0 : ∀ ψ ∈ S, b ψ ≠ 0)
    (heq : 2 ^ r * (∏ ψ ∈ S, h ψ) * u₁ = Q * w * (∏ ψ ∈ S, b ψ) * u₂) :
    ∑ ψ ∈ S, padicValNat ℓ (h ψ) = ∑ ψ ∈ S, padicValNat ℓ (b ψ) := by
  have h2_ne : 2 ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hQ_ne : Q ≠ 0 := by rcases hQ with rfl | rfl <;> norm_num
  have hw_ne : w ≠ 0 := fun h0 ↦ hw (h0 ▸ dvd_zero ℓ)
  have hu₁_ne : u₁ ≠ 0 := fun h0 ↦ hu₁ (h0 ▸ dvd_zero ℓ)
  have hu₂_ne : u₂ ≠ 0 := fun h0 ↦ hu₂ (h0 ▸ dvd_zero ℓ)
  have hph_ne : ∏ ψ ∈ S, h ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr hh0
  have hpb_ne : ∏ ψ ∈ S, b ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr hb0
  have hval := congrArg (padicValNat ℓ) heq
  rw [Nat.padicValNat_def, Nat.padicValNat_def,
    Nat.multiplicity_mul (mul_ne_zero h2_ne hph_ne) hu₁_ne,
    Nat.multiplicity_mul h2_ne hph_ne,
    Nat.multiplicity_mul (mul_ne_zero (mul_ne_zero hQ_ne hw_ne) hpb_ne) hu₂_ne,
    Nat.multiplicity_mul (mul_ne_zero hQ_ne hw_ne) hpb_ne,
    Nat.multiplicity_mul hQ_ne hw_ne,
    Nat.multiplicity_pow] at hval
  simp only [← Nat.padicValNat_def] at hval
  have h2val : padicValNat ℓ 2 = 0 := (cmClassFormula_isUnit_hasseIndex hodd (Or.inr rfl)).2
  have hQval : padicValNat ℓ Q = 0 := (cmClassFormula_isUnit_hasseIndex hodd hQ).2
  have hwval : padicValNat ℓ w = 0 := (cmClassFormula_isUnit_of_not_dvd hw).2
  have hu₁val : padicValNat ℓ u₁ = 0 := (cmClassFormula_isUnit_of_not_dvd hu₁).2
  have hu₂val : padicValNat ℓ u₂ = 0 := (cmClassFormula_isUnit_of_not_dvd hu₂).2
  rw [h2val, hQval, hwval, hu₁val, hu₂val, mul_zero, zero_add, add_zero, zero_add, zero_add,
    add_zero, cmClassFormula_padicValNat_finset_prod ℓ S h hh0,
    cmClassFormula_padicValNat_finset_prod ℓ S b hb0] at hval
  exact hval

/-- **Minus-part analytic class-number / Bernoulli valuation identity on finite `O[G]`-modules**:
when `#Cl(E_n)^-[ℓ] = ∏_{ψ ∈ Ĝ⁻} ℓ^{v_ℓ(B_{1, ψ_n})}` up to the Hasse unit index `Q_n ∈ {1, 2}`,
root-of-unity factor `w_n` (`ℓ ∤ w_n`), and `2^r`, the total `ℓ`-adic valuation satisfies
`∑_{ψ ∈ Ĝ⁻} v_ℓ(#Cl(E_n)^ψ) = ∑_{ψ ∈ Ĝ⁻} v_ℓ(B_{1, ψ_n})` at every layer `n ≥ 0`. -/
theorem cmClassFormula_valuation_sum_eq {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {G O : Type*} [CommGroup G] [Fintype G] [CommRing O] [IsDomain O] [Fintype (G →* Oˣ)]
    [DecidableEq Oˣ] (hcard : IsUnit (Nat.card G : O)) (h2 : IsUnit (2 : O))
    {c : G} (hc2 : c ^ 2 = 1) (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1)
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module O (M n)]
    [∀ n, DistribMulAction G (M n)] [∀ n, SMulCommClass G O (M n)] [∀ n, Finite (M n)]
    {r Q w u₁ u₂ : ℕ → ℕ} {vB : ℕ → (G →* Oˣ) → ℕ}
    (hQ : ∀ n, Q n = 1 ∨ Q n = 2) (hw : ∀ n, ¬ ℓ ∣ w n)
    (hu₁ : ∀ n, ¬ ℓ ∣ u₁ n) (hu₂ : ∀ n, ¬ ℓ ∣ u₂ n)
    (hACF : ∀ n,
      2 ^ r n * Nat.card (LinearMap.range (cmClassFormulaMinusProjector (M := M n) h2 c)) *
        u₁ n =
      Q n * w n * (∏ ψ ∈ cmClassFormulaOddCharsFinset G c O, ℓ ^ vB n ψ) * u₂ n) (n : ℕ) :
    ∑ ψ ∈ cmClassFormulaOddCharsFinset G c O,
        padicValNat ℓ
          (Nat.card (LinearMap.range (Iwasawa.isotypicProjector (M := M n) hcard ψ))) =
      ∑ ψ ∈ cmClassFormulaOddCharsFinset G c O, vB n ψ := by
  have hprod := cmClassFormula_natCard_minusPart_eq_prod (M := M n) hcard h2 hc2 hdual_card hsep
  have heq := hACF n
  rw [hprod] at heq
  have hsum := cmClassFormula_valuation_sum_eq_of_nat_prod (ℓ := ℓ) hodd
    (cmClassFormulaOddCharsFinset G c O) (hQ n) (hw n) (hu₁ n) (hu₂ n)
    (fun ψ _ ↦ Nat.card_pos.ne') (fun ψ _ ↦ pow_ne_zero _ hℓ.out.ne_zero) heq
  refine hsum.trans (Finset.sum_congr rfl fun ψ _ ↦ ?_)
  rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]

end AnalyticClassNumberFormula

/-! ### 3. Global $\sum \lambda$-Equality and Per-Character Main Conjecture Rigidity -/

section GlobalLambdaEquality

/-- **Unconditional asymptotic extraction of global `∑ μ`, `∑ λ`, `∑ ν`**: if two character-indexed
layer-valuation families satisfy `∑_{ψ ∈ S} v_alg n ψ = ∑_{ψ ∈ S} v_an n ψ` for all `n ≥ N₀` and
each branch obeys an asymptotic Iwasawa growth law `μ_ψ ℓ^n + λ_ψ n + ν_ψ`, then the global sums
of `μ`, `λ`, and `ν` are equal. -/
theorem sinnottSum_eq_mu_lambda_of_layer_valuation_sum {ι : Type*} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : Finset ι) {v_alg v_an : ℕ → ι → ℕ} {μ_alg μ_an l_alg l_an ν_alg ν_an : ι → ℤ}
    (halg : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (v_alg n ψ : ℤ) = μ_alg ψ * (ℓ : ℤ) ^ n + l_alg ψ * (n : ℤ) + ν_alg ψ)
    (han : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (v_an n ψ : ℤ) = μ_an ψ * (ℓ : ℤ) ^ n + l_an ψ * (n : ℤ) + ν_an ψ)
    {N₀ : ℕ} (hsum_eq : ∀ n ≥ N₀, ∑ ψ ∈ S, v_alg n ψ = ∑ ψ ∈ S, v_an n ψ) :
    (∑ ψ ∈ S, μ_alg ψ = ∑ ψ ∈ S, μ_an ψ) ∧
      (∑ ψ ∈ S, l_alg ψ = ∑ ψ ∈ S, l_an ψ) ∧
      (∑ ψ ∈ S, ν_alg ψ = ∑ ψ ∈ S, ν_an ψ) := by
  classical
  have hbound : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (v_alg n ψ : ℤ) = μ_alg ψ * (ℓ : ℤ) ^ n + l_alg ψ * (n : ℤ) + ν_alg ψ ∧
      (v_an n ψ : ℤ) = μ_an ψ * (ℓ : ℤ) ^ n + l_an ψ * (n : ℤ) + ν_an ψ := fun ψ hψ ↦ by
    obtain ⟨N₁, hN₁⟩ := halg ψ hψ
    obtain ⟨N₂, hN₂⟩ := han ψ hψ
    exact ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ n ((le_max_left _ _).trans hn),
      hN₂ n ((le_max_right _ _).trans hn)⟩⟩
  choose N_of hN_of using fun ψ : {ψ : ι // ψ ∈ S} ↦ hbound ψ.1 ψ.2
  let N_max : ℕ := max N₀ (Finset.univ.sup N_of)
  refine Iwasawa.eq_of_forall_ge_pow_mul_add_mul_add_eq hℓ (N := N_max) fun n hn ↦ ?_
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hcast_eq : (∑ ψ ∈ S, (v_alg n ψ : ℤ)) = ∑ ψ ∈ S, (v_an n ψ : ℤ) := by
    exact_mod_cast hsum_eq n hn0
  have hlhs : ∑ ψ ∈ S, (v_alg n ψ : ℤ) =
      (∑ ψ ∈ S, μ_alg ψ) * (ℓ : ℤ) ^ n + (∑ ψ ∈ S, l_alg ψ) * (n : ℤ) + ∑ ψ ∈ S, ν_alg ψ := by
    have hcongr : ∑ ψ ∈ S, (v_alg n ψ : ℤ) =
        ∑ ψ ∈ S, (μ_alg ψ * (ℓ : ℤ) ^ n + l_alg ψ * (n : ℤ) + ν_alg ψ) := by
      refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
      have hle : N_of ⟨ψ, hψ⟩ ≤ n :=
        (Finset.le_sup (f := N_of) (Finset.mem_univ ⟨ψ, hψ⟩)).trans ((le_max_right _ _).trans hn)
      exact (hN_of ⟨ψ, hψ⟩ n hle).1
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  have hrhs : ∑ ψ ∈ S, (v_an n ψ : ℤ) =
      (∑ ψ ∈ S, μ_an ψ) * (ℓ : ℤ) ^ n + (∑ ψ ∈ S, l_an ψ) * (n : ℤ) + ∑ ψ ∈ S, ν_an ψ := by
    have hcongr : ∑ ψ ∈ S, (v_an n ψ : ℤ) =
        ∑ ψ ∈ S, (μ_an ψ * (ℓ : ℤ) ^ n + l_an ψ * (n : ℤ) + ν_an ψ) := by
      refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
      have hle : N_of ⟨ψ, hψ⟩ ≤ n :=
        (Finset.le_sup (f := N_of) (Finset.mem_univ ⟨ψ, hψ⟩)).trans ((le_max_right _ _).trans hn)
      exact (hN_of ⟨ψ, hψ⟩ n hle).2
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
  rw [← hlhs, ← hrhs]
  exact hcast_eq

/-- When the analytic `μ`-invariants vanish (`μ_an ψ = 0`, Ferrero–Washington) and `μ_alg ψ : ℕ`,
global layer-valuation equality forces EVERY algebraic `μ_alg ψ = 0` AND global
`∑_{ψ ∈ S} l_alg ψ = ∑_{ψ ∈ S} l_an ψ`. -/
theorem sinnottSum_mu_zero_and_lambda_sum_eq_of_analytic_mu_zero {ι : Type*} {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (S : Finset ι) {v_alg v_an : ℕ → ι → ℕ} {μ_alg l_alg l_an : ι → ℕ} {ν_alg ν_an : ι → ℤ}
    (halg : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (v_alg n ψ : ℤ) = (μ_alg ψ : ℤ) * (ℓ : ℤ) ^ n + (l_alg ψ : ℤ) * (n : ℤ) + ν_alg ψ)
    (han : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (v_an n ψ : ℤ) = (l_an ψ : ℤ) * (n : ℤ) + ν_an ψ)
    {N₀ : ℕ} (hsum_eq : ∀ n ≥ N₀, ∑ ψ ∈ S, v_alg n ψ = ∑ ψ ∈ S, v_an n ψ) :
    (∀ ψ ∈ S, μ_alg ψ = 0) ∧ (∑ ψ ∈ S, l_alg ψ = ∑ ψ ∈ S, l_an ψ) := by
  have han' : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (v_an n ψ : ℤ) = (0 : ℤ) * (ℓ : ℤ) ^ n + (l_an ψ : ℤ) * (n : ℤ) + ν_an ψ := fun ψ hψ ↦ by
    obtain ⟨N, hN⟩ := han ψ hψ
    exact ⟨N, fun n hn ↦ by simpa using hN n hn⟩
  obtain ⟨hμZ, hlZ, -⟩ := sinnottSum_eq_mu_lambda_of_layer_valuation_sum hℓ S halg han' hsum_eq
  have hμ0 : ∑ ψ ∈ S, μ_alg ψ = 0 := by
    have h1 : ((∑ ψ ∈ S, μ_alg ψ : ℕ) : ℤ) = 0 := by simpa using hμZ
    exact Nat.cast_eq_zero.mp h1
  have hl : ∑ ψ ∈ S, l_alg ψ = ∑ ψ ∈ S, l_an ψ := by
    exact_mod_cast hlZ
  exact ⟨fun ψ hψ ↦ (Finset.sum_eq_zero_iff.mp hμ0) ψ hψ, hl⟩

/-- **Iwasawa module-tower global `∑ λ`-equality**: for a family of finitely generated
`ℤ_[ℓ]⟦X⟧`-modules `X_∞ ψ` (`ψ ∈ S`) with finite level-`n` coinvariants
`X_∞ ψ / ω_{ℓ, n} X_∞ ψ` whose total `ℓ`-adic valuation matches an analytic `μ = 0` growth sum
`∑_{ψ ∈ S} (λ_an ψ * n + c_ψ)` for all `n ≥ N₀`, every `X_∞ ψ` is `ℤ_[ℓ]⟦X⟧`-torsion with
`μ(X_∞ ψ) = 0` AND `∑_{ψ ∈ S} λ(X_∞ ψ) = ∑_{ψ ∈ S} λ_an ψ`. -/
theorem sinnottSum_module_tower_global_lambda_eq {ι : Type*} {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (S : Finset ι) {X : ι → Type*} [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module ℤ_[ℓ]⟦X⟧ (X ψ)]
    [∀ ψ, Module.Finite ℤ_[ℓ]⟦X⟧ (X ψ)]
    (hfin : ∀ ψ ∈ S, ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (X ψ)))
    {v_an : ℕ → ι → ℕ} {l_an : ι → ℕ} {ν_an : ι → ℤ}
    (han : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (v_an n ψ : ℤ) = (l_an ψ : ℤ) * (n : ℤ) + ν_an ψ)
    {N₀ : ℕ}
    (hsum_eq : ∀ n ≥ N₀,
      ∑ ψ ∈ S, padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (X ψ))) =
        ∑ ψ ∈ S, v_an n ψ) :
    (∀ ψ ∈ S, Module.IsTorsion ℤ_[ℓ]⟦X⟧ (X ψ)) ∧
      (∀ ψ ∈ S, TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (X ψ) = 0) ∧
      (∑ ψ ∈ S, TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (X ψ) = ∑ ψ ∈ S, l_an ψ) := by
  classical
  have hgrow : ∀ ψ ∈ S,
      Module.IsTorsion ℤ_[ℓ]⟦X⟧ (X ψ) ∧
      ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (X ψ))) : ℤ) =
          (TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (X ψ) : ℤ) * (ℓ : ℤ) ^ n +
            (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (X ψ) : ℤ) * (n : ℤ) + ν := fun ψ hψ ↦ by
    obtain ⟨htors, N, ν, hN⟩ :=
      Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries_padicInt ℓ (hfin ψ hψ)
    exact ⟨htors, N, ν, fun n hn ↦ (hN n hn).2⟩
  let ν_alg : ι → ℤ := fun ψ ↦
    if hψ : ψ ∈ S then (hgrow ψ hψ).2.choose_spec.choose else 0
  have halg : ∀ ψ ∈ S, ∃ N : ℕ, ∀ n ≥ N,
      (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (X ψ))) : ℤ) =
        (TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (X ψ) : ℤ) * (ℓ : ℤ) ^ n +
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (X ψ) : ℤ) * (n : ℤ) + ν_alg ψ := fun ψ hψ ↦ by
    refine ⟨(hgrow ψ hψ).2.choose, fun n hn ↦ ?_⟩
    have hspec := (hgrow ψ hψ).2.choose_spec.choose_spec n hn
    simpa only [ν_alg, dite_eq_left hψ] using hspec
  obtain ⟨hμ0, hlam_eq⟩ := sinnottSum_mu_zero_and_lambda_sum_eq_of_analytic_mu_zero hℓ.out.two_le S
    halg han hsum_eq
  exact ⟨fun ψ hψ ↦ (hgrow ψ hψ).1, hμ0, hlam_eq⟩

/-- **Ferrero–Washington `μ = 0` bridge**: unconditional vanishing of `seriesMu` and
`PowerSeries.muInvariant` for the Stickelberger Iwasawa series of
`Iwasawa.DigitMuVanishing.Summary`. -/
theorem sinnottSum_ferrero_washington_mu_zero_bridge {ℓ : ℕ} [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    {d : ℕ} [NeZero d] (hd : d.Coprime ℓ) {χ : MulChar (ZMod (d * ℓ)) ℤ_[ℓ]}
    (hodd_χ : χ (-1 : ZMod (d * ℓ)) = -1)
    (hχd : Iwasawa.DigitMuVanishing.charModD hd χ ≠ 1) :
    let hp : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
    (Iwasawa.DigitMuVanishing.unregStickelbergerSeries hodd hd hp hχd).muInvariant = 0 ∧
      TauCeti.Iwasawa.seriesMu ℤ_[ℓ]
        (Iwasawa.DigitMuVanishing.unregStickelbergerSeries hodd hd hp hχd) = 0 := by
  dsimp only
  let hp : (ℓ : ℤ_[ℓ]) ∈ maximalIdeal ℤ_[ℓ] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
  have hμ :=
    Iwasawa.DigitMuVanishing.muInvariant_unregStickelbergerSeries_eq_zero hodd hd hp hodd_χ hχd
  refine ⟨hμ, ?_⟩
  rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant, hμ, ENat.toNat_zero]

/-- **Termwise sum rigidity (`≤` direction)**: if `a ψ ≤ b ψ` for all `ψ ∈ S` and
`∑_{ψ ∈ S} a ψ = ∑_{ψ ∈ S} b ψ`, then `a ψ = b ψ` for every `ψ ∈ S`. -/
theorem sinnottSum_eq_of_le_of_sum_eq {ι : Type*} (S : Finset ι) {a b : ι → ℕ}
    (hle : ∀ ψ ∈ S, a ψ ≤ b ψ) (hsum : ∑ ψ ∈ S, a ψ = ∑ ψ ∈ S, b ψ) :
    ∀ ψ ∈ S, a ψ = b ψ := by
  classical
  intro ψ hψ
  by_contra hne
  have hlt : a ψ < b ψ := lt_of_le_of_ne (hle ψ hψ) hne
  have hstrict : ∑ φ ∈ S, a φ < ∑ φ ∈ S, b φ :=
    Finset.sum_lt_sum hle ⟨ψ, hψ, hlt⟩
  exact hstrict.ne hsum

/-- **Termwise sum rigidity (`≥` direction)**: if `b ψ ≤ a ψ` for all `ψ ∈ S` and
`∑_{ψ ∈ S} a ψ = ∑_{ψ ∈ S} b ψ`, then `a ψ = b ψ` for every `ψ ∈ S`. -/
theorem sinnottSum_eq_of_ge_of_sum_eq {ι : Type*} (S : Finset ι) {a b : ι → ℕ}
    (hge : ∀ ψ ∈ S, b ψ ≤ a ψ) (hsum : ∑ ψ ∈ S, a ψ = ∑ ψ ∈ S, b ψ) :
    ∀ ψ ∈ S, a ψ = b ψ :=
  fun ψ hψ ↦ (sinnottSum_eq_of_le_of_sum_eq S hge hsum.symm ψ hψ).symm

private lemma sinnottSum_exists_charGen {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup M] [Module O⟦X⟧ M] (hTors : Module.IsTorsion O⟦X⟧ M) :
    ∃ g : O⟦X⟧, g ≠ 0 ∧ TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {g} ∧
      TauCeti.Iwasawa.seriesMu O g = TauCeti.Iwasawa.muInvariant O M ∧
      TauCeti.Iwasawa.seriesLambda O g = TauCeti.Iwasawa.lambdaInvariant O M := by
  have _ : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := O⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hspan := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hTors
  let g : O⟦X⟧ := PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) *
    (TauCeti.Iwasawa.charPoly O M : O⟦X⟧)
  have hP_ne : (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) ≠ 0 := by
    rw [ne_eq, Polynomial.coe_eq_zero_iff]
    exact (TauCeti.Iwasawa.monic_charPoly (O := O) (M := M)).ne_zero
  have hC_ne : PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ PowerSeries.C_injective]
    exact pow_ne_zero _ hϖ.ne_zero
  have hg0 : g ≠ 0 := mul_ne_zero hC_ne hP_ne
  have hCpow : PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O M) =
      (PowerSeries.C ϖ : O⟦X⟧) ^ TauCeti.Iwasawa.muInvariant O M := map_pow _ _ _
  have hWF : ((TauCeti.Iwasawa.charPoly O M : O⟦X⟧) * 1).IsWeierstrassFactorization
      (TauCeti.Iwasawa.charPoly O M) 1 :=
    ⟨TauCeti.Iwasawa.isDistinguishedAt_charPoly, isUnit_one, rfl⟩
  have hμg : TauCeti.Iwasawa.seriesMu O g = TauCeti.Iwasawa.muInvariant O M := by
    have hP_mu : TauCeti.Iwasawa.seriesMu O (TauCeti.Iwasawa.charPoly O M : O⟦X⟧) = 0 := by
      rw [TauCeti.Iwasawa.seriesMu_eq_toNat_powerSeries_muInvariant]
      have hμ0 := hWF.muInvariant_eq_zero
      rw [mul_one] at hμ0
      rw [hμ0, ENat.toNat_zero]
    dsimp only [g]
    rw [TauCeti.Iwasawa.seriesMu_mul hC_ne hP_ne, hCpow,
      TauCeti.Iwasawa.seriesMu_C_pow hϖ, hP_mu, add_zero]
  have hlamg : TauCeti.Iwasawa.seriesLambda O g = TauCeti.Iwasawa.lambdaInvariant O M := by
    have hdeg := hWF.natDegree_eq_lambdaInvariant
    rw [mul_one] at hdeg
    dsimp only [g]
    rw [TauCeti.Iwasawa.seriesLambda_mul hC_ne hP_ne, hCpow,
      TauCeti.Iwasawa.seriesLambda_C_pow hϖ, zero_add,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant, ← hdeg,
      ← TauCeti.Iwasawa.lambdaInvariant_def]
  exact ⟨g, hg0, hspan, hμg, hlamg⟩

/-- **Per-character characteristic-ideal equality upgrade (`charIdeal ≤ (f_ψ)` direction)**:
over a complete DVR `O`, pairing characterwise divisibility `charIdeal (X_∞^ψ) ≤ Ideal.span {f_ψ}`
with `μ`-vanishing and global `∑ λ`-equality forces exact per-character equality
`λ(X_∞^ψ) = λ(f_ψ)` AND `charIdeal (X_∞^ψ) = Ideal.span {f_ψ}` for every `ψ ∈ S`. -/
theorem sinnottSum_charIdeal_eq_forall_of_le_and_sum_lambda {ι O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (S : Finset ι)
    {X : ι → Type*} [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module O⟦X⟧ (X ψ)]
    (hTors : ∀ ψ ∈ S, Module.IsTorsion O⟦X⟧ (X ψ))
    {f : ι → O⟦X⟧}
    (hle : ∀ ψ ∈ S, TauCeti.Iwasawa.charIdeal O⟦X⟧ (X ψ) ≤ Ideal.span {f ψ})
    (hμX : ∀ ψ ∈ S, TauCeti.Iwasawa.muInvariant O (X ψ) = 0)
    (hμf : ∀ ψ ∈ S, TauCeti.Iwasawa.seriesMu O (f ψ) = 0)
    (hsumLam : ∑ ψ ∈ S, TauCeti.Iwasawa.lambdaInvariant O (X ψ) =
      ∑ ψ ∈ S, TauCeti.Iwasawa.seriesLambda O (f ψ)) :
    ∀ ψ ∈ S,
      TauCeti.Iwasawa.lambdaInvariant O (X ψ) = TauCeti.Iwasawa.seriesLambda O (f ψ) ∧
        TauCeti.Iwasawa.charIdeal O⟦X⟧ (X ψ) = Ideal.span {f ψ} := by
  have hge_lam : ∀ ψ ∈ S, TauCeti.Iwasawa.seriesLambda O (f ψ) ≤
      TauCeti.Iwasawa.lambdaInvariant O (X ψ) := fun ψ hψ ↦ by
    obtain ⟨g, hg0, hspan, -, hlamg⟩ := sinnottSum_exists_charGen (hTors ψ hψ)
    have hdvd : f ψ ∣ g := Ideal.span_singleton_le_span_singleton.mp (hspan ▸ hle ψ hψ)
    rw [← hlamg]
    exact TauCeti.Iwasawa.seriesLambda_le_of_dvd hdvd hg0
  have hlam_eq : ∀ ψ ∈ S, TauCeti.Iwasawa.lambdaInvariant O (X ψ) =
      TauCeti.Iwasawa.seriesLambda O (f ψ) :=
    sinnottSum_eq_of_ge_of_sum_eq S hge_lam hsumLam
  intro ψ hψ
  refine ⟨hlam_eq ψ hψ, ?_⟩
  obtain ⟨g, hg0, hspan, hμg, hlamg⟩ := sinnottSum_exists_charGen (hTors ψ hψ)
  rw [hspan]
  have hle' : Ideal.span {g} ≤ Ideal.span {f ψ} := hspan ▸ hle ψ hψ
  exact (TauCeti.Iwasawa.span_eq_of_le_of_seriesMu_eq_of_seriesLambda_eq hle' hg0
    (by rw [hμf ψ hψ, hμg, hμX ψ hψ]) (by rw [hlamg, hlam_eq ψ hψ])).symm

/-- **Per-character characteristic-ideal equality upgrade (`(f_ψ) ≤ charIdeal` direction)**:
symmetric version when Euler-system divisibility gives `Ideal.span {f_ψ} ≤ charIdeal (X_∞^ψ)`
(`char(X_∞^ψ) ∣ f_ψ`, hence `λ(X_∞^ψ) ≤ λ(f_ψ)`). -/
theorem sinnottSum_charIdeal_eq_forall_of_ge_and_sum_lambda {ι O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] (S : Finset ι)
    {X : ι → Type*} [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module O⟦X⟧ (X ψ)]
    (hTors : ∀ ψ ∈ S, Module.IsTorsion O⟦X⟧ (X ψ))
    {f : ι → O⟦X⟧} (hf0 : ∀ ψ ∈ S, f ψ ≠ 0)
    (hge : ∀ ψ ∈ S, Ideal.span {f ψ} ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ (X ψ))
    (hμX : ∀ ψ ∈ S, TauCeti.Iwasawa.muInvariant O (X ψ) = 0)
    (hμf : ∀ ψ ∈ S, TauCeti.Iwasawa.seriesMu O (f ψ) = 0)
    (hsumLam : ∑ ψ ∈ S, TauCeti.Iwasawa.lambdaInvariant O (X ψ) =
      ∑ ψ ∈ S, TauCeti.Iwasawa.seriesLambda O (f ψ)) :
    ∀ ψ ∈ S,
      TauCeti.Iwasawa.lambdaInvariant O (X ψ) = TauCeti.Iwasawa.seriesLambda O (f ψ) ∧
        TauCeti.Iwasawa.charIdeal O⟦X⟧ (X ψ) = Ideal.span {f ψ} := by
  have hle_lam : ∀ ψ ∈ S, TauCeti.Iwasawa.lambdaInvariant O (X ψ) ≤
      TauCeti.Iwasawa.seriesLambda O (f ψ) := fun ψ hψ ↦ by
    obtain ⟨g, -, hspan, -, hlamg⟩ := sinnottSum_exists_charGen (hTors ψ hψ)
    have hdvd : g ∣ f ψ := Ideal.span_singleton_le_span_singleton.mp (hspan ▸ hge ψ hψ)
    rw [← hlamg]
    exact TauCeti.Iwasawa.seriesLambda_le_of_dvd hdvd (hf0 ψ hψ)
  have hlam_eq : ∀ ψ ∈ S, TauCeti.Iwasawa.lambdaInvariant O (X ψ) =
      TauCeti.Iwasawa.seriesLambda O (f ψ) :=
    sinnottSum_eq_of_le_of_sum_eq S hle_lam hsumLam
  intro ψ hψ
  refine ⟨hlam_eq ψ hψ, ?_⟩
  obtain ⟨g, -, hspan, hμg, hlamg⟩ := sinnottSum_exists_charGen (hTors ψ hψ)
  rw [hspan]
  have hge' : Ideal.span {f ψ} ≤ Ideal.span {g} := hspan ▸ hge ψ hψ
  exact TauCeti.Iwasawa.span_eq_of_le_of_seriesMu_eq_of_seriesLambda_eq hge' (hf0 ψ hψ)
    (by rw [hμg, hμX ψ hψ, hμf ψ hψ]) (by rw [hlamg, hlam_eq ψ hψ])

/-- **Strict finiteness and non-top `Module.length` certification** (precluding any
`ENat.toNat ⊤ = 0` loophole): when `charIdeal O⟦X⟧ M = Ideal.span {f}` and
`f(u⁻¹ - 1) ≠ 0`, both the twisted torsion submodule and twisted coinvariant quotient are
strictly `Finite` AND have `Module.length O < ⊤`. -/
theorem sinnottSum_certified_finite_length_of_charIdeal_eq {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hM : Module.IsTorsion O⟦X⟧ M) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (u : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.principalUnits O)
    (hne : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal
      (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.coe_sub_one_mem_maximalIdeal u⁻¹) f ≠ 0) :
    Finite (Submodule.torsionBy O⟦X⟧ M
        (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries ((u : Oˣ) : O))) ∧
      Finite (QuotSMulTop
        (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries ((u : Oˣ) : O)) M) ∧
      Module.length O (Submodule.torsionBy O⟦X⟧ M
        (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries ((u : Oˣ) : O))) < ⊤ ∧
      Module.length O (QuotSMulTop
        (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries ((u : Oˣ) : O)) M) < ⊤ := by
  obtain ⟨hfin_t, hfin_q⟩ :=
    PaperLib.Iwasawa.LambdaTorsionFiniteness.finite_twisted_coinvariants_at_one u hM hchar hne
  have hne1 : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal
      (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.coe_sub_one_mem_maximalIdeal (u ^ (-1 : ℤ)))
      f ≠ 0 := by
    rwa [PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal_congr (by simp) _
      (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.coe_sub_one_mem_maximalIdeal u⁻¹) f]
  have htfae :=
    PaperLib.Iwasawa.LambdaTorsionFiniteness.tfae_twisted_eulerChar_length u 1 hM hchar
  have hlt_t1 := (htfae.out 1 3).mp hne1
  have hlt_q1 := (htfae.out 1 4).mp hne1
  rw [zpow_one] at hlt_t1 hlt_q1
  exact ⟨hfin_t, hfin_q, lt_top_iff_ne_top.mpr hlt_t1, lt_top_iff_ne_top.mpr hlt_q1⟩

/-- **Headline Abelian CM Main Conjecture Equality Step**: combining the minus-part analytic
class-number formula (with Hasse index `Q_n ∈ {1, 2}` and `ℓ`-coprime `w_n`), Iwasawa's
asymptotic growth formula for `X_∞^ψ`, analytic `μ(f_ψ) = 0`, and characterwise divisibility
`Ideal.span {f_ψ} ≤ charIdeal (X_∞^ψ)` forces exact per-character `μ = 0`,
`λ(X_∞^ψ) = λ(f_ψ)`, and `charIdeal (X_∞^ψ) = Ideal.span {f_ψ}` for EVERY odd character
`ψ ∈ Ĝ⁻`. -/
theorem sinnottSum_abelianCM_mainConjecture_equality_step {ℓ : ℕ} [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) {G O : Type*} [CommGroup G] [Fintype G] [CommRing O] [IsDomain O]
    [Fintype (G →* Oˣ)] [DecidableEq Oˣ]
    (hcard : IsUnit (Nat.card G : O)) (h2 : IsUnit (2 : O))
    {c : G} (hc2 : c ^ 2 = 1) (hdual_card : Fintype.card (G →* Oˣ) = Fintype.card G)
    (hsep : ∀ g : G, g ≠ 1 → ∃ ψ : G →* Oˣ, ψ g ≠ 1)
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module O (M n)]
    [∀ n, DistribMulAction G (M n)] [∀ n, SMulCommClass G O (M n)] [∀ n, Finite (M n)]
    {X : (G →* Oˣ) → Type*} [∀ ψ, AddCommGroup (X ψ)] [∀ ψ, Module ℤ_[ℓ]⟦X⟧ (X ψ)]
    [∀ ψ, Module.Finite ℤ_[ℓ]⟦X⟧ (X ψ)]
    (hfinX : ∀ ψ ∈ cmClassFormulaOddCharsFinset G c O, ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (X ψ)))
    (hlayer_match : ∀ ψ ∈ cmClassFormulaOddCharsFinset G c O, ∀ n : ℕ,
      padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (X ψ))) =
        padicValNat ℓ
          (Nat.card (LinearMap.range (Iwasawa.isotypicProjector (M := M n) hcard ψ))))
    {r Q w u₁ u₂ : ℕ → ℕ} {vB : ℕ → (G →* Oˣ) → ℕ} {cB : (G →* Oˣ) → ℤ}
    {f : (G →* Oˣ) → ℤ_[ℓ]⟦X⟧}
    (hQ : ∀ n, Q n = 1 ∨ Q n = 2) (hw : ∀ n, ¬ ℓ ∣ w n)
    (hu₁ : ∀ n, ¬ ℓ ∣ u₁ n) (hu₂ : ∀ n, ¬ ℓ ∣ u₂ n)
    (hACF : ∀ n,
      2 ^ r n * Nat.card (LinearMap.range (cmClassFormulaMinusProjector (M := M n) h2 c)) *
        u₁ n =
      Q n * w n * (∏ ψ ∈ cmClassFormulaOddCharsFinset G c O, ℓ ^ vB n ψ) * u₂ n)
    (hf0 : ∀ ψ ∈ cmClassFormulaOddCharsFinset G c O, f ψ ≠ 0)
    (hμf : ∀ ψ ∈ cmClassFormulaOddCharsFinset G c O, TauCeti.Iwasawa.seriesMu ℤ_[ℓ] (f ψ) = 0)
    (hvB_growth : ∀ ψ ∈ cmClassFormulaOddCharsFinset G c O, ∃ N : ℕ, ∀ n ≥ N,
      (vB n ψ : ℤ) = (TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] (f ψ) : ℤ) * (n : ℤ) + cB ψ)
    (hdiv : ∀ ψ ∈ cmClassFormulaOddCharsFinset G c O,
      Ideal.span {f ψ} ≤ TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ (X ψ)) :
    ∀ ψ ∈ cmClassFormulaOddCharsFinset G c O,
      TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (X ψ) = 0 ∧
        TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (X ψ) = TauCeti.Iwasawa.seriesLambda ℤ_[ℓ] (f ψ) ∧
        TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ (X ψ) = Ideal.span {f ψ} := by
  let S := cmClassFormulaOddCharsFinset G c O
  have hsum_layer : ∀ n ≥ 0,
      ∑ ψ ∈ S, padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (X ψ))) =
        ∑ ψ ∈ S, vB n ψ := fun n _ ↦ by
    rw [Finset.sum_congr rfl fun ψ hψ ↦ hlayer_match ψ hψ n]
    exact cmClassFormula_valuation_sum_eq hodd hcard h2 hc2 hdual_card hsep hQ hw hu₁ hu₂ hACF n
  obtain ⟨hTors, hμX, hsumLam⟩ :=
    sinnottSum_module_tower_global_lambda_eq S hfinX hvB_growth hsum_layer
  have hchar := sinnottSum_charIdeal_eq_forall_of_ge_and_sum_lambda S hTors hf0 hdiv hμX hμf hsumLam
  exact fun ψ hψ ↦ ⟨hμX ψ hψ, (hchar ψ hψ).1, (hchar ψ hψ).2⟩

end GlobalLambdaEquality

/-! ### 4. Ground Realizations (`G = ZMod 4`, `ℓ = 11`) and Sharpness (`ℓ = 2`) -/

section GroundAndSharpness

private theorem cmClassFormula_sq_add_sq_eq_zero_padicInt {p : ℕ} [Fact p.Prime]
    (hmod_p : ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) :
    ∀ a b : ℤ_[p], a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  have hunit_toZMod : ∀ u : ℤ_[p]ˣ, PadicInt.toZMod (u : ℤ_[p]) ≠ 0 := fun u h0 ↦ by
    have hmem : (u : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
      rw [← PadicInt.ker_toZMod, RingHom.mem_ker]; exact h0
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmem) u.isUnit
  by_contra hne
  have hnotboth : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    exact hne h
  have hmin : ∃ k : ℕ, ∃ a' b' : ℤ_[p],
      a = (p : ℤ_[p]) ^ k * a' ∧ b = (p : ℤ_[p]) ^ k * b' ∧
      (PadicInt.toZMod a' ≠ 0 ∨ PadicInt.toZMod b' ≠ 0) := by
    rcases eq_or_ne a 0 with rfl | ha0
    · have hb0 : b ≠ 0 := hnotboth.resolve_left (not_not.mpr rfl)
      refine ⟨b.valuation, 0, (PadicInt.unitCoeff hb0 : ℤ_[p]), by simp,
        by simpa [mul_comm] using PadicInt.unitCoeff_spec hb0, Or.inr (hunit_toZMod _)⟩
    · rcases eq_or_ne b 0 with rfl | hb0
      · refine ⟨a.valuation, (PadicInt.unitCoeff ha0 : ℤ_[p]), 0,
          by simpa [mul_comm] using PadicInt.unitCoeff_spec ha0, by simp, Or.inl (hunit_toZMod _)⟩
      · rcases le_total a.valuation b.valuation with hle | hle
        · refine ⟨a.valuation, (PadicInt.unitCoeff ha0 : ℤ_[p]),
            (p : ℤ_[p]) ^ (b.valuation - a.valuation) * (PadicInt.unitCoeff hb0 : ℤ_[p]),
            by simpa [mul_comm] using PadicInt.unitCoeff_spec ha0, ?_, Or.inl (hunit_toZMod _)⟩
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, mul_comm]
          exact PadicInt.unitCoeff_spec hb0
        · refine ⟨b.valuation,
            (p : ℤ_[p]) ^ (a.valuation - b.valuation) * (PadicInt.unitCoeff ha0 : ℤ_[p]),
            (PadicInt.unitCoeff hb0 : ℤ_[p]), ?_,
            by simpa [mul_comm] using PadicInt.unitCoeff_spec hb0, Or.inr (hunit_toZMod _)⟩
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle, mul_comm]
          exact PadicInt.unitCoeff_spec ha0
  obtain ⟨k, a', b', rfl, rfl, hnz⟩ := hmin
  have hpk : ((p : ℤ_[p]) ^ k) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hsum0 : a' ^ 2 + b' ^ 2 = 0 :=
    mul_left_cancel₀ hpk (by linear_combination hab)
  have hmod := congrArg (PadicInt.toZMod (p := p)) hsum0
  rw [map_add, map_pow, map_pow, map_zero] at hmod
  obtain ⟨hx, hy⟩ := hmod_p (PadicInt.toZMod a') (PadicInt.toZMod b') hmod
  rcases hnz with h | h <;> exact h (by assumption)

/-- Gaussian `p`-adic integer ring `ℤ_[p][i] = QuadraticAlgebra ℤ_[p] (-1) 0` carrying faithful
order-`4` characters of `G = Multiplicative (ZMod 4)`. -/
abbrev cmClassFormulaGaussIntRing (p : ℕ) [Fact p.Prime] : Type :=
  QuadraticAlgebra ℤ_[p] (-1) 0

/-- `ℤ_[p][i]` is an integral domain whenever `-1` is a quadratic nonresidue modulo `p`. -/
theorem cmClassFormula_isDomain_gaussIntRing {p : ℕ} [Fact p.Prime]
    (hmod_p : ∀ x y : ZMod p, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) :
    IsDomain (cmClassFormulaGaussIntRing p) := by
  have _ : Nontrivial (cmClassFormulaGaussIntRing p) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg QuadraticAlgebra.re h)⟩⟩
  have _ : NoZeroDivisors (cmClassFormulaGaussIntRing p) := ⟨fun {x y} hxy ↦ by
    have hnorm : QuadraticAlgebra.norm (x * y) = 0 := by rw [hxy, QuadraticAlgebra.norm_zero]
    rw [map_mul] at hnorm
    have hnorm_zero : ∀ z : cmClassFormulaGaussIntRing p,
        QuadraticAlgebra.norm z = 0 → z = 0 := fun z hz ↦ by
      have hsq : z.re ^ 2 + z.im ^ 2 = 0 := by
        simpa [QuadraticAlgebra.norm_def, sq] using hz
      obtain ⟨hre, him⟩ := cmClassFormula_sq_add_sq_eq_zero_padicInt hmod_p z.re z.im hsq
      exact QuadraticAlgebra.ext hre him
    rcases mul_eq_zero.mp hnorm with hx | hy
    · exact Or.inl (hnorm_zero x hx)
    · exact Or.inr (hnorm_zero y hy)⟩
  exact NoZeroDivisors.to_isDomain (cmClassFormulaGaussIntRing p)

/-- The canonical order-`4` unit `i ∈ (cmClassFormulaGaussIntRing p)ˣ` satisfying `i^2 = -1`. -/
noncomputable def cmClassFormulaGaussIntRingI (p : ℕ) [Fact p.Prime] :
    (cmClassFormulaGaussIntRing p)ˣ where
  val := (⟨0, 1⟩ : cmClassFormulaGaussIntRing p)
  inv := (⟨0, -1⟩ : cmClassFormulaGaussIntRing p)
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

/-- Faithful odd character `ψ₁ : Multiplicative (ZMod 4) →* ℤ_[p][i]ˣ`, `[1] ↦ i`. -/
noncomputable def cmClassFormulaZMod4Psi1 (p : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod 4) →* (cmClassFormulaGaussIntRing p)ˣ where
  toFun g := cmClassFormulaGaussIntRingI p ^ g.toAdd.val
  map_one' := by simp
  map_mul' g h := by
    have hi4 : cmClassFormulaGaussIntRingI p ^ 4 = 1 := by
      apply Units.ext
      ext <;> simp [cmClassFormulaGaussIntRingI, pow_succ]
    change cmClassFormulaGaussIntRingI p ^ (g.toAdd + h.toAdd).val =
      cmClassFormulaGaussIntRingI p ^ g.toAdd.val * cmClassFormulaGaussIntRingI p ^ h.toAdd.val
    rw [← pow_add, ZMod.val_add]
    have hdiv := Nat.mod_add_div (g.toAdd.val + h.toAdd.val) 4
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hi4, one_pow, mul_one]

/-- Conjugate odd character `ψ₃ = ψ₁⁻¹ : Multiplicative (ZMod 4) →* ℤ_[p][i]ˣ`, `[1] ↦ -i`. -/
noncomputable def cmClassFormulaZMod4Psi3 (p : ℕ) [Fact p.Prime] :
    Multiplicative (ZMod 4) →* (cmClassFormulaGaussIntRing p)ˣ :=
  (cmClassFormulaZMod4Psi1 p)⁻¹

private lemma cmClassFormula_zmod11_sq_add_sq :
    ∀ x y : ZMod 11, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

/-- **Ground realization (`G = Multiplicative (ZMod 4)`, `ℓ = 11`)**: concrete 0-hypothesis
verification of:
1. Hasse unit index `Q_E ∈ {1, 2}` and `|G| = 4` being exact `11`-adic units (`padicValNat 11 = 0`),
2. Distinct odd characters `ψ₁, ψ₃ : ZMod 4 →* ℤ_[11][i]ˣ` with `ψ(c) = -1` (`c = [2]`),
   orthogonal idempotents `e_{ψ₁} * e_{ψ₃} = 0`, `e_{ψ₁} + e_{ψ₃} = e⁻`,
3. Concrete 2-character Iwasawa Main Conjecture sum-rigidity over `ℤ_[11]⟦X⟧` forcing exact
   `(λ₁, λ₂) = (1, 2)` and `charIdeal = Ideal.span {f_i}` with certified `Finite` and
   `Module.length ℤ_[11] < ⊤` at `X = 0`! -/
theorem cmClassFormula_ground_zmod4_eleven :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let O11 := cmClassFormulaGaussIntRing 11
    let G := Multiplicative (ZMod 4)
    let c : G := Multiplicative.ofAdd (2 : ZMod 4)
    let h2O : IsUnit (2 : O11) :=
      (PadicInt.isUnit_two (p := 11) (by decide)).map (algebraMap ℤ_[11] O11)
    let h4O : IsUnit (Fintype.card G : O11) := by
      rw [show Fintype.card G = 4 by decide]
      exact (PadicInt.isUnit_natCast_of_coprime (p := 11) (n := 4) (by decide)).map
        (algebraMap ℤ_[11] O11)
    let f0 : ℤ_[11]⟦X⟧ := X - PowerSeries.C (11 : ℤ_[11])
    let f1 : ℤ_[11]⟦X⟧ := X ^ 2 + PowerSeries.C (11 : ℤ_[11]) * X + PowerSeries.C (11 : ℤ_[11])
    let M0 := ℤ_[11]⟦X⟧ ⧸ Ideal.span {f0}
    let M1 := ℤ_[11]⟦X⟧ ⧸ Ideal.span {f1}
    (∀ Q : ℕ, (Q = 1 ∨ Q = 2) → IsUnit (Q : ℤ_[11]) ∧ padicValNat 11 Q = 0) ∧
      (c ^ 2 = 1 ∧ c ≠ 1) ∧
      cmClassFormulaZMod4Psi1 11 c = -1 ∧
      cmClassFormulaZMod4Psi3 11 c = -1 ∧
      cmClassFormulaZMod4Psi1 11 ≠ cmClassFormulaZMod4Psi3 11 ∧
      cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi1 11) *
          cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi3 11) = 0 ∧
      cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi1 11) +
          cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi3 11) =
        cmClassFormulaMinusIdem h2O c ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[11] M0 = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[11] M1 = 2 ∧
      TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M0 = Ideal.span {f0} ∧
      TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M1 = Ideal.span {f1} ∧
      Finite (QuotSMulTop (X : ℤ_[11]⟦X⟧) M0) ∧
      Module.length ℤ_[11] (QuotSMulTop (X : ℤ_[11]⟦X⟧) M0) < ⊤ := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  let O11 := cmClassFormulaGaussIntRing 11
  let _ : IsDomain O11 := cmClassFormula_isDomain_gaussIntRing cmClassFormula_zmod11_sq_add_sq
  let G := Multiplicative (ZMod 4)
  let c : G := Multiplicative.ofAdd (2 : ZMod 4)
  let h2O : IsUnit (2 : O11) :=
    (PadicInt.isUnit_two (p := 11) (by decide)).map (algebraMap ℤ_[11] O11)
  let h4O : IsUnit (Fintype.card G : O11) := by
    rw [show Fintype.card G = 4 by decide]
    exact (PadicInt.isUnit_natCast_of_coprime (p := 11) (n := 4) (by decide)).map
      (algebraMap ℤ_[11] O11)
  have hc2 : c ^ 2 = 1 := by decide
  have hcne : c ≠ 1 := by decide
  have hval2 : (2 : ZMod 4).val = 2 := by decide
  have hpsi1_c : cmClassFormulaZMod4Psi1 11 c = -1 := by
    apply Units.ext
    apply QuadraticAlgebra.ext <;>
      simp [cmClassFormulaZMod4Psi1, cmClassFormulaGaussIntRingI, c, hval2, pow_succ]
  have hpsi3_c : cmClassFormulaZMod4Psi3 11 c = -1 := by
    rw [cmClassFormulaZMod4Psi3, MonoidHom.inv_apply, hpsi1_c]; simp
  have hpsi_ne : cmClassFormulaZMod4Psi1 11 ≠ cmClassFormulaZMod4Psi3 11 := fun h ↦ by
    have h1 := congrArg (fun φ : G →* O11ˣ ↦ ((φ (Multiplicative.ofAdd 1) : O11ˣ) : O11).im) h
    have hval1 : (1 : ZMod 4).val = 1 := by decide
    have h1' : (1 : ℤ_[11]) = -1 := by
      simpa [cmClassFormulaZMod4Psi1, cmClassFormulaZMod4Psi3,
        cmClassFormulaGaussIntRingI, hval1] using h1
    have h20 : (2 : ℤ_[11]) = 0 := by linear_combination h1'
    exact (PadicInt.isUnit_two (p := 11) (by decide)).ne_zero h20
  have hsum_idem : cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi1 11) +
      cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi3 11) =
      cmClassFormulaMinusIdem h2O c := by
    have h4val : (Fintype.card G : O11) = 4 := by
      rw [show Fintype.card G = 4 by decide]; norm_num
    have h4inv : (4 : O11) * ((h4O.unit⁻¹ : O11ˣ) : O11) = 1 := by
      rw [mul_comm, ← h4val]; exact cmClassFormula_inv_mul_unit h4O
    have h2inv : (2 : O11) * ((h2O.unit⁻¹ : O11ˣ) : O11) = 1 := by
      rw [mul_comm]; exact cmClassFormula_inv_mul_unit h2O
    have hmul4 : (4 : O11) •
        (cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi1 11) +
          cmClassFormulaCharIdem h4O (cmClassFormulaZMod4Psi3 11)) =
        (4 : O11) • cmClassFormulaMinusIdem h2O c := by
      rw [smul_add]
      dsimp only [cmClassFormulaCharIdem, cmClassFormulaMinusIdem]
      rw [smul_smul, h4inv, one_smul, smul_smul, h4inv, one_smul, smul_smul,
        show (4 : O11) * ((h2O.unit⁻¹ : O11ˣ) : O11) = 2 by linear_combination 2 * h2inv]
      refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g ↦ ?_)
      have hcoeff_eq : ∀ a : ZMod 4,
          ((∑ x : G, MonoidAlgebra.single x
              (((cmClassFormulaZMod4Psi1 11 x⁻¹ : O11ˣ) : O11))) +
            ∑ x : G, MonoidAlgebra.single x
              (((cmClassFormulaZMod4Psi3 11 x⁻¹ : O11ˣ) : O11))).coeff
            (Multiplicative.ofAdd a) =
          ((2 : O11) • (1 - MonoidAlgebra.single c (1 : O11))).coeff
            (Multiplicative.ofAdd a) := fun a ↦ by
        simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, cmClassFormula_coeff_finset_sum,
          MonoidAlgebra.coeff_single, Finsupp.single_apply, MonoidAlgebra.coeff_smul,
          Finsupp.smul_apply, smul_eq_mul, MonoidAlgebra.coeff_sub, Finsupp.sub_apply,
          MonoidAlgebra.one_def]
        rw [Finset.sum_ite_eq' Finset.univ (Multiplicative.ofAdd a),
          Finset.sum_ite_eq' Finset.univ (Multiplicative.ofAdd a),
          ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
          show (1 : G) = Multiplicative.ofAdd (0 : ZMod 4) from rfl]
        simp only [c, Multiplicative.ofAdd.injective.eq_iff, ← ofAdd_neg,
          cmClassFormulaZMod4Psi1, cmClassFormulaZMod4Psi3, MonoidHom.inv_apply,
          MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ← inv_pow, Units.val_pow_eq_pow_val]
        have hi2 : ((cmClassFormulaGaussIntRingI 11 : O11ˣ) : O11) ^ 2 = -1 := by
          apply QuadraticAlgebra.ext <;> simp [cmClassFormulaGaussIntRingI, pow_succ]
        have hni : (((cmClassFormulaGaussIntRingI 11)⁻¹ : O11ˣ) : O11) =
            -((cmClassFormulaGaussIntRingI 11 : O11ˣ) : O11) := by
          apply QuadraticAlgebra.ext <;> simp [cmClassFormulaGaussIntRingI]
        rcases (by decide : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) a with
          rfl | rfl | rfl | rfl
        · rw [show (-0 : ZMod 4).val = 0 by decide, ite_eq_left rfl,
            ite_eq_right (by decide : (2 : ZMod 4) ≠ 0)]; simp; ring
        · rw [show (-1 : ZMod 4).val = 3 by decide, ite_eq_right (by decide : (0 : ZMod 4) ≠ 1),
            ite_eq_right (by decide : (2 : ZMod 4) ≠ 1), hni]; ring
        · rw [show (-2 : ZMod 4).val = 2 by decide, ite_eq_right (by decide : (0 : ZMod 4) ≠ 2),
            ite_eq_left rfl, hni, neg_sq, hi2]; ring
        · rw [show (-3 : ZMod 4).val = 1 by decide, ite_eq_right (by decide : (0 : ZMod 4) ≠ 3),
            ite_eq_right (by decide : (2 : ZMod 4) ≠ 3), hni]; ring
      exact hcoeff_eq (Multiplicative.toAdd g)
    have h4unit : IsUnit (4 : O11) := h4val ▸ h4O
    have hcancel := congrArg (((h4unit.unit⁻¹ : O11ˣ) : O11) • ·) hmul4
    rwa [smul_smul, smul_smul, cmClassFormula_inv_mul_unit h4unit, one_smul, one_smul] at hcancel
  let f0 : ℤ_[11]⟦X⟧ := X - PowerSeries.C (11 : ℤ_[11])
  let f1 : ℤ_[11]⟦X⟧ := X ^ 2 + PowerSeries.C (11 : ℤ_[11]) * X + PowerSeries.C (11 : ℤ_[11])
  let M0 := ℤ_[11]⟦X⟧ ⧸ Ideal.span {f0}
  let M1 := ℤ_[11]⟦X⟧ ⧸ Ideal.span {f1}
  have hp_mem : (11 : ℤ_[11]) ∈ maximalIdeal ℤ_[11] := (mem_maximalIdeal _).mpr PadicInt.p_nonunit
  have hf0_ne : f0 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 1) h0; simp [f0] at hc
  have hf1_ne : f1 ≠ 0 := fun h0 ↦ by
    have hc := congrArg (PowerSeries.coeff 2) h0; simp [f1, PowerSeries.coeff_X_pow] at hc
  have _ : UniqueFactorizationMonoid ℤ_[11]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[11]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hchar0 : TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M0 = Ideal.span {f0} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf0_ne
  have hchar1 : TauCeti.Iwasawa.charIdeal ℤ_[11]⟦X⟧ M1 = Ideal.span {f1} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hf1_ne
  have hP0_dist : (Polynomial.X - Polynomial.C (11 : ℤ_[11])).IsDistinguishedAt
      (maximalIdeal ℤ_[11]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C] at hk; obtain rfl : k = 0 := by omega
    simpa using (maximalIdeal ℤ_[11]).neg_mem hp_mem
  have hP1_deg : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
      Polynomial.C (11 : ℤ_[11])).natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
        ((Polynomial.natDegree_mul_le).trans_lt (by simp)), Polynomial.natDegree_X_pow]
    have h2 : (Polynomial.C (11 : ℤ_[11])).natDegree <
        (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X).natDegree := by
      rw [Polynomial.natDegree_C, h1]; norm_num
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
  have hP1_dist : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
      Polynomial.C (11 : ℤ_[11])).IsDistinguishedAt (maximalIdeal ℤ_[11]) := by
    have hdeg_lin : (Polynomial.C (11 : ℤ_[11]) * Polynomial.X).degree <
        (Polynomial.X ^ 2 : ℤ_[11][X]).degree := by
      have h1 : (Polynomial.C (11 : ℤ_[11]) * Polynomial.X).degree ≤ 1 :=
        (Polynomial.degree_mul_le _ _).trans <|
          (add_le_add Polynomial.degree_C_le (by simp)).trans_eq (zero_add 1)
      exact h1.trans_lt (by rw [Polynomial.degree_X_pow]; norm_num)
    have hmon : (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
        Polynomial.C (11 : ℤ_[11])).Monic := by
      refine Polynomial.Monic.add_of_left
        (Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) hdeg_lin) ?_
      refine Polynomial.degree_C_le.trans_lt ?_
      rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_lin, Polynomial.degree_X_pow]; norm_num
    refine ⟨⟨fun {k} hk ↦ ?_⟩, hmon⟩
    rw [hP1_deg] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simpa using hp_mem
    · simpa [Polynomial.coeff_X_pow] using hp_mem
  have hlam0 : TauCeti.Iwasawa.lambdaInvariant ℤ_[11] M0 = 1 := by
    have hWF : (f0 * 1).IsWeierstrassFactorization (Polynomial.X - Polynomial.C (11 : ℤ_[11])) 1 :=
      ⟨hP0_dist, isUnit_one, by simp [f0]⟩
    have hdeg := hWF.natDegree_eq_lambdaInvariant
    rw [mul_one, Polynomial.natDegree_X_sub_C] at hdeg
    rw [← TauCeti.Iwasawa.seriesLambda_def,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant f0, ← hdeg]
  have hlam1 : TauCeti.Iwasawa.lambdaInvariant ℤ_[11] M1 = 2 := by
    have hWF : (f1 * 1).IsWeierstrassFactorization
        (Polynomial.X ^ 2 + Polynomial.C (11 : ℤ_[11]) * Polynomial.X +
          Polynomial.C (11 : ℤ_[11])) 1 := ⟨hP1_dist, isUnit_one, by simp [f1]⟩
    have hdeg := hWF.natDegree_eq_lambdaInvariant; rw [mul_one, hP1_deg] at hdeg
    rw [← TauCeti.Iwasawa.seriesLambda_def,
      TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant f1, ← hdeg]
  have hTors0 : Module.IsTorsion ℤ_[11]⟦X⟧ M0 :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f0)
      (mem_nonZeroDivisors_of_ne_zero hf0_ne)
  have hf0_at0 : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal
      (PaperLib.Iwasawa.CoatesLichtenbaumTorsion.coe_sub_one_mem_maximalIdeal (1 :
        PaperLib.Iwasawa.CoatesLichtenbaumTorsion.principalUnits ℤ_[11])⁻¹) f0 ≠ 0 := by
    rw [PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal_congr (by simp) _
      (maximalIdeal ℤ_[11]).zero_mem f0,
      PaperLib.Iwasawa.CoatesLichtenbaumTorsion.evalAtMaximalIdeal_zero]; simp [f0]
  have hcert0 := sinnottSum_certified_finite_length_of_charIdeal_eq hTors0 hchar0 1 hf0_at0
  have htw1 : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries
      (((1 : PaperLib.Iwasawa.CoatesLichtenbaumTorsion.principalUnits ℤ_[11]) : ℤ_[11]ˣ) :
        ℤ_[11]) = (X : ℤ_[11]⟦X⟧) := by
    simp [PaperLib.Iwasawa.CoatesLichtenbaumTorsion.twistSeries_one]
  rw [htw1] at hcert0
  exact ⟨fun Q hQ ↦ cmClassFormula_isUnit_hasseIndex (ℓ := 11) (by decide) hQ,
    ⟨hc2, hcne⟩, hpsi1_c, hpsi3_c, hpsi_ne, cmClassFormula_charIdem_mul_ne h4O hpsi_ne, hsum_idem,
    hlam0, hlam1, hchar0, hchar1, hcert0.2.1, hcert0.2.2.2⟩

/-- **Sharpness counterexample at `ℓ = 2`**: `Q_E = 2` is NOT a `2`-adic unit in `ℤ_[2]`,
`padicValNat 2 2 = 1`, and multiplying any nonzero class number `h` by `Q_E = 2` shifts its
`2`-adic valuation by `+1`, breaking unit-index cancellation at `ℓ = 2`. -/
theorem cmClassFormula_sharpness_two_adic_unit_index :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ¬ IsUnit (2 : ℤ_[2]) ∧ padicValNat 2 2 = 1 ∧
      ∀ h : ℕ, h ≠ 0 → padicValNat 2 (2 * h) = padicValNat 2 h + 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨PadicInt.not_isUnit_two, by simp [Nat.padicValNat_def], fun h hh ↦ ?_⟩
  rw [Nat.padicValNat_def, Nat.multiplicity_mul (by norm_num) hh,
    Nat.Prime.multiplicity_self (p := 2), ← Nat.padicValNat_def, add_comm]

end GroundAndSharpness
end PaperLib.NumberTheory.Automorphic.SiegelThreefold
