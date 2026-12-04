/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AutomorphicForm.SatakeTrace
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Local Component Groups, Endoscopic Fourier Inversion, and Arthur Parameters

This module develops algebraic and combinatorial foundations for Arthur's endoscopic local
component groups, hypercube character orthogonality and Fourier inversion, $\mathrm{SL}_2$
symmetric-power self-duality pairings, global Arthur Jordan blocks, shifted local inverse Euler
factors, and Ramanujan weight-shift bounds, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Local component groups and endoscopic Fourier inversion**: Pontryagin additive self-duality
   `PaperLib.NumberTheory.Automorphic.componentCharacterAddEquiv` on
   $\mathcal{A}_I = (\mathbb{Z}/2\mathbb{Z})^I$ via `dotProductEquiv`, cardinality $2^{|I|}$,
   central-sign pairing `PaperLib.NumberTheory.Automorphic.centralSignPairingHom` and fiber
   equipartition $2^{|I|-1}$, multiplicative sign characters
   `PaperLib.NumberTheory.Automorphic.signCharacter` and
   `PaperLib.NumberTheory.Automorphic.signAddChar`, hypercube orthogonality,
   `PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSum` (and its $R$-linear functional),
   `PaperLib.NumberTheory.Automorphic.arthurMultiplicityIndicator`, and endoscopic Fourier
   inversion.
2. **Arthur Jordan blocks, shifted Euler factors, and Ramanujan bounds**: $\mathrm{SL}_2$ symmetric
   powers (`PaperLib.NumberTheory.Automorphic.symPowerDim`,
   `PaperLib.NumberTheory.Automorphic.symPowerSign`, anti-diagonal bilinear form
   `PaperLib.NumberTheory.Automorphic.symPowerPairing` and symplectic/orthogonal dichotomy),
   Jordan blocks `PaperLib.NumberTheory.Automorphic.ArthurBlock`, temperedness
   `PaperLib.NumberTheory.Automorphic.ArthurBlock.IsTempered`, rank-$N$ partitions
   `PaperLib.NumberTheory.Automorphic.IsArthurPartition`, Saito–Kurokawa blocks
   `PaperLib.NumberTheory.Automorphic.saitoKurokawaBlocks`, shifted local inverse Euler factors
   `PaperLib.NumberTheory.Automorphic.invArthurBlockFactor` and
   `PaperLib.NumberTheory.Automorphic.invArthurParameterFactor`, central triviality of
   `PaperLib.NumberTheory.Automorphic.arthurEndoscopicSignVec`, and Ramanujan weight-shift
   bounds via `PaperLib.NumberTheory.Automorphic.arthurRamanujanExponent` and
   `PaperLib.NumberTheory.Automorphic.arthurWeightShift`.

## Main definitions

* `PaperLib.NumberTheory.Automorphic.centralSignPairingHom`,
  `PaperLib.NumberTheory.Automorphic.componentCharacterAddEquiv`: central-sign homomorphism and
  Pontryagin additive self-duality on $(\mathbb{Z}/2\mathbb{Z})^I$.
* `PaperLib.NumberTheory.Automorphic.signCharacter`,
  `PaperLib.NumberTheory.Automorphic.signAddChar`,
  `PaperLib.NumberTheory.Automorphic.arthurMultiplicityIndicator`,
  `PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSum`,
  `PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSumLinearMap`: multiplicative sign
  characters, multiplicity indicator, and endoscopic character sum functional.
* `PaperLib.NumberTheory.Automorphic.symPowerDim`,
  `PaperLib.NumberTheory.Automorphic.symPowerSign`,
  `PaperLib.NumberTheory.Automorphic.IsSymplecticSymPower`,
  `PaperLib.NumberTheory.Automorphic.IsOrthogonalSymPower`,
  `PaperLib.NumberTheory.Automorphic.symPowerPairing`,
  `PaperLib.NumberTheory.Automorphic.symPowerPairingBilin`: symmetric-power dimensions,
  self-duality signs, and anti-diagonal bilinear forms.
* `PaperLib.NumberTheory.Automorphic.ArthurBlock`,
  `PaperLib.NumberTheory.Automorphic.ArthurBlock.totalDim`,
  `PaperLib.NumberTheory.Automorphic.ArthurBlock.IsTempered`,
  `PaperLib.NumberTheory.Automorphic.IsArthurPartition`,
  `PaperLib.NumberTheory.Automorphic.saitoKurokawaBlocks`,
  `PaperLib.NumberTheory.Automorphic.invArthurBlockFactor`,
  `PaperLib.NumberTheory.Automorphic.invArthurParameterFactor`,
  `PaperLib.NumberTheory.Automorphic.arthurEndoscopicSignVec`,
  `PaperLib.NumberTheory.Automorphic.arthurRamanujanExponent`,
  `PaperLib.NumberTheory.Automorphic.arthurWeightShift`: Arthur Jordan blocks, partitions,
  shifted inverse Euler factors, global endoscopic sign vectors, and Ramanujan shift quantities.

## Main results

* `PaperLib.NumberTheory.Automorphic.centralSignPairingHom_surjective`,
  `PaperLib.NumberTheory.Automorphic.card_localComponentGroup`,
  `PaperLib.NumberTheory.Automorphic.card_componentCharacterDual`,
  `PaperLib.NumberTheory.Automorphic.card_centralSignPairing_fiber`: cardinality and fiber
  equipartition on $(\mathbb{Z}/2\mathbb{Z})^I$ and its character dual.
* Hypercube orthogonality and Kronecker-delta multiplicity indicator evaluation:
  `PaperLib.NumberTheory.Automorphic.sum_signCharacter_eq_ite`,
  `PaperLib.NumberTheory.Automorphic.sum_signCharacter_mul_eq`, and
  `PaperLib.NumberTheory.Automorphic.arthurMultiplicityIndicator_eq_ite`.
* Endoscopic Fourier inversion (unnormalized and invertible-$2$ forms):
  `PaperLib.NumberTheory.Automorphic.sum_signCharacter_mul_arthurEndoscopicCharSum` and
`PaperLib.NumberTheory.Automorphic.invOf_two_pow_mul_sum_signCharacter_mul_arthurEndoscopicCharSum`.
* `PaperLib.NumberTheory.Automorphic.symPowerPairing_swap`,
  `PaperLib.NumberTheory.Automorphic.isSymplecticSymPower_iff_odd`,
  `PaperLib.NumberTheory.Automorphic.isOrthogonalSymPower_iff_even`: symplectic/orthogonal
  transpose symmetry dichotomy for $\mathrm{Sym}^n$.
* `PaperLib.NumberTheory.Automorphic.invArthurParameterFactor_saitoKurokawa`,
  `PaperLib.NumberTheory.Automorphic.invArthurParameterFactor_saitoKurokawa_eq_mul_invGL2Factor`,
  `PaperLib.NumberTheory.Automorphic.sum_arthurEndoscopicSignVec`,
  `PaperLib.NumberTheory.Automorphic.signCharacter_one_arthurEndoscopicSignVec`,
  `PaperLib.NumberTheory.Automorphic.abs_arthurWeightShift_le_arthurRamanujanExponent`,
  `PaperLib.NumberTheory.Automorphic.arthurRamanujanExponent_eq_zero_iff_isTempered`:
  Saito–Kurokawa local factor specialization, central endoscopic sign triviality, and Ramanujan
  weight-shift bounds.

## References

* D. Zagier, *Sur la conjecture de Saito–Kurokawa (d'après H. Maass)* (1981), Seminar on Number
  Theory, Paris 1979–80 (Progress in Mathematics) 12, 371–394.
* J. Arthur, *Unipotent automorphic representations: conjectures* (1989), Astérisque 171–172, 13–71,
  §4.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer New York, NY, Ch. XV (Bilinear Forms) &
  Ch. XVIII (Representations of Finite Groups), doi:10.1007/978-1-4613-0041-0, ISBN
  978-0-387-95385-4.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*
  (2013), American Mathematical Society Colloquium Publications 61, Chapter 1 (§§1.3–1.5), ISBN
  978-0-8218-4990-3.

## Tags

arthur packet, component group, endoscopy, fourier inversion, saito-kurokawa, ramanujan bound
-/

public section

namespace PaperLib.NumberTheory.Automorphic

/-! ### 1. Local Component Groups, Pontryagin Self-Duality, and Endoscopic Fourier Inversion -/

section ZModTwoHelpers

private lemma zmod_two_ne_zero_iff_eq_one (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  fin_cases x
  · change (0 : ZMod 2) ≠ 0 ↔ (0 : ZMod 2) = 1; decide
  · change (1 : ZMod 2) ≠ 0 ↔ (1 : ZMod 2) = 1; decide

private lemma neg_one_pow_zmod_two_add {R : Type*} [Ring R] (x y : ZMod 2) :
    (-1 : R) ^ (x + y).val = (-1 : R) ^ x.val * (-1 : R) ^ y.val := by
  fin_cases x <;> fin_cases y
  · change (-1 : R) ^ 0 = (-1 : R) ^ 0 * (-1 : R) ^ 0; simp
  · change (-1 : R) ^ 1 = (-1 : R) ^ 0 * (-1 : R) ^ 1; simp
  · change (-1 : R) ^ 1 = (-1 : R) ^ 1 * (-1 : R) ^ 0; simp
  · change (-1 : R) ^ 0 = (-1 : R) ^ 1 * (-1 : R) ^ 1; simp

private lemma neg_one_pow_zmod_two_sum {J R : Type*} [CommRing R] (t : Finset J)
    (f : J → ZMod 2) :
    (-1 : R) ^ (∑ j ∈ t, f j).val = ∏ j ∈ t, (-1 : R) ^ (f j).val := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod_two_add, ih]

end ZModTwoHelpers

section LocalComponentGroup

variable {I : Type*} [Fintype I]

variable (I) in
/-- The central-sign pairing $\varepsilon \mapsto \varepsilon \cdot \mathbf{1} \in
\mathbb{Z}/2\mathbb{Z}$ on the local component group $(\mathbb{Z}/2\mathbb{Z})^I$. -/
def centralSignPairingHom : (I → ZMod 2) →+ ZMod 2 :=
  (dotProductBilin (ZMod 2) (ZMod 2) (1 : I → ZMod 2)).toAddMonoidHom

variable (I) in
/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.centralSignPairingHom`. -/
lemma centralSignPairingHom_def :
    centralSignPairingHom I =
      (dotProductBilin (ZMod 2) (ZMod 2) (1 : I → ZMod 2)).toAddMonoidHom := by rfl

/-- Evaluation formula for `PaperLib.NumberTheory.Automorphic.centralSignPairingHom`. -/
@[simp, grind =]
lemma centralSignPairingHom_apply (ε : I → ZMod 2) :
    centralSignPairingHom I ε = ε ⬝ᵥ 1 := dotProduct_comm 1 ε

variable (I) in
/-- Whenever $I$ is nonempty, `PaperLib.NumberTheory.Automorphic.centralSignPairingHom` is
surjective. -/
theorem centralSignPairingHom_surjective [Nonempty I] :
    Function.Surjective (centralSignPairingHom I) := by
  classical
  rcases ‹Nonempty I› with ⟨i₀⟩
  intro c
  fin_cases c
  · exact ⟨0, map_zero (centralSignPairingHom I)⟩
  · exact ⟨Pi.single i₀ 1, by
      rw [centralSignPairingHom_apply, single_one_dotProduct, Pi.one_apply]; rfl⟩

end LocalComponentGroup

section LocalComponentGroupDual

variable {I : Type*} [Fintype I] [DecidableEq I]

variable (I) in
/-- The local component group $(\mathbb{Z}/2\mathbb{Z})^I$ has cardinality $2^{|I|}$. -/
theorem card_localComponentGroup : Fintype.card (I → ZMod 2) = 2 ^ Fintype.card I := by simp

/-- Translation by $\mathrm{Pi.single}\,i_0\,1$ bijectively exchanges the $0$-fiber and $1$-fiber
of the central-sign pairing. -/
theorem card_even_odd_componentCharacters_eq (i₀ : I) :
    Fintype.card {ε : I → ZMod 2 // ε ⬝ᵥ 1 = 0} =
      Fintype.card {ε : I → ZMod 2 // ε ⬝ᵥ 1 = 1} := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  refine Fintype.card_congr
    { toFun := fun ⟨ε, hε⟩ ↦ ⟨ε + Pi.single i₀ 1, by
        rw [add_dotProduct, hε, single_one_dotProduct, Pi.one_apply, zero_add]⟩
      invFun := fun ⟨ε, hε⟩ ↦ ⟨ε + Pi.single i₀ 1, by
        rw [add_dotProduct, hε, single_one_dotProduct, Pi.one_apply, h11]⟩
      left_inv := fun ⟨ε, _⟩ ↦ by
        ext j; exact CharTwo.add_cancel_right (ε j) ((Pi.single i₀ 1 : I → ZMod 2) j)
      right_inv := fun ⟨ε, _⟩ ↦ by
        ext j; exact CharTwo.add_cancel_right (ε j) ((Pi.single i₀ 1 : I → ZMod 2) j) }

variable (I) in
/-- Whenever $I$ is nonempty, each fiber $\{\varepsilon \in (\mathbb{Z}/2\mathbb{Z})^I :
\varepsilon \cdot \mathbf{1} = c\}$ ($c \in \mathbb{Z}/2\mathbb{Z}$) has cardinality $2^{|I| - 1}$.
-/
theorem card_centralSignPairing_fiber [Nonempty I] (c : ZMod 2) :
    Fintype.card {ε : I → ZMod 2 // ε ⬝ᵥ 1 = c} = 2 ^ (Fintype.card I - 1) := by
  rcases ‹Nonempty I› with ⟨i₀⟩
  have hpart := Fintype.card_subtype_compl (fun ε : I → ZMod 2 ↦ ε ⬝ᵥ 1 = 0)
  have hle := Fintype.card_subtype_le (fun ε : I → ZMod 2 ↦ ε ⬝ᵥ 1 = 0)
  have hcongr : Fintype.card {ε : I → ZMod 2 // ¬ ε ⬝ᵥ 1 = 0} =
      Fintype.card {ε : I → ZMod 2 // ε ⬝ᵥ 1 = 1} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun ε ↦ zmod_two_ne_zero_iff_eq_one (ε ⬝ᵥ 1))
  have heq := card_even_odd_componentCharacters_eq i₀
  have hcard := card_localComponentGroup I
  have hpos : 1 ≤ Fintype.card I := Fintype.card_pos
  have hpow : 2 ^ Fintype.card I = 2 * 2 ^ (Fintype.card I - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  fin_cases c
  · change Fintype.card {ε : I → ZMod 2 // ε ⬝ᵥ 1 = 0} = _; omega
  · change Fintype.card {ε : I → ZMod 2 // ε ⬝ᵥ 1 = 1} = _; omega

variable (I) in
/-- Canonical Pontryagin additive self-duality isomorphism
$\mathcal{A}_I \simeq_+ \mathrm{Hom}(\mathcal{A}_I, \mathbb{Z}/2\mathbb{Z})$
induced by `dotProductEquiv`. -/
def componentCharacterAddEquiv : (I → ZMod 2) ≃+ ((I → ZMod 2) →+ ZMod 2) :=
  (dotProductEquiv (ZMod 2) I).toAddEquiv.trans
    (AddMonoidHom.toZModLinearMapEquiv 2).symm

variable (I) in
/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.componentCharacterAddEquiv`. -/
lemma componentCharacterAddEquiv_def :
    componentCharacterAddEquiv I =
      (dotProductEquiv (ZMod 2) I).toAddEquiv.trans
        (AddMonoidHom.toZModLinearMapEquiv 2).symm := by rfl

/-- Forward evaluation formula for
`PaperLib.NumberTheory.Automorphic.componentCharacterAddEquiv`. -/
@[simp, grind =]
lemma componentCharacterAddEquiv_apply (ε a : I → ZMod 2) :
    componentCharacterAddEquiv I ε a = ε ⬝ᵥ a := by rfl

/-- Inverse evaluation formula for
`PaperLib.NumberTheory.Automorphic.componentCharacterAddEquiv`. -/
@[simp, grind =]
lemma componentCharacterAddEquiv_symm_apply (φ : (I → ZMod 2) →+ ZMod 2) (i : I) :
    (componentCharacterAddEquiv I).symm φ i = φ (Pi.single i 1) := by rfl

variable (I) in
/-- Finite-type instance on $\mathrm{Hom}((\mathbb{Z}/2\mathbb{Z})^I, \mathbb{Z}/2\mathbb{Z})$ via
`PaperLib.NumberTheory.Automorphic.componentCharacterAddEquiv`. -/
@[instance_reducible]
def instFintypeComponentCharacterDual : Fintype ((I → ZMod 2) →+ ZMod 2) :=
  Fintype.ofEquiv (I → ZMod 2) (componentCharacterAddEquiv I).toEquiv

attribute [local instance] instFintypeComponentCharacterDual

variable (I) in
/-- The Pontryagin dual $\mathrm{Hom}((\mathbb{Z}/2\mathbb{Z})^I, \mathbb{Z}/2\mathbb{Z})$ has
cardinality $2^{|I|}$. -/
theorem card_componentCharacterDual :
    Fintype.card ((I → ZMod 2) →+ ZMod 2) = 2 ^ Fintype.card I := by
  rw [← Fintype.card_congr (componentCharacterAddEquiv I).toEquiv]
  exact card_localComponentGroup I

end LocalComponentGroupDual

section SignCharacterAndFourier

variable {I R : Type*} [Fintype I] [CommRing R]

/-- Multiplicative sign character $\langle s, \varepsilon \rangle_R := (-1)^{(s \cdot
\varepsilon)_{\mathrm{val}}} \in R$ for $s, \varepsilon \in (\mathbb{Z}/2\mathbb{Z})^I$. -/
def signCharacter (s ε : I → ZMod 2) : R := (-1 : R) ^ (s ⬝ᵥ ε).val

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.signCharacter`. -/
lemma signCharacter_def (s ε : I → ZMod 2) :
    signCharacter (R := R) s ε = (-1 : R) ^ (s ⬝ᵥ ε).val := by rfl

/-- Evaluating `PaperLib.NumberTheory.Automorphic.signCharacter` at $s = 0$ yields $1$. -/
@[simp, grind =]
lemma signCharacter_zero_left (ε : I → ZMod 2) : signCharacter (R := R) 0 ε = 1 := by
  rw [signCharacter_def, zero_dotProduct, ZMod.val_zero, pow_zero]

/-- Evaluating `PaperLib.NumberTheory.Automorphic.signCharacter` at $\varepsilon = 0$ yields $1$. -/
@[simp, grind =]
lemma signCharacter_zero_right (s : I → ZMod 2) : signCharacter (R := R) s 0 = 1 := by
  rw [signCharacter_def, dotProduct_zero, ZMod.val_zero, pow_zero]

/-- Symmetry $\langle s, \varepsilon \rangle_R = \langle \varepsilon, s \rangle_R$ of
`PaperLib.NumberTheory.Automorphic.signCharacter`. -/
theorem signCharacter_comm (s ε : I → ZMod 2) :
    signCharacter (R := R) s ε = signCharacter (R := R) ε s := by
  rw [signCharacter_def, signCharacter_def, dotProduct_comm]

/-- Left additivity-to-multiplicativity law for
`PaperLib.NumberTheory.Automorphic.signCharacter`. -/
theorem signCharacter_add_left (s₁ s₂ ε : I → ZMod 2) :
    signCharacter (R := R) (s₁ + s₂) ε =
      signCharacter (R := R) s₁ ε * signCharacter (R := R) s₂ ε := by
  rw [signCharacter_def, add_dotProduct, neg_one_pow_zmod_two_add,
    ← signCharacter_def, ← signCharacter_def]

/-- Right additivity-to-multiplicativity law for
`PaperLib.NumberTheory.Automorphic.signCharacter`. -/
theorem signCharacter_add_right (s ε₁ ε₂ : I → ZMod 2) :
    signCharacter (R := R) s (ε₁ + ε₂) =
      signCharacter (R := R) s ε₁ * signCharacter (R := R) s ε₂ := by
  rw [signCharacter_def, dotProduct_add, neg_one_pow_zmod_two_add,
    ← signCharacter_def, ← signCharacter_def]

/-- Bundled additive character `AddChar` on $(\mathbb{Z}/2\mathbb{Z})^I$ induced by
`PaperLib.NumberTheory.Automorphic.signCharacter`. -/
def signAddChar (s : I → ZMod 2) : AddChar (I → ZMod 2) R where
  toFun := signCharacter (R := R) s
  map_zero_eq_one' := signCharacter_zero_right s
  map_add_eq_mul' := signCharacter_add_right s

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.signAddChar`. -/
lemma signAddChar_def (s : I → ZMod 2) :
    signAddChar (R := R) s =
      ⟨signCharacter (R := R) s, signCharacter_zero_right s, signCharacter_add_right s⟩ := by rfl

/-- Evaluation formula for `PaperLib.NumberTheory.Automorphic.signAddChar`. -/
@[simp, grind =]
lemma signAddChar_apply (s ε : I → ZMod 2) :
    signAddChar (R := R) s ε = signCharacter (R := R) s ε := by rfl

/-- Every sign character value satisfies $\langle s, \varepsilon \rangle_R \cdot
\langle s, \varepsilon \rangle_R = 1$. -/
theorem signCharacter_mul_self (s ε : I → ZMod 2) :
    signCharacter (R := R) s ε * signCharacter (R := R) s ε = 1 := by
  have hadd : ε + ε = 0 := funext fun i ↦ CharTwo.add_self_eq_zero (ε i)
  rw [← signCharacter_add_right, hadd, signCharacter_zero_right]

/-- Every sign character value squares to $1$. -/
@[simp, grind =]
lemma signCharacter_sq (s ε : I → ZMod 2) : signCharacter (R := R) s ε ^ 2 = 1 := by
  rw [sq, signCharacter_mul_self]

/-- Evaluating `PaperLib.NumberTheory.Automorphic.signCharacter` at $s = \mathbf{1}$ reduces to
the coordinate sum. -/
lemma signCharacter_one_left (ε : I → ZMod 2) :
    signCharacter (R := R) 1 ε = (-1 : R) ^ (∑ i : I, ε i).val := by
  rw [signCharacter_def, one_dotProduct]

/-- Coordinate product decomposition
$\langle s, \varepsilon \rangle_R = \prod_{i \in I} (-1)^{(s_i \varepsilon_i)_{\mathrm{val}}}$. -/
theorem signCharacter_eq_prod (s ε : I → ZMod 2) :
    signCharacter (R := R) s ε = ∏ i : I, (-1 : R) ^ (s i * ε i).val := by
  rw [signCharacter_def, dotProduct, neg_one_pow_zmod_two_sum]

/-- Hypercube character orthogonality:
$\sum_{s \in \mathcal{A}_I} \langle s, \varepsilon \rangle_R = 2^{|I|} \delta_{\varepsilon, 0}$. -/
theorem sum_signCharacter_eq_ite [DecidableEq I] (ε : I → ZMod 2) :
    (∑ s : I → ZMod 2, signCharacter (R := R) s ε) =
      if ε = 0 then (2 : R) ^ Fintype.card I else 0 := by
  have hprod : (∑ s : I → ZMod 2, signCharacter (R := R) s ε) =
      ∏ i : I, ∑ x : ZMod 2, (-1 : R) ^ (x * ε i).val := by
    rw [Fintype.prod_sum]
    exact Finset.sum_congr rfl fun s _ ↦ signCharacter_eq_prod s ε
  rw [hprod]
  by_cases hε : ε = 0
  · subst hε; simp
  · simp only [hε, ↓reduceIte]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, ε i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hε (funext hall)
    rw [zmod_two_ne_zero_iff_eq_one] at hi₀
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hne : (0 : ZMod 2) ≠ 1 := by decide
    have h1 : (1 : ZMod 2).val = 1 := rfl
    rw [hi₀, huniv, Finset.sum_pair hne]
    simp [h1]

/-- Pairwise hypercube character orthogonality:
$\sum_{s \in \mathcal{A}_I} \langle s, \varepsilon_1 \rangle_R \langle s, \varepsilon_2 \rangle_R =
2^{|I|} \delta_{\varepsilon_1, \varepsilon_2}$. -/
theorem sum_signCharacter_mul_eq [DecidableEq I] (ε₁ ε₂ : I → ZMod 2) :
    (∑ s : I → ZMod 2, signCharacter (R := R) s ε₁ * signCharacter (R := R) s ε₂) =
      if ε₁ = ε₂ then (2 : R) ^ Fintype.card I else 0 := by
  have hsum : (∑ s : I → ZMod 2, signCharacter (R := R) s ε₁ * signCharacter (R := R) s ε₂) =
      ∑ s : I → ZMod 2, signCharacter (R := R) s (ε₁ + ε₂) :=
    Finset.sum_congr rfl fun s _ ↦ (signCharacter_add_right s ε₁ ε₂).symm
  have heq : ε₁ + ε₂ = 0 ↔ ε₁ = ε₂ := by
    rw [funext_iff, funext_iff]
    simp [CharTwo.add_eq_zero]
  rw [hsum, sum_signCharacter_eq_ite, if_congr heq rfl rfl]

/-- Arthur multiplicity indicator $m(\varepsilon_\psi, \eta) :=
2^{-|I|} \sum_{s \in \mathcal{A}_I} \langle s, \varepsilon_\psi + \eta \rangle_R \in R$ when
$2 \in R^\times$. -/
def arthurMultiplicityIndicator [DecidableEq I] [Invertible (2 : R)] (εψ η : I → ZMod 2) : R :=
  ⅟(2 : R) ^ Fintype.card I * ∑ s : I → ZMod 2, signCharacter (R := R) s (εψ + η)

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.arthurMultiplicityIndicator`. -/
lemma arthurMultiplicityIndicator_def [DecidableEq I] [Invertible (2 : R)] (εψ η : I → ZMod 2) :
    arthurMultiplicityIndicator (R := R) εψ η =
      ⅟(2 : R) ^ Fintype.card I * ∑ s : I → ZMod 2, signCharacter (R := R) s (εψ + η) := by rfl

/-- Kronecker-delta evaluation $m(\varepsilon_\psi, \eta) = \delta_{\varepsilon_\psi, \eta}$ of
`PaperLib.NumberTheory.Automorphic.arthurMultiplicityIndicator` when $2 \in R^\times$. -/
theorem arthurMultiplicityIndicator_eq_ite [DecidableEq I] [Invertible (2 : R)]
    (εψ η : I → ZMod 2) :
    arthurMultiplicityIndicator (R := R) εψ η = if εψ = η then 1 else 0 := by
  have hsum : (∑ s : I → ZMod 2, signCharacter (R := R) s (εψ + η)) =
      ∑ s : I → ZMod 2, signCharacter (R := R) s εψ * signCharacter (R := R) s η :=
    Finset.sum_congr rfl fun s _ ↦ signCharacter_add_right s εψ η
  rw [arthurMultiplicityIndicator_def, hsum, sum_signCharacter_mul_eq]
  split_ifs
  · rw [← mul_pow, invOf_mul_self, one_pow]
  · exact mul_zero _

/-- On the diagonal $\eta = \varepsilon_\psi$, the Arthur multiplicity indicator equals $1$. -/
@[simp, grind =]
theorem arthurMultiplicityIndicator_self [DecidableEq I] [Invertible (2 : R)]
    (εψ : I → ZMod 2) :
    arthurMultiplicityIndicator (R := R) εψ εψ = 1 := by
  rw [arthurMultiplicityIndicator_eq_ite]
  simp

/-- Off the diagonal $\varepsilon_\psi \neq \eta$, the Arthur multiplicity indicator vanishes. -/
theorem arthurMultiplicityIndicator_eq_zero_of_ne [DecidableEq I] [Invertible (2 : R)]
    {εψ η : I → ZMod 2} (h : εψ ≠ η) : arthurMultiplicityIndicator (R := R) εψ η = 0 := by
  rw [arthurMultiplicityIndicator_eq_ite]
  simp [h]

section EndoscopicCharSum

variable {ι : Type*}

/-- Arthur endoscopic character sum $\Theta^s(\varepsilon, \Theta) :=
\sum_{p \in P} \langle s, \varepsilon(p) \rangle_R\,\Theta(p)$ over a finite packet set $P$. -/
def arthurEndoscopicCharSum (P : Finset ι) (ε : ι → I → ZMod 2) (Θ : ι → R)
    (s : I → ZMod 2) : R :=
  ∑ p ∈ P, signCharacter s (ε p) * Θ p

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSum`. -/
lemma arthurEndoscopicCharSum_def (P : Finset ι) (ε : ι → I → ZMod 2) (Θ : ι → R)
    (s : I → ZMod 2) :
    arthurEndoscopicCharSum P ε Θ s = ∑ p ∈ P, signCharacter s (ε p) * Θ p := by rfl

/-- The endoscopic character sum over the empty packet finset vanishes. -/
@[simp, grind =]
lemma arthurEndoscopicCharSum_empty (ε : ι → I → ZMod 2) (Θ : ι → R) (s : I → ZMod 2) :
    arthurEndoscopicCharSum ∅ ε Θ s = 0 := by simp [arthurEndoscopicCharSum_def]

/-- At $s = 0$, the endoscopic character sum equals the unweighted sum $\sum_{p \in P} \Theta(p)$.
-/
@[simp, grind =]
theorem arthurEndoscopicCharSum_zero_right (P : Finset ι) (ε : ι → I → ZMod 2) (Θ : ι → R) :
    arthurEndoscopicCharSum P ε Θ 0 = ∑ p ∈ P, Θ p := by simp [arthurEndoscopicCharSum_def]

/-- The endoscopic character sum of the zero character function vanishes. -/
@[simp, grind =]
lemma arthurEndoscopicCharSum_zero_mid (P : Finset ι) (ε : ι → I → ZMod 2) (s : I → ZMod 2) :
    arthurEndoscopicCharSum P ε (0 : ι → R) s = 0 := by simp [arthurEndoscopicCharSum_def]

/-- Additivity of `PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSum` in the character
weights. -/
theorem arthurEndoscopicCharSum_add (P : Finset ι) (ε : ι → I → ZMod 2) (Θ₁ Θ₂ : ι → R)
    (s : I → ZMod 2) :
    arthurEndoscopicCharSum P ε (Θ₁ + Θ₂) s =
      arthurEndoscopicCharSum P ε Θ₁ s + arthurEndoscopicCharSum P ε Θ₂ s := by
  simp only [arthurEndoscopicCharSum_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar linearity of `PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSum` in the
character weights. -/
theorem arthurEndoscopicCharSum_smul (P : Finset ι) (ε : ι → I → ZMod 2) (c : R) (Θ : ι → R)
    (s : I → ZMod 2) :
    arthurEndoscopicCharSum P ε (c • Θ) s = c * arthurEndoscopicCharSum P ε Θ s := by
  simp only [arthurEndoscopicCharSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable (R) in
/-- Bundled $R$-linear functional $(\iota \to R) \toₗ[R] R$ induced by
`PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSum` at $s \in \mathcal{A}_I$. -/
def arthurEndoscopicCharSumLinearMap (P : Finset ι) (ε : ι → I → ZMod 2) (s : I → ZMod 2) :
    (ι → R) →ₗ[R] R where
  toFun Θ := arthurEndoscopicCharSum P ε Θ s
  map_add' Θ₁ Θ₂ := arthurEndoscopicCharSum_add P ε Θ₁ Θ₂ s
  map_smul' c Θ := arthurEndoscopicCharSum_smul P ε c Θ s

variable (R) in
/-- Definitional equation for
`PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSumLinearMap`. -/
lemma arthurEndoscopicCharSumLinearMap_def (P : Finset ι) (ε : ι → I → ZMod 2)
    (s : I → ZMod 2) :
    arthurEndoscopicCharSumLinearMap R P ε s =
      ⟨⟨fun Θ ↦ arthurEndoscopicCharSum P ε Θ s,
        fun Θ₁ Θ₂ ↦ arthurEndoscopicCharSum_add P ε Θ₁ Θ₂ s⟩,
        fun c Θ ↦ arthurEndoscopicCharSum_smul P ε c Θ s⟩ := by rfl

/-- Evaluation formula for `PaperLib.NumberTheory.Automorphic.arthurEndoscopicCharSumLinearMap`.
-/
@[simp, grind =]
lemma arthurEndoscopicCharSumLinearMap_apply (P : Finset ι) (ε : ι → I → ZMod 2)
    (s : I → ZMod 2) (Θ : ι → R) :
    arthurEndoscopicCharSumLinearMap R P ε s Θ = arthurEndoscopicCharSum P ε Θ s := by rfl

/-- Unnormalized endoscopic Fourier inversion over $\mathcal{A}_I$:
$\sum_{s \in \mathcal{A}_I} \langle s, \varepsilon_0 \rangle_R\,\Theta^s(\varepsilon, \Theta) =
2^{|I|} \sum_{p \in P : \varepsilon(p) = \varepsilon_0} \Theta(p)$. -/
theorem sum_signCharacter_mul_arthurEndoscopicCharSum [DecidableEq I]
    (P : Finset ι) (ε : ι → I → ZMod 2) (Θ : ι → R) (ε₀ : I → ZMod 2) :
    (∑ s : I → ZMod 2, signCharacter (R := R) s ε₀ * arthurEndoscopicCharSum P ε Θ s) =
      (2 : R) ^ Fintype.card I * ∑ p ∈ P with ε p = ε₀, Θ p := by
  simp only [arthurEndoscopicCharSum_def, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hfactor :
      (∑ s : I → ZMod 2,
          signCharacter (R := R) s ε₀ * (signCharacter (R := R) s (ε p) * Θ p)) =
        (∑ s : I → ZMod 2,
          signCharacter (R := R) s (ε p) * signCharacter (R := R) s ε₀) * Θ p := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfactor, sum_signCharacter_mul_eq]
  split_ifs <;> ring

/-- Endoscopic Fourier inversion when $2 \in R^\times$:
$2^{-|I|} \sum_{s \in \mathcal{A}_I} \langle s, \varepsilon_0 \rangle_R\,\Theta^s(\varepsilon,
\Theta) = \sum_{p \in P : \varepsilon(p) = \varepsilon_0} \Theta(p)$. -/
theorem invOf_two_pow_mul_sum_signCharacter_mul_arthurEndoscopicCharSum [DecidableEq I]
    [Invertible (2 : R)] (P : Finset ι) (ε : ι → I → ZMod 2) (Θ : ι → R) (ε₀ : I → ZMod 2) :
    ⅟(2 : R) ^ Fintype.card I *
        (∑ s : I → ZMod 2, signCharacter (R := R) s ε₀ * arthurEndoscopicCharSum P ε Θ s) =
      ∑ p ∈ P with ε p = ε₀, Θ p := by
  rw [sum_signCharacter_mul_arthurEndoscopicCharSum, ← mul_assoc, ← mul_pow, invOf_mul_self,
    one_pow, one_mul]

end EndoscopicCharSum

end SignCharacterAndFourier

/-! ### 2. $\mathrm{SL}_2$ Symmetric Powers, Arthur Jordan Blocks, and Ramanujan Bounds -/

section SymmetricPowerPairing

/-- Dimension $n + 1$ of the $\mathrm{SL}_2(\mathbb{C})$ symmetric power $\mathrm{Sym}^n$. -/
def symPowerDim (n : ℕ) : ℕ := n + 1

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.symPowerDim`. -/
lemma symPowerDim_def (n : ℕ) : symPowerDim n = n + 1 := by rfl

/-- The symmetric power $\mathrm{Sym}^0$ has dimension $1$. -/
@[simp, grind =]
lemma symPowerDim_zero : symPowerDim 0 = 1 := by rfl

/-- The symmetric power $\mathrm{Sym}^1$ has dimension $2$. -/
@[simp, grind =]
lemma symPowerDim_one : symPowerDim 1 = 2 := by rfl

/-- Positivity of `PaperLib.NumberTheory.Automorphic.symPowerDim n`. -/
theorem symPowerDim_pos (n : ℕ) : 0 < symPowerDim n := Nat.succ_pos n

/-- Self-duality sign $(-1)^n \in \mathbb{Z}$ of $\mathrm{Sym}^n$. -/
def symPowerSign (n : ℕ) : ℤ := (-1 : ℤ) ^ n

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.symPowerSign`. -/
lemma symPowerSign_def (n : ℕ) : symPowerSign n = (-1 : ℤ) ^ n := by rfl

/-- The self-duality sign of $\mathrm{Sym}^0$ is $1$. -/
@[simp, grind =]
lemma symPowerSign_zero : symPowerSign 0 = 1 := by rfl

/-- The self-duality sign of $\mathrm{Sym}^1$ is $-1$. -/
@[simp, grind =]
lemma symPowerSign_one : symPowerSign 1 = -1 := by rfl

/-- Predicate asserting that $\mathrm{Sym}^n$ is symplectic (`symPowerSign n = -1`). -/
def IsSymplecticSymPower (n : ℕ) : Prop := symPowerSign n = -1

/-- Characterization of `PaperLib.NumberTheory.Automorphic.IsSymplecticSymPower` as
`symPowerSign n = -1`. -/
@[grind =]
lemma isSymplecticSymPower_iff (n : ℕ) : IsSymplecticSymPower n ↔ symPowerSign n = -1 := Iff.rfl

/-- Positive non-vacuity witness: $\mathrm{Sym}^1$ is symplectic. -/
theorem exists_isSymplecticSymPower : ∃ n : ℕ, IsSymplecticSymPower n := ⟨1, by rfl⟩

/-- Negative non-tautology witness: $\mathrm{Sym}^2$ is not symplectic. -/
theorem exists_not_isSymplecticSymPower : ∃ n : ℕ, ¬ IsSymplecticSymPower n :=
  ⟨2, by rw [isSymplecticSymPower_iff, symPowerSign_def]; decide⟩

/-- Predicate asserting that $\mathrm{Sym}^n$ is orthogonal (`symPowerSign n = 1`). -/
def IsOrthogonalSymPower (n : ℕ) : Prop := symPowerSign n = 1

/-- Characterization of `PaperLib.NumberTheory.Automorphic.IsOrthogonalSymPower` as
`symPowerSign n = 1`. -/
@[grind =]
lemma isOrthogonalSymPower_iff (n : ℕ) : IsOrthogonalSymPower n ↔ symPowerSign n = 1 := Iff.rfl

/-- Positive non-vacuity witness: $\mathrm{Sym}^2$ is orthogonal. -/
theorem exists_isOrthogonalSymPower : ∃ n : ℕ, IsOrthogonalSymPower n := ⟨2, by rfl⟩

/-- Negative non-tautology witness: $\mathrm{Sym}^1$ is not orthogonal. -/
theorem exists_not_isOrthogonalSymPower : ∃ n : ℕ, ¬ IsOrthogonalSymPower n :=
  ⟨1, by rw [isOrthogonalSymPower_iff, symPowerSign_def]; decide⟩

/-- $\mathrm{Sym}^n$ is symplectic if and only if $n$ is odd. -/
theorem isSymplecticSymPower_iff_odd (n : ℕ) : IsSymplecticSymPower n ↔ Odd n := by
  rw [isSymplecticSymPower_iff, symPowerSign_def]
  exact neg_one_pow_eq_neg_one_iff_odd (by decide)

/-- $\mathrm{Sym}^n$ is orthogonal if and only if $n$ is even. -/
theorem isOrthogonalSymPower_iff_even (n : ℕ) : IsOrthogonalSymPower n ↔ Even n := by
  rw [isOrthogonalSymPower_iff, symPowerSign_def]
  exact neg_one_pow_eq_one_iff_even (by decide)

/-- Anti-diagonal bilinear form $B_{\mathrm{Sym}, n}(u, v) := \sum_{j=0}^n (-1)^j u_j v_{n-j}$ on
$R^{n+1}$. -/
def symPowerPairing {R : Type*} [CommRing R] {n : ℕ} (u v : Fin (n + 1) → R) : R :=
  ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * u j * v j.rev

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.symPowerPairing`. -/
lemma symPowerPairing_def {R : Type*} [CommRing R] {n : ℕ} (u v : Fin (n + 1) → R) :
    symPowerPairing u v = ∑ j : Fin (n + 1), (-1 : R) ^ (j : ℕ) * u j * v j.rev := by rfl

/-- `PaperLib.NumberTheory.Automorphic.symPowerPairing` vanishes when its left argument is zero. -/
@[simp, grind =]
lemma symPowerPairing_zero_left {R : Type*} [CommRing R] {n : ℕ} (v : Fin (n + 1) → R) :
    symPowerPairing (0 : Fin (n + 1) → R) v = 0 := by simp [symPowerPairing_def]

/-- `PaperLib.NumberTheory.Automorphic.symPowerPairing` vanishes when its right argument is zero.
-/
@[simp, grind =]
lemma symPowerPairing_zero_right {R : Type*} [CommRing R] {n : ℕ} (u : Fin (n + 1) → R) :
    symPowerPairing u (0 : Fin (n + 1) → R) = 0 := by simp [symPowerPairing_def]

/-- Left additivity of `PaperLib.NumberTheory.Automorphic.symPowerPairing`. -/
lemma symPowerPairing_add_left {R : Type*} [CommRing R] {n : ℕ}
    (u₁ u₂ v : Fin (n + 1) → R) :
    symPowerPairing (u₁ + u₂) v = symPowerPairing u₁ v + symPowerPairing u₂ v := by
  simp only [symPowerPairing_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left scalar linearity of `PaperLib.NumberTheory.Automorphic.symPowerPairing`. -/
lemma symPowerPairing_smul_left {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (u v : Fin (n + 1) → R) :
    symPowerPairing (c • u) v = c * symPowerPairing u v := by
  simp only [symPowerPairing_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right additivity of `PaperLib.NumberTheory.Automorphic.symPowerPairing`. -/
lemma symPowerPairing_add_right {R : Type*} [CommRing R] {n : ℕ}
    (u v₁ v₂ : Fin (n + 1) → R) :
    symPowerPairing u (v₁ + v₂) = symPowerPairing u v₁ + symPowerPairing u v₂ := by
  simp only [symPowerPairing_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right scalar linearity of `PaperLib.NumberTheory.Automorphic.symPowerPairing`. -/
lemma symPowerPairing_smul_right {R : Type*} [CommRing R] {n : ℕ}
    (c : R) (u v : Fin (n + 1) → R) :
    symPowerPairing u (c • v) = c * symPowerPairing u v := by
  simp only [symPowerPairing_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bundled $R$-bilinear form `LinearMap.BilinForm` on $R^{n+1}$ associated to
`PaperLib.NumberTheory.Automorphic.symPowerPairing`. -/
def symPowerPairingBilin (R : Type*) [CommRing R] (n : ℕ) :
    LinearMap.BilinForm R (Fin (n + 1) → R) :=
  LinearMap.mk₂ R symPowerPairing symPowerPairing_add_left symPowerPairing_smul_left
    symPowerPairing_add_right symPowerPairing_smul_right

/-- Evaluation formula for `PaperLib.NumberTheory.Automorphic.symPowerPairingBilin`. -/
@[simp, grind =]
lemma symPowerPairingBilin_apply {R : Type*} [CommRing R] (n : ℕ) (u v : Fin (n + 1) → R) :
    symPowerPairingBilin R n u v = symPowerPairing u v := by rfl

/-- Transpose symmetry $B_{\mathrm{Sym}, n}(v, u) = (-1)^n B_{\mathrm{Sym}, n}(u, v)$ of the
anti-diagonal symmetric-power bilinear form. -/
theorem symPowerPairing_swap {R : Type*} [CommRing R] {n : ℕ} (u v : Fin (n + 1) → R) :
    symPowerPairing v u = (-1 : R) ^ n * symPowerPairing u v := by
  rw [symPowerPairing_def, symPowerPairing_def, ← Equiv.sum_comp (Fin.revPerm (n := n + 1)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  set k : ℕ := j.val
  have hle : k ≤ n := Nat.lt_succ_iff.mp j.isLt
  have hpow : (-1 : R) ^ (n + 1 - (k + 1)) = (-1 : R) ^ n * (-1 : R) ^ k := by
    rw [Nat.succ_sub_succ n k]
    nth_rw 2 [← Nat.sub_add_cancel hle]
    rw [pow_add, mul_assoc, ← sq, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hpow]
  ring

/-- When $n$ is odd, `PaperLib.NumberTheory.Automorphic.symPowerPairing` is
alternating/skew-symmetric: $B_{\mathrm{Sym}, n}(v, u) = -B_{\mathrm{Sym}, n}(u, v)$. -/
theorem symPowerPairing_swap_of_odd {R : Type*} [CommRing R] {n : ℕ} (hn : Odd n)
    (u v : Fin (n + 1) → R) : symPowerPairing v u = -symPowerPairing u v := by
  rw [symPowerPairing_swap, hn.neg_one_pow, neg_one_mul]

/-- When $n$ is even, `PaperLib.NumberTheory.Automorphic.symPowerPairing` is symmetric:
$B_{\mathrm{Sym}, n}(v, u) = B_{\mathrm{Sym}, n}(u, v)$. -/
theorem symPowerPairing_swap_of_even {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    (u v : Fin (n + 1) → R) : symPowerPairing v u = symPowerPairing u v := by
  rw [symPowerPairing_swap, hn.neg_one_pow, one_mul]

end SymmetricPowerPairing

section ArthurBlocks

open AutomorphicForm

/-- An Arthur Jordan block $b = (m, d)$ consisting of a cuspidal $\mathrm{GL}_m$ rank $m \ge 1$ and
an $\mathrm{SL}_2(\mathbb{C})$ symmetric-power dimension $d \ge 1$. -/
@[ext] structure ArthurBlock where
  /-- Cuspidal $\mathrm{GL}_m$ rank $m \ge 1$. -/
  cuspDim : ℕ
  /-- $\mathrm{SL}_2(\mathbb{C})$ representation dimension $d \ge 1$. -/
  arthurDim : ℕ
  /-- Positivity $1 \le m$ of the cuspidal rank. -/
  cuspDim_pos : 1 ≤ cuspDim
  /-- Positivity $1 \le d$ of the Arthur dimension. -/
  arthurDim_pos : 1 ≤ arthurDim

/-- Cuspidal rank field projection of `ArthurBlock.mk`. -/
@[simp]
lemma ArthurBlock.mk_cuspDim (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (ArthurBlock.mk m d hm hd).cuspDim = m := by rfl

/-- Arthur dimension field projection of `ArthurBlock.mk`. -/
@[simp]
lemma ArthurBlock.mk_arthurDim (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (ArthurBlock.mk m d hm hd).arthurDim = d := by rfl

/-- Decidable equality on `PaperLib.NumberTheory.Automorphic.ArthurBlock`. -/
instance instDecidableEqArthurBlock : DecidableEq ArthurBlock :=
  fun a b ↦ decidable_of_iff (a.cuspDim = b.cuspDim ∧ a.arthurDim = b.arthurDim)
    ArthurBlock.ext_iff.symm

/-- `PaperLib.NumberTheory.Automorphic.ArthurBlock` is nontrivial, witnessed by $(2, 1)$ and
$(1, 2)$. -/
instance instNontrivialArthurBlock : Nontrivial ArthurBlock :=
  ⟨⟨2, 1, by decide, by decide⟩, ⟨1, 2, by decide, by decide⟩, by decide⟩

/-- Total endoscopic rank contribution $m d$ of an Arthur Jordan block $b = (m, d)$. -/
def ArthurBlock.totalDim (b : ArthurBlock) : ℕ := b.cuspDim * b.arthurDim

/-- Definitional equation for `ArthurBlock.totalDim`. -/
lemma ArthurBlock.totalDim_def (b : ArthurBlock) : b.totalDim = b.cuspDim * b.arthurDim := by rfl

/-- Total dimension of `ArthurBlock.mk m d hm hd` equals $m \cdot d$. -/
@[simp, grind =]
lemma ArthurBlock.totalDim_mk (m d : ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) :
    (ArthurBlock.mk m d hm hd).totalDim = m * d := by rfl

/-- An `PaperLib.NumberTheory.Automorphic.ArthurBlock` $b = (m, d)$ is tempered if $d = 1$. -/
def ArthurBlock.IsTempered (b : ArthurBlock) : Prop := b.arthurDim = 1

/-- Characterization of `ArthurBlock.IsTempered` as `b.arthurDim = 1`. -/
@[grind =]
lemma ArthurBlock.isTempered_iff (b : ArthurBlock) : b.IsTempered ↔ b.arthurDim = 1 := Iff.rfl

/-- Positive non-vacuity witness: the $\mathrm{GL}_2$ cusp block $(2, 1)$ is tempered. -/
theorem ArthurBlock.exists_isTempered : ∃ b : ArthurBlock, b.IsTempered :=
  ⟨⟨2, 1, by decide, by decide⟩, by rfl⟩

/-- Negative non-tautology witness: the Saito–Kurokawa CAP block $(1, 2)$ is not tempered. -/
theorem ArthurBlock.exists_not_isTempered : ∃ b : ArthurBlock, ¬ b.IsTempered :=
  ⟨⟨1, 2, by decide, by decide⟩, by rw [ArthurBlock.isTempered_iff]; decide⟩

/-- A family of Arthur Jordan blocks $B : I \to \mathrm{ArthurBlock}$ forms a rank-$N$ Arthur
partition if $\sum_{i \in I} m_i d_i = N$. -/
def IsArthurPartition {I : Type*} [Fintype I] (B : I → ArthurBlock) (N : ℕ) : Prop :=
  (∑ i : I, (B i).cuspDim * (B i).arthurDim) = N

/-- Characterization of `PaperLib.NumberTheory.Automorphic.IsArthurPartition`. -/
@[grind =]
lemma isArthurPartition_iff {I : Type*} [Fintype I] (B : I → ArthurBlock) (N : ℕ) :
    IsArthurPartition B N ↔ (∑ i : I, (B i).cuspDim * (B i).arthurDim) = N := Iff.rfl

/-- Canonical rank-$4$ Saito–Kurokawa Arthur blocks $((2, 1), (1, 2))$ indexed by `Fin 2`. -/
@[expose] def saitoKurokawaBlocks : Fin 2 → ArthurBlock
  | 0 => ⟨2, 1, by decide, by decide⟩
  | 1 => ⟨1, 2, by decide, by decide⟩

/-- The $0$-th Saito–Kurokawa block is $(2, 1)$. -/
@[simp, grind =]
lemma saitoKurokawaBlocks_zero : saitoKurokawaBlocks 0 = ⟨2, 1, by decide, by decide⟩ := by rfl

/-- The $1$-st Saito–Kurokawa block is $(1, 2)$. -/
@[simp, grind =]
lemma saitoKurokawaBlocks_one : saitoKurokawaBlocks 1 = ⟨1, 2, by decide, by decide⟩ := by rfl

/-- `PaperLib.NumberTheory.Automorphic.saitoKurokawaBlocks` forms an Arthur partition of rank $4$.
-/
theorem isArthurPartition_saitoKurokawaBlocks : IsArthurPartition saitoKurokawaBlocks 4 := by
  simp [isArthurPartition_iff, Fin.sum_univ_two]

/-- Positive non-vacuity witness for `PaperLib.NumberTheory.Automorphic.IsArthurPartition` on
`Fin 2` at rank $4$. -/
theorem exists_isArthurPartition : ∃ B : Fin 2 → ArthurBlock, IsArthurPartition B 4 :=
  ⟨saitoKurokawaBlocks, isArthurPartition_saitoKurokawaBlocks⟩

/-- Negative non-tautology witness for `PaperLib.NumberTheory.Automorphic.IsArthurPartition` on
`Fin 2` at rank $4$. -/
theorem exists_not_isArthurPartition : ∃ B : Fin 2 → ArthurBlock, ¬ IsArthurPartition B 4 :=
  ⟨fun _ ↦ ⟨1, 1, by decide, by decide⟩, by simp [isArthurPartition_iff]⟩

/-- Shifted block local inverse Euler factor $L_{\mathrm{block}}^{-1}(b, \underline{\alpha},
q_{\mathrm{shift}}, X) := \prod_{j=0}^{d-1} L_{\mathrm{GL}_m}^{-1}(\underline{\alpha},
q_{\mathrm{shift}}(j) X)$. -/
def invArthurBlockFactor {R : Type*} [CommRing R] (b : ArthurBlock)
    (α : Fin b.cuspDim → R) (qShift : ℕ → R) (X : R) : R :=
  ∏ j ∈ Finset.range b.arthurDim, invGLnFactor α (qShift j * X)

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.invArthurBlockFactor`. -/
lemma invArthurBlockFactor_def {R : Type*} [CommRing R] (b : ArthurBlock)
    (α : Fin b.cuspDim → R) (qShift : ℕ → R) (X : R) :
    invArthurBlockFactor b α qShift X =
      ∏ j ∈ Finset.range b.arthurDim, invGLnFactor α (qShift j * X) := by rfl

/-- Evaluating `PaperLib.NumberTheory.Automorphic.invArthurBlockFactor` at $X = 0$ yields $1$. -/
@[simp, grind =]
lemma invArthurBlockFactor_zero {R : Type*} [CommRing R] (b : ArthurBlock)
    (α : Fin b.cuspDim → R) (qShift : ℕ → R) :
    invArthurBlockFactor b α qShift 0 = 1 := by simp [invArthurBlockFactor_def]

/-- Product of shifted block local inverse Euler factors across a finite family $B : I \to
\mathrm{ArthurBlock}$. -/
def invArthurParameterFactor {I R : Type*} [Fintype I] [CommRing R] (B : I → ArthurBlock)
    (α : ∀ i : I, Fin (B i).cuspDim → R) (qShift : I → ℕ → R) (X : R) : R :=
  ∏ i : I, invArthurBlockFactor (B i) (α i) (qShift i) X

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.invArthurParameterFactor`. -/
lemma invArthurParameterFactor_def {I R : Type*} [Fintype I] [CommRing R] (B : I → ArthurBlock)
    (α : ∀ i : I, Fin (B i).cuspDim → R) (qShift : I → ℕ → R) (X : R) :
    invArthurParameterFactor B α qShift X =
      ∏ i : I, invArthurBlockFactor (B i) (α i) (qShift i) X := by rfl

/-- Evaluating `PaperLib.NumberTheory.Automorphic.invArthurParameterFactor` at $X = 0$ yields $1$.
-/
@[simp, grind =]
lemma invArthurParameterFactor_zero {I R : Type*} [Fintype I] [CommRing R] (B : I → ArthurBlock)
    (α : ∀ i : I, Fin (B i).cuspDim → R) (qShift : I → ℕ → R) :
    invArthurParameterFactor B α qShift 0 = 1 := by simp [invArthurParameterFactor_def]

/-- Cuspidal Satake parameters for the Saito–Kurokawa blocks: $(\alpha, \alpha^{-1})$ on $(2, 1)$
and $(1)$ on $(1, 2)$. -/
def saitoKurokawaCuspParams {R : Type*} [CommRing R] (α : Rˣ) :
    ∀ i : Fin 2, Fin (saitoKurokawaBlocks i).cuspDim → R
  | 0 => ![(α : R), ((α⁻¹ : Rˣ) : R)]
  | 1 => ![1]

/-- Canonical Saito–Kurokawa shifts: unshifted $1$ on $(2, 1)$ and $(q^{1/2}, q^{-1/2})$ on
$(1, 2)$. -/
def saitoKurokawaShifts {R : Type*} [CommRing R] (qSqrt : Rˣ) : Fin 2 → ℕ → R
  | 0, _ => 1
  | 1, 0 => (qSqrt : R)
  | 1, _ => ((qSqrt⁻¹ : Rˣ) : R)

/-- Saito–Kurokawa local inverse Euler factor specialization: on $((2, 1), (1, 2))$ with Satake
pair $(\alpha, \alpha^{-1})$ and shifts $(q^{1/2}, q^{-1/2})$, the product of block inverse Euler
factors evaluates to $L_{\mathrm{GL}_2}^{-1}(\alpha, X)(1 - q^{1/2} X)(1 - q^{-1/2} X)$. -/
theorem invArthurParameterFactor_saitoKurokawa {R : Type*} [CommRing R] (α qSqrt : Rˣ) (X : R) :
    invArthurParameterFactor saitoKurokawaBlocks (saitoKurokawaCuspParams α)
        (saitoKurokawaShifts qSqrt) X =
      invGL2Factor α X * (1 - (qSqrt : R) * X) * (1 - ((qSqrt⁻¹ : Rˣ) : R) * X) := by
  rw [invArthurParameterFactor_def, Fin.prod_univ_two, invArthurBlockFactor_def,
    invArthurBlockFactor_def]
  simp only [saitoKurokawaBlocks_zero, saitoKurokawaBlocks_one, ArthurBlock.mk_arthurDim,
    Finset.range_one, Finset.prod_singleton, Finset.prod_range_succ, saitoKurokawaShifts, one_mul]
  dsimp only [saitoKurokawaBlocks]
  simp only [saitoKurokawaCuspParams, invGLnFactor_two_eq_invGL2Factor, invGLnFactor_fin_one]
  ring

/-- Equivalent Saito–Kurokawa factorization as $L_{\mathrm{GL}_2}^{-1}(\alpha, X)\,
L_{\mathrm{GL}_2}^{-1}(q^{1/2}, X)$. -/
theorem invArthurParameterFactor_saitoKurokawa_eq_mul_invGL2Factor {R : Type*} [CommRing R]
    (α qSqrt : Rˣ) (X : R) :
    invArthurParameterFactor saitoKurokawaBlocks (saitoKurokawaCuspParams α)
        (saitoKurokawaShifts qSqrt) X =
      invGL2Factor α X * invGL2Factor qSqrt X := by
  rw [invArthurParameterFactor_saitoKurokawa, mul_assoc, ← invGL2Factor_def]

/-- Global Arthur endoscopic sign vector $(\varepsilon_\psi)_i := \sum_{j \neq i} \min(d_i, d_j)
\varepsilon_{\mathrm{pair}}(i, j) \in \mathbb{Z}/2\mathbb{Z}$. -/
def arthurEndoscopicSignVec {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℕ) (εPair : I → I → ZMod 2) : I → ZMod 2 :=
  fun i ↦ ∑ j ∈ Finset.univ.erase i, min (d i) (d j) • εPair i j

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.arthurEndoscopicSignVec`. -/
lemma arthurEndoscopicSignVec_def {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℕ) (εPair : I → I → ZMod 2) :
    arthurEndoscopicSignVec d εPair =
      fun i ↦ ∑ j ∈ Finset.univ.erase i, min (d i) (d j) • εPair i j := by rfl

/-- Coordinate evaluation formula for
`PaperLib.NumberTheory.Automorphic.arthurEndoscopicSignVec`. -/
@[grind =]
lemma arthurEndoscopicSignVec_apply {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℕ) (εPair : I → I → ZMod 2) (i : I) :
    arthurEndoscopicSignVec d εPair i =
      ∑ j ∈ Finset.univ.erase i, min (d i) (d j) • εPair i j := by rfl

/-- Sum of coordinates of `PaperLib.NumberTheory.Automorphic.arthurEndoscopicSignVec` vanishes in
$\mathbb{Z}/2\mathbb{Z}$ whenever $\varepsilon_{\mathrm{pair}}$ is symmetric. -/
theorem sum_arthurEndoscopicSignVec {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → ℕ) {εPair : I → I → ZMod 2} (hsymm : ∀ i j, εPair i j = εPair j i) :
    ∑ i : I, arthurEndoscopicSignVec d εPair i = 0 := by
  have hsum : (∑ i : I, arthurEndoscopicSignVec d εPair i) =
      ∑ p : I × I, if p.2 = p.1 then 0 else min (d p.1) (d p.2) • εPair p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [arthurEndoscopicSignVec_apply, ← Finset.sum_erase_add Finset.univ
      (f := fun j ↦ if j = i then (0 : ZMod 2) else min (d i) (d j) • εPair i j)
      (Finset.mem_univ i)]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hsum]
  refine Finset.sum_involution (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ _
    dsimp
    by_cases h : b = a
    · subst h; simp
    · have h' : a ≠ b := Ne.symm h
      simp only [h, h', ↓reduceIte]
      rw [min_comm, hsymm b a]
      exact CharTwo.add_self_eq_zero _
  · rintro ⟨a, b⟩ _ hp hswap
    have hne : b ≠ a := fun heq ↦ by subst heq; simp at hp
    exact hne (congrArg Prod.fst hswap)
  · intro _ _; exact Finset.mem_univ _
  · intro p _; exact Prod.swap_swap p

/-- Central triviality $\langle \mathbf{1}, \varepsilon_\psi \rangle_R = 1$ of the global Arthur
endoscopic sign vector for any symmetric pairing $\varepsilon_{\mathrm{pair}}$. -/
theorem signCharacter_one_arthurEndoscopicSignVec {I R : Type*} [Fintype I] [DecidableEq I]
    [CommRing R] (d : I → ℕ) {εPair : I → I → ZMod 2} (hsymm : ∀ i j, εPair i j = εPair j i) :
    signCharacter (R := R) 1 (arthurEndoscopicSignVec d εPair) = 1 := by
  rw [signCharacter_one_left, sum_arthurEndoscopicSignVec d hsymm, ZMod.val_zero, pow_zero]

end ArthurBlocks

section RamanujanBounds

/-- Ramanujan exponent $(d - 1) / 2 \in \mathbb{R}$ of an Arthur Jordan block of dimension $d$. -/
noncomputable def arthurRamanujanExponent (d : ℕ) : ℝ := ((d : ℝ) - 1) / 2

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.arthurRamanujanExponent`. -/
lemma arthurRamanujanExponent_def (d : ℕ) : arthurRamanujanExponent d = ((d : ℝ) - 1) / 2 := by rfl

/-- The Ramanujan exponent of a tempered block ($d = 1$) vanishes. -/
@[simp, grind =]
lemma arthurRamanujanExponent_one : arthurRamanujanExponent 1 = 0 := by
  simp [arthurRamanujanExponent_def]

/-- Weight shift $(d - 1) / 2 - j \in \mathbb{R}$ at index $j$ inside a $d$-dimensional Arthur
block. -/
noncomputable def arthurWeightShift (d j : ℕ) : ℝ := ((d : ℝ) - 1) / 2 - (j : ℝ)

/-- Definitional equation for `PaperLib.NumberTheory.Automorphic.arthurWeightShift`. -/
lemma arthurWeightShift_def (d j : ℕ) :
    arthurWeightShift d j = ((d : ℝ) - 1) / 2 - (j : ℝ) := by rfl

/-- At index $j = 0$, the weight shift equals
`PaperLib.NumberTheory.Automorphic.arthurRamanujanExponent`. -/
@[simp, grind =]
lemma arthurWeightShift_zero_right (d : ℕ) : arthurWeightShift d 0 = arthurRamanujanExponent d := by
  simp [arthurWeightShift_def, arthurRamanujanExponent_def]

/-- For every $d, j \in \mathbb{N}$ with $j < d$ (hence $d \ge 1$),
$|(d - 1)/2 - j| \le (d - 1)/2$. -/
theorem abs_arthurWeightShift_le_arthurRamanujanExponent {d j : ℕ} (hj : j < d) :
    |arthurWeightShift d j| ≤ arthurRamanujanExponent d := by
  rw [arthurWeightShift_def, arthurRamanujanExponent_def, abs_le]
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hjd : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
  constructor <;> linarith

/-- For an `PaperLib.NumberTheory.Automorphic.ArthurBlock` $b = (m, d)$, $(d - 1)/2 = 0$ holds if
and only if $b$ is tempered ($d = 1$). -/
theorem arthurRamanujanExponent_eq_zero_iff_isTempered (b : ArthurBlock) :
    arthurRamanujanExponent b.arthurDim = 0 ↔ b.IsTempered := by
  rw [arthurRamanujanExponent_def, ArthurBlock.isTempered_iff, div_eq_zero_iff, sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact_mod_cast h
    · norm_num at h
  · intro h
    exact Or.inl (by exact_mod_cast h)

end RamanujanBounds

end PaperLib.NumberTheory.Automorphic
