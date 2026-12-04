/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

import TauCeti.RepresentationTheory.CharacterTable.CentralIdempotent
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Representation Characters, Linear Characters, Character Convolution, and Subgroup Vanishing

This module develops finite-dimensional representation characters (`Representation.IsRepCharacter`),
one-dimensional multiplicative linear characters (`Representation.IsLinearCharacter`), irreducible
character convolution and squared-$L^2$ norm identities, and idempotent subgroup character
vanishing for left and right coset averages under standard Lean axioms.

## Main definitions

* `Representation.IsRepCharacter`: predicate identifying trace characters of nonzero
  finite-dimensional representations $G \to \mathrm{End}_k(k^n)$ ($n \ge 1$).
* `Representation.IsLinearCharacter`: predicate identifying characters afforded by monoid
  homomorphisms $G \to k^\times$.

## Main results

* `Representation.IsRepCharacter.of_mem_irreducibleCharacters`,
  `Representation.IsRepCharacter.of_fdRep`, `Representation.IsRepCharacter.one`,
  `Representation.IsRepCharacter.of_monoidHom_units`, `Representation.IsRepCharacter.apply_one`,
  `Representation.IsRepCharacter.map_conj`, `Representation.IsRepCharacter.map_mul_comm`,
  `Representation.IsRepCharacter.conj_apply`, `Representation.IsRepCharacter.norm_apply_le`,
  `Representation.IsRepCharacter.eq_sum_nsmul_irreducibleCharacter`: constructors, conjugacy
  invariance, complex bounds, and irreducible decomposition for representation characters.
* `Representation.IsLinearCharacter.one`, `Representation.IsLinearCharacter.apply_one`,
  `Representation.IsLinearCharacter.map_mul`,
  `Representation.IsLinearCharacter.mem_irreducibleCharacters`,
  `Representation.IsLinearCharacter.isRepCharacter`,
  `Representation.IsLinearCharacter.norm_apply_eq_one`: arithmetic, irreducibility, and
  unimodularity of linear characters.
* `Representation.apply_one_ne_zero_of_mem_irreducibleCharacters`,
  `Representation.sum_mul_inv_of_mem_irreducibleCharacters`,
  `Representation.sum_norm_sq_of_mem_irreducibleCharacters`,
  `Representation.sum_mul_eq_zero_of_isRepCharacter_of_sum_eq_zero`,
  `Representation.mul_sum_eq_zero_of_isRepCharacter_of_sum_eq_zero`,
  `Representation.finsum_mul_eq_zero_of_isRepCharacter_of_finsum_eq_zero`,
  `Representation.finsum_left_mul_eq_zero_of_isRepCharacter_of_finsum_eq_zero`: character
  convolution, squared-norm identity, and idempotent subgroup character vanishing.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer-Verlag, New York, 1977 (`doi:10.1007/978-1-4684-9458-7`, `ISBN 978-0-387-90190-9`).
* I. M. Isaacs, *Character Theory of Finite Groups*, Pure and Applied Mathematics 69, Academic
  Press, New York, 1976 (`doi:10.1016/s0079-8169(08)x6037-4`).
* G. D. James and M. W. Liebeck, *Representations and Characters of Groups*, 2nd ed., Cambridge
  University Press, 2001 (`doi:10.1017/cbo9780511814532`).
-/

public section

namespace Representation

section RepCharacter

/-- A function $\chi \colon G \to k$ is a **representation character** over a field $k$ if it is
the trace character of a nonzero finite-dimensional representation of $G$ on $k^n$ ($n > 0$). -/
@[expose]
def IsRepCharacter (k : Type*) {G : Type*} [Field k] [Monoid G] (χ : G → k) : Prop :=
  ∃ (n : ℕ) (ρ : _root_.Representation k G (Fin n → k)), 0 < n ∧ ρ.character = χ

/-- Definitional equality unfolding `Representation.IsRepCharacter`. -/
theorem isRepCharacter_def (k : Type*) {G : Type*} [Field k] [Monoid G] (χ : G → k) :
    IsRepCharacter k χ =
      (∃ (n : ℕ) (ρ : _root_.Representation k G (Fin n → k)), 0 < n ∧ ρ.character = χ) :=
  (rfl)

/-- Equivalence unfolding `Representation.IsRepCharacter`. -/
theorem isRepCharacter_iff (k : Type*) {G : Type*} [Field k] [Monoid G] (χ : G → k) :
    IsRepCharacter k χ ↔
      ∃ (n : ℕ) (ρ : _root_.Representation k G (Fin n → k)), 0 < n ∧ ρ.character = χ :=
  Iff.rfl

/-- Every irreducible character belongs to `Representation.IsRepCharacter`. -/
theorem IsRepCharacter.of_mem_irreducibleCharacters {k G : Type*} [Field k] [Group G]
    {χ : G → k} (hχ : χ ∈ TauCeti.irreducibleCharacters k G) : IsRepCharacter k χ := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  have hpos : 0 < Module.finrank k (Fin n → k) := hρ.finrank_pos
  rw [Module.finrank_fin_fun] at hpos
  exact ⟨n, ρ, hpos, rfl⟩

/-- The character of any nontrivial `FDRep k G` is a `Representation.IsRepCharacter`. -/
theorem IsRepCharacter.of_fdRep {k G : Type*} [Field k] [Monoid G] (V : FDRep k G)
    [Nontrivial V] : IsRepCharacter k V.character := by
  let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
  let ρ : _root_.Representation k G (Fin (Module.finrank k V) → k) :=
    { toFun g := e.conj (V.ρ g)
      map_one' := by simp [Module.End.one_eq_id, LinearEquiv.conj_id]
      map_mul' g h := by simp [Module.End.mul_eq_comp, LinearEquiv.conj_comp] }
  have he : ∀ g v, e (V.ρ g v) = ρ g (e v) := fun g v ↦ by
    simp [ρ, LinearEquiv.conj_apply_apply]
  refine ⟨Module.finrank k V, ρ, Module.finrank_pos, ?_⟩
  exact (_root_.Representation.char_iso (_root_.Representation.Equiv.mk e fun g ↦
    LinearMap.ext (he g))).symm

/-- The constant function `1` is a representation character of any monoid over any field. -/
theorem IsRepCharacter.one (k G : Type*) [Field k] [Monoid G] :
    IsRepCharacter k (fun _ : G ↦ (1 : k)) := by
  refine ⟨1, _root_.Representation.trivial k G (Fin 1 → k), Nat.zero_lt_one, ?_⟩
  funext g
  simp [_root_.Representation.char_trivial]

/-- Every unit-valued monoid homomorphism $G \to k^\times$ affords a representation character. -/
theorem IsRepCharacter.of_monoidHom_units {k G : Type*} [Field k] [Monoid G] (φ : G →* kˣ) :
    IsRepCharacter k (fun g ↦ (φ g : k)) := by
  let ρ : _root_.Representation k G (Fin 1 → k) :=
    { toFun g := (φ g : k) • LinearMap.id
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' g h := by simp [Module.End.mul_eq_comp, smul_smul, mul_comm] }
  refine ⟨1, ρ, Nat.zero_lt_one, ?_⟩
  funext g
  simp [ρ, _root_.Representation.character]

/-- Every representation character of a monoid evaluates to a positive natural number at `1`. -/
theorem IsRepCharacter.apply_one {k G : Type*} [Field k] [Monoid G] {χ : G → k}
    (hχ : IsRepCharacter k χ) : ∃ d : ℕ, 0 < d ∧ χ 1 = (d : k) := by
  obtain ⟨n, ρ, hn, rfl⟩ := hχ
  exact ⟨n, hn, by simp [_root_.Representation.char_one]⟩

/-- Every representation character of a group is conjugation-invariant. -/
theorem IsRepCharacter.map_conj {k G : Type*} [Field k] [Group G] {χ : G → k}
    (hχ : IsRepCharacter k χ) (g h : G) : χ (h * g * h⁻¹) = χ g := by
  obtain ⟨n, ρ, -, rfl⟩ := hχ
  exact ρ.char_conj g h

/-- Every representation character of a group satisfies $\chi(g h) = \chi(h g)$. -/
theorem IsRepCharacter.map_mul_comm {k G : Type*} [Field k] [Group G] {χ : G → k}
    (hχ : IsRepCharacter k χ) (g h : G) : χ (g * h) = χ (h * g) := by
  simpa [mul_assoc] using hχ.map_conj (h * g) g

end RepCharacter

section ComplexMonoidRepCharacter

variable {G : Type*} [Monoid G] {χ : G → ℂ}

/-- Over `ℂ`, a representation character takes a positive natural value at `1`. -/
theorem IsRepCharacter.apply_one_eq_natCast (hχ : IsRepCharacter ℂ χ) :
    ∃ d : ℕ, 0 < d ∧ χ 1 = (d : ℂ) :=
  hχ.apply_one

/-- Over `ℂ`, every representation character is nonzero at `1`. -/
theorem IsRepCharacter.apply_one_ne_zero (hχ : IsRepCharacter ℂ χ) : χ 1 ≠ 0 := by
  obtain ⟨d, hd, h1⟩ := hχ.apply_one_eq_natCast
  rw [h1]
  exact Nat.cast_ne_zero.mpr hd.ne'

/-- Over `ℂ`, the real part of $\chi(1)$ is strictly positive for any representation character. -/
theorem IsRepCharacter.apply_one_re_pos (hχ : IsRepCharacter ℂ χ) : 0 < (χ 1).re := by
  obtain ⟨d, hd, h1⟩ := hχ.apply_one_eq_natCast
  rw [h1, Complex.natCast_re]
  exact Nat.cast_pos.mpr hd

/-- Over `ℂ`, $\chi(1)$ has vanishing imaginary part for any representation character. -/
theorem IsRepCharacter.apply_one_im_eq_zero (hχ : IsRepCharacter ℂ χ) : (χ 1).im = 0 := by
  obtain ⟨d, -, h1⟩ := hχ.apply_one_eq_natCast
  rw [h1, Complex.natCast_im]

end ComplexMonoidRepCharacter

section ComplexRepCharacter

variable {G : Type*} [Group G] [Finite G] {χ : G → ℂ}

/-- Over `ℂ` for a finite group, complex conjugation of a representation character value equals
evaluation at the inverse: $\overline{\chi(g)} = \chi(g^{-1})$. -/
theorem IsRepCharacter.conj_apply (hχ : IsRepCharacter ℂ χ) (g : G) :
    starRingEnd ℂ (χ g) = χ g⁻¹ := by
  obtain ⟨n, ρ, -, rfl⟩ := hχ
  exact FDRep.conj_char (FDRep.of ρ) g

/-- Over `ℂ` for a finite group, every value of a representation character has norm bounded by
$\mathrm{Re}(\chi(1))$. -/
theorem IsRepCharacter.norm_apply_le (hχ : IsRepCharacter ℂ χ) (g : G) : ‖χ g‖ ≤ (χ 1).re := by
  obtain ⟨n, ρ, -, rfl⟩ := hχ
  simpa [FDRep.of_ρ', Representation.char_one] using FDRep.norm_char_le_finrank (FDRep.of ρ) g

/-- Over `ℂ` for a finite group, any `IsRepCharacter ℂ χ` decomposes as a nontrivial
$\mathbb{N}$-linear combination of the enumerated irreducible characters. -/
theorem IsRepCharacter.eq_sum_nsmul_irreducibleCharacter (hχ : IsRepCharacter ℂ χ) :
    ∃ c : Fin (Nat.card (ConjClasses G)) → ℕ,
      (∃ i, 0 < c i) ∧ χ = ∑ i, c i • TauCeti.irreducibleCharacter ℂ i := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨n, ρ, hn, hchar⟩ := hχ
  have hdec := TauCeti.character_eq_sum_nsmul_irreducibleCharacter (k := ℂ) (FDRep.of ρ)
  let c : Fin (Nat.card (ConjClasses G)) → ℕ := fun i ↦
    Module.finrank ℂ (_root_.Representation.IntertwiningMap (FDRep.of ρ).ρ
      (TauCeti.irreducibleRepresentation ℂ i))
  have hsum : χ = ∑ i, c i • TauCeti.irreducibleCharacter ℂ i := by
    rw [← hchar]
    exact hdec
  refine ⟨c, ?_, hsum⟩
  by_contra hzero
  push Not at hzero
  have h0 : ∀ i, c i = 0 := fun i ↦ Nat.eq_zero_of_le_zero (hzero i)
  have h1 : χ 1 = 0 := by
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
  exact IsRepCharacter.apply_one_ne_zero ⟨n, ρ, hn, hchar⟩ h1

end ComplexRepCharacter

section LinearCharacter

/-- A function $\chi \colon G \to k$ is a **linear character** if it comes from a monoid
homomorphism $G \to k^\times$. -/
@[expose]
def IsLinearCharacter (k : Type*) {G : Type*} [CommSemiring k] [Monoid G] (χ : G → k) : Prop :=
  ∃ φ : G →* kˣ, ∀ g, χ g = (φ g : k)

/-- Definitional equality unfolding `Representation.IsLinearCharacter`. -/
theorem isLinearCharacter_def (k : Type*) {G : Type*} [CommSemiring k] [Monoid G] (χ : G → k) :
    IsLinearCharacter k χ = (∃ φ : G →* kˣ, ∀ g, χ g = (φ g : k)) :=
  (rfl)

/-- Equivalence unfolding `Representation.IsLinearCharacter`. -/
theorem isLinearCharacter_iff (k : Type*) {G : Type*} [CommSemiring k] [Monoid G] (χ : G → k) :
    IsLinearCharacter k χ ↔ ∃ φ : G →* kˣ, ∀ g, χ g = (φ g : k) :=
  Iff.rfl

/-- The constant-one function is a linear character of any monoid. -/
theorem IsLinearCharacter.one (k G : Type*) [CommSemiring k] [Monoid G] :
    IsLinearCharacter k (fun _ : G ↦ (1 : k)) :=
  ⟨1, fun _ ↦ rfl⟩

/-- Any linear character maps the identity to `1`. -/
theorem IsLinearCharacter.apply_one {k G : Type*} [CommSemiring k] [Monoid G] {χ : G → k}
    (hχ : IsLinearCharacter k χ) : χ 1 = 1 := by
  obtain ⟨φ, hφ⟩ := hχ
  simp [hφ]

/-- Any linear character is multiplicative. -/
theorem IsLinearCharacter.map_mul {k G : Type*} [CommSemiring k] [Monoid G] {χ : G → k}
    (hχ : IsLinearCharacter k χ) (g h : G) : χ (g * h) = χ g * χ h := by
  obtain ⟨φ, hφ⟩ := hχ
  simp [hφ]

/-- Over a field, every linear character of a group is an irreducible character. -/
theorem IsLinearCharacter.mem_irreducibleCharacters {k G : Type*} [Field k] [Group G]
    {χ : G → k} (hχ : IsLinearCharacter k χ) : χ ∈ TauCeti.irreducibleCharacters k G := by
  obtain ⟨φ, hφ⟩ := hχ
  have hchar : (_root_.Representation.ofLinearCharacter φ).character = χ := by
    funext g
    rw [_root_.Representation.char_ofLinearCharacter, hφ g]
  have := _root_.Representation.isIrreducible_ofLinearCharacter (k := k) φ
  exact hchar ▸
    TauCeti.character_mem_irreducibleCharacters (_root_.Representation.ofLinearCharacter φ)

/-- Over a field, every linear character is a representation character. -/
theorem IsLinearCharacter.isRepCharacter {k G : Type*} [Field k] [Monoid G] {χ : G → k}
    (hχ : IsLinearCharacter k χ) : IsRepCharacter k χ := by
  obtain ⟨φ, hφ⟩ := hχ
  have heq : (fun g ↦ (φ g : k)) = χ := funext fun g ↦ (hφ g).symm
  exact heq ▸ IsRepCharacter.of_monoidHom_units φ

/-- Over `ℂ` for a finite group, every value of a linear character lies on the unit circle. -/
theorem IsLinearCharacter.norm_apply_eq_one {G : Type*} [Group G] [Finite G] {χ : G → ℂ}
    (hχ : IsLinearCharacter ℂ χ) (g : G) : ‖χ g‖ = 1 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨φ, hφ⟩ := hχ
  rw [hφ g]
  have hpow : ((φ g : ℂˣ) : ℂ) ^ Fintype.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_pos.ne'

end LinearCharacter

section ConvolutionVanishing

/-- An irreducible character over an algebraically closed field whose characteristic does not
divide `|G|` is nonzero at `1`. -/
theorem apply_one_ne_zero_of_mem_irreducibleCharacters {k G : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Finite G] [Invertible (Nat.card G : k)] {χ : G → k}
    (hχ : χ ∈ TauCeti.irreducibleCharacters k G) : χ 1 ≠ 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  have hcent := TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one ρ ρ
  rw [ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩, mul_one] at hcent
  exact right_ne_zero_of_mul (hcent.trans_ne (isUnit_of_invertible (Nat.card G : k)).ne_zero)

/-- Character convolution identity for irreducible characters:
$\sum_{g \in G} \chi(g)\,\chi(\sigma g^{-1}) = \frac{|G|}{\chi(1)} \chi(\sigma)$. -/
theorem sum_mul_inv_of_mem_irreducibleCharacters {k G : Type*} [Field k] [IsAlgClosed k]
    [Group G] [Fintype G] [Invertible (Nat.card G : k)] {χ : G → k}
    (hχ : χ ∈ TauCeti.irreducibleCharacters k G) (σ : G) :
    ∑ g : G, χ g * χ (σ * g⁻¹) = (Nat.card G : k) / χ 1 * χ σ := by
  obtain ⟨n, ρ, hρ, rfl⟩ := TauCeti.mem_irreducibleCharacters_iff.mp hχ
  have htr := TauCeti.Representation.trace_mul_asAlgebraHom_characterSum ρ ρ σ⁻¹
  rw [inv_inv, ← TauCeti.Representation.characterSumCenter_coe ρ,
    TauCeti.Representation.asAlgebraHom_center ρ] at htr
  have hcent := TauCeti.Representation.centralCharacter_characterSumCenter_mul_character_one ρ ρ
  rw [ite_eq_left ⟨_root_.Representation.Equiv.refl ρ⟩, mul_one] at hcent
  have h1 : ρ.character 1 ≠ 0 := (_root_.Representation.isUnit_char_one ρ).ne_zero
  have hval : TauCeti.Representation.centralCharacter ρ
      (TauCeti.Representation.characterSumCenter ρ) = (Nat.card G : k) / ρ.character 1 :=
    eq_div_of_mul_eq h1 hcent
  have hsum : ∑ g : G, ρ.character g⁻¹ * ρ.character (σ * g) =
      (Nat.card G : k) / ρ.character 1 * ρ.character σ := by
    rw [← htr, ← Module.End.one_eq_id, mul_smul_comm, mul_one, map_smul, smul_eq_mul, hval]
    rfl
  rw [← hsum]
  exact (Equiv.sum_comp (Equiv.inv G) (fun g ↦ ρ.character g * ρ.character (σ * g⁻¹))).symm.trans
    (Finset.sum_congr rfl fun g _ ↦ by simp)

/-- Squared-norm identity for complex irreducible characters:
$\sum_{g \in G} \|\chi(g)\|^2 = |G|$. -/
theorem sum_norm_sq_of_mem_irreducibleCharacters {G : Type*} [Group G] [Fintype G] {χ : G → ℂ}
    (hχ : χ ∈ TauCeti.irreducibleCharacters ℂ G) :
    ∑ g : G, ‖χ g‖ ^ 2 = (Fintype.card G : ℝ) := by
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hconv := sum_mul_inv_of_mem_irreducibleCharacters hχ 1
  have h1 : χ 1 ≠ 0 := apply_one_ne_zero_of_mem_irreducibleCharacters hχ
  simp only [one_mul] at hconv
  rw [div_mul_cancel₀ _ h1] at hconv
  have hrep := IsRepCharacter.of_mem_irreducibleCharacters hχ
  have hterm : ∀ g : G, χ g * χ g⁻¹ = ((‖χ g‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
    rw [← hrep.conj_apply g, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  simp_rw [hterm] at hconv
  have hre := congrArg Complex.re hconv
  simp only [Complex.re_sum, Complex.ofReal_re, Complex.natCast_re] at hre
  simpa [Nat.card_eq_fintype_card] using hre

/-- **Subgroup character vanishing (left cosets)**: if $\chi$ is a representation character over a
characteristic-zero field and $\sum_{h \in H} \chi(h) = 0$ on a finite subgroup $H \le G$, then
$\sum_{h \in H} \chi(h g) = 0$ for every $g \in G$. -/
theorem sum_mul_eq_zero_of_isRepCharacter_of_sum_eq_zero {k G : Type*} [Field k] [CharZero k]
    [Group G] {H : Subgroup G} [Fintype H] {χ : G → k} (hχ : IsRepCharacter k χ)
    (hsum : ∑ h : H, χ h.1 = 0) (g : G) :
    ∑ h : H, χ (h.1 * g) = 0 := by
  obtain ⟨n, ρ, -, rfl⟩ := hχ
  have hcard : (Fintype.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  -- Step 1: Form the normalized group-average endomorphism `P` and verify it is idempotent.
  let P : Module.End k (Fin n → k) := (Fintype.card H : k)⁻¹ • ∑ h : H, ρ h.1
  have hidem : IsIdempotentElem P := by
    change P * P = P
    calc P * P
        = ((Fintype.card H : k)⁻¹ * (Fintype.card H : k)⁻¹) •
            ∑ h₁ : H, ∑ h₂ : H, ρ h₁.1 * ρ h₂.1 := by
          simp only [P, smul_mul_smul_comm, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun h₁ _ ↦ Finset.mul_sum _ _ _
      _ = ((Fintype.card H : k)⁻¹ * (Fintype.card H : k)⁻¹) •
            ∑ _ : H, ∑ u : H, ρ u.1 := by
          congr 1
          refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
          refine (Finset.sum_congr rfl fun h₂ _ ↦ ?_).trans
            (Equiv.sum_comp (Equiv.mulLeft h₁) (fun u : H ↦ ρ u.1))
          change ρ h₁.1 * ρ h₂.1 = ρ (h₁ * h₂).1
          rw [Subgroup.coe_mul, _root_.map_mul]
      _ = ((Fintype.card H : k)⁻¹ * (Fintype.card H : k)⁻¹ * (Fintype.card H : k)) •
            ∑ u : H, ρ u.1 := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
            mul_assoc]
      _ = P := by
          rw [inv_mul_cancel_right₀ hcard]
  -- Step 2: Vanishing trace of an idempotent in characteristic zero forces `P = 0`.
  have htr : LinearMap.trace k (Fin n → k) P = 0 := by
    simp only [P, map_smul, map_sum, smul_eq_mul]
    rw [show (∑ h : H, LinearMap.trace k (Fin n → k) (ρ h.1)) = ∑ h : H, ρ.character h.1 from rfl,
      hsum, mul_zero]
  have hP0 : P = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hidem htr
  -- Step 3: Evaluate `trace (P * ρ g) = 0` to obtain left-coset character vanishing.
  have hPg : LinearMap.trace k (Fin n → k) (P * ρ g) = 0 := by rw [hP0, zero_mul, map_zero]
  simp only [P, smul_mul_assoc, Finset.sum_mul, map_smul, map_sum, smul_eq_mul] at hPg
  have hPg' : (Fintype.card H : k)⁻¹ * ∑ h : H, ρ.character (h.1 * g) = 0 := by
    refine hPg.symm.trans (congrArg _ (Finset.sum_congr rfl fun h _ ↦ ?_)) |>.symm
    rw [← _root_.map_mul ρ]
    rfl
  exact (mul_eq_zero.mp hPg').resolve_left (inv_ne_zero hcard)

/-- **Subgroup character vanishing (right cosets)**: if $\chi$ is a representation character over a
characteristic-zero field and $\sum_{h \in H} \chi(h) = 0$ on a finite subgroup $H \le G$, then
$\sum_{h \in H} \chi(g h) = 0$ for every $g \in G$. -/
theorem mul_sum_eq_zero_of_isRepCharacter_of_sum_eq_zero {k G : Type*} [Field k] [CharZero k]
    [Group G] {H : Subgroup G} [Fintype H] {χ : G → k} (hχ : IsRepCharacter k χ)
    (hsum : ∑ h : H, χ h.1 = 0) (g : G) :
    ∑ h : H, χ (g * h.1) = 0 := by
  rw [← sum_mul_eq_zero_of_isRepCharacter_of_sum_eq_zero hχ hsum g]
  exact Finset.sum_congr rfl fun h _ ↦ hχ.map_mul_comm g h.1

/-- `finsum` variant of `Representation.sum_mul_eq_zero_of_isRepCharacter_of_sum_eq_zero`. -/
theorem finsum_mul_eq_zero_of_isRepCharacter_of_finsum_eq_zero {k G : Type*} [Field k] [CharZero k]
    [Group G] {H : Subgroup G} [Finite H] {χ : G → k} (hχ : IsRepCharacter k χ)
    (hsum : ∑ᶠ h : H, χ h.1 = 0) (g : G) :
    ∑ᶠ h : H, χ (h.1 * g) = 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [finsum_eq_sum_of_fintype] at hsum ⊢
  exact sum_mul_eq_zero_of_isRepCharacter_of_sum_eq_zero hχ hsum g

/-- `finsum` variant of `Representation.mul_sum_eq_zero_of_isRepCharacter_of_sum_eq_zero`. -/
theorem finsum_left_mul_eq_zero_of_isRepCharacter_of_finsum_eq_zero {k G : Type*} [Field k]
    [CharZero k] [Group G] {H : Subgroup G} [Finite H] {χ : G → k} (hχ : IsRepCharacter k χ)
    (hsum : ∑ᶠ h : H, χ h.1 = 0) (g : G) :
    ∑ᶠ h : H, χ (g * h.1) = 0 := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  rw [finsum_eq_sum_of_fintype] at hsum ⊢
  exact mul_sum_eq_zero_of_isRepCharacter_of_sum_eq_zero hχ hsum g

end ConvolutionVanishing

end Representation
