module

public import PaperLib.Combinatorics.Additive.SpectralSet.Defs

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Discrete Fourier Transform of Subsets, Parseval Packing, and Chinese Remainder Splitting

This module develops the discrete Fourier-analytic characterizations of translational tilings and
complex character spectra on finite commutative additive groups, together with Chinese Remainder
identification and downward `PaperLib.AddCommGroup.SpectralToTile` propagation on coprime cyclic
groups:

1. **Subset Fourier transform and Plancherel identity**: `PaperLib.AddCommGroup.setFourierTransform`
   defines $\widehat{\mathbf{1}_A}(\chi) = \sum_{a \in A} (-\chi)(a)$ on `AddChar G ℂ`, relates
   it on finite groups to conjugate character sums
   (`PaperLib.AddCommGroup.setFourierTransform_eq_sum_star`), and proves Parseval's identity
   `PaperLib.AddCommGroup.sum_norm_sq_setFourierTransform`
   ($\sum_{\chi \in \widehat{G}} |\widehat{\mathbf{1}_A}(\chi)|^2 = |G|\,|A|$).
2. **Fourier support characterization of translational tilings**:
   `PaperLib.AddCommGroup.isComplement_iff_card_mul_and_setFourierTransform_mul_eq_zero` and
   `PaperLib.AddCommGroup.isTranslationalTile_iff_exists_setFourierTransform_mul_eq_zero`
   characterize $A \oplus B = G$ on a finite abelian group by $|A|\,|B| = |G|$ and vanishing of
   $\widehat{\mathbf{1}_A}(\chi)\,\widehat{\mathbf{1}_B}(\chi)$ on all $\chi \ne 0$.
3. **Parseval packing characterization of character spectra**:
   `PaperLib.AddCommGroup.isCharSpectrum_iff_sum_norm_sq_setFourierTransform` proves that for a
   nonempty subset $A \subseteq G$, $\Lambda \subseteq \widehat{G}$ satisfies
   `PaperLib.AddCommGroup.IsCharSpectrum` if and only if
   $\sum_{\chi \in \Lambda} |\widehat{\mathbf{1}_A}(\chi - \psi)|^2 = |A|^2$ for all
   $\psi \in \widehat{G}$.
4. **Chinese Remainder splitting on `ZMod (m * n)`**: for coprime moduli $m, n$,
   `PaperLib.ZMod.spectralToTile_mul_iff_prod`, `PaperLib.ZMod.tileToSpectral_mul_iff_prod`, and
   `PaperLib.ZMod.fugledeConjectureOn_mul_iff_prod` identify the Fuglede predicates on
   `ZMod (m * n)` with those on `ZMod m × ZMod n`, and
   `PaperLib.ZMod.spectralToTile_left_of_coprime` and
   `PaperLib.ZMod.spectralToTile_right_of_coprime` deduce downward inheritance of `SpectralToTile`.

## Main declarations

* `PaperLib.AddCommGroup.setFourierTransform`, `PaperLib.AddCommGroup.setFourierTransform_def`,
  `PaperLib.AddCommGroup.setFourierTransform_apply`,
  `PaperLib.AddCommGroup.setFourierTransform_empty`,
  `PaperLib.AddCommGroup.setFourierTransform_zero`,
  `PaperLib.AddCommGroup.setFourierTransform_eq_sum_star`,
  `PaperLib.AddCommGroup.sum_norm_sq_setFourierTransform`.
* `PaperLib.AddCommGroup.isComplement_iff_card_mul_and_setFourierTransform_mul_eq_zero`,
  `PaperLib.AddCommGroup.isTranslationalTile_iff_exists_setFourierTransform_mul_eq_zero`,
  `PaperLib.AddCommGroup.isCharSpectrum_iff_sum_norm_sq_setFourierTransform`.
* `PaperLib.ZMod.spectralToTile_mul_iff_prod`, `PaperLib.ZMod.tileToSpectral_mul_iff_prod`,
  `PaperLib.ZMod.fugledeConjectureOn_mul_iff_prod`,
  `PaperLib.ZMod.spectralToTile_left_of_coprime`,
  `PaperLib.ZMod.spectralToTile_right_of_coprime`.
-/

public section

namespace PaperLib

namespace AddCommGroup

section SetFourierBasic

variable {G : Type*} [AddCommGroup G]

/-- The discrete Fourier transform $\widehat{\mathbf{1}_A} : \widehat{G} \to \mathbb{C}$ of a finite
subset $A \subseteq G$, defined by $\widehat{\mathbf{1}_A}(\chi) = \sum_{a \in A} (-\chi)(a)$. -/
@[expose] def setFourierTransform (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  ∑ a ∈ A, (-χ) a

theorem setFourierTransform_def (A : Finset G) :
    setFourierTransform A = fun χ ↦ ∑ a ∈ A, (-χ) a :=
  rfl

@[grind =]
theorem setFourierTransform_apply (A : Finset G) (χ : AddChar G ℂ) :
    setFourierTransform A χ = ∑ a ∈ A, (-χ) a :=
  rfl

@[simp]
theorem setFourierTransform_empty (χ : AddChar G ℂ) :
    setFourierTransform (∅ : Finset G) χ = 0 := by
  simp [setFourierTransform_apply]

@[simp]
theorem setFourierTransform_zero (A : Finset G) :
    setFourierTransform A 0 = (A.card : ℂ) := by
  simp [setFourierTransform_apply]

private lemma setFourierTransform_sub (A : Finset G) (χ ψ : AddChar G ℂ) :
    setFourierTransform A (χ - ψ) = ∑ a ∈ A, (ψ - χ) a := by
  rw [setFourierTransform_apply, neg_sub]

private lemma setFourierTransform_mul_eq_sum_prod (A B : Finset G) (χ : AddChar G ℂ) :
    setFourierTransform A χ * setFourierTransform B χ = ∑ p ∈ A ×ˢ B, (-χ) (p.1 + p.2) := by
  rw [setFourierTransform_apply, setFourierTransform_apply, Finset.sum_mul_sum,
    ← Finset.sum_product']
  exact Finset.sum_congr rfl fun _ _ ↦ ((-χ).map_add_eq_mul _ _).symm

end SetFourierBasic

section SetFourierFinite

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- On a finite commutative additive group $G$, the subset Fourier transform evaluates to the
conjugate character sum $\widehat{\mathbf{1}_A}(\chi) = \sum_{a \in A} \overline{\chi(a)}$. -/
theorem setFourierTransform_eq_sum_star (A : Finset G) (χ : AddChar G ℂ) :
    setFourierTransform A χ = ∑ a ∈ A, star (χ a) := by
  rw [setFourierTransform_apply]
  exact Finset.sum_congr rfl fun a _ ↦ (PaperLib.AddChar.star_apply_eq_neg_apply χ a).symm

private lemma star_setFourierTransform_eq_sum (A : Finset G) (χ : AddChar G ℂ) :
    star (setFourierTransform A χ) = ∑ a ∈ A, χ a := by
  rw [setFourierTransform_eq_sum_star, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ star_star (χ a)

private lemma norm_sq_setFourierTransform_eq (A : Finset G) (χ : AddChar G ℂ) :
    (‖setFourierTransform A χ‖ ^ 2 : ℂ) = ∑ x ∈ A ×ˢ A, χ (x.2 - x.1) := by
  rw [← Complex.mul_conj', ← Complex.star_def, star_setFourierTransform_eq_sum,
    setFourierTransform_apply, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [AddChar.neg_apply, ← χ.map_add_eq_mul, neg_add_eq_sub]

end SetFourierFinite

section ParsevalAndTiling

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Plancherel / Parseval identity** for subset Fourier transforms on a finite abelian group:
$\sum_{\chi \in \widehat{G}} |\widehat{\mathbf{1}_A}(\chi)|^2 = |G|\,|A|$. -/
theorem sum_norm_sq_setFourierTransform (A : Finset G) :
    ∑ χ : AddChar G ℂ, ‖setFourierTransform A χ‖ ^ 2 = (Fintype.card G : ℝ) * (A.card : ℝ) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_sq_setFourierTransform_eq]
  rw [Finset.sum_comm, Finset.sum_product]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero, eq_comm]
  have hrow : ∀ a₁ ∈ A,
      (∑ a₂ ∈ A, if a₁ = a₂ then (Fintype.card G : ℂ) else 0) = (Fintype.card G : ℂ) :=
    fun a₁ ha₁ ↦ by rw [Finset.sum_ite_eq]; simp [ha₁]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Fourier support characterization of translational tilings** on a finite abelian group:
`AddSubgroup.IsComplement (A : Set G) (B : Set G)` holds if and only if $|A|\,|B| = |G|$ and
$\widehat{\mathbf{1}_A}(\chi)\,\widehat{\mathbf{1}_B}(\chi) = 0$ for every nonzero character
$\chi \in \widehat{G}$. -/
theorem isComplement_iff_card_mul_and_setFourierTransform_mul_eq_zero {A B : Finset G} :
    AddSubgroup.IsComplement (A : Set G) (B : Set G) ↔
      A.card * B.card = Fintype.card G ∧
        ∀ χ : AddChar G ℂ, χ ≠ 0 → setFourierTransform A χ * setFourierTransform B χ = 0 := by
  classical
  refine ⟨fun hcomp ↦ ⟨by simpa [Nat.card_eq_fintype_card] using hcomp.card_mul_card,
    fun χ hχ ↦ ?_⟩, fun ⟨hcard, hfour⟩ ↦ ?_⟩
  · rw [setFourierTransform_mul_eq_sum_prod, ← Finset.sum_attach (A ×ˢ B)]
    have hbij_sum : (∑ p ∈ (A ×ˢ B).attach, (-χ) (p.1.1 + p.1.2)) = ∑ g : G, (-χ) g := by
      refine Fintype.sum_bijective
        (fun p : {x // x ∈ A ×ˢ B} ↦ p.1.1 + p.1.2) ⟨?_, ?_⟩ _ _ fun _ ↦ rfl
      · intro p₁ p₂ heq
        rcases Finset.mem_product.mp p₁.2 with ⟨ha₁, hb₁⟩
        rcases Finset.mem_product.mp p₂.2 with ⟨ha₂, hb₂⟩
        have huniq := hcomp.1 (a₁ := (⟨p₁.1.1, ha₁⟩, ⟨p₁.1.2, hb₁⟩))
          (a₂ := (⟨p₂.1.1, ha₂⟩, ⟨p₂.1.2, hb₂⟩)) heq
        rcases Prod.ext_iff.mp huniq with ⟨heq₁, heq₂⟩
        exact Subtype.ext (Prod.ext (congrArg Subtype.val heq₁) (congrArg Subtype.val heq₂))
      · intro g
        obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hsum⟩ := hcomp.2 g
        exact ⟨⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩⟩, hsum⟩
    rw [hbij_sum]
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr (neg_ne_zero.mpr hχ)
  · rw [AddSubgroup.isComplement_iff_existsUnique]
    intro g
    have hrep : ((A ×ˢ B).filter fun p ↦ p.1 + p.2 = g).card = 1 := by
      have hspatial : (∑ χ : AddChar G ℂ, setFourierTransform A χ * setFourierTransform B χ * χ g) =
          (((A ×ˢ B).filter fun p ↦ p.1 + p.2 = g).card : ℂ) * (Fintype.card G : ℂ) := by
        have hterm : ∀ χ : AddChar G ℂ, setFourierTransform A χ * setFourierTransform B χ * χ g =
            ∑ p ∈ A ×ˢ B, χ (g - (p.1 + p.2)) := fun χ ↦ by
          rw [setFourierTransform_mul_eq_sum_prod, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [AddChar.neg_apply, ← χ.map_add_eq_mul, neg_add_eq_sub]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero, eq_comm (a := g)]
        rw [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, Finset.sum_const_zero, add_zero]
      have hfreq : (∑ χ : AddChar G ℂ, setFourierTransform A χ * setFourierTransform B χ * χ g) =
          ((1 : ℕ) : ℂ) * (Fintype.card G : ℂ) := by
        rw [Finset.sum_eq_single (0 : AddChar G ℂ)]
        · simp [← Nat.cast_mul, hcard]
        · intro χ _ hχ
          rw [hfour χ hχ, zero_mul]
        · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
      have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hG_ne (hspatial.symm.trans hfreq))
    obtain ⟨⟨a, b⟩, hsingleton⟩ := Finset.card_eq_one.mp hrep
    have hmem : (a, b) ∈ (A ×ˢ B).filter fun p ↦ p.1 + p.2 = g :=
      hsingleton ▸ Finset.mem_singleton_self (a, b)
    rcases Finset.mem_filter.mp hmem with ⟨hab, hsum⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hsum, ?_⟩
    rintro ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ hsum'
    have hmem' : (a', b') ∈ ({(a, b)} : Finset (G × G)) := by
      rw [← hsingleton]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha', hb'⟩, hsum'⟩
    rcases Prod.ext_iff.mp (Finset.mem_singleton.mp hmem') with ⟨rfl, rfl⟩
    rfl

/-- On a finite abelian group $G$, a subset $A \subseteq G$ is a translational tile if and only if
there exists $B \subseteq G$ with $|A|\,|B| = |G|$ and
$\widehat{\mathbf{1}_A}(\chi)\,\widehat{\mathbf{1}_B}(\chi) = 0$ for all $\chi \ne 0$. -/
theorem isTranslationalTile_iff_exists_setFourierTransform_mul_eq_zero {A : Finset G} :
    IsTranslationalTile A ↔
      ∃ B : Finset G, A.card * B.card = Fintype.card G ∧
        ∀ χ : AddChar G ℂ, χ ≠ 0 → setFourierTransform A χ * setFourierTransform B χ = 0 :=
  isTranslationalTile_iff_exists_finset.trans <| exists_congr fun _ ↦
    isComplement_iff_card_mul_and_setFourierTransform_mul_eq_zero

end ParsevalAndTiling

section CharSpectrumPacking

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- **Parseval packing characterization of character spectra** on a finite abelian group: for a
nonempty subset $A \subseteq G$, a subset $\Lambda \subseteq \widehat{G}$ is a character spectrum of
$A$ if and only if $\sum_{\chi \in \Lambda} |\widehat{\mathbf{1}_A}(\chi - \psi)|^2 = |A|^2$ for
every $\psi \in \widehat{G}$. -/
theorem isCharSpectrum_iff_sum_norm_sq_setFourierTransform {A : Finset G} (hA : A.Nonempty)
    {Λ : Finset (AddChar G ℂ)} :
    IsCharSpectrum A Λ ↔
      ∀ ψ : AddChar G ℂ, ∑ χ ∈ Λ, ‖setFourierTransform A (χ - ψ)‖ ^ 2 = (A.card : ℝ) ^ 2 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨fun hspec ψ ↦ ?_, fun hpack ↦ ?_⟩
  · have hdim : Fintype.card Λ = Module.finrank ℂ (A → ℂ) := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe, hspec.card_eq]
    let b : Module.Basis Λ ℂ (A → ℂ) :=
      basisOfLinearIndependentOfCardEqFinrank' _ hspec.linearIndependent_restrict hdim
    have hb_apply : ∀ (χ : Λ) (a : A), b χ a = χ.1 a.1 := fun χ a ↦ by
      simp [b]
    let f : A → ℂ := fun a ↦ ψ a.1
    have hrepr : ∀ χ₀ : Λ, b.repr f χ₀ * (A.card : ℂ) = setFourierTransform A (χ₀.1 - ψ) := by
      intro χ₀
      have hf_sum : ∀ a : A, (∑ χ : Λ, b.repr f χ * χ.1 a.1) = ψ a.1 := fun a ↦ by
        have ha := congrFun (b.sum_repr f) a
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply, f] using ha
      have hinner : (∑ a ∈ A, (∑ χ : Λ, b.repr f χ * χ.1 a) * star (χ₀.1 a)) =
          ∑ a ∈ A, ψ a * star (χ₀.1 a) := by
        rw [← Finset.sum_attach A, ← Finset.sum_attach A]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hf_sum a]
      have hswap : (∑ a ∈ A, (∑ χ : Λ, b.repr f χ * χ.1 a) * star (χ₀.1 a)) =
          ∑ χ : Λ, b.repr f χ * ∑ a ∈ A, χ.1 a * star (χ₀.1 a) := by
        simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
      have hsingle : (∑ χ : Λ, b.repr f χ * ∑ a ∈ A, χ.1 a * star (χ₀.1 a)) =
          b.repr f χ₀ * (A.card : ℂ) := by
        rw [Finset.sum_eq_single χ₀]
        · have hdiag : (∑ a ∈ A, χ₀.1 a * star (χ₀.1 a)) = (A.card : ℂ) := by
            have hone : ∀ a : G, χ₀.1 a * star (χ₀.1 a) = 1 := fun a ↦ by
              rw [Complex.star_def, Complex.mul_conj', χ₀.1.norm_apply]; simp
            simp_rw [hone]; simp
          rw [hdiag]
        · intro χ _ hne
          rw [hspec.sum_mul_star_eq_zero χ.2 χ₀.2 (Subtype.coe_ne_coe.mpr hne), mul_zero]
        · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
      have hrhs : (∑ a ∈ A, ψ a * star (χ₀.1 a)) = setFourierTransform A (χ₀.1 - ψ) := by
        rw [setFourierTransform_sub]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [PaperLib.AddChar.star_apply_eq_neg_apply, sub_eq_add_neg, AddChar.add_apply]
      exact hsingle.symm.trans (hswap.symm.trans (hinner.trans hrhs))
    have hexp : ∀ a : A,
        (A.card : ℂ) * ψ a.1 = ∑ χ : Λ, setFourierTransform A (χ.1 - ψ) * χ.1 a.1 := fun a ↦ by
      have ha := congrFun (b.sum_repr f) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply, f] at ha
      calc (A.card : ℂ) * ψ a.1
          = (A.card : ℂ) * ∑ χ : Λ, b.repr f χ * χ.1 a.1 := by rw [ha]
        _ = ∑ χ : Λ, (b.repr f χ * (A.card : ℂ)) * χ.1 a.1 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ χ : Λ, setFourierTransform A (χ.1 - ψ) * χ.1 a.1 := by simp_rw [hrepr]
    apply Complex.ofReal_injective
    push_cast
    calc ∑ χ ∈ Λ, (‖setFourierTransform A (χ - ψ)‖ ^ 2 : ℂ)
        = ∑ χ : Λ, (‖setFourierTransform A (χ.1 - ψ)‖ ^ 2 : ℂ) := (Finset.sum_coe_sort Λ _).symm
      _ = ∑ χ : Λ, setFourierTransform A (χ.1 - ψ) *
            ∑ a ∈ A, χ.1 a * star (ψ a) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          have hconj : (∑ a ∈ A, χ.1 a * star (ψ a)) = star (setFourierTransform A (χ.1 - ψ)) := by
            rw [setFourierTransform_sub, star_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [sub_eq_add_neg, AddChar.add_apply, ← PaperLib.AddChar.star_apply_eq_neg_apply,
              star_mul, star_star]
          rw [hconj, Complex.star_def, Complex.mul_conj']
      _ = ∑ a ∈ A, (∑ χ : Λ, setFourierTransform A (χ.1 - ψ) * χ.1 a) * star (ψ a) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = ∑ a ∈ A, ((A.card : ℂ) * ψ a) * star (ψ a) := by
          rw [← Finset.sum_attach A, ← Finset.sum_attach A]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hexp a]
      _ = (A.card : ℂ) ^ 2 := by
          have hunit : ∀ a : G, ((A.card : ℂ) * ψ a) * star (ψ a) = (A.card : ℂ) := fun a ↦ by
            rw [mul_assoc, Complex.star_def, Complex.mul_conj', ψ.norm_apply,
              Complex.ofReal_one, one_pow, mul_one]
          simp_rw [hunit]; rw [Finset.sum_const, nsmul_eq_mul, sq]
  · rw [isCharSpectrum_iff]
    refine ⟨hA, ?_, fun χ _ g ↦ χ.norm_apply g, fun χ₀ hχ₀ χ₁ hχ₁ hne ↦ ?_⟩
    · have htotal : (∑ ψ : AddChar G ℂ, ∑ χ ∈ Λ, ‖setFourierTransform A (χ - ψ)‖ ^ 2) =
          (Λ.card : ℝ) * ((Fintype.card G : ℝ) * (A.card : ℝ)) := by
        rw [Finset.sum_comm]
        have hinner : ∀ χ ∈ Λ,
            (∑ ψ : AddChar G ℂ, ‖setFourierTransform A (χ - ψ)‖ ^ 2) =
              (Fintype.card G : ℝ) * (A.card : ℝ) := fun χ _ ↦
          (Fintype.sum_equiv (Equiv.subLeft χ)
            (fun ψ ↦ ‖setFourierTransform A (χ - ψ)‖ ^ 2)
            (fun ξ ↦ ‖setFourierTransform A ξ‖ ^ 2) fun _ ↦ rfl).trans
            (sum_norm_sq_setFourierTransform A)
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      have hrhs : (∑ ψ : AddChar G ℂ, ∑ χ ∈ Λ, ‖setFourierTransform A (χ - ψ)‖ ^ 2) =
          (A.card : ℝ) * ((Fintype.card G : ℝ) * (A.card : ℝ)) := by
        simp_rw [hpack, Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul]
        ring
      have hpos : ((Fintype.card G : ℝ) * (A.card : ℝ)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (Nat.cast_ne_zero.mpr hA.card_pos.ne')
      exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ hpos (hrhs.symm.trans htotal))
    · have h0 := hpack χ₀
      rw [← Finset.add_sum_erase _ _ hχ₀, sub_self] at h0
      have h0_val : ‖setFourierTransform A (0 : AddChar G ℂ)‖ ^ 2 = (A.card : ℝ) ^ 2 := by
        rw [setFourierTransform_zero, Complex.norm_natCast]
      rw [h0_val] at h0
      have herase_zero : ∑ χ ∈ Λ.erase χ₀, ‖setFourierTransform A (χ - χ₀)‖ ^ 2 = 0 := by
        linarith
      have hterm_zero : ‖setFourierTransform A (χ₁ - χ₀)‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp herase_zero χ₁
          (Finset.mem_erase.mpr ⟨hne.symm, hχ₁⟩)
      have hft_zero : setFourierTransform A (χ₁ - χ₀) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hterm_zero)
      rwa [setFourierTransform_sub] at hft_zero

end CharSpectrumPacking

end AddCommGroup

namespace ZMod

/-- **Chinese Remainder equivalence for `SpectralToTile`**: for coprime natural numbers $m, n$,
`PaperLib.AddCommGroup.SpectralToTile (ZMod (m * n))` holds if and only if
`PaperLib.AddCommGroup.SpectralToTile (ZMod m × ZMod n)` holds. -/
theorem spectralToTile_mul_iff_prod {m n : ℕ} (h : m.Coprime n) :
    AddCommGroup.SpectralToTile (ZMod (m * n)) ↔ AddCommGroup.SpectralToTile (ZMod m × ZMod n) :=
  AddEquiv.spectralToTile_iff (_root_.ZMod.chineseRemainder h).toAddEquiv

/-- **Chinese Remainder equivalence for `TileToSpectral`**: for coprime natural numbers $m, n$,
`PaperLib.AddCommGroup.TileToSpectral (ZMod (m * n))` holds if and only if
`PaperLib.AddCommGroup.TileToSpectral (ZMod m × ZMod n)` holds. -/
theorem tileToSpectral_mul_iff_prod {m n : ℕ} (h : m.Coprime n) :
    AddCommGroup.TileToSpectral (ZMod (m * n)) ↔ AddCommGroup.TileToSpectral (ZMod m × ZMod n) :=
  AddEquiv.tileToSpectral_iff (_root_.ZMod.chineseRemainder h).toAddEquiv

/-- **Chinese Remainder equivalence for `FugledeConjectureOn`**: for coprime natural numbers $m, n$,
Fuglede's conjecture holds on `ZMod (m * n)` if and only if it holds on `ZMod m × ZMod n`. -/
theorem fugledeConjectureOn_mul_iff_prod {m n : ℕ} (h : m.Coprime n) :
    AddCommGroup.FugledeConjectureOn (ZMod (m * n)) ↔
      AddCommGroup.FugledeConjectureOn (ZMod m × ZMod n) :=
  AddEquiv.fugledeConjectureOn_iff (_root_.ZMod.chineseRemainder h).toAddEquiv

/-- Downward propagation of `SpectralToTile` to the left coprime factor: if $m$ and $n$ are coprime
and `ZMod (m * n)` satisfies `SpectralToTile`, then `ZMod m` satisfies `SpectralToTile`. -/
theorem spectralToTile_left_of_coprime {m n : ℕ} (h : m.Coprime n)
    (hst : AddCommGroup.SpectralToTile (ZMod (m * n))) :
    AddCommGroup.SpectralToTile (ZMod m) := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl := (Nat.coprime_zero_right m).mp h
    exact AddCommGroup.spectralToTile_of_subsingleton
  · have : NeZero n := ⟨hn⟩
    by_contra hnot
    exact AddCommGroup.not_spectralToTile_prod_of_left hnot (ZMod n)
      ((spectralToTile_mul_iff_prod h).mp hst)

/-- Downward propagation of `SpectralToTile` to the right coprime factor: if $m$ and $n$ are
coprime and `ZMod (m * n)` satisfies `SpectralToTile`, then `ZMod n` satisfies `SpectralToTile`. -/
theorem spectralToTile_right_of_coprime {m n : ℕ} (h : m.Coprime n)
    (hst : AddCommGroup.SpectralToTile (ZMod (m * n))) :
    AddCommGroup.SpectralToTile (ZMod n) :=
  spectralToTile_left_of_coprime h.symm (by rwa [Nat.mul_comm] at hst)

end ZMod

end PaperLib
