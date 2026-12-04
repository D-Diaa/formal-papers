module

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import PaperLib.Combinatorics.SymmetricFunction.BoxComplement
public import PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Defs
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.EvenOrthogonal
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.OddOrthogonal
public import PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter.Symplectic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Multiparameter Hall–Littlewood Polynomials of Types BC_n, B_n, and C_n

This module defines the multiparameter Hall–Littlewood polynomials of types $\mathrm{BC}_n$,
$\mathrm{B}_n$, and $\mathrm{C}_n$ on torus coordinates `x : Fin n → Kˣ` over a field `K`,
establishes the rational Macdonald $S_n$-symmetrizer identity, reduces the rectangular
$\mathrm{BC}_n$ Hall–Littlewood polynomial to a sign-flip sum (`hallLittlewoodBCRectSum`) with
polynomial parameter dependence, and proves the classical $t = 0$ character specializations to
symplectic (`Sp(2n)`), odd orthogonal (`SO(2n+1)`), and even orthogonal (`SO(2n)`) Weyl characters.

## Main declarations

* **Hyperoctahedral torus action (`SignedPerm`)**:
  `SignedPerm.signFlipTorus`, `SignedPerm.actTorus`,
  `SignedPerm.sum_actTorus_eq_sum_signFlipTorus_sum_perm`,
  `SignedPerm.isSpRegularTorus_signFlipTorus`, `SignedPerm.isSpRegularTorus_comp_perm`,
  `SignedPerm.isSpRegularTorus_actTorus`.
* **Rational Macdonald identity**:
  `HallLittlewood.sum_perm_prod_hlRatio_eq_qFactorial`,
  `HallLittlewood.sum_perm_prod_hlRatio_rev_eq_qFactorial`.
* **Type $\mathrm{BC}_n$, $\mathrm{B}_n$, and $\mathrm{C}_n$ Hall–Littlewood definitions and API**:
  `HallLittlewood.hlBCZeroFactor`, `HallLittlewood.hlBCTerm`, `HallLittlewood.hallLittlewoodBC`,
  `HallLittlewood.hallLittlewoodB`, `HallLittlewood.hallLittlewoodC`,
  `HallLittlewood.hlMultiplicity_rectangle`, `HallLittlewood.hlBCZeroFactor_rectangle`,
  `HallLittlewood.map_hallLittlewoodBC`, `HallLittlewood.map_hallLittlewoodB`,
  `HallLittlewood.map_hallLittlewoodC`, `HallLittlewood.hallLittlewoodC_eq_hallLittlewoodBC_of_sq`,
  `HallLittlewood.hallLittlewoodBC_comp_perm`, `HallLittlewood.hallLittlewoodBC_signFlipTorus`,
  `HallLittlewood.hallLittlewoodBC_comm_s`.
* **Rectangular sign-flip reduction and polynomiality**:
  `HallLittlewood.hallLittlewoodBCRectSum`,
  `HallLittlewood.hallLittlewoodBC_rectangle_eq_rectSum`,
  `HallLittlewood.map_hallLittlewoodBCRectSum`,
  `HallLittlewood.exists_poly_hallLittlewoodBCRectSum`.
* **Classical $t = 0$ character specializations**:
  `HallLittlewood.hallLittlewoodC_zero_zero`, `HallLittlewood.hallLittlewoodB_zero_zero_sq`,
  `HallLittlewood.hallLittlewoodB_zero_zero`,
  `HallLittlewood.hallLittlewoodB_zero_one_mul_soEvenWeylDenom`.
* **Concrete witnesses**:
  `HallLittlewood.hallLittlewoodBC_one_one`, `HallLittlewood.hallLittlewoodBC_two_one_rat_witness`.
-/

@[expose] public section

open Finset Equiv

/-! ### Section 1: Hyperoctahedral Torus Action (`SignedPerm`) -/

namespace SignedPerm

section MonoidAction

variable {K : Type*} [Monoid K] {n : ℕ}

/-- Coordinatewise sign-flip on torus coordinates `x : Fin n → Kˣ`: inverts coordinate `i`
whenever `α i = true`. -/
def signFlipTorus (α : Fin n → Bool) (x : Fin n → Kˣ) : Fin n → Kˣ :=
  fun i ↦ if α i then (x i)⁻¹ else x i

/-- Definitional unfolding of `SignedPerm.signFlipTorus`. -/
theorem signFlipTorus_def (α : Fin n → Bool) (x : Fin n → Kˣ) :
    signFlipTorus α x = fun i ↦ if α i then (x i)⁻¹ else x i := (rfl)

@[simp, grind =] theorem signFlipTorus_apply (α : Fin n → Bool) (x : Fin n → Kˣ) (i : Fin n) :
    signFlipTorus α x i = if α i then (x i)⁻¹ else x i := (rfl)

/-- Double sign-flip cancels via Boolean xor. -/
theorem signFlipTorus_signFlipTorus (α β : Fin n → Bool) (x : Fin n → Kˣ) :
    signFlipTorus α (signFlipTorus β x) = signFlipTorus (fun i ↦ xor (α i) (β i)) x := by
  funext i; cases hα : α i <;> cases hβ : β i <;> simp [signFlipTorus_apply, hα, hβ]

/-- Action of a signed permutation `w : SignedPerm n` on torus coordinates `x : Fin n → Kˣ`,
combining coordinate sign-flips with index permutation:
`w.actTorus x = signFlipTorus w.sign x ∘ w.perm`. -/
def actTorus (w : SignedPerm n) (x : Fin n → Kˣ) : Fin n → Kˣ :=
  fun i ↦ if w.sign (w.perm i) then (x (w.perm i))⁻¹ else x (w.perm i)

/-- Definitional unfolding of `SignedPerm.actTorus`. -/
theorem actTorus_def (w : SignedPerm n) (x : Fin n → Kˣ) :
    w.actTorus x = fun i ↦ if w.sign (w.perm i) then (x (w.perm i))⁻¹ else x (w.perm i) := (rfl)

@[simp, grind =] theorem actTorus_apply (w : SignedPerm n) (x : Fin n → Kˣ) (i : Fin n) :
    w.actTorus x i = if w.sign (w.perm i) then (x (w.perm i))⁻¹ else x (w.perm i) := (rfl)

/-- `w.actTorus x` factors as `signFlipTorus w.sign x ∘ w.perm`. -/
theorem actTorus_eq_signFlipTorus_comp (w : SignedPerm n) (x : Fin n → Kˣ) :
    w.actTorus x = signFlipTorus w.sign x ∘ w.perm := rfl

/-- Splitting a sum over `SignedPerm n` of a function evaluated at `w.actTorus x` into an outer
sum over sign-flip vectors `α : Fin n → Bool` and an inner sum over `σ : Equiv.Perm (Fin n)`. -/
theorem sum_actTorus_eq_sum_signFlipTorus_sum_perm {M : Type*} [AddCommMonoid M]
    (x : Fin n → Kˣ) (F : (Fin n → Kˣ) → M) :
    ∑ w : SignedPerm n, F (w.actTorus x) =
      ∑ α : Fin n → Bool, ∑ σ : Perm (Fin n), F (signFlipTorus α x ∘ σ) := by
  rw [← Equiv.sum_comp (equivProd n).symm, Fintype.sum_prod_type_right]
  rfl

end MonoidAction

section Regularity

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Sign-flipping torus coordinates preserves the symplectic regularity predicate
`TauCeti.IsSpRegularTorus`. -/
theorem isSpRegularTorus_signFlipTorus (α : Fin n → Bool) {x : Fin n → Kˣ}
    (hx : TauCeti.IsSpRegularTorus n x) :
    TauCeti.IsSpRegularTorus n (signFlipTorus α x) := by
  rw [TauCeti.isSpRegularTorus_iff] at hx ⊢
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · cases hα : α j
    · simpa [signFlipTorus_apply, hα] using hx.1 j
    · simpa [signFlipTorus_apply, hα] using (hx.1 j).symm
  · have hsum (k : Fin n) :
        (signFlipTorus α x k : K) + (((signFlipTorus α x k)⁻¹ : Kˣ) : K) =
          (x k : K) + (((x k)⁻¹ : Kˣ) : K) := by
      cases hα : α k <;> simp [signFlipTorus_apply, hα, add_comm]
    dsimp only at hij
    rw [hsum i, hsum j] at hij
    exact hx.2 hij

/-- Permuting torus coordinates preserves `TauCeti.IsSpRegularTorus`. -/
theorem isSpRegularTorus_comp_perm (σ : Perm (Fin n)) {x : Fin n → Kˣ}
    (hx : TauCeti.IsSpRegularTorus n x) :
    TauCeti.IsSpRegularTorus n (x ∘ σ) := by
  rw [TauCeti.isSpRegularTorus_iff] at hx ⊢
  exact ⟨fun j ↦ hx.1 (σ j), fun i j hij ↦ σ.injective (hx.2 hij)⟩

/-- Acting by any signed permutation `w : SignedPerm n` preserves `TauCeti.IsSpRegularTorus`. -/
theorem isSpRegularTorus_actTorus (w : SignedPerm n) {x : Fin n → Kˣ}
    (hx : TauCeti.IsSpRegularTorus n x) :
    TauCeti.IsSpRegularTorus n (w.actTorus x) :=
  isSpRegularTorus_comp_perm w.perm (isSpRegularTorus_signFlipTorus w.sign hx)

end Regularity

end SignedPerm

namespace HallLittlewood

open TauCeti PaperLib.RepresentationTheory.ClassicalGroups.WeylCharacter

/-! ### Section 2: Rational Macdonald $S_n$-Symmetrizer Identities -/

section RationalMacdonald

private theorem prod_Ioi_eq_prod_sigma {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f i j) =
      ∏ p ∈ (univ : Finset (Fin n)).sigma (fun i ↦ Ioi i), f p.1 p.2 :=
  (Finset.prod_sigma (univ : Finset (Fin n)) (fun i ↦ Ioi i) (fun p ↦ f p.1 p.2)).symm

private theorem prod_Ioi_perm_sub {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (σ : Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - x (σ j))) =
      ((Perm.sign σ : ℤ) : R) * ∏ i : Fin n, ∏ j ∈ Ioi i, (x i - x j) := by
  have hren := congrArg (MvPolynomial.eval x)
    (rename_alternant (R := R) σ (fun j : Fin n ↦ n - 1 - (j : ℕ)))
  have h1 : MvPolynomial.eval x
      (MvPolynomial.rename σ (alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ)))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - x (σ j)) := by
    rw [alternant_staircase_eq_prod, MvPolynomial.eval_rename, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp
  have h2 : MvPolynomial.eval x
      (Perm.sign σ • alternant (Fin n) R (fun j : Fin n ↦ n - 1 - (j : ℕ))) =
      ((Perm.sign σ : ℤ) : R) * ∏ i : Fin n, ∏ j ∈ Ioi i, (x i - x j) := by
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, alternant_staircase_eq_prod, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun i _ ↦ by
      rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ by simp)
  exact h1.symm.trans (hren.trans h2)

/-- **Rational Macdonald $S_n$-symmetrizer identity**: over any field `K`, for injective
`x : Fin n → K` and any `t : K`,
`∑_{σ ∈ S_n} ∏_{i < j} (x_{σ i} - t x_{σ j}) / (x_{σ i} - x_{σ j}) = [n]_t!`. -/
theorem sum_perm_prod_hlRatio_eq_qFactorial {K : Type*} [Field K] {n : ℕ}
    {x : Fin n → K} (hx : Function.Injective x) (t : K) :
    (∑ σ : Perm (Fin n),
        ∏ i : Fin n, ∏ j ∈ Ioi i, ((x (σ i) - t * x (σ j)) / (x (σ i) - x (σ j)))) =
      QAnalogue.qFactorial t n := by
  have hΔ : (∏ i : Fin n, ∏ j ∈ Ioi i, (x i - x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
      sub_ne_zero.mpr fun h ↦ (mem_Ioi.mp hj).ne (hx h)
  have heval := congrArg (MvPolynomial.eval x) (skewSymmetrize_hlKernel (R := K) n t)
  rw [skewSymmetrize_def, map_sum, map_mul, MvPolynomial.eval_C,
    alternant_staircase_eq_prod, map_prod] at heval
  have hrhs : (∏ i : Fin n,
      MvPolynomial.eval x (∏ j ∈ Ioi i, (MvPolynomial.X i - MvPolynomial.X j))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (x i - x j) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [map_prod]; simp
  rw [hrhs] at heval
  apply mul_right_cancel₀ hΔ
  rw [Finset.sum_mul, ← heval]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod_div : (∏ i : Fin n, ∏ j ∈ Ioi i, ((x (σ i) - t * x (σ j)) / (x (σ i) - x (σ j)))) =
      (∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - t * x (σ j))) /
        (∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - x (σ j))) := by
    simp only [Finset.prod_div_distrib]
  have hsgn_sq : ((Perm.sign σ : ℤ) : K) * ((Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  have hsgn_ne : ((Perm.sign σ : ℤ) : K) ≠ 0 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
  rw [hprod_div, prod_Ioi_perm_sub x σ, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast,
    MvPolynomial.eval_rename, hlKernel_def, map_prod]
  have hnum : (∏ i : Fin n, MvPolynomial.eval (x ∘ ⇑σ)
      (∏ j ∈ Ioi i, (MvPolynomial.X i - MvPolynomial.C t * MvPolynomial.X j))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - t * x (σ j)) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [map_prod]; simp
  rw [hnum, div_mul_eq_mul_div, mul_div_mul_right _ _ hΔ]
  calc (∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - t * x (σ j))) / ((Perm.sign σ : ℤ) : K)
      = ((Perm.sign σ : ℤ) : K) * (∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - t * x (σ j))) /
          (((Perm.sign σ : ℤ) : K) * ((Perm.sign σ : ℤ) : K)) := by
            rw [mul_div_mul_left _ _ hsgn_ne]
    _ = ((Perm.sign σ : ℤ) : K) * ∏ i : Fin n, ∏ j ∈ Ioi i, (x (σ i) - t * x (σ j)) := by
            rw [hsgn_sq, div_one]

/-- **Reversed rational Macdonald $S_n$-symmetrizer identity**: over any field `K`, for injective
`x : Fin n → K` and any `t : K`,
`∑_{σ ∈ S_n} ∏_{i < j} (t x_{σ i} - x_{σ j}) / (x_{σ i} - x_{σ j}) = [n]_t!`. -/
theorem sum_perm_prod_hlRatio_rev_eq_qFactorial {K : Type*} [Field K] {n : ℕ}
    {x : Fin n → K} (hx : Function.Injective x) (t : K) :
    (∑ σ : Perm (Fin n),
        ∏ i : Fin n, ∏ j ∈ Ioi i, ((t * x (σ i) - x (σ j)) / (x (σ i) - x (σ j)))) =
      QAnalogue.qFactorial t n := by
  have hrev : ∀ σ : Perm (Fin n),
      (∏ i : Fin n, ∏ j ∈ Ioi i, ((t * x (σ (Fin.rev i)) - x (σ (Fin.rev j))) /
        (x (σ (Fin.rev i)) - x (σ (Fin.rev j))))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((x (σ i) - t * x (σ j)) / (x (σ i) - x (σ j))) := by
    intro σ
    rw [prod_Ioi_eq_prod_sigma, prod_Ioi_eq_prod_sigma]
    refine Finset.prod_bij
      (fun (p : Σ _ : Fin n, Fin n) _ ↦ (⟨Fin.rev p.2, Fin.rev p.1⟩ : Σ _ : Fin n, Fin n))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp
    · cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext (Fin.rev_injective h.2) (heq_of_eq (Fin.rev_injective h.1))
    · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hq
      exact ⟨⟨Fin.rev q.2, Fin.rev q.1⟩,
        by simp only [mem_sigma, mem_univ, mem_Ioi, true_and]; exact Fin.rev_lt_rev.mpr hq,
        by simp⟩
    · rw [← neg_div_neg_eq (t * x (σ p.1.rev) - x (σ p.2.rev)) (x (σ p.1.rev) - x (σ p.2.rev))]
      congr 1 <;> ring
  rw [← Equiv.sum_comp (Equiv.mulRight Fin.revPerm)]
  have hcomp : ∀ σ : Perm (Fin n),
      (∏ i : Fin n, ∏ j ∈ Ioi i,
        ((t * x ((Equiv.mulRight Fin.revPerm σ) i) - x ((Equiv.mulRight Fin.revPerm σ) j)) /
          (x ((Equiv.mulRight Fin.revPerm σ) i) - x ((Equiv.mulRight Fin.revPerm σ) j)))) =
      ∏ i : Fin n, ∏ j ∈ Ioi i, ((x (σ i) - t * x (σ j)) / (x (σ i) - x (σ j))) := fun σ ↦ by
    simpa only [Equiv.coe_mulRight, Perm.coe_mul, Function.comp_apply, Fin.revPerm_apply]
      using hrev σ
  simp_rw [hcomp]
  exact sum_perm_prod_hlRatio_eq_qFactorial hx t

end RationalMacdonald

/-! ### Section 3: Type $\mathrm{BC}_n$, $\mathrm{B}_n$, and $\mathrm{C}_n$ Hall–Littlewood -/

section TypeBCDefs

/-- The zero-part normalization factor $\prod_{i = 0}^{n - \ell(\mu) - 1} (1 - s_1 s_2 t^i)$
appearing in the type $\mathrm{BC}_n$ Hall–Littlewood polynomial. -/
def hlBCZeroFactor (K : Type*) [CommRing K] (n : ℕ) (μ : YoungDiagram) (t s₁ s₂ : K) : K :=
  ∏ i ∈ range (n - μ.colLen 0), (1 - s₁ * s₂ * t ^ i)

/-- Definitional unfolding of `HallLittlewood.hlBCZeroFactor`. -/
theorem hlBCZeroFactor_def (K : Type*) [CommRing K] (n : ℕ) (μ : YoungDiagram) (t s₁ s₂ : K) :
    hlBCZeroFactor K n μ t s₁ s₂ = ∏ i ∈ range (n - μ.colLen 0), (1 - s₁ * s₂ * t ^ i) := (rfl)

/-- Ring homomorphisms commute with `hlBCZeroFactor`. -/
@[simp] theorem map_hlBCZeroFactor {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (n : ℕ) (μ : YoungDiagram) (t s₁ s₂ : K) :
    φ (hlBCZeroFactor K n μ t s₁ s₂) = hlBCZeroFactor L n μ (φ t) (φ s₁) (φ s₂) := by
  simp [hlBCZeroFactor_def, map_prod]

/-- Symmetry of `hlBCZeroFactor` in `s₁` and `s₂`. -/
theorem hlBCZeroFactor_comm_s {K : Type*} [CommRing K] (n : ℕ) (μ : YoungDiagram) (t s₁ s₂ : K) :
    hlBCZeroFactor K n μ t s₁ s₂ = hlBCZeroFactor K n μ t s₂ s₁ := by
  simp only [hlBCZeroFactor_def, mul_comm s₁ s₂]

/-- For a nonempty rectangular Young diagram `(k^n)` (`1 ≤ k`), the Hall–Littlewood multiplicity
factor equals `[n]_t!`. -/
theorem hlMultiplicity_rectangle (R : Type*) [CommRing R] (n : ℕ) {k : ℕ} (_hk : 1 ≤ k) (t : R) :
    hlMultiplicity R n (YoungDiagram.rectangle n k) t = QAnalogue.qFactorial t n := by
  rcases n with _ | n
  · simp [hlMultiplicity_def, hlPartMult_def]
  · have hrow0 : (YoungDiagram.rectangle (n + 1) k).rowLen 0 = k := by
      rw [YoungDiagram.rowLen_rectangle, ite_eq_left (Nat.succ_pos n)]
    rw [hlMultiplicity_def, hrow0, Finset.prod_eq_single k]
    · congr 1
      rw [hlPartMult_def]
      have hfilt : (univ.filter fun i : Fin (n + 1) ↦
          (YoungDiagram.rectangle (n + 1) k).rowLen i = k) = univ := by
        ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
        rw [YoungDiagram.rowLen_rectangle, ite_eq_left i.isLt]
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
    · intro r _ hrk
      have h0 : hlPartMult (n + 1) (YoungDiagram.rectangle (n + 1) k) r = 0 := by
        rw [hlPartMult_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; rw [YoungDiagram.rowLen_rectangle, ite_eq_left i.isLt]; exact hrk.symm
      rw [h0, QAnalogue.qFactorial_zero]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk'

/-- For a nonempty rectangular Young diagram `(k^n)` (`1 ≤ k`), the zero-part normalization factor
`hlBCZeroFactor` equals `1`. -/
theorem hlBCZeroFactor_rectangle (R : Type*) [CommRing R] (n : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (t s₁ s₂ : R) :
    hlBCZeroFactor R n (YoungDiagram.rectangle n k) t s₁ s₂ = 1 := by
  rw [hlBCZeroFactor_def, YoungDiagram.colLen_rectangle_eq_ite, ite_eq_left (by omega : 0 < k),
    Nat.sub_self, Finset.range_zero, Finset.prod_empty]

/-- Single hyperoctahedral summand of the multiparameter type $\mathrm{BC}_n$ Hall–Littlewood
polynomial evaluated at torus coordinates `x : Fin n → Kˣ`. -/
def hlBCTerm (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s₁ s₂ : K) : K :=
  (∏ i : Fin n, (((x i)⁻¹ : Kˣ) : K) ^ μ.rowLen i *
      (((1 - s₁ * (x i : K)) * (1 - s₂ * (x i : K))) / (1 - (x i : K) ^ 2))) *
    ∏ i : Fin n, ∏ j ∈ Ioi i,
      ((t * (x i : K) - (x j : K)) * (1 - t * (x i : K) * (x j : K))) /
        (((x i : K) - (x j : K)) * (1 - (x i : K) * (x j : K)))

/-- Definitional unfolding of `HallLittlewood.hlBCTerm`. -/
theorem hlBCTerm_def (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s₁ s₂ : K) :
    hlBCTerm K n μ x t s₁ s₂ =
      (∏ i : Fin n, (((x i)⁻¹ : Kˣ) : K) ^ μ.rowLen i *
          (((1 - s₁ * (x i : K)) * (1 - s₂ * (x i : K))) / (1 - (x i : K) ^ 2))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          ((t * (x i : K) - (x j : K)) * (1 - t * (x i : K) * (x j : K))) /
            (((x i : K) - (x j : K)) * (1 - (x i : K) * (x j : K))) := (rfl)

/-- Field homomorphisms commute with `hlBCTerm`. -/
theorem map_hlBCTerm {K L : Type*} [Field K] [Field L] (φ : K →+* L) (n : ℕ) (μ : YoungDiagram)
    (x : Fin n → Kˣ) (t s₁ s₂ : K) :
    φ (hlBCTerm K n μ x t s₁ s₂) =
      hlBCTerm L n μ (fun i ↦ Units.map φ.toMonoidHom (x i)) (φ t) (φ s₁) (φ s₂) := by
  simp only [hlBCTerm_def, map_mul, map_prod, map_div₀, map_sub, map_one, map_pow,
    Units.val_inv_eq_inv_val, map_inv₀]
  rfl

/-- The multiparameter type $\mathrm{BC}_n$ Hall–Littlewood polynomial
$P_\mu^{\mathrm{BC}_n}(x; t, s_1, s_2)$ over a field `K`. -/
def hallLittlewoodBC (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s₁ s₂ : K) : K :=
  (hlMultiplicity K n μ t * hlBCZeroFactor K n μ t s₁ s₂)⁻¹ *
    ∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus x) t s₁ s₂

/-- Definitional unfolding of `HallLittlewood.hallLittlewoodBC`. -/
theorem hallLittlewoodBC_def (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s₁ s₂ : K) :
    hallLittlewoodBC K n μ x t s₁ s₂ =
      (hlMultiplicity K n μ t * hlBCZeroFactor K n μ t s₁ s₂)⁻¹ *
        ∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus x) t s₁ s₂ := (rfl)

/-- The type $\mathrm{B}_n$ Hall–Littlewood polynomial $P_\mu^{\mathrm{B}_n}(x; t, s)
= P_\mu^{\mathrm{BC}_n}(x; t, s, -1)$. -/
def hallLittlewoodB (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s : K) : K :=
  hallLittlewoodBC K n μ x t s (-1)

/-- Definitional unfolding of `HallLittlewood.hallLittlewoodB`. -/
theorem hallLittlewoodB_def (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s : K) :
    hallLittlewoodB K n μ x t s = hallLittlewoodBC K n μ x t s (-1) := (rfl)

/-- The type $\mathrm{C}_n$ Hall–Littlewood polynomial $P_\mu^{\mathrm{C}_n}(x; t, s)$, defined
directly over any field `K` without requiring a square root of `s` in `K`. -/
def hallLittlewoodC (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s : K) : K :=
  (hlMultiplicity K n μ t * ∏ i ∈ range (n - μ.colLen 0), (1 + s * t ^ i))⁻¹ *
    ∑ w : SignedPerm n,
      (∏ i : Fin n, ((((w.actTorus x i)⁻¹ : Kˣ) : K) ^ μ.rowLen i *
          ((1 - s * (w.actTorus x i : K) ^ 2) / (1 - (w.actTorus x i : K) ^ 2)))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          ((t * (w.actTorus x i : K) - (w.actTorus x j : K)) *
            (1 - t * (w.actTorus x i : K) * (w.actTorus x j : K))) /
            (((w.actTorus x i : K) - (w.actTorus x j : K)) *
              (1 - (w.actTorus x i : K) * (w.actTorus x j : K)))

/-- Definitional unfolding of `HallLittlewood.hallLittlewoodC`. -/
theorem hallLittlewoodC_def (K : Type*) [Field K] (n : ℕ) (μ : YoungDiagram) (x : Fin n → Kˣ)
    (t s : K) :
    hallLittlewoodC K n μ x t s =
      (hlMultiplicity K n μ t * ∏ i ∈ range (n - μ.colLen 0), (1 + s * t ^ i))⁻¹ *
        ∑ w : SignedPerm n,
          (∏ i : Fin n, ((((w.actTorus x i)⁻¹ : Kˣ) : K) ^ μ.rowLen i *
              ((1 - s * (w.actTorus x i : K) ^ 2) / (1 - (w.actTorus x i : K) ^ 2)))) *
            ∏ i : Fin n, ∏ j ∈ Ioi i,
              ((t * (w.actTorus x i : K) - (w.actTorus x j : K)) *
                (1 - t * (w.actTorus x i : K) * (w.actTorus x j : K))) /
                (((w.actTorus x i : K) - (w.actTorus x j : K)) *
                  (1 - (w.actTorus x i : K) * (w.actTorus x j : K))) := (rfl)

/-- Whenever `r ^ 2 = s` in `K`, the type $\mathrm{C}_n$ Hall–Littlewood polynomial coincides
with the specialization `hallLittlewoodBC K n μ x t r (-r)`. -/
theorem hallLittlewoodC_eq_hallLittlewoodBC_of_sq {K : Type*} [Field K] (n : ℕ) (μ : YoungDiagram)
    (x : Fin n → Kˣ) (t : K) {s r : K} (hr : r ^ 2 = s) :
    hallLittlewoodC K n μ x t s = hallLittlewoodBC K n μ x t r (-r) := by
  rw [hallLittlewoodC_def, hallLittlewoodBC_def, hlBCZeroFactor_def]
  congr 1
  · congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hr]; ring
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hlBCTerm_def]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2; rw [← hr]; ring

private theorem units_map_actTorus {K L : Type*} [Field K] [Field L] (φ : K →+* L) {n : ℕ}
    (w : SignedPerm n) (x : Fin n → Kˣ) :
    (fun i ↦ Units.map φ.toMonoidHom (w.actTorus x i)) =
      w.actTorus (fun i ↦ Units.map φ.toMonoidHom (x i)) := by
  funext i
  simp only [SignedPerm.actTorus_apply]
  split_ifs
  · exact map_inv (Units.map φ.toMonoidHom) _
  · rfl

/-- Field homomorphisms commute with `hallLittlewoodBC`. -/
theorem map_hallLittlewoodBC {K L : Type*} [Field K] [Field L] (φ : K →+* L) (n : ℕ)
    (μ : YoungDiagram) (x : Fin n → Kˣ) (t s₁ s₂ : K) :
    φ (hallLittlewoodBC K n μ x t s₁ s₂) =
      hallLittlewoodBC L n μ (fun i ↦ Units.map φ.toMonoidHom (x i)) (φ t) (φ s₁) (φ s₂) := by
  rw [hallLittlewoodBC_def, hallLittlewoodBC_def, map_mul, map_inv₀, map_mul,
    map_hlMultiplicity, map_hlBCZeroFactor, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_hlBCTerm, units_map_actTorus]

/-- Field homomorphisms commute with `hallLittlewoodB`. -/
theorem map_hallLittlewoodB {K L : Type*} [Field K] [Field L] (φ : K →+* L) (n : ℕ)
    (μ : YoungDiagram) (x : Fin n → Kˣ) (t s : K) :
    φ (hallLittlewoodB K n μ x t s) =
      hallLittlewoodB L n μ (fun i ↦ Units.map φ.toMonoidHom (x i)) (φ t) (φ s) := by
  simpa [hallLittlewoodB_def] using map_hallLittlewoodBC φ n μ x t s (-1)

/-- Field homomorphisms commute with `hallLittlewoodC`. -/
theorem map_hallLittlewoodC {K L : Type*} [Field K] [Field L] (φ : K →+* L) (n : ℕ)
    (μ : YoungDiagram) (x : Fin n → Kˣ) (t s : K) :
    φ (hallLittlewoodC K n μ x t s) =
      hallLittlewoodC L n μ (fun i ↦ Units.map φ.toMonoidHom (x i)) (φ t) (φ s) := by
  rw [hallLittlewoodC_def, hallLittlewoodC_def, map_mul, map_inv₀, map_mul,
    map_hlMultiplicity, map_prod, map_sum]
  congr 1
  · congr 2; exact Finset.prod_congr rfl fun i _ ↦ by simp
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hact := units_map_actTorus φ w x
    have hval (i : Fin n) : φ (w.actTorus x i : K) =
        (w.actTorus (fun j ↦ Units.map φ.toMonoidHom (x j)) i : L) := by
      rw [← congrFun hact i]; rfl
    have hinv (i : Fin n) : φ (((w.actTorus x i)⁻¹ : Kˣ) : K) =
        (((w.actTorus (fun j ↦ Units.map φ.toMonoidHom (x j)) i)⁻¹ : Lˣ) : L) := by
      rw [← congrFun hact i, ← map_inv (Units.map φ.toMonoidHom)]; rfl
    simp only [map_mul, map_prod, map_div₀, map_sub, map_one, map_pow, hval, hinv]

/-- `hallLittlewoodBC` is symmetric in the parameters `s₁` and `s₂`. -/
theorem hallLittlewoodBC_comm_s {K : Type*} [Field K] (n : ℕ) (μ : YoungDiagram)
    (x : Fin n → Kˣ) (t s₁ s₂ : K) :
    hallLittlewoodBC K n μ x t s₁ s₂ = hallLittlewoodBC K n μ x t s₂ s₁ := by
  rw [hallLittlewoodBC_def, hallLittlewoodBC_def, hlBCZeroFactor_comm_s]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hlBCTerm_def, hlBCTerm_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2; ring

/-- `hallLittlewoodBC` is invariant under permuting the torus coordinates. -/
theorem hallLittlewoodBC_comp_perm {K : Type*} [Field K] (n : ℕ) (μ : YoungDiagram)
    (x : Fin n → Kˣ) (σ : Perm (Fin n)) (t s₁ s₂ : K) :
    hallLittlewoodBC K n μ (x ∘ σ) t s₁ s₂ = hallLittlewoodBC K n μ x t s₁ s₂ := by
  rw [hallLittlewoodBC_def, hallLittlewoodBC_def]
  congr 1
  rw [SignedPerm.sum_actTorus_eq_sum_signFlipTorus_sum_perm (x ∘ σ)
      (fun y ↦ hlBCTerm K n μ y t s₁ s₂),
    SignedPerm.sum_actTorus_eq_sum_signFlipTorus_sum_perm x
      (fun y ↦ hlBCTerm K n μ y t s₁ s₂)]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ fun α ↦ ?_
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ ?_
  congr 1; funext i
  simp only [Function.comp_apply, SignedPerm.signFlipTorus_apply, Equiv.arrowCongr_apply,
    Equiv.refl_apply, Equiv.coe_mulLeft, Perm.coe_mul, Equiv.symm_apply_apply]

/-- `hallLittlewoodBC` is invariant under coordinatewise sign-flips
`x ↦ SignedPerm.signFlipTorus α x`. -/
theorem hallLittlewoodBC_signFlipTorus {K : Type*} [Field K] (n : ℕ) (μ : YoungDiagram)
    (α : Fin n → Bool) (x : Fin n → Kˣ) (t s₁ s₂ : K) :
    hallLittlewoodBC K n μ (SignedPerm.signFlipTorus α x) t s₁ s₂ =
      hallLittlewoodBC K n μ x t s₁ s₂ := by
  rw [hallLittlewoodBC_def, hallLittlewoodBC_def]
  congr 1
  rw [SignedPerm.sum_actTorus_eq_sum_signFlipTorus_sum_perm (SignedPerm.signFlipTorus α x)
      (fun y ↦ hlBCTerm K n μ y t s₁ s₂),
    SignedPerm.sum_actTorus_eq_sum_signFlipTorus_sum_perm x
      (fun y ↦ hlBCTerm K n μ y t s₁ s₂)]
  let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun β i ↦ xor (β i) (α i)
      invFun := fun β i ↦ xor (β i) (α i)
      left_inv := fun β ↦ funext fun i ↦ by dsimp only; cases β i <;> cases α i <;> rfl
      right_inv := fun β ↦ funext fun i ↦ by dsimp only; cases β i <;> cases α i <;> rfl }
  refine Fintype.sum_equiv e _ _ fun β ↦ ?_
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [SignedPerm.signFlipTorus_signFlipTorus]; rfl

end TypeBCDefs

/-! ### Section 4: Rectangular Sign-Flip Reduction and Polynomiality -/

section RectangularReduction

/-- The reduced $2^n$-term sign-flip sum for the rectangular type $\mathrm{BC}_n$ Hall–Littlewood
polynomial $P_{(k^n)}^{\mathrm{BC}_n}(x; t, s_1, s_2)$. -/
def hallLittlewoodBCRectSum (K : Type*) [Field K] (n k : ℕ) (x : Fin n → Kˣ)
    (t s₁ s₂ : K) : K :=
  ∑ α : Fin n → Bool,
    (∏ i : Fin n, ((((SignedPerm.signFlipTorus α x i)⁻¹ : Kˣ) : K) ^ k *
        (((1 - s₁ * (SignedPerm.signFlipTorus α x i : K)) *
          (1 - s₂ * (SignedPerm.signFlipTorus α x i : K))) /
          (1 - (SignedPerm.signFlipTorus α x i : K) ^ 2)))) *
      ∏ i : Fin n, ∏ j ∈ Ioi i,
        (1 - t * (SignedPerm.signFlipTorus α x i : K) * (SignedPerm.signFlipTorus α x j : K)) /
          (1 - (SignedPerm.signFlipTorus α x i : K) * (SignedPerm.signFlipTorus α x j : K))

/-- Definitional unfolding of `HallLittlewood.hallLittlewoodBCRectSum`. -/
theorem hallLittlewoodBCRectSum_def (K : Type*) [Field K] (n k : ℕ) (x : Fin n → Kˣ)
    (t s₁ s₂ : K) :
    hallLittlewoodBCRectSum K n k x t s₁ s₂ =
      ∑ α : Fin n → Bool,
        (∏ i : Fin n, ((((SignedPerm.signFlipTorus α x i)⁻¹ : Kˣ) : K) ^ k *
            (((1 - s₁ * (SignedPerm.signFlipTorus α x i : K)) *
              (1 - s₂ * (SignedPerm.signFlipTorus α x i : K))) /
              (1 - (SignedPerm.signFlipTorus α x i : K) ^ 2)))) *
          ∏ i : Fin n, ∏ j ∈ Ioi i,
            (1 - t * (SignedPerm.signFlipTorus α x i : K) *
              (SignedPerm.signFlipTorus α x j : K)) /
              (1 - (SignedPerm.signFlipTorus α x i : K) *
                (SignedPerm.signFlipTorus α x j : K)) := (rfl)

private theorem prod_Ioi_symm_comp_perm {M : Type*} [CommMonoid M] {n : ℕ}
    (f : Fin n → Fin n → M) (hf : ∀ i j, f i j = f j i) (σ : Perm (Fin n)) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f (σ i) (σ j)) = ∏ i : Fin n, ∏ j ∈ Ioi i, f i j := by
  rw [prod_Ioi_eq_prod_sigma, prod_Ioi_eq_prod_sigma]
  refine Finset.prod_bij
    (fun (p : Σ _ : Fin n, Fin n) _ ↦
      if σ p.1 < σ p.2 then (⟨σ p.1, σ p.2⟩ : Σ _ : Fin n, Fin n)
      else ⟨σ p.2, σ p.1⟩)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hp
    have hne : σ p.1 ≠ σ p.2 := fun h ↦ hp.ne (σ.injective h)
    split_ifs with hlt
    · simp [hlt]
    · simp [lt_of_le_of_ne (not_lt.mp hlt) hne.symm]
  · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hp₁ hp₂
    split_ifs at h with h1 h2 h2
    · simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext (σ.injective h.1) (heq_of_eq (σ.injective h.2))
    · simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      have h12 : p₁.1 = p₂.2 := σ.injective h.1
      have h21 : p₁.2 = p₂.1 := σ.injective h.2
      exact absurd (h12 ▸ h21 ▸ hp₁) (not_lt.mpr hp₂.le)
    · simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      have h12 : p₁.2 = p₂.1 := σ.injective h.1
      have h21 : p₁.1 = p₂.2 := σ.injective h.2
      exact absurd (h12 ▸ h21 ▸ hp₂) (not_lt.mpr hp₁.le)
    · simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext (σ.injective h.2) (heq_of_eq (σ.injective h.1))
  · simp only [mem_sigma, mem_univ, mem_Ioi, true_and] at hq
    by_cases hlt : σ.symm q.1 < σ.symm q.2
    · refine ⟨⟨σ.symm q.1, σ.symm q.2⟩, by simp [hlt], ?_⟩
      simp [hq]
    · have hne : σ.symm q.1 ≠ σ.symm q.2 := fun h ↦ hq.ne (σ.symm.injective h)
      have hgt : σ.symm q.2 < σ.symm q.1 := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
      refine ⟨⟨σ.symm q.2, σ.symm q.1⟩, by simp [hgt], ?_⟩
      simp [not_lt.mpr hq.le]
  · split_ifs
    · rfl
    · exact hf _ _

/-- **Rectangular sign-flip reduction**: for `1 ≤ k`, regular torus coordinates `x`, and
`[n]_t! ≠ 0`, the rectangular type $\mathrm{BC}_n$ Hall–Littlewood polynomial simplifies via the
rational Macdonald identity to the $2^n$-term sign-flip sum `hallLittlewoodBCRectSum`. -/
theorem hallLittlewoodBC_rectangle_eq_rectSum {K : Type*} [Field K] {n k : ℕ} (hk : 1 ≤ k)
    {x : Fin n → Kˣ} (hx : IsSpRegularTorus n x) {t : K} (ht : QAnalogue.qFactorial t n ≠ 0)
    (s₁ s₂ : K) :
    hallLittlewoodBC K n (YoungDiagram.rectangle n k) x t s₁ s₂ =
      hallLittlewoodBCRectSum K n k x t s₁ s₂ := by
  rw [hallLittlewoodBC_def, hlMultiplicity_rectangle K n hk, hlBCZeroFactor_rectangle K n hk,
    mul_one, SignedPerm.sum_actTorus_eq_sum_signFlipTorus_sum_perm x
      (fun y ↦ hlBCTerm K n (YoungDiagram.rectangle n k) y t s₁ s₂),
    Finset.mul_sum, hallLittlewoodBCRectSum_def]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  set y : Fin n → Kˣ := SignedPerm.signFlipTorus α x
  have hy_reg : IsSpRegularTorus n y := SignedPerm.isSpRegularTorus_signFlipTorus α hx
  have hy_inj : Function.Injective (fun i : Fin n ↦ (y i : K)) := fun i j hij ↦ by
    by_contra hne
    exact ((isSpRegularTorus_iff_units n y).mp hy_reg).2 i j hne |>.1 (Units.ext hij)
  have hinner : (∑ σ : Perm (Fin n), hlBCTerm K n (YoungDiagram.rectangle n k) (y ∘ σ) t s₁ s₂) =
      ((∏ i : Fin n, (((y i)⁻¹ : Kˣ) : K) ^ k *
          (((1 - s₁ * (y i : K)) * (1 - s₂ * (y i : K))) / (1 - (y i : K) ^ 2))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - t * (y i : K) * (y j : K)) / (1 - (y i : K) * (y j : K))) *
        ∑ σ : Perm (Fin n),
          ∏ i : Fin n, ∏ j ∈ Ioi i, ((t * (y (σ i) : K) - (y (σ j) : K)) /
            ((y (σ i) : K) - (y (σ j) : K))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hlBCTerm_def]
    have hprod1 : (∏ i : Fin n, ((((y (σ i))⁻¹ : Kˣ) : K) ^
          (YoungDiagram.rectangle n k).rowLen i *
          (((1 - s₁ * (y (σ i) : K)) * (1 - s₂ * (y (σ i) : K))) / (1 - (y (σ i) : K) ^ 2)))) =
        ∏ i : Fin n, (((y i)⁻¹ : Kˣ) : K) ^ k *
          (((1 - s₁ * (y i : K)) * (1 - s₂ * (y i : K))) / (1 - (y i : K) ^ 2)) := by
      have hrow : ∀ i : Fin n, (YoungDiagram.rectangle n k).rowLen i = k := fun i ↦ by
        rw [YoungDiagram.rowLen_rectangle, ite_eq_left i.isLt]
      simp_rw [hrow]
      exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
    have hprod2 : (∏ i : Fin n, ∏ j ∈ Ioi i,
          ((t * (y (σ i) : K) - (y (σ j) : K)) * (1 - t * (y (σ i) : K) * (y (σ j) : K))) /
            (((y (σ i) : K) - (y (σ j) : K)) * (1 - (y (σ i) : K) * (y (σ j) : K)))) =
        (∏ i : Fin n, ∏ j ∈ Ioi i,
          (1 - t * (y i : K) * (y j : K)) / (1 - (y i : K) * (y j : K))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          (t * (y (σ i) : K) - (y (σ j) : K)) / ((y (σ i) : K) - (y (σ j) : K)) := by
      simp_rw [mul_div_mul_comm, Finset.prod_mul_distrib]
      rw [mul_comm]
      congr 1
      exact prod_Ioi_symm_comp_perm
        (fun i j ↦ (1 - t * (y i : K) * (y j : K)) / (1 - (y i : K) * (y j : K)))
        (fun i j ↦ by ring) σ
    change (∏ i : Fin n, ((((y (σ i))⁻¹ : Kˣ) : K) ^ (YoungDiagram.rectangle n k).rowLen i *
          (((1 - s₁ * (y (σ i) : K)) * (1 - s₂ * (y (σ i) : K))) / (1 - (y (σ i) : K) ^ 2)))) *
        (∏ i : Fin n, ∏ j ∈ Ioi i,
          ((t * (y (σ i) : K) - (y (σ j) : K)) * (1 - t * (y (σ i) : K) * (y (σ j) : K))) /
            (((y (σ i) : K) - (y (σ j) : K)) * (1 - (y (σ i) : K) * (y (σ j) : K)))) = _
    rw [hprod1, hprod2, mul_assoc]
  rw [hinner, sum_perm_prod_hlRatio_rev_eq_qFactorial hy_inj t, ← mul_assoc,
    mul_comm (QAnalogue.qFactorial t n)⁻¹, mul_assoc, inv_mul_cancel₀ ht, mul_one]

/-- Field homomorphisms commute with `hallLittlewoodBCRectSum`. -/
theorem map_hallLittlewoodBCRectSum {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (n k : ℕ) (x : Fin n → Kˣ) (t s₁ s₂ : K) :
    φ (hallLittlewoodBCRectSum K n k x t s₁ s₂) =
      hallLittlewoodBCRectSum L n k (fun i ↦ Units.map φ.toMonoidHom (x i))
        (φ t) (φ s₁) (φ s₂) := by
  rw [hallLittlewoodBCRectSum_def, hallLittlewoodBCRectSum_def, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hflip (i : Fin n) : Units.map φ.toMonoidHom (SignedPerm.signFlipTorus α x i) =
      SignedPerm.signFlipTorus α (fun j ↦ Units.map φ.toMonoidHom (x j)) i := by
    simp only [SignedPerm.signFlipTorus_apply]
    split_ifs
    · exact map_inv (Units.map φ.toMonoidHom) _
    · rfl
  have hval (i : Fin n) : φ (SignedPerm.signFlipTorus α x i : K) =
      (SignedPerm.signFlipTorus α (fun j ↦ Units.map φ.toMonoidHom (x j)) i : L) := by
    rw [← hflip i]; rfl
  have hinv (i : Fin n) : φ (((SignedPerm.signFlipTorus α x i)⁻¹ : Kˣ) : K) =
      (((SignedPerm.signFlipTorus α (fun j ↦ Units.map φ.toMonoidHom (x j)) i)⁻¹ : Lˣ) : L) := by
    rw [← hflip i, ← map_inv (Units.map φ.toMonoidHom)]; rfl
  simp only [map_mul, map_prod, map_div₀, map_sub, map_one, map_pow, hval, hinv]

/-- **Polynomial parameter dependence of `hallLittlewoodBCRectSum`**: for fixed `n, k`, torus
coordinates `x : Fin n → Kˣ`, and parameter polynomials `pt, ps₁, ps₂ : Polynomial K`, there exists
a univariate polynomial `P : Polynomial K` whose evaluation at every `q : K` gives
`hallLittlewoodBCRectSum K n k x (eval q pt) (eval q ps₁) (eval q ps₂)` and whose image in
`RatFunc K` evaluates at `RatFunc.X` to the generic rational-function value. -/
theorem exists_poly_hallLittlewoodBCRectSum {K : Type*} [Field K] (n k : ℕ) (x : Fin n → Kˣ)
    (pt ps₁ ps₂ : Polynomial K) :
    ∃ P : Polynomial K,
      (∀ q : K, Polynomial.eval q P =
        hallLittlewoodBCRectSum K n k x
          (Polynomial.eval q pt) (Polynomial.eval q ps₁) (Polynomial.eval q ps₂)) ∧
      Polynomial.eval (RatFunc.X : RatFunc K) (P.map (algebraMap K (RatFunc K))) =
        hallLittlewoodBCRectSum (RatFunc K) n k
          (fun i ↦ Units.map (algebraMap K (RatFunc K)).toMonoidHom (x i))
          (Polynomial.eval (RatFunc.X : RatFunc K) (pt.map (algebraMap K (RatFunc K))))
          (Polynomial.eval (RatFunc.X : RatFunc K) (ps₁.map (algebraMap K (RatFunc K))))
          (Polynomial.eval (RatFunc.X : RatFunc K) (ps₂.map (algebraMap K (RatFunc K)))) := by
  let P : Polynomial K :=
    ∑ α : Fin n → Bool,
      (∏ i : Fin n,
        (Polynomial.C ((((SignedPerm.signFlipTorus α x i)⁻¹ : Kˣ) : K) ^ k *
          (1 - (SignedPerm.signFlipTorus α x i : K) ^ 2)⁻¹) *
          ((1 - ps₁ * Polynomial.C (SignedPerm.signFlipTorus α x i : K)) *
            (1 - ps₂ * Polynomial.C (SignedPerm.signFlipTorus α x i : K))))) *
      ∏ i : Fin n, ∏ j ∈ Ioi i,
        (Polynomial.C ((1 - (SignedPerm.signFlipTorus α x i : K) *
            (SignedPerm.signFlipTorus α x j : K))⁻¹) *
          (1 - pt * Polynomial.C ((SignedPerm.signFlipTorus α x i : K) *
            (SignedPerm.signFlipTorus α x j : K))))
  refine ⟨P, fun q ↦ ?_, ?_⟩
  · rw [hallLittlewoodBCRectSum_def, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [map_mul, map_prod, map_sub, map_one, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
    · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_; ring
  · let φ : K →+* RatFunc K := algebraMap K (RatFunc K)
    have hflip (α : Fin n → Bool) (i : Fin n) :
        Units.map φ.toMonoidHom (SignedPerm.signFlipTorus α x i) =
          SignedPerm.signFlipTorus α (fun j ↦ Units.map φ.toMonoidHom (x j)) i := by
      simp only [SignedPerm.signFlipTorus_apply]
      split_ifs
      · exact map_inv (Units.map φ.toMonoidHom) _
      · rfl
    have hval (α : Fin n → Bool) (i : Fin n) :
        algebraMap K (RatFunc K) (SignedPerm.signFlipTorus α x i : K) =
          (SignedPerm.signFlipTorus α
            (fun j ↦ Units.map (algebraMap K (RatFunc K)).toMonoidHom (x j))
            i : RatFunc K) := by
      rw [← hflip α i]; rfl
    have hinv (α : Fin n → Bool) (i : Fin n) :
        algebraMap K (RatFunc K) (((SignedPerm.signFlipTorus α x i)⁻¹ : Kˣ) : K) =
          (((SignedPerm.signFlipTorus α
              (fun j ↦ Units.map (algebraMap K (RatFunc K)).toMonoidHom (x j)) i)⁻¹ :
            (RatFunc K)ˣ) : RatFunc K) := by
      rw [← hflip α i, ← map_inv (Units.map (algebraMap K (RatFunc K)).toMonoidHom)]; rfl
    rw [hallLittlewoodBCRectSum_def, ← Polynomial.coe_evalRingHom,
      Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_C, map_mul, map_prod, map_sub, map_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_C]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [map_inv₀, map_sub, map_one, map_pow, hval, hinv]; ring
    · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [map_inv₀, map_sub, map_one, map_mul, hval]; ring

end RectangularReduction

/-! ### Section 5: Classical $t = 0$ Character Specializations -/

section ClassicalSpecializations

private theorem sum_card_Ioi_eq_choose_two (n : ℕ) :
    (∑ i : Fin n, (Ioi i).card) = n.choose 2 := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n,
    Finset.sum_range_reflect (fun i ↦ i) n, Finset.sum_range_id, Nat.choose_two_right]

private theorem prod_Ioi_snd {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, f j) = ∏ j : Fin n, f j ^ (j : ℕ) := by
  rw [prod_Ioi_eq_prod_sigma]
  have hbij : (∏ p ∈ univ.sigma (fun i : Fin n ↦ Ioi i), f p.2) =
      ∏ p ∈ univ.sigma (fun j : Fin n ↦ Finset.Iio j), f p.1 :=
    Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simp only [mem_sigma, mem_univ, mem_Ioi, mem_Iio, true_and] at hp ⊢; exact hp)
      (fun p₁ _ p₂ _ h ↦ by
        cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        exact Sigma.ext h.2 (heq_of_eq h.1))
      (fun q hq ↦ ⟨⟨q.2, q.1⟩,
        by simp only [mem_sigma, mem_univ, mem_Ioi, mem_Iio, true_and] at hq ⊢; exact hq,
        by simp⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.prod_sigma (univ : Finset (Fin n)) (fun j ↦ Finset.Iio j) (fun p ↦ f p.1)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    dsimp only; rw [Finset.prod_const, Fin.card_Iio]

private theorem prod_Ioi_fst_mul_snd {M : Type*} [CommMonoid M] {n : ℕ} (f : Fin n → M) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, (f i * f j)) = ∏ i : Fin n, f i ^ (n - 1) := by
  simp_rw [Finset.prod_mul_distrib]
  rw [prod_Ioi_snd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_const, Fin.card_Ioi, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt i.isLt)]

private theorem prod_Ioi_sub_mul_one_sub_mul {K : Type*} [CommRing K] {n : ℕ}
    (x : Fin n → Kˣ) (α : Fin n → Bool) :
    (∏ i : Fin n, ∏ j ∈ Ioi i,
        (((SignedPerm.signFlipTorus α x i : K) - (SignedPerm.signFlipTorus α x j : K)) *
          (1 - (SignedPerm.signFlipTorus α x i : K) * (SignedPerm.signFlipTorus α x j : K)))) =
      ((-1 : K) ^ (n.choose 2)) * (∏ i : Fin n, (SignedPerm.signFlipTorus α x i : K) ^ (n - 1)) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K))) := by
  set y : Fin n → Kˣ := SignedPerm.signFlipTorus α x
  have hsum_y (k : Fin n) :
      (y k : K) + (((y k)⁻¹ : Kˣ) : K) = (x k : K) + (((x k)⁻¹ : Kˣ) : K) := by
    simp only [y, SignedPerm.signFlipTorus_apply]
    cases α k <;> simp [add_comm]
  have hfac (i j : Fin n) :
      ((y i : K) - (y j : K)) * (1 - (y i : K) * (y j : K)) =
        (-1 : K) * ((y i : K) * (y j : K)) *
          (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K))) := by
    rw [← hsum_y i, ← hsum_y j]
    have hi : (y i : K) * (((y i)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (y i)
    have hj : (y j : K) * (((y j)⁻¹ : Kˣ) : K) = 1 := Units.mul_inv (y j)
    linear_combination -(y i : K) * hj + (y j : K) * hi
  have hneg : (∏ i : Fin n, ∏ j ∈ Ioi i, (-1 : K)) = (-1 : K) ^ (n.choose 2) := by
    simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, sum_card_Ioi_eq_choose_two]
  have hprod_y : (∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) * (y j : K))) =
      ∏ i : Fin n, (y i : K) ^ (n - 1) := prod_Ioi_fst_mul_snd (fun i ↦ (y i : K))
  calc (∏ i : Fin n, ∏ j ∈ Ioi i, (((y i : K) - (y j : K)) * (1 - (y i : K) * (y j : K))))
      = ∏ i : Fin n, ∏ j ∈ Ioi i,
          (((-1 : K) * ((y i : K) * (y j : K))) *
            (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) :=
          Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hfac i j
    _ = ((∏ i : Fin n, ∏ j ∈ Ioi i, (-1 : K)) *
          ∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) * (y j : K))) *
          ∏ i : Fin n, ∏ j ∈ Ioi i,
            (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K))) := by
          simp_rw [Finset.prod_mul_distrib]
    _ = ((-1 : K) ^ (n.choose 2)) * (∏ i : Fin n, (y i : K) ^ (n - 1)) *
          ∏ i : Fin n, ∏ j ∈ Ioi i,
            (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K))) := by
          rw [hneg, hprod_y]

private theorem sum_hlBCTerm_zero_mul_vandermonde {K : Type*} [Field K] {n : ℕ}
    (μ : YoungDiagram) {x : Fin n → Kˣ} (hx : IsSpRegularTorus n x) (s₁ s₂ : K) :
    (∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus x) 0 s₁ s₂) *
        (∏ i : Fin n, ∏ j ∈ Ioi i,
          (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) =
      (Matrix.of fun i j : Fin n ↦
        ∑ b : Bool,
          ((((if b then (x j)⁻¹ else x j)⁻¹ : Kˣ) : K) ^ (μ.rowLen i + (n - 1 - (i : ℕ)))) *
            (((1 - s₁ * ((if b then (x j)⁻¹ else x j : Kˣ) : K)) *
              (1 - s₂ * ((if b then (x j)⁻¹ else x j : Kˣ) : K))) /
              (1 - ((if b then (x j)⁻¹ else x j : Kˣ) : K) ^ 2))).det := by
  rw [SignedPerm.sum_actTorus_eq_sum_signFlipTorus_sum_perm x
      (fun y ↦ hlBCTerm K n μ y 0 s₁ s₂),
    Finset.sum_mul]
  have hstep : ∀ α : Fin n → Bool,
      (∑ σ : Perm (Fin n), hlBCTerm K n μ (SignedPerm.signFlipTorus α x ∘ σ) 0 s₁ s₂) *
          (∏ i : Fin n, ∏ j ∈ Ioi i,
            (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) =
        ∑ σ : Perm (Fin n), ((Perm.sign σ : ℤ) : K) *
          ∏ i : Fin n,
            (((SignedPerm.signFlipTorus α x (σ i))⁻¹ : Kˣ) : K) ^
              (μ.rowLen i + (n - 1 - (i : ℕ))) *
              (((1 - s₁ * (SignedPerm.signFlipTorus α x (σ i) : K)) *
                (1 - s₂ * (SignedPerm.signFlipTorus α x (σ i) : K))) /
                (1 - (SignedPerm.signFlipTorus α x (σ i) : K) ^ 2)) := by
    intro α
    set y : Fin n → Kˣ := SignedPerm.signFlipTorus α x
    have hy_reg : IsSpRegularTorus n y := SignedPerm.isSpRegularTorus_signFlipTorus α hx
    have hy_inj : Function.Injective (fun i : Fin n ↦ (y i : K)) := fun i j hij ↦ by
      by_contra hne
      exact ((isSpRegularTorus_iff_units n y).mp hy_reg).2 i j hne |>.1 (Units.ext hij)
    have hD1_ne : (∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) - (y j : K))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun h ↦ (mem_Ioi.mp hj).ne (hy_inj h)
    have hD2_ne : (∏ i : Fin n, ∏ j ∈ Ioi i, (1 - (y i : K) * (y j : K))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun h ↦ by
          have hmul : y i * y j = 1 := Units.ext (by simpa using h.symm)
          exact ((isSpRegularTorus_iff_units n y).mp hy_reg).2 i j (mem_Ioi.mp hj).ne |>.2
            (eq_inv_of_mul_eq_one_left hmul)
    have hD_rel := prod_Ioi_sub_mul_one_sub_mul x α
    have hD_split : (∏ i : Fin n, ∏ j ∈ Ioi i,
        (((y i : K) - (y j : K)) * (1 - (y i : K) * (y j : K)))) =
        (∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) - (y j : K))) *
          ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - (y i : K) * (y j : K)) := by
      simp_rw [Finset.prod_mul_distrib]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [hlBCTerm_def]
    have hpair_zero : (∏ i : Fin n, ∏ j ∈ Ioi i,
        ((0 * (y (σ i) : K) - (y (σ j) : K)) * (1 - 0 * (y (σ i) : K) * (y (σ j) : K))) /
          (((y (σ i) : K) - (y (σ j) : K)) * (1 - (y (σ i) : K) * (y (σ j) : K)))) =
        ((-1 : K) ^ (n.choose 2) * ∏ j : Fin n, (y (σ j) : K) ^ (j : ℕ)) /
          (((Perm.sign σ : ℤ) : K) *
            ((∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) - (y j : K))) *
              ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - (y i : K) * (y j : K)))) := by
      have hnum : (∏ i : Fin n, ∏ j ∈ Ioi i,
          ((0 * (y (σ i) : K) - (y (σ j) : K)) * (1 - 0 * (y (σ i) : K) * (y (σ j) : K)))) =
          (-1 : K) ^ (n.choose 2) * ∏ j : Fin n, (y (σ j) : K) ^ (j : ℕ) := by
        have h1 : ∀ i j : Fin n,
            ((0 * (y (σ i) : K) - (y (σ j) : K)) * (1 - 0 * (y (σ i) : K) * (y (σ j) : K))) =
              (-1 : K) * (y (σ j) : K) := fun _ _ ↦ by ring
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.prod_pow_eq_pow_sum, sum_card_Ioi_eq_choose_two, prod_Ioi_snd]
      have hden : (∏ i : Fin n, ∏ j ∈ Ioi i,
          (((y (σ i) : K) - (y (σ j) : K)) * (1 - (y (σ i) : K) * (y (σ j) : K)))) =
          ((Perm.sign σ : ℤ) : K) *
            ((∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) - (y j : K))) *
              ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - (y i : K) * (y j : K))) := by
        simp_rw [Finset.prod_mul_distrib]
        rw [prod_Ioi_perm_sub (fun i ↦ (y i : K)) σ,
          prod_Ioi_symm_comp_perm (fun i j ↦ (1 - (y i : K) * (y j : K)))
            (fun _ _ ↦ by ring) σ, mul_assoc]
      simp_rw [Finset.prod_div_distrib]
      rw [hnum, hden]
    have hpow_y : (∏ j : Fin n, (y (σ j) : K) ^ (j : ℕ)) *
        (∏ i : Fin n, (y i : K) ^ (n - 1))⁻¹ =
        ∏ i : Fin n, (((y (σ i))⁻¹ : Kˣ) : K) ^ (n - 1 - (i : ℕ)) := by
      have hperm_prod : (∏ i : Fin n, (y i : K) ^ (n - 1)) =
          ∏ i : Fin n, (y (σ i) : K) ^ (n - 1) :=
        (Fintype.prod_equiv σ _ _ fun _ ↦ rfl).symm
      rw [hperm_prod, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (i : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt i.isLt
      have hy_ne : (y (σ i) : K) ≠ 0 := (y (σ i)).ne_zero
      rw [Units.val_inv_eq_inv_val, inv_pow, ← div_eq_mul_inv,
        show n - 1 = (i : ℕ) + (n - 1 - (i : ℕ)) by omega, pow_add]
      field_simp [pow_ne_zero _ hy_ne]
      rw [Nat.add_sub_cancel_left]
    have hsgn_sq : ((Perm.sign σ : ℤ) : K) * ((Perm.sign σ : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    have hsgn_ne : ((Perm.sign σ : ℤ) : K) ≠ 0 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]
    have hneg_sq : (-1 : K) ^ (n.choose 2) * (-1 : K) ^ (n.choose 2) = 1 := by
      rw [← mul_pow]; simp
    have hy_prod_ne : (∏ i : Fin n, (y i : K) ^ (n - 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (y i).ne_zero
    have hV_eq : (∏ i : Fin n, ∏ j ∈ Ioi i,
          (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) =
        ((-1 : K) ^ (n.choose 2)) * (∏ i : Fin n, (y i : K) ^ (n - 1))⁻¹ *
          ((∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) - (y j : K))) *
            ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - (y i : K) * (y j : K))) := by
      rw [← hD_split, hD_rel]
      have hneg_pow2 : ((-1 : K) ^ (n.choose 2)) ^ 2 = 1 := by rw [sq, hneg_sq]
      field_simp [hy_prod_ne]
      rw [hneg_pow2, mul_one]
    change ((∏ i : Fin n, ((((y (σ i))⁻¹ : Kˣ) : K) ^ μ.rowLen i *
          (((1 - s₁ * (y (σ i) : K)) * (1 - s₂ * (y (σ i) : K))) / (1 - (y (σ i) : K) ^ 2)))) *
        (∏ i : Fin n, ∏ j ∈ Ioi i,
          ((0 * (y (σ i) : K) - (y (σ j) : K)) * (1 - 0 * (y (σ i) : K) * (y (σ j) : K))) /
            (((y (σ i) : K) - (y (σ j) : K)) * (1 - (y (σ i) : K) * (y (σ j) : K))))) * _ = _
    rw [hpair_zero]
    have hratio : (((-1 : K) ^ (n.choose 2) * ∏ j : Fin n, (y (σ j) : K) ^ (j : ℕ)) /
          (((Perm.sign σ : ℤ) : K) *
            ((∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) - (y j : K))) *
              ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - (y i : K) * (y j : K))))) *
          (∏ i : Fin n, ∏ j ∈ Ioi i,
            (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) =
        ((Perm.sign σ : ℤ) : K) * ∏ i : Fin n, (((y (σ i))⁻¹ : Kˣ) : K) ^ (n - 1 - (i : ℕ)) := by
      rw [hV_eq, ← hpow_y]
      have hden_ne : (∏ i : Fin n, ∏ j ∈ Ioi i, ((y i : K) - (y j : K))) *
          ∏ i : Fin n, ∏ j ∈ Ioi i, (1 - (y i : K) * (y j : K)) ≠ 0 :=
        mul_ne_zero hD1_ne hD2_ne
      have hneg_pow2 : ((-1 : K) ^ (n.choose 2)) ^ 2 = 1 := by rw [sq, hneg_sq]
      have hsgn_pow2 : ((Perm.sign σ : ℤ) : K) ^ 2 = 1 := by rw [sq, hsgn_sq]
      field_simp [hsgn_ne, hden_ne, hy_prod_ne]
      rw [hneg_pow2, hsgn_pow2, one_mul, mul_one]
    rw [mul_assoc, hratio]
    calc (∏ i : Fin n, ((((y (σ i))⁻¹ : Kˣ) : K) ^ μ.rowLen i *
            (((1 - s₁ * (y (σ i) : K)) * (1 - s₂ * (y (σ i) : K))) / (1 - (y (σ i) : K) ^ 2)))) *
          (((Perm.sign σ : ℤ) : K) * ∏ i : Fin n, (((y (σ i))⁻¹ : Kˣ) : K) ^ (n - 1 - (i : ℕ)))
        = ((Perm.sign σ : ℤ) : K) *
            ((∏ i : Fin n, ((((y (σ i))⁻¹ : Kˣ) : K) ^ μ.rowLen i *
              (((1 - s₁ * (y (σ i) : K)) * (1 - s₂ * (y (σ i) : K))) /
                (1 - (y (σ i) : K) ^ 2)))) *
              ∏ i : Fin n, (((y (σ i))⁻¹ : Kˣ) : K) ^ (n - 1 - (i : ℕ))) := by ring
      _ = ((Perm.sign σ : ℤ) : K) *
            ∏ i : Fin n, ((((y (σ i))⁻¹ : Kˣ) : K) ^ (μ.rowLen i + (n - 1 - (i : ℕ))) *
              (((1 - s₁ * (y (σ i) : K)) * (1 - s₂ * (y (σ i) : K))) /
                (1 - (y (σ i) : K) ^ 2))) := by
            congr 1; rw [← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [pow_add]; ring
  simp_rw [hstep]
  let M : Matrix (Fin n) (Fin n) K := Matrix.of fun i j : Fin n ↦
    ∑ b : Bool,
      ((((if b then (x j)⁻¹ else x j)⁻¹ : Kˣ) : K) ^ (μ.rowLen i + (n - 1 - (i : ℕ)))) *
        (((1 - s₁ * ((if b then (x j)⁻¹ else x j : Kˣ) : K)) *
          (1 - s₂ * ((if b then (x j)⁻¹ else x j : Kˣ) : K))) /
          (1 - ((if b then (x j)⁻¹ else x j : Kˣ) : K) ^ 2))
  change (∑ α : Fin n → Bool, ∑ σ : Perm (Fin n), _) = M.det
  rw [Finset.sum_comm, ← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hps : (∏ i : Fin n, M.transpose (σ i) i) =
      ∑ β : Fin n → Bool, ∏ i : Fin n,
        ((((if β i then (x (σ i))⁻¹ else x (σ i))⁻¹ : Kˣ) : K) ^
          (μ.rowLen i + (n - 1 - (i : ℕ)))) *
          (((1 - s₁ * ((if β i then (x (σ i))⁻¹ else x (σ i) : Kˣ) : K)) *
            (1 - s₂ * ((if β i then (x (σ i))⁻¹ else x (σ i) : Kˣ) : K))) /
            (1 - ((if β i then (x (σ i))⁻¹ else x (σ i) : Kˣ) : K) ^ 2)) := by
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    exact Fintype.prod_sum _
  rw [hps]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl Bool)) _ _ fun α ↦ ?_
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Equiv.arrowCongr_apply, Equiv.symm_symm, Function.comp_apply, Equiv.refl_apply,
    SignedPerm.signFlipTorus_apply]

private theorem hlBCZeroFactor_zero {K : Type*} [CommRing K] (n : ℕ) (μ : YoungDiagram)
    (s₁ s₂ : K) :
    hlBCZeroFactor K n μ 0 s₁ s₂ = if μ.colLen 0 < n then 1 - s₁ * s₂ else 1 := by
  rw [hlBCZeroFactor_def]
  split_ifs with hlt
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - μ.colLen 0 ≠ 0)
    rw [hm, Finset.prod_range_succ', pow_zero, mul_one]
    have hrest : (∏ k ∈ range m, (1 - s₁ * s₂ * (0 : K) ^ (k + 1))) = 1 :=
      Finset.prod_eq_one fun k _ ↦ by simp [zero_pow (Nat.succ_ne_zero k)]
    rw [hrest, one_mul]
  · rw [show n - μ.colLen 0 = 0 by omega, Finset.range_zero, Finset.prod_empty]

private theorem isSpDominantWeight_rowLen (n : ℕ) (μ : YoungDiagram) :
    IsSpDominantWeight n (fun i : Fin n ↦ (μ.rowLen i : ℤ)) :=
  ⟨fun _ _ hij ↦ Int.ofNat_le.mpr (μ.rowLen_anti _ _ hij), fun _ ↦ Int.natCast_nonneg _⟩

private theorem one_sub_sq_ne_zero_of_reg {K : Type*} [Field K] {u : Kˣ}
    (hu : (u : K) ≠ ((u⁻¹ : Kˣ) : K)) :
    1 - (u : K) ^ 2 ≠ 0 ∧ 1 - (((u⁻¹ : Kˣ) : K)) ^ 2 ≠ 0 := by
  have hu_ne : (u : K) ≠ 0 := u.ne_zero
  have h1 : 1 - (u : K) ^ 2 ≠ 0 := by
    intro h0
    have hsq : (u : K) * (u : K) = 1 := by linear_combination -h0
    have hi : (u : K) * ((u⁻¹ : Kˣ) : K) = 1 := Units.mul_inv u
    exact hu (mul_left_cancel₀ hu_ne (hsq.trans hi.symm))
  have h2 : 1 - (((u⁻¹ : Kˣ) : K)) ^ 2 ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    intro h0; apply h1
    have : (u : K) ^ 2 * (1 - (u : K)⁻¹ ^ 2) = (u : K) ^ 2 - 1 := by field_simp [hu_ne]
    rw [h0, mul_zero] at this; linear_combination this
  exact ⟨h1, h2⟩

/-- **Type $\mathrm{C}_n$ classical specialization at $t = 0, s = 0$**: for any field `K`,
Young diagram `μ`, and symplectic regular torus `x : Fin n → Kˣ`,
`hallLittlewoodC K n μ x 0 0 = spCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x`. -/
theorem hallLittlewoodC_zero_zero {K : Type*} [Field K] {n : ℕ} (μ : YoungDiagram)
    {x : Fin n → Kˣ} (hx : IsSpRegularTorus n x) :
    hallLittlewoodC K n μ x 0 0 = spCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x := by
  have hden_ne : spWeylDenom n x ≠ 0 := (spWeylDenom_ne_zero_iff n x).mpr hx
  apply mul_right_cancel₀ hden_ne
  rw [spCharacter_mul_spWeylDenom (isSpDominantWeight_rowLen n μ) x,
    hallLittlewoodC_eq_hallLittlewoodBC_of_sq n μ x 0 (r := 0) (by ring), neg_zero,
    hallLittlewoodBC_def, hlMultiplicity_zero, hlBCZeroFactor_zero, mul_zero, sub_zero,
    ite_self, mul_one, inv_one, one_mul, spWeylDenom_eq_prod, spWeylNum_def]
  rw [show (∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus x) 0 0 0) *
      ((∏ j : Fin n, ((x j : K) - (((x j)⁻¹ : Kˣ) : K))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) =
      (∏ j : Fin n, ((x j : K) - (((x j)⁻¹ : Kˣ) : K))) *
        ((∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus x) 0 0 0) *
          ∏ i : Fin n, ∏ j ∈ Ioi i,
            (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) by ring,
    sum_hlBCTerm_zero_mul_vandermonde μ hx 0 0, ← Matrix.det_mul_row]
  congr 1; ext i j
  simp only [Matrix.of_apply, spWeylMatrix_apply, Pi.add_apply, spRho_apply, zero_mul, sub_zero,
    mul_one, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, inv_inv]
  have hx_ne : (x j : K) ≠ 0 := (x j).ne_zero
  obtain ⟨hx_sq, _⟩ := one_sub_sq_ne_zero_of_reg (hx.1 j)
  set e : ℕ := μ.rowLen i + (n - 1 - (i : ℕ))
  have hexp : (μ.rowLen i : ℤ) + ((n : ℤ) - (i : ℤ)) = ((e + 1 : ℕ) : ℤ) := by
    have hi : (i : ℕ) < n := i.isLt
    dsimp [e]; omega
  rw [hexp, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
  have h1_sub : 1 - (x j : K)⁻¹ ^ 2 = -(((x j : K)⁻¹) ^ 2 * (1 - (x j : K) ^ 2)) := by
    field_simp [hx_ne]; ring
  rw [h1_sub, pow_succ, pow_succ]
  have hmul_inv : (x j : K) * (x j : K)⁻¹ = 1 := mul_inv_cancel₀ hx_ne
  field_simp [hx_ne, hx_sq]
  linear_combination -((x j : K) ^ 2 - 1) * (x j : K)⁻¹ ^ e * hmul_inv

/-- **Type $\mathrm{B}_n$ classical specialization at $t = 0, s = 0$ on squared torus coordinates**:
for `x = fun j ↦ u j ^ 2` with `IsSpRegularTorus n x`,
`hallLittlewoodB K n μ x 0 0 = soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x`. -/
theorem hallLittlewoodB_zero_zero_sq {K : Type*} [Field K] {n : ℕ} (μ : YoungDiagram)
    {u : Fin n → Kˣ} (hx : IsSpRegularTorus n (fun j ↦ u j ^ 2)) :
    hallLittlewoodB K n μ (fun j ↦ u j ^ 2) 0 0 =
      soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) (fun j ↦ u j ^ 2) := by
  have hu_reg : IsSOOddRegularTorus n u := by
    rw [isSOOddRegularTorus_iff]
    refine ⟨fun j h ↦ ?_, ?_⟩
    · have hsq : ((u j ^ 2 : Kˣ) : K) = (((u j ^ 2)⁻¹ : Kˣ) : K) := by
        rw [← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, h]
      exact hx.1 j hsq
    · simpa only [inv_pow] using hx.2
  have hden_ne : soOddWeylDenom n u ≠ 0 := (soOddWeylDenom_ne_zero_iff n u).mpr hu_reg
  apply mul_right_cancel₀ hden_ne
  rw [soOddCharacter_mul_soOddWeylDenom (isSpDominantWeight_rowLen n μ) u,
    hallLittlewoodB_def, hallLittlewoodBC_def, hlMultiplicity_zero, hlBCZeroFactor_zero,
    zero_mul, sub_zero, ite_self, mul_one, inv_one, one_mul, soOddWeylDenom_eq_prod,
    soOddWeylNum_def]
  have hinv_pow (j : Fin n) :
      (((u j)⁻¹ ^ 2 : Kˣ) : K) = (((u j ^ 2)⁻¹ : Kˣ) : K) := by rw [inv_pow]
  simp_rw [hinv_pow]
  rw [show (∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus (fun j ↦ u j ^ 2)) 0 0 (-1)) *
      ((∏ j : Fin n, ((u j : K) - (((u j)⁻¹ : Kˣ) : K))) *
        ∏ i : Fin n, ∏ j ∈ Ioi i,
          (((u i ^ 2 : Kˣ) : K) + (((u i ^ 2)⁻¹ : Kˣ) : K) -
            (((u j ^ 2 : Kˣ) : K) + (((u j ^ 2)⁻¹ : Kˣ) : K)))) =
      (∏ j : Fin n, ((u j : K) - (((u j)⁻¹ : Kˣ) : K))) *
        ((∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus (fun j ↦ u j ^ 2)) 0 0 (-1)) *
          ∏ i : Fin n, ∏ j ∈ Ioi i,
            (((u i ^ 2 : Kˣ) : K) + (((u i ^ 2)⁻¹ : Kˣ) : K) -
              (((u j ^ 2 : Kˣ) : K) + (((u j ^ 2)⁻¹ : Kˣ) : K)))) by ring,
    sum_hlBCTerm_zero_mul_vandermonde μ hx 0 (-1), ← Matrix.det_mul_row]
  congr 1; ext i j
  simp only [Matrix.of_apply, soOddWeylMatrix_apply, Pi.add_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply, spinOddDoubledRho_apply, zero_mul, sub_zero,
    one_mul, neg_one_mul, sub_neg_eq_add, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, inv_inv]
  have hu_ne : (u j : K) ≠ 0 := (u j).ne_zero
  obtain ⟨h1_ne, _⟩ := one_sub_sq_ne_zero_of_reg (hx.1 j)
  set e : ℕ := μ.rowLen i + (n - 1 - (i : ℕ))
  have hexp : 2 * (μ.rowLen i : ℤ) + (2 * ((n : ℤ) - 1 - (i : ℤ)) + 1) =
      ((2 * e + 1 : ℕ) : ℤ) := by
    have hi : (i : ℕ) < n := i.isLt
    dsimp [e]; omega
  rw [hexp, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  have h1_ne' : 1 - ((u j : K) ^ 2) ^ 2 ≠ 0 := by
    simpa [Units.val_pow_eq_pow_val] using h1_ne
  have h1_ne4 : 1 - (u j : K) ^ 4 ≠ 0 := by
    convert h1_ne' using 1; ring
  have h1_sub : 1 - (((u j : K)⁻¹) ^ 2) ^ 2 =
      -((((u j : K)⁻¹) ^ 2) ^ 2 * (1 - ((u j : K) ^ 2) ^ 2)) := by
    field_simp [hu_ne]; ring
  rw [h1_sub,
    show (u j : K) ^ (2 * e + 1) = ((u j : K) ^ 2) ^ e * (u j : K) by rw [pow_succ, pow_mul],
    mul_inv, ← inv_pow, ← inv_pow]
  field_simp [hu_ne, h1_ne', h1_ne4]
  ring

/-- **Type $\mathrm{B}_n$ classical specialization at $t = 0, s = 0$**: over any field `K`, for any
Young diagram `μ` and symplectic regular torus `x : Fin n → Kˣ`,
`hallLittlewoodB K n μ x 0 0 = soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x`. -/
theorem hallLittlewoodB_zero_zero {K : Type*} [Field K] {n : ℕ} (μ : YoungDiagram)
    {x : Fin n → Kˣ} (hx : IsSpRegularTorus n x) :
    hallLittlewoodB K n μ x 0 0 = soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x := by
  let L := AlgebraicClosure K
  let φ : K →+* L := algebraMap K L
  have hφ_inj : Function.Injective φ := φ.injective
  apply hφ_inj
  rw [map_hallLittlewoodB, map_zero]
  have hmap_so : φ (soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) x) =
      soOddCharacter n (fun i ↦ (μ.rowLen i : ℤ)) (fun j ↦ Units.map φ.toMonoidHom (x j)) := by
    rw [soOddCharacter_def, soOddCharacter_def, MvPolynomial.aeval_def, MvPolynomial.aeval_def,
      MvPolynomial.hom_eval₂]
    refine congrArg₂ (fun f g ↦ MvPolynomial.eval₂ f g (soOddCharPoly n _)) (by ext; simp)
      (funext fun j ↦ (map_add φ _ _).trans (congrArg (φ (x j : K) + ·) ?_))
    rw [← map_inv (Units.map φ.toMonoidHom)]; rfl
  rw [hmap_so]
  have hex_sqrt : ∀ j : Fin n, ∃ u : Lˣ, u ^ 2 = Units.map φ.toMonoidHom (x j) := fun j ↦ by
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (φ (x j : K)) (by norm_num : 0 < 2)
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, zero_pow (by norm_num)] at hr
      exact (Units.map φ.toMonoidHom (x j)).ne_zero hr.symm
    exact ⟨Units.mk0 r hr_ne, Units.ext (by simpa using hr)⟩
  choose u hu using hex_sqrt
  have hsq : (fun j : Fin n ↦ Units.map φ.toMonoidHom (x j)) = fun j ↦ u j ^ 2 :=
    funext fun j ↦ (hu j).symm
  rw [hsq]
  have hxL : IsSpRegularTorus n (fun j ↦ u j ^ 2) := by
    rw [← hsq, isSpRegularTorus_iff]
    refine ⟨fun j heq ↦ hx.1 j (hφ_inj ?_), fun i j heq ↦ hx.2 (hφ_inj ?_)⟩
    · have h1 : (Units.map φ.toMonoidHom (x j) : L) = φ (x j : K) := rfl
      have h2 : (((Units.map φ.toMonoidHom (x j))⁻¹ : Lˣ) : L) = φ (((x j)⁻¹ : Kˣ) : K) := by
        rw [← map_inv (Units.map φ.toMonoidHom)]; rfl
      rw [h1, h2] at heq; exact heq
    · have h1 (k : Fin n) : (Units.map φ.toMonoidHom (x k) : L) = φ (x k : K) := rfl
      have h2 (k : Fin n) :
          (((Units.map φ.toMonoidHom (x k))⁻¹ : Lˣ) : L) = φ (((x k)⁻¹ : Kˣ) : K) := by
        rw [← map_inv (Units.map φ.toMonoidHom)]; rfl
      dsimp only at heq
      rw [h1 i, h2 i, h1 j, h2 j, ← map_add, ← map_add] at heq
      exact heq
  exact hallLittlewoodB_zero_zero_sq μ hxL

/-- **Type $\mathrm{B}_n$ classical specialization at $t = 0, s = 1$ (even orthogonal character)**:
for any field `K` with `2 ≠ 0`, `1 ≤ n`, Young diagram `μ` with `μ.colLen 0 ≤ n`, and regular torus
`x : Fin n → Kˣ`,
`(1 + if μ.rowLen (n - 1) = 0 then 1 else 0) * hallLittlewoodB K n μ x 0 1 * soEvenWeylDenom n x
= 2 * (soEvenSumMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + soEvenRho n) x).det`. -/
theorem hallLittlewoodB_zero_one_mul_soEvenWeylDenom {K : Type*} [Field K] [NeZero (2 : K)]
    {n : ℕ} (hn : 1 ≤ n) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n)
    {x : Fin n → Kˣ} (hx : IsSpRegularTorus n x) :
    (1 + if μ.rowLen (n - 1) = 0 then (1 : K) else 0) *
        hallLittlewoodB K n μ x 0 1 * soEvenWeylDenom n x =
      2 * (soEvenSumMatrix n ((fun i : Fin n ↦ (μ.rowLen i : ℤ)) + soEvenRho n) x).det := by
  have hcol_iff : μ.colLen 0 < n ↔ μ.rowLen (n - 1) = 0 := by
    constructor
    · intro hlt
      by_contra hne
      have hmem : (n - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    · intro h0
      by_contra hge
      have hmem : (n - 1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      omega
  have hzero_fac : hlBCZeroFactor K n μ 0 1 (-1) =
      1 + if μ.rowLen (n - 1) = 0 then (1 : K) else 0 := by
    rw [hlBCZeroFactor_zero]
    by_cases h0 : μ.rowLen (n - 1) = 0
    · rw [ite_eq_left (hcol_iff.mpr h0), ite_eq_left h0]; ring
    · rw [ite_eq_right (mt hcol_iff.mp h0), ite_eq_right h0]; ring
  have hfac_ne : (1 + if μ.rowLen (n - 1) = 0 then (1 : K) else 0 : K) ≠ 0 := by
    split_ifs
    · have : (1 : K) + 1 = 2 := by ring
      rw [this]; exact NeZero.ne (2 : K)
    · simp
  rw [hallLittlewoodB_def, hallLittlewoodBC_def, hlMultiplicity_zero, one_mul, hzero_fac,
    ← mul_assoc, mul_inv_cancel₀ hfac_ne, one_mul, soEvenWeylDenom_eq_prod hn,
    show (∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus x) 0 1 (-1)) *
        (2 * ∏ i : Fin n, ∏ j ∈ Ioi i,
          (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) =
        2 * ((∑ w : SignedPerm n, hlBCTerm K n μ (w.actTorus x) 0 1 (-1)) *
          ∏ i : Fin n, ∏ j ∈ Ioi i,
            (((x i : K) + (((x i)⁻¹ : Kˣ) : K)) - ((x j : K) + (((x j)⁻¹ : Kˣ) : K)))) by ring,
    sum_hlBCTerm_zero_mul_vandermonde μ hx 1 (-1)]
  congr 1; congr 1; ext i j
  simp only [Matrix.of_apply, soEvenSumMatrix_apply, Pi.add_apply, soEvenRho_apply, one_mul,
    neg_one_mul, sub_neg_eq_add, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, inv_inv]
  obtain ⟨hx_sq, hinv_sq⟩ := one_sub_sq_ne_zero_of_reg (hx.1 j)
  have hcancel1 : (1 - (x j : K)) * (1 + (x j : K)) / (1 - (x j : K) ^ 2) = 1 := by
    rw [div_eq_one_iff_eq hx_sq]; ring
  have hcancel2 : (1 - (((x j)⁻¹ : Kˣ) : K)) * (1 + (((x j)⁻¹ : Kˣ) : K)) /
      (1 - (((x j)⁻¹ : Kˣ) : K) ^ 2) = 1 := by
    rw [div_eq_one_iff_eq hinv_sq]; ring
  rw [hcancel1, hcancel2, mul_one, mul_one]
  set e : ℕ := μ.rowLen i + (n - 1 - (i : ℕ))
  have hexp : (μ.rowLen i : ℤ) + ((n : ℤ) - 1 - (i : ℤ)) = (e : ℤ) := by
    have hi : (i : ℕ) < n := i.isLt
    dsimp [e]; omega
  rw [hexp, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

end ClassicalSpecializations

/-! ### Section 6: Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete rank-`1` rectangular witness (`n = 1, k = 1`): over any field `K` and regular
`x : Fin 1 → Kˣ`,
`hallLittlewoodBC K 1 (YoungDiagram.rectangle 1 1) x t s₁ s₂ = x 0 + (x 0)⁻¹ - (s₁ + s₂)`. -/
theorem hallLittlewoodBC_one_one {K : Type*} [Field K] {x : Fin 1 → Kˣ}
    (hx : IsSpRegularTorus 1 x) (t s₁ s₂ : K) :
    hallLittlewoodBC K 1 (YoungDiagram.rectangle 1 1) x t s₁ s₂ =
      (x 0 : K) + (((x 0)⁻¹ : Kˣ) : K) - (s₁ + s₂) := by
  rw [hallLittlewoodBC_rectangle_eq_rectSum (le_refl 1) hx (by simp) s₁ s₂,
    hallLittlewoodBCRectSum_def]
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ ↦ b
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by fin_cases i; rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_one, show Ioi (0 : Fin 1) = ∅ by decide,
    Finset.prod_empty, mul_one, SignedPerm.signFlipTorus_apply, ↓reduceIte, Bool.false_eq_true,
    inv_inv, pow_one]
  have hx0_ne : (x 0 : K) ≠ 0 := (x 0).ne_zero
  obtain ⟨hx_sq, _⟩ := one_sub_sq_ne_zero_of_reg (hx.1 0)
  have h1_sub : 1 - (x 0 : K)⁻¹ ^ 2 = -(((x 0 : K)⁻¹) ^ 2 * (1 - (x 0 : K) ^ 2)) := by
    field_simp [hx0_ne]; ring
  rw [Units.val_inv_eq_inv_val, h1_sub]
  field_simp [hx0_ne, hx_sq]
  ring

/-- Concrete rank-`2` rectangular witness over `ℚ` (`n = 2, k = 1`, `x = ![2, 3]`, `t = 0`,
`s₁ = 0`, `s₂ = 0`): verifies exact non-vacuity and numerical agreement with the `Sp(4)`
character `spCharacter 2 ![1, 1] ![2, 3]`. -/
theorem hallLittlewoodBC_two_one_rat_witness :
    let x : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    IsSpRegularTorus 2 x ∧
      hallLittlewoodBC ℚ 2 (YoungDiagram.rectangle 2 1) x 0 0 0 =
        spCharacter 2 ![1, 1] x ∧
      hallLittlewoodBC ℚ 2 (YoungDiagram.rectangle 2 1) x 0 0 0 = 56 / 6 := by
  intro x
  have hreg : IsSpRegularTorus 2 x := isSpRegularTorus_witness_pos.1
  have hrect : hallLittlewoodBC ℚ 2 (YoungDiagram.rectangle 2 1) x 0 0 0 =
      spCharacter 2 ![1, 1] x := by
    have hrow : (fun i : Fin 2 ↦ ((YoungDiagram.rectangle 2 1).rowLen i : ℤ)) = ![1, 1] := by
      funext i; fin_cases i <;> simp [YoungDiagram.rowLen_rectangle]
    rw [← hrow, ← hallLittlewoodC_zero_zero (YoungDiagram.rectangle 2 1) hreg,
      hallLittlewoodC_eq_hallLittlewoodBC_of_sq 2 _ x 0 (r := 0) (by ring), neg_zero]
  refine ⟨hreg, hrect, ?_⟩
  rw [hrect, spCharacter_two_wedge]
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Units.val_inv_eq_inv_val, Units.val_mk0]
  norm_num

end Witnesses

end HallLittlewood
