module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Data.Sym.Card

/-!
# Graded Duals, Laurent Hilbert–Poincaré Series, and Inverse-Polynomial Modules

Reusable `ℤ`-graded linear algebra and Matlis-dual / Čech local cohomology infrastructure for
polynomial algebras:

1. **Suspension shifts and graded duals** (`Module.gradedShift`, `Module.gradedDual`,
   `Module.HasFiniteGradedDimZ`): for a `ℤ`-graded `K`-vector space `M : ℤ → Type v`, defines
   `(Σ^s M)_n = M_{n - s}`, `(M^∨)_n = (M_{-n})^*`, `(Σ^s M)^∨ ≃ₗ[K] Σ^{-s} (M^∨)`, and degreewise
   finite-dimensionality with `[Nontrivial]` witnesses over `ℚ`.
2. **Bounded-below Hilbert–Poincaré Laurent series** (`Module.IsBoundedBelowZ`,
   `Module.gradedHilbertSeries`): formal Laurent series `∑ n, (finrank K (M n) : ℤ) t^n` in
   `LaurentSeries ℤ`, with exact formulas for shifts, degreewise products, and degreewise short
   exact sequences.
3. **Inverse-polynomial modules, Čech quotient model, and graded endomorphism ring**
   (`MvPolynomial.InversePoly`, `MvPolynomial.inversePolyHomog`,
   `MvPolynomial.cechQuotientLinearEquiv`, `MvPolynomial.mulToEnd`): contraction
   `MvPolynomial σ R`-module on `(σ →₀ ℕ) →₀ R`, even-graded Hilbert–Poincaré series
   `(1 - t^2)^{-r}`, Čech quotient isomorphism `R[σ →₀ ℤ] ⧸ nonNegExpSubmodule ≃ₗ InversePoly`,
   and characterization of all `MvPolynomial σ R`-linear and homogeneous endomorphisms.

## Main declarations

* `Module.gradedShift`, `Module.gradedShift_def`, `Module.gradedShiftEquiv`,
  `Module.gradedShiftZeroEquiv`, `Module.gradedShiftAddEquiv`, `Module.finrank_gradedShift`.
* `Module.gradedDual`, `Module.gradedDual_def`, `Module.gradedDualEquiv`,
  `Module.gradedDualGradedShiftEquiv`, `Module.finrank_gradedDual`.
* `Module.HasFiniteGradedDimZ`, `Module.hasFiniteGradedDimZ_def`,
  `Module.hasFiniteGradedDimZ_iff`, `Module.HasFiniteGradedDimZ.gradedShift`,
  `Module.HasFiniteGradedDimZ.gradedDual`, `Module.HasFiniteGradedDimZ.prod`,
  `Module.hasFiniteGradedDimZ_const_rat`, `Module.not_hasFiniteGradedDimZ_finsupp_rat`.
* `Module.IsBoundedBelowZ`, `Module.isBoundedBelowZ_def`, `Module.isBoundedBelowZ_iff`,
  `Module.gradedHilbertSeries`, `Module.coeff_gradedHilbertSeries`,
  `Module.gradedHilbertSeries_gradedShift`, `Module.gradedHilbertSeries_prod`,
  `Module.gradedHilbertSeries_shortExact`.
* `MvPolynomial.InversePoly`, `MvPolynomial.invMonomial`, `MvPolynomial.smul_inversePoly_apply`,
  `MvPolynomial.monomial_smul_invMonomial`, `MvPolynomial.X_smul_invMonomial`,
  `MvPolynomial.inversePolyHomog`, `MvPolynomial.inversePolyHomogBasis`,
  `MvPolynomial.finrank_inversePolyHomog_even`, `MvPolynomial.finrank_inversePolyHomog_zero_vars`,
  `MvPolynomial.one_sub_single_two_pow_mul_gradedHilbertSeries_inversePolyHomog`.
* `MvPolynomial.toLaurentAlgHom`, `MvPolynomial.nonNegExpSubmodule`,
  `MvPolynomial.cechToInversePoly`, `MvPolynomial.cechQuotientLinearEquiv`.
* `MvPolynomial.mulToEnd`, `MvPolynomial.mulToEnd_injective`,
  `MvPolynomial.end_apply_eq_coeff_zero`,
  `MvPolynomial.existsUnique_poly_of_finite_support_coeff_zero`,
  `MvPolynomial.existsUnique_homogeneous_poly_of_graded_end`.
-/

@[expose] public section

universe u v w

/-! ### Part 1: `ℤ`-graded shifts, graded duals, and finite graded dimension -/

namespace Module

section GradedShift

/-- The `s`-fold suspension shift of a `ℤ`-graded family `M`, with degree-`n` component
`M (n - s)`. -/
def gradedShift (M : ℤ → Type v) (s : ℤ) : ℤ → Type v := fun n ↦ M (n - s)

/-- Definitional expansion of `Module.gradedShift`. -/
theorem gradedShift_def (M : ℤ → Type v) (s : ℤ) :
    gradedShift M s = fun n ↦ M (n - s) := rfl

/-- Additive group structure on the shifted component `gradedShift M s n`. -/
instance instAddCommGroupGradedShift {M : ℤ → Type v} (s n : ℤ)
    [AddCommGroup (M (n - s))] : AddCommGroup (gradedShift M s n) :=
  inferInstanceAs (AddCommGroup (M (n - s)))

/-- Module structure on the shifted component `gradedShift M s n`. -/
instance instModuleGradedShift {R : Type u} [Semiring R] {M : ℤ → Type v} (s n : ℤ)
    [AddCommGroup (M (n - s))] [Module R (M (n - s))] : Module R (gradedShift M s n) :=
  inferInstanceAs (Module R (M (n - s)))

/-- Finite-dimensionality transfers to shifted graded components. -/
instance instFiniteGradedShift {R : Type u} [Semiring R] {M : ℤ → Type v} (s n : ℤ)
    [AddCommGroup (M (n - s))] [Module R (M (n - s))] [Module.Finite R (M (n - s))] :
    Module.Finite R (gradedShift M s n) :=
  inferInstanceAs (Module.Finite R (M (n - s)))

section ShiftEquivs

variable (R : Type u) [Semiring R] (M : ℤ → Type v) [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]

/-- Canonical linear equivalence `M a ≃ₗ[R] M b` induced by an equality of integer degrees. -/
def gradedIndexEquiv {a b : ℤ} (h : a = b) : M a ≃ₗ[R] M b :=
  h ▸ LinearEquiv.refl R (M a)

@[simp]
theorem gradedIndexEquiv_rfl (a : ℤ) :
    gradedIndexEquiv R M (rfl : a = a) = LinearEquiv.refl R (M a) := rfl

@[simp]
theorem gradedIndexEquiv_symm {a b : ℤ} (h : a = b) :
    (gradedIndexEquiv R M h).symm = gradedIndexEquiv R M h.symm := by subst h; rfl

@[simp]
theorem gradedIndexEquiv_trans {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) :
    (gradedIndexEquiv R M h₁).trans (gradedIndexEquiv R M h₂) =
      gradedIndexEquiv R M (h₁.trans h₂) := by subst h₁; subst h₂; rfl

/-- Canonical linear equivalence identifying `gradedShift M s n` with `M (n - s)`. -/
def gradedShiftEquiv (s n : ℤ) : gradedShift M s n ≃ₗ[R] M (n - s) :=
  LinearEquiv.refl R (M (n - s))

/-- Zero suspension shift is canonically isomorphic to the identity in each degree. -/
def gradedShiftZeroEquiv (n : ℤ) : gradedShift M 0 n ≃ₗ[R] M n :=
  (gradedShiftEquiv R M 0 n).trans (gradedIndexEquiv R M (sub_zero n))

/-- Iterated suspension shifts compose additively: `Σ^s (Σ^t M) ≃ₗ Σ^{s + t} M`. -/
def gradedShiftAddEquiv (s t n : ℤ) :
    gradedShift (gradedShift M t) s n ≃ₗ[R] gradedShift M (s + t) n :=
  (gradedShiftEquiv R (gradedShift M t) s n).trans <|
    (gradedShiftEquiv R M t (n - s)).trans <|
      (gradedIndexEquiv R M (sub_sub n s t)).trans (gradedShiftEquiv R M (s + t) n).symm

end ShiftEquivs

/-- The rank of a shifted graded component equals the rank of the underlying shifted degree. -/
@[simp]
theorem finrank_gradedShift (K : Type u) [Ring K] (M : ℤ → Type v)
    [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)] (s n : ℤ) :
    Module.finrank K (gradedShift M s n) = Module.finrank K (M (n - s)) :=
  (gradedShiftEquiv K M s n).finrank_eq

end GradedShift

section GradedDual

variable (K : Type u) [Field K] (M : ℤ → Type v) [∀ k, AddCommGroup (M k)] [∀ k, Module K (M k)]

/-- The graded dual of a `ℤ`-graded `K`-vector space `M`, placing `(M (-n))^*` in degree `n`. -/
def gradedDual : ℤ → Type (max u v) := fun n ↦ Module.Dual K (M (-n))

/-- Definitional expansion of `Module.gradedDual`. -/
theorem gradedDual_def : gradedDual K M = fun n ↦ Module.Dual K (M (-n)) := rfl

/-- Additive group structure on the degree-`n` graded dual `gradedDual K M n`. -/
instance instAddCommGroupGradedDual (n : ℤ) : AddCommGroup (gradedDual K M n) :=
  inferInstanceAs (AddCommGroup (Module.Dual K (M (-n))))

/-- Vector-space structure on the degree-`n` graded dual `gradedDual K M n`. -/
instance instModuleGradedDual (n : ℤ) : Module K (gradedDual K M n) :=
  inferInstanceAs (Module K (Module.Dual K (M (-n))))

/-- Finite-dimensionality transfers to each component of `gradedDual K M`. -/
instance instFiniteGradedDual (n : ℤ) [Module.Finite K (M (-n))] :
    Module.Finite K (gradedDual K M n) :=
  inferInstanceAs (Module.Finite K (Module.Dual K (M (-n))))

/-- Canonical linear equivalence identifying `gradedDual K M n` with `Module.Dual K (M (-n))`. -/
def gradedDualEquiv (n : ℤ) : gradedDual K M n ≃ₗ[K] Module.Dual K (M (-n)) :=
  LinearEquiv.refl K (Module.Dual K (M (-n)))

/-- Graded duality negates suspension shifts: `(Σ^s M)^∨ ≃ₗ[K] Σ^{-s} (M^∨)` in every degree. -/
noncomputable def gradedDualGradedShiftEquiv (s n : ℤ) :
    gradedDual K (gradedShift M s) n ≃ₗ[K] gradedShift (gradedDual K M) (-s) n :=
  let e : M (-(n - -s)) ≃ₗ[K] gradedShift M s (-n) :=
    (gradedIndexEquiv K M (by omega : -(n - -s) = -n - s)).trans
      (gradedShiftEquiv K M s (-n)).symm
  (gradedDualEquiv K (gradedShift M s) n).trans <|
    e.dualMap.trans <|
      (gradedDualEquiv K M (n - -s)).symm.trans
        (gradedShiftEquiv K (gradedDual K M) (-s) n).symm

@[simp]
theorem gradedDualGradedShiftEquiv_apply (s n : ℤ)
    (φ : gradedDual K (gradedShift M s) n) (x : M (-(n - -s))) :
    gradedDualEquiv K M (n - -s)
        (gradedShiftEquiv K (gradedDual K M) (-s) n
          (gradedDualGradedShiftEquiv K M s n φ)) x =
      gradedDualEquiv K (gradedShift M s) n φ
        ((gradedShiftEquiv K M s (-n)).symm
          (gradedIndexEquiv K M (by omega : -(n - -s) = -n - s) x)) := rfl

@[simp]
theorem gradedDualGradedShiftEquiv_symm_apply (s n : ℤ)
    (ψ : gradedShift (gradedDual K M) (-s) n) (y : gradedShift M s (-n)) :
    gradedDualEquiv K (gradedShift M s) n
        ((gradedDualGradedShiftEquiv K M s n).symm ψ) y =
      gradedDualEquiv K M (n - -s) (gradedShiftEquiv K (gradedDual K M) (-s) n ψ)
        (gradedIndexEquiv K M (by omega : -n - s = -(n - -s))
          (gradedShiftEquiv K M s (-n) y)) := by
  change gradedDualEquiv K M (n - -s) (gradedShiftEquiv K (gradedDual K M) (-s) n ψ)
    ((gradedIndexEquiv K M (by omega : -(n - -s) = -n - s)).symm
      (gradedShiftEquiv K M s (-n) y)) = _
  rw [gradedIndexEquiv_symm]

/-- The `K`-dimension of `(M^∨)_n` equals the `K`-dimension of `M_{-n}`. -/
@[simp]
theorem finrank_gradedDual (n : ℤ) :
    Module.finrank K (gradedDual K M n) = Module.finrank K (M (-n)) :=
  (gradedDualEquiv K M n).finrank_eq.trans Subspace.dual_finrank_eq

end GradedDual

section HasFiniteGradedDimZ

variable (K : Type u) [Field K]

/-- A `ℤ`-graded `K`-vector space `M` has degreewise finite dimension if `M n` is
finite-dimensional over `K` for every `n : ℤ`. -/
def HasFiniteGradedDimZ (M : ℤ → Type v) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] : Prop :=
  ∀ n : ℤ, Module.Finite K (M n)

/-- Definitional equality for `Module.HasFiniteGradedDimZ`. -/
theorem hasFiniteGradedDimZ_def (M : ℤ → Type v)
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] :
    HasFiniteGradedDimZ K M = ∀ n : ℤ, Module.Finite K (M n) := rfl

/-- Characterization of `Module.HasFiniteGradedDimZ`. -/
@[simp, grind =]
theorem hasFiniteGradedDimZ_iff (M : ℤ → Type v)
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)] :
    HasFiniteGradedDimZ K M ↔ ∀ n : ℤ, Module.Finite K (M n) := Iff.rfl

variable {K} {M : ℤ → Type v} {N : ℤ → Type w}
  [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
  [∀ n, AddCommGroup (N n)] [∀ n, Module K (N n)]

/-- Degreewise finite-dimensionality extracts `Module.Finite K (M n)` at every degree `n`. -/
theorem HasFiniteGradedDimZ.finite (hM : HasFiniteGradedDimZ K M) (n : ℤ) :
    Module.Finite K (M n) := hM n

/-- Degreewise `K`-linear equivalences preserve `HasFiniteGradedDimZ`. -/
theorem HasFiniteGradedDimZ.congr (e : ∀ n, M n ≃ₗ[K] N n) :
    HasFiniteGradedDimZ K M ↔ HasFiniteGradedDimZ K N :=
  ⟨fun h n ↦ let _ := h n; Module.Finite.equiv (e n),
   fun h n ↦ let _ := h n; Module.Finite.equiv (e n).symm⟩

/-- `HasFiniteGradedDimZ` is closed under suspension shifts. -/
theorem HasFiniteGradedDimZ.gradedShift (hM : HasFiniteGradedDimZ K M) (s : ℤ) :
    HasFiniteGradedDimZ K (Module.gradedShift M s) := fun n ↦
  let _ := hM (n - s); inferInstance

/-- `HasFiniteGradedDimZ` is closed under graded duals. -/
theorem HasFiniteGradedDimZ.gradedDual (hM : HasFiniteGradedDimZ K M) :
    HasFiniteGradedDimZ K (Module.gradedDual K M) := fun n ↦
  let _ := hM (-n); inferInstance

/-- `HasFiniteGradedDimZ` is closed under degreewise products. -/
theorem HasFiniteGradedDimZ.prod (hM : HasFiniteGradedDimZ K M) (hN : HasFiniteGradedDimZ K N) :
    HasFiniteGradedDimZ K (fun n ↦ M n × N n) := fun n ↦
  let _ := hM n; let _ := hN n; inferInstance

theorem hasFiniteGradedDimZ_prod_iff :
    HasFiniteGradedDimZ K (fun n ↦ M n × N n) ↔
      HasFiniteGradedDimZ K M ∧ HasFiniteGradedDimZ K N := by
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, fun n ↦ ?_⟩, fun ⟨hM, hN⟩ ↦ hM.prod hN⟩
  · have := h n
    exact Module.Finite.of_surjective (LinearMap.fst K (M n) (N n)) Prod.fst_surjective
  · have := h n
    exact Module.Finite.of_surjective (LinearMap.snd K (M n) (N n)) Prod.snd_surjective

/-- Positive `[Nontrivial]` witness: `n ↦ ℚ` satisfies `HasFiniteGradedDimZ ℚ`. -/
theorem hasFiniteGradedDimZ_const_rat : HasFiniteGradedDimZ ℚ (fun _ : ℤ ↦ ℚ) :=
  fun _ ↦ inferInstance

/-- Negative `[Nontrivial]` witness: `n ↦ (ℕ →₀ ℚ)` fails `HasFiniteGradedDimZ ℚ`. -/
theorem not_hasFiniteGradedDimZ_finsupp_rat :
    ¬ HasFiniteGradedDimZ ℚ (fun _ : ℤ ↦ (ℕ →₀ ℚ)) := by
  intro h; have := h 0
  have : Finite ℕ :=
    (Finsupp.basisSingleOne : Module.Basis ℕ ℚ (ℕ →₀ ℚ)).finite_index_of_rank_lt_aleph0
      (Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ))
  exact not_finite ℕ

end HasFiniteGradedDimZ

/-! ### Part 2: Bounded-below `ℤ`-graded Hilbert–Poincaré Laurent series -/

section BoundedBelowAndHilbertSeries

/-- A `ℤ`-graded family `M` is *bounded below* if there exists an integer `d₀` below which every
component `M n` is a subsingleton. -/
def IsBoundedBelowZ (M : ℤ → Type v) : Prop :=
  ∃ d₀ : ℤ, ∀ n < d₀, Subsingleton (M n)

/-- Definitional equality for `Module.IsBoundedBelowZ`. -/
theorem isBoundedBelowZ_def (M : ℤ → Type v) :
    IsBoundedBelowZ M = ∃ d₀ : ℤ, ∀ n < d₀, Subsingleton (M n) := rfl

/-- Characterization of `Module.IsBoundedBelowZ`. -/
@[simp, grind =]
theorem isBoundedBelowZ_iff (M : ℤ → Type v) :
    IsBoundedBelowZ M ↔ ∃ d₀ : ℤ, ∀ n < d₀, Subsingleton (M n) := Iff.rfl

/-- Degreewise equivalences preserve `IsBoundedBelowZ`. -/
theorem IsBoundedBelowZ.congr {M : ℤ → Type v} {N : ℤ → Type w} (e : ∀ n, M n ≃ N n) :
    IsBoundedBelowZ M ↔ IsBoundedBelowZ N :=
  ⟨fun ⟨d₀, hd₀⟩ ↦ ⟨d₀, fun n hn ↦ let _ := hd₀ n hn; (e n).symm.subsingleton⟩,
   fun ⟨d₀, hd₀⟩ ↦ ⟨d₀, fun n hn ↦ let _ := hd₀ n hn; (e n).subsingleton⟩⟩

/-- `IsBoundedBelowZ` is closed under suspension shifts. -/
theorem IsBoundedBelowZ.gradedShift {M : ℤ → Type v} (hM : IsBoundedBelowZ M) (s : ℤ) :
    IsBoundedBelowZ (Module.gradedShift M s) :=
  let ⟨d₀, hd₀⟩ := hM; ⟨d₀ + s, fun n hn ↦ hd₀ (n - s) (by omega)⟩

theorem isBoundedBelowZ_gradedShift_iff {M : ℤ → Type v} (s : ℤ) :
    IsBoundedBelowZ (Module.gradedShift M s) ↔ IsBoundedBelowZ M := by
  refine ⟨fun ⟨d₀, hd₀⟩ ↦ ⟨d₀ - s, fun n hn ↦ ?_⟩, fun h ↦ h.gradedShift s⟩
  have hsub : Subsingleton (M (n + s - s)) := hd₀ (n + s) (by omega)
  rwa [add_sub_cancel_right] at hsub

/-- `IsBoundedBelowZ` is closed under degreewise products. -/
theorem IsBoundedBelowZ.prod {M : ℤ → Type v} {N : ℤ → Type w}
    (hM : IsBoundedBelowZ M) (hN : IsBoundedBelowZ N) :
    IsBoundedBelowZ (fun n ↦ M n × N n) := by
  obtain ⟨dM, hdM⟩ := hM; obtain ⟨dN, hdN⟩ := hN
  refine ⟨min dM dN, fun n hn ↦ ?_⟩
  have := hdM n (lt_of_lt_of_le hn (min_le_left _ _))
  have := hdN n (lt_of_lt_of_le hn (min_le_right _ _))
  infer_instance

theorem isBoundedBelowZ_prod_iff {M : ℤ → Type v} {N : ℤ → Type w}
    [∀ n, Nonempty (M n)] [∀ n, Nonempty (N n)] :
    IsBoundedBelowZ (fun n ↦ M n × N n) ↔ IsBoundedBelowZ M ∧ IsBoundedBelowZ N := by
  refine ⟨fun ⟨d₀, hd₀⟩ ↦ ⟨⟨d₀, fun n hn ↦ ?_⟩, ⟨d₀, fun n hn ↦ ?_⟩⟩,
    fun ⟨hM, hN⟩ ↦ hM.prod hN⟩
  · have := hd₀ n hn; obtain ⟨y⟩ := ‹∀ n, Nonempty (N n)› n
    exact ⟨fun a b ↦ congrArg Prod.fst (Subsingleton.elim (a, y) (b, y))⟩
  · have := hd₀ n hn; obtain ⟨x⟩ := ‹∀ n, Nonempty (M n)› n
    exact ⟨fun a b ↦ congrArg Prod.snd (Subsingleton.elim (x, a) (x, b))⟩

/-- Negative `[Nontrivial]` witness: `n ↦ ℚ` is not bounded below. -/
theorem not_isBoundedBelowZ_const_rat : ¬ IsBoundedBelowZ (fun _ : ℤ ↦ ℚ) := by
  rintro ⟨d₀, hd₀⟩; have := hd₀ (d₀ - 1) (by omega)
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

section HilbertSeries

variable (K : Type u) [Field K] (M : ℤ → Type v) [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]

/-- The Hilbert–Poincaré formal Laurent series of a bounded-below `ℤ`-graded `K`-vector space `M`,
whose `n`-th coefficient is `(Module.finrank K (M n) : ℤ)`. -/
noncomputable def gradedHilbertSeries (hM : IsBoundedBelowZ M) : LaurentSeries ℤ :=
  HahnSeries.ofSuppBddBelow (fun n ↦ (Module.finrank K (M n) : ℤ)) <| by
    obtain ⟨d₀, hd₀⟩ := hM
    refine ⟨d₀, fun n hn ↦ ?_⟩
    by_contra hlt; push Not at hlt; have := hd₀ n hlt
    exact hn (by simp [Module.finrank_zero_of_subsingleton])

/-- The `n`-th coefficient of `gradedHilbertSeries K M hM` is `(Module.finrank K (M n) : ℤ)`. -/
@[simp, grind =]
theorem coeff_gradedHilbertSeries (hM : IsBoundedBelowZ M) (n : ℤ) :
    (gradedHilbertSeries K M hM).coeff n = (Module.finrank K (M n) : ℤ) := rfl

/-- Suspending a bounded-below `ℤ`-graded vector space by `s` multiplies its Hilbert–Poincaré
Laurent series by `t^s` (`HahnSeries.single s 1`). -/
theorem gradedHilbertSeries_gradedShift (hM : IsBoundedBelowZ M) (s : ℤ) :
    gradedHilbertSeries K (gradedShift M s) (hM.gradedShift s) =
      HahnSeries.single s (1 : ℤ) * gradedHilbertSeries K M hM := by
  ext n
  rw [coeff_gradedHilbertSeries, finrank_gradedShift, HahnSeries.coeff_single_mul,
    one_mul, coeff_gradedHilbertSeries]

variable (N : ℤ → Type w) [∀ n, AddCommGroup (N n)] [∀ n, Module K (N n)]

/-- The Hilbert–Poincaré Laurent series of a degreewise product of degreewise finite-dimensional
bounded-below `ℤ`-graded vector spaces is the sum of their Laurent series. -/
theorem gradedHilbertSeries_prod (hM : IsBoundedBelowZ M) (hN : IsBoundedBelowZ N)
    (hfinM : HasFiniteGradedDimZ K M) (hfinN : HasFiniteGradedDimZ K N) :
    gradedHilbertSeries K (fun n ↦ M n × N n) (hM.prod hN) =
      gradedHilbertSeries K M hM + gradedHilbertSeries K N hN := by
  ext n; have := hfinM n; have := hfinN n; simp [Module.finrank_prod]

/-- Additivity of `gradedHilbertSeries` on degreewise short exact sequences
`0 → A n → B n → C n → 0` of degreewise finite-dimensional bounded-below `ℤ`-graded vector
spaces. -/
theorem gradedHilbertSeries_shortExact (C : ℤ → Type*)
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    (f : ∀ n, M n →ₗ[K] N n) (g : ∀ n, N n →ₗ[K] C n)
    (hf : ∀ n, Function.Injective (f n)) (hg : ∀ n, Function.Surjective (g n))
    (hex : ∀ n, LinearMap.range (f n) = LinearMap.ker (g n))
    (hM : IsBoundedBelowZ M) (hN : IsBoundedBelowZ N) (hC : IsBoundedBelowZ C)
    (hfinN : HasFiniteGradedDimZ K N) :
    gradedHilbertSeries K N hN =
      gradedHilbertSeries K M hM + gradedHilbertSeries K C hC := by
  ext n; have := hfinN n
  have hrg : Module.finrank K (LinearMap.range (g n)) = Module.finrank K (C n) := by
    rw [LinearMap.range_eq_top.mpr (hg n), finrank_top]
  have hker : Module.finrank K (LinearMap.ker (g n)) = Module.finrank K (M n) := by
    rw [← hex n, LinearMap.finrank_range_of_inj (hf n)]
  have hsum := LinearMap.finrank_range_add_finrank_ker (g n)
  rw [hrg, hker, add_comm] at hsum; simp [← hsum]

end HilbertSeries

/-- Degreewise `K`-linear equivalences preserve `gradedHilbertSeries`. -/
theorem gradedHilbertSeries_congr {K : Type u} [Field K] {M : ℤ → Type v} {N : ℤ → Type w}
    [∀ n, AddCommGroup (M n)] [∀ n, Module K (M n)]
    [∀ n, AddCommGroup (N n)] [∀ n, Module K (N n)]
    (e : ∀ n, M n ≃ₗ[K] N n) (hM : IsBoundedBelowZ M) (hN : IsBoundedBelowZ N) :
    gradedHilbertSeries K M hM = gradedHilbertSeries K N hN := by
  ext n; simp [(e n).finrank_eq]

end BoundedBelowAndHilbertSeries

end Module

/-! ### Part 3: Inverse-polynomial module `MvPolynomial.InversePoly`, Čech quotient, and End -/

namespace MvPolynomial

noncomputable section InversePolyCore

/-- The inverse-polynomial (Matlis-dual) module over `MvPolynomial σ R`, represented as finitely
supported `R`-linear combinations of exponent vectors `α : σ →₀ ℕ` (thought of as `x^{-α}`). -/
def InversePoly (σ : Type u) (R : Type v) [CommSemiring R] : Type (max u v) :=
  (σ →₀ ℕ) →₀ R

/-- Additive commutative monoid structure on `InversePoly σ R`. -/
instance instAddCommMonoidInversePoly {σ : Type u} {R : Type v} [CommSemiring R] :
    AddCommMonoid (InversePoly σ R) :=
  inferInstanceAs (AddCommMonoid ((σ →₀ ℕ) →₀ R))

/-- Additive commutative group structure on `InversePoly σ R` over a commutative ring. -/
instance instAddCommGroupInversePoly {σ : Type u} {S : Type v} [CommRing S] :
    AddCommGroup (InversePoly σ S) :=
  inferInstanceAs (AddCommGroup ((σ →₀ ℕ) →₀ S))

/-- Base-ring `R`-module structure on `InversePoly σ R`. -/
instance instModuleBaseInversePoly {σ : Type u} {R : Type v} [CommSemiring R] :
    Module R (InversePoly σ R) :=
  inferInstanceAs (Module R ((σ →₀ ℕ) →₀ R))

/-- Coefficient evaluation `FunLike` instance on `InversePoly σ R`. -/
instance instFunLikeInversePoly {σ : Type u} {R : Type v} [CommSemiring R] :
    FunLike (InversePoly σ R) (σ →₀ ℕ) R :=
  inferInstanceAs (FunLike ((σ →₀ ℕ) →₀ R) (σ →₀ ℕ) R)

/-- Canonical `R`-linear equivalence between `InversePoly σ R` and `(σ →₀ ℕ) →₀ R`. -/
def InversePoly.toFinsupp (σ : Type u) (R : Type v) [CommSemiring R] :
    InversePoly σ R ≃ₗ[R] ((σ →₀ ℕ) →₀ R) :=
  LinearEquiv.refl R ((σ →₀ ℕ) →₀ R)

section BasicAPI

variable {σ : Type u} {R : Type v} [CommSemiring R]

/-- Extensionality for `InversePoly σ R`: two elements agree iff all coefficients agree. -/
@[ext]
theorem InversePoly.ext {x y : InversePoly σ R} (h : ∀ α, x α = y α) : x = y := Finsupp.ext h

@[simp] theorem InversePoly.zero_apply (α : σ →₀ ℕ) : (0 : InversePoly σ R) α = 0 := rfl

@[simp] theorem InversePoly.add_apply (x y : InversePoly σ R) (α : σ →₀ ℕ) :
    (x + y) α = x α + y α := rfl

@[simp] theorem InversePoly.smul_apply (r : R) (x : InversePoly σ R) (α : σ →₀ ℕ) :
    (r • x) α = r * x α := rfl

@[simp] theorem InversePoly.toFinsupp_apply (x : InversePoly σ R) (α : σ →₀ ℕ) :
    InversePoly.toFinsupp σ R x α = x α := rfl

@[simp] theorem InversePoly.toFinsupp_symm_apply (f : (σ →₀ ℕ) →₀ R) (α : σ →₀ ℕ) :
    (InversePoly.toFinsupp σ R).symm f α = f α := rfl

/-- The support of an element of `InversePoly σ R`. -/
def InversePoly.support (x : InversePoly σ R) : Finset (σ →₀ ℕ) :=
  Finsupp.support (InversePoly.toFinsupp σ R x)

@[simp, grind =]
theorem InversePoly.mem_support_iff (x : InversePoly σ R) (α : σ →₀ ℕ) :
    α ∈ x.support ↔ x α ≠ 0 := Finsupp.mem_support_iff

/-- The inverse monomial `r · x^{-α}` in `InversePoly σ R`. -/
def invMonomial (α : σ →₀ ℕ) (r : R) : InversePoly σ R := Finsupp.single α r

@[simp] theorem invMonomial_apply [DecidableEq σ] (α β : σ →₀ ℕ) (r : R) :
    (invMonomial α r) β = if α = β then r else 0 := Finsupp.single_apply

@[simp] theorem invMonomial_apply_self (α : σ →₀ ℕ) (r : R) : (invMonomial α r) α = r :=
  Finsupp.single_eq_same

@[simp] theorem invMonomial_zero (α : σ →₀ ℕ) : invMonomial α (0 : R) = 0 := Finsupp.single_zero α

theorem invMonomial_add (α : σ →₀ ℕ) (r s : R) :
    invMonomial α (r + s) = invMonomial α r + invMonomial α s := Finsupp.single_add α r s

theorem invMonomial_smul (α : σ →₀ ℕ) (r s : R) :
    r • invMonomial α s = invMonomial α (r * s) := Finsupp.smul_single r α s

/-- Every element of `InversePoly σ R` is the finite sum of its inverse monomials. -/
theorem InversePoly.sum_invMonomial (x : InversePoly σ R) :
    ∑ α ∈ x.support, invMonomial α (x α) = x :=
  Finsupp.sum_single (InversePoly.toFinsupp σ R x)

/-- Contraction scalar multiplication of `MvPolynomial σ R` on `InversePoly σ R`, whose
coefficient at `γ` is `p.coeff.sum fun β c ↦ c * x (γ + β)`. -/
instance instSMulMvPolynomialInversePoly : SMul (MvPolynomial σ R) (InversePoly σ R) where
  smul p x :=
    Finsupp.ofSupportFinite (fun γ ↦ p.coeff.sum fun β c ↦ c * x (γ + β)) <| by
      refine ((x.support.finite_toSet.prod p.coeff.support.finite_toSet).image
        (fun ab : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ ab.1 - ab.2)).subset fun γ hγ ↦ ?_
      simp only [Function.mem_support, ne_eq] at hγ
      have hex : ∃ β ∈ p.coeff.support, p.coeff β * x (γ + β) ≠ 0 := by
        by_contra hall; push Not at hall
        exact hγ (Finset.sum_eq_zero fun β hβ ↦ hall β hβ)
      obtain ⟨β, hβ, hne⟩ := hex
      exact ⟨(γ + β, β), ⟨(InversePoly.mem_support_iff x _).mpr (right_ne_zero_of_mul hne), hβ⟩,
        add_tsub_cancel_right γ β⟩

/-- Explicit coefficient formula for the `MvPolynomial σ R`-action on `InversePoly σ R`. -/
@[simp]
theorem smul_inversePoly_apply (p : MvPolynomial σ R) (x : InversePoly σ R) (γ : σ →₀ ℕ) :
    (p • x) γ = p.coeff.sum fun β c ↦ c * x (γ + β) := rfl

theorem monomial_smul_inversePoly_apply (β : σ →₀ ℕ) (c : R) (x : InversePoly σ R)
    (γ : σ →₀ ℕ) : (monomial β c • x) γ = c * x (γ + β) := by
  rw [smul_inversePoly_apply, show (monomial β c).coeff = Finsupp.single β c from rfl,
    Finsupp.sum_single_index (zero_mul _)]

/-- `MvPolynomial σ R`-module structure on `InversePoly σ R` via contraction of exponents. -/
instance instModuleMvPolynomialInversePoly : Module (MvPolynomial σ R) (InversePoly σ R) where
  one_smul x := by
    ext γ
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 from rfl,
      monomial_smul_inversePoly_apply, add_zero, one_mul]
  add_smul p q x := by
    ext γ; simp only [smul_inversePoly_apply, InversePoly.add_apply, AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  zero_smul x := by ext γ; simp [smul_inversePoly_apply]
  smul_zero p := by ext γ; simp [smul_inversePoly_apply]
  smul_add p x y := by
    ext γ; simp only [smul_inversePoly_apply, InversePoly.add_apply, mul_add]
    exact Finsupp.sum_add
  mul_smul p q x := by
    have hadd : ∀ p₁ p₂ : MvPolynomial σ R, ∀ y : InversePoly σ R,
        (p₁ + p₂) • y = p₁ • y + p₂ • y := fun p₁ p₂ y ↦ by
      ext γ; simp only [smul_inversePoly_apply, InversePoly.add_apply, AddMonoidAlgebra.coeff_add]
      exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
    induction p using MvPolynomial.induction_on' with
    | monomial β c =>
      induction q using MvPolynomial.induction_on' with
      | monomial β' c' =>
        ext γ
        rw [monomial_mul_monomial, monomial_smul_inversePoly_apply,
          monomial_smul_inversePoly_apply, monomial_smul_inversePoly_apply,
          mul_assoc, add_assoc]
      | add q₁ q₂ ih₁ ih₂ =>
        rw [mul_add, hadd, ih₁, ih₂, hadd]; ext γ; simp [mul_add]
    | add p₁ p₂ ih₁ ih₂ => rw [add_mul, hadd, ih₁, ih₂, hadd]

@[simp]
theorem C_smul_inversePoly (r : R) (x : InversePoly σ R) :
    (C r : MvPolynomial σ R) • x = r • x := by
  ext γ; rw [C_apply, monomial_smul_inversePoly_apply, add_zero, InversePoly.smul_apply]

/-- Scalar tower compatibility between `R`, `MvPolynomial σ R`, and `InversePoly σ R`. -/
instance instIsScalarTowerInversePoly : IsScalarTower R (MvPolynomial σ R) (InversePoly σ R) where
  smul_assoc r p x := by rw [← C_mul', mul_smul, C_smul_inversePoly]

/-- `R`-action and `MvPolynomial σ R`-action on `InversePoly σ R` commute. -/
instance instSMulCommClassBaseMvPolyInversePoly :
    SMulCommClass R (MvPolynomial σ R) (InversePoly σ R) where
  smul_comm r p x := by
    rw [← C_smul_inversePoly, ← C_smul_inversePoly, ← mul_smul, mul_comm, mul_smul]

/-- `MvPolynomial σ R`-action and `R`-action on `InversePoly σ R` commute. -/
instance instSMulCommClassMvPolyBaseInversePoly :
    SMulCommClass (MvPolynomial σ R) R (InversePoly σ R) :=
  SMulCommClass.symm R (MvPolynomial σ R) (InversePoly σ R)

/-- Action of a polynomial monomial on an inverse monomial: subtracts exponents when `β ≤ α`,
and annihilates otherwise. -/
@[simp]
theorem monomial_smul_invMonomial (β α : σ →₀ ℕ) (c r : R) :
    monomial β c • invMonomial α r =
      if β ≤ α then invMonomial (α - β) (c * r) else 0 := by
  classical
  ext γ
  rw [monomial_smul_inversePoly_apply, invMonomial_apply]
  by_cases hle : β ≤ α
  · simp only [hle, ↓reduceIte, invMonomial_apply]
    by_cases h1 : α = γ + β
    · have h2 : α - β = γ := by rw [h1, add_tsub_cancel_right]
      simp [h1]
    · have h2 : α - β ≠ γ := fun heq ↦ h1 (by rw [← heq, tsub_add_cancel_of_le hle])
      simp [h1, h2]
  · have h1 : α ≠ γ + β := fun h ↦ hle (h ▸ le_add_self)
    simp [hle, h1]

/-- Action of an indeterminate `X i` on an inverse monomial lowers the `i`-th exponent by `1`
when positive, and annihilates otherwise. -/
@[simp]
theorem X_smul_invMonomial (i : σ) (α : σ →₀ ℕ) (r : R) :
    (X i : MvPolynomial σ R) • invMonomial α r =
      if 0 < α i then invMonomial (α - Finsupp.single i 1) r else 0 := by
  have hle : Finsupp.single i 1 ≤ α ↔ 0 < α i := by rw [Finsupp.single_le_iff]; omega
  rw [X, monomial_smul_invMonomial, one_mul, if_congr hle rfl rfl]

/-- Evaluating `(p • invMonomial α 1)` at exponent `0` recovers the `α`-th coefficient of `p`. -/
theorem smul_invMonomial_one_apply_zero (p : MvPolynomial σ R) (α : σ →₀ ℕ) :
    (p • invMonomial α (1 : R)) 0 = p.coeff α := by
  classical
  rw [smul_inversePoly_apply, Finsupp.sum]
  simp only [zero_add, invMonomial_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

/-- The `MvPolynomial σ R`-action on `InversePoly σ R` is faithful. -/
instance instFaithfulSMulInversePoly :
    FaithfulSMul (MvPolynomial σ R) (InversePoly σ R) where
  eq_of_smul_eq_smul h := by
    apply AddMonoidAlgebra.coeff_injective; ext α
    have h0 := congrArg (fun z : InversePoly σ R ↦ z 0) (h (invMonomial α 1))
    rwa [smul_invMonomial_one_apply_zero, smul_invMonomial_one_apply_zero] at h0

end BasicAPI

end InversePolyCore

/-! ### Part 3.2: Even homological grading and Hilbert–Poincaré Laurent series -/

section InversePolyHomog

section HomogGeneral

variable (σ : Type u) (R : Type v) [CommSemiring R]

/-- The even homological degree-`n` submodule of `InversePoly σ R`, consisting of linear
combinations of inverse monomials `invMonomial α r` with `2 * α.degree = n`. -/
def inversePolyHomog (n : ℤ) : Submodule R (InversePoly σ R) where
  carrier := {x | ∀ α : σ →₀ ℕ, x α ≠ 0 → 2 * (α.degree : ℤ) = n}
  add_mem' {x y} hx hy α hα := by
    by_cases hx0 : x α = 0
    · exact hy α (by simpa [hx0] using hα)
    · exact hx α hx0
  zero_mem' _ hα := absurd rfl hα
  smul_mem' _ {_} hx α hα := hx α (right_ne_zero_of_mul hα)

section
variable {σ R}

/-- Membership criterion for `inversePolyHomog σ R n`. -/
@[simp, grind =]
theorem mem_inversePolyHomog_iff (n : ℤ) (x : InversePoly σ R) :
    x ∈ inversePolyHomog σ R n ↔ ∀ α : σ →₀ ℕ, x α ≠ 0 → 2 * (α.degree : ℤ) = n := Iff.rfl

/-- An inverse monomial `invMonomial α r` lies in `inversePolyHomog σ R n` whenever
`2 * α.degree = n`. -/
theorem invMonomial_mem_inversePolyHomog {α : σ →₀ ℕ} {n : ℤ}
    (hα : 2 * (α.degree : ℤ) = n) (r : R) :
    invMonomial α r ∈ inversePolyHomog σ R n := by
  classical
  intro β hβ
  rw [invMonomial_apply] at hβ
  have heq : α = β := by by_contra hne; simp [hne] at hβ
  exact heq ▸ hα

end

/-- `inversePolyHomog σ R n` is the `R`-span of `invMonomial α 1` with `2 * α.degree = n`. -/
theorem inversePolyHomog_eq_span (n : ℤ) :
    inversePolyHomog σ R n =
      Submodule.span R {x : InversePoly σ R |
        ∃ α : σ →₀ ℕ, 2 * (α.degree : ℤ) = n ∧ x = invMonomial α 1} := by
  refine le_antisymm ?_ ?_
  · intro x hx; rw [← x.sum_invMonomial]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hdeg : 2 * (α.degree : ℤ) = n := hx α ((InversePoly.mem_support_iff x α).mp hα)
    rw [← mul_one (x α), ← invMonomial_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hdeg, rfl⟩)
  · rw [Submodule.span_le]; rintro x ⟨α, hα, rfl⟩; exact invMonomial_mem_inversePolyHomog hα 1

/-- `inversePolyHomog σ R n` vanishes in negative degrees. -/
theorem subsingleton_inversePolyHomog_of_neg {n : ℤ} (hn : n < 0) :
    Subsingleton (inversePolyHomog σ R n) := by
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩; ext α
  have hx0 : x α = 0 := by by_contra hne; have := hx α hne; omega
  have hy0 : y α = 0 := by by_contra hne; have := hy α hne; omega
  rw [hx0, hy0]

/-- `inversePolyHomog σ R n` vanishes in odd degrees. -/
theorem subsingleton_inversePolyHomog_of_odd {n : ℤ} (hn : Odd n) :
    Subsingleton (inversePolyHomog σ R n) := by
  obtain ⟨k, rfl⟩ := hn
  refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩; ext α
  have hx0 : x α = 0 := by by_contra hne; have := hx α hne; omega
  have hy0 : y α = 0 := by by_contra hne; have := hy α hne; omega
  rw [hx0, hy0]

/-- The graded family `n ↦ inversePolyHomog σ R n` is bounded below at `0`. -/
theorem isBoundedBelowZ_inversePolyHomog :
    Module.IsBoundedBelowZ (fun n : ℤ ↦ inversePolyHomog σ R n) :=
  ⟨0, fun _ hn ↦ subsingleton_inversePolyHomog_of_neg σ R hn⟩

/-- Canonical `R`-linear equivalence identifying `inversePolyHomog σ R n` with finitely supported
functions on `{α : σ →₀ ℕ // 2 * (α.degree : ℤ) = n}`. -/
noncomputable def inversePolyHomogEquivFinsupp (n : ℤ) :
    inversePolyHomog σ R n ≃ₗ[R] ({α : σ →₀ ℕ // 2 * (α.degree : ℤ) = n} →₀ R) where
  toFun x :=
    Finsupp.ofSupportFinite (fun α ↦ x.1 α.1) <|
      (x.1.support.finite_toSet.preimage Subtype.val_injective.injOn).subset fun α hα ↦
        (InversePoly.mem_support_iff x.1 α.1).mpr hα
  invFun f :=
    ⟨(InversePoly.toFinsupp σ R).symm (Finsupp.embDomain (Function.Embedding.subtype _) f), by
      intro α hα; by_contra hdeg
      have hnot : α ∉ Set.range (Function.Embedding.subtype
          (fun α : σ →₀ ℕ ↦ 2 * (α.degree : ℤ) = n)) := by simpa using hdeg
      exact hα (Finsupp.embDomain_of_notMem_range _ f α hnot)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv x := by
    apply Subtype.ext; ext α
    by_cases hdeg : 2 * (α.degree : ℤ) = n
    · exact Finsupp.embDomain_apply_self (Function.Embedding.subtype _) _ ⟨α, hdeg⟩
    · have hnot : α ∉ Set.range (Function.Embedding.subtype
          (fun α : σ →₀ ℕ ↦ 2 * (α.degree : ℤ) = n)) := by simpa using hdeg
      have hx0 : x.1 α = 0 := by by_contra hne; exact hdeg (x.2 α hne)
      exact (Finsupp.embDomain_of_notMem_range _ _ α hnot).trans hx0.symm
  right_inv f := by
    ext ⟨α, hα⟩
    exact Finsupp.embDomain_apply_self (Function.Embedding.subtype _) f ⟨α, hα⟩

/-- Explicit `R`-basis of `inversePolyHomog σ R n` indexed by exponent vectors of degree `n / 2`. -/
noncomputable def inversePolyHomogBasis (n : ℤ) :
    Module.Basis {α : σ →₀ ℕ // 2 * (α.degree : ℤ) = n} R (inversePolyHomog σ R n) :=
  (Finsupp.basisSingleOne : Module.Basis _ R _).map (inversePolyHomogEquivFinsupp σ R n).symm

end HomogGeneral

private noncomputable def finsuppDegreeEquivSym (σ : Type u) (k : ℕ) :
    {α : σ →₀ ℕ // α.degree = k} ≃ Sym σ k := by
  classical
  exact
    { toFun := fun ⟨α, hα⟩ ↦ ⟨α.toMultiset, by
        rw [Finsupp.card_toMultiset]; simpa [Finsupp.degree_apply, Finsupp.sum] using hα⟩
      invFun := fun s ↦ ⟨s.1.toFinsupp, by simp [Finsupp.degree_apply]⟩
      left_inv := fun ⟨α, _⟩ ↦ Subtype.ext (Multiset.toFinsupp.right_inv α)
      right_inv := fun s ↦ Subtype.ext (Multiset.toFinsupp.left_inv s.1) }

private theorem finite_finsupp_degree_eq (σ : Type u) [Finite σ] (k : ℕ) :
    Finite {α : σ →₀ ℕ // α.degree = k} := by
  have := Fintype.ofFinite σ
  exact Finite.of_equiv (Sym σ k) (finsuppDegreeEquivSym σ k).symm

/-- For finite `σ` and a field `K`, `inversePolyHomog σ K` has degreewise finite dimension. -/
theorem hasFiniteGradedDimZ_inversePolyHomog (σ : Type u) (K : Type v) [Finite σ] [Field K] :
    Module.HasFiniteGradedDimZ K (fun n : ℤ ↦ inversePolyHomog σ K n) := by
  intro n
  by_cases hneg : n < 0
  · have := subsingleton_inversePolyHomog_of_neg σ K hneg; infer_instance
  · push Not at hneg; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hneg
    by_cases heven : Even m
    · obtain ⟨k, rfl⟩ := heven
      have := finite_finsupp_degree_eq σ k
      have : Finite {α : σ →₀ ℕ // 2 * (α.degree : ℤ) = ((k + k : ℕ) : ℤ)} :=
        Finite.of_equiv {α : σ →₀ ℕ // α.degree = k} (Equiv.subtypeEquivRight fun α ↦ by omega)
      exact Module.Finite.of_basis (inversePolyHomogBasis σ K ((k + k : ℕ) : ℤ))
    · have hodd : Odd (m : ℤ) := by
        rw [Nat.not_even_iff_odd] at heven; obtain ⟨k, rfl⟩ := heven; exact ⟨k, by push_cast; ring⟩
      have := subsingleton_inversePolyHomog_of_odd σ K hodd; infer_instance

/-- Over a field `K` in `r` variables, the degree-`2k` piece of `InversePoly (Fin r) K` has
dimension `Nat.multichoose r k`. -/
theorem finrank_inversePolyHomog_eq_multichoose (K : Type v) [Field K] (r k : ℕ) :
    Module.finrank K (inversePolyHomog (Fin r) K (2 * (k : ℤ))) = Nat.multichoose r k := by
  let e : {α : Fin r →₀ ℕ // 2 * (α.degree : ℤ) = 2 * (k : ℤ)} ≃ Sym (Fin r) k :=
    (Equiv.subtypeEquivRight fun α ↦ by omega).trans (finsuppDegreeEquivSym (Fin r) k)
  have : Finite {α : Fin r →₀ ℕ // 2 * (α.degree : ℤ) = 2 * (k : ℤ)} :=
    Finite.of_equiv (Sym (Fin r) k) e.symm
  have := Fintype.ofFinite {α : Fin r →₀ ℕ // 2 * (α.degree : ℤ) = 2 * (k : ℤ)}
  rw [Module.finrank_eq_card_basis (inversePolyHomogBasis (Fin r) K (2 * (k : ℤ))),
    Fintype.card_congr e, Sym.card_sym_eq_multichoose, Fintype.card_fin]

/-- Over a field `K` in `r ≥ 1` variables, `finrank K (inversePolyHomog (Fin r) K (2 * k))` equals
the binomial coefficient `(k + r - 1).choose (r - 1)`. -/
theorem finrank_inversePolyHomog_even (K : Type v) [Field K] {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Module.finrank K (inversePolyHomog (Fin r) K (2 * (k : ℤ))) =
      (k + r - 1).choose (r - 1) := by
  rw [finrank_inversePolyHomog_eq_multichoose, Nat.multichoose_eq,
    Nat.add_comm r k, ← Nat.choose_symm (by omega : k ≤ k + r - 1)]
  congr 1; omega

/-- Over a field `K` in `0` variables, `inversePolyHomog (Fin 0) K (2 * k)` has dimension `1`
for `k = 0` and `0` for `k > 0`. -/
theorem finrank_inversePolyHomog_zero_vars (K : Type v) [Field K] (k : ℕ) :
    Module.finrank K (inversePolyHomog (Fin 0) K (2 * (k : ℤ))) = if k = 0 then 1 else 0 := by
  rw [finrank_inversePolyHomog_eq_multichoose]; cases k <;> simp

private theorem finrank_inversePolyHomog_zero_of_neg_or_odd (K : Type v) [Field K] (r : ℕ)
    {n : ℤ} (h : n < 0 ∨ Odd n) : Module.finrank K (inversePolyHomog (Fin r) K n) = 0 := by
  rcases h with hneg | hodd
  · have := subsingleton_inversePolyHomog_of_neg (Fin r) K hneg
    exact Module.finrank_zero_of_subsingleton
  · have := subsingleton_inversePolyHomog_of_odd (Fin r) K hodd
    exact Module.finrank_zero_of_subsingleton

private theorem one_sub_single_two_mul_hilbert_succ (K : Type v) [Field K] (r : ℕ) :
    (1 - HahnSeries.single 2 (1 : ℤ)) *
        Module.gradedHilbertSeries K (fun n ↦ inversePolyHomog (Fin (r + 1)) K n)
          (isBoundedBelowZ_inversePolyHomog (Fin (r + 1)) K) =
      Module.gradedHilbertSeries K (fun n ↦ inversePolyHomog (Fin r) K n)
        (isBoundedBelowZ_inversePolyHomog (Fin r) K) := by
  ext n
  rw [sub_mul, one_mul, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul, one_mul,
    Module.coeff_gradedHilbertSeries, Module.coeff_gradedHilbertSeries,
    Module.coeff_gradedHilbertSeries]
  by_cases hneg : n < 0
  · rw [finrank_inversePolyHomog_zero_of_neg_or_odd K (r + 1) (Or.inl hneg),
      finrank_inversePolyHomog_zero_of_neg_or_odd K (r + 1) (Or.inl (by omega)),
      finrank_inversePolyHomog_zero_of_neg_or_odd K r (Or.inl hneg)]; simp
  · push Not at hneg; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hneg
    by_cases heven : Even m
    · obtain ⟨k, rfl⟩ := heven
      cases k with
      | zero =>
        have h0 : ((0 + 0 : ℕ) : ℤ) = 2 * ((0 : ℕ) : ℤ) := rfl
        have hm2 : ((0 + 0 : ℕ) : ℤ) - 2 = -2 := rfl
        rw [hm2, h0, finrank_inversePolyHomog_eq_multichoose,
          finrank_inversePolyHomog_eq_multichoose,
          finrank_inversePolyHomog_zero_of_neg_or_odd K (r + 1) (Or.inl (by omega))]; simp
      | succ k =>
        have h1 : (((k + 1) + (k + 1) : ℕ) : ℤ) = 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
        have h2 : (((k + 1) + (k + 1) : ℕ) : ℤ) - 2 = 2 * (k : ℤ) := by push_cast; ring
        rw [h2, h1, finrank_inversePolyHomog_eq_multichoose,
          finrank_inversePolyHomog_eq_multichoose, finrank_inversePolyHomog_eq_multichoose,
          Nat.multichoose_succ_succ]; push_cast; ring
    · have hodd : Odd (m : ℤ) := by
        rw [Nat.not_even_iff_odd] at heven; obtain ⟨k, rfl⟩ := heven; exact ⟨k, by push_cast; ring⟩
      have hodd2 : Odd ((m : ℤ) - 2) := by obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩
      rw [finrank_inversePolyHomog_zero_of_neg_or_odd K (r + 1) (Or.inr hodd),
        finrank_inversePolyHomog_zero_of_neg_or_odd K (r + 1) (Or.inr hodd2),
        finrank_inversePolyHomog_zero_of_neg_or_odd K r (Or.inr hodd)]; simp

/-- Exact Hilbert–Poincaré Laurent series identity for the inverse-polynomial module in `r`
variables: `(1 - t^2)^r · H(InversePoly (Fin r) K) = 1` in `LaurentSeries ℤ`. -/
theorem one_sub_single_two_pow_mul_gradedHilbertSeries_inversePolyHomog
    (K : Type v) [Field K] (r : ℕ) :
    (1 - HahnSeries.single 2 (1 : ℤ)) ^ r *
        Module.gradedHilbertSeries K (fun n ↦ inversePolyHomog (Fin r) K n)
          (isBoundedBelowZ_inversePolyHomog (Fin r) K) = 1 := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul]; ext n
    rw [Module.coeff_gradedHilbertSeries, HahnSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      rw [show (0 : ℤ) = 2 * ((0 : ℕ) : ℤ) from rfl, finrank_inversePolyHomog_zero_vars]; simp
    · simp only [hn, ↓reduceIte]
      by_cases hneg : n < 0
      · rw [finrank_inversePolyHomog_zero_of_neg_or_odd K 0 (Or.inl hneg)]; rfl
      · push Not at hneg; obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hneg
        by_cases heven : Even m
        · obtain ⟨k, rfl⟩ := heven; have hk : k ≠ 0 := by omega
          rw [show ((k + k : ℕ) : ℤ) = 2 * (k : ℤ) by push_cast; ring,
            finrank_inversePolyHomog_zero_vars]; simp [hk]
        · have hodd : Odd (m : ℤ) := by
            rw [Nat.not_even_iff_odd] at heven; obtain ⟨k, rfl⟩ := heven
            exact ⟨k, by push_cast; ring⟩
          rw [finrank_inversePolyHomog_zero_of_neg_or_odd K 0 (Or.inr hodd)]; rfl
  | succ r ih => rw [pow_succ, mul_assoc, one_sub_single_two_mul_hilbert_succ, ih]

end InversePolyHomog

/-! ### Part 3.3: Čech local cohomology quotient model -/

noncomputable section CechQuotient

section LaurentBase

variable (σ : Type u) (R : Type v) [CommSemiring R]

/-- Canonical `R`-algebra embedding of `MvPolynomial σ R` into the Laurent polynomial algebra
`AddMonoidAlgebra R (σ →₀ ℤ)`, sending `X i` to `single (Finsupp.single i 1) 1`. -/
def toLaurentAlgHom : MvPolynomial σ R →ₐ[R] AddMonoidAlgebra R (σ →₀ ℤ) :=
  MvPolynomial.aeval fun i ↦ AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R)

/-- `MvPolynomial σ R`-module structure on `AddMonoidAlgebra R (σ →₀ ℤ)` induced by
`toLaurentAlgHom σ R`. -/
@[instance_reducible]
def instModuleMvPolynomialLaurent :
    Module (MvPolynomial σ R) (AddMonoidAlgebra R (σ →₀ ℤ)) :=
  Module.compHom (AddMonoidAlgebra R (σ →₀ ℤ)) (toLaurentAlgHom σ R).toRingHom

scoped[GradedDual] attribute [instance] MvPolynomial.instModuleMvPolynomialLaurent

end LaurentBase

open scoped GradedDual

section LaurentAPI

variable {σ : Type u} {R : Type v} [CommSemiring R]

@[simp]
theorem toLaurentAlgHom_X (i : σ) :
    toLaurentAlgHom σ R (X i) = AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : R) :=
  MvPolynomial.aeval_X _ i

theorem toLaurentAlgHom_C (r : R) :
    toLaurentAlgHom σ R (C r) = AddMonoidAlgebra.single (0 : σ →₀ ℤ) r := by
  rw [toLaurentAlgHom, MvPolynomial.aeval_C]; rfl

/-- `toLaurentAlgHom` sends `monomial β c` to `single (β.mapRange Int.ofNat rfl) c`. -/
@[simp]
theorem toLaurentAlgHom_monomial (β : σ →₀ ℕ) (c : R) :
    toLaurentAlgHom σ R (monomial β c) =
      AddMonoidAlgebra.single (β.mapRange Int.ofNat rfl) c := by
  classical
  rw [monomial_eq, map_mul, toLaurentAlgHom_C, map_finsuppProd]
  have hpow : ∀ i : σ, toLaurentAlgHom σ R (X i ^ β i) =
      AddMonoidAlgebra.single (Finsupp.single i (β i : ℤ)) (1 : R) := fun i ↦ by
    rw [map_pow, toLaurentAlgHom_X, AddMonoidAlgebra.single_pow, one_pow,
      Finsupp.smul_single, nsmul_eq_mul, mul_one]
  have hsum : ∀ s : Finset σ,
      ∏ i ∈ s, AddMonoidAlgebra.single (Finsupp.single i (β i : ℤ)) (1 : R) =
        AddMonoidAlgebra.single (∑ i ∈ s, Finsupp.single i (β i : ℤ)) (1 : R) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, one_mul,
        Finset.sum_insert ha]
  rw [Finsupp.prod]; simp_rw [hpow]
  rw [hsum, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  congr 1; ext i
  rw [Finsupp.mapRange_apply, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem smul_laurent_eq (p : MvPolynomial σ R) (f : AddMonoidAlgebra R (σ →₀ ℤ)) :
    p • f = toLaurentAlgHom σ R p * f := rfl

end LaurentAPI

section NonNegExp

variable (σ : Type u) (R : Type v) [CommSemiring R]

/-- The `MvPolynomial σ R`-submodule of `AddMonoidAlgebra R (σ →₀ ℤ)` spanned by Laurent
monomials having at least one nonnegative exponent coordinate. -/
def nonNegExpSubmodule : Submodule (MvPolynomial σ R) (AddMonoidAlgebra R (σ →₀ ℤ)) where
  carrier := {f | ∀ e : σ →₀ ℤ, f.coeff e ≠ 0 → ∃ i : σ, 0 ≤ e i}
  add_mem' {f g} hf hg e he := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
    by_cases hf0 : f.coeff e = 0
    · exact hg e (by rw [hf0, zero_add] at he; exact he)
    · exact hf e hf0
  zero_mem' _ he := absurd rfl he
  smul_mem' p {f} hf := by
    induction p using MvPolynomial.induction_on' with
    | monomial β c =>
      intro e he
      rw [smul_laurent_eq, toLaurentAlgHom_monomial, AddMonoidAlgebra.coeff_single_mul_apply] at he
      obtain ⟨i, hi⟩ := hf (-β.mapRange Int.ofNat rfl + e) (right_ne_zero_of_mul he)
      rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.mapRange_apply, Int.ofNat_eq_natCast] at hi
      exact ⟨i, by omega⟩
    | add p₁ p₂ ih₁ ih₂ =>
      intro e he
      rw [add_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at he
      by_cases h1 : (p₁ • f).coeff e = 0
      · exact ih₂ e (by rw [h1, zero_add] at he; exact he)
      · exact ih₁ e h1

section
variable {σ R}

/-- Membership criterion for `nonNegExpSubmodule σ R`. -/
@[simp, grind =]
theorem mem_nonNegExpSubmodule_iff (f : AddMonoidAlgebra R (σ →₀ ℤ)) :
    f ∈ nonNegExpSubmodule σ R ↔ ∀ e : σ →₀ ℤ, f.coeff e ≠ 0 → ∃ i : σ, 0 ≤ e i := Iff.rfl

end

/-- `nonNegExpSubmodule σ R` is generated over `MvPolynomial σ R` by the Laurent monomials
having at least one nonnegative exponent. -/
theorem nonNegExpSubmodule_eq_span :
    nonNegExpSubmodule σ R =
      Submodule.span (MvPolynomial σ R) {x : AddMonoidAlgebra R (σ →₀ ℤ) |
        ∃ e : σ →₀ ℤ, (∃ i : σ, 0 ≤ e i) ∧ x = AddMonoidAlgebra.single e (1 : R)} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hsum : ∑ e ∈ f.coeff.support, AddMonoidAlgebra.single e (f.coeff e) = f := by
      apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_sum]; exact Finsupp.sum_single f.coeff
    rw [← hsum]
    refine Submodule.sum_mem _ fun e he ↦ ?_
    have hex := hf e (Finsupp.mem_support_iff.mp he)
    have hsmul : (C (f.coeff e) : MvPolynomial σ R) • AddMonoidAlgebra.single e (1 : R) =
        AddMonoidAlgebra.single e (f.coeff e) := by
      rw [smul_laurent_eq, toLaurentAlgHom_C, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    rw [← hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, hex, rfl⟩)
  · rw [Submodule.span_le]
    rintro x ⟨e, hex, rfl⟩ e' he'
    classical
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at he'
    have heq : e = e' := by by_contra hne; simp [hne] at he'
    exact heq ▸ hex

end NonNegExp

section CechIso

/-- The shifted negative exponent vector `α ↦ (-1 - α_i)_{i ∈ σ}` in `σ →₀ ℤ`. -/
def negShiftExp {σ : Type u} [Fintype σ] (α : σ →₀ ℕ) : σ →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ -(α i : ℤ) - 1

@[simp]
theorem negShiftExp_apply {σ : Type u} [Fintype σ] (α : σ →₀ ℕ) (i : σ) :
    negShiftExp α i = -(α i : ℤ) - 1 := rfl

theorem negShiftExp_injective {σ : Type u} [Fintype σ] :
    Function.Injective (negShiftExp (σ := σ)) := by
  intro α β h; ext i
  have hi : negShiftExp α i = negShiftExp β i := congrArg (fun f : σ →₀ ℤ ↦ f i) h
  simp only [negShiftExp_apply] at hi; omega

/-- Embedding of `σ →₀ ℕ` into `σ →₀ ℤ` sending `α` to `negShiftExp α`. -/
def negShiftEmb (σ : Type u) [Fintype σ] : (σ →₀ ℕ) ↪ (σ →₀ ℤ) :=
  ⟨negShiftExp, negShiftExp_injective⟩

theorem negShiftExp_add_mapRange {σ : Type u} [Fintype σ] (α β : σ →₀ ℕ) :
    negShiftExp (α + β) + β.mapRange Int.ofNat rfl = negShiftExp α := by
  ext i
  simp only [Finsupp.add_apply, negShiftExp_apply, Finsupp.mapRange_apply, Int.ofNat_eq_natCast]
  push_cast; ring

theorem exists_negShiftExp_of_forall_neg {σ : Type u} [Fintype σ] {e : σ →₀ ℤ}
    (he : ∀ i : σ, e i < 0) : ∃ α : σ →₀ ℕ, negShiftExp α = e := by
  refine ⟨Finsupp.equivFunOnFinite.symm fun i ↦ (-1 - e i).toNat, ?_⟩
  ext i; have hi := he i; change -((-1 - e i).toNat : ℤ) - 1 = e i; omega

section CechSemiring

variable (σ : Type u) (R : Type v) [Fintype σ] [CommSemiring R]

/-- Canonical `MvPolynomial σ R`-linear projection from Laurent polynomials to `InversePoly σ R`,
reading off the coefficients at shifted negative exponents `negShiftExp α`. -/
def cechToInversePoly : AddMonoidAlgebra R (σ →₀ ℤ) →ₗ[MvPolynomial σ R] InversePoly σ R where
  toFun f :=
    (Finsupp.ofSupportFinite (fun α ↦ f.coeff (negShiftExp α)) <|
      (f.coeff.support.finite_toSet.preimage negShiftExp_injective.injOn).subset fun _ hα ↦
        Finsupp.mem_support_iff.mpr hα : InversePoly σ R)
  map_add' _ _ := by ext; rfl
  map_smul' p f := by
    let toInv : AddMonoidAlgebra R (σ →₀ ℤ) → InversePoly σ R := fun g ↦
      Finsupp.ofSupportFinite (fun α ↦ g.coeff (negShiftExp α)) <|
        (g.coeff.support.finite_toSet.preimage negShiftExp_injective.injOn).subset fun _ hα ↦
          Finsupp.mem_support_iff.mpr hα
    change toInv (p • f) = p • toInv f
    induction p using MvPolynomial.induction_on' with
    | monomial β c =>
      ext α
      change (toLaurentAlgHom σ R (monomial β c) * f).coeff (negShiftExp α) =
        (monomial β c • toInv f) α
      rw [toLaurentAlgHom_monomial, monomial_smul_inversePoly_apply,
        AddMonoidAlgebra.coeff_single_mul_apply]
      change c * f.coeff (-(β.mapRange Int.ofNat rfl) + negShiftExp α) =
        c * f.coeff (negShiftExp (α + β))
      congr 2
      rw [← negShiftExp_add_mapRange α β, add_comm (negShiftExp (α + β)), neg_add_cancel_left]
    | add p₁ p₂ ih₁ ih₂ =>
      ext α
      have h2 := congrArg (fun z : InversePoly σ R ↦ z α) ih₁
      have h3 := congrArg (fun z : InversePoly σ R ↦ z α) ih₂
      change ((p₁ + p₂) • f).coeff (negShiftExp α) = ((p₁ + p₂) • toInv f) α
      rw [add_smul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, InversePoly.add_apply]
      exact congrArg₂ (· + ·) h2 h3

/-- The `R`-linear section embedding `InversePoly σ R` into `AddMonoidAlgebra R (σ →₀ ℤ)` via
`invMonomial α r ↦ single (negShiftExp α) r`. -/
def inversePolyToLaurent : InversePoly σ R →ₗ[R] AddMonoidAlgebra R (σ →₀ ℤ) where
  toFun x :=
    AddMonoidAlgebra.ofCoeff <| Finsupp.embDomain (negShiftEmb σ) (InversePoly.toFinsupp σ R x)
  map_add' x y := AddMonoidAlgebra.coeff_injective (Finsupp.embDomain_add _ _ _)
  map_smul' r x := by
    apply AddMonoidAlgebra.coeff_injective; ext e
    change Finsupp.embDomain (negShiftEmb σ) (r • InversePoly.toFinsupp σ R x) e =
      r * Finsupp.embDomain (negShiftEmb σ) (InversePoly.toFinsupp σ R x) e
    by_cases he : e ∈ Set.range (negShiftEmb σ)
    · obtain ⟨α, rfl⟩ := he; simp [Finsupp.embDomain_apply_self]
    · simp [Finsupp.embDomain_of_notMem_range _ _ _ he]

section
variable {σ R}

@[simp]
theorem cechToInversePoly_apply (f : AddMonoidAlgebra R (σ →₀ ℤ)) (α : σ →₀ ℕ) :
    cechToInversePoly σ R f α = f.coeff (negShiftExp α) := rfl

@[simp]
theorem cechToInversePoly_single_negShift (α : σ →₀ ℕ) (r : R) :
    cechToInversePoly σ R (AddMonoidAlgebra.single (negShiftExp α) r) = invMonomial α r := by
  classical
  ext β
  rw [cechToInversePoly_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    invMonomial_apply]
  exact if_congr negShiftExp_injective.eq_iff rfl rfl

@[simp]
theorem inversePolyToLaurent_invMonomial (α : σ →₀ ℕ) (r : R) :
    inversePolyToLaurent σ R (invMonomial α r) =
      AddMonoidAlgebra.single (negShiftExp α) r :=
  AddMonoidAlgebra.coeff_injective (Finsupp.embDomain_single (negShiftEmb σ) α r)

@[simp]
theorem cechToInversePoly_inversePolyToLaurent (x : InversePoly σ R) :
    cechToInversePoly σ R (inversePolyToLaurent σ R x) = x := by
  ext α
  exact Finsupp.embDomain_apply_self (negShiftEmb σ) (InversePoly.toFinsupp σ R x) α

end

/-- The kernel of `cechToInversePoly` is precisely `nonNegExpSubmodule σ R`. -/
theorem ker_cechToInversePoly :
    LinearMap.ker (cechToInversePoly σ R) = nonNegExpSubmodule σ R := by
  ext f; rw [LinearMap.mem_ker, mem_nonNegExpSubmodule_iff]
  constructor
  · intro hf e he; by_contra hall; push Not at hall
    obtain ⟨α, rfl⟩ := exists_negShiftExp_of_forall_neg hall
    exact he (congrArg (fun z : InversePoly σ R ↦ z α) hf)
  · intro hf; ext α; rw [cechToInversePoly_apply, InversePoly.zero_apply]
    by_contra hne; obtain ⟨i, hi⟩ := hf (negShiftExp α) hne
    rw [negShiftExp_apply] at hi; omega

/-- `cechToInversePoly` is surjective. -/
theorem cechToInversePoly_surjective : Function.Surjective (cechToInversePoly σ R) := fun x ↦
  ⟨inversePolyToLaurent σ R x, cechToInversePoly_inversePolyToLaurent x⟩

end CechSemiring

/-- Canonical `MvPolynomial σ R`-linear isomorphism between the Čech quotient
`AddMonoidAlgebra R (σ →₀ ℤ) ⧸ nonNegExpSubmodule σ R` and `InversePoly σ R`, sending the class
of `x_1^{-1-α_1} ⋯ x_r^{-1-α_r}` to `invMonomial α 1`. -/
def cechQuotientLinearEquiv (σ : Type u) (R : Type v) [Fintype σ] [CommRing R] :
    (AddMonoidAlgebra R (σ →₀ ℤ) ⧸ nonNegExpSubmodule σ R) ≃ₗ[MvPolynomial σ R]
      InversePoly σ R :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ (nonNegExpSubmodule σ R) (cechToInversePoly σ R)
      (by rw [← ker_cechToInversePoly]))
    { toFun := fun x ↦ Submodule.Quotient.mk (inversePolyToLaurent σ R x)
      map_add' := fun x y ↦ by rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun p x ↦ by
        simp only [RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← ker_cechToInversePoly,
          LinearMap.mem_ker, map_sub, LinearMap.map_smul,
          cechToInversePoly_inversePolyToLaurent, cechToInversePoly_inversePolyToLaurent,
          sub_self] }
    (LinearMap.ext fun x ↦ cechToInversePoly_inversePolyToLaurent x)
    (Submodule.linearMap_qext _ <| LinearMap.ext fun f ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply]
      rw [Submodule.Quotient.eq, ← ker_cechToInversePoly, LinearMap.mem_ker, map_sub,
        cechToInversePoly_inversePolyToLaurent, sub_self])

section CechEquivAPI

variable {σ : Type u} {R : Type v} [Fintype σ] [CommRing R]

@[simp]
theorem cechQuotientLinearEquiv_mk (f : AddMonoidAlgebra R (σ →₀ ℤ)) :
    cechQuotientLinearEquiv σ R (Submodule.Quotient.mk f) = cechToInversePoly σ R f := rfl

theorem cechQuotientLinearEquiv_mk_single_negShift (α : σ →₀ ℕ) (r : R) :
    cechQuotientLinearEquiv σ R
        (Submodule.Quotient.mk (AddMonoidAlgebra.single (negShiftExp α) r)) =
      invMonomial α r :=
  cechToInversePoly_single_negShift α r

@[simp]
theorem cechQuotientLinearEquiv_symm_apply (x : InversePoly σ R) :
    (cechQuotientLinearEquiv σ R).symm x =
      Submodule.Quotient.mk (inversePolyToLaurent σ R x) := rfl

theorem cechQuotientLinearEquiv_symm_invMonomial (α : σ →₀ ℕ) (r : R) :
    (cechQuotientLinearEquiv σ R).symm (invMonomial α r) =
      Submodule.Quotient.mk (AddMonoidAlgebra.single (negShiftExp α) r) := by
  rw [cechQuotientLinearEquiv_symm_apply, inversePolyToLaurent_invMonomial]

end CechEquivAPI

end CechIso

end CechQuotient

/-! ### Part 3.4: Graded endomorphism ring theorem -/

noncomputable section EndomorphismRing

/-- The canonical `R`-algebra homomorphism sending `p : MvPolynomial σ R` to the contraction
endomorphism `x ↦ p • x` of `InversePoly σ R`. -/
def mulToEnd (σ : Type u) (R : Type v) [CommSemiring R] :
    MvPolynomial σ R →ₐ[R] Module.End (MvPolynomial σ R) (InversePoly σ R) where
  toFun p :=
    { toFun := fun x ↦ p • x
      map_add' := smul_add p
      map_smul' := fun q x ↦ by
        simp only [RingHom.id_apply]; rw [← mul_smul, mul_comm p q, mul_smul] }
  map_one' := LinearMap.ext fun x ↦ one_smul (MvPolynomial σ R) x
  map_mul' p q := LinearMap.ext fun x ↦ mul_smul p q x
  map_zero' := LinearMap.ext fun x ↦ zero_smul (MvPolynomial σ R) x
  map_add' p q := LinearMap.ext fun x ↦ add_smul p q x
  commutes' r := LinearMap.ext fun x ↦ C_smul_inversePoly r x

/-- `mulToEnd σ R` is injective: `MvPolynomial σ R` embeds faithfully into
`Module.End (MvPolynomial σ R) (InversePoly σ R)`. -/
theorem mulToEnd_injective (σ : Type u) (R : Type v) [CommSemiring R] :
    Function.Injective (mulToEnd σ R) := fun _ _ h ↦
  eq_of_smul_eq_smul fun x ↦ congrArg (fun f : Module.End _ _ ↦ f x) h

section EndTheorems

variable {σ : Type u} {R : Type v} [CommSemiring R]

@[simp]
theorem mulToEnd_apply (p : MvPolynomial σ R) (x : InversePoly σ R) :
    mulToEnd σ R p x = p • x := rfl

/-- Every `MvPolynomial σ R`-linear endomorphism `f` of `InversePoly σ R` is completely
determined by its degree-`0` coefficients `(f (invMonomial α 1)) 0`:
`(f (invMonomial α 1)) β = if β ≤ α then (f (invMonomial (α - β) 1)) 0 else 0`. -/
theorem end_apply_eq_coeff_zero
    (f : InversePoly σ R →ₗ[MvPolynomial σ R] InversePoly σ R) (α β : σ →₀ ℕ) :
    (f (invMonomial α 1)) β =
      if β ≤ α then (f (invMonomial (α - β) 1)) 0 else 0 := by
  have h1 : (monomial β (1 : R) • f (invMonomial α 1)) 0 = (f (invMonomial α 1)) β := by
    rw [monomial_smul_inversePoly_apply, zero_add, one_mul]
  rw [← h1, ← f.map_smul, monomial_smul_invMonomial, one_mul]
  split_ifs <;> simp

/-- If an `MvPolynomial σ R`-linear endomorphism `f` of `InversePoly σ R` has finitely supported
degree-`0` evaluation `α ↦ (f (invMonomial α 1)) 0`, then `f` is multiplication by a unique
polynomial `p : MvPolynomial σ R`. -/
theorem existsUnique_poly_of_finite_support_coeff_zero
    (f : InversePoly σ R →ₗ[MvPolynomial σ R] InversePoly σ R)
    (hfin : (Function.support fun α : σ →₀ ℕ ↦ (f (invMonomial α 1)) 0).Finite) :
    ∃! p : MvPolynomial σ R, mulToEnd σ R p = f := by
  classical
  have hp_ex : ∃ p : MvPolynomial σ R, ∀ α : σ →₀ ℕ, p.coeff α = (f (invMonomial α 1)) 0 := by
    refine ⟨∑ α ∈ hfin.toFinset, monomial α ((f (invMonomial α 1)) 0), fun α ↦ ?_⟩
    rw [AddMonoidAlgebra.coeff_sum, ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · by_contra hne; exact hmem (hfin.mem_toFinset.mpr (Ne.symm hne))
  obtain ⟨p, hp_coeff⟩ := hp_ex
  have hpf : mulToEnd σ R p = f := by
    refine LinearMap.ext fun x ↦ ?_
    rw [← x.sum_invMonomial, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_one (x α), ← invMonomial_smul, ← C_smul_inversePoly, map_smul, map_smul]
    congr 1; ext β
    rw [mulToEnd_apply, end_apply_eq_coeff_zero, smul_inversePoly_apply, Finsupp.sum]
    simp only [invMonomial_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hle
    · have hite : ∀ δ : σ →₀ ℕ,
          (if α = β + δ then p.coeff δ else 0) = if δ = α - β then p.coeff δ else 0 := fun δ ↦
        if_congr ⟨fun h ↦ by rw [h, add_tsub_cancel_left],
          fun h ↦ by rw [h, add_tsub_cancel_of_le hle]⟩ rfl rfl
      simp_rw [hite]; rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · exact hp_coeff (α - β)
      · rw [← hp_coeff (α - β), Finsupp.notMem_support_iff.mp hmem]
    · exact Finset.sum_eq_zero fun δ _ ↦ by
        have hne : α ≠ β + δ := fun h ↦ hle (h ▸ le_self_add)
        simp [hne]
  exact ⟨p, hpf, fun q hq ↦ mulToEnd_injective σ R (hq.trans hpf.symm)⟩

/-- A homogeneous polynomial `p` of degree `d` acts on `InversePoly σ R` by lowering even
homological degree by `2d`. -/
theorem mulToEnd_mem_inversePolyHomog {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) {n : ℤ} {x : InversePoly σ R}
    (hx : x ∈ inversePolyHomog σ R n) :
    mulToEnd σ R p x ∈ inversePolyHomog σ R (n - 2 * (d : ℤ)) := by
  intro γ hγ
  rw [mulToEnd_apply, smul_inversePoly_apply, Finsupp.sum] at hγ
  have hex : ∃ β ∈ p.coeff.support, p.coeff β * x (γ + β) ≠ 0 := by
    by_contra hall; push Not at hall; exact hγ (Finset.sum_eq_zero hall)
  obtain ⟨β, hβ, hne⟩ := hex
  have hβd : β.degree = d := by
    by_contra hne_d; exact Finsupp.mem_support_iff.mp hβ (hp.coeff_eq_zero hne_d)
  have hdeg := hx (γ + β) (right_ne_zero_of_mul hne)
  rw [map_add, hβd] at hdeg; omega

/-- Graded Endomorphism Ring Theorem: for `[Finite σ]`, every `MvPolynomial σ R`-linear
endomorphism `f` of `InversePoly σ R` that lowers even homological degree by `2d` is
multiplication by a unique homogeneous polynomial `p` of degree `d`. -/
theorem existsUnique_homogeneous_poly_of_graded_end [Finite σ]
    (f : InversePoly σ R →ₗ[MvPolynomial σ R] InversePoly σ R) (d : ℕ)
    (hf : ∀ n : ℤ, ∀ x ∈ inversePolyHomog σ R n,
      f x ∈ inversePolyHomog σ R (n - 2 * (d : ℤ))) :
    ∃! p : MvPolynomial σ R, p.IsHomogeneous d ∧ mulToEnd σ R p = f := by
  have hdeg_of_ne : ∀ α : σ →₀ ℕ, (f (invMonomial α 1)) 0 ≠ 0 → α.degree = d := by
    intro α hne
    have hmem : f (invMonomial α 1) ∈
        inversePolyHomog σ R (2 * (α.degree : ℤ) - 2 * (d : ℤ)) :=
      hf (2 * (α.degree : ℤ)) (invMonomial α 1) (invMonomial_mem_inversePolyHomog rfl 1)
    have h0 := hmem 0 hne
    simp only [map_zero, Nat.cast_zero, mul_zero] at h0; omega
  have hfin : (Function.support fun α : σ →₀ ℕ ↦ (f (invMonomial α 1)) 0).Finite := by
    have := finite_finsupp_degree_eq σ d
    refine (Set.finite_range (Subtype.val : {α : σ →₀ ℕ // α.degree = d} → (σ →₀ ℕ))).subset
      fun α hα ↦ ⟨⟨α, hdeg_of_ne α hα⟩, rfl⟩
  obtain ⟨p, hp, huniq⟩ := existsUnique_poly_of_finite_support_coeff_zero f hfin
  have hhom : p.IsHomogeneous d := by
    rw [p.as_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ MvPolynomial.isHomogeneous_monomial _ ?_
    apply hdeg_of_ne
    have hcoeff : p.coeff α = (f (invMonomial α 1)) 0 := by
      rw [← smul_invMonomial_one_apply_zero, ← mulToEnd_apply, hp]
    rw [← hcoeff]; exact MvPolynomial.mem_support_iff.mp hα
  exact ⟨p, ⟨hhom, hp⟩, fun q ⟨_, hq⟩ ↦ huniq q hq⟩

end EndTheorems

end EndomorphismRing

end MvPolynomial
