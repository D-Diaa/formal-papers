module

public import PaperLib.RingTheory.Jacobson.FiltrationQuotient
public import PaperLib.RingTheory.WordSeries.ChainRule
public import PaperLib.RingTheory.WordSeries.CyclicSymm
public import PaperLib.RingTheory.WordSeries.Unitriangular

/-!
# Potential Equivalences, Tail Truncation, and Filtration Agreement for Word Series

This module develops high-degree tail truncation, filtration agreement, unitriangular equivalence,
and the hierarchy of equivalence relations on formal potentials in `TauCeti.WordSeries ι R`:

1. High-degree tail truncation `truncGeSeries R ι n` (`f - truncSeries R ι n f`), its coefficient
   and filtration API, and the big-O filtration agreement relation `AgreeBelow n f g`
   (`f - g ∈ filtration n`).
2. Unitriangular algebra equivalences `IsUnitriangularEquiv e` (`∀ i, e (X i) - X i ∈ filtration 2`)
   and their characterization via `HasUnitriangularDepth e.toAlgHom 1`.
3. Cyclic equivalence `CyclicEquiv f g` (`f - g ∈ closedCommutatorSubmodule`), its linearity and
   algebra-homomorphism invariance, degree-by-degree homogeneous characterization
   `cyclicEquiv_iff_forall_homogeneousPart`, vanishing of `cyclicSymm` and `cyclicDeriv` on
   `closedCommutatorSubmodule`, and characteristic-zero characterization via `constantCoeff` and
   `cyclicSymm`.
4. Jacobi-ideal equality `JacobiIdealEq f g` (`jacobiIdeal f = jacobiIdeal g`) and potential
   equivalence `PotentialEquiv R f g` (`Nonempty (JacobiAlgebra f ≃ₐ[R] JacobiAlgebra g)`), the
   implication chain `CyclicEquiv → JacobiIdealEq → PotentialEquiv`, invariance under formal
   substitution equivalences, and invariance of Jacobson dimension `Algebra.jdim` and
   `Algebra.Group.Abelianization`.
5. Explicit `Fin 2` witnesses over `ℚ` proving that all inclusions in the hierarchy
   `Eq ⊂ CyclicEquiv ⊂ JacobiIdealEq ⊂ PotentialEquiv` are strict.

All results are proved under standard Lean axioms.

## Main declarations

- `WordSeries.truncGeSeries`, `truncGeSeries_def`, `truncGeSeries_apply`,
  `coeff_truncGeSeries`, `truncSeries_add_truncGeSeries`, `truncGeSeries_mem_filtration`,
  `truncGeSeries_eq_self_iff`, `truncSeries_eq_sum_homogeneousPart`.
- `WordSeries.AgreeBelow`, `agreeBelow_def`, `agreeBelow_iff`, `agreeBelow_iff_coeff`,
  `agreeBelow_iff_truncSeries_eq`, `AgreeBelow.refl`, `AgreeBelow.symm`, `AgreeBelow.trans`,
  `agreeBelow_equivalence`, `AgreeBelow.antitone`, `AgreeBelow.add`, `AgreeBelow.sub`,
  `AgreeBelow.mul`, `eq_of_forall_agreeBelow`.
- `WordSeries.IsUnitriangularEquiv`, `isUnitriangularEquiv_def`,
  `isUnitriangularEquiv_iff`, `isUnitriangularEquiv_iff_hasUnitriangularDepth_one`,
  `isUnitriangularEquiv_refl`, `IsUnitriangularEquiv.symm`, `IsUnitriangularEquiv.trans`,
  `IsUnitriangularEquiv.agreeBelow_two`.
- `WordSeries.CyclicEquiv`, `cyclicEquiv_def`, `cyclicEquiv_iff`, `CyclicEquiv.refl`,
  `CyclicEquiv.symm`, `CyclicEquiv.trans`, `cyclicEquiv_equivalence`, `cyclicEquiv_mul_comm`,
  `cyclicEquiv_add`, `cyclicEquiv_smul`, `cyclicEquiv_map_of_filtration_preserving`,
  `cyclicEquiv_map`, `homogeneousPart_mul`, `cyclicEquiv_iff_forall_homogeneousPart`,
  `cyclicSymm_eq_zero_of_mem_closedCommutatorSubmodule`,
  `cyclicEquiv_iff_constantCoeff_and_cyclicSymm`,
  `cyclicDeriv_eq_zero_of_mem_closedCommutatorSubmodule`, `CyclicEquiv.cyclicDeriv_eq`.
- `WordSeries.JacobiIdealEq`, `jacobiIdealEq_def`, `jacobiIdealEq_iff`,
  `JacobiIdealEq.refl`, `JacobiIdealEq.symm`, `JacobiIdealEq.trans`,
  `jacobiIdealEq_equivalence`, `JacobiIdealEq.smul_isUnit`.
- `WordSeries.PotentialEquiv`, `potentialEquiv_def`, `potentialEquiv_iff`,
  `PotentialEquiv.refl`, `PotentialEquiv.symm`, `PotentialEquiv.trans`,
  `potentialEquiv_equivalence`, `CyclicEquiv.jacobiIdealEq`, `CyclicEquiv.jacobiAlgebraEquiv`,
  `CyclicEquiv.potentialEquiv`, `JacobiIdealEq.jacobiAlgebraEquiv`,
  `JacobiIdealEq.potentialEquiv`, `PotentialEquiv.of_formalSubstAlgEquiv`,
  `PotentialEquiv.jdim_eq`, `PotentialEquiv.abelianizationEquiv`.
- `WordSeries.exists_cyclicEquiv_noncomm_witness`,
  `WordSeries.exists_potentialEquiv_not_cyclicEquiv_witness`,
  `WordSeries.exists_potentialEquiv_not_jacobiIdealEq_witness`.
-/

public section

noncomputable section

namespace WordSeries

open TauCeti
open TauCeti.WordSeries

private theorem coeff_sub_eq {ι R : Type*} [AddCommGroup R] (w : FreeMonoid ι)
    (f g : WordSeries ι R) : coeff w (f - g) = coeff w f - coeff w g := by
  rw [sub_eq_add_neg, coeff_add, coeff_neg, sub_eq_add_neg]

private theorem coeff_finset_sum {ι α R : Type*} [AddCommMonoid R] (w : FreeMonoid ι)
    (s : Finset α) (f : α → WordSeries ι R) :
    coeff w (∑ a ∈ s, f a) = ∑ a ∈ s, coeff w (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, coeff_add, ih]

/-! ### 1. Tail truncation and filtration agreement -/

section TruncationAndAgreement

/-- High-degree tail truncation linear map `f ↦ f - truncSeries R ι n f` retaining words of
length at least `n`. -/
def truncGeSeries (R ι : Type*) [CommRing R] (n : ℕ) :
    WordSeries ι R →ₗ[R] WordSeries ι R :=
  LinearMap.id - truncSeries R ι n

/-- Definitional unfolding of `truncGeSeries`. -/
theorem truncGeSeries_def (R ι : Type*) [CommRing R] (n : ℕ) :
    truncGeSeries R ι n = LinearMap.id - truncSeries R ι n := by
  rfl

/-- Evaluation formula for `truncGeSeries`. -/
theorem truncGeSeries_apply (R ι : Type*) [CommRing R] (n : ℕ) (f : WordSeries ι R) :
    truncGeSeries R ι n f = f - truncSeries R ι n f := by
  rfl

/-- Coefficient formula for `truncGeSeries`. -/
@[simp] theorem coeff_truncGeSeries {R ι : Type*} [CommRing R] (n : ℕ) (w : FreeMonoid ι)
    (f : WordSeries ι R) :
    coeff w (truncGeSeries R ι n f) = if n ≤ w.toList.length then coeff w f else 0 := by
  rw [truncGeSeries_apply, coeff_sub_eq, coeff_truncSeries]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · omega

/-- Every series splits into its degree-`< n` truncation and degree-`≥ n` tail. -/
theorem truncSeries_add_truncGeSeries (R ι : Type*) [CommRing R] (n : ℕ) (f : WordSeries ι R) :
    truncSeries R ι n f + truncGeSeries R ι n f = f := by
  rw [truncGeSeries_apply, add_sub_cancel]

/-- The degree-`≥ n` tail `truncGeSeries R ι n f` lies in `filtration n`. -/
theorem truncGeSeries_mem_filtration {R ι : Type*} [CommRing R] (n : ℕ) (f : WordSeries ι R) :
    truncGeSeries R ι n f ∈ filtration n := by
  rw [mem_filtration]
  intro w hw
  rw [coeff_truncGeSeries, ite_eq_right (fun hle ↦ (not_le.mpr hw) hle)]

/-- A series equals its degree-`≥ n` tail iff it lies in `filtration n`. -/
theorem truncGeSeries_eq_self_iff {R ι : Type*} [CommRing R] (n : ℕ) (f : WordSeries ι R) :
    truncGeSeries R ι n f = f ↔ f ∈ filtration n := by
  rw [truncGeSeries_apply, sub_eq_self, ← LinearMap.mem_ker, ker_truncSeries,
    Submodule.restrictScalars_mem]

/-- Degree-`< n` truncation is the sum of homogeneous parts of degrees `0, ..., n - 1`. -/
theorem truncSeries_eq_sum_homogeneousPart (R ι : Type*) [CommSemiring R] (n : ℕ)
    (f : WordSeries ι R) :
    truncSeries R ι n f = ∑ d ∈ Finset.range n, homogeneousPart d f := by
  ext w
  rw [coeff_truncSeries, coeff_finset_sum]
  simp only [coeff_homogeneousPart]
  split_ifs with hw
  · rw [Finset.sum_eq_single w.toList.length]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hw) hnot
  · refine (Finset.sum_eq_zero fun d hd ↦ ?_).symm
    have hlt : d < n := Finset.mem_range.mp hd
    have hne : w.toList.length ≠ d := by omega
    simp [hne]

/-- Two formal word series agree below degree `n` when their difference lies in `filtration n`. -/
def AgreeBelow {ι R : Type*} [Ring R] (n : ℕ) (f g : WordSeries ι R) : Prop :=
  f - g ∈ filtration n

/-- Definitional unfolding of `AgreeBelow`. -/
theorem agreeBelow_def {ι R : Type*} [Ring R] (n : ℕ) (f g : WordSeries ι R) :
    AgreeBelow n f g = (f - g ∈ filtration n) := by
  rfl

/-- Membership characterization of `AgreeBelow`. -/
@[simp] theorem agreeBelow_iff {ι R : Type*} [Ring R] (n : ℕ) (f g : WordSeries ι R) :
    AgreeBelow n f g ↔ f - g ∈ filtration n := by
  rfl

/-- Coefficientwise characterization of `AgreeBelow`. -/
theorem agreeBelow_iff_coeff {ι R : Type*} [Ring R] (n : ℕ) (f g : WordSeries ι R) :
    AgreeBelow n f g ↔ ∀ w : FreeMonoid ι, w.toList.length < n → coeff w f = coeff w g := by
  rw [agreeBelow_iff, mem_filtration]
  refine forall₂_congr fun w _ ↦ ?_
  rw [coeff_sub_eq, sub_eq_zero]

/-- Two series agree below degree `n` iff their degree-`< n` truncations coincide. -/
theorem agreeBelow_iff_truncSeries_eq {ι R : Type*} [CommRing R] (n : ℕ)
    (f g : WordSeries ι R) :
    AgreeBelow n f g ↔ truncSeries R ι n f = truncSeries R ι n g := by
  rw [agreeBelow_iff, ← Submodule.restrictScalars_mem R, ← ker_truncSeries, LinearMap.mem_ker,
    map_sub, sub_eq_zero]

/-- Reflexivity of `AgreeBelow n`. -/
theorem AgreeBelow.refl {ι R : Type*} [Ring R] (n : ℕ) (f : WordSeries ι R) :
    AgreeBelow n f f := by
  rw [agreeBelow_iff, sub_self]
  exact (filtration n).zero_mem

/-- Symmetry of `AgreeBelow n`. -/
theorem AgreeBelow.symm {ι R : Type*} [Ring R] {n : ℕ} {f g : WordSeries ι R}
    (h : AgreeBelow n f g) : AgreeBelow n g f := by
  rw [agreeBelow_iff] at h ⊢
  rw [show g - f = -(f - g) by abel]
  exact neg_mem h

/-- Transitivity of `AgreeBelow n`. -/
theorem AgreeBelow.trans {ι R : Type*} [Ring R] {n : ℕ} {f g h : WordSeries ι R}
    (h1 : AgreeBelow n f g) (h2 : AgreeBelow n g h) : AgreeBelow n f h := by
  rw [agreeBelow_iff] at h1 h2 ⊢
  rw [show f - h = (f - g) + (g - h) by abel]
  exact Ideal.add_mem _ h1 h2

/-- `AgreeBelow n` is an equivalence relation on `WordSeries ι R`. -/
theorem agreeBelow_equivalence {ι R : Type*} [Ring R] (n : ℕ) :
    Equivalence (AgreeBelow (ι := ι) (R := R) n) :=
  ⟨AgreeBelow.refl n, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Agreement below a larger degree implies agreement below any smaller degree. -/
theorem AgreeBelow.antitone {ι R : Type*} [Ring R] {m n : ℕ} (hmn : m ≤ n)
    {f g : WordSeries ι R} (h : AgreeBelow n f g) : AgreeBelow m f g :=
  filtration_antitone hmn h

/-- `AgreeBelow n` is compatible with addition. -/
theorem AgreeBelow.add {ι R : Type*} [Ring R] {n : ℕ} {f₁ f₂ g₁ g₂ : WordSeries ι R}
    (h1 : AgreeBelow n f₁ g₁) (h2 : AgreeBelow n f₂ g₂) :
    AgreeBelow n (f₁ + f₂) (g₁ + g₂) := by
  rw [agreeBelow_iff] at h1 h2 ⊢
  rw [show f₁ + f₂ - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) by abel]
  exact Ideal.add_mem _ h1 h2

/-- `AgreeBelow n` is compatible with subtraction. -/
theorem AgreeBelow.sub {ι R : Type*} [Ring R] {n : ℕ} {f₁ f₂ g₁ g₂ : WordSeries ι R}
    (h1 : AgreeBelow n f₁ g₁) (h2 : AgreeBelow n f₂ g₂) :
    AgreeBelow n (f₁ - f₂) (g₁ - g₂) := by
  rw [agreeBelow_iff] at h1 h2 ⊢
  rw [show f₁ - f₂ - (g₁ - g₂) = (f₁ - g₁) - (f₂ - g₂) by abel]
  exact Ideal.sub_mem _ h1 h2

/-- `AgreeBelow n` is compatible with multiplication. -/
theorem AgreeBelow.mul {ι R : Type*} [Ring R] {n : ℕ} {f₁ f₂ g₁ g₂ : WordSeries ι R}
    (h1 : AgreeBelow n f₁ g₁) (h2 : AgreeBelow n f₂ g₂) :
    AgreeBelow n (f₁ * f₂) (g₁ * g₂) := by
  rw [agreeBelow_iff] at h1 h2 ⊢
  rw [show f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) by noncomm_ring]
  have hL : (f₁ - g₁) * f₂ ∈ filtration n := by
    simpa only [add_zero] using mul_mem_filtration h1 (show f₂ ∈ filtration 0 by simp)
  have hR : g₁ * (f₂ - g₂) ∈ filtration n := by
    simpa only [zero_add] using mul_mem_filtration (show g₁ ∈ filtration 0 by simp) h2
  exact Ideal.add_mem _ hL hR

/-- Two word series agreeing below every degree `n` are equal. -/
theorem eq_of_forall_agreeBelow {ι R : Type*} [Ring R] {f g : WordSeries ι R}
    (h : ∀ n : ℕ, AgreeBelow n f g) : f = g :=
  sub_eq_zero.mp (eq_zero_of_mem_filtration h)

end TruncationAndAgreement

/-! ### 2. Unitriangular algebra equivalences -/

section UnitriangularEquiv

variable {ι R : Type*} [CommRing R]

/-- An `R`-algebra automorphism of `WordSeries ι R` is unitriangular if it moves every generator
`X i` by an element of `filtration 2`. -/
def IsUnitriangularEquiv (e : WordSeries ι R ≃ₐ[R] WordSeries ι R) : Prop :=
  ∀ i : ι, e (X i) - X i ∈ filtration 2

/-- Definitional unfolding of `IsUnitriangularEquiv`. -/
theorem isUnitriangularEquiv_def (e : WordSeries ι R ≃ₐ[R] WordSeries ι R) :
    IsUnitriangularEquiv e = (∀ i : ι, e (X i) - X i ∈ filtration 2) := by
  rfl

/-- Characterization of `IsUnitriangularEquiv`. -/
@[simp] theorem isUnitriangularEquiv_iff (e : WordSeries ι R ≃ₐ[R] WordSeries ι R) :
    IsUnitriangularEquiv e ↔ ∀ i : ι, e (X i) - X i ∈ filtration 2 := by
  rfl

/-- An automorphism is unitriangular iff its underlying endomorphism has unitriangular depth `1`. -/
theorem isUnitriangularEquiv_iff_hasUnitriangularDepth_one
    (e : WordSeries ι R ≃ₐ[R] WordSeries ι R) :
    IsUnitriangularEquiv e ↔ HasUnitriangularDepth e.toAlgHom 1 := by
  rw [isUnitriangularEquiv_iff, hasUnitriangularDepth_iff]
  simp

/-- The identity automorphism of `WordSeries ι R` is unitriangular. -/
theorem isUnitriangularEquiv_refl :
    IsUnitriangularEquiv (AlgEquiv.refl : WordSeries ι R ≃ₐ[R] WordSeries ι R) := by
  intro i
  simp

/-- Over a finite alphabet, the inverse of a unitriangular automorphism is unitriangular. -/
theorem IsUnitriangularEquiv.symm [Finite ι] {e : WordSeries ι R ≃ₐ[R] WordSeries ι R}
    (he : IsUnitriangularEquiv e) : IsUnitriangularEquiv e.symm := by
  rw [isUnitriangularEquiv_iff_hasUnitriangularDepth_one] at he ⊢
  exact hasUnitriangularDepth_symm he

/-- Over a finite alphabet, the composition of two unitriangular automorphisms is unitriangular. -/
theorem IsUnitriangularEquiv.trans [Finite ι] {e₁ e₂ : WordSeries ι R ≃ₐ[R] WordSeries ι R}
    (h₁ : IsUnitriangularEquiv e₁) (h₂ : IsUnitriangularEquiv e₂) :
    IsUnitriangularEquiv (e₁.trans e₂) := by
  rw [isUnitriangularEquiv_iff_hasUnitriangularDepth_one] at h₁ h₂ ⊢
  have hcomp := hasUnitriangularDepth_comp h₁ h₂
  rw [hasUnitriangularDepth_iff] at hcomp ⊢
  exact ⟨hcomp.1, fun i ↦ hcomp.2 i⟩

/-- Over a finite alphabet, a unitriangular automorphism moves every series by an element of
`filtration 2`. -/
theorem IsUnitriangularEquiv.agreeBelow_two [Finite ι] {e : WordSeries ι R ≃ₐ[R] WordSeries ι R}
    (he : IsUnitriangularEquiv e) (f : WordSeries ι R) : AgreeBelow 2 (e f) f :=
  hasUnitriangularDepth_sub_mem_filtration_of_finite
    ((isUnitriangularEquiv_iff_hasUnitriangularDepth_one e).mp he) f

end UnitriangularEquiv

/-! ### 3. Cyclic equivalence, homogeneous parts, and cyclic derivatives -/

section CyclicEquivalence

variable {ι R : Type*} [CommRing R]

/-- Two formal potentials are cyclically equivalent if their difference belongs to the closed
commutator submodule `closedCommutatorSubmodule`. -/
def CyclicEquiv (f g : WordSeries ι R) : Prop :=
  f - g ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R))

/-- Definitional unfolding of `CyclicEquiv`. -/
theorem cyclicEquiv_def (f g : WordSeries ι R) :
    CyclicEquiv f g = (f - g ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R))) := by
  rfl

/-- Membership characterization of `CyclicEquiv`. -/
@[simp] theorem cyclicEquiv_iff (f g : WordSeries ι R) :
    CyclicEquiv f g ↔ f - g ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) := by
  rfl

/-- Reflexivity of `CyclicEquiv`. -/
theorem CyclicEquiv.refl (f : WordSeries ι R) : CyclicEquiv f f := by
  rw [cyclicEquiv_iff, sub_self]
  exact Submodule.zero_mem _

/-- Symmetry of `CyclicEquiv`. -/
theorem CyclicEquiv.symm {f g : WordSeries ι R} (h : CyclicEquiv f g) : CyclicEquiv g f := by
  rw [cyclicEquiv_iff] at h ⊢
  rw [show g - f = -(f - g) by abel]
  exact Submodule.neg_mem _ h

/-- Transitivity of `CyclicEquiv`. -/
theorem CyclicEquiv.trans {f g h : WordSeries ι R} (h1 : CyclicEquiv f g) (h2 : CyclicEquiv g h) :
    CyclicEquiv f h := by
  rw [cyclicEquiv_iff] at h1 h2 ⊢
  rw [show f - h = (f - g) + (g - h) by abel]
  exact Submodule.add_mem _ h1 h2

/-- `CyclicEquiv` is an equivalence relation on `WordSeries ι R`. -/
theorem cyclicEquiv_equivalence : Equivalence (CyclicEquiv (ι := ι) (R := R)) :=
  ⟨CyclicEquiv.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- Multiplication commutes up to `CyclicEquiv`. -/
theorem cyclicEquiv_mul_comm (a b : WordSeries ι R) : CyclicEquiv (a * b) (b * a) :=
  sub_mul_mem_closedCommutatorSubmodule a b

/-- `CyclicEquiv` is compatible with addition. -/
theorem cyclicEquiv_add {f₁ f₂ g₁ g₂ : WordSeries ι R}
    (h1 : CyclicEquiv f₁ g₁) (h2 : CyclicEquiv f₂ g₂) :
    CyclicEquiv (f₁ + f₂) (g₁ + g₂) := by
  rw [cyclicEquiv_iff] at h1 h2 ⊢
  rw [show f₁ + f₂ - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) by abel]
  exact Submodule.add_mem _ h1 h2

/-- `CyclicEquiv` is compatible with scalar multiplication. -/
theorem cyclicEquiv_smul (r : R) {f g : WordSeries ι R} (h : CyclicEquiv f g) :
    CyclicEquiv (r • f) (r • g) := by
  rw [cyclicEquiv_iff] at h ⊢
  rw [← smul_sub]
  exact Submodule.smul_mem _ r h

/-- Any filtration-preserving `R`-algebra homomorphism preserves `CyclicEquiv`. -/
theorem cyclicEquiv_map_of_filtration_preserving {κ : Type*}
    (φ : WordSeries ι R →ₐ[R] WordSeries κ R)
    (hφ : ∀ n h, h ∈ filtration n → φ h ∈ filtration n)
    {f g : WordSeries ι R} (h : CyclicEquiv f g) :
    CyclicEquiv (φ f) (φ g) := by
  rw [cyclicEquiv_iff] at h ⊢
  rw [← map_sub]
  exact map_mem_closedCommutatorSubmodule_of_algHom φ hφ h

/-- Over a finite alphabet and a field `K`, every `K`-algebra homomorphism preserves
`CyclicEquiv`. -/
theorem cyclicEquiv_map {K : Type*} [Finite ι] [Field K] {κ : Type*}
    (φ : WordSeries ι K →ₐ[K] WordSeries κ K) {f g : WordSeries ι K}
    (h : CyclicEquiv f g) : CyclicEquiv (φ f) (φ g) := by
  rw [cyclicEquiv_iff] at h ⊢
  rw [← map_sub]
  exact map_mem_closedCommutatorSubmodule φ h

/-- Cauchy convolution formula for the degree-`d` homogeneous part of a product. -/
theorem homogeneousPart_mul (d : ℕ) (a b : WordSeries ι R) :
    homogeneousPart d (a * b) =
      ∑ p ∈ Finset.range (d + 1), homogeneousPart p a * homogeneousPart (d - p) b := by
  ext w
  rw [coeff_homogeneousPart, coeff_finset_sum]
  simp only [coeff_mul, coeff_homogeneousPart]
  rw [Finset.sum_comm]
  split_ifs with hw
  · refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hmul : uv.1 * uv.2 = w := Finset.mem_mulAntidiagonal.mp huv
    have hlen : uv.1.toList.length + uv.2.toList.length = d := by
      have h1 : (uv.1 * uv.2).toList.length = w.toList.length :=
        congrArg (fun x ↦ x.toList.length) hmul
      simpa [FreeMonoid.toList_mul, hw] using h1
    rw [Finset.sum_eq_single uv.1.toList.length]
    · have h2 : uv.2.toList.length = d - uv.1.toList.length := by omega
      simp [h2]
    · intro p _ hp
      simp [Ne.symm hp]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine (Finset.sum_eq_zero fun uv huv ↦ Finset.sum_eq_zero fun p hp ↦ ?_).symm
    have hmul : uv.1 * uv.2 = w := Finset.mem_mulAntidiagonal.mp huv
    have hlen : uv.1.toList.length + uv.2.toList.length = w.toList.length := by
      have h1 : (uv.1 * uv.2).toList.length = w.toList.length :=
        congrArg (fun x ↦ x.toList.length) hmul
      simpa [FreeMonoid.toList_mul] using h1
    have hple : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    split_ifs with h1 h2
    · exfalso
      omega
    · simp
    · simp
    · simp

private theorem homogeneousPart_mem_commutatorSubmodule (d : ℕ) {c : WordSeries ι R}
    (hc : c ∈ (commutatorSubmodule : Submodule R (WordSeries ι R))) :
    homogeneousPart d c ∈ (commutatorSubmodule : Submodule R (WordSeries ι R)) := by
  have hle : (commutatorSubmodule : Submodule R (WordSeries ι R)) ≤
      (commutatorSubmodule : Submodule R (WordSeries ι R)).comap (homogeneousPart d) := by
    rw [commutatorSubmodule_def, Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, map_sub, homogeneousPart_mul, homogeneousPart_mul]
    have hrev :
        ∑ p ∈ Finset.range (d + 1), homogeneousPart p b * homogeneousPart (d - p) a =
          ∑ p ∈ Finset.range (d + 1), homogeneousPart (d - p) b * homogeneousPart p a := by
      refine Finset.sum_bij (fun p _ ↦ d - p) ?_ ?_ ?_ ?_
      · intro p hp
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := Finset.mem_range.mp hp₁
        have h2 := Finset.mem_range.mp hp₂
        omega
      · intro q hq
        refine ⟨d - q, Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega), ?_⟩
        have h1 := Finset.mem_range.mp hq
        omega
      · intro p hp
        have h1 := Finset.mem_range.mp hp
        rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp h1)]
    rw [hrev, ← Finset.sum_sub_distrib, ← commutatorSubmodule_def]
    exact Submodule.sum_mem _ fun p _ ↦
      sub_mul_mem_commutatorSubmodule (homogeneousPart p a) (homogeneousPart (d - p) b)
  exact hle hc

private theorem homogeneousPart_eq_zero_of_mem_filtration {d : ℕ} {h : WordSeries ι R}
    (hh : h ∈ filtration (d + 1)) : homogeneousPart d h = 0 := by
  ext w
  rw [coeff_homogeneousPart, coeff_zero]
  split_ifs with hw
  · exact (mem_filtration _ _).mp hh w (by omega)
  · rfl

private theorem homogeneousPart_mem_commutatorSubmodule_of_mem_closedCommutatorSubmodule
    (d : ℕ) {h : WordSeries ι R}
    (hh : h ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R))) :
    homogeneousPart d h ∈ (commutatorSubmodule : Submodule R (WordSeries ι R)) := by
  obtain ⟨c, hc, hhc⟩ := (mem_closedCommutatorSubmodule_iff h).mp hh (d + 1)
  have heq : homogeneousPart d h = homogeneousPart d c := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact homogeneousPart_eq_zero_of_mem_filtration hhc
  rw [heq]
  exact homogeneousPart_mem_commutatorSubmodule d hc

/-- Two word series are cyclically equivalent iff their homogeneous parts of every degree `d` are
cyclically equivalent. -/
theorem cyclicEquiv_iff_forall_homogeneousPart (f g : WordSeries ι R) :
    CyclicEquiv f g ↔ ∀ d : ℕ, CyclicEquiv (homogeneousPart d f) (homogeneousPart d g) := by
  constructor
  · intro h d
    rw [cyclicEquiv_iff, ← map_sub]
    exact commutatorSubmodule_le_closedCommutatorSubmodule
      (homogeneousPart_mem_commutatorSubmodule_of_mem_closedCommutatorSubmodule d h)
  · intro h
    rw [cyclicEquiv_iff, mem_closedCommutatorSubmodule_iff]
    intro n
    have htr : truncSeries R ι n (f - g) ∈
        (closedCommutatorSubmodule : Submodule R (WordSeries ι R)) := by
      rw [truncSeries_eq_sum_homogeneousPart]
      refine Submodule.sum_mem _ fun d _ ↦ ?_
      simpa [cyclicEquiv_iff, map_sub] using h d
    obtain ⟨c, hc, htrc⟩ := (mem_closedCommutatorSubmodule_iff _).mp htr n
    refine ⟨c, hc, ?_⟩
    rw [show f - g - c = truncGeSeries R ι n (f - g) + (truncSeries R ι n (f - g) - c) by
      rw [truncGeSeries_apply]; abel]
    exact Ideal.add_mem _ (truncGeSeries_mem_filtration n (f - g)) htrc

/-- Cyclic symmetrization vanishes on `closedCommutatorSubmodule`. -/
theorem cyclicSymm_eq_zero_of_mem_closedCommutatorSubmodule {h : WordSeries ι R}
    (hh : h ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R))) :
    cyclicSymm h = 0 := by
  have hcomm : ∀ c ∈ (commutatorSubmodule : Submodule R (WordSeries ι R)), cyclicSymm c = 0 := by
    intro c hc
    have hle : (commutatorSubmodule : Submodule R (WordSeries ι R)) ≤
        LinearMap.ker (cyclicSymm (ι := ι) (R := R)) := by
      rw [commutatorSubmodule_def, Submodule.span_le]
      rintro _ ⟨a, b, rfl⟩
      exact cyclicSymm_commutator a b
    exact hle hc
  refine eq_zero_of_mem_filtration fun n ↦ ?_
  obtain ⟨c, hc, hhc⟩ := (mem_closedCommutatorSubmodule_iff h).mp hh n
  have heq : cyclicSymm h = cyclicSymm (h - c) := by
    rw [map_sub, hcomm c hc, sub_zero]
  rw [heq]
  exact cyclicSymm_mem_filtration hhc

/-- Over a finite alphabet and a characteristic-zero field, two potentials are cyclically equivalent
iff they have the same constant coefficient and the same cyclic symmetrization. -/
theorem cyclicEquiv_iff_constantCoeff_and_cyclicSymm {K : Type*} [Finite ι] [Field K] [CharZero K]
    (f g : WordSeries ι K) :
    CyclicEquiv f g ↔ constantCoeff f = constantCoeff g ∧ cyclicSymm f = cyclicSymm g := by
  constructor
  · intro h
    have hsym : cyclicSymm f = cyclicSymm g := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact cyclicSymm_eq_zero_of_mem_closedCommutatorSubmodule h
    have h0 : homogeneousPart 0 (f - g) ∈
        (commutatorSubmodule : Submodule K (WordSeries ι K)) :=
      homogeneousPart_mem_commutatorSubmodule_of_mem_closedCommutatorSubmodule 0 h
    have hconst_comm : ∀ c ∈ (commutatorSubmodule : Submodule K (WordSeries ι K)),
        constantCoeff c = 0 := by
      intro c hc
      rw [commutatorSubmodule_def] at hc
      refine Submodule.span_induction ?_ (map_zero _) ?_ ?_ hc
      · rintro _ ⟨a, b, rfl⟩
        rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
      · intro x y _ _ hx hy
        rw [map_add, hx, hy, add_zero]
      · intro r x _ hx
        rw [constantCoeff_apply, coeff_smul, smul_eq_mul, ← constantCoeff_apply, hx, mul_zero]
    have hconst0 : constantCoeff (homogeneousPart 0 (f - g)) = 0 := hconst_comm _ h0
    have hconst : constantCoeff (f - g) = 0 := by
      rw [constantCoeff_apply, coeff_homogeneousPart] at hconst0
      simpa [constantCoeff_apply] using hconst0
    exact ⟨sub_eq_zero.mp (by rwa [← map_sub]), hsym⟩
  · rintro ⟨hconst, hsym⟩
    rw [cyclicEquiv_iff_forall_homogeneousPart]
    intro d
    rw [cyclicEquiv_iff, ← map_sub]
    cases d with
    | zero =>
      have h0 : homogeneousPart 0 (f - g) = 0 := by
        ext w
        rw [coeff_homogeneousPart, coeff_zero]
        split_ifs with hw
        · have hw1 : w = 1 := FreeMonoid.ext (by simpa using List.eq_nil_of_length_eq_zero hw)
          rw [hw1, ← constantCoeff_apply, map_sub, hconst, sub_self]
        · rfl
      rw [h0]
      exact Submodule.zero_mem _
    | succ d =>
      have hspan := nsmul_homogeneousPart_sub_cyclicSymm_mem_commutatorSpan (d + 1) (f - g)
      have hsymd : cyclicSymm (homogeneousPart (d + 1) (f - g)) = 0 := by
        rw [cyclicSymm_homogeneousPart, map_sub, hsym, sub_self, map_zero]
      rw [hsymd, sub_zero, ← commutatorSubmodule_def] at hspan
      have hmul : (((d + 1 : ℕ) : K)⁻¹) • ((d + 1) • homogeneousPart (d + 1) (f - g)) ∈
          (commutatorSubmodule : Submodule K (WordSeries ι K)) :=
        Submodule.smul_mem _ _ hspan
      have hne : ((d + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      rw [← Nat.cast_smul_eq_nsmul K (d + 1), smul_smul, inv_mul_cancel₀ hne, one_smul] at hmul
      exact commutatorSubmodule_le_closedCommutatorSubmodule hmul

/-- Every cyclic derivative vanishes on `closedCommutatorSubmodule`. -/
theorem cyclicDeriv_eq_zero_of_mem_closedCommutatorSubmodule {h : WordSeries ι R}
    (hh : h ∈ (closedCommutatorSubmodule : Submodule R (WordSeries ι R))) (i : ι) :
    cyclicDeriv i h = 0 := by
  rw [cyclicDeriv_eq_leftStrikeDeriv_cyclicSymm,
    cyclicSymm_eq_zero_of_mem_closedCommutatorSubmodule hh, map_zero]

/-- Cyclically equivalent potentials have identical cyclic derivatives. -/
theorem CyclicEquiv.cyclicDeriv_eq {f g : WordSeries ι R} (h : CyclicEquiv f g) (i : ι) :
    cyclicDeriv i f = cyclicDeriv i g :=
  sub_eq_zero.mp (by rw [← map_sub]; exact cyclicDeriv_eq_zero_of_mem_closedCommutatorSubmodule h i)

end CyclicEquivalence

/-! ### 4. Jacobi-ideal equality and potential equivalence -/

section JacobiAndPotentialEquivalence

section JacobiIdealEqRing

variable {ι R : Type*} [Ring R]

/-- Two formal potentials have equal completed Jacobi ideals. -/
def JacobiIdealEq (f g : WordSeries ι R) : Prop :=
  jacobiIdeal f = jacobiIdeal g

/-- Definitional unfolding of `JacobiIdealEq`. -/
theorem jacobiIdealEq_def (f g : WordSeries ι R) :
    JacobiIdealEq f g = (jacobiIdeal f = jacobiIdeal g) := by
  rfl

/-- Equality characterization of `JacobiIdealEq`. -/
@[simp] theorem jacobiIdealEq_iff (f g : WordSeries ι R) :
    JacobiIdealEq f g ↔ jacobiIdeal f = jacobiIdeal g := by
  rfl

/-- Reflexivity of `JacobiIdealEq`. -/
theorem JacobiIdealEq.refl (f : WordSeries ι R) : JacobiIdealEq f f := by
  rw [jacobiIdealEq_iff]

/-- Symmetry of `JacobiIdealEq`. -/
theorem JacobiIdealEq.symm {f g : WordSeries ι R} (h : JacobiIdealEq f g) :
    JacobiIdealEq g f := by
  rw [jacobiIdealEq_iff] at h ⊢
  exact h.symm

/-- Transitivity of `JacobiIdealEq`. -/
theorem JacobiIdealEq.trans {f g h : WordSeries ι R}
    (h1 : JacobiIdealEq f g) (h2 : JacobiIdealEq g h) : JacobiIdealEq f h := by
  rw [jacobiIdealEq_iff] at h1 h2 ⊢
  exact h1.trans h2

/-- `JacobiIdealEq` is an equivalence relation on `WordSeries ι R`. -/
theorem jacobiIdealEq_equivalence : Equivalence (JacobiIdealEq (ι := ι) (R := R)) :=
  ⟨JacobiIdealEq.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

end JacobiIdealEqRing

/-- Two formal potentials are potential-equivalent over `R` when their completed Jacobi algebras
are isomorphic as `R`-algebras. -/
def PotentialEquiv (R : Type*) [CommRing R] {ι : Type*} (f g : WordSeries ι R) : Prop :=
  Nonempty (JacobiAlgebra f ≃ₐ[R] JacobiAlgebra g)

/-- Definitional unfolding of `PotentialEquiv`. -/
theorem potentialEquiv_def (R : Type*) [CommRing R] {ι : Type*} (f g : WordSeries ι R) :
    PotentialEquiv R f g = Nonempty (JacobiAlgebra f ≃ₐ[R] JacobiAlgebra g) := by
  rfl

/-- Characterization of `PotentialEquiv`. -/
@[simp] theorem potentialEquiv_iff (R : Type*) [CommRing R] {ι : Type*} (f g : WordSeries ι R) :
    PotentialEquiv R f g ↔ Nonempty (JacobiAlgebra f ≃ₐ[R] JacobiAlgebra g) := by
  rfl

/-- Reflexivity of `PotentialEquiv R`. -/
theorem PotentialEquiv.refl (R : Type*) [CommRing R] {ι : Type*} (f : WordSeries ι R) :
    PotentialEquiv R f f :=
  ⟨AlgEquiv.refl⟩

/-- Symmetry of `PotentialEquiv R`. -/
theorem PotentialEquiv.symm {R : Type*} [CommRing R] {ι : Type*} {f g : WordSeries ι R}
    (h : PotentialEquiv R f g) : PotentialEquiv R g f := by
  rcases h with ⟨e⟩
  exact ⟨e.symm⟩

/-- Transitivity of `PotentialEquiv R`. -/
theorem PotentialEquiv.trans {R : Type*} [CommRing R] {ι : Type*} {f g h : WordSeries ι R}
    (h1 : PotentialEquiv R f g) (h2 : PotentialEquiv R g h) : PotentialEquiv R f h := by
  rcases h1 with ⟨e1⟩
  rcases h2 with ⟨e2⟩
  exact ⟨e1.trans e2⟩

/-- `PotentialEquiv R` is an equivalence relation on `WordSeries ι R`. -/
theorem potentialEquiv_equivalence (R : Type*) [CommRing R] {ι : Type*} :
    Equivalence (PotentialEquiv R (ι := ι)) :=
  ⟨PotentialEquiv.refl R, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

section PotentialEquivCommRing

variable {ι R : Type*} [CommRing R]

/-- Rescaling a potential by a unit of the base ring leaves its completed Jacobi ideal unchanged. -/
theorem JacobiIdealEq.smul_isUnit {u : R} (hu : IsUnit u) (f : WordSeries ι R) :
    JacobiIdealEq f (u • f) := by
  rcases hu with ⟨u, rfl⟩
  rw [jacobiIdealEq_iff]
  refine le_antisymm ?_ ?_
  · rw [jacobiIdeal_le_iff (filtrationClosure_jacobiIdeal _)]
    intro i
    have hmem : cyclicDeriv i ((u : R) • f) ∈ jacobiIdeal ((u : R) • f) :=
      cyclicDeriv_mem_jacobiIdeal _ i
    have hmul := (jacobiIdeal ((u : R) • f)).mul_mem_left (C ((u⁻¹ : Rˣ) : R)) _ hmem
    rw [map_smul, show (u : R) • cyclicDeriv i f = C (u : R) * cyclicDeriv i f from by
      rw [Algebra.smul_def, algebraMap_eq_C]] at hmul
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hmul
    exact hmul
  · rw [jacobiIdeal_le_iff (filtrationClosure_jacobiIdeal _)]
    intro i
    rw [map_smul, Algebra.smul_def, algebraMap_eq_C]
    exact (jacobiIdeal f).mul_mem_left (C (u : R)) _ (cyclicDeriv_mem_jacobiIdeal f i)

/-- Cyclically equivalent potentials have equal completed Jacobi ideals. -/
theorem CyclicEquiv.jacobiIdealEq {f g : WordSeries ι R} (h : CyclicEquiv f g) :
    JacobiIdealEq f g :=
  jacobiIdeal_eq_of_cyclicDeriv_eq h.cyclicDeriv_eq

/-- Canonical `R`-algebra isomorphism of completed Jacobi algebras induced by `CyclicEquiv`. -/
def CyclicEquiv.jacobiAlgebraEquiv {f g : WordSeries ι R} (h : CyclicEquiv f g) :
    JacobiAlgebra f ≃ₐ[R] JacobiAlgebra g :=
  jacobiAlgebraAlgEquivOfCyclicDerivEq h.cyclicDeriv_eq

/-- Definitional unfolding of `CyclicEquiv.jacobiAlgebraEquiv`. -/
theorem CyclicEquiv.jacobiAlgebraEquiv_def {f g : WordSeries ι R} (h : CyclicEquiv f g) :
    h.jacobiAlgebraEquiv = jacobiAlgebraAlgEquivOfCyclicDerivEq h.cyclicDeriv_eq := by
  rfl

/-- Action of `CyclicEquiv.jacobiAlgebraEquiv` on quotient classes `jacobiMk`. -/
@[simp] theorem CyclicEquiv.jacobiAlgebraEquiv_jacobiMk {f g : WordSeries ι R}
    (h : CyclicEquiv f g) (a : WordSeries ι R) :
    h.jacobiAlgebraEquiv (jacobiMk f a) = jacobiMk g a :=
  jacobiAlgebraAlgEquivOfCyclicDerivEq_jacobiMk h.cyclicDeriv_eq a

/-- Action of `(CyclicEquiv.jacobiAlgebraEquiv).symm` on quotient classes `jacobiMk`. -/
@[simp] theorem CyclicEquiv.jacobiAlgebraEquiv_symm_jacobiMk {f g : WordSeries ι R}
    (h : CyclicEquiv f g) (b : WordSeries ι R) :
    h.jacobiAlgebraEquiv.symm (jacobiMk g b) = jacobiMk f b :=
  jacobiAlgebraAlgEquivOfCyclicDerivEq_symm_jacobiMk h.cyclicDeriv_eq b

/-- Cyclically equivalent potentials are potential-equivalent. -/
theorem CyclicEquiv.potentialEquiv {f g : WordSeries ι R} (h : CyclicEquiv f g) :
    PotentialEquiv R f g :=
  ⟨h.jacobiAlgebraEquiv⟩

/-- Canonical `R`-algebra isomorphism of completed Jacobi algebras induced by `JacobiIdealEq`. -/
def JacobiIdealEq.jacobiAlgebraEquiv {f g : WordSeries ι R} (h : JacobiIdealEq f g) :
    JacobiAlgebra f ≃ₐ[R] JacobiAlgebra g :=
  Ideal.quotientEquivAlgOfEq R (congrArg TwoSidedIdeal.asIdeal ((jacobiIdealEq_iff f g).mp h))

/-- Definitional unfolding of `JacobiIdealEq.jacobiAlgebraEquiv`. -/
theorem JacobiIdealEq.jacobiAlgebraEquiv_def {f g : WordSeries ι R} (h : JacobiIdealEq f g) :
    h.jacobiAlgebraEquiv =
      Ideal.quotientEquivAlgOfEq R
        (congrArg TwoSidedIdeal.asIdeal ((jacobiIdealEq_iff f g).mp h)) := by
  rfl

/-- Action of `JacobiIdealEq.jacobiAlgebraEquiv` on quotient classes `jacobiMk`. -/
@[simp] theorem JacobiIdealEq.jacobiAlgebraEquiv_jacobiMk {f g : WordSeries ι R}
    (h : JacobiIdealEq f g) (a : WordSeries ι R) :
    h.jacobiAlgebraEquiv (jacobiMk f a) = jacobiMk g a := by
  rw [JacobiIdealEq.jacobiAlgebraEquiv_def, jacobiMk_apply, jacobiMk_apply,
    Ideal.quotientEquivAlgOfEq_mk]

/-- Action of `(JacobiIdealEq.jacobiAlgebraEquiv).symm` on quotient classes `jacobiMk`. -/
@[simp] theorem JacobiIdealEq.jacobiAlgebraEquiv_symm_jacobiMk {f g : WordSeries ι R}
    (h : JacobiIdealEq f g) (b : WordSeries ι R) :
    h.jacobiAlgebraEquiv.symm (jacobiMk g b) = jacobiMk f b := by
  rw [JacobiIdealEq.jacobiAlgebraEquiv_def, jacobiMk_apply, jacobiMk_apply,
    Ideal.quotientEquivAlgOfEq_symm, Ideal.quotientEquivAlgOfEq_mk]

/-- Potentials with equal completed Jacobi ideals are potential-equivalent. -/
theorem JacobiIdealEq.potentialEquiv {f g : WordSeries ι R} (h : JacobiIdealEq f g) :
    PotentialEquiv R f g :=
  ⟨h.jacobiAlgebraEquiv⟩

/-- Formal substitution automorphisms preserve `PotentialEquiv`. -/
theorem PotentialEquiv.of_formalSubstAlgEquiv [Fintype ι] [DecidableEq ι]
    (f : WordSeries ι R) (g : ι → WordSeries ι R) (hg : ∀ i, constantCoeff (g i) = 0)
    (hu : IsUnit (linearPart g)) :
    PotentialEquiv R f (formalSubstAlgEquiv g hg hu f) :=
  ⟨jacobiAlgebraFormalSubstEquiv f g hg hu⟩

/-- Over a field, potential-equivalent potentials have the same Jacobson dimension. -/
theorem PotentialEquiv.jdim_eq {K : Type*} [Field K] {f g : WordSeries ι K}
    (h : PotentialEquiv K f g) :
    Algebra.jdim K (JacobiAlgebra f) = Algebra.jdim K (JacobiAlgebra g) := by
  rcases h with ⟨e⟩
  exact Algebra.jdim_congr e

/-- Potential-equivalent potentials have isomorphic abelianized completed Jacobi algebras. -/
theorem PotentialEquiv.abelianizationEquiv {f g : WordSeries ι R} (h : PotentialEquiv R f g) :
    Nonempty (Algebra.Group.Abelianization (JacobiAlgebra f) ≃ₐ[R]
      Algebra.Group.Abelianization (JacobiAlgebra g)) := by
  rcases h with ⟨e⟩
  exact ⟨Algebra.abelianizationAlgEquivOfAlgEquiv e⟩

end PotentialEquivCommRing

end JacobiAndPotentialEquivalence

/-! ### 5. Positive and negative separation witnesses -/

section Witnesses

/-- Noncommutative witness showing that `CyclicEquiv` is strictly coarser than equality:
`X 0 * X 1` and `X 1 * X 0` in `WordSeries (Fin 2) ℚ` are cyclically equivalent (hence
Jacobi-ideal and potential equivalent) yet distinct. -/
theorem exists_cyclicEquiv_noncomm_witness :
    ∃ f g : WordSeries (Fin 2) ℚ,
      CyclicEquiv f g ∧ f ≠ g ∧ JacobiIdealEq f g ∧ PotentialEquiv ℚ f g := by
  let f : WordSeries (Fin 2) ℚ := X (0 : Fin 2) * X 1
  let g : WordSeries (Fin 2) ℚ := X (1 : Fin 2) * X 0
  have hcyc : CyclicEquiv f g := cyclicEquiv_mul_comm (X (0 : Fin 2)) (X 1)
  have hne : f ≠ g := by
    intro heq
    have hcoeff := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of (1 : Fin 2))) heq
    have hf : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of (1 : Fin 2)) f = 1 := by
      simp [f, X_eq_monomial, monomial_mul_monomial]
    have hg : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of (1 : Fin 2)) g = 0 := by
      have hne_word : FreeMonoid.of (0 : Fin 2) * FreeMonoid.of (1 : Fin 2) ≠
          FreeMonoid.of (1 : Fin 2) * FreeMonoid.of (0 : Fin 2) := by
        intro hw
        have hl := congrArg FreeMonoid.toList hw
        simp at hl
      simp [g, X_eq_monomial, monomial_mul_monomial, hne_word]
    rw [hf, hg] at hcoeff
    norm_num at hcoeff
  exact ⟨f, g, hcyc, hne, hcyc.jacobiIdealEq, hcyc.potentialEquiv⟩

/-- Separation witness showing that `JacobiIdealEq` and `PotentialEquiv` are strictly coarser than
`CyclicEquiv`: `X 0 ^ 2` and `2 • X 0 ^ 2` in `WordSeries (Fin 2) ℚ` have identical Jacobi ideals
and isomorphic Jacobi algebras, yet are not cyclically equivalent. -/
theorem exists_potentialEquiv_not_cyclicEquiv_witness :
    ∃ f g : WordSeries (Fin 2) ℚ,
      JacobiIdealEq f g ∧ PotentialEquiv ℚ f g ∧ ¬ CyclicEquiv f g := by
  let f : WordSeries (Fin 2) ℚ := (X (0 : Fin 2)) ^ 2
  let g : WordSeries (Fin 2) ℚ := (2 : ℚ) • f
  have hjac : JacobiIdealEq f g := JacobiIdealEq.smul_isUnit (by norm_num : IsUnit (2 : ℚ)) f
  have hnot : ¬ CyclicEquiv f g := by
    intro hcyc
    have hd := hcyc.cyclicDeriv_eq (0 : Fin 2)
    have hcoeff := congrArg (coeff (FreeMonoid.of (0 : Fin 2))) hd
    simp only [f, g, map_smul, cyclicDeriv_X_pow, Nat.reduceSub, pow_one, coeff_smul,
      smul_eq_mul, coeff_X, ↓reduceIte] at hcoeff
    norm_num at hcoeff
  exact ⟨f, g, hjac, hjac.potentialEquiv, hnot⟩

/-- Separation witness showing that `PotentialEquiv` is strictly coarser than `JacobiIdealEq`:
`X 0 ^ 2` and `X 1 ^ 2` in `WordSeries (Fin 2) ℚ` are related by the coordinate-swap formal
substitution automorphism, hence potential-equivalent, yet have distinct Jacobi ideals. -/
theorem exists_potentialEquiv_not_jacobiIdealEq_witness :
    ∃ f g : WordSeries (Fin 2) ℚ,
      PotentialEquiv ℚ f g ∧ ¬ JacobiIdealEq f g := by
  let σ : Fin 2 → WordSeries (Fin 2) ℚ := fun i ↦ if i = 0 then X 1 else X 0
  have hσ0 : ∀ i : Fin 2, constantCoeff (σ i) = 0 := by
    intro i; fin_cases i <;> simp [σ]
  have hσ_sq : linearPart σ * linearPart σ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, linearPart_apply, σ, coeff_X,
        FreeMonoid.of_injective.ne (by decide : (0 : Fin 2) ≠ 1),
        FreeMonoid.of_injective.ne (by decide : (1 : Fin 2) ≠ 0)]
  have hu : IsUnit (linearPart σ) :=
    ⟨⟨linearPart σ, linearPart σ, hσ_sq, hσ_sq⟩, rfl⟩
  let f : WordSeries (Fin 2) ℚ := (X (0 : Fin 2)) ^ 2
  let g : WordSeries (Fin 2) ℚ := (X (1 : Fin 2)) ^ 2
  have hsubst : formalSubstAlgEquiv σ hσ0 hu f = g := by
    simp only [f, g, map_pow, formalSubstAlgEquiv_apply, subst_X hσ0, σ, ↓reduceIte]
  have hpot : PotentialEquiv ℚ f g := by
    rw [← hsubst]
    exact PotentialEquiv.of_formalSubstAlgEquiv f σ hσ0 hu
  have hnot : ¬ JacobiIdealEq f g := by
    intro hjac
    let proj : Fin 2 → WordSeries (Fin 2) ℚ := fun i ↦ if i = 0 then X 0 else 0
    have hproj0 : ∀ i : Fin 2, constantCoeff (proj i) = 0 := by
      intro i; fin_cases i <;> simp [proj]
    let φ : WordSeries (Fin 2) ℚ →ₐ[ℚ] WordSeries (Fin 2) ℚ := substAlgHom proj hproj0
    have hkill : jacobiIdeal g ≤ TwoSidedIdeal.ker φ.toRingHom := by
      have hker_closed : filtrationClosure (TwoSidedIdeal.ker φ.toRingHom) =
          TwoSidedIdeal.ker φ.toRingHom := by
        refine le_antisymm ?_ (le_filtrationClosure _)
        intro a ha
        rw [TwoSidedIdeal.mem_ker]
        refine eq_zero_of_mem_filtration fun n ↦ ?_
        obtain ⟨b, hb, hab⟩ := (mem_filtrationClosure_iff _ a).mp ha n
        have hba : φ a = φ (a - b) := by
          rw [map_sub, show φ b = 0 from (TwoSidedIdeal.mem_ker φ.toRingHom).mp hb, sub_zero]
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hba]
        exact algHom_mem_filtration φ hab
      rw [jacobiIdeal_le_iff hker_closed]
      intro i
      rw [TwoSidedIdeal.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      fin_cases i
      · simp [g, cyclicDeriv_X_pow_of_ne]
      · simp [g, φ, cyclicDeriv_X_pow, substAlgHom_apply, subst_X hproj0, proj]
    have hmem : cyclicDeriv (0 : Fin 2) f ∈ jacobiIdeal g := by
      rw [← hjac]
      exact cyclicDeriv_mem_jacobiIdeal f 0
    have hzero : φ (cyclicDeriv (0 : Fin 2) f) = 0 :=
      (TwoSidedIdeal.mem_ker φ.toRingHom).mp (hkill hmem)
    have hcoeff := congrArg (coeff (FreeMonoid.of (0 : Fin 2))) hzero
    simp [f, φ, cyclicDeriv_X_pow, substAlgHom_apply, subst_X hproj0, proj,
      coeff_X] at hcoeff
  exact ⟨f, g, hpot, hnot⟩

end Witnesses

end WordSeries
