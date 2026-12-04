module

public import PaperLib.AlgebraicGeometry.FormalScheme.Basic
public import PaperLib.AlgebraicGeometry.Rigid.Space
public import PaperLib.AlgebraicGeometry.FormalScheme.FormalSchemesRaynaud
public import PaperLib.Geometry.Building.LatticeSimplex
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.TriadicSqrtThree
import PaperLib.NumberTheory.Padics.PadicLattice.LocalField
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.AdicCompletion.Topology
import TauCeti.RingTheory.AdicRing.Basic

/-!
# Drinfeld Symmetric Spaces, Hyperplane Quotients, and Simplex Coordinate Rings

Paper-independent carriers for the Drinfeld symmetric space `ℍ^d_K` over a non-archimedean field
`K` and its link to the Bruhat–Tits building:

1. Bilinear pairings `linearForm`, unimodular vectors `IsUnimodular`, rational hyperplanes
   `RationalHyperplane`, finite hyperplane quotients `ModHyperplane` with projections,
   `GL_{d+1}(𝒪)`-action, and exact cardinality `card_modHyperplane`.
2. Zero-mass free modules `ZeroMassModule` (`R[X]^0`) and the inverse limit
   `ZeroMassInverseLimit` (`R⟦ℋ⟧^0`) with `GL_{d+1}(𝒪)`-action and ring base change.
3. Drinfeld symmetric space points `DrinfeldPointSet` / `DrinfeldPoint`, admissible coverings
   `closedAnnularSet` (`Ū_n`) and `openAnnularSet` (`Ů_n`), and reduction map `reductionMap`.
4. Simplex coordinate algebras `SimplexAlgebraicRing`, `SimplexFormalRing` (`Â_σ`),
   `SimplexSpecialRing` (`Ā_σ`), `SimplexGenericRing` (`A_σ`), formal model `simplexFormalModel`,
   and explicit vertex / maximal-simplex denominator polynomials.
5. Positive and negative witnesses under standard Lean axioms.
-/

public section

universe u

namespace AlgebraicGeometry.RigidAnalytic.Drinfeld

open scoped Matrix

/-! ### 1. Linear forms, unimodular vectors, and finite hyperplane quotients -/

section LinearFormAndUnimodular

/-- Standard coordinate bilinear pairing `⟨a, b⟩ = ∑ i, a i * b i` on `R^{d+1}`. -/
def linearForm {R : Type*} [CommSemiring R] {d : ℕ} (a b : Fin (d + 1) → R) : R :=
  ∑ i : Fin (d + 1), a i * b i

/-- Unfolding equality for `linearForm`. -/
theorem linearForm_def {R : Type*} [CommSemiring R] {d : ℕ} (a b : Fin (d + 1) → R) :
    linearForm a b = ∑ i : Fin (d + 1), a i * b i := by rfl

/-- Right zero annihilation for `linearForm`. -/
@[simp]
theorem linearForm_zero_right {R : Type*} [CommSemiring R] {d : ℕ} (a : Fin (d + 1) → R) :
    linearForm a 0 = 0 := by simp [linearForm_def]

/-- Left zero annihilation for `linearForm`. -/
@[simp]
theorem linearForm_zero_left {R : Type*} [CommSemiring R] {d : ℕ} (b : Fin (d + 1) → R) :
    linearForm 0 b = 0 := by simp [linearForm_def]

/-- Right additivity of `linearForm`. -/
@[simp]
theorem linearForm_add_right {R : Type*} [CommSemiring R] {d : ℕ} (a b c : Fin (d + 1) → R) :
    linearForm a (b + c) = linearForm a b + linearForm a c := by
  simp [linearForm_def, mul_add, Finset.sum_add_distrib]

/-- Left additivity of `linearForm`. -/
@[simp]
theorem linearForm_add_left {R : Type*} [CommSemiring R] {d : ℕ} (a b c : Fin (d + 1) → R) :
    linearForm (a + b) c = linearForm a c + linearForm b c := by
  simp [linearForm_def, add_mul, Finset.sum_add_distrib]

/-- Right scalar homogeneity of `linearForm`. -/
@[simp]
theorem linearForm_smul_right {R : Type*} [CommSemiring R] {d : ℕ} (c : R)
    (a b : Fin (d + 1) → R) : linearForm a (c • b) = c * linearForm a b := by
  simp [linearForm_def, Finset.mul_sum, mul_left_comm]

/-- Left scalar homogeneity of `linearForm`. -/
@[simp]
theorem linearForm_smul_left {R : Type*} [CommSemiring R] {d : ℕ} (c : R)
    (a b : Fin (d + 1) → R) : linearForm (c • a) b = c * linearForm a b := by
  simp [linearForm_def, Finset.mul_sum, mul_assoc]

/-- Symmetry of `linearForm`. -/
theorem linearForm_comm {R : Type*} [CommSemiring R] {d : ℕ} (a b : Fin (d + 1) → R) :
    linearForm a b = linearForm b a := by simp [linearForm_def, mul_comm]

/-- Ring homomorphisms intertwine `linearForm`. -/
theorem map_linearForm {R S : Type*} [CommSemiring R] [CommSemiring S] {d : ℕ}
    (f : R →+* S) (a b : Fin (d + 1) → R) : f (linearForm a b) = linearForm (f ∘ a) (f ∘ b) := by
  simp [linearForm_def, map_sum, map_mul]

/-- Evaluating `linearForm` against a standard basis vector extracts the corresponding entry. -/
@[simp]
theorem linearForm_single_left {R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) (b : Fin (d + 1) → R) : linearForm (Pi.single i (1 : R)) b = b i := by
  classical simp [linearForm_def, Pi.single_apply]

/-- A vector `a ∈ K^{d+1}` is **unimodular** if its coordinate sup norm equals `1`. -/
def IsUnimodular (K : Type*) [NormedField K] {d : ℕ} (a : Fin (d + 1) → K) : Prop :=
  (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖a i‖) = 1

/-- Unfolding equality for `IsUnimodular`. -/
theorem isUnimodular_def (K : Type*) [NormedField K] {d : ℕ} (a : Fin (d + 1) → K) :
    IsUnimodular K a = ((Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖a i‖) = 1) := by rfl

/-- Characterization of `IsUnimodular`. -/
@[simp]
theorem isUnimodular_iff (K : Type*) [NormedField K] {d : ℕ} (a : Fin (d + 1) → K) :
    IsUnimodular K a ↔ (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖a i‖) = 1 := Iff.rfl

/-- Every unimodular vector has all coordinate norms bounded by `1`. -/
theorem IsUnimodular.norm_le_one {K : Type*} [NormedField K] {d : ℕ}
    {a : Fin (d + 1) → K} (ha : IsUnimodular K a) (i : Fin (d + 1)) : ‖a i‖ ≤ 1 := by
  rw [isUnimodular_iff] at ha
  exact ha ▸ Finset.le_sup' (fun j ↦ ‖a j‖) (Finset.mem_univ i)

/-- Every unimodular vector achieves norm `1` at some coordinate. -/
theorem IsUnimodular.exists_norm_eq_one {K : Type*} [NormedField K] {d : ℕ}
    {a : Fin (d + 1) → K} (ha : IsUnimodular K a) : ∃ i : Fin (d + 1), ‖a i‖ = 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖a j‖)
  exact ⟨i, hi.symm.trans ha⟩

/-- Every unimodular vector is nonzero. -/
theorem IsUnimodular.ne_zero {K : Type*} [NormedField K] {d : ℕ}
    {a : Fin (d + 1) → K} (ha : IsUnimodular K a) : a ≠ 0 := by
  obtain ⟨i, hi⟩ := ha.exists_norm_eq_one
  intro h0; rw [h0, Pi.zero_apply, norm_zero] at hi; exact zero_ne_one hi

/-- Scaling a unimodular vector by a norm-`1` scalar preserves unimodularity. -/
theorem IsUnimodular.smul_unit {K : Type*} [NormedField K] {d : ℕ}
    {a : Fin (d + 1) → K} {c : K} (hc : ‖c‖ = 1) (ha : IsUnimodular K a) :
    IsUnimodular K (c • a) := by
  rw [isUnimodular_iff] at ha ⊢; simpa [norm_mul, hc] using ha

/-- Standard basis vectors are unimodular. -/
theorem isUnimodular_single (K : Type*) [NormedField K] {d : ℕ} (i : Fin (d + 1)) :
    IsUnimodular K (Pi.single i (1 : K)) := by
  classical
  let e : Fin (d + 1) → K := Pi.single i (1 : K)
  rw [isUnimodular_iff]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · by_cases h : j = i <;> simp [h]
  · calc (1 : ℝ) = ‖e i‖ := by simp [e]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖e j‖) :=
        Finset.le_sup' (fun j ↦ ‖e j‖) (Finset.mem_univ i)

/-- Every nonzero vector in `K^{d+1}` admits a nonzero scalar multiple that is unimodular. -/
theorem exists_smul_isUnimodular {K : Type*} [NormedField K] {d : ℕ}
    {a : Fin (d + 1) → K} (ha : a ≠ 0) : ∃ c : K, c ≠ 0 ∧ IsUnimodular K (c • a) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ ‖a j‖)
  have hpos : 0 < ‖a i₀‖ := by
    have ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by by_contra h; push Not at h; exact ha (funext h)
    exact lt_of_lt_of_le (norm_pos_iff.2 hj)
      (hi₀ ▸ Finset.le_sup' (fun k ↦ ‖a k‖) (Finset.mem_univ j))
  have hai₀ : a i₀ ≠ 0 := norm_pos_iff.1 hpos
  refine ⟨(a i₀)⁻¹, inv_ne_zero hai₀, ?_⟩
  rw [isUnimodular_iff]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
  · rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact (inv_mul_le_one₀ hpos).2 (hi₀ ▸ Finset.le_sup' (fun k ↦ ‖a k‖) (Finset.mem_univ j))
  · calc (1 : ℝ) = ‖((a i₀)⁻¹ • a) i₀‖ := by
          rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hai₀, norm_one]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ‖((a i₀)⁻¹ • a) j‖) :=
        Finset.le_sup' (fun j ↦ ‖((a i₀)⁻¹ • a) j‖) (Finset.mem_univ i₀)

/-- The space `ℋ = ℙ^d(K)` of `K`-rational hyperplanes in `ℙ^d_K`. -/
abbrev RationalHyperplane (K : Type*) [Field K] (d : ℕ) : Type _ :=
  Projectivization K (Fin (d + 1) → K)

end LinearFormAndUnimodular

section FiniteHyperplanes

variable (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪)

/-- The finite-level quotient ring `𝒪 / (ϖ^n)`. -/
abbrev ModRing (n : ℕ) : Type _ := 𝒪 ⧸ Ideal.span {ϖ ^ n}

/-- Canonical reduction homomorphism `𝒪 / (ϖ^m) → 𝒪 / (ϖ^n)` for `n ≤ m`. -/
def modRingMap {m n : ℕ} (h : n ≤ m) : ModRing 𝒪 ϖ m →+* ModRing 𝒪 ϖ n :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ϖ h))

/-- Unfolding equality for `modRingMap`. -/
theorem modRingMap_def {m n : ℕ} (h : n ≤ m) :
    modRingMap 𝒪 ϖ h = Ideal.Quotient.factor
      (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow ϖ h)) := by rfl

/-- Evaluation of `modRingMap` on quotient classes. -/
@[simp]
theorem modRingMap_mk {m n : ℕ} (h : n ≤ m) (x : 𝒪) :
    modRingMap 𝒪 ϖ h (Ideal.Quotient.mk (Ideal.span {ϖ ^ m}) x) =
      Ideal.Quotient.mk (Ideal.span {ϖ ^ n}) x := by rfl

/-- Composition of `modRingMap`. -/
theorem modRingMap_comp {k m n : ℕ} (h₁ : n ≤ m) (h₂ : m ≤ k) (x : ModRing 𝒪 ϖ k) :
    modRingMap 𝒪 ϖ h₁ (modRingMap 𝒪 ϖ h₂ x) = modRingMap 𝒪 ϖ (le_trans h₁ h₂) x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl

/-- A vector in `(𝒪 / (ϖ^n))^{d+1}` is **primitive** if its entries generate the unit ideal. -/
def IsPrimitiveMod {d : ℕ} (n : ℕ) (v : Fin (d + 1) → ModRing 𝒪 ϖ n) : Prop :=
  Ideal.span (Set.range v) = ⊤

/-- Unfolding equality for `IsPrimitiveMod`. -/
theorem isPrimitiveMod_def {d : ℕ} (n : ℕ) (v : Fin (d + 1) → ModRing 𝒪 ϖ n) :
    IsPrimitiveMod 𝒪 ϖ n v = (Ideal.span (Set.range v) = ⊤) := by rfl

/-- Characterization of `IsPrimitiveMod`. -/
@[simp]
theorem isPrimitiveMod_iff {d : ℕ} (n : ℕ) (v : Fin (d + 1) → ModRing 𝒪 ϖ n) :
    IsPrimitiveMod 𝒪 ϖ n v ↔ Ideal.span (Set.range v) = ⊤ := Iff.rfl

/-- Over a local quotient ring `𝒪 / (ϖ^n)`, a vector is primitive iff some entry is a unit. -/
theorem isPrimitiveMod_iff_exists_isUnit {d : ℕ} (n : ℕ) [IsLocalRing (ModRing 𝒪 ϖ n)]
    (v : Fin (d + 1) → ModRing 𝒪 ϖ n) :
    IsPrimitiveMod 𝒪 ϖ n v ↔ ∃ i : Fin (d + 1), IsUnit (v i) := by
  rw [isPrimitiveMod_iff]
  refine ⟨fun h ↦ ?_, fun ⟨i, u, hu⟩ ↦ ?_⟩
  · by_contra hno; push Not at hno
    have hle : Ideal.span (Set.range v) ≤ IsLocalRing.maximalIdeal (ModRing 𝒪 ϖ n) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (IsLocalRing.mem_maximalIdeal _).2 (hno i))
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_le_iff.1 (h ▸ hle))
  · rw [Ideal.eq_top_iff_one]
    have hmul : (u⁻¹ : (ModRing 𝒪 ϖ n)ˣ) • v i ∈ Ideal.span (Set.range v) :=
      Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    simpa [Units.smul_def, ← hu] using hmul

/-- Multiplying a primitive vector by a unit preserves primitivity. -/
theorem IsPrimitiveMod.smul_unit {d n : ℕ} {v : Fin (d + 1) → ModRing 𝒪 ϖ n}
    (u : (ModRing 𝒪 ϖ n)ˣ) (hv : IsPrimitiveMod 𝒪 ϖ n v) : IsPrimitiveMod 𝒪 ϖ n (u • v) := by
  rw [isPrimitiveMod_iff] at hv ⊢
  refine top_le_iff.1 (hv ▸ Ideal.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  have hmul : (u⁻¹ : (ModRing 𝒪 ϖ n)ˣ) • (u • v) i ∈ Ideal.span (Set.range (u • v)) :=
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  simpa [Pi.smul_apply, Units.smul_def, ← mul_assoc] using hmul

/-- Reduction modulo `ϖ^n` preserves primitivity. -/
theorem IsPrimitiveMod.map {d m n : ℕ} (h : n ≤ m) {v : Fin (d + 1) → ModRing 𝒪 ϖ m}
    (hv : IsPrimitiveMod 𝒪 ϖ m v) : IsPrimitiveMod 𝒪 ϖ n (modRingMap 𝒪 ϖ h ∘ v) := by
  rw [isPrimitiveMod_iff] at hv ⊢
  have h1 : (1 : ModRing 𝒪 ϖ m) ∈ Ideal.span (Set.range v) := hv ▸ Submodule.mem_top
  have hmap := Ideal.mem_map_of_mem (modRingMap 𝒪 ϖ h) h1
  rw [map_one, Ideal.map_span, ← Set.range_comp] at hmap
  exact (Ideal.eq_top_iff_one _).2 hmap

private theorem mapMatrix_mulVec_one {d n : ℕ} (v : Fin (d + 1) → ModRing 𝒪 ϖ n) :
    (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix (1 : GL (Fin (d + 1)) 𝒪).1 *ᵥ v = v := by
  simp

private theorem mapMatrix_mulVec_mul {d n : ℕ} (g₁ g₂ : GL (Fin (d + 1)) 𝒪)
    (v : Fin (d + 1) → ModRing 𝒪 ϖ n) :
    (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix (g₁ * g₂).1 *ᵥ v =
      (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g₁.1 *ᵥ
        ((Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g₂.1 *ᵥ v) := by
  simp [Matrix.mulVec_mulVec]

private theorem mapMatrix_mulVec_smul_unit {d n : ℕ} (g : GL (Fin (d + 1)) 𝒪)
    (u : (ModRing 𝒪 ϖ n)ˣ) (v : Fin (d + 1) → ModRing 𝒪 ϖ n) :
    (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g.1 *ᵥ (u • v) =
      u • ((Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g.1 *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Pi.smul_apply, Units.smul_def, mul_left_comm]

private theorem mapMatrix_mulVec_comp {d m n : ℕ} (h : n ≤ m) (g : GL (Fin (d + 1)) 𝒪)
    (v : Fin (d + 1) → ModRing 𝒪 ϖ m) :
    modRingMap 𝒪 ϖ h ∘ (g.1.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ m})) *ᵥ v) =
      g.1.map (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})) *ᵥ (modRingMap 𝒪 ϖ h ∘ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- The `GL_{d+1}(𝒪)`-action preserves primitivity of vectors in `(𝒪 / (ϖ^n))^{d+1}`. -/
theorem IsPrimitiveMod.mulVec {d n : ℕ} (g : GL (Fin (d + 1)) 𝒪)
    {v : Fin (d + 1) → ModRing 𝒪 ϖ n} (hv : IsPrimitiveMod 𝒪 ϖ n v) :
    IsPrimitiveMod 𝒪 ϖ n ((Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g.1 *ᵥ v) := by
  rw [isPrimitiveMod_iff] at hv ⊢
  set w := (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g.1 *ᵥ v
  refine top_le_iff.1 (hv ▸ Ideal.span_le.2 ?_)
  rintro _ ⟨i, rfl⟩
  have hinv : v = (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g⁻¹.1 *ᵥ w := by
    rw [← mapMatrix_mulVec_mul, inv_mul_cancel, mapMatrix_mulVec_one]
  rw [hinv]
  change (∑ j : Fin (d + 1),
    (Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g⁻¹.1 i j * w j) ∈ Ideal.span (Set.range w)
  exact Submodule.sum_mem _ fun j _ ↦
    Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

/-- Primitive vectors in `(𝒪 / (ϖ^n))^{d+1}`. -/
abbrev PrimitiveVec (d n : ℕ) : Type _ :=
  {v : Fin (d + 1) → ModRing 𝒪 ϖ n // IsPrimitiveMod 𝒪 ϖ n v}

/-- Equivalence relation identifying primitive vectors differing by a unit in `(𝒪 / (ϖ^n))ˣ`. -/
@[expose] def modHyperplaneSetoid (d n : ℕ) : Setoid (PrimitiveVec 𝒪 ϖ d n) where
  r u v := ∃ c : (ModRing 𝒪 ϖ n)ˣ, c • u.1 = v.1
  iseqv :=
    { refl := fun u ↦ ⟨1, one_smul _ _⟩
      symm := fun ⟨c, hc⟩ ↦ ⟨c⁻¹, by rw [← hc, inv_smul_smul]⟩
      trans := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₂ * c₁, by rw [mul_smul, h₁, h₂]⟩ }

/-- The finite hyperplane quotient `ℋ_n = ℙ^d(𝒪 / (ϖ^n))`. -/
abbrev ModHyperplane (d n : ℕ) : Type _ := Quotient (modHyperplaneSetoid 𝒪 ϖ d n)

/-- Quotient projection from primitive vectors to `ModHyperplane 𝒪 ϖ d n`. -/
def ModHyperplane.mk {d n : ℕ} (v : PrimitiveVec 𝒪 ϖ d n) : ModHyperplane 𝒪 ϖ d n :=
  Quotient.mk (modHyperplaneSetoid 𝒪 ϖ d n) v

/-- Unfolding equality for `ModHyperplane.mk`. -/
theorem ModHyperplane.mk_def {d n : ℕ} (v : PrimitiveVec 𝒪 ϖ d n) :
    ModHyperplane.mk 𝒪 ϖ v = Quotient.mk (modHyperplaneSetoid 𝒪 ϖ d n) v := by rfl

/-- Equality criterion in `ModHyperplane 𝒪 ϖ d n`. -/
@[simp]
theorem ModHyperplane.mk_eq_mk_iff {d n : ℕ} (u v : PrimitiveVec 𝒪 ϖ d n) :
    ModHyperplane.mk 𝒪 ϖ u = ModHyperplane.mk 𝒪 ϖ v ↔
      ∃ c : (ModRing 𝒪 ϖ n)ˣ, c • u.1 = v.1 := Quotient.eq

/-- Compatible reduction map `ModHyperplane 𝒪 ϖ d m → ModHyperplane 𝒪 ϖ d n` for `n ≤ m`. -/
def ModHyperplane.projLe (d : ℕ) {m n : ℕ} (h : n ≤ m) :
    ModHyperplane 𝒪 ϖ d m → ModHyperplane 𝒪 ϖ d n :=
  Quotient.map' (fun v ↦ ⟨modRingMap 𝒪 ϖ h ∘ v.1, v.2.map 𝒪 ϖ h⟩) fun _ _ ⟨c, hc⟩ ↦
    ⟨Units.map (modRingMap 𝒪 ϖ h).toMonoidHom c, by
      ext i; simpa [Pi.smul_apply, Units.smul_def, map_mul] using
        congrArg (modRingMap 𝒪 ϖ h) (congrFun hc i)⟩

/-- Unfolding equality for `ModHyperplane.projLe`. -/
theorem ModHyperplane.projLe_def (d : ℕ) {m n : ℕ} (h : n ≤ m) :
    ModHyperplane.projLe 𝒪 ϖ d h =
      (Quotient.map' (fun v ↦ ⟨modRingMap 𝒪 ϖ h ∘ v.1, v.2.map 𝒪 ϖ h⟩) fun _ _ ⟨c, hc⟩ ↦
        ⟨Units.map (modRingMap 𝒪 ϖ h).toMonoidHom c, by
          ext i; simpa [Pi.smul_apply, Units.smul_def, map_mul] using
            congrArg (modRingMap 𝒪 ϖ h) (congrFun hc i)⟩ :
        ModHyperplane 𝒪 ϖ d m → ModHyperplane 𝒪 ϖ d n) := by rfl

/-- Evaluation of `ModHyperplane.projLe` on classes. -/
@[simp]
theorem ModHyperplane.projLe_mk (d : ℕ) {m n : ℕ} (h : n ≤ m) (v : PrimitiveVec 𝒪 ϖ d m) :
    ModHyperplane.projLe 𝒪 ϖ d h (ModHyperplane.mk 𝒪 ϖ v) =
      ModHyperplane.mk 𝒪 ϖ ⟨modRingMap 𝒪 ϖ h ∘ v.1, v.2.map 𝒪 ϖ h⟩ := by rfl

/-- One-step reduction map `ℋ_{n+1} → ℋ_n`. -/
def ModHyperplane.proj (d n : ℕ) : ModHyperplane 𝒪 ϖ d (n + 1) → ModHyperplane 𝒪 ϖ d n :=
  ModHyperplane.projLe 𝒪 ϖ d (Nat.le_succ n)

/-- Unfolding equality for `ModHyperplane.proj`. -/
theorem ModHyperplane.proj_def (d n : ℕ) :
    ModHyperplane.proj 𝒪 ϖ d n = ModHyperplane.projLe 𝒪 ϖ d (Nat.le_succ n) := by rfl

/-- Evaluation of `ModHyperplane.proj` on classes. -/
@[simp]
theorem ModHyperplane.proj_mk (d n : ℕ) (v : PrimitiveVec 𝒪 ϖ d (n + 1)) :
    ModHyperplane.proj 𝒪 ϖ d n (ModHyperplane.mk 𝒪 ϖ v) =
      ModHyperplane.mk 𝒪 ϖ
        ⟨modRingMap 𝒪 ϖ (Nat.le_succ n) ∘ v.1, v.2.map 𝒪 ϖ (Nat.le_succ n)⟩ := by rfl

/-- One-step reduction map `ℋ_{n+1} → ℋ_n` indexed by `n : ℕ+`. -/
def ModHyperplane.projPNat (d : ℕ) (n : ℕ+) :
    ModHyperplane 𝒪 ϖ d ((n + 1 : ℕ+) : ℕ) → ModHyperplane 𝒪 ϖ d (n : ℕ) :=
  ModHyperplane.projLe 𝒪 ϖ d (by rw [PNat.add_coe]; exact Nat.le_succ _)

/-- Unfolding equality for `ModHyperplane.projPNat`. -/
theorem ModHyperplane.projPNat_def (d : ℕ) (n : ℕ+) :
    ModHyperplane.projPNat 𝒪 ϖ d n =
      ModHyperplane.projLe 𝒪 ϖ d (by rw [PNat.add_coe]; exact Nat.le_succ _) := by rfl

/-- Evaluation of `ModHyperplane.projPNat` on classes. -/
@[simp]
theorem ModHyperplane.projPNat_mk (d : ℕ) (n : ℕ+)
    (v : PrimitiveVec 𝒪 ϖ d ((n + 1 : ℕ+) : ℕ)) :
    ModHyperplane.projPNat 𝒪 ϖ d n (ModHyperplane.mk 𝒪 ϖ v) =
      ModHyperplane.mk 𝒪 ϖ
        ⟨modRingMap 𝒪 ϖ (by rw [PNat.add_coe]; exact Nat.le_succ _) ∘ v.1,
          v.2.map 𝒪 ϖ (by rw [PNat.add_coe]; exact Nat.le_succ _)⟩ := by rfl

/-- Left action of `GL_{d+1}(𝒪)` on `ModHyperplane 𝒪 ϖ d n`. -/
instance instMulActionGLModHyperplane {d n : ℕ} :
    MulAction (GL (Fin (d + 1)) 𝒪) (ModHyperplane 𝒪 ϖ d n) where
  smul g := Quotient.map'
    (fun v ↦ ⟨(Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g.1 *ᵥ v.1, v.2.mulVec 𝒪 ϖ g⟩)
    fun _ _ ⟨c, hc⟩ ↦ ⟨c, by rw [← mapMatrix_mulVec_smul_unit, hc]⟩
  one_smul x := Quotient.inductionOn' x fun _ ↦
    Quotient.sound (s := modHyperplaneSetoid 𝒪 ϖ d n) ⟨1, by simp⟩
  mul_smul _ _ x := Quotient.inductionOn' x fun _ ↦
    Quotient.sound (s := modHyperplaneSetoid 𝒪 ϖ d n) ⟨1, by simp⟩

/-- Compatibility of the `GL_{d+1}(𝒪)`-action with `ModHyperplane.mk`. -/
@[simp]
theorem ModHyperplane.smul_mk {d n : ℕ} (g : GL (Fin (d + 1)) 𝒪) (v : PrimitiveVec 𝒪 ϖ d n) :
    g • ModHyperplane.mk 𝒪 ϖ v =
      ModHyperplane.mk 𝒪 ϖ
        ⟨(Ideal.Quotient.mk (Ideal.span {ϖ ^ n})).mapMatrix g.1 *ᵥ v.1, v.2.mulVec 𝒪 ϖ g⟩ := by
  rfl

/-- The reduction maps `ModHyperplane.projLe` are `GL_{d+1}(𝒪)`-equivariant. -/
theorem ModHyperplane.projLe_smul {d m n : ℕ} (h : n ≤ m) (g : GL (Fin (d + 1)) 𝒪)
    (x : ModHyperplane 𝒪 ϖ d m) :
    ModHyperplane.projLe 𝒪 ϖ d h (g • x) = g • ModHyperplane.projLe 𝒪 ϖ d h x :=
  Quotient.inductionOn' x fun _ ↦
    Quotient.sound (s := modHyperplaneSetoid 𝒪 ϖ d n) ⟨1, by
      simpa using mapMatrix_mulVec_comp 𝒪 ϖ h g _⟩

/-- The one-step reduction maps `ModHyperplane.proj` are `GL_{d+1}(𝒪)`-equivariant. -/
theorem ModHyperplane.proj_smul {d n : ℕ} (g : GL (Fin (d + 1)) 𝒪)
    (x : ModHyperplane 𝒪 ϖ d (n + 1)) :
    ModHyperplane.proj 𝒪 ϖ d n (g • x) = g • ModHyperplane.proj 𝒪 ϖ d n x :=
  ModHyperplane.projLe_smul 𝒪 ϖ (Nat.le_succ n) g x

/-- The one-step reduction maps `ModHyperplane.projPNat` are `GL_{d+1}(𝒪)`-equivariant. -/
theorem ModHyperplane.projPNat_smul {d : ℕ} (n : ℕ+) (g : GL (Fin (d + 1)) 𝒪)
    (x : ModHyperplane 𝒪 ϖ d ((n + 1 : ℕ+) : ℕ)) :
    ModHyperplane.projPNat 𝒪 ϖ d n (g • x) = g • ModHyperplane.projPNat 𝒪 ϖ d n x :=
  ModHyperplane.projLe_smul 𝒪 ϖ (by rw [PNat.add_coe]; exact Nat.le_succ _) g x

/-- Elementary geometric sum identity `(q - 1) * ∑_{i=0}^d q^i = q^{d+1} - 1` in `ℕ`. -/
theorem Ntilde_mul_q_sub_one (q d : ℕ) :
    (q - 1) * (∑ i ∈ Finset.range (d + 1), q ^ i) = q ^ (d + 1) - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have h1 : 1 ≤ q ^ (d + 1) := Nat.one_le_pow _ _ hq
      have h2 : q ^ (d + 1) ≤ q * q ^ (d + 1) := Nat.le_mul_of_pos_left _ hq
      calc (q ^ (d + 1) - 1) + (q - 1) * q ^ (d + 1)
          = (q ^ (d + 1) - 1) + (q * q ^ (d + 1) - q ^ (d + 1)) := by rw [Nat.sub_mul, one_mul]
        _ = q * q ^ (d + 1) - 1 := by omega
        _ = q ^ (d + 2) - 1 := by rw [← pow_succ']

/-- Exact cardinality of `ModHyperplane 𝒪 ϖ d n` when `𝒪 / (ϖ^n)` is a finite local ring of
cardinality `q^n` whose maximal ideal has cardinality `q^{n-1}`. -/
theorem card_modHyperplane {d n q : ℕ} (hn : 1 ≤ n) (hq : 2 ≤ q)
    [IsLocalRing (ModRing 𝒪 ϖ n)] [Fintype (ModRing 𝒪 ϖ n)]
    [Fintype (ModHyperplane 𝒪 ϖ d n)]
    (hcard : Fintype.card (ModRing 𝒪 ϖ n) = q ^ n)
    (hmax : Nat.card (IsLocalRing.maximalIdeal (ModRing 𝒪 ϖ n)) = q ^ (n - 1)) :
    Fintype.card (ModHyperplane 𝒪 ϖ d n) =
      (∑ i ∈ Finset.range (d + 1), q ^ i) * q ^ ((n - 1) * d) := by
  classical
  have hfree : ∀ (u : (ModRing 𝒪 ϖ n)ˣ) (v : PrimitiveVec 𝒪 ϖ d n), u • v.1 = v.1 → u = 1 := by
    intro u v huv
    obtain ⟨i, hi⟩ := (isPrimitiveMod_iff_exists_isUnit 𝒪 ϖ n v.1).1 v.2
    have hvi : (u : ModRing 𝒪 ϖ n) * v.1 i = (1 : ModRing 𝒪 ϖ n) * v.1 i := by
      simpa [Pi.smul_apply, Units.smul_def] using congrFun huv i
    exact Units.ext (hi.mul_right_cancel hvi)
  have hfib : ∀ x : ModHyperplane 𝒪 ϖ d n,
      Fintype.card {v : PrimitiveVec 𝒪 ϖ d n // ModHyperplane.mk 𝒪 ϖ v = x} =
        Fintype.card (ModRing 𝒪 ϖ n)ˣ := fun x ↦
    Quotient.inductionOn' x fun v ↦ Fintype.card_congr
      { toFun := fun y ↦ Classical.choose ((ModHyperplane.mk_eq_mk_iff 𝒪 ϖ v y.1).1 y.2.symm)
        invFun := fun u ↦ ⟨⟨u • v.1, v.2.smul_unit 𝒪 ϖ u⟩,
          (ModHyperplane.mk_eq_mk_iff 𝒪 ϖ _ v).2 ⟨u⁻¹, by rw [inv_smul_smul]⟩⟩
        left_inv := fun y ↦ Subtype.ext (Subtype.ext
          (Classical.choose_spec ((ModHyperplane.mk_eq_mk_iff 𝒪 ϖ v y.1).1 y.2.symm)))
        right_inv := fun u ↦ by
          dsimp only
          set c := Classical.choose ((ModHyperplane.mk_eq_mk_iff 𝒪 ϖ v
            ⟨u • v.1, v.2.smul_unit 𝒪 ϖ u⟩).1
            ((ModHyperplane.mk_eq_mk_iff 𝒪 ϖ _ v).2 ⟨u⁻¹, by rw [inv_smul_smul]⟩).symm)
          have hspec : c • v.1 = u • v.1 := Classical.choose_spec
            ((ModHyperplane.mk_eq_mk_iff 𝒪 ϖ v ⟨u • v.1, v.2.smul_unit 𝒪 ϖ u⟩).1
              ((ModHyperplane.mk_eq_mk_iff 𝒪 ϖ _ v).2 ⟨u⁻¹, by rw [inv_smul_smul]⟩).symm)
          have h1 : (u⁻¹ * c) • v.1 = v.1 := by rw [mul_smul, hspec, inv_smul_smul]
          exact (inv_mul_eq_one.1 (hfree _ v h1)).symm }
  have hcard_mul : Fintype.card (PrimitiveVec 𝒪 ϖ d n) =
      Fintype.card (ModHyperplane 𝒪 ϖ d n) * Fintype.card (ModRing 𝒪 ϖ n)ˣ := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (ModHyperplane.mk 𝒪 ϖ (d := d) (n := n))),
      Fintype.card_sigma]
    simp [hfib]
  have hcard_max : Fintype.card (IsLocalRing.maximalIdeal (ModRing 𝒪 ϖ n)) = q ^ (n - 1) := by
    simpa [Nat.card_eq_fintype_card] using hmax
  have hcard_units : Fintype.card (ModRing 𝒪 ϖ n)ˣ = (q - 1) * q ^ (n - 1) := by
    have hsplit := Fintype.card_subtype_compl (fun x : ModRing 𝒪 ϖ n ↦ IsUnit x)
    have hle := Fintype.card_subtype_le (fun x : ModRing 𝒪 ϖ n ↦ IsUnit x)
    have heq_u : (ModRing 𝒪 ϖ n)ˣ ≃ {x : ModRing 𝒪 ϖ n // IsUnit x} :=
      ⟨fun u ↦ ⟨u.1, u.isUnit⟩, fun x ↦ x.2.unit, fun _ ↦ Units.ext rfl, fun _ ↦ rfl⟩
    have heq_m : IsLocalRing.maximalIdeal (ModRing 𝒪 ϖ n) ≃ {x : ModRing 𝒪 ϖ n // ¬ IsUnit x} :=
      ⟨fun x ↦ ⟨x.1, (IsLocalRing.mem_maximalIdeal _).1 x.2⟩,
       fun x ↦ ⟨x.1, (IsLocalRing.mem_maximalIdeal _).2 x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Fintype.card_congr heq_u, ← Fintype.card_congr heq_m, hcard, hcard_max] at hsplit
    rw [← Fintype.card_congr heq_u, hcard] at hle
    have hpow : q ^ n = q * q ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    rw [Nat.sub_mul, one_mul]; omega
  have hcard_prim : Fintype.card (PrimitiveVec 𝒪 ϖ d n) =
      q ^ (n * (d + 1)) - q ^ ((n - 1) * (d + 1)) := by
    have hsplit := Fintype.card_subtype_compl
      (fun v : Fin (d + 1) → ModRing 𝒪 ϖ n ↦ IsPrimitiveMod 𝒪 ϖ n v)
    have hle := Fintype.card_subtype_le
      (fun v : Fin (d + 1) → ModRing 𝒪 ϖ n ↦ IsPrimitiveMod 𝒪 ϖ n v)
    have hnonprim : {v : Fin (d + 1) → ModRing 𝒪 ϖ n // ¬ IsPrimitiveMod 𝒪 ϖ n v} ≃
        (Fin (d + 1) → IsLocalRing.maximalIdeal (ModRing 𝒪 ϖ n)) :=
      ⟨fun v i ↦ ⟨v.1 i, (IsLocalRing.mem_maximalIdeal _).2 fun hi ↦
          v.2 ((isPrimitiveMod_iff_exists_isUnit 𝒪 ϖ n v.1).2 ⟨i, hi⟩)⟩,
       fun f ↦ ⟨fun i ↦ (f i).1, fun hv ↦ by
          obtain ⟨i, hi⟩ := (isPrimitiveMod_iff_exists_isUnit 𝒪 ϖ n _).1 hv
          exact (IsLocalRing.mem_maximalIdeal _).1 (f i).2 hi⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul, Fintype.card_congr hnonprim,
      Fintype.card_fun, Fintype.card_fin, hcard_max, ← pow_mul] at hsplit
    rw [Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul] at hle
    exact (Nat.sub_sub_self hle).symm.trans (congrArg (q ^ (n * (d + 1)) - ·) hsplit.symm)
  have hpos : 0 < (q - 1) * q ^ (n - 1) :=
    Nat.mul_pos (by omega) (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  apply Nat.eq_of_mul_eq_mul_right hpos
  rw [← hcard_units, ← hcard_mul, hcard_prim, hcard_units]
  have hpow_split : q ^ (n * (d + 1)) = q ^ ((n - 1) * (d + 1)) * q ^ (d + 1) := by
    rw [← pow_add]; congr 1
    calc n * (d + 1) = ((n - 1) + 1) * (d + 1) := by congr 1; omega
      _ = (n - 1) * (d + 1) + (d + 1) := by ring
  have hpow_d : q ^ ((n - 1) * (d + 1)) = q ^ ((n - 1) * d) * q ^ (n - 1) := by
    rw [← pow_add, mul_add_one]
  calc q ^ (n * (d + 1)) - q ^ ((n - 1) * (d + 1))
      = q ^ ((n - 1) * (d + 1)) * q ^ (d + 1) - q ^ ((n - 1) * (d + 1)) * 1 := by
        rw [hpow_split, mul_one]
    _ = q ^ ((n - 1) * (d + 1)) * (q ^ (d + 1) - 1) := (Nat.mul_sub _ _ _).symm
    _ = q ^ ((n - 1) * d) * q ^ (n - 1) * ((q - 1) * ∑ i ∈ Finset.range (d + 1), q ^ i) := by
        rw [hpow_d, Ntilde_mul_q_sub_one]
    _ = (∑ i ∈ Finset.range (d + 1), q ^ i) * q ^ ((n - 1) * d) * ((q - 1) * q ^ (n - 1)) := by
        ring

end FiniteHyperplanes

/-! ### 2. Zero-mass free modules and projective limit -/

noncomputable section ZeroMassModules

/-- Augmentation linear map `R[X] → R` sending a finitely supported function to the sum of its
coefficients. -/
def augmentationHom (R : Type*) [CommSemiring R] (X : Type*) : (X →₀ R) →ₗ[R] R :=
  Finsupp.linearCombination R (fun _ : X ↦ (1 : R))

/-- Unfolding equality for `augmentationHom`. -/
theorem augmentationHom_def (R : Type*) [CommSemiring R] (X : Type*) :
    augmentationHom R X = Finsupp.linearCombination R (fun _ : X ↦ (1 : R)) := by rfl

/-- Evaluation formula for `augmentationHom`. -/
@[simp]
theorem augmentationHom_apply (R : Type*) [CommSemiring R] (X : Type*) (f : X →₀ R) :
    augmentationHom R X f = f.sum (fun _ c ↦ c) := by
  simp [augmentationHom_def, Finsupp.linearCombination_apply]

/-- Value of `augmentationHom` on a Dirac basis element. -/
theorem augmentationHom_single (R : Type*) [CommSemiring R] (X : Type*) (x : X) (r : R) :
    augmentationHom R X (Finsupp.single x r) = r := by simp

/-- The zero-mass submodule `R[X]^0 = ker(augmentationHom R X) ⊆ R[X]`. -/
def ZeroMassModule (R : Type*) [CommRing R] (X : Type*) : Submodule R (X →₀ R) :=
  LinearMap.ker (augmentationHom R X)

/-- Unfolding equality for `ZeroMassModule`. -/
theorem zeroMassModule_def (R : Type*) [CommRing R] (X : Type*) :
    ZeroMassModule R X = LinearMap.ker (augmentationHom R X) := by rfl

/-- Membership characterization for `ZeroMassModule`. -/
@[simp]
theorem mem_zeroMassModule_iff {R : Type*} [CommRing R] {X : Type*} (f : X →₀ R) :
    f ∈ ZeroMassModule R X ↔ f.sum (fun _ c ↦ c) = 0 := by simp [zeroMassModule_def]

/-- Elementary zero-mass difference `δ_x - δ_y ∈ R[X]^0`. -/
def zeroMassDiff (R : Type*) [CommRing R] {X : Type*} (x y : X) : ZeroMassModule R X :=
  ⟨Finsupp.single x 1 - Finsupp.single y 1, by
    rw [zeroMassModule_def, LinearMap.mem_ker, map_sub, augmentationHom_single,
      augmentationHom_single, sub_self]⟩

/-- Underlying finitely supported function of `zeroMassDiff`. -/
@[simp]
theorem coe_zeroMassDiff (R : Type*) [CommRing R] {X : Type*} (x y : X) :
    (zeroMassDiff R x y : X →₀ R) = Finsupp.single x 1 - Finsupp.single y 1 := by rfl

/-- Functorial pushforward `R[X]^0 →ₗ[R] R[Y]^0` induced by a map `φ : X → Y`. -/
def zeroMassMap (R : Type*) [CommRing R] {X Y : Type*} (φ : X → Y) :
    ZeroMassModule R X →ₗ[R] ZeroMassModule R Y where
  toFun f := ⟨Finsupp.mapDomain φ f.1, by
    rw [mem_zeroMassModule_iff, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    exact (mem_zeroMassModule_iff f.1).1 f.2⟩
  map_add' _ _ := Subtype.ext Finsupp.mapDomain_add
  map_smul' r f := Subtype.ext (Finsupp.mapDomain_smul r f.1)

/-- Unfolding equality for `zeroMassMap`. -/
theorem zeroMassMap_def (R : Type*) [CommRing R] {X Y : Type*} (φ : X → Y)
    (f : ZeroMassModule R X) : (zeroMassMap R φ f : Y →₀ R) = Finsupp.mapDomain φ f.1 := by rfl

/-- Evaluation formula for `zeroMassMap`. -/
@[simp]
theorem coe_zeroMassMap (R : Type*) [CommRing R] {X Y : Type*} (φ : X → Y)
    (f : ZeroMassModule R X) : (zeroMassMap R φ f : Y →₀ R) = Finsupp.mapDomain φ f.1 := by rfl

/-- `zeroMassMap` preserves identity maps. -/
@[simp]
theorem zeroMassMap_id (R : Type*) [CommRing R] (X : Type*) (f : ZeroMassModule R X) :
    zeroMassMap R id f = f := Subtype.ext (by simp)

/-- `zeroMassMap` preserves composition. -/
theorem zeroMassMap_comp (R : Type*) [CommRing R] {X Y Z : Type*}
    (ψ : Y → Z) (φ : X → Y) (f : ZeroMassModule R X) :
    zeroMassMap R (ψ ∘ φ) f = zeroMassMap R ψ (zeroMassMap R φ f) :=
  Subtype.ext (by rw [coe_zeroMassMap, coe_zeroMassMap, coe_zeroMassMap, Finsupp.mapDomain_comp])

/-- Induced distributive left `G`-action on `ZeroMassModule R X` from a `G`-action on `X`. -/
instance instDistribMulActionZeroMassModule {G R X : Type*} [Monoid G] [CommRing R]
    [MulAction G X] : DistribMulAction G (ZeroMassModule R X) where
  smul g f := zeroMassMap R (g • ·) f
  one_smul f := Subtype.ext (by
    change Finsupp.mapDomain ((1 : G) • ·) f.1 = f.1
    simp [one_smul])
  mul_smul g₁ g₂ f := Subtype.ext (by
    change Finsupp.mapDomain ((g₁ * g₂) • ·) f.1 =
      Finsupp.mapDomain (g₁ • ·) (Finsupp.mapDomain (g₂ • ·) f.1)
    rw [← Finsupp.mapDomain_comp]; congr 1; ext x; exact mul_smul g₁ g₂ x)
  smul_zero g := map_zero (zeroMassMap R (g • ·))
  smul_add g f₁ f₂ := map_add (zeroMassMap R (g • ·)) f₁ f₂

/-- The `G`-action on `ZeroMassModule R X` commutes with `R`-scalar multiplication. -/
instance instSMulCommClassZeroMassModule {G R X : Type*} [Monoid G] [CommRing R]
    [MulAction G X] : SMulCommClass G R (ZeroMassModule R X) where
  smul_comm g r f := map_smul (zeroMassMap R (g • ·)) r f

/-- Underlying finitely supported function of `g • f` in `ZeroMassModule R X`. -/
@[simp]
theorem coe_smul_zeroMassModule {G R X : Type*} [Monoid G] [CommRing R] [MulAction G X]
    (g : G) (f : ZeroMassModule R X) :
    ((g • f : ZeroMassModule R X) : X →₀ R) = Finsupp.mapDomain (g • ·) f.1 := by rfl

/-- `G`-equivariant maps induce `G`-equivariant pushforwards on zero-mass modules. -/
theorem zeroMassMap_smul {G R X Y : Type*} [Monoid G] [CommRing R]
    [MulAction G X] [MulAction G Y] {φ : X → Y} (hφ : ∀ (g : G) (x : X), φ (g • x) = g • φ x)
    (g : G) (f : ZeroMassModule R X) : zeroMassMap R φ (g • f) = g • zeroMassMap R φ f := by
  apply Subtype.ext
  rw [coe_zeroMassMap, coe_smul_zeroMassModule g f,
    coe_smul_zeroMassModule g (zeroMassMap R φ f), coe_zeroMassMap,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; ext x; exact hφ g x

/-- Base change `R[X]^0 →+ S[X]^0` along a ring homomorphism `ψ : R →+* S`. -/
def zeroMassBaseChange {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S) (X : Type*) :
    ZeroMassModule R X →+ ZeroMassModule S X where
  toFun f := ⟨Finsupp.mapRange ψ (map_zero ψ) f.1, by
    rw [mem_zeroMassModule_iff, Finsupp.sum_mapRange_index (fun _ ↦ rfl),
      ← map_finsuppSum ψ, (mem_zeroMassModule_iff f.1).1 f.2, map_zero]⟩
  map_zero' := Subtype.ext (Finsupp.mapRange_zero (f := ψ) (hf := map_zero ψ))
  map_add' f g := Subtype.ext (Finsupp.mapRange_add (hf := map_zero ψ) (map_add ψ) f.1 g.1)

/-- Evaluation formula for `zeroMassBaseChange`. -/
@[simp]
theorem coe_zeroMassBaseChange {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (X : Type*) (f : ZeroMassModule R X) :
    (zeroMassBaseChange ψ X f : X →₀ S) = Finsupp.mapRange ψ (map_zero ψ) f.1 := by rfl

/-- Base change commutes with functorial pushforward on zero-mass modules. -/
theorem zeroMassMap_zeroMassBaseChange {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) {X Y : Type*} (φ : X → Y) (f : ZeroMassModule R X) :
    zeroMassMap S φ (zeroMassBaseChange ψ X f) = zeroMassBaseChange ψ Y (zeroMassMap R φ f) := by
  apply Subtype.ext
  rw [coe_zeroMassMap, coe_zeroMassBaseChange, coe_zeroMassBaseChange, coe_zeroMassMap]
  induction f.1 using Finsupp.induction_linear with
  | zero => simp
  | add g₁ g₂ ih₁ ih₂ =>
    rw [Finsupp.mapRange_add (map_add ψ), Finsupp.mapDomain_add, Finsupp.mapDomain_add,
      Finsupp.mapRange_add (map_add ψ), ih₁, ih₂]
  | single x r => simp [Finsupp.mapRange_single, Finsupp.mapDomain_single]

/-- The projective limit `R⟦ℋ⟧^0 = lim_← R[ℋ_n]^0` as an `R`-submodule of the product over `ℕ+`. -/
def ZeroMassInverseLimit (R : Type*) [CommRing R] (𝒪 : Type*) [CommRing 𝒪]
    (ϖ : 𝒪) (d : ℕ) :
    Submodule R (∀ n : ℕ+, ZeroMassModule R (ModHyperplane 𝒪 ϖ d n)) where
  carrier := {f | ∀ n : ℕ+,
    zeroMassMap R (ModHyperplane.projPNat 𝒪 ϖ d n) (f (n + 1)) = f n}
  add_mem' {f g} hf hg n := by
    change zeroMassMap R _ (f (n + 1) + g (n + 1)) = f n + g n
    rw [map_add, hf n, hg n]
  zero_mem' n := map_zero _
  smul_mem' r {f} hf n := by
    change zeroMassMap R _ (r • f (n + 1)) = r • f n
    rw [map_smul, hf n]

/-- Unfolding equality for `ZeroMassInverseLimit`. -/
theorem zeroMassInverseLimit_def (R : Type*) [CommRing R] (𝒪 : Type*) [CommRing 𝒪]
    (ϖ : 𝒪) (d : ℕ) :
    (ZeroMassInverseLimit R 𝒪 ϖ d :
        Set (∀ n : ℕ+, ZeroMassModule R (ModHyperplane 𝒪 ϖ d n))) =
      {f | ∀ n : ℕ+, zeroMassMap R (ModHyperplane.projPNat 𝒪 ϖ d n) (f (n + 1)) = f n} := by rfl

/-- Membership characterization for `ZeroMassInverseLimit`. -/
@[simp]
theorem mem_zeroMassInverseLimit_iff {R 𝒪 : Type*} [CommRing R] [CommRing 𝒪]
    {ϖ : 𝒪} {d : ℕ} (f : ∀ n : ℕ+, ZeroMassModule R (ModHyperplane 𝒪 ϖ d n)) :
    f ∈ ZeroMassInverseLimit R 𝒪 ϖ d ↔
      ∀ n : ℕ+, zeroMassMap R (ModHyperplane.projPNat 𝒪 ϖ d n) (f (n + 1)) = f n := Iff.rfl

/-- Left `GL_{d+1}(𝒪)`-action on `ZeroMassInverseLimit R 𝒪 ϖ d`. -/
instance instDistribMulActionGLZeroMassInverseLimit {R 𝒪 : Type*} [CommRing R] [CommRing 𝒪]
    {ϖ : 𝒪} {d : ℕ} :
    DistribMulAction (GL (Fin (d + 1)) 𝒪) (ZeroMassInverseLimit R 𝒪 ϖ d) where
  smul g f := ⟨fun n ↦ g • f.1 n, (mem_zeroMassInverseLimit_iff _).2 fun n ↦ by
    rw [zeroMassMap_smul (fun h x ↦ ModHyperplane.projPNat_smul 𝒪 ϖ n h x),
      (mem_zeroMassInverseLimit_iff f.1).1 f.2 n]⟩
  one_smul f := Subtype.ext (funext fun n ↦ one_smul _ (f.1 n))
  mul_smul g₁ g₂ f := Subtype.ext (funext fun n ↦ mul_smul g₁ g₂ (f.1 n))
  smul_zero g := Subtype.ext (funext fun _ ↦ smul_zero g)
  smul_add g f₁ f₂ := Subtype.ext (funext fun n ↦ smul_add g (f₁.1 n) (f₂.1 n))

/-- The `GL_{d+1}(𝒪)`-action on `ZeroMassInverseLimit` commutes with `R`-scalar multiplication. -/
instance instSMulCommClassGLZeroMassInverseLimit {R 𝒪 : Type*} [CommRing R] [CommRing 𝒪]
    {ϖ : 𝒪} {d : ℕ} :
    SMulCommClass (GL (Fin (d + 1)) 𝒪) R (ZeroMassInverseLimit R 𝒪 ϖ d) where
  smul_comm g r f := Subtype.ext (funext fun n ↦ smul_comm g r (f.1 n))

/-- Evaluation of the `GL_{d+1}(𝒪)`-action on `ZeroMassInverseLimit` at level `n : ℕ+`. -/
@[simp]
theorem coe_smul_zeroMassInverseLimit {R 𝒪 : Type*} [CommRing R] [CommRing 𝒪]
    {ϖ : 𝒪} {d : ℕ} (g : GL (Fin (d + 1)) 𝒪) (f : ZeroMassInverseLimit R 𝒪 ϖ d) (n : ℕ+) :
    (g • f).1 n = g • f.1 n := by rfl

/-- Ring-homomorphism base change `R⟦ℋ⟧^0 →+ S⟦ℋ⟧^0`. -/
def zeroMassInverseLimitMap {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪) (d : ℕ) :
    ZeroMassInverseLimit R 𝒪 ϖ d →+ ZeroMassInverseLimit S 𝒪 ϖ d where
  toFun f := ⟨fun n ↦ zeroMassBaseChange ψ _ (f.1 n), (mem_zeroMassInverseLimit_iff _).2 fun n ↦ by
    rw [zeroMassMap_zeroMassBaseChange, (mem_zeroMassInverseLimit_iff f.1).1 f.2 n]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero (zeroMassBaseChange ψ _))
  map_add' f g := Subtype.ext (funext fun n ↦ map_add (zeroMassBaseChange ψ _) (f.1 n) (g.1 n))

/-- Componentwise evaluation formula for `zeroMassInverseLimitMap`. -/
@[simp]
theorem zeroMassInverseLimitMap_apply {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪) (d : ℕ)
    (f : ZeroMassInverseLimit R 𝒪 ϖ d) (n : ℕ+) :
    (zeroMassInverseLimitMap ψ 𝒪 ϖ d f).1 n = zeroMassBaseChange ψ _ (f.1 n) := by rfl

/-- `zeroMassInverseLimitMap` is `GL_{d+1}(𝒪)`-equivariant. -/
theorem zeroMassInverseLimitMap_smul {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    (𝒪 : Type*) [CommRing 𝒪] (ϖ : 𝒪) (d : ℕ)
    (g : GL (Fin (d + 1)) 𝒪) (f : ZeroMassInverseLimit R 𝒪 ϖ d) :
    zeroMassInverseLimitMap ψ 𝒪 ϖ d (g • f) = g • zeroMassInverseLimitMap ψ 𝒪 ϖ d f := by
  apply Subtype.ext; funext n
  rw [zeroMassInverseLimitMap_apply, coe_smul_zeroMassInverseLimit,
    coe_smul_zeroMassInverseLimit, zeroMassInverseLimitMap_apply]
  exact (zeroMassMap_zeroMassBaseChange ψ (g • ·) (f.1 n)).symm

end ZeroMassModules

/-! ### 3. Drinfeld symmetric space points, admissible coverings, and reduction map -/

section DrinfeldPointsAndReduction

/-- The set `ℍ^d_K(C) ⊆ ℙ^d(C)` of points avoiding all `K`-rational hyperplanes. -/
def DrinfeldPointSet (K C : Type*) [Field K] [Field C] [Algebra K C] (d : ℕ) :
    Set (Projectivization C (Fin (d + 1) → C)) :=
  {z | ∀ a : Fin (d + 1) → K, a ≠ 0 → linearForm (algebraMap K C ∘ a) z.rep ≠ 0}

/-- Unfolding equality for `DrinfeldPointSet`. -/
theorem drinfeldPointSet_def (K C : Type*) [Field K] [Field C] [Algebra K C] (d : ℕ) :
    DrinfeldPointSet K C d =
      {z | ∀ a : Fin (d + 1) → K, a ≠ 0 → linearForm (algebraMap K C ∘ a) z.rep ≠ 0} := by rfl

/-- Membership characterization for `DrinfeldPointSet`. -/
@[simp]
theorem mem_drinfeldPointSet_iff {K C : Type*} [Field K] [Field C] [Algebra K C] {d : ℕ}
    (z : Projectivization C (Fin (d + 1) → C)) :
    z ∈ DrinfeldPointSet K C d ↔
      ∀ a : Fin (d + 1) → K, a ≠ 0 → linearForm (algebraMap K C ∘ a) z.rep ≠ 0 := Iff.rfl

/-- Representative-independent characterization of membership in `DrinfeldPointSet`. -/
theorem mem_drinfeldPointSet_mk_iff {K C : Type*} [Field K] [Field C] [Algebra K C] {d : ℕ}
    {v : Fin (d + 1) → C} (hv : v ≠ 0) :
    Projectivization.mk C v hv ∈ DrinfeldPointSet K C d ↔
      ∀ a : Fin (d + 1) → K, a ≠ 0 → linearForm (algebraMap K C ∘ a) v ≠ 0 := by
  have hmk := Projectivization.mk_rep (Projectivization.mk C v hv)
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff C _ _ _ _).1 hmk
  rw [mem_drinfeldPointSet_iff]
  refine ⟨fun h a ha h0 ↦ h a ha ?_, fun h a ha h0 ↦ ?_⟩
  · rw [← hc, Units.smul_def, linearForm_smul_right, h0, mul_zero]
  · rw [← hc, Units.smul_def, linearForm_smul_right] at h0
    exact (mul_eq_zero.1 h0).elim c.ne_zero (h a ha)

/-- The type `ℍ^d_K(C)` of `C`-valued points of the Drinfeld symmetric space. -/
abbrev DrinfeldPoint (K C : Type*) [Field K] [Field C] [Algebra K C] (d : ℕ) : Type _ :=
  DrinfeldPointSet K C d

/-- Any nonzero `K`-rational linear form is nonvanishing on a point of `ℍ^d_K(C)`. -/
theorem DrinfeldPoint.linearForm_ne_zero {K C : Type*} [Field K] [Field C] [Algebra K C]
    {d : ℕ} (z : DrinfeldPoint K C d) {a : Fin (d + 1) → K} (ha : a ≠ 0) :
    linearForm (algebraMap K C ∘ a) z.1.rep ≠ 0 := (mem_drinfeldPointSet_iff z.1).1 z.2 a ha

/-- Congruence modulo `ϖ^n` and norm-`1` scalars on `K^{d+1}`. -/
def ModCongruent (K : Type*) [NormedField K] (ϖ : K) {d : ℕ} (n : ℕ)
    (a b : Fin (d + 1) → K) : Prop :=
  ∃ u : K, ‖u‖ = 1 ∧ ∀ i : Fin (d + 1), ‖a i - u * b i‖ ≤ ‖ϖ‖ ^ n

/-- Unfolding equality for `ModCongruent`. -/
theorem modCongruent_def (K : Type*) [NormedField K] (ϖ : K) {d : ℕ} (n : ℕ)
    (a b : Fin (d + 1) → K) :
    ModCongruent K ϖ n a b =
      ∃ u : K, ‖u‖ = 1 ∧ ∀ i : Fin (d + 1), ‖a i - u * b i‖ ≤ ‖ϖ‖ ^ n := by rfl

/-- Characterization of `ModCongruent`. -/
@[simp]
theorem modCongruent_iff (K : Type*) [NormedField K] (ϖ : K) {d : ℕ} (n : ℕ)
    (a b : Fin (d + 1) → K) :
    ModCongruent K ϖ n a b ↔
      ∃ u : K, ‖u‖ = 1 ∧ ∀ i : Fin (d + 1), ‖a i - u * b i‖ ≤ ‖ϖ‖ ^ n := Iff.rfl

/-- The closed affinoid covering subset `Ū_n ⊆ ℙ^d(C)` for `n : ℕ`. -/
def closedAnnularSet (K C : Type*) [NormedField K] [NormedField C] [NormedAlgebra K C]
    (ϖ : K) (d n : ℕ) : Set (Projectivization C (Fin (d + 1) → C)) :=
  {z | ∀ a b : Fin (d + 1) → K, IsUnimodular K a → IsUnimodular K b →
    ¬ ModCongruent K ϖ (n + 1) a b →
    ‖ϖ‖ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ ≤
      ‖linearForm (algebraMap K C ∘ a) z.rep‖ ∧
    ‖linearForm (algebraMap K C ∘ a) z.rep‖ ≤
      ‖ϖ‖⁻¹ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖}

/-- Unfolding equality for `closedAnnularSet`. -/
theorem closedAnnularSet_def (K C : Type*) [NormedField K] [NormedField C] [NormedAlgebra K C]
    (ϖ : K) (d n : ℕ) :
    closedAnnularSet K C ϖ d n =
      {z | ∀ a b : Fin (d + 1) → K, IsUnimodular K a → IsUnimodular K b →
        ¬ ModCongruent K ϖ (n + 1) a b →
        ‖ϖ‖ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ ≤
          ‖linearForm (algebraMap K C ∘ a) z.rep‖ ∧
        ‖linearForm (algebraMap K C ∘ a) z.rep‖ ≤
          ‖ϖ‖⁻¹ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖} := by rfl

/-- Membership characterization for `closedAnnularSet`. -/
@[simp]
theorem mem_closedAnnularSet_iff {K C : Type*} [NormedField K] [NormedField C]
    [NormedAlgebra K C] {ϖ : K} {d n : ℕ} (z : Projectivization C (Fin (d + 1) → C)) :
    z ∈ closedAnnularSet K C ϖ d n ↔
      ∀ a b : Fin (d + 1) → K, IsUnimodular K a → IsUnimodular K b →
        ¬ ModCongruent K ϖ (n + 1) a b →
        ‖ϖ‖ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ ≤
          ‖linearForm (algebraMap K C ∘ a) z.rep‖ ∧
        ‖linearForm (algebraMap K C ∘ a) z.rep‖ ≤
          ‖ϖ‖⁻¹ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ := Iff.rfl

/-- The open Stein covering subset `Ů_n ⊆ ℙ^d(C)` for `n : ℕ` (intended for `n ≥ 1`). -/
def openAnnularSet (K C : Type*) [NormedField K] [NormedField C] [NormedAlgebra K C]
    (ϖ : K) (d n : ℕ) : Set (Projectivization C (Fin (d + 1) → C)) :=
  {z | ∀ a b : Fin (d + 1) → K, IsUnimodular K a → IsUnimodular K b →
    ¬ ModCongruent K ϖ n a b →
    ‖ϖ‖ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ <
      ‖linearForm (algebraMap K C ∘ a) z.rep‖ ∧
    ‖linearForm (algebraMap K C ∘ a) z.rep‖ <
      ‖ϖ‖⁻¹ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖}

/-- Unfolding equality for `openAnnularSet`. -/
theorem openAnnularSet_def (K C : Type*) [NormedField K] [NormedField C] [NormedAlgebra K C]
    (ϖ : K) (d n : ℕ) :
    openAnnularSet K C ϖ d n =
      {z | ∀ a b : Fin (d + 1) → K, IsUnimodular K a → IsUnimodular K b →
        ¬ ModCongruent K ϖ n a b →
        ‖ϖ‖ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ <
          ‖linearForm (algebraMap K C ∘ a) z.rep‖ ∧
        ‖linearForm (algebraMap K C ∘ a) z.rep‖ <
          ‖ϖ‖⁻¹ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖} := by rfl

/-- Membership characterization for `openAnnularSet`. -/
@[simp]
theorem mem_openAnnularSet_iff {K C : Type*} [NormedField K] [NormedField C]
    [NormedAlgebra K C] {ϖ : K} {d n : ℕ} (z : Projectivization C (Fin (d + 1) → C)) :
    z ∈ openAnnularSet K C ϖ d n ↔
      ∀ a b : Fin (d + 1) → K, IsUnimodular K a → IsUnimodular K b →
        ¬ ModCongruent K ϖ n a b →
        ‖ϖ‖ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ <
          ‖linearForm (algebraMap K C ∘ a) z.rep‖ ∧
        ‖linearForm (algebraMap K C ∘ a) z.rep‖ <
          ‖ϖ‖⁻¹ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ := Iff.rfl

private theorem isUnimodular_single_add_single {K : Type*} [NormedField K] {d : ℕ}
    {i j : Fin (d + 1)} (hij : i ≠ j) :
    IsUnimodular K (Pi.single i (1 : K) + Pi.single j (1 : K)) := by
  classical
  let b : Fin (d + 1) → K := Pi.single i (1 : K) + Pi.single j (1 : K)
  rw [isUnimodular_iff]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
  · calc (1 : ℝ) = ‖b i‖ := by simp [b, hij]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ ‖b k‖) :=
        Finset.le_sup' (fun k ↦ ‖b k‖) (Finset.mem_univ i)

/-- Every point in `Ū_n` avoids all `K`-rational hyperplanes, i.e., `Ū_n ⊆ ℍ^d_K(C)`. -/
theorem closedAnnularSet_subset_drinfeldPointSet {K C : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedField C] [NormedAlgebra K C] {ϖ : K}
    (hϖ_pos : 0 < ‖ϖ‖) (hϖ_lt : ‖ϖ‖ < 1) (d n : ℕ) :
    closedAnnularSet K C ϖ d n ⊆ DrinfeldPointSet K C d := by
  classical
  intro z hz a ha h0
  obtain ⟨c, _, hca⟩ := exists_smul_isUnimodular ha
  set a' := c • a
  have h0' : linearForm (algebraMap K C ∘ a') z.rep = 0 := by
    have hcomp : algebraMap K C ∘ a' = algebraMap K C c • (algebraMap K C ∘ a) := by
      ext i; simp [a']
    rw [hcomp, linearForm_smul_left, h0, mul_zero]
  have ⟨i, hi⟩ : ∃ i : Fin (d + 1), z.rep i ≠ 0 := by
    by_contra h; push Not at h; exact Projectivization.rep_ne_zero z (funext h)
  have hpow_lt : ‖ϖ‖ ^ (n + 1) < 1 := pow_lt_one₀ hϖ_pos.le hϖ_lt (Nat.succ_ne_zero n)
  have hpow_pos : 0 < ‖ϖ‖ ^ n := pow_pos hϖ_pos n
  by_cases hcong : ModCongruent K ϖ (n + 1) a' (Pi.single i (1 : K))
  · rcases hcong with ⟨u, hu, hbound⟩
    by_cases hd : d = 0
    · subst hd; have hi0 : i = 0 := Fin.eq_zero i; subst hi0
      have ha'0 : a' 0 ≠ 0 := fun hzero ↦ by
        have hau : ‖a' 0 - u‖ ≤ ‖ϖ‖ ^ (n + 1) := by simpa using hbound 0
        rw [hzero, zero_sub, norm_neg, hu] at hau; exact not_le.2 hpow_lt hau
      have hlin : linearForm (algebraMap K C ∘ a') z.rep = algebraMap K C (a' 0) * z.rep 0 := by
        simp [linearForm_def]
      rw [hlin] at h0'
      exact (mul_eq_zero.1 h0').elim (fun h ↦ ha'0 ((map_eq_zero _).1 h)) hi
    · obtain ⟨j, hji⟩ : ∃ j : Fin (d + 1), j ≠ i := by
        by_cases hi0 : i = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val (hi0 ▸ h)) (by simp)⟩
        · exact ⟨0, Ne.symm hi0⟩
      by_cases hzj : z.rep j = 0
      · let b : Fin (d + 1) → K := Pi.single i 1 + Pi.single j 1
        have hnotcong : ¬ ModCongruent K ϖ (n + 1) a' b := by
          rintro ⟨v, hv, hvb⟩
          have h1 : ‖a' j‖ ≤ ‖ϖ‖ ^ (n + 1) := by simpa [hji] using hbound j
          have h2 : ‖a' j - v‖ ≤ ‖ϖ‖ ^ (n + 1) := by simpa [b, hji, hji.symm] using hvb j
          have h3 : ‖v‖ ≤ ‖ϖ‖ ^ (n + 1) := by
            rw [show v = a' j + -(a' j - v) by ring]
            exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
              (max_le h1 (by rwa [norm_neg]))
          exact not_le.2 hpow_lt (hv ▸ h3)
        have hineq := (hz a' b hca (isUnimodular_single_add_single hji.symm) hnotcong).1
        have hcomp : algebraMap K C ∘ b = Pi.single i (1 : C) + Pi.single j (1 : C) := by
          ext k; by_cases hki : k = i <;> by_cases hkj : k = j <;>
            simp [b, hki, hkj, hji, hji.symm]
        rw [h0', hcomp, linearForm_add_left, linearForm_single_left, linearForm_single_left,
          hzj, add_zero, norm_zero] at hineq
        exact not_lt.2 hineq (mul_pos hpow_pos (norm_pos_iff.2 hi))
      · have hnotcong : ¬ ModCongruent K ϖ (n + 1) a' (Pi.single j (1 : K)) := by
          rintro ⟨v, _, hvb⟩
          have h1 : ‖a' i‖ ≤ ‖ϖ‖ ^ (n + 1) := by simpa [hji.symm] using hvb i
          have h2 : ‖a' i - u‖ ≤ ‖ϖ‖ ^ (n + 1) := by simpa using hbound i
          have h3 : ‖u‖ ≤ ‖ϖ‖ ^ (n + 1) := by
            rw [show u = a' i + -(a' i - u) by ring]
            exact le_trans (IsUltrametricDist.norm_add_le_max _ _)
              (max_le h1 (by rwa [norm_neg]))
          exact not_le.2 hpow_lt (hu ▸ h3)
        have hineq := (hz a' (Pi.single j 1) hca (isUnimodular_single K j) hnotcong).1
        have hcomp : algebraMap K C ∘ Pi.single j (1 : K) = Pi.single j (1 : C) := by
          ext k; by_cases hkj : k = j <;> simp [hkj]
        rw [h0', hcomp, linearForm_single_left, norm_zero] at hineq
        exact not_lt.2 hineq (mul_pos hpow_pos (norm_pos_iff.2 hzj))
  · have hineq := (hz a' (Pi.single i 1) hca (isUnimodular_single K i) hcong).1
    have hcomp : algebraMap K C ∘ Pi.single i (1 : K) = Pi.single i (1 : C) := by
      ext k; by_cases hki : k = i <;> simp [hki]
    rw [h0', hcomp, linearForm_single_left, norm_zero] at hineq
    exact not_lt.2 hineq (mul_pos hpow_pos (norm_pos_iff.2 hi))

/-- Cofinal inclusion `Ū_n ⊆ Ů_{n+1}` between the closed and open admissible coverings. -/
theorem closedAnnularSet_subset_openAnnularSet_succ {K C : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedField C] [NormedAlgebra K C] {ϖ : K}
    (hϖ_pos : 0 < ‖ϖ‖) (hϖ_lt : ‖ϖ‖ < 1) (d n : ℕ) :
    closedAnnularSet K C ϖ d n ⊆ openAnnularSet K C ϖ d (n + 1) := by
  intro z hz a b ha hb hnc
  have hlb_pos : 0 < ‖linearForm (algebraMap K C ∘ b) z.rep‖ :=
    norm_pos_iff.2 ((closedAnnularSet_subset_drinfeldPointSet hϖ_pos hϖ_lt d n hz) b hb.ne_zero)
  obtain ⟨hlo, hhi⟩ := hz a b ha hb hnc
  refine ⟨?_, ?_⟩
  · calc ‖ϖ‖ ^ (n + 1) * ‖linearForm (algebraMap K C ∘ b) z.rep‖
        = (‖ϖ‖ ^ n * ‖ϖ‖) * ‖linearForm (algebraMap K C ∘ b) z.rep‖ := by rw [pow_succ]
      _ < ‖ϖ‖ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ := by
        gcongr; exact mul_lt_of_lt_one_right (pow_pos hϖ_pos n) hϖ_lt
      _ ≤ ‖linearForm (algebraMap K C ∘ a) z.rep‖ := hlo
  · calc ‖linearForm (algebraMap K C ∘ a) z.rep‖
        ≤ ‖ϖ‖⁻¹ ^ n * ‖linearForm (algebraMap K C ∘ b) z.rep‖ := hhi
      _ < (‖ϖ‖⁻¹ ^ n * ‖ϖ‖⁻¹) * ‖linearForm (algebraMap K C ∘ b) z.rep‖ := by
        gcongr; exact lt_mul_of_one_lt_right (pow_pos (inv_pos.2 hϖ_pos) n)
          ((one_lt_inv₀ hϖ_pos).2 hϖ_lt)
      _ = ‖ϖ‖⁻¹ ^ (n + 1) * ‖linearForm (algebraMap K C ∘ b) z.rep‖ := by rw [pow_succ]

/-- The ultrametric norm on `K^{d+1}` induced by a representative `v ∈ C^{d+1}` avoiding all
`K`-rational hyperplanes. -/
def reductionNormOfVec {K C : Type*} [NormedField K] [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] {d : ℕ} (v : Fin (d + 1) → C)
    (hv : ∀ a : Fin (d + 1) → K, a ≠ 0 → linearForm (algebraMap K C ∘ a) v ≠ 0) :
    BruhatTits.UltrametricNorm K (d + 1) where
  toFun a := ‖linearForm (algebraMap K C ∘ a) v‖
  map_zero' := by
    have h0 : algebraMap K C ∘ (0 : Fin (d + 1) → K) = 0 := by ext i; simp
    rw [h0, linearForm_zero_left, norm_zero]
  eq_zero_iff' a := by
    rw [norm_eq_zero]
    exact ⟨fun h ↦ by_contra fun ha ↦ hv a ha h, fun h ↦ by
      subst h; have h0 : algebraMap K C ∘ (0 : Fin (d + 1) → K) = 0 := by ext i; simp
      rw [h0, linearForm_zero_left]⟩
  map_smul' c a := by
    have hcomp : algebraMap K C ∘ (c • a) = algebraMap K C c • (algebraMap K C ∘ a) := by
      ext i; simp
    rw [hcomp, linearForm_smul_left, norm_mul, norm_algebraMap']
  map_add_le_max' a b := by
    have hcomp : algebraMap K C ∘ (a + b) = (algebraMap K C ∘ a) + (algebraMap K C ∘ b) := by
      ext i; simp
    rw [hcomp, linearForm_add_left]
    exact IsUltrametricDist.norm_add_le_max _ _

/-- Evaluation formula for `reductionNormOfVec`. -/
@[simp]
theorem reductionNormOfVec_apply {K C : Type*} [NormedField K] [NormedField C]
    [NormedAlgebra K C] [IsUltrametricDist C] {d : ℕ} (v : Fin (d + 1) → C)
    (hv : ∀ a : Fin (d + 1) → K, a ≠ 0 → linearForm (algebraMap K C ∘ a) v ≠ 0)
    (a : Fin (d + 1) → K) :
    reductionNormOfVec v hv a = ‖linearForm (algebraMap K C ∘ a) v‖ := by rfl

/-- The ultrametric norm on `K^{d+1}` associated to a point `z ∈ ℍ^d_K(C)`. -/
noncomputable def reductionNorm {K C : Type*} [NormedField K] [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] {d : ℕ} (z : DrinfeldPoint K C d) :
    BruhatTits.UltrametricNorm K (d + 1) :=
  reductionNormOfVec z.1.rep fun _ ha ↦ z.linearForm_ne_zero ha

/-- Unfolding equality for `reductionNorm`. -/
theorem reductionNorm_def {K C : Type*} [NormedField K] [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] {d : ℕ} (z : DrinfeldPoint K C d) :
    reductionNorm z = reductionNormOfVec z.1.rep fun _ ha ↦ z.linearForm_ne_zero ha := by rfl

/-- Evaluation formula for `reductionNorm`. -/
@[simp]
theorem reductionNorm_apply {K C : Type*} [NormedField K] [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] {d : ℕ} (z : DrinfeldPoint K C d) (a : Fin (d + 1) → K) :
    reductionNorm z a = ‖linearForm (algebraMap K C ∘ a) z.1.rep‖ := by rfl

/-- The reduction map `τ : ℍ^d_K(C) → BruhatTits.NormClass K (d + 1)` to the Goldman–Iwahori
realization of the Bruhat–Tits building. -/
noncomputable def reductionMap {K C : Type*} [NormedField K] [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] {d : ℕ} (z : DrinfeldPoint K C d) :
    BruhatTits.NormClass K (d + 1) :=
  BruhatTits.NormClass.mk (reductionNorm z)

/-- Unfolding equality for `reductionMap`. -/
theorem reductionMap_def {K C : Type*} [NormedField K] [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] {d : ℕ} (z : DrinfeldPoint K C d) :
    reductionMap z = BruhatTits.NormClass.mk (reductionNorm z) := by rfl

/-- Representative independence of the reduction map `τ`. -/
theorem reductionMap_mk_eq {K C : Type*} [NormedField K] [NormedField C] [NormedAlgebra K C]
    [IsUltrametricDist C] {d : ℕ} {v : Fin (d + 1) → C} (hv : v ≠ 0)
    (hvD : ∀ a : Fin (d + 1) → K, a ≠ 0 → linearForm (algebraMap K C ∘ a) v ≠ 0) :
    reductionMap ⟨Projectivization.mk C v hv, (mem_drinfeldPointSet_mk_iff hv).2 hvD⟩ =
      BruhatTits.NormClass.mk (reductionNormOfVec v hvD) := by
  rw [reductionMap_def, BruhatTits.NormClass.mk_eq_mk_iff, BruhatTits.normHomothetic_iff]
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff C _ _ _ _).1
    (Projectivization.mk_rep (Projectivization.mk C v hv))
  refine ⟨‖(c : C)‖⁻¹, inv_pos.2 (norm_pos_iff.2 c.ne_zero), fun a ↦ ?_⟩
  simp only [reductionNorm_apply, reductionNormOfVec_apply]
  rw [← hc, Units.smul_def, linearForm_smul_right, norm_mul, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 c.ne_zero), one_mul]

end DrinfeldPointsAndReduction

/-! ### 4. Simplex coordinate algebras and formal models -/

noncomputable section SimplexAlgebras

variable (𝒪 : Type u) [CommRing 𝒪] (ϖ : 𝒪) (d k : ℕ)
variable (jump : Fin (k + 1) → Fin (d + 1)) (Pσ : MvPolynomial (Fin (d + 1)) 𝒪)

/-- The simplex relation polynomial `∏_{i=0}^k X_{d_i} - ϖ ∈ 𝒪[X_0, ..., X_d]`. -/
def simplexRelPoly : MvPolynomial (Fin (d + 1)) 𝒪 :=
  (∏ i : Fin (k + 1), MvPolynomial.X (jump i)) - MvPolynomial.C ϖ

/-- Unfolding equality for `simplexRelPoly`. -/
theorem simplexRelPoly_def :
    simplexRelPoly 𝒪 ϖ d k jump =
      (∏ i : Fin (k + 1), MvPolynomial.X (jump i)) - MvPolynomial.C ϖ := by rfl

/-- The quotient ring `𝒪[X_0, ..., X_d] / (∏ X_{d_i} - ϖ)`. -/
abbrev SimplexQuotRing : Type u :=
  MvPolynomial (Fin (d + 1)) 𝒪 ⧸ Ideal.span {simplexRelPoly 𝒪 ϖ d k jump}

/-- The localized algebraic coordinate ring `𝒪[X_0, ..., X_d, 1/P_σ] / (∏ X_{d_i} - ϖ)`. -/
abbrev SimplexAlgebraicRing : Type u :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {simplexRelPoly 𝒪 ϖ d k jump}) Pσ)

/-- The `ϖ`-adic completion `Â_σ` of `SimplexAlgebraicRing`. -/
abbrev SimplexFormalRing : Type u :=
  AdicCompletion
    (Ideal.span {algebraMap 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) ϖ})
    (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)

/-- The special-fiber coordinate ring `Ā_σ = Â_σ / (ϖ)`. -/
abbrev SimplexSpecialRing : Type u :=
  SimplexFormalRing 𝒪 ϖ d k jump Pσ ⧸
    Ideal.span {algebraMap 𝒪 (SimplexFormalRing 𝒪 ϖ d k jump Pσ) ϖ}

/-- The generic-fiber coordinate ring `A_σ = Â_σ[1/ϖ]`. -/
abbrev SimplexGenericRing : Type u :=
  Localization.Away (algebraMap 𝒪 (SimplexFormalRing 𝒪 ϖ d k jump Pσ) ϖ)

/-- Canonical `𝒪`-algebra homomorphism `𝒪[X_0, ..., X_d] → SimplexAlgebraicRing`. -/
def simplexPolyHom :
    MvPolynomial (Fin (d + 1)) 𝒪 →ₐ[𝒪] SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ :=
  (IsScalarTower.toAlgHom 𝒪 (SimplexQuotRing 𝒪 ϖ d k jump)
    (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)).comp
    (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {simplexRelPoly 𝒪 ϖ d k jump}))

/-- Unfolding equality for `simplexPolyHom`. -/
theorem simplexPolyHom_def :
    simplexPolyHom 𝒪 ϖ d k jump Pσ =
      (IsScalarTower.toAlgHom 𝒪 (SimplexQuotRing 𝒪 ϖ d k jump)
        (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)).comp
        (Ideal.Quotient.mkₐ 𝒪 (Ideal.span {simplexRelPoly 𝒪 ϖ d k jump})) := by rfl

/-- Coordinate generator `X_j` in `SimplexAlgebraicRing`. -/
def simplexCoordX (j : Fin (d + 1)) : SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ :=
  simplexPolyHom 𝒪 ϖ d k jump Pσ (MvPolynomial.X j)

/-- Unfolding equality for `simplexCoordX`. -/
theorem simplexCoordX_def (j : Fin (d + 1)) :
    simplexCoordX 𝒪 ϖ d k jump Pσ j = simplexPolyHom 𝒪 ϖ d k jump Pσ (MvPolynomial.X j) := by rfl

/-- Coordinate generator `X_j` in `SimplexFormalRing`. -/
def simplexFormalCoordX (j : Fin (d + 1)) : SimplexFormalRing 𝒪 ϖ d k jump Pσ :=
  algebraMap (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
    (SimplexFormalRing 𝒪 ϖ d k jump Pσ) (simplexCoordX 𝒪 ϖ d k jump Pσ j)

/-- Unfolding equality for `simplexFormalCoordX`. -/
theorem simplexFormalCoordX_def (j : Fin (d + 1)) :
    simplexFormalCoordX 𝒪 ϖ d k jump Pσ j =
      algebraMap (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
        (SimplexFormalRing 𝒪 ϖ d k jump Pσ) (simplexCoordX 𝒪 ϖ d k jump Pσ j) := by rfl

/-- Evaluating a polynomial at `simplexCoordX` coincides with `simplexPolyHom`. -/
theorem aeval_simplexCoordX (f : MvPolynomial (Fin (d + 1)) 𝒪) :
    MvPolynomial.aeval (simplexCoordX 𝒪 ϖ d k jump Pσ) f =
      simplexPolyHom 𝒪 ϖ d k jump Pσ f := by
  have heq : MvPolynomial.aeval (simplexCoordX 𝒪 ϖ d k jump Pσ) =
      simplexPolyHom 𝒪 ϖ d k jump Pσ :=
    MvPolynomial.algHom_ext fun j ↦ by simp [simplexCoordX_def]
  exact AlgHom.congr_fun heq f

/-- The simplex relation `∏_i X_{d_i} = ϖ` holds in `SimplexAlgebraicRing`. -/
theorem prod_simplexCoordX_eq_varpi :
    ∏ i : Fin (k + 1), simplexCoordX 𝒪 ϖ d k jump Pσ (jump i) =
      algebraMap 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) ϖ := by
  have hq : Ideal.Quotient.mk (Ideal.span {simplexRelPoly 𝒪 ϖ d k jump})
      (simplexRelPoly 𝒪 ϖ d k jump) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span rfl)
  have hrel : simplexPolyHom 𝒪 ϖ d k jump Pσ
      ((∏ i : Fin (k + 1), MvPolynomial.X (jump i)) - MvPolynomial.C ϖ) = 0 := by
    change (IsScalarTower.toAlgHom 𝒪 (SimplexQuotRing 𝒪 ϖ d k jump)
      (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ))
      (Ideal.Quotient.mk (Ideal.span {simplexRelPoly 𝒪 ϖ d k jump})
        (simplexRelPoly 𝒪 ϖ d k jump)) = 0
    rw [hq, map_zero]
  rw [map_sub, map_prod] at hrel
  have hC : simplexPolyHom 𝒪 ϖ d k jump Pσ (MvPolynomial.C ϖ) =
      algebraMap 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) ϖ := by
    rw [← MvPolynomial.algebraMap_eq]
    exact (simplexPolyHom 𝒪 ϖ d k jump Pσ).commutes ϖ
  rw [hC, sub_eq_zero] at hrel
  simpa [simplexCoordX_def] using hrel

/-- The simplex relation `∏_i X_{d_i} = ϖ` holds in `SimplexFormalRing`. -/
theorem prod_simplexFormalCoordX_eq_varpi :
    ∏ i : Fin (k + 1), simplexFormalCoordX 𝒪 ϖ d k jump Pσ (jump i) =
      algebraMap 𝒪 (SimplexFormalRing 𝒪 ϖ d k jump Pσ) ϖ := by
  have h := congrArg
    (algebraMap (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) (SimplexFormalRing 𝒪 ϖ d k jump Pσ))
    (prod_simplexCoordX_eq_varpi 𝒪 ϖ d k jump Pσ)
  simpa [simplexFormalCoordX_def, map_prod,
    ← IsScalarTower.algebraMap_apply 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)] using h

/-- The denominator polynomial `P_σ` becomes a unit in `SimplexAlgebraicRing`. -/
theorem isUnit_simplexProdPoly :
    IsUnit (MvPolynomial.aeval (simplexCoordX 𝒪 ϖ d k jump Pσ) Pσ) := by
  rw [aeval_simplexCoordX, simplexPolyHom_def, AlgHom.comp_apply]
  exact IsLocalization.Away.algebraMap_isUnit
    (Ideal.Quotient.mk (Ideal.span {simplexRelPoly 𝒪 ϖ d k jump}) Pσ)

/-- The denominator polynomial `P_σ` becomes a unit in `SimplexFormalRing`. -/
theorem isUnit_simplexFormalProdPoly :
    IsUnit (MvPolynomial.aeval (simplexFormalCoordX 𝒪 ϖ d k jump Pσ) Pσ) := by
  have heq : MvPolynomial.aeval (simplexFormalCoordX 𝒪 ϖ d k jump Pσ) =
      (IsScalarTower.toAlgHom 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
        (SimplexFormalRing 𝒪 ϖ d k jump Pσ)).comp
        (MvPolynomial.aeval (simplexCoordX 𝒪 ϖ d k jump Pσ)) :=
    MvPolynomial.algHom_ext fun j ↦ by simp [simplexFormalCoordX_def]
  have hcomp := AlgHom.congr_fun heq Pσ
  rw [hcomp]
  exact (isUnit_simplexProdPoly 𝒪 ϖ d k jump Pσ).map
    (IsScalarTower.toAlgHom 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
      (SimplexFormalRing 𝒪 ϖ d k jump Pσ)).toRingHom

/-- The affine formal scheme `Spf(Â_σ)` attached to a simplex coordinate algebra. -/
def simplexFormalModel : AlgebraicGeometry.FormalScheme.{u} :=
  let I : Ideal (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) :=
    Ideal.span {algebraMap 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) ϖ}
  let _ : WithIdeal (SimplexFormalRing 𝒪 ϖ d k jump Pσ) :=
    ⟨I.map (algebraMap (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
      (SimplexFormalRing 𝒪 ϖ d k jump Pσ))⟩
  let _ : TauCeti.IsAdicRing (SimplexFormalRing 𝒪 ϖ d k jump Pσ) :=
    ⟨⟨I.map (algebraMap (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
        (SimplexFormalRing 𝒪 ϖ d k jump Pσ)),
      Ideal.FG.map (Submodule.fg_span_singleton _) _, rfl,
      (IsAdicComplete.map_algebraMap_iff I (SimplexFormalRing 𝒪 ϖ d k jump Pσ)).mpr
        (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))⟩⟩
  PaperLib.AlgebraicGeometry.FormalScheme.spfObj (SimplexFormalRing 𝒪 ϖ d k jump Pσ)

/-- Unfolding equality for `simplexFormalModel`. -/
theorem simplexFormalModel_def :
    simplexFormalModel 𝒪 ϖ d k jump Pσ =
      (let I : Ideal (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) :=
        Ideal.span {algebraMap 𝒪 (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ) ϖ}
      let _ : WithIdeal (SimplexFormalRing 𝒪 ϖ d k jump Pσ) :=
        ⟨I.map (algebraMap (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
          (SimplexFormalRing 𝒪 ϖ d k jump Pσ))⟩
      let _ : TauCeti.IsAdicRing (SimplexFormalRing 𝒪 ϖ d k jump Pσ) :=
        ⟨⟨I.map (algebraMap (SimplexAlgebraicRing 𝒪 ϖ d k jump Pσ)
            (SimplexFormalRing 𝒪 ϖ d k jump Pσ)),
          Ideal.FG.map (Submodule.fg_span_singleton _) _, rfl,
          (IsAdicComplete.map_algebraMap_iff I (SimplexFormalRing 𝒪 ϖ d k jump Pσ)).mpr
            (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))⟩⟩
      PaperLib.AlgebraicGeometry.FormalScheme.spfObj (SimplexFormalRing 𝒪 ϖ d k jump Pσ)) := by rfl

/-- The affine special fiber `Spec(Ā_σ)` of the simplex formal model. -/
def simplexSpecialScheme : AlgebraicGeometry.Scheme.{u} :=
  PaperLib.AlgebraicGeometry.FormalScheme.affineSpecialFiber (SimplexFormalRing 𝒪 ϖ d k jump Pσ)
    (Ideal.span {algebraMap 𝒪 (SimplexFormalRing 𝒪 ϖ d k jump Pσ) ϖ})

/-- Unfolding equality for `simplexSpecialScheme`. -/
theorem simplexSpecialScheme_def :
    simplexSpecialScheme 𝒪 ϖ d k jump Pσ =
      PaperLib.AlgebraicGeometry.FormalScheme.affineSpecialFiber
        (SimplexFormalRing 𝒪 ϖ d k jump Pσ)
        (Ideal.span {algebraMap 𝒪 (SimplexFormalRing 𝒪 ϖ d k jump Pσ) ϖ}) := by rfl

end SimplexAlgebras

noncomputable section SimplexPolynomials

/-- Vertex hyperplane polynomial `P_a = ∑_j a_j X_j ∈ 𝒪[X_0, ..., X_d]`. -/
def vertexHyperplanePoly (𝒪 : Type*) [CommRing 𝒪] {d : ℕ}
    (a : Fin (d + 1) → 𝒪) : MvPolynomial (Fin (d + 1)) 𝒪 :=
  ∑ j : Fin (d + 1), MvPolynomial.C (a j) * MvPolynomial.X j

/-- Unfolding equality for `vertexHyperplanePoly`. -/
theorem vertexHyperplanePoly_def (𝒪 : Type*) [CommRing 𝒪] {d : ℕ} (a : Fin (d + 1) → 𝒪) :
    vertexHyperplanePoly 𝒪 a = ∑ j : Fin (d + 1), MvPolynomial.C (a j) * MvPolynomial.X j := by
  rfl

/-- Evaluation of `vertexHyperplanePoly` recovers `linearForm`. -/
@[simp]
theorem aeval_vertexHyperplanePoly {𝒪 A : Type*} [CommRing 𝒪] [CommRing A] [Algebra 𝒪 A]
    {d : ℕ} (a : Fin (d + 1) → 𝒪) (x : Fin (d + 1) → A) :
    MvPolynomial.aeval x (vertexHyperplanePoly 𝒪 a) = linearForm (algebraMap 𝒪 A ∘ a) x := by
  simp [vertexHyperplanePoly_def, linearForm_def, map_sum, map_mul]

/-- Maximal-simplex hyperplane polynomial
`P_a = 1 + ∑_{j=1}^d a_{i-j} ∏_{m=1}^j X_{i-m}` indexed cyclically by `ZMod (d + 1)`. -/
def maximalSimplexPoly (𝒪 : Type*) [CommRing 𝒪] {d : ℕ}
    (i : ZMod (d + 1)) (a : ZMod (d + 1) → 𝒪) : MvPolynomial (ZMod (d + 1)) 𝒪 :=
  1 + ∑ j ∈ Finset.Icc 1 d,
    MvPolynomial.C (a (i - (j : ZMod (d + 1)))) *
      ∏ m ∈ Finset.Icc 1 j, MvPolynomial.X (i - (m : ZMod (d + 1)))

/-- Unfolding equality for `maximalSimplexPoly`. -/
theorem maximalSimplexPoly_def (𝒪 : Type*) [CommRing 𝒪] {d : ℕ}
    (i : ZMod (d + 1)) (a : ZMod (d + 1) → 𝒪) :
    maximalSimplexPoly 𝒪 i a =
      1 + ∑ j ∈ Finset.Icc 1 d,
        MvPolynomial.C (a (i - (j : ZMod (d + 1)))) *
          ∏ m ∈ Finset.Icc 1 j, MvPolynomial.X (i - (m : ZMod (d + 1))) := by rfl

/-- Evaluation formula for `maximalSimplexPoly`. -/
@[simp]
theorem aeval_maximalSimplexPoly {𝒪 A : Type*} [CommRing 𝒪] [CommRing A] [Algebra 𝒪 A]
    {d : ℕ} (i : ZMod (d + 1)) (a : ZMod (d + 1) → 𝒪) (x : ZMod (d + 1) → A) :
    MvPolynomial.aeval x (maximalSimplexPoly 𝒪 i a) =
      1 + ∑ j ∈ Finset.Icc 1 d,
        algebraMap 𝒪 A (a (i - (j : ZMod (d + 1)))) *
          ∏ m ∈ Finset.Icc 1 j, x (i - (m : ZMod (d + 1))) := by
  simp [maximalSimplexPoly_def, map_sum, map_prod]

end SimplexPolynomials

/-! ### 5. Positive and negative witnesses -/

section Witnesses

/-- Negative witness: the projective point `[1 : 0] ∈ ℙ^1(C)` does not belong to `ℍ^1_K(C)`. -/
theorem not_mem_drinfeldPointSet_one_zero (K C : Type*) [Field K] [Field C] [Algebra K C] :
    Projectivization.mk C (![(1 : C), 0] : Fin 2 → C)
        (fun h ↦ by have := congrFun h 0; simp at this) ∉ DrinfeldPointSet K C 1 := by
  rw [mem_drinfeldPointSet_mk_iff]; push Not
  refine ⟨![0, 1], fun h ↦ by have := congrFun h 1; simp at this, ?_⟩
  simp [linearForm_def, Fin.sum_univ_two]

/-- Positive witness: `δ_0 - δ_1` belongs to `ZeroMassModule ℤ (Fin 2)`. -/
theorem mem_zeroMassModule_sub_single_witness :
    (Finsupp.single (0 : Fin 2) (1 : ℤ) - Finsupp.single (1 : Fin 2) 1) ∈
      ZeroMassModule ℤ (Fin 2) := (zeroMassDiff ℤ (0 : Fin 2) 1).2

/-- Negative witness: `δ_0` does not belong to `ZeroMassModule ℤ (Fin 2)`. -/
theorem not_mem_zeroMassModule_single_witness :
    Finsupp.single (0 : Fin 2) (1 : ℤ) ∉ ZeroMassModule ℤ (Fin 2) := by
  simp [mem_zeroMassModule_iff]

/-- Positive witness: `[1 : √3]` defines a point of `ℍ^1_{ℚ_[3]}(ℚ_[3](√3))`. -/
theorem exists_drinfeldPoint_triadicSqrtThree :
    ∃ z : DrinfeldPoint ℚ_[3] TauCeti.TriadicSqrtThree 1,
      z.1 = Projectivization.mk TauCeti.TriadicSqrtThree
        ![(1 : TauCeti.TriadicSqrtThree), TauCeti.TriadicSqrtThree.sqrtThree]
        (fun h ↦ by have := congrFun h 0; simp at this) := by
  have hv_ne : (![(1 : TauCeti.TriadicSqrtThree), TauCeti.TriadicSqrtThree.sqrtThree] :
      Fin 2 → TauCeti.TriadicSqrtThree) ≠ 0 := fun h ↦ by have := congrFun h 0; simp at this
  have hvD : Projectivization.mk TauCeti.TriadicSqrtThree
      ![(1 : TauCeti.TriadicSqrtThree), TauCeti.TriadicSqrtThree.sqrtThree] hv_ne ∈
      DrinfeldPointSet ℚ_[3] TauCeti.TriadicSqrtThree 1 := by
    rw [mem_drinfeldPointSet_mk_iff]
    intro a ha h0
    have hlin : linearForm (algebraMap ℚ_[3] TauCeti.TriadicSqrtThree ∘ a)
        ![1, TauCeti.TriadicSqrtThree.sqrtThree] =
        algebraMap ℚ_[3] TauCeti.TriadicSqrtThree (a 0) +
          algebraMap ℚ_[3] TauCeti.TriadicSqrtThree (a 1) *
            TauCeti.TriadicSqrtThree.sqrtThree := by
      simp [linearForm_def, Fin.sum_univ_two]
    rw [hlin] at h0
    have hnorm := PaperLib.PadicLattice.padicExtNorm_triadicSqrtThree_add_mul (a 0) (a 1)
    rw [h0, PaperLib.PadicLattice.padicExtNorm_zero] at hnorm
    have ha0 : a 0 = 0 :=
      norm_eq_zero.1 (le_antisymm (hnorm ▸ le_max_left _ _) (norm_nonneg _))
    have ha1 : a 1 = 0 := norm_eq_zero.1 (le_antisymm
      (nonpos_of_mul_nonpos_left (hnorm ▸ le_max_right _ _) (by positivity)) (norm_nonneg _))
    exact ha (funext fun i ↦ by fin_cases i <;> assumption)
  exact ⟨⟨Projectivization.mk TauCeti.TriadicSqrtThree
    ![1, TauCeti.TriadicSqrtThree.sqrtThree] hv_ne, hvD⟩, rfl⟩

/-- Positive witness: `ModHyperplane ℤ 2 1 1` (i.e. `ℙ^1(𝔽_2)`) has cardinality `3`. -/
theorem card_modHyperplane_int_two_one_one : Nat.card (ModHyperplane ℤ 2 1 1) = 3 := by
  have heq : ModRing ℤ 2 1 ≃+* ZMod 2 := by
    simpa [ModRing, pow_one] using Int.quotientSpanNatEquivZMod 2
  have : IsLocalRing (ModRing ℤ 2 1) := heq.symm.isLocalRing
  let _ : Fintype (ModRing ℤ 2 1) := Fintype.ofEquiv (ZMod 2) heq.symm.toEquiv
  let _ : Fintype (ModHyperplane ℤ 2 1 1) := Fintype.ofFinite _
  have hcard : Fintype.card (ModRing ℤ 2 1) = 2 ^ 1 := by
    rw [Fintype.card_congr heq.toEquiv, ZMod.card, pow_one]
  have hbot : IsLocalRing.maximalIdeal (ModRing ℤ 2 1) = ⊥ := by
    ext x
    simp only [Submodule.mem_bot, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro hx; by_contra hx0
      have hne : heq x ≠ 0 := fun h ↦ hx0 (heq.injective (h.trans (map_zero heq).symm))
      exact hx (by simpa using (isUnit_iff_ne_zero.2 hne).map heq.symm.toRingHom)
    · rintro rfl; exact not_isUnit_zero
  have hmax : Nat.card (IsLocalRing.maximalIdeal (ModRing ℤ 2 1)) = 2 ^ (1 - 1) := by
    rw [hbot]; simp [Nat.card_eq_fintype_card]
  rw [Nat.card_eq_fintype_card]
  simpa [Finset.sum_range_succ] using
    card_modHyperplane ℤ 2 (d := 1) (n := 1) (q := 2) le_rfl le_rfl hcard hmax

end Witnesses

end AlgebraicGeometry.RigidAnalytic.Drinfeld
