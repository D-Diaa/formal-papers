module

public import PaperLib.NumberTheory.Automorphic.SphericalThetaRegularizer
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RepresentationTheory.Intertwining

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Canonical Invariance, Equivariance, and Residue Theory for Regularized Unitary Theta Integrals

Algebraic, group-equivariant, measure-theoretic, and punctured Laurent analysis of normalized
regularized unitary theta distributions following S. S. Kudla and S. Rallis (1994), *A regularized
Siegel-Weil formula: the first term identity*, Ann. of Math. (2) **140**, 1-80, Theorem 5.5.3, and
A. Ichino (2001), *On the regularized Siegel-Weil formula*, J. Reine Angew. Math. **539**, 201-234,
Section 1 and Proposition 1.3:

1. **Unitary ranks, critical Siegel-Weil points, and normalized distributions**:
   `IsUnitaryThetaRank`, `siegelWeilBasePoint`, `siegelWeilPoint`, `IsPuncturedRegularAt`, and
   `normalizedTheta`.
2. **Kudla-Rallis Theorem 5.5.3 & Ichino Proposition 1.3 canonical operator independence**:
   `IsEisensteinIntertwiner`, `IsCommutingRegularizerPair`, `normalizedTheta_eq_of_commute`,
   `IsRegularizerOpenCover`, `exists_unique_gluedTheta`, and `ichino_archimedean_hecke_eq`.
3. **Automorphic left $\Gamma$-invariance, Weil $G$-equivariance, and central characters**:
   `IsAutomorphicThetaPairing`, `Representation.IntertwiningMap`-based Weil equivariance,
   `normalizedThetaLinear`, and `normalizedTheta_central_char`.
4. **Convergent Weil theta integral agreement for $m > 2 r$ and boundary defects**:
   `IsWeilConvergentRank`, `weilThetaIntegral`, `IsAdjointBoundaryFree`, and
   `normalizedTheta_boundary_defect`.
5. **Punctured simple-pole Laurent residue extraction, ground models, and cross-module synthesis**:
   `HasPuncturedSimpleResidue`, `HasCanonicalThetaResidue`, `siegelWeil_residue_congr`, closed
   higher-rank and proper-domain models, and synthesis with `SphericalThetaRegularizer`.
-/

public section

open Filter MeasureTheory Topology
open scoped TensorProduct

namespace PaperLib.NumberTheory.Automorphic.RegularizedThetaInvariance

/-! ### 1. Unitary ranks, critical Siegel-Weil points, and normalized theta distributions -/

/-- Admissible unitary reductive dual-pair parameters `(r, m)` with `1 ≤ r, m`. -/
@[expose] def IsUnitaryThetaRank (r m : ℕ) : Prop := 1 ≤ r ∧ 1 ≤ m
/-- Characterization of `IsUnitaryThetaRank` by split Witt index `1 ≤ r` and dimension `1 ≤ m`. -/
theorem isUnitaryThetaRank_iff {r m : ℕ} :
    IsUnitaryThetaRank r m ↔ 1 ≤ r ∧ 1 ≤ m := Iff.rfl

/-- Over any characteristic-zero base field `F`, admissible unitary rank parameters cast to nonzero
elements of `F`. -/
theorem unitaryRank_fieldCast_ne_zero (F : Type*) [Field F] [CharZero F] {r m : ℕ}
    (hrank : IsUnitaryThetaRank r m) : (r : F) ≠ 0 ∧ (m : F) ≠ 0 := by
  rcases hrank with ⟨hr, hm⟩
  exact ⟨Nat.cast_ne_zero.mpr (by omega), Nat.cast_ne_zero.mpr (by omega)⟩

/-- Algebraic Siegel-Weil critical evaluation point `((m : F) - (r : F)) / 2` in a
characteristic-zero field `F`. -/
@[expose] noncomputable def siegelWeilBasePoint (F : Type*) [Field F] [CharZero F]
    (r m : ℕ) : F :=
  ((m : F) - (r : F)) / ((Units.mk0 (2 : F) two_ne_zero : Fˣ) : F)
/-- Unfolding rule for `siegelWeilBasePoint`. -/
@[scoped simp] theorem siegelWeilBasePoint_apply (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    siegelWeilBasePoint F r m = ((m : F) - (r : F)) / 2 := rfl

/-- Doubling `siegelWeilBasePoint F r m` in characteristic zero recovers `(m : F) - (r : F)`. -/
theorem two_mul_siegelWeilBasePoint (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    (2 : F) * siegelWeilBasePoint F r m = (m : F) - (r : F) := by
  rw [siegelWeilBasePoint_apply]
  field_simp [two_ne_zero (α := F)]

/-- Over a characteristic-zero field `F`, `siegelWeilBasePoint F r m` vanishes iff `m = r`. -/
theorem siegelWeilBasePoint_eq_zero_iff (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    siegelWeilBasePoint F r m = 0 ↔ m = r := by
  rw [siegelWeilBasePoint_apply, div_eq_zero_iff]
  refine ⟨?_, fun hmr ↦ Or.inl (by rw [hmr, sub_self])⟩
  rintro (hsub | hbad)
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact False.elim (two_ne_zero hbad)

/-- Complex Siegel-Weil critical evaluation point $s_0(r, m) = ((m : \mathbb{C}) - (r :
\mathbb{C})) / 2$ for the unitary dual pair $(\mathrm{U}(r, r), \mathrm{U}(V))$. -/
@[expose] noncomputable def siegelWeilPoint (r m : ℕ) : ℂ := ((m : ℂ) - (r : ℂ)) / 2
/-- Unfolding rule for `siegelWeilPoint`. -/
@[scoped simp] theorem siegelWeilPoint_apply (r m : ℕ) :
    siegelWeilPoint r m = ((m : ℂ) - (r : ℂ)) / 2 := rfl

/-- Compatibility of `siegelWeilBasePoint F r m` with any `F`-algebra structure on `ℂ`. -/
theorem algebraMap_siegelWeilBasePoint (F : Type*) [Field F] [CharZero F] [Algebra F ℂ]
    (r m : ℕ) :
    algebraMap F ℂ (siegelWeilBasePoint F r m) = siegelWeilPoint r m := by
  rw [siegelWeilBasePoint_apply, siegelWeilPoint_apply, map_div₀, map_sub, map_natCast,
    map_natCast, map_ofNat]

/-- Doubling `siegelWeilPoint r m` recovers `(m : ℂ) - (r : ℂ)`. -/
theorem two_mul_siegelWeilPoint (r m : ℕ) :
    (2 : ℂ) * siegelWeilPoint r m = (m : ℂ) - (r : ℂ) :=
  two_mul_siegelWeilBasePoint ℂ r m

/-- Difference formula `siegelWeilPoint r m₁ - siegelWeilPoint r m₂ = (m₁ - m₂) / 2`. -/
theorem siegelWeilPoint_sub_eq (r m₁ m₂ : ℕ) :
    siegelWeilPoint r m₁ - siegelWeilPoint r m₂ = ((m₁ : ℂ) - (m₂ : ℂ)) / 2 := by
  rw [siegelWeilPoint_apply, siegelWeilPoint_apply]
  ring

/-- When `r ≤ m` and `m - r` is even, the natural-number half-shift `(m - r) / 2` casts directly to
`siegelWeilPoint r m`. -/
theorem siegelWeilPoint_of_even_sub {r m : ℕ} (hrm : r ≤ m) (heven : Even (m - r)) :
    (((m - r) / 2 : ℕ) : ℂ) = siegelWeilPoint r m := by
  rcases heven with ⟨k, hk⟩
  have hm : m = k + k + r := by omega
  have hdiv : (m - r) / 2 = k := by omega
  rw [hdiv, siegelWeilPoint_apply, hm]
  push_cast
  ring

/-- Punctured regularity predicate at `s : ℂ` requiring `s ∉ poles` and `P s ≠ 0`. -/
@[expose] def IsPuncturedRegularAt (poles : Set ℂ) (P : ℂ → ℂ) (s : ℂ) : Prop :=
  s ∉ poles ∧ P s ≠ 0
/-- Characterization of `IsPuncturedRegularAt` by `s ∉ poles` and `P s ≠ 0`. -/
theorem isPuncturedRegularAt_iff {poles : Set ℂ} {P : ℂ → ℂ} {s : ℂ} :
    IsPuncturedRegularAt poles P s ↔ s ∉ poles ∧ P s ≠ 0 := Iff.rfl

section NormalizedDistribution

variable {G S : Type*} [AddCommGroup S] [Module ℂ S]

/-- Normalized regularized unitary theta distribution `(P s)⁻¹ * J g s (z Φ)` attached to a
pre-normalized pairing `J`, regularizing operator `z`, and Eisenstein multiplier `P`. -/
@[expose] noncomputable def normalizedTheta (J : G → ℂ → S → ℂ) (P : ℂ → ℂ) (z : S →ₗ[ℂ] S)
    (g : G) (s : ℂ) (Φ : S) : ℂ := (P s)⁻¹ * J g s (z Φ)
/-- Definitional unfolding of `normalizedTheta`. -/
@[scoped simp] theorem normalizedTheta_apply (J : G → ℂ → S → ℂ) (P : ℂ → ℂ) (z : S →ₗ[ℂ] S)
    (g : G) (s : ℂ) (Φ : S) : normalizedTheta J P z g s Φ = (P s)⁻¹ * J g s (z Φ) := rfl

/-- Clearing the nonzero factor `P s` on `IsPuncturedRegularAt poles P s` recovers `J g s (z Φ)`. -/
theorem mul_normalizedTheta_eq {poles : Set ℂ} {J : G → ℂ → S → ℂ} {P : ℂ → ℂ}
    (z : S →ₗ[ℂ] S) (g : G) {s : ℂ} (hreg : IsPuncturedRegularAt poles P s) (Φ : S) :
    P s * normalizedTheta J P z g s Φ = J g s (z Φ) := by
  rw [normalizedTheta_apply, ← mul_assoc, mul_inv_cancel₀ hreg.2, one_mul]

/-- Equivalence between `normalizedTheta J P z g s Φ = c` and `J g s (z Φ) = P s * c` on
`IsPuncturedRegularAt poles P s`. -/
theorem normalizedTheta_eq_iff {poles : Set ℂ} {J : G → ℂ → S → ℂ} {P : ℂ → ℂ}
    {z : S →ₗ[ℂ] S} {g : G} {s : ℂ} (hreg : IsPuncturedRegularAt poles P s) {Φ : S} {c : ℂ} :
    normalizedTheta J P z g s Φ = c ↔ J g s (z Φ) = P s * c := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · rw [← hEq]
    exact (mul_normalizedTheta_eq z g hreg Φ).symm
  · rw [normalizedTheta_apply, hEq, ← mul_assoc, inv_mul_cancel₀ hreg.2, one_mul]

/-! ### 2. Kudla-Rallis Theorem 5.5.3 & Ichino Proposition 1.3: Canonical Z-independence -/

/-- Eisenstein-theta intertwining law relative to a regularized submodule `D : Submodule ℂ S`:
`z` maps `S` into `D` (`∀ Φ : S, z Φ ∈ D`), and away from `poles` the pre-normalized pairing `J`
satisfies `J g s (z Ψ) = P s * J g s Ψ` on vectors `Ψ ∈ D` (covering both
$\mathcal{Z}(\mathfrak{u}(r, r)_{\mathbb{C}})$ and Ichino's unramified spherical Hecke algebra
$\mathcal{H}(G_v, K_v)$ without assuming `J g s Φ` converges or intertwines on all of `S`). -/
@[expose] def IsEisensteinIntertwiner (D : Submodule ℂ S) (poles : Set ℂ)
    (J : G → ℂ → S → ℂ) (z : S →ₗ[ℂ] S) (P : ℂ → ℂ) : Prop :=
  (∀ Φ : S, z Φ ∈ D) ∧
    ∀ (g : G), ∀ s ∉ poles, ∀ Ψ ∈ D, J g s (z Ψ) = P s * J g s Ψ
/-- Characterization of `IsEisensteinIntertwiner`. -/
theorem isEisensteinIntertwiner_iff {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z : S →ₗ[ℂ] S} {P : ℂ → ℂ} :
    IsEisensteinIntertwiner D poles J z P ↔
      (∀ Φ : S, z Φ ∈ D) ∧
        ∀ (g : G), ∀ s ∉ poles, ∀ Ψ ∈ D, J g s (z Ψ) = P s * J g s Ψ := Iff.rfl

/-- On the full domain `⊤ : Submodule ℂ S`, the identity operator on `S` intertwines `J` with the
multiplicative unit `1 : ℂ → ℂ`. -/
theorem isEisensteinIntertwiner_id (poles : Set ℂ) (J : G → ℂ → S → ℂ) :
    IsEisensteinIntertwiner (⊤ : Submodule ℂ S) poles J
      (LinearMap.id : S →ₗ[ℂ] S) (1 : ℂ → ℂ) :=
  ⟨fun _ ↦ Submodule.mem_top, fun _ _ _ Ψ _ ↦ by
    rw [Pi.one_apply, LinearMap.id_apply, one_mul]⟩

/-- Composition of two Eisenstein-theta intertwiners into `D` maps into `D` and multiplies their
scalar multipliers. -/
theorem IsEisensteinIntertwiner.comp {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hz₁ : IsEisensteinIntertwiner D poles J z₁ P₁)
    (hz₂ : IsEisensteinIntertwiner D poles J z₂ P₂) :
    IsEisensteinIntertwiner D poles J (z₁.comp z₂) (fun s : ℂ ↦ P₁ s * P₂ s) :=
  ⟨fun Φ ↦ hz₁.1 (z₂ Φ), fun g s hs Ψ hΨ ↦ by
    rw [LinearMap.comp_apply, hz₁.2 g s hs (z₂ Ψ) (hz₂.1 Ψ), hz₂.2 g s hs Ψ hΨ, mul_assoc]⟩

/-- Positive iterated powers `z ^ (n + 1)` of an intertwiner `z : Module.End ℂ S` into `D`
intertwine on `D` with `(P s) ^ (n + 1)`. -/
theorem IsEisensteinIntertwiner.pow {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z : Module.End ℂ S} {P : ℂ → ℂ} (hz : IsEisensteinIntertwiner D poles J z P) (n : ℕ) :
    IsEisensteinIntertwiner D poles J (z ^ (n + 1)) (fun s : ℂ ↦ (P s) ^ (n + 1)) := by
  induction n with
  | zero =>
    simpa only [zero_add, pow_one] using hz
  | succ k ih =>
    refine ⟨fun Φ ↦ ?_, fun g s hs Ψ hΨ ↦ ?_⟩
    · have hpow : (z ^ (k + 1 + 1)) Φ = z ((z ^ (k + 1)) Φ) := by rw [pow_succ']; rfl
      rw [hpow]
      exact hz.1 ((z ^ (k + 1)) Φ)
    · have hpow : (z ^ (k + 1 + 1)) Ψ = z ((z ^ (k + 1)) Ψ) := by rw [pow_succ']; rfl
      have hP : (P s) ^ (k + 1 + 1) = P s * (P s) ^ (k + 1) := pow_succ' (P s) (k + 1)
      dsimp only
      rw [hpow, hP, hz.2 g s hs ((z ^ (k + 1)) Ψ) (ih.1 Ψ), ih.2 g s hs Ψ hΨ, mul_assoc]

/-- Scalar multiplication of an intertwiner into `D` scales its multiplier when `J g s` is
homogeneous on `D`. -/
theorem IsEisensteinIntertwiner.smul {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z : S →ₗ[ℂ] S} {P : ℂ → ℂ} (hz : IsEisensteinIntertwiner D poles J z P)
    (hsmul : ∀ (g : G), ∀ s ∉ poles, ∀ (c : ℂ), ∀ Ψ ∈ D, J g s (c • Ψ) = c * J g s Ψ)
    (c : ℂ) :
    IsEisensteinIntertwiner D poles J (c • z) (fun s : ℂ ↦ c * P s) :=
  ⟨fun Φ ↦ D.smul_mem c (hz.1 Φ), fun g s hs Ψ hΨ ↦ by
    rw [LinearMap.smul_apply, hsmul g s hs c (z Ψ) (hz.1 Ψ), hz.2 g s hs Ψ hΨ, mul_assoc]⟩

/-- Sum of two intertwiners into `D` adds their scalar multipliers when `J g s` is additive on
`D` away from `poles`. -/
theorem IsEisensteinIntertwiner.add {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hz₁ : IsEisensteinIntertwiner D poles J z₁ P₁)
    (hz₂ : IsEisensteinIntertwiner D poles J z₂ P₂)
    (hadd : ∀ (g : G), ∀ s ∉ poles, ∀ Ψ₁ ∈ D, ∀ Ψ₂ ∈ D,
      J g s (Ψ₁ + Ψ₂) = J g s Ψ₁ + J g s Ψ₂) :
    IsEisensteinIntertwiner D poles J (z₁ + z₂) (fun s : ℂ ↦ P₁ s + P₂ s) :=
  ⟨fun Φ ↦ D.add_mem (hz₁.1 Φ) (hz₂.1 Φ), fun g s hs Ψ hΨ ↦ by
    rw [LinearMap.add_apply, hadd g s hs (z₁ Ψ) (hz₁.1 Ψ) (z₂ Ψ) (hz₂.1 Ψ),
      hz₁.2 g s hs Ψ hΨ, hz₂.2 g s hs Ψ hΨ, add_mul]⟩

/-- Pair of commuting regularizing linear operators `z₁, z₂ : S →ₗ[ℂ] S` mapping `S` into a
regularized domain `D : Submodule ℂ S` and satisfying the Eisenstein-theta intertwining laws on `D`
with multipliers `P₁, P₂` away from `poles`. -/
@[expose] def IsCommutingRegularizerPair (D : Submodule ℂ S) (poles : Set ℂ)
    (J : G → ℂ → S → ℂ) (z₁ z₂ : S →ₗ[ℂ] S) (P₁ P₂ : ℂ → ℂ) : Prop :=
  (∀ Φ : S, z₁ (z₂ Φ) = z₂ (z₁ Φ)) ∧
    IsEisensteinIntertwiner D poles J z₁ P₁ ∧ IsEisensteinIntertwiner D poles J z₂ P₂
/-- Characterization of `IsCommutingRegularizerPair`. -/
theorem isCommutingRegularizerPair_iff {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ} :
    IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂ ↔
      (∀ Φ : S, z₁ (z₂ Φ) = z₂ (z₁ Φ)) ∧
        IsEisensteinIntertwiner D poles J z₁ P₁ ∧ IsEisensteinIntertwiner D poles J z₂ P₂ := Iff.rfl

/-- Symmetry of `IsCommutingRegularizerPair` upon swapping `(z₁, P₁)` and `(z₂, P₂)`. -/
theorem IsCommutingRegularizerPair.symm {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hpair : IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂) :
    IsCommutingRegularizerPair D poles J z₂ z₁ P₂ P₁ :=
  ⟨fun Φ ↦ (hpair.1 Φ).symm, hpair.2.2, hpair.2.1⟩

/-- **Division-Free Cross-Multiplier Identity (Pointwise Form)**: if `z₁ (z₂ Φ) = z₂ (z₁ Φ)` and
`z₁` (resp. `z₂`) intertwines on `z₂ Φ` (resp. `z₁ Φ`) at `(g, s)`, then
`P₂ s * J g s (z₁ Φ) = P₁ s * J g s (z₂ Φ)` without assuming `J g s Φ` is defined or any
nonvanishing of `P₁, P₂`. -/
theorem regularizer_cross_mul_pointwise (J : G → ℂ → S → ℂ)
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ} {g : G} {s : ℂ} {Φ : S}
    (hcomm : z₁ (z₂ Φ) = z₂ (z₁ Φ))
    (hz₁ : J g s (z₁ (z₂ Φ)) = P₁ s * J g s (z₂ Φ))
    (hz₂ : J g s (z₂ (z₁ Φ)) = P₂ s * J g s (z₁ Φ)) :
    P₂ s * J g s (z₁ Φ) = P₁ s * J g s (z₂ Φ) := by
  calc
    P₂ s * J g s (z₁ Φ) = J g s (z₂ (z₁ Φ)) := hz₂.symm
    _ = J g s (z₁ (z₂ Φ)) := by rw [hcomm]
    _ = P₁ s * J g s (z₂ Φ) := hz₁

/-- **Division-Free Cross-Multiplier Identity**: for `IsCommutingRegularizerPair D poles J z₁ z₂ P₁
P₂`, `P₂ s * J g s (z₁ Φ) = P₁ s * J g s (z₂ Φ)` holds at every `s ∉ poles` and `Φ : S` (using
`z₁ Φ ∈ D`, `z₂ Φ ∈ D`, and commutativity `z₁ (z₂ Φ) = z₂ (z₁ Φ)`). -/
theorem regularizer_cross_mul_eq {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hpair : IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂) (g : G) {s : ℂ}
    (hs : s ∉ poles) (Φ : S) : P₂ s * J g s (z₁ Φ) = P₁ s * J g s (z₂ Φ) :=
  regularizer_cross_mul_pointwise J (hpair.1 Φ)
    (hpair.2.1.2 g s hs (z₂ Φ) (hpair.2.2.1 Φ))
    (hpair.2.2.2 g s hs (z₁ Φ) (hpair.2.1.1 Φ))

/-- Forced vanishing at a multiplier zero: if `P₁ s = 0` while a commuting regularizer satisfies
`P₂ s ≠ 0` at `s ∉ poles`, then `J g s (z₁ Φ) = 0`. -/
theorem regularizer_vanish_transfer {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hpair : IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂) (g : G) {s : ℂ} (hs : s ∉ poles)
    (hP₁ : P₁ s = 0) (hP₂ : P₂ s ≠ 0) (Φ : S) : J g s (z₁ Φ) = 0 := by
  have hcross := regularizer_cross_mul_eq hpair g hs Φ
  rw [hP₁, zero_mul] at hcross
  exact (mul_eq_zero.mp hcross).resolve_left hP₂

/-- **Pointwise Canonical Z-Independence**: at `P₁ s ≠ 0` and `P₂ s ≠ 0`, commutativity
`z₁ (z₂ Φ) = z₂ (z₁ Φ)` and the two intertwining laws on `z₂ Φ` and `z₁ Φ` give equality of
`normalizedTheta`. -/
theorem normalizedTheta_congr_pointwise (J : G → ℂ → S → ℂ)
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ} {g : G} {s : ℂ}
    (hP₁ : P₁ s ≠ 0) (hP₂ : P₂ s ≠ 0) {Φ : S}
    (hcomm : z₁ (z₂ Φ) = z₂ (z₁ Φ))
    (hz₁ : J g s (z₁ (z₂ Φ)) = P₁ s * J g s (z₂ Φ))
    (hz₂ : J g s (z₂ (z₁ Φ)) = P₂ s * J g s (z₁ Φ)) :
    normalizedTheta J P₁ z₁ g s Φ = normalizedTheta J P₂ z₂ g s Φ := by
  have hcross := regularizer_cross_mul_pointwise J hcomm hz₁ hz₂
  rw [normalizedTheta_apply, normalizedTheta_apply]
  field_simp [hP₁, hP₂]
  linear_combination hcross

/-- **Kudla-Rallis Theorem 5.5.3 & Ichino Proposition 1.3 (Canonical Operator Independence)**:
for any `IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂` and every `s ∉ poles` with `P₁ s ≠ 0`
and `P₂ s ≠ 0`, `normalizedTheta J P₁ z₁ g s Φ = normalizedTheta J P₂ z₂ g s Φ`. -/
theorem normalizedTheta_eq_of_commute {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hpair : IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂) (g : G) {s : ℂ}
    (hs : s ∉ poles) (hP₁ : P₁ s ≠ 0) (hP₂ : P₂ s ≠ 0) (Φ : S) :
    normalizedTheta J P₁ z₁ g s Φ = normalizedTheta J P₂ z₂ g s Φ :=
  normalizedTheta_congr_pointwise J hP₁ hP₂ (hpair.1 Φ)
    (hpair.2.1.2 g s hs (z₂ Φ) (hpair.2.2.1 Φ))
    (hpair.2.2.2 g s hs (z₁ Φ) (hpair.2.1.1 Φ))

/-- Normalizing with `z₁.comp z₂` and `P₁ * P₂` on `s ∉ poles`, `P₁ s ≠ 0`, `P₂ s ≠ 0` agrees with
normalizing by `z₂` alone whenever `z₂ Φ ∈ D`. -/
theorem normalizedTheta_comp_left_eq {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hz₁ : IsEisensteinIntertwiner D poles J z₁ P₁) (g : G) {s : ℂ}
    (hs : s ∉ poles) (hP₁ : P₁ s ≠ 0) (hP₂ : P₂ s ≠ 0) {Φ : S} (hz₂ : z₂ Φ ∈ D) :
    normalizedTheta J (fun w : ℂ ↦ P₁ w * P₂ w) (z₁.comp z₂) g s Φ =
      normalizedTheta J P₂ z₂ g s Φ := by
  rw [normalizedTheta_apply, normalizedTheta_apply, LinearMap.comp_apply,
    hz₁.2 g s hs (z₂ Φ) hz₂]
  field_simp [hP₁, hP₂]

/-- Indexed open-cover family `(z i, P i)` (`i : ι`) of pairwise commuting intertwiners into `D`
whose nonvanishing loci cover `ℂ \ poles`. -/
@[expose] def IsRegularizerOpenCover {ι : Type*} (D : Submodule ℂ S) (poles : Set ℂ)
    (J : G → ℂ → S → ℂ) (z : ι → (S →ₗ[ℂ] S)) (P : ι → ℂ → ℂ) : Prop :=
  (∀ i j : ι, ∀ Φ : S, z i (z j Φ) = z j (z i Φ)) ∧
    (∀ i : ι, IsEisensteinIntertwiner D poles J (z i) (P i)) ∧ (∀ s ∉ poles, ∃ i : ι, P i s ≠ 0)
/-- Characterization of `IsRegularizerOpenCover`. -/
theorem isRegularizerOpenCover_iff {ι : Type*} {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z : ι → (S →ₗ[ℂ] S)} {P : ι → ℂ → ℂ} :
    IsRegularizerOpenCover D poles J z P ↔
      (∀ i j : ι, ∀ Φ : S, z i (z j Φ) = z j (z i Φ)) ∧
        (∀ i : ι, IsEisensteinIntertwiner D poles J (z i) (P i)) ∧
        (∀ s ∉ poles, ∃ i : ι, P i s ≠ 0) := Iff.rfl

/-- **Multi-Operator Open-Cover Compatibility**: any two indices `i, j : ι` with `P i s ≠ 0` and
`P j s ≠ 0` at `s ∉ poles` assign identical normalized theta values. -/
theorem openCover_index_congr {ι : Type*} {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z : ι → (S →ₗ[ℂ] S)} {P : ι → ℂ → ℂ}
    (hcov : IsRegularizerOpenCover D poles J z P) {i j : ι} (g : G) {s : ℂ}
    (hs : s ∉ poles) (hi : P i s ≠ 0) (hj : P j s ≠ 0) (Φ : S) :
    normalizedTheta J (P i) (z i) g s Φ = normalizedTheta J (P j) (z j) g s Φ :=
  normalizedTheta_eq_of_commute ⟨hcov.1 i j, hcov.2.1 i, hcov.2.1 j⟩ g hs hi hj Φ

/-- **Canonical Open-Cover Gluing Theorem**: at every `s ∉ poles` there exists a unique value `val`
realized by `(P i s)⁻¹ * J g s (z i Φ)` across indices `i : ι` with `P i s ≠ 0`. -/
theorem exists_unique_gluedTheta {ι : Type*} {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z : ι → (S →ₗ[ℂ] S)} {P : ι → ℂ → ℂ}
    (hcov : IsRegularizerOpenCover D poles J z P) (g : G) {s : ℂ} (hs : s ∉ poles) (Φ : S) :
    ∃! val : ℂ, ∃ i : ι, P i s ≠ 0 ∧ normalizedTheta J (P i) (z i) g s Φ = val := by
  obtain ⟨i₀, hi₀⟩ := hcov.2.2 s hs
  refine ⟨normalizedTheta J (P i₀) (z i₀) g s Φ, ⟨i₀, hi₀, rfl⟩, ?_⟩
  rintro val ⟨j, hj, rfl⟩
  exact openCover_index_congr hcov g hs hj hi₀ Φ

/-- Any value glued at `s ∉ poles` from an open cover agrees with `normalizedTheta J (P j) (z j) g
s Φ` at every chart index `j : ι` where `P j s ≠ 0`. -/
theorem gluedTheta_eq_at_nonzero {ι : Type*} {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z : ι → (S →ₗ[ℂ] S)} {P : ι → ℂ → ℂ}
    (hcov : IsRegularizerOpenCover D poles J z P) {g : G} {s : ℂ} (hs : s ∉ poles) {Φ : S}
    {val : ℂ} (hval : ∃ i : ι, P i s ≠ 0 ∧ normalizedTheta J (P i) (z i) g s Φ = val)
    {j : ι} (hj : P j s ≠ 0) : normalizedTheta J (P j) (z j) g s Φ = val := by
  rcases hval with ⟨i, hi, rfl⟩
  exact openCover_index_congr hcov g hs hj hi Φ

end NormalizedDistribution

section MixedArchimedeanHecke

variable {G S_inf S_v : Type*} [AddCommGroup S_inf] [Module ℂ S_inf]
  [AddCommGroup S_v] [Module ℂ S_v]

/-- Archimedean tensor-factor extension $z_\infty \otimes \mathrm{id}$ on $S_\infty \otimes S_v$. -/
@[expose] noncomputable def archimedeanFactorOp (z_inf : S_inf →ₗ[ℂ] S_inf) :
    (S_inf ⊗[ℂ] S_v) →ₗ[ℂ] (S_inf ⊗[ℂ] S_v) :=
  TensorProduct.map z_inf (LinearMap.id : S_v →ₗ[ℂ] S_v)
/-- Action of `archimedeanFactorOp` on a pure local tensor `Φ_inf ⊗ₜ[ℂ] Φ_v`. -/
@[scoped simp] theorem archimedeanFactorOp_tmul (z_inf : S_inf →ₗ[ℂ] S_inf)
    (Φ_inf : S_inf) (Φ_v : S_v) :
    archimedeanFactorOp z_inf (Φ_inf ⊗ₜ[ℂ] Φ_v) = z_inf Φ_inf ⊗ₜ[ℂ] Φ_v := rfl

/-- Non-archimedean spherical Hecke extension $\mathrm{id}_{S_\infty} \otimes z_v$ on
$S_\infty \otimes S_v$. -/
@[expose] noncomputable def heckeFactorOp (z_v : S_v →ₗ[ℂ] S_v) :
    (S_inf ⊗[ℂ] S_v) →ₗ[ℂ] (S_inf ⊗[ℂ] S_v) :=
  TensorProduct.map (LinearMap.id : S_inf →ₗ[ℂ] S_inf) z_v
/-- Action of `heckeFactorOp` on a pure local tensor `Φ_inf ⊗ₜ[ℂ] Φ_v`. -/
@[scoped simp] theorem heckeFactorOp_tmul (z_v : S_v →ₗ[ℂ] S_v) (Φ_inf : S_inf) (Φ_v : S_v) :
    heckeFactorOp z_v (Φ_inf ⊗ₜ[ℂ] Φ_v) = Φ_inf ⊗ₜ[ℂ] z_v Φ_v := rfl

/-- Automatic commutativity `(z_inf ⊗ id) ∘ (id ⊗ z_v) = (id ⊗ z_v) ∘ (z_inf ⊗ id)`. -/
theorem archimedean_hecke_commute (z_inf : S_inf →ₗ[ℂ] S_inf) (z_v : S_v →ₗ[ℂ] S_v)
    (Φ : S_inf ⊗[ℂ] S_v) :
    archimedeanFactorOp z_inf (heckeFactorOp z_v Φ) =
      heckeFactorOp z_v (archimedeanFactorOp z_inf Φ) := by
  have hcomp : (archimedeanFactorOp z_inf).comp (heckeFactorOp z_v) =
      (heckeFactorOp z_v).comp (archimedeanFactorOp z_inf) :=
    TensorProduct.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ rfl)
  exact LinearMap.congr_fun hcomp Φ

/-- **Ichino Proposition 1.3 (Mixed Archimedean-Hecke Compatibility)**: Archimedean and spherical
Hecke normalizations on `S_inf ⊗[ℂ] S_v` agree whenever both intertwine into a common regularized
submodule `D`, `s ∉ poles`, `P_inf s ≠ 0`, and `P_v s ≠ 0`. -/
theorem ichino_archimedean_hecke_eq {D : Submodule ℂ (S_inf ⊗[ℂ] S_v)} {poles : Set ℂ}
    {J : G → ℂ → (S_inf ⊗[ℂ] S_v) → ℂ} {z_inf : S_inf →ₗ[ℂ] S_inf} {z_v : S_v →ₗ[ℂ] S_v}
    {P_inf P_v : ℂ → ℂ}
    (hz_inf : IsEisensteinIntertwiner D poles J (archimedeanFactorOp z_inf) P_inf)
    (hz_v : IsEisensteinIntertwiner D poles J (heckeFactorOp z_v) P_v)
    (g : G) {s : ℂ} (hs : s ∉ poles) (hP_inf : P_inf s ≠ 0) (hP_v : P_v s ≠ 0)
    (Φ : S_inf ⊗[ℂ] S_v) :
    normalizedTheta J P_inf (archimedeanFactorOp z_inf) g s Φ =
      normalizedTheta J P_v (heckeFactorOp z_v) g s Φ :=
  normalizedTheta_eq_of_commute
    ⟨archimedean_hecke_commute z_inf z_v, hz_inf, hz_v⟩ g hs hP_inf hP_v Φ

/-- Pure-tensor formula for Ichino's mixed Archimedean-Hecke compatibility on `Φ_inf ⊗ₜ[ℂ] Φ_v`. -/
theorem ichino_pure_tensor_eq {D : Submodule ℂ (S_inf ⊗[ℂ] S_v)} {poles : Set ℂ}
    {J : G → ℂ → (S_inf ⊗[ℂ] S_v) → ℂ} {z_inf : S_inf →ₗ[ℂ] S_inf} {z_v : S_v →ₗ[ℂ] S_v}
    {P_inf P_v : ℂ → ℂ}
    (hz_inf : IsEisensteinIntertwiner D poles J (archimedeanFactorOp z_inf) P_inf)
    (hz_v : IsEisensteinIntertwiner D poles J (heckeFactorOp z_v) P_v)
    (g : G) {s : ℂ} (hs : s ∉ poles) (hP_inf : P_inf s ≠ 0) (hP_v : P_v s ≠ 0)
    (Φ_inf : S_inf) (Φ_v : S_v) :
    (P_inf s)⁻¹ * J g s (z_inf Φ_inf ⊗ₜ[ℂ] Φ_v) =
      (P_v s)⁻¹ * J g s (Φ_inf ⊗ₜ[ℂ] z_v Φ_v) := by
  simpa [normalizedTheta_apply] using
    ichino_archimedean_hecke_eq hz_inf hz_v g hs hP_inf hP_v (Φ_inf ⊗ₜ[ℂ] Φ_v)

end MixedArchimedeanHecke

/-! ### 3. Unitary equivariance, left automorphic invariance, and central characters -/

section Equivariance

variable {G S : Type*} [Group G] [AddCommGroup S] [Module ℂ S] [DistribMulAction G S]

/-- Automorphic and Weil covariance properties of a pre-normalized theta pairing `J` away from
`poles`: left `Γ`-invariance, right Weil `G`-covariance, and `ℂ`-linearity in `Φ ∈ S`. -/
@[expose] def IsAutomorphicThetaPairing (Γ : Subgroup G) (poles : Set ℂ)
    (J : G → ℂ → S → ℂ) : Prop :=
  (∀ γ ∈ Γ, ∀ (g : G), ∀ s ∉ poles, ∀ (Φ : S), J (γ * g) s Φ = J g s Φ) ∧
    (∀ (g₁ g₂ : G), ∀ s ∉ poles, ∀ (Φ : S), J (g₁ * g₂) s Φ = J g₁ s (g₂ • Φ)) ∧
    (∀ (g : G), ∀ s ∉ poles, ∀ (c : ℂ) (Φ₁ Φ₂ : S),
      J g s (c • Φ₁ + Φ₂) = c * J g s Φ₁ + J g s Φ₂)
/-- Characterization of `IsAutomorphicThetaPairing`. -/
theorem isAutomorphicThetaPairing_iff {Γ : Subgroup G} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} :
    IsAutomorphicThetaPairing Γ poles J ↔
      (∀ γ ∈ Γ, ∀ (g : G), ∀ s ∉ poles, ∀ (Φ : S), J (γ * g) s Φ = J g s Φ) ∧
        (∀ (g₁ g₂ : G), ∀ s ∉ poles, ∀ (Φ : S), J (g₁ * g₂) s Φ = J g₁ s (g₂ • Φ)) ∧
        (∀ (g : G), ∀ s ∉ poles, ∀ (c : ℂ) (Φ₁ Φ₂ : S),
          J g s (c • Φ₁ + Φ₂) = c * J g s Φ₁ + J g s Φ₂) := Iff.rfl

/-- **Left Automorphic $\Gamma$-Invariance**: at every `s ∉ poles`, `normalizedTheta J P z` is
invariant under left translation by `γ ∈ Γ`. -/
theorem normalizedTheta_left_invariant {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (hJ : IsAutomorphicThetaPairing Γ poles J)
    {γ : G} (hγ : γ ∈ Γ) (g : G) {s : ℂ} (hs : s ∉ poles) (Φ : S) :
    normalizedTheta J P z (γ * g) s Φ = normalizedTheta J P z g s Φ := by
  rw [normalizedTheta_apply, normalizedTheta_apply, hJ.1 γ hγ g s hs (z Φ)]

/-- Well-definedness on automorphic left-quotient orbits $\Gamma \backslash G$. -/
theorem normalizedTheta_leftCoset_congr {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (hJ : IsAutomorphicThetaPairing Γ poles J) {g₁ g₂ : G}
    (hcoset : ∃ γ ∈ Γ, g₂ = γ * g₁) {s : ℂ} (hs : s ∉ poles) (Φ : S) :
    normalizedTheta J P z g₂ s Φ = normalizedTheta J P z g₁ s Φ := by
  rcases hcoset with ⟨γ, hγ, rfl⟩
  exact normalizedTheta_left_invariant P z hJ hγ g₁ hs Φ

/-- **Right Weil $G$-Equivariance**: for any `G`-equivariant linear operator `z` (a
`Representation.IntertwiningMap` for `Representation.ofDistribMulAction ℂ G S`),
`normalizedTheta J P z.toLinearMap (g₁ * g₂) s Φ` equals
`normalizedTheta J P z.toLinearMap g₁ s (g₂ • Φ)` at every `s ∉ poles`. -/
theorem normalizedTheta_weil_equivariant {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) [SMulCommClass G ℂ S]
    (z : (Representation.ofDistribMulAction ℂ G S).IntertwiningMap
      (Representation.ofDistribMulAction ℂ G S))
    (hJ : IsAutomorphicThetaPairing Γ poles J) (g₁ g₂ : G) {s : ℂ}
    (hs : s ∉ poles) (Φ : S) :
    normalizedTheta J P z.toLinearMap (g₁ * g₂) s Φ =
      normalizedTheta J P z.toLinearMap g₁ s (g₂ • Φ) := by
  rw [normalizedTheta_apply, normalizedTheta_apply, hJ.2.1 g₁ g₂ s hs (z.toLinearMap Φ)]
  have hz : z.toLinearMap (g₂ • Φ) = g₂ • z.toLinearMap Φ := by
    simpa [Representation.ofDistribMulAction_apply_apply] using
      Representation.IntertwiningMap.isIntertwining _ _ z g₂ Φ
  rw [← hz]

/-- Right $K$-invariance on $K$-spherical Schwartz-Bruhat vectors. -/
theorem normalizedTheta_right_kInvariant {Γ K : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) [SMulCommClass G ℂ S]
    (z : (Representation.ofDistribMulAction ℂ G S).IntertwiningMap
      (Representation.ofDistribMulAction ℂ G S))
    (hJ : IsAutomorphicThetaPairing Γ poles J) (g : G) {k : G} (hk : k ∈ K) {s : ℂ}
    (hs : s ∉ poles) {Φ : S} (hfix : ∀ u ∈ K, u • Φ = Φ) :
    normalizedTheta J P z.toLinearMap (g * k) s Φ =
      normalizedTheta J P z.toLinearMap g s Φ := by
  rw [normalizedTheta_weil_equivariant P z hJ g k hs Φ, hfix k hk]

/-- Double-coset $\Gamma \backslash G / K$ invariance for $K$-fixed Schwartz-Bruhat vectors. -/
theorem normalizedTheta_doubleCoset_congr {Γ K : Subgroup G} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} (P : ℂ → ℂ) [SMulCommClass G ℂ S]
    (z : (Representation.ofDistribMulAction ℂ G S).IntertwiningMap
      (Representation.ofDistribMulAction ℂ G S))
    (hJ : IsAutomorphicThetaPairing Γ poles J) {γ : G} (hγ : γ ∈ Γ) (g : G) {k : G}
    (hk : k ∈ K) {s : ℂ} (hs : s ∉ poles) {Φ : S} (hfix : ∀ u ∈ K, u • Φ = Φ) :
    normalizedTheta J P z.toLinearMap (γ * g * k) s Φ =
      normalizedTheta J P z.toLinearMap g s Φ := by
  rw [normalizedTheta_right_kInvariant P z hJ (γ * g) hk hs hfix,
    normalizedTheta_left_invariant P z.toLinearMap hJ hγ g hs Φ]

/-- Vanishing of `normalizedTheta` at the zero Schwartz-Bruhat vector `0 : S`. -/
theorem normalizedTheta_map_zero {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (hJ : IsAutomorphicThetaPairing Γ poles J) (g : G) {s : ℂ}
    (hs : s ∉ poles) : normalizedTheta J P z g s 0 = 0 := by
  rw [normalizedTheta_apply, map_zero]
  have hlin := hJ.2.2 g s hs 1 0 0
  simp only [smul_zero, add_zero, one_mul] at hlin
  have hzero : J g s 0 = 0 := by linear_combination -hlin
  rw [hzero, mul_zero]

/-- Additivity of `normalizedTheta J P z g s` in the Schwartz-Bruhat test vector. -/
theorem normalizedTheta_map_add {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (hJ : IsAutomorphicThetaPairing Γ poles J) (g : G) {s : ℂ}
    (hs : s ∉ poles) (Φ₁ Φ₂ : S) :
    normalizedTheta J P z g s (Φ₁ + Φ₂) =
      normalizedTheta J P z g s Φ₁ + normalizedTheta J P z g s Φ₂ := by
  rw [normalizedTheta_apply, normalizedTheta_apply, normalizedTheta_apply, map_add]
  have hlin := hJ.2.2 g s hs 1 (z Φ₁) (z Φ₂)
  simp only [one_smul, one_mul] at hlin
  rw [hlin, mul_add]

/-- Complex scalar homogeneity of `normalizedTheta J P z g s` in the Schwartz-Bruhat vector. -/
theorem normalizedTheta_map_smul {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (hJ : IsAutomorphicThetaPairing Γ poles J) (g : G) {s : ℂ}
    (hs : s ∉ poles) (c : ℂ) (Φ : S) :
    normalizedTheta J P z g s (c • Φ) = c * normalizedTheta J P z g s Φ := by
  have h0 := hJ.2.2 g s hs 1 0 0
  simp only [smul_zero, add_zero, one_mul] at h0
  have hzero : J g s 0 = 0 := by linear_combination -h0
  have hlin := hJ.2.2 g s hs c (z Φ) 0
  rw [add_zero, hzero, add_zero] at hlin
  rw [normalizedTheta_apply, normalizedTheta_apply, map_smul, hlin]
  ring

/-- Bundled complex-linear functional `S →ₗ[ℂ] ℂ` representing the normalized regularized theta
Schwartz distribution at `(g, s)` for any `s ∉ poles`. -/
@[expose] noncomputable def normalizedThetaLinear {Γ : Subgroup G} {poles : Set ℂ}
    (J : G → ℂ → S → ℂ) (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (hJ : IsAutomorphicThetaPairing Γ poles J)
    (g : G) {s : ℂ} (hs : s ∉ poles) : S →ₗ[ℂ] ℂ where
  toFun := normalizedTheta J P z g s
  map_add' := normalizedTheta_map_add P z hJ g hs
  map_smul' c Φ := by
    rw [RingHom.id_apply, smul_eq_mul]
    exact normalizedTheta_map_smul P z hJ g hs c Φ
/-- Evaluation of `normalizedThetaLinear` agrees with `normalizedTheta`. -/
@[scoped simp] theorem normalizedThetaLinear_apply {Γ : Subgroup G} {poles : Set ℂ}
    (J : G → ℂ → S → ℂ) (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (hJ : IsAutomorphicThetaPairing Γ poles J)
    (g : G) {s : ℂ} (hs : s ∉ poles) (Φ : S) :
    normalizedThetaLinear J P z hJ g hs Φ = normalizedTheta J P z g s Φ := rfl

/-- **Central / Determinant-Norm Character Transformation**: when `0 < detNorm c` and `c` acts on
`Φ ∈ S` by `(((detNorm c : ℝ) : ℂ) ^ w) • Φ`, `normalizedTheta J P z.toLinearMap (g * c) s Φ`
scales by that nonzero complex power. -/
theorem normalizedTheta_central_char {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    (P : ℂ → ℂ) [SMulCommClass G ℂ S]
    (z : (Representation.ofDistribMulAction ℂ G S).IntertwiningMap
      (Representation.ofDistribMulAction ℂ G S))
    (hJ : IsAutomorphicThetaPairing Γ poles J) {detNorm : G → ℝ} (g c : G)
    (hpos : 0 < detNorm c) (w : ℂ) {s : ℂ} (hs : s ∉ poles) {Φ : S}
    (heigen : c • Φ = (((detNorm c : ℝ) : ℂ) ^ w) • Φ) :
    (((detNorm c : ℝ) : ℂ) ^ w) ≠ 0 ∧ normalizedTheta J P z.toLinearMap (g * c) s Φ =
      (((detNorm c : ℝ) : ℂ) ^ w) * normalizedTheta J P z.toLinearMap g s Φ := by
  refine ⟨Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')), ?_⟩
  rw [normalizedTheta_weil_equivariant P z hJ g c hs Φ, heigen,
    normalizedTheta_map_smul P z.toLinearMap hJ g hs (((detNorm c : ℝ) : ℂ) ^ w) Φ]

end Equivariance

/-- Multiplicativity and nonvanishing of `((detNorm g : ℝ) : ℂ) ^ w` for `0 < detNorm g₁, g₂`. -/
theorem detNorm_cpow_mul_ne_zero {G : Type*} [Group G] {detNorm : G → ℝ} (g₁ g₂ : G)
    (hpos₁ : 0 < detNorm g₁) (hpos₂ : 0 < detNorm g₂)
    (hmul : detNorm (g₁ * g₂) = detNorm g₁ * detNorm g₂) (w : ℂ) :
    ((detNorm (g₁ * g₂) : ℝ) : ℂ) ^ w =
      ((detNorm g₁ : ℝ) : ℂ) ^ w * ((detNorm g₂ : ℝ) : ℂ) ^ w ∧
      ((detNorm g₁ : ℝ) : ℂ) ^ w ≠ 0 := by
  refine ⟨?_, Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hpos₁.ne'))⟩
  rw [hmul, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg hpos₁.le hpos₂.le w

/-! ### 4. Convergent Weil theta integral agreement for $m > 2 r$ and boundary sharpness -/

/-- Kudla-Rallis Weil absolute-convergence range `1 ≤ r` and `2 * r < m` ($m > 2 r$). -/
@[expose] def IsWeilConvergentRank (r m : ℕ) : Prop := 1 ≤ r ∧ 2 * r < m
/-- Characterization of `IsWeilConvergentRank` by `1 ≤ r` and `2 * r < m`. -/
theorem isWeilConvergentRank_iff {r m : ℕ} :
    IsWeilConvergentRank r m ↔ 1 ≤ r ∧ 2 * r < m := Iff.rfl
/-- Every Weil-convergent rank pair `(r, m)` satisfies `IsUnitaryThetaRank r m`. -/
theorem IsWeilConvergentRank.unitaryRank {r m : ℕ} (hw : IsWeilConvergentRank r m) :
    IsUnitaryThetaRank r m := by rcases hw with ⟨hr, hm⟩; exact ⟨hr, by omega⟩
/-- Over a characteristic-zero field `F`, `siegelWeilBasePoint F r m ≠ 0` in the Weil range. -/
theorem weilRank_basePoint_ne_zero (F : Type*) [Field F] [CharZero F] {r m : ℕ}
    (hw : IsWeilConvergentRank r m) : siegelWeilBasePoint F r m ≠ 0 := by
  rcases hw with ⟨hr, hm⟩; rw [ne_eq, siegelWeilBasePoint_eq_zero_iff]; exact fun _ ↦ by omega

/-- In `IsWeilConvergentRank r m`, `(siegelWeilPoint r m).re` is at least `1` and strictly exceeds
`(r : ℝ) / 2`. -/
theorem weilRank_re_gt_half_rank {r m : ℕ} (hw : IsWeilConvergentRank r m) :
    1 ≤ (siegelWeilPoint r m).re ∧ (r : ℝ) / 2 < (siegelWeilPoint r m).re := by
  rcases hw with ⟨hr, hm⟩
  have hcast : (2 : ℝ) * (r : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_ge : (r : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast (show r + 2 ≤ m by omega)
  have hre : (siegelWeilPoint r m).re = ((m : ℝ) - (r : ℝ)) / 2 := by
    simp [siegelWeilPoint_apply, sub_div]
  rw [hre]; exact ⟨by linarith, by linarith⟩

/-- Convergent Weil theta integral $I_{\mathrm{Weil}}(g, s, \Phi) = \int_H E(h, s) \, \theta(g, h,
\Phi) \, d\mu(h)$ over a measure space `(H, μ)` representing $[\mathrm{U}(V)]$. -/
@[expose] noncomputable def weilThetaIntegral {G H S : Type*} [MeasurableSpace H]
    (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ) (g : G) (s : ℂ) (Φ : S) : ℂ :=
  ∫ h, E h s * θ g h Φ ∂μ
/-- Unfolding rule for `weilThetaIntegral`. -/
@[scoped simp] theorem weilThetaIntegral_apply {G H S : Type*} [MeasurableSpace H]
    (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ) (g : G) (s : ℂ) (Φ : S) :
    weilThetaIntegral μ E θ g s Φ = ∫ h, E h s * θ g h Φ ∂μ := rfl

/-- Additivity of `weilThetaIntegral` in `Φ` when both integrands are `μ`-integrable. -/
theorem weilThetaIntegral_add_linear {G H S : Type*} [MeasurableSpace H] [AddCommGroup S]
    (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ) (g : G) (s : ℂ) (Φ₁ Φ₂ : S)
    (hlin : ∀ h : H, θ g h (Φ₁ + Φ₂) = θ g h Φ₁ + θ g h Φ₂)
    (hint₁ : Integrable (fun h : H ↦ E h s * θ g h Φ₁) μ)
    (hint₂ : Integrable (fun h : H ↦ E h s * θ g h Φ₂) μ) :
    weilThetaIntegral μ E θ g s (Φ₁ + Φ₂) =
      weilThetaIntegral μ E θ g s Φ₁ + weilThetaIntegral μ E θ g s Φ₂ := by
  rw [weilThetaIntegral_apply, weilThetaIntegral_apply, weilThetaIntegral_apply]
  have hfun : (fun h : H ↦ E h s * θ g h (Φ₁ + Φ₂)) =
      fun h : H ↦ E h s * θ g h Φ₁ + E h s * θ g h Φ₂ := funext fun h ↦ by rw [hlin h, mul_add]
  rw [hfun, integral_add hint₁ hint₂]

/-- Complex scalar homogeneity of `weilThetaIntegral` in `Φ`. -/
theorem weilThetaIntegral_smul_linear {G H S : Type*} [MeasurableSpace H]
    [AddCommGroup S] [Module ℂ S]
    (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ) (g : G) (s : ℂ) (c : ℂ) (Φ : S)
    (hsmul : ∀ h : H, θ g h (c • Φ) = c * θ g h Φ) :
    weilThetaIntegral μ E θ g s (c • Φ) = c * weilThetaIntegral μ E θ g s Φ := by
  rw [weilThetaIntegral_apply, weilThetaIntegral_apply]
  have hfun : (fun h : H ↦ E h s * θ g h (c • Φ)) = fun h : H ↦ c * (E h s * θ g h Φ) :=
    funext fun h ↦ by rw [hsmul h, mul_left_comm]
  rw [hfun, integral_const_mul]

/-- Right Weil `G`-covariance of `weilThetaIntegral` inherited pointwise from `θ`. -/
theorem weilThetaIntegral_equivariant {G H S : Type*} [Group G] [MeasurableSpace H]
    [AddCommGroup S] [DistribMulAction G S]
    (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ) (g₁ g₂ : G) (s : ℂ) (Φ : S)
    (hcov : ∀ h : H, θ (g₁ * g₂) h Φ = θ g₁ h (g₂ • Φ)) :
    weilThetaIntegral μ E θ (g₁ * g₂) s Φ = weilThetaIntegral μ E θ g₁ s (g₂ • Φ) := by
  rw [weilThetaIntegral_apply, weilThetaIntegral_apply]
  exact congrArg (integral μ) (funext fun h ↦ by rw [hcov h])

/-- In the convergent regime where `h ↦ E h s * θ g h Φ` is `μ`-integrable away from `poles` and `θ`
satisfies pointwise left `Γ`-invariance, right Weil `G`-covariance, and `ℂ`-linearity,
`weilThetaIntegral μ E θ` forms an `IsAutomorphicThetaPairing Γ poles`. -/
theorem weilThetaIntegral_automorphic {G H S : Type*} [Group G] [MeasurableSpace H]
    [AddCommGroup S] [Module ℂ S] [DistribMulAction G S]
    (Γ : Subgroup G) (poles : Set ℂ) (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ)
    (hint : ∀ (g : G), ∀ s ∉ poles, ∀ (Φ : S), Integrable (fun h : H ↦ E h s * θ g h Φ) μ)
    (hleft : ∀ γ ∈ Γ, ∀ (g : G) (h : H) (Φ : S), θ (γ * g) h Φ = θ g h Φ)
    (hcov : ∀ (g₁ g₂ : G) (h : H) (Φ : S), θ (g₁ * g₂) h Φ = θ g₁ h (g₂ • Φ))
    (hlin : ∀ (g : G) (h : H) (c : ℂ) (Φ₁ Φ₂ : S),
      θ g h (c • Φ₁ + Φ₂) = c * θ g h Φ₁ + θ g h Φ₂) :
    IsAutomorphicThetaPairing Γ poles (weilThetaIntegral μ E θ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ hγ g s _ Φ; rw [weilThetaIntegral_apply, weilThetaIntegral_apply]
    congr 1; funext h; rw [hleft γ hγ g h Φ]
  · intro g₁ g₂ s _ Φ
    exact weilThetaIntegral_equivariant μ E θ g₁ g₂ s Φ (fun h ↦ hcov g₁ g₂ h Φ)
  · intro g s hs c Φ₁ Φ₂
    have hsmul : ∀ h : H, θ g h (c • Φ₁) = c * θ g h Φ₁ := by
      intro h; have hc0 := hlin g h c Φ₁ 0; have h0 := hlin g h 1 0 0
      simp only [smul_zero, add_zero, one_mul] at h0
      have hz0 : θ g h 0 = 0 := by linear_combination -h0
      rwa [add_zero, hz0, add_zero] at hc0
    have hadd : ∀ h : H, θ g h (c • Φ₁ + Φ₂) = θ g h (c • Φ₁) + θ g h Φ₂ := fun h ↦ by
      rw [hlin g h c Φ₁ Φ₂, hsmul h]
    rw [weilThetaIntegral_add_linear μ E θ g s (c • Φ₁) Φ₂ hadd
      (hint g s hs (c • Φ₁)) (hint g s hs Φ₂),
      weilThetaIntegral_smul_linear μ E θ g s c Φ₁ hsmul]

section WeilAdjoint

variable {G H S : Type*} [MeasurableSpace H] [AddCommGroup S] [Module ℂ S]

/-- **Pointwise Adjoint Kernel Decomposition**: if `E h s * θ g h (z Φ) = P s * (E h s * θ g h Φ) +
B h` with `E · θ(Φ)` and boundary divergence `B` both `μ`-integrable, then `E · θ(z Φ)` is
`μ`-integrable and integrates to `P s * weilThetaIntegral μ E θ g s Φ + ∫ h, B h ∂μ`. -/
theorem weilIntegral_adjoint_decomp (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ)
    (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (g : G) (s : ℂ) (Φ : S) (B : H → ℂ)
    (hpt : ∀ h : H, E h s * θ g h (z Φ) = P s * (E h s * θ g h Φ) + B h)
    (hintΦ : Integrable (fun h : H ↦ E h s * θ g h Φ) μ) (hintB : Integrable B μ) :
    Integrable (fun h : H ↦ E h s * θ g h (z Φ)) μ ∧
      weilThetaIntegral μ E θ g s (z Φ) =
        P s * weilThetaIntegral μ E θ g s Φ + ∫ h, B h ∂μ := by
  have hEq : (fun h : H ↦ E h s * θ g h (z Φ)) = fun h : H ↦ P s * (E h s * θ g h Φ) + B h :=
    funext hpt
  have hintMul : Integrable (fun h : H ↦ P s * (E h s * θ g h Φ)) μ := hintΦ.const_mul (P s)
  refine ⟨hEq ▸ hintMul.add hintB, ?_⟩
  rw [weilThetaIntegral_apply, weilThetaIntegral_apply, hEq, integral_add hintMul hintB,
    integral_const_mul]

/-- Convergent boundary-free adjointness condition on `(H, μ)`: both `E · θ(Φ)` and `E · θ(z Φ)` are
`μ`-integrable and `weilThetaIntegral μ E θ g s (z Φ) = P s * weilThetaIntegral μ E θ g s Φ`. -/
@[expose] def IsAdjointBoundaryFree (μ : Measure H) (E : H → ℂ → ℂ) (θ : G → H → S → ℂ)
    (P : ℂ → ℂ) (z : S →ₗ[ℂ] S) (g : G) (s : ℂ) (Φ : S) : Prop :=
  Integrable (fun h : H ↦ E h s * θ g h Φ) μ ∧
    Integrable (fun h : H ↦ E h s * θ g h (z Φ)) μ ∧
    weilThetaIntegral μ E θ g s (z Φ) = P s * weilThetaIntegral μ E θ g s Φ
/-- Characterization of `IsAdjointBoundaryFree`. -/
theorem isAdjointBoundaryFree_iff {μ : Measure H} {E : H → ℂ → ℂ}
    {θ : G → H → S → ℂ} {P : ℂ → ℂ} {z : S →ₗ[ℂ] S} {g : G} {s : ℂ} {Φ : S} :
    IsAdjointBoundaryFree μ E θ P z g s Φ ↔
      Integrable (fun h : H ↦ E h s * θ g h Φ) μ ∧
        Integrable (fun h : H ↦ E h s * θ g h (z Φ)) μ ∧
        weilThetaIntegral μ E θ g s (z Φ) = P s * weilThetaIntegral μ E θ g s Φ := Iff.rfl

/-- Vanishing of the integrated boundary divergence `∫ h, B h ∂μ = 0` implies
`IsAdjointBoundaryFree μ E θ P z g s Φ`. -/
theorem adjointBoundaryFree_of_zero_int {μ : Measure H} {E : H → ℂ → ℂ} {θ : G → H → S → ℂ}
    {P : ℂ → ℂ} {z : S →ₗ[ℂ] S} {g : G} {s : ℂ} {Φ : S} {B : H → ℂ}
    (hpt : ∀ h : H, E h s * θ g h (z Φ) = P s * (E h s * θ g h Φ) + B h)
    (hintΦ : Integrable (fun h : H ↦ E h s * θ g h Φ) μ)
    (hintB : Integrable B μ) (hzero : ∫ h, B h ∂μ = 0) :
    IsAdjointBoundaryFree μ E θ P z g s Φ := by
  obtain ⟨hintZ, hIntEq⟩ := weilIntegral_adjoint_decomp μ E θ P z g s Φ B hpt hintΦ hintB
  rw [hzero, add_zero] at hIntEq; exact ⟨hintΦ, hintZ, hIntEq⟩

/-- **Exact Agreement with the Convergent Weil Theta Integral**: under `IsAdjointBoundaryFree` and
`IsPuncturedRegularAt poles P s`, `normalizedTheta` equals `∫ h, E h s * θ g h Φ ∂μ`. -/
theorem normalizedTheta_eq_weilIntegral {poles : Set ℂ} {μ : Measure H} {E : H → ℂ → ℂ}
    {θ : G → H → S → ℂ} {P : ℂ → ℂ} {z : S →ₗ[ℂ] S} {g : G} {s : ℂ} {Φ : S}
    (hreg : IsPuncturedRegularAt poles P s)
    (hadj : IsAdjointBoundaryFree μ E θ P z g s Φ) :
    normalizedTheta (weilThetaIntegral μ E θ) P z g s Φ = weilThetaIntegral μ E θ g s Φ := by
  rw [normalizedTheta_eq_iff hreg, hadj.2.2]

/-- **Kudla-Rallis Weil Convergence Agreement ($m > 2 r$)**: for `IsWeilConvergentRank r m`,
`(r : ℝ) / 2 < (siegelWeilPoint r m).re` and `(P s)⁻¹ * ∫ E · θ(z Φ) = ∫ E · θ(Φ)`. -/
theorem weilConvergent_normalized_eq {r m : ℕ} (hw : IsWeilConvergentRank r m)
    {poles : Set ℂ} {μ : Measure H} {E : H → ℂ → ℂ} {θ : G → H → S → ℂ}
    {P : ℂ → ℂ} {z : S →ₗ[ℂ] S} {g : G} {s : ℂ} {Φ : S}
    (hreg : IsPuncturedRegularAt poles P s)
    (hadj : IsAdjointBoundaryFree μ E θ P z g s Φ) :
    (r : ℝ) / 2 < (siegelWeilPoint r m).re ∧
      (P s)⁻¹ * (∫ h, E h s * θ g h (z Φ) ∂μ) = ∫ h, E h s * θ g h Φ ∂μ := by
  refine ⟨(weilRank_re_gt_half_rank hw).2, ?_⟩
  simpa [normalizedTheta_apply, weilThetaIntegral_apply] using
    normalizedTheta_eq_weilIntegral hreg hadj

/-- **Exact Boundary-Defect Formula**: if `weilThetaIntegral μ E θ g s (z Φ) = P s *
weilThetaIntegral μ E θ g s Φ + Δ`, then at `IsPuncturedRegularAt poles P s` the normalized ratio
deviates from `weilThetaIntegral` by `(P s)⁻¹ * Δ`. -/
theorem normalizedTheta_boundary_defect {poles : Set ℂ} {μ : Measure H} {E : H → ℂ → ℂ}
    {θ : G → H → S → ℂ} {P : ℂ → ℂ} {z : S →ₗ[ℂ] S} {g : G} {s : ℂ} {Φ : S} {Δ : ℂ}
    (hreg : IsPuncturedRegularAt poles P s)
    (hbdry : weilThetaIntegral μ E θ g s (z Φ) = P s * weilThetaIntegral μ E θ g s Φ + Δ) :
    normalizedTheta (weilThetaIntegral μ E θ) P z g s Φ - weilThetaIntegral μ E θ g s Φ =
      (P s)⁻¹ * Δ := by
  have hsum : normalizedTheta (weilThetaIntegral μ E θ) P z g s Φ =
      weilThetaIntegral μ E θ g s Φ + (P s)⁻¹ * Δ := by
    rw [normalizedTheta_eq_iff hreg, mul_add, ← mul_assoc, mul_inv_cancel₀ hreg.2, one_mul, hbdry]
  rw [hsum, add_sub_cancel_left]

end WeilAdjoint

/-! ### 5. Punctured simple-pole Laurent residue extraction at $s_0 = (m - r) / 2$ -/

/-- Punctured simple-pole residue predicate: `(s - s₀) * f s → R` along `𝓝[≠] s₀`. -/
@[expose] def HasPuncturedSimpleResidue (f : ℂ → ℂ) (s₀ R : ℂ) : Prop :=
  Tendsto (fun s : ℂ ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 R)
/-- Characterization of `HasPuncturedSimpleResidue`. -/
theorem hasPuncturedSimpleResidue_iff {f : ℂ → ℂ} {s₀ R : ℂ} :
    HasPuncturedSimpleResidue f s₀ R ↔
      Tendsto (fun s : ℂ ↦ (s - s₀) * f s) (𝓝[≠] s₀) (𝓝 R) := Iff.rfl

/-- Uniqueness of the punctured simple-pole residue on `ℂ`. -/
theorem HasPuncturedSimpleResidue.unique {f : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (h₁ : HasPuncturedSimpleResidue f s₀ R₁) (h₂ : HasPuncturedSimpleResidue f s₀ R₂) :
    R₁ = R₂ := tendsto_nhds_unique h₁ h₂

/-- Additivity of punctured simple-pole residues at `s₀`. -/
theorem HasPuncturedSimpleResidue.add {f₁ f₂ : ℂ → ℂ} {s₀ R₁ R₂ : ℂ}
    (h₁ : HasPuncturedSimpleResidue f₁ s₀ R₁) (h₂ : HasPuncturedSimpleResidue f₂ s₀ R₂) :
    HasPuncturedSimpleResidue (fun s : ℂ ↦ f₁ s + f₂ s) s₀ (R₁ + R₂) := by
  rw [hasPuncturedSimpleResidue_iff]
  have hfun : (fun s : ℂ ↦ (s - s₀) * (f₁ s + f₂ s)) =
      fun s : ℂ ↦ (s - s₀) * f₁ s + (s - s₀) * f₂ s := funext fun s ↦ by ring
  rw [hfun]; exact Filter.Tendsto.add h₁ h₂

/-- Scalar linearity of punctured simple-pole residues at `s₀`. -/
theorem HasPuncturedSimpleResidue.smul {f : ℂ → ℂ} {s₀ R : ℂ} (c : ℂ)
    (hf : HasPuncturedSimpleResidue f s₀ R) :
    HasPuncturedSimpleResidue (fun s : ℂ ↦ c * f s) s₀ (c * R) := by
  rw [hasPuncturedSimpleResidue_iff]
  have hfun : (fun s : ℂ ↦ (s - s₀) * (c * f s)) = fun s : ℂ ↦ c * ((s - s₀) * f s) :=
    funext fun s ↦ by ring
  rw [hfun]; exact Filter.Tendsto.const_mul c hf

/-- Any function `f : ℂ → ℂ` continuous at `s₀` has zero punctured simple-pole residue at `s₀`. -/
theorem hasResidue_zero_of_continuousAt {f : ℂ → ℂ} {s₀ : ℂ} (hf : ContinuousAt f s₀) :
    HasPuncturedSimpleResidue f s₀ 0 := by
  rw [hasPuncturedSimpleResidue_iff]
  have hc : ContinuousAt (fun s : ℂ ↦ s - s₀) s₀ := continuousAt_id.sub continuousAt_const
  have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
    simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  simpa [zero_mul] using hsub.mul (hf.tendsto.mono_left nhdsWithin_le_nhds)

/-- Two-term punctured Laurent decomposition via `dslope`: at every `s ≠ s₀`,
`(s - s₀)⁻¹ * F s = (s - s₀)⁻¹ * F s₀ + dslope F s₀ s`. -/
theorem punctured_laurent_dslope_eq (F : ℂ → ℂ) {s s₀ : ℂ} (hs : s ≠ s₀) :
    (s - s₀)⁻¹ * F s = (s - s₀)⁻¹ * F s₀ + dslope F s₀ s := by
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  have hd : (s - s₀) * dslope F s₀ s = F s - F s₀ := by
    simpa [smul_eq_mul] using sub_smul_dslope F s₀ s
  field_simp [hsub]; linear_combination -hd

/-- When `F : ℂ → ℂ` is continuous at `s₀`, `s ↦ (s - s₀)⁻¹ * F s` has punctured residue `F s₀`. -/
theorem hasResidue_inv_sub_mul_of_cont {F : ℂ → ℂ} {s₀ : ℂ} (hF : ContinuousAt F s₀) :
    HasPuncturedSimpleResidue (fun s : ℂ ↦ (s - s₀)⁻¹ * F s) s₀ (F s₀) := by
  rw [hasPuncturedSimpleResidue_iff]
  have hev : (fun s : ℂ ↦ (s - s₀) * ((s - s₀)⁻¹ * F s)) =ᶠ[𝓝[≠] s₀] F := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]
  exact (hF.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- When `F : ℂ → ℂ` is complex-differentiable at `s₀`, `dslope F s₀` converges along `𝓝[≠] s₀` to
`deriv F s₀`. -/
theorem tendsto_dslope_nhdsNE_deriv {F : ℂ → ℂ} {s₀ : ℂ} (hF : DifferentiableAt ℂ F s₀) :
    Tendsto (dslope F s₀) (𝓝[≠] s₀) (𝓝 (deriv F s₀)) := by
  have ht := (continuousAt_dslope_same.mpr hF).tendsto.mono_left (nhdsWithin_le_nhds (s := {s₀}ᶜ))
  rwa [dslope_same] at ht

/-- Eventual punctured regularity near an isolated pole `s₀` when `ContinuousAt P s₀`, `P s₀ ≠ 0`,
and `poles` avoids `𝓝[≠] s₀`. -/
theorem eventually_nhdsNE_regular_of_cont {poles : Set ℂ} {P : ℂ → ℂ} {s₀ : ℂ}
    (hP_cont : ContinuousAt P s₀) (hP₀ : P s₀ ≠ 0) (hpoles : ∀ᶠ s in 𝓝[≠] s₀, s ∉ poles) :
    ∀ᶠ s in 𝓝[≠] s₀, IsPuncturedRegularAt poles P s := by
  have hP_ev : ∀ᶠ s in 𝓝[≠] s₀, P s ≠ 0 :=
    (hP_cont.eventually_ne hP₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpoles, hP_ev] with s hs hPs; exact ⟨hs, hPs⟩

section ResidueExtraction

variable {G S : Type*} [AddCommGroup S] [Module ℂ S]

/-- **Punctured Simple-Pole Residue of `normalizedTheta`**: if `J g · (z Φ)` has punctured residue
`R_z` at `s₀`, `P` is continuous at `s₀`, and `P s₀ ≠ 0`, then `normalizedTheta J P z g · Φ` has
punctured residue `(P s₀)⁻¹ * R_z` at `s₀`. -/
theorem hasResidue_normalizedTheta (J : G → ℂ → S → ℂ) {P : ℂ → ℂ} (z : S →ₗ[ℂ] S)
    (g : G) {s₀ R_z : ℂ} (Φ : S)
    (hres : HasPuncturedSimpleResidue (fun s : ℂ ↦ J g s (z Φ)) s₀ R_z)
    (hP_cont : ContinuousAt P s₀) (hP₀ : P s₀ ≠ 0) :
    HasPuncturedSimpleResidue (fun s : ℂ ↦ normalizedTheta J P z g s Φ) s₀ ((P s₀)⁻¹ * R_z) := by
  rw [hasPuncturedSimpleResidue_iff]
  have hinv : Tendsto (fun s : ℂ ↦ (P s)⁻¹) (𝓝[≠] s₀) (𝓝 ((P s₀)⁻¹)) :=
    (hP_cont.inv₀ hP₀).tendsto.mono_left nhdsWithin_le_nhds
  have hfun : (fun s : ℂ ↦ (P s)⁻¹ * ((s - s₀) * J g s (z Φ))) =
      fun s : ℂ ↦ (s - s₀) * normalizedTheta J P z g s Φ := funext fun s ↦ by
    rw [normalizedTheta_apply]; ring
  exact (hinv.mul hres).congr fun s ↦ congrFun hfun s

/-- **Punctured Residue Extraction at $s_0 = (m - r) / 2$** along `𝓝[≠] (siegelWeilPoint r m)`. -/
theorem tendsto_siegelWeil_residue (r m : ℕ) (J : G → ℂ → S → ℂ) {P : ℂ → ℂ} (z : S →ₗ[ℂ] S)
    (g : G) {R_z : ℂ} (Φ : S)
    (hres : Tendsto (fun s : ℂ ↦ (s - siegelWeilPoint r m) * J g s (z Φ))
      (𝓝[≠] (siegelWeilPoint r m)) (𝓝 R_z))
    (hP_cont : ContinuousAt P (siegelWeilPoint r m))
    (hP₀ : P (siegelWeilPoint r m) ≠ 0) :
    Tendsto (fun s : ℂ ↦ (s - siegelWeilPoint r m) * normalizedTheta J P z g s Φ)
      (𝓝[≠] (siegelWeilPoint r m)) (𝓝 ((P (siegelWeilPoint r m))⁻¹ * R_z)) :=
  hasResidue_normalizedTheta J z g Φ hres hP_cont hP₀

/-- **Division-Free Cross-Multiplier Identity for Punctured Residues**: for a commuting regularizer
pair with continuous multipliers at `s₀`, `P₂ s₀ * R₁ = P₁ s₀ * R₂`. -/
theorem residue_cross_mul_eq {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hpair : IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂) (g : G)
    {s₀ R₁ R₂ : ℂ} (Φ : S) (hpoles : ∀ᶠ s in 𝓝[≠] s₀, s ∉ poles)
    (hcont₁ : ContinuousAt P₁ s₀) (hcont₂ : ContinuousAt P₂ s₀)
    (hres₁ : HasPuncturedSimpleResidue (fun s : ℂ ↦ J g s (z₁ Φ)) s₀ R₁)
    (hres₂ : HasPuncturedSimpleResidue (fun s : ℂ ↦ J g s (z₂ Φ)) s₀ R₂) :
    P₂ s₀ * R₁ = P₁ s₀ * R₂ := by
  have hlim₁ := (hcont₂.tendsto.mono_left nhdsWithin_le_nhds).mul hres₁
  have hlim₂ := (hcont₁.tendsto.mono_left nhdsWithin_le_nhds).mul hres₂
  have hev : (fun s : ℂ ↦ P₂ s * ((s - s₀) * J g s (z₁ Φ))) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ P₁ s * ((s - s₀) * J g s (z₂ Φ)) := by
    filter_upwards [hpoles] with s hs
    linear_combination (s - s₀) * regularizer_cross_mul_eq hpair g hs Φ
  exact tendsto_nhds_unique (hlim₁.congr' hev) hlim₂

/-- Certified canonical simple-pole residue predicate for `(J, P, z)` at `(g, Φ, s₀)` with raw
regularizer residue `R_z`. -/
@[expose] def HasCanonicalThetaResidue (J : G → ℂ → S → ℂ) (P : ℂ → ℂ) (z : S →ₗ[ℂ] S)
    (g : G) (Φ : S) (s₀ R_z : ℂ) : Prop :=
  ContinuousAt P s₀ ∧ P s₀ ≠ 0 ∧ HasPuncturedSimpleResidue (fun s : ℂ ↦ J g s (z Φ)) s₀ R_z ∧
    HasPuncturedSimpleResidue (fun s : ℂ ↦ normalizedTheta J P z g s Φ) s₀ ((P s₀)⁻¹ * R_z)
/-- Characterization of `HasCanonicalThetaResidue`. -/
theorem hasCanonicalThetaResidue_iff {J : G → ℂ → S → ℂ} {P : ℂ → ℂ}
    {z : S →ₗ[ℂ] S} {g : G} {Φ : S} {s₀ R_z : ℂ} :
    HasCanonicalThetaResidue J P z g Φ s₀ R_z ↔
      ContinuousAt P s₀ ∧ P s₀ ≠ 0 ∧ HasPuncturedSimpleResidue (fun s : ℂ ↦ J g s (z Φ)) s₀ R_z ∧
        HasPuncturedSimpleResidue
          (fun s : ℂ ↦ normalizedTheta J P z g s Φ) s₀ ((P s₀)⁻¹ * R_z) := Iff.rfl

/-- Constructor deriving `HasCanonicalThetaResidue` from continuity of `P` at `s₀`, `P s₀ ≠ 0`,
and `(s - s₀) * J g s (z Φ) → R_z`. -/
theorem hasCanonicalThetaResidue_mk (J : G → ℂ → S → ℂ) {P : ℂ → ℂ} (z : S →ₗ[ℂ] S) (g : G)
    (Φ : S) {s₀ R_z : ℂ} (hcont : ContinuousAt P s₀) (hP₀ : P s₀ ≠ 0)
    (hres : HasPuncturedSimpleResidue (fun s : ℂ ↦ J g s (z Φ)) s₀ R_z) :
    HasCanonicalThetaResidue J P z g Φ s₀ R_z :=
  ⟨hcont, hP₀, hres, hasResidue_normalizedTheta J z g Φ hres hcont hP₀⟩

/-- **Canonical Operator-Independence of Normalized Residues**: for commuting regularizers with
`P₁ s₀ ≠ 0` and `P₂ s₀ ≠ 0`, `(P₁ s₀)⁻¹ * R₁ = (P₂ s₀)⁻¹ * R₂`. -/
theorem normalized_residue_congr {D : Submodule ℂ S} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hpair : IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂) (g : G)
    {s₀ R₁ R₂ : ℂ} (Φ : S) (hpoles : ∀ᶠ s in 𝓝[≠] s₀, s ∉ poles)
    (hcan₁ : HasCanonicalThetaResidue J P₁ z₁ g Φ s₀ R₁)
    (hcan₂ : HasCanonicalThetaResidue J P₂ z₂ g Φ s₀ R₂) :
    (P₁ s₀)⁻¹ * R₁ = (P₂ s₀)⁻¹ * R₂ := by
  have hcross := residue_cross_mul_eq hpair g Φ hpoles hcan₁.1 hcan₂.1 hcan₁.2.2.1 hcan₂.2.2.1
  have hP₁ : P₁ s₀ ≠ 0 := hcan₁.2.1; have hP₂ : P₂ s₀ ≠ 0 := hcan₂.2.1
  field_simp [hP₁, hP₂]; linear_combination hcross

/-- **Canonical Residue Independence at $s_0 = ((m : \mathbb{C}) - (r : \mathbb{C})) / 2$**. -/
theorem siegelWeil_residue_congr (r m : ℕ) {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z₁ z₂ : S →ₗ[ℂ] S} {P₁ P₂ : ℂ → ℂ}
    (hpair : IsCommutingRegularizerPair D poles J z₁ z₂ P₁ P₂)
    (g : G) {R₁ R₂ : ℂ} (Φ : S) (hpoles : ∀ᶠ s in 𝓝[≠] (siegelWeilPoint r m), s ∉ poles)
    (hcan₁ : HasCanonicalThetaResidue J P₁ z₁ g Φ (siegelWeilPoint r m) R₁)
    (hcan₂ : HasCanonicalThetaResidue J P₂ z₂ g Φ (siegelWeilPoint r m) R₂) :
    (P₁ (siegelWeilPoint r m))⁻¹ * R₁ = (P₂ (siegelWeilPoint r m))⁻¹ * R₂ :=
  normalized_residue_congr hpair g Φ hpoles hcan₁ hcan₂

/-- Open-cover residue compatibility: any two indices `i, j : ι` of `IsRegularizerOpenCover` with
`P i s₀ ≠ 0` and `P j s₀ ≠ 0` assign identical normalized residues at `s₀`. -/
theorem openCover_residue_congr {ι : Type*} {D : Submodule ℂ S} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {z : ι → (S →ₗ[ℂ] S)} {P : ι → ℂ → ℂ}
    (hcov : IsRegularizerOpenCover D poles J z P) {i j : ι}
    (g : G) {s₀ R₁ R₂ : ℂ} (Φ : S) (hpoles : ∀ᶠ s in 𝓝[≠] s₀, s ∉ poles)
    (hcan₁ : HasCanonicalThetaResidue J (P i) (z i) g Φ s₀ R₁)
    (hcan₂ : HasCanonicalThetaResidue J (P j) (z j) g Φ s₀ R₂) :
    (P i s₀)⁻¹ * R₁ = (P j s₀)⁻¹ * R₂ :=
  normalized_residue_congr ⟨hcov.1 i j, hcov.2.1 i, hcov.2.1 j⟩ g Φ hpoles hcan₁ hcan₂

end ResidueExtraction

/-- Left automorphic $\Gamma$-invariance of the normalized Siegel-Weil residue at `s₀(r, m)`. -/
theorem siegelWeil_residue_left_inv {G S : Type*} [Group G] [AddCommGroup S] [Module ℂ S]
    [DistribMulAction G S] (r m : ℕ) {Γ : Subgroup G} {poles : Set ℂ} {J : G → ℂ → S → ℂ}
    {P : ℂ → ℂ} {z : S →ₗ[ℂ] S} (hJ : IsAutomorphicThetaPairing Γ poles J) {γ : G} (hγ : γ ∈ Γ)
    (g : G) (Φ : S) {R₁ R₂ : ℂ} (hpoles : ∀ᶠ s in 𝓝[≠] (siegelWeilPoint r m), s ∉ poles)
    (hcan₁ : HasCanonicalThetaResidue J P z (γ * g) Φ (siegelWeilPoint r m) R₁)
    (hcan₂ : HasCanonicalThetaResidue J P z g Φ (siegelWeilPoint r m) R₂) :
    (P (siegelWeilPoint r m))⁻¹ * R₁ = (P (siegelWeilPoint r m))⁻¹ * R₂ := by
  have hev : (fun s : ℂ ↦ (s - siegelWeilPoint r m) * normalizedTheta J P z (γ * g) s Φ) =ᶠ[
      𝓝[≠] (siegelWeilPoint r m)]
      fun s : ℂ ↦ (s - siegelWeilPoint r m) * normalizedTheta J P z g s Φ := by
    filter_upwards [hpoles] with s hs; rw [normalizedTheta_left_invariant P z hJ hγ g hs Φ]
  exact HasPuncturedSimpleResidue.unique (hcan₁.2.2.2.congr' hev) hcan₂.2.2.2

/-- Right Weil $G$-equivariance of the normalized Siegel-Weil residue at `s₀(r, m)`. -/
theorem siegelWeil_residue_equivariant {G S : Type*} [Group G] [AddCommGroup S] [Module ℂ S]
    [DistribMulAction G S] [SMulCommClass G ℂ S] (r m : ℕ) {Γ : Subgroup G} {poles : Set ℂ}
    {J : G → ℂ → S → ℂ} {P : ℂ → ℂ}
    (z : (Representation.ofDistribMulAction ℂ G S).IntertwiningMap
      (Representation.ofDistribMulAction ℂ G S))
    (hJ : IsAutomorphicThetaPairing Γ poles J) (g₁ g₂ : G) (Φ : S) {R₁ R₂ : ℂ}
    (hpoles : ∀ᶠ s in 𝓝[≠] (siegelWeilPoint r m), s ∉ poles)
    (hcan₁ : HasCanonicalThetaResidue J P z.toLinearMap (g₁ * g₂) Φ (siegelWeilPoint r m) R₁)
    (hcan₂ : HasCanonicalThetaResidue J P z.toLinearMap g₁ (g₂ • Φ) (siegelWeilPoint r m) R₂) :
    (P (siegelWeilPoint r m))⁻¹ * R₁ = (P (siegelWeilPoint r m))⁻¹ * R₂ := by
  have hev : (fun s : ℂ ↦
        (s - siegelWeilPoint r m) * normalizedTheta J P z.toLinearMap (g₁ * g₂) s Φ) =ᶠ[
      𝓝[≠] (siegelWeilPoint r m)]
      fun s : ℂ ↦
        (s - siegelWeilPoint r m) * normalizedTheta J P z.toLinearMap g₁ s (g₂ • Φ) := by
    filter_upwards [hpoles] with s hs; rw [normalizedTheta_weil_equivariant P z hJ g₁ g₂ hs Φ]
  exact HasPuncturedSimpleResidue.unique (hcan₁.2.2.2.congr' hev) hcan₂.2.2.2

/-! ### 6. Concrete closed ground models ($r = 1, 2, 3, 4$) and sharpness theorems -/

/-- Concrete Weil-convergent rank-1 unitary dual-pair `(r, m) = (1, 3)` ($s_0 = 1$). -/
@[expose] def unitaryPairR1M3 : ℕ × ℕ := (1, 3)
/-- Concrete Weil-convergent unitary dual-pair rank `(r, m) = (2, 5)` ($s_0 = 3 / 2$). -/
@[expose] def unitaryPairR2M5 : ℕ × ℕ := (2, 5)
/-- Concrete Weil-convergent parity-even unitary rank `(r, m) = (2, 6)` ($s_0 = 2$). -/
@[expose] def unitaryPairR2M6 : ℕ × ℕ := (2, 6)
/-- Concrete Weil-convergent rank-3 unitary dual-pair `(r, m) = (3, 7)` ($s_0 = 2$). -/
@[expose] def unitaryPairR3M7 : ℕ × ℕ := (3, 7)
/-- Concrete Weil-convergent rank-4 unitary dual-pair `(r, m) = (4, 9)` ($s_0 = 5 / 2$). -/
@[expose] def unitaryPairR4M9 : ℕ × ℕ := (4, 9)
/-- Complementary boundary unitary rank `(r, m) = (2, 4)` ($m = 2 r = 4$, $s_0 = 1$). -/
@[expose] def criticalPairR2M4 : ℕ × ℕ := (2, 4)
/-- Complementary subcritical unitary rank `(r, m) = (3, 5)` ($m = 5 < 6 = 2 r$, $s_0 = 1$). -/
@[expose] def subcriticalPairR3M5 : ℕ × ℕ := (3, 5)

/-- First model spectral polynomial multiplier $P_A(s) = s^2 - 1$ (roots $\pm 1$). -/
@[expose] noncomputable def casimirShiftMulA : ℂ → ℂ := fun s : ℂ ↦ s ^ 2 - 1
/-- Second model spectral polynomial multiplier $P_B(s) = s^2 - 4$ (roots $\pm 2$). -/
@[expose] noncomputable def casimirShiftMulB : ℂ → ℂ := fun s : ℂ ↦ s ^ 2 - 4

/-- Spectral multiplication regularizer `(spectralRegOpA Φ)(w) = (w^2 - 1) Φ(w)` on `ℂ → ℂ`. -/
@[expose] noncomputable def spectralRegOpA : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun Φ w := (w ^ 2 - 1) * Φ w
  map_add' Φ₁ Φ₂ := funext fun w ↦ mul_add (w ^ 2 - 1) (Φ₁ w) (Φ₂ w)
  map_smul' c Φ := funext fun w ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_left_comm]

/-- Spectral multiplication regularizer `(spectralRegOpB Φ)(w) = (w^2 - 4) Φ(w)` on `ℂ → ℂ`. -/
@[expose] noncomputable def spectralRegOpB : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun Φ w := (w ^ 2 - 4) * Φ w
  map_add' Φ₁ Φ₂ := funext fun w ↦ mul_add (w ^ 2 - 4) (Φ₁ w) (Φ₂ w)
  map_smul' c Φ := funext fun w ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_left_comm]

/-- Concrete meromorphic pairing at `(r, m) = (2, 5)` ($s_0 = 3 / 2$) on `G = ℂˣ` and `S = (ℂ → ℂ)`
evaluated on `s ≠ 3 / 2` via `(g : ℂ) * ((s - siegelWeilPoint 2 5)⁻¹ * Φ s)`. -/
@[expose] noncomputable def modelPolePairingR2M5 : ℂˣ → ℂ → (ℂ → ℂ) → ℂ :=
  fun g s Φ ↦ (g : ℂ) * ((s - siegelWeilPoint 2 5)⁻¹ * Φ s)

/-- Linear spectral shift multiplier $P_{\mathrm{lin}}(s) = s + 2$ on `ℂ`. -/
@[expose] noncomputable def linearShiftMul : ℂ → ℂ := fun s : ℂ ↦ s + 2

/-- Linear spectral regularizer `(linearShiftRegOp Φ)(w) = (w + 2) * Φ(w)` on `ℂ → ℂ`. -/
@[expose] noncomputable def linearShiftRegOp : (ℂ → ℂ) →ₗ[ℂ] (ℂ → ℂ) where
  toFun Φ w := (w + 2) * Φ w
  map_add' Φ₁ Φ₂ := funext fun w ↦ mul_add (w + 2) (Φ₁ w) (Φ₂ w)
  map_smul' c Φ := funext fun w ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    mul_left_comm]

/-- Diagonal linear operator `(u, v) ↦ (2 u, 3 v)` on `ℂ × ℂ` with distinct eigenvalues. -/
@[expose] noncomputable def diagTestOp : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun x := (2 * x.1, 3 * x.2)
  map_add' x y := Prod.ext (by simp [mul_add]) (by simp [mul_add])
  map_smul' c x := Prod.ext (by simp [mul_left_comm]) (by simp [mul_left_comm])

/-- Upper-triangular shear operator `(u, v) ↦ (u + v, v)` on `ℂ × ℂ`. -/
@[expose] noncomputable def shearNoncommOp : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) where
  toFun x := (x.1 + x.2, x.2)
  map_add' x y := Prod.ext (by simp [add_add_add_comm]) rfl
  map_smul' c x := Prod.ext (by simp [mul_add]) rfl

/-- Proper regularized submodule `ker snd` inside `(ℂ → ℂ) × ℂ` consisting of vectors with
vanishing boundary defect component. -/
@[expose] noncomputable def defectDomain : Submodule ℂ ((ℂ → ℂ) × ℂ) :=
  LinearMap.ker (LinearMap.snd ℂ (ℂ → ℂ) ℂ)

/-- Projection-regularizing operator `(f, b) ↦ (spectralRegOpA f, 0)` mapping `(ℂ → ℂ) × ℂ` into
`defectDomain`. -/
@[expose] noncomputable def defectCutMulA : ((ℂ → ℂ) × ℂ) →ₗ[ℂ] ((ℂ → ℂ) × ℂ) where
  toFun Φ := (spectralRegOpA Φ.1, 0)
  map_add' Φ₁ Φ₂ := Prod.ext (spectralRegOpA.map_add Φ₁.1 Φ₂.1) (add_zero 0).symm
  map_smul' c Φ := Prod.ext (spectralRegOpA.map_smul c Φ.1) (smul_zero c).symm

/-- Projection-regularizing operator `(f, b) ↦ (linearShiftRegOp f, 0)` mapping `(ℂ → ℂ) × ℂ`
into `defectDomain`. -/
@[expose] noncomputable def defectCutMulLin : ((ℂ → ℂ) × ℂ) →ₗ[ℂ] ((ℂ → ℂ) × ℂ) where
  toFun Φ := (linearShiftRegOp Φ.1, 0)
  map_add' Φ₁ Φ₂ := Prod.ext (linearShiftRegOp.map_add Φ₁.1 Φ₂.1) (add_zero 0).symm
  map_smul' c Φ := Prod.ext (linearShiftRegOp.map_smul c Φ.1) (smul_zero c).symm

/-- Meromorphic pairing on `(ℂ → ℂ) × ℂ` carrying an unregularized boundary defect `Φ.2` outside
`defectDomain`. -/
@[expose] noncomputable def modelDefectPairingR2M5 : ℂˣ → ℂ → ((ℂ → ℂ) × ℂ) → ℂ :=
  fun g s Φ ↦ modelPolePairingR2M5 g s Φ.1 + Φ.2

/-- Closed ground verification that `(1, 3)`, `(2, 5)`, `(2, 6)`, `(3, 7)`, and `(4, 9)` all lie
in `IsWeilConvergentRank`. -/
theorem weilConvergent_ground_ranks :
    IsWeilConvergentRank unitaryPairR1M3.1 unitaryPairR1M3.2 ∧
      IsWeilConvergentRank unitaryPairR2M5.1 unitaryPairR2M5.2 ∧
      IsWeilConvergentRank unitaryPairR2M6.1 unitaryPairR2M6.2 ∧
      IsWeilConvergentRank unitaryPairR3M7.1 unitaryPairR3M7.2 ∧
      IsWeilConvergentRank unitaryPairR4M9.1 unitaryPairR4M9.2 :=
  ⟨by simp [IsWeilConvergentRank, unitaryPairR1M3],
    by simp [IsWeilConvergentRank, unitaryPairR2M5],
    by simp [IsWeilConvergentRank, unitaryPairR2M6],
    by simp [IsWeilConvergentRank, unitaryPairR3M7],
    by simp [IsWeilConvergentRank, unitaryPairR4M9]⟩

/-- Closed ground evaluation of the critical Siegel-Weil points across `(1, 3)`, `(2, 5)`, `(2, 6)`,
`(3, 7)`, `(4, 9)`, `(2, 4)`, `(3, 5)`, and over `ℚ` at `(2, 5)`. -/
theorem siegelWeilPoint_ground_values :
    siegelWeilPoint unitaryPairR1M3.1 unitaryPairR1M3.2 = 1 ∧
      siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2 = (3 : ℂ) / 2 ∧
      siegelWeilPoint unitaryPairR2M6.1 unitaryPairR2M6.2 = 2 ∧
      siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2 = 2 ∧
      siegelWeilPoint unitaryPairR4M9.1 unitaryPairR4M9.2 = (5 : ℂ) / 2 ∧
      siegelWeilPoint criticalPairR2M4.1 criticalPairR2M4.2 = 1 ∧
      siegelWeilPoint subcriticalPairR3M5.1 subcriticalPairR3M5.2 = 1 ∧
      siegelWeilBasePoint ℚ unitaryPairR2M5.1 unitaryPairR2M5.2 = (3 : ℚ) / 2 :=
  ⟨by norm_num [siegelWeilPoint, unitaryPairR1M3],
    by norm_num [siegelWeilPoint, unitaryPairR2M5], by norm_num [siegelWeilPoint, unitaryPairR2M6],
    by norm_num [siegelWeilPoint, unitaryPairR3M7], by norm_num [siegelWeilPoint, unitaryPairR4M9],
    by norm_num [siegelWeilPoint, criticalPairR2M4],
    by norm_num [siegelWeilPoint, subcriticalPairR3M5],
    by norm_num [siegelWeilBasePoint, unitaryPairR2M5]⟩

/-- Closed ground realization of `IsCommutingRegularizerPair` for `spectralRegOpA` and
`spectralRegOpB` on `modelPolePairingR2M5` away from `s₀(2, 5) = 3 / 2`. -/
theorem spectralPair_commuting_r2m5 :
    IsCommutingRegularizerPair (⊤ : Submodule ℂ (ℂ → ℂ))
      ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
      modelPolePairingR2M5 spectralRegOpA spectralRegOpB casimirShiftMulA casimirShiftMulB := by
  refine ⟨fun Φ ↦ funext fun w ↦ ?_,
    ⟨fun _ ↦ Submodule.mem_top, fun g s _ Φ _ ↦ ?_⟩,
    ⟨fun _ ↦ Submodule.mem_top, fun g s _ Φ _ ↦ ?_⟩⟩
  · change (w ^ 2 - 1) * ((w ^ 2 - 4) * Φ w) = (w ^ 2 - 4) * ((w ^ 2 - 1) * Φ w); ring
  · dsimp [modelPolePairingR2M5, spectralRegOpA, casimirShiftMulA]; ring
  · dsimp [modelPolePairingR2M5, spectralRegOpB, casimirShiftMulB]; ring

/-- Proper-domain ground witness: `defectDomain ≠ ⊤`, `modelDefectPairingR2M5` fails global
intertwining outside `defectDomain`, yet `(defectCutMulA, defectCutMulLin)` is a commuting pair
on `defectDomain` with equal normalized values even off `defectDomain`. -/
theorem properDomain_commuting_defect_r2m5 :
    defectDomain ≠ ⊤ ∧
      modelDefectPairingR2M5 (1 : ℂˣ) 2 (defectCutMulA (0, 1)) ≠
        casimirShiftMulA 2 * modelDefectPairingR2M5 (1 : ℂˣ) 2 (0, 1) ∧
      IsCommutingRegularizerPair defectDomain
        ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
        modelDefectPairingR2M5 defectCutMulA defectCutMulLin casimirShiftMulA linearShiftMul ∧
      normalizedTheta modelDefectPairingR2M5 casimirShiftMulA defectCutMulA (1 : ℂˣ) 2
          (fun w ↦ w + 1, 7) =
        normalizedTheta modelDefectPairingR2M5 linearShiftMul defectCutMulLin (1 : ℂˣ) 2
          (fun w ↦ w + 1, 7) := by
  have hpair : IsCommutingRegularizerPair defectDomain
      ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
      modelDefectPairingR2M5 defectCutMulA defectCutMulLin casimirShiftMulA linearShiftMul := by
    refine ⟨fun Φ ↦ Prod.ext (funext fun w ↦ ?_) rfl,
      ⟨fun Φ ↦ by simp [defectDomain, defectCutMulA], fun g s _ Ψ hΨ ↦ ?_⟩,
      ⟨fun Φ ↦ by simp [defectDomain, defectCutMulLin], fun g s _ Ψ hΨ ↦ ?_⟩⟩
    · change (w ^ 2 - 1) * ((w + 2) * Φ.1 w) = (w + 2) * ((w ^ 2 - 1) * Φ.1 w); ring
    · have hΨ0 : Ψ.2 = 0 := by simpa [defectDomain] using hΨ
      change modelPolePairingR2M5 g s (spectralRegOpA Ψ.1) + 0 =
        casimirShiftMulA s * (modelPolePairingR2M5 g s Ψ.1 + Ψ.2)
      rw [hΨ0, add_zero, add_zero]
      change (g : ℂ) * ((s - siegelWeilPoint 2 5)⁻¹ * ((s ^ 2 - 1) * Ψ.1 s)) =
        (s ^ 2 - 1) * ((g : ℂ) * ((s - siegelWeilPoint 2 5)⁻¹ * Ψ.1 s)); ring
    · have hΨ0 : Ψ.2 = 0 := by simpa [defectDomain] using hΨ
      change modelPolePairingR2M5 g s (linearShiftRegOp Ψ.1) + 0 =
        linearShiftMul s * (modelPolePairingR2M5 g s Ψ.1 + Ψ.2)
      rw [hΨ0, add_zero, add_zero]
      change (g : ℂ) * ((s - siegelWeilPoint 2 5)⁻¹ * ((s + 2) * Ψ.1 s)) =
        (s + 2) * ((g : ℂ) * ((s - siegelWeilPoint 2 5)⁻¹ * Ψ.1 s)); ring
  refine ⟨?_, ?_, hpair, ?_⟩
  · intro htop
    have hmem : ((0, 1) : (ℂ → ℂ) × ℂ) ∈ defectDomain := htop ▸ Submodule.mem_top
    simp [defectDomain] at hmem
  · change modelPolePairingR2M5 (1 : ℂˣ) 2 (spectralRegOpA 0) + 0 ≠
      casimirShiftMulA 2 * (modelPolePairingR2M5 (1 : ℂˣ) 2 0 + 1)
    dsimp [modelPolePairingR2M5, spectralRegOpA, casimirShiftMulA]; norm_num
  · refine normalizedTheta_eq_of_commute hpair (1 : ℂˣ)
      (by norm_num [siegelWeilPoint, unitaryPairR2M5])
      (by norm_num [casimirShiftMulA]) (by norm_num [linearShiftMul]) (fun w ↦ w + 1, 7)

/-- Closed ground realization of a 2-chart `IsRegularizerOpenCover` over `ℂ \ {3 / 2}` from
`(spectralRegOpA, casimirShiftMulA)` and `(spectralRegOpB, casimirShiftMulB)`. -/
theorem spectralCover_openCover_r2m5 :
    IsRegularizerOpenCover (⊤ : Submodule ℂ (ℂ → ℂ))
      ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
      modelPolePairingR2M5 (fun b : Bool ↦ cond b spectralRegOpA spectralRegOpB)
      (fun b : Bool ↦ cond b casimirShiftMulA casimirShiftMulB) := by
  have hpair := spectralPair_commuting_r2m5
  refine ⟨fun i j Φ ↦ ?_, fun i ↦ Bool.rec hpair.2.2 hpair.2.1 i, fun s _ ↦ ?_⟩
  · cases i
    · exact Bool.rec rfl (hpair.1 Φ).symm j
    · exact Bool.rec (hpair.1 Φ) rfl j
  · by_cases hA : casimirShiftMulA s = 0
    · refine ⟨false, fun hB : casimirShiftMulB s = 0 ↦ ?_⟩
      have hdiff : casimirShiftMulA s - casimirShiftMulB s = 3 := by
        change (s ^ 2 - 1) - (s ^ 2 - 4) = 3; ring
      rw [hA, hB, sub_self] at hdiff; norm_num at hdiff
    · exact ⟨true, hA⟩

/-- Closed ground verification of `IsAutomorphicThetaPairing` and `Representation.IsIntertwiningMap`
for `modelPolePairingR2M5`, `spectralRegOpA`, and `spectralRegOpB` under `ℂˣ`. -/
theorem modelPairing_automorphic_r2m5 :
    IsAutomorphicThetaPairing (⊥ : Subgroup ℂˣ)
        ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ) modelPolePairingR2M5 ∧
      (Representation.ofDistribMulAction ℂ ℂˣ (ℂ → ℂ)).IsIntertwiningMap
        (Representation.ofDistribMulAction ℂ ℂˣ (ℂ → ℂ)) spectralRegOpA ∧
      (Representation.ofDistribMulAction ℂ ℂˣ (ℂ → ℂ)).IsIntertwiningMap
        (Representation.ofDistribMulAction ℂ ℂˣ (ℂ → ℂ)) spectralRegOpB := by
  refine ⟨⟨fun γ hγ g s _ Φ ↦ by rw [Subgroup.mem_bot.mp hγ, one_mul],
      fun g₁ g₂ s _ Φ ↦ ?_, fun g s _ c Φ₁ Φ₂ ↦ ?_⟩,
    ⟨fun g Φ ↦ funext fun w ↦ ?_⟩, ⟨fun g Φ ↦ funext fun w ↦ ?_⟩⟩
  · dsimp [modelPolePairingR2M5]; simp only [Units.smul_def, smul_eq_mul]; ring
  · dsimp [modelPolePairingR2M5]; ring
  · simp only [Representation.ofDistribMulAction_apply_apply]
    change (w ^ 2 - 1) * ((g : ℂ) * Φ w) = (g : ℂ) * ((w ^ 2 - 1) * Φ w); ring
  · simp only [Representation.ofDistribMulAction_apply_apply]
    change (w ^ 2 - 4) * ((g : ℂ) * Φ w) = (g : ℂ) * ((w ^ 2 - 4) * Φ w); ring

/-- Closed ground verification of `IsPuncturedRegularAt` on complementary Siegel-Weil points:
`casimirShiftMulA` at `s₀(3, 7) = 2` and `casimirShiftMulB` at `s₀(2, 4) = 1`. -/
theorem isPuncturedRegular_casimir_r2m5 :
    IsPuncturedRegularAt ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
        casimirShiftMulA (siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2) ∧
      IsPuncturedRegularAt ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
        casimirShiftMulB (siegelWeilPoint criticalPairR2M4.1 criticalPairR2M4.2) :=
  ⟨⟨by norm_num [siegelWeilPoint, unitaryPairR2M5, unitaryPairR3M7],
      by norm_num [casimirShiftMulA, siegelWeilPoint, unitaryPairR3M7]⟩,
    ⟨by norm_num [siegelWeilPoint, unitaryPairR2M5, criticalPairR2M4],
      by norm_num [casimirShiftMulB, siegelWeilPoint, criticalPairR2M4]⟩⟩

/-- Closed ground realization of `HasCanonicalThetaResidue` at `s₀(2, 5) = 3 / 2` for both
`spectralRegOpA` and `spectralRegOpB`, confirming equality of their normalized residues `5 / 2`. -/
theorem modelPairing_canonicalResidue :
    HasCanonicalThetaResidue modelPolePairingR2M5 casimirShiftMulA spectralRegOpA (1 : ℂˣ)
        (fun w : ℂ ↦ w + 1) (siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2)
        ((5 : ℂ) / 4 * ((5 : ℂ) / 2)) ∧
      HasCanonicalThetaResidue modelPolePairingR2M5 casimirShiftMulB spectralRegOpB (1 : ℂˣ)
        (fun w : ℂ ↦ w + 1) (siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2)
        ((-(7 : ℂ) / 4) * ((5 : ℂ) / 2)) ∧
      (casimirShiftMulA (siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2))⁻¹ *
          ((5 : ℂ) / 4 * ((5 : ℂ) / 2)) = (5 : ℂ) / 2 := by
  have hs₀ : siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2 = (3 : ℂ) / 2 := by
    norm_num [siegelWeilPoint, unitaryPairR2M5]
  have hcontA : ContinuousAt casimirShiftMulA ((3 : ℂ) / 2) :=
    ((continuous_pow 2).sub continuous_const).continuousAt
  have hcontB : ContinuousAt casimirShiftMulB ((3 : ℂ) / 2) :=
    ((continuous_pow 2).sub continuous_const).continuousAt
  refine ⟨?_, ?_, ?_⟩
  · rw [hs₀]
    refine hasCanonicalThetaResidue_mk modelPolePairingR2M5 spectralRegOpA (1 : ℂˣ)
      (fun w : ℂ ↦ w + 1) hcontA (by norm_num [casimirShiftMulA]) ?_
    have hEqFn : (fun s : ℂ ↦ modelPolePairingR2M5 1 s (spectralRegOpA (fun w : ℂ ↦ w + 1))) =
        fun s : ℂ ↦ (s - (3 : ℂ) / 2)⁻¹ * ((s ^ 2 - 1) * (s + 1)) := funext fun s ↦ by
      dsimp [modelPolePairingR2M5, spectralRegOpA, siegelWeilPoint]; norm_num
    rw [hEqFn, show ((5 : ℂ) / 4 * ((5 : ℂ) / 2)) = (((3 : ℂ) / 2) ^ 2 - 1) * ((3 : ℂ) / 2 + 1)
      by norm_num]
    exact hasResidue_inv_sub_mul_of_cont
      (hcontA.mul (continuous_id.add continuous_const).continuousAt)
  · rw [hs₀]
    refine hasCanonicalThetaResidue_mk modelPolePairingR2M5 spectralRegOpB (1 : ℂˣ)
      (fun w : ℂ ↦ w + 1) hcontB (by norm_num [casimirShiftMulB]) ?_
    have hEqFn : (fun s : ℂ ↦ modelPolePairingR2M5 1 s (spectralRegOpB (fun w : ℂ ↦ w + 1))) =
        fun s : ℂ ↦ (s - (3 : ℂ) / 2)⁻¹ * ((s ^ 2 - 4) * (s + 1)) := funext fun s ↦ by
      dsimp [modelPolePairingR2M5, spectralRegOpB, siegelWeilPoint]; norm_num
    rw [hEqFn, show ((-(7 : ℂ) / 4) * ((5 : ℂ) / 2)) = (((3 : ℂ) / 2) ^ 2 - 4) * ((3 : ℂ) / 2 + 1)
      by norm_num]
    exact hasResidue_inv_sub_mul_of_cont
      (hcontB.mul (continuous_id.add continuous_const).continuousAt)
  · rw [hs₀]; norm_num [casimirShiftMulA]

/-- Closed Bochner-integral realization of `IsAdjointBoundaryFree` and exact Weil integral
agreement at `s₀(2, 5) = 3 / 2` over `Measure.dirac (siegelWeilPoint 2 5)`. -/
theorem weilBoundaryFree_dirac_r2m5 :
    IsAdjointBoundaryFree (Measure.dirac (siegelWeilPoint 2 5)) (fun h s : ℂ ↦ h + s)
        (fun (g : ℂˣ) (h : ℂ) (Φ : ℂ → ℂ) ↦ (g : ℂ) * Φ h) linearShiftMul
        linearShiftRegOp (1 : ℂˣ) (siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2)
        (fun w : ℂ ↦ w + 1) ∧
      normalizedTheta (weilThetaIntegral (Measure.dirac (siegelWeilPoint 2 5))
          (fun h s : ℂ ↦ h + s) (fun (g : ℂˣ) (h : ℂ) (Φ : ℂ → ℂ) ↦ (g : ℂ) * Φ h))
        linearShiftMul linearShiftRegOp (1 : ℂˣ)
        (siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2) (fun w : ℂ ↦ w + 1) =
        (15 : ℂ) / 2 := by
  have hadj : IsAdjointBoundaryFree (Measure.dirac (siegelWeilPoint 2 5)) (fun h s : ℂ ↦ h + s)
      (fun (g : ℂˣ) (h : ℂ) (Φ : ℂ → ℂ) ↦ (g : ℂ) * Φ h) linearShiftMul
      linearShiftRegOp (1 : ℂˣ) (siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2)
      (fun w : ℂ ↦ w + 1) := by
    refine ⟨integrable_dirac eNorm_lt_top, integrable_dirac eNorm_lt_top, ?_⟩
    rw [weilThetaIntegral_apply, weilThetaIntegral_apply, integral_dirac, integral_dirac]
    dsimp [linearShiftRegOp, linearShiftMul, unitaryPairR2M5]; ring
  refine ⟨hadj, ?_⟩
  have hreg : IsPuncturedRegularAt (∅ : Set ℂ) linearShiftMul
      (siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2) :=
    ⟨Set.notMem_empty _, by norm_num [linearShiftMul, siegelWeilPoint, unitaryPairR2M5]⟩
  rw [normalizedTheta_eq_weilIntegral hreg hadj, weilThetaIntegral_apply, integral_dirac]
  norm_num [siegelWeilPoint, unitaryPairR2M5]

/-- **Sharpness of the Weil Convergence Bound**: whenever `m ≤ 2 * r`, `(r, m)` lies outside
`IsWeilConvergentRank`. -/
theorem not_isWeilConvergentRank_of_le {r m : ℕ} (hle : m ≤ 2 * r) :
    ¬ IsWeilConvergentRank r m := fun hw ↦ by linarith [hw.2]

/-- Concrete non-convergence rank sharpness: neither `(2, 4)` nor `(3, 5)` satisfies
`IsWeilConvergentRank`. -/
theorem not_isWeilConvergentRank_r2m4 :
    ¬ IsWeilConvergentRank criticalPairR2M4.1 criticalPairR2M4.2 ∧
      ¬ IsWeilConvergentRank subcriticalPairR3M5.1 subcriticalPairR3M5.2 :=
  ⟨not_isWeilConvergentRank_of_le (by norm_num [criticalPairR2M4]),
    not_isWeilConvergentRank_of_le (by norm_num [subcriticalPairR3M5])⟩

/-- **Sharpness of Nonvanishing Multiplier Guard**: `casimirShiftMulA` fails `IsPuncturedRegularAt`
at `s₀(2, 4) = 1`, while `casimirShiftMulB` fails `IsPuncturedRegularAt` at `s₀(2, 6) = 2`. -/
theorem not_isPuncturedRegularAt_r2m4 :
    ¬ IsPuncturedRegularAt
        ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
        casimirShiftMulA (siegelWeilPoint criticalPairR2M4.1 criticalPairR2M4.2) ∧
      ¬ IsPuncturedRegularAt
        ({siegelWeilPoint unitaryPairR2M5.1 unitaryPairR2M5.2} : Set ℂ)
        casimirShiftMulB (siegelWeilPoint unitaryPairR2M6.1 unitaryPairR2M6.2) :=
  ⟨fun hreg ↦ hreg.2 (by norm_num [casimirShiftMulA, siegelWeilPoint, criticalPairR2M4]),
    fun hreg ↦ hreg.2 (by norm_num [casimirShiftMulB, siegelWeilPoint, unitaryPairR2M6])⟩

/-- **Sharpness of Siegel Boundary Annihilation**: if a nonzero boundary defect `Δ ≠ 0` survives in
`weilThetaIntegral μ E θ g s (z Φ) = P s * weilThetaIntegral μ E θ g s Φ + Δ` at
`IsPuncturedRegularAt poles P s`, then `IsAdjointBoundaryFree` fails and `normalizedTheta` differs
from `weilThetaIntegral`. -/
theorem not_isAdjointBoundaryFree_defect {G H S : Type*} [MeasurableSpace H]
    [AddCommGroup S] [Module ℂ S] {poles : Set ℂ} {μ : Measure H} {E : H → ℂ → ℂ}
    {θ : G → H → S → ℂ} {P : ℂ → ℂ} {z : S →ₗ[ℂ] S} {g : G} {s : ℂ} {Φ : S} {Δ : ℂ}
    (hreg : IsPuncturedRegularAt poles P s)
    (hbdry : weilThetaIntegral μ E θ g s (z Φ) = P s * weilThetaIntegral μ E θ g s Φ + Δ)
    (hΔ : Δ ≠ 0) :
    ¬ IsAdjointBoundaryFree μ E θ P z g s Φ ∧
      normalizedTheta (weilThetaIntegral μ E θ) P z g s Φ ≠ weilThetaIntegral μ E θ g s Φ := by
  refine ⟨fun hadj ↦ ?_, fun hEq ↦ ?_⟩
  · rw [hadj.2.2] at hbdry; exact hΔ (by linear_combination -hbdry)
  · have hdef := normalizedTheta_boundary_defect hreg hbdry
    rw [hEq, sub_self] at hdef; exact mul_ne_zero (inv_ne_zero hreg.2) hΔ hdef.symm

/-- **Sharpness of Operator Commutativity**: `diagTestOp` and `shearNoncommOp` fail to commute at
`(0, 1) : ℂ × ℂ`, refuting `IsCommutingRegularizerPair` for every `D`, `poles`, `J`, `P₁`,
`P₂`. -/
theorem not_isCommutingPair_diag_shear :
    diagTestOp (shearNoncommOp ((0 : ℂ), (1 : ℂ))) ≠
        shearNoncommOp (diagTestOp ((0 : ℂ), (1 : ℂ))) ∧
      ∀ (D : Submodule ℂ (ℂ × ℂ)) (poles : Set ℂ) (J : ℂˣ → ℂ → (ℂ × ℂ) → ℂ)
        (P₁ P₂ : ℂ → ℂ),
        ¬ IsCommutingRegularizerPair D poles J diagTestOp shearNoncommOp P₁ P₂ := by
  have hne : diagTestOp (shearNoncommOp ((0 : ℂ), (1 : ℂ))) ≠
      shearNoncommOp (diagTestOp ((0 : ℂ), (1 : ℂ))) := by
    intro hEq
    have hfst := congrArg Prod.fst hEq
    change (2 : ℂ) * (0 + 1) = 2 * 0 + 3 * 1 at hfst; norm_num at hfst
  exact ⟨hne, fun D poles J P₁ P₂ hpair ↦ hne (hpair.1 ((0 : ℂ), (1 : ℂ)))⟩

/-- Higher-rank `(r, m) = (3, 7)` meromorphic pairing on `ℂˣ` and `(ℂ → ℂ) × (ℂ → ℂ)`. -/
@[expose] noncomputable def modelPolePairingR3M7 : ℂˣ → ℂ → ((ℂ → ℂ) × (ℂ → ℂ)) → ℂ :=
  fun g s Φ ↦ (s - siegelWeilPoint 3 7)⁻¹ * ((g : ℂ) * Φ.1 s + 2 * (g : ℂ) * Φ.2 s)

/-- Closed higher-rank ground realization at `(r, m) = (3, 7)` ($s_0 = 2$) on `(ℂ → ℂ) × (ℂ → ℂ)`
and the two-point Weyl-orbit measure `δ_2 + δ_{-2}`. -/
theorem ground_rank3m7_pairing_and_weyl :
    IsAutomorphicThetaPairing (⊥ : Subgroup ℂˣ)
        ({siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2} : Set ℂ) modelPolePairingR3M7 ∧
      (Representation.ofDistribMulAction ℂ ℂˣ ((ℂ → ℂ) × (ℂ → ℂ))).IsIntertwiningMap
        (Representation.ofDistribMulAction ℂ ℂˣ ((ℂ → ℂ) × (ℂ → ℂ)))
        (spectralRegOpA.prodMap spectralRegOpA) ∧
      IsCommutingRegularizerPair (⊤ : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)))
        ({siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2} : Set ℂ)
        modelPolePairingR3M7 (spectralRegOpA.prodMap spectralRegOpA)
        (linearShiftRegOp.prodMap linearShiftRegOp) casimirShiftMulA linearShiftMul ∧
      IsRegularizerOpenCover (⊤ : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)))
        ({siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2} : Set ℂ)
        modelPolePairingR3M7
        (fun b : Bool ↦ cond b (spectralRegOpA.prodMap spectralRegOpA)
          (linearShiftRegOp.prodMap linearShiftRegOp))
        (fun b : Bool ↦ cond b casimirShiftMulA linearShiftMul) ∧
      IsAdjointBoundaryFree (Measure.dirac (2 : ℂ) + Measure.dirac (-2 : ℂ))
        (fun h s : ℂ ↦ h + 2 * s) (fun (g : ℂˣ) (h : ℂ) (Φ : ℂ → ℂ) ↦ (g : ℂ) * Φ h)
        casimirShiftMulA spectralRegOpA (1 : ℂˣ)
        (siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2) (fun w : ℂ ↦ w + 1) := by
  have hpair : IsCommutingRegularizerPair (⊤ : Submodule ℂ ((ℂ → ℂ) × (ℂ → ℂ)))
      ({siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2} : Set ℂ) modelPolePairingR3M7
      (spectralRegOpA.prodMap spectralRegOpA) (linearShiftRegOp.prodMap linearShiftRegOp)
      casimirShiftMulA linearShiftMul := by
    refine ⟨fun (Φ : (ℂ → ℂ) × (ℂ → ℂ)) ↦ ?_,
      ⟨fun _ ↦ Submodule.mem_top, fun g s _ Φ _ ↦ ?_⟩,
      ⟨fun _ ↦ Submodule.mem_top, fun g s _ Φ _ ↦ ?_⟩⟩
    · refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_) <;>
        · dsimp [spectralRegOpA, linearShiftRegOp]; ring
    · dsimp [modelPolePairingR3M7, spectralRegOpA, casimirShiftMulA]; ring
    · dsimp [modelPolePairingR3M7, linearShiftRegOp, linearShiftMul]; ring
  refine ⟨⟨fun γ hγ g s _ Φ ↦ by rw [Subgroup.mem_bot.mp hγ, one_mul],
      fun g₁ g₂ s _ Φ ↦ ?_, fun g s _ c Φ₁ Φ₂ ↦ ?_⟩,
    ⟨fun g (Φ : (ℂ → ℂ) × (ℂ → ℂ)) ↦ ?_⟩, hpair,
    ⟨fun i j Φ ↦ ?_, fun i ↦ Bool.rec hpair.2.2 hpair.2.1 i, fun s _ ↦ ?_⟩,
    ⟨(integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top),
      (integrable_dirac eNorm_lt_top).add_measure (integrable_dirac eNorm_lt_top), ?_⟩⟩
  · dsimp [modelPolePairingR3M7]; simp only [Units.smul_def, smul_eq_mul]; ring
  · dsimp [modelPolePairingR3M7]; ring
  · simp only [Representation.ofDistribMulAction_apply_apply]
    apply Prod.ext <;> exact funext fun w ↦ by
      dsimp [spectralRegOpA]; simp only [Units.smul_def, smul_eq_mul]; ring
  · cases i
    · exact Bool.rec rfl (hpair.1 Φ).symm j
    · exact Bool.rec (hpair.1 Φ) rfl j
  · by_cases hA : casimirShiftMulA s = 0
    · refine ⟨false, fun hL : linearShiftMul s = 0 ↦ ?_⟩
      have hid : casimirShiftMulA s - (s - 2) * linearShiftMul s = 3 := by
        dsimp [casimirShiftMulA, linearShiftMul]; ring
      rw [hA, hL, mul_zero, sub_zero] at hid; norm_num at hid
    · exact ⟨true, hA⟩
  · have hs37 : siegelWeilPoint unitaryPairR3M7.1 unitaryPairR3M7.2 = 2 := by
      norm_num [siegelWeilPoint, unitaryPairR3M7]
    rw [hs37, weilThetaIntegral_apply, weilThetaIntegral_apply,
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
      integral_dirac, integral_dirac, integral_dirac, integral_dirac]
    dsimp [spectralRegOpA, casimirShiftMulA]; norm_num

/-! ### 7. Cross-Module Synthesis with Central Polynomial and Spherical Hecke Regularizers -/

section CrossModuleSynthesis

open _root_.NumberTheory.Automorphic
open _root_.NumberTheory.Automorphic.SphericalThetaRegularizer

/-- Base-field critical point agreement with `SphericalThetaRegularizer.weilPoint`. -/
theorem siegelWeilBasePoint_eq_weilPoint (F : Type*) [Field F] [CharZero F] (r m : ℕ) :
    siegelWeilBasePoint F r m = weilPoint F r m := by
  rw [siegelWeilBasePoint_apply, weilPoint_apply]

/-- Complex critical point agreement with `SphericalThetaRegularizer.weilPoint ℂ`. -/
theorem siegelWeilPoint_eq_weilPoint (r m : ℕ) :
    siegelWeilPoint r m = weilPoint ℂ r m := by
  rw [siegelWeilPoint_apply, weilPoint_apply]

/-- Equivalence between `IsWeilConvergentRank r m` and `1 ≤ r` together with
`siegelRho ℝ r < weilPoint ℝ r m`. -/
theorem isWeilConvergentRank_iff_siegelRho_lt (r m : ℕ) :
    IsWeilConvergentRank r m ↔ 1 ≤ r ∧ siegelRho ℝ r < weilPoint ℝ r m := by
  rw [isWeilConvergentRank_iff, siegelRho_lt_weilPoint_iff]

/-- Punctured regularity of Kudla-Rallis `krRegPoly ℂ r m` at `siegelWeilPoint r m`. -/
theorem isPuncturedRegular_krRegPoly_weil {poles : Set ℂ} (r m : ℕ)
    (hs : siegelWeilPoint r m ∉ poles) :
    IsPuncturedRegularAt poles (fun s : ℂ ↦ Polynomial.eval s (krRegPoly ℂ r m))
      (siegelWeilPoint r m) :=
  ⟨hs, by rw [siegelWeilPoint_eq_weilPoint]; exact eval_weilPoint_krRegPoly_ne r m⟩

/-- Punctured regularity of Ichino's `heckeRegC q (admBoundaryExps ℂ r m)` (`1 < q`) at
`siegelWeilPoint r m`. -/
theorem isPuncturedRegular_heckeRegC_weil {poles : Set ℂ} {q : ℝ} (hq : 1 < q) (r m : ℕ)
    (hs : siegelWeilPoint r m ∉ poles) :
    IsPuncturedRegularAt poles (heckeRegC q (admBoundaryExps ℂ r m)) (siegelWeilPoint r m) :=
  ⟨hs, by rw [siegelWeilPoint_eq_weilPoint]; exact heckeRegC_adm_weil_ne_zero hq r m⟩

/-- **Kudla-Rallis & Ichino Mixed Local Tensor Synthesis**: at `siegelWeilPoint r m ∉ poles`,
normalizing on `S_inf ⊗[ℂ] (ℤ → ℂ)` by `krRegPoly ℂ r m` agrees with normalizing by Ichino's
spherical Hecke endomorphism `heckeRegEnd q (admBoundaryExps ℂ r m)` (`1 < q`) relative to any
common regularized submodule `D`. -/
theorem kr_ichino_mixed_weil_eq {G S_inf : Type*} [AddCommGroup S_inf] [Module ℂ S_inf]
    {D : Submodule ℂ (S_inf ⊗[ℂ] (ℤ → ℂ))} {poles : Set ℂ}
    {J : G → ℂ → (S_inf ⊗[ℂ] (ℤ → ℂ)) → ℂ} {z_inf : S_inf →ₗ[ℂ] S_inf}
    {q : ℝ} (hq : 1 < q) (r m : ℕ)
    (hz_inf : IsEisensteinIntertwiner D poles J (archimedeanFactorOp z_inf)
      (fun s : ℂ ↦ Polynomial.eval s (krRegPoly ℂ r m)))
    (hz_v : IsEisensteinIntertwiner D poles J
      (heckeFactorOp (heckeRegEnd q (admBoundaryExps ℂ r m)))
      (heckeRegC q (admBoundaryExps ℂ r m)))
    (g : G) (hs : siegelWeilPoint r m ∉ poles) (Φ : S_inf ⊗[ℂ] (ℤ → ℂ)) :
    normalizedTheta J (fun s : ℂ ↦ Polynomial.eval s (krRegPoly ℂ r m))
        (archimedeanFactorOp z_inf) g (siegelWeilPoint r m) Φ =
      normalizedTheta J (heckeRegC q (admBoundaryExps ℂ r m))
        (heckeFactorOp (heckeRegEnd q (admBoundaryExps ℂ r m))) g (siegelWeilPoint r m) Φ :=
  ichino_archimedean_hecke_eq hz_inf hz_v g hs (isPuncturedRegular_krRegPoly_weil r m hs).2
    (isPuncturedRegular_heckeRegC_weil hq r m hs).2 Φ

/-- Closed higher-rank cross-module synthesis at `(r, m) = (1, 2)`, `(2, 6)` ($q = 3$), and
`(3, 8)` ($q = 5$). -/
theorem ground_kr_ichino_synthesis :
    IsUnitaryThetaRank 1 2 ∧ IsUnitaryThetaRank 2 6 ∧ IsUnitaryThetaRank 3 8 ∧
      IsPuncturedRegularAt (∅ : Set ℂ) (fun s : ℂ ↦ Polynomial.eval s krPolyRank2Dim6)
        (siegelWeilPoint 2 6) ∧
      IsPuncturedRegularAt (∅ : Set ℂ) heckeRegPrime3Rank2Dim6 (siegelWeilPoint 2 6) ∧
      IsPuncturedRegularAt (∅ : Set ℂ) (fun s : ℂ ↦ Polynomial.eval s krPolyRank3Dim8)
        (siegelWeilPoint 3 8) ∧
      IsPuncturedRegularAt (∅ : Set ℂ) heckeRegPrime5Rank3Dim8 (siegelWeilPoint 3 8) := by
  have hw26 := siegelWeilPoint_eq_weilPoint 2 6
  have hw38 := siegelWeilPoint_eq_weilPoint 3 8
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    ⟨Set.notMem_empty _, ?_⟩, ⟨Set.notMem_empty _, ?_⟩,
    ⟨Set.notMem_empty _, ?_⟩, ⟨Set.notMem_empty _, ?_⟩⟩
  · dsimp only; rw [hw26, ground_krPolyRank2Dim6.2.1]; norm_num
  · rw [hw26]; exact ground_heckePrime3Rank2Dim6.2
  · dsimp only; rw [hw38, ground_krPolyRank3Dim8.2.1]; norm_num
  · rw [hw38]; exact ground_heckePrime5Rank3Dim8.2

end CrossModuleSynthesis

end PaperLib.NumberTheory.Automorphic.RegularizedThetaInvariance
