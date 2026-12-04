module

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Connected.PathConnected

/-!
# Quadratic Level-Set Separation and the Equality $\mathcal{S}$-Lemma

For real finite-dimensional symmetric matrices `Matrix n n ℝ` (`[Fintype n]`), this module develops
the geometric separation theory of quadratic level sets and the exact equality $\mathcal{S}$-lemma
of Xia--Wang--Sheu (2016) and Nguyen--Sheu (2018), built directly on the inhomogeneous quadratic
forms `Matrix.inhomogQuad` and Yakubovich's $\mathcal{S}$-lemma from
`PaperLib.Optimization.Conic.YakubovichSLemma`:

1. **Level-set separation (`Optimization.QuadLevelSeparates`)**:
   a function `h : α → ℝ` separates a set `S : Set α` when `S` splits into two nonempty subsets
   on which `h` takes strictly opposite signs. We establish the sign characterization
   `Optimization.quadLevelSeparates_iff`, invariance under negation and equivalences, and
   obstruction by preconnectedness (`Optimization.not_quadLevelSeparates_of_isPreconnected`).
2. **Continuity and Slater closure of quadratic sublevel/superlevel sets**:
   continuity `Matrix.continuous_inhomogQuad` and the Slater closure characterizations
   `Matrix.closure_setOf_inhomogQuad_lt`, `Matrix.closure_setOf_inhomogQuad_lt_eq`,
   `Matrix.closure_setOf_inhomogQuad_gt`, and `Matrix.closure_setOf_inhomogQuad_gt_eq`.
3. **Connectedness dichotomy and canonical hyperbolic reduction**:
   via the real spectral theorem, `Matrix.isPreconnected_setOf_inhomogQuad_lt_or_canonical` shows
   that for any symmetric `B`, the strict sublevel set `{x | inhomogQuad B b b₀ x < 0}` is either
   preconnected or affinely equivalent to the canonical form
   `μ * (-(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ)` with `0 < μ`, `i₁ ∉ posIdx`, and
   `θ ∈ {0, 1}`.
4. **Nguyen--Sheu Separation Theorem (2018)**:
   `Matrix.quadLevelSeparates_inhomogQuad_lt_iff` characterizes when a quadratic level set
   `{inhomogQuad C c c₀ = 0}` separates `{inhomogQuad B b b₀ < 0}` in canonical affine
   coordinates, yielding in particular `Matrix.eq_zero_of_quadLevelSeparates_inhomogQuad_lt`
   (`C = 0`: only an affine hyperplane can separate a quadratic strict sublevel set).
5. **Xia--Wang--Sheu / Nguyen--Sheu Equality $\mathcal{S}$-Lemma (2016, 2018)**:
   under two-sided strict feasibility (`∃ x₁, h x₁ < 0` and `∃ x₂, 0 < h x₂`),
   `Matrix.sLemma_eq_iff` proves that non-separation of `{g < 0}` by `h` is equivalent to the
   exact equality $\mathcal{S}$-lemma:
   `(∀ x, h x = 0 → 0 ≤ g x) → ∃ lam : ℝ, ∀ x, 0 ≤ g x + lam * h x`.
6. **Low-dimensional examples and sharpness**:
   explicit `Fin 2` and `Fin 1` examples illustrating separation, the indefinite equality
   $\mathcal{S}$-lemma, and failure of the equality $\mathcal{S}$-lemma when separation occurs.

## References

- H.-Q. Nguyen and R.-L. Sheu, *Geometric properties for level sets of quadratic functions*,
  J. Global Optimization 73(2) (2019), 349--369 (published online 2018).
- Y. Xia, S. Wang, and R.-L. Sheu, *$\mathcal{S}$-lemma with equality and its applications*,
  Math. Program. 156(1) (2016), 513--547.

## Main declarations

- `Optimization.QuadLevelSeparates`, `Optimization.quadLevelSeparates_def`,
  `Optimization.quadLevelSeparates_iff`, `Optimization.quadLevelSeparates_neg_left`,
  `Optimization.quadLevelSeparates_comp_equiv`,
  `Optimization.not_quadLevelSeparates_of_isPreconnected`: level-set separation predicate and API.
- `Matrix.continuous_inhomogQuad`, `Matrix.closure_setOf_inhomogQuad_lt`,
  `Matrix.closure_setOf_inhomogQuad_lt_eq`, `Matrix.closure_setOf_inhomogQuad_gt`,
  `Matrix.closure_setOf_inhomogQuad_gt_eq`: continuity and Slater closure of quadratic
  level sets.
- `Matrix.isPreconnected_setOf_inhomogQuad_lt_or_canonical`: spectral connectedness dichotomy and
  canonical hyperbolic reduction.
- `Matrix.quadLevelSeparates_inhomogQuad_lt_iff`,
  `Matrix.eq_zero_of_quadLevelSeparates_inhomogQuad_lt`: Nguyen--Sheu separation characterization
  and vanishing of the separating quadratic matrix.
- `Matrix.sLemma_eq_iff`: exact equality $\mathcal{S}$-lemma under two-sided strict feasibility.
- `Matrix.exists_quadLevelSeparates_witness_fin_two`, `Matrix.exists_sLemma_eq_witness_fin_two`,
  `Matrix.exists_sLemma_eq_sharpness_fin_one`: concrete low-dimensional examples and sharpness.
-/

public section

open Set Filter
open scoped Matrix Topology

namespace Optimization

/-! ### Level-Set Separation Predicate -/

section QuadLevelSeparates

/-- The zero level set of `h : α → ℝ` *separates* a set `S : Set α` if `S` decomposes into two
nonempty subsets `L₁, L₂` such that `h a * h b < 0` for all `a ∈ L₁` and `b ∈ L₂`. -/
def QuadLevelSeparates {α : Type*} (h : α → ℝ) (S : Set α) : Prop :=
  ∃ L₁ L₂ : Set α, L₁.Nonempty ∧ L₂.Nonempty ∧ S = L₁ ∪ L₂ ∧
    ∀ a ∈ L₁, ∀ b ∈ L₂, h a * h b < 0

/-- Definitional expansion of `Optimization.QuadLevelSeparates`. -/
theorem quadLevelSeparates_def {α : Type*} (h : α → ℝ) (S : Set α) :
    QuadLevelSeparates h S ↔
      ∃ L₁ L₂ : Set α, L₁.Nonempty ∧ L₂.Nonempty ∧ S = L₁ ∪ L₂ ∧
        ∀ a ∈ L₁, ∀ b ∈ L₂, h a * h b < 0 :=
  Iff.rfl

/-- Sign characterization of `Optimization.QuadLevelSeparates`: `h` separates `S` if and only if
`h` never vanishes on `S` and attains both strictly negative and strictly positive values on
`S`. -/
theorem quadLevelSeparates_iff {α : Type*} {h : α → ℝ} {S : Set α} :
    QuadLevelSeparates h S ↔
      (∀ x ∈ S, h x ≠ 0) ∧ (∃ x ∈ S, h x < 0) ∧ (∃ x ∈ S, 0 < h x) := by
  constructor
  · rintro ⟨L₁, L₂, ⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, rfl, hneg⟩
    have h0 : h a₀ * h b₀ < 0 := hneg a₀ ha₀ b₀ hb₀
    refine ⟨?_, ?_, ?_⟩
    · rintro x (hx | hx) hx0
      · have := hneg x hx b₀ hb₀; simp [hx0] at this
      · have := hneg a₀ ha₀ x hx; simp [hx0] at this
    · rcases mul_neg_iff.mp h0 with ⟨_, hb⟩ | ⟨ha, _⟩
      · exact ⟨b₀, Or.inr hb₀, hb⟩
      · exact ⟨a₀, Or.inl ha₀, ha⟩
    · rcases mul_neg_iff.mp h0 with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact ⟨a₀, Or.inl ha₀, ha⟩
      · exact ⟨b₀, Or.inr hb₀, hb⟩
  · rintro ⟨hne, ⟨x₁, hx₁, hlt⟩, ⟨x₂, hx₂, hgt⟩⟩
    refine ⟨{x ∈ S | h x < 0}, {x ∈ S | 0 < h x}, ⟨x₁, hx₁, hlt⟩, ⟨x₂, hx₂, hgt⟩, ?_, ?_⟩
    · ext x
      refine ⟨fun hx ↦ (lt_or_gt_of_ne (hne x hx)).imp (fun h1 ↦ ⟨hx, h1⟩) (fun h1 ↦ ⟨hx, h1⟩),
        fun h ↦ h.elim And.left And.left⟩
    · rintro a ⟨_, ha⟩ b ⟨_, hb⟩
      exact mul_neg_of_neg_of_pos ha hb

/-- Negating the separating function preserves `Optimization.QuadLevelSeparates`. -/
@[simp]
theorem quadLevelSeparates_neg_left {α : Type*} (h : α → ℝ) (S : Set α) :
    QuadLevelSeparates (fun x ↦ -h x) S ↔ QuadLevelSeparates h S := by
  simp only [quadLevelSeparates_iff, neg_ne_zero, Left.neg_neg_iff, Left.neg_pos_iff]
  tauto

/-- Pullback invariance of `Optimization.QuadLevelSeparates` under an equivalence `e : β ≃ α`. -/
@[simp]
theorem quadLevelSeparates_comp_equiv {α β : Type*} (h : α → ℝ) (S : Set α) (e : β ≃ α) :
    QuadLevelSeparates (h ∘ e) (e ⁻¹' S) ↔ QuadLevelSeparates h S := by
  simp only [quadLevelSeparates_iff, Function.comp_apply, mem_preimage]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact ⟨fun H x hx ↦ by simpa using H (e.symm x) (by simpa using hx),
      fun H y hy ↦ H (e y) hy⟩
  · exact ⟨fun ⟨y, hy, hlt⟩ ↦ ⟨e y, hy, hlt⟩,
      fun ⟨x, hx, hlt⟩ ↦ ⟨e.symm x, by simpa using hx, by simpa using hlt⟩⟩
  · exact ⟨fun ⟨y, hy, hgt⟩ ↦ ⟨e y, hy, hgt⟩,
      fun ⟨x, hx, hgt⟩ ↦ ⟨e.symm x, by simpa using hx, by simpa using hgt⟩⟩

/-- A continuous function cannot separate a preconnected set. -/
theorem not_quadLevelSeparates_of_isPreconnected {α : Type*} [TopologicalSpace α]
    {h : α → ℝ} {S : Set α} (hh : Continuous h) (hS : IsPreconnected S) :
    ¬ QuadLevelSeparates h S := by
  intro hSep
  rw [quadLevelSeparates_iff] at hSep
  rcases hSep with ⟨hne, ⟨x₁, hx₁, hlt⟩, ⟨x₂, hx₂, hgt⟩⟩
  have hsub : S ⊆ h ⁻¹' Iio 0 ∪ h ⁻¹' Ioi 0 := fun x hx ↦ lt_or_gt_of_ne (hne x hx)
  rcases hS _ _ (isOpen_Iio.preimage hh) (isOpen_Ioi.preimage hh) hsub
      ⟨x₁, hx₁, hlt⟩ ⟨x₂, hx₂, hgt⟩ with ⟨x, _, hx1, hx2⟩
  exact absurd hx1 (not_lt_of_gt hx2)

end QuadLevelSeparates

end Optimization

namespace Matrix

open Optimization

/-! ### Continuity and Slater Closure of Quadratic Sublevel Sets -/

section ContinuityClosure

variable {n : Type*}

/-- Every inhomogeneous real quadratic form `Matrix.inhomogQuad B b b₀` is continuous on
`n → ℝ`. -/
theorem continuous_inhomogQuad [Fintype n] (B : Matrix n n ℝ) (b : n → ℝ) (b₀ : ℝ) :
    Continuous (inhomogQuad B b b₀) := by
  have hdef : inhomogQuad B b b₀ =
      fun x ↦ (∑ i, x i * ∑ j, B i j * x j) + 2 * (∑ i, b i * x i) + b₀ := by
    ext x; simp [inhomogQuad_apply, dotProduct, mulVec]
  rw [hdef]; fun_prop

/-- Under Slater's strict feasibility condition `∃ x₀, inhomogQuad B b b₀ x₀ < 0`, the nonstrict
sublevel set `{x | inhomogQuad B b b₀ x ≤ 0}` lies in the closure of the strict sublevel set
`{x | inhomogQuad B b b₀ x < 0}`. -/
theorem closure_setOf_inhomogQuad_lt [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm)
    (b : n → ℝ) (b₀ : ℝ) (hSlater : ∃ x₀, inhomogQuad B b b₀ x₀ < 0) :
    {x | inhomogQuad B b b₀ x ≤ 0} ⊆ closure {x | inhomogQuad B b b₀ x < 0} := by
  rcases hSlater with ⟨x₀, hx₀⟩
  intro x hx
  change inhomogQuad B b b₀ x ≤ 0 at hx
  rcases lt_or_eq_of_le hx with hlt | heq
  · exact subset_closure hlt
  · set d : n → ℝ := x₀ - x
    set α : ℝ := d ⬝ᵥ B *ᵥ d
    set β : ℝ := 2 * (d ⬝ᵥ B *ᵥ x + b ⬝ᵥ d)
    have hray : ∀ t : ℝ, inhomogQuad B b b₀ (x + t • d) = α * t ^ 2 + β * t := fun t ↦ by
      rw [inhomogQuad_add_smul hB b b₀ x d t, heq, add_zero]
    have hsum : α + β < 0 := by
      have h1 := hray 1
      have hx0eq : x + (1 : ℝ) • d = x₀ := by simp [d]
      rw [hx0eq] at h1; linarith
    set σ : ℝ := if β ≤ 0 then 1 else -1
    have htend : Tendsto (fun s : ℝ ↦ x + (σ * s) • d) (𝓝[>] 0) (𝓝 x) := by
      have hcont : Continuous (fun s : ℝ ↦ x + (σ * s) • d) := by fun_prop
      convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simp
    refine mem_closure_of_tendsto htend ?_
    by_cases hβ : β ≤ 0
    · have hσ : σ = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
      rcases lt_or_eq_of_le hβ with hβlt | hβeq
      · have hev : ∀ᶠ s : ℝ in 𝓝 0, α * s + β < 0 :=
          (show Continuous (fun s : ℝ ↦ α * s + β) by fun_prop).continuousAt.eventually
            (isOpen_Iio.mem_nhds (by simpa using hβlt))
        filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hpos
        change 0 < s at hpos
        rw [hσ, one_mul, hray s]
        nlinarith
      · filter_upwards [self_mem_nhdsWithin] with s hpos
        rw [hσ, one_mul, hray s, hβeq, zero_mul, add_zero]
        exact mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hpos)
    · have hβgt : 0 < β := lt_of_not_ge hβ
      have hσ : σ = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h hβ
      have hev : ∀ᶠ s : ℝ in 𝓝 0, α * s - β < 0 :=
        (show Continuous (fun s : ℝ ↦ α * s - β) by fun_prop).continuousAt.eventually
          (isOpen_Iio.mem_nhds (by simpa using hβgt))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hpos
      change 0 < s at hpos
      rw [hσ, neg_one_mul, hray (-s)]
      nlinarith

/-- Under dual Slater strict feasibility `∃ x₀, 0 < inhomogQuad B b b₀ x₀`, the nonstrict
superlevel set `{x | 0 ≤ inhomogQuad B b b₀ x}` lies in the closure of the strict superlevel set
`{x | 0 < inhomogQuad B b b₀ x}`. -/
theorem closure_setOf_inhomogQuad_gt [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm)
    (b : n → ℝ) (b₀ : ℝ) (hSlater : ∃ x₀, 0 < inhomogQuad B b b₀ x₀) :
    {x | 0 ≤ inhomogQuad B b b₀ x} ⊆ closure {x | 0 < inhomogQuad B b b₀ x} := by
  have hSlater' : ∃ x₀, inhomogQuad (-B) (-b) (-b₀) x₀ < 0 := by
    rcases hSlater with ⟨x₀, hx₀⟩; exact ⟨x₀, by rw [inhomogQuad_neg]; linarith⟩
  have hsub := closure_setOf_inhomogQuad_lt hB.neg (-b) (-b₀) hSlater'
  have h1 : {x | 0 ≤ inhomogQuad B b b₀ x} = {x | inhomogQuad (-B) (-b) (-b₀) x ≤ 0} := by
    ext x; simp only [mem_ofPred_eq, inhomogQuad_neg, neg_nonpos]
  have h2 : {x | 0 < inhomogQuad B b b₀ x} = {x | inhomogQuad (-B) (-b) (-b₀) x < 0} := by
    ext x; simp only [mem_ofPred_eq, inhomogQuad_neg, Left.neg_neg_iff]
  rw [h1, h2]; exact hsub

/-- Under Slater's strict feasibility condition `∃ x₀, inhomogQuad B b b₀ x₀ < 0`, the closure of
the strict sublevel set `{x | inhomogQuad B b b₀ x < 0}` equals the nonstrict sublevel set
`{x | inhomogQuad B b b₀ x ≤ 0}`. -/
theorem closure_setOf_inhomogQuad_lt_eq [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm)
    (b : n → ℝ) (b₀ : ℝ) (hSlater : ∃ x₀, inhomogQuad B b b₀ x₀ < 0) :
    closure {x | inhomogQuad B b b₀ x < 0} = {x | inhomogQuad B b b₀ x ≤ 0} :=
  Subset.antisymm
    (closure_minimal (fun x (hx : inhomogQuad B b b₀ x < 0) ↦ le_of_lt hx)
      (isClosed_le (continuous_inhomogQuad B b b₀) continuous_const))
    (closure_setOf_inhomogQuad_lt hB b b₀ hSlater)

/-- Under dual Slater strict feasibility `∃ x₀, 0 < inhomogQuad B b b₀ x₀`, the closure of the
strict superlevel set `{x | 0 < inhomogQuad B b b₀ x}` equals the nonstrict superlevel set
`{x | 0 ≤ inhomogQuad B b b₀ x}`. -/
theorem closure_setOf_inhomogQuad_gt_eq [Fintype n] {B : Matrix n n ℝ} (hB : B.IsSymm)
    (b : n → ℝ) (b₀ : ℝ) (hSlater : ∃ x₀, 0 < inhomogQuad B b b₀ x₀) :
    closure {x | 0 < inhomogQuad B b b₀ x} = {x | 0 ≤ inhomogQuad B b b₀ x} :=
  Subset.antisymm
    (closure_minimal (fun x (hx : 0 < inhomogQuad B b b₀ x) ↦ le_of_lt hx)
      (isClosed_le continuous_const (continuous_inhomogQuad B b b₀)))
    (closure_setOf_inhomogQuad_gt hB b b₀ hSlater)

end ContinuityClosure

/-! ### Connectedness Dichotomy and Canonical Hyperbolic Reduction -/

section ConnectednessDichotomy

variable {n : Type*}

private lemma joinedIn_segment {S : Set (n → ℝ)} {x y : n → ℝ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ S) : JoinedIn S x y := by
  refine ⟨⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩,
    by simp, by simp⟩, fun t ↦ hseg t t.2⟩

private lemma isPreconnected_of_forall_joinedIn {S : Set (n → ℝ)}
    (hJ : ∀ x ∈ S, ∀ y ∈ S, JoinedIn S x y) : IsPreconnected S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isPreconnected_empty
  · have hpc : IsPathConnected S := ⟨x₀, hx₀, fun y hy ↦ hJ x₀ hx₀ y hy⟩
    exact hpc.isConnected.isPreconnected

private lemma isPreconnected_of_joinedIn_base {S : Set (n → ℝ)} {p : n → ℝ}
    (hJ : ∀ x ∈ S, JoinedIn S x p) : IsPreconnected S :=
  isPreconnected_of_forall_joinedIn fun x hx y hy ↦ (hJ x hx).trans (hJ y hy).symm

/-- Case 1: a zero eigenvalue with nonzero linear term yields a preconnected strict sublevel set. -/
private lemma isPreconnected_diag_linear [Fintype n]
    (lam β : n → ℝ) (c : ℝ) {i₀ : n} (hlam : lam i₀ = 0) (hβ : β i₀ ≠ 0) :
    IsPreconnected {z : n → ℝ | (∑ i, lam i * (z i) ^ 2) + 2 * (∑ i, β i * z i) + c < 0} := by
  classical
  set q : (n → ℝ) → ℝ := fun z ↦ (∑ i, lam i * (z i) ^ 2) + 2 * (∑ i, β i * z i) + c
  have hupdate : ∀ (z : n → ℝ) (t : ℝ),
      q (Function.update z i₀ t) = q z + 2 * β i₀ * (t - z i₀) := by
    intro z t
    have hsum1 : ∑ i, lam i * (Function.update z i₀ t i) ^ 2 = ∑ i, lam i * (z i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by
        rcases eq_or_ne i i₀ with rfl | hi
        · simp [hlam]
        · simp [Function.update_of_ne hi]
    have hsum2 : (∑ i, β i * Function.update z i₀ t i) - (∑ i, β i * z i) =
        β i₀ * (t - z i₀) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀
        (fun i _ hi ↦ by simp [Function.update_of_ne hi]) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp only [Function.update_self]; ring
    simp only [q]; linarith
  set σ : ℝ := if 0 < β i₀ then -1 else 1
  have hβσ : β i₀ * σ = -|β i₀| := by
    by_cases hpos : 0 < β i₀
    · simp [σ, hpos, abs_of_pos hpos]
    · simp [σ, hpos, abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hβ)]
  have hσsq : σ * σ = 1 := by by_cases hpos : 0 < β i₀ <;> simp [σ, hpos]
  have hσabs : |σ| = 1 := by by_cases hpos : 0 < β i₀ <;> simp [σ, hpos]
  refine isPreconnected_of_forall_joinedIn fun x hx y hy ↦ ?_
  set Bxy : ℝ := (∑ i ∈ Finset.univ.erase i₀,
    (|lam i| * (|x i| + |y i|) ^ 2 + 2 * |β i| * (|x i| + |y i|))) + |c|
  set M : ℝ := max (max |x i₀| |y i₀|) ((Bxy + 1) / (2 * |β i₀|))
  have hshift : ∀ (z : n → ℝ), q z < 0 → |z i₀| ≤ M →
      JoinedIn {w | q w < 0} z (Function.update z i₀ (σ * M)) := by
    intro z hz hMz
    refine joinedIn_segment fun t ht ↦ ?_
    have heq : (1 - t) • z + t • Function.update z i₀ (σ * M) =
        Function.update z i₀ ((1 - t) * z i₀ + t * (σ * M)) := by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hi]; ring
    change q _ < 0
    rw [heq, hupdate]
    have hσz : σ * z i₀ ≤ M := le_trans (by simpa [abs_mul, hσabs] using le_abs_self (σ * z i₀)) hMz
    have hid : 2 * β i₀ * (((1 - t) * z i₀ + t * (σ * M)) - z i₀) =
        -2 * t * |β i₀| * (M - σ * z i₀) := by
      calc 2 * β i₀ * (((1 - t) * z i₀ + t * (σ * M)) - z i₀)
          = 2 * t * (β i₀ * σ) * M - 2 * t * β i₀ * (σ * σ) * z i₀ := by rw [hσsq]; ring
        _ = 2 * t * (β i₀ * σ) * (M - σ * z i₀) := by ring
        _ = -2 * t * |β i₀| * (M - σ * z i₀) := by rw [hβσ]; ring
    have hnn : 0 ≤ 2 * t * |β i₀| * (M - σ * z i₀) := by positivity [ht.1, sub_nonneg.mpr hσz]
    linarith
  have hmid : JoinedIn {w | q w < 0}
      (Function.update x i₀ (σ * M)) (Function.update y i₀ (σ * M)) := by
    refine joinedIn_segment fun t ht ↦ ?_
    set w : n → ℝ := (1 - t) • Function.update x i₀ (σ * M) + t • Function.update y i₀ (σ * M)
    have hwi₀ : w i₀ = σ * M := by
      simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]; ring
    have hrest : (∑ i ∈ Finset.univ.erase i₀, lam i * (w i) ^ 2) +
        2 * (∑ i ∈ Finset.univ.erase i₀, β i * w i) + c ≤ Bxy := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) (le_abs_self c)
      have hw : |w i| ≤ |x i| + |y i| := by
        rw [show w i = (1 - t) * x i + t * y i by
          simp [w, Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
        have h1 : |(1 - t) * x i + t * y i| ≤ (1 - t) * |x i| + t * |y i| := by
          simpa [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1] using
            abs_add_le ((1 - t) * x i) (t * y i)
        nlinarith [ht.1, ht.2, abs_nonneg (x i), abs_nonneg (y i)]
      have hsq : (w i) ^ 2 ≤ (|x i| + |y i|) ^ 2 := by
        rw [← sq_abs (w i)]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      have h1 : lam i * (w i) ^ 2 ≤ |lam i| * (|x i| + |y i|) ^ 2 :=
        le_trans (le_abs_self _) (by rw [abs_mul, abs_pow, sq_abs]; gcongr)
      have h2 : β i * w i ≤ |β i| * (|x i| + |y i|) :=
        le_trans (le_abs_self _) (by rw [abs_mul]; gcongr)
      linarith
    have h2β : Bxy + 1 ≤ 2 * |β i₀| * M :=
      (div_le_iff₀' (by positivity [abs_pos.mpr hβ])).mp (le_max_right _ _)
    change q w < 0
    simp only [q]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlam, zero_mul, zero_add,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hwi₀]
    have hlin : 2 * (β i₀ * (σ * M)) = -(2 * |β i₀| * M) := by
      rw [show 2 * (β i₀ * (σ * M)) = 2 * (β i₀ * σ) * M by ring, hβσ]; ring
    linarith
  exact (hshift x hx (le_trans (le_max_left _ _) (le_max_left _ _))).trans
    (hmid.trans (hshift y hy (le_trans (le_max_right _ _) (le_max_left _ _))).symm)

/-- Case 2: all eigenvalues nonnegative yields a convex (hence preconnected) strict sublevel set. -/
private lemma isPreconnected_diag_nonneg [Fintype n] (lam : n → ℝ) (c : ℝ)
    (hlam : ∀ i, 0 ≤ lam i) :
    IsPreconnected {z : n → ℝ | (∑ i, lam i * (z i) ^ 2) + c < 0} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  change (∑ i, lam i * (a * x i + b * y i) ^ 2) + c < 0
  have hsum : ∑ i, lam i * (a * x i + b * y i) ^ 2 ≤
      a * (∑ i, lam i * (x i) ^ 2) + b * (∑ i, lam i * (y i) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsq : (a * x i + b * y i) ^ 2 ≤ a * (x i) ^ 2 + b * (y i) ^ 2 := by
      have hid : a * (a + b) * (x i) ^ 2 + b * (a + b) * (y i) ^ 2 - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by ring
      rw [hab, mul_one, mul_one] at hid
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i - y i))]
    have := mul_le_mul_of_nonneg_left hsq (hlam i)
    linarith
  have hcx : (∑ i, lam i * (x i) ^ 2) + c < 0 := hx
  have hcy : (∑ i, lam i * (y i) ^ 2) + c < 0 := hy
  have hlin : a * ((∑ i, lam i * (x i) ^ 2) + c) + b * ((∑ i, lam i * (y i) ^ 2) + c) < 0 := by
    rcases eq_or_lt_of_le ha with rfl | hpa
    · simp only [zero_add] at hab; subst hab; simpa using hcy
    · rcases eq_or_lt_of_le hb with rfl | hpb
      · simp only [add_zero] at hab; subst hab; simpa using hcx
      · linarith [mul_neg_of_pos_of_neg hpa hcx, mul_neg_of_pos_of_neg hpb hcy]
  have hc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith

/-- Case 3: at least two strictly negative eigenvalues yields a preconnected strict sublevel set. -/
private lemma isPreconnected_diag_two_neg [Fintype n]
    (lam : n → ℝ) (c : ℝ) {i₁ i₂ : n} (hne : i₁ ≠ i₂) (h1 : lam i₁ < 0) (h2 : lam i₂ < 0) :
    IsPreconnected {z : n → ℝ | (∑ i, lam i * (z i) ^ 2) + c < 0} := by
  classical
  set q : (n → ℝ) → ℝ := fun z ↦ (∑ i, lam i * (z i) ^ 2) + c
  set a₁ : ℝ := Real.sqrt (-lam i₁)
  set a₂ : ℝ := Real.sqrt (-lam i₂)
  have ha₁ : 0 < a₁ := Real.sqrt_pos.mpr (neg_pos.mpr h1)
  have ha₂ : 0 < a₂ := Real.sqrt_pos.mpr (neg_pos.mpr h2)
  have hval1 : ∀ r : ℝ, lam i₁ * (r / a₁) ^ 2 = -r ^ 2 := fun r ↦ by
    have hsq : a₁ ^ 2 = -lam i₁ := Real.sq_sqrt (le_of_lt (neg_pos.mpr h1))
    rw [div_pow, hsq]; field_simp [ne_of_lt h1]
  have hval2 : ∀ r : ℝ, lam i₂ * (r / a₂) ^ 2 = -r ^ 2 := fun r ↦ by
    have hsq : a₂ ^ 2 = -lam i₂ := Real.sq_sqrt (le_of_lt (neg_pos.mpr h2))
    rw [div_pow, hsq]; field_simp [ne_of_lt h2]
  set Rb : ℝ := Real.sqrt (|c| + 1)
  have hRb_pos : 0 < Rb := Real.sqrt_pos.mpr (by positivity)
  have hRb_sq : Rb ^ 2 = |c| + 1 := Real.sq_sqrt (by positivity)
  set p : n → ℝ := Function.update 0 i₁ (Rb / a₁)
  have hq_pair : ∀ (u v : ℝ),
      q (Function.update (Function.update 0 i₂ v) i₁ u) =
        lam i₁ * u ^ 2 + lam i₂ * v ^ 2 + c := by
    intro u v
    simp only [q]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
    simp only [Function.update_self, Function.update_of_ne hne.symm]
    have hzero : ∑ i ∈ (Finset.univ.erase i₁).erase i₂,
        lam i * (Function.update (Function.update (0 : n → ℝ) i₂ v) i₁ u i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)),
          Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hzero, add_zero, add_assoc]
  have hq_single : ∀ u : ℝ, q (Function.update 0 i₁ u) = lam i₁ * u ^ 2 + c := fun u ↦ by
    have h0 : Function.update (0 : n → ℝ) i₂ 0 = 0 := Function.update_eq_self i₂ (0 : n → ℝ)
    simpa [h0] using hq_pair u 0
  refine isPreconnected_of_joinedIn_base (p := p) fun x hx ↦ ?_
  -- Step 1: shrink nonnegative-eigenvalue coordinates to 0
  set x₁ : n → ℝ := fun i ↦ if lam i < 0 then x i else 0
  have hJ1 : JoinedIn {w | q w < 0} x x₁ := by
    refine joinedIn_segment fun t ht ↦ ?_
    have hle : ∑ i, lam i * ((1 - t) * x i + t * x₁ i) ^ 2 ≤ ∑ i, lam i * (x i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        by_cases hi : lam i < 0
        · simp only [x₁, hi, ite_true]
          have : (1 - t) * x i + t * x i = x i := by ring
          rw [this]
        · simp only [x₁, hi, ite_false, mul_zero, add_zero, mul_pow]
          have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [h1t, sq_nonneg (x i)]) (not_lt.mp hi)
    have hx' : (∑ i, lam i * (x i) ^ 2) + c < 0 := hx
    change (∑ i, lam i * ((1 - t) * x i + t * x₁ i) ^ 2) + c < 0; linarith
  -- Step 2: expand coordinate i₁ outward away from 0 to radius R ≥ Rb
  set σ : ℝ := if 0 ≤ x₁ i₁ then 1 else -1
  set R : ℝ := max Rb (a₁ * |x₁ i₁| + 1)
  have hRbR : Rb ≤ R := le_max_left _ _
  have hR_sq : |c| + 1 ≤ R ^ 2 := by
    rw [← hRb_sq]; exact pow_le_pow_left₀ (le_of_lt hRb_pos) hRbR 2
  have hR_x1 : |x₁ i₁| ≤ R / a₁ :=
    (le_div_iff₀ ha₁).mpr (by linarith [le_max_right Rb (a₁ * |x₁ i₁| + 1)])
  have hσsq : σ ^ 2 = 1 := by by_cases h0 : 0 ≤ x₁ i₁ <;> simp [σ, h0]
  set x₂ : n → ℝ := Function.update x₁ i₁ (σ * (R / a₁))
  have hJ2 : JoinedIn {w | q w < 0} x₁ x₂ := by
    refine joinedIn_segment fun t ht ↦ ?_
    have hq1 : (∑ i, lam i * (x₁ i) ^ 2) + c < 0 := hJ1.target_mem
    have hle : ∑ i, lam i * ((1 - t) * x₁ i + t * x₂ i) ^ 2 ≤ ∑ i, lam i * (x₁ i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rcases eq_or_ne i i₁ with rfl | hi
        · simp only [x₂, Function.update_self]
          have hσabs : σ * x₁ i = |x₁ i| := by
            by_cases h0 : 0 ≤ x₁ i
            · simp [σ, h0, abs_of_nonneg h0]
            · simp [σ, h0, abs_of_neg (lt_of_not_ge h0)]
          have hprod : σ * ((1 - t) * x₁ i + t * (σ * (R / a₁))) =
              (1 - t) * |x₁ i| + t * (R / a₁) := by
            calc σ * ((1 - t) * x₁ i + t * (σ * (R / a₁)))
                = (1 - t) * (σ * x₁ i) + t * σ ^ 2 * (R / a₁) := by ring
              _ = (1 - t) * |x₁ i| + t * (R / a₁) := by rw [hσabs, hσsq, mul_one]
          have hsq : (x₁ i) ^ 2 ≤ ((1 - t) * x₁ i + t * (σ * (R / a₁))) ^ 2 := by
            calc (x₁ i) ^ 2 = |x₁ i| ^ 2 := (sq_abs _).symm
              _ ≤ ((1 - t) * |x₁ i| + t * (R / a₁)) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) (by nlinarith [ht.1, hR_x1]) 2
              _ = ((1 - t) * x₁ i + t * (σ * (R / a₁))) ^ 2 := by
                  rw [← hprod, mul_pow, hσsq, one_mul]
          exact mul_le_mul_of_nonpos_left hsq (le_of_lt h1)
        · simp only [x₂, Function.update_of_ne hi]
          have : (1 - t) * x₁ i + t * x₁ i = x₁ i := by ring
          rw [this]
    change (∑ i, lam i * ((1 - t) * x₁ i + t * x₂ i) ^ 2) + c < 0; linarith
  -- Step 3: shrink all coordinates i ≠ i₁ to 0
  set x₃ : n → ℝ := Function.update 0 i₁ (σ * (R / a₁))
  have hJ3 : JoinedIn {w | q w < 0} x₂ x₃ := by
    refine joinedIn_segment fun t _ ↦ ?_
    change (∑ i, lam i * ((1 - t) * x₂ i + t * x₃ i) ^ 2) + c < 0
    have hle : ∑ i, lam i * ((1 - t) * x₂ i + t * x₃ i) ^ 2 ≤ -R ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have hi1 : (1 - t) * x₂ i₁ + t * x₃ i₁ = σ * (R / a₁) := by
        simp only [x₂, x₃, Function.update_self]; ring
      have hrest : ∑ i ∈ Finset.univ.erase i₁, lam i * ((1 - t) * x₂ i + t * x₃ i) ^ 2 ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ by
          by_cases hli : lam i < 0
          · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hli) (sq_nonneg _)
          · simp [x₂, x₃, x₁, Function.update_of_ne (Finset.ne_of_mem_erase hi), hli]
      rw [hi1, mul_pow, hσsq, one_mul, hval1]
      linarith
    linarith [le_abs_self c]
  -- Step 4: if σ = -1, move around the (i₁, i₂)-square to (+R / a₁, 0)
  set x₄ : n → ℝ := Function.update 0 i₁ (R / a₁)
  have hJ4 : JoinedIn {w | q w < 0} x₃ x₄ := by
    by_cases h0 : 0 ≤ x₁ i₁
    · have : x₃ = x₄ := by simp [x₃, x₄, σ, h0]
      rw [this]
      exact JoinedIn.refl (by change q x₄ < 0; rw [hq_single, hval1]; linarith [le_abs_self c])
    · have hσm : σ = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h h0
      have hseg_pair : ∀ (u v u' v' : ℝ),
          (∀ t ∈ Icc (0 : ℝ) 1,
            lam i₁ * ((1 - t) * u + t * u') ^ 2 +
              lam i₂ * ((1 - t) * v + t * v') ^ 2 + c < 0) →
          JoinedIn {w | q w < 0}
            (Function.update (Function.update 0 i₂ v) i₁ u)
            (Function.update (Function.update 0 i₂ v') i₁ u') := fun u v u' v' hcond ↦
        joinedIn_segment fun t ht ↦ by
          have hvec : (1 - t) • Function.update (Function.update (0 : n → ℝ) i₂ v) i₁ u +
                t • Function.update (Function.update (0 : n → ℝ) i₂ v') i₁ u' =
              Function.update (Function.update (0 : n → ℝ) i₂ ((1 - t) * v + t * v')) i₁
                ((1 - t) * u + t * u') := by
            ext i
            rcases eq_or_ne i i₁ with rfl | hi1
            · simp
            · rcases eq_or_ne i i₂ with rfl | hi2
              · simp [Function.update_of_ne hi1]
              · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]
          change q _ < 0; rw [hvec, hq_pair]; exact hcond t ht
      have h0u : Function.update (0 : n → ℝ) i₂ 0 = 0 := Function.update_eq_self i₂ (0 : n → ℝ)
      have hx3eq : x₃ = Function.update (Function.update (0 : n → ℝ) i₂ 0) i₁ (-(R / a₁)) := by
        rw [h0u]; simp [x₃, hσm]
      have hx4eq : x₄ = Function.update (Function.update (0 : n → ℝ) i₂ 0) i₁ (R / a₁) := by
        rw [h0u]
      rw [hx3eq, hx4eq]
      refine (hseg_pair (-(R / a₁)) 0 (-(R / a₁)) (R / a₂) fun t _ ↦ ?_).trans
        ((hseg_pair (-(R / a₁)) (R / a₂) (R / a₁) (R / a₂) fun t _ ↦ ?_).trans
          (hseg_pair (R / a₁) (R / a₂) (R / a₁) 0 fun t _ ↦ ?_))
      · have hc1 : (1 - t) * -(R / a₁) + t * -(R / a₁) = -(R / a₁) := by ring
        rw [hc1, neg_sq, hval1]; nlinarith [le_abs_self c, sq_nonneg ((1 - t) * 0 + t * (R / a₂))]
      · have hc2 : (1 - t) * (R / a₂) + t * (R / a₂) = R / a₂ := by ring
        rw [hc2, hval2]
        nlinarith [le_abs_self c, sq_nonneg ((1 - t) * -(R / a₁) + t * (R / a₁))]
      · have hc3 : (1 - t) * (R / a₁) + t * (R / a₁) = R / a₁ := by ring
        rw [hc3, hval1]; nlinarith [le_abs_self c, sq_nonneg ((1 - t) * (R / a₂) + t * 0)]
  -- Step 5: scale R down to Rb
  have hJ5 : JoinedIn {w | q w < 0} x₄ p := by
    refine joinedIn_segment fun t ht ↦ ?_
    have hvec : (1 - t) • x₄ + t • p =
        Function.update (0 : n → ℝ) i₁ (((1 - t) * R + t * Rb) / a₁) := by
      ext i
      rcases eq_or_ne i i₁ with rfl | hi
      · simp only [x₄, p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]; ring
      · simp [x₄, p, Function.update_of_ne hi]
    change q _ < 0
    rw [hvec, hq_single, hval1]
    have hrsq : |c| + 1 ≤ ((1 - t) * R + t * Rb) ^ 2 := by
      rw [← hRb_sq]
      exact pow_le_pow_left₀ (le_of_lt hRb_pos) (by nlinarith [ht.1, ht.2, hRbR]) 2
    linarith [le_abs_self c]
  exact hJ1.trans (hJ2.trans (hJ3.trans (hJ4.trans hJ5)))

/-- Case 4a: unique negative eigenvalue with `c < 0` yields a preconnected strict sublevel set. -/
private lemma isPreconnected_diag_one_neg_of_neg [Fintype n]
    (lam : n → ℝ) (c : ℝ) {i₁ : n} (h1 : lam i₁ < 0) (hother : ∀ j, j ≠ i₁ → 0 ≤ lam j)
    (hc : c < 0) :
    IsPreconnected {z : n → ℝ | (∑ i, lam i * (z i) ^ 2) + c < 0} := by
  classical
  set q : (n → ℝ) → ℝ := fun z ↦ (∑ i, lam i * (z i) ^ 2) + c
  refine isPreconnected_of_joinedIn_base (p := 0) fun x hx ↦ ?_
  set x₁ : n → ℝ := Function.update 0 i₁ (x i₁)
  have hJ1 : JoinedIn {w | q w < 0} x x₁ := by
    refine joinedIn_segment fun t ht ↦ ?_
    have hle : ∑ i, lam i * ((1 - t) * x i + t * x₁ i) ^ 2 ≤ ∑ i, lam i * (x i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ by
        rcases eq_or_ne i i₁ with rfl | hi
        · simp only [x₁, Function.update_self]
          have : (1 - t) * x i + t * x i = x i := by ring
          rw [this]
        · simp only [x₁, Function.update_of_ne hi, Pi.zero_apply, mul_zero, add_zero, mul_pow]
          have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [h1t, sq_nonneg (x i)]) (hother i hi)
    have hx' : (∑ i, lam i * (x i) ^ 2) + c < 0 := hx
    change (∑ i, lam i * ((1 - t) * x i + t * x₁ i) ^ 2) + c < 0; linarith
  have hJ2 : JoinedIn {w | q w < 0} x₁ 0 := by
    refine joinedIn_segment fun t _ ↦ ?_
    change (∑ i, lam i * ((1 - t) * x₁ i + t * 0) ^ 2) + c < 0
    have hle : ∑ i, lam i * ((1 - t) * x₁ i + t * 0) ^ 2 ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ by
        rcases eq_or_ne i i₁ with rfl | hi
        · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt h1) (sq_nonneg _)
        · simp [x₁, Function.update_of_ne hi]
    linarith
  exact hJ1.trans hJ2

/-- Construct an invertible diagonal linear equivalence `y ↦ fun i ↦ s i * y i` from a nowhere-zero
scaling vector `s : n → ℝ`. -/
private noncomputable def diagLinearEquiv (s : n → ℝ) (hs : ∀ i, s i ≠ 0) :
    (n → ℝ) ≃ₗ[ℝ] (n → ℝ) where
  toFun y i := s i * y i
  invFun y i := (s i)⁻¹ * y i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp; ring
  left_inv y := by ext i; simp [inv_mul_cancel_left₀ (hs i)]
  right_inv y := by ext i; simp [mul_inv_cancel_left₀ (hs i)]

/-- **Spectral connectedness dichotomy and canonical hyperbolic reduction**: for every symmetric
matrix `B : Matrix n n ℝ`, vector `b : n → ℝ`, and constant `b₀ : ℝ`, the strict sublevel set
`{x | inhomogQuad B b b₀ x < 0}` is either preconnected, or there exist an affine equivalence
`e : (n → ℝ) ≃ᵃ[ℝ] (n → ℝ)`, a scale `μ > 0`, a unique negative index `i₁`, a finite set of
positive indices `posIdx` (`i₁ ∉ posIdx`), and `θ ∈ {0, 1}` such that
`inhomogQuad B b b₀ (e y) = μ * (-(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ)` for all `y`. -/
theorem isPreconnected_setOf_inhomogQuad_lt_or_canonical [Fintype n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (b : n → ℝ) (b₀ : ℝ) :
    IsPreconnected {x : n → ℝ | inhomogQuad B b b₀ x < 0} ∨
      ∃ (e : (n → ℝ) ≃ᵃ[ℝ] (n → ℝ)) (μ : ℝ) (i₁ : n) (posIdx : Finset n) (θ : ℝ),
        0 < μ ∧ i₁ ∉ posIdx ∧ (θ = 0 ∨ θ = 1) ∧
          ∀ y : n → ℝ, inhomogQuad B b b₀ (e y) =
            μ * (-(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ) := by
  classical
  have hH : B.IsHermitian := isHermitian_iff_isSymm.mpr hB
  set U : Matrix n n ℝ := hH.eigenvectorUnitary.val
  set lam : n → ℝ := hH.eigenvalues
  have hUTU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hH.eigenvectorUnitary.prop.1
  have hUUT : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hH.eigenvectorUnitary.prop.2
  have hspec : B = U * diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hH.spectral_theorem
  let eU : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    { toFun := fun y ↦ U *ᵥ y
      invFun := fun x ↦ Uᵀ *ᵥ x
      map_add' := mulVec_add U
      map_smul' := mulVec_smul U
      left_inv := fun y ↦ by dsimp only; rw [mulVec_mulVec, hUTU, one_mulVec]
      right_inv := fun x ↦ by dsimp only; rw [mulVec_mulVec, hUUT, one_mulVec] }
  set β : n → ℝ := Uᵀ *ᵥ b
  set v : n → ℝ := fun i ↦ if lam i = 0 then 0 else -(β i / lam i)
  set β' : n → ℝ := fun i ↦ if lam i = 0 then β i else 0
  set c' : ℝ := b₀ - ∑ i, if lam i = 0 then 0 else (β i) ^ 2 / lam i
  let e₀ : (n → ℝ) ≃ᵃ[ℝ] (n → ℝ) := (AffineEquiv.constVAdd ℝ (n → ℝ) v).trans eU.toAffineEquiv
  have he₀_apply : ∀ z : n → ℝ,
      inhomogQuad B b b₀ (e₀ z) =
        (∑ i, lam i * (z i) ^ 2) + 2 * (∑ i, β' i * z i) + c' := by
    intro z
    have hez : e₀ z = U *ᵥ (z + v) := by simp [e₀, eU, add_comm]
    rw [hez, inhomogQuad_apply]
    have hq : (U *ᵥ (z + v)) ⬝ᵥ B *ᵥ (U *ᵥ (z + v)) = ∑ i, lam i * (z i + v i) ^ 2 := by
      rw [hspec]
      have h1 : (U * diagonal lam * Uᵀ) *ᵥ (U *ᵥ (z + v)) = U *ᵥ (diagonal lam *ᵥ (z + v)) := by
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUTU, Matrix.mul_one,
          ← mulVec_mulVec]
      rw [h1, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
        mulVec_mulVec, hUTU, one_mulVec]
      simp only [dotProduct, mulVec_diagonal, Pi.add_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hl : b ⬝ᵥ U *ᵥ (z + v) = ∑ i, β i * (z i + v i) := by
      rw [dotProduct_mulVec, ← mulVec_transpose]; simp [β, dotProduct]
    rw [hq, hl]
    have hterm : (∑ i, lam i * (z i + v i) ^ 2) + 2 * (∑ i, β i * (z i + v i)) =
        (∑ i, lam i * (z i) ^ 2) + 2 * (∑ i, β' i * z i) -
          ∑ i, if lam i = 0 then 0 else (β i) ^ 2 / lam i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : lam i = 0
      · simp [v, β', hi]
      · simp only [v, β', hi, ite_false, zero_mul, mul_zero, add_zero]
        field_simp [hi]; ring
    simp only [c']; linarith
  have hpre_of_q :
      IsPreconnected {z : n → ℝ | (∑ i, lam i * (z i) ^ 2) + 2 * (∑ i, β' i * z i) + c' < 0} →
      IsPreconnected {x : n → ℝ | inhomogQuad B b b₀ x < 0} := by
    intro hP
    have hcont : Continuous (e₀ : (n → ℝ) → (n → ℝ)) := by
      have : (e₀ : (n → ℝ) → (n → ℝ)) = fun z ↦ U *ᵥ (z + v) := by
        ext z i; simp [e₀, eU, add_comm]
      rw [this]
      refine continuous_pi fun i ↦ ?_
      simp only [mulVec, dotProduct, Pi.add_apply]
      fun_prop
    have himg : e₀ '' {z : n → ℝ |
        (∑ i, lam i * (z i) ^ 2) + 2 * (∑ i, β' i * z i) + c' < 0} =
        {x : n → ℝ | inhomogQuad B b b₀ x < 0} := by
      ext x
      refine ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ (show inhomogQuad B b b₀ (e₀ z) < 0 by
        rw [he₀_apply]; exact hz), fun hx ↦ ⟨e₀.symm x, ?_, e₀.apply_symm_apply x⟩⟩
      change (∑ i, lam i * (e₀.symm x i) ^ 2) + 2 * (∑ i, β' i * e₀.symm x i) + c' < 0
      rw [← he₀_apply, e₀.apply_symm_apply]; exact hx
    rw [← himg]; exact hP.image e₀ hcont.continuousOn
  -- Case 1: some zero eigenvalue has nonzero linear term
  by_cases hCase1 : ∃ i₀, lam i₀ = 0 ∧ β' i₀ ≠ 0
  · rcases hCase1 with ⟨i₀, hli, hbi⟩
    exact Or.inl (hpre_of_q (isPreconnected_diag_linear lam β' c' hli hbi))
  · push Not at hCase1
    have hβ'0 : ∀ i, β' i = 0 := fun i ↦ by
      by_cases hi : lam i = 0
      · exact hCase1 i hi
      · simp [β', hi]
    have hpre_simp : IsPreconnected {z : n → ℝ | (∑ i, lam i * (z i) ^ 2) + c' < 0} →
        IsPreconnected {x : n → ℝ | inhomogQuad B b b₀ x < 0} := fun hP ↦
      hpre_of_q (by convert hP using 1; ext z; simp [hβ'0])
    -- Case 2: all eigenvalues nonnegative
    by_cases hCase2 : ∀ i, 0 ≤ lam i
    · exact Or.inl (hpre_simp (isPreconnected_diag_nonneg lam c' hCase2))
    · push Not at hCase2
      rcases hCase2 with ⟨i₁, hi₁⟩
      -- Case 3: a second distinct negative eigenvalue exists
      by_cases hCase3 : ∃ i₂, i₂ ≠ i₁ ∧ lam i₂ < 0
      · rcases hCase3 with ⟨i₂, hne, hi₂⟩
        exact Or.inl (hpre_simp (isPreconnected_diag_two_neg lam c' hne.symm hi₁ hi₂))
      · push Not at hCase3
        -- Case 4a: unique negative eigenvalue and c' < 0
        by_cases hc : c' < 0
        · exact Or.inl (hpre_simp (isPreconnected_diag_one_neg_of_neg lam c' hi₁ hCase3 hc))
        · -- Case 4b: unique negative eigenvalue and c' ≥ 0 -> canonical form
          right
          have hc' : 0 ≤ c' := not_lt.mp hc
          set posIdx : Finset n := Finset.univ.filter fun j ↦ 0 < lam j
          have hi₁_not : i₁ ∉ posIdx := by simp [posIdx, not_lt.mpr (le_of_lt hi₁)]
          set μ : ℝ := if c' = 0 then 1 else c'
          set θ : ℝ := if c' = 0 then 0 else 1
          have hμ : 0 < μ := by
            by_cases hc0 : c' = 0
            · simp [μ, hc0]
            · simp [μ, hc0, lt_of_le_of_ne hc' (Ne.symm hc0)]
          have hθ : θ = 0 ∨ θ = 1 := by by_cases hc0 : c' = 0 <;> simp [θ, hc0]
          have hμθ : μ * θ = c' := by by_cases hc0 : c' = 0 <;> simp [μ, θ, hc0]
          set s : n → ℝ := fun j ↦
            if j = i₁ then Real.sqrt (μ / (-lam i₁))
            else if j ∈ posIdx then Real.sqrt (μ / lam j)
            else 1
          have hs_ne : ∀ j, s j ≠ 0 := fun j ↦ by
            by_cases hj1 : j = i₁
            · simp only [s, hj1, ite_true]
              exact ne_of_gt (Real.sqrt_pos.mpr (div_pos hμ (neg_pos.mpr hi₁)))
            · by_cases hj2 : j ∈ posIdx
              · simp only [s, hj1, hj2, ite_false, ite_true]
                exact ne_of_gt (Real.sqrt_pos.mpr (div_pos hμ (Finset.mem_filter.mp hj2).2))
              · simp [s, hj1, hj2]
          let e : (n → ℝ) ≃ᵃ[ℝ] (n → ℝ) := (diagLinearEquiv s hs_ne).toAffineEquiv.trans e₀
          refine ⟨e, μ, i₁, posIdx, θ, hμ, hi₁_not, hθ, fun y ↦ ?_⟩
          change inhomogQuad B b b₀ (e₀ (fun j ↦ s j * y j)) = _
          rw [he₀_apply]
          simp only [hβ'0, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
          have hsum : ∑ j, lam j * (s j * y j) ^ 2 =
              μ * (-(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
            have hi1_term : lam i₁ * (s i₁ * y i₁) ^ 2 = μ * (-(y i₁) ^ 2) := by
              simp only [s, ite_true, mul_pow]
              rw [Real.sq_sqrt (le_of_lt (div_pos hμ (neg_pos.mpr hi₁)))]
              field_simp [ne_of_lt hi₁]
            have hsub : posIdx ⊆ Finset.univ.erase i₁ := fun j hj ↦
              Finset.mem_erase.mpr ⟨fun h ↦ hi₁_not (h ▸ hj), Finset.mem_univ j⟩
            have hrest : ∑ j ∈ Finset.univ.erase i₁, lam j * (s j * y j) ^ 2 =
                ∑ j ∈ posIdx, μ * (y j) ^ 2 := by
              rw [← Finset.sum_subset hsub]
              · refine Finset.sum_congr rfl fun j hj ↦ ?_
                have hne : j ≠ i₁ := fun h ↦ hi₁_not (h ▸ hj)
                have hlj : 0 < lam j := (Finset.mem_filter.mp hj).2
                simp only [s, hne, hj, ite_false, ite_true, mul_pow]
                rw [Real.sq_sqrt (le_of_lt (div_pos hμ hlj))]; field_simp [ne_of_gt hlj]
              · intro j hj hnot
                have hzero : lam j = 0 := le_antisymm
                  (not_lt.mp (by simpa [posIdx] using hnot))
                  (hCase3 j (Finset.ne_of_mem_erase hj))
                simp [hzero]
            rw [hi1_term, hrest, ← Finset.mul_sum, ← mul_add]
          rw [hsum]; linarith [hμθ]

end ConnectednessDichotomy

/-! ### Nguyen--Sheu (2018) Separation Theorem -/

section NguyenSheuSeparation

variable {n : Type*}

/-- If `a * t ^ 2 + b * t + c > 0` for all sufficiently large `t`, then `0 ≤ a`. -/
private lemma nonneg_of_eventually_quad_pos {a b c : ℝ}
    (h : ∃ T : ℝ, ∀ t ≥ T, 0 < a * t ^ 2 + b * t + c) : 0 ≤ a := by
  by_contra! ha
  rcases h with ⟨T, hT⟩
  set t : ℝ := max (max T 1) ((|b| + |c| + 1) / (-a))
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos := hT t (le_trans (le_max_left _ _) (le_max_left _ _))
  have hmul : |b| + |c| + 1 ≤ (-a) * t :=
    (div_le_iff₀' (neg_pos.mpr ha)).mp (le_max_right _ _)
  have hb : b * t ≤ |b| * t := by nlinarith [le_abs_self b]
  have hc : c ≤ |c| * t := by nlinarith [le_abs_self c, abs_nonneg c]
  nlinarith

private lemma single_dotProduct_mulVec_single [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (i j : n) :
    Pi.single i (1 : ℝ) ⬝ᵥ C *ᵥ Pi.single j 1 = C i j := by
  simp [dotProduct, mulVec, Pi.single_apply]

/-- A symmetric matrix whose homogeneous quadratic form vanishes identically is the zero matrix. -/
private lemma eq_zero_of_isSymm_of_forall_quad_eq_zero [Fintype n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) (h0 : ∀ x : n → ℝ, x ⬝ᵥ C *ᵥ x = 0) : C = 0 := by
  classical
  have hdiag : ∀ i : n, C i i = 0 := fun i ↦ by
    simpa [single_dotProduct_mulVec_single] using h0 (Pi.single i 1)
  ext i j
  have hij := h0 (Pi.single i 1 + Pi.single j 1)
  simp only [mulVec_add, dotProduct_add, add_dotProduct, single_dotProduct_mulVec_single,
    hdiag, zero_add, add_zero] at hij
  have hsym : C j i = C i j := (hC.apply j i).symm
  change C i j = 0
  linarith

/-- A symmetric matrix whose quadratic form vanishes on the open recession cone
`{u | 0 < u i₁ ∧ ∑ j ∈ posIdx, (u j)^2 < (u i₁)^2}` is identically zero. -/
private lemma eq_zero_of_isSymm_of_quad_eq_zero_on_cone [Fintype n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) {i₁ : n} {posIdx : Finset n} (hi₁ : i₁ ∉ posIdx)
    (hcone : ∀ u : n → ℝ, 0 < u i₁ → (∑ j ∈ posIdx, (u j) ^ 2) < (u i₁) ^ 2 →
      u ⬝ᵥ C *ᵥ u = 0) : C = 0 := by
  classical
  have hCi1 : C i₁ i₁ = 0 := by
    have hsum : ∑ j ∈ posIdx, ((Pi.single i₁ (1 : ℝ) : n → ℝ) j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : j ≠ i₁ := fun h ↦ hi₁ (h ▸ hj)
        simp [Pi.single_eq_of_ne hne]
    simpa [single_dotProduct_mulVec_single] using
      hcone (Pi.single i₁ 1) (by simp) (by rw [hsum]; simp)
  have hpair : ∀ j : n, j ≠ i₁ → C i₁ j = 0 ∧ C j j = 0 := by
    intro j hj
    have heval : ∀ r : ℝ, |r| = 1 → 4 * r * C i₁ j + r ^ 2 * C j j = 0 := by
      intro r hr
      set u : n → ℝ := (2 : ℝ) • Pi.single i₁ 1 + r • Pi.single j 1
      have hui1 : u i₁ = 2 := by simp [u, Pi.single_eq_of_ne hj.symm]
      have husum : ∑ k ∈ posIdx, (u k) ^ 2 ≤ 1 := by
        calc ∑ k ∈ posIdx, (u k) ^ 2
            = ∑ k ∈ posIdx, (if k = j then r ^ 2 else 0) :=
              Finset.sum_congr rfl fun k hk ↦ by
                have hki1 : k ≠ i₁ := fun h ↦ hi₁ (h ▸ hk)
                rcases eq_or_ne k j with rfl | hkj
                · simp [u, Pi.single_eq_of_ne hki1]
                · simp [u, Pi.single_eq_of_ne hki1, hkj]
          _ ≤ r ^ 2 := by
              rw [Finset.sum_ite_eq']
              split_ifs
              · exact le_rfl
              · exact sq_nonneg r
          _ = 1 := by rw [← sq_abs r, hr, one_pow]
      have h0 := hcone u (by linarith) (by rw [hui1]; linarith)
      simp only [u, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, single_dotProduct_mulVec_single, hCi1] at h0
      have hsym : C j i₁ = C i₁ j := (hC.apply j i₁).symm
      rw [hsym] at h0
      linarith
    have h1 := heval 1 (by simp)
    have h2 := heval (-1) (by simp)
    constructor <;> linarith
  ext j k
  change C j k = 0
  rcases eq_or_ne j i₁ with rfl | hj
  · rcases eq_or_ne k j with rfl | hk
    · exact hCi1
    · exact (hpair k hk).1
  · rcases eq_or_ne k i₁ with rfl | hk
    · exact (hC.apply j k).symm.trans (hpair j hj).1
    · rcases eq_or_ne j k with rfl | hjk
      · exact (hpair j hj).2
      · set u : n → ℝ := (2 : ℝ) • Pi.single i₁ 1 + Pi.single j 1 + Pi.single k 1
        have hu1 : u i₁ = 2 := by
          simp [u, Pi.single_eq_of_ne hj.symm, Pi.single_eq_of_ne hk.symm]
        have husum : ∑ m ∈ posIdx, (u m) ^ 2 ≤ 2 := by
          calc ∑ m ∈ posIdx, (u m) ^ 2
              = ∑ m ∈ posIdx, ((if m = j then (1 : ℝ) else 0) + if m = k then 1 else 0) :=
                Finset.sum_congr rfl fun m hm ↦ by
                  have hmi1 : m ≠ i₁ := fun h ↦ hi₁ (h ▸ hm)
                  rcases eq_or_ne m j with rfl | hmj
                  · simp [u, Pi.single_eq_of_ne hmi1, hjk]
                  · rcases eq_or_ne m k with rfl | hmk
                    · simp [u, Pi.single_eq_of_ne hmi1, hmj]
                    · simp [u, Pi.single_eq_of_ne hmi1, hmj, hmk]
            _ = (∑ m ∈ posIdx, if m = j then (1 : ℝ) else 0) +
                  ∑ m ∈ posIdx, if m = k then 1 else 0 := Finset.sum_add_distrib
            _ ≤ 1 + 1 := add_le_add (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
                (by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)
            _ = 2 := by norm_num
        have h0 := hcone u (by linarith) (by rw [hu1]; linarith)
        simp only [u, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, single_dotProduct_mulVec_single, hCi1] at h0
        have h1 := hpair j hj
        have h2 := hpair k hk
        have hs1 : C j i₁ = C i₁ j := (hC.apply j i₁).symm
        have hs2 : C k i₁ = C i₁ k := (hC.apply k i₁).symm
        have hs3 : C k j = C j k := (hC.apply k j).symm
        linarith

/-- One branch `{y | y i₁ > 0 ∧ -(y i₁)^2 + ∑ j ∈ posIdx, (y j)^2 + θ < 0}` of the canonical
hyperbolic sublevel set is preconnected. -/
private lemma isPreconnected_canonical_pos
    (i₁ : n) (posIdx : Finset n) (θ : ℝ) (hθ : θ = 0 ∨ θ = 1) (hi₁ : i₁ ∉ posIdx) :
    IsPreconnected {y : n → ℝ | 0 < y i₁ ∧ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0} := by
  classical
  set S : Set (n → ℝ) := {y | 0 < y i₁ ∧ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0}
  set p : n → ℝ := Function.update 0 i₁ 2
  have hθle : θ ≤ 1 := by rcases hθ with rfl | rfl <;> norm_num
  refine isPreconnected_of_joinedIn_base (p := p) fun y hy ↦ ?_
  set y₁ : n → ℝ := Function.update 0 i₁ (y i₁)
  have hJ1 : JoinedIn S y y₁ := by
    refine joinedIn_segment fun t ht ↦ ?_
    have hi : ((1 - t) • y + t • y₁) i₁ = y i₁ := by
      simp only [y₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]; ring
    refine ⟨by rw [hi]; exact hy.1, ?_⟩
    rw [hi]
    have hsum : ∑ j ∈ posIdx, (((1 - t) • y + t • y₁) j) ^ 2 ≤ ∑ j ∈ posIdx, (y j) ^ 2 :=
      Finset.sum_le_sum fun j hj ↦ by
        have hne : j ≠ i₁ := fun h ↦ hi₁ (h ▸ hj)
        simp only [y₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hne,
          Pi.zero_apply, mul_zero, add_zero, mul_pow]
        have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        nlinarith [h1t, sq_nonneg (y j)]
    linarith [hy.2]
  have hJ2 : JoinedIn S y₁ p := by
    refine joinedIn_segment fun t ht ↦ ?_
    have hi : ((1 - t) • y₁ + t • p) i₁ = (1 - t) * y i₁ + t * 2 := by
      simp only [y₁, p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_self]
    have hsum0 : ∑ j ∈ posIdx, (((1 - t) • y₁ + t • p) j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hne : j ≠ i₁ := fun h ↦ hi₁ (h ▸ hj)
        simp [y₁, p, Function.update_of_ne hne]
    change 0 < ((1 - t) • y₁ + t • p) i₁ ∧
      -(((1 - t) • y₁ + t • p) i₁) ^ 2 + ∑ j ∈ posIdx, (((1 - t) • y₁ + t • p) j) ^ 2 + θ < 0
    rw [hi, hsum0, add_zero]
    have hy1_sq : θ < (y i₁) ^ 2 := by
      linarith [hy.2, Finset.sum_nonneg (s := posIdx) fun j _ ↦ sq_nonneg (y j)]
    have hr_pos : 0 < (1 - t) * y i₁ + t * 2 := by
      rcases eq_or_lt_of_le ht.1 with rfl | _
      · simpa using hy.1
      · nlinarith [ht.2, hy.1]
    have hmin_sq : θ < (min (y i₁) 2) ^ 2 := by
      rcases min_cases (y i₁) 2 with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hy1_sq
      · rw [heq]; linarith
    have hsq : (min (y i₁) 2) ^ 2 ≤ ((1 - t) * y i₁ + t * 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (lt_min hy.1 (by norm_num)))
        (by nlinarith [ht.1, ht.2, min_le_left (y i₁) 2, min_le_right (y i₁) 2]) 2
    exact ⟨hr_pos, by linarith⟩
  exact hJ1.trans hJ2

/-- The negative branch `{y | y i₁ < 0 ∧ -(y i₁)^2 + ∑ j ∈ posIdx, (y j)^2 + θ < 0}` of the
canonical hyperbolic sublevel set is preconnected. -/
private lemma isPreconnected_canonical_neg
    (i₁ : n) (posIdx : Finset n) (θ : ℝ) (hθ : θ = 0 ∨ θ = 1) (hi₁ : i₁ ∉ posIdx) :
    IsPreconnected {y : n → ℝ | y i₁ < 0 ∧ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0} := by
  have himg : (fun y : n → ℝ ↦ -y) ''
      {y : n → ℝ | 0 < y i₁ ∧ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0} =
      {y : n → ℝ | y i₁ < 0 ∧ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0} := by
    ext y
    refine ⟨fun ⟨z, ⟨hz1, hz2⟩, hzy⟩ ↦ hzy ▸ ⟨by simpa using hz1, by simpa using hz2⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨-y, ⟨by simpa using hy1, by simpa using hy2⟩, neg_neg y⟩⟩
  rw [← himg]
  exact (isPreconnected_canonical_pos i₁ posIdx θ hθ hi₁).image _ continuous_neg.continuousOn

/-- **Nguyen--Sheu (2018) Separation Theorem**: for symmetric `B, C : Matrix n n ℝ`, the zero
level set of `inhomogQuad C c c₀` separates the strict sublevel set
`{x | inhomogQuad B b b₀ x < 0}` if and only if there exist an affine equivalence `e`, a scale
`μ > 0`, a negative index `i₁`, positive indices `posIdx` (`i₁ ∉ posIdx`), `θ ∈ {0, 1}`, and
affine coefficients `(d, d₀)` with `d i₁ ≠ 0` supported on `{i₁} ∪ posIdx` such that in the
coordinates `e`, `inhomogQuad B b b₀` takes the canonical hyperbolic form, `inhomogQuad C c c₀`
is affine, and `inhomogQuad B b b₀ ≥ 0` wherever `inhomogQuad C c c₀ = 0`. -/
theorem quadLevelSeparates_inhomogQuad_lt_iff [Fintype n]
    {B C : Matrix n n ℝ} (hB : B.IsSymm) (hC : C.IsSymm) (b c : n → ℝ) (b₀ c₀ : ℝ) :
    QuadLevelSeparates (inhomogQuad C c c₀) {x | inhomogQuad B b b₀ x < 0} ↔
      ∃ (e : (n → ℝ) ≃ᵃ[ℝ] (n → ℝ)) (μ : ℝ) (i₁ : n) (posIdx : Finset n) (θ : ℝ)
        (d : n → ℝ) (d₀ : ℝ),
        0 < μ ∧ i₁ ∉ posIdx ∧ (θ = 0 ∨ θ = 1) ∧ d i₁ ≠ 0 ∧
        (∀ j, j ≠ i₁ → j ∉ posIdx → d j = 0) ∧
        (∀ y, inhomogQuad B b b₀ (e y) =
          μ * (-(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ)) ∧
        (∀ y, inhomogQuad C c c₀ (e y) =
          d i₁ * y i₁ + ∑ j ∈ posIdx, d j * y j + d₀) ∧
        (∀ y, inhomogQuad C c c₀ (e y) = 0 → 0 ≤ inhomogQuad B b b₀ (e y)) := by
  classical
  constructor
  · intro hSep
    have hNotPre : ¬ IsPreconnected {x : n → ℝ | inhomogQuad B b b₀ x < 0} := fun hP ↦
      not_quadLevelSeparates_of_isPreconnected (continuous_inhomogQuad C c c₀) hP hSep
    rcases isPreconnected_setOf_inhomogQuad_lt_or_canonical hB b b₀ with hP | hCan
    · exact absurd hP hNotPre
    rcases hCan with ⟨e, μ, i₁, posIdx, θ, hμ, hi₁, hθ, hg⟩
    set S' : Set (n → ℝ) := {y | -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0}
    have hpre : e.toEquiv ⁻¹' {x | inhomogQuad B b b₀ x < 0} = S' := by
      ext y
      change inhomogQuad B b b₀ (e y) < 0 ↔ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0
      rw [hg y]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hμ h⟩
    have hSep' : QuadLevelSeparates (inhomogQuad C c c₀ ∘ e.toEquiv) S' := by
      rw [← hpre, quadLevelSeparates_comp_equiv]; exact hSep
    -- Pull back inhomogQuad C c c₀ along e to inhomogQuad C' c' c₀'
    set v : n → ℝ := e 0
    set A : Matrix n n ℝ := Matrix.of fun i j ↦ e.linear (Pi.single j 1) i
    have hA_mulVec : ∀ y : n → ℝ, A *ᵥ y = e.linear y := fun y ↦ by
      have hy : y = ∑ j : n, y j • Pi.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]
      conv_rhs => rw [hy, map_sum]
      ext i; simp [A, mulVec, dotProduct, mul_comm]
    set C' : Matrix n n ℝ := Aᵀ * C * A
    set c' : n → ℝ := Aᵀ *ᵥ (C *ᵥ v + c)
    set c₀' : ℝ := inhomogQuad C c c₀ v
    have hC' : C'.IsSymm := by
      rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hC.eq,
        ← Matrix.mul_assoc]
    have hh' : ∀ y : n → ℝ, inhomogQuad C c c₀ (e y) = inhomogQuad C' c' c₀' y := fun y ↦ by
      have he : e y = v + (1 : ℝ) • (A *ᵥ y) := by
        have h := e.map_vadd (0 : n → ℝ) y
        simpa [v, hA_mulVec, vadd_eq_add, add_comm] using h
      rw [he, inhomogQuad_add_smul hC c c₀ v (A *ᵥ y) 1, one_pow, mul_one, mul_one]
      have hq : (A *ᵥ y) ⬝ᵥ C *ᵥ (A *ᵥ y) = y ⬝ᵥ C' *ᵥ y := by
        rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
          mulVec_mulVec, mulVec_mulVec]
      have hl : (A *ᵥ y) ⬝ᵥ C *ᵥ v + c ⬝ᵥ A *ᵥ y = c' ⬝ᵥ y := by
        rw [dotProduct_comm (A *ᵥ y), dotProduct_mulVec, ← mulVec_transpose,
          dotProduct_mulVec c, ← mulVec_transpose, ← add_dotProduct, ← mulVec_add]
      rw [hq, hl]; simp only [c₀', inhomogQuad_apply]
    have hSepQ : QuadLevelSeparates (inhomogQuad C' c' c₀') S' := by
      convert hSep' using 1; ext y; exact (hh' y).symm
    -- Separate S' into its two preconnected branches Spos and Sneg
    set Spos : Set (n → ℝ) := {y | 0 < y i₁ ∧ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0}
    set Sneg : Set (n → ℝ) := {y | y i₁ < 0 ∧ -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0}
    have hθ0 : 0 ≤ θ := by rcases hθ with rfl | rfl <;> norm_num
    have hθ1 : θ ≤ 1 := by rcases hθ with rfl | rfl <;> norm_num
    have hS_eq : S' = Spos ∪ Sneg := by
      ext y
      refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.right And.right⟩
      have hsq : 0 < (y i₁) ^ 2 := by
        have hnn : 0 ≤ ∑ j ∈ posIdx, (y j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have : -(y i₁) ^ 2 + ∑ j ∈ posIdx, (y j) ^ 2 + θ < 0 := hy
        linarith
      exact (lt_or_gt_of_ne fun h0 ↦ by simp [h0] at hsq).elim
        (fun hlt ↦ Or.inr ⟨hlt, hy⟩) (fun hgt ↦ Or.inl ⟨hgt, hy⟩)
    -- Strict opposite signs of inhomogQuad C' c' c₀' on Spos and Sneg
    have hcontQ : Continuous (inhomogQuad C' c' c₀') := continuous_inhomogQuad C' c' c₀'
    have hNoPos := not_quadLevelSeparates_of_isPreconnected hcontQ
      (isPreconnected_canonical_pos i₁ posIdx θ hθ hi₁)
    have hNoNeg := not_quadLevelSeparates_of_isPreconnected hcontQ
      (isPreconnected_canonical_neg i₁ posIdx θ hθ hi₁)
    rw [quadLevelSeparates_iff] at hSepQ hNoPos hNoNeg
    rcases hSepQ with ⟨hneS, ⟨y₁, hy₁, hlt₁⟩, ⟨y₂, hy₂, hgt₂⟩⟩
    have hconst_sign : ∀ T ⊆ S',
        ¬ ((∀ x ∈ T, inhomogQuad C' c' c₀' x ≠ 0) ∧
          (∃ x ∈ T, inhomogQuad C' c' c₀' x < 0) ∧
          (∃ x ∈ T, 0 < inhomogQuad C' c' c₀' x)) →
        (∀ x ∈ T, inhomogQuad C' c' c₀' x < 0) ∨ (∀ x ∈ T, 0 < inhomogQuad C' c' c₀' x) := by
      intro T hT hno
      have hneT : ∀ x ∈ T, inhomogQuad C' c' c₀' x ≠ 0 := fun x hx ↦ hneS x (hT hx)
      by_cases hneg : ∃ x ∈ T, inhomogQuad C' c' c₀' x < 0
      · exact Or.inl fun x hx ↦ (lt_or_gt_of_ne (hneT x hx)).elim id
          fun h ↦ absurd ⟨hneT, hneg, ⟨x, hx, h⟩⟩ hno
      · push Not at hneg
        exact Or.inr fun x hx ↦ lt_of_le_of_ne (hneg x hx) (Ne.symm (hneT x hx))
    have hopp : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        (∀ y ∈ Spos, 0 < s * inhomogQuad C' c' c₀' y) ∧
        (∀ y ∈ Sneg, s * inhomogQuad C' c' c₀' y < 0) := by
      rcases hconst_sign Spos (fun _ h ↦ h.2) hNoPos with hpl | hpg <;>
        rcases hconst_sign Sneg (fun _ h ↦ h.2) hNoNeg with hnl | hng
      · exfalso; rw [hS_eq] at hy₂
        rcases hy₂ with h | h
        · linarith [hpl y₂ h]
        · linarith [hnl y₂ h]
      · exact ⟨-1, Or.inr rfl, fun y hy ↦ by linarith [hpl y hy],
          fun y hy ↦ by linarith [hng y hy]⟩
      · exact ⟨1, Or.inl rfl, fun y hy ↦ by linarith [hpg y hy],
          fun y hy ↦ by linarith [hnl y hy]⟩
      · exfalso; rw [hS_eq] at hy₁
        rcases hy₁ with h | h
        · linarith [hpg y₁ h]
        · linarith [hng y₁ h]
    rcases hopp with ⟨s, hs, hSpos_s, hSneg_s⟩
    have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    -- Vanishing of C' on the open recession cone implies C' = 0
    have hC'0 : C' = 0 := by
      refine eq_zero_of_isSymm_of_quad_eq_zero_on_cone hC' hi₁ fun u hu1 hu2 ↦ ?_
      set δ : ℝ := (u i₁) ^ 2 - ∑ j ∈ posIdx, (u j) ^ 2
      have hδ : 0 < δ := sub_pos.mpr hu2
      set T : ℝ := Real.sqrt ((θ + 1) / δ) + 1
      have hTpos : ∀ t ≥ T, 0 < t := fun t ht ↦ by linarith [Real.sqrt_nonneg ((θ + 1) / δ)]
      have hTsq : ∀ t ≥ T, θ < t ^ 2 * δ := fun t ht ↦ by
        have h1 : Real.sqrt ((θ + 1) / δ) < t := by linarith
        have h2 : (θ + 1) / δ < t ^ 2 := by
          rw [← Real.sq_sqrt (div_nonneg (by linarith) (le_of_lt hδ))]
          exact pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
        linarith [(div_lt_iff₀ hδ).mp h2]
      have hpos_ev : ∃ T₀ : ℝ, ∀ t ≥ T₀,
          0 < (s * (u ⬝ᵥ C' *ᵥ u)) * t ^ 2 + (s * (2 * (c' ⬝ᵥ u))) * t + s * c₀' := by
        refine ⟨T, fun t ht ↦ ?_⟩
        have hmem : t • u ∈ Spos := by
          refine ⟨mul_pos (hTpos t ht) hu1, ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
          have := hTsq t ht; simp only [δ] at this; linarith
        have hval := hSpos_s (t • u) hmem
        simp only [inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul] at hval
        linarith
      have hneg_ev : ∃ T₀ : ℝ, ∀ t ≥ T₀,
          0 < (-s * (u ⬝ᵥ C' *ᵥ u)) * t ^ 2 + (s * (2 * (c' ⬝ᵥ u))) * t + (-s * c₀') := by
        refine ⟨T, fun t ht ↦ ?_⟩
        have hmem : (-t) • u ∈ Sneg := by
          refine ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos (hTpos t ht)) hu1, ?_⟩
          simp only [Pi.smul_apply, smul_eq_mul, mul_pow, neg_sq, ← Finset.mul_sum]
          have := hTsq t ht; simp only [δ] at this; linarith
        have hval := hSneg_s ((-t) • u) hmem
        simp only [inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul] at hval
        linarith
      have hzero : s * (u ⬝ᵥ C' *ᵥ u) = 0 :=
        by linarith [nonneg_of_eventually_quad_pos hpos_ev, nonneg_of_eventually_quad_pos hneg_ev]
      exact (mul_eq_zero.mp hzero).resolve_left hs_ne
    -- Affine representation and support of d
    set d : n → ℝ := (2 : ℝ) • c'
    have haff : ∀ y : n → ℝ, inhomogQuad C' c' c₀' y = d ⬝ᵥ y + c₀' := fun y ↦ by
      simp only [inhomogQuad_apply, hC'0, zero_mulVec, dotProduct_zero, zero_add, d,
        smul_dotProduct, smul_eq_mul]
    have hd_zero : ∀ j : n, j ≠ i₁ → j ∉ posIdx → d j = 0 := by
      intro j hj1 hjpos
      set p0 : n → ℝ := Function.update 0 i₁ 2
      have hp0_mem : ∀ t : ℝ, p0 + t • Pi.single j 1 ∈ Spos := fun t ↦ by
        set w : n → ℝ := p0 + t • Pi.single j 1
        have hi : w i₁ = 2 := by simp [w, p0, Pi.single_eq_of_ne hj1.symm]
        have hsum : ∑ k ∈ posIdx, (w k) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            have hk1 : k ≠ i₁ := fun h ↦ hi₁ (h ▸ hk)
            have hkj : k ≠ j := fun h ↦ hjpos (h ▸ hk)
            simp [w, p0, Function.update_of_ne hk1, Pi.single_eq_of_ne hkj]
        exact ⟨by linarith, by rw [hi, hsum]; linarith⟩
      by_contra hdj
      set t0 : ℝ := -(s * (d ⬝ᵥ p0 + c₀') + 1) / (s * d j)
      have hpos := hSpos_s (p0 + t0 • Pi.single j 1) (hp0_mem t0)
      rw [haff, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one] at hpos
      have hcalc : s * (d ⬝ᵥ p0 + t0 * d j + c₀') = -1 := by
        simp only [t0]; field_simp [mul_ne_zero hs_ne hdj]; ring
      linarith
    have haff_sum : ∀ y : n → ℝ, inhomogQuad C c c₀ (e y) =
        d i₁ * y i₁ + ∑ j ∈ posIdx, d j * y j + c₀' := fun y ↦ by
      rw [hh', haff]
      have hsub : posIdx ⊆ Finset.univ.erase i₁ := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hi₁ (h ▸ hj), Finset.mem_univ j⟩
      have hdot : d ⬝ᵥ y = d i₁ * y i₁ + ∑ j ∈ posIdx, d j * y j := by
        simp only [dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        congr 1
        rw [← Finset.sum_subset hsub]
        intro j hj hnot
        rw [hd_zero j (Finset.ne_of_mem_erase hj) hnot, zero_mul]
      rw [hdot]
    have hne_pos : ∀ j ∈ posIdx, j ≠ i₁ := fun j hj h ↦ hi₁ (h ▸ hj)
    have hdi1 : d i₁ ≠ 0 := by
      intro h0
      have h1 := hSpos_s (Function.update 0 i₁ 2) ⟨by simp, by
        rw [Function.update_self, Finset.sum_eq_zero fun j hj ↦ by
          simp [Function.update_of_ne (hne_pos j hj)]]; linarith⟩
      have h2 := hSneg_s (Function.update 0 i₁ (-2)) ⟨by simp, by
        rw [Function.update_self, Finset.sum_eq_zero fun j hj ↦ by
          simp [Function.update_of_ne (hne_pos j hj)]]; linarith⟩
      have hsd : ∀ r : ℝ, ∑ j ∈ posIdx, d j * Function.update (0 : n → ℝ) i₁ r j = 0 := fun r ↦
        Finset.sum_eq_zero fun j hj ↦ by simp [Function.update_of_ne (hne_pos j hj)]
      rw [← hh', haff_sum, h0, zero_mul, hsd, add_zero, zero_add] at h1 h2; linarith
    have himp : ∀ y : n → ℝ, inhomogQuad C c c₀ (e y) = 0 → 0 ≤ inhomogQuad B b b₀ (e y) := by
      intro y hy; by_contra! hlt
      exact hneS y (by rw [hg] at hlt; change _ < 0; nlinarith) (by rw [← hh']; exact hy)
    exact ⟨e, μ, i₁, posIdx, θ, d, c₀', hμ, hi₁, hθ, hdi1, hd_zero, hg, haff_sum, himp⟩
  · -- Reverse direction: canonical affine hyperplane separates the canonical sublevel set
    rintro ⟨e, μ, i₁, posIdx, θ, d, d₀, hμ, hi₁, hθ, hdi1, _, hg, hh, himp⟩
    rw [← quadLevelSeparates_comp_equiv (inhomogQuad C c c₀) {x | inhomogQuad B b b₀ x < 0}
      e.toEquiv, quadLevelSeparates_iff]
    have hne_pos : ∀ j ∈ posIdx, j ≠ i₁ := fun j hj h ↦ hi₁ (h ▸ hj)
    have hθ1 : θ ≤ 1 := by rcases hθ with rfl | rfl <;> norm_num
    set t : ℝ := max 2 ((|d₀| + 1) / |d i₁|)
    have ht2 : 2 ≤ t := le_max_left _ _
    have htd : |d₀| + 1 ≤ |d i₁| * t :=
      (div_le_iff₀' (abs_pos.mpr hdi1)).mp (le_max_right _ _)
    have hg_pt : ∀ r : ℝ, 2 ≤ |r| → inhomogQuad B b b₀ (e (r • Pi.single i₁ 1)) < 0 := by
      intro r hr; rw [hg]
      rw [Finset.sum_eq_zero fun j hj ↦ by simp [Pi.single_eq_of_ne (hne_pos j hj)]]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, add_zero]
      have hrsq : 4 ≤ r ^ 2 := by rw [← sq_abs r]; nlinarith
      exact mul_neg_of_pos_of_neg hμ (by linarith)
    have hh_pt : ∀ r : ℝ, inhomogQuad C c c₀ (e (r • Pi.single i₁ 1)) = d i₁ * r + d₀ := by
      intro r; rw [hh, Finset.sum_eq_zero fun j hj ↦ by
        simp [Pi.single_eq_of_ne (hne_pos j hj)]]; simp
    set σ : ℝ := if 0 < d i₁ then 1 else -1
    have hσabs : |σ| = 1 := by by_cases h : 0 < d i₁ <;> simp [σ, h]
    have hσd : d i₁ * σ = |d i₁| := by
      by_cases h : 0 < d i₁
      · simp [σ, h, abs_of_pos h]
      · simp [σ, h, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hdi1)]
    refine ⟨fun y hy h0 ↦ not_lt_of_ge (himp y h0) hy,
      ⟨(-σ * t) • Pi.single i₁ 1, hg_pt (-σ * t) (by
        rw [abs_mul, abs_neg, hσabs, one_mul, abs_of_pos (by linarith)]; exact ht2), ?_⟩,
      ⟨(σ * t) • Pi.single i₁ 1, hg_pt (σ * t) (by
        rw [abs_mul, hσabs, one_mul, abs_of_pos (by linarith)]; exact ht2), ?_⟩⟩
    · change inhomogQuad C c c₀ (e ((-σ * t) • Pi.single i₁ 1)) < 0
      rw [hh_pt, show d i₁ * (-σ * t) = -(d i₁ * σ) * t by ring, hσd]
      linarith [le_abs_self d₀]
    · change 0 < inhomogQuad C c c₀ (e ((σ * t) • Pi.single i₁ 1))
      rw [hh_pt, show d i₁ * (σ * t) = (d i₁ * σ) * t by ring, hσd]
      linarith [neg_abs_le d₀]

/-- If the zero level set of `inhomogQuad C c c₀` separates `{x | inhomogQuad B b b₀ x < 0}`
(with `B, C` symmetric), then `C = 0` (the separating function must be affine). -/
theorem eq_zero_of_quadLevelSeparates_inhomogQuad_lt [Fintype n]
    {B C : Matrix n n ℝ} (hB : B.IsSymm) (hC : C.IsSymm) (b c : n → ℝ) (b₀ c₀ : ℝ)
    (hSep : QuadLevelSeparates (inhomogQuad C c c₀) {x | inhomogQuad B b b₀ x < 0}) :
    C = 0 := by
  rcases (quadLevelSeparates_inhomogQuad_lt_iff hB hC b c b₀ c₀).mp hSep with
    ⟨e, _, i₁, posIdx, _, d, d₀, _, _, _, _, _, _, hh, _⟩
  refine eq_zero_of_isSymm_of_forall_quad_eq_zero hC fun x ↦ ?_
  set y : n → ℝ := e.linear.symm x
  set v : n → ℝ := e 0
  have he_pos : e y = v + (1 : ℝ) • x := by
    simpa [v, y, vadd_eq_add, add_comm] using e.map_vadd (0 : n → ℝ) y
  have he_neg : e (-y) = v + (-1 : ℝ) • x := by
    simpa [v, y, vadd_eq_add, add_comm, map_neg] using e.map_vadd (0 : n → ℝ) (-y)
  have h1 := inhomogQuad_add_smul hC c c₀ v x 1
  have h2 := inhomogQuad_add_smul hC c c₀ v x (-1)
  rw [← he_pos, hh y] at h1
  rw [← he_neg, hh (-y)] at h2
  have h0 : inhomogQuad C c c₀ v = d₀ := by simpa [v] using hh 0
  have hsum_neg : ∑ j ∈ posIdx, d j * (-y) j = -(∑ j ∈ posIdx, d j * y j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hsum_neg, Pi.neg_apply, mul_neg] at h2
  linarith

end NguyenSheuSeparation

/-! ### Xia--Wang--Sheu / Nguyen--Sheu Equality $\mathcal{S}$-Lemma -/

section EqualitySLemma

variable {n : Type*}

/-- **Equality $\mathcal{S}$-Lemma** (Xia--Wang--Sheu 2016; Nguyen--Sheu 2018): for symmetric
matrices `B, C : Matrix n n ℝ`, vectors `b, c : n → ℝ`, and constants `b₀, c₀ : ℝ` satisfying
two-sided strict feasibility (`∃ x₁, inhomogQuad C c c₀ x₁ < 0` and
`∃ x₂, 0 < inhomogQuad C c c₀ x₂`), the zero level set of `inhomogQuad C c c₀` fails to separate
`{x | inhomogQuad B b b₀ x < 0}` if and only if the exact equality $\mathcal{S}$-lemma holds:
`(∀ x, inhomogQuad C c c₀ x = 0 → 0 ≤ inhomogQuad B b b₀ x)` implies the existence of an
unconstrained multiplier `lam : ℝ` with
`∀ x, 0 ≤ inhomogQuad B b b₀ x + lam * inhomogQuad C c c₀ x`. -/
theorem sLemma_eq_iff [Fintype n]
    {B C : Matrix n n ℝ} (hB : B.IsSymm) (hC : C.IsSymm) (b c : n → ℝ) (b₀ c₀ : ℝ)
    (hNeg : ∃ x₁, inhomogQuad C c c₀ x₁ < 0)
    (hPos : ∃ x₂, 0 < inhomogQuad C c c₀ x₂) :
    ¬ QuadLevelSeparates (inhomogQuad C c c₀) {x | inhomogQuad B b b₀ x < 0} ↔
      ((∀ x, inhomogQuad C c c₀ x = 0 → 0 ≤ inhomogQuad B b b₀ x) →
        ∃ lam : ℝ, ∀ x, 0 ≤ inhomogQuad B b b₀ x + lam * inhomogQuad C c c₀ x) := by
  classical
  constructor
  · intro hNotSep hImp
    rw [quadLevelSeparates_iff] at hNotSep
    have hne : ∀ x ∈ {x | inhomogQuad B b b₀ x < 0}, inhomogQuad C c c₀ x ≠ 0 := fun x hx h0 ↦
      not_lt_of_ge (hImp x h0) hx
    have hcases : (¬ ∃ x, inhomogQuad B b b₀ x < 0 ∧ inhomogQuad C c c₀ x < 0) ∨
        (¬ ∃ x, inhomogQuad B b b₀ x < 0 ∧ 0 < inhomogQuad C c c₀ x) := by
      by_contra! hboth; exact hNotSep ⟨hne, hboth.1, hboth.2⟩
    rcases hcases with hno_neg | hno_pos
    · have hinfeas : ¬ ∃ x, inhomogQuad B b b₀ x < 0 ∧ inhomogQuad C c c₀ x ≤ 0 := by
        rintro ⟨x, hgx, hhx⟩
        rcases lt_or_eq_of_le hhx with hlt | heq
        · exact hno_neg ⟨x, hgx, hlt⟩
        · exact not_lt_of_ge (hImp x heq) hgx
      rcases (sLemma_inhomog_not_exists_lt_iff hB hC hNeg).mp hinfeas with ⟨lam, _, hlam⟩
      exact ⟨lam, hlam⟩
    · have hSlater' : ∃ x₂, inhomogQuad (-C) (-c) (-c₀) x₂ < 0 := by
        rcases hPos with ⟨x₂, hx₂⟩; exact ⟨x₂, by rw [inhomogQuad_neg]; linarith⟩
      have hinfeas : ¬ ∃ x, inhomogQuad B b b₀ x < 0 ∧ inhomogQuad (-C) (-c) (-c₀) x ≤ 0 := by
        rintro ⟨x, hgx, hhx⟩
        rw [inhomogQuad_neg] at hhx
        rcases lt_or_eq_of_le (show 0 ≤ inhomogQuad C c c₀ x by linarith) with hgt | heq
        · exact hno_pos ⟨x, hgx, hgt⟩
        · exact not_lt_of_ge (hImp x heq.symm) hgx
      rcases (sLemma_inhomog_not_exists_lt_iff hB hC.neg hSlater').mp hinfeas with ⟨lam, _, hlam⟩
      exact ⟨-lam, fun x ↦ by have hx := hlam x; rw [inhomogQuad_neg] at hx; linarith⟩
  · intro hS hSep
    rcases (quadLevelSeparates_inhomogQuad_lt_iff hB hC b c b₀ c₀).mp hSep with
      ⟨e, μ, i₁, posIdx, θ, d, d₀, hμ, hi₁, _, _, _, hg, hh, himp⟩
    have hImp : ∀ x, inhomogQuad C c c₀ x = 0 → 0 ≤ inhomogQuad B b b₀ x := fun x hx ↦ by
      simpa using himp (e.symm x) (by simpa using hx)
    rcases hS hImp with ⟨lam, hlam⟩
    have hne_pos : ∀ j ∈ posIdx, j ≠ i₁ := fun j hj h ↦ hi₁ (h ▸ hj)
    have hge : 0 ≤ -μ := by
      refine nonneg_of_eventually_quad_pos (b := lam * d i₁) (c := μ * θ + lam * d₀ + 1)
        ⟨0, fun t _ ↦ ?_⟩
      have hx := hlam (e (t • Pi.single i₁ 1))
      rw [hg, hh, Finset.sum_eq_zero fun j hj ↦ by simp [Pi.single_eq_of_ne (hne_pos j hj)],
        Finset.sum_eq_zero fun j hj ↦ by simp [Pi.single_eq_of_ne (hne_pos j hj)]] at hx
      simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, add_zero] at hx
      linarith
    linarith

end EqualitySLemma

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial `Fin 2` witness of `Optimization.QuadLevelSeparates`: the hyperplane `h(x, y) = 2x`
separates the hyperbolic strict sublevel set `{-(x 0)^2 + (x 1)^2 + 1 < 0}`. -/
theorem exists_quadLevelSeparates_witness_fin_two :
    ∃ (B C : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (b₀ c₀ : ℝ),
      B.IsSymm ∧ C.IsSymm ∧
      QuadLevelSeparates (inhomogQuad C c c₀) {x | inhomogQuad B b b₀ x < 0} := by
  refine ⟨diagonal ![-1, 1], 0, 0, ![1, 0], 1, 0, isSymm_diagonal _, isSymm_zero, ?_⟩
  rw [quadLevelSeparates_iff]
  have hg : ∀ x : Fin 2 → ℝ,
      inhomogQuad (diagonal ![-1, 1]) 0 1 x = -(x 0) ^ 2 + (x 1) ^ 2 + 1 := fun x ↦ by
    simp [inhomogQuad_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
  have hh : ∀ x : Fin 2 → ℝ,
      inhomogQuad (0 : Matrix (Fin 2) (Fin 2) ℝ) ![1, 0] 0 x = 2 * x 0 := fun x ↦ by
    simp [inhomogQuad_apply, dotProduct, Fin.sum_univ_two]
  refine ⟨fun x hx h0 ↦ ?_,
    ⟨![-2, 0], by change inhomogQuad _ _ _ _ < 0; rw [hg]; norm_num, by rw [hh]; norm_num⟩,
    ⟨![2, 0], by change inhomogQuad _ _ _ _ < 0; rw [hg]; norm_num, by rw [hh]; norm_num⟩⟩
  change inhomogQuad (diagonal ![-1, 1]) 0 1 x < 0 at hx
  rw [hg] at hx; rw [hh] at h0
  have hx0 : x 0 = 0 := by linarith
  rw [hx0] at hx; nlinarith [sq_nonneg (x 1)]

/-- Nontrivial indefinite `Fin 2` witness for the equality $\mathcal{S}$-lemma: for
`g(x, y) = 2 x^2 - y^2` and `h(x, y) = -x^2 + y^2`, two-sided strict feasibility holds, `h` does
not separate `{g < 0}`, `h = 0 → g ≥ 0`, and `g + 1 * h ≥ 0` everywhere. -/
theorem exists_sLemma_eq_witness_fin_two :
    ∃ (B C : Matrix (Fin 2) (Fin 2) ℝ) (b c : Fin 2 → ℝ) (b₀ c₀ : ℝ),
      B.IsSymm ∧ C.IsSymm ∧ C ≠ 0 ∧
      (∃ x₁, inhomogQuad C c c₀ x₁ < 0) ∧
      (∃ x₂, 0 < inhomogQuad C c c₀ x₂) ∧
      ¬ QuadLevelSeparates (inhomogQuad C c c₀) {x | inhomogQuad B b b₀ x < 0} ∧
      (∀ x, inhomogQuad C c c₀ x = 0 → 0 ≤ inhomogQuad B b b₀ x) ∧
      ∃ lam : ℝ, ∀ x, 0 ≤ inhomogQuad B b b₀ x + lam * inhomogQuad C c c₀ x := by
  set B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, -1]
  set C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
  have hB : B.IsSymm := isSymm_diagonal _
  have hC : C.IsSymm := isSymm_diagonal _
  have hCne : C ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) 0; norm_num [C] at this
  have hg : ∀ x : Fin 2 → ℝ, inhomogQuad B 0 0 x = 2 * (x 0) ^ 2 - (x 1) ^ 2 := fun x ↦ by
    simp [B, inhomogQuad_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]; ring
  have hh : ∀ x : Fin 2 → ℝ, inhomogQuad C 0 0 x = -(x 0) ^ 2 + (x 1) ^ 2 := fun x ↦ by
    simp [C, inhomogQuad_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
  refine ⟨B, C, 0, 0, 0, 0, hB, hC, hCne, ⟨![1, 0], by rw [hh]; norm_num⟩,
    ⟨![0, 1], by rw [hh]; norm_num⟩,
    fun hSep ↦ hCne (eq_zero_of_quadLevelSeparates_inhomogQuad_lt hB hC 0 0 0 0 hSep),
    fun x hx ↦ by rw [hh] at hx; rw [hg]; nlinarith [sq_nonneg (x 0)],
    ⟨1, fun x ↦ by rw [hg, hh]; nlinarith [sq_nonneg (x 0)]⟩⟩

/-- Sharpness witness on `Fin 1`: for `g(x) = -x^2 + 1` and `h(x) = 2x`, two-sided strict
feasibility and `h(x) = 0 → g(x) ≥ 0` both hold, yet `h` separates `{g < 0}` and no multiplier
`lam : ℝ` satisfies `g(x) + lam * h(x) ≥ 0` for all `x`. -/
theorem exists_sLemma_eq_sharpness_fin_one :
    ∃ (B C : Matrix (Fin 1) (Fin 1) ℝ) (b c : Fin 1 → ℝ) (b₀ c₀ : ℝ),
      B.IsSymm ∧ C.IsSymm ∧
      (∃ x₁, inhomogQuad C c c₀ x₁ < 0) ∧
      (∃ x₂, 0 < inhomogQuad C c c₀ x₂) ∧
      QuadLevelSeparates (inhomogQuad C c c₀) {x | inhomogQuad B b b₀ x < 0} ∧
      (∀ x, inhomogQuad C c c₀ x = 0 → 0 ≤ inhomogQuad B b b₀ x) ∧
      ¬ ∃ lam : ℝ, ∀ x, 0 ≤ inhomogQuad B b b₀ x + lam * inhomogQuad C c c₀ x := by
  set B : Matrix (Fin 1) (Fin 1) ℝ := diagonal ![-1]
  have hB : B.IsSymm := isSymm_diagonal _
  have hC : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsSymm := isSymm_zero
  have hg : ∀ x : Fin 1 → ℝ, inhomogQuad B 0 1 x = -(x 0) ^ 2 + 1 := fun x ↦ by
    simp [B, inhomogQuad_apply, dotProduct, mulVec_diagonal, sq]
  have hh : ∀ x : Fin 1 → ℝ,
      inhomogQuad (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 x = 2 * x 0 := fun x ↦ by
    simp [inhomogQuad_apply, dotProduct]
  have hNeg : ∃ x₁, inhomogQuad (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 x₁ < 0 :=
    ⟨![-1], by rw [hh]; norm_num⟩
  have hPos : ∃ x₂, 0 < inhomogQuad (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 x₂ :=
    ⟨![1], by rw [hh]; norm_num⟩
  have hSep : QuadLevelSeparates (inhomogQuad (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0)
      {x | inhomogQuad B 0 1 x < 0} := by
    rw [quadLevelSeparates_iff]
    refine ⟨fun x hx h0 ↦ ?_,
      ⟨![-2], by change inhomogQuad _ _ _ _ < 0; rw [hg]; norm_num, by rw [hh]; norm_num⟩,
      ⟨![2], by change inhomogQuad _ _ _ _ < 0; rw [hg]; norm_num, by rw [hh]; norm_num⟩⟩
    change inhomogQuad B 0 1 x < 0 at hx
    rw [hg] at hx; rw [hh] at h0
    have : x 0 = 0 := by linarith
    rw [this] at hx; norm_num at hx
  have hImp : ∀ x, inhomogQuad (0 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 0 x = 0 →
      0 ≤ inhomogQuad B 0 1 x := fun x hx ↦ by
    rw [hh] at hx
    rw [hg]
    have : x 0 = 0 := by linarith
    rw [this]; norm_num
  refine ⟨B, 0, 0, ![1], 1, 0, hB, hC, hNeg, hPos, hSep, hImp, fun hEx ↦
    ((sLemma_eq_iff hB hC 0 ![1] 1 0 hNeg hPos).mpr (fun _ ↦ hEx)) hSep⟩

end Witnesses

end Matrix
