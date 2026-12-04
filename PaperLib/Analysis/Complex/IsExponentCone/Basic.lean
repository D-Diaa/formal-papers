/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Exponent Cones, Restricted Polynomial Algebras, and Algebraic Hulls

This module develops the algebraic, convex-geometric, and complex-analytic foundations for
multivariate polynomials whose exponent vectors are constrained to lie in a convex cone or
convex subset of the positive orthant $\mathbb{R}_+^\iota$, proved unconditionally under standard
Lean axioms:

* exponent cones $\Gamma \subseteq \mathbb{R}_+^\iota$, generated cones $\Gamma_S = \mathbb{R}_+ S$,
  and lattice exponent submonoids $M_\Gamma = \Gamma \cap \mathbb{N}^{(\iota)}$;
* degree-dilated restricted polynomial spaces $\mathcal{P}^S_m$, cone polynomial subalgebras
  $\mathcal{P}^\Gamma \subseteq \mathbb{C}[X_i : i \in \iota]$, and set-restricted polynomial
  sets $\mathcal{P}^S = \bigcup_{m \ge 0} \mathcal{P}^S_m$;
* algebraic polynomial hulls $\widehat{K}^{\mathcal{B}}$, algebraic rational hulls
  $\mathcal{R}_{\mathcal{B}}(K)$, $\mathcal{B}$-convexity, and rational convexity with respect to
  an arbitrary unital $\mathbb{C}$-subalgebra $\mathcal{B} \subseteq \mathbb{C}[X_i : i \in \iota]$;
* monomial subalgebras, good exponent sets $G(\mathcal{B})$ and $G_\Gamma$, and good coordinate
  loci $U_{\mathcal{B}}$ and $U_\Gamma$;
* sparse polynomial polyhedra around a compact set, uniform closures $A_{\mathcal{B}}(K)$ and
  $A^{\mathrm{rat}}_{\mathcal{B}}(K)$ in $C(K, \mathbb{C})$, the Oka--Weil and rational Oka--Weil
  approximation properties, and continuous escaping families of polynomial hypersurfaces.

## Main definitions

* `PaperLib.Complex.toRealVec`, `PaperLib.Complex.positiveOrthant`,
  `PaperLib.Complex.IsExponentCone`, `PaperLib.Complex.coneOfSet`,
  `PaperLib.Complex.coneMonoid`: exponent cones in the positive orthant and their lattice
  submonoids.
* `PaperLib.Complex.polyConeDegree`, `PaperLib.Complex.polyCone`, `PaperLib.Complex.polySet`:
  polynomial submodules and subalgebras with restricted exponent support.
* `PaperLib.Complex.algHull`, `PaperLib.Complex.algRationalHull`,
  `PaperLib.Complex.rationalHull`, `PaperLib.Complex.IsAlgConvex`,
  `PaperLib.Complex.IsRationallyConvex`: algebraic polynomial and rational hulls relative to
  unital polynomial subalgebras.
* `PaperLib.Complex.IsMonomialAlgebra`, `PaperLib.Complex.goodExponents`,
  `PaperLib.Complex.goodLocus`, `PaperLib.Complex.goodExponentsCone`,
  `PaperLib.Complex.goodLocusCone`: monomial subalgebras, good exponents, and nonvanishing
  coordinate loci.
* `PaperLib.Complex.IsSparsePolyhedronAround`, `PaperLib.Complex.restrictPoly`,
  `PaperLib.Complex.restrictPolyAlgHom`, `PaperLib.Complex.uniformClosureAlg`,
  `PaperLib.Complex.ratQuotientSubalgebra`, `PaperLib.Complex.uniformClosureRatAlg`,
  `PaperLib.Complex.HasOkaWeilProperty`, `PaperLib.Complex.HasRationalOkaWeilProperty`,
  `PaperLib.Complex.IsContinuousPolyFamily`, `PaperLib.Complex.IsEscapingHypersurfaceFamily`:
  sparse polyhedra, uniform function algebras on compact sets, Oka--Weil approximation properties,
  and escaping families of hypersurfaces.

## Main results

* `PaperLib.Complex.mem_coneOfSet_of_convex`, `PaperLib.Complex.isExponentCone_coneOfSet`,
  `PaperLib.Complex.isExponentCone_singleton_zero`,
  `PaperLib.Complex.isExponentCone_coneOfSet_positiveOrthant`,
  `PaperLib.Complex.mem_coneMonoid_iff`: generated exponent cones and lattice monoids.
* `PaperLib.Complex.mem_polyConeDegree_iff`, `PaperLib.Complex.monomial_mem_polyCone`,
  `PaperLib.Complex.mem_polyCone_iff`, `PaperLib.Complex.mem_polySet_iff`,
  `PaperLib.Complex.polySet_eq_polyCone`: support characterizations and equality
  $\mathcal{P}^S = \mathcal{P}^{\Gamma_S}$.
* `PaperLib.Complex.subset_algHull`, `PaperLib.Complex.subset_algRationalHull`,
  `PaperLib.Complex.algRationalHull_subset_algHull`, `PaperLib.Complex.algHull_anti`,
  `PaperLib.Complex.algRationalHull_anti`, `PaperLib.Complex.algHull_mono`,
  `PaperLib.Complex.algRationalHull_mono`, `PaperLib.Complex.algHull_algHull`,
  `PaperLib.Complex.algRationalHull_algRationalHull`,
  `PaperLib.Complex.algHull_top_eq_polynomialHull`,
  `PaperLib.Complex.polynomialHull_subset_algHull`,
  `PaperLib.Complex.rationalHull_subset_algRationalHull`, `PaperLib.Complex.isClosed_algHull`,
  `PaperLib.Complex.isClosed_algRationalHull`, `PaperLib.Complex.notMem_algRationalHull_iff`:
  monotonicity, idempotence, closedness, and separation properties of subalgebra hulls.
* `PaperLib.Complex.isMonomialAlgebra_polyCone`, `PaperLib.Complex.mem_goodExponents_iff`,
  `PaperLib.Complex.mem_goodLocus_iff`, `PaperLib.Complex.mem_goodLocusCone_iff`,
  `PaperLib.Complex.mem_goodExponentsCone_iff`: monomial algebra and good-locus characterizations.
* `PaperLib.Complex.restrictPoly_apply`, `PaperLib.Complex.restrictPolyAlgHom_apply`,
  `PaperLib.Complex.mem_uniformClosureAlg_iff`, `PaperLib.Complex.isClosed_uniformClosureAlg`,
  `PaperLib.Complex.mem_uniformClosureRatAlg_iff`,
  `PaperLib.Complex.isClosed_uniformClosureRatAlg`: polynomial restriction and uniform-closure
  characterizations.

## References

* S. G. Krantz, *Function Theory of Several Complex Variables*, 2nd ed., AMS Chelsea Publishing,
  Providence, RI, 2001, `doi:10.1090/chel/340`.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, Amsterdam, 1973, `doi:10.1016/s0924-6509(08)x7016-3`.
* J. Wermer, *Banach Algebras and Several Complex Variables*, 2nd ed., Springer, New York, 1976,
  `doi:10.1007/978-1-4757-3878-0`.
* J. Siciak, *Extremal plurisubharmonic functions in $\mathbb{C}^N$*, Ann. Polon. Math. **39**
  (1981), 175–211, `doi:10.4064/ap-39-1-175-211`.
* J. Duval and N. Sibony, *Polynomial convexity, rational convexity, and currents*, Duke Math. J.
  **79** (1995), 487–513, `doi:10.1215/s0012-7094-95-07912-5`.
* T. Bloom and N. Levenberg, *Weighted pluripotential theory in $\mathbb{C}^N$*, Amer. J. Math.
  **125** (2003), 57–103, `doi:10.1353/ajm.2003.0002`.
-/

public section

namespace PaperLib.Complex

open Filter Metric MvPolynomial Set Topology
open scoped Pointwise

/-! ### Exponent Cones and Lattice Monoids -/

section Exponents

variable {ι : Type*}

/-- Embed a finitely supported multi-index `α : ι →₀ ℕ` into `ι → ℝ`. -/
noncomputable def toRealVec (α : ι →₀ ℕ) : ι → ℝ :=
  fun i ↦ (α i : ℝ)

/-- Coordinate evaluation of `toRealVec`. -/
@[simp]
theorem toRealVec_apply (α : ι →₀ ℕ) (i : ι) : toRealVec α i = (α i : ℝ) := by
  unfold toRealVec
  rfl

/-- `toRealVec` maps `0` to `0`. -/
@[simp]
theorem toRealVec_zero : toRealVec (0 : ι →₀ ℕ) = 0 := by
  ext i; simp

/-- `toRealVec` preserves addition. -/
@[simp]
theorem toRealVec_add (α β : ι →₀ ℕ) :
    toRealVec (α + β) = toRealVec α + toRealVec β := by
  ext i; simp [Nat.cast_add]

/-- `toRealVec` preserves natural scalar multiplication. -/
@[simp]
theorem toRealVec_nsmul (k : ℕ) (α : ι →₀ ℕ) :
    toRealVec (k • α) = (k : ℝ) • toRealVec α := by
  ext i; simp

/-- Embedding `ι →₀ ℕ` into `ι → ℝ` via `toRealVec` is injective. -/
theorem toRealVec_injective : Function.Injective (toRealVec (ι := ι)) := by
  intro α β h
  ext i
  exact Nat.cast_injective (congr_fun h i)

/-- The positive orthant `ℝ₊^ι = {x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
def positiveOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x | ∀ i, 0 ≤ x i}

/-- Membership characterization for `positiveOrthant ι`. -/
theorem mem_positiveOrthant_iff {x : ι → ℝ} :
    x ∈ positiveOrthant ι ↔ ∀ i, 0 ≤ x i :=
  Iff.rfl

/-- Every natural multi-index `α` maps into the positive orthant `ℝ₊^ι`. -/
theorem toRealVec_mem_positiveOrthant (α : ι →₀ ℕ) :
    toRealVec α ∈ positiveOrthant ι :=
  fun _ ↦ Nat.cast_nonneg _

/-- A convex cone `Γ : ConvexCone ℝ (ι → ℝ)` is an *exponent cone* in `ℝ₊^ι` if
`0 ∈ Γ` and `Γ ⊆ ℝ₊^ι`. -/
@[ext]
structure IsExponentCone (Γ : ConvexCone ℝ (ι → ℝ)) : Prop where
  /-- The origin `0` belongs to `Γ`. -/
  zero_mem : (0 : ι → ℝ) ∈ Γ
  /-- Every element of `Γ` lies in the positive orthant `ℝ₊^ι`. -/
  subset_positiveOrthant : (Γ : Set (ι → ℝ)) ⊆ positiveOrthant ι

/-- The convex cone `Γ_S = ℝ₊ S` generated by a subset `S ⊆ (ι → ℝ)`. -/
@[expose]
def coneOfSet (S : Set (ι → ℝ)) : ConvexCone ℝ (ι → ℝ) :=
  ConvexCone.hull ℝ S

/-- Membership in `coneOfSet S` when `S` is convex and `0 ∈ S`: `x ∈ ℝ₊ S` iff `x = t • s`
for some `t ≥ 0` and `s ∈ S`. -/
theorem mem_coneOfSet_of_convex {S : Set (ι → ℝ)} (hS : Convex ℝ S) (h0 : (0 : ι → ℝ) ∈ S)
    {x : ι → ℝ} :
    x ∈ coneOfSet S ↔ ∃ (t : ℝ) (s : ι → ℝ), 0 ≤ t ∧ s ∈ S ∧ x = t • s := by
  constructor
  · intro hx
    let C : ConvexCone ℝ (ι → ℝ) :=
      { carrier := {y | ∃ (t : ℝ) (s : ι → ℝ), 0 ≤ t ∧ s ∈ S ∧ y = t • s}
        smul_mem' := by
          rintro c hc _ ⟨t, s, ht, hs, rfl⟩
          exact ⟨c * t, s, mul_nonneg hc.le ht, hs, by rw [smul_smul]⟩
        add_mem' := by
          rintro _ ⟨t₁, s₁, ht₁, hs₁, rfl⟩ _ ⟨t₂, s₂, ht₂, hs₂, rfl⟩
          rcases (add_nonneg ht₁ ht₂).eq_or_lt with hsum0 | hsumpos
          · have ht10 : t₁ = 0 := by linarith
            have ht20 : t₂ = 0 := by linarith
            exact ⟨0, 0, le_rfl, h0, by simp [ht10, ht20]⟩
          · refine ⟨t₁ + t₂, (t₁ / (t₁ + t₂)) • s₁ + (t₂ / (t₁ + t₂)) • s₂, hsumpos.le,
              hS hs₁ hs₂ (div_nonneg ht₁ hsumpos.le) (div_nonneg ht₂ hsumpos.le) ?_, ?_⟩
            · rw [← add_div, div_self hsumpos.ne']
            · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsumpos.ne',
                mul_div_cancel₀ _ hsumpos.ne'] }
    have hSC : S ⊆ C := fun s hs ↦ ⟨1, s, zero_le_one, hs, by simp⟩
    exact (ConvexCone.hull_min hSC) hx
  · rintro ⟨t, s, ht, hs, rfl⟩
    rcases ht.eq_or_lt with rfl | htpos
    · rw [zero_smul]
      exact ConvexCone.subset_hull h0
    · exact (coneOfSet S).smul_mem htpos (ConvexCone.subset_hull hs)

/-- If `0 ∈ S` and `S ⊆ ℝ₊^ι`, then `coneOfSet S` is an exponent cone. -/
theorem isExponentCone_coneOfSet {S : Set (ι → ℝ)} (hS0 : (0 : ι → ℝ) ∈ S)
    (hSpos : S ⊆ positiveOrthant ι) : IsExponentCone (coneOfSet S) where
  zero_mem := ConvexCone.subset_hull hS0
  subset_positiveOrthant := by
    let P : ConvexCone ℝ (ι → ℝ) :=
      { carrier := positiveOrthant ι
        smul_mem' := fun c hc x hx i ↦ mul_nonneg hc.le (hx i)
        add_mem' := fun x hx y hy i ↦ add_nonneg (hx i) (hy i) }
    exact ConvexCone.hull_min (C := P) hSpos

/-- The singleton zero cone `coneOfSet {0}` is an exponent cone. -/
theorem isExponentCone_singleton_zero :
    IsExponentCone (coneOfSet {(0 : ι → ℝ)}) :=
  isExponentCone_coneOfSet (mem_singleton _) (singleton_subset_iff.2 fun _ ↦ le_rfl)

/-- The cone generated by the full positive orthant `positiveOrthant ι` is an exponent cone. -/
theorem isExponentCone_coneOfSet_positiveOrthant :
    IsExponentCone (coneOfSet (positiveOrthant ι)) :=
  isExponentCone_coneOfSet (fun _ ↦ le_rfl) Subset.rfl

/-- The additive submonoid `M_Γ = Γ ∩ (ι →₀ ℕ)` of lattice points in an exponent cone `Γ`. -/
def coneMonoid (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ) :
    AddSubmonoid (ι →₀ ℕ) where
  carrier := {α | toRealVec α ∈ Γ}
  zero_mem' := by simpa using h0
  add_mem' {α β} hα hβ := by
    change toRealVec (α + β) ∈ Γ
    rw [toRealVec_add]
    exact Γ.add_mem hα hβ

/-- Membership characterization for `coneMonoid Γ h0`. -/
@[simp]
theorem mem_coneMonoid_iff {Γ : ConvexCone ℝ (ι → ℝ)} {h0 : (0 : ι → ℝ) ∈ Γ}
    {α : ι →₀ ℕ} :
    α ∈ coneMonoid Γ h0 ↔ toRealVec α ∈ Γ :=
  Iff.rfl

/-! ### Restricted Polynomial Spaces and Algebras -/

/-- The `ℂ`-submodule `𝒫^S_m` of polynomials whose exponents lie in `m S ∩ (ι →₀ ℕ)`. -/
noncomputable def polyConeDegree (S : Set (ι → ℝ)) (m : ℕ) :
    Submodule ℂ (MvPolynomial ι ℂ) :=
  Submodule.span ℂ {p | ∃ α : ι →₀ ℕ, toRealVec α ∈ (m : ℝ) • S ∧ p = monomial α 1}

/-- Membership characterization of `polyConeDegree S m` by exponent support. -/
theorem mem_polyConeDegree_iff {S : Set (ι → ℝ)} {m : ℕ} {p : MvPolynomial ι ℂ} :
    p ∈ polyConeDegree S m ↔ ∀ α ∈ p.support, toRealVec α ∈ (m : ℝ) • S := by
  classical
  constructor
  · intro hp
    change p ∈ Submodule.span ℂ _ at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      intro β hβ
      rw [support_monomial] at hβ
      split_ifs at hβ with h1
      · simp at hβ
      · simp only [Finset.mem_singleton] at hβ
        rwa [hβ]
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro α hα
      rcases Finset.mem_union.1 (support_add hα) with h | h
      · exact ihx α h
      · exact ihy α h
    | smul c x _ ihx =>
      intro α hα
      exact ihx α (support_smul hα)
  · intro hp
    rw [p.as_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have h1 : p.coeff α • monomial α (1 : ℂ) = monomial α (p.coeff α) := by
      simp [smul_monomial]
    rw [← h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hp α hα, rfl⟩)

/-- The unital `ℂ`-subalgebra `𝒫^Γ = ℂ[M_Γ]` of polynomials with exponents in `M_Γ`. -/
noncomputable def polyCone (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ) :
    Subalgebra ℂ (MvPolynomial ι ℂ) :=
  Algebra.adjoin ℂ ((fun α : ι →₀ ℕ ↦ monomial α (1 : ℂ)) '' (coneMonoid Γ h0 : Set _))

/-- A monomial `c * X^α` belongs to `polyCone Γ h0` whenever `α ∈ Γ`. -/
theorem monomial_mem_polyCone {Γ : ConvexCone ℝ (ι → ℝ)} {h0 : (0 : ι → ℝ) ∈ Γ}
    {α : ι →₀ ℕ} (hα : toRealVec α ∈ Γ) (c : ℂ) :
    monomial α c ∈ polyCone Γ h0 := by
  have h1 : monomial α (1 : ℂ) ∈ polyCone Γ h0 :=
    Algebra.subset_adjoin ⟨α, hα, rfl⟩
  have h2 : c • monomial α (1 : ℂ) = monomial α c := by simp [smul_monomial]
  rw [← h2]
  exact Subalgebra.smul_mem _ h1 c

/-- Membership characterization of `polyCone Γ h0` by exponent support. -/
theorem mem_polyCone_iff {Γ : ConvexCone ℝ (ι → ℝ)} {h0 : (0 : ι → ℝ) ∈ Γ}
    {p : MvPolynomial ι ℂ} :
    p ∈ polyCone Γ h0 ↔ ∀ α ∈ p.support, toRealVec α ∈ Γ := by
  classical
  constructor
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      intro β hβ
      rw [support_monomial] at hβ
      split_ifs at hβ with h1
      · simp at hβ
      · simp only [Finset.mem_singleton] at hβ
        rwa [hβ]
    | algebraMap r =>
      intro β hβ
      rw [algebraMap_eq, support_C] at hβ
      split_ifs at hβ with h1
      · simp at hβ
      · simp only [Finset.mem_singleton] at hβ
        subst hβ
        simpa using h0
    | add x y _ _ ihx ihy =>
      intro α hα
      rcases Finset.mem_union.1 (support_add hα) with h | h
      · exact ihx α h
      · exact ihy α h
    | mul x y _ _ ihx ihy =>
      intro γ hγ
      obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_add.1 (support_mul x y hγ)
      rw [toRealVec_add]
      exact Γ.add_mem (ihx α hα) (ihy β hβ)
  · intro hp
    rw [p.as_sum]
    exact Subalgebra.sum_mem _ fun α hα ↦ monomial_mem_polyCone (hp α hα) (p.coeff α)

/-- The set `𝒫^S = ⋃_{m ≥ 0} 𝒫^S_m` of polynomials whose exponents lie in some dilate `m S`. -/
noncomputable def polySet (S : Set (ι → ℝ)) : Set (MvPolynomial ι ℂ) :=
  ⋃ m : ℕ, (polyConeDegree S m : Set (MvPolynomial ι ℂ))

/-- Membership characterization for `polySet S`. -/
theorem mem_polySet_iff {S : Set (ι → ℝ)} {p : MvPolynomial ι ℂ} :
    p ∈ polySet S ↔ ∃ m : ℕ, p ∈ polyConeDegree S m := by
  simp [polySet]

/-- For a convex set `S ⊆ (ι → ℝ)` with `0 ∈ S`, `𝒫^S = 𝒫^{Γ_S}`. -/
theorem polySet_eq_polyCone {S : Set (ι → ℝ)} (hS : Convex ℝ S) (h0 : (0 : ι → ℝ) ∈ S) :
    polySet S =
      (polyCone (coneOfSet S) (ConvexCone.subset_hull h0 : (0 : ι → ℝ) ∈ coneOfSet S) :
        Set (MvPolynomial ι ℂ)) := by
  classical
  have h0' : (0 : ι → ℝ) ∈ coneOfSet S := ConvexCone.subset_hull h0
  ext p
  simp only [polySet, mem_iUnion]
  constructor
  · rintro ⟨m, hm⟩
    rw [SetLike.mem_coe, mem_polyCone_iff (h0 := h0')]
    rw [SetLike.mem_coe, mem_polyConeDegree_iff] at hm
    intro α hα
    obtain ⟨s, hs, hsm⟩ := hm α hα
    exact (mem_coneOfSet_of_convex hS h0).2 ⟨m, s, Nat.cast_nonneg m, hs, hsm.symm⟩
  · intro hp
    rw [SetLike.mem_coe, mem_polyCone_iff (h0 := h0')] at hp
    choose t s ht hs hts using fun α (hα : α ∈ p.support) ↦
      (mem_coneOfSet_of_convex hS h0).1 (hp α hα)
    let M : ℕ := p.support.sup fun α ↦ if hα : α ∈ p.support then Nat.ceil (t α hα) else 0
    refine ⟨M, ?_⟩
    rw [SetLike.mem_coe, mem_polyConeDegree_iff]
    intro α hα
    have htM : t α hα ≤ (M : ℝ) := by
      have hle :=
        Finset.le_sup (f := fun β ↦ if hβ : β ∈ p.support then Nat.ceil (t β hβ) else 0) hα
      have hfα : (if hβ : α ∈ p.support then Nat.ceil (t α hβ) else 0) = Nat.ceil (t α hα) :=
        dite_eq_left hα
      rw [hfα] at hle
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 hle)
    rcases eq_or_lt_of_le (Nat.cast_nonneg M : (0 : ℝ) ≤ M) with hM0 | hMpos
    · have ht0 : t α hα = 0 := le_antisymm (htM.trans hM0.symm.le) (ht α hα)
      refine ⟨0, h0, ?_⟩
      dsimp only
      rw [hts α hα, ht0, zero_smul, smul_zero]
    · have hratio0 : 0 ≤ t α hα / M := div_nonneg (ht α hα) hMpos.le
      have hratio1 : t α hα / M ≤ 1 := (div_le_one hMpos).2 htM
      have hmem : (t α hα / M) • s α hα ∈ S := by
        have hcomb := hS.starConvex h0 (hs α hα) (sub_nonneg.2 hratio1) hratio0
          (sub_add_cancel 1 _)
        simpa using hcomb
      refine ⟨(t α hα / M) • s α hα, hmem, ?_⟩
      dsimp only
      rw [smul_smul, mul_div_cancel₀ _ hMpos.ne', ← hts α hα]

/-! ### Polynomial and Rational Hulls with Respect to Subalgebras -/

/-- The `ℬ`-polynomial hull `K̂^ℬ = {z : ι → ℂ | ∀ b ∈ ℬ, |b(z)| ≤ ‖b‖_K}` of `K ⊆ (ι → ℂ)`,
expressed via uniform upper bounds `∀ b ∈ ℬ, ∀ c : ℝ, (∀ w ∈ K, ‖b(w)‖ ≤ c) → ‖b(z)‖ ≤ c`
so that `∅̂^ℬ = ∅` automatically. -/
def algHull (B : Subalgebra ℂ (MvPolynomial ι ℂ)) (K : Set (ι → ℂ)) :
    Set (ι → ℂ) :=
  {z | ∀ b ∈ B, ∀ c : ℝ, (∀ w ∈ K, ‖eval w b‖ ≤ c) → ‖eval z b‖ ≤ c}

/-- The `ℬ`-rational hull `ℛ_ℬ(K) = {z : ι → ℂ | ∀ b ∈ ℬ, b(z) ∈ b(K)}` of `K ⊆ (ι → ℂ)`. -/
def algRationalHull (B : Subalgebra ℂ (MvPolynomial ι ℂ)) (K : Set (ι → ℂ)) :
    Set (ι → ℂ) :=
  {z | ∀ b ∈ B, eval z b ∈ (fun w ↦ eval w b) '' K}

/-- The classical rational hull `ℛ(K) = {z : ι → ℂ | ∀ p ∈ MvPolynomial ι ℂ, p(z) ∈ p(K)}`. -/
@[expose]
noncomputable def rationalHull (K : Set (ι → ℂ)) : Set (ι → ℂ) :=
  algRationalHull ⊤ K

/-- A set `K ⊆ (ι → ℂ)` is `ℬ`-convex if `K̂^ℬ = K`. -/
@[expose]
def IsAlgConvex (B : Subalgebra ℂ (MvPolynomial ι ℂ)) (K : Set (ι → ℂ)) : Prop :=
  algHull B K = K

/-- A set `K ⊆ (ι → ℂ)` is rationally convex if `ℛ(K) = K`. -/
@[expose]
def IsRationallyConvex (K : Set (ι → ℂ)) : Prop :=
  rationalHull K = K

/-- Membership characterization for `algHull B K`. -/
theorem mem_algHull_iff {B : Subalgebra ℂ (MvPolynomial ι ℂ)} {K : Set (ι → ℂ)}
    {z : ι → ℂ} :
    z ∈ algHull B K ↔ ∀ b ∈ B, ∀ c : ℝ, (∀ w ∈ K, ‖eval w b‖ ≤ c) → ‖eval z b‖ ≤ c :=
  Iff.rfl

/-- Membership characterization for `algRationalHull B K`. -/
theorem mem_algRationalHull_iff {B : Subalgebra ℂ (MvPolynomial ι ℂ)} {K : Set (ι → ℂ)}
    {z : ι → ℂ} :
    z ∈ algRationalHull B K ↔ ∀ b ∈ B, eval z b ∈ (fun w ↦ eval w b) '' K :=
  Iff.rfl

/-- Every set is contained in its `ℬ`-polynomial hull. -/
theorem subset_algHull (B : Subalgebra ℂ (MvPolynomial ι ℂ)) (K : Set (ι → ℂ)) :
    K ⊆ algHull B K :=
  fun _ hz _ _ _ hc ↦ hc _ hz

/-- Every set is contained in its `ℬ`-rational hull. -/
theorem subset_algRationalHull (B : Subalgebra ℂ (MvPolynomial ι ℂ)) (K : Set (ι → ℂ)) :
    K ⊆ algRationalHull B K :=
  fun z hz _ _ ↦ ⟨z, hz, rfl⟩

/-- The `ℬ`-rational hull is always contained in the `ℬ`-polynomial hull. -/
theorem algRationalHull_subset_algHull (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    (K : Set (ι → ℂ)) :
    algRationalHull B K ⊆ algHull B K := by
  intro z hz b hb c hc
  obtain ⟨w, hw, hbw⟩ := hz b hb
  rw [← hbw]
  exact hc w hw

/-- The `ℬ`-polynomial hull is antitone in the subalgebra `ℬ`. -/
theorem algHull_anti {B₁ B₂ : Subalgebra ℂ (MvPolynomial ι ℂ)} (hB : B₁ ≤ B₂)
    (K : Set (ι → ℂ)) :
    algHull B₂ K ⊆ algHull B₁ K :=
  fun _ hz b hb c hc ↦ hz b (hB hb) c hc

/-- The `ℬ`-rational hull is antitone in the subalgebra `ℬ`. -/
theorem algRationalHull_anti {B₁ B₂ : Subalgebra ℂ (MvPolynomial ι ℂ)} (hB : B₁ ≤ B₂)
    (K : Set (ι → ℂ)) :
    algRationalHull B₂ K ⊆ algRationalHull B₁ K :=
  fun _ hz b hb ↦ hz b (hB hb)

/-- The `ℬ`-polynomial hull is monotone in the set `K`. -/
@[gcongr]
theorem algHull_mono {B : Subalgebra ℂ (MvPolynomial ι ℂ)} {K L : Set (ι → ℂ)}
    (hKL : K ⊆ L) :
    algHull B K ⊆ algHull B L :=
  fun _ hz b hb c hc ↦ hz b hb c fun w hw ↦ hc w (hKL hw)

/-- The `ℬ`-rational hull is monotone in the set `K`. -/
@[gcongr]
theorem algRationalHull_mono {B : Subalgebra ℂ (MvPolynomial ι ℂ)} {K L : Set (ι → ℂ)}
    (hKL : K ⊆ L) :
    algRationalHull B K ⊆ algRationalHull B L :=
  fun _ hz b hb ↦ image_mono hKL (hz b hb)

/-- The `ℬ`-polynomial hull operator is idempotent. -/
@[simp]
theorem algHull_algHull (B : Subalgebra ℂ (MvPolynomial ι ℂ)) (K : Set (ι → ℂ)) :
    algHull B (algHull B K) = algHull B K :=
  (subset_algHull B _).antisymm' fun _ hz b hb c hc ↦ hz b hb c fun _ hw ↦ hw b hb c hc

/-- The `ℬ`-rational hull operator is idempotent. -/
@[simp]
theorem algRationalHull_algRationalHull (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    (K : Set (ι → ℂ)) :
    algRationalHull B (algRationalHull B K) = algRationalHull B K := by
  refine (subset_algRationalHull B _).antisymm' fun z hz b hb ↦ ?_
  obtain ⟨w, hw, hbw⟩ := hz b hb
  obtain ⟨u, hu, hbu⟩ := hw b hb
  exact ⟨u, hu, hbu.trans hbw⟩

/-- The `⊤`-polynomial hull coincides with the classical polynomial hull. -/
theorem algHull_top_eq_polynomialHull (K : Set (ι → ℂ)) :
    algHull ⊤ K = TauCeti.polynomialHull K := by
  ext z
  simp [mem_algHull_iff, TauCeti.mem_polynomialHull_iff]

/-- The classical polynomial hull is contained in every `ℬ`-polynomial hull. -/
theorem polynomialHull_subset_algHull (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    (K : Set (ι → ℂ)) :
    TauCeti.polynomialHull K ⊆ algHull B K := by
  rw [← algHull_top_eq_polynomialHull]
  exact algHull_anti le_top K

/-- The classical rational hull is contained in every `ℬ`-rational hull. -/
theorem rationalHull_subset_algRationalHull (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    (K : Set (ι → ℂ)) :
    rationalHull K ⊆ algRationalHull B K :=
  algRationalHull_anti le_top K

/-- The `ℬ`-polynomial hull of any set is closed in `ι → ℂ`. -/
theorem isClosed_algHull (B : Subalgebra ℂ (MvPolynomial ι ℂ)) (K : Set (ι → ℂ)) :
    IsClosed (algHull B K) := by
  have heq : algHull B K = ⋂ (b : B) (c : ℝ) (_ : ∀ w ∈ K, ‖eval w b.1‖ ≤ c),
      {z | ‖eval z b.1‖ ≤ c} := by
    ext z
    simp [mem_algHull_iff]
  rw [heq]
  exact isClosed_iInter fun b ↦ isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_eval b.1).norm continuous_const

/-- The `ℬ`-rational hull of a compact set is closed in `ι → ℂ`. -/
theorem isClosed_algRationalHull (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    {K : Set (ι → ℂ)} (hK : IsCompact K) :
    IsClosed (algRationalHull B K) := by
  have heq : algRationalHull B K =
      ⋂ (b : B), (fun z ↦ eval z b.1) ⁻¹' ((fun w ↦ eval w b.1) '' K) := by
    ext z
    simp [mem_algRationalHull_iff]
  rw [heq]
  exact isClosed_iInter fun b ↦
    (hK.image (continuous_eval b.1)).isClosed.preimage (continuous_eval b.1)

/-- `z ∉ ℛ_ℬ(K)` iff there exists `b ∈ ℬ` vanishing at `z` and nonvanishing on `K`. -/
theorem notMem_algRationalHull_iff {B : Subalgebra ℂ (MvPolynomial ι ℂ)}
    {K : Set (ι → ℂ)} {z : ι → ℂ} :
    z ∉ algRationalHull B K ↔ ∃ b ∈ B, eval z b = 0 ∧ ∀ w ∈ K, eval w b ≠ 0 := by
  simp only [mem_algRationalHull_iff, not_forall, mem_image, not_exists, not_and]
  constructor
  · rintro ⟨b, hb, h⟩
    refine ⟨b - C (eval z b), B.sub_mem hb (B.algebraMap_mem _), by simp, fun w hw h0 ↦ ?_⟩
    apply h w hw
    simpa [sub_eq_zero] using h0
  · rintro ⟨b, hb, hbz, hbw⟩
    refine ⟨b, hb, fun w hw eq ↦ hbw w hw (eq.trans hbz)⟩

/-! ### Monomial Algebras, Good Exponents, and Good Loci -/

/-- A unital subalgebra `ℬ ⊆ MvPolynomial ι ℂ` is a *monomial algebra* if it is generated as a
`ℂ`-subalgebra by monomials. -/
@[expose]
def IsMonomialAlgebra (B : Subalgebra ℂ (MvPolynomial ι ℂ)) : Prop :=
  ∃ M : AddSubmonoid (ι →₀ ℕ),
    B = Algebra.adjoin ℂ ((fun α : ι →₀ ℕ ↦ monomial α (1 : ℂ)) '' (M : Set _))

/-- Every cone polynomial algebra `polyCone Γ h0` is a monomial algebra. -/
theorem isMonomialAlgebra_polyCone (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ) :
    IsMonomialAlgebra (polyCone Γ h0) :=
  ⟨coneMonoid Γ h0, rfl⟩

/-- The set `G(ℬ)` of *good exponents* of `ℬ`: exponents `β : ι →₀ ℕ` such that `X^β ∈ ℬ` and
`X^{β + e_j} ∈ ℬ` for all `j : ι`. -/
def goodExponents (B : Subalgebra ℂ (MvPolynomial ι ℂ)) : Set (ι →₀ ℕ) :=
  {β | monomial β (1 : ℂ) ∈ B ∧ ∀ j : ι, monomial (β + Finsupp.single j 1) (1 : ℂ) ∈ B}

/-- Membership characterization for `goodExponents B`. -/
theorem mem_goodExponents_iff {B : Subalgebra ℂ (MvPolynomial ι ℂ)} {β : ι →₀ ℕ} :
    β ∈ goodExponents B ↔
      monomial β (1 : ℂ) ∈ B ∧ ∀ j : ι, monomial (β + Finsupp.single j 1) (1 : ℂ) ∈ B :=
  Iff.rfl

/-- The *good locus* `U_ℬ = ⋃_{β ∈ G(ℬ)} {z : ι → ℂ | z^β ≠ 0}` of `ℬ`. -/
def goodLocus (B : Subalgebra ℂ (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  ⋃ β ∈ goodExponents B, {z | eval z (monomial β (1 : ℂ)) ≠ 0}

/-- Membership characterization for `goodLocus B`. -/
theorem mem_goodLocus_iff {B : Subalgebra ℂ (MvPolynomial ι ℂ)} {z : ι → ℂ} :
    z ∈ goodLocus B ↔ ∃ β ∈ goodExponents B, eval z (monomial β (1 : ℂ)) ≠ 0 := by
  simp [goodLocus]

/-- Good exponents `G_Γ = G(𝒫^Γ)` for an exponent cone `Γ`. -/
@[expose]
noncomputable def goodExponentsCone (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ) :
    Set (ι →₀ ℕ) :=
  goodExponents (polyCone Γ h0)

/-- Good coordinate locus `U_Γ = U_{𝒫^Γ}` for an exponent cone `Γ`. -/
@[expose]
noncomputable def goodLocusCone (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ) :
    Set (ι → ℂ) :=
  goodLocus (polyCone Γ h0)

/-- Definitional unfolding of `goodLocusCone`. -/
theorem goodLocusCone_def (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ) :
    goodLocusCone Γ h0 = goodLocus (polyCone Γ h0) :=
  rfl

/-- Membership characterization for `goodLocusCone Γ h0`. -/
theorem mem_goodLocusCone_iff {Γ : ConvexCone ℝ (ι → ℝ)} {h0 : (0 : ι → ℝ) ∈ Γ}
    {z : ι → ℂ} :
    z ∈ goodLocusCone Γ h0 ↔ ∃ β ∈ goodExponentsCone Γ h0, eval z (monomial β (1 : ℂ)) ≠ 0 :=
  mem_goodLocus_iff

/-- Membership characterization of `goodExponentsCone Γ h0` by cone containment of `β` and
`β + e_j`. -/
theorem mem_goodExponentsCone_iff {Γ : ConvexCone ℝ (ι → ℝ)} {h0 : (0 : ι → ℝ) ∈ Γ}
    {β : ι →₀ ℕ} :
    β ∈ goodExponentsCone Γ h0 ↔
      toRealVec β ∈ Γ ∧ ∀ j : ι, toRealVec (β + Finsupp.single j 1) ∈ Γ := by
  classical
  simp only [goodExponentsCone, mem_goodExponents_iff, mem_polyCone_iff]
  constructor
  · rintro ⟨hβ, hβj⟩
    refine ⟨hβ β (by simp), fun j ↦ hβj j (β + Finsupp.single j 1) (by simp)⟩
  · rintro ⟨hβ, hβj⟩
    refine ⟨fun α hα ↦ ?_, fun j α hα ↦ ?_⟩
    · rw [support_monomial] at hα; split_ifs at hα <;> simp_all
    · rw [support_monomial] at hα; split_ifs at hα <;> simp_all

/-! ### Sparse Polyhedra, Uniform Closures, and Oka--Weil Approximation -/

/-- A *sparse polyhedron* around `K` associated to `Γ`:
`D = {z : ι → ℂ | ∀ j : Fin N, ‖p_j(z)‖ < c_j}` with `p_j ∈ 𝒫^Γ` and `c_j > ‖p_j(w)‖` on `K`. -/
@[expose]
def IsSparsePolyhedronAround (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ)
    (K D : Set (ι → ℂ)) : Prop :=
  ∃ (N : ℕ) (p : Fin N → MvPolynomial ι ℂ) (c : Fin N → ℝ),
    (∀ j, p j ∈ polyCone Γ h0) ∧
    (∀ j, 0 < c j) ∧
    (∀ j, ∀ w ∈ K, ‖eval w (p j)‖ < c j) ∧
    D = {z | ∀ j, ‖eval z (p j)‖ < c j}

/-- Restriction of a polynomial `p : MvPolynomial ι ℂ` to a subset `K` as an element of
`C(K, ℂ)`. -/
noncomputable def restrictPoly (K : Set (ι → ℂ)) (p : MvPolynomial ι ℂ) : C(K, ℂ) where
  toFun z := eval z.1 p
  continuous_toFun := (continuous_eval p).comp continuous_subtype_val

/-- Pointwise evaluation of `restrictPoly K p`. -/
@[simp]
theorem restrictPoly_apply {K : Set (ι → ℂ)} (p : MvPolynomial ι ℂ) (z : K) :
    restrictPoly K p z = eval z.1 p := by
  unfold restrictPoly
  rfl

/-- Restriction `MvPolynomial ι ℂ →ₐ[ℂ] C(K, ℂ)` onto a subset `K ⊆ (ι → ℂ)`. -/
@[expose]
noncomputable def restrictPolyAlgHom (K : Set (ι → ℂ)) :
    MvPolynomial ι ℂ →ₐ[ℂ] C(K, ℂ) where
  toFun := restrictPoly K
  map_one' := by ext; simp
  map_mul' p q := by ext; simp
  map_zero' := by ext; simp
  map_add' p q := by ext; simp
  commutes' c := by ext; simp

/-- Applying `restrictPolyAlgHom K` to a polynomial `p` yields `restrictPoly K p`. -/
@[simp]
theorem restrictPolyAlgHom_apply (K : Set (ι → ℂ)) (p : MvPolynomial ι ℂ) :
    restrictPolyAlgHom K p = restrictPoly K p :=
  rfl

/-- The uniform closure `A_ℬ(K)` of `ℬ|_K` in `C(K, ℂ)` for a compact set `K`. -/
noncomputable def uniformClosureAlg (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    {K : Set (ι → ℂ)} (hK : IsCompact K) : Subalgebra ℂ C(K, ℂ) :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  (B.map (restrictPolyAlgHom K)).topologicalClosure

/-- Membership characterization of `uniformClosureAlg B hK` as the closure of
`B.map (restrictPolyAlgHom K)` in `C(K, ℂ)`. -/
theorem mem_uniformClosureAlg_iff {B : Subalgebra ℂ (MvPolynomial ι ℂ)}
    {K : Set (ι → ℂ)} (hK : IsCompact K) {f : C(K, ℂ)} :
    f ∈ uniformClosureAlg B hK ↔ f ∈ closure (B.map (restrictPolyAlgHom K) : Set C(K, ℂ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  unfold uniformClosureAlg
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe]

/-- The uniform closure `uniformClosureAlg B hK` is closed in `C(K, ℂ)`. -/
theorem isClosed_uniformClosureAlg {B : Subalgebra ℂ (MvPolynomial ι ℂ)}
    {K : Set (ι → ℂ)} (hK : IsCompact K) :
    IsClosed (uniformClosureAlg B hK : Set C(K, ℂ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  unfold uniformClosureAlg
  exact (B.map (restrictPolyAlgHom K)).isClosed_topologicalClosure

/-- The unital subalgebra of `C(K, ℂ)` consisting of quotients `b / c` on `K` with `b, c ∈ ℬ`
and `c` nonvanishing on `K`. -/
@[expose]
noncomputable def ratQuotientSubalgebra (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    (K : Set (ι → ℂ)) : Subalgebra ℂ C(K, ℂ) where
  carrier := {f : C(K, ℂ) | ∃ b ∈ B, ∃ c ∈ B, (∀ w ∈ K, eval w c ≠ 0) ∧
    ∀ z : K, f z = eval z.1 b / eval z.1 c}
  mul_mem' := by
    rintro _ _ ⟨b₁, hb₁, c₁, hc₁, hne₁, hf₁⟩ ⟨b₂, hb₂, c₂, hc₂, hne₂, hf₂⟩
    refine ⟨b₁ * b₂, B.mul_mem hb₁ hb₂, c₁ * c₂, B.mul_mem hc₁ hc₂,
      fun w hw ↦ by simp [hne₁ w hw, hne₂ w hw], fun z ↦ ?_⟩
    simp only [ContinuousMap.mul_apply, hf₁ z, hf₂ z, map_mul]
    ring
  one_mem' := ⟨1, B.one_mem, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  add_mem' := by
    rintro _ _ ⟨b₁, hb₁, c₁, hc₁, hne₁, hf₁⟩ ⟨b₂, hb₂, c₂, hc₂, hne₂, hf₂⟩
    refine ⟨b₁ * c₂ + b₂ * c₁, B.add_mem (B.mul_mem hb₁ hc₂) (B.mul_mem hb₂ hc₁),
      c₁ * c₂, B.mul_mem hc₁ hc₂, fun w hw ↦ by simp [hne₁ w hw, hne₂ w hw], fun z ↦ ?_⟩
    simp only [ContinuousMap.add_apply, hf₁ z, hf₂ z, map_add, map_mul]
    have hc1z : eval z.1 c₁ ≠ 0 := hne₁ z.1 z.2
    have hc2z : eval z.1 c₂ ≠ 0 := hne₂ z.1 z.2
    field_simp [hc1z, hc2z]
  zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩
  algebraMap_mem' r := ⟨C r, B.algebraMap_mem r, 1, B.one_mem, fun _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- The uniform closure `A^{\mathrm{rat}}_ℬ(K)` of quotients `b / c` (`b, c ∈ ℬ`, `c ≠ 0` on `K`)
in `C(K, ℂ)` for a compact set `K`. -/
noncomputable def uniformClosureRatAlg (B : Subalgebra ℂ (MvPolynomial ι ℂ))
    {K : Set (ι → ℂ)} (hK : IsCompact K) : Subalgebra ℂ C(K, ℂ) :=
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  (ratQuotientSubalgebra B K).topologicalClosure

/-- Membership characterization of `uniformClosureRatAlg B hK` as the closure of
`ratQuotientSubalgebra B K` in `C(K, ℂ)`. -/
theorem mem_uniformClosureRatAlg_iff {B : Subalgebra ℂ (MvPolynomial ι ℂ)}
    {K : Set (ι → ℂ)} (hK : IsCompact K) {f : C(K, ℂ)} :
    f ∈ uniformClosureRatAlg B hK ↔ f ∈ closure (ratQuotientSubalgebra B K : Set C(K, ℂ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  unfold uniformClosureRatAlg
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe]

/-- The rational uniform closure `uniformClosureRatAlg B hK` is closed in `C(K, ℂ)`. -/
theorem isClosed_uniformClosureRatAlg {B : Subalgebra ℂ (MvPolynomial ι ℂ)}
    {K : Set (ι → ℂ)} (hK : IsCompact K) :
    IsClosed (uniformClosureRatAlg B hK : Set C(K, ℂ)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  unfold uniformClosureRatAlg
  exact (ratQuotientSubalgebra B K).isClosed_topologicalClosure

/-- A subset `K ⊆ (ι → ℂ)` has the *Oka--Weil property* for `Γ` if every function
holomorphic on an open neighbourhood `Ω ⊇ K` can be approximated uniformly on `K` by elements of
`𝒫^Γ`. -/
@[expose]
def HasOkaWeilProperty (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ)
    (K : Set (ι → ℂ)) : Prop :=
  ∀ (Ω : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ),
    IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
      ∀ ε : ℝ, 0 < ε → ∃ p ∈ polyCone Γ h0, ∀ z ∈ K, ‖eval z p - f z‖ < ε

/-- A subset `K ⊆ (ι → ℂ)` has the *rational Oka--Weil property* for `Γ` if every function
holomorphic on an open neighbourhood `Ω ⊇ K` can be approximated uniformly on `K` by quotients
`p / q` with `p, q ∈ 𝒫^Γ` and `q` nonvanishing on `K`. -/
@[expose]
def HasRationalOkaWeilProperty (Γ : ConvexCone ℝ (ι → ℝ)) (h0 : (0 : ι → ℝ) ∈ Γ)
    (K : Set (ι → ℂ)) : Prop :=
  ∀ (Ω : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ),
    IsOpen Ω → K ⊆ Ω → DifferentiableOn ℂ f Ω →
      ∀ ε : ℝ, 0 < ε → ∃ p ∈ polyCone Γ h0, ∃ q ∈ polyCone Γ h0,
        (∀ w ∈ K, eval w q ≠ 0) ∧ ∀ z ∈ K, ‖eval z p / eval z q - f z‖ < ε

/-- A family `(p_t)_{t ≥ 0}` of polynomials on `ι → ℂ` is *continuous* if
`(t, w) ↦ p_t(w)` is continuous on `[0, ∞) × (ι → ℂ)`. -/
@[expose]
def IsContinuousPolyFamily (p : ℝ → MvPolynomial ι ℂ) : Prop :=
  ContinuousOn (fun x : ℝ × (ι → ℂ) ↦ eval x.2 (p x.1)) (Ici (0 : ℝ) ×ˢ univ)

/-- The hypersurfaces `{p_t = 0}` *escape* if for every compact `B ⊆ (ι → ℂ)`,
`{p_t = 0} ∩ B = ∅` for all sufficiently large `t`. -/
@[expose]
def IsEscapingHypersurfaceFamily (p : ℝ → MvPolynomial ι ℂ) : Prop :=
  ∀ B : Set (ι → ℂ), IsCompact B → ∀ᶠ t in atTop, ∀ w ∈ B, eval w (p t) ≠ 0

end Exponents

end PaperLib.Complex
