/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.DegenerationsUnobstructedFano.SmoothFano
public import Mathlib.LinearAlgebra.Dimension.Finrank

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine

/-!
# The Mukai Conjecture on Powers of Projective Spaces Among Smooth Fano Varieties

For a smooth Fano variety $X$ over a field $K$ of relative dimension $n \ge 1$, Picard rank
$\rho_X = \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X))$, and Fano index
$i_X = \sup \{ k \in \mathbb{N}_{> 0} \mid \exists H \in \mathrm{Pic}(X),\; H^k = [-K_{X/K}] \}$,
Shigeru Mukai's conjecture (1988, Conjecture 4) asserts that
$$
  (i_X - 1)\,\rho_X \le n,
$$
with equality $(i_X - 1)\,\rho_X = n$ if and only if $X$ is $K$-isomorphic to the $\rho_X$-fold
fiber power $(\mathbb{P}^{i_X - 1}_K)^{\rho_X}$ over $\mathrm{Spec}(K)$.

This module defines the iterated fiber power `PaperLib.AlgebraicGeometry.projectiveSpacePower`,
the scheme-theoretic Fano index set and Fano index
(`PaperLib.AlgebraicGeometry.Scheme.fanoIndexSet`, `PaperLib.AlgebraicGeometry.Scheme.fanoIndex`),
and the canonical conjecture predicates (`PaperLib.AlgebraicGeometry.Scheme.MukaiConjectureAt`,
`PaperLib.AlgebraicGeometry.MukaiConjecture`), proves conditional Kobayashi--Ochiai ($\rho_X = 1$)
and $\mathbb{P}^1$-power ($i_X = 2$) specializations, proves `MukaiConjectureAt` unconditionally on
$\mathbb{P}^1_K$, and establishes sharpness of positive dimension on $\mathrm{Spec}(K)$ under
standard Lean axioms.

## Main definitions

* `PaperLib.AlgebraicGeometry.projectiveSpacePowerPair`,
  `PaperLib.AlgebraicGeometry.projectiveSpacePower`,
  `PaperLib.AlgebraicGeometry.instOverProjectiveSpacePower`,
  `PaperLib.AlgebraicGeometry.projectiveSpacePowerOneIso`: iterated fiber power
  $(\mathbb{P}^d_K)^m$ over $\mathrm{Spec}(K)$ and canonical base-case identification
  $(\mathbb{P}^d_K)^1 \cong \mathbb{P}^d_K$.
* `PaperLib.AlgebraicGeometry.Scheme.fanoIndexSet`,
  `PaperLib.AlgebraicGeometry.Scheme.fanoIndex`: scheme-theoretic Fano divisibility set and
  Fano index.
* `PaperLib.AlgebraicGeometry.Scheme.MukaiConjectureAt`,
  `PaperLib.AlgebraicGeometry.MukaiConjecture`: Mukai's conjecture (Mukai 1988, Conjecture 4) for
  an individual smooth Fano variety and universally over a ground field $K$.

## Main results

* `PaperLib.AlgebraicGeometry.projectiveSpacePower_zero`,
  `PaperLib.AlgebraicGeometry.projectiveSpacePower_succ`,
  `PaperLib.AlgebraicGeometry.projectiveSpacePower_zero_over`,
  `PaperLib.AlgebraicGeometry.projectiveSpacePower_succ_over`,
  `PaperLib.AlgebraicGeometry.isOver_projectiveSpacePowerOneIso_hom`,
  `PaperLib.AlgebraicGeometry.isOver_projectiveSpacePowerOneIso_inv`: recursion and base-case
  structure-morphism identities for iterated fiber powers of projective space.
* `PaperLib.AlgebraicGeometry.Scheme.mem_fanoIndexSet_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.one_mem_fanoIndexSet`,
  `PaperLib.AlgebraicGeometry.Scheme.fanoIndexSet_nonempty`,
  `PaperLib.AlgebraicGeometry.Scheme.le_fanoIndex`,
  `PaperLib.AlgebraicGeometry.Scheme.fanoIndex_pos_of_bddAbove`,
  `PaperLib.AlgebraicGeometry.Scheme.fanoIndex_mem_fanoIndexSet`,
  `PaperLib.AlgebraicGeometry.Scheme.exists_pow_fanoIndex_eq_anticanonicalClass`: positivity and
  attainment of the Fano index.
* `PaperLib.AlgebraicGeometry.Scheme.mukaiConjectureAt_iff`,
  `PaperLib.AlgebraicGeometry.mukaiConjecture_iff`: equivalence characterizations of the Mukai
  conjecture predicates.
* `PaperLib.AlgebraicGeometry.Scheme.fanoIndex_le_succ_of_mukaiConjectureAt`,
  `PaperLib.AlgebraicGeometry.Scheme.fanoIndex_eq_succ_iff_of_mukaiConjectureAt`,
  `PaperLib.AlgebraicGeometry.Scheme.exists_iso_projectiveSpace_of_mukaiConjectureAt`,
  `PaperLib.AlgebraicGeometry.Scheme.picardRank_le_of_fanoIndex_eq_two_of_mukaiConjectureAt`,
  `PaperLib.AlgebraicGeometry.fanoIndex_projectiveLine`,
  `PaperLib.AlgebraicGeometry.mukaiConjectureAt_projectiveLine`,
  `PaperLib.AlgebraicGeometry.not_bddAbove_fanoIndexSet_spec`: conditional specializations,
  unconditional $\mathbb{P}^1_K$ verification, and zero-dimensional sharpness on $\mathrm{Spec}(K)$.

## References

* S. Mukai, *Biregular classification of Fano 3-folds and Fano manifolds of coindex 3*,
  Proc. Natl. Acad. Sci. USA **86** (1989), no. 9, 3000--3002,
  doi:10.1073/pnas.86.9.3000.
* S. Kobayashi and T. Ochiai, *Characterizations of complex projective spaces and hyperquadrics*,
  J. Math. Kyoto Univ. **13** (1973), no. 1, 31--47, doi:10.1215/kjm/1250523432.
* J. A. Wiśniewski, *On a conjecture of Mukai*, Manuscripta Math. **68** (1990), no. 1, 135--141,
  doi:10.1007/BF02568756.
* L. Bonavero, C. Casagrande, O. Debarre, and S. Druel, *Sur une conjecture de Mukai*,
  Comment. Math. Helv. **78** (2003), no. 3, 601--609, doi:10.1007/s00014-003-0765-x.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer-Verlag, 1977,
  doi:10.1007/978-1-4757-3849-0.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete, Springer-Verlag, 2004, doi:10.1007/978-3-642-18808-4.

## Tags

projective space, Fano variety, Fano index, Picard rank, Mukai conjecture
-/

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace PaperLib.AlgebraicGeometry

/-! ### 1. Iterated Fiber Powers of Projective Space over `Spec K` -/

section ProjectiveSpacePower

/-- Recursive pair defining the $m$-fold fiber power $(\mathbb{P}^d_K)^m$ together with its
canonical structure morphism to $\mathrm{Spec}(K)$. -/
@[expose]
noncomputable def projectiveSpacePowerPair (K : Type u) [CommRing K] (d : ℕ) :
    ℕ → Σ X : Scheme.{u}, (X ⟶ Spec (.of K))
  | 0 => ⟨Spec (.of K), 𝟙 (Spec (.of K))⟩
  | m + 1 =>
    let prev := projectiveSpacePowerPair K d m
    ⟨pullback (projectiveSpace K d ↘ Spec (.of K)) prev.2,
      pullback.fst (projectiveSpace K d ↘ Spec (.of K)) prev.2 ≫
        (projectiveSpace K d ↘ Spec (.of K))⟩

/-- The $m$-fold fiber power $(\mathbb{P}^d_K)^m$ over $\mathrm{Spec}(K)$, with
$(\mathbb{P}^d_K)^0 = \mathrm{Spec}(K)$ and
$(\mathbb{P}^d_K)^{m+1} = \mathbb{P}^d_K \times_{\mathrm{Spec}(K)} (\mathbb{P}^d_K)^m$. -/
@[expose]
noncomputable def projectiveSpacePower (K : Type u) [CommRing K] (d m : ℕ) : Scheme.{u} :=
  (projectiveSpacePowerPair K d m).1

/-- Canonical `Scheme.Over (Spec K)` structure on `projectiveSpacePower K d m`. -/
noncomputable instance instOverProjectiveSpacePower (K : Type u) [CommRing K] (d m : ℕ) :
    (projectiveSpacePower K d m).Over (Spec (.of K)) where
  hom := (projectiveSpacePowerPair K d m).2

/-- At exponent $0$, `projectiveSpacePower K d 0` is definitionally `Spec (.of K)`. -/
@[simp]
theorem projectiveSpacePower_zero (K : Type u) [CommRing K] (d : ℕ) :
    projectiveSpacePower K d 0 = Spec (.of K) := rfl

/-- At successor exponent $m + 1$, `projectiveSpacePower K d (m + 1)` is the fiber product of
`projectiveSpace K d` with `projectiveSpacePower K d m` over `Spec (.of K)`. -/
theorem projectiveSpacePower_succ (K : Type u) [CommRing K] (d m : ℕ) :
    projectiveSpacePower K d (m + 1) =
      pullback (projectiveSpace K d ↘ Spec (.of K))
        (projectiveSpacePower K d m ↘ Spec (.of K)) := rfl

/-- Structure morphism of `projectiveSpacePower K d 0` is the identity on `Spec (.of K)`. -/
theorem projectiveSpacePower_zero_over (K : Type u) [CommRing K] (d : ℕ) :
    (projectiveSpacePower K d 0 ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := rfl

/-- Structure morphism of `projectiveSpacePower K d (m + 1)` factors through `pullback.fst`. -/
theorem projectiveSpacePower_succ_over (K : Type u) [CommRing K] (d m : ℕ) :
    (projectiveSpacePower K d (m + 1) ↘ Spec (.of K)) =
      pullback.fst (projectiveSpace K d ↘ Spec (.of K))
        (projectiveSpacePower K d m ↘ Spec (.of K)) ≫
        (projectiveSpace K d ↘ Spec (.of K)) := rfl

/-- Canonical isomorphism $(\mathbb{P}^d_K)^1 \cong \mathbb{P}^d_K$ over $\mathrm{Spec}(K)$. -/
@[expose]
noncomputable def projectiveSpacePowerOneIso (K : Type u) [CommRing K] (d : ℕ) :
    projectiveSpacePower K d 1 ≅ projectiveSpace K d :=
  let iso : pullback (projectiveSpace K d ↘ Spec (.of K)) (𝟙 (Spec (.of K))) ≅
      projectiveSpace K d :=
    { hom := pullback.fst (projectiveSpace K d ↘ Spec (.of K)) (𝟙 (Spec (.of K)))
      inv := pullback.lift (𝟙 (projectiveSpace K d)) (projectiveSpace K d ↘ Spec (.of K))
        (by rw [Category.id_comp, Category.comp_id])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, pullback.condition, Category.comp_id,
            Category.id_comp]
      inv_hom_id := pullback.lift_fst _ _ _ }
  iso

/-- The forward morphism of `projectiveSpacePowerOneIso K d` commutes with `Spec K` projections. -/
theorem isOver_projectiveSpacePowerOneIso_hom (K : Type u) [CommRing K] (d : ℕ) :
    (projectiveSpacePowerOneIso K d).hom.IsOver (Spec (.of K)) :=
  ⟨rfl⟩

/-- The inverse morphism of `projectiveSpacePowerOneIso K d` commutes with `Spec K` projections. -/
theorem isOver_projectiveSpacePowerOneIso_inv (K : Type u) [CommRing K] (d : ℕ) :
    (projectiveSpacePowerOneIso K d).inv.IsOver (Spec (.of K)) := by
  refine ⟨?_⟩
  rw [← cancel_epi (projectiveSpacePowerOneIso K d).hom, ← Category.assoc,
    (projectiveSpacePowerOneIso K d).hom_inv_id, Category.id_comp]
  rfl

end ProjectiveSpacePower

/-! ### 2. Fano Index Set, Fano Index, and Mukai's Conjecture -/

namespace Scheme

section FanoIndex

variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [Smooth (X ↘ Spec (.of K))]

/-- Set of positive integer divisibility exponents of the anticanonical class $\alpha_{X/K}$ in
$\mathrm{Pic}(X)$. -/
@[expose]
def fanoIndexSet : Set ℕ :=
  {k : ℕ | 0 < k ∧ ∃ H : LineBundleClass X, H ^ k = anticanonicalClass K X}

/-- Membership characterization for `Scheme.fanoIndexSet`. -/
@[grind =]
theorem mem_fanoIndexSet_iff {k : ℕ} :
    k ∈ fanoIndexSet K X ↔
      0 < k ∧ ∃ H : LineBundleClass X, H ^ k = anticanonicalClass K X := Iff.rfl

/-- The Fano index $i_X = \sup \{ k > 0 \mid \exists H \in \mathrm{Pic}(X),\; H^k = \alpha_{X/K} \}$
of a smooth $K$-scheme $X$. -/
@[expose]
noncomputable def fanoIndex : ℕ :=
  sSup (fanoIndexSet K X)

/-- Exponent $1$ always belongs to `fanoIndexSet K X`, witnessed by $\alpha_{X/K}$ itself. -/
theorem one_mem_fanoIndexSet : 1 ∈ fanoIndexSet K X :=
  ⟨Nat.one_pos, anticanonicalClass K X, pow_one _⟩

/-- `fanoIndexSet K X` is always nonempty. -/
theorem fanoIndexSet_nonempty : (fanoIndexSet K X).Nonempty :=
  ⟨1, one_mem_fanoIndexSet K X⟩

/-- Every valid divisibility exponent is bounded above by `fanoIndex K X` when boundedness holds. -/
theorem le_fanoIndex (hbdd : BddAbove (fanoIndexSet K X)) {k : ℕ} (hk : k ∈ fanoIndexSet K X) :
    k ≤ fanoIndex K X :=
  le_csSup hbdd hk

/-- Under `BddAbove (fanoIndexSet K X)`, the Fano index is at least $1$. -/
theorem fanoIndex_pos_of_bddAbove (hbdd : BddAbove (fanoIndexSet K X)) :
    0 < fanoIndex K X :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_fanoIndex K X hbdd (one_mem_fanoIndexSet K X))

/-- Under `BddAbove (fanoIndexSet K X)`, `fanoIndex K X` attains the maximum in `fanoIndexSet`. -/
theorem fanoIndex_mem_fanoIndexSet (hbdd : BddAbove (fanoIndexSet K X)) :
    fanoIndex K X ∈ fanoIndexSet K X :=
  Nat.sSup_mem (fanoIndexSet_nonempty K X) hbdd

/-- Under `BddAbove (fanoIndexSet K X)`, there exists $H \in \mathrm{Pic}(X)$ with
$H^{i_X} = \alpha_{X/K}$. -/
theorem exists_pow_fanoIndex_eq_anticanonicalClass (hbdd : BddAbove (fanoIndexSet K X)) :
    ∃ H : LineBundleClass X, H ^ (fanoIndex K X) = anticanonicalClass K X :=
  (fanoIndex_mem_fanoIndexSet K X hbdd).2

end FanoIndex

section MukaiConjectureDefs

/-- **Mukai's Conjecture at $(X, n)$** (S. Mukai, *Problems on characterization of the complex
projective space*, Proc. 23rd Symp. Taniguchi Foundation, 1988, pp. 57--60, Conjecture 4):
for a smooth Fano variety $X$ over $K$ of relative dimension $n \ge 1$, the anticanonical
divisibility set is bounded above, the Picard rank
$\rho_X = \dim_{\mathbb{Q}}(\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{Pic}(X))$ and Fano index
$i_X$ satisfy $(i_X - 1)\,\rho_X \le n$, and equality $(i_X - 1)\,\rho_X = n$ holds if and only if
$X \cong (\mathbb{P}^{i_X - 1}_K)^{\rho_X}$ over $\mathrm{Spec}(K)$. -/
@[expose]
def MukaiConjectureAt (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] (n : ℕ) : Prop :=
  let ρ := Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X))
  let iX := fanoIndex K X
  BddAbove (fanoIndexSet K X) ∧
    (iX - 1) * ρ ≤ n ∧
    ((iX - 1) * ρ = n ↔
      ∃ e : X ≅ projectiveSpacePower K (iX - 1) ρ, e.hom.IsOver (Spec (.of K)))

/-- Equivalence characterization of `Scheme.MukaiConjectureAt`. -/
@[grind =]
theorem mukaiConjectureAt_iff (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [Smooth (X ↘ Spec (.of K))] {n : ℕ} :
    MukaiConjectureAt K X n ↔
      BddAbove (fanoIndexSet K X) ∧
        (fanoIndex K X - 1) * Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) ≤ n ∧
        ((fanoIndex K X - 1) * Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) = n ↔
          ∃ e : X ≅ projectiveSpacePower K (fanoIndex K X - 1)
              (Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X))),
            e.hom.IsOver (Spec (.of K))) := Iff.rfl

/-- At Picard rank $\rho_X = 1$, `MukaiConjectureAt K X n` yields the Kobayashi--Ochiai bound
$i_X \le n + 1$. -/
theorem fanoIndex_le_succ_of_mukaiConjectureAt {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n : ℕ}
    (hmuk : MukaiConjectureAt K X n)
    (hρ : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) = 1) :
    fanoIndex K X ≤ n + 1 := by
  obtain ⟨hbdd, hle, -⟩ := hmuk
  have hpos := fanoIndex_pos_of_bddAbove K X hbdd
  rw [hρ, mul_one] at hle
  omega

/-- At Picard rank $\rho_X = 1$, `MukaiConjectureAt K X n` characterizes $i_X = n + 1$ by an
isomorphism $X \cong \mathbb{P}^{i_X - 1}_K$ over $\mathrm{Spec}(K)$. -/
theorem fanoIndex_eq_succ_iff_of_mukaiConjectureAt {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n : ℕ}
    (hmuk : MukaiConjectureAt K X n)
    (hρ : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) = 1) :
    fanoIndex K X = n + 1 ↔
      ∃ e : X ≅ projectiveSpace K (fanoIndex K X - 1), e.hom.IsOver (Spec (.of K)) := by
  obtain ⟨hbdd, _, heq⟩ := hmuk
  have hpos := fanoIndex_pos_of_bddAbove K X hbdd
  rw [hρ, mul_one] at heq
  have hsub : fanoIndex K X = n + 1 ↔ fanoIndex K X - 1 = n := by omega
  rw [hsub, heq]
  refine ⟨fun ⟨e₀, he₀⟩ ↦ ⟨e₀ ≪≫ projectiveSpacePowerOneIso K (fanoIndex K X - 1), ?_⟩,
    fun ⟨e, he⟩ ↦ ⟨e ≪≫ (projectiveSpacePowerOneIso K (fanoIndex K X - 1)).symm, ?_⟩⟩
  · have h₁ := isOver_projectiveSpacePowerOneIso_hom K (fanoIndex K X - 1)
    exact ⟨by
      change (e₀.hom ≫ (projectiveSpacePowerOneIso K (fanoIndex K X - 1)).hom) ≫ _ = _
      rw [Category.assoc, h₁.comp_over, he₀.comp_over]⟩
  · have h₂ := isOver_projectiveSpacePowerOneIso_inv K (fanoIndex K X - 1)
    exact ⟨by
      change (e.hom ≫ (projectiveSpacePowerOneIso K (fanoIndex K X - 1)).inv) ≫ _ = _
      rw [Category.assoc, h₂.comp_over, he.comp_over]⟩

/-- At Picard rank $\rho_X = 1$ and maximal Fano index $i_X = n + 1$, `MukaiConjectureAt K X n`
produces a $K$-scheme isomorphism $X \cong \mathbb{P}^n_K$. -/
theorem exists_iso_projectiveSpace_of_mukaiConjectureAt {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n : ℕ}
    (hmuk : MukaiConjectureAt K X n)
    (hρ : Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) = 1)
    (hi : fanoIndex K X = n + 1) :
    ∃ e : X ≅ projectiveSpace K n, e.hom.IsOver (Spec (.of K)) := by
  have hiff := fanoIndex_eq_succ_iff_of_mukaiConjectureAt hmuk hρ
  have hsub : fanoIndex K X - 1 = n := by omega
  rw [hsub] at hiff
  exact hiff.mp hi

/-- At Fano index $i_X = 2$, `MukaiConjectureAt K X n` bounds the Picard rank by $\rho_X \le n$. -/
theorem picardRank_le_of_fanoIndex_eq_two_of_mukaiConjectureAt {K : Type u} [Field K]
    {X : Scheme.{u}} [X.Over (Spec (.of K))] [Smooth (X ↘ Spec (.of K))] {n : ℕ}
    (hmuk : MukaiConjectureAt K X n) (hi : fanoIndex K X = 2) :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass X)) ≤ n := by
  obtain ⟨_, hle, -⟩ := hmuk
  simpa [hi] using hle

end MukaiConjectureDefs

end Scheme

section GlobalConjectureAndWitnesses

/-- **The Mukai Conjecture** over an algebraically closed field $K$ of characteristic $0$
(Mukai 1988, Conjecture 4): when $K$ is algebraically closed of characteristic $0$, every smooth
Fano variety $X$ over $K$ of positive relative dimension $n \ge 1$ satisfies
`Scheme.MukaiConjectureAt K X n`. -/
@[expose]
def MukaiConjecture (K : Type u) [Field K] : Prop :=
  ∀ [IsAlgClosed K] [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ),
    1 ≤ n → X.IsVarietyOver K → X.IsSmoothFanoOver K →
      ∀ [SmoothOfRelativeDimension n (X ↘ Spec (.of K))],
        let _ : Smooth (X ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
        Scheme.MukaiConjectureAt K X n

/-- Equivalence characterization of `MukaiConjecture`. -/
@[grind =]
theorem mukaiConjecture_iff (K : Type u) [Field K] :
    MukaiConjecture K ↔
      ∀ [IsAlgClosed K] [CharZero K] (X : Scheme.{u}) [X.Over (Spec (.of K))] (n : ℕ),
        1 ≤ n → X.IsVarietyOver K → X.IsSmoothFanoOver K →
          ∀ [SmoothOfRelativeDimension n (X ↘ Spec (.of K))],
            let _ : Smooth (X ↘ Spec (.of K)) :=
              SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of K))
            Scheme.MukaiConjectureAt K X n := Iff.rfl

private theorem finrank_picard_projectiveLine (K : Type u) [Field K] :
    Module.finrank ℚ (ℚ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) = 1 := by
  let eℤ : Additive (LineBundleClass (projectiveLine K)) ≃ₗ[ℤ] ℤ :=
    (projectiveLine.picardDegreeEquiv K).toIntLinearEquiv
  let eℚ : (ℚ ⊗[ℤ] Additive (LineBundleClass (projectiveLine K))) ≃ₗ[ℚ] ℚ :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ) eℤ).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ)
  rw [eℚ.finrank_eq, Module.finrank_self]

/-- The projective line $\mathbb{P}^1_K$ over any field $K$ has Fano index $2$. -/
theorem fanoIndex_projectiveLine (K : Type u) [Field K] :
    Scheme.fanoIndex K (projectiveLine K) = 2 := by
  have hbdd : BddAbove (Scheme.fanoIndexSet K (projectiveLine K)) := by
    refine ⟨2, fun k hk ↦ ?_⟩
    by_contra hkgt
    have hk3 : 3 ≤ k := by omega
    exact not_exists_pow_eq_anticanonicalClass_projectiveLine K hk3 hk.2
  have hmem2 : 2 ∈ Scheme.fanoIndexSet K (projectiveLine K) := by
    obtain ⟨_, h, _, hpow⟩ := hasAmpleFanoRoot_two_projectiveLine K
    exact ⟨by decide, h, hpow.symm⟩
  have hge : 2 ≤ Scheme.fanoIndex K (projectiveLine K) :=
    Scheme.le_fanoIndex K (projectiveLine K) hbdd hmem2
  have hle : Scheme.fanoIndex K (projectiveLine K) ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ Scheme.fanoIndex K (projectiveLine K) := by omega
    exact not_exists_pow_eq_anticanonicalClass_projectiveLine K h3
      (Scheme.exists_pow_fanoIndex_eq_anticanonicalClass K (projectiveLine K) hbdd)
  omega

/-- **Unconditional Curve Base Case**: the projective line $\mathbb{P}^1_K$ over any field $K$
satisfies `Scheme.MukaiConjectureAt K (projectiveLine K) 1`. -/
theorem mukaiConjectureAt_projectiveLine (K : Type u) [Field K] :
    Scheme.MukaiConjectureAt K (projectiveLine K) 1 := by
  have hbdd : BddAbove (Scheme.fanoIndexSet K (projectiveLine K)) := by
    refine ⟨2, fun k hk ↦ ?_⟩
    by_contra hkgt
    have hk3 : 3 ≤ k := by omega
    exact not_exists_pow_eq_anticanonicalClass_projectiveLine K hk3 hk.2
  refine ⟨hbdd, ?_, ?_⟩
  · rw [fanoIndex_projectiveLine K, finrank_picard_projectiveLine K]
  · rw [fanoIndex_projectiveLine K, finrank_picard_projectiveLine K]
    refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    let eProj : projectiveLine K ≅ projectiveSpace K 1 :=
      projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun K (Fin 2))
    have heProj : eProj.hom.IsOver (Spec (.of K)) := inferInstance
    have heInv := isOver_projectiveSpacePowerOneIso_inv K 1
    refine ⟨eProj ≪≫ (projectiveSpacePowerOneIso K 1).symm, ?_⟩
    exact ⟨by
      change (eProj.hom ≫ (projectiveSpacePowerOneIso K 1).inv) ≫ _ = _
      rw [Category.assoc, heInv.comp_over, heProj.comp_over]⟩

/-- **Zero-Dimensional Sharpness**: on $\mathrm{Spec}(K)$ (relative dimension $0$), the
anticanonical class is trivial, so `fanoIndexSet K (Spec (.of K))` equals $\mathbb{N}_{>0}$ and
fails to be bounded above. -/
theorem not_bddAbove_fanoIndexSet_spec (K : Type u) [Field K] :
    ¬ BddAbove (Scheme.fanoIndexSet K (Spec (.of K))) := by
  have heq : ((Spec (.of K)) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 _
    have hid : CommRingCat.ofHom (algebraMap K K) = 𝟙 (CommRingCat.of K) := rfl
    rw [hid, Spec.map_id]
  have hs0 : SmoothOfRelativeDimension 0 ((Spec (.of K)) ↘ Spec (.of K)) := by
    rw [heq]
    infer_instance
  rintro ⟨B, hB⟩
  have hmem : B + 1 ∈ Scheme.fanoIndexSet K (Spec (.of K)) := by
    refine ⟨Nat.succ_pos B, 1, ?_⟩
    rw [one_pow, anticanonicalClass_eq_one_of_smoothOfRelativeDimension_zero K (Spec (.of K))]
  have hle := hB hmem
  omega

example (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] (h : MukaiConjecture K) :
    Scheme.MukaiConjectureAt K (projectiveLine K) 1 :=
  h (projectiveLine K) 1 le_rfl ⟨inferInstance⟩ inferInstance

end GlobalConjectureAndWitnesses

end PaperLib.AlgebraicGeometry
