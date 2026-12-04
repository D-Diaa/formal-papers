module

public import PaperLib.Geometry.ComplexAnalytic.AffineCone
public import PaperLib.Geometry.Complex.Analytic.BishopShiffman
public import PaperLib.Geometry.ComplexAnalytic.DimensionDecomposition
public import PaperLib.Geometry.ComplexAnalytic.ProjectiveZeroLocus
public import PaperLib.Meta.Megatheorem

import TauCeti.Topology.Algebra.Projectivization.ZeroLocus

/-!
# Chow's Algebraicity Theorem and Projective Bishop–Chow / Shiffman–Chow Continuation

Proves Chow's theorem (`TauCeti.chow_exists_complexProjectiveZeroLocus`) as a
`@[megatheorem_corollary]` theorem derived from Bishop's complex-analytic extension theorem
(`PaperLib.Geometry.Complex.Analytic.bishop_isPureDimComplexAnalyticSetIn_closure_inter`),
asserting that every global manifold complex-analytic subset `X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is the
common projective zero locus `TauCeti.complexProjectiveZeroLocus p` of a finite family of
homogeneous polynomials, together with empty and ambient base cases under standard Lean axioms and
`@[megatheorem_corollary]` consequences: the analytic–algebraic equivalence on `ℙⁿ(ℂ)`, projective
Bishop–Chow algebraization across a projective variety of vanishing `2k`-Hausdorff boundary
intersection, and projective Shiffman–Chow algebraization across a closed thin obstacle of vanishing
`(2k - 1)`-Hausdorff measure (`k ≥ 1`).

## Main declarations

* Helpers and base cases under standard Lean axioms:
  `TauCeti.IsPureDimComplexAnalyticSet.isMComplexAnalyticSet`,
  `TauCeti.exists_complexProjectiveZeroLocus_empty`,
  `TauCeti.exists_complexProjectiveZeroLocus_univ`.
* `@[megatheorem_corollary]` Chow's theorem, equivalence, and algebraization corollaries:
  `TauCeti.chow_exists_complexProjectiveZeroLocus`,
  `TauCeti.isMComplexAnalyticSet_projectivization_iff`,
  `TauCeti.IsPureDimComplexAnalyticSet.chow_exists_complexProjectiveZeroLocus`,
  `TauCeti.bishop_chow_exists_complexProjectiveZeroLocus_closure`,
  `TauCeti.bishop_chow_exists_complexProjectiveZeroLocus_closure_of_preconnected`,
  `TauCeti.shiffman_chow_exists_complexProjectiveZeroLocus_closure`.
-/

public section

open Filter IsManifold MvPolynomial Set Topology
open PaperLib.Geometry.Complex.Analytic (IsChartHausdorffNull IsComplexAnalyticSet
  IsComplexAnalyticSetIn IsMAnalyticSubmanifold.subset_or_closure_sdiff_and_isChartHausdorffNull
  IsMComplexAnalyticSet IsPureDimComplexAnalyticSet IsPureDimComplexAnalyticSetIn
  complexAnalyticRegLocus isMComplexAnalyticSet_empty isMComplexAnalyticSet_model_iff
  isMComplexAnalyticSetIn_univ_iff isPureDimComplexAnalyticSet_def
  isPureDimComplexAnalyticSetIn_iff)
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace TauCeti

/-! ### Helpers and projective base cases (under standard Lean axioms) -/

/-- Every global pure `k`-dimensional complex-analytic set in `M` is a global manifold
complex-analytic set in `M`. -/
theorem IsPureDimComplexAnalyticSet.isMComplexAnalyticSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n k : ℕ} {e : E ≃L[ℂ] Fin n → ℂ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {s : Set M}
    (hs : IsPureDimComplexAnalyticSet e k s) : IsMComplexAnalyticSet E s :=
  isMComplexAnalyticSetIn_univ_iff.1
    (isPureDimComplexAnalyticSetIn_iff.1 (isPureDimComplexAnalyticSet_def.1 hs)).1

/-- For every projective dimension `n`, the empty subset of `ℙ ℂ (Fin (n + 1) → ℂ)` is the
projective zero locus of a single degree-`0` homogeneous polynomial (`1`). -/
theorem exists_complexProjectiveZeroLocus_empty (n : ℕ) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧
        (∅ : Set (ℙ ℂ (Fin (n + 1) → ℂ))) = complexProjectiveZeroLocus p :=
  ⟨1, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ isHomogeneous_one (Fin (n + 1)) ℂ,
    (complexProjectiveZeroLocus_eq_empty_of_eq_C (i := 0) (c := 1)
      (map_one C).symm one_ne_zero).symm⟩

/-- For every projective dimension `n`, the ambient projective space `ℙ ℂ (Fin (n + 1) → ℂ)` is
the projective zero locus of the empty homogeneous polynomial family (`m = 0`). -/
theorem exists_complexProjectiveZeroLocus_univ (n : ℕ) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧
        (univ : Set (ℙ ℂ (Fin (n + 1) → ℂ))) = complexProjectiveZeroLocus p :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, (complexProjectiveZeroLocus_of_isEmpty _).symm⟩

/-! ### Chow's algebraicity theorem and projective continuation (`@[megatheorem_corollary]`) -/

/-- **Chow's algebraicity theorem** (Chow 1949, *Amer. J. Math.* 71, 893–914, Theorem V, p. 909):
every global manifold complex-analytic set `X ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is the common projective
zero locus `complexProjectiveZeroLocus p` of finitely many homogeneous polynomials
`p₁, …, pₘ ∈ ℂ[Z₀, …, Zₙ]`. -/
@[megatheorem_corollary]
theorem chow_exists_complexProjectiveZeroLocus {n : ℕ}
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hX : IsMComplexAnalyticSet (Fin n → ℂ) X) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p := by
  by_cases hXne : X.Nonempty
  · let U := ComplexAnalytic.puncturedSpace (n + 1)
    let Cstar := ComplexAnalytic.puncturedAffineCone X
    let e₀ := ContinuousLinearEquiv.refl ℂ (Fin (n + 1) → ℂ)
    have hUo : IsOpen U := ComplexAnalytic.isOpen_puncturedSpace (n + 1)
    have hU_eq : U = ({0} : Set (Fin (n + 1) → ℂ))ᶜ := by
      ext v; simp [U, ComplexAnalytic.mem_puncturedSpace_iff]
    have hCstar : IsComplexAnalyticSetIn Cstar U :=
      ComplexAnalytic.isComplexAnalyticSetIn_puncturedAffineCone hX
    have h0_an : IsMComplexAnalyticSet (Fin (n + 1) → ℂ) ({0} : Set (Fin (n + 1) → ℂ)) := by
      obtain ⟨_, p₀, d₀, hp₀, hempty⟩ := exists_complexProjectiveZeroLocus_empty n
      rw [← ComplexAnalytic.affineCone_empty n, hempty, isMComplexAnalyticSet_model_iff]
      exact ComplexAnalytic.isComplexAnalyticSet_affineCone_complexProjectiveZeroLocus hp₀
    let S (k : Fin (n + 2)) : Set (Fin (n + 1) → ℂ) :=
      closure (complexAnalyticRegLocus e₀ k.1 Cstar U) ∩ U
    have hcl_an (k : Fin (n + 2)) : IsComplexAnalyticSet (closure (S k)) := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hk_pos
      · have hempty : S k = ∅ := by
          dsimp only [S]
          rw [hk0, ComplexAnalytic.complexAnalyticRegLocus_zero_puncturedAffineCone_eq_empty e₀ X,
            closure_empty, empty_inter]
        rw [hempty, closure_empty, ← isMComplexAnalyticSet_model_iff]
        exact isMComplexAnalyticSet_empty
      · have hSk_pure : IsPureDimComplexAnalyticSetIn e₀ k.1 (S k) ({0}ᶜ) :=
          hU_eq ▸ ComplexAnalytic.isPureDimComplexAnalyticSetIn_closure_regLocus e₀ hUo hCstar
        have hnull : IsChartHausdorffNull (Fin (n + 1) → ℂ) (2 * (k.1 : ℝ))
            (closure (S k) ∩ {0}) :=
          (IsChartHausdorffNull.of_countable
            (by exact_mod_cast (by omega : 0 < 2 * k.1)) (countable_singleton 0)).mono
            inter_subset_right
        exact isMComplexAnalyticSet_model_iff.1
          (TauCeti.IsPureDimComplexAnalyticSet.isMComplexAnalyticSet
            (hSk_pure.bishop_closure_univ e₀ h0_an hnull))
    have hcone_eq : ComplexAnalytic.affineCone X = ⋃ k : Fin (n + 2), closure (S k) := by
      rw [← closure_iUnion_of_finite,
        ← ComplexAnalytic.eq_iUnion_closure_complexAnalyticRegLocus_inter e₀ hUo hCstar,
        ComplexAnalytic.closure_puncturedAffineCone_eq_affineCone hXne hX.isClosed]
    have hcone_an : IsComplexAnalyticSet (ComplexAnalytic.affineCone X) := by
      rw [hcone_eq]
      exact PaperLib.Geometry.Complex.Analytic.LocallyFinite.isComplexAnalyticSet_iUnion
        (locallyFinite_of_finite _) hcl_an
    exact ComplexAnalytic.exists_complexProjectiveZeroLocus_of_complexAnalyticAt_affineCone
      (hcone_an.complexAnalyticAt 0)
  · rw [not_nonempty_iff_eq_empty.1 hXne]
    exact exists_complexProjectiveZeroLocus_empty n

/-- **Analytic–algebraic equivalence on `ℙ ℂ (Fin (n + 1) → ℂ)`**: a subset `X` of complex
projective `n`-space is a global manifold complex-analytic set if and only if it is cut out by a
finite family of homogeneous polynomials. -/
@[megatheorem_corollary]
theorem isMComplexAnalyticSet_projectivization_iff {n : ℕ}
    {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))} :
    IsMComplexAnalyticSet (Fin n → ℂ) X ↔
      ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
        (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p := by
  refine ⟨chow_exists_complexProjectiveZeroLocus, ?_⟩
  rintro ⟨_, p, d, hp, rfl⟩
  exact isMComplexAnalyticSet_complexProjectiveZeroLocus hp

/-- Every global pure `k`-dimensional complex-analytic set in `ℙ ℂ (Fin (n + 1) → ℂ)` is
projective algebraic. -/
@[megatheorem_corollary]
theorem IsPureDimComplexAnalyticSet.chow_exists_complexProjectiveZeroLocus {n k : ℕ}
    {e : (Fin n → ℂ) ≃L[ℂ] Fin n → ℂ} {X : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hX : IsPureDimComplexAnalyticSet e k X) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ X = complexProjectiveZeroLocus p :=
  TauCeti.chow_exists_complexProjectiveZeroLocus
    (TauCeti.IsPureDimComplexAnalyticSet.isMComplexAnalyticSet hX)

/-- **Projective Bishop–Chow algebraization across a projective algebraic variety**: if
`B = complexProjectiveZeroLocus q ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is cut out by finitely many homogeneous
polynomials, `A ⊆ Bᶜ` is a pure `k`-dimensional complex-analytic subset of `Bᶜ`, and
`closure A ∩ B` is chart `2k`-Hausdorff null in `ℙ ℂ (Fin (n + 1) → ℂ)`, then `closure A` is
projective algebraic. -/
@[megatheorem_corollary]
theorem bishop_chow_exists_complexProjectiveZeroLocus_closure {n k : ℕ}
    {ι : Type*} [Finite ι] {q : ι → MvPolynomial (Fin (n + 1)) ℂ} {eq : ι → ℕ}
    (hq : ∀ j, (q j).IsHomogeneous (eq j)) {A : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hA : IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) k A
      (complexProjectiveZeroLocus q)ᶜ)
    (hnull : IsChartHausdorffNull (Fin n → ℂ) (2 * (k : ℝ))
      (closure A ∩ complexProjectiveZeroLocus q)) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ closure A = complexProjectiveZeroLocus p :=
  TauCeti.IsPureDimComplexAnalyticSet.chow_exists_complexProjectiveZeroLocus
    (hA.bishop_closure_univ (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ))
      (isMComplexAnalyticSet_complexProjectiveZeroLocus hq) hnull)

/-- **Preconnected submanifold Bishop–Chow dichotomy**: if `S ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is a
preconnected `k`-dimensional complex-analytic submanifold not contained in the projective variety
`B = complexProjectiveZeroLocus q`, `S \ B` is pure `k`-dimensional complex-analytic in `Bᶜ`, and
`closure (S \ B) ∩ B` is covered up to `S ∩ B` by a chart `2k`-Hausdorff null residual set `R`,
then `closure S` equals `closure (S \ B)` and is projective algebraic. -/
@[megatheorem_corollary]
theorem bishop_chow_exists_complexProjectiveZeroLocus_closure_of_preconnected {n k : ℕ}
    {ι : Type*} [Finite ι] {q : ι → MvPolynomial (Fin (n + 1)) ℂ} {eq : ι → ℕ}
    (hq : ∀ j, (q j).IsHomogeneous (eq j)) {S R : Set (ℙ ℂ (Fin (n + 1) → ℂ))}
    (hS : IsMAnalyticSubmanifold 𝓘(ℂ, Fin n → ℂ) (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) k S)
    (hSconn : IsPreconnected S) (hnsub : ¬ S ⊆ complexProjectiveZeroLocus q)
    (hSB : IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) k
      (S \ complexProjectiveZeroLocus q) (complexProjectiveZeroLocus q)ᶜ)
    (hres : closure (S \ complexProjectiveZeroLocus q) ∩ complexProjectiveZeroLocus q ⊆
      (S ∩ complexProjectiveZeroLocus q) ∪ R)
    (hRnull : IsChartHausdorffNull (Fin n → ℂ) (2 * (k : ℝ)) R) :
    closure (S \ complexProjectiveZeroLocus q) = closure S ∧
      ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
        (∀ i, (p i).IsHomogeneous (d i)) ∧ closure S = complexProjectiveZeroLocus p := by
  have hB : IsMComplexAnalyticSet (Fin n → ℂ) (complexProjectiveZeroLocus q) :=
    isMComplexAnalyticSet_complexProjectiveZeroLocus hq
  obtain ⟨hcl_eq, hSB_null⟩ :=
    (IsMAnalyticSubmanifold.subset_or_closure_sdiff_and_isChartHausdorffNull
      (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) hS hSconn hB).resolve_left hnsub
  have hnull : IsChartHausdorffNull (Fin n → ℂ) (2 * (k : ℝ))
      (closure (S \ complexProjectiveZeroLocus q) ∩ complexProjectiveZeroLocus q) :=
    (hSB_null.union hRnull).mono hres
  obtain ⟨m, p, d, hp, hcl_alg⟩ :=
    bishop_chow_exists_complexProjectiveZeroLocus_closure hq hSB hnull
  exact ⟨hcl_eq, m, p, d, hp, hcl_eq ▸ hcl_alg⟩

/-- **Projective Shiffman–Chow algebraization across a metric thin set**: if
`S ⊆ ℙ ℂ (Fin (n + 1) → ℂ)` is closed, `k ≥ 1`, `A ⊆ Sᶜ` is a pure `k`-dimensional
complex-analytic subset of `Sᶜ`, and `S` is chart `(2k - 1)`-Hausdorff null in
`ℙ ℂ (Fin (n + 1) → ℂ)`, then `closure A` is projective algebraic. -/
@[megatheorem_corollary]
theorem shiffman_chow_exists_complexProjectiveZeroLocus_closure {n k : ℕ}
    {S A : Set (ℙ ℂ (Fin (n + 1) → ℂ))} (hS : IsClosed S) (hk : 1 ≤ k)
    (hA : IsPureDimComplexAnalyticSetIn (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) k A Sᶜ)
    (hnull : IsChartHausdorffNull (Fin n → ℂ) (2 * (k : ℝ) - 1) S) :
    ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin (n + 1)) ℂ) (d : Fin m → ℕ),
      (∀ i, (p i).IsHomogeneous (d i)) ∧ closure A = complexProjectiveZeroLocus p :=
  TauCeti.IsPureDimComplexAnalyticSet.chow_exists_complexProjectiveZeroLocus
    (hA.shiffman_closure_univ (ContinuousLinearEquiv.refl ℂ (Fin n → ℂ)) hS hk hnull)

end TauCeti
