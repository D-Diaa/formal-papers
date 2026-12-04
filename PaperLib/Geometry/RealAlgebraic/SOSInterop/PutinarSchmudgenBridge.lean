module

public import PaperLib.Optimization.Conic.SOSInterop.SOSMomentDuality
public import PaperLib.Algebra.Order.Positivstellensatz
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic
public import PaperLib.Optimization.SumOfSquares.MarkovLukacs
public import PaperLib.Optimization.SumOfSquares.PerturbedSOS
public import PaperLib.AlgebraicGeometry.Real.BinarySumSq

/-!
# Putinar–Schmüdgen Conic Positivstellensatz, Semialgebraic CAD, and Markov–Lukács Bridges

This module bridges quadratic modules, preorderings, and basic closed semialgebraic sets across
`PaperLib.Algebra.Order.Positivstellensatz`, `TauCeti.Geometry.RealAlgebraic.CAD.Basic`,
`PaperLib.Optimization.Conic.SOSInterop.SOSMomentDuality`,
`PaperLib.Optimization.SumOfSquares.{MarkovLukacs,PerturbedSOS}`, and
`PaperLib.AlgebraicGeometry.Real.BinarySumSq`.

## Main declarations

- `Geometry.RealAlgebraic.SOSInterop.isSemialgebraic_basicClosedSet` and
  `Geometry.RealAlgebraic.SOSInterop.basicClosedSet_cad_union_and_projection`: bridge basic
  closed semialgebraic sets `basicClosedSet G` with `TauCeti.IsSemialgebraic` and cylindrical
  algebraic decompositions (`TauCeti.IsCAD`).
- `Geometry.RealAlgebraic.SOSInterop.IsStrictTruncatedPutinarCert` and
  `Geometry.RealAlgebraic.SOSInterop.IsTruncatedPutinarCert`: degree-`2d` strict (degree-guarded)
  and fixed-index truncated Putinar weighted-SOS certificates, equivalent to PSD Gram-matrix
  decompositions over `ProperCone.psdCone`.
- `Geometry.RealAlgebraic.SOSInterop.isStrictTruncatedPutinarCert_sound` and
  `Geometry.RealAlgebraic.SOSInterop.sosCertificate_implies_semialgebraicNonneg`: soundness of
  strict and fixed-index truncated Putinar, full quadratic-module Putinar, and Schmüdgen
  preordering certificates on `basicClosedSet (Set.range g)` together with PSD localizing
  moment-matrix duality.
- `Geometry.RealAlgebraic.SOSInterop.quadraticModule_archimedean_ball_criterion`: exact
  ball-constraint characterization `R² - ∑ xᵢ² ∈ M` of Archimedean quadratic modules.
- `Geometry.RealAlgebraic.SOSInterop.univariate_nonneg_iff_sos_markovLukacs`: complete bridge
  showing every globally nonnegative real univariate polynomial is a sum of two squares, together
  with the even- and odd-degree Markov–Lukács representations on `[a, b]`.
- `Geometry.RealAlgebraic.SOSInterop.motzkinPoly_degree6_nonneg_not_sos` and
  `Geometry.RealAlgebraic.SOSInterop.motzkinPoly_add_pos_mem_ball_quadraticModule`: Motzkin's
  explicit degree-6 nonnegative non-SOS polynomial and its Putinar positivity certificate under
  arbitrarily small positive perturbation on any Euclidean ball.
-/

public section

open MvPolynomial
open Optimization.SumOfSquares
open Optimization.Conic.SOSInterop

namespace Geometry.RealAlgebraic.SOSInterop

/-! ### 1. Basic closed semialgebraic sets and `TauCeti.IsCAD` bridge -/

section SemialgebraicCADBridge

/-- Every basic closed set defined by finitely many real polynomials is semialgebraic in the
sense of `TauCeti.IsSemialgebraic`. -/
theorem isSemialgebraic_basicClosedSet {σ : Type*} {G : Set (MvPolynomial σ ℝ)} (hG : G.Finite) :
    TauCeti.IsSemialgebraic (basicClosedSet G) := by
  have heq : basicClosedSet G = ⋂ f ∈ G, {x : σ → ℝ | 0 ≤ eval x f} := by
    ext x
    simp [mem_basicClosedSet_iff]
  rw [heq]
  exact TauCeti.IsSemialgebraic.biInter hG fun f _ ↦ TauCeti.isSemialgebraic_eval_nonneg f

/-- Every basic closed set `{x | ∀ i, 0 ≤ gᵢ(x)}` indexed by a finite type is semialgebraic. -/
theorem isSemialgebraic_basicClosedSet_range {σ ι : Type*} [Finite ι]
    (g : ι → MvPolynomial σ ℝ) :
    TauCeti.IsSemialgebraic (basicClosedSet (Set.range g)) :=
  isSemialgebraic_basicClosedSet (Set.finite_range g)

/-- On any cell where every constraint `gᵢ` is sign-invariant, the cell is either contained in
`basicClosedSet (Set.range g)` or disjoint from it. -/
theorem subset_or_disjoint_basicClosedSet_of_signInvariant {σ ι : Type*}
    {g : ι → MvPolynomial σ ℝ} {E : Set (σ → ℝ)}
    (hsign : ∀ i, TauCeti.SignInvariant (fun x ↦ eval x (g i)) E) :
    E ⊆ basicClosedSet (Set.range g) ∨ Disjoint E (basicClosedSet (Set.range g)) := by
  by_cases hne : (E ∩ basicClosedSet (Set.range g)).Nonempty
  · left
    obtain ⟨x₀, hx₀E, hx₀K⟩ := hne
    intro x hxE
    rw [mem_basicClosedSet_iff]
    rintro _ ⟨i, rfl⟩
    have h0 : 0 ≤ eval x₀ (g i) := (mem_basicClosedSet_iff.mp hx₀K) (g i) ⟨i, rfl⟩
    have hsg : SignType.sign (eval x (g i)) = SignType.sign (eval x₀ (g i)) :=
      (TauCeti.signInvariant_def.mp (hsign i)) x hxE x₀ hx₀E
    rcases lt_trichotomy (eval x (g i)) 0 with hlt | heq | hgt
    · rw [sign_neg hlt] at hsg
      rcases lt_or_eq_of_le h0 with hpos | hzero
      · rw [sign_pos hpos] at hsg; cases hsg
      · rw [← hzero, sign_zero] at hsg; cases hsg
    · exact heq.ge
    · exact hgt.le
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)

/-- **CAD Decomposition and Projection of Basic Closed Semialgebraic Sets**:
if `𝒞` is a cylindrical algebraic decomposition of `ℝ^{n+1}` sign-invariant for `g`, then
`basicClosedSet (Set.range g)` is a finite union of connected, locally closed semialgebraic cells
of `𝒞`, and its coordinate projection under `Fin.tail` is semialgebraic. -/
theorem basicClosedSet_cad_union_and_projection {n : ℕ} {ι : Type*}
    {𝒞 : Set (Set (Fin (n + 1) → ℝ))} (h𝒞 : TauCeti.IsCAD (n + 1) 𝒞)
    (g : ι → MvPolynomial (Fin (n + 1)) ℝ)
    (hsign : ∀ i, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ eval x (g i)) E) :
    ⋃₀ {E ∈ 𝒞 | E ⊆ basicClosedSet (Set.range g)} = basicClosedSet (Set.range g) ∧
    {E ∈ 𝒞 | E ⊆ basicClosedSet (Set.range g)}.Finite ∧
    (∀ E ∈ 𝒞, IsConnected E ∧ IsLocallyClosed E ∧ TauCeti.IsSemialgebraic E) ∧
    TauCeti.IsSemialgebraic (Fin.tail '' basicClosedSet (Set.range g)) := by
  have hsep : ∀ E ∈ 𝒞,
      E ⊆ basicClosedSet (Set.range g) ∨ Disjoint E (basicClosedSet (Set.range g)) :=
    fun E hE ↦ subset_or_disjoint_basicClosedSet_of_signInvariant fun i ↦ hsign i E hE
  exact ⟨h𝒞.sUnion_sep_subset hsep,
    h𝒞.finite.subset fun _ h ↦ h.1,
    fun E hE ↦ ⟨h𝒞.isConnected hE, h𝒞.isLocallyClosed hE, h𝒞.isSemialgebraic hE⟩,
    h𝒞.isSemialgebraic_image_tail hsep⟩

/-- The quadratic module generated by `G` is contained in the preordering generated by `G`, and
both define the exact same basic closed semialgebraic set as `G`. -/
theorem quadraticModuleClosure_le_preorderingClosure_and_locus {σ : Type*}
    (G : Set (MvPolynomial σ ℝ)) :
    AddSubmonoid.quadraticModuleClosure G ≤
      (Subsemiring.preorderingClosure G).toAddSubmonoid ∧
    basicClosedSet (AddSubmonoid.quadraticModuleClosure G : Set (MvPolynomial σ ℝ)) =
      basicClosedSet G ∧
    basicClosedSet (Subsemiring.preorderingClosure G : Set (MvPolynomial σ ℝ)) =
      basicClosedSet G := by
  have hle : AddSubmonoid.quadraticModuleClosure G ≤
      (Subsemiring.preorderingClosure G).toAddSubmonoid := by
    rw [AddSubmonoid.quadraticModuleClosure_le_iff
      (Subsemiring.isQuadraticModule_toAddSubmonoid_iff.mpr
        (Subsemiring.sumSq_le_preorderingClosure G))]
    exact Subsemiring.subset_preorderingClosure G
  exact ⟨hle, basicClosedSet_quadraticModuleClosure G, basicClosedSet_preorderingClosure G⟩

end SemialgebraicCADBridge

/-! ### 2. Putinar–Schmüdgen weighted-SOS certificates and localizing moment duality -/

section PutinarSchmudgenCertificates

/-- Fixed-index truncated Putinar weighted-SOS certificate for `f` with respect to constraints `g`:
`f = s₀ + ∑ i, g i * s i` with `s₀ ∈ Σ_d` and `s i ∈ Σ_{d - polyHalfDegree (g i)}`.

Note that natural-number subtraction `d - polyHalfDegree (g i)` saturates to `0` when
`d < polyHalfDegree (g i)`, so the degree-`2d` bound holds when
`∀ i, polyHalfDegree (g i) ≤ d`. For the canonical degree-guarded definition that excludes
constraints with `d < polyHalfDegree (g i)`, see `IsStrictTruncatedPutinarCert`. -/
@[expose] def IsTruncatedPutinarCert {σ ι : Type*} [Fintype ι] (d : ℕ)
    (g : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) : Prop :=
  ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ),
    IsBoundedDegreeSOS d s₀ ∧
    (∀ i : ι, IsBoundedDegreeSOS (d - polyHalfDegree (g i)) (s i)) ∧
    f = s₀ + ∑ i : ι, g i * s i

lemma isTruncatedPutinarCert_def {σ ι : Type*} [Fintype ι] (d : ℕ)
    (g : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    IsTruncatedPutinarCert d g f =
      (∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS d s₀ ∧
        (∀ i : ι, IsBoundedDegreeSOS (d - polyHalfDegree (g i)) (s i)) ∧
        f = s₀ + ∑ i : ι, g i * s i) := rfl

lemma isTruncatedPutinarCert_iff {σ ι : Type*} [Fintype ι] {d : ℕ}
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} :
    IsTruncatedPutinarCert d g f ↔
      ∃ (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ),
        IsBoundedDegreeSOS d s₀ ∧
        (∀ i : ι, IsBoundedDegreeSOS (d - polyHalfDegree (g i)) (s i)) ∧
        f = s₀ + ∑ i : ι, g i * s i := .rfl

/-- Degree monotonicity of truncated Putinar certificates. -/
theorem IsTruncatedPutinarCert.mono {σ ι : Type*} [Fintype ι] {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} (hf : IsTruncatedPutinarCert d₁ g f) :
    IsTruncatedPutinarCert d₂ g f := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hf
  exact ⟨s₀, s, hs₀.mono hd, fun i ↦ (hs i).mono (Nat.sub_le_sub_right hd _), rfl⟩

/-- Every truncated Putinar certificate lies in `AddSubmonoid.quadraticModuleClosure`. -/
theorem IsTruncatedPutinarCert.mem_quadraticModuleClosure {σ ι : Type*} [Fintype ι] {d : ℕ}
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} (hf : IsTruncatedPutinarCert d g f) :
    f ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hf
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range g)
  refine (AddSubmonoid.quadraticModuleClosure (Set.range g)).add_mem
    (hqm.mem_of_isSumSq hs₀.isSumSq) ?_
  refine (AddSubmonoid.quadraticModuleClosure (Set.range g)).sum_mem fun i _ ↦ ?_
  rw [mul_comm]
  exact hqm.isSumSq_mul_mem (hs i).isSumSq
    (AddSubmonoid.subset_quadraticModuleClosure (Set.range g) ⟨i, rfl⟩)

/-- **Gram-Matrix SDP Characterization of Truncated Putinar Certificates**:
`IsTruncatedPutinarCert d g f` holds iff `f` is represented by PSD Gram matrices
`Q₀ ∈ ProperCone.psdCone _` and `Q i ∈ ProperCone.psdCone _`. -/
theorem isTruncatedPutinarCert_iff_exists_psdGram {σ ι : Type*} [Fintype σ] [Fintype ι]
    {d : ℕ} {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} :
    IsTruncatedPutinarCert d g f ↔
      ∃ (Q₀ : Matrix.SymmFrobenius (BoundedDegreeIndex σ d))
        (Q : ∀ i : ι, Matrix.SymmFrobenius (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))),
        Q₀ ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ∧
        (∀ i : ι,
          Q i ∈ ProperCone.psdCone (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))) ∧
        f = gramPoly Q₀.toMatrix + ∑ i : ι, g i * gramPoly (Q i).toMatrix := by
  constructor
  · rintro ⟨s₀, s, hs₀, hs, rfl⟩
    obtain ⟨Q₀, hQ₀, rfl⟩ := isSOS_iff_exists_psdGramMatrix_bridge.mp hs₀
    have hQi : ∀ i : ι,
        ∃ Qi : Matrix.SymmFrobenius (BoundedDegreeIndex σ (d - polyHalfDegree (g i))),
          Qi ∈ ProperCone.psdCone _ ∧ gramPoly Qi.toMatrix = s i :=
      fun i ↦ isSOS_iff_exists_psdGramMatrix_bridge.mp (hs i)
    choose Q hQ hQeq using hQi
    exact ⟨Q₀, Q, hQ₀, hQ, by simp [hQeq]⟩
  · rintro ⟨Q₀, Q, hQ₀, hQ, rfl⟩
    exact ⟨gramPoly Q₀.toMatrix, fun i ↦ gramPoly (Q i).toMatrix,
      isSOS_iff_exists_psdGramMatrix_bridge.mpr ⟨Q₀, hQ₀, rfl⟩,
      fun i ↦ isSOS_iff_exists_psdGramMatrix_bridge.mpr ⟨Q i, hQ i, rfl⟩, rfl⟩

/-- Exact Frobenius pairing between a Putinar Gram decomposition and the moment/localizing
matrices of a Riesz functional `L`. -/
theorem riesz_putinarGram_eq_sum_inner {σ ι : Type*} [Fintype σ] [Fintype ι]
    (d : ℕ) (g : ι → MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (Q₀ : Matrix.SymmFrobenius (BoundedDegreeIndex σ d))
    (Q : ∀ i : ι, Matrix.SymmFrobenius (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))) :
    L (gramPoly Q₀.toMatrix + ∑ i : ι, g i * gramPoly (Q i).toMatrix) =
      inner ℝ Q₀ (momentSymm d L) +
      ∑ i : ι, inner ℝ (Q i) (localizingSymm (d - polyHalfDegree (g i)) (g i) L) := by
  rw [map_add, map_sum, riesz_gramPoly_eq_inner_momentSymm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact riesz_mul_gramPoly_eq_inner_localizingSymm (g i) L (Q i)

/-- **Soundness of Putinar and Schmüdgen Weighted-SOS Certificates with PSD Localizing
Moment-Matrix Duality**:
1. Any fixed-index truncated Putinar certificate (`IsTruncatedPutinarCert`) certifies both
   pointwise nonnegativity on `basicClosedSet (Set.range g)` and nonnegativity `0 ≤ L f` under
   every Riesz functional whose moment and localizing matrices lie in `ProperCone.psdCone`.
   (For the degree-guarded variant excluding `d < polyHalfDegree (g i)`, see
   `isStrictTruncatedPutinarCert_sound`.)
2. Any quadratic-module (Putinar) certificate `f ∈ quadraticModuleClosure (Set.range g)` is
   nonnegative on `basicClosedSet (Set.range g)`.
3. Any preordering (Schmüdgen) certificate `f ∈ preorderingClosure (Set.range g)` is
   nonnegative on `basicClosedSet (Set.range g)`. -/
theorem sosCertificate_implies_semialgebraicNonneg {σ ι : Type*} [Fintype σ] [Fintype ι]
    (d : ℕ) (g : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    (IsTruncatedPutinarCert d g f →
      (∀ x ∈ basicClosedSet (Set.range g), 0 ≤ eval x f) ∧
      (∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
        momentSymm d L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) →
        (∀ i : ι, localizingSymm (d - polyHalfDegree (g i)) (g i) L ∈
          ProperCone.psdCone (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))) →
        0 ≤ L f)) ∧
    (f ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) →
      ∀ x ∈ basicClosedSet (Set.range g), 0 ≤ eval x f) ∧
    (f ∈ Subsemiring.preorderingClosure (Set.range g) →
      ∀ x ∈ basicClosedSet (Set.range g), 0 ≤ eval x f) := by
  have hqm_sound : f ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) →
      ∀ x ∈ basicClosedSet (Set.range g), 0 ≤ eval x f := by
    intro hf x hx
    rw [← basicClosedSet_quadraticModuleClosure (Set.range g)] at hx
    exact (mem_basicClosedSet_iff.mp hx) f hf
  have hpre_sound : f ∈ Subsemiring.preorderingClosure (Set.range g) →
      ∀ x ∈ basicClosedSet (Set.range g), 0 ≤ eval x f := by
    intro hf x hx
    rw [← basicClosedSet_preorderingClosure (Set.range g)] at hx
    exact (mem_basicClosedSet_iff.mp hx) f hf
  refine ⟨fun hcert ↦ ⟨hqm_sound hcert.mem_quadraticModuleClosure, fun L hM hloc ↦ ?_⟩,
    hqm_sound, hpre_sound⟩
  obtain ⟨Q₀, Q, hQ₀, hQ, rfl⟩ := isTruncatedPutinarCert_iff_exists_psdGram.mp hcert
  rw [riesz_putinarGram_eq_sum_inner]
  refine add_nonneg (ProperCone.inner_nonneg_of_mem_psdCone hQ₀ hM) ?_
  exact Finset.sum_nonneg fun i _ ↦ ProperCone.inner_nonneg_of_mem_psdCone (hQ i) (hloc i)

/-- Canonical degree-`2d` strict truncated Putinar weighted-SOS certificate for `f` with respect to
constraints `g`: there exists a finite active subset `I : Finset ι` of constraints satisfying
`polyHalfDegree (g i) ≤ d`, together with `s₀ ∈ Σ_d` and `s i ∈ Σ_{d - polyHalfDegree (g i)}`
for `i ∈ I`, such that `f = s₀ + ∑ i ∈ I, g i * s i`.

Unlike `IsTruncatedPutinarCert`, this guards against `ℕ` truncated subtraction underflow when
`d < polyHalfDegree (g i)`, preventing high-degree constraints from entering with nonzero
constant multipliers. -/
@[expose] def IsStrictTruncatedPutinarCert {σ ι : Type*} (d : ℕ)
    (g : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) : Prop :=
  ∃ (I : Finset ι) (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ),
    (∀ i ∈ I, polyHalfDegree (g i) ≤ d) ∧
    IsBoundedDegreeSOS d s₀ ∧
    (∀ i ∈ I, IsBoundedDegreeSOS (d - polyHalfDegree (g i)) (s i)) ∧
    f = s₀ + ∑ i ∈ I, g i * s i

lemma isStrictTruncatedPutinarCert_iff {σ ι : Type*} {d : ℕ}
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} :
    IsStrictTruncatedPutinarCert d g f ↔
      ∃ (I : Finset ι) (s₀ : MvPolynomial σ ℝ) (s : ι → MvPolynomial σ ℝ),
        (∀ i ∈ I, polyHalfDegree (g i) ≤ d) ∧
        IsBoundedDegreeSOS d s₀ ∧
        (∀ i ∈ I, IsBoundedDegreeSOS (d - polyHalfDegree (g i)) (s i)) ∧
        f = s₀ + ∑ i ∈ I, g i * s i := .rfl

/-- Degree monotonicity of strict truncated Putinar certificates. -/
theorem IsStrictTruncatedPutinarCert.mono {σ ι : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} (hf : IsStrictTruncatedPutinarCert d₁ g f) :
    IsStrictTruncatedPutinarCert d₂ g f := by
  obtain ⟨I, s₀, s, hI, hs₀, hs, rfl⟩ := hf
  exact ⟨I, s₀, s, fun i hi ↦ (hI i hi).trans hd, hs₀.mono hd,
    fun i hi ↦ (hs i hi).mono (Nat.sub_le_sub_right hd _), rfl⟩

/-- Every strict truncated Putinar certificate lies in `AddSubmonoid.quadraticModuleClosure`. -/
theorem IsStrictTruncatedPutinarCert.mem_quadraticModuleClosure {σ ι : Type*} {d : ℕ}
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} (hf : IsStrictTruncatedPutinarCert d g f) :
    f ∈ AddSubmonoid.quadraticModuleClosure (Set.range g) := by
  obtain ⟨I, s₀, s, _, hs₀, hs, rfl⟩ := hf
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure (Set.range g)
  refine (AddSubmonoid.quadraticModuleClosure (Set.range g)).add_mem
    (hqm.mem_of_isSumSq hs₀.isSumSq) ?_
  refine (AddSubmonoid.quadraticModuleClosure (Set.range g)).sum_mem fun i hi ↦ ?_
  rw [mul_comm]
  exact hqm.isSumSq_mul_mem (hs i hi).isSumSq
    (AddSubmonoid.subset_quadraticModuleClosure (Set.range g) ⟨i, rfl⟩)

/-- When every constraint satisfies `polyHalfDegree (g i) ≤ d`, any fixed-index
`IsTruncatedPutinarCert` is a strict degree-`2d` Putinar certificate. -/
theorem IsTruncatedPutinarCert.toStrict {σ ι : Type*} [Fintype ι] {d : ℕ}
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hdeg : ∀ i : ι, polyHalfDegree (g i) ≤ d) (hf : IsTruncatedPutinarCert d g f) :
    IsStrictTruncatedPutinarCert d g f := by
  obtain ⟨s₀, s, hs₀, hs, rfl⟩ := hf
  exact ⟨Finset.univ, s₀, s, fun i _ ↦ hdeg i, hs₀, fun i _ ↦ hs i, rfl⟩

/-- When every constraint satisfies `d < polyHalfDegree (g i)`, no constraint can enter a strict
degree-`2d` Putinar certificate, so `IsStrictTruncatedPutinarCert d g f` reduces to
`IsBoundedDegreeSOS d f`. -/
theorem isStrictTruncatedPutinarCert_iff_isBoundedDegreeSOS_of_lt {σ ι : Type*} {d : ℕ}
    {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hdeg : ∀ i : ι, d < polyHalfDegree (g i)) :
    IsStrictTruncatedPutinarCert d g f ↔ IsBoundedDegreeSOS d f := by
  constructor
  · rintro ⟨I, s₀, s, hI, hs₀, _, rfl⟩
    have hsum : (∑ i ∈ I, g i * s i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ False.elim ((not_le_of_gt (hdeg i)) (hI i hi))
    rw [hsum, add_zero]
    exact hs₀
  · intro hf
    exact ⟨∅, f, 0, by simp, hf, by simp, by simp⟩

/-- **Gram-Matrix SDP Characterization of Strict Truncated Putinar Certificates**:
`IsStrictTruncatedPutinarCert d g f` holds iff `f` is represented by a PSD Gram matrix
`Q₀ ∈ ProperCone.psdCone _` and PSD multiplier Gram matrices `Q i ∈ ProperCone.psdCone _` over
a finite active constraint set `I` with `∀ i ∈ I, polyHalfDegree (g i) ≤ d`. -/
theorem isStrictTruncatedPutinarCert_iff_exists_psdGram {σ ι : Type*} [Fintype σ]
    {d : ℕ} {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ} :
    IsStrictTruncatedPutinarCert d g f ↔
      ∃ (I : Finset ι)
        (Q₀ : Matrix.SymmFrobenius (BoundedDegreeIndex σ d))
        (Q : ∀ i : ι, Matrix.SymmFrobenius (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))),
        (∀ i ∈ I, polyHalfDegree (g i) ≤ d) ∧
        Q₀ ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ∧
        (∀ i ∈ I,
          Q i ∈ ProperCone.psdCone (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))) ∧
        f = gramPoly Q₀.toMatrix + ∑ i ∈ I, g i * gramPoly (Q i).toMatrix := by
  constructor
  · rintro ⟨I, s₀, s, hI, hs₀, hs, rfl⟩
    obtain ⟨Q₀, hQ₀, rfl⟩ := isSOS_iff_exists_psdGramMatrix_bridge.mp hs₀
    have hQi : ∀ i : ι,
        ∃ Qi : Matrix.SymmFrobenius (BoundedDegreeIndex σ (d - polyHalfDegree (g i))),
          i ∈ I → Qi ∈ ProperCone.psdCone _ ∧ gramPoly Qi.toMatrix = s i := by
      intro i
      by_cases hi : i ∈ I
      · obtain ⟨Qi, hQi, heq⟩ := isSOS_iff_exists_psdGramMatrix_bridge.mp (hs i hi)
        exact ⟨Qi, fun _ ↦ ⟨hQi, heq⟩⟩
      · exact ⟨0, fun h ↦ absurd h hi⟩
    choose Q hQ using hQi
    refine ⟨I, Q₀, Q, hI, hQ₀, fun i hi ↦ (hQ i hi).1, ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(hQ i hi).2]
  · rintro ⟨I, Q₀, Q, hI, hQ₀, hQ, rfl⟩
    exact ⟨I, gramPoly Q₀.toMatrix, fun i ↦ gramPoly (Q i).toMatrix, hI,
      isSOS_iff_exists_psdGramMatrix_bridge.mpr ⟨Q₀, hQ₀, rfl⟩,
      fun i hi ↦ isSOS_iff_exists_psdGramMatrix_bridge.mpr ⟨Q i, hQ i hi, rfl⟩, rfl⟩

/-- Exact Frobenius pairing between a strict Putinar Gram decomposition over an active constraint
set `I` and the moment/localizing matrices of a Riesz functional `L`. -/
theorem riesz_strictPutinarGram_eq_sum_inner {σ ι : Type*} [Fintype σ]
    (d : ℕ) (I : Finset ι) (g : ι → MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (Q₀ : Matrix.SymmFrobenius (BoundedDegreeIndex σ d))
    (Q : ∀ i : ι, Matrix.SymmFrobenius (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))) :
    L (gramPoly Q₀.toMatrix + ∑ i ∈ I, g i * gramPoly (Q i).toMatrix) =
      inner ℝ Q₀ (momentSymm d L) +
      ∑ i ∈ I, inner ℝ (Q i) (localizingSymm (d - polyHalfDegree (g i)) (g i) L) := by
  rw [map_add, map_sum, riesz_gramPoly_eq_inner_momentSymm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact riesz_mul_gramPoly_eq_inner_localizingSymm (g i) L (Q i)

/-- **Soundness and Localizing Moment-Matrix Duality for Strict Truncated Putinar Certificates**:
any strict degree-`2d` Putinar certificate certifies both pointwise nonnegativity on
`basicClosedSet (Set.range g)` and nonnegativity `0 ≤ L f` under every Riesz functional `L` whose
order-`d` moment matrix and degree-eligible (`polyHalfDegree (g i) ≤ d`) localizing matrices lie
in `ProperCone.psdCone`. -/
theorem isStrictTruncatedPutinarCert_sound {σ ι : Type*} [Fintype σ]
    {d : ℕ} {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hcert : IsStrictTruncatedPutinarCert d g f) :
    (∀ x ∈ basicClosedSet (Set.range g), 0 ≤ eval x f) ∧
    (∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      momentSymm d L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) →
      (∀ i : ι, polyHalfDegree (g i) ≤ d →
        localizingSymm (d - polyHalfDegree (g i)) (g i) L ∈
          ProperCone.psdCone (BoundedDegreeIndex σ (d - polyHalfDegree (g i)))) →
      0 ≤ L f) := by
  refine ⟨fun x hx ↦ ?_, fun L hM hloc ↦ ?_⟩
  · rw [← basicClosedSet_quadraticModuleClosure (Set.range g)] at hx
    exact (mem_basicClosedSet_iff.mp hx) f hcert.mem_quadraticModuleClosure
  · obtain ⟨I, Q₀, Q, hI, hQ₀, hQ, rfl⟩ :=
      isStrictTruncatedPutinarCert_iff_exists_psdGram.mp hcert
    rw [riesz_strictPutinarGram_eq_sum_inner]
    refine add_nonneg (ProperCone.inner_nonneg_of_mem_psdCone hQ₀ hM) ?_
    exact Finset.sum_nonneg fun i hi ↦
      ProperCone.inner_nonneg_of_mem_psdCone (hQ i hi) (hloc i (hI i hi))

/-- **Putinar Positivstellensatz Bridge**: on an Archimedean quadratic module generated by `G`,
every strictly positive polynomial on `basicClosedSet G` admits a Putinar certificate in
`AddSubmonoid.quadraticModuleClosure G`. -/
theorem putinar_positivstellensatz_bridge {σ : Type*} [Finite σ] {G : Set (MvPolynomial σ ℝ)}
    (harch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule)
    {f : MvPolynomial σ ℝ} (hf : ∀ x ∈ basicClosedSet G, 0 < eval x f) :
    f ∈ AddSubmonoid.quadraticModuleClosure G :=
  mem_of_forall_eval_pos_of_isArchimedeanQuadraticModule harch <| by
    simpa [basicClosedSet_quadraticModuleClosure] using hf

/-- **Schmüdgen Positivstellensatz Bridge**: for a finite family `G` with compact
`basicClosedSet G`, every strictly positive polynomial on `basicClosedSet G` belongs to
`Subsemiring.preorderingClosure G`. -/
theorem schmudgen_positivstellensatz_bridge {σ : Type*} [Finite σ] {G : Set (MvPolynomial σ ℝ)}
    (hG : G.Finite) (hK : IsCompact (basicClosedSet G))
    {f : MvPolynomial σ ℝ} (hf : ∀ x ∈ basicClosedSet G, 0 < eval x f) :
    f ∈ Subsemiring.preorderingClosure G :=
  mem_preorderingClosure_of_isCompact_of_forall_eval_pos hG hK hf

end PutinarSchmudgenCertificates

/-! ### 3. Ball-constraint characterization of Archimedean quadratic modules -/

section ArchimedeanBallCriterion

/-- **Ball-Constraint Characterization of Archimedean Quadratic Modules**:
for a finite variable set `σ` and a quadratic module `M ⊆ ℝ[X]`, `M` is Archimedean if and only
if it contains a Euclidean ball polynomial `R² - ∑ i, Xᵢ²` for some `R ≥ 0`. -/
theorem quadraticModule_archimedean_ball_criterion {σ : Type*} [Fintype σ]
    {M : AddSubmonoid (MvPolynomial σ ℝ)} (hM : M.IsQuadraticModule) :
    M.IsArchimedeanQuadraticModule ↔
      ∃ R : ℝ, 0 ≤ R ∧ C (R ^ 2) - ∑ i : σ, X i ^ 2 ∈ M := by
  rw [AddSubmonoid.isArchimedeanQuadraticModule_iff_sum_X_sq]
  constructor
  · rintro ⟨_, N, hN⟩
    refine ⟨Real.sqrt (N : ℝ), Real.sqrt_nonneg _, ?_⟩
    rw [Real.sq_sqrt (Nat.cast_nonneg N), map_natCast]
    exact hN
  · rintro ⟨R, _, hR⟩
    refine ⟨hM, ?_⟩
    obtain ⟨N, hRN⟩ := exists_nat_ge (R ^ 2)
    refine ⟨N, ?_⟩
    have hdiff : 0 ≤ (N : ℝ) - R ^ 2 := sub_nonneg.mpr hRN
    have hconst : (C ((N : ℝ) - R ^ 2) : MvPolynomial σ ℝ) ∈ M := by
      have hsq : (C ((N : ℝ) - R ^ 2) : MvPolynomial σ ℝ) =
          (C (Real.sqrt ((N : ℝ) - R ^ 2)) : MvPolynomial σ ℝ) ^ 2 := by
        rw [← map_pow, Real.sq_sqrt hdiff]
      rw [hsq]
      exact hM.sq_mem _
    have hsum : C ((N : ℝ) - R ^ 2) + (C (R ^ 2) - ∑ i : σ, X i ^ 2) ∈ M :=
      M.add_mem hconst hR
    have heq : C ((N : ℝ) - R ^ 2) + (C (R ^ 2) - ∑ i : σ, X i ^ 2) =
        (N : MvPolynomial σ ℝ) - ∑ i : σ, X i ^ 2 := by
      rw [map_sub, map_natCast]
      ring
    rwa [heq] at hsum

/-- Including a ball constraint `R² - ∑ i, Xᵢ² ∈ G` ensures that the generated quadratic module is
Archimedean, `basicClosedSet G` is compact, and every feasible point satisfies `∑ i, xᵢ² ≤ R²`. -/
theorem isArchimedean_quadraticModuleClosure_of_ball_constraint {σ : Type*} [Fintype σ]
    {G : Set (MvPolynomial σ ℝ)} {R : ℝ} (hball : C (R ^ 2) - ∑ i : σ, X i ^ 2 ∈ G) :
    (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule ∧
    IsCompact (basicClosedSet G) ∧
    ∀ x ∈ basicClosedSet G, ∑ i : σ, x i ^ 2 ≤ R ^ 2 := by
  have hqm := AddSubmonoid.isQuadraticModule_quadraticModuleClosure G
  have hRmem : C (|R| ^ 2) - ∑ i : σ, X i ^ 2 ∈ AddSubmonoid.quadraticModuleClosure G := by
    rw [sq_abs]
    exact AddSubmonoid.subset_quadraticModuleClosure G hball
  have harch : (AddSubmonoid.quadraticModuleClosure G).IsArchimedeanQuadraticModule :=
    (quadraticModule_archimedean_ball_criterion hqm).mpr ⟨|R|, abs_nonneg R, hRmem⟩
  have hcomp : IsCompact (basicClosedSet G) := by
    rw [← basicClosedSet_quadraticModuleClosure G]
    exact harch.isCompact_basicClosedSet
  refine ⟨harch, hcomp, fun x hx ↦ ?_⟩
  have hnonneg : 0 ≤ eval x (C (R ^ 2) - ∑ i : σ, X i ^ 2) :=
    (mem_basicClosedSet_iff.mp hx) _ hball
  simp only [map_sub, eval_C, map_sum, map_pow, eval_X, sub_nonneg] at hnonneg
  exact hnonneg

/-- Compactness of `basicClosedSet G` is equivalent to the preordering `preorderingClosure G`
being Archimedean, whereas for the quadratic module `quadraticModuleClosure G` compactness alone
is strictly weaker (witnessed by `hyperbolaSectorSet`). -/
theorem compact_iff_preordering_archimedean_and_hyperbola_gap :
    (∀ {σ : Type*} [Finite σ] {G : Set (MvPolynomial σ ℝ)}, G.Finite →
      (IsCompact (basicClosedSet G) ↔
        (Subsemiring.preorderingClosure G).toAddSubmonoid.IsArchimedeanQuadraticModule)) ∧
    ((basicClosedSet hyperbolaSectorSet).Nonempty ∧
      IsCompact (basicClosedSet hyperbolaSectorSet) ∧
      ¬ (AddSubmonoid.quadraticModuleClosure hyperbolaSectorSet).IsArchimedeanQuadraticModule) := by
  refine ⟨fun hG ↦ isCompact_basicClosedSet_iff_isArchimedeanQuadraticModule_preorderingClosure hG,
    ?_⟩
  rcases isCompact_and_not_isArchimedeanQuadraticModule_hyperbolaSectorSet with
    ⟨hne, hcomp, hnotArch, _⟩
  exact ⟨hne, hcomp, hnotArch⟩

end ArchimedeanBallCriterion

/-! ### 4. Univariate sum of two squares and Markov–Lukács interval bridge -/

section UnivariateMarkovLukacs

/-- Every real univariate polynomial is globally nonnegative iff it is a sum of squares
(equivalently, a sum of two squares). -/
theorem univariate_nonneg_iff_isSumSq (p : Polynomial ℝ) :
    (∀ t : ℝ, 0 ≤ p.eval t) ↔ IsSumSq p := by
  constructor
  · intro hp
    obtain ⟨u, v, _, _, rfl⟩ := Polynomial.eval_nonneg_iff_exists_sq_add_sq.mp hp
    rw [sq, sq]
    exact IsSumSq.add (IsSumSq.mul_self u) (IsSumSq.mul_self v)
  · intro hp t
    induction hp with
    | zero => simp
    | sq_add a _ ih =>
      simp only [Polynomial.eval_add, Polynomial.eval_mul]
      exact add_nonneg (mul_self_nonneg _) ih

/-- **Univariate Nonnegativity = Sum of Two Squares and Markov–Lukács Interval Theorem**:
1. A univariate polynomial `p ∈ ℝ[X]` satisfies `p(t) ≥ 0` on all of `ℝ` iff `p = u² + v²` with
   `2 deg(u), 2 deg(v) ≤ deg(p)`.
2. For `a < b`, `p` has `deg(p) ≤ 2(m+1)` and `p ≥ 0` on `[a, b]` iff
   `p = (u₀² + v₀²) + (X - a)(b - X)(u₁² + v₁²)` with `deg(u₀), deg(v₀) ≤ m + 1` and
   `deg(u₁), deg(v₁) ≤ m`.
3. For `a < b`, `p` has `deg(p) ≤ 2k + 1` and `p ≥ 0` on `[a, b]` iff
   `p = (X - a)(u₀² + v₀²) + (b - X)(u₁² + v₁²)` with `deg(u₀), deg(v₀), deg(u₁), deg(v₁) ≤ k`. -/
theorem univariate_nonneg_iff_sos_markovLukacs {a b : ℝ} (hab : a < b) :
    (∀ p : Polynomial ℝ,
      (∀ t : ℝ, 0 ≤ p.eval t) ↔
        ∃ u v : Polynomial ℝ,
          2 * u.natDegree ≤ p.natDegree ∧ 2 * v.natDegree ≤ p.natDegree ∧
          p = u ^ 2 + v ^ 2) ∧
    (∀ (m : ℕ) (p : Polynomial ℝ),
      (p.natDegree ≤ 2 * (m + 1) ∧ ∀ t ∈ Set.Icc a b, 0 ≤ p.eval t) ↔
        ∃ u₀ v₀ u₁ v₁ : Polynomial ℝ,
          u₀.natDegree ≤ m + 1 ∧ v₀.natDegree ≤ m + 1 ∧
          u₁.natDegree ≤ m ∧ v₁.natDegree ≤ m ∧
          p = (u₀ ^ 2 + v₀ ^ 2) +
            (Polynomial.X - Polynomial.C a) * (Polynomial.C b - Polynomial.X) *
              (u₁ ^ 2 + v₁ ^ 2)) ∧
    (∀ (k : ℕ) (p : Polynomial ℝ),
      (p.natDegree ≤ 2 * k + 1 ∧ ∀ t ∈ Set.Icc a b, 0 ≤ p.eval t) ↔
        ∃ u₀ v₀ u₁ v₁ : Polynomial ℝ,
          u₀.natDegree ≤ k ∧ v₀.natDegree ≤ k ∧
          u₁.natDegree ≤ k ∧ v₁.natDegree ≤ k ∧
          p = (Polynomial.X - Polynomial.C a) * (u₀ ^ 2 + v₀ ^ 2) +
            (Polynomial.C b - Polynomial.X) * (u₁ ^ 2 + v₁ ^ 2)) :=
  ⟨fun _ ↦ Polynomial.eval_nonneg_iff_exists_sq_add_sq,
   fun _ _ ↦ exists_even_four_sq_interval_iff hab,
   fun _ _ ↦ exists_odd_four_sq_interval_iff hab⟩

/-- Putinar interval decomposition on `[a, b]` (`a < b`): `p ≥ 0` on `[a, b]` iff
`p = s₀ + (X - a)(b - X) s₁` with `IsSumSq s₀` and `IsSumSq s₁`. -/
theorem univariate_nonneg_Icc_iff_putinar_isSumSq {a b : ℝ} (hab : a < b) (p : Polynomial ℝ) :
    (∀ t ∈ Set.Icc a b, 0 ≤ p.eval t) ↔
      ∃ s₀ s₁ : Polynomial ℝ, IsSumSq s₀ ∧ IsSumSq s₁ ∧
        p = s₀ + (Polynomial.X - Polynomial.C a) * (Polynomial.C b - Polynomial.X) * s₁ := by
  rw [exists_putinar_decomp_Icc_iff hab]
  constructor
  · rintro ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    exact ⟨s₀, s₁, (univariate_nonneg_iff_isSumSq s₀).mp hs₀,
      (univariate_nonneg_iff_isSumSq s₁).mp hs₁, rfl⟩
  · rintro ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    exact ⟨s₀, s₁, (univariate_nonneg_iff_isSumSq s₀).mpr hs₀,
      (univariate_nonneg_iff_isSumSq s₁).mpr hs₁, rfl⟩

end UnivariateMarkovLukacs

/-! ### 5. Motzkin's degree-6 nonnegative non-SOS counterexample and witnesses -/

section MotzkinAndWitnesses

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (totalDegree_add p (-q)).trans (max_le_max_left _ ?_)
  rw [show (-q : MvPolynomial σ ℝ) = C (-1) * q by simp]
  exact (totalDegree_mul (C (-1)) q).trans (by rw [totalDegree_C]; simp)

/-- The exact total degree of Motzkin's polynomial `1 + X₀⁴ X₁² + X₀² X₁⁴ - 3 X₀² X₁²` is `6`. -/
theorem motzkinPoly_totalDegree_eq_six : motzkinPoly.totalDegree = 6 := by
  have hle : motzkinPoly.totalDegree ≤ 6 := by
    rw [motzkinPoly_def]
    have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
    have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
    have hd1 : ((1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 6 := by simp
    have hd2 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 2).totalDegree ≤ 6 := by
      calc ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 2).totalDegree
          ≤ (X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℝ).totalDegree +
              (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
        _ ≤ 4 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree +
              2 * (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
              Nat.add_le_add (totalDegree_pow _ 4) (totalDegree_pow _ 2)
        _ ≤ 6 := by omega
    have hd3 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 4).totalDegree ≤ 6 := by
      calc ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 4).totalDegree
          ≤ (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree +
              (X (1 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
        _ ≤ 2 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree +
              4 * (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree :=
              Nat.add_le_add (totalDegree_pow _ 2) (totalDegree_pow _ 4)
        _ ≤ 6 := by omega
    have hd4 : (3 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 2).totalDegree ≤ 6 := by
      calc (3 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 2).totalDegree
          ≤ (3 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2).totalDegree +
              (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree := totalDegree_mul _ _
        _ ≤ ((C (3 : ℝ) : MvPolynomial (Fin 2) ℝ).totalDegree +
              (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree) +
              (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ).totalDegree := by
              rw [show (3 : MvPolynomial (Fin 2) ℝ) = C (3 : ℝ) from rfl]
              exact Nat.add_le_add_right (totalDegree_mul _ _) _
        _ ≤ (0 + 2 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree) +
              2 * (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree := by
              rw [totalDegree_C]
              exact Nat.add_le_add (Nat.add_le_add_left (totalDegree_pow _ 2) 0)
                (totalDegree_pow _ 2)
        _ ≤ 6 := by omega
    exact (totalDegree_sub_le _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le hd1 hd2)) hd3)) hd4)
  have hge : 6 ≤ motzkinPoly.totalDegree := by
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 4 + Finsupp.single 1 2
    have hcoeff : motzkinPoly.coeff α = 1 := by
      have hterm1 : (1 : MvPolynomial (Fin 2) ℝ).coeff α = 0 := by
        rw [MvPolynomial.coeff_one]
        have hne : (0 : Fin 2 →₀ ℕ) ≠ α := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
          simp [α] at this
        simp [hne]
      have hterm2 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 4 * X 1 ^ 2).coeff α = 1 := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
        simp [α]
      have hterm3 : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 4).coeff α = 0 := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 4 ≠ α := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
          simp [α] at this
        simp [hne]
      have hterm4 : (3 * (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 * X 1 ^ 2).coeff α = 0 := by
        rw [show (3 : MvPolynomial (Fin 2) ℝ) = C (3 : ℝ) from rfl, mul_assoc,
          X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul, C_mul_monomial,
          mul_one, coeff_monomial]
        have hne : Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 2 ≠ α := fun h ↦ by
          have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
          simp [α] at this
        simp [hne]
      simp only [motzkinPoly_def, sub_eq_add_neg, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_neg, Finsupp.add_apply, Finsupp.neg_apply]
      rw [hterm1, hterm2, hterm3, hterm4]
      norm_num
    have hmem : α ∈ motzkinPoly.support := by
      rw [mem_support_iff, hcoeff]; norm_num
    have hdeg : α.sum (fun _ e ↦ e) = 6 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      simp [α]
    rw [← hdeg]
    exact le_totalDegree hmem
  exact le_antisymm hle hge

/-- **Motzkin's Degree-6 Nonnegative Non-SOS Counterexample**:
`motzkinPoly = 1 + X₀⁴ X₁² + X₀² X₁⁴ - 3 X₀² X₁²` has total degree `6`, is globally nonnegative
on `ℝ²` (vanishing at `(1, 1)`), is NOT a sum of squares, and admits NO PSD Gram matrix
representation in `ProperCone.psdCone (BoundedDegreeIndex (Fin 2) d)` at any degree `d`. -/
theorem motzkinPoly_degree6_nonneg_not_sos :
    motzkinPoly.totalDegree = 6 ∧
    (∀ x : Fin 2 → ℝ, 0 ≤ eval x motzkinPoly) ∧
    eval ![1, 1] motzkinPoly = 0 ∧
    ¬ IsSumSq motzkinPoly ∧
    (∀ d : ℕ, ¬ ∃ Q ∈ ProperCone.psdCone (BoundedDegreeIndex (Fin 2) d),
      gramPoly Q.toMatrix = motzkinPoly) := by
  refine ⟨motzkinPoly_totalDegree_eq_six, eval_motzkinPoly_nonneg, ?_, not_isSumSq_motzkinPoly, ?_⟩
  · rw [eval_motzkinPoly]; norm_num
  · intro d hQ
    exact not_isSumSq_motzkinPoly (isSOS_iff_exists_psdGramMatrix_bridge.mpr hQ).isSumSq

/-- Although Motzkin's polynomial is not a global sum of squares, adding any strictly positive
constant `ε > 0` places `motzkinPoly + C ε` inside the Putinar quadratic module of every closed
Euclidean ball `R² - X₀² - X₁² ≥ 0`. -/
theorem motzkinPoly_add_pos_mem_ball_quadraticModule (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    motzkinPoly + C ε ∈
      AddSubmonoid.quadraticModuleClosure
        ({C (R ^ 2) - (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X 1 ^ 2} :
          Set (MvPolynomial (Fin 2) ℝ)) := by
  let gBall : MvPolynomial (Fin 2) ℝ :=
    C (R ^ 2) - ∑ i : Fin 2, (X i : MvPolynomial (Fin 2) ℝ) ^ 2
  have hgBall_eq : gBall = C (R ^ 2) - (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 - X 1 ^ 2 := by
    simp only [gBall, Fin.sum_univ_two]; ring
  have harch : (AddSubmonoid.quadraticModuleClosure {gBall}).IsArchimedeanQuadraticModule :=
    (isArchimedean_quadraticModuleClosure_of_ball_constraint
      (G := {gBall}) (R := R) (Set.mem_singleton gBall)).1
  rw [← hgBall_eq]
  refine putinar_positivstellensatz_bridge harch fun x _ ↦ ?_
  rw [map_add, eval_C]
  linarith [eval_motzkinPoly_nonneg x]

/-- Concrete non-vacuity witness for `IsTruncatedPutinarCert` and `isSemialgebraic_basicClosedSet`
on the closed unit disk `{x ∈ ℝ² | 1 - x₀² - x₁² ≥ 0}`. -/
theorem exists_unitDisk_putinarCert_and_semialgebraic :
    let g : Fin 1 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 1 - X 0 ^ 2 - X 1 ^ 2
    TauCeti.IsSemialgebraic (basicClosedSet (Set.range g)) ∧
    IsCompact (basicClosedSet (Set.range g)) ∧
    IsTruncatedPutinarCert 1 g (2 - X 0 ^ 2 - X 1 ^ 2) ∧
    ¬ IsTruncatedPutinarCert 1 g (-1 : MvPolynomial (Fin 2) ℝ) := by
  intro g
  have hball : C ((1 : ℝ) ^ 2) - ∑ i : Fin 2, (X i : MvPolynomial (Fin 2) ℝ) ^ 2 ∈
      Set.range g := by
    refine ⟨0, ?_⟩
    simp only [g, Fin.sum_univ_two, one_pow, map_one]; ring
  have hcomp : IsCompact (basicClosedSet (Set.range g)) :=
    (isArchimedean_quadraticModuleClosure_of_ball_constraint hball).2.1
  have hcert : IsTruncatedPutinarCert 1 g (2 - X 0 ^ 2 - X 1 ^ 2) := by
    refine ⟨1, fun _ ↦ 1, isBoundedDegreeSOS_one 1, fun _ ↦ isBoundedDegreeSOS_one _, ?_⟩
    simp only [g, Fin.sum_univ_one, mul_one]; ring
  have hnot : ¬ IsTruncatedPutinarCert 1 g (-1 : MvPolynomial (Fin 2) ℝ) := by
    intro h
    have hsound := (sosCertificate_implies_semialgebraicNonneg 1 g (-1)).1 h |>.1
    have h0mem : (0 : Fin 2 → ℝ) ∈ basicClosedSet (Set.range g) := by
      rw [mem_basicClosedSet_iff]
      rintro _ ⟨i, rfl⟩
      simp [g]
    have hnonneg := hsound 0 h0mem
    simp only [map_neg, map_one] at hnonneg
    norm_num at hnonneg
  exact ⟨isSemialgebraic_basicClosedSet_range g, hcomp, hcert, hnot⟩

end MotzkinAndWitnesses

end Geometry.RealAlgebraic.SOSInterop
