module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.Semipositive
public import PaperLib.AlgebraicGeometry.Positivity.AsymptoticCohomology

import TauCeti.AlgebraicGeometry.Cohomology.Spec

/-!
# Snapper–Kleiman Top Intersections and Chambert–Loir Measure Families

Defines `snapperIntersection` via alternating truncated Euler characteristics, `ChambertLoirFamily`,
`updateMetric`, `mongeAmpereMeasure`, `chambertLoirEnergy`, and `IsChambertLoirMeasureFamily` (with
exact special-fiber model-metric localization via `Scheme.Hom.fiberMultiplicity`), and proves
witnesses under standard Lean axioms on `Spec K` and `ℙ¹_K`.

## Main declarations

- `AlgebraicGeometry.snapperIntersection`, `snapperIntersection_projectiveLine_twistingSheaf`:
  Snapper–Kleiman top intersection number and its `ℙ¹` evaluation.
- `AlgebraicGeometry.ChambertLoirFamily`, `updateMetric`, `mongeAmpereMeasure`,
  `chambertLoirEnergy`, `IsChambertLoirMeasureFamily`: Chambert–Loir measure families,
  Monge–Ampère measures, and relative energy.
- `AlgebraicGeometry.chambertLoirEnergy_self`, `chambertLoirEnergy_symm`,
  `chambertLoirEnergy_algebraic_eq`: relative energy identities.
- `AlgebraicGeometry.unique_isChambertLoirMeasureFamily_spec_self`,
  `existsUnique_isChambertLoirMeasureFamily_spec_self_of_trivial`,
  `not_isChambertLoirMeasureFamily_zero_spec_self`,
  `not_isChambertLoirMeasureFamily_dirac_infinity_projectiveLine`: proved in Lean with standard
  axioms, base-case and
  sharpness witnesses.
-/

@[expose] public section

universe u

open CategoryTheory Filter MeasureTheory TopologicalSpace
open TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry.LineBundleClass (cohomologyFinrank_def)
open PaperLib.AlgebraicGeometry
open scoped Topology ENNReal NNReal

namespace AlgebraicGeometry

/-! ### Part 3: Snapper–Kleiman Top Intersection, Chambert–Loir Families, and Orthogonality -/

section SnapperIntersection

/-- The **Snapper–Kleiman top intersection number**
`L_1 · ⋯ · L_n = ∑_{S ⊆ {1,…,n}} (-1)^{|S|} χ_{\le n}(X, ∏_{i ∈ S} [L_i]^{-1}) ∈ ℤ`
defined canonically via truncated Euler characteristics (`LineBundleClass.eulerCharThrough`). -/
noncomputable def snapperIntersection (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (n : ℕ) (Ls : Fin n → InvertibleSheaf X) : ℤ :=
  ∑ S : Finset (Fin n),
    (-1 : ℤ) ^ S.card * LineBundleClass.eulerCharThrough K n
      (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹)

/-- Definitional formula for the Snapper–Kleiman top intersection number `snapperIntersection`. -/
theorem snapperIntersection_def (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    (n : ℕ) (Ls : Fin n → InvertibleSheaf X) :
    snapperIntersection K n Ls =
      ∑ S : Finset (Fin n),
        (-1 : ℤ) ^ S.card * LineBundleClass.eulerCharThrough K n
          (∏ i ∈ S, (LineBundleClass.mk (Ls i))⁻¹) := by rfl

/-- `snapperIntersection` is symmetric under permutations of the `n` invertible sheaves. -/
theorem snapperIntersection_perm (K : Type u) [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (Ls : Fin n → InvertibleSheaf X) :
    snapperIntersection K n (Ls ∘ σ) = snapperIntersection K n Ls := by
  simp only [snapperIntersection_def]
  let e : Finset (Fin n) ≃ Finset (Fin n) := Equiv.finsetCongr σ
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : (e S).card = S.card := Finset.card_map σ.toEmbedding
  have hprod : ∏ i ∈ e S, (LineBundleClass.mk (Ls i))⁻¹ =
      ∏ i ∈ S, (LineBundleClass.mk ((Ls ∘ σ) i))⁻¹ := by
    change ∏ i ∈ S.map σ.toEmbedding, _ = _
    rw [Finset.prod_map]; rfl
  rw [hcard, hprod]

/-- `snapperIntersection` depends only on the isomorphism classes of the `n` invertible sheaves. -/
theorem snapperIntersection_congr_iso (K : Type u) [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} {Ls Ls' : Fin n → InvertibleSheaf X}
    (e : ∀ i, Ls i ≅ Ls' i) :
    snapperIntersection K n Ls' = snapperIntersection K n Ls := by
  simp only [snapperIntersection_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [LineBundleClass.mk_eq_mk_iff.mpr
    ⟨(TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X).ι.mapIso (e i)⟩]

/-- Base case (under standard Lean axioms): on `Spec K` (`n = 0`), the empty Snapper–Kleiman top
intersection is `1`. -/
theorem snapperIntersection_zero_spec_self (K : Type u) [Field K]
    (Ls : Fin 0 → InvertibleSheaf (Spec (.of K))) :
    snapperIntersection K 0 Ls = 1 := by
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext S; simp [Finset.eq_empty_of_isEmpty]
  rw [snapperIntersection_def, huniv]
  simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty,
    LineBundleClass.eulerCharThrough_def, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    cohomologyFinrank_def]
  rw [← LineBundleClass.mk_trivial, LineBundleClass.lift_mk]
  have hfin : Module.finrank K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (Spec (.of K))).obj 0) = 1 := by
    rw [(TauCeti.AlgebraicGeometry.cohomologyZeroTrivialSpecLinearEquiv K (.of K)).finrank_eq,
      Module.finrank_self]
  exact_mod_cast hfin

/-- Under standard Lean axioms, dimension-1 witness: on `ℙ¹_k`, the Snapper–Kleiman top
intersection of `𝒪(n)` equals
`n` for every `n : ℤ`. -/
theorem snapperIntersection_projectiveLine_twistingSheaf (k : Type u) [Field k] (n : ℤ) :
    snapperIntersection k 1 (fun _ ↦
      (ObjectProperty.FullSubcategory.mk
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)) n)
        inferInstance :
        InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine k))) = n := by
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)
  let ℒ : ℤ → InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine k) := fun m ↦
    ObjectProperty.FullSubcategory.mk (Proj.twistingSheaf 𝒜 m) inferInstance
  have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {(0 : Fin 1)}} := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 1) ∈ S
    · right; ext i; rw [Subsingleton.elim i 0]; simp [h0]
    · left; ext i; rw [Subsingleton.elim i 0]; simp [h0]
  have hne : (∅ : Finset (Fin 1)) ≠ {(0 : Fin 1)} := by simp
  rw [snapperIntersection_def, huniv, Finset.sum_pair hne]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.prod_empty, Finset.card_singleton,
    pow_one, neg_one_mul, Finset.prod_singleton]
  have heuler : ∀ L : InvertibleSheaf (TauCeti.AlgebraicGeometry.projectiveLine k),
      LineBundleClass.eulerCharThrough k 1 (LineBundleClass.mk L) -
        LineBundleClass.eulerCharThrough k 1
          (1 : LineBundleClass (TauCeti.AlgebraicGeometry.projectiveLine k)) =
        L.eulerDegree k := by
    intro L
    rw [← LineBundleClass.mk_trivial, LineBundleClass.eulerCharThrough_def,
      LineBundleClass.eulerCharThrough_def, InvertibleSheaf.eulerDegree_eq_finrank_sub]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul, pow_one,
      neg_one_mul, cohomologyFinrank_def, LineBundleClass.lift_mk]
    ring
  have hinv_eq : (LineBundleClass.mk (ℒ n))⁻¹ = LineBundleClass.mk (ℒ (-n)) := by
    have h1 := (TauCeti.AlgebraicGeometry.projectiveLine.picardDegreeEquiv k).symm_apply_apply
      (Additive.ofMul (LineBundleClass.mk (ℒ n))⁻¹)
    simp only [TauCeti.AlgebraicGeometry.projectiveLine.picardDegreeEquiv_apply,
      toMul_ofMul] at h1
    have hdeg : LineBundleClass.eulerDegree k (LineBundleClass.mk (ℒ n))⁻¹ = -n := by
      have hneg := map_neg (TauCeti.AlgebraicGeometry.projectiveLine.picardDegreeEquiv k)
        (Additive.ofMul (LineBundleClass.mk (ℒ n)))
      simp only [TauCeti.AlgebraicGeometry.projectiveLine.picardDegreeEquiv_apply,
        toMul_neg, toMul_ofMul, LineBundleClass.eulerDegree_mk] at hneg
      rw [hneg, TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf k n]
    rw [hdeg, TauCeti.AlgebraicGeometry.projectiveLine.picardDegreeEquiv_symm_apply] at h1
    exact (congrArg Additive.toMul h1).symm
  rw [hinv_eq]
  have hsub := heuler (ℒ (-n))
  rw [TauCeti.AlgebraicGeometry.projectiveLine.eulerDegree_twistingSheaf k (-n)] at hsub
  linarith

end SnapperIntersection

section ChambertLoirBase

/-- A **Chambert–Loir measure family** assigns a finite positive Borel measure on `X^{\mathrm{an}}`
to every `n`-tuple of continuously metrized invertible sheaves `(L_i, m_i)`. -/
abbrev ChambertLoirFamily (K : Type u) [NormedField K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] (n : ℕ) :=
  (Ls : Fin n → InvertibleSheaf X) → (∀ i, ContinuousMetric K (Ls i)) →
    FiniteMeasure (X.BerkovichAnalytification K)

/-- Dependent update of a tuple of continuous metrics at coordinate `i`. -/
def updateMetric {K : Type u} [NormedField K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n : ℕ} {Ls : Fin n → InvertibleSheaf X} (ms : ∀ k, ContinuousMetric K (Ls k)) (i : Fin n)
    {L' : InvertibleSheaf X} (m' : ContinuousMetric K L') :
    ∀ k, ContinuousMetric K (Function.update Ls i L' k) :=
  fun k ↦ if h : k = i then (by subst h; rw [Function.update_self]; exact m')
    else (by rw [Function.update_of_ne h]; exact ms k)

/-- The **Monge–Ampère measure** `c_1(L, m)^{\wedge n}` attached to a Chambert–Loir family `μ`. -/
def mongeAmpereMeasure {K : Type u} [NormedField K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    {n : ℕ} (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    FiniteMeasure (X.BerkovichAnalytification K) :=
  μ (fun _ ↦ L) (fun _ ↦ m)

/-- Evaluation of `mongeAmpereMeasure` as the diagonal value of the Chambert–Loir family. -/
@[simp, grind =]
theorem mongeAmpereMeasure_apply {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X}
    (m : ContinuousMetric K L) :
    mongeAmpereMeasure μ m = μ (fun _ ↦ L) (fun _ ↦ m) := by rfl

/-- The **relative Chambert–Loir energy**
`E(L, m_1, m_2) = (n + 1)⁻¹ ∑_{j=0}^n ∫ (m_1.relPotential m_2) d(c_1(L, m_1)^j ∧
c_1(L, m_2)^{n-j})`. -/
noncomputable def chambertLoirEnergy {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X}
    (m₁ m₂ : ContinuousMetric K L) : ℝ :=
  ((n : ℝ) + 1)⁻¹ * ∑ j : Fin (n + 1),
    (μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous
      (m₁.relPotential m₂)

/-- Definitional formula for the relative Chambert–Loir energy `chambertLoirEnergy`. -/
theorem chambertLoirEnergy_def {K : Type u} [NormedField K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {n : ℕ} (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X}
    (m₁ m₂ : ContinuousMetric K L) :
    chambertLoirEnergy μ m₁ m₂ =
      ((n : ℝ) + 1)⁻¹ * ∑ j : Fin (n + 1),
        (μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous
          (m₁.relPotential m₂) := by rfl

end ChambertLoirBase

section ChambertLoirFamilies

variable (K : Type u) [NormedField K] [IsUltrametricDist K]

/-- Canonical characterization of a **valid Chambert–Loir measure family** in dimension `n`:
1. permutation invariance;
2. isomorphism invariance;
3. tensor-product coordinate additivity on continuous semipositive metrics;
4. Snapper–Kleiman total mass on continuous semipositive metrics;
5. constant-twist invariance on continuous semipositive metrics;
6. weak continuity on continuous semipositive metrics;
7. **special-fiber model-metric localization**: whenever `(ms i)` are algebraic semipositive model
   metrics induced by vertically nef models `(ℒs i)` on a proper flat model `(𝒳, j)` of `X`, the
   measure `μ Ls ms` is concentrated on Berkovich points whose reduction center is maximal in the
   special fiber `𝒳_s`, and assigns to the reduction fiber of every irreducible component `V` of
   `𝒳_s` exact mass `mult(V, 𝒳_s) · (ℒ_1|_V · ⋯ · ℒ_n|_V)` computed via `fiberMultiplicity` and
   `snapperIntersection`;
8. **Radon regularity**: for every continuous semipositive tuple `(ms i)`, the Borel measure
   `μ Ls ms` is `MeasureTheory.Measure.Regular` (ensuring Riesz–Markov–Kakutani uniqueness of weak
   limits on compact Hausdorff Berkovich spaces, even when non-metrizable). -/
def IsChambertLoirMeasureFamily {X : Scheme.{u}} [X.Over (Spec (.of K))] (n : ℕ)
    (μ : ChambertLoirFamily K X n) : Prop :=
  (∀ (σ : Equiv.Perm (Fin n)) (Ls : Fin n → InvertibleSheaf X)
      (ms : ∀ i, ContinuousMetric K (Ls i)),
      μ (Ls ∘ σ) (fun i ↦ ms (σ i)) = μ Ls ms) ∧
    (∀ (Ls Ls' : Fin n → InvertibleSheaf X) (e : ∀ i, Ls i ≅ Ls' i)
      (ms : ∀ i, ContinuousMetric K (Ls i)),
      μ Ls' (fun i ↦ (ms i).ofIso (e i)) = μ Ls ms) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)) (i : Fin n)
      {L' L'' : InvertibleSheaf X} (m' : ContinuousMetric K L') (m'' : ContinuousMetric K L''),
      (∀ k, IsContinuousSemipositive K (ms k)) →
      IsContinuousSemipositive K m' → IsContinuousSemipositive K m'' →
      μ (Function.update Ls i (L'.tensorProduct L''))
          (updateMetric ms i (m'.tensorProduct m'')) =
        μ (Function.update Ls i L') (updateMetric ms i m') +
          μ (Function.update Ls i L'') (updateMetric ms i m'')) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)),
      (∀ i, IsContinuousSemipositive K (ms i)) →
      ((μ Ls ms : Measure (X.BerkovichAnalytification K)).real Set.univ) =
        (snapperIntersection K n Ls : ℝ)) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)) (i : Fin n)
      (c : ℝ),
      (∀ k, IsContinuousSemipositive K (ms k)) →
      μ Ls (fun k ↦ if k = i then (ms k).twist (ContinuousMap.const _ c) else ms k) =
        μ Ls ms) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (seq : ∀ i, ℕ → ContinuousMetric K (Ls i))
      (ms : ∀ i, ContinuousMetric K (Ls i)),
      (∀ i j, IsContinuousSemipositive K (seq i j)) →
      (∀ i, IsContinuousSemipositive K (ms i)) →
      (∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0)) →
      ∀ f : BoundedContinuousFunction (X.BerkovichAnalytification K) ℝ≥0,
        Tendsto (fun j ↦ (μ Ls (fun i ↦ seq i j)).testAgainstNN f)
          atTop (𝓝 ((μ Ls ms).testAgainstNN f))) ∧
    (∀ (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
      (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
      (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i))
      (ℒs : Fin n → InvertibleSheaf 𝒳)
      (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i),
      (∀ i, IsVerticallyNefOver K 𝒳 (ℒs i)) →
      (∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) →
      ((μ Ls ms : Measure (X.BerkovichAnalytification K))
        {p | Maximal (fun z : 𝒳 ↦
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
            (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (reductionCenter h𝒳 p))
          (reductionCenter h𝒳 p)}ᶜ = 0) ∧
      (∀ (V : Scheme.{u})
        [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
        [IsIntegral V] (ι : V ⟶ 𝒳) [IsClosedImmersion ι],
        ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
          (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
            Spec.map (CommRingCat.ofHom
              (IsLocalRing.residue (NormedField.valuationSubring K))) →
        Maximal (fun z : 𝒳 ↦
          (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
            (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (ι (genericPoint V)))
          (ι (genericPoint V)) →
        ((μ Ls ms : Measure (X.BerkovichAnalytification K)).real
          {p | reductionCenter h𝒳 p = ι (genericPoint V)}) =
          (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
              (ι (genericPoint V)) : ℕ) : ℝ) *
            (snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K)) n
              (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) : ℝ))) ∧
    (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)),
      (∀ i, IsContinuousSemipositive K (ms i)) →
      (μ Ls ms : Measure (X.BerkovichAnalytification K)).Regular)

/-- Definitional equivalence expanding the eight axioms of `IsChambertLoirMeasureFamily`. -/
theorem isChambertLoirMeasureFamily_def {X : Scheme.{u}} [X.Over (Spec (.of K))] (n : ℕ)
    (μ : ChambertLoirFamily K X n) :
    IsChambertLoirMeasureFamily K n μ ↔
      (∀ (σ : Equiv.Perm (Fin n)) (Ls : Fin n → InvertibleSheaf X)
        (ms : ∀ i, ContinuousMetric K (Ls i)),
        μ (Ls ∘ σ) (fun i ↦ ms (σ i)) = μ Ls ms) ∧
      (∀ (Ls Ls' : Fin n → InvertibleSheaf X) (e : ∀ i, Ls i ≅ Ls' i)
        (ms : ∀ i, ContinuousMetric K (Ls i)),
        μ Ls' (fun i ↦ (ms i).ofIso (e i)) = μ Ls ms) ∧
      (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)) (i : Fin n)
        {L' L'' : InvertibleSheaf X} (m' : ContinuousMetric K L') (m'' : ContinuousMetric K L''),
        (∀ k, IsContinuousSemipositive K (ms k)) →
        IsContinuousSemipositive K m' → IsContinuousSemipositive K m'' →
        μ (Function.update Ls i (L'.tensorProduct L''))
            (updateMetric ms i (m'.tensorProduct m'')) =
          μ (Function.update Ls i L') (updateMetric ms i m') +
            μ (Function.update Ls i L'') (updateMetric ms i m'')) ∧
      (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)),
        (∀ i, IsContinuousSemipositive K (ms i)) →
        ((μ Ls ms : Measure (X.BerkovichAnalytification K)).real Set.univ) =
          (snapperIntersection K n Ls : ℝ)) ∧
      (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)) (i : Fin n)
        (c : ℝ),
        (∀ k, IsContinuousSemipositive K (ms k)) →
        μ Ls (fun k ↦ if k = i then (ms k).twist (ContinuousMap.const _ c) else ms k) =
          μ Ls ms) ∧
      (∀ (Ls : Fin n → InvertibleSheaf X) (seq : ∀ i, ℕ → ContinuousMetric K (Ls i))
        (ms : ∀ i, ContinuousMetric K (Ls i)),
        (∀ i j, IsContinuousSemipositive K (seq i j)) →
        (∀ i, IsContinuousSemipositive K (ms i)) →
        (∀ i, Tendsto (fun j ↦ (seq i j).metricDist (ms i)) atTop (𝓝 0)) →
        ∀ f : BoundedContinuousFunction (X.BerkovichAnalytification K) ℝ≥0,
          Tendsto (fun j ↦ (μ Ls (fun i ↦ seq i j)).testAgainstNN f)
            atTop (𝓝 ((μ Ls ms).testAgainstNN f))) ∧
      (∀ (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
        (j : X ⟶ 𝒳) (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
        (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i))
        (ℒs : Fin n → InvertibleSheaf 𝒳)
        (es : ∀ i, (InvertibleSheaf.pullback j).obj (ℒs i) ≅ Ls i),
        (∀ i, IsVerticallyNefOver K 𝒳 (ℒs i)) →
        (∀ i, IsInducedByModel h𝒳 (ℒs i) (es i) (ms i)) →
        ((μ Ls ms : Measure (X.BerkovichAnalytification K))
          {p | Maximal (fun z : 𝒳 ↦
            (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
              (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (reductionCenter h𝒳 p))
            (reductionCenter h𝒳 p)}ᶜ = 0) ∧
        (∀ (V : Scheme.{u})
          [V.Over (Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K))))]
          [IsIntegral V] (ι : V ⟶ 𝒳) [IsClosedImmersion ι],
          ι ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
            (V ↘ Spec (.of (IsLocalRing.ResidueField (NormedField.valuationSubring K)))) ≫
              Spec.map (CommRingCat.ofHom
                (IsLocalRing.residue (NormedField.valuationSubring K))) →
          Maximal (fun z : 𝒳 ↦
            (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) z =
              (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) (ι (genericPoint V)))
            (ι (genericPoint V)) →
          ((μ Ls ms : Measure (X.BerkovichAnalytification K)).real
            {p | reductionCenter h𝒳 p = ι (genericPoint V)}) =
            (((𝒳 ↘ Spec (.of (NormedField.valuationSubring K))).fiberMultiplicity
                (ι (genericPoint V)) : ℕ) : ℝ) *
              (snapperIntersection (IsLocalRing.ResidueField (NormedField.valuationSubring K)) n
                (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) : ℝ))) ∧
      (∀ (Ls : Fin n → InvertibleSheaf X) (ms : ∀ i, ContinuousMetric K (Ls i)),
        (∀ i, IsContinuousSemipositive K (ms i)) →
        (μ Ls ms : Measure (X.BerkovichAnalytification K)).Regular) := by rfl

variable {K}

omit [IsUltrametricDist K] in
/-- Relative Chambert–Loir energy vanishes on two identical metrics: `E(L, m, m) = 0`. -/
theorem chambertLoirEnergy_self {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} (m : ContinuousMetric K L) :
    chambertLoirEnergy μ m m = 0 := by
  simp [chambertLoirEnergy_def, ContinuousMetric.relPotential_self,
    FiniteMeasure.integralContinuous_def]

/-- Antisymmetry `E(L, m₂, m₁) = -E(L, m₁, m₂)` of relative Chambert–Loir energy for any
permutation-invariant Chambert–Loir measure family. -/
theorem chambertLoirEnergy_symm {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    {μ : ChambertLoirFamily K X n} (hμ : IsChambertLoirMeasureFamily K n μ)
    {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L) :
    chambertLoirEnergy μ m₂ m₁ = -chambertLoirEnergy μ m₁ m₂ := by
  rw [chambertLoirEnergy_def, chambertLoirEnergy_def, ← mul_neg]
  congr 1
  rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmeas_eq :
      μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (Fin.revPerm j : ℕ) then m₂ else m₁) =
        μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂) := by
    rw [← hμ.1 Fin.revPerm (fun _ ↦ L)
      (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)]
    congr 1; funext i
    simp only [Fin.revPerm_apply, Fin.val_rev]
    by_cases hlt : (i : ℕ) < n - (j : ℕ)
    · have hge : ¬ (n - ((i : ℕ) + 1) < (j : ℕ)) := by omega
      simp [hlt, hge]
    · have hle : n - ((i : ℕ) + 1) < (j : ℕ) := by omega
      simp [hlt, hle]
  rw [hmeas_eq, ContinuousMetric.relPotential_symm m₁ m₂, FiniteMeasure.integralContinuous_def,
    FiniteMeasure.integralContinuous_def]
  simp only [ContinuousMap.neg_apply, MeasureTheory.integral_neg]

omit [IsUltrametricDist K] in
/-- Evaluation of relative Chambert–Loir energy from termwise algebraic intersection integrals. -/
theorem chambertLoirEnergy_algebraic_eq {X : Scheme.{u}} [X.Over (Spec (.of K))] {n : ℕ}
    (μ : ChambertLoirFamily K X n) {L : InvertibleSheaf X} (m₁ m₂ : ContinuousMetric K L)
    (interTerm : Fin (n + 1) → ℝ)
    (hinter : ∀ j : Fin (n + 1),
      (μ (fun _ ↦ L) (fun i : Fin n ↦ if (i : ℕ) < (j : ℕ) then m₁ else m₂)).integralContinuous
        (m₁.relPotential m₂) = interTerm j) :
    chambertLoirEnergy μ m₁ m₂ = ((n : ℝ) + 1)⁻¹ * ∑ j : Fin (n + 1), interTerm j := by
  rw [chambertLoirEnergy_def]
  exact congrArg (((n : ℝ) + 1)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ hinter j)

variable (K)

/-- Base-case (under standard Lean axioms) uniqueness witness: on `Spec K` (`n = 0`) over any
ultrametric field `K`,
every valid Chambert–Loir measure family equals the constant Dirac probability measure `δ_default`
(in particular, any two valid families coincide). -/
theorem unique_isChambertLoirMeasureFamily_spec_self
    {μ : ChambertLoirFamily K (Spec (.of K)) 0}
    (hμ : IsChambertLoirMeasureFamily K 0 μ) :
    μ = fun _ _ ↦ ⟨Measure.dirac default, inferInstance⟩ := by
  funext Ls ms
  have hmass := hμ.2.2.2.1 Ls ms (fun i ↦ Fin.elim0 i)
  rw [snapperIntersection_zero_spec_self, Int.cast_one] at hmass
  apply Subtype.ext
  ext s _
  by_cases hmem : (default : (Spec (.of K)).BerkovichAnalytification K) ∈ s
  · have hs : s = Set.univ := Set.eq_univ_of_forall fun p ↦ by rwa [Subsingleton.elim p default]
    rw [hs]
    have hfin : (μ Ls ms).val Set.univ ≠ ⊤ := (μ Ls ms).property.measure_univ_lt_top.ne
    have henn : (μ Ls ms).val Set.univ = 1 := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (congrArg ENNReal.ofReal hmass).trans ENNReal.ofReal_one
    simpa using henn
  · have hs : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦
      hmem (Subsingleton.elim p default ▸ hp)
    rw [hs]; simp

/-- Base-case (under standard Lean axioms) existence and uniqueness witness: on `Spec K` (`n = 0`)
over a trivially
valued ultrametric field `K`, there exists a unique valid Chambert–Loir measure family (satisfying
all 8 axioms including special-fiber model-metric localization and Radon regularity), namely
`δ_default`. -/
theorem existsUnique_isChambertLoirMeasureFamily_spec_self_of_trivial
    (htriv : ∀ c : K, c ≠ 0 → ‖c‖ = 1) :
    ∃! μ : ChambertLoirFamily K (Spec (.of K)) 0, IsChambertLoirMeasureFamily K 0 μ := by
  let δ : FiniteMeasure ((Spec (.of K)).BerkovichAnalytification K) :=
    ⟨Measure.dirac default, inferInstance⟩
  refine ⟨fun _ _ ↦ δ, ?_, fun μ' hμ' ↦ unique_isChambertLoirMeasureFamily_spec_self K hμ'⟩
  let R := NormedField.valuationSubring K
  have hbij : Function.Bijective R.subtype :=
    ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, by
      by_cases hx : x = 0
      · rw [hx]; exact zero_mem R
      · rw [NormedField.mem_valuationSubring_iff, htriv x hx]⟩, rfl⟩⟩
  let eRK : R ≃+* K := RingEquiv.ofBijective R.subtype hbij
  have hiso_base : IsIso (NormedField.specValuationSubringMap K) := by
    rw [NormedField.specValuationSubringMap_def]
    have : IsIso (CommRingCat.ofHom R.subtype) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    exact Functor.map_isIso Scheme.Spec (CommRingCat.ofHom R.subtype).op
  have hreg : (δ : Measure ((Spec (.of K)).BerkovichAnalytification K)).Regular :=
    { toIsFiniteMeasureOnCompacts := inferInstance
      outerRegular := fun A _ r hr ↦ ⟨A, Set.Subset.rfl, isOpen_discrete A, hr⟩
      innerRegular := fun U _ r hr ↦
        ⟨U, Set.Subset.rfl, (Set.subsingleton_of_subsingleton (s := U)).isCompact, hr⟩ }
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ i _ _ _ _ _ ↦ Fin.elim0 i,
    fun Ls _ _ ↦ ?_, fun _ _ i _ _ ↦ Fin.elim0 i,
    fun _ _ _ _ _ _ _ ↦ tendsto_const_nhds,
    fun 𝒳 _ j h𝒳 Ls ms ℒs es _ _ ↦ ?_,
    fun _ _ _ ↦ hreg⟩
  · rw [snapperIntersection_zero_spec_self, Int.cast_one]
    simp [δ, Measure.real]
  · have hiso_j : IsIso j := h𝒳.isPullback.isIso_fst_of_isIso hiso_base
    have hspec_id : (Spec (.of K) ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      rw [specOverSpec_over]; exact Spec.map_id _
    have hiso_over : IsIso (𝒳 ↘ Spec (.of R)) := by
      have hw : j ≫ (𝒳 ↘ Spec (.of R)) = NormedField.specValuationSubringMap K := by
        simpa [hspec_id] using h𝒳.isPullback.w
      have : IsIso (j ≫ (𝒳 ↘ Spec (.of R))) := hw ▸ hiso_base
      exact IsIso.of_isIso_comp_left j (𝒳 ↘ Spec (.of R))
    have : IsOpenImmersion (𝒳 ↘ Spec (.of R)) := inferInstance
    have hsub_R : Subsingleton (Spec (.of R)) :=
      (Scheme.Hom.homeomorph (NormedField.specValuationSubringMap K)).symm.injective.subsingleton
    have hsub_𝒳 : Subsingleton 𝒳 :=
      Function.Injective.subsingleton (𝒳 ↘ Spec (.of R)).isOpenEmbedding.injective
    refine ⟨?_, fun V _ _ ι _ hι _ ↦ ?_⟩
    · have hcompl : {p : (Spec (.of K)).BerkovichAnalytification K |
          Maximal (fun z : 𝒳 ↦ (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p))
            (reductionCenter h𝒳 p)}ᶜ = ∅ := by
        ext p
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_not]
        exact ⟨rfl, fun z _ _ ↦ le_of_eq (Subsingleton.elim _ _)⟩
      rw [hcompl]; simp [δ]
    · have hset : {p : (Spec (.of K)).BerkovichAnalytification K |
          reductionCenter h𝒳 p = ι (genericPoint V)} = Set.univ :=
        Set.eq_univ_of_forall fun p ↦ Subsingleton.elim _ _
      rw [hset]
      have hfm : (𝒳 ↘ Spec (.of R)).fiberMultiplicity (ι (genericPoint V)) = 1 :=
        Scheme.Hom.fiberMultiplicity_of_isOpenImmersion (𝒳 ↘ Spec (.of R)) _
      have hiso_res : IsIso (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := by
        have hres_inj : Function.Injective (IsLocalRing.residue R) := by
          rw [injective_iff_map_eq_zero]
          intro r hr
          by_contra hr0
          have hmem : r ∈ IsLocalRing.maximalIdeal R := by
            rwa [← IsLocalRing.ker_residue, RingHom.mem_ker]
          have hnu : ¬ IsUnit r := (IsLocalRing.mem_maximalIdeal r).mp hmem
          have hu : IsUnit r := isUnit_iff_exists_inv.mpr
            ⟨eRK.symm (eRK r)⁻¹, eRK.injective (by simp [hr0])⟩
          exact hnu hu
        have hres_bij : Function.Bijective (IsLocalRing.residue R) :=
          ⟨hres_inj, IsLocalRing.residue_surjective⟩
        have : IsIso (CommRingCat.ofHom (IsLocalRing.residue R)) :=
          (ConcreteCategory.isIso_iff_bijective _).mpr hres_bij
        infer_instance
      have hiso_Vover : IsIso (V ↘ Spec (.of (IsLocalRing.ResidueField R))) := by
        have hcomp : IsIso (ι ≫ (𝒳 ↘ Spec (.of R))) := by
          have : IsIso ι := by
            have hsub_V : Subsingleton V :=
              Function.Injective.subsingleton ι.isClosedEmbedding.injective
            have hiso_V_spec : IsIso (V ↘ Spec (.of (IsLocalRing.ResidueField R))) := by
              have hcl : IsClosedImmersion (V ↘ Spec (.of (IsLocalRing.ResidueField R))) := by
                have hci_comp : IsClosedImmersion
                    ((V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
                      Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := by
                  rw [← hι]; infer_instance
                exact IsClosedImmersion.of_comp
                  (V ↘ Spec (.of (IsLocalRing.ResidueField R)))
                  (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
              have hsurj_V : Surjective (V ↘ Spec (.of (IsLocalRing.ResidueField R))) := ⟨fun y ↦
                ⟨genericPoint V, Subsingleton.elim _ _⟩⟩
              exact isIso_of_isClosedImmersion_of_surjective _
            have : IsIso ((V ↘ Spec (.of (IsLocalRing.ResidueField R))) ≫
                Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := inferInstance
            rw [← hι] at this
            exact IsIso.of_isIso_comp_right ι (𝒳 ↘ Spec (.of R))
          infer_instance
        rw [hι] at hcomp
        exact IsIso.of_isIso_comp_right (V ↘ Spec (.of (IsLocalRing.ResidueField R)))
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
      let eV : V ≅ Spec (.of (IsLocalRing.ResidueField R)) :=
        asIso (V ↘ Spec (.of (IsLocalRing.ResidueField R)))
      have hsnap : snapperIntersection (IsLocalRing.ResidueField R) 0
          (fun i ↦ (InvertibleSheaf.pullback ι).obj (ℒs i)) = 1 := by
        have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
          ext S; simp [Finset.eq_empty_of_isEmpty]
        rw [snapperIntersection_def, huniv]
        simp only [Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Finset.prod_empty,
          LineBundleClass.eulerCharThrough_def, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, cohomologyFinrank_def]
        rw [← LineBundleClass.mk_trivial, LineBundleClass.lift_mk]
        have hfin : Module.finrank (IsLocalRing.ResidueField R)
            (Scheme.Modules.Cohomology (InvertibleSheaf.trivial V).obj 0) = 1 := by
          let κ := IsLocalRing.ResidueField R
          let _ : Algebra κ Γ(V, ⊤) :=
            ((V.baseRingToStructurePresheaf κ).app (Opposite.op ⊤)).hom.toAlgebra
          let isoTop : Γ(Spec (.of κ), ⊤) ≅ Γ(V, ⊤) := Scheme.Γ.mapIso eV.op
          let eqΓ : Γ(V, ⊤) ≃+* κ :=
            (isoTop.symm ≪≫ Scheme.ΓSpecIso (.of κ)).commRingCatIsoToRingEquiv
          let eqAlg : Γ(V, ⊤) ≃ₐ[κ] κ := AlgEquiv.ofRingEquiv (f := eqΓ) fun r ↦ by
            have hbr : algebraMap κ Γ(V, ⊤) r =
                isoTop.hom ((Scheme.ΓSpecIso (.of κ)).inv r) := by
              rw [RingHom.algebraMap_toAlgebra, Scheme.baseRingToStructurePresheaf_app]
              simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
                Scheme.Modules.baseRingToGlobalSections_apply]
              have hid : (Opens.leTop (⊤ : V.Opens)).op = 𝟙 (Opposite.op (⊤ : V.Opens)) := rfl
              rw [hid, V.presheaf.map_id]
              rfl
            rw [hbr]
            change (Scheme.ΓSpecIso (.of κ)).hom
              (isoTop.inv (isoTop.hom ((Scheme.ΓSpecIso (.of κ)).inv r))) = r
            have h1 : isoTop.inv (isoTop.hom ((Scheme.ΓSpecIso (.of κ)).inv r)) =
                (Scheme.ΓSpecIso (.of κ)).inv r :=
              ConcreteCategory.congr_hom isoTop.hom_inv_id _
            rw [h1]
            exact (Scheme.ΓSpecIso (.of κ)).inv_hom_id_apply r
          let eqH : Scheme.Modules.Cohomology (InvertibleSheaf.trivial V).obj 0 ≃ₗ[κ] κ :=
            ((Scheme.Modules.trivialCohomologyBaseLinearEquiv κ V 0).trans
              ((Scheme.Modules.cohomologyZeroBaseLinearEquiv κ V _).trans
                (Scheme.Modules.structureSheafSectionsBaseLinearEquiv κ V))).trans
              eqAlg.toLinearEquiv
          exact eqH.finrank_eq.trans (Module.finrank_self κ)
        exact_mod_cast hfin
      rw [hfm, hsnap]
      simp [δ, Measure.real]

/-- Sharpness (under standard Lean axioms) witness: the zero measure family on `Spec K` (`n = 0`) is
NOT a valid
Chambert–Loir measure family because its total mass is `0 ≠ 1 = snapperIntersection`. -/
theorem not_isChambertLoirMeasureFamily_zero_spec_self :
    ¬ IsChambertLoirMeasureFamily K 0
      (fun _ _ ↦ (0 : FiniteMeasure ((Spec (.of K)).BerkovichAnalytification K))) := fun h ↦ by
  have hmass := h.2.2.2.1 Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  rw [snapperIntersection_zero_spec_self, Int.cast_one] at hmass
  simp at hmass

/-- Under standard Lean axioms, dimension-1 soundness witness: on `ℙ¹_K`, the constant Dirac
measure family supported
at a rational point at infinity is NOT a valid Chambert–Loir measure family, because its reduction
center on the smooth integral model `ℙ¹_{K°}` is a closed point of the special fiber `ℙ¹_{κ(K°)}`
rather than the maximal (generic) point of `ℙ¹_{κ(K°)}`. -/
theorem not_isChambertLoirMeasureFamily_dirac_infinity_projectiveLine :
    let R := NormedField.valuationSubring K
    let h𝒳 := isProperFlatModelOver_projectiveLine K
    let sK : Spec (.of K) ⟶ TauCeti.AlgebraicGeometry.projectiveLine K :=
      h𝒳.isPullback.lift
        (NormedField.specValuationSubringMap K ≫
          TauCeti.AlgebraicGeometry.projectiveLine.infinitySection R)
        (𝟙 (Spec (.of K)))
        (by
          rw [Category.assoc, TauCeti.AlgebraicGeometry.projectiveLine.infinitySection_over,
            Category.comp_id, Category.id_comp])
    let _ : sK.IsOver (Spec (.of K)) := ⟨by
      rw [specOverSpec_over]
      have hid : Spec.map (CommRingCat.ofHom (algebraMap K K)) = 𝟙 (Spec (.of K)) :=
        Spec.map_id (CommRingCat.of K)
      rw [hid]
      exact h𝒳.isPullback.lift_snd _ _ _⟩
    let p_inf : (TauCeti.AlgebraicGeometry.projectiveLine K).BerkovichAnalytification K :=
      (sK.berkovichMap K) default
    ¬ IsChambertLoirMeasureFamily K 1
        (fun _ _ ↦ ⟨Measure.dirac p_inf, inferInstance⟩) := by
  intro R h𝒳 sK _ p_inf hμ
  let X := TauCeti.AlgebraicGeometry.projectiveLine K
  let 𝒳 := TauCeti.AlgebraicGeometry.projectiveLine R
  let j : X ⟶ 𝒳 := TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R K
  let κ := IsLocalRing.ResidueField R
  obtain ⟨e, hind⟩ := IsInducedByModel.trivialMetric h𝒳
  have hconc := (hμ.2.2.2.2.2.2.1 𝒳 j h𝒳 (fun _ ↦ InvertibleSheaf.trivial X)
    (fun _ ↦ ContinuousMetric.trivialMetric K X) (fun _ ↦ InvertibleSheaf.trivial 𝒳)
    (fun _ ↦ e) (fun _ ↦ isVerticallyNefOver_trivial K 𝒳) (fun _ ↦ hind)).1
  have hnotmax : ¬ Maximal (fun z : 𝒳 ↦
      (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p_inf))
      (reductionCenter h𝒳 p_inf) := by
    intro hmax
    have hinf_mem : j p_inf.point ∈
        Set.range (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection R) := by
      have hp : p_inf.point = sK (default : Spec (.of K)) := by
        simpa [p_inf] using (Scheme.Hom.berkovichMap_point sK
          (default : (Spec (.of K)).BerkovichAnalytification K)).trans
            (congrArg sK (Subsingleton.elim _ _))
      rw [hp]
      change (sK ≫ j) (default : Spec (.of K)) ∈ _
      rw [h𝒳.isPullback.lift_fst]
      exact ⟨NormedField.specValuationSubringMap K default, rfl⟩
    have hclosed : IsClosed
        (Set.range (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection R)) := by
      rw [TauCeti.AlgebraicGeometry.projectiveLine.range_infinitySection R]
      exact (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι
        R 0).isOpenEmbedding.isOpen_range.isClosed_compl
    have hred_inf : reductionCenter h𝒳 p_inf ∈
        Set.range (TauCeti.AlgebraicGeometry.projectiveLine.infinitySection R) :=
      (specializes_reductionCenter h𝒳 p_inf).mem_closed hclosed hinf_mem
    have hred_not_chart : reductionCenter h𝒳 p_inf ∉
        Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0) := by
      rwa [TauCeti.AlgebraicGeometry.projectiveLine.range_infinitySection R] at hred_inf
    have hred_over : (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p_inf) =
        IsLocalRing.closedPoint R := by
      have hr := congrArg (fun f : Spec (.of p_inf.valuationSubring) ⟶ Spec (.of R) ↦
        f (IsLocalRing.closedPoint p_inf.valuationSubring)) (reductionLift_fac_right h𝒳 p_inf)
      rw [reductionCenter_def]
      exact hr.trans (IsLocalRing.comap_closedPoint p_inf.baseToValuationSubring)
    let f_κ : TauCeti.AlgebraicGeometry.projectiveLine κ ⟶ 𝒳 :=
      TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R κ
    have hpb_κ := TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection R κ
    let z : 𝒳 := f_κ (genericPoint (TauCeti.AlgebraicGeometry.projectiveLine κ))
    have hspec_res : ∀ x : Spec (.of κ),
        Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) x =
          IsLocalRing.closedPoint R := fun x ↦ PrimeSpectrum.ext (by
      have hbot : x.asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top x.asIdeal).resolve_right x.isPrime.ne_top
      change Ideal.comap (IsLocalRing.residue R) x.asIdeal = IsLocalRing.maximalIdeal R
      rw [hbot, ← RingHom.ker_eq_comap_bot]
      exact IsLocalRing.ker_residue)
    have hz_over : (𝒳 ↘ Spec (.of R)) z = IsLocalRing.closedPoint R := by
      change (f_κ ≫ (𝒳 ↘ Spec (.of R))) (genericPoint _) = _
      rw [hpb_κ.w]
      exact hspec_res _
    have hrange_κ : Set.range f_κ =
        (𝒳 ↘ Spec (.of R)) ⁻¹' Set.range (Spec.map (CommRingCat.ofHom (algebraMap R κ))) := by
      dsimp only [f_κ]
      rw [← hpb_κ.isoPullback_hom_fst]
      have hcomp : Set.range (hpb_κ.isoPullback.hom ≫
          CategoryTheory.Limits.pullback.fst (𝒳 ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R κ)))) =
          Set.range (CategoryTheory.Limits.pullback.fst (𝒳 ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R κ)))) := by
        change Set.range (⇑(CategoryTheory.Limits.pullback.fst (𝒳 ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R κ)))) ∘ ⇑hpb_κ.isoPullback.hom) = _
        have hsurj : Function.Surjective hpb_κ.isoPullback.hom :=
          (Scheme.Hom.homeomorph hpb_κ.isoPullback.hom).surjective
        rw [Set.range_comp, hsurj.range_eq, Set.image_univ]
      exact hcomp.trans (Scheme.Pullback.range_fst _ _)
    have hcl_in_range : IsLocalRing.closedPoint R ∈
        Set.range (Spec.map (CommRingCat.ofHom (algebraMap R κ))) :=
      ⟨default, hspec_res default⟩
    have hred_in_range : reductionCenter h𝒳 p_inf ∈ Set.range f_κ := by
      rw [hrange_κ, Set.mem_preimage, hred_over]; exact hcl_in_range
    obtain ⟨y_inf, hy_inf⟩ := hred_in_range
    have hz_spec : z ⤳ reductionCenter h𝒳 p_inf := by
      rw [← hy_inf]
      exact (genericPoint_specializes y_inf).map f_κ.continuous
    have hz_eq : z = reductionCenter h𝒳 p_inf :=
      (hz_spec.antisymm (Scheme.le_iff_specializes.mp
        (hmax.2 (hz_over.trans hred_over.symm) (Scheme.le_iff_specializes.mpr hz_spec)))).eq
    let g0 : Spec (.of κ) ⟶ 𝒳 :=
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : κ))) ≫
        Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (IsLocalRing.residue R))) ≫
        TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0
    let w : 𝒳 := g0 default
    have hw_over : (𝒳 ↘ Spec (.of R)) w = IsLocalRing.closedPoint R := by
      have hg0 : g0 ≫ (𝒳 ↘ Spec (.of R)) =
          Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) := by
        dsimp only [g0]
        rw [Category.assoc, Category.assoc,
          TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι_over R 0,
          ← Spec.map_comp, ← Spec.map_comp]
        congr 1; ext a; simp
      change (g0 ≫ (𝒳 ↘ Spec (.of R))) default = _
      rw [hg0]
      exact hspec_res default
    have hw_in_range : w ∈ Set.range f_κ := by
      rw [hrange_κ, Set.mem_preimage, hw_over]; exact hcl_in_range
    obtain ⟨y_w, hy_w⟩ := hw_in_range
    have hz_spec_w : z ⤳ w := by
      rw [← hy_w]
      exact (genericPoint_specializes y_w).map f_κ.continuous
    have hw_chart : w ∈ Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0) :=
      ⟨_, rfl⟩
    have hz_chart : z ∈ Set.range (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0) :=
      hz_spec_w.mem_open
        (TauCeti.AlgebraicGeometry.projectiveLine.polynomialChartι R 0).isOpenEmbedding.isOpen_range
        hw_chart
    exact hred_not_chart (hz_eq ▸ hz_chart)
  have hmem : p_inf ∈ {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦
        (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p))
        (reductionCenter h𝒳 p)}ᶜ := hnotmax
  have hone : (1 : ℝ≥0∞) ≤ (Measure.dirac p_inf) {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦
        (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p))
        (reductionCenter h𝒳 p)}ᶜ := by
    rw [Measure.dirac_apply_of_mem hmem]
  change (Measure.dirac p_inf) {p : X.BerkovichAnalytification K |
      Maximal (fun z : 𝒳 ↦
        (𝒳 ↘ Spec (.of R)) z = (𝒳 ↘ Spec (.of R)) (reductionCenter h𝒳 p))
        (reductionCenter h𝒳 p)}ᶜ = 0 at hconc
  rw [hconc] at hone
  exact not_le_of_gt zero_lt_one hone


end ChambertLoirFamilies

end AlgebraicGeometry
