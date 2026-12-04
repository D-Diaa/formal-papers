module

public import PaperLib.RingTheory.Perfectoid.FontaineTilt.DefectlessSubext
public import PaperLib.RingTheory.Perfectoid.FontaineTilt.TameStep
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import PaperLib.RingTheory.Valuation.Ramification.Basic

/-!
# Tame Perfectoid Towers in a Spectral Algebraic Closure

Fix a prime `p` and a perfectoid field `K` at `p`. Inside `SpectralAlgClosure K` (an algebraic
closure of `K` endowed with the canonical spectral norm), this module defines the inductive family
`PerfectoidField.TameTower p K` of finite extensions built from `⊥` by successive unramified and
coprime-to-`p` radical steps, and establishes:

1. **Perfection, defectlessness, and tilt degree preservation** along every `E` in `TameTower p K`
   (`TameTower.finiteDimensional`, `TameTower.isPerfectoidField`,
   `TameTower.henselianDefect_eq_one`, `TameTower.tilt_finiteDimensional_and_finrank`).
2. **Directedness under composita** (`TameTower.sup`): if `E` and `F` belong to `TameTower p K`,
   then `E ⊔ F` belongs to `TameTower p K`.
3. **Exhaustiveness over defectless bases** (`TameTower.of_isDefectless`): if `valuationSubring K`
   is defectless, then *every* finite subextension `M / K` in `SpectralAlgClosure K` belongs to
   `TameTower p K`.
-/

@[expose] public section

noncomputable section

universe u

open Polynomial IsLocalRing TauCeti.Huber TauCeti.Perfectoid
open scoped IntermediateField

namespace PerfectoidField

/-! ### 1. Spectral Algebraic Closure and Subextension Helpers -/

section SpectralClosure

/-- An algebraic closure of a complete ultrametric field `K`, equipped with its canonical spectral
norm and ultrametric `K`-algebra structure. -/
@[nolint unusedArguments]
def SpectralAlgClosure (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Type u :=
  AlgebraicClosure K

/-- Canonical `NontriviallyNormedField` structure on `SpectralAlgClosure K`. -/
@[instance_reducible]
def nontriviallyNormedFieldSpectralAlgClosure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    NontriviallyNormedField (SpectralAlgClosure K) :=
  spectralNorm.nontriviallyNormedField K (AlgebraicClosure K)

attribute [local instance] nontriviallyNormedFieldSpectralAlgClosure

/-- Canonical `NormedAlgebra K (SpectralAlgClosure K)` structure via the spectral norm. -/
@[instance_reducible]
def normedAlgebraSpectralAlgClosure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    NormedAlgebra K (SpectralAlgClosure K) :=
  spectralNorm.normedAlgebra K (AlgebraicClosure K)

attribute [local instance] normedAlgebraSpectralAlgClosure

/-- Ultrametricity of the spectral norm on `SpectralAlgClosure K`. -/
theorem isUltrametricDistSpectralAlgClosure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    IsUltrametricDist (SpectralAlgClosure K) :=
  IsUltrametricDist.of_normedAlgebra K

attribute [local instance] isUltrametricDistSpectralAlgClosure

/-- `SpectralAlgClosure K` is algebraically closed. -/
theorem isAlgClosedSpectralAlgClosure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    IsAlgClosed (SpectralAlgClosure K) :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure K))

attribute [local instance] isAlgClosedSpectralAlgClosure

/-- `SpectralAlgClosure K` is algebraic over `K`. -/
theorem isAlgebraicSpectralAlgClosure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] :
    Algebra.IsAlgebraic K (SpectralAlgClosure K) :=
  AlgebraicClosure.isAlgebraic K

attribute [local instance] isAlgebraicSpectralAlgClosure

/-- Characteristic-zero inheritance for `SpectralAlgClosure K`. -/
theorem charZeroSpectralAlgClosure (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] :
    CharZero (SpectralAlgClosure K) :=
  (RingHom.charZero_iff (algebraMap K (SpectralAlgClosure K)).injective).mp inferInstance

attribute [local instance] charZeroSpectralAlgClosure

/-- Ultrametricity of any intermediate field `E` of `SpectralAlgClosure K / K`. -/
theorem isUltrametricDistIntermediateField (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K)) :
    IsUltrametricDist E :=
  IsUltrametricDist.of_normedAlgebra K

attribute [local instance] isUltrametricDistIntermediateField

/-- Metric completeness of any finite-dimensional intermediate field `E` of
`SpectralAlgClosure K / K`. -/
theorem completeSpaceIntermediateField (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    [FiniteDimensional K E] :
    CompleteSpace E :=
  FiniteDimensional.completeSpace K E

attribute [local instance] completeSpaceIntermediateField

/-- Characteristic-zero inheritance for intermediate fields of `SpectralAlgClosure K / K`. -/
theorem charZeroIntermediateField (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (E : IntermediateField K (SpectralAlgClosure K)) :
    CharZero E :=
  (RingHom.charZero_iff E.val.toRingHom.injective).mpr inferInstance

attribute [local instance] charZeroIntermediateField

/-- Isometric `NormedAlgebra E (SpectralAlgClosure K)` structure for an intermediate field `E`. -/
@[instance_reducible]
def normedAlgebraSpectralAlgClosureOfIntermediateField (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K)) :
    NormedAlgebra E (SpectralAlgClosure K) :=
  { (inferInstance : Algebra E (SpectralAlgClosure K)) with
    norm_smul_le := fun r x ↦ le_of_eq (norm_mul (r : SpectralAlgClosure K) x) }

attribute [local instance] normedAlgebraSpectralAlgClosureOfIntermediateField

/-- Isometric `NormedAlgebra E F` structure induced by an inclusion `E ≤ F` of intermediate fields
in `SpectralAlgClosure K`. -/
@[instance_reducible]
def normedAlgebraOfLe {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {E F : IntermediateField K (SpectralAlgClosure K)} (hEF : E ≤ F) :
    NormedAlgebra E F :=
  { (IntermediateField.inclusion hEF).toAlgebra with
    norm_smul_le := fun r x ↦
      le_of_eq (norm_mul (r : SpectralAlgClosure K) (x : SpectralAlgClosure K)) }

/-- The intermediate field `E(x)` inside `SpectralAlgClosure K`, viewed over `K`. -/
def adjoinSubfield {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    (x : SpectralAlgClosure K) : IntermediateField K (SpectralAlgClosure K) :=
  (E⟮x⟯ : IntermediateField E (SpectralAlgClosure K)).restrictScalars K

/-- Monotonicity `E ≤ adjoinSubfield E x`. -/
theorem le_adjoinSubfield {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    (x : SpectralAlgClosure K) : E ≤ adjoinSubfield E x := by
  intro y hy
  exact (E⟮x⟯ : IntermediateField E (SpectralAlgClosure K)).algebraMap_mem ⟨y, hy⟩

/-- Generator membership `x ∈ adjoinSubfield E x`. -/
@[simp]
theorem mem_adjoinSubfield_self {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    (x : SpectralAlgClosure K) : x ∈ adjoinSubfield E x :=
  IntermediateField.mem_adjoin_simple_self E x

/-- Universal property `adjoinSubfield E x ≤ F ↔ E ≤ F ∧ x ∈ F`. -/
@[simp]
theorem adjoinSubfield_le_iff {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {E F : IntermediateField K (SpectralAlgClosure K)}
    {x : SpectralAlgClosure K} :
    adjoinSubfield E x ≤ F ↔ E ≤ F ∧ x ∈ F := by
  constructor
  · intro h
    exact ⟨(le_adjoinSubfield E x).trans h, h (mem_adjoinSubfield_self E x)⟩
  · rintro ⟨hEF, hxF⟩
    let FOverE : IntermediateField E (SpectralAlgClosure K) :=
      { F.toSubfield with
        algebraMap_mem' := fun e ↦ hEF e.2 }
    have hle : (E⟮x⟯ : IntermediateField E (SpectralAlgClosure K)) ≤ FOverE :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxF)
    intro z hz
    exact hle hz

/-- Pushout identity `adjoinSubfield E x ⊔ F = adjoinSubfield F x` when `E ≤ F`. -/
theorem adjoinSubfield_sup_of_le {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {E F : IntermediateField K (SpectralAlgClosure K)} (hEF : E ≤ F)
    (x : SpectralAlgClosure K) :
    adjoinSubfield E x ⊔ F = adjoinSubfield F x := by
  refine le_antisymm (sup_le ?_ (le_adjoinSubfield F x)) ?_
  · exact adjoinSubfield_le_iff.mpr ⟨hEF.trans (le_adjoinSubfield F x), mem_adjoinSubfield_self F x⟩
  · exact adjoinSubfield_le_iff.mpr
      ⟨le_sup_right, IsConcreteLE.le_iff.mp le_sup_left (mem_adjoinSubfield_self E x)⟩

private def adjoinSubfieldAlgEquiv {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    (x : SpectralAlgClosure K) :
    @AlgEquiv E (E⟮x⟯ : IntermediateField E (SpectralAlgClosure K)) (adjoinSubfield E x)
      _ _ _ _ (normedAlgebraOfLe (le_adjoinSubfield E x)).toAlgebra :=
  let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
  { toFun := fun z ↦ ⟨z.1, z.2⟩
    invFun := fun z ↦ ⟨z.1, z.2⟩
    left_inv := fun _ ↦ Subtype.ext rfl
    right_inv := fun _ ↦ Subtype.ext rfl
    map_mul' := fun _ _ ↦ Subtype.ext rfl
    map_add' := fun _ _ ↦ Subtype.ext rfl
    commutes' := fun _ ↦ Subtype.ext rfl }

private def adjoinSubfieldPowerBasis {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    (x : SpectralAlgClosure K) :
    @PowerBasis E (adjoinSubfield E x) _ _ (normedAlgebraOfLe (le_adjoinSubfield E x)).toAlgebra :=
  let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
  have hx_int : IsIntegral E x := IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := K) x)
  (IntermediateField.adjoin.powerBasis hx_int).map (adjoinSubfieldAlgEquiv E x)

private theorem adjoinSubfieldPowerBasis_gen {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    (x : SpectralAlgClosure K) :
    let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
    ((adjoinSubfieldPowerBasis E x).gen : SpectralAlgClosure K) = x := by
  let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
  dsimp only [adjoinSubfieldPowerBasis]
  rw [PowerBasis.map_gen]
  rfl

private theorem adjoinSubfieldPowerBasis_dim {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    (x : SpectralAlgClosure K) :
    let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
    (adjoinSubfieldPowerBasis E x).dim = (minpoly E x).natDegree := by
  let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
  dsimp only [adjoinSubfieldPowerBasis]
  rw [PowerBasis.map_dim, IntermediateField.adjoin.powerBasis_dim]

private theorem finiteDimensional_adjoinSubfield {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    [FiniteDimensional K E] (x : SpectralAlgClosure K) :
    FiniteDimensional K (adjoinSubfield E x) := by
  let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
  have _instST : IsScalarTower K E (adjoinSubfield E x) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _instFinStep : FiniteDimensional E (adjoinSubfield E x) :=
    (adjoinSubfieldPowerBasis E x).finite
  exact FiniteDimensional.trans K E (adjoinSubfield E x)

end SpectralClosure

/-! ### 2. Inductive Definition and Structural Properties of `TameTower` -/

section TowerProps

attribute [local instance]
  nontriviallyNormedFieldSpectralAlgClosure
  normedAlgebraSpectralAlgClosure
  isUltrametricDistSpectralAlgClosure
  isAlgClosedSpectralAlgClosure
  isAlgebraicSpectralAlgClosure
  charZeroSpectralAlgClosure
  isUltrametricDistIntermediateField
  completeSpaceIntermediateField
  charZeroIntermediateField
  normedAlgebraSpectralAlgClosureOfIntermediateField

/-- Inductive family of finite extensions `E / K` inside `SpectralAlgClosure K` built from `⊥` by
successive unramified steps (roots of monic polynomials over `O_E` with irreducible residue) and
coprime-to-`p` radical steps (`π ^ m ∈ Eˣ`, `gcd(m, p) = 1`, `‖π‖ ^ k ∉ ‖E‖` for `1 ≤ k < m`). -/
inductive TameTower (p : ℕ) [Fact p.Prime] (K : Type u) [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    IntermediateField K (SpectralAlgClosure K) → Prop
  | bot : TameTower p K ⊥
  | unramified {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E)
      (α : SpectralAlgClosure K) (hα : ‖α‖ ≤ 1) (g : (valuationSubring E)[X])
      (hg_mon : g.Monic)
      (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring E))))
      (hg_eval : (g.map ((algebraMap E (SpectralAlgClosure K)).comp
        (valuationSubring E).subtype)).eval α = 0) :
      TameTower p K (adjoinSubfield E α)
  | radical {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E)
      (π : SpectralAlgClosure K) (m : ℕ) (b : E) (hπ0 : π ≠ 0) (hb0 : b ≠ 0) (hm : 1 ≤ m)
      (hcop : Nat.Coprime m p) (hpow : π ^ m = algebraMap E (SpectralAlgClosure K) b)
      (hcoset : ∀ k, 1 ≤ k → k < m → ∀ c : E, ‖π‖ ^ k ≠ ‖c‖) :
      TameTower p K (adjoinSubfield E π)

private def botAlgEquiv (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] :
    K ≃ₐ[K] (⊥ : IntermediateField K (SpectralAlgClosure K)) :=
  AlgEquiv.ofBijective (Algebra.ofId K (⊥ : IntermediateField K (SpectralAlgClosure K)))
    ⟨(algebraMap K _).injective, fun x ↦ by
      obtain ⟨k, hk⟩ := IntermediateField.mem_bot.mp x.2
      exact ⟨k, Subtype.ext hk⟩⟩

/-- Every `E` in `TameTower p K` is finite-dimensional over `K`. -/
theorem TameTower.finiteDimensional {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E) :
    FiniteDimensional K E := by
  induction hE with
  | bot =>
    exact Module.Finite.equiv (botAlgEquiv K).toLinearEquiv
  | @unramified E₀ _ α _ _ _ _ _ ih =>
    exact finiteDimensional_adjoinSubfield E₀ α
  | @radical E₀ _ π _ _ _ _ _ _ _ _ ih =>
    exact finiteDimensional_adjoinSubfield E₀ π

private theorem unramified_step_dim_eq {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    {α : SpectralAlgClosure K} {g : (valuationSubring E)[X]} (hg_mon : g.Monic)
    (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring E))))
    (hg_eval : (g.map ((algebraMap E (SpectralAlgClosure K)).comp
      (valuationSubring E).subtype)).eval α = 0) :
    let _instNA : NormedAlgebra E (adjoinSubfield E α) := normedAlgebraOfLe (le_adjoinSubfield E α)
    g.natDegree = (adjoinSubfieldPowerBasis E α).dim := by
  let _instNA : NormedAlgebra E (adjoinSubfield E α) := normedAlgebraOfLe (le_adjoinSubfield E α)
  rw [adjoinSubfieldPowerBasis_dim]
  have hgE_irr : Irreducible (g.map (valuationSubring E).subtype) :=
    irreducible_map_subtype_of_irreducible_residue (valuationSubring E) hg_mon hg_irr
  have hgE_mon : (g.map (valuationSubring E).subtype).Monic :=
    hg_mon.map (valuationSubring E).subtype
  have hgE_aeval : Polynomial.aeval α (g.map (valuationSubring E).subtype) = 0 := by
    rw [← Polynomial.eval_map_algebraMap, Polynomial.map_map]
    exact hg_eval
  have hgE_min : g.map (valuationSubring E).subtype = minpoly E α :=
    minpoly.eq_of_irreducible_of_monic hgE_irr hgE_aeval hgE_mon
  rw [← hgE_min, hg_mon.natDegree_map]

private theorem radical_step_dim_eq {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    {π : SpectralAlgClosure K} {m : ℕ} {b : E} (hπ0 : π ≠ 0) (hm : 1 ≤ m)
    (hpow : π ^ m = algebraMap E (SpectralAlgClosure K) b)
    (hcoset : ∀ k, 1 ≤ k → k < m → ∀ c : E, ‖π‖ ^ k ≠ ‖c‖) :
    let _instNA : NormedAlgebra E (adjoinSubfield E π) := normedAlgebraOfLe (le_adjoinSubfield E π)
    (adjoinSubfieldPowerBasis E π).dim = m := by
  let _instNA : NormedAlgebra E (adjoinSubfield E π) := normedAlgebraOfLe (le_adjoinSubfield E π)
  rw [adjoinSubfieldPowerBasis_dim]
  have hπ_int : IsIntegral E π := IsIntegral.tower_top (Algebra.IsIntegral.isIntegral (R := K) π)
  have hle : (minpoly E π).natDegree ≤ m := by
    have haev : Polynomial.aeval π (Polynomial.X ^ m - Polynomial.C b : E[X]) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hpow, sub_self]
    have hdvd := minpoly.dvd E π haev
    have hne0 : (Polynomial.X ^ m - Polynomial.C b : E[X]) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C b (by omega)).ne_zero
    exact (Polynomial.natDegree_le_of_dvd hdvd hne0).trans
      (Polynomial.natDegree_X_pow_sub_C (n := m) (a := b)).le
  have hli : LinearIndependent E (fun i : Fin m ↦ π ^ (i : ℕ)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg_sum ↦ ?_
    by_contra! hnot0
    obtain ⟨j₀, hj₀_ne⟩ := hnot0
    classical
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ g i ≠ 0
    have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_ne⟩⟩
    obtain ⟨i₀, hi₀_S, hi₀_max⟩ :=
      S.exists_max_image (fun i ↦ ‖g i • π ^ (i : ℕ)‖) hS_ne
    have hgi₀_ne : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_S).2
    have hpos : 0 < ‖g i₀ • π ^ (i₀ : ℕ)‖ := by
      rw [norm_smul, norm_pow]
      exact mul_pos (norm_pos_iff.mpr hgi₀_ne) (pow_pos (norm_pos_iff.mpr hπ0) _)
    have hstrict : ∀ j : Fin m, j ≠ i₀ → ‖g j • π ^ (j : ℕ)‖ < ‖g i₀ • π ^ (i₀ : ℕ)‖ := by
      intro j hj
      by_cases hgj0 : g j = 0
      · rw [hgj0, zero_smul, norm_zero]
        exact hpos
      · have hj_S : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj0⟩
        refine lt_of_le_of_ne (hi₀_max j hj_S) fun heq ↦ ?_
        rw [norm_smul, norm_smul, norm_pow, norm_pow] at heq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hji | hij
        · have hk1 : 1 ≤ (i₀ : ℕ) - (j : ℕ) := Nat.sub_pos_of_lt hji
          have hkm : (i₀ : ℕ) - (j : ℕ) < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i₀.2
          have hpow_eq : ‖π‖ ^ ((i₀ : ℕ) - (j : ℕ)) = ‖g j / g i₀‖ := by
            rw [norm_div, eq_div_iff (norm_pos_iff.mpr hgi₀_ne).ne']
            apply mul_right_cancel₀ (pow_ne_zero (j : ℕ) (norm_pos_iff.mpr hπ0).ne')
            have hadd : (i₀ : ℕ) - (j : ℕ) + (j : ℕ) = (i₀ : ℕ) := Nat.sub_add_cancel hji.le
            calc
              ‖π‖ ^ ((i₀ : ℕ) - (j : ℕ)) * ‖g i₀‖ * ‖π‖ ^ (j : ℕ) =
                  ‖g i₀‖ * (‖π‖ ^ ((i₀ : ℕ) - (j : ℕ)) * ‖π‖ ^ (j : ℕ)) := by
                ring
              _ = ‖g i₀‖ * ‖π‖ ^ (i₀ : ℕ) := by rw [← pow_add, hadd]
              _ = ‖g j‖ * ‖π‖ ^ (j : ℕ) := heq.symm
          exact hcoset _ hk1 hkm (g j / g i₀) hpow_eq
        · have hk1 : 1 ≤ (j : ℕ) - (i₀ : ℕ) := Nat.sub_pos_of_lt hij
          have hkm : (j : ℕ) - (i₀ : ℕ) < m := Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2
          have hpow_eq : ‖π‖ ^ ((j : ℕ) - (i₀ : ℕ)) = ‖g i₀ / g j‖ := by
            rw [norm_div, eq_div_iff (norm_pos_iff.mpr hgj0).ne']
            apply mul_right_cancel₀ (pow_ne_zero (i₀ : ℕ) (norm_pos_iff.mpr hπ0).ne')
            have hadd : (j : ℕ) - (i₀ : ℕ) + (i₀ : ℕ) = (j : ℕ) := Nat.sub_add_cancel hij.le
            calc
              ‖π‖ ^ ((j : ℕ) - (i₀ : ℕ)) * ‖g j‖ * ‖π‖ ^ (i₀ : ℕ) =
                  ‖g j‖ * (‖π‖ ^ ((j : ℕ) - (i₀ : ℕ)) * ‖π‖ ^ (i₀ : ℕ)) := by
                ring
              _ = ‖g j‖ * ‖π‖ ^ (j : ℕ) := by rw [← pow_add, hadd]
              _ = ‖g i₀‖ * ‖π‖ ^ (i₀ : ℕ) := heq
          exact hcoset _ hk1 hkm (g i₀ / g j) hpow_eq
    have hsub_lt : ∀ s : Finset (Fin m), i₀ ∉ s →
        ‖∑ j ∈ s, g j • π ^ (j : ℕ)‖ < ‖g i₀ • π ^ (i₀ : ℕ)‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        rw [Finset.sum_empty, norm_zero]
        exact hpos
      | @insert j s hj ih =>
        intro hnot
        rw [Finset.sum_insert hj]
        have hj_ne : j ≠ i₀ := fun heq ↦ hnot (heq ▸ Finset.mem_insert_self j s)
        have hs_not : i₀ ∉ s := fun hm_s ↦ hnot (Finset.mem_insert_of_mem hm_s)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (hstrict j hj_ne) (ih hs_not))
    have herase_eq : ∑ j ∈ Finset.univ.erase i₀, g j • π ^ (j : ℕ) =
        -(g i₀ • π ^ (i₀ : ℕ)) := by
      have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin m ↦ g j • π ^ (j : ℕ))
        (Finset.mem_univ i₀)
      have hsum0 : ∑ x : Fin m, g x • π ^ (x : ℕ) = 0 := hg_sum
      rw [hsum0] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hlt_self := hsub_lt (Finset.univ.erase i₀) (Finset.notMem_erase i₀ Finset.univ)
    rw [herase_eq, norm_neg] at hlt_self
    exact lt_irrefl _ hlt_self
  have hge : m ≤ (minpoly E π).natDegree := by
    rw [← IntermediateField.adjoin.finrank hπ_int]
    let genπ : (E⟮π⟯ : IntermediateField E (SpectralAlgClosure K)) :=
      IntermediateField.AdjoinSimple.gen E π
    have hli_sub : LinearIndependent E (fun i : Fin m ↦ genπ ^ (i : ℕ)) := by
      refine LinearIndependent.of_comp
        (E⟮π⟯ : IntermediateField E (SpectralAlgClosure K)).val.toLinearMap ?_
      exact hli
    simpa only [Fintype.card_fin] using hli_sub.fintype_card_le_finrank
  exact le_antisymm hle hge

private theorem isPerfectoidField_bot (p : ℕ) [Fact p.Prime] (K : Type u)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K] :
    have _instFinBot : FiniteDimensional K (⊥ : IntermediateField K (SpectralAlgClosure K)) :=
      TameTower.bot.finiteDimensional (p := p)
    IsPerfectoidField p (⊥ : IntermediateField K (SpectralAlgClosure K)) := by
  let B := (⊥ : IntermediateField K (SpectralAlgClosure K))
  have _instFinBot : FiniteDimensional K B := TameTower.bot.finiteDimensional (p := p)
  refine isPerfectoidField_iff.mpr ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨x₀, hx₀1, hx₀ε⟩ := IsPerfectoidField.exists_one_lt_norm_lt p (K := K) hε
    refine ⟨algebraMap K B x₀, ?_, ?_⟩
    · rwa [norm_algebraMap']
    · rwa [norm_algebraMap']
  · rw [← map_natCast (algebraMap K B) p, norm_algebraMap']
    exact IsPerfectoidField.norm_natCast_lt_one p K
  · intro zMod
    obtain ⟨xPB, rfl⟩ := Ideal.Quotient.mk_surjective zMod
    obtain ⟨k, hk⟩ := (botAlgEquiv K).surjective (xPB : B)
    have hk_eq : algebraMap K B k = (xPB : B) := hk
    have hk_le : ‖k‖ ≤ 1 := by
      rw [← norm_algebraMap' B k, hk_eq]
      exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp xPB.2)
    obtain ⟨y₀, hy₀_le, hy₀_diff⟩ := exists_norm_sub_pow_le_natCast p K hk_le
    let y : B := algebraMap K B y₀
    have hy_le : ‖y‖ ≤ 1 := by
      dsimp only [y]
      rwa [norm_algebraMap']
    let I : Ideal (powerBoundedSubring B) := Ideal.span {(p : powerBoundedSubring B)}
    let yPB : powerBoundedSubring B :=
      ⟨y, mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr hy_le)⟩
    refine ⟨Ideal.Quotient.mk I yPB, ?_⟩
    change (Ideal.Quotient.mk I yPB) ^ p = Ideal.Quotient.mk I xPB
    rw [← (Ideal.Quotient.mk I).map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton,
      powerBoundedSubring.dvd_iff_norm_le]
    change ‖(xPB : B) - y ^ p‖ ≤ ‖(p : B)‖
    rw [← hk_eq]
    dsimp only [y]
    rw [← map_pow, ← map_sub, norm_algebraMap', ← map_natCast (algebraMap K B) p, norm_algebraMap']
    exact hy₀_diff

/-- Every `E` in `TameTower p K` is a perfectoid field at `p`, and `E / K` has Henselian defect
`1`. -/
theorem TameTower.henselianDefect_and_isPerfectoidField {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E) :
    have _instFinE : FiniteDimensional K E := hE.finiteDimensional
    ValuationSubring.henselianDefect (valuationSubring_comap_algebraMap K E) = 1 ∧
      IsPerfectoidField p E := by
  induction hE with
  | bot =>
    let B := (⊥ : IntermediateField K (SpectralAlgClosure K))
    have _instFinBot : FiniteDimensional K B := TameTower.bot.finiteDimensional (p := p)
    have _instHensK : HenselianLocalRing (valuationSubring K) :=
      henselianLocalRing_valuationSubring K
    have hfin1 : Module.finrank K B = 1 := by
      rw [← LinearEquiv.finrank_eq (botAlgEquiv K).toLinearEquiv, Module.finrank_self]
    have hKB := valuationSubring_comap_algebraMap K B
    have host := ValuationSubring.finrank_eq_henselianDefect_mul hKB
    rw [hfin1, mul_assoc] at host
    exact ⟨Nat.eq_one_of_mul_eq_one_right host.symm, isPerfectoidField_bot p K⟩
  | @unramified E₀ hE₀ α hα g hg_mon hg_irr hg_eval ih =>
    have _instFinE₀ : FiniteDimensional K E₀ := hE₀.finiteDimensional
    obtain ⟨hdefE₀, _instPerfE₀⟩ := ih
    let E' := adjoinSubfield E₀ α
    have _instFinE' : FiniteDimensional K E' := finiteDimensional_adjoinSubfield E₀ α
    let _instNA : NormedAlgebra E₀ E' := normedAlgebraOfLe (le_adjoinSubfield E₀ α)
    have _instST : IsScalarTower K E₀ E' :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let pb := adjoinSubfieldPowerBasis E₀ α
    have _instFinStep : FiniteDimensional E₀ E' := pb.finite
    have hpb_norm : ‖pb.gen‖ ≤ 1 := by
      change ‖(pb.gen : SpectralAlgClosure K)‖ ≤ 1
      rwa [adjoinSubfieldPowerBasis_gen]
    have hg_deg : g.natDegree = pb.dim := unramified_step_dim_eq E₀ hg_mon hg_irr hg_eval
    have hg_eval_pb : (g.map ((algebraMap E₀ E').comp (valuationSubring E₀).subtype)).eval
        pb.gen = 0 := by
      apply E'.val.toRingHom.injective
      rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
      have hcomp : E'.val.toRingHom.comp ((algebraMap E₀ E').comp (valuationSubring E₀).subtype) =
          (algebraMap E₀ (SpectralAlgClosure K)).comp (valuationSubring E₀).subtype := by
        ext x
        rfl
      rw [hcomp, show E'.val.toRingHom pb.gen = α from adjoinSubfieldPowerBasis_gen E₀ α]
      exact hg_eval
    obtain ⟨hdefStep, hperfE'⟩ :=
      henselianDefect_and_isPerfectoidField_of_unramified_step p pb hpb_norm hg_mon hg_deg
        hg_eval_pb hg_irr
    have _instHensK : HenselianLocalRing (valuationSubring K) :=
      henselianLocalRing_valuationSubring K
    have htower := ValuationSubring.henselianDefect_tower
      (valuationSubring_comap_algebraMap K E₀)
      (valuationSubring_comap_algebraMap E₀ E')
      (valuationSubring_comap_algebraMap K E')
    rw [hdefE₀, hdefStep, mul_one] at htower
    exact ⟨htower, hperfE'⟩
  | @radical E₀ hE₀ π m b hπ0 hb0 hm hcop hpow hcoset ih =>
    have _instFinE₀ : FiniteDimensional K E₀ := hE₀.finiteDimensional
    obtain ⟨hdefE₀, _instPerfE₀⟩ := ih
    let E' := adjoinSubfield E₀ π
    have _instFinE' : FiniteDimensional K E' := finiteDimensional_adjoinSubfield E₀ π
    let _instNA : NormedAlgebra E₀ E' := normedAlgebraOfLe (le_adjoinSubfield E₀ π)
    have _instST : IsScalarTower K E₀ E' :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let pb := adjoinSubfieldPowerBasis E₀ π
    have _instFinStep : FiniteDimensional E₀ E' := pb.finite
    have hpb_dim : pb.dim = m := radical_step_dim_eq E₀ hπ0 hm hpow hcoset
    have hpb_ne : pb.gen ≠ 0 := by
      intro h0
      apply hπ0
      rw [← adjoinSubfieldPowerBasis_gen E₀ π, h0, ZeroMemClass.coe_zero]
    have hpb_cop : Nat.Coprime pb.dim p := hpb_dim ▸ hcop
    have hpb_pow : pb.gen ^ pb.dim = algebraMap E₀ E' b := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, adjoinSubfieldPowerBasis_gen, hpb_dim]
      exact hpow
    have hpb_coset : ∀ k, 1 ≤ k → k < pb.dim → ∀ c : E₀, ‖pb.gen‖ ^ k ≠ ‖c‖ := by
      intro k hk1 hk_lt c
      rw [hpb_dim] at hk_lt
      change ‖(pb.gen : SpectralAlgClosure K)‖ ^ k ≠ ‖c‖
      rw [adjoinSubfieldPowerBasis_gen]
      exact hcoset k hk1 hk_lt c
    obtain ⟨hdefStep, hperfE'⟩ :=
      henselianDefect_and_isPerfectoidField_of_radical_step p pb hpb_ne hb0 hpb_cop hpb_pow
        hpb_coset
    have _instHensK : HenselianLocalRing (valuationSubring K) :=
      henselianLocalRing_valuationSubring K
    have htower := ValuationSubring.henselianDefect_tower
      (valuationSubring_comap_algebraMap K E₀)
      (valuationSubring_comap_algebraMap E₀ E')
      (valuationSubring_comap_algebraMap K E')
    rw [hdefE₀, hdefStep, mul_one] at htower
    exact ⟨htower, hperfE'⟩

/-- Every `E` in `TameTower p K` is a perfectoid field at `p`. -/
theorem TameTower.isPerfectoidField {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E) :
    have _instFinE : FiniteDimensional K E := hE.finiteDimensional
    IsPerfectoidField p E :=
  hE.henselianDefect_and_isPerfectoidField.2

/-- Every `E` in `TameTower p K` has Henselian defect `1` over `K`. -/
theorem TameTower.henselianDefect_eq_one {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E) :
    have _instFinE : FiniteDimensional K E := hE.finiteDimensional
    ValuationSubring.henselianDefect (valuationSubring_comap_algebraMap K E) = 1 :=
  hE.henselianDefect_and_isPerfectoidField.1

/-- Over a characteristic-zero perfectoid field `K`, every `E` in `TameTower p K` has
`FiniteDimensional (Tilt p K) (Tilt p E)` and `[Tilt p E : Tilt p K] = [E : K]`. -/
theorem TameTower.tilt_finiteDimensional_and_finrank {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    [IsPerfectoidField p K] {E : IntermediateField K (SpectralAlgClosure K)}
    (hE : TameTower p K E) :
    have _instFinE : FiniteDimensional K E := hE.finiteDimensional
    have _instPerfE : IsPerfectoidField p E := hE.isPerfectoidField
    let _instAlgTilt : Algebra (Tilt p K) (Tilt p E) := (Tilt.mapAlgebra p K E).toAlgebra
    FiniteDimensional (Tilt p K) (Tilt p E) ∧
      Module.finrank (Tilt p K) (Tilt p E) = Module.finrank K E := by
  induction hE with
  | bot =>
    let B := (⊥ : IntermediateField K (SpectralAlgClosure K))
    have _instFinB : FiniteDimensional K B := TameTower.bot.finiteDimensional (p := p)
    have _instPerfB : IsPerfectoidField p B := TameTower.bot.isPerfectoidField
    let _instAlgTilt : Algebra (Tilt p K) (Tilt p B) := (Tilt.mapAlgebra p K B).toAlgebra
    let gInv : B →+* K := (botAlgEquiv K).symm.toRingHom
    have hgInv_iso : Isometry gInv := Isometry.of_dist_eq fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      have heq : algebraMap K B (gInv (x - y)) = x - y := (botAlgEquiv K).apply_symm_apply (x - y)
      rw [← norm_algebraMap' B (gInv (x - y)), heq]
    let invTilt : Tilt p B →+* Tilt p K := Tilt.mapHom p gInv hgInv_iso.continuous
    have hright : ∀ y : Tilt p B, Tilt.mapAlgebra p K B (invTilt y) = y := by
      intro y
      have hcomp_id : (algebraMap K B).comp gInv = RingHom.id B :=
        RingHom.ext fun z ↦ (botAlgEquiv K).apply_symm_apply z
      have h1 := Tilt.mapHom_comp p gInv hgInv_iso.continuous (algebraMap K B)
        (continuous_algebraMap K B)
      have h2 : Tilt.mapHom p ((algebraMap K B).comp gInv)
          ((continuous_algebraMap K B).comp hgInv_iso.continuous) =
          Tilt.mapHom p (RingHom.id B) continuous_id := by
        simp only [hcomp_id]
      rw [Tilt.mapHom_id] at h2
      change ((Tilt.mapAlgebra p K B).comp invTilt) y = y
      dsimp only [invTilt]
      rw [Tilt.mapAlgebra_def, ← h1, h2, RingHom.id_apply]
    let eTilt : Tilt p K ≃ₐ[Tilt p K] Tilt p B :=
      AlgEquiv.ofBijective (Algebra.ofId (Tilt p K) (Tilt p B))
        ⟨(Tilt.mapAlgebra p K B).injective, fun y ↦ ⟨invTilt y, hright y⟩⟩
    have hfinB : Module.finrank K B = 1 := by
      rw [← LinearEquiv.finrank_eq (botAlgEquiv K).toLinearEquiv, Module.finrank_self]
    refine ⟨Module.Finite.equiv eTilt.toLinearEquiv, ?_⟩
    rw [← LinearEquiv.finrank_eq eTilt.toLinearEquiv, Module.finrank_self, hfinB]
  | @unramified E₀ hE₀ α hα g hg_mon hg_irr hg_eval ih =>
    have _instFinE₀ : FiniteDimensional K E₀ := hE₀.finiteDimensional
    have _instPerfE₀ : IsPerfectoidField p E₀ := hE₀.isPerfectoidField
    let E' := adjoinSubfield E₀ α
    have _instFinE' : FiniteDimensional K E' :=
      (hE₀.unramified α hα g hg_mon hg_irr hg_eval).finiteDimensional
    have _instPerfE' : IsPerfectoidField p E' :=
      (hE₀.unramified α hα g hg_mon hg_irr hg_eval).isPerfectoidField
    let _instNA : NormedAlgebra E₀ E' := normedAlgebraOfLe (le_adjoinSubfield E₀ α)
    have _instST : IsScalarTower K E₀ E' :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let pb := adjoinSubfieldPowerBasis E₀ α
    have _instFinStep : FiniteDimensional E₀ E' := pb.finite
    have hpb_norm : ‖pb.gen‖ ≤ 1 := by
      change ‖(pb.gen : SpectralAlgClosure K)‖ ≤ 1
      rwa [adjoinSubfieldPowerBasis_gen]
    have hg_deg : g.natDegree = pb.dim := unramified_step_dim_eq E₀ hg_mon hg_irr hg_eval
    have hg_eval_pb : (g.map ((algebraMap E₀ E').comp (valuationSubring E₀).subtype)).eval
        pb.gen = 0 := by
      apply E'.val.toRingHom.injective
      rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
      have hcomp : E'.val.toRingHom.comp ((algebraMap E₀ E').comp (valuationSubring E₀).subtype) =
          (algebraMap E₀ (SpectralAlgClosure K)).comp (valuationSubring E₀).subtype := by
        ext x
        rfl
      rw [hcomp, show E'.val.toRingHom pb.gen = α from adjoinSubfieldPowerBasis_gen E₀ α]
      exact hg_eval
    let _instAlgKE₀ : Algebra (Tilt p K) (Tilt p E₀) := (Tilt.mapAlgebra p K E₀).toAlgebra
    let _instAlgE₀E' : Algebra (Tilt p E₀) (Tilt p E') := (Tilt.mapAlgebra p E₀ E').toAlgebra
    let _instAlgKE' : Algebra (Tilt p K) (Tilt p E') := (Tilt.mapAlgebra p K E').toAlgebra
    have _instSTTilt : IsScalarTower (Tilt p K) (Tilt p E₀) (Tilt p E') :=
      IsScalarTower.of_algebraMap_eq' (Tilt.mapAlgebra_comp p K E₀ E').symm
    obtain ⟨_instFinTiltE₀, hfinE₀⟩ := ih
    obtain ⟨_instFinTiltStep, hfinStep⟩ :=
      Tilt.finiteDimensional_and_finrank_of_unramified_step p pb hpb_norm hg_mon hg_deg
        hg_eval_pb hg_irr
    refine ⟨FiniteDimensional.trans (Tilt p K) (Tilt p E₀) (Tilt p E'), ?_⟩
    rw [← Module.finrank_mul_finrank (Tilt p K) (Tilt p E₀) (Tilt p E'), hfinE₀, hfinStep,
      Module.finrank_mul_finrank K E₀ E']
  | @radical E₀ hE₀ π m b hπ0 hb0 hm hcop hpow hcoset ih =>
    have _instFinE₀ : FiniteDimensional K E₀ := hE₀.finiteDimensional
    have _instPerfE₀ : IsPerfectoidField p E₀ := hE₀.isPerfectoidField
    let E' := adjoinSubfield E₀ π
    have _instFinE' : FiniteDimensional K E' :=
      (hE₀.radical π m b hπ0 hb0 hm hcop hpow hcoset).finiteDimensional
    have _instPerfE' : IsPerfectoidField p E' :=
      (hE₀.radical π m b hπ0 hb0 hm hcop hpow hcoset).isPerfectoidField
    let _instNA : NormedAlgebra E₀ E' := normedAlgebraOfLe (le_adjoinSubfield E₀ π)
    have _instST : IsScalarTower K E₀ E' :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let pb := adjoinSubfieldPowerBasis E₀ π
    have _instFinStep : FiniteDimensional E₀ E' := pb.finite
    have hpb_dim : pb.dim = m := radical_step_dim_eq E₀ hπ0 hm hpow hcoset
    have hpb_ne : pb.gen ≠ 0 := by
      intro h0
      apply hπ0
      rw [← adjoinSubfieldPowerBasis_gen E₀ π, h0, ZeroMemClass.coe_zero]
    have hpb_cop : Nat.Coprime pb.dim p := hpb_dim ▸ hcop
    have hpb_pow : pb.gen ^ pb.dim = algebraMap E₀ E' b := by
      apply Subtype.ext
      rw [SubmonoidClass.coe_pow, adjoinSubfieldPowerBasis_gen, hpb_dim]
      exact hpow
    have hpb_coset : ∀ k, 1 ≤ k → k < pb.dim → ∀ c : E₀, ‖pb.gen‖ ^ k ≠ ‖c‖ := by
      intro k hk1 hk_lt c
      rw [hpb_dim] at hk_lt
      change ‖(pb.gen : SpectralAlgClosure K)‖ ^ k ≠ ‖c‖
      rw [adjoinSubfieldPowerBasis_gen]
      exact hcoset k hk1 hk_lt c
    let _instAlgKE₀ : Algebra (Tilt p K) (Tilt p E₀) := (Tilt.mapAlgebra p K E₀).toAlgebra
    let _instAlgE₀E' : Algebra (Tilt p E₀) (Tilt p E') := (Tilt.mapAlgebra p E₀ E').toAlgebra
    let _instAlgKE' : Algebra (Tilt p K) (Tilt p E') := (Tilt.mapAlgebra p K E').toAlgebra
    have _instSTTilt : IsScalarTower (Tilt p K) (Tilt p E₀) (Tilt p E') :=
      IsScalarTower.of_algebraMap_eq' (Tilt.mapAlgebra_comp p K E₀ E').symm
    obtain ⟨_instFinTiltE₀, hfinE₀⟩ := ih
    obtain ⟨_instFinTiltStep, hfinStep⟩ :=
      Tilt.finiteDimensional_and_finrank_of_radical_step p pb hpb_ne hb0 hpb_cop hpb_pow hpb_coset
    refine ⟨FiniteDimensional.trans (Tilt p K) (Tilt p E₀) (Tilt p E'), ?_⟩
    rw [← Module.finrank_mul_finrank (Tilt p K) (Tilt p E₀) (Tilt p E'), hfinE₀, hfinStep,
      Module.finrank_mul_finrank K E₀ E']

end TowerProps

/-! ### 3. Directedness (`TameTower.sup`) and Exhaustiveness (`TameTower.of_isDefectless`) -/

section DirectedAndExhaustive

attribute [local instance]
  nontriviallyNormedFieldSpectralAlgClosure
  normedAlgebraSpectralAlgClosure
  isUltrametricDistSpectralAlgClosure
  isAlgClosedSpectralAlgClosure
  isAlgebraicSpectralAlgClosure
  charZeroSpectralAlgClosure
  isUltrametricDistIntermediateField
  completeSpaceIntermediateField
  charZeroIntermediateField
  normedAlgebraSpectralAlgClosureOfIntermediateField

private theorem extRamificationIndex_eq_one_of_unramified_step {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (E : IntermediateField K (SpectralAlgClosure K)) [FiniteDimensional K E]
    (α : SpectralAlgClosure K) (hα : ‖α‖ ≤ 1) (g : (valuationSubring E)[X])
    (hg_mon : g.Monic) (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring E))))
    (hg_eval : (g.map ((algebraMap E (SpectralAlgClosure K)).comp
      (valuationSubring E).subtype)).eval α = 0) :
    let E' := adjoinSubfield E α
    let _instNA : NormedAlgebra E E' := normedAlgebraOfLe (le_adjoinSubfield E α)
    ValuationSubring.extRamificationIndex (valuationSubring_comap_algebraMap E E') = 1 := by
  let E' := adjoinSubfield E α
  have _instFinE' : FiniteDimensional K E' := finiteDimensional_adjoinSubfield E α
  let _instNA : NormedAlgebra E E' := normedAlgebraOfLe (le_adjoinSubfield E α)
  let pb := adjoinSubfieldPowerBasis E α
  have _instFinStep : FiniteDimensional E E' := pb.finite
  have hpb_norm : ‖pb.gen‖ ≤ 1 := by
    change ‖(pb.gen : SpectralAlgClosure K)‖ ≤ 1
    rwa [adjoinSubfieldPowerBasis_gen]
  have hg_deg : g.natDegree = pb.dim := unramified_step_dim_eq E hg_mon hg_irr hg_eval
  have hg_eval_pb : (g.map ((algebraMap E E').comp (valuationSubring E).subtype)).eval
      pb.gen = 0 := by
    apply E'.val.toRingHom.injective
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map]
    have hcomp : E'.val.toRingHom.comp ((algebraMap E E').comp (valuationSubring E).subtype) =
        (algebraMap E (SpectralAlgClosure K)).comp (valuationSubring E).subtype := by
      ext x
      rfl
    rw [hcomp, show E'.val.toRingHom pb.gen = α from adjoinSubfieldPowerBasis_gen E α]
    exact hg_eval
  let AE := valuationSubring E
  let AE' := valuationSubring E'
  let hEE' := valuationSubring_comap_algebraMap E E'
  let _instAlgRes : Algebra (ResidueField AE) (ResidueField AE') :=
    (ValuationSubring.residueFieldMap hEE').toAlgebra
  have _instFinRes : FiniteDimensional (ResidueField AE) (ResidueField AE') :=
    ValuationSubring.finiteDimensional_residueField_of_comap_eq hEE'
  let α₀ : AE' := ⟨pb.gen, mem_valuationSubring_iff.mpr hpb_norm⟩
  let αBar : ResidueField AE' := IsLocalRing.residue AE' α₀
  let gBar : (ResidueField AE)[X] := g.map (IsLocalRing.residue AE)
  have hgBar_mon : gBar.Monic := hg_mon.map _
  have hgBar_deg : gBar.natDegree = pb.dim := (hg_mon.natDegree_map _).trans hg_deg
  have hgE'_eval : (g.map (ValuationSubring.restrictAlgebraMap hEE')).eval α₀ = 0 := by
    apply Subtype.ext
    have hmap_sub : (g.map (ValuationSubring.restrictAlgebraMap hEE')).map AE'.subtype =
        g.map ((algebraMap E E').comp AE.subtype) := by
      rw [Polynomial.map_map]
      rfl
    change ((AE'.subtype ((g.map (ValuationSubring.restrictAlgebraMap hEE')).eval α₀))) = 0
    rw [← Polynomial.eval_map_apply, hmap_sub]
    exact hg_eval_pb
  have hgBar_aeval : Polynomial.aeval αBar gBar = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (ResidueField AE) (ResidueField AE')).comp (IsLocalRing.residue AE) =
        (IsLocalRing.residue AE').comp (ValuationSubring.restrictAlgebraMap hEE') := by
      ext x
      exact ValuationSubring.residueFieldMap_residue hEE' x
    rw [hcomp, ← Polynomial.eval₂_map, Polynomial.eval₂_hom, hgE'_eval, map_zero]
  have hgBar_min : gBar = minpoly (ResidueField AE) αBar :=
    minpoly.eq_of_irreducible_of_monic hg_irr hgBar_aeval hgBar_mon
  have hf_ge : pb.dim ≤ ValuationSubring.inertiaDegree hEE' := by
    rw [ValuationSubring.inertiaDegree_def, ← hgBar_deg, hgBar_min,
      ← IntermediateField.adjoin.finrank ⟨gBar, hgBar_mon, hgBar_aeval⟩]
    have _instSTRes : IsScalarTower (ResidueField AE) (ResidueField AE)⟮αBar⟯ (ResidueField AE') :=
      inferInstance
    rw [← Module.finrank_mul_finrank (ResidueField AE) (ResidueField AE)⟮αBar⟯ (ResidueField AE')]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hef_le := ValuationSubring.extRamificationIndex_mul_inertiaDegree_le_finrank hEE'
  rw [pb.finrank] at hef_le
  have he_pos := ValuationSubring.extRamificationIndex_pos hEE'
  have hpb_pos := pb.dim_pos
  nlinarith

private theorem exists_unramified_tower_lift {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {F₀ M : IntermediateField K (SpectralAlgClosure K)} (hF₀ : TameTower p K F₀)
    (hF₀M : F₀ ≤ M) [FiniteDimensional K M] (α₀ : valuationSubring M) :
    ∃ (β₀ : valuationSubring M),
      β₀ - α₀ ∈ maximalIdeal (valuationSubring M) ∧
        TameTower p K (adjoinSubfield F₀ ((β₀ : M) : SpectralAlgClosure K)) ∧
        (let N := adjoinSubfield F₀ ((β₀ : M) : SpectralAlgClosure K)
          let _instNA : NormedAlgebra F₀ N :=
            normedAlgebraOfLe (le_adjoinSubfield F₀ ((β₀ : M) : SpectralAlgClosure K))
          ValuationSubring.extRamificationIndex (valuationSubring_comap_algebraMap F₀ N) = 1) := by
  have _instFinF₀ : FiniteDimensional K F₀ := hF₀.finiteDimensional
  have _instPerfF₀ : IsPerfectoidField p F₀ := hF₀.isPerfectoidField
  let _instNAF₀M : NormedAlgebra F₀ M := normedAlgebraOfLe hF₀M
  have _instSTF₀M : IsScalarTower K F₀ M := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _instFinStepM : FiniteDimensional F₀ M := FiniteDimensional.right K F₀ M
  let AF₀ := valuationSubring F₀
  let AM := valuationSubring M
  have _instHensAM : HenselianLocalRing AM := henselianLocalRing_valuationSubring M
  have _instPerfResF₀ : PerfectField (ResidueField AF₀) := perfectField_residueField p F₀
  let hF₀M_val := valuationSubring_comap_algebraMap F₀ M
  let _instAlgResF₀M : Algebra (ResidueField AF₀) (ResidueField AM) :=
    (ValuationSubring.residueFieldMap hF₀M_val).toAlgebra
  have _instFinResF₀M : FiniteDimensional (ResidueField AF₀) (ResidueField AM) :=
    ValuationSubring.finiteDimensional_residueField_of_comap_eq hF₀M_val
  let αBar : ResidueField AM := IsLocalRing.residue AM α₀
  have hαBar_int : IsIntegral (ResidueField AF₀) αBar := Algebra.IsIntegral.isIntegral αBar
  let hBar : (ResidueField AF₀)[X] := minpoly (ResidueField AF₀) αBar
  have hhBar_mon : hBar.Monic := minpoly.monic hαBar_int
  have hhBar_irr : Irreducible hBar := minpoly.irreducible hαBar_int
  have hhBar_sep : hBar.Separable := PerfectField.separable_of_irreducible hhBar_irr
  obtain ⟨H, hH_mon, hH_map, _⟩ :=
    exists_monic_map_eq_residue_valuationSubring AF₀ hBar hhBar_mon
  let HM : AM[X] := H.map (ValuationSubring.restrictAlgebraMap hF₀M_val)
  have hHM_mon : HM.Monic := hH_mon.map _
  have hres_comp : (IsLocalRing.residue AM).comp (ValuationSubring.restrictAlgebraMap hF₀M_val) =
      (algebraMap (ResidueField AF₀) (ResidueField AM)).comp (IsLocalRing.residue AF₀) := by
    ext x
    exact (ValuationSubring.residueFieldMap_residue hF₀M_val x).symm
  have hhBar_aeval : Polynomial.aeval αBar hBar = 0 := minpoly.aeval (ResidueField AF₀) αBar
  have hhBar_der_ne : Polynomial.aeval αBar hBar.derivative ≠ 0 := by
    intro hder0
    obtain ⟨uP, vP, huvP⟩ := hhBar_sep
    have h1 := congrArg (Polynomial.aeval αBar) huvP
    rw [map_add, map_mul, map_mul, hhBar_aeval, hder0, mul_zero, mul_zero, add_zero, map_one] at h1
    exact zero_ne_one h1
  have hHM_eval_max : HM.eval α₀ ∈ maximalIdeal AM := by
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.eval₂_hom, Polynomial.eval₂_map,
      hres_comp, ← Polynomial.eval₂_map, hH_map]
    exact hhBar_aeval
  have hHM_der_unit : IsUnit (HM.derivative.eval α₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    have hder_map : HM.derivative.map (IsLocalRing.residue AM) =
        hBar.derivative.map (algebraMap (ResidueField AF₀) (ResidueField AM)) := by
      rw [← Polynomial.derivative_map, ← Polynomial.derivative_map]
      congr 1
      rw [Polynomial.map_map, hres_comp, ← Polynomial.map_map, hH_map]
    rw [← Polynomial.eval_map_apply (IsLocalRing.residue AM), hder_map,
      Polynomial.eval_map_algebraMap]
    exact hhBar_der_ne
  obtain ⟨β₀, hβ₀_root, hβ₀_mem⟩ :=
    HenselianLocalRing.is_henselian HM hHM_mon α₀ hHM_eval_max hHM_der_unit
  let β : SpectralAlgClosure K := ((β₀ : M) : SpectralAlgClosure K)
  have hβ_norm : ‖β‖ ≤ 1 := (mem_valuationSubring_iff (K := M)).mp β₀.2
  have hH_eval_β :
      (H.map ((algebraMap F₀ (SpectralAlgClosure K)).comp AF₀.subtype)).eval β = 0 := by
    have hmap_sub : HM.map (M.val.toRingHom.comp AM.subtype) =
        H.map ((algebraMap F₀ (SpectralAlgClosure K)).comp AF₀.subtype) := by
      rw [Polynomial.map_map]
      rfl
    rw [← hmap_sub]
    change (HM.map (M.val.toRingHom.comp AM.subtype)).eval
      ((M.val.toRingHom.comp AM.subtype) β₀) = 0
    rw [Polynomial.eval_map_apply, hβ₀_root.eq_zero, map_zero]
  exact ⟨β₀, hβ₀_mem,
    TameTower.unramified hF₀ β hβ_norm H hH_mon (hH_map.symm ▸ hhBar_irr) hH_eval_β,
    extRamificationIndex_eq_one_of_unramified_step F₀ β hβ_norm H hH_mon
      (hH_map.symm ▸ hhBar_irr) hH_eval_β⟩

private theorem mem_of_hensel_unique_root {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    {N M : IntermediateField K (SpectralAlgClosure K)} (hNM : N ≤ M)
    [FiniteDimensional K N]
    (gN : (valuationSubring N)[X]) (hgN_mon : gN.Monic) (βN : valuationSubring N)
    (α₀ : valuationSubring M) :
    let _instNANM : NormedAlgebra N M := normedAlgebraOfLe hNM
    let hNM_val := valuationSubring_comap_algebraMap N M
    let gM := gN.map (ValuationSubring.restrictAlgebraMap hNM_val)
    gM.eval α₀ = 0 →
      IsUnit (gM.derivative.eval α₀) →
      ValuationSubring.restrictAlgebraMap hNM_val βN - α₀ ∈ maximalIdeal (valuationSubring M) →
      ((α₀ : M) : SpectralAlgClosure K) ∈ N := by
  intro _instNANM hNM_val gM hgM_eval_α₀ hgM_der_unit hβ_sub_α
  let AN := valuationSubring N
  let AM := valuationSubring M
  have _instHensAN : HenselianLocalRing AN := henselianLocalRing_valuationSubring N
  let β₀ : AM := ValuationSubring.restrictAlgebraMap hNM_val βN
  have hβ_eq_α_res : IsLocalRing.residue AM β₀ = IsLocalRing.residue AM α₀ := by
    rw [← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr hβ_sub_α
  have hgN_eval_max : gN.eval βN ∈ maximalIdeal AN := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    apply (ValuationSubring.residueFieldMap hNM_val).injective
    rw [map_zero, ValuationSubring.residueFieldMap_residue, ← Polynomial.eval_map_apply,
      ← Polynomial.eval_map_apply (IsLocalRing.residue AM), hβ_eq_α_res,
      Polynomial.eval_map_apply (IsLocalRing.residue AM), hgM_eval_α₀, map_zero]
  have hgN_der_unit : IsUnit (gN.derivative.eval βN) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    intro h0
    have h0M := congrArg (ValuationSubring.residueFieldMap hNM_val) h0
    rw [map_zero, ValuationSubring.residueFieldMap_residue, ← Polynomial.eval_map_apply,
      ← Polynomial.derivative_map, ← Polynomial.eval_map_apply (IsLocalRing.residue AM),
      hβ_eq_α_res, Polynomial.eval_map_apply (IsLocalRing.residue AM)] at h0M
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hgM_der_unit) h0M
  obtain ⟨α₁N, hα₁N_root, hα₁N_mem⟩ :=
    HenselianLocalRing.is_henselian gN hgN_mon βN hgN_eval_max hgN_der_unit
  let α₁M : AM := ValuationSubring.restrictAlgebraMap hNM_val α₁N
  have hgM_eval_α₁M : gM.eval α₁M = 0 := by
    rw [Polynomial.eval_map_apply, hα₁N_root.eq_zero, map_zero]
  have hα₁M_sub_β₀ : α₁M - β₀ ∈ maximalIdeal AM := by
    dsimp only [α₁M, β₀]
    rw [← map_sub]
    rw [← IsLocalRing.residue_eq_zero_iff] at hα₁N_mem ⊢
    rw [← ValuationSubring.residueFieldMap_residue hNM_val, hα₁N_mem,
      (ValuationSubring.residueFieldMap hNM_val).map_zero]
  have hnot_unit_sub : ¬ IsUnit (α₀ - α₁M) := by
    intro hu
    have hmem : α₀ - α₁M ∈ maximalIdeal AM := by
      have hsplit : α₀ - α₁M = -(β₀ - α₀) - (α₁M - β₀) := by ring
      rw [hsplit]
      exact (maximalIdeal AM).sub_mem ((maximalIdeal AM).neg_mem hβ_sub_α) hα₁M_sub_β₀
    exact (IsLocalRing.notMem_maximalIdeal.mpr hu) hmem
  have hα₀_eq : α₀ = α₁M :=
    IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hgM_eval_α₀ hgM_eval_α₁M hnot_unit_sub
      hgM_der_unit
  have hval_eq : ((α₀ : M) : SpectralAlgClosure K) = ((α₁N : N) : SpectralAlgClosure K) :=
    congrArg (fun z : AM ↦ ((z : M) : SpectralAlgClosure K)) hα₀_eq
  rw [hval_eq]
  exact (α₁N : N).2

private theorem unramified_of_le {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E₀ F₀ : IntermediateField K (SpectralAlgClosure K)} (hE₀ : TameTower p K E₀)
    (hF₀ : TameTower p K F₀) (hE₀F₀ : E₀ ≤ F₀) (α : SpectralAlgClosure K) (hα : ‖α‖ ≤ 1)
    (g : (valuationSubring E₀)[X]) (hg_mon : g.Monic)
    (hg_irr : Irreducible (g.map (IsLocalRing.residue (valuationSubring E₀))))
    (hg_eval : (g.map ((algebraMap E₀ (SpectralAlgClosure K)).comp
      (valuationSubring E₀).subtype)).eval α = 0) :
    TameTower p K (adjoinSubfield F₀ α) := by
  have _instFinE₀ : FiniteDimensional K E₀ := hE₀.finiteDimensional
  have _instPerfE₀ : IsPerfectoidField p E₀ := hE₀.isPerfectoidField
  have _instFinF₀ : FiniteDimensional K F₀ := hF₀.finiteDimensional
  let M := adjoinSubfield F₀ α
  have _instFinM : FiniteDimensional K M := finiteDimensional_adjoinSubfield F₀ α
  let AE₀ := valuationSubring E₀
  let AM := valuationSubring M
  have _instPerfResE₀ : PerfectField (ResidueField AE₀) := perfectField_residueField p E₀
  let α₀ : AM := ⟨⟨α, mem_adjoinSubfield_self F₀ α⟩, mem_valuationSubring_iff.mpr hα⟩
  let αBar : ResidueField AM := IsLocalRing.residue AM α₀
  obtain ⟨β₀, hβ₀_mem, hN_tower, _⟩ :=
    exists_unramified_tower_lift hF₀ (le_adjoinSubfield F₀ α) α₀
  let β : SpectralAlgClosure K := ((β₀ : M) : SpectralAlgClosure K)
  have hβ_norm : ‖β‖ ≤ 1 := (mem_valuationSubring_iff (K := M)).mp β₀.2
  let N := adjoinSubfield F₀ β
  have _instFinN : FiniteDimensional K N := hN_tower.finiteDimensional
  have hNM : N ≤ M := adjoinSubfield_le_iff.mpr ⟨le_adjoinSubfield F₀ α, (β₀ : M).2⟩
  let AN := valuationSubring N
  let _instNANM : NormedAlgebra N M := normedAlgebraOfLe hNM
  let _instNAE₀N : NormedAlgebra E₀ N := normedAlgebraOfLe (hE₀F₀.trans (le_adjoinSubfield F₀ β))
  let _instNAE₀M : NormedAlgebra E₀ M := normedAlgebraOfLe (hE₀F₀.trans (le_adjoinSubfield F₀ α))
  let hNM_val := valuationSubring_comap_algebraMap N M
  let hE₀N_val := valuationSubring_comap_algebraMap E₀ N
  let hE₀M_val := valuationSubring_comap_algebraMap E₀ M
  let gN : AN[X] := g.map (ValuationSubring.restrictAlgebraMap hE₀N_val)
  let gM : AM[X] := g.map (ValuationSubring.restrictAlgebraMap hE₀M_val)
  have hgN_mon : gN.Monic := hg_mon.map _
  have hgM_eq : gN.map (ValuationSubring.restrictAlgebraMap hNM_val) = gM := by
    dsimp only [gM, gN]
    rw [Polynomial.map_map]
    congr 1
  let βN : AN := ⟨⟨β, mem_adjoinSubfield_self F₀ β⟩, mem_valuationSubring_iff.mpr hβ_norm⟩
  have hβN_to_M : ValuationSubring.restrictAlgebraMap hNM_val βN = β₀ :=
    Subtype.ext (Subtype.ext rfl)
  have hgM_eval_α₀ : gM.eval α₀ = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    have hmap_sub : gM.map (M.val.toRingHom.comp AM.subtype) =
        g.map ((algebraMap E₀ (SpectralAlgClosure K)).comp AE₀.subtype) := by
      rw [Polynomial.map_map]
      rfl
    change ((M.val.toRingHom.comp AM.subtype) (gM.eval α₀)) = 0
    rw [← Polynomial.eval_map_apply, hmap_sub]
    exact hg_eval
  let gBar : (ResidueField AE₀)[X] := g.map (IsLocalRing.residue AE₀)
  have hgBar_sep : gBar.Separable := PerfectField.separable_of_irreducible hg_irr
  let _instAlgResE₀M : Algebra (ResidueField AE₀) (ResidueField AM) :=
    (ValuationSubring.residueFieldMap hE₀M_val).toAlgebra
  have hres_comp_E₀M : (IsLocalRing.residue AM).comp
      (ValuationSubring.restrictAlgebraMap hE₀M_val) =
      (algebraMap (ResidueField AE₀) (ResidueField AM)).comp (IsLocalRing.residue AE₀) := by
    ext x
    exact (ValuationSubring.residueFieldMap_residue hE₀M_val x).symm
  have hgBar_aeval_α : Polynomial.aeval αBar gBar = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hres_comp_E₀M, ← Polynomial.eval₂_map,
      Polynomial.eval₂_hom, hgM_eval_α₀, map_zero]
  have hgBar_der_ne : Polynomial.aeval αBar gBar.derivative ≠ 0 := by
    intro hder0
    obtain ⟨uP, vP, huvP⟩ := hgBar_sep
    have h1 := congrArg (Polynomial.aeval αBar) huvP
    rw [map_add, map_mul, map_mul, hgBar_aeval_α, hder0, mul_zero, mul_zero, add_zero,
      map_one] at h1
    exact zero_ne_one h1
  have hgM_der_unit : IsUnit (gM.derivative.eval α₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
    have hder_map : gM.derivative.map (IsLocalRing.residue AM) =
        gBar.derivative.map (algebraMap (ResidueField AE₀) (ResidueField AM)) := by
      rw [← Polynomial.derivative_map, ← Polynomial.derivative_map]
      congr 1
      rw [Polynomial.map_map, hres_comp_E₀M, ← Polynomial.map_map]
    rw [← Polynomial.eval_map_apply (IsLocalRing.residue AM), hder_map,
      Polynomial.eval_map_algebraMap]
    exact hgBar_der_ne
  have hα_in_N : α ∈ N :=
    mem_of_hensel_unique_root hNM gN hgN_mon βN α₀ (hgM_eq.symm ▸ hgM_eval_α₀)
      (hgM_eq.symm ▸ hgM_der_unit) (hβN_to_M.symm ▸ hβ₀_mem)
  have hMN : adjoinSubfield F₀ α = N :=
    le_antisymm (adjoinSubfield_le_iff.mpr ⟨le_adjoinSubfield F₀ β, hα_in_N⟩) hNM
  rwa [hMN]

private theorem radical_of_le {p : ℕ} [hp : Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E₀ F₀ : IntermediateField K (SpectralAlgClosure K)} (hF₀ : TameTower p K F₀)
    (hE₀F₀ : E₀ ≤ F₀) (π : SpectralAlgClosure K) (m : ℕ) (b : E₀) (hπ0 : π ≠ 0) (hb0 : b ≠ 0)
    (hm : 1 ≤ m) (hcop : Nat.Coprime m p)
    (hpow : π ^ m = algebraMap E₀ (SpectralAlgClosure K) b) :
    TameTower p K (adjoinSubfield F₀ π) := by
  have _instFinF₀ : FiniteDimensional K F₀ := hF₀.finiteDimensional
  have _instPerfF₀ : IsPerfectoidField p F₀ := hF₀.isPerfectoidField
  let bF₀ : F₀ := IntermediateField.inclusion hE₀F₀ b
  have hbF₀_ne : bF₀ ≠ 0 := fun h0 ↦ hb0 ((IntermediateField.inclusion hE₀F₀).injective h0)
  have hbF₀_coe : (bF₀ : SpectralAlgClosure K) = algebraMap E₀ (SpectralAlgClosure K) b := rfl
  classical
  have hex_pow : ∃ k : ℕ, 1 ≤ k ∧ ∃ c : F₀, ‖π‖ ^ k = ‖c‖ := by
    refine ⟨m, hm, bF₀, ?_⟩
    rw [← norm_pow, hpow, ← hbF₀_coe]
    rfl
  let d : ℕ := Nat.find hex_pow
  have hd_spec : 1 ≤ d ∧ ∃ c : F₀, ‖π‖ ^ d = ‖c‖ := Nat.find_spec hex_pow
  have hd_pos : 1 ≤ d := hd_spec.1
  obtain ⟨c₀, hc₀_norm⟩ := hd_spec.2
  have hd_min : ∀ k, 1 ≤ k → k < d → ∀ c : F₀, ‖π‖ ^ k ≠ ‖c‖ :=
    fun k hk1 hkd c hc_eq ↦ Nat.find_min hex_pow hkd ⟨hk1, c, hc_eq⟩
  have hπ_pos : 0 < ‖π‖ := norm_pos_iff.mpr hπ0
  have hc₀_pos : 0 < ‖c₀‖ := hc₀_norm ▸ pow_pos hπ_pos d
  have hc₀_ne : c₀ ≠ 0 := norm_pos_iff.mp hc₀_pos
  have hc₀_coe_ne : (c₀ : SpectralAlgClosure K) ≠ 0 := by
    intro h0
    exact hc₀_ne (Subtype.ext h0)
  let q : ℕ := m / d
  let r : ℕ := m % d
  have hr_eq0 : r = 0 := by
    by_contra hr_ne
    have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
    have hr_lt : r < d := Nat.mod_lt m (by omega)
    have hdiv_mod : d * q + r = m := Nat.div_add_mod m d
    have hpow_m : ‖π‖ ^ m = ‖c₀‖ ^ q * ‖π‖ ^ r := by
      rw [← hdiv_mod, pow_add, pow_mul, hc₀_norm]
    have hpow_b : ‖π‖ ^ m = ‖bF₀‖ := by
      rw [← norm_pow, hpow, ← hbF₀_coe]
      rfl
    have hr_norm : ‖π‖ ^ r = ‖bF₀ / c₀ ^ q‖ := by
      rw [norm_div, norm_pow, eq_div_iff (pow_ne_zero q hc₀_pos.ne'), mul_comm, ← hpow_m, hpow_b]
    exact hd_min r hr_pos hr_lt (bF₀ / c₀ ^ q) hr_norm
  have hm_eq : m = d * q := by
    have hdiv_mod : d * q + r = m := Nat.div_add_mod m d
    rw [hr_eq0, add_zero] at hdiv_mod
    exact hdiv_mod.symm
  have hq_pos : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with hqz | hpos
    · rw [hqz, mul_zero] at hm_eq
      omega
    · exact hpos
  have hd_cop : Nat.Coprime d p := Nat.Coprime.coprime_dvd_left ⟨q, hm_eq⟩ hcop
  have hq_cop : Nat.Coprime q p := Nat.Coprime.coprime_dvd_left ⟨d, hm_eq.trans (mul_comm d q)⟩ hcop
  let u : SpectralAlgClosure K := π ^ d / (c₀ : SpectralAlgClosure K)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, norm_pow, hc₀_norm]
    exact div_self hc₀_pos.ne'
  let w : F₀ := bF₀ / c₀ ^ q
  have hu_pow : u ^ q = (w : SpectralAlgClosure K) := by
    dsimp only [u, w]
    rw [div_pow, ← pow_mul, ← hm_eq, hpow, ← hbF₀_coe]
    rfl
  have hw_norm : ‖w‖ = 1 := by
    change ‖(w : SpectralAlgClosure K)‖ = 1
    rw [← hu_pow, norm_pow, hu_norm, one_pow]
  let AF₀ := valuationSubring F₀
  let w₀ : AF₀ := ⟨w, mem_valuationSubring_iff.mpr hw_norm.le⟩
  let F₁ := adjoinSubfield F₀ u
  have _instFinF₁ : FiniteDimensional K F₁ := finiteDimensional_adjoinSubfield F₀ u
  let _instNAF₀F₁ : NormedAlgebra F₀ F₁ := normedAlgebraOfLe (le_adjoinSubfield F₀ u)
  have _instFinStepF₁ : FiniteDimensional F₀ F₁ := (adjoinSubfieldPowerBasis F₀ u).finite
  let AF₁ := valuationSubring F₁
  have _instHensAF₁ : HenselianLocalRing AF₁ := henselianLocalRing_valuationSubring F₁
  let hF₀F₁ := valuationSubring_comap_algebraMap F₀ F₁
  let u₀ : AF₁ := ⟨⟨u, mem_adjoinSubfield_self F₀ u⟩, mem_valuationSubring_iff.mpr hu_norm.le⟩
  have hu₀_unit : IsUnit u₀ := by
    have hu_inv_norm : ‖u⁻¹‖ ≤ 1 := by
      rw [norm_inv, hu_norm, inv_one]
    let u₀_inv : AF₁ :=
      ⟨⟨u⁻¹, F₁.inv_mem (mem_adjoinSubfield_self F₀ u)⟩, mem_valuationSubring_iff.mpr hu_inv_norm⟩
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    refine ⟨⟨u₀, u₀_inv, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (Subtype.ext (mul_inv_cancel₀ hu_ne))
    · exact Subtype.ext (Subtype.ext (inv_mul_cancel₀ hu_ne))
  obtain ⟨v₀, hv₀_mem, hN_tower, hram_N⟩ :=
    exists_unramified_tower_lift hF₀ (le_adjoinSubfield F₀ u) u₀
  let v : SpectralAlgClosure K := ((v₀ : F₁) : SpectralAlgClosure K)
  have hv_norm : ‖v‖ ≤ 1 := (mem_valuationSubring_iff (K := F₁)).mp v₀.2
  let N := adjoinSubfield F₀ v
  have _instFinN : FiniteDimensional K N := hN_tower.finiteDimensional
  have hNF₁ : N ≤ F₁ := adjoinSubfield_le_iff.mpr ⟨le_adjoinSubfield F₀ u, (v₀ : F₁).2⟩
  let AN := valuationSubring N
  let _instNANF₁ : NormedAlgebra N F₁ := normedAlgebraOfLe hNF₁
  let _instNAF₀N : NormedAlgebra F₀ N := normedAlgebraOfLe (le_adjoinSubfield F₀ v)
  let hNF₁_val := valuationSubring_comap_algebraMap N F₁
  let hF₀N_val := valuationSubring_comap_algebraMap F₀ N
  let P_F₀ : AF₀[X] := Polynomial.X ^ q - Polynomial.C w₀
  let P_N : AN[X] := P_F₀.map (ValuationSubring.restrictAlgebraMap hF₀N_val)
  let P_F₁ : AF₁[X] := P_F₀.map (ValuationSubring.restrictAlgebraMap hF₀F₁)
  have hP_F₀_mon : P_F₀.Monic := Polynomial.monic_X_pow_sub_C w₀ (by omega)
  have hP_N_mon : P_N.Monic := hP_F₀_mon.map _
  have hP_F₁_eq : P_N.map (ValuationSubring.restrictAlgebraMap hNF₁_val) = P_F₁ := by
    dsimp only [P_F₁, P_N]
    rw [Polynomial.map_map]
    congr 1
  let vN : AN := ⟨⟨v, mem_adjoinSubfield_self F₀ v⟩, mem_valuationSubring_iff.mpr hv_norm⟩
  have hvN_to_F₁ : ValuationSubring.restrictAlgebraMap hNF₁_val vN = v₀ :=
    Subtype.ext (Subtype.ext rfl)
  have hP_F₁_eval_u₀ : P_F₁.eval u₀ = 0 := by
    dsimp only [P_F₁, P_F₀]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    apply Subtype.ext
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      SubmonoidClass.coe_pow, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero, sub_eq_zero]
    exact hu_pow
  let _instAlgResF₀F₁ : Algebra (ResidueField AF₀) (ResidueField AF₁) :=
    (ValuationSubring.residueFieldMap hF₀F₁).toAlgebra
  have _instCharResF₀ : CharP (ResidueField AF₀) p := charP_residueField p F₀
  have _instCharResF₁ : CharP (ResidueField AF₁) p :=
    charP_of_injective_ringHom (algebraMap (ResidueField AF₀) (ResidueField AF₁)).injective p
  have hP_F₁_der_unit : IsUnit (P_F₁.derivative.eval u₀) := by
    have hq_unit : IsUnit (q : AF₁) := by
      rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff, map_natCast]
      intro hq0
      have hp_dvd : p ∣ q := (CharP.cast_eq_zero_iff (ResidueField AF₁) p q).mp hq0
      exact (hp.out.coprime_iff_not_dvd.mp hq_cop.symm) hp_dvd
    dsimp only [P_F₁, P_F₀]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_C, sub_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact hq_unit.mul (hu₀_unit.pow _)
  have hu_in_N : u ∈ N :=
    mem_of_hensel_unique_root hNF₁ P_N hP_N_mon vN u₀ (hP_F₁_eq.symm ▸ hP_F₁_eval_u₀)
      (hP_F₁_eq.symm ▸ hP_F₁_der_unit) (hvN_to_F₁.symm ▸ hv₀_mem)
  have hF₁_eq_N : F₁ = N :=
    le_antisymm (adjoinSubfield_le_iff.mpr ⟨le_adjoinSubfield F₀ v, hu_in_N⟩) hNF₁
  have hcoset_N : ∀ k, 1 ≤ k → k < d → ∀ c₁ : N, ‖π‖ ^ k ≠ ‖c₁‖ := by
    intro k hk1 hkd c₁ hc₁_eq
    obtain ⟨c₀', hc₀'_val⟩ :=
      (ValuationSubring.extRamificationIndex_eq_one_iff_forall_exists_valuation_eq hF₀N_val).mp
        hram_N c₁
    have hc₁_norm : ‖c₁‖ = ‖c₀'‖ := by
      rw [← norm_algebraMap' N c₀', ← valuation_eq_valuation_iff]
      exact hc₀'_val.symm
    exact hd_min k hk1 hkd c₀' (hc₁_eq.trans hc₁_norm)
  let bN : N := ⟨u, hu_in_N⟩ * algebraMap F₀ N c₀
  have hbN_ne : bN ≠ 0 := by
    refine mul_ne_zero ?_ fun h0 ↦
      hc₀_ne ((algebraMap F₀ N).injective (h0.trans (algebraMap F₀ N).map_zero.symm))
    intro h0
    have hu0 : u = 0 := congrArg Subtype.val h0
    rw [hu0, norm_zero] at hu_norm
    exact zero_ne_one hu_norm
  have hπ_pow_d : π ^ d = algebraMap N (SpectralAlgClosure K) bN := by
    change π ^ d = u * (c₀ : SpectralAlgClosure K)
    dsimp only [u]
    exact (div_mul_cancel₀ _ hc₀_coe_ne).symm
  have hstep_N : TameTower p K (adjoinSubfield N π) :=
    TameTower.radical hN_tower π d bN hπ0 hbN_ne hd_pos hd_cop hπ_pow_d hcoset_N
  have hu_in_F₀π : u ∈ adjoinSubfield F₀ π := by
    dsimp only [u]
    exact (adjoinSubfield F₀ π).div_mem
      (pow_mem (mem_adjoinSubfield_self F₀ π) d)
      (le_adjoinSubfield F₀ π c₀.2)
  have hN_le_F₀π : N ≤ adjoinSubfield F₀ π := by
    rw [← hF₁_eq_N]
    exact adjoinSubfield_le_iff.mpr ⟨le_adjoinSubfield F₀ π, hu_in_F₀π⟩
  have hadj_eq : adjoinSubfield N π = adjoinSubfield F₀ π := by
    refine le_antisymm ?_ ?_
    · exact adjoinSubfield_le_iff.mpr ⟨hN_le_F₀π, mem_adjoinSubfield_self F₀ π⟩
    · exact adjoinSubfield_le_iff.mpr
        ⟨(le_adjoinSubfield F₀ v).trans (le_adjoinSubfield N π), mem_adjoinSubfield_self N π⟩
  rwa [hadj_eq] at hstep_N

/-- Adjoining any `m`-th root `π` (`1 ≤ m`, `Nat.Coprime m p`, `π ^ m ∈ Eˣ`) over `E` in
`TameTower p K` stays inside `TameTower p K` (even without assuming `m` is the minimal coset
order). -/
theorem TameTower.adjoin_of_pow_coprime {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E)
    {π : SpectralAlgClosure K} {m : ℕ} {b : E} (hπ0 : π ≠ 0) (hb0 : b ≠ 0) (hm : 1 ≤ m)
    (hcop : Nat.Coprime m p) (hpow : π ^ m = algebraMap E (SpectralAlgClosure K) b) :
    TameTower p K (adjoinSubfield E π) :=
  radical_of_le hE le_rfl π m b hπ0 hb0 hm hcop hpow

/-- **Directedness of `TameTower`**: if `E` and `F` belong to `TameTower p K`, then their
compositum `E ⊔ F` also belongs to `TameTower p K`. -/
theorem TameTower.sup {p : ℕ} [Fact p.Prime] {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    {E F : IntermediateField K (SpectralAlgClosure K)} (hE : TameTower p K E)
    (hF : TameTower p K F) : TameTower p K (E ⊔ F) := by
  have hsup_gen : ∀ (E₀ : IntermediateField K (SpectralAlgClosure K)) (x : SpectralAlgClosure K),
      adjoinSubfield E₀ x ⊔ F = adjoinSubfield (E₀ ⊔ F) x := fun E₀ x ↦ by
    rw [← sup_eq_left.mpr (le_adjoinSubfield E₀ x), sup_assoc,
      adjoinSubfield_sup_of_le le_sup_left x]
  induction hE with
  | bot => rwa [bot_sup_eq]
  | @unramified E₀ hE₀ α hα g hg_mon hg_irr hg_eval ih =>
    rw [hsup_gen E₀ α]
    exact unramified_of_le hE₀ ih le_sup_left α hα g hg_mon hg_irr hg_eval
  | @radical E₀ _ π m b hπ0 hb0 hm hcop hpow _ ih =>
    rw [hsup_gen E₀ π]
    exact radical_of_le ih le_sup_left π m b hπ0 hb0 hm hcop hpow

private theorem isPDivisibleValueGroup_valSubring (p : ℕ) [hp : Fact p.Prime] (E : Type*)
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsPerfectoidField p E] :
    (valuationSubring E).IsPDivisibleValueGroup p := by
  intro g
  let A := valuationSubring E
  obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact Units.ne_zero g hx.symm
  obtain ⟨y, hy⟩ := IsPerfectoidField.exists_norm_pow_eq (p := p) x
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hp.out.ne_zero] at hy
    exact hx0 (norm_eq_zero.mp hy.symm)
  have hval : A.valuation (y ^ p) = A.valuation x := by
    rw [valuation_eq_valuation_iff, norm_pow]
    exact hy
  refine ⟨Units.mk0 (A.valuation y) ((A.valuation.ne_zero_iff).mpr hy0), Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow, hval, hx]

private theorem henselianDefect_congr_right {F L : Type*} [Field F] [Field L] [Algebra F L]
    {A : ValuationSubring F} {B₁ B₂ : ValuationSubring L}
    (h₁ : B₁.comap (algebraMap F L) = A) (h₂ : B₂.comap (algebraMap F L) = A) (hB : B₁ = B₂) :
    ValuationSubring.henselianDefect h₁ = ValuationSubring.henselianDefect h₂ := by
  subst hB
  rfl

private theorem mul_finrank_adjoinSubfield {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (E : IntermediateField K (SpectralAlgClosure K))
    [FiniteDimensional K E] (x : SpectralAlgClosure K) :
    Module.finrank K E * (minpoly E x).natDegree = Module.finrank K (adjoinSubfield E x) := by
  let _instNA : NormedAlgebra E (adjoinSubfield E x) := normedAlgebraOfLe (le_adjoinSubfield E x)
  have _instST : IsScalarTower K E (adjoinSubfield E x) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  let pb := adjoinSubfieldPowerBasis E x
  have _instFinStep : FiniteDimensional E (adjoinSubfield E x) := pb.finite
  rw [← adjoinSubfieldPowerBasis_dim E x, ← pb.finrank,
    Module.finrank_mul_finrank K E (adjoinSubfield E x)]

private theorem exists_max_tameTower_le {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (M : IntermediateField K (SpectralAlgClosure K)) [FiniteDimensional K M] :
    ∃ E : IntermediateField K (SpectralAlgClosure K),
      TameTower p K E ∧ E ≤ M ∧
        ∀ E' : IntermediateField K (SpectralAlgClosure K),
          TameTower p K E' → E' ≤ M → Module.finrank K E' ≤ Module.finrank K E := by
  classical
  let P_dim : ℕ → Prop := fun d ↦
    ∃ E : IntermediateField K (SpectralAlgClosure K),
      TameTower p K E ∧ E ≤ M ∧ Module.finrank K E = d
  let validDims : Finset ℕ := (Finset.range (Module.finrank K M + 1)).filter P_dim
  have h1_mem : 1 ∈ validDims := by
    rw [Finset.mem_filter, Finset.mem_range]
    have hm_pos : 0 < Module.finrank K M := Module.finrank_pos
    refine ⟨by omega, ⊥, TameTower.bot, bot_le, ?_⟩
    rw [← LinearEquiv.finrank_eq (botAlgEquiv K).toLinearEquiv, Module.finrank_self]
  obtain ⟨E, hE_tower, hEM, hE_dim⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem validDims ⟨1, h1_mem⟩)).2
  refine ⟨E, hE_tower, hEM, fun E' hE' hE'M ↦ ?_⟩
  have _instFinE' : FiniteDimensional K E' := hE'.finiteDimensional
  let _instNAE'M : NormedAlgebra E' M := normedAlgebraOfLe hE'M
  have _instSTE'M : IsScalarTower K E' M :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _instFinStep : FiniteDimensional E' M := FiniteDimensional.right K E' M
  have hle_M : Module.finrank K E' ≤ Module.finrank K M := by
    rw [← Module.finrank_mul_finrank K E' M]
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hmem : Module.finrank K E' ∈ validDims := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, E', hE', hE'M, rfl⟩
  rw [hE_dim]
  exact Finset.le_max' validDims _ hmem

private theorem eq_of_le_of_finrank_le_one {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K]
    {E M : IntermediateField K (SpectralAlgClosure K)} (hEM : E ≤ M)
    [FiniteDimensional K M] :
    let _instNAEM : NormedAlgebra E M := normedAlgebraOfLe hEM
    ¬ (1 < Module.finrank E M) → E = M := by
  intro _instNAEM hnot_gt1
  have _instSTEM : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _instFinEM : FiniteDimensional E M := FiniteDimensional.right K E M
  have hEM_fin1 : Module.finrank E M = 1 := by
    have hpos : 0 < Module.finrank E M := Module.finrank_pos
    omega
  refine le_antisymm hEM fun z hz ↦ ?_
  let zM : M := ⟨z, hz⟩
  have hz_int : IsIntegral E zM := Algebra.IsIntegral.isIntegral zM
  have hdeg_le : (minpoly E zM).natDegree ≤ 1 := by
    rw [← IntermediateField.adjoin.finrank hz_int]
    have hmul := Module.finrank_mul_finrank E E⟮zM⟯ M
    rw [hEM_fin1] at hmul
    exact (Nat.eq_one_of_mul_eq_one_right hmul).le
  have hdeg_pos : 0 < (minpoly E zM).natDegree := minpoly.natDegree_pos hz_int
  have hdeg1 : (minpoly E zM).natDegree = 1 := by omega
  have hmon : (minpoly E zM).Monic := minpoly.monic hz_int
  have haev : Polynomial.aeval zM (minpoly E zM) = 0 := minpoly.aeval E zM
  rw [Polynomial.aeval_eq_sum_range, hdeg1, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, pow_zero, pow_one, ← hdeg1, hmon.coeff_natDegree,
    one_smul, Algebra.smul_def, mul_one] at haev
  have hzM_eq : zM = algebraMap E M (-(minpoly E zM).coeff 0) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_right haev
  have hz_coe : z = ((-(minpoly E zM).coeff 0 : E) : SpectralAlgClosure K) :=
    congrArg Subtype.val hzM_eq
  rw [hz_coe]
  exact (-(minpoly E zM).coeff 0 : E).2

/-- **Exhaustiveness over defectless bases**: if `(valuationSubring K).IsDefectless`, then every
finite-dimensional intermediate field `M` of `SpectralAlgClosure K / K` belongs to
`TameTower p K`. -/
theorem TameTower.of_isDefectless {p : ℕ} [Fact p.Prime] {K : Type u}
    [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsPerfectoidField p K]
    (hdefK : (valuationSubring K).IsDefectless)
    (M : IntermediateField K (SpectralAlgClosure K)) [FiniteDimensional K M] :
    TameTower p K M := by
  obtain ⟨E, hE_tower, hEM, hmax⟩ := exists_max_tameTower_le (p := p) M
  have _instFinE : FiniteDimensional K E := hE_tower.finiteDimensional
  have _instPerfE : IsPerfectoidField p E := hE_tower.isPerfectoidField
  let _instNAEM : NormedAlgebra E M := normedAlgebraOfLe hEM
  have _instSTEM : IsScalarTower K E M := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
  have _instFinEM : FiniteDimensional E M := FiniteDimensional.right K E M
  by_cases hgt1 : 1 < Module.finrank E M
  · exfalso
    let AE := valuationSubring E
    have _instHensAE : HenselianLocalRing AE := henselianLocalRing_valuationSubring E
    have _instCharResE : CharP (ResidueField AE) p := charP_residueField p E
    have _instPerfResE : PerfectField (ResidueField AE) := perfectField_residueField p E
    have hdivE : AE.IsPDivisibleValueGroup p := isPDivisibleValueGroup_valSubring p E
    have _instHensAK : HenselianLocalRing (valuationSubring K) :=
      henselianLocalRing_valuationSubring K
    have hdefKM : ValuationSubring.henselianDefect (valuationSubring_comap_algebraMap K M) = 1 := by
      rw [henselianDefect_congr_right (valuationSubring_comap_algebraMap K M)
        ((valuationSubring K).comap_algebraicExtension (L := M))
        (valuationSubring_eq_algebraicExtension K M)]
      exact (ValuationSubring.isDefectless_iff_henselianDefect_eq_one (valuationSubring K)).mp
        hdefK M
    have htower_def := ValuationSubring.henselianDefect_tower
      (valuationSubring_comap_algebraMap K E)
      (valuationSubring_comap_algebraMap E M)
      (valuationSubring_comap_algebraMap K M)
    rw [hdefKM, hE_tower.henselianDefect_eq_one, one_mul] at htower_def
    have hvalEM_eq : AE.algebraicExtension M = valuationSubring M :=
      (valuationSubring_eq_algebraicExtension E M).symm
    have hdefEM_alg :
        ValuationSubring.henselianDefect (AE.comap_algebraicExtension (L := M)) = 1 := by
      rw [henselianDefect_congr_right (AE.comap_algebraicExtension (L := M))
        (valuationSubring_comap_algebraMap E M) hvalEM_eq]
      exact htower_def.symm
    have hE_pos : 0 < Module.finrank K E := Module.finrank_pos
    rcases exists_unramified_or_coprime_radical_subext p AE hdivE hgt1 hdefEM_alg with
        ⟨αM, g, hαM_mem, hg_mon, hg_deg_gt1, hg_irr, hg_eval_M, _⟩ |
        ⟨πM, d, b, hπM_ne, hb_ne, hd_gt1, hd_cop, hπM_pow, _, hπM_coset⟩
    · rw [hvalEM_eq, mem_valuationSubring_iff] at hαM_mem
      let α : SpectralAlgClosure K := (αM : SpectralAlgClosure K)
      have hg_eval_α : (g.map ((algebraMap E (SpectralAlgClosure K)).comp AE.subtype)).eval α =
          0 := by
        have hcomp : M.val.toRingHom.comp ((algebraMap E M).comp AE.subtype) =
            (algebraMap E (SpectralAlgClosure K)).comp AE.subtype := by
          ext x
          rfl
        rw [← hcomp, ← Polynomial.map_map]
        change ((g.map ((algebraMap E M).comp AE.subtype)).map M.val.toRingHom).eval
          (M.val.toRingHom αM) = 0
        rw [Polynomial.eval_map_apply, hg_eval_M, map_zero]
      have hE'_tower : TameTower p K (adjoinSubfield E α) :=
        TameTower.unramified hE_tower α hαM_mem g hg_mon hg_irr hg_eval_α
      have hle : Module.finrank K (adjoinSubfield E α) ≤ Module.finrank K E :=
        hmax (adjoinSubfield E α) hE'_tower (adjoinSubfield_le_iff.mpr ⟨hEM, αM.2⟩)
      have hdeg_eq : (minpoly E α).natDegree = g.natDegree := by
        let _instNA : NormedAlgebra E (adjoinSubfield E α) :=
          normedAlgebraOfLe (le_adjoinSubfield E α)
        rw [← adjoinSubfieldPowerBasis_dim E α, ← unramified_step_dim_eq E hg_mon hg_irr hg_eval_α]
      rw [← mul_finrank_adjoinSubfield E α, hdeg_eq] at hle
      exact not_lt_of_ge hle (lt_mul_of_one_lt_right hE_pos hg_deg_gt1)
    · let π : SpectralAlgClosure K := (πM : SpectralAlgClosure K)
      have hπ_ne : π ≠ 0 := fun h0 ↦ hπM_ne (Subtype.ext h0)
      have hπ_pow : π ^ d = algebraMap E (SpectralAlgClosure K) b :=
        congrArg Subtype.val hπM_pow
      have hcoset_π : ∀ k, 1 ≤ k → k < d → ∀ c : E, ‖π‖ ^ k ≠ ‖c‖ := by
        intro k hk1 hkd c hc_eq
        apply hπM_coset k hk1 hkd c
        rw [hvalEM_eq, valuation_eq_valuation_iff, norm_pow, norm_algebraMap']
        exact hc_eq
      have hE'_tower : TameTower p K (adjoinSubfield E π) :=
        TameTower.radical hE_tower π d b hπ_ne hb_ne (by omega) hd_cop hπ_pow hcoset_π
      have hle : Module.finrank K (adjoinSubfield E π) ≤ Module.finrank K E :=
        hmax (adjoinSubfield E π) hE'_tower (adjoinSubfield_le_iff.mpr ⟨hEM, πM.2⟩)
      have hdeg_eq : (minpoly E π).natDegree = d := by
        let _instNA : NormedAlgebra E (adjoinSubfield E π) :=
          normedAlgebraOfLe (le_adjoinSubfield E π)
        rw [← adjoinSubfieldPowerBasis_dim E π,
          radical_step_dim_eq E hπ_ne (by omega) hπ_pow hcoset_π]
      rw [← mul_finrank_adjoinSubfield E π, hdeg_eq] at hle
      exact not_lt_of_ge hle (lt_mul_of_one_lt_right hE_pos hd_gt1)
  · exact eq_of_le_of_finrank_le_one hEM hgt1 ▸ hE_tower

end DirectedAndExhaustive

end PerfectoidField
