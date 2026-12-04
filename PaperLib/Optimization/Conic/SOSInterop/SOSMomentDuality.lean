module

public import PaperLib.Optimization.Conic.SOSInterop.SDPSOCPSelfDuality
public import PaperLib.Optimization.SumOfSquares.GramMatrix
public import PaperLib.Optimization.SumOfSquares.FiniteConvergence
public import PaperLib.Optimization.SumOfSquares.FlatTruncation
public import PaperLib.Optimization.SumOfSquares.LasserreHierarchy
public import PaperLib.Optimization.SumOfSquares.LasserreDuality
public import PaperLib.Optimization.SumOfSquares.MomentCone

/-!
# Sum-of-Squares Gram Matrices, Moment Cones, Lasserre Duality, and Flat-Truncation Bridges

This module bridges `PaperLib`'s polynomial sum-of-squares and moment relaxation libraries
(`GramMatrix`, `FlatTruncation`, `FiniteConvergence`, `LasserreHierarchy`, `LasserreDuality`,
`MomentCone`) with the conic SDP duality framework of `SDPSOCPSelfDuality` and `TauCeti`.

## Main declarations

- `Optimization.Conic.SOSInterop.momentSymm` and `Optimization.Conic.SOSInterop.localizingSymm`:
  `Matrix.SymmFrobenius` carriers for truncated moment and localizing matrices, with Frobenius
  inner-product pairings to Gram matrices and Fejér complementary slackness.
- `Optimization.Conic.SOSInterop.truncatedSOSCone`: the pointed convex cone of degree-`2d`
  sum-of-squares multivariate polynomials.
- `Optimization.Conic.SOSInterop.isSOS_iff_exists_psdGramMatrix_bridge`: exact SDP Gram-matrix
  characterization of degree-`2d` SOS polynomials over `ProperCone.psdCone` and `LoewnerSymm`.
- `Optimization.Conic.SOSInterop.momentMatrix_psd_dualCone_to_sosCone`: exact identification of
  the dual cone of truncated SOS polynomials with Riesz functionals having PSD truncated
  Hankel/moment matrices in `ProperCone.psdCone` and `pseudoMomentCone`.
- `Optimization.Conic.SOSInterop.lasserreHierarchy_monotone_weakDuality` and
  `Optimization.Conic.SOSInterop.putinarSOS_moment_hierarchy_weakDuality`: monotone
  non-decreasing Lasserre SOS–moment lower bounds `p*_d ≤ p*_{d+1} ≤ p*`, weak and strong conic
  duality under Slater feasibility, and asymptotic Archimedean convergence.
- `Optimization.Conic.SOSInterop.flatTruncation_extracts_globalMinimizers`: Curto–Fialkow flat
  truncation exactness and global minimizer extraction via finite atomic representing measures,
  together with concrete two-well and unit-interval witnesses.
-/

public section

open Filter Topology MvPolynomial
open Optimization.SumOfSquares

namespace Optimization.Conic.SOSInterop

/-! ### 1. Symmetric-Frobenius moment/localizing matrices and truncated SOS cone -/

section MomentSymmAPI
variable {σ : Type*}

/-- Symmetric Frobenius wrapper around the truncated moment matrix `momentMatrix d L`. -/
@[expose] noncomputable def momentSymm (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix.SymmFrobenius (BoundedDegreeIndex σ d) :=
  Matrix.SymmFrobenius.ofIsSymm (momentMatrix d L) (momentMatrix_isSymm d L)

lemma momentSymm_def (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    momentSymm d L =
      Matrix.SymmFrobenius.ofIsSymm (momentMatrix d L) (momentMatrix_isSymm d L) := rfl

@[simp, grind =] lemma toMatrix_momentSymm (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentSymm d L).toMatrix = momentMatrix d L := rfl

@[simp] lemma momentSymm_zero (d : ℕ) :
    momentSymm d (0 : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) = 0 := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [momentMatrix_zero]

@[simp] lemma momentSymm_add (d : ℕ) (L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    momentSymm d (L₁ + L₂) = momentSymm d L₁ + momentSymm d L₂ := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [momentMatrix_add]

@[simp] lemma momentSymm_smul (d : ℕ) (c : ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    momentSymm d (c • L) = c • momentSymm d L := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [momentMatrix_smul]

/-- Symmetric Frobenius wrapper around the truncated localizing matrix `localizingMatrix d g L`. -/
@[expose] noncomputable def localizingSymm (d : ℕ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    Matrix.SymmFrobenius (BoundedDegreeIndex σ d) :=
  Matrix.SymmFrobenius.ofIsSymm (localizingMatrix d g L) (localizingMatrix_isSymm d g L)

lemma localizingSymm_def (d : ℕ) (g : MvPolynomial σ ℝ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingSymm d g L =
      Matrix.SymmFrobenius.ofIsSymm (localizingMatrix d g L) (localizingMatrix_isSymm d g L) := rfl

@[simp, grind =] lemma toMatrix_localizingSymm (d : ℕ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (localizingSymm d g L).toMatrix = localizingMatrix d g L := rfl

@[simp] lemma localizingSymm_one (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingSymm d 1 L = momentSymm d L := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [localizingMatrix_one]

@[simp] lemma localizingSymm_zero_poly (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingSymm d 0 L = 0 := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [localizingMatrix_zero_poly]

@[simp] lemma localizingSymm_zero_map (d : ℕ) (g : MvPolynomial σ ℝ) :
    localizingSymm d g (0 : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) = 0 := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [localizingMatrix_zero_map]

@[simp] lemma localizingSymm_add_map (d : ℕ) (g : MvPolynomial σ ℝ)
    (L₁ L₂ : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingSymm d g (L₁ + L₂) = localizingSymm d g L₁ + localizingSymm d g L₂ := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [localizingMatrix_add_map]

@[simp] lemma localizingSymm_smul_map (d : ℕ) (g : MvPolynomial σ ℝ) (c : ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingSymm d g (c • L) = c • localizingSymm d g L := by
  apply Matrix.SymmFrobenius.toMatrix_injective
  simp [localizingMatrix_smul_map]

section FintypeMoment
variable [Fintype σ]

theorem momentSymm_mem_psdCone_iff {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    momentSymm d L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ↔
      (momentMatrix d L).PosSemidef := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_momentSymm]

theorem localizingSymm_mem_psdCone_iff {d : ℕ} {g : MvPolynomial σ ℝ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    localizingSymm d g L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ↔
      (localizingMatrix d g L).PosSemidef := by
  rw [ProperCone.mem_psdCone_iff, toMatrix_localizingSymm]

/-- Frobenius pairing between a symmetric Gram matrix `Q` and the truncated moment matrix
`momentSymm d L`: `L (gramPoly Q) = ⟨Q, momentSymm d L⟩`. -/
theorem riesz_gramPoly_eq_inner_momentSymm {d : ℕ} (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ)
    (Q : Matrix.SymmFrobenius (BoundedDegreeIndex σ d)) :
    L (gramPoly Q.toMatrix) = inner ℝ Q (momentSymm d L) :=
  rieszLinearMap_gramPoly_eq_inner_momentMatrix L Q

/-- Frobenius pairing between a symmetric Gram matrix `Q` and the localizing matrix
`localizingSymm d g L`: `L (g * gramPoly Q) = ⟨Q, localizingSymm d g L⟩`. -/
theorem riesz_mul_gramPoly_eq_inner_localizingSymm {d : ℕ} (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) (Q : Matrix.SymmFrobenius (BoundedDegreeIndex σ d)) :
    L (g * gramPoly Q.toMatrix) = inner ℝ Q (localizingSymm d g L) := by
  rw [rieszLinearMap_mul_gramPoly_eq_trace_mul, Matrix.SymmFrobenius.inner_eq_trace_mul,
    toMatrix_localizingSymm]

/-- **SOS–Moment Fejér Complementary Slackness**: when `Q ∈ psdCone` and `momentSymm d L ∈ psdCone`,
the Riesz evaluation `L (gramPoly Q)` vanishes iff `Q * momentMatrix d L = 0`. -/
theorem riesz_gramPoly_eq_zero_iff_mul_momentMatrix_eq_zero {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} {Q : Matrix.SymmFrobenius (BoundedDegreeIndex σ d)}
    (hQ : Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d))
    (hL : momentSymm d L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d)) :
    L (gramPoly Q.toMatrix) = 0 ↔ Q.toMatrix * momentMatrix d L = 0 := by
  rw [riesz_gramPoly_eq_inner_momentSymm,
    ProperCone.inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hQ hL, toMatrix_momentSymm]

/-- Strict positive-definiteness of `momentMatrix d L` is equivalent to `0` lying in
`TauCeti.strictInwardCone (psdCone _) (momentSymm d L)`. -/
theorem momentMatrix_posDef_iff_strictInward {d : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} :
    (momentMatrix d L).PosDef ↔
      (0 : Matrix.SymmFrobenius (BoundedDegreeIndex σ d)) ∈
        TauCeti.strictInwardCone
          (ProperCone.psdCone (BoundedDegreeIndex σ d) :
            Set (Matrix.SymmFrobenius (BoundedDegreeIndex σ d)))
          (momentSymm d L) := by
  rw [zero_mem_strictInwardCone_psdCone_iff, toMatrix_momentSymm]

end FintypeMoment

/-- The pointed convex cone of degree-`2d` sum-of-squares polynomials in `MvPolynomial σ ℝ`. -/
@[expose] def truncatedSOSCone (σ : Type*) (d : ℕ) : PointedCone ℝ (MvPolynomial σ ℝ) where
  carrier := {p : MvPolynomial σ ℝ | IsBoundedDegreeSOS d p}
  add_mem' := fun hp hq ↦ hp.add hq
  zero_mem' := isBoundedDegreeSOS_zero d
  smul_mem' := fun c _ hp ↦ hp.smul c.2

lemma truncatedSOSCone_def (σ : Type*) (d : ℕ) :
    (truncatedSOSCone σ d : Set (MvPolynomial σ ℝ)) =
      {p : MvPolynomial σ ℝ | IsBoundedDegreeSOS d p} := rfl

@[simp, grind =] lemma mem_truncatedSOSCone_iff {d : ℕ} {p : MvPolynomial σ ℝ} :
    p ∈ truncatedSOSCone σ d ↔ IsBoundedDegreeSOS d p := .rfl

/-- Degree monotonicity of `truncatedSOSCone`: `d₁ ≤ d₂ → Σ_{d₁} ≤ Σ_{d₂}`. -/
theorem truncatedSOSCone_le_of_le {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    truncatedSOSCone σ d₁ ≤ truncatedSOSCone σ d₂ :=
  fun _ hp ↦ hp.mono hd

end MomentSymmAPI

/-! ### 2. Exact SDP Gram-matrix characterization and SOS–moment dual-cone bridge -/

section GramMomentDuality
variable {σ : Type*} [Fintype σ]

/-- **Exact SDP Characterization of Degree-`2d` SOS Polynomials**:
a polynomial `p ∈ ℝ[X]` is a degree-`2d` sum of squares iff it belongs to `truncatedSOSCone σ d`,
iff it is represented by a PSD Gram matrix in `ProperCone.psdCone (BoundedDegreeIndex σ d)`,
iff it is represented by a Loewner-nonnegative matrix in `LoewnerSymm (BoundedDegreeIndex σ d)`. -/
theorem isSOS_tfae_psdCone_loewner (d : ℕ) (p : MvPolynomial σ ℝ) :
    List.TFAE
      [IsBoundedDegreeSOS d p,
       p ∈ truncatedSOSCone σ d,
       ∃ Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d), gramPoly Q.toMatrix = p,
       ∃ Q : LoewnerSymm (BoundedDegreeIndex σ d), 0 ≤ Q ∧ gramPoly Q.toSymm.toMatrix = p] := by
  tfae_have 1 ↔ 2 := Iff.rfl
  tfae_have 1 ↔ 3 := isBoundedDegreeSOS_iff_exists_mem_psdCone
  tfae_have 3 ↔ 4 := by
    constructor
    · rintro ⟨Q, hQ, hp⟩
      exact ⟨LoewnerSymm.ofSymm Q, LoewnerSymm.nonneg_iff.mpr hQ, hp⟩
    · rintro ⟨Q, hQ, hp⟩
      exact ⟨Q.toSymm, LoewnerSymm.nonneg_iff.mp hQ, hp⟩
  tfae_finish

/-- **Gram-Matrix SDP Bridge for Sum-of-Squares Polynomials**:
degree-`2d` sum-of-squares membership is equivalent to the existence of a positive semidefinite
Gram matrix `Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d)` with `gramPoly Q = p`. -/
theorem isSOS_iff_exists_psdGramMatrix_bridge {d : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedDegreeSOS d p ↔
      ∃ Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d), gramPoly Q.toMatrix = p :=
  isBoundedDegreeSOS_iff_exists_mem_psdCone

/-- **Dual Cone of Truncated SOS Polynomials = PSD Truncated Moment Matrices**:
identifies Riesz linear functionals `L : ℝ[X] →ₗ[ℝ] ℝ` nonnegative on `truncatedSOSCone σ d`
with functionals whose truncated moment matrix `momentSymm d L` lies in `ProperCone.psdCone`,
equivalently in the Frobenius dual cone `innerDual (psdCone _)` and in `pseudoMomentCone σ d`. -/
theorem momentMatrix_psd_dualCone_to_sosCone (d : ℕ) (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    (momentSymm d L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ↔
      ∀ p ∈ truncatedSOSCone σ d, 0 ≤ L p) ∧
    (momentSymm d L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ↔
      ∀ Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d), 0 ≤ L (gramPoly Q.toMatrix)) ∧
    (momentSymm d L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ↔
      momentSymm d L ∈
        ProperCone.innerDual
          (ProperCone.psdCone (BoundedDegreeIndex σ d) :
            Set (Matrix.SymmFrobenius (BoundedDegreeIndex σ d)))) ∧
    ((momentMatrix d L).PosSemidef ↔ momentMatrix d L ∈ pseudoMomentCone σ d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [momentSymm_mem_psdCone_iff, posSemidef_momentMatrix_iff]
    rfl
  · rw [ProperCone.mem_psdCone_iff_forall_inner_nonneg]
    refine ⟨fun h Q hQ ↦ ?_, fun h Q hQ ↦ ?_⟩
    · rw [riesz_gramPoly_eq_inner_momentSymm, real_inner_comm]
      exact h Q hQ
    · rw [real_inner_comm, ← riesz_gramPoly_eq_inner_momentSymm]
      exact h Q hQ
  · rw [ProperCone.innerDual_psdCone]
  · rw [mem_pseudoMomentCone_iff_exists_linearMap]
    exact ⟨fun h ↦ ⟨h, L, rfl⟩, fun h ↦ h.1⟩

/-- **Localizing-Matrix Dual Cone Bridge**: `localizingSymm d g L ∈ ProperCone.psdCone` iff `L`
is nonnegative on the weighted truncated SOS cone `g · truncatedSOSCone σ d`. -/
theorem localizingMatrix_psd_iff_dualCone (d : ℕ) (g : MvPolynomial σ ℝ)
    (L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ) :
    localizingSymm d g L ∈ ProperCone.psdCone (BoundedDegreeIndex σ d) ↔
      ∀ p ∈ truncatedSOSCone σ d, 0 ≤ L (g * p) := by
  rw [localizingSymm_mem_psdCone_iff, posSemidef_localizingMatrix_iff]
  rfl

end GramMomentDuality

section GramPosDef

/-- Strict positivity on nonzero degree-`2d` SOS polynomials when `momentMatrix d L` is positive
definite. -/
theorem riesz_pos_of_posDef_momentMatrix {σ : Type*} [Finite σ] {d : ℕ}
    {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ} (hL : (momentMatrix d L).PosDef) {p : MvPolynomial σ ℝ}
    (hp : IsBoundedDegreeSOS d p) (hp0 : p ≠ 0) :
    0 < L p := by
  let _ := Fintype.ofFinite σ
  obtain ⟨Q, hQ, rfl⟩ := isSOS_iff_exists_psdGramMatrix_bridge.mp hp
  have hQ0 : Q ≠ 0 := by
    intro h0
    apply hp0
    simp [h0, gramPoly_zero]
  have hmemInt : momentSymm d L ∈
      interior (ProperCone.psdCone (BoundedDegreeIndex σ d) :
        Set (Matrix.SymmFrobenius (BoundedDegreeIndex σ d))) := by
    rwa [ProperCone.mem_interior_psdCone_iff, toMatrix_momentSymm]
  have hQdual : Q ∈ ProperCone.innerDual
      (ProperCone.psdCone (BoundedDegreeIndex σ d) :
        Set (Matrix.SymmFrobenius (BoundedDegreeIndex σ d))) := by
    rwa [ProperCone.innerDual_psdCone]
  rw [riesz_gramPoly_eq_inner_momentSymm, real_inner_comm]
  exact ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hmemInt hQdual hQ0

end GramPosDef

/-! ### 3. Monotone Lasserre SOS–moment hierarchy and weak/strong conic duality -/

section LasserreDualityBridge

/-- Construct an inequality-constrained `SemialgebraicPOP` with objective `f` and constraints
`g : ι → MvPolynomial σ ℝ`. -/
@[expose] def ineqPOP {σ ι : Type*} (f : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) : SemialgebraicPOP σ Empty ι where
  obj := f
  eqCon := Empty.elim
  ineqCon := g

@[simp] lemma ineqPOP_obj {σ ι : Type*} (f : MvPolynomial σ ℝ) (g : ι → MvPolynomial σ ℝ) :
    (ineqPOP f g).obj = f := rfl

@[simp] lemma ineqPOP_ineqCon {σ ι : Type*} (f : MvPolynomial σ ℝ) (g : ι → MvPolynomial σ ℝ) :
    (ineqPOP f g).ineqCon = g := rfl

@[simp] theorem ineqPOP_feasibleSet {σ ι : Type*} (f : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) :
    (ineqPOP f g).popFeasibleSet = basicClosedSet (Set.range g) := by
  ext x
  simp [SemialgebraicPOP.mem_popFeasibleSet_iff, mem_basicClosedSet_iff, ineqPOP]

/-- **Monotone Lasserre Hierarchy and Weak Conic Duality**:
for any semialgebraic polynomial optimization problem `P` over finitely many variables and any
orders `κ₁ ≤ κ₂`, the Lasserre moment-SDP lower bounds are monotone non-decreasing and bounded
above by the true global infimum: `p*_{κ₁} ≤ p*_{κ₂} ≤ p*`. -/
theorem lasserreHierarchy_monotone_weakDuality {σ ιEq ιIneq : Type*} [Finite σ]
    (P : SemialgebraicPOP σ ιEq ιIneq) {κ₁ κ₂ : ℕ} (hκ : κ₁ ≤ κ₂) :
    P.lasserreInf κ₁ ≤ P.lasserreInf κ₂ ∧
    P.lasserreInf κ₂ ≤ P.popInf ∧
    (∀ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ,
      P.IsMomentSDPRelaxFeasible κ₂ L → P.IsMomentSDPRelaxFeasible κ₁ L) ∧
    (∀ x ∈ P.popFeasibleSet, P.lasserreInf κ₁ ≤ (eval x P.obj : EReal)) :=
  ⟨P.lasserreInf_mono hκ,
   P.lasserreInf_le_popInf κ₂,
   fun _ hL ↦ P.isMomentSDPRelaxFeasible_mono hκ hL,
   fun _ hx ↦ (P.lasserreInf_le_popInf κ₁).trans (P.popInf_le_of_mem hx)⟩

/-- Monotonicity of Putinar SOS lower bounds `sosMaxLowerBound d g f` in the order `d`. -/
theorem sosMaxLowerBound_mono {σ ι : Type*} [Fintype ι]
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (g : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ) :
    sosMaxLowerBound d₁ g f ≤ sosMaxLowerBound d₂ g f := by
  rw [sosMaxLowerBound_def, sosMaxLowerBound_def]
  refine sSup_le ?_
  rintro _ ⟨lam, hlam, rfl⟩
  exact le_sSup ⟨lam, hlam.mono hd, rfl⟩

/-- **Putinar SOS–Moment Conic Weak Duality Chain**:
for `d₁ ≤ d₂` covering the degrees of `f` and `g`, Putinar SOS bounds, truncated moment
relaxations, and the polynomial infimum satisfy
`sosMaxLowerBound d₁ ≤ sosMaxLowerBound d₂ ≤ momentMinVal d₂ ≤ popInf`. -/
theorem putinarSOS_moment_hierarchy_weakDuality {σ ι : Type*} [Fintype σ] [Fintype ι]
    {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (g : ι → MvPolynomial σ ℝ) (f : MvPolynomial σ ℝ)
    (hf : f.totalDegree ≤ 2 * d₂) (hg : ∀ j : ι, polyHalfDegree (g j) ≤ d₂) :
    sosMaxLowerBound d₁ g f ≤ sosMaxLowerBound d₂ g f ∧
    sosMaxLowerBound d₂ g f ≤ momentMinVal d₂ g f ∧
    momentMinVal d₂ g f ≤ (ineqPOP f g).popInf := by
  refine ⟨sosMaxLowerBound_mono hd g f, sosMaxLowerBound_le_momentMinVal d₂ g f, ?_⟩
  rw [SemialgebraicPOP.le_popInf_iff, ineqPOP_feasibleSet, ineqPOP_obj]
  intro x hx
  exact momentMinVal_le_eval_of_mem hf hg hx

/-- **Lasserre Strong SOS–Moment Conic Duality under Moment Slater Feasibility**:
when a strictly positive-definite moment and localizing relaxation point `y₀` exists at order `d`,
the Putinar SOS bound equals the moment relaxation value with zero duality gap. -/
theorem putinarSOS_moment_strongDuality_of_slater {σ ι : Type*} [Fintype σ] [Fintype ι]
    {d : ℕ} {g : ι → MvPolynomial σ ℝ} {f : MvPolynomial σ ℝ}
    (hf : f.totalDegree ≤ 2 * d) (hg : ∀ j : ι, polyHalfDegree (g j) ≤ d)
    {y₀ : BoundedDegreeIndex σ (2 * d) → ℝ} (hy₀ : IsStrictlyMomentRelaxFeasible d g y₀) :
    sosMaxLowerBound d g f = momentMinVal d g f ∧
    momentMinVal d g f ≤ (ineqPOP f g).popInf :=
  ⟨sosMaxLowerBound_eq_momentMinVal_of_slater hf hg hy₀, by
    rw [SemialgebraicPOP.le_popInf_iff, ineqPOP_feasibleSet, ineqPOP_obj]
    intro x hx
    exact momentMinVal_le_eval_of_mem hf hg hx⟩

/-- **Asymptotic Convergence of Lasserre's Hierarchy**: under Archimedean quadratic module and
nonempty feasible set, `P.lasserreInf κ → P.popInf` as `κ → ∞`. -/
theorem lasserreHierarchy_tendsto_of_archimedean {σ ιEq ιIneq : Type*} [Finite σ]
    (P : SemialgebraicPOP σ ιEq ιIneq) (hfeas : P.popFeasibleSet.Nonempty)
    (harch : P.popQuadraticModule.IsArchimedeanQuadraticModule) :
    Tendsto P.lasserreInf atTop (𝓝 P.popInf) :=
  P.tendsto_lasserreInf_of_isArchimedean hfeas harch

end LasserreDualityBridge

/-! ### 4. Curto–Fialkow flat-truncation global minimizer extraction and witnesses -/

section FlatTruncationBridge

/-- **Curto–Fialkow Flat-Truncation Exactness and Global Minimizer Extraction**:
if `L` is an optimal moment-SDP solution of order `κ` for `P` satisfying rank-flatness
`IsFlatMomentMatrix κ' κ₀ L` (with `κ₀ ≤ κ' ≤ κ` covering constraint and objective half-degrees),
then the relaxation is exact (`P.lasserreInf κ = P.popInf`) and `L` admits an `r`-atomic
representing measure (`r = (momentMatrix κ' L).rank ≥ 1`) whose atoms are pairwise distinct
feasible global minimizers of `P.obj` on `P.popFeasibleSet`. -/
theorem flatTruncation_extracts_globalMinimizers {σ ιEq ιIneq : Type*} [Fintype σ]
    (P : SemialgebraicPOP σ ιEq ιIneq) {κ κ' κ₀ : ℕ} {L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ}
    (hκ₀' : κ₀ ≤ κ') (hκ' : κ' ≤ κ)
    (heq_deg : ∀ i, polyHalfDegree (P.eqCon i) ≤ κ₀)
    (hineq_deg : ∀ j, polyHalfDegree (P.ineqCon j) ≤ κ₀)
    (hobj_deg : P.obj.totalDegree ≤ 2 * κ')
    (hfeas : P.IsMomentSDPRelaxFeasible κ L)
    (hopt : (L P.obj : EReal) ≤ P.lasserreInf κ)
    (hflat : IsFlatMomentMatrix κ' κ₀ L) :
    P.lasserreInf κ = P.popInf ∧
    (L P.obj : EReal) = P.popInf ∧
    1 ≤ (momentMatrix κ' L).rank ∧
    let r := (momentMatrix κ' L).rank
    ∃ (pts : Fin r → σ → ℝ) (w : Fin r → ℝ),
      Function.Injective pts ∧
      (∀ k, 0 < w k) ∧
      ∑ k, w k = 1 ∧
      (∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * κ' → L p = ∑ k, w k * eval (pts k) p) ∧
      (∀ k, pts k ∈ P.popFeasibleSet) ∧
      (∀ k, eval (pts k) P.obj = L P.obj) ∧
      (∀ k, ∀ x ∈ P.popFeasibleSet, eval (pts k) P.obj ≤ eval x P.obj) := by
  obtain ⟨hlass, hpop, pts, w, hinj, hwpos, hwsum, hrep, hpts_feas, hpts_eq, hpts_min⟩ :=
    P.eq_popInf_and_exists_globalMin_of_isFlatMomentMatrix
      hκ₀' hκ' heq_deg hineq_deg hobj_deg hfeas hopt hflat
  have hL1 : L 1 = 1 := (P.isMomentSDPRelaxFeasible_iff.mp hfeas).1
  have hrank : 1 ≤ (momentMatrix κ' L).rank := one_le_rank_momentMatrix_of_map_one hL1
  exact ⟨hlass.trans hpop.symm, hpop.symm, hrank, pts, w, hinj, hwpos, hwsum, hrep,
    hpts_feas, hpts_eq, hpts_min⟩

/-- Every Dirac evaluation moment matrix `momentMatrix t (aeval u).toLinearMap` has rank `1`
and lies in `ProperCone.psdCone`. -/
theorem pointEval_momentSymm_psd_and_rank_one {σ : Type*} [Fintype σ] (t : ℕ) (u : σ → ℝ) :
    momentSymm t (aeval u).toLinearMap ∈ ProperCone.psdCone (BoundedDegreeIndex σ t) ∧
    (momentMatrix t (aeval u).toLinearMap).rank = 1 :=
  ⟨momentSymm_mem_psdCone_iff.mpr (posSemidef_momentMatrix_eval t u),
   rank_momentMatrix_eval_eq_one t u⟩

end FlatTruncationBridge

/-! ### 5. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private lemma totalDegree_sub_le {σ : Type*} (p q : MvPolynomial σ ℝ) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (totalDegree_add p (-q)).trans (max_le_max_left _ ?_)
  rw [show (-q : MvPolynomial σ ℝ) = C (-1) * q by simp]
  exact (totalDegree_mul (C (-1)) q).trans (by rw [totalDegree_C]; simp)

/-- Concrete non-vacuity and sharpness witness for `truncatedSOSCone`:
`X₀² + X₁²` lies in `truncatedSOSCone (Fin 2) 1`, while `-1` and `X₀` lie outside for every `d`. -/
theorem exists_mem_and_not_mem_truncatedSOSCone (d : ℕ) :
    ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ∈ truncatedSOSCone (Fin 2) 1 ∧
    (-1 : MvPolynomial (Fin 2) ℝ) ∉ truncatedSOSCone (Fin 2) d ∧
    (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∉ truncatedSOSCone (Fin 2) d :=
  ⟨isBoundedDegreeSOS_X_zero_sq_add_X_one_sq,
   not_isBoundedDegreeSOS_neg_one d,
   not_isBoundedDegreeSOS_X_zero d⟩

/-- Concrete unit-interval witness of Slater-strict moment feasibility and zero SOS–moment
duality gap for `f(x) = x²` on `[-1, 1]`. -/
theorem exists_unitInterval_slater_zeroGap_witness :
    IsStrictlyMomentRelaxFeasible 1 unitIntervalConstraint unitIntervalInteriorMoment ∧
    sosMaxLowerBound 1 unitIntervalConstraint (X (0 : Fin 1) ^ 2) =
      momentMinVal 1 unitIntervalConstraint (X (0 : Fin 1) ^ 2) ∧
    momentMinVal 1 unitIntervalConstraint (X (0 : Fin 1) ^ 2) = 0 := by
  have hslater := isStrictlyMomentRelaxFeasible_unitInterval
  have hval := momentMinVal_unitInterval_sq
  have hf : (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2 * 1 := by
    calc (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree
        ≤ 2 * (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree := totalDegree_pow _ 2
      _ ≤ 2 * 1 := by simp [totalDegree_X]
  have hg : ∀ j : Fin 1, polyHalfDegree (unitIntervalConstraint j) ≤ 1 := by
    intro j
    fin_cases j
    rw [polyHalfDegree_le_iff]
    have h1 : (1 - X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree ≤ 2 := by
      calc (1 - X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree
          ≤ max (1 : MvPolynomial (Fin 1) ℝ).totalDegree
              (X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) ℝ).totalDegree := totalDegree_sub_le _ _
        _ ≤ 2 := by
          rw [totalDegree_one]
          exact max_le (by omega) hf
    simpa [unitIntervalConstraint_def] using h1
  exact ⟨hslater, sosMaxLowerBound_eq_momentMinVal_of_slater hf hg hslater, hval⟩

/-- Concrete two-well polynomial optimization witness demonstrating Curto–Fialkow flat truncation
at order `κ = 2` and simultaneous extraction of two distinct global minimizers. -/
theorem exists_twoWell_flatTruncation_extraction_witness :
    twoWellPOPFin2.lasserreInf 2 = 0 ∧
    twoWellPOPFin2.popInf = 0 ∧
    ∃ (pts : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      Function.Injective pts ∧ (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧
      (∀ k, pts k ∈ twoWellPOPFin2.popFeasibleSet) ∧
      (∀ k, ∀ x ∈ twoWellPOPFin2.popFeasibleSet,
        eval (pts k) twoWellPOPFin2.obj ≤ eval x twoWellPOPFin2.obj) := by
  have h := exists_flat_globalMin_extraction_twoWellPOPFin2
  dsimp only at h
  rcases h with ⟨_, _, hrank, hlass, hpop, pts, w, hinj, hwpos, hwsum, hfeas, heval⟩
  let e : Fin 2 ≃ Fin (momentMatrix 2 _).rank := finCongr hrank.symm
  refine ⟨hlass, hpop, pts ∘ e, w ∘ e, hinj.comp e.injective, fun k ↦ hwpos (e k), ?_,
    fun k ↦ hfeas (e k), fun k x hx ↦ ?_⟩
  · simpa [Function.comp_apply] using Equiv.sum_comp e w |>.trans hwsum
  · have h0 : ((0 : ℝ) : EReal) ≤ (eval x twoWellPOPFin2.obj : EReal) := by
      simpa [hpop] using twoWellPOPFin2.popInf_le_of_mem hx
    have h0' : (0 : ℝ) ≤ eval x twoWellPOPFin2.obj := EReal.coe_le_coe_iff.mp h0
    change eval (pts (e k)) twoWellPOPFin2.obj ≤ eval x twoWellPOPFin2.obj
    rw [heval (e k)]
    exact h0'

end Witnesses

end Optimization.Conic.SOSInterop
