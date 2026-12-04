module

public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.Algebra.Lie.Free
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Algebra.Lie.Free.Grading

import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Tactic.Abel

/-!
# Graded Lie Polynomial Identities and $T_G$-Ideals

This module develops the foundational theory of $G$-graded polynomial identities and $T_G$-ideals
for internally `G`-graded Lie algebras (`GradedLieAlgebra ℒ`) over arbitrary commutative rings:

1. **Free $G$-graded Lie algebra (`FreeLieAlgebra.gradedWordDeg`, `FreeLieAlgebra.gradedGrading`,
   `FreeLieAlgebra.instGradedLieAlgebraGradedGrading`)**: for an additive commutative monoid `G`,
   each generator `(x, g) : X × G` has degree `g`, yielding an internal `GradedLieAlgebra`
   decomposition on `FreeLieAlgebra R (X × G)` and multidegree decomposition
   `FreeLieAlgebra.multihomSubmodule`.
2. **Graded valuations, identities, and $T_G$-ideals (`GradedLieAlgebra.IsGradedValuation`,
   `GradedLieAlgebra.IsGradedLieHom`, `GradedLieAlgebra.SatisfiesGradedLiePoly`,
   `GradedLieAlgebra.gradedTIdeal`, `FreeLieAlgebra.IsGradedTIdeal`, `FreeLieAlgebra.tIdealSpan`)**:
   closure under ideals and graded endomorphisms, universal characterization of `tIdealSpan`,
   compactness, monomial equivalence modulo a Lie ideal, support detection, independence, and
   minimal bases.
3. **Concrete `[Nontrivial]` witnesses over `ℚ`**: positive and negative graded-identity witnesses.

## Main declarations

* `FreeLieAlgebra.gradedWordDeg`, `FreeLieAlgebra.gradedGrading`,
  `FreeLieAlgebra.instGradedLieAlgebraGradedGrading`, `FreeLieAlgebra.of_mem_gradedGrading`.
* `FreeLieAlgebra.wordMultideg`, `FreeLieAlgebra.multihomSubmodule`,
  `FreeLieAlgebra.instGradedLieAlgebraMultihomSubmodule`.
* `GradedLieAlgebra.IsGradedValuation`, `GradedLieAlgebra.IsGradedLieHom`,
  `GradedLieAlgebra.renameGraded`, `GradedLieAlgebra.renameGradedEquiv`,
  `GradedLieAlgebra.SatisfiesGradedLiePoly`, `GradedLieAlgebra.gradedTIdeal`.
* `FreeLieAlgebra.IsGradedTIdeal`, `FreeLieAlgebra.tIdealSpan`,
  `FreeLieAlgebra.IsIndependentSet`, `FreeLieAlgebra.IsMinimalBasis`,
  `FreeLieAlgebra.MonomialEquiv`.
-/

@[expose] public section

open scoped DirectSum

/-! ### 1. Free $G$-graded Lie algebra `FreeLieAlgebra R (X × G)` -/

namespace FreeLieAlgebra

section GradedGrading

variable {R X G : Type*} [CommRing R] [AddCommMonoid G]

/-- The `G`-degree of a bracketed word in `FreeMagma (X × G)`, summing the second coordinates. -/
def gradedWordDeg : FreeMagma (X × G) → G
  | .of p => p.2
  | .mul u v => gradedWordDeg u + gradedWordDeg v

/-- Definitional characterization of `FreeLieAlgebra.gradedWordDeg` on a single letter. -/
@[simp]
theorem gradedWordDeg_of (p : X × G) : gradedWordDeg (FreeMagma.of p) = p.2 := rfl

/-- `FreeLieAlgebra.gradedWordDeg` adds degrees across magma products. -/
@[simp]
theorem gradedWordDeg_mul (u v : FreeMagma (X × G)) :
    gradedWordDeg (u * v) = gradedWordDeg u + gradedWordDeg v := rfl

variable (R X G)

/-- The `g`-th homogeneous `R`-submodule of `FreeLieAlgebra R (X × G)` spanned by bracketed words
whose `G`-degrees sum to `g`. -/
noncomputable def gradedGrading (g : G) : Submodule R (FreeLieAlgebra R (X × G)) :=
  Submodule.span R (TauCeti.FreeLieAlgebra.word R '' {w : FreeMagma (X × G) | gradedWordDeg w = g})

/-- Word-span characterization of `FreeLieAlgebra.gradedGrading`. -/
theorem gradedGrading_def (g : G) :
    gradedGrading R X G g =
      Submodule.span R
        (TauCeti.FreeLieAlgebra.word R '' {w : FreeMagma (X × G) | gradedWordDeg w = g}) := rfl

variable {R X G}

/-- A bracketed word belongs to the homogeneous component of its `G`-degree. -/
theorem word_mem_gradedGrading (w : FreeMagma (X × G)) :
    TauCeti.FreeLieAlgebra.word R w ∈ gradedGrading R X G (gradedWordDeg w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- Every generator `FreeLieAlgebra.of R (x, g)` is homogeneous of degree `g`. -/
@[simp]
theorem of_mem_gradedGrading (x : X) (g : G) :
    FreeLieAlgebra.of R (x, g) ∈ gradedGrading R X G g := by
  simpa only [TauCeti.FreeLieAlgebra.word_of, gradedWordDeg_of] using
    word_mem_gradedGrading (R := R) (FreeMagma.of (x, g))

/-- The homogeneous components of `FreeLieAlgebra R (X × G)` satisfy `SetLike.GradedBracket`. -/
instance instGradedBracketGradedGrading :
    SetLike.GradedBracket (gradedGrading R X G) (gradedGrading R X G) where
  bracket_mem := by
    intro i j x y hx hy
    let _ : LieRing (Module.End R (FreeLieAlgebra R (X × G))) := LieRing.ofAssociativeRing
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (gradedGrading R X G (i + j)) _ _ (LieAlgebra.ad R (FreeLieAlgebra R (X × G))).toLinearMap
      ?_ x y hx hy
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, ← TauCeti.FreeLieAlgebra.word_mul]
    have h := word_mem_gradedGrading (R := R) (u * v)
    have hu' : gradedWordDeg u = i := hu
    have hv' : gradedWordDeg v = j := hv
    simpa only [gradedWordDeg_mul, hu', hv', vadd_eq_add] using h

/-- The homogeneous components span all of `FreeLieAlgebra R (X × G)`. -/
theorem iSup_gradedGrading_eq_top : (⨆ g : G, gradedGrading R X G g) = ⊤ := by
  apply top_unique
  rw [← TauCeti.FreeLieAlgebra.span_range_word R (X × G), Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact le_iSup (gradedGrading R X G) (gradedWordDeg w) (word_mem_gradedGrading w)

private noncomputable def gradedLoopLift :
    FreeLieAlgebra R (X × G) →ₗ⁅R⁆ LieAlgebra.loopAlgebra R G (FreeLieAlgebra R (X × G)) :=
  FreeLieAlgebra.lift R fun p ↦
    AddMonoidAlgebra.single p.2 (1 : R) ⊗ₜ[R] FreeLieAlgebra.of R p

private theorem gradedLoopLift_word (w : FreeMagma (X × G)) :
    gradedLoopLift (R := R) (TauCeti.FreeLieAlgebra.word R w) =
      AddMonoidAlgebra.single (gradedWordDeg w) (1 : R) ⊗ₜ[R] TauCeti.FreeLieAlgebra.word R w := by
  induction w with
  | ih1 p => simp [gradedLoopLift]
  | ih2 u v hu hv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, hu, hv,
      LieAlgebra.ExtendScalars.bracket_tmul]
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, gradedWordDeg_mul]

private theorem gradedLoopLift_homogeneous_coeff (g : G)
    {x : FreeLieAlgebra R (X × G)} (hx : x ∈ gradedGrading R X G g) :
    LieAlgebra.LoopAlgebra.toFinsupp R G (FreeLieAlgebra R (X × G)) (gradedLoopLift x) =
      Finsupp.single g x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hw' : gradedWordDeg w = g := hw
    rw [gradedLoopLift_word, LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, hw']
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, Finsupp.single_add]
  | smul r x _ hx => simp only [map_smul, hx, Finsupp.smul_single]

/-- Homogeneous components of distinct `G`-degrees are independent. -/
theorem gradedGrading_iSupIndep : iSupIndep (gradedGrading R X G) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have h := congrArg
    (fun x ↦ LieAlgebra.LoopAlgebra.toFinsupp R G (FreeLieAlgebra R (X × G)) (gradedLoopLift x))
    hsum
  simp only [map_sum, map_zero] at h
  have hsingle : (∑ j ∈ s, Finsupp.single j (v j)) = 0 := by
    calc (∑ j ∈ s, Finsupp.single j (v j))
        = ∑ j ∈ s, LieAlgebra.LoopAlgebra.toFinsupp R G (FreeLieAlgebra R (X × G))
            (gradedLoopLift (v j)) :=
          Finset.sum_congr rfl fun j hj ↦ (gradedLoopLift_homogeneous_coeff j (hv j hj)).symm
      _ = 0 := h
  have hcoeff := congrArg (fun f : G →₀ FreeLieAlgebra R (X × G) ↦ f i) hsingle
  simpa [Finsupp.single_apply, hi] using hcoeff

/-- The `G`-homogeneous pieces form an internal direct sum of `FreeLieAlgebra R (X × G)`. -/
theorem isInternal_gradedGrading [DecidableEq G] :
    DirectSum.IsInternal (gradedGrading R X G) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    gradedGrading_iSupIndep iSup_gradedGrading_eq_top

/-- Internal `GradedLieAlgebra` instance on `FreeLieAlgebra R (X × G)`. -/
noncomputable instance instGradedLieAlgebraGradedGrading [DecidableEq G] :
    GradedLieAlgebra (gradedGrading R X G) where
  toGradedBracket := inferInstance
  toDecomposition := isInternal_gradedGrading.chooseDecomposition

end GradedGrading

/-! ### 2. Multidegree `α →₀ ℕ` grading on `FreeLieAlgebra R α` -/

section Multidegree

variable {R α : Type*} [CommRing R]

/-- The multidegree of a bracketed word `w : FreeMagma α`, counting occurrences of each generator
`a : α`. -/
noncomputable def wordMultideg : FreeMagma α → (α →₀ ℕ)
  | .of a => Finsupp.single a 1
  | .mul u v => wordMultideg u + wordMultideg v

/-- Single-generator multidegree is `Finsupp.single a 1`. -/
@[simp]
theorem wordMultideg_of (a : α) : wordMultideg (FreeMagma.of a) = Finsupp.single a 1 := rfl

/-- Multidegree adds across bracket products. -/
@[simp]
theorem wordMultideg_mul (u v : FreeMagma α) :
    wordMultideg (u * v) = wordMultideg u + wordMultideg v := rfl

/-- Total word length equals the sum of multidegree coordinates. -/
theorem wordMultideg_sum_eq_length (w : FreeMagma α) :
    (wordMultideg w).sum (fun _ k ↦ k) = w.length := by
  induction w with
  | ih1 a => simp [FreeMagma.length]
  | ih2 u v hu hv =>
    rw [wordMultideg_mul, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), hu, hv]
    rfl

variable (R α)

/-- The multihomogeneous component of `FreeLieAlgebra R α` of multidegree `m : α →₀ ℕ`. -/
noncomputable def multihomSubmodule (m : α →₀ ℕ) : Submodule R (FreeLieAlgebra R α) :=
  Submodule.span R (TauCeti.FreeLieAlgebra.word R '' {w : FreeMagma α | wordMultideg w = m})

/-- Word-span characterization of `FreeLieAlgebra.multihomSubmodule`. -/
theorem multihomSubmodule_def (m : α →₀ ℕ) :
    multihomSubmodule R α m =
      Submodule.span R (TauCeti.FreeLieAlgebra.word R '' {w : FreeMagma α | wordMultideg w = m}) :=
  rfl

variable {R α}

/-- Every bracketed word lies in the multihomogeneous component of its multidegree. -/
theorem word_mem_multihomSubmodule (w : FreeMagma α) :
    TauCeti.FreeLieAlgebra.word R w ∈ multihomSubmodule R α (wordMultideg w) :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

/-- Every generator lies in the multihomogeneous component of multidegree `Finsupp.single a 1`. -/
@[simp]
theorem of_mem_multihomSubmodule (a : α) :
    FreeLieAlgebra.of R a ∈ multihomSubmodule R α (Finsupp.single a 1) := by
  simpa only [TauCeti.FreeLieAlgebra.word_of, wordMultideg_of] using
    word_mem_multihomSubmodule (R := R) (FreeMagma.of a)

/-- Bracketing adds multidegrees. -/
instance instGradedBracketMultihomSubmodule :
    SetLike.GradedBracket (multihomSubmodule R α) (multihomSubmodule R α) where
  bracket_mem := by
    intro i j x y hx hy
    let _ : LieRing (Module.End R (FreeLieAlgebra R α)) := LieRing.ofAssociativeRing
    refine LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (multihomSubmodule R α (i + j)) _ _ (LieAlgebra.ad R (FreeLieAlgebra R α)).toLinearMap
      ?_ x y hx hy
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [LieHom.coe_toLinearMap, LieAlgebra.ad_apply, ← TauCeti.FreeLieAlgebra.word_mul]
    have h := word_mem_multihomSubmodule (R := R) (u * v)
    have hu' : wordMultideg u = i := hu
    have hv' : wordMultideg v = j := hv
    simpa only [wordMultideg_mul, hu', hv', vadd_eq_add] using h

/-- The multihomogeneous components span `FreeLieAlgebra R α`. -/
theorem iSup_multihomSubmodule_eq_top : (⨆ m : α →₀ ℕ, multihomSubmodule R α m) = ⊤ := by
  apply top_unique
  rw [← TauCeti.FreeLieAlgebra.span_range_word R α, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  exact le_iSup (multihomSubmodule R α) (wordMultideg w) (word_mem_multihomSubmodule w)

private noncomputable def multihomLoopLift :
    FreeLieAlgebra R α →ₗ⁅R⁆ LieAlgebra.loopAlgebra R (α →₀ ℕ) (FreeLieAlgebra R α) :=
  FreeLieAlgebra.lift R fun a ↦
    AddMonoidAlgebra.single (Finsupp.single a 1) (1 : R) ⊗ₜ[R] FreeLieAlgebra.of R a

private theorem multihomLoopLift_word (w : FreeMagma α) :
    multihomLoopLift (R := R) (TauCeti.FreeLieAlgebra.word R w) =
      AddMonoidAlgebra.single (wordMultideg w) (1 : R) ⊗ₜ[R] TauCeti.FreeLieAlgebra.word R w := by
  induction w with
  | ih1 a => simp [multihomLoopLift]
  | ih2 u v hu hv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, hu, hv,
      LieAlgebra.ExtendScalars.bracket_tmul]
    simp only [AddMonoidAlgebra.single_mul_single, one_mul, wordMultideg_mul]

private theorem multihomLoopLift_coeff (m : α →₀ ℕ) {x : FreeLieAlgebra R α}
    (hx : x ∈ multihomSubmodule R α m) :
    LieAlgebra.LoopAlgebra.toFinsupp R (α →₀ ℕ) (FreeLieAlgebra R α) (multihomLoopLift x) =
      Finsupp.single m x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hw' : wordMultideg w = m := hw
    rw [multihomLoopLift_word, LieAlgebra.LoopAlgebra.toFinsupp_single_tmul, hw']
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, Finsupp.single_add]
  | smul r x _ hx => simp only [map_smul, hx, Finsupp.smul_single]

/-- Distinct multihomogeneous components are independent. -/
theorem multihomSubmodule_iSupIndep : iSupIndep (multihomSubmodule R α) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum i hi
  have h := congrArg
    (fun x ↦ LieAlgebra.LoopAlgebra.toFinsupp R (α →₀ ℕ) (FreeLieAlgebra R α) (multihomLoopLift x))
    hsum
  simp only [map_sum, map_zero] at h
  have hsingle : (∑ j ∈ s, Finsupp.single j (v j)) = 0 := by
    calc (∑ j ∈ s, Finsupp.single j (v j))
        = ∑ j ∈ s, LieAlgebra.LoopAlgebra.toFinsupp R (α →₀ ℕ) (FreeLieAlgebra R α)
            (multihomLoopLift (v j)) :=
          Finset.sum_congr rfl fun j hj ↦ (multihomLoopLift_coeff j (hv j hj)).symm
      _ = 0 := h
  have hcoeff := congrArg (fun f : (α →₀ ℕ) →₀ FreeLieAlgebra R α ↦ f i) hsingle
  simpa [Finsupp.single_apply, hi] using hcoeff

/-- Internal direct-sum decomposition of `FreeLieAlgebra R α` by multidegree. -/
theorem isInternal_multihomSubmodule [DecidableEq α] :
    DirectSum.IsInternal (multihomSubmodule R α) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    multihomSubmodule_iSupIndep iSup_multihomSubmodule_eq_top

/-- Internal `GradedLieAlgebra` instance by multidegree `α →₀ ℕ`. -/
noncomputable instance instGradedLieAlgebraMultihomSubmodule [DecidableEq α] :
    GradedLieAlgebra (multihomSubmodule R α) where
  toGradedBracket := inferInstance
  toDecomposition := isInternal_multihomSubmodule.chooseDecomposition

/-- Any multihomogeneous polynomial of multidegree `m` on `X × G` is `G`-homogeneous of degree
`m.sum (fun p k ↦ k • p.2)`. -/
theorem multihomSubmodule_le_gradedGrading {X G : Type*} [AddCommMonoid G] (m : (X × G) →₀ ℕ) :
    multihomSubmodule R (X × G) m ≤ gradedGrading R X G (m.sum fun p k ↦ k • p.2) := by
  rw [multihomSubmodule_def, Submodule.span_le]
  rintro _ ⟨w, hw, rfl⟩
  have hdeg : ∀ u : FreeMagma (X × G),
      gradedWordDeg u = (wordMultideg u).sum (fun p k ↦ k • p.2) := by
    intro u
    induction u with
    | ih1 p => simp [gradedWordDeg]
    | ih2 u₁ u₂ hu₁ hu₂ =>
      rw [gradedWordDeg_mul, wordMultideg_mul,
        Finsupp.sum_add_index' (h := fun (p : X × G) (k : ℕ) ↦ k • p.2)
          (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _), hu₁, hu₂]
  have hw' : wordMultideg w = m := hw
  rw [← hw', ← hdeg w]
  exact word_mem_gradedGrading w

/-- Every `FreeLieAlgebra` element is a finite sum of its multihomogeneous components. -/
theorem eq_sum_multihom_decompose [DecidableEq α] (f : FreeLieAlgebra R α) :
    ∃ s : Finset (α →₀ ℕ),
      f = ∑ m ∈ s, (DirectSum.decompose (multihomSubmodule R α) f m : FreeLieAlgebra R α) := by
  classical
  exact ⟨_, (DirectSum.sum_support_decompose (multihomSubmodule R α) f).symm⟩

end Multidegree

end FreeLieAlgebra

/-! ### 3. Graded valuations, graded Lie homomorphisms, and $T_G$-ideals -/

namespace GradedLieAlgebra

section GradedValuations

variable {R X G L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- A valuation `v : X × G → L` is a **graded valuation** for a `G`-indexed family of submodules
`ℒ : G → Submodule R L` if `v (x, g) ∈ ℒ g` for all `x : X` and `g : G`. -/
def IsGradedValuation (ℒ : G → Submodule R L) (v : X × G → L) : Prop :=
  ∀ (x : X) (g : G), v (x, g) ∈ ℒ g

/-- Definitional unfolding of `GradedLieAlgebra.IsGradedValuation`. -/
theorem isGradedValuation_def (ℒ : G → Submodule R L) (v : X × G → L) :
    IsGradedValuation ℒ v = ∀ (x : X) (g : G), v (x, g) ∈ ℒ g := rfl

/-- Characterization of `GradedLieAlgebra.IsGradedValuation`. -/
@[grind =]
theorem isGradedValuation_iff {ℒ : G → Submodule R L} {v : X × G → L} :
    IsGradedValuation ℒ v ↔ ∀ (x : X) (g : G), v (x, g) ∈ ℒ g := Iff.rfl

/-- The canonical generator inclusion `FreeLieAlgebra.of R` is a graded valuation for
`FreeLieAlgebra.gradedGrading R X G`. -/
@[simp]
theorem isGradedValuation_of [AddCommMonoid G] :
    IsGradedValuation (FreeLieAlgebra.gradedGrading R X G) (FreeLieAlgebra.of R) :=
  fun x g ↦ FreeLieAlgebra.of_mem_gradedGrading x g

/-- A Lie homomorphism `φ : L →ₗ⁅R⁆ L'` is **graded** with respect to `ℒ` and `ℒ'` if
`φ (ℒ g) ≤ ℒ' g` for every `g : G`. -/
def IsGradedLieHom (ℒ : G → Submodule R L) (ℒ' : G → Submodule R L') (φ : L →ₗ⁅R⁆ L') : Prop :=
  ∀ (g : G) {x : L}, x ∈ ℒ g → φ x ∈ ℒ' g

/-- Definitional unfolding of `GradedLieAlgebra.IsGradedLieHom`. -/
theorem isGradedLieHom_def (ℒ : G → Submodule R L) (ℒ' : G → Submodule R L') (φ : L →ₗ⁅R⁆ L') :
    IsGradedLieHom ℒ ℒ' φ = ∀ (g : G) {x : L}, x ∈ ℒ g → φ x ∈ ℒ' g := rfl

/-- The identity Lie homomorphism is graded. -/
@[simp]
theorem isGradedLieHom_id (ℒ : G → Submodule R L) :
    IsGradedLieHom ℒ ℒ (LieHom.id : L →ₗ⁅R⁆ L) :=
  fun _ _ hx ↦ hx

/-- Composition of graded Lie homomorphisms is graded. -/
theorem IsGradedLieHom.comp {L'' : Type*} [LieRing L''] [LieAlgebra R L'']
    {ℒ : G → Submodule R L} {ℒ' : G → Submodule R L'} {ℒ'' : G → Submodule R L''}
    {φ : L' →ₗ⁅R⁆ L''} {ψ : L →ₗ⁅R⁆ L'}
    (hφ : IsGradedLieHom ℒ' ℒ'' φ) (hψ : IsGradedLieHom ℒ ℒ' ψ) :
    IsGradedLieHom ℒ ℒ'' (φ.comp ψ) :=
  fun g _ hx ↦ hφ g (hψ g hx)

/-- Lifting a graded valuation evaluates a bracketed word into the component of its `G`-degree. -/
theorem lift_word_mem [AddCommMonoid G] {ℒ : G → Submodule R L} [SetLike.GradedBracket ℒ ℒ]
    {v : X × G → L} (hv : IsGradedValuation ℒ v) (w : FreeMagma (X × G)) :
    FreeLieAlgebra.lift R v (TauCeti.FreeLieAlgebra.word R w) ∈
      ℒ (FreeLieAlgebra.gradedWordDeg w) := by
  induction w with
  | ih1 p =>
    rw [TauCeti.FreeLieAlgebra.word_of, FreeLieAlgebra.lift_of_apply,
      FreeLieAlgebra.gradedWordDeg_of]
    exact hv p.1 p.2
  | ih2 u v hu hv =>
    rw [TauCeti.FreeLieAlgebra.word_mul, LieHom.map_lie, FreeLieAlgebra.gradedWordDeg_mul]
    simpa only [vadd_eq_add] using SetLike.GradedBracket.bracket_mem hu hv

/-- Lifting a graded valuation sends every `G`-homogeneous element of `FreeLieAlgebra R (X × G)`
into the corresponding homogeneous component of `L`. -/
theorem isGradedLieHom_lift [AddCommMonoid G] {ℒ : G → Submodule R L} [SetLike.GradedBracket ℒ ℒ]
    {v : X × G → L} (hv : IsGradedValuation ℒ v) :
    IsGradedLieHom (FreeLieAlgebra.gradedGrading R X G) ℒ (FreeLieAlgebra.lift R v) := by
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    have hw' : FreeLieAlgebra.gradedWordDeg w = g := hw
    rw [← hw']
    exact lift_word_mem hv w
  | zero => rw [map_zero]; exact (ℒ g).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (ℒ g).add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact (ℒ g).smul_mem r hx

/-- A Lie homomorphism out of `FreeLieAlgebra R (X × G)` is graded if and only if its restriction
to generators is a graded valuation. -/
theorem isGradedLieHom_iff_isGradedValuation [AddCommMonoid G]
    {ℒ : G → Submodule R L} [SetLike.GradedBracket ℒ ℒ]
    (φ : FreeLieAlgebra R (X × G) →ₗ⁅R⁆ L) :
    IsGradedLieHom (FreeLieAlgebra.gradedGrading R X G) ℒ φ ↔
      IsGradedValuation ℒ (φ ∘ FreeLieAlgebra.of R) := by
  constructor
  · intro hφ x g
    exact hφ g (FreeLieAlgebra.of_mem_gradedGrading x g)
  · intro hv
    have hEq : FreeLieAlgebra.lift R (φ ∘ FreeLieAlgebra.of R) = φ :=
      ((FreeLieAlgebra.lift_unique _ φ).mp rfl).symm
    rw [← hEq]
    exact isGradedLieHom_lift hv

/-- Renaming the variable index type `X → Y` defines a graded Lie homomorphism preserving
`G`-degrees. -/
noncomputable def renameGraded {Y : Type*} (e : X → Y) :
    FreeLieAlgebra R (X × G) →ₗ⁅R⁆ FreeLieAlgebra R (Y × G) :=
  FreeLieAlgebra.lift R (fun p ↦ FreeLieAlgebra.of R (e p.1, p.2))

/-- `renameGraded` maps each generator `(x, g)` to `(e x, g)`. -/
@[simp]
theorem renameGraded_of {Y : Type*} (e : X → Y) (x : X) (g : G) :
    renameGraded (R := R) e (FreeLieAlgebra.of R (x, g)) = FreeLieAlgebra.of R (e x, g) :=
  FreeLieAlgebra.lift_of_apply _ _

/-- `renameGraded` is a graded Lie homomorphism. -/
theorem isGradedLieHom_renameGraded [AddCommMonoid G] {Y : Type*} (e : X → Y) :
    IsGradedLieHom (FreeLieAlgebra.gradedGrading R X G) (FreeLieAlgebra.gradedGrading R Y G)
      (renameGraded (R := R) e) :=
  isGradedLieHom_lift fun x g ↦ FreeLieAlgebra.of_mem_gradedGrading (e x) g

/-- An equivalence `e : X ≃ Y` induces a graded Lie algebra isomorphism
`FreeLieAlgebra R (X × G) ≃ₗ⁅R⁆ FreeLieAlgebra R (Y × G)`. -/
noncomputable def renameGradedEquiv {Y : Type*} (e : X ≃ Y) :
    FreeLieAlgebra R (X × G) ≃ₗ⁅R⁆ FreeLieAlgebra R (Y × G) where
  toLieHom := renameGraded (R := R) (G := G) e
  invFun := renameGraded (R := R) (G := G) e.symm
  left_inv z := by
    have h1 : (renameGraded (R := R) (G := G) e.symm).comp (renameGraded (R := R) (G := G) e) =
        FreeLieAlgebra.lift R (FreeLieAlgebra.of R) := by
      apply (FreeLieAlgebra.lift_unique _ _).mp
      ext ⟨x, g⟩
      simp [renameGraded]
    have h2 : (LieHom.id : FreeLieAlgebra R (X × G) →ₗ⁅R⁆ FreeLieAlgebra R (X × G)) =
        FreeLieAlgebra.lift R (FreeLieAlgebra.of R) := by
      apply (FreeLieAlgebra.lift_unique _ _).mp
      rfl
    exact DFunLike.congr_fun (h1.trans h2.symm) z
  right_inv z := by
    have h1 : (renameGraded (R := R) (G := G) e).comp (renameGraded (R := R) (G := G) e.symm) =
        FreeLieAlgebra.lift R (FreeLieAlgebra.of R) := by
      apply (FreeLieAlgebra.lift_unique _ _).mp
      ext ⟨y, g⟩
      simp [renameGraded]
    have h2 : (LieHom.id : FreeLieAlgebra R (Y × G) →ₗ⁅R⁆ FreeLieAlgebra R (Y × G)) =
        FreeLieAlgebra.lift R (FreeLieAlgebra.of R) := by
      apply (FreeLieAlgebra.lift_unique _ _).mp
      rfl
    exact DFunLike.congr_fun (h1.trans h2.symm) z

/-- Applying `renameGradedEquiv` to a generator `(x, g)` yields `(e x, g)`. -/
@[simp]
theorem renameGradedEquiv_of {Y : Type*} (e : X ≃ Y) (x : X) (g : G) :
    renameGradedEquiv (R := R) e (FreeLieAlgebra.of R (x, g)) = FreeLieAlgebra.of R (e x, g) :=
  renameGraded_of e x g

/-- Applying `(renameGradedEquiv e).symm` to `(y, g)` yields `(e.symm y, g)`. -/
@[simp]
theorem renameGradedEquiv_symm_of {Y : Type*} (e : X ≃ Y) (y : Y) (g : G) :
    (renameGradedEquiv (R := R) e).symm (FreeLieAlgebra.of R (y, g)) =
      FreeLieAlgebra.of R (e.symm y, g) :=
  renameGraded_of e.symm y g

end GradedValuations

section GradedPolyIdentities

variable (R : Type*) {X Y G L L' : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing L'] [LieAlgebra R L']

/-- A `G`-graded Lie algebra `(L, ℒ)` **satisfies** a graded Lie polynomial
`f : FreeLieAlgebra R (X × G)` if `FreeLieAlgebra.lift R v f = 0` for every graded valuation
`v : X × G → L`. -/
def SatisfiesGradedLiePoly (ℒ : G → Submodule R L) (f : FreeLieAlgebra R (X × G)) : Prop :=
  ∀ v : X × G → L, IsGradedValuation ℒ v → FreeLieAlgebra.lift R v f = 0

variable {R}

/-- Definitional unfolding of `GradedLieAlgebra.SatisfiesGradedLiePoly`. -/
theorem satisfiesGradedLiePoly_def (ℒ : G → Submodule R L) (f : FreeLieAlgebra R (X × G)) :
    SatisfiesGradedLiePoly R ℒ f =
      ∀ v : X × G → L, IsGradedValuation ℒ v → FreeLieAlgebra.lift R v f = 0 := rfl

/-- Characterization of `SatisfiesGradedLiePoly`. -/
@[grind =]
theorem satisfiesGradedLiePoly_iff {ℒ : G → Submodule R L} {f : FreeLieAlgebra R (X × G)} :
    SatisfiesGradedLiePoly R ℒ f ↔
      ∀ v : X × G → L, IsGradedValuation ℒ v → FreeLieAlgebra.lift R v f = 0 := Iff.rfl

/-- Every graded Lie algebra satisfies `0`. -/
@[simp]
theorem satisfiesGradedLiePoly_zero (ℒ : G → Submodule R L) :
    SatisfiesGradedLiePoly R ℒ (0 : FreeLieAlgebra R (X × G)) :=
  fun _ _ ↦ map_zero _

/-- Graded Lie identities are closed under addition. -/
theorem SatisfiesGradedLiePoly.add {ℒ : G → Submodule R L} {f g : FreeLieAlgebra R (X × G)}
    (hf : SatisfiesGradedLiePoly R ℒ f) (hg : SatisfiesGradedLiePoly R ℒ g) :
    SatisfiesGradedLiePoly R ℒ (f + g) :=
  fun v hv ↦ by rw [map_add, hf v hv, hg v hv, add_zero]

/-- Graded Lie identities are closed under scalar multiplication. -/
theorem SatisfiesGradedLiePoly.smul {ℒ : G → Submodule R L} (r : R) {f : FreeLieAlgebra R (X × G)}
    (hf : SatisfiesGradedLiePoly R ℒ f) :
    SatisfiesGradedLiePoly R ℒ (r • f) :=
  fun v hv ↦ by rw [map_smul, hf v hv, smul_zero]

/-- Graded Lie identities absorb brackets on the left. -/
theorem SatisfiesGradedLiePoly.lie_left {ℒ : G → Submodule R L} (g : FreeLieAlgebra R (X × G))
    {f : FreeLieAlgebra R (X × G)} (hf : SatisfiesGradedLiePoly R ℒ f) :
    SatisfiesGradedLiePoly R ℒ ⁅g, f⁆ :=
  fun v hv ↦ by rw [LieHom.map_lie, hf v hv, lie_zero]

/-- Graded Lie identities absorb brackets on the right. -/
theorem SatisfiesGradedLiePoly.lie_right {ℒ : G → Submodule R L}
    {f : FreeLieAlgebra R (X × G)} (hf : SatisfiesGradedLiePoly R ℒ f)
    (g : FreeLieAlgebra R (X × G)) :
    SatisfiesGradedLiePoly R ℒ ⁅f, g⁆ :=
  fun v hv ↦ by rw [LieHom.map_lie, hf v hv, zero_lie]

/-- Graded Lie identities are closed under graded homomorphisms between free graded Lie algebras. -/
theorem SatisfiesGradedLiePoly.comp_gradedHom [AddCommMonoid G]
    {ℒ : G → Submodule R L} [SetLike.GradedBracket ℒ ℒ]
    (φ : FreeLieAlgebra R (X × G) →ₗ⁅R⁆ FreeLieAlgebra R (Y × G))
    (hφ : IsGradedLieHom (FreeLieAlgebra.gradedGrading R X G)
      (FreeLieAlgebra.gradedGrading R Y G) φ)
    {f : FreeLieAlgebra R (X × G)} (hf : SatisfiesGradedLiePoly R ℒ f) :
    SatisfiesGradedLiePoly R ℒ (φ f) := by
  intro v hv
  have hcomp : (FreeLieAlgebra.lift R v).comp φ =
      FreeLieAlgebra.lift R ((FreeLieAlgebra.lift R v) ∘ φ ∘ FreeLieAlgebra.of R) := by
    apply (FreeLieAlgebra.lift_unique _ _).mp
    rfl
  have hv' : IsGradedValuation ℒ ((FreeLieAlgebra.lift R v) ∘ φ ∘ FreeLieAlgebra.of R) :=
    fun x g ↦ isGradedLieHom_lift hv g (hφ g (FreeLieAlgebra.of_mem_gradedGrading x g))
  change ((FreeLieAlgebra.lift R v).comp φ) f = 0
  rw [hcomp]
  exact hf _ hv'

end GradedPolyIdentities

section GradedTIdeal

variable (R X : Type*) {G L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The `T_G`-ideal `T_G(L)` of all `G`-graded Lie identities of `(L, ℒ)` in
`FreeLieAlgebra R (X × G)`. -/
def gradedTIdeal (ℒ : G → Submodule R L) :
    LieIdeal R (FreeLieAlgebra R (X × G)) where
  carrier := {f | SatisfiesGradedLiePoly R ℒ f}
  zero_mem' := satisfiesGradedLiePoly_zero ℒ
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r
  lie_mem {g _} hf := hf.lie_left g

end GradedTIdeal

section GradedPolyIdentitiesProps

variable {R X Y G L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Membership in `GradedLieAlgebra.gradedTIdeal` is equivalent to `SatisfiesGradedLiePoly`. -/
@[simp, grind =]
theorem mem_gradedTIdeal_iff {ℒ : G → Submodule R L} {f : FreeLieAlgebra R (X × G)} :
    f ∈ gradedTIdeal R X ℒ ↔ SatisfiesGradedLiePoly R ℒ f := Iff.rfl

/-- A generator `of R (x, g)` is a graded identity if and only if `ℒ g = ⊥`. -/
theorem of_mem_gradedTIdeal_iff {ℒ : G → Submodule R L} (x : X) (g : G) :
    FreeLieAlgebra.of R (x, g) ∈ gradedTIdeal R X ℒ ↔ ℒ g = ⊥ := by
  classical
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro a ha
    let v : X × G → L := fun p ↦ if p = (x, g) then a else 0
    have hv : IsGradedValuation ℒ v := by
      intro y h'
      by_cases hp : (y, h') = (x, g)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        simpa [v] using ha
      · simp [v, hp]
    have hev := h v hv
    simpa [v] using hev
  · intro hbot v hv
    rw [FreeLieAlgebra.lift_of_apply]
    have hmem := hv x g
    rw [hbot, Submodule.mem_bot] at hmem
    exact hmem

/-- Graded Lie isomorphism invariance of `gradedTIdeal`. -/
theorem gradedTIdeal_eq_of_lieEquiv {ℒ : G → Submodule R L} {ℒ' : G → Submodule R L'}
    (e : L ≃ₗ⁅R⁆ L')
    (he : ∀ g x, x ∈ ℒ g ↔ e x ∈ ℒ' g) :
    gradedTIdeal R X ℒ = gradedTIdeal R X ℒ' := by
  ext f
  simp only [mem_gradedTIdeal_iff, satisfiesGradedLiePoly_iff]
  constructor
  · intro hf v hv
    let v' : X × G → L := fun p ↦ e.symm (v p)
    have hv' : IsGradedValuation ℒ v' := fun x g ↦ (he g _).mpr (by simpa [v'] using hv x g)
    have hcomp : (e : L →ₗ⁅R⁆ L').comp (FreeLieAlgebra.lift R v') = FreeLieAlgebra.lift R v := by
      apply (FreeLieAlgebra.lift_unique _ _).mp
      ext p; simp [v']
    rw [← hcomp, LieHom.comp_apply, hf v' hv', map_zero]
  · intro hf v hv
    let v' : X × G → L' := fun p ↦ e (v p)
    have hv' : IsGradedValuation ℒ' v' := fun x g ↦ (he g _).mp (hv x g)
    have hcomp : (e : L →ₗ⁅R⁆ L').comp (FreeLieAlgebra.lift R v) = FreeLieAlgebra.lift R v' := by
      apply (FreeLieAlgebra.lift_unique _ _).mp
      ext p; simp [v']
    apply e.injective
    change ((e : L →ₗ⁅R⁆ L').comp (FreeLieAlgebra.lift R v)) f = e 0
    rw [hcomp, hf v' hv', map_zero]

/-- Pushing forward a graded identity along a surjective graded Lie homomorphism. -/
theorem SatisfiesGradedLiePoly.of_surjective [AddCommMonoid G] [DecidableEq G]
    {ℒ : G → Submodule R L} {ℒ' : G → Submodule R L'}
    [GradedLieAlgebra ℒ] [GradedLieAlgebra ℒ']
    (φ : L →ₗ⁅R⁆ L') (hφg : IsGradedLieHom ℒ ℒ' φ) (hφs : Function.Surjective φ)
    {f : FreeLieAlgebra R (X × G)} (hf : SatisfiesGradedLiePoly R ℒ f) :
    SatisfiesGradedLiePoly R ℒ' f := by
  classical
  intro v' hv'
  have hsurj : ∀ p : X × G, ∃ a ∈ ℒ p.2, φ a = v' p := by
    intro p
    obtain ⟨x, hx⟩ := hφs (v' p)
    refine ⟨DirectSum.decompose ℒ x p.2, Submodule.coe_mem _, ?_⟩
    have hsum : ∑ i ∈ (DirectSum.decompose ℒ x).support, φ (DirectSum.decompose ℒ x i) = v' p := by
      rw [← map_sum, DirectSum.sum_support_decompose ℒ x, hx]
    have hdecomp : DirectSum.decompose ℒ' (v' p) =
        ∑ i ∈ (DirectSum.decompose ℒ x).support,
          DirectSum.of (fun j ↦ ℒ' j) i
            ⟨φ (DirectSum.decompose ℒ x i), hφg i (Submodule.coe_mem _)⟩ := by
      rw [← hsum]
      have hmap : ∀ (s : Finset G) (F : G → L'),
          DirectSum.decompose ℒ' (∑ i ∈ s, F i) = ∑ i ∈ s, DirectSum.decompose ℒ' (F i) := by
        intro s F
        induction s using Finset.induction_on with
        | empty => simp [DirectSum.decompose_zero]
        | insert a s ha ih => simp [Finset.sum_insert ha, DirectSum.decompose_add, ih]
      rw [hmap]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [DirectSum.decompose_of_mem ℒ' (hφg i (Submodule.coe_mem _))]
    have hval := congrArg (fun d : ⨁ j, ℒ' j ↦ (d p.2 : L')) hdecomp
    rw [DirectSum.decompose_of_mem_same ℒ' (hv' p.1 p.2)] at hval
    have hsum_eval : ∀ (s : Finset G) (F : G → ⨁ j, ℒ' j),
        ((∑ i ∈ s, F i) p.2 : L') = ∑ i ∈ s, ((F i) p.2 : L') := by
      intro s F
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_eval] at hval
    by_cases hp : p.2 ∈ (DirectSum.decompose ℒ x).support
    · rw [Finset.sum_eq_single p.2] at hval
      · simpa [DirectSum.of_eq_same] using hval.symm
      · intro b _ hb
        have hne : p.2 ≠ b := hb.symm
        simp [DirectSum.of_eq_of_ne _ _ _ hne]
      · intro hnp; exact absurd hp hnp
    · rw [Finset.sum_eq_zero] at hval
      · have hzero : (DirectSum.decompose ℒ x p.2 : L) = 0 := by
          have := DFinsupp.notMem_support_iff.mp hp
          exact congrArg Subtype.val this
        rw [hzero, map_zero, hval]
      · intro b hb
        have hne : p.2 ≠ b := fun h ↦ hp (h.symm ▸ hb)
        simp [DirectSum.of_eq_of_ne _ _ _ hne]
  choose v hv_mem hv_eq using hsurj
  have hcomp : φ.comp (FreeLieAlgebra.lift R v) = FreeLieAlgebra.lift R v' := by
    apply (FreeLieAlgebra.lift_unique _ _).mp
    ext p; simpa using hv_eq p
  rw [← hcomp, LieHom.comp_apply, hf v (fun x g ↦ hv_mem (x, g)), map_zero]

/-- Reflecting a graded identity along an injective graded Lie homomorphism. -/
theorem SatisfiesGradedLiePoly.of_injective
    {ℒ : G → Submodule R L} {ℒ' : G → Submodule R L'}
    (φ : L →ₗ⁅R⁆ L') (hφg : IsGradedLieHom ℒ ℒ' φ) (hφi : Function.Injective φ)
    {f : FreeLieAlgebra R (X × G)} (hf : SatisfiesGradedLiePoly R ℒ' f) :
    SatisfiesGradedLiePoly R ℒ f := by
  intro v hv
  apply hφi
  have hcomp : φ.comp (FreeLieAlgebra.lift R v) = FreeLieAlgebra.lift R (φ ∘ v) := by
    apply (FreeLieAlgebra.lift_unique _ _).mp
    ext p; simp
  rw [map_zero, ← LieHom.comp_apply, hcomp]
  exact hf (φ ∘ v) (fun x g ↦ hφg g (hv x g))

/-- The support of a `G`-graded Lie algebra `ℒ`: all `g : G` with `ℒ g ≠ ⊥`. -/
def support (ℒ : G → Submodule R L) : Set G :=
  {g : G | ℒ g ≠ ⊥}

/-- Membership in `GradedLieAlgebra.support`. -/
@[simp, grind =]
theorem mem_support_iff {ℒ : G → Submodule R L} {g : G} :
    g ∈ support ℒ ↔ ℒ g ≠ ⊥ := Iff.rfl

/-- The graded annihilator set `C(g) = {h ∈ G | [ℒ g, ℒ h] = 0}`. -/
def commZeroSet (ℒ : G → Submodule R L) (g : G) : Set G :=
  {h : G | ∀ a ∈ ℒ g, ∀ b ∈ ℒ h, ⁅a, b⁆ = 0}

/-- Membership in `GradedLieAlgebra.commZeroSet`. -/
@[simp, grind =]
theorem mem_commZeroSet_iff {ℒ : G → Submodule R L} {g h : G} :
    h ∈ commZeroSet ℒ g ↔ ∀ a ∈ ℒ g, ∀ b ∈ ℒ h, ⁅a, b⁆ = 0 := Iff.rfl

end GradedPolyIdentitiesProps

end GradedLieAlgebra

/-! ### 4. $T_G$-ideals, generation `⟨S⟩_G`, compactness, and monomial equivalence -/

namespace FreeLieAlgebra

section TIdeal

variable {R X G : Type*} [CommRing R] [AddCommMonoid G]

/-- A Lie ideal `I` of `FreeLieAlgebra R (X × G)` is a **`T_G`-ideal** if it is invariant under
every graded endomorphism of `FreeLieAlgebra R (X × G)`. -/
def IsGradedTIdeal (I : LieIdeal R (FreeLieAlgebra R (X × G))) : Prop :=
  ∀ φ : FreeLieAlgebra R (X × G) →ₗ⁅R⁆ FreeLieAlgebra R (X × G),
    GradedLieAlgebra.IsGradedLieHom (gradedGrading R X G) (gradedGrading R X G) φ →
    ∀ f ∈ I, φ f ∈ I

/-- Definitional unfolding of `FreeLieAlgebra.IsGradedTIdeal`. -/
theorem isGradedTIdeal_def (I : LieIdeal R (FreeLieAlgebra R (X × G))) :
    IsGradedTIdeal I =
      ∀ φ : FreeLieAlgebra R (X × G) →ₗ⁅R⁆ FreeLieAlgebra R (X × G),
        GradedLieAlgebra.IsGradedLieHom (gradedGrading R X G) (gradedGrading R X G) φ →
        ∀ f ∈ I, φ f ∈ I := rfl

/-- Characterization of `FreeLieAlgebra.IsGradedTIdeal`. -/
@[grind =]
theorem isGradedTIdeal_iff {I : LieIdeal R (FreeLieAlgebra R (X × G))} :
    IsGradedTIdeal I ↔
      ∀ φ : FreeLieAlgebra R (X × G) →ₗ⁅R⁆ FreeLieAlgebra R (X × G),
        GradedLieAlgebra.IsGradedLieHom (gradedGrading R X G) (gradedGrading R X G) φ →
        ∀ f ∈ I, φ f ∈ I := Iff.rfl

/-- `gradedTIdeal R X ℒ` is always a `T_G`-ideal. -/
theorem isGradedTIdeal_gradedTIdeal {L : Type*} [LieRing L] [LieAlgebra R L]
    (ℒ : G → Submodule R L) [SetLike.GradedBracket ℒ ℒ] :
    IsGradedTIdeal (GradedLieAlgebra.gradedTIdeal R X ℒ) :=
  fun φ hφ _ hf ↦ hf.comp_gradedHom φ hφ

omit [AddCommMonoid G] in
private theorem mem_sInf_lieIdeal {S : Set (LieIdeal R (FreeLieAlgebra R (X × G)))}
    {f : FreeLieAlgebra R (X × G)} :
    f ∈ sInf S ↔ ∀ I ∈ S, f ∈ I := by
  change f ∈ (sInf S).toSubmodule ↔ ∀ I ∈ S, f ∈ I
  rw [LieSubmodule.sInf_toSubmodule, Submodule.mem_sInf]
  constructor
  · intro h I hI
    exact h I.toSubmodule ⟨I, hI, rfl⟩
  · rintro h _ ⟨I, hI, rfl⟩
    exact h I hI

/-- Arbitrary infima of `T_G`-ideals are `T_G`-ideals. -/
theorem isGradedTIdeal_sInf {S : Set (LieIdeal R (FreeLieAlgebra R (X × G)))}
    (hS : ∀ I ∈ S, IsGradedTIdeal I) :
    IsGradedTIdeal (sInf S) := by
  intro φ hφ f hf
  rw [mem_sInf_lieIdeal] at hf ⊢
  intro I hI
  exact hS I hI φ hφ f (hf I hI)

/-- The `T_G`-ideal `⟨S⟩_G` generated by a set `S` of graded Lie polynomials, defined as the
intersection of all `T_G`-ideals containing `S`. -/
noncomputable def tIdealSpan (S : Set (FreeLieAlgebra R (X × G))) :
    LieIdeal R (FreeLieAlgebra R (X × G)) :=
  sInf {I : LieIdeal R (FreeLieAlgebra R (X × G)) | IsGradedTIdeal I ∧ S ⊆ I}

/-- `tIdealSpan S` is a `T_G`-ideal. -/
theorem isGradedTIdeal_tIdealSpan (S : Set (FreeLieAlgebra R (X × G))) :
    IsGradedTIdeal (tIdealSpan S) :=
  isGradedTIdeal_sInf fun _ hI ↦ hI.1

/-- Every generator in `S` lies in `tIdealSpan S`. -/
theorem subset_tIdealSpan (S : Set (FreeLieAlgebra R (X × G))) :
    S ⊆ (tIdealSpan S : Set (FreeLieAlgebra R (X × G))) := by
  intro f hf
  rw [tIdealSpan, SetLike.mem_coe, mem_sInf_lieIdeal]
  exact fun _ hI ↦ hI.2 hf

/-- Universal property of `tIdealSpan S`: `tIdealSpan S ≤ I` iff `S ⊆ I` for any `T_G`-ideal `I`. -/
theorem tIdealSpan_le_iff {S : Set (FreeLieAlgebra R (X × G))}
    {I : LieIdeal R (FreeLieAlgebra R (X × G))} (hI : IsGradedTIdeal I) :
    tIdealSpan S ≤ I ↔ S ⊆ (I : Set (FreeLieAlgebra R (X × G))) := by
  constructor
  · intro hle f hf
    exact hle (subset_tIdealSpan S hf)
  · intro hsub
    exact sInf_le ⟨hI, hsub⟩

/-- Monotonicity of `tIdealSpan`. -/
theorem tIdealSpan_mono {S T : Set (FreeLieAlgebra R (X × G))} (h : S ⊆ T) :
    tIdealSpan S ≤ tIdealSpan T :=
  (tIdealSpan_le_iff (isGradedTIdeal_tIdealSpan T)).mpr (h.trans (subset_tIdealSpan T))

/-- Every `f ∈ S` is a graded identity of `(L, ℒ)` iff `tIdealSpan S ≤ gradedTIdeal R X ℒ`. -/
theorem tIdealSpan_le_gradedTIdeal_iff {L : Type*} [LieRing L] [LieAlgebra R L]
    {ℒ : G → Submodule R L} [SetLike.GradedBracket ℒ ℒ]
    {S : Set (FreeLieAlgebra R (X × G))} :
    tIdealSpan S ≤ GradedLieAlgebra.gradedTIdeal R X ℒ ↔
      ∀ f ∈ S, GradedLieAlgebra.SatisfiesGradedLiePoly R ℒ f :=
  tIdealSpan_le_iff (isGradedTIdeal_gradedTIdeal ℒ)

/-- A graded identity `f` is NOT in `tIdealSpan S` whenever there exists a `G`-graded Lie algebra
`(L, ℒ)` that satisfies every polynomial in `S` yet does not satisfy `f`. -/
theorem notMem_tIdealSpan_of_witness {L : Type*} [LieRing L] [LieAlgebra R L]
    (ℒ : G → Submodule R L) [SetLike.GradedBracket ℒ ℒ]
    {S : Set (FreeLieAlgebra R (X × G))} {f : FreeLieAlgebra R (X × G)}
    (hS : ∀ s ∈ S, GradedLieAlgebra.SatisfiesGradedLiePoly R ℒ s)
    (hf : ¬ GradedLieAlgebra.SatisfiesGradedLiePoly R ℒ f) :
    f ∉ tIdealSpan S := by
  intro hmem
  exact hf (tIdealSpan_le_gradedTIdeal_iff.mpr hS hmem)

/-- A set `S` of graded polynomials is **independent** if no `f ∈ S` lies in
`tIdealSpan (S \ {f})`. -/
def IsIndependentSet (S : Set (FreeLieAlgebra R (X × G))) : Prop :=
  ∀ f ∈ S, f ∉ tIdealSpan (S \ {f})

/-- Definitional unfolding of `FreeLieAlgebra.IsIndependentSet`. -/
theorem isIndependentSet_def (S : Set (FreeLieAlgebra R (X × G))) :
    IsIndependentSet S = ∀ f ∈ S, f ∉ tIdealSpan (S \ {f}) := rfl

/-- A set `S` is a **minimal basis** of a `T_G`-ideal `I` if `tIdealSpan S = I` and `S` is
independent. -/
def IsMinimalBasis (S : Set (FreeLieAlgebra R (X × G)))
    (I : LieIdeal R (FreeLieAlgebra R (X × G))) : Prop :=
  tIdealSpan S = I ∧ IsIndependentSet S

/-- Definitional unfolding of `FreeLieAlgebra.IsMinimalBasis`. -/
theorem isMinimalBasis_def (S : Set (FreeLieAlgebra R (X × G)))
    (I : LieIdeal R (FreeLieAlgebra R (X × G))) :
    IsMinimalBasis S I = (tIdealSpan S = I ∧ IsIndependentSet S) := rfl

/-- Compactness of `tIdealSpan`: every element of `tIdealSpan S` lies in `tIdealSpan F` for some
finite subset `F ⊆ S`. -/
theorem exists_finset_subset_mem_tIdealSpan {S : Set (FreeLieAlgebra R (X × G))}
    {f : FreeLieAlgebra R (X × G)} (hf : f ∈ tIdealSpan S) :
    ∃ F : Finset (FreeLieAlgebra R (X × G)), (F : Set _) ⊆ S ∧ f ∈ tIdealSpan (F : Set _) := by
  let J : LieIdeal R (FreeLieAlgebra R (X × G)) :=
    { carrier := {x | ∃ F : Finset (FreeLieAlgebra R (X × G)),
        (F : Set _) ⊆ S ∧ x ∈ tIdealSpan (F : Set _)}
      zero_mem' := ⟨∅, by simp, (tIdealSpan _).zero_mem⟩
      add_mem' := by
        rintro a b ⟨Fa, hFa, ha⟩ ⟨Fb, hFb, hb⟩
        classical
        refine ⟨Fa ∪ Fb, ?_, ?_⟩
        · simp only [Finset.coe_union, Set.union_subset_iff]
          exact ⟨hFa, hFb⟩
        · exact (tIdealSpan _).add_mem
            (tIdealSpan_mono (by intro x hx; exact Finset.mem_union_left Fb hx) ha)
            (tIdealSpan_mono (by intro x hx; exact Finset.mem_union_right Fa hx) hb)
      smul_mem' := by
        rintro r a ⟨Fa, hFa, ha⟩
        exact ⟨Fa, hFa, (tIdealSpan _).smul_mem r ha⟩
      lie_mem := by
        rintro g a ⟨Fa, hFa, ha⟩
        exact ⟨Fa, hFa, (tIdealSpan _).lie_mem ha⟩ }
  have hJ : IsGradedTIdeal J := by
    rintro φ hφ a ⟨Fa, hFa, ha⟩
    exact ⟨Fa, hFa, isGradedTIdeal_tIdealSpan _ φ hφ a ha⟩
  have hsub : S ⊆ (J : Set _) := by
    intro s hs
    exact ⟨{s}, by simpa using hs, subset_tIdealSpan _ (by simp)⟩
  exact ((tIdealSpan_le_iff hJ).mpr hsub) hf

/-- If a `T_G`-ideal `I` admits an infinite minimal basis `S`, then `I` admits no finite basis. -/
theorem not_exists_finite_basis_of_infinite_minimalBasis
    {S : Set (FreeLieAlgebra R (X × G))} {I : LieIdeal R (FreeLieAlgebra R (X × G))}
    (hmin : IsMinimalBasis S I) (hinf : S.Infinite) :
    ¬ ∃ B : Set (FreeLieAlgebra R (X × G)), B.Finite ∧ tIdealSpan B = I := by
  rintro ⟨B, hBfin, hBI⟩
  have hsub : ∀ b ∈ B, ∃ F : Finset (FreeLieAlgebra R (X × G)),
      (F : Set _) ⊆ S ∧ b ∈ tIdealSpan (F : Set _) := by
    intro b hb
    have hbI : b ∈ tIdealSpan S := hmin.1.symm ▸ hBI ▸ subset_tIdealSpan B hb
    exact exists_finset_subset_mem_tIdealSpan hbI
  choose F hFS hbF using hsub
  classical
  let U : Finset (FreeLieAlgebra R (X × G)) := hBfin.toFinset.biUnion fun b ↦
    if hb : b ∈ B then F b hb else ∅
  have hUS : (U : Set _) ⊆ S := by
    intro x hx
    simp only [Finset.mem_coe, U, Finset.mem_biUnion, Set.Finite.mem_toFinset] at hx
    obtain ⟨b, hb, hx'⟩ := hx
    simp only [hb, ↓reduceDIte] at hx'
    exact hFS b hb hx'
  have hBU : B ⊆ (tIdealSpan (U : Set (FreeLieAlgebra R (X × G))) :
      Set (FreeLieAlgebra R (X × G))) := by
    intro b hb
    refine tIdealSpan_mono (S := (F b hb : Set (FreeLieAlgebra R (X × G)))) ?_ (hbF b hb)
    intro x hx
    simp only [Finset.mem_coe, U, Finset.mem_biUnion, Set.Finite.mem_toFinset]
    exact ⟨b, hb, by simpa [hb] using hx⟩
  have hIU : I ≤ tIdealSpan (U : Set (FreeLieAlgebra R (X × G))) := by
    rw [← hBI]
    exact (tIdealSpan_le_iff (isGradedTIdeal_tIdealSpan _)).mpr hBU
  obtain ⟨s, hsS, hsU⟩ := (hinf.sdiff U.finite_toSet).nonempty
  have hsI : s ∈ I := hmin.1 ▸ subset_tIdealSpan S hsS
  have hs_in_U : s ∈ tIdealSpan (U : Set (FreeLieAlgebra R (X × G))) := hIU hsI
  have hU_sub : (U : Set (FreeLieAlgebra R (X × G))) ⊆ S \ {s} := by
    intro x hx
    exact ⟨hUS hx, fun hxs ↦ hsU (by simpa [Set.mem_singleton_iff.mp hxs] using hx)⟩
  exact hmin.2 s hsS (tIdealSpan_mono hU_sub hs_in_U)

end TIdeal

section MonomialEquiv

variable {R X G : Type*} [CommRing R]

/-- Monomial equivalence `f ∼_I g`: there exists a unit scalar `c : Rˣ` (over a field, `c ≠ 0`)
such that `f - c • g ∈ I`. -/
def MonomialEquiv (I : LieIdeal R (FreeLieAlgebra R (X × G)))
    (f g : FreeLieAlgebra R (X × G)) : Prop :=
  ∃ c : Rˣ, f - (c : R) • g ∈ I

/-- Definitional unfolding of `FreeLieAlgebra.MonomialEquiv`. -/
theorem monomialEquiv_def (I : LieIdeal R (FreeLieAlgebra R (X × G)))
    (f g : FreeLieAlgebra R (X × G)) :
    MonomialEquiv I f g = ∃ c : Rˣ, f - (c : R) • g ∈ I := rfl

/-- Over a field `K`, `MonomialEquiv I f g` holds iff `∃ c : K, c ≠ 0 ∧ f - c • g ∈ I`. -/
theorem monomialEquiv_iff_field {K : Type*} [Field K]
    {I : LieIdeal K (FreeLieAlgebra K (X × G))} {f g : FreeLieAlgebra K (X × G)} :
    MonomialEquiv I f g ↔ ∃ c : K, c ≠ 0 ∧ f - c • g ∈ I := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, c.ne_zero, hc⟩
  · rintro ⟨c, hc0, hc⟩
    exact ⟨Units.mk0 c hc0, hc⟩

/-- Reflexivity of `MonomialEquiv`. -/
theorem MonomialEquiv.refl (I : LieIdeal R (FreeLieAlgebra R (X × G)))
    (f : FreeLieAlgebra R (X × G)) : MonomialEquiv I f f :=
  ⟨1, by simp⟩

/-- Symmetry of `MonomialEquiv`. -/
theorem MonomialEquiv.symm {I : LieIdeal R (FreeLieAlgebra R (X × G))}
    {f g : FreeLieAlgebra R (X × G)} (h : MonomialEquiv I f g) : MonomialEquiv I g f := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c⁻¹, ?_⟩
  have h1 : (-(↑c⁻¹ : R)) • (f - (c : R) • g) ∈ I := I.smul_mem _ hc
  have h2 : (-(↑c⁻¹ : R)) • (f - (c : R) • g) = g - (↑c⁻¹ : R) • f := by
    rw [smul_sub, neg_smul, neg_smul, smul_smul, Units.inv_mul, one_smul, sub_neg_eq_add,
      add_comm, sub_eq_add_neg]
  rwa [h2] at h1

/-- Transitivity of `MonomialEquiv`. -/
theorem MonomialEquiv.trans {I : LieIdeal R (FreeLieAlgebra R (X × G))}
    {f g h : FreeLieAlgebra R (X × G)}
    (h1 : MonomialEquiv I f g) (h2 : MonomialEquiv I g h) : MonomialEquiv I f h := by
  obtain ⟨c1, hc1⟩ := h1
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨c1 * c2, ?_⟩
  have hsum : (f - (c1 : R) • g) + (c1 : R) • (g - (c2 : R) • h) ∈ I :=
    I.add_mem hc1 (I.smul_mem _ hc2)
  have heq : (f - (c1 : R) • g) + (c1 : R) • (g - (c2 : R) • h) =
      f - ((c1 * c2 : Rˣ) : R) • h := by
    rw [smul_sub, smul_smul, Units.val_mul]
    abel
  rwa [heq] at hsum

/-- `MonomialEquiv` is preserved by right-bracketing with any polynomial `z`. -/
theorem MonomialEquiv.lie_right {I : LieIdeal R (FreeLieAlgebra R (X × G))}
    {f g : FreeLieAlgebra R (X × G)} (h : MonomialEquiv I f g)
    (z : FreeLieAlgebra R (X × G)) : MonomialEquiv I ⁅f, z⁆ ⁅g, z⁆ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hmem : -⁅z, f - (c : R) • g⁆ ∈ I := I.neg_mem (I.lie_mem hc)
  have heq : -⁅z, f - (c : R) • g⁆ = ⁅f, z⁆ - (c : R) • ⁅g, z⁆ := by
    rw [← lie_skew z (f - (c : R) • g), neg_neg, sub_lie, smul_lie]
  rwa [heq] at hmem

/-- `MonomialEquiv` is preserved by left-bracketing with any polynomial `z`. -/
theorem MonomialEquiv.lie_left {I : LieIdeal R (FreeLieAlgebra R (X × G))}
    (z : FreeLieAlgebra R (X × G)) {f g : FreeLieAlgebra R (X × G)}
    (h : MonomialEquiv I f g) : MonomialEquiv I ⁅z, f⁆ ⁅z, g⁆ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hmem : ⁅z, f - (c : R) • g⁆ ∈ I := I.lie_mem hc
  have heq : ⁅z, f - (c : R) • g⁆ = ⁅z, f⁆ - (c : R) • ⁅z, g⁆ := by
    rw [lie_sub, lie_smul]
  rwa [heq] at hmem

/-- `MonomialEquiv` is preserved by any graded endomorphism when `I` is a `T_G`-ideal. -/
theorem MonomialEquiv.map_graded [AddCommMonoid G]
    {I : LieIdeal R (FreeLieAlgebra R (X × G))} (hI : IsGradedTIdeal I)
    (φ : FreeLieAlgebra R (X × G) →ₗ⁅R⁆ FreeLieAlgebra R (X × G))
    (hφ : GradedLieAlgebra.IsGradedLieHom (gradedGrading R X G) (gradedGrading R X G) φ)
    {f g : FreeLieAlgebra R (X × G)} (h : MonomialEquiv I f g) :
    MonomialEquiv I (φ f) (φ g) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hmem := hI φ hφ _ hc
  simpa only [map_sub, map_smul] using hmem

end MonomialEquiv

end FreeLieAlgebra

/-! ### 5. Concrete `[Nontrivial]` witnesses over `ℚ` -/

namespace GradedLieAlgebra

/-- Positive witness over `ℚ`: the `Unit`-graded abelian Lie algebra `ℚ` satisfies the commutator
identity `[x_0^{()}, x_1^{()}] ≡ 0`. -/
theorem satisfiesGradedLiePoly_commutator_rat :
    let _ : LieRing ℚ := LieRing.ofAssociativeRing
    SatisfiesGradedLiePoly ℚ (fun _ : Unit ↦ (⊤ : Submodule ℚ ℚ))
      ⁅FreeLieAlgebra.of ℚ (0, ()), FreeLieAlgebra.of ℚ (1, ())⁆ := by
  intro _ v _
  rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply,
    LieRing.of_associative_ring_bracket, mul_comm, sub_self]

/-- Negative witness over `ℚ`: the `Unit`-graded free Lie algebra `FreeLieAlgebra ℚ Bool` does not
satisfy the commutator identity `[x_0^{()}, x_1^{()}] ≡ 0`. -/
theorem not_satisfiesGradedLiePoly_commutator_freeLie_rat :
    ¬ SatisfiesGradedLiePoly ℚ (fun _ : Unit ↦ (⊤ : Submodule ℚ (FreeLieAlgebra ℚ Bool)))
      ⁅FreeLieAlgebra.of ℚ (0, ()), FreeLieAlgebra.of ℚ (1, ())⁆ := by
  intro h
  let _ : LieRing (Matrix (Fin 2) (Fin 2) ℚ) := LieRing.ofAssociativeRing
  let v : ℕ × Unit → FreeLieAlgebra ℚ Bool := fun p ↦
    if p.1 = 0 then FreeLieAlgebra.of ℚ false else FreeLieAlgebra.of ℚ true
  have hv0 := h v (fun _ _ ↦ Submodule.mem_top)
  rw [LieHom.map_lie, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply] at hv0
  simp only [v, ↓reduceIte, one_ne_zero] at hv0
  let φ : FreeLieAlgebra ℚ Bool →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ :=
    FreeLieAlgebra.lift ℚ fun b ↦
      if b then Matrix.single 0 1 (1 : ℚ) else Matrix.single 0 0 (1 : ℚ)
  have hmat := congrArg φ hv0
  rw [LieHom.map_lie, map_zero, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply] at hmat
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) hmat
  simp [LieRing.of_associative_ring_bracket, Matrix.mul_apply, Matrix.single] at hentry

end GradedLieAlgebra
