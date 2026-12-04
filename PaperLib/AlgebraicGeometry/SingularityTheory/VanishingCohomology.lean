/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.MicrolocalGaussManin
public import PaperLib.AlgebraicGeometry.SingularityTheory.ScherkCompactification
public import PaperLib.AlgebraicGeometry.Singularity.VanishingStructure
public import PaperLib.Meta.Megatheorem
import PaperLib.AlgebraicGeometry.Singularity.GrothendieckResidueTrace

/-!
# Vanishing Cohomology, Gauss–Manin `V`-Filtrations, and Local Residue Pairings

Develops the Hodge-theoretic and microlocal Gauss–Manin structures attached to an isolated
hypersurface singularity germ `f : TauCeti.analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))`,
building on the standard-Lean-axioms carrier `PaperLib.SingularityTheory.VanishingCohomology`
and `PaperLib.SingularityTheory.VanishingCohomology.Iso` (`VanishingStructure`):
1. **Grothendieck local residue trace and pairing**: `residuePairingOfTrace`, uniqueness
   (`grothendieckResidueTrace_unique`), the Griffiths–Harris / Scheja–Storch existence theorem
   (`grothendieck_local_residue_trace`, proved algebraically under standard Lean axioms in
   `GrothendieckResidueTrace`), and Scherk prolongation invariance
   (`exists_scherkProlongation_grothendieckResiduePairing_eq`).
2. **Gauss–Manin `V`-filtrations (`GaussManinVFiltration`)**: `f • V^β Ω_f ⊆ V^{β + 1} Ω_f`
   (`mul_f_omegaVFiltration_le`), M. Saito's opposite filtration (`isCompl_oppositeFiltration`),
   canonical graded gluing `gradedLatticeEquivOmegaGradedV`, uniqueness of good-basis splittings
   from their opposite filtration (`isVFiltrationSplitting_unique_of_oppositeFiltration_eq`), and
   the canonical Varchenko graded equivalence `varchenkoGradedEquiv` induced by a `V`-filtration
   to monodromy-eigenspace isomorphism.
3. **Steenbrink–Varchenko–Saito–Hertling vanishing cohomology and higher-residue comparison**:
   the coupled family specification `SteenbrinkHertlingSpec` and megatheorem
   `steenbrink_hertling_vanishing_cohomology` (tying `s` uniquely to Deligne's
   `pearlsteinOppositeFiltration` via the Varchenko–Saito–Hertling isomorphism `ι`, tying `ψPeriod`
   to `varchenkoGradedEquiv` and `P₀`, and tying `f` to its canonical Scherk prolongation `f_d` via
   `VanishingCohomology.Iso (H hf) (H hf_d)`), together with its `@[megatheorem_corollary]` API.
4. **Base cases and sharpness witnesses under standard Lean axioms**: smooth-germ vanishing,
   Morse quadric residue pairing, and non-isolated `z₀²`.

## Main declarations

- `SingularityTheory.residuePairingOfTrace`, `SingularityTheory.grothendieck_local_residue_trace`,
  `SingularityTheory.grothendieckResidueTrace`, `SingularityTheory.grothendieckResiduePairing`,
  `SingularityTheory.residuePairingOfTrace_scherkProlongationRelDiffEquiv`,
  `SingularityTheory.exists_scherkProlongation_grothendieckResiduePairing_eq`.
- `SingularityTheory.GaussManinVFiltration`,
  `SingularityTheory.GaussManinVFiltration.gradedLatticeEquivOmegaGradedV`,
  `SingularityTheory.GaussManinVFiltration.isVFiltrationSplitting_unique_of_oppositeFiltration_eq`,
  `SingularityTheory.varchenkoGradedEquiv`.
- `SingularityTheory.SteenbrinkHertlingSpec`,
  `SingularityTheory.steenbrink_hertling_vanishing_cohomology`,
  `SingularityTheory.gaussManinVFiltration`, `SingularityTheory.hertlingGoodSplitting`,
  `SingularityTheory.steenbrinkVanishingCohomology`, `SingularityTheory.hertlingPeriodEquiv`,
  `SingularityTheory.steenbrink_hertling_complexS_eq_higherResidueZeroPairing`,
  `SingularityTheory.exists_scherkProlongation_compactification`.
- `SingularityTheory.smooth_germ_vanishing_base_case`,
  `SingularityTheory.morseQuadric_residuePairing_mk_volForm`,
  `SingularityTheory.nonIsolated_coord_sq_sharpness`.

## References

- P. Griffiths & J. Harris (1978), *Principles of Algebraic Geometry*, Ch. 5, §1; G. Scheja &
  U. Storch (1975), *J. Reine Angew. Math.* 278/279, pp. 174–190.
- J. H. M. Steenbrink (1976), *Invent. Math.* 31, pp. 229–257; (1977), *Oslo 1976*, pp. 525–563;
  A. N. Varchenko (1981), *Izv. Akad. Nauk SSSR* 45 (*Math. USSR-Izv.* 18 (1982), pp. 469–512).
- F. Pham (1979), *Progress in Math.* 2; (1985), *Astérisque* 130, pp. 11–47; J. Scherk &
  J. H. M. Steenbrink (1985), *Math. Ann.* 271, pp. 641–665; K. Saito (1983), *Publ. RIMS* 19.
- M. Saito (1989), *Ann. Inst. Fourier* 39, pp. 27–72; C. Hertling (1999), *Compositio Math.* 116,
  pp. 1–37; (2002), *Frobenius Manifolds and Moduli Spaces for Singularities*, Ch. 10.
-/

public section

open Function Set
open scoped BigOperators Brieskorn DirectSum LaurentPolynomial Pointwise Polynomial TensorProduct

namespace SingularityTheory

open TauCeti TauCeti.analyticGerms PaperLib.SingularityTheory

/-! ### 1. Grothendieck Local Residue Trace, Pairing on Relative Differentials, and Uniqueness -/

section ResiduePairingGen

variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}
  {δ : Fin (n + 1) → Derivation k O O} {f : O}

/-- Symmetric `k`-bilinear multiplication pairing on `Brieskorn.RelativeDifferentials δ f`
induced by `τ : RingTheory.MilnorAlgebra δ f →ₗ[k] k` along `relativeDifferentialsEquivMilnor`. -/
noncomputable def residuePairingOfTrace (τ : RingTheory.MilnorAlgebra δ f →ₗ[k] k) :
    LinearMap.BilinForm k (Brieskorn.RelativeDifferentials δ f) :=
  LinearMap.BilinForm.congr (Brieskorn.relativeDifferentialsEquivMilnor δ f).symm
    (Algebra.gorensteinPairing τ)

/-- Definitional unfolding of `residuePairingOfTrace`. -/
theorem residuePairingOfTrace_def (τ : RingTheory.MilnorAlgebra δ f →ₗ[k] k) :
    residuePairingOfTrace τ =
      LinearMap.BilinForm.congr (Brieskorn.relativeDifferentialsEquivMilnor δ f).symm
        (Algebra.gorensteinPairing τ) := by rfl

@[simp, grind =] theorem residuePairingOfTrace_apply (τ : RingTheory.MilnorAlgebra δ f →ₗ[k] k)
    (ω η : Brieskorn.RelativeDifferentials δ f) :
    residuePairingOfTrace τ ω η =
      τ (Brieskorn.relativeDifferentialsEquivMilnor δ f ω *
        Brieskorn.relativeDifferentialsEquivMilnor δ f η) := by simp [residuePairingOfTrace]

theorem residuePairingOfTrace_mk_volForm (τ : RingTheory.MilnorAlgebra δ f →ₗ[k] k)
    (g₁ g₂ : O) :
    residuePairingOfTrace τ (Brieskorn.mkRelativeDifferentials δ f (g₁ • Brieskorn.volForm))
        (Brieskorn.mkRelativeDifferentials δ f (g₂ • Brieskorn.volForm)) =
      τ (RingTheory.mkMilnor δ f (g₁ * g₂)) := by
  rw [residuePairingOfTrace_apply, Brieskorn.relativeDifferentialsEquivMilnor_mk_volForm,
    Brieskorn.relativeDifferentialsEquivMilnor_mk_volForm, ← map_mul]

/-- `residuePairingOfTrace τ` is symmetric for every linear functional `τ`. -/
theorem isSymm_residuePairingOfTrace (τ : RingTheory.MilnorAlgebra δ f →ₗ[k] k) :
    (residuePairingOfTrace τ).IsSymm where
  eq ω η := by rw [residuePairingOfTrace_apply, residuePairingOfTrace_apply, mul_comm]

end ResiduePairingGen

/-- When `τ` is a Gorenstein trace over a field `k`, `residuePairingOfTrace τ` is nondegenerate. -/
theorem nondegenerate_residuePairingOfTrace {k O : Type*} [Field k] [CommRing O] [Algebra k O]
    {n : ℕ} {δ : Fin (n + 1) → Derivation k O O} {f : O}
    {τ : RingTheory.MilnorAlgebra δ f →ₗ[k] k} (hτ : Algebra.IsGorensteinTrace τ) :
    (residuePairingOfTrace τ).Nondegenerate := by
  have hbij := (Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing τ).mp hτ
  refine LinearMap.BilinForm.Nondegenerate.congr
    (Brieskorn.relativeDifferentialsEquivMilnor δ f).symm
    ⟨fun x hx ↦ hbij.1 (LinearMap.ext fun y ↦ by simpa using hx y),
      fun y hy ↦ hbij.1 (LinearMap.ext fun x ↦ ?_)⟩
  rw [Algebra.gorensteinPairing_comm, hy x, map_zero, LinearMap.zero_apply]

section GrothendieckResidue

/-- **Uniqueness of the Grothendieck local residue trace**: any two trace assignments on isolated
hypersurface germs at `0 ∈ ℂ^{n + 1}` satisfying the Jacobian transformation law and agreeing with
`brieskornPhamGermResidueTrace` on Brieskorn–Pham germs are identically equal. -/
theorem grothendieckResidueTrace_unique {n : ℕ}
    (τ₁ τ₂ : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
      IsIsolatedHypersurfaceGerm f → (RingTheory.MilnorAlgebra (partialDeriv 0) f →ₗ[ℂ] ℂ))
    (htrans₁ : ∀ {f g} (hf : IsIsolatedHypersurfaceGerm f) (hg : IsIsolatedHypersurfaceGerm g)
      (A : Matrix (Fin (n + 1)) (Fin (n + 1))
        (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))),
      (∀ i, partialDeriv 0 i g = ∑ j, A i j * partialDeriv 0 j f) →
      ∀ h, τ₁ hg (RingTheory.mkMilnor (partialDeriv 0) g (Matrix.det A * h)) =
        τ₁ hf (RingTheory.mkMilnor (partialDeriv 0) f h))
    (htrans₂ : ∀ {f g} (hf : IsIsolatedHypersurfaceGerm f) (hg : IsIsolatedHypersurfaceGerm g)
      (A : Matrix (Fin (n + 1)) (Fin (n + 1))
        (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))),
      (∀ i, partialDeriv 0 i g = ∑ j, A i j * partialDeriv 0 j f) →
      ∀ h, τ₂ hg (RingTheory.mkMilnor (partialDeriv 0) g (Matrix.det A * h)) =
        τ₂ hf (RingTheory.mkMilnor (partialDeriv 0) f h))
    (hbp₁ : ∀ (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i),
      τ₁ (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha) = brieskornPhamGermResidueTrace a ha)
    (hbp₂ : ∀ (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i),
      τ₂ (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha) = brieskornPhamGermResidueTrace a ha)
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : IsIsolatedHypersurfaceGerm f) : τ₁ hf = τ₂ hf := by
  have hpow : ∀ i : Fin (n + 1), ∃ k : ℕ, euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ k
      ∈ RingTheory.jacobianIdeal (partialDeriv 0) f := fun i ↦ Ideal.mem_radical_iff.mp
    (hf.radical_jacobianIdeal_eq_maximalIdeal ▸ euclideanCoord_mem_maximalIdeal 0 i)
  choose k hk using hpow; let M : ℕ := (∑ i : Fin (n + 1), k i) + 2
  have hM : ∀ _ : Fin (n + 1), 2 ≤ M := fun _ ↦ by omega
  let a : Fin (n + 1) → ℕ := fun _ ↦ M; let hg := isIsolatedHypersurfaceGerm_brieskornPhamGerm a hM
  have hmem_dg : ∀ i : Fin (n + 1), partialDeriv 0 i (brieskornPhamGerm a) ∈
      RingTheory.jacobianIdeal (partialDeriv 0) f := fun i ↦ by
    rw [partialDeriv_brieskornPhamGerm]
    have hle : k i ≤ a i - 1 := by
      dsimp only [a, M]; have := Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i); omega
    obtain ⟨q, hq⟩ := pow_dvd_pow (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i) hle
    have hmul : algebraMap ℂ _ (a i : ℂ) *
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ (a i - 1) =
        (algebraMap ℂ _ (a i : ℂ) * q) *
          euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ k i := by rw [hq]; ring
    rw [hmul]; exact Ideal.mul_mem_left _ _ (hk i)
  have hexA : ∀ i : Fin (n + 1), ∃ row : Fin (n + 1) →
      analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))),
      partialDeriv 0 i (brieskornPhamGerm a) = ∑ j, row j * partialDeriv 0 j f := fun i ↦ by
    have hm := hmem_dg i; rw [RingTheory.jacobianIdeal_def,
      Ideal.mem_span_range_iff_exists_fun] at hm; exact ⟨hm.choose, hm.choose_spec.symm⟩
  choose A hA using hexA; refine RingTheory.milnorAlgebra_linearMap_ext (LinearMap.ext fun h ↦ ?_)
  change τ₁ hf (RingTheory.mkMilnor (partialDeriv 0) f h) =
    τ₂ hf (RingTheory.mkMilnor (partialDeriv 0) f h)
  rw [← htrans₁ hf hg (Matrix.of A) hA h, ← htrans₂ hf hg (Matrix.of A) hA h, hbp₁ a hM, hbp₂ a hM]

/-- **Grothendieck Local Residue Trace Theorem** (Griffiths & Harris 1978, *Principles of
Algebraic Geometry*, Wiley, Ch. 5, §1, pp. 655–662; Scheja & Storch 1975, *J. Reine Angew. Math.*
278/279, pp. 174–190): for every `n : ℕ`, there exists a canonical local residue trace family `τ`
on `MilnorAlgebra (partialDeriv 0) f` for isolated hypersurface germs `f` at `0 ∈ ℂ^{n + 1}`
satisfying Gorenstein nondegeneracy, the Jacobian transformation law, the Hessian trace formula
`τ([det H(f)]) = μ(f)`, the Morse Hessian formula, and the Brieskorn–Pham monomial formula. -/
theorem grothendieck_local_residue_trace (n : ℕ) :
    ∃ tau : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
        IsIsolatedHypersurfaceGerm f → (RingTheory.MilnorAlgebra (partialDeriv 0) f →ₗ[ℂ] ℂ),
      (∀ {f} (hf : IsIsolatedHypersurfaceGerm f), Algebra.IsGorensteinTrace (tau hf)) ∧
      (∀ {f g} (hf : IsIsolatedHypersurfaceGerm f) (hg : IsIsolatedHypersurfaceGerm g)
        (A : Matrix (Fin (n + 1)) (Fin (n + 1))
          (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))),
        (∀ i, partialDeriv 0 i g = ∑ j, A i j * partialDeriv 0 j f) →
        ∀ h, tau hg (RingTheory.mkMilnor (partialDeriv 0) g (Matrix.det A * h)) =
          tau hf (RingTheory.mkMilnor (partialDeriv 0) f h)) ∧
      (∀ {f} (hf : IsIsolatedHypersurfaceGerm f),
        tau hf (RingTheory.mkMilnor (partialDeriv 0) f
          (Matrix.det (TauCeti.hessian (partialDeriv 0) f))) =
          ((RingTheory.milnorNumber (partialDeriv 0) f).toNat : ℂ)) ∧
      (∀ {f} (hf : IsIsolatedHypersurfaceGerm f),
        eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) ≠ 0 →
          tau hf = morseResidueTrace hf.mem_maximalIdeal_sq) ∧
      (∀ (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i),
        tau (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha) =
          brieskornPhamGermResidueTrace a ha) :=
  PaperLib.SingularityTheory.exists_grothendieckLocalResidueTrace n

variable {n : ℕ} {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}

/-- Canonical **Grothendieck local residue trace** on `MilnorAlgebra (partialDeriv 0) f`. -/
noncomputable def grothendieckResidueTrace
    (hf : IsIsolatedHypersurfaceGerm f) : RingTheory.MilnorAlgebra (partialDeriv 0) f →ₗ[ℂ] ℂ :=
  Classical.choose (grothendieck_local_residue_trace n) hf

/-- `grothendieckResidueTrace hf` is a `GorensteinTrace` over `ℂ`. -/
theorem isGorensteinTrace_grothendieckResidueTrace
    (hf : IsIsolatedHypersurfaceGerm f) : Algebra.IsGorensteinTrace (grothendieckResidueTrace hf) :=
  (Classical.choose_spec (grothendieck_local_residue_trace n)).1 hf

/-- **Transformation law** for `grothendieckResidueTrace`. -/
theorem grothendieckResidueTrace_transformation
    {g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : IsIsolatedHypersurfaceGerm f) (hg : IsIsolatedHypersurfaceGerm g)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))))
    (hA : ∀ i, partialDeriv 0 i g = ∑ j, A i j * partialDeriv 0 j f)
    (h : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    grothendieckResidueTrace hg (RingTheory.mkMilnor (partialDeriv 0) g (Matrix.det A * h)) =
      grothendieckResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) :=
  (Classical.choose_spec (grothendieck_local_residue_trace n)).2.1 hf hg A hA h

/-- **Scheja–Storch Hessian trace formula**: `res_{f, 0}([det H(f)]) = μ(f)`. -/
theorem grothendieckResidueTrace_det_hessian
    (hf : IsIsolatedHypersurfaceGerm f) : grothendieckResidueTrace hf (RingTheory.mkMilnor
      (partialDeriv 0) f (Matrix.det (TauCeti.hessian (partialDeriv 0) f))) =
      ((RingTheory.milnorNumber (partialDeriv 0) f).toNat : ℂ) :=
  (Classical.choose_spec (grothendieck_local_residue_trace n)).2.2.1 hf

/-- **Morse specialization** of `grothendieckResidueTrace`. -/
theorem grothendieckResidueTrace_eq_morseResidueTrace
    (hf : IsIsolatedHypersurfaceGerm f)
    (hM : eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) ≠ 0) :
    grothendieckResidueTrace hf = morseResidueTrace hf.mem_maximalIdeal_sq :=
  (Classical.choose_spec (grothendieck_local_residue_trace n)).2.2.2.1 hf hM

/-- **Brieskorn–Pham specialization** of `grothendieckResidueTrace`. -/
@[simp] theorem grothendieckResidueTrace_brieskornPhamGerm
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i) :
    grothendieckResidueTrace (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha) =
      brieskornPhamGermResidueTrace a ha :=
  (Classical.choose_spec (grothendieck_local_residue_trace n)).2.2.2.2 a ha

/-- Transported Brieskorn–Pham evaluation of `grothendieckResidueTrace` along `f = f_a`. -/
theorem grothendieckResidueTrace_mkMilnor_of_eq_brieskornPhamGerm
    (hf : IsIsolatedHypersurfaceGerm f) {a : Fin (n + 1) → ℕ} (ha : ∀ i, 2 ≤ a i)
    (hEq : f = brieskornPhamGerm a) (g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    grothendieckResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f g) =
      brieskornPhamGermResidueTrace a ha
        (RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a) g) := by
  subst hEq; rw [grothendieckResidueTrace_brieskornPhamGerm]

/-- Canonical **Grothendieck local residue pairing** `res_{f, 0}` on `RelativeDifferentials`. -/
noncomputable def grothendieckResiduePairing
    (hf : IsIsolatedHypersurfaceGerm f) :
    LinearMap.BilinForm ℂ (Brieskorn.RelativeDifferentials (partialDeriv 0) f) :=
  residuePairingOfTrace (k := ℂ) (grothendieckResidueTrace hf)

/-- Definitional unfolding of `grothendieckResiduePairing`. -/
theorem grothendieckResiduePairing_def
    (hf : IsIsolatedHypersurfaceGerm f) :
    grothendieckResiduePairing hf =
      residuePairingOfTrace (k := ℂ) (grothendieckResidueTrace hf) := by rfl

/-- Symmetry of `grothendieckResiduePairing hf`. -/
theorem isSymm_grothendieckResiduePairing
    (hf : IsIsolatedHypersurfaceGerm f) : (grothendieckResiduePairing hf).IsSymm :=
  isSymm_residuePairingOfTrace (grothendieckResidueTrace hf)

/-- Nondegeneracy of `grothendieckResiduePairing hf`. -/
theorem nondegenerate_grothendieckResiduePairing
    (hf : IsIsolatedHypersurfaceGerm f) : (grothendieckResiduePairing hf).Nondegenerate :=
  nondegenerate_residuePairingOfTrace (isGorensteinTrace_grothendieckResidueTrace hf)

/-- Compatibility of `residuePairingOfTrace` with `scherkProlongationRelDiffEquiv`. -/
theorem residuePairingOfTrace_scherkProlongationRelDiffEquiv {d : ℕ}
    {τf : RingTheory.MilnorAlgebra (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f →ₗ[ℂ] ℂ}
    {τd : RingTheory.MilnorAlgebra (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))))
      (scherkProlongationGerm f d) →ₗ[ℂ] ℂ}
    (hJ : RingTheory.jacobianIdeal (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))))
        (scherkProlongationGerm f d) =
      RingTheory.jacobianIdeal (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f)
    (hτ : ∀ h, τd (RingTheory.mkMilnor (partialDeriv 0) (scherkProlongationGerm f d) h) =
      τf (RingTheory.mkMilnor (partialDeriv 0) f h))
    (ω η : Brieskorn.RelativeDifferentials (k := ℂ)
      (partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))) f) :
    residuePairingOfTrace (k := ℂ) (f := scherkProlongationGerm f d) τd
        (scherkProlongationRelDiffEquiv hJ ω) (scherkProlongationRelDiffEquiv hJ η) =
      residuePairingOfTrace (k := ℂ) (f := f) τf ω η := by
  let δ := partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let eF := Brieskorn.relativeDifferentialsEquivMilnor (k := ℂ) δ f
  let eD := Brieskorn.relativeDifferentialsEquivMilnor (k := ℂ) δ (scherkProlongationGerm f d)
  obtain ⟨g₁, hg₁⟩ := RingTheory.mkMilnor_surjective δ f (eF ω)
  obtain ⟨g₂, hg₂⟩ := RingTheory.mkMilnor_surjective δ f (eF η)
  have hω : ω = eF.symm (RingTheory.mkMilnor δ f g₁) := by
    rw [hg₁, LinearEquiv.symm_apply_apply]
  have hη : η = eF.symm (RingTheory.mkMilnor δ f g₂) := by
    rw [hg₂, LinearEquiv.symm_apply_apply]
  rw [hω, hη, scherkProlongationRelDiffEquiv_mk_volForm hJ g₁,
    scherkProlongationRelDiffEquiv_mk_volForm hJ g₂]
  have hL : residuePairingOfTrace (k := ℂ) (f := scherkProlongationGerm f d) τd
      (eD.symm (RingTheory.mkMilnor δ (scherkProlongationGerm f d) g₁))
      (eD.symm (RingTheory.mkMilnor δ (scherkProlongationGerm f d) g₂)) =
      τd (RingTheory.mkMilnor δ (scherkProlongationGerm f d) (g₁ * g₂)) := by
    rw [residuePairingOfTrace_apply, eD.apply_symm_apply, eD.apply_symm_apply, ← map_mul]
  have hR : residuePairingOfTrace (k := ℂ) (f := f) τf
      (eF.symm (RingTheory.mkMilnor δ f g₁)) (eF.symm (RingTheory.mkMilnor δ f g₂)) =
      τf (RingTheory.mkMilnor δ f (g₁ * g₂)) := by
    rw [residuePairingOfTrace_apply, eF.apply_symm_apply, eF.apply_symm_apply, ← map_mul]
  exact (hL.trans (hτ (g₁ * g₂))).trans hR.symm

/-- Invariance of the Grothendieck local residue pairing under high-degree Scherk
prolongation. -/
theorem exists_scherkProlongation_grothendieckResiduePairing_eq
    (hf : IsIsolatedHypersurfaceGerm f) :
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (hJ : RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
          RingTheory.jacobianIdeal (partialDeriv 0) f)
        (hf_d : IsIsolatedHypersurfaceGerm (scherkProlongationGerm f d)),
        ∀ ω η : Brieskorn.RelativeDifferentials (k := ℂ) (partialDeriv 0) f,
          grothendieckResiduePairing hf_d
              (scherkProlongationRelDiffEquiv (n := n) (f := f) (d := d) hJ ω)
              (scherkProlongationRelDiffEquiv (n := n) (f := f) (d := d) hJ η) =
            grothendieckResiduePairing hf ω η := by
  obtain ⟨d₀, hd₀, hd⟩ := exists_scherkProlongation_trace_eq hf; refine ⟨d₀, hd₀, fun d hd_le ↦ ?_⟩
  obtain ⟨hJ, hf_d, hτ⟩ := hd d hd_le; refine ⟨hJ, hf_d, fun ω η ↦ ?_⟩
  have htrace : ∀ h, grothendieckResidueTrace hf_d
      (RingTheory.mkMilnor (partialDeriv 0) (scherkProlongationGerm f d) h) =
      grothendieckResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f h) :=
    hτ (fun {_} hg ↦ grothendieckResidueTrace hg)
      (fun hf' hg A hA h ↦ grothendieckResidueTrace_transformation hf' hg A hA h)
  rw [grothendieckResiduePairing_def, grothendieckResiduePairing_def]
  exact residuePairingOfTrace_scherkProlongationRelDiffEquiv (τf := grothendieckResidueTrace hf)
    (τd := grothendieckResidueTrace hf_d) hJ htrace ω η

end GrothendieckResidue

/-! ### 2. Gauss–Manin `V`-Filtration, Central Fiber Action of `f`, and Good Splittings -/

section GaussManinVFiltration

private lemma subtype_rangeRestrict_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (L : M →ₗ[R] N) (m : M) :
    (LinearMap.range L).subtype (L.rangeRestrict m) = L m := rfl

private lemma latticeFiltration_neg_one_eq_map {k G : Type*} [CommRing k] [AddCommGroup G]
    [Module k G] [Module k[T;T⁻¹] G] [IsScalarTower k k[T;T⁻¹] G] (H0 : Submodule k G) :
    Brieskorn.latticeFiltration H0 (-1) =
      H0.map (Brieskorn.tauPowEquiv (k := k) (-1)).toLinearMap := by
  conv_rhs => rw [← Brieskorn.latticeFiltration_zero (k := k) H0]
  rw [Brieskorn.map_tauPowEquiv_latticeFiltration, zero_add]

/-- Canonical `k`-linear projection from `MicrolocalBrieskornLattice δ f` to `𝒢_0 ⧸ 𝒢_{-1}`. -/
noncomputable def brieskornToCentralFiber {k O : Type*} [CommRing k] [CommRing O] [Algebra k O]
    {n : ℕ} (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Brieskorn.MicrolocalBrieskornLattice δ f →ₗ[k]
      Brieskorn.centralFiber (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin δ f)) :=
  (Submodule.comap (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin δ f)).subtype
    (Brieskorn.latticeFiltration
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin δ f)) (-1))).mkQ.comp
    (Brieskorn.microlocalBrieskornToGaussManin δ f).rangeRestrict

/-- Canonical `k`-linear comparison map from `Brieskorn.RelativeDifferentials δ f` onto the central
fiber `𝒢_0 ⧸ 𝒢_{-1}` (`Brieskorn.centralFiber (LinearMap.range microlocalBrieskornToGaussManin)`).
-/
noncomputable def microlocalRelativeToCentralFiber {k O : Type*} [CommRing k] [CommRing O]
    [Algebra k O] {n : ℕ} (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Brieskorn.RelativeDifferentials δ f →ₗ[k]
      Brieskorn.centralFiber (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin δ f)) :=
  Submodule.liftQ ((LinearMap.range (Brieskorn.dfWedge δ f n)).restrictScalars k)
    ((brieskornToCentralFiber δ f).comp (Brieskorn.mkMicrolocalBrieskornConst δ f))
    fun ω hω ↦ by
      obtain ⟨η, rfl⟩ := hω; rw [LinearMap.mem_ker, LinearMap.comp_apply,
        ← Brieskorn.X_smul_mkMicrolocalBrieskornConst_deRhamDiffPow, brieskornToCentralFiber,
        LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, subtype_rangeRestrict_apply, latticeFiltration_neg_one_eq_map,
        Brieskorn.microlocalBrieskornToGaussManin_smul, Polynomial.aeval_X]
      exact ⟨Brieskorn.microlocalBrieskornToGaussManin δ f
        (Brieskorn.mkMicrolocalBrieskornConst δ f (Brieskorn.deRhamDiffPow δ n η)), ⟨_, rfl⟩,
        Brieskorn.tauPowEquiv_apply (k := k) (-1) _⟩

@[simp, grind =] theorem microlocalRelativeToCentralFiber_mk {k O : Type*} [CommRing k] [CommRing O]
    [Algebra k O] {n : ℕ} (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    microlocalRelativeToCentralFiber δ f (Brieskorn.mkRelativeDifferentials δ f ω) =
      brieskornToCentralFiber δ f (Brieskorn.mkMicrolocalBrieskornConst δ f ω) := by rfl

private lemma microlocalRelativeToCentralFiber_smul_mem {k O : Type*} [CommRing k] [CommRing O]
    [Algebra k O] {n : ℕ} {δ : Fin (n + 1) → Derivation k O O} {f : O}
    (V : ℚ → Submodule k (Brieskorn.MicrolocalGaussManin δ f))
    (hconn : ∀ α : ℚ, (V α).map (Brieskorn.microlocalTauConnection δ f) ≤ V (α + 1))
    (β : ℚ) {ω : Brieskorn.RelativeDifferentials δ f} :
    let H0 := LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin δ f)
    let q := (Submodule.comap H0.subtype (Brieskorn.latticeFiltration H0 (-1))).mkQ
    microlocalRelativeToCentralFiber δ f ω ∈ Submodule.map q (Submodule.comap H0.subtype (V β)) →
      microlocalRelativeToCentralFiber δ f (f • ω) ∈
        Submodule.map q (Submodule.comap H0.subtype (V (β + 1))) := by
  intro H0 q hω; let ι := Brieskorn.microlocalBrieskornToGaussManin (k := k) δ f
  let D := Brieskorn.microlocalPoleConnection (k := k) δ f
  obtain ⟨η, rfl⟩ := Brieskorn.mkRelativeDifferentials_surjective (k := k) δ f ω
  rw [Submodule.mem_map] at hω ⊢; obtain ⟨⟨x, hxH0⟩, hxV, hxeq⟩ := hω
  rw [Submodule.mem_comap, Submodule.coe_subtype] at hxV
  let u₀ := Brieskorn.mkMicrolocalBrieskornConst (k := k) δ f η
  rw [microlocalRelativeToCentralFiber_mk, brieskornToCentralFiber, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
    map_sub, subtype_rangeRestrict_apply, Submodule.coe_subtype,
    latticeFiltration_neg_one_eq_map] at hxeq
  obtain ⟨_, ⟨v, rfl⟩, hzx⟩ := hxeq; simp only [LinearEquiv.coe_coe, Brieskorn.tauPowEquiv_apply]
    at hzx
  let u := u₀ + (Polynomial.X : k[X]) • v; let w := (Polynomial.X : k[X]) • v + D v
  have hιu : ι u = x := by
    dsimp only [u, ι]
    rw [map_add, Brieskorn.microlocalBrieskornToGaussManin_smul, Polynomial.aeval_X, hzx,
      add_sub_cancel]
  have hDu₀ : D u₀ = Brieskorn.mkMicrolocalBrieskornConst (k := k) δ f (f • η) := by
    dsimp only [D, u₀]; rw [Brieskorn.mkMicrolocalBrieskornConst_apply,
      Brieskorn.microlocalPoleConnection_mk, Polynomial.derivative_one, mul_zero,
      TensorProduct.zero_tmul, zero_add, Brieskorn.mkMicrolocalBrieskornConst_apply]
  have hDXv : D ((Polynomial.X : k[X]) • v) = (Polynomial.X : k[X]) • w := by
    dsimp only [D, w]; rw [Brieskorn.microlocalPoleConnection_smul, Polynomial.derivative_X,
      mul_one, sq, mul_smul, smul_add]
  have hx'V : ι (D u) ∈ V (β + 1) := by
    dsimp only [ι, D]; rw [Brieskorn.microlocalBrieskornToGaussManin_poleConnection, hιu]
    exact neg_mem (hconn β ⟨x, hxV, rfl⟩)
  refine ⟨⟨ι (D u), ⟨D u, rfl⟩⟩, hx'V, ?_⟩
  rw [← (Brieskorn.mkRelativeDifferentials (k := k) δ f).map_smul f η,
    microlocalRelativeToCentralFiber_mk, brieskornToCentralFiber, LinearMap.comp_apply,
    Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_comap,
    map_sub, subtype_rangeRestrict_apply, Submodule.coe_subtype, latticeFiltration_neg_one_eq_map]
  have hdiff : ι (D u) - ι (Brieskorn.mkMicrolocalBrieskornConst (k := k) δ f (f • η)) =
      (LaurentPolynomial.T (-1) : k[T;T⁻¹]) • ι w := by
    dsimp only [u]; rw [map_add D, hDu₀, hDXv, map_add ι, add_sub_cancel_left]; dsimp only [ι]
    rw [Brieskorn.microlocalBrieskornToGaussManin_smul, Polynomial.aeval_X]
  rw [hdiff]; exact ⟨ι w, ⟨w, rfl⟩, Brieskorn.tauPowEquiv_apply (k := k) (-1) _⟩

/-- Induced `k`-linear Euler endomorphism `(-∂_τ) ∘ τ` on `Brieskorn.vGraded V α` when `∂_τ` shifts
both `V^β` and `V^{> β}` by `+1`. -/
noncomputable def vGradedEuler {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}
    {δ : Fin (n + 1) → Derivation k O O} {f : O}
    (V : ℚ → Submodule k (Brieskorn.MicrolocalGaussManin δ f)) [Brieskorn.IsVFiltration k V]
    (hconn : ∀ β : ℚ, (V β).map (Brieskorn.microlocalTauConnection δ f) ≤ V (β + 1))
    (hconnGt : ∀ β : ℚ, (Brieskorn.vFiltrationGt V β).map
      (Brieskorn.microlocalTauConnection δ f) ≤ Brieskorn.vFiltrationGt V (β + 1))
    (α : ℚ) : Module.End k (Brieskorn.vGraded V α) := by
  let θ : Brieskorn.MicrolocalGaussManin δ f →ₗ[k] Brieskorn.MicrolocalGaussManin δ f :=
    -(Brieskorn.microlocalTauConnection δ f).comp (Brieskorn.tauPowEquiv (k := k) 1).toLinearMap
  have hθ_V : ∀ γ : ℚ, (V γ).map θ ≤ V γ := fun γ ↦ by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : Brieskorn.tauPowEquiv (k := k) 1 x ∈ V (γ - 1) := by
      rw [← Brieskorn.IsVFiltration.map_tau (k := k) (V := V)]; exact ⟨x, hx, rfl⟩
    have hx2 := hconn (γ - 1) ⟨_, hx1, rfl⟩; rw [sub_add_cancel] at hx2; exact neg_mem hx2
  exact Submodule.mapQ (Submodule.comap (V α).subtype (Brieskorn.vFiltrationGt V α))
    (Submodule.comap (V α).subtype (Brieskorn.vFiltrationGt V α)) (θ.restrict fun x hx ↦ hθ_V α
      ⟨x, hx, rfl⟩) fun ⟨x, _⟩ hxGt ↦ by
      change x ∈ Brieskorn.vFiltrationGt V α at hxGt; change θ x ∈ Brieskorn.vFiltrationGt V α
      have hx1 : Brieskorn.tauPowEquiv (k := k) 1 x ∈ Brieskorn.vFiltrationGt V (α - (1 : ℤ)) :=
        by rw [← Brieskorn.map_tauPow_vFiltrationGt (k := k) (V := V) 1 α]; exact ⟨x, hxGt, rfl⟩
      rw [Int.cast_one] at hx1; have hx2 := hconnGt (α - 1) ⟨_, hx1, rfl⟩
      rw [sub_add_cancel] at hx2; exact neg_mem hx2

/-- **Kashiwara–Malgrange `V`-filtration** on `Brieskorn.MicrolocalGaussManin (partialDeriv 0) f`
indexed in Hertling–Varchenko conventions (`𝒢_0 ⊆ V^{> -1}`, `(-∂_τ ∘ τ - α)` nilpotent on
`C_α = V^α ⧸ V^{> α}`, left-bounded induced lattice filtration). -/
structure GaussManinVFiltration {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) where
  /-- Decreasing `ℚ`-indexed `V`-filtration on `MicrolocalGaussManin (partialDeriv 0) f`. -/
  V : ℚ → Submodule ℂ (Brieskorn.MicrolocalGaussManin (k := ℂ) (partialDeriv 0) f)
  [isVFiltration : Brieskorn.IsVFiltration ℂ V]
  /-- Exhaustiveness `⨆ α : ℚ, V^α = ⊤`. -/
  iSup_eq_top : (⨆ α : ℚ, V α) = ⊤
  [finiteDimensional_vGraded : ∀ α : ℚ, FiniteDimensional ℂ (Brieskorn.vGraded V α)]
  /-- Connection shift `∂_τ(V^α) ⊆ V^{α + 1}`. -/
  map_tauConnection_le : ∀ α : ℚ,
    (V α).map (Brieskorn.microlocalTauConnection (k := ℂ) (partialDeriv 0) f) ≤ V (α + 1)
  /-- Strict connection shift `∂_τ(V^{> α}) ⊆ V^{> α + 1}`. -/
  map_tauConnection_gt_le : ∀ α : ℚ,
    (Brieskorn.vFiltrationGt V α).map
      (Brieskorn.microlocalTauConnection (k := ℂ) (partialDeriv 0) f) ≤
      Brieskorn.vFiltrationGt V (α + 1)
  /-- Nilpotency of `(-∂_τ ∘ τ - α)` on `C_α = V^α ⧸ V^{> α}`. -/
  isNilpotent_euler_sub : ∀ α : ℚ,
    IsNilpotent (vGradedEuler (k := ℂ) V map_tauConnection_le map_tauConnection_gt_le α -
      (α : ℂ) • LinearMap.id)
  /-- Malgrange–Steenbrink lower spectral bound `𝒢_0 ⊆ V^{> -1}`. -/
  h0_le_gt_neg_one :
    LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f) ≤
      Brieskorn.vFiltrationGt V (-1)
  /-- Exhaustiveness of `latticeFiltration 𝒢_0` on `MicrolocalGaussManin`. -/
  iSup_latticeFiltration_eq_top :
    (⨆ p : ℤ, Brieskorn.latticeFiltration
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
      p) = ⊤
  /-- Left-boundedness of `inducedLatticeFiltration` on each `C_α`. -/
  exists_bot_inducedLatticeFiltration : ∀ α : ℚ, ∃ p₀ : ℤ,
    Brieskorn.inducedLatticeFiltration V
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
      α p₀ = ⊥
  /-- Upper spectral bound `V^n ⊓ 𝒢_0 ⊆ 𝒢_{-1}` on the central fiber. -/
  v_nat_inf_h0_le_neg_one :
    V (n : ℚ) ⊓
      LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f) ≤
      Brieskorn.latticeFiltration
        (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
        (-1)
  /-- Sebastiani torsion-freeness identification `Ω_f ≃ₗ[ℂ] 𝒢_0 ⧸ 𝒢_{-1}`. -/
  bijective_centralFiber :
    Function.Bijective (microlocalRelativeToCentralFiber (k := ℂ) (partialDeriv 0) f)

attribute [instance] GaussManinVFiltration.isVFiltration
  GaussManinVFiltration.finiteDimensional_vGraded

namespace GaussManinVFiltration

variable {n : ℕ} {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
  (G : GaussManinVFiltration f)

/-- Stability of the Brieskorn image `𝒢_0` under `τ⁻¹`: `𝒢_{-1} ≤ 𝒢_0`. -/
private lemma h0_neg_one_le_aux (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    Brieskorn.latticeFiltration
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
      (-1) ≤
    LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f) := by
  rw [latticeFiltration_neg_one_eq_map]; rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  refine ⟨(Polynomial.X : ℂ[X]) • x, ?_⟩
  simp only [Brieskorn.microlocalBrieskornToGaussManin_smul (k := ℂ), Polynomial.aeval_X,
    LinearEquiv.coe_coe, Brieskorn.tauPowEquiv_apply]

/-- Canonical `ℂ`-linear isomorphism `Ω_f ≃ₗ[ℂ] centralFiber 𝒢_0`. -/
noncomputable def centralFiberEquiv :
    Brieskorn.RelativeDifferentials (partialDeriv 0) f ≃ₗ[ℂ]
      Brieskorn.centralFiber
        (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)) :=
  LinearEquiv.ofBijective (microlocalRelativeToCentralFiber (k := ℂ) (partialDeriv 0) f)
    G.bijective_centralFiber

/-- Induced decreasing `V`-filtration `V^β Ω_f` on `Brieskorn.RelativeDifferentials`. -/
noncomputable def omegaVFiltration (β : ℚ) :
    Submodule ℂ (Brieskorn.RelativeDifferentials (partialDeriv 0) f) :=
  let H0 := LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)
  (Submodule.map (Submodule.comap H0.subtype (Brieskorn.latticeFiltration H0 (-1))).mkQ
    (Submodule.comap H0.subtype (G.V β))).comap G.centralFiberEquiv.toLinearMap

/-- Strict induced `V`-filtration step `V^{> β} Ω_f = ⨆ γ > β, V^γ Ω_f` on `Ω_f`. -/
noncomputable def omegaVFiltrationGt (β : ℚ) :
    Submodule ℂ (Brieskorn.RelativeDifferentials (partialDeriv 0) f) :=
  ⨆ (γ : ℚ) (_ : β < γ), G.omegaVFiltration γ

theorem antitone_omegaVFiltration : Antitone G.omegaVFiltration := fun _ _ hαβ ↦
  Submodule.comap_mono
    (Submodule.map_mono (Submodule.comap_mono (Brieskorn.IsVFiltration.antitone hαβ)))

theorem omegaVFiltrationGt_le (β : ℚ) : G.omegaVFiltrationGt β ≤ G.omegaVFiltration β :=
  iSup₂_le fun _ hγ ↦ G.antitone_omegaVFiltration hγ.le

/-- Graded piece `Gr_V^β Ω_f = V^β Ω_f ⧸ V^{> β} Ω_f`. -/
abbrev omegaGradedV (β : ℚ) : Type _ :=
  ↥(G.omegaVFiltration β) ⧸
    Submodule.comap (G.omegaVFiltration β).subtype (G.omegaVFiltrationGt β)

/-- Transport equivalence `Gr_V^{β₁} Ω_f ≃ₗ[ℂ] Gr_V^{β₂} Ω_f` along `β₁ = β₂`. -/
noncomputable def omegaGradedVEquivOfEq {β₁ β₂ : ℚ} (h : β₁ = β₂) :
    G.omegaGradedV β₁ ≃ₗ[ℂ] G.omegaGradedV β₂ := by subst h; exact LinearEquiv.refl ℂ _

/-- Exhaustiveness at `-1`: `V^{-1} Ω_f = ⊤`. -/
theorem omegaVFiltration_neg_one_eq_top : G.omegaVFiltration (-1) = ⊤ := by
  rw [eq_top_iff]; rintro ω -; rw [omegaVFiltration, Submodule.mem_comap]
  obtain ⟨⟨x, hxH0⟩, hx_eq⟩ := Submodule.mkQ_surjective _ (G.centralFiberEquiv ω)
  exact ⟨⟨x, hxH0⟩, Brieskorn.vFiltrationGt_le (-1) (G.h0_le_gt_neg_one hxH0), hx_eq⟩

/-- Vanishing at `n`: `V^n Ω_f = ⊥`. -/
theorem omegaVFiltration_nat_eq_bot : G.omegaVFiltration (n : ℚ) = ⊥ := by
  rw [eq_bot_iff]; intro ω hω; rw [omegaVFiltration, Submodule.mem_comap, Submodule.mem_map] at hω
  obtain ⟨⟨x, hxH0⟩, hxVn, hxeq⟩ := hω; rw [LinearEquiv.coe_coe] at hxeq
  change x ∈ G.V (n : ℚ) at hxVn
  have hzero : G.centralFiberEquiv ω = 0 := by
    rw [← hxeq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact G.v_nat_inf_h0_le_neg_one ⟨hxVn, hxH0⟩
  exact G.centralFiberEquiv.injective (hzero.trans (map_zero _).symm)

/-- Agreement of `G.omegaVFiltrationGt γ` with the pullback of `Brieskorn.centralVFiltrationGt`
along `G.centralFiberEquiv`. -/
theorem omegaVFiltrationGt_eq_comap_centralVFiltrationGt (γ : ℚ) :
    let H0 := LinearMap.range
      (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)
    G.omegaVFiltrationGt γ =
      (Brieskorn.centralVFiltrationGt G.V H0 γ).comap G.centralFiberEquiv.toLinearMap := by
  intro H0
  have hdir : Directed (· ≤ ·) (fun δ : {q : ℚ // γ < q} ↦ G.V δ.1) := fun a b ↦
    ⟨⟨min a.1 b.1, lt_min a.2 b.2⟩,
      Brieskorn.IsVFiltration.antitone (min_le_left _ _),
      Brieskorn.IsVFiltration.antitone (min_le_right _ _)⟩
  have hmemGt : ∀ x, x ∈ Brieskorn.vFiltrationGt G.V γ ↔ ∃ δ : ℚ, γ < δ ∧ x ∈ G.V δ := by
    intro x
    have hgt : Brieskorn.vFiltrationGt G.V γ = ⨆ δ : {q : ℚ // γ < q}, G.V δ.1 := by
      refine le_antisymm
        (iSup₂_le fun δ hδ ↦ le_iSup (fun d : {q : ℚ // γ < q} ↦ G.V d.1) ⟨δ, hδ⟩)
        (iSup_le fun d ↦ le_iSup₂ (f := fun δ (_ : γ < δ) ↦ G.V δ) d.1 d.2)
    have hne : Nonempty {q : ℚ // γ < q} := ⟨⟨γ + 1, by linarith⟩⟩
    rw [hgt, Submodule.mem_iSup_of_directed _ hdir]
    exact ⟨fun ⟨⟨δ, hδ⟩, hx⟩ ↦ ⟨δ, hδ, hx⟩, fun ⟨δ, hδ, hx⟩ ↦ ⟨⟨δ, hδ⟩, hx⟩⟩
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ hδ ω hω ↦ ?_
    rw [Submodule.mem_comap]
    rw [omegaVFiltration, Submodule.mem_comap, Submodule.mem_map] at hω
    obtain ⟨x, hxV, hxeq⟩ := hω
    exact ⟨x, (hmemGt x.1).mpr ⟨δ, hδ, hxV⟩, hxeq⟩
  · intro ω hω
    rw [Submodule.mem_comap, Brieskorn.centralVFiltrationGt_def, Submodule.mem_map] at hω
    obtain ⟨x, hxGt, hxeq⟩ := hω
    obtain ⟨δ, hδ, hxV⟩ := (hmemGt x.1).mp hxGt
    exact Submodule.mem_iSup_of_mem δ (Submodule.mem_iSup_of_mem hδ ⟨x, hxV, hxeq⟩)

/-- Canonical `ℂ`-linear isomorphism `Gr_V^γ Ω_f ≃ₗ[ℂ] Gr_V^γ(𝒢_0 ⧸ 𝒢_{-1})` induced by
`G.centralFiberEquiv`. -/
noncomputable def omegaGradedVEquivCentral (γ : ℚ) :
    G.omegaGradedV γ ≃ₗ[ℂ]
      Brieskorn.gradedCentralV G.V
        (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
        γ := by
  let H0 := LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)
  let e := G.centralFiberEquiv
  have hGt := G.omegaVFiltrationGt_eq_comap_centralVFiltrationGt γ
  let fMap : G.omegaGradedV γ →ₗ[ℂ] Brieskorn.gradedCentralV G.V H0 γ :=
    Submodule.mapQ _ _
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (e.map_smul c x.1) }
      fun x hx ↦ by
        change x.1 ∈ G.omegaVFiltrationGt γ at hx
        rw [hGt, Submodule.mem_comap] at hx
        exact hx
  let gMap : Brieskorn.gradedCentralV G.V H0 γ →ₗ[ℂ] G.omegaGradedV γ :=
    Submodule.mapQ _ _
      { toFun := fun y ↦ ⟨e.symm y.1, by
          change e (e.symm y.1) ∈ Brieskorn.centralVFiltration G.V H0 γ
          rw [e.apply_symm_apply]; exact y.2⟩
        map_add' := fun x y ↦ Subtype.ext (e.symm.map_add x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (e.symm.map_smul c x.1) }
      fun y hy ↦ by
        change e.symm y.1 ∈ G.omegaVFiltrationGt γ
        rw [hGt, Submodule.mem_comap]
        change e (e.symm y.1) ∈ Brieskorn.centralVFiltrationGt G.V H0 γ
        rw [e.apply_symm_apply]; exact hy
  refine LinearEquiv.ofLinearMap fMap gMap ?_ ?_
  · apply Submodule.linearMap_qext; ext y; simp [fMap, gMap]
  · apply Submodule.linearMap_qext; ext x; simp [fMap, gMap]

/-- Canonical `ℂ`-linear gluing isomorphism `Gr_k^F(C_α) ≃ₗ[ℂ] Gr_V^{α + k} Ω_f` composing
`Brieskorn.gradedLatticeEquivGradedCentralV` with `(G.omegaGradedVEquivCentral _).symm`. -/
noncomputable def gradedLatticeEquivOmegaGradedV (α : ℚ) (k : ℤ) :
    Brieskorn.gradedInducedLattice G.V
        (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
        α k ≃ₗ[ℂ]
      G.omegaGradedV (α + (k : ℚ)) :=
  (Brieskorn.gradedLatticeEquivGradedCentralV (h0_neg_one_le_aux f) α k).trans
    (G.omegaGradedVEquivCentral (α + (k : ℚ))).symm

/-- **M. Saito's opposite filtration complementarity and finite recovery** on any
`G : GaussManinVFiltration f` equipped with a good-basis splitting `s`. -/
theorem isCompl_oppositeFiltration
    {s : ∀ γ : ℚ, Submodule ℂ (Brieskorn.vGraded G.V γ)}
    (hs : Brieskorn.IsVFiltrationSplitting G.V
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)) s)
    (α : ℚ) (p : ℤ) :
    IsCompl
      (Brieskorn.inducedLatticeFiltration G.V
        (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
        α p)
      (Brieskorn.oppositeFiltration s α p) ∧
    (⨆ (j : ℤ) (_ : j ≤ p), Brieskorn.gradedSummand s α j) =
      Brieskorn.inducedLatticeFiltration G.V
        (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
        α p :=
  ⟨Brieskorn.isCompl_oppositeFiltration (h0_neg_one_le_aux f)
      G.iSup_latticeFiltration_eq_top hs α p,
    Brieskorn.iSup_le_gradedSummand_eq (h0_neg_one_le_aux f) hs
      (G.exists_bot_inducedLatticeFiltration α) p⟩

/-- **Uniqueness of a good-basis splitting from its opposite filtration**: any two splittings
`s₁, s₂` inducing the same opposite filtration `U_{n - p}(C_α)` for all `α ∈ (-1, 0]` and `p : ℤ`
are identically equal on every `γ : ℚ`. -/
theorem isVFiltrationSplitting_unique_of_oppositeFiltration_eq
    {s₁ s₂ : ∀ γ : ℚ, Submodule ℂ (Brieskorn.vGraded G.V γ)}
    (hs₁ : Brieskorn.IsVFiltrationSplitting G.V
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)) s₁)
    (hs₂ : Brieskorn.IsVFiltrationSplitting G.V
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)) s₂)
    (hU : ∀ (α : ℚ), -1 < α → α ≤ 0 → ∀ p : ℤ,
      Brieskorn.oppositeFiltration s₁ α ((n : ℤ) - p) =
        Brieskorn.oppositeFiltration s₂ α ((n : ℤ) - p)) :
    s₁ = s₂ := by
  funext γ
  let k : ℤ := ⌈γ⌉
  let α : ℚ := γ - (k : ℚ)
  have hα₁ : -1 < α := by
    have hlt : (k : ℚ) - 1 < γ := Int.ceil_lt_add_one γ |> fun h ↦ by linarith
    dsimp only [α]; linarith
  have hα₂ : α ≤ 0 := by
    have hle : γ ≤ (k : ℚ) := Int.le_ceil γ
    dsimp only [α]; linarith
  have hγ : α + (k : ℚ) = γ := by dsimp only [α]; ring
  have hU_km1 : Brieskorn.oppositeFiltration s₁ α (k - 1) =
      Brieskorn.oppositeFiltration s₂ α (k - 1) := by
    have h := hU α hα₁ hα₂ ((n : ℤ) - (k - 1))
    rwa [sub_sub_cancel] at h
  have hgr : Brieskorn.gradedSummand s₁ α k = Brieskorn.gradedSummand s₂ α k := by
    rw [← Brieskorn.inf_oppositeFiltration_sub_one (h0_neg_one_le_aux f)
      G.iSup_latticeFiltration_eq_top hs₁ α k,
      ← Brieskorn.inf_oppositeFiltration_sub_one (h0_neg_one_le_aux f)
      G.iSup_latticeFiltration_eq_top hs₂ α k, hU_km1]
  have hmap : (s₁ (α + (k : ℚ))).map (Brieskorn.vGradedTauShift (k := ℂ) (V := G.V) k α).toLinearMap
      = (s₂ (α + (k : ℚ))).map (Brieskorn.vGradedTauShift (k := ℂ) (V := G.V) k α).toLinearMap :=
    hgr
  have heq := Submodule.map_injective_of_injective
    (Brieskorn.vGradedTauShift (k := ℂ) (V := G.V) k α).injective hmap
  rwa [hγ] at heq

/-- **Action of `f` on `V^β Ω_f`**: multiplication by `f` maps `omegaVFiltration β` into
`omegaVFiltration (β + 1)`. -/
theorem mul_f_omegaVFiltration_le (β : ℚ) {ω : Brieskorn.RelativeDifferentials (partialDeriv 0) f}
    (hω : ω ∈ G.omegaVFiltration β) : f • ω ∈ G.omegaVFiltration (β + 1) :=
  microlocalRelativeToCentralFiber_smul_mem (k := ℂ) G.V G.map_tauConnection_le β hω

/-- Multiplication by `f` maps `omegaVFiltrationGt β` into `omegaVFiltrationGt (β + 1)`. -/
theorem mul_f_omegaVFiltrationGt_le (β : ℚ) {ω : Brieskorn.RelativeDifferentials (partialDeriv 0) f}
    (hω : ω ∈ G.omegaVFiltrationGt β) : f • ω ∈ G.omegaVFiltrationGt (β + 1) := by
  let lmulF : Module.End ℂ (Brieskorn.RelativeDifferentials (partialDeriv 0) f) :=
    (LinearMap.lsmul _ _ f).restrictScalars ℂ
  have hmap : (G.omegaVFiltrationGt β).map lmulF ≤ G.omegaVFiltrationGt (β + 1) := by
    rw [omegaVFiltrationGt, Submodule.map_iSup]; refine iSup_le fun γ ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun hγ ↦ ?_; rintro _ ⟨y, hy, rfl⟩
    exact Submodule.mem_iSup_of_mem (γ + 1)
      (Submodule.mem_iSup_of_mem (by linarith) (G.mul_f_omegaVFiltration_le γ hy))
  exact hmap ⟨ω, hω, rfl⟩

/-- `ℂ`-linear graded multiplication map `Gr_V(f) : Gr_V^β Ω_f →ₗ[ℂ] Gr_V^{β + 1} Ω_f`. -/
noncomputable def gradedMulF (β : ℚ) : G.omegaGradedV β →ₗ[ℂ] G.omegaGradedV (β + 1) :=
  Submodule.mapQ (Submodule.comap (G.omegaVFiltration β).subtype (G.omegaVFiltrationGt β))
    (Submodule.comap (G.omegaVFiltration (β + 1)).subtype (G.omegaVFiltrationGt (β + 1)))
    { toFun := fun x ↦ ⟨f • x.1, G.mul_f_omegaVFiltration_le β x.2⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add f x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (smul_comm f c x.1) }
    fun ⟨_, _⟩ hxGt ↦ G.mul_f_omegaVFiltrationGt_le β hxGt

@[simp, grind =] theorem gradedMulF_mk (β : ℚ) (x : G.omegaVFiltration β) :
    G.gradedMulF β (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨f • x.1, G.mul_f_omegaVFiltration_le β x.2⟩ := by rfl

end GaussManinVFiltration

end GaussManinVFiltration

/-! ### 3. Varchenko Graded Isomorphism Induced by `V`-Filtration to Monodromy-Eigenspace Iso -/

section VarchenkoGraded

universe u

section GenericMonodromic

variable {Vℤ Vℚ Vℂ : Type u} [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ]
  [AddCommGroup Vℂ] [Module ℂ Vℂ] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
  {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

private lemma monodromy_toLinearMap_pow (M : Hodge.MonodromicMHS hℚ hℂ) (j : ℕ) :
    M.monodromy.toLinearMap ^ j =
      Hodge.rationalMapToComplex hℚ hℂ hℚ hℂ (M.monodromy.toRatLinearMap ^ j) := by
  induction j with
  | zero => exact (Hodge.rationalMapToComplex_id hℚ hℂ).symm
  | succ j ih =>
    rw [pow_succ', ih, pow_succ', Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      Hodge.rationalMapToComplex_comp hℚ hℂ hℚ hℂ hℚ hℂ,
      Hodge.MixedHodgeStructure.Hom.toLinearMap_def]

private lemma monodromy_toLinearMap_pow_order (M : Hodge.MonodromicMHS hℚ hℂ) :
    M.monodromy.toLinearMap ^ M.order = 1 := by
  rw [monodromy_toLinearMap_pow, M.monodromy_pow_eq_one]; exact Hodge.rationalMapToComplex_id hℚ hℂ

private lemma monodromy_toLinearMap_pow_mem_F (M : Hodge.MonodromicMHS hℚ hℂ) (p : ℤ) {z : Vℂ}
    (hz : z ∈ M.mhs.F p) (j : ℕ) : (M.monodromy.toLinearMap ^ j) z ∈ M.mhs.F p := by
  induction j with
  | zero => simpa using hz
  | succ j ih => rw [pow_succ', mul_apply_eq_comp]; exact M.monodromy.map_F_le p ⟨_, ih, rfl⟩

private lemma hodgeGradedAut_pow_mk (M : Hodge.MonodromicMHS hℚ hℂ) (p : ℤ) (j : ℕ)
    (z : M.mhs.F p) : ((M.hodgeGradedAut p).toLinearMap ^ j) (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨(M.monodromy.toLinearMap ^ j) z.1,
        monodromy_toLinearMap_pow_mem_F M p z.2 j⟩ := by
  induction j with
  | zero => simp only [pow_zero, one_apply_eq_self]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]; change M.hodgeGradedAut p _ = _
    rw [Hodge.MonodromicMHS.hodgeGradedAut_mk]; congr 1; apply Subtype.ext
    change M.monodromy.toLinearMap ((M.monodromy.toLinearMap ^ j) z.1) =
      (M.monodromy.toLinearMap ^ (j + 1)) z.1; rw [pow_succ', mul_apply_eq_comp]

private lemma spectral_projector_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {m : ℕ} (hm : 0 < m) (hTm : T ^ m = 1) {lam : ℂ} (hlam : lam ≠ 0)
    (hlm : lam ^ m = 1) (z : V) :
    T ((m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, (lam⁻¹) ^ j • (T ^ j) z) =
      lam • ((m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, (lam⁻¹) ^ j • (T ^ j) z) := by
  rw [map_smul, map_sum, smul_comm]; congr 1; rw [Finset.smul_sum]
  have hT : ∀ j, T ((lam⁻¹) ^ j • (T ^ j) z) = (lam⁻¹) ^ j • (T ^ (j + 1)) z := fun j ↦ by
    rw [map_smul, pow_succ', mul_apply_eq_comp]
  simp_rw [hT]
  have hlm_inv : (lam⁻¹) ^ (m - 1) = lam := by
    have h1 : lam ^ (m - 1) * lam = 1 := by rw [← pow_succ, Nat.sub_add_cancel hm, hlm]
    have h2 : (lam⁻¹) ^ (m - 1) * lam ^ (m - 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hlam, one_pow]
    calc (lam⁻¹) ^ (m - 1) = (lam⁻¹) ^ (m - 1) * (lam ^ (m - 1) * lam) := by rw [h1, mul_one]
      _ = ((lam⁻¹) ^ (m - 1) * lam ^ (m - 1)) * lam := by ring
      _ = lam := by rw [h2, one_mul]
  cases m with
  | zero => omega
  | succ k =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hTk : (T ^ (k + 1)) z = z := by rw [hTm]; rfl
    rw [hTk, show k = (k + 1) - 1 from rfl, hlm_inv]; simp only [pow_zero, one_smul, smul_smul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hlam, one_mul]

private lemma spectralEigenvalue_ne_zero (β : ℚ) : Hodge.spectralEigenvalue β ≠ 0 := fun h0 ↦ by
  have h1 : Hodge.spectralEigenvalue β * Hodge.spectralEigenvalue (-β) = 1 := by
    rw [← Hodge.spectralEigenvalue_add, add_neg_cancel, Hodge.spectralEigenvalue_zero]
  rw [h0, zero_mul] at h1; exact zero_ne_one h1

private lemma exists_eigenspace_lift_of_hodgeGradedAut (M : Hodge.MonodromicMHS hℚ hℂ)
    (α : ℚ) (p : ℤ)
    (q : Module.End.eigenspace (M.hodgeGradedAut p).toLinearMap (Hodge.spectralEigenvalue (-α))) :
    ∃ w : Vℂ, ∃ hwF : w ∈ M.mhs.F p,
      w ∈ Module.End.eigenspace M.monodromy.toLinearMap (Hodge.spectralEigenvalue (-α)) ∧
      (Submodule.Quotient.mk ⟨w, hwF⟩ :
        M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) = q.1 := by
  let lam : ℂ := Hodge.spectralEigenvalue (-α); obtain ⟨z, hz_eq⟩ := Submodule.mkQ_surjective _ q.1
  let m := M.order; have hm_pos : 0 < m := M.order_pos
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hq : M.hodgeGradedAut p (Submodule.Quotient.mk z) = lam • Submodule.Quotient.mk z := by
    have hmem := Module.End.mem_eigenspace_iff.mp q.2; rwa [← hz_eq] at hmem
  have hq_pow : ∀ j : ℕ, ((M.hodgeGradedAut p).toLinearMap ^ j)
      (Submodule.Quotient.mk z) = lam ^ j • Submodule.Quotient.mk z := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul]; change lam ^ j •
        M.hodgeGradedAut p (Submodule.Quotient.mk z) = _; rw [hq, smul_smul, pow_succ]
  have hlam_ne : lam ≠ 0 := spectralEigenvalue_ne_zero (-α)
  by_cases hlm : lam ^ m = 1
  · let T := M.monodromy.toLinearMap
    let w : Vℂ := (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m, (lam⁻¹) ^ j • (T ^ j) z.1
    have hwF : w ∈ M.mhs.F p := Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (monodromy_toLinearMap_pow_mem_F M p z.2 j))
    have hwEig : w ∈ Module.End.eigenspace M.monodromy.toLinearMap lam :=
      Module.End.mem_eigenspace_iff.mpr (spectral_projector_eigenvector T hm_pos
        (monodromy_toLinearMap_pow_order M) hlam_ne hlm z.1)
    refine ⟨w, hwF, hwEig, ?_⟩; rw [← hz_eq]
    have hsum_sub : (⟨w, hwF⟩ : M.mhs.F p) = (m : ℂ)⁻¹ • ∑ j ∈ Finset.range m,
        (lam⁻¹) ^ j • (⟨(T ^ j) z.1, monodromy_toLinearMap_pow_mem_F M p z.2 j⟩ : M.mhs.F p) := by
      apply Subtype.ext; simp only [w, SetLike.val_smul, Submodule.coe_sum]
    have hq_w : (Submodule.Quotient.mk ⟨w, hwF⟩ :
        M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) = (m : ℂ)⁻¹ •
        ∑ j ∈ Finset.range m, (lam⁻¹) ^ j • Submodule.Quotient.mk
          ⟨(T ^ j) z.1, monodromy_toLinearMap_pow_mem_F M p z.2 j⟩ := by
      rw [hsum_sub, Submodule.Quotient.mk_smul]; congr 1
      change ((M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)).mkQ _ = _; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [Submodule.mkQ_apply,
        Submodule.Quotient.mk_smul]
    rw [hq_w]
    have hterm : ∀ j ∈ Finset.range m, (lam⁻¹) ^ j •
        (Submodule.Quotient.mk ⟨(T ^ j) z.1, monodromy_toLinearMap_pow_mem_F M p z.2 j⟩ :
          M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) =
        Submodule.Quotient.mk z := fun j _ ↦ by
      rw [← hodgeGradedAut_pow_mk M p j z, hq_pow j, smul_smul, ← mul_pow,
        inv_mul_cancel₀ hlam_ne, one_pow, one_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]; rfl
  · refine ⟨0, zero_mem _, zero_mem _, ?_⟩; rw [← hz_eq]
    have h1 : lam ^ m • (Submodule.Quotient.mk z :
        M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) = Submodule.Quotient.mk z := by
      rw [← hq_pow m, hodgeGradedAut_pow_mk M p m z]; congr 1; apply Subtype.ext
      change (M.monodromy.toLinearMap ^ m) z.1 = z.1; rw [monodromy_toLinearMap_pow_order M]; rfl
    have h2 : (lam ^ m - 1) • (Submodule.Quotient.mk z :
        M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact ((smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hlm)).symm

private noncomputable def gradedQuotEquivHodgeGradedEigenspace
    {C : Type*} [AddCommGroup C] [Module ℂ C]
    (M : Hodge.MonodromicMHS hℚ hℂ) (α : ℚ) (p : ℤ)
    (F : ℤ → Submodule ℂ C)
    (ι : C ≃ₗ[ℂ] Module.End.eigenspace M.monodromy.toLinearMap (Hodge.spectralEigenvalue (-α)))
    (hF : ∀ q : ℤ, (F q).map ι.toLinearMap =
      (M.mhs.F q).submoduleOf
        (Module.End.eigenspace M.monodromy.toLinearMap (Hodge.spectralEigenvalue (-α)))) :
    (↥(F p) ⧸ Submodule.comap (F p).subtype (F (p + 1))) ≃ₗ[ℂ]
      Module.End.eigenspace (M.hodgeGradedAut p).toLinearMap (Hodge.spectralEigenvalue (-α)) := by
  let E := Module.End.eigenspace M.monodromy.toLinearMap (Hodge.spectralEigenvalue (-α))
  have hmemF : ∀ q : ℤ, ∀ x : C, x ∈ F q ↔ (ι x).1 ∈ M.mhs.F q := fun q x ↦ by
    have hmem : ι x ∈ (M.mhs.F q).submoduleOf E ↔ x ∈ F q := by
      rw [← hF q, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rwa [← ι.injective hyx], fun hx ↦ ⟨x, hx, rfl⟩⟩
    exact hmem.symm
  let mkF : ↥(F p) → ↥(M.mhs.F p) := fun x ↦ ⟨(ι x.1).1, (hmemF p x.1).mp x.2⟩
  let toGr : ↥(F p) →ₗ[ℂ]
      Module.End.eigenspace (M.hodgeGradedAut p).toLinearMap (Hodge.spectralEigenvalue (-α)) :=
    { toFun := fun x ↦
        ⟨Submodule.Quotient.mk (mkF x), by
          rw [Module.End.mem_eigenspace_iff]
          change M.hodgeGradedAut p _ = _
          rw [Hodge.MonodromicMHS.hodgeGradedAut_mk]
          have heig : M.monodromy.toLinearMap (ι x.1).1 =
              Hodge.spectralEigenvalue (-α) • (ι x.1).1 :=
            Module.End.mem_eigenspace_iff.mp (ι x.1).2
          rw [← Submodule.Quotient.mk_smul]; congr 1; exact Subtype.ext heig⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change (Submodule.Quotient.mk (mkF (x + y)) :
          M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) =
          Submodule.Quotient.mk (mkF x) + Submodule.Quotient.mk (mkF y)
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; simp [mkF]
      map_smul' := fun c x ↦ Subtype.ext <| by
        change (Submodule.Quotient.mk (mkF (c • x)) :
          M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) =
          c • Submodule.Quotient.mk (mkF x)
        rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext; simp [mkF] }
  let qMap : (↥(F p) ⧸ Submodule.comap (F p).subtype (F (p + 1))) →ₗ[ℂ]
      Module.End.eigenspace (M.hodgeGradedAut p).toLinearMap (Hodge.spectralEigenvalue (-α)) :=
    Submodule.liftQ _ toGr fun x hx ↦ by
      rw [LinearMap.mem_ker]; apply Subtype.ext
      change (Submodule.Quotient.mk (mkF x) :
        M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hmemF (p + 1) x.1).mp hx
  have hbij : Function.Bijective qMap := by
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun w hw ↦ ?_), fun q ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ w
      rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap]
      change x.1 ∈ F (p + 1); rw [hmemF (p + 1) x.1]
      have h0 : (Submodule.Quotient.mk (mkF x) :
          M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) = 0 :=
        congrArg Subtype.val hw
      rwa [Submodule.Quotient.mk_eq_zero] at h0
    · obtain ⟨w, hwF, hwEig, hq_eq⟩ := exists_eigenspace_lift_of_hodgeGradedAut M α p q
      have hmem_y : ι.symm ⟨w, hwEig⟩ ∈ F p := (hmemF p _).mpr (by simpa using hwF)
      refine ⟨Submodule.Quotient.mk ⟨ι.symm ⟨w, hwEig⟩, hmem_y⟩, Subtype.ext ?_⟩
      change (Submodule.Quotient.mk (mkF ⟨ι.symm ⟨w, hwEig⟩, hmem_y⟩) :
        M.mhs.F p ⧸ (M.mhs.F (p + 1)).submoduleOf (M.mhs.F p)) = q.1
      rw [← hq_eq]; congr 1; apply Subtype.ext; simp [mkF]
  exact LinearEquiv.ofBijective qMap hbij

end GenericMonodromic

variable {n : ℕ} {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}

/-- Given a `ℂ`-linear isomorphism `ι : C_α ≃ₗ[ℂ] E_α` identifying the induced Brieskorn filtration
`F_{n - p} C_α` with `F^p E_α` for every `p : ℤ`, induces the canonical Varchenko graded
isomorphism `Gr_V^{α + n - p} Ω_f ≃ₗ[ℂ] (Gr_F^p H.VC)_{e^{-2πiα}}`. -/
noncomputable def varchenkoGradedEquiv (G : GaussManinVFiltration f)
    (H : VanishingCohomology.{u} f) (α : ℚ) (p : ℤ)
    (ι : Brieskorn.vGraded G.V α ≃ₗ[ℂ] H.monodromyEigenspace α)
    (hF : ∀ q : ℤ,
      (Brieskorn.inducedLatticeFiltration G.V
        (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
        α ((n : ℤ) - q)).map ι.toLinearMap =
      (H.mhs.F q).submoduleOf (H.monodromyEigenspace α)) :
    G.omegaGradedV (α + (n : ℚ) - (p : ℚ)) ≃ₗ[ℂ]
      Module.End.eigenspace (H.monodromicMHS.hodgeGradedAut p).toLinearMap
        (Hodge.spectralEigenvalue (-α)) := by
  let H0 := LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f)
  let F : ℤ → Submodule ℂ (Brieskorn.vGraded G.V α) :=
    fun q ↦ Brieskorn.inducedLatticeFiltration G.V H0 α ((n : ℤ) - q)
  have hsub : Submodule.comap (F p).subtype (Brieskorn.inducedLatticeFiltration G.V H0 α
      ((n : ℤ) - p - 1)) = Submodule.comap (F p).subtype (F (p + 1)) := by
    congr 1; dsimp only [F]; congr 1; ring
  exact (G.omegaGradedVEquivOfEq (by push_cast; ring)).trans
    ((G.gradedLatticeEquivOmegaGradedV α ((n : ℤ) - p)).symm.trans
      ((Submodule.quotEquivOfEq _ _ hsub).trans
        (gradedQuotEquivHodgeGradedEigenspace H.monodromicMHS α p F ι hF)))

end VarchenkoGraded

/-! ### 4. Steenbrink–Varchenko–Saito–Hertling Vanishing Cohomology Megatheorem -/

section SteenbrinkHertling

universe u

/-- Predicate bundling the coupled Steenbrink–Varchenko–Saito–Hertling family attached to all
isolated hypersurface singularity germs `f` at `0 ∈ ℂ^{n + 1}`:
1. A universal nonzero Stokes scalar `cStokes ≠ 0`;
2. For each isolated germ `f`, a Gauss–Manin `V`-filtration `G hf`, a good-basis splitting `s hf`
   uniquely pinned to Deligne's opposite filtration `pearlsteinOppositeFiltration` via the
   Varchenko–Saito–Hertling isomorphism `ι : C_α ≃ₗ[ℂ] E_α` intertwining `F_{n - p} ↔ F^p`,
   `oppositeFiltration s α (n - p) ↔ pearlsteinOppositeFiltration (p - 1)`,
   `vGradedEuler - α • id ↔ (-2πi)⁻¹ • N_ℂ`, and `Gr_V(f) ↔ (-2πi)⁻¹ • Gr_F^p(N_ℂ)` on the
   canonically induced `varchenkoGradedEquiv`;
3. Brieskorn–Pham semisimplicity (`N = 0`) and Steenbrink's exact Hodge spectrum formula;
4. Bijectivity, `V`-filtration targeting, and exact graded agreement of the Hertling good-basis
   period lift `ψPeriod hf` with `varchenkoGradedEquiv`;
5. K. Saito–Pham's stationary-phase residue formula for `P₀ hf` and Hertling's polarization
   comparison `S_ℂ(u, C̃ v) = cStokes * P₀(u, v)`; and
6. High-degree Scherk prolongation functoriality identifying the canonical vanishing cohomologies
   `H hf` and `H hf_d` via `e : VanishingCohomology.Iso (H hf) (H hf_d)` intertwining the period
   lifts along `scherkProlongationRelDiffEquiv hJ`. -/
@[expose] def SteenbrinkHertlingSpec {n : ℕ}
    (G : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
      IsIsolatedHypersurfaceGerm f → GaussManinVFiltration f)
    (s : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
      (hf : IsIsolatedHypersurfaceGerm f) (γ : ℚ),
      Submodule ℂ (Brieskorn.vGraded (G hf).V γ))
    (H : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
      IsIsolatedHypersurfaceGerm f → VanishingCohomology.{u} f)
    (P₀ : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
      (hf : IsIsolatedHypersurfaceGerm f), LinearMap.BilinForm ℂ (H hf).VC)
    (ψPeriod : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
      (hf : IsIsolatedHypersurfaceGerm f) (p q : ℤ),
      (H hf).mhs.deligneSplitting p q →ₗ[ℂ]
        Brieskorn.RelativeDifferentials (k := ℂ) (partialDeriv 0) f)
    (cStokes : ℂ) : Prop :=
  cStokes ≠ 0 ∧
  ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : IsIsolatedHypersurfaceGerm f),
    Brieskorn.IsVFiltrationSplitting (G hf).V
      (LinearMap.range (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
      (s hf) ∧
    (∃ (ι : ∀ (α : ℚ), -1 < α → α ≤ 0 →
        Brieskorn.vGraded (G hf).V α ≃ₗ[ℂ] (H hf).monodromyEigenspace α)
      (hF : ∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ),
        (Brieskorn.inducedLatticeFiltration (G hf).V
          (LinearMap.range
            (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
          α ((n : ℤ) - p)).map (ι α hα₁ hα₂).toLinearMap =
        ((H hf).mhs.F p).submoduleOf ((H hf).monodromyEigenspace α)),
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ),
        (Brieskorn.oppositeFiltration (s hf) α ((n : ℤ) - p)).map (ι α hα₁ hα₂).toLinearMap =
          ((H hf).mhs.pearlsteinOppositeFiltration (p - 1)).submoduleOf
            ((H hf).monodromyEigenspace α)) ∧
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (x : Brieskorn.vGraded (G hf).V α),
        (ι α hα₁ hα₂ (((vGradedEuler (k := ℂ) (G hf).V (G hf).map_tauConnection_le
          (G hf).map_tauConnection_gt_le α - (α : ℂ) • LinearMap.id :
            Module.End ℂ (Brieskorn.vGraded (G hf).V α)) x))).1 =
          ((-2 * Real.pi * Complex.I)⁻¹ : ℂ) • (H hf).NComplex (ι α hα₁ hα₂ x).1) ∧
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ)
        (x : (G hf).omegaGradedV (α + (n : ℚ) - (p : ℚ))),
        (varchenkoGradedEquiv (G hf) (H hf) α (p - 1) (ι α hα₁ hα₂) (hF α hα₁ hα₂)
          (((G hf).omegaGradedVEquivOfEq (by push_cast; ring))
            ((G hf).gradedMulF (α + (n : ℚ) - (p : ℚ)) x))).1 =
          ((-2 * Real.pi * Complex.I)⁻¹ : ℂ) • (H hf).hodgeGradedNilpotentMap p
            (varchenkoGradedEquiv (G hf) (H hf) α p (ι α hα₁ hα₂) (hF α hα₁ hα₂) x).1) ∧
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p q : ℤ)
        (x : (H hf).mhs.deligneSplitting p q),
        x ∈ Module.End.eigenspace ((H hf).monodromicMHS.deligneSplittingAut p q).toLinearMap
          (Hodge.spectralEigenvalue (-α)) →
        ∃ hmem : ψPeriod hf p q x ∈ (G hf).omegaVFiltration (α + (n : ℚ) - (p : ℚ)),
          (varchenkoGradedEquiv (G hf) (H hf) α p (ι α hα₁ hα₂) (hF α hα₁ hα₂)
            (Submodule.Quotient.mk ⟨ψPeriod hf p q x, hmem⟩)).1 =
            Submodule.Quotient.mk ⟨x.1, (H hf).mhs.deligneSplitting_le_F p q x.2⟩)) ∧
    (∀ (a : Fin (n + 1) → ℕ) (_ha : ∀ i, 2 ≤ a i), f = brieskornPhamGerm a →
      (H hf).limitingNe.N = 0 ∧ (H hf).limitingOne.N = 0 ∧
      (H hf).monodromicMHS.hodgeSpectrum =
        ∑ m : (∀ i : Fin (n + 1), Fin (a i - 1)), AddMonoidAlgebra.single
          ((n : ℚ) + 1 - ∑ i : Fin (n + 1), ((m i : ℚ) + 1) / (a i : ℚ)) 1) ∧
    Function.Bijective (liftDeligneSplitting (H hf).mhs (ψPeriod hf)) ∧
    ((∀ (τ : ∀ {g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
        IsIsolatedHypersurfaceGerm g → (RingTheory.MilnorAlgebra (partialDeriv 0) g →ₗ[ℂ] ℂ)),
        (∀ {f' g} (hf' : IsIsolatedHypersurfaceGerm f') (hg : IsIsolatedHypersurfaceGerm g)
          (A : Matrix (Fin (n + 1)) (Fin (n + 1))
            (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))),
          (∀ i, partialDeriv 0 i g = ∑ j, A i j * partialDeriv 0 j f') →
          ∀ h, τ hg (RingTheory.mkMilnor (partialDeriv 0) g (Matrix.det A * h)) =
            τ hf' (RingTheory.mkMilnor (partialDeriv 0) f' h)) →
        (∀ (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i),
          τ (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha) =
            brieskornPhamGermResidueTrace a ha) →
        ∀ u v : (H hf).VC, P₀ hf u v =
          (-1 : ℂ) ^ (n * (n + 1) / 2) * (2 * Real.pi * Complex.I) ^ (n + 1) *
            residuePairingOfTrace (k := ℂ) (τ hf)
              (liftDeligneSplitting (H hf).mhs (ψPeriod hf) u)
              (liftDeligneSplitting (H hf).mhs (ψPeriod hf) v)) ∧
      (∀ u v : (H hf).VC,
        (H hf).complexS u (deligneParityInvolution (H hf).mhs v) = cStokes * P₀ hf u v)) ∧
    (∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (hJ : RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
          RingTheory.jacobianIdeal (partialDeriv 0) f)
        (hf_d : IsIsolatedHypersurfaceGerm (scherkProlongationGerm f d))
        (e : VanishingCohomology.Iso (H hf) (H hf_d)),
        ∀ u : (H hf).VC,
          liftDeligneSplitting (H hf_d).mhs (ψPeriod hf_d) (e.toComplexEquiv u) =
            scherkProlongationRelDiffEquiv hJ
              (liftDeligneSplitting (H hf).mhs (ψPeriod hf) u))

/-- **Steenbrink–Varchenko–Saito–Hertling Vanishing Cohomology and Higher-Residue Theorem**
(Sebastiani 1970, *Manuscripta Math.* 2, pp. 301–308; Malgrange 1974, *Ann. Sci. Éc. Norm. Supér.*
7, pp. 405–430 & 1983, *Astérisque* 101–102, pp. 243–267; Steenbrink 1976, *Invent. Math.* 31,
pp. 229–257 & 1977, *Real and Complex Singularities (Oslo 1976)*, Sijthoff & Noordhoff,
pp. 525–563, §4; Pham 1979, *Singularités des systèmes différentiels de Gauss–Manin*, Progress in
Math. 2, Birkhäuser & 1985, *Astérisque* 130, pp. 11–47; Varchenko 1981, *Izv. Akad. Nauk SSSR
Ser. Mat.* 45, pp. 540–591, transl. *Math. USSR-Izv.* 18 (1982), pp. 469–512; Kashiwara 1983,
*Lecture Notes in Math.* 1016, pp. 134–142; K. Saito 1983, *Publ. RIMS* 19, pp. 1231–1264;
Scherk & Steenbrink 1985, *Math. Ann.* 271, pp. 641–665; M. Saito 1989, *Ann. Inst. Fourier* 39,
pp. 27–72, §§2–3; Hertling 1999, *Compositio Math.* 116, pp. 1–37 & 2002, *Frobenius Manifolds
and Moduli Spaces for Singularities*, Cambridge Tracts in Math. 151, Ch. 10): for every `n : ℕ`,
there exists a canonical coupled family `(G, s, H, P₀, ψPeriod, cStokes)` over all isolated
hypersurface singularity germs `f` at `0 ∈ ℂ^{n + 1}` satisfying `SteenbrinkHertlingSpec`. -/
megatheorem steenbrink_hertling_vanishing_cohomology (n : ℕ) :
    ∃ (G : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
        IsIsolatedHypersurfaceGerm f → GaussManinVFiltration f)
      (s : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
        (hf : IsIsolatedHypersurfaceGerm f) (g : ℚ),
        Submodule ℂ (Brieskorn.vGraded (G hf).V g))
      (H : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))},
        IsIsolatedHypersurfaceGerm f → VanishingCohomology.{u} f)
      (P0 : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
        (hf : IsIsolatedHypersurfaceGerm f), LinearMap.BilinForm ℂ (H hf).VC)
      (psiPeriod : ∀ {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
        (hf : IsIsolatedHypersurfaceGerm f) (p q : ℤ),
        (H hf).mhs.deligneSplitting p q →ₗ[ℂ]
          Brieskorn.RelativeDifferentials (k := ℂ) (partialDeriv 0) f)
      (cStokes : ℂ),
      SteenbrinkHertlingSpec.{u} G s H P0 psiPeriod cStokes

section MegatheoremCorollaries

variable {n : ℕ} {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}

private lemma spectralMult_eq_of_equiv (H : VanishingCohomology.{u} f) (G : GaussManinVFiltration f)
    {α : ℚ} (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ)
    (e : G.omegaGradedV (α + (n : ℚ) - (p : ℚ)) ≃ₗ[ℂ]
      Module.End.eigenspace (H.monodromicMHS.hodgeGradedAut p).toLinearMap
        (Hodge.spectralEigenvalue (-α))) :
    H.monodromicMHS.spectralMult ((p : ℚ) - α) =
      Module.finrank ℂ (G.omegaGradedV (α + (n : ℚ) - (p : ℚ))) := by
  have hfl : ⌊(p : ℚ) - α⌋ = p := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  have heig : Hodge.spectralEigenvalue ((p : ℚ) - α) = Hodge.spectralEigenvalue (-α) := by
    rw [show (p : ℚ) - α = -α + (p : ℚ) by ring, Hodge.spectralEigenvalue_add_int]
  rw [H.monodromicMHS.spectralMult_eq_finsum_bidegreeSpectralMult ((p : ℚ) - α), hfl, heig,
    ← H.monodromicMHS.finrank_eigenspace_hodgeGradedAut_eq_finsum p (Hodge.spectralEigenvalue (-α))]
  exact e.finrank_eq.symm

private lemma N_eq_zero_of_eq (H : VanishingCohomology.{u} f)
    (h1 : H.limitingNe.N = 0) (h2 : H.limitingOne.N = 0) : H.N = 0 := by
  rw [VanishingCohomology.N_def, h1, h2]; ext x <;> simp

/-- Canonical Kashiwara–Malgrange `V`-filtration attached to `hf : IsIsolatedHypersurfaceGerm f`. -/
@[megatheorem_corollary] noncomputable def gaussManinVFiltration
    (hf : IsIsolatedHypersurfaceGerm f) : GaussManinVFiltration f :=
  Classical.choose (steenbrink_hertling_vanishing_cohomology.{u} n) hf

/-- Canonical Hertling–Saito good-basis splitting of `gaussManinVFiltration hf`. -/
@[megatheorem_corollary] noncomputable def hertlingGoodSplitting
    (hf : IsIsolatedHypersurfaceGerm f) :
    ∀ γ : ℚ, Submodule ℂ (Brieskorn.vGraded (gaussManinVFiltration.{u} hf).V γ) :=
  Classical.choose (Classical.choose_spec (steenbrink_hertling_vanishing_cohomology.{u} n)) hf

/-- Canonical Steenbrink–Hertling vanishing cohomology attached to `hf`. -/
@[megatheorem_corollary] noncomputable def steenbrinkVanishingCohomology
    (hf : IsIsolatedHypersurfaceGerm f) : VanishingCohomology.{u} f :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (steenbrink_hertling_vanishing_cohomology.{u} n))) hf

/-- K. Saito's lowest-order opposite-phase oscillatory residue pairing `P₀` on `H.VC`. -/
@[megatheorem_corollary] noncomputable def higherResidueZeroPairing
    (hf : IsIsolatedHypersurfaceGerm f) :
    LinearMap.BilinForm ℂ (steenbrinkVanishingCohomology.{u} hf).VC :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (steenbrink_hertling_vanishing_cohomology.{u} n)))) hf

/-- Hertling good-basis period lift `I^{p, q} →ₗ[ℂ] Ω_f` on Deligne bigrading pieces. -/
@[megatheorem_corollary] noncomputable def hertlingPeriodLift (hf : IsIsolatedHypersurfaceGerm f) :
    ∀ p q : ℤ, (steenbrinkVanishingCohomology.{u} hf).mhs.deligneSplitting p q →ₗ[ℂ]
      Brieskorn.RelativeDifferentials (k := ℂ) (partialDeriv 0) f :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (steenbrink_hertling_vanishing_cohomology.{u} n))))) hf

/-- Nonzero Stokes proportionality scalar `cStokes` comparing `S_ℂ` and `P₀`. -/
@[megatheorem_corollary] noncomputable def hertlingStokesConst
    (_hf : IsIsolatedHypersurfaceGerm f) : ℂ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec
      (steenbrink_hertling_vanishing_cohomology.{u} n))))))

/-- The canonical family `(gaussManinVFiltration, hertlingGoodSplitting,
steenbrinkVanishingCohomology, higherResidueZeroPairing, hertlingPeriodLift, cStokes)` satisfies
`SteenbrinkHertlingSpec`. -/
@[megatheorem_corollary] theorem steenbrink_hertling_family_spec (n : ℕ) :
    SteenbrinkHertlingSpec.{u}
      (fun {_} hf ↦ gaussManinVFiltration.{u} (n := n) hf)
      (fun {_} hf ↦ hertlingGoodSplitting.{u} (n := n) hf)
      (fun {_} hf ↦ steenbrinkVanishingCohomology.{u} (n := n) hf)
      (fun {_} hf ↦ higherResidueZeroPairing.{u} (n := n) hf)
      (fun {_} hf ↦ hertlingPeriodLift.{u} (n := n) hf)
      (Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec
          (steenbrink_hertling_vanishing_cohomology.{u} n))))))) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (Classical.choose_spec
      (steenbrink_hertling_vanishing_cohomology.{u} n))))))

/-- `hertlingGoodSplitting hf` splits `F_0(C_γ) = s(γ) ⊕ F_{-1}(C_γ)`. -/
@[megatheorem_corollary] theorem isVFiltrationSplitting_hertlingGoodSplitting
    (hf : IsIsolatedHypersurfaceGerm f) : Brieskorn.IsVFiltrationSplitting
      (gaussManinVFiltration.{u} hf).V (LinearMap.range
        (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
      (hertlingGoodSplitting.{u} hf) :=
  ((steenbrink_hertling_family_spec.{u} n).2 hf).1

/-- Coupled Varchenko–Saito–Hertling isomorphism `ι : C_α ≃ₗ[ℂ] E_α` intertwining
`inducedLatticeFiltration ↔ F`, `oppositeFiltration (hertlingGoodSplitting hf) ↔
pearlsteinOppositeFiltration`, `vGradedEuler - α • id ↔ (-2πi)⁻¹ • NComplex`,
`gradedMulF ↔ (-2πi)⁻¹ • hodgeGradedNilpotentMap`, and `hertlingPeriodLift` with
`varchenkoGradedEquiv`. -/
@[megatheorem_corollary] theorem exists_varchenko_pearlstein_coupling
    (hf : IsIsolatedHypersurfaceGerm f) :
    ∃ (ι : ∀ (α : ℚ), -1 < α → α ≤ 0 →
        Brieskorn.vGraded (gaussManinVFiltration.{u} hf).V α ≃ₗ[ℂ]
          (steenbrinkVanishingCohomology.{u} hf).monodromyEigenspace α)
      (hF : ∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ),
        (Brieskorn.inducedLatticeFiltration (gaussManinVFiltration.{u} hf).V
          (LinearMap.range
            (Brieskorn.microlocalBrieskornToGaussManin (k := ℂ) (partialDeriv 0) f))
          α ((n : ℤ) - p)).map (ι α hα₁ hα₂).toLinearMap =
        ((steenbrinkVanishingCohomology.{u} hf).mhs.F p).submoduleOf
          ((steenbrinkVanishingCohomology.{u} hf).monodromyEigenspace α)),
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ),
        (Brieskorn.oppositeFiltration (hertlingGoodSplitting.{u} hf) α ((n : ℤ) - p)).map
          (ι α hα₁ hα₂).toLinearMap =
          ((steenbrinkVanishingCohomology.{u} hf).mhs.pearlsteinOppositeFiltration
            (p - 1)).submoduleOf
            ((steenbrinkVanishingCohomology.{u} hf).monodromyEigenspace α)) ∧
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0)
        (x : Brieskorn.vGraded (gaussManinVFiltration.{u} hf).V α),
        (ι α hα₁ hα₂ (((vGradedEuler (k := ℂ) (gaussManinVFiltration.{u} hf).V
          (gaussManinVFiltration.{u} hf).map_tauConnection_le
          (gaussManinVFiltration.{u} hf).map_tauConnection_gt_le α - (α : ℂ) • LinearMap.id :
            Module.End ℂ (Brieskorn.vGraded (gaussManinVFiltration.{u} hf).V α)) x))).1 =
          ((-2 * Real.pi * Complex.I)⁻¹ : ℂ) •
            (steenbrinkVanishingCohomology.{u} hf).NComplex (ι α hα₁ hα₂ x).1) ∧
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ)
        (x : (gaussManinVFiltration.{u} hf).omegaGradedV (α + (n : ℚ) - (p : ℚ))),
        (varchenkoGradedEquiv (gaussManinVFiltration.{u} hf) (steenbrinkVanishingCohomology.{u} hf)
          α (p - 1) (ι α hα₁ hα₂) (hF α hα₁ hα₂)
          (((gaussManinVFiltration.{u} hf).omegaGradedVEquivOfEq (by push_cast; ring))
            ((gaussManinVFiltration.{u} hf).gradedMulF (α + (n : ℚ) - (p : ℚ)) x))).1 =
          ((-2 * Real.pi * Complex.I)⁻¹ : ℂ) •
            (steenbrinkVanishingCohomology.{u} hf).hodgeGradedNilpotentMap p
              (varchenkoGradedEquiv (gaussManinVFiltration.{u} hf)
                (steenbrinkVanishingCohomology.{u} hf) α p (ι α hα₁ hα₂) (hF α hα₁ hα₂) x).1) ∧
      (∀ (α : ℚ) (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p q : ℤ)
        (x : (steenbrinkVanishingCohomology.{u} hf).mhs.deligneSplitting p q),
        x ∈ Module.End.eigenspace
          ((steenbrinkVanishingCohomology.{u} hf).monodromicMHS.deligneSplittingAut p q).toLinearMap
          (Hodge.spectralEigenvalue (-α)) →
        ∃ hmem : hertlingPeriodLift.{u} hf p q x ∈
            (gaussManinVFiltration.{u} hf).omegaVFiltration (α + (n : ℚ) - (p : ℚ)),
          (varchenkoGradedEquiv (gaussManinVFiltration.{u} hf)
            (steenbrinkVanishingCohomology.{u} hf) α p (ι α hα₁ hα₂) (hF α hα₁ hα₂)
            (Submodule.Quotient.mk ⟨hertlingPeriodLift.{u} hf p q x, hmem⟩)).1 =
            Submodule.Quotient.mk
              ⟨x.1, (steenbrinkVanishingCohomology.{u} hf).mhs.deligneSplitting_le_F p q x.2⟩) :=
  ((steenbrink_hertling_family_spec.{u} n).2 hf).2.1

/-- Canonical Hertling good-basis period isomorphism `Φ : H.VC ≃ₗ[ℂ] Ω_f`. -/
@[megatheorem_corollary] noncomputable def hertlingPeriodEquiv (hf : IsIsolatedHypersurfaceGerm f) :
    (steenbrinkVanishingCohomology.{u} hf).VC ≃ₗ[ℂ]
      Brieskorn.RelativeDifferentials (partialDeriv 0) f :=
  LinearEquiv.ofBijective
    (liftDeligneSplitting (steenbrinkVanishingCohomology.{u} hf).mhs (hertlingPeriodLift.{u} hf))
    ((steenbrink_hertling_family_spec.{u} n).2 hf).2.2.2.1

/-- Evaluation of `hertlingPeriodEquiv` on `u ∈ I^{p, q}`. -/
@[megatheorem_corollary] theorem hertlingPeriodEquiv_of_mem (hf : IsIsolatedHypersurfaceGerm f)
    {p q : ℤ} {u : (steenbrinkVanishingCohomology.{u} hf).VC}
    (hu : u ∈ (steenbrinkVanishingCohomology.{u} hf).mhs.deligneSplitting p q) :
    hertlingPeriodEquiv.{u} hf u = hertlingPeriodLift.{u} hf p q ⟨u, hu⟩ :=
  liftDeligneSplitting_of_mem _ _ hu

/-- Spectral multiplicity identity `m_{p - α}(H) = dim_ℂ Gr_V^{α + n - p} Ω_f` for `α ∈ (-1, 0]`. -/
@[megatheorem_corollary] theorem steenbrinkVanishingCohomology_spectralMult_eq
    (hf : IsIsolatedHypersurfaceGerm f) {α : ℚ} (hα₁ : -1 < α) (hα₂ : α ≤ 0) (p : ℤ) :
    (steenbrinkVanishingCohomology.{u} hf).monodromicMHS.spectralMult ((p : ℚ) - α) =
      Module.finrank ℂ
        ((gaussManinVFiltration.{u} hf).omegaGradedV (α + (n : ℚ) - (p : ℚ))) := by
  obtain ⟨ι, hF, _⟩ := ((steenbrink_hertling_family_spec.{u} n).2 hf).2.1
  exact spectralMult_eq_of_equiv (steenbrinkVanishingCohomology.{u} hf)
    (gaussManinVFiltration.{u} hf) hα₁ hα₂ p
    (varchenkoGradedEquiv (gaussManinVFiltration.{u} hf)
      (steenbrinkVanishingCohomology.{u} hf) α p (ι α hα₁ hα₂) (hF α hα₁ hα₂))

/-- Brieskorn–Pham Hodge spectrum formula for `steenbrinkVanishingCohomology`. -/
@[megatheorem_corollary] theorem steenbrinkVanishingCohomology_brieskornPham_hodgeSpectrum
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i) :
    (steenbrinkVanishingCohomology.{u}
        (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha)).monodromicMHS.hodgeSpectrum =
      ∑ m : (∀ i : Fin (n + 1), Fin (a i - 1)), AddMonoidAlgebra.single
        ((n : ℚ) + 1 - ∑ i : Fin (n + 1), ((m i : ℚ) + 1) / (a i : ℚ)) 1 :=
  (((steenbrink_hertling_family_spec.{u} n).2
    (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha)).2.2.1 a ha rfl).2.2

/-- Brieskorn–Pham semisimplicity (`N = 0`) of `steenbrinkVanishingCohomology`. -/
@[megatheorem_corollary] theorem steenbrinkVanishingCohomology_brieskornPham_N_eq_zero
    (a : Fin (n + 1) → ℕ) (ha : ∀ i, 2 ≤ a i) :
    (steenbrinkVanishingCohomology.{u} (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha)).N = 0 :=
  let h := ((steenbrink_hertling_family_spec.{u} n).2
    (isIsolatedHypersurfaceGerm_brieskornPhamGerm a ha)).2.2.1 a ha rfl
  N_eq_zero_of_eq _ h.1 h.2.1

/-- `V`-filtration compatibility of `hertlingPeriodLift` on `M_s`-eigenspaces of `I^{p, q}`. -/
@[megatheorem_corollary] theorem hertlingPeriodLift_mem_omegaVFiltration
    (hf : IsIsolatedHypersurfaceGerm f) {α : ℚ} (hα₁ : -1 < α) (hα₂ : α ≤ 0)
    (p q : ℤ) (x : (steenbrinkVanishingCohomology.{u} hf).mhs.deligneSplitting p q)
    (hx : x ∈ Module.End.eigenspace ((steenbrinkVanishingCohomology.{u}
      hf).monodromicMHS.deligneSplittingAut p q).toLinearMap (Hodge.spectralEigenvalue (-α))) :
    hertlingPeriodLift.{u} hf p q x ∈ (gaussManinVFiltration.{u} hf).omegaVFiltration
      (α + (n : ℚ) - (p : ℚ)) := by
  obtain ⟨ι, hF, _, _, _, hψ⟩ := ((steenbrink_hertling_family_spec.{u} n).2 hf).2.1
  exact (hψ α hα₁ hα₂ p q x hx).1

/-- Nonvanishing of `hertlingStokesConst`. -/
@[megatheorem_corollary] theorem hertlingStokesConst_ne_zero (hf : IsIsolatedHypersurfaceGerm f) :
    hertlingStokesConst.{u} hf ≠ 0 :=
  (steenbrink_hertling_family_spec.{u} n).1

/-- **Saito–Pham stationary-phase residue formula** for `higherResidueZeroPairing`. -/
@[megatheorem_corollary] theorem higherResidueZeroPairing_eq_grothendieckResiduePairing
    (hf : IsIsolatedHypersurfaceGerm f) (u v : (steenbrinkVanishingCohomology.{u} hf).VC) :
    higherResidueZeroPairing.{u} hf u v =
      (-1 : ℂ) ^ (n * (n + 1) / 2) * (2 * Real.pi * Complex.I) ^ (n + 1) *
        grothendieckResiduePairing hf (hertlingPeriodEquiv.{u} hf u)
          (hertlingPeriodEquiv.{u} hf v) := by
  rw [grothendieckResiduePairing_def]
  exact ((steenbrink_hertling_family_spec.{u} n).2 hf).2.2.2.2.1.1
    (fun {_} hg ↦ grothendieckResidueTrace hg)
    (fun hf' hg A hA h ↦ grothendieckResidueTrace_transformation hf' hg A hA h)
    (fun a ha ↦ grothendieckResidueTrace_brieskornPhamGerm a ha) u v

/-- Symmetry of K. Saito's leading higher-residue pairing `higherResidueZeroPairing hf`. -/
@[megatheorem_corollary] theorem isSymm_higherResidueZeroPairing
    (hf : IsIsolatedHypersurfaceGerm f) : (higherResidueZeroPairing.{u} hf).IsSymm where
  eq u v := by
    rw [higherResidueZeroPairing_eq_grothendieckResiduePairing,
      higherResidueZeroPairing_eq_grothendieckResiduePairing,
      (isSymm_grothendieckResiduePairing hf).eq]

/-- **Hertling polarization–higher-residue comparison**: for every isolated hypersurface germ `f`,
`S_ℂ(u, C̃ v) = cStokes * P₀(u, v)` on `(steenbrinkVanishingCohomology hf).VC`. -/
@[megatheorem_corollary] theorem steenbrink_hertling_complexS_eq_higherResidueZeroPairing
    (hf : IsIsolatedHypersurfaceGerm f) (u v : (steenbrinkVanishingCohomology.{u} hf).VC) :
    (steenbrinkVanishingCohomology.{u} hf).complexS u
        (deligneParityInvolution (steenbrinkVanishingCohomology.{u} hf).mhs v) =
      hertlingStokesConst.{u} hf * higherResidueZeroPairing.{u} hf u v :=
  ((steenbrink_hertling_family_spec.{u} n).2 hf).2.2.2.2.1.2 u v

/-- **Scherk–Steenbrink compactification isomorphism and Hertling comparison**: for sufficiently
large `d ≥ d₀`, `f` embeds into `f_d = f + ∑_{i=0}^n z_i^d` with a full vanishing cohomology
isomorphism `e : VanishingCohomology.Iso (H hf) (H hf_d)` (preserving integral/rational lattices,
`W_ℚ`, `F`, `I^{p, q}`, `M_s`, `N`, `S`, `S_ℂ`, and `intersectionForm`), intertwining the period
isomorphisms along `scherkProlongationRelDiffEquiv hJ`, preserving `P₀`, and satisfying
`S_{d,ℂ}(u, C̃_d v) = cStokes * P₀_d(u, v)` on `H hf_d`. -/
@[megatheorem_corollary] theorem exists_scherkProlongation_compactification
    (hf : IsIsolatedHypersurfaceGerm f) :
    let H := steenbrinkVanishingCohomology.{u} hf
    ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      ∃ (hJ : RingTheory.jacobianIdeal (partialDeriv 0) (scherkProlongationGerm f d) =
          RingTheory.jacobianIdeal (partialDeriv 0) f)
        (hf_d : IsIsolatedHypersurfaceGerm (scherkProlongationGerm f d))
        (e : VanishingCohomology.Iso H (steenbrinkVanishingCohomology.{u} hf_d)),
        (∀ u : H.VC, hertlingPeriodEquiv.{u} hf_d (e.toComplexEquiv u) =
          scherkProlongationRelDiffEquiv hJ (hertlingPeriodEquiv.{u} hf u)) ∧
        (∀ u v : H.VC, higherResidueZeroPairing.{u} hf_d (e.toComplexEquiv u) (e.toComplexEquiv v) =
          higherResidueZeroPairing.{u} hf u v) ∧
        (∀ u v : (steenbrinkVanishingCohomology.{u} hf_d).VC,
          (steenbrinkVanishingCohomology.{u} hf_d).complexS u
            (deligneParityInvolution (steenbrinkVanishingCohomology.{u} hf_d).mhs v) =
          hertlingStokesConst.{u} hf * higherResidueZeroPairing.{u} hf_d u v) := by
  intro H
  obtain ⟨d₁, hd₁, hcomp⟩ := ((steenbrink_hertling_family_spec.{u} n).2 hf).2.2.2.2.2
  obtain ⟨d₂, _, hres⟩ := exists_scherkProlongation_grothendieckResiduePairing_eq hf
  refine ⟨max d₁ d₂, le_trans hd₁ (le_max_left _ _), fun d hd ↦ ?_⟩
  obtain ⟨hJ, hf_d, e, hphi⟩ := hcomp d (le_trans (le_max_left _ _) hd)
  obtain ⟨hJ', hf_d', hpair⟩ := hres d (le_trans (le_max_right _ _) hd)
  have hphi' : ∀ u : H.VC, hertlingPeriodEquiv.{u} hf_d (e.toComplexEquiv u) =
      scherkProlongationRelDiffEquiv hJ (hertlingPeriodEquiv.{u} hf u) := hphi
  refine ⟨hJ, hf_d, e, hphi', fun u v ↦ ?_, fun u v ↦
    steenbrink_hertling_complexS_eq_higherResidueZeroPairing.{u} hf_d u v⟩
  rw [higherResidueZeroPairing_eq_grothendieckResiduePairing.{u} hf_d,
    higherResidueZeroPairing_eq_grothendieckResiduePairing.{u} hf, hphi' u, hphi' v]
  congr 1
  exact hpair (hertlingPeriodEquiv.{u} hf u) (hertlingPeriodEquiv.{u} hf v)

end MegatheoremCorollaries

end SteenbrinkHertling

/-! ### 5. Base Cases and Sharpness Witnesses Under Standard Lean Axioms -/

section BaseCasesAndSharpness

/-- **Base Case 1 (Smooth Germ Vanishing under standard Lean axioms)**: if `f` has a nonvanishing
partial derivative at `0 ∈ ℂ^{n + 1}`, then `milnorNumber (partialDeriv 0) f = 0`,
`RelativeDifferentials (partialDeriv 0) f` is `Subsingleton`, and `¬ IsIsolatedHypersurfaceGerm f`.
-/
theorem smooth_germ_vanishing_base_case {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hsmooth : ∃ i : Fin (n + 1), eval 0 (partialDeriv 0 i f) ≠ 0) :
    RingTheory.milnorNumber (partialDeriv 0) f = 0 ∧
      Subsingleton (Brieskorn.RelativeDifferentials (partialDeriv 0) f) ∧
      ¬ IsIsolatedHypersurfaceGerm f := by
  obtain ⟨_, hμ0⟩ := milnorNumber_eq_zero_of_eval_partialDeriv_ne_zero hsmooth
  refine ⟨hμ0, (Brieskorn.relativeDifferentialsEquivMilnor (k := ℂ) (partialDeriv 0)
    f).toEquiv.subsingleton, fun hf ↦ ?_⟩
  obtain ⟨i, hi⟩ := hsmooth; exact hi (((isIsolatedHypersurfaceGerm_def f).mp hf).2.1 i)

/-- **Base Case 2c (Morse Quadric Local Residue Pairing under standard Lean axioms)**: on the
standard `A₁` quadric `∑_{i=0}^n z_i²`, the residue pairing induced by
`brieskornPhamGermResidueTrace` evaluates on `[g₁ dz]` and `[g₂ dz]` to `2^{-(n + 1)} g₁(0) g₂(0)`.
-/
theorem morseQuadric_residuePairing_mk_volForm (n : ℕ)
    (g₁ g₂ : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    residuePairingOfTrace (k := ℂ) (brieskornPhamGermResidueTrace (n := n) (fun _ ↦ 2)
        (fun _ ↦ le_rfl)) (Brieskorn.mkRelativeDifferentials (partialDeriv 0)
        (brieskornPhamGerm (fun _ : Fin (n + 1) ↦ 2)) (g₁ • Brieskorn.volForm))
      (Brieskorn.mkRelativeDifferentials (partialDeriv 0) (brieskornPhamGerm
        (fun _ : Fin (n + 1) ↦ 2)) (g₂ • Brieskorn.volForm)) =
      ((2 : ℂ) ^ (n + 1))⁻¹ * (eval 0 g₁ * eval 0 g₂) := by
  rw [residuePairingOfTrace_mk_volForm (k := ℂ),
    ← morseResidueTrace_eq_brieskornPhamGermResidueTrace n, morseResidueTrace_mkMilnor, map_mul]
  congr 1; set a : Fin (n + 1) → ℕ := fun _ ↦ 2 with ha_def
  have hH_diag : TauCeti.hessian (partialDeriv 0) (brieskornPhamGerm a) = Matrix.diagonal
      fun _ : Fin (n + 1) ↦ (2 : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [TauCeti.hessian_apply, partialDeriv_brieskornPhamGerm, ha_def]; dsimp only
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat, ← Algebra.smul_def,
      Derivation.map_smul, partialDeriv_euclideanCoord, Matrix.diagonal_apply]
    split_ifs with hij <;> simp [Algebra.smul_def, map_ofNat]
  rw [hH_diag, Matrix.det_diagonal, map_prod]; simp [map_ofNat]

/-- **Sharpness Witness 3 (Non-Isolated Coordinate Square `z₀²` in 2 Variables under standard Lean
axioms)**: `f(z₀, z₁) = z₀²` vanishes with all first partial derivatives at `0 ∈ ℂ²`, yet fails
`IsIsolatedHypersurfaceGerm` (`milnorNumber = ⊤`) and has infinite-dimensional `Ω_f`. -/
theorem nonIsolated_coord_sq_sharpness :
    let f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin 2)) :=
      euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 0 ^ 2
    eval 0 f = 0 ∧ (∀ i : Fin 2, eval 0 (partialDeriv 0 i f) = 0) ∧
      RingTheory.milnorNumber (partialDeriv 0) f = ⊤ ∧ ¬ IsIsolatedHypersurfaceGerm f ∧
      ¬ FiniteDimensional ℂ (Brieskorn.RelativeDifferentials (partialDeriv 0) f) := by
  intro f; obtain ⟨hnotFD_M, hμ_top⟩ := milnorNumber_euclideanCoord_sq_eq_top
  have hev0_z0 : eval 0 (euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 0) = 0 :=
    mem_maximalIdeal_iff.mp (euclideanCoord_mem_maximalIdeal 0 0)
  have hev0_df : ∀ i : Fin 2, eval 0 (partialDeriv 0 i f) = 0 := fun i ↦ by
    dsimp only [f]; rw [Derivation.leibniz_pow, pow_one, nsmul_eq_mul, smul_eq_mul]
    by_cases hi : i = 0 <;> simp [hi, hev0_z0]
  exact ⟨by simp [f, hev0_z0], hev0_df, hμ_top, fun hf ↦ lt_irrefl ⊤
      (hμ_top ▸ hf.milnorNumber_lt_top), fun _ ↦ hnotFD_M <|
    Module.Finite.equiv (Brieskorn.relativeDifferentialsEquivMilnor (k := ℂ) (partialDeriv 0) f)⟩

end BaseCasesAndSharpness

end SingularityTheory
