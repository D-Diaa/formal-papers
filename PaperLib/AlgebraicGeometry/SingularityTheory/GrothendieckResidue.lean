/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import PaperLib.AlgebraicGeometry.SingularityTheory.BrieskornLattice
public import PaperLib.AlgebraicGeometry.SingularityTheory.MilnorAlgebra
public import PaperLib.Analysis.Analytic.Complexification
public import PaperLib.RingTheory.Gorenstein.CanonicalModuleExistence
public import PaperLib.RingTheory.Gorenstein.TracePairing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.RingTheory.LocalRing.Hessian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Algebra
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Analytic Hypersurface Germs, Relative Differentials, and Grothendieck Residue Traces

Building on `TauCeti.analyticGerms`, `TauCeti.hessian`, `RingTheory.MilnorAlgebra`,
`Brieskorn.BrieskornHDoublePrime`, `IsLocalRing.IsGorensteinArtin`, and
`Algebra.IsGorensteinTrace`, this module develops the local analytic and Gorenstein-trace
foundations of isolated complex hypersurface singularities:

1. **Directional and coordinate partial derivations on analytic germ rings**:
   `TauCeti.analyticGerms.directionalDeriv`, `TauCeti.analyticGerms.partialDeriv`, and
   `TauCeti.analyticGerms.euclideanCoord` over any `[RCLike 𝕜]` field, proving commutativity of
   partial derivations (`partialDeriv_comm`) via symmetry of the second Fréchet derivative,
   coordinate generation of the maximal ideal, and the partial-derivative jet criterion for `𝔪²`.
2. **Socle non-vanishing characterization and existence of Gorenstein traces**:
   over any field `k`, a linear functional on a finite-dimensional Artinian Gorenstein local
   `k`-algebra with residue degree `1` is a `GorensteinTrace` if and only if it does not vanish
   identically on the socle (`IsLocalRing.isGorensteinTrace_iff_exists_socle_ne_zero`), yielding
   existence of Gorenstein traces (`IsLocalRing.IsGorensteinArtin.exists_isGorensteinTrace`).
3. **Isolated hypersurface singularity germs (`SingularityTheory.IsIsolatedHypersurfaceGerm`)**:
   regular-sequence property of `(∂₀f, …, ∂ₙf)` in `analyticGerms ℂ 0`, finite-dimensionality,
   positive `ℂ`-dimension, local Artinian Gorenstein structure, and Gorenstein-trace existence for
   the analytic Milnor algebra, alongside smooth-germ and non-isolated (`z₀²`) witnesses.
4. **Module of relative differentials (`Brieskorn.RelativeDifferentials`) and explicit
   Brieskorn–Pham and Morse Grothendieck residue traces**:
   `Ω_f = Ω^{n + 1} ⧸ (df ∧ Ωⁿ)` with `O`-linear isomorphism to `O ⧸ J(f)`, `k`-linear isomorphism
   to `MilnorAlgebra`, and `k[X]`-linear identification with `H''(f) ⧸ H'(f)`, plus explicit
   `GorensteinTrace` constructions for Brieskorn–Pham polynomials, formal power series, and analytic
   germs, and for nondegenerate Morse singularities.

## Main declarations

- `TauCeti.analyticGerms.directionalDeriv`, `TauCeti.analyticGerms.partialDeriv`,
  `TauCeti.analyticGerms.euclideanCoord`, `TauCeti.analyticGerms.partialDeriv_comm`,
  `TauCeti.analyticGerms.mem_maximalIdeal_sq_iff_eval_partialDeriv`.
- `IsLocalRing.isGorensteinTrace_iff_exists_socle_ne_zero`,
  `IsLocalRing.IsGorensteinArtin.exists_isGorensteinTrace`.
- `SingularityTheory.IsFiniteMilnorGerm`, `SingularityTheory.IsIsolatedHypersurfaceGerm`,
  `SingularityTheory.IsIsolatedHypersurfaceGerm.isRegular_partialDeriv`,
  `SingularityTheory.IsIsolatedHypersurfaceGerm.isGorensteinArtin_milnorAlgebra`,
  `SingularityTheory.IsIsolatedHypersurfaceGerm.exists_isGorensteinTrace`.
- `Brieskorn.RelativeDifferentials`, `Brieskorn.mkRelativeDifferentials`,
  `Brieskorn.relativeDifferentialsEquivQuot`, `Brieskorn.relativeDifferentialsEquivMilnor`,
  `Brieskorn.brieskornQuotEquivRelativeDifferentials`.
- `MvPolynomial.brieskornPhamResidueTrace`, `MvPowerSeries.brieskornPhamResidueTrace`,
  `SingularityTheory.brieskornPhamGerm`, `SingularityTheory.brieskornPhamGermMilnorAlgEquiv`,
  `SingularityTheory.brieskornPhamGermMilnorBasis`,
  `SingularityTheory.brieskornPhamGermResidueTrace`,
  `SingularityTheory.morseMilnorAlgEquiv`, `SingularityTheory.morseResidueTrace`.
-/
public section
open Filter Finset Set Topology
open scoped BigOperators Brieskorn Polynomial

/-! ### 1. Directional and Coordinate Partial Derivations on Analytic Germs -/
namespace TauCeti.analyticGerms
section ResidueFinite
variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- The residue field of `analyticGerms 𝕜 a` is finite-dimensional (of rank `1`) over `𝕜`. -/
scoped instance instModuleFiniteResidueField (a : E) :
    Module.Finite 𝕜 (IsLocalRing.ResidueField (analyticGerms 𝕜 a)) :=
  Module.Finite.equiv (residueFieldAlgEquiv a).symm.toLinearEquiv
end ResidueFinite
section DirectionalAndPartialDeriv
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
/-- Analyticity of a directional Fréchet derivative `z ↦ fderiv 𝕜 f z v` of an analytic function. -/
theorem analyticAt_fderiv_apply {a : E} {f : E → 𝕜} (hf : AnalyticAt 𝕜 f a) (v : E) :
    AnalyticAt 𝕜 (fun z ↦ fderiv 𝕜 f z v) a :=
  ((ContinuousLinearMap.apply 𝕜 𝕜 v).analyticAt _).comp hf.fderiv
private noncomputable def directionalDerivFun (a v : E) (φ : analyticGerms 𝕜 a) :
    analyticGerms 𝕜 a :=
  ⟨φ.1.liftOn (fun f ↦ ((fun z ↦ fderiv 𝕜 f z v : E → 𝕜) : Germ (𝓝 a) 𝕜))
      (fun _ _ h ↦ Germ.coe_eq.2 ((h.fderiv (𝕜 := 𝕜)).fun_comp fun L ↦ L v)),
    by
      obtain ⟨f, hf, hφ⟩ := mem_analyticGerms_iff.1 φ.2
      rw [← hφ]; exact coe_mem_analyticGerms.2 (analyticAt_fderiv_apply hf v)⟩
private lemma directionalDerivFun_ofAnalyticAt {a : E} (v : E) (f : E → 𝕜)
    (hf : AnalyticAt 𝕜 f a) :
    directionalDerivFun a v (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z ↦ fderiv 𝕜 f z v) (analyticAt_fderiv_apply hf v) :=
  Subtype.ext <| (congrArg
    (fun g : Germ (𝓝 a) 𝕜 ↦
      g.liftOn (fun f ↦ ((fun z ↦ fderiv 𝕜 f z v : E → 𝕜) : Germ (𝓝 a) 𝕜))
        fun _ _ h ↦ Germ.coe_eq.2 ((h.fderiv (𝕜 := 𝕜)).fun_comp fun L ↦ L v))
    (coe_ofAnalyticAt f hf)).trans (coe_ofAnalyticAt _ _).symm
/-- Directional `𝕜`-derivation on `analyticGerms 𝕜 a` along `v ∈ E`, sending the germ of `f` at `a`
to the germ of `z ↦ fderiv 𝕜 f z v`. -/
noncomputable def directionalDeriv (a : E) (v : E) :
    Derivation 𝕜 (analyticGerms 𝕜 a) (analyticGerms 𝕜 a) where
  toFun := directionalDerivFun a v
  map_add' φ ψ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_add, directionalDerivFun_ofAnalyticAt, directionalDerivFun_ofAnalyticAt,
      directionalDerivFun_ofAnalyticAt, ← ofAnalyticAt_add]
    refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    simp [fderiv_add hfz.differentiableAt hgz.differentiableAt]
  map_smul' c φ := by
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
    rw [← ofAnalyticAt_smul, RingHom.id_apply, directionalDerivFun_ofAnalyticAt,
      directionalDerivFun_ofAnalyticAt, ← ofAnalyticAt_smul]
    refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt] with z hfz
    simp [fderiv_const_smul hfz.differentiableAt c]
  map_one_eq_zero' := by
    change directionalDerivFun a v 1 = 0
    rw [← map_one (algebraMap 𝕜 (analyticGerms 𝕜 a)), algebraMap_apply,
      directionalDerivFun_ofAnalyticAt, ← map_zero (algebraMap 𝕜 (analyticGerms 𝕜 a)),
      algebraMap_apply]
    exact ofAnalyticAt_congr (.of_forall fun _ ↦ by simp)
  leibniz' φ ψ := by
    change directionalDerivFun a v (φ * ψ) =
      φ • directionalDerivFun a v ψ + ψ • directionalDerivFun a v φ
    obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ; obtain ⟨g, hg, rfl⟩ := exists_ofAnalyticAt ψ
    rw [← ofAnalyticAt_mul, directionalDerivFun_ofAnalyticAt, directionalDerivFun_ofAnalyticAt,
      directionalDerivFun_ofAnalyticAt, smul_eq_mul, smul_eq_mul, ← ofAnalyticAt_mul,
      ← ofAnalyticAt_mul, ← ofAnalyticAt_add]
    refine ofAnalyticAt_congr ?_
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfz hgz
    change fderiv 𝕜 (f * g) z v = f z * fderiv 𝕜 g z v + g z * fderiv 𝕜 f z v
    rw [fderiv_mul hfz.differentiableAt hgz.differentiableAt]; simp [smul_eq_mul]
/-- Unfolding formula for `directionalDeriv` on underlying filter germs. -/
theorem directionalDeriv_def (a : E) (v : E) (φ : analyticGerms 𝕜 a) :
    (directionalDeriv a v φ : Germ (𝓝 a) 𝕜) =
      φ.1.liftOn (fun f ↦ ((fun z ↦ fderiv 𝕜 f z v : E → 𝕜) : Germ (𝓝 a) 𝕜))
        (fun _ _ h ↦ Germ.coe_eq.2 ((h.fderiv (𝕜 := 𝕜)).fun_comp fun L ↦ L v)) := by rfl
@[simp, grind =] theorem directionalDeriv_ofAnalyticAt {a : E} (v : E) (f : E → 𝕜)
    (hf : AnalyticAt 𝕜 f a) :
    directionalDeriv a v (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z ↦ fderiv 𝕜 f z v) (analyticAt_fderiv_apply hf v) :=
  directionalDerivFun_ofAnalyticAt v f hf
@[simp, grind =] theorem eval_directionalDeriv (a : E) (v : E) (φ : analyticGerms 𝕜 a) :
    eval a (directionalDeriv a v φ) = germFDeriv a φ v := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [directionalDeriv_ofAnalyticAt, eval_ofAnalyticAt, germFDeriv_ofAnalyticAt]
/-- Directional derivative of a centered linear coordinate germ `coordGerm a ℓ`. -/
@[simp, grind =] theorem directionalDeriv_coordGerm (a : E) (v : E) (ℓ : StrongDual 𝕜 E) :
    directionalDeriv a v (coordGerm a ℓ) = algebraMap 𝕜 (analyticGerms 𝕜 a) (ℓ v) := by
  rw [coordGerm_def, directionalDeriv_ofAnalyticAt, algebraMap_apply]
  refine ofAnalyticAt_congr (.of_forall fun z ↦ ?_)
  have hd : HasFDerivAt (fun x ↦ ℓ (x - a)) ℓ z :=
    ℓ.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const a)
  dsimp only; rw [hd.fderiv]
/-- Directional derivations on `analyticGerms 𝕜 a` commute by symmetry of the second Fréchet
derivative on analytic functions. -/
theorem directionalDeriv_comm (a : E) (v w : E) (φ : analyticGerms 𝕜 a) :
    directionalDeriv a v (directionalDeriv a w φ) =
      directionalDeriv a w (directionalDeriv a v φ) := by
  obtain ⟨f, hf, rfl⟩ := exists_ofAnalyticAt φ
  rw [directionalDeriv_ofAnalyticAt, directionalDeriv_ofAnalyticAt,
    directionalDeriv_ofAnalyticAt, directionalDeriv_ofAnalyticAt]
  refine ofAnalyticAt_congr ?_
  filter_upwards [hf.eventually_analyticAt] with z hfz
  have hcd : ContDiffAt 𝕜 2 f z := hfz.contDiffAt.of_le le_top
  have hdiff : DifferentiableAt 𝕜 (fderiv 𝕜 f) z :=
    (hcd.fderiv_right le_rfl).differentiableAt one_ne_zero
  let Lw : (E →L[𝕜] 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.apply 𝕜 𝕜 w
  let Lv : (E →L[𝕜] 𝕜) →L[𝕜] 𝕜 := ContinuousLinearMap.apply 𝕜 𝕜 v
  have hw : fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y w) z v = fderiv 𝕜 (fderiv 𝕜 f) z v w := by
    change fderiv 𝕜 (Lw ∘ fderiv 𝕜 f) z v = _
    rw [(Lw.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]; rfl
  have hv : fderiv 𝕜 (fun y ↦ fderiv 𝕜 f y v) z w = fderiv 𝕜 (fderiv 𝕜 f) z w v := by
    change fderiv 𝕜 (Lv ∘ fderiv 𝕜 f) z w = _
    rw [(Lv.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv]; rfl
  rw [hw, hv, (hcd.isSymmSndFDerivAt (by simp : minSmoothness 𝕜 2 ≤ 2)).eq v w]
end DirectionalAndPartialDeriv
section EuclideanPartialDeriv
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
/-- Coordinate partial derivation `∂_i` on `analyticGerms 𝕜 a` (`a : EuclideanSpace 𝕜 (Fin d)`),
differentiating in the direction `EuclideanSpace.single i 1`. -/
noncomputable def partialDeriv (a : EuclideanSpace 𝕜 (Fin d)) (i : Fin d) :
    Derivation 𝕜 (analyticGerms 𝕜 a) (analyticGerms 𝕜 a) :=
  directionalDeriv a (EuclideanSpace.single i 1)
/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def (a : EuclideanSpace 𝕜 (Fin d)) (i : Fin d) :
    partialDeriv a i = directionalDeriv a (EuclideanSpace.single i 1) := by rfl
@[simp, grind =] theorem partialDeriv_ofAnalyticAt {a : EuclideanSpace 𝕜 (Fin d)} (i : Fin d)
    (f : EuclideanSpace 𝕜 (Fin d) → 𝕜) (hf : AnalyticAt 𝕜 f a) :
    partialDeriv a i (ofAnalyticAt f hf) =
      ofAnalyticAt (fun z ↦ fderiv 𝕜 f z (EuclideanSpace.single i 1))
        (analyticAt_fderiv_apply hf (EuclideanSpace.single i 1)) :=
  directionalDeriv_ofAnalyticAt (EuclideanSpace.single i 1) f hf
@[simp, grind =] theorem eval_partialDeriv (a : EuclideanSpace 𝕜 (Fin d)) (i : Fin d)
    (φ : analyticGerms 𝕜 a) :
    eval a (partialDeriv a i φ) = germFDeriv a φ (EuclideanSpace.single i 1) :=
  eval_directionalDeriv a (EuclideanSpace.single i 1) φ
/-- Action of `partialDeriv a i` on `coordGerm a ℓ`. -/
theorem partialDeriv_coordGerm (a : EuclideanSpace 𝕜 (Fin d)) (i : Fin d)
    (ℓ : StrongDual 𝕜 (EuclideanSpace 𝕜 (Fin d))) :
    partialDeriv a i (coordGerm a ℓ) =
      algebraMap 𝕜 (analyticGerms 𝕜 a) (ℓ (EuclideanSpace.single i 1)) :=
  directionalDeriv_coordGerm a (EuclideanSpace.single i 1) ℓ
/-- Centered `j`-th coordinate germ `z ↦ z j - a j` in `analyticGerms 𝕜 a` on
`EuclideanSpace 𝕜 (Fin d)`. -/
noncomputable def euclideanCoord (a : EuclideanSpace 𝕜 (Fin d)) (j : Fin d) : analyticGerms 𝕜 a :=
  coordGerm a (EuclideanSpace.proj j)
/-- Definitional unfolding of `euclideanCoord`. -/
theorem euclideanCoord_def (a : EuclideanSpace 𝕜 (Fin d)) (j : Fin d) :
    euclideanCoord a j = coordGerm a (EuclideanSpace.proj j) := by rfl
@[simp, grind =] theorem eval_euclideanCoord (a : EuclideanSpace 𝕜 (Fin d)) (j : Fin d) :
    eval a (euclideanCoord a j) = 0 := eval_coordGerm a (EuclideanSpace.proj j)
/-- Every centered Euclidean coordinate germ lies in the maximal ideal of `analyticGerms 𝕜 a`. -/
theorem euclideanCoord_mem_maximalIdeal (a : EuclideanSpace 𝕜 (Fin d)) (j : Fin d) :
    euclideanCoord a j ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) :=
  coordGerm_mem_maximalIdeal a (EuclideanSpace.proj j)
@[simp, grind =] theorem germFDeriv_euclideanCoord (a : EuclideanSpace 𝕜 (Fin d)) (j : Fin d) :
    germFDeriv a (euclideanCoord a j) = EuclideanSpace.proj j :=
  germFDeriv_coordGerm a (EuclideanSpace.proj j)
/-- Duality of `partialDeriv` and `euclideanCoord`: `∂_i (z_j - a_j) = δ_{i, j}`. -/
@[simp, grind =] theorem partialDeriv_euclideanCoord (a : EuclideanSpace 𝕜 (Fin d)) (i j : Fin d) :
    partialDeriv a i (euclideanCoord a j) = if i = j then 1 else 0 := by
  rw [euclideanCoord_def, partialDeriv_coordGerm]
  change algebraMap 𝕜 _ ((EuclideanSpace.single i (1 : 𝕜)).ofLp j) = _
  rw [PiLp.single_apply]; by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]
/-- Coordinate partial derivations on `analyticGerms 𝕜 a` pairwise commute. -/
theorem partialDeriv_comm (a : EuclideanSpace 𝕜 (Fin d)) (i j : Fin d) (φ : analyticGerms 𝕜 a) :
    partialDeriv a i (partialDeriv a j φ) = partialDeriv a j (partialDeriv a i φ) :=
  directionalDeriv_comm a _ _ φ
/-- The maximal ideal of `analyticGerms 𝕜 a` on `EuclideanSpace 𝕜 (Fin d)` is generated by the
centered coordinate germs `euclideanCoord a j`. -/
theorem maximalIdeal_eq_span_euclideanCoord (a : EuclideanSpace 𝕜 (Fin d)) :
    IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) = Ideal.span (Set.range (euclideanCoord a)) := by
  rw [maximalIdeal_eq_span_coordGerm (EuclideanSpace.basisFun (Fin d) 𝕜).toBasis a]; rfl
/-- Square-maximal-ideal criterion in terms of coordinate partial derivatives: `φ ∈ 𝔪²` iff
`eval a φ = 0` and `eval a (partialDeriv a i φ) = 0` for every coordinate `i : Fin d`. -/
theorem mem_maximalIdeal_sq_iff_eval_partialDeriv {a : EuclideanSpace 𝕜 (Fin d)}
    {φ : analyticGerms 𝕜 a} :
    φ ∈ IsLocalRing.maximalIdeal (analyticGerms 𝕜 a) ^ 2 ↔
      eval a φ = 0 ∧ ∀ i : Fin d, eval a (partialDeriv a i φ) = 0 := by
  rw [mem_maximalIdeal_sq_iff]
  refine and_congr_right' ⟨fun h i ↦ by rw [eval_partialDeriv, h, zero_apply], fun h ↦ ?_⟩
  ext x; rw [zero_apply, ← (EuclideanSpace.basisFun (Fin d) 𝕜).sum_repr x]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum, map_smul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := h i; rw [eval_partialDeriv] at hi; rw [hi, smul_zero]
end EuclideanPartialDeriv
end TauCeti.analyticGerms

/-! ### 2. Socle Criterion and Existence of Gorenstein Traces on Artinian Local Algebras -/
section GorensteinTraceExistence
/-- **Socle non-vanishing criterion for Gorenstein traces**: over a field `k`, if `A` is a
finite-dimensional commutative Artinian Gorenstein local `k`-algebra whose residue field is spanned
by `1` over `k`, a `k`-linear functional `tr : A →ₗ[k] k` satisfies `Algebra.IsGorensteinTrace tr`
if and only if `tr` does not vanish identically on `(IsLocalRing.maximalIdeal A).socle A`. -/
theorem IsLocalRing.isGorensteinTrace_iff_exists_socle_ne_zero {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [FiniteDimensional k A] [hGA : IsLocalRing.IsGorensteinArtin A]
    (hres : Function.Surjective (fun c : k ↦ IsLocalRing.residue A (algebraMap k A c)))
    (tr : A →ₗ[k] k) :
    Algebra.IsGorensteinTrace tr ↔ ∃ s ∈ (IsLocalRing.maximalIdeal A).socle A, tr s ≠ 0 := by
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  rw [Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing]
  have hfin_eq : Module.finrank k A = Module.finrank k (A →ₗ[k] k) := Subspace.dual_finrank_eq.symm
  let S : Ideal A := (IsLocalRing.maximalIdeal A).socle A
  have hS_simple : IsSimpleModule A S :=
    (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle A).mp hGA
  have hsmul_socle (a : A) {s : A} (hs : s ∈ S) : ∃ c : k, a * s = c • s := by
    obtain ⟨c, hc⟩ := hres (IsLocalRing.residue A a)
    have hm : a - algebraMap k A c ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.residue_eq_zero_iff _).mp (by dsimp only at hc; rw [map_sub, hc, sub_self])
    have hms : (a - algebraMap k A c) * s = 0 := by simpa only [smul_eq_mul] using hs _ hm
    exact ⟨c, by calc a * s = (a - algebraMap k A c) * s + algebraMap k A c * s := by ring
      _ = c • s := by rw [hms, zero_add, Algebra.smul_def]⟩
  constructor
  · intro hbij
    have hex_s : ∃ s : S, s ≠ 0 := by
      have := hS_simple.toNontrivial
      by_contra! hall
      exact bot_ne_top (α := Submodule A S)
        (eq_top_iff.mpr fun s _ ↦ (Submodule.mem_bot A).mpr (hall s))
    obtain ⟨s, hs_ne⟩ := hex_s
    have hker : Algebra.gorensteinPairing tr s.1 ≠ 0 := fun h0 ↦
      hs_ne <| Subtype.ext <| hbij.1 <| h0.trans (map_zero _).symm
    have hex : ∃ b : A, tr (s.1 * b) ≠ 0 := by
      by_contra! hall; exact hker (LinearMap.ext fun b ↦ by simp [hall b])
    obtain ⟨b, hb⟩ := hex
    obtain ⟨c, hc⟩ := hsmul_socle b s.2
    refine ⟨s.1, s.2, fun htrs ↦ hb ?_⟩
    rw [mul_comm, hc, map_smul, htrs, smul_zero]
  · rintro ⟨s₀, hs₀, htrs₀⟩
    have hinj : Function.Injective (Algebra.gorensteinPairing tr) := by
      let K : Ideal A :=
        { carrier := {a : A | ∀ b : A, tr (a * b) = 0}
          add_mem' := fun {x y} hx hy b ↦ by rw [add_mul, map_add, hx b, hy b, add_zero]
          zero_mem' := fun b ↦ by rw [zero_mul, map_zero]
          smul_mem' := fun r {x} hx b ↦ by
            change tr (r * x * b) = 0; rw [show r * x * b = x * (r * b) by ring]; exact hx (r * b) }
      suffices hK : K = ⊥ by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro a ha
        have haK : a ∈ K := fun b ↦ by simpa using LinearMap.congr_fun ha b
        rwa [hK, Submodule.mem_bot] at haK
      rw [← Submodule.inf_socle_maximalIdeal_eq_bot_iff_of_isArtinianRing K, eq_bot_iff]
      rintro x ⟨hxK, hxS⟩
      have hs₀_ne : (⟨s₀, hs₀⟩ : S) ≠ 0 := fun h0 ↦ htrs₀ <| by
        have hs0_eq : s₀ = 0 := congrArg Subtype.val h0
        rw [hs0_eq, map_zero]
      have htop : Submodule.span A ({(⟨s₀, hs₀⟩ : S)} : Set S) = ⊤ :=
        (hS_simple.eq_bot_or_eq_top _).resolve_left fun hbot ↦ hs₀_ne <|
          (Submodule.mem_bot A).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
      have hx_mem : (⟨x, hxS⟩ : S) ∈ Submodule.span A ({(⟨s₀, hs₀⟩ : S)} : Set S) :=
        htop ▸ Submodule.mem_top
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx_mem
      obtain ⟨c, hc⟩ := hsmul_socle a hs₀
      have hxc : x = c • s₀ := (congrArg Subtype.val ha).symm.trans hc
      have h0 : tr x = 0 := by simpa using hxK 1
      rw [hxc, map_smul, smul_eq_mul, mul_eq_zero] at h0
      rw [Submodule.mem_bot, hxc, h0.resolve_right htrs₀, zero_smul]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
/-- **Existence of Gorenstein traces on Artinian Gorenstein local algebras**: over a field `k`,
every finite-dimensional commutative Artinian Gorenstein local `k`-algebra whose residue field is
spanned by `1` over `k` admits a `GorensteinTrace`. -/
theorem IsLocalRing.IsGorensteinArtin.exists_isGorensteinTrace {k A : Type*} [Field k] [CommRing A]
    [Algebra k A] [IsLocalRing A] [FiniteDimensional k A] (hGA : IsLocalRing.IsGorensteinArtin A)
    (hres : Function.Surjective (fun c : k ↦ IsLocalRing.residue A (algebraMap k A c))) :
    ∃ tr : A →ₗ[k] k, Algebra.IsGorensteinTrace tr := by
  let S : Ideal A := (IsLocalRing.maximalIdeal A).socle A
  have hS_simple : IsSimpleModule A S :=
    (IsLocalRing.isGorensteinArtin_iff_isSimpleModule_socle A).mp hGA
  have hex_s : ∃ s : S, s ≠ 0 := by
    have := hS_simple.toNontrivial
    by_contra! hall
    exact bot_ne_top (α := Submodule A S)
      (eq_top_iff.mpr fun s _ ↦ (Submodule.mem_bot A).mpr (hall s))
  obtain ⟨s, hs_ne⟩ := hex_s
  obtain ⟨tr, htr⟩ := Module.Projective.exists_dual_eq_one k (fun h : (s : A) = 0 ↦
    hs_ne (Subtype.ext h))
  exact ⟨tr, (IsLocalRing.isGorensteinTrace_iff_exists_socle_ne_zero hres tr).mpr
    ⟨s.1, s.2, by rw [htr]; exact one_ne_zero⟩⟩
end GorensteinTraceExistence
/-- Canonical `k`-algebra isomorphism `MilnorAlgebra D f ≃ₐ[k] (A ⧸ jacobianIdeal D f)`. -/
def RingTheory.milnorAlgebraEquivQuot {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (D : σ → Derivation k A A) (f : A) :
    RingTheory.MilnorAlgebra D f ≃ₐ[k] (A ⧸ RingTheory.jacobianIdeal D f) :=
  AlgEquiv.ofAlgHom
    (RingTheory.liftMilnor D f (Ideal.Quotient.mkₐ k (RingTheory.jacobianIdeal D f)) fun i ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (RingTheory.derivation_mem_jacobianIdeal D f i))
    (Ideal.Quotient.liftₐ (RingTheory.jacobianIdeal D f) (RingTheory.mkMilnor D f) fun _ ha ↦
      RingTheory.mkMilnor_eq_zero_iff.mpr ha)
    (AlgHom.ext fun q ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact RingTheory.liftMilnor_mkMilnor D f _ _ a)
    (RingTheory.milnorAlgebra_algHom_ext <| AlgHom.ext fun a ↦
      congrArg (Ideal.Quotient.liftₐ (RingTheory.jacobianIdeal D f) (RingTheory.mkMilnor D f)
        fun _ ha ↦ RingTheory.mkMilnor_eq_zero_iff.mpr ha)
        (RingTheory.liftMilnor_mkMilnor D f _ _ a))
@[simp] theorem RingTheory.milnorAlgebraEquivQuot_mkMilnor {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (f a : A) :
    RingTheory.milnorAlgebraEquivQuot D f (RingTheory.mkMilnor D f a) =
      Ideal.Quotient.mk (RingTheory.jacobianIdeal D f) a :=
  RingTheory.liftMilnor_mkMilnor D f _ _ a
@[simp] theorem RingTheory.milnorAlgebraEquivQuot_symm_mk {k A σ : Type*} [CommRing k] [CommRing A]
    [Algebra k A] (D : σ → Derivation k A A) (f a : A) :
    (RingTheory.milnorAlgebraEquivQuot D f).symm
        (Ideal.Quotient.mk (RingTheory.jacobianIdeal D f) a) =
      RingTheory.mkMilnor D f a := by rfl

/-! ### 3. Isolated Hypersurface Singularity Germs and Gorenstein Artinian Milnor Algebras -/
namespace SingularityTheory
open TauCeti TauCeti.analyticGerms
section IsolatedHypersurfaceGerm
/-- A holomorphic germ `f` at `0 ∈ ℂ^{n + 1}` has finite Milnor number if `f(0) = 0` and
`RingTheory.milnorNumber (partialDeriv 0) f < ⊤`. -/
def IsFiniteMilnorGerm {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) : Prop :=
  eval 0 f = 0 ∧ RingTheory.milnorNumber (partialDeriv 0) f < ⊤
theorem isFiniteMilnorGerm_def {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    IsFiniteMilnorGerm f ↔ eval 0 f = 0 ∧ RingTheory.milnorNumber (partialDeriv 0) f < ⊤ :=
  Iff.rfl
@[simp, grind =] theorem isFiniteMilnorGerm_iff {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))} :
    IsFiniteMilnorGerm f ↔
      f ∈ IsLocalRing.maximalIdeal _ ∧ RingTheory.milnorNumber (partialDeriv 0) f < ⊤ := by
  rw [isFiniteMilnorGerm_def, mem_maximalIdeal_iff]
/-- A holomorphic germ `f` at `0 ∈ ℂ^{n + 1}` defines an **isolated hypersurface singularity** at
`0` if `f(0) = 0`, `(∂_i f)(0) = 0` for all `0 ≤ i ≤ n`, and its Milnor number is finite. -/
def IsIsolatedHypersurfaceGerm {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) : Prop :=
  eval 0 f = 0 ∧ (∀ i : Fin (n + 1), eval 0 (partialDeriv 0 i f) = 0) ∧
    RingTheory.milnorNumber (partialDeriv 0) f < ⊤
theorem isIsolatedHypersurfaceGerm_def {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    IsIsolatedHypersurfaceGerm f ↔
      eval 0 f = 0 ∧ (∀ i : Fin (n + 1), eval 0 (partialDeriv 0 i f) = 0) ∧
        RingTheory.milnorNumber (partialDeriv 0) f < ⊤ := Iff.rfl
@[grind =] theorem isIsolatedHypersurfaceGerm_iff_mem_maximalIdeal_sq {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))} :
    IsIsolatedHypersurfaceGerm f ↔
      f ∈ IsLocalRing.maximalIdeal _ ^ 2 ∧ RingTheory.milnorNumber (partialDeriv 0) f < ⊤ := by
  rw [isIsolatedHypersurfaceGerm_def, ← and_assoc, mem_maximalIdeal_sq_iff_eval_partialDeriv]
namespace IsIsolatedHypersurfaceGerm
variable {n : ℕ} {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
theorem isFiniteMilnorGerm (hf : IsIsolatedHypersurfaceGerm f) : IsFiniteMilnorGerm f :=
  ⟨hf.1, hf.2.2⟩
theorem milnorNumber_lt_top (hf : IsIsolatedHypersurfaceGerm f) :
    RingTheory.milnorNumber (partialDeriv 0) f < ⊤ := hf.2.2
theorem mem_maximalIdeal_sq (hf : IsIsolatedHypersurfaceGerm f) :
    f ∈ IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) ^ 2 :=
  (isIsolatedHypersurfaceGerm_iff_mem_maximalIdeal_sq.mp hf).1
theorem jacobianIdeal_le_maximalIdeal (hf : IsIsolatedHypersurfaceGerm f) :
    RingTheory.jacobianIdeal (partialDeriv 0) f ≤
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :=
  RingTheory.jacobianIdeal_le_of_mem_sq (partialDeriv 0) hf.mem_maximalIdeal_sq
theorem radical_jacobianIdeal_eq_maximalIdeal (hf : IsIsolatedHypersurfaceGerm f) :
    (RingTheory.jacobianIdeal (partialDeriv 0) f).radical =
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :=
  (RingTheory.milnorNumber_lt_top_iff_radical_eq_maximalIdeal_of_mem_sq
    hf.mem_maximalIdeal_sq).mp hf.milnorNumber_lt_top
/-- **Regular-sequence theorem for isolated analytic hypersurface germs**: the partial derivatives
`(∂₀f, …, ∂ₙf)` form a regular sequence in `analyticGerms ℂ 0`. -/
theorem isRegular_partialDeriv (hf : IsIsolatedHypersurfaceGerm f) :
    RingTheory.Sequence.IsRegular (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))
      (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f) := by
  have hlen : Module.length ℂ
      (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) ⧸
        RingTheory.jacobianIdeal (partialDeriv 0) f) < ⊤ := by
    rw [← (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toLinearEquiv.length_eq,
      ← RingTheory.milnorNumber_def]
    exact hf.milnorNumber_lt_top
  obtain ⟨N, -, hN⟩ := IsLocalRing.exists_maximalIdeal_pow_le_of_length_lt_top hlen
  have hdim : ringKrullDim (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) =
      ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [PaperLib.AnalyticGerms.ringKrullDim_eq_finrank, finrank_euclideanSpace_fin]
  rw [RingTheory.jacobianIdeal_def] at hN
  exact RingTheory.Sequence.isRegular_ofFn_of_maximalIdeal_pow_le
    TauCeti.IsRegularLocalRing.isCohenMacaulay hdim
    (fun i ↦ hf.jacobianIdeal_le_maximalIdeal (RingTheory.derivation_mem_jacobianIdeal _ _ i)) hN
theorem finiteDimensional_milnorAlgebra (hf : IsIsolatedHypersurfaceGerm f) :
    FiniteDimensional ℂ (RingTheory.MilnorAlgebra (partialDeriv 0) f) :=
  (RingTheory.milnorNumber_lt_top_iff (partialDeriv 0) f).mp hf.milnorNumber_lt_top
theorem finrank_milnorAlgebra (hf : IsIsolatedHypersurfaceGerm f) :
    Module.finrank ℂ (RingTheory.MilnorAlgebra (partialDeriv 0) f) =
      (RingTheory.milnorNumber (partialDeriv 0) f).toNat := by
  have := hf.finiteDimensional_milnorAlgebra
  rw [RingTheory.milnorNumber_def, Module.length_eq_finrank, ENat.toNat_natCast]
theorem finrank_milnorAlgebra_pos (hf : IsIsolatedHypersurfaceGerm f) :
    0 < Module.finrank ℂ (RingTheory.MilnorAlgebra (partialDeriv 0) f) := by
  have := hf.finiteDimensional_milnorAlgebra
  have hne_top : RingTheory.jacobianIdeal (partialDeriv 0) f ≠ ⊤ := fun htop ↦
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (top_unique (htop ▸ hf.jacobianIdeal_le_maximalIdeal))
  have : Nontrivial (analyticGerms ℂ _ ⧸ RingTheory.jacobianIdeal (partialDeriv 0) f) :=
    Ideal.Quotient.nontrivial_iff.mpr hne_top
  have : Nontrivial (RingTheory.MilnorAlgebra (partialDeriv 0) f) :=
    (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toEquiv.nontrivial
  exact Module.finrank_pos
theorem isLocalRing_milnorAlgebra (hf : IsIsolatedHypersurfaceGerm f) :
    IsLocalRing (RingTheory.MilnorAlgebra (partialDeriv 0) f) := by
  have heq : Ideal.ofList (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f) =
      RingTheory.jacobianIdeal (partialDeriv 0) f :=
    (Ideal.ofList_ofFn _).trans (RingTheory.jacobianIdeal_def _ _).symm
  let e : (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) ⧸
        Ideal.ofList (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f)) ≃+*
      RingTheory.MilnorAlgebra (partialDeriv 0) f :=
    (Ideal.quotEquivOfEq heq).trans
      (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).symm.toRingEquiv
  have : IsLocalRing (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) ⧸
      Ideal.ofList (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f)) :=
    IsLocalRing.isLocalRing_quotient_ofList hf.isRegular_partialDeriv
  have : Nontrivial (RingTheory.MilnorAlgebra (partialDeriv 0) f) := e.symm.toEquiv.nontrivial
  exact IsLocalRing.of_surjective' e.toRingHom e.surjective
theorem isArtinianRing_milnorAlgebra (hf : IsIsolatedHypersurfaceGerm f) :
    IsArtinianRing (RingTheory.MilnorAlgebra (partialDeriv 0) f) := by
  have := hf.finiteDimensional_milnorAlgebra; exact isArtinian_of_tower ℂ inferInstance
/-- **Gorenstein Artinian property of the analytic Milnor algebra**: for every isolated hypersurface
singularity germ `f`, `MilnorAlgebra (partialDeriv 0) f` is an Artinian Gorenstein local ring. -/
theorem isGorensteinArtin_milnorAlgebra (hf : IsIsolatedHypersurfaceGerm f) :
    @IsLocalRing.IsGorensteinArtin (RingTheory.MilnorAlgebra (partialDeriv 0) f) _
      hf.isLocalRing_milnorAlgebra := by
  let _ := hf.isLocalRing_milnorAlgebra
  have heq : Ideal.ofList (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f) =
      RingTheory.jacobianIdeal (partialDeriv 0) f :=
    (Ideal.ofList_ofFn _).trans (RingTheory.jacobianIdeal_def _ _).symm
  let _ : IsLocalRing (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) ⧸
      Ideal.ofList (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f)) :=
    IsLocalRing.isLocalRing_quotient_ofList hf.isRegular_partialDeriv
  have hrad : (Ideal.ofList (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f)).radical =
      IsLocalRing.maximalIdeal _ := heq.symm ▸ hf.radical_jacobianIdeal_eq_maximalIdeal
  let e : (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) ⧸
        Ideal.ofList (List.ofFn fun i : Fin (n + 1) ↦ partialDeriv 0 i f)) ≃+*
      RingTheory.MilnorAlgebra (partialDeriv 0) f :=
    (Ideal.quotEquivOfEq heq).trans
      (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).symm.toRingEquiv
  exact e.isGorensteinArtin_iff.mp
    (IsRegularLocalRing.isGorensteinArtin_quotient_of_isRegular_of_radical_eq
      hf.isRegular_partialDeriv hrad)
/-- **Existence of Grothendieck–Gorenstein trace on the analytic Milnor algebra**: for every
isolated hypersurface singularity germ `f`, `MilnorAlgebra (partialDeriv 0) f` admits a
`ℂ`-linear `Algebra.IsGorensteinTrace`. -/
theorem exists_isGorensteinTrace (hf : IsIsolatedHypersurfaceGerm f) :
    ∃ tr : RingTheory.MilnorAlgebra (partialDeriv 0) f →ₗ[ℂ] ℂ, Algebra.IsGorensteinTrace tr := by
  let _ := hf.isLocalRing_milnorAlgebra; have := hf.finiteDimensional_milnorAlgebra
  refine hf.isGorensteinArtin_milnorAlgebra.exists_isGorensteinTrace fun q ↦ ?_
  obtain ⟨m, rfl⟩ := IsLocalRing.residue_surjective q
  obtain ⟨g, rfl⟩ := RingTheory.mkMilnor_surjective (partialDeriv 0) f m; refine ⟨eval 0 g, ?_⟩
  have hmem : g - algebraMap ℂ _ (eval 0 g) ∈
      IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) := by
    rw [mem_maximalIdeal_iff, map_sub, eval_algebraMap, sub_self]
  have hmk_mem : RingTheory.mkMilnor (partialDeriv 0) f g -
      algebraMap ℂ (RingTheory.MilnorAlgebra (partialDeriv 0) f) (eval 0 g) ∈
      IsLocalRing.maximalIdeal (RingTheory.MilnorAlgebra (partialDeriv 0) f) := by
    let π := (RingTheory.mkMilnor (partialDeriv 0) f).toRingHom
    have hπ : Function.Surjective π := RingTheory.mkMilnor_surjective (partialDeriv 0) f
    rw [← (RingTheory.mkMilnor (partialDeriv 0) f).commutes (eval 0 g), ← map_sub]
    change π (g - algebraMap ℂ _ (eval 0 g)) ∈ _
    rw [← IsLocalRing.map_maximalIdeal_of_surjective π hπ]; exact Ideal.mem_map_of_mem π hmem
  have hzero := (IsLocalRing.residue_eq_zero_iff _).mpr hmk_mem
  exact (sub_eq_zero.mp (by rwa [map_sub] at hzero)).symm
end IsIsolatedHypersurfaceGerm
/-- **Smooth-germ Jacobian criterion**: if `(∂_i f)(0) ≠ 0` for some coordinate `i`, then
`jacobianIdeal (partialDeriv 0) f = ⊤`. -/
theorem jacobianIdeal_eq_top_of_eval_partialDeriv_ne_zero {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hsmooth : ∃ i : Fin (n + 1), eval 0 (partialDeriv 0 i f) ≠ 0) :
    RingTheory.jacobianIdeal (partialDeriv 0) f = ⊤ := by
  obtain ⟨i, hi⟩ := hsmooth
  exact Ideal.eq_top_of_isUnit_mem _ (RingTheory.derivation_mem_jacobianIdeal _ _ i)
    (isUnit_iff.mpr hi)
/-- For a smooth germ at `0`, the Milnor algebra is `Subsingleton` and `milnorNumber = 0`. -/
theorem milnorNumber_eq_zero_of_eval_partialDeriv_ne_zero {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hsmooth : ∃ i : Fin (n + 1), eval 0 (partialDeriv 0 i f) ≠ 0) :
    Subsingleton (RingTheory.MilnorAlgebra (partialDeriv 0) f) ∧
      RingTheory.milnorNumber (partialDeriv 0) f = 0 := by
  have hsubQ : Subsingleton (analyticGerms ℂ _ ⧸ RingTheory.jacobianIdeal (partialDeriv 0) f) :=
    Submodule.Quotient.subsingleton_iff.mpr
      (jacobianIdeal_eq_top_of_eval_partialDeriv_ne_zero hsmooth)
  have hsub : Subsingleton (RingTheory.MilnorAlgebra (partialDeriv 0) f) :=
    (RingTheory.milnorAlgebraEquivQuot (partialDeriv 0) f).toEquiv.subsingleton
  exact ⟨hsub, by rw [RingTheory.milnorNumber_def, Module.length_eq_zero_iff]; exact hsub⟩
/-- **Non-isolated singularity witness**: in two variables (`Fin 2`), `f(z₀, z₁) = z₀²` satisfies
`¬ FiniteDimensional ℂ (MilnorAlgebra (partialDeriv 0) (z₀²))` and `milnorNumber = ⊤`. -/
theorem milnorNumber_euclideanCoord_sq_eq_top :
    ¬ FiniteDimensional ℂ
        (RingTheory.MilnorAlgebra (partialDeriv 0)
          (euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 0 ^ 2)) ∧
      RingTheory.milnorNumber (partialDeriv 0)
        (euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 0 ^ 2) = ⊤ := by
  set z₀ := euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 0 with hz₀
  let ι₁ : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
  let pb : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin 2)) →ₐ[ℂ] analyticGerms ℂ (0 : ℂ) :=
    pullbackAlgHom ι₁ (ι₁.analyticAt 0) (map_zero ι₁)
  have hpb_z0 : pb z₀ = 0 := by
    dsimp only [pb]
    rw [pullbackAlgHom_apply, hz₀, euclideanCoord_def, coordGerm_def, pullback_ofAnalyticAt,
      ← ofAnalyticAt_zero]
    exact ofAnalyticAt_congr (.of_forall fun w ↦ by
      simp [ι₁, Function.comp_apply])
  have hkill : ∀ i : Fin 2, pb (partialDeriv 0 i (z₀ ^ 2)) = 0 := fun i ↦ by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    have hexp : z₀ ^ (2 - 1) = z₀ := pow_one z₀
    rw [hexp, map_mul, map_mul, hpb_z0, zero_mul, mul_zero]
  let π := RingTheory.liftMilnor (partialDeriv 0) (z₀ ^ 2) pb hkill
  let ts : RingTheory.MilnorAlgebra (partialDeriv 0) (z₀ ^ 2) →ₗ[ℂ] PowerSeries ℂ :=
    ((taylorSeriesAlgHom (0 : ℂ)).comp π).toLinearMap
  have hts_pow (k : ℕ) :
      ts (RingTheory.mkMilnor (partialDeriv 0) (z₀ ^ 2)
        (euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 1 ^ k)) = PowerSeries.X ^ k := by
    simp only [ts, π, AlgHom.toLinearMap_apply, AlgHom.comp_apply, RingTheory.liftMilnor_mkMilnor,
      map_pow]
    congr 1
    have hpb_z1 : pb (euclideanCoord 0 1) = uniformizer (0 : ℂ) := by
      dsimp only [pb]
      rw [pullbackAlgHom_apply, euclideanCoord_def, coordGerm_def, pullback_ofAnalyticAt,
        uniformizer_def]
      exact ofAnalyticAt_congr (.of_forall fun w ↦ by
        simp [ι₁, Function.comp_apply])
    rw [hpb_z1, taylorSeriesAlgHom_uniformizer]
  have hlin_indep : LinearIndependent ℂ (fun k : ℕ ↦
      RingTheory.mkMilnor (partialDeriv 0) (z₀ ^ 2)
        (euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 1 ^ k)) := by
    refine LinearIndependent.of_comp ts ?_
    rw [show (ts ∘ fun k : ℕ ↦ RingTheory.mkMilnor (partialDeriv 0) (z₀ ^ 2)
        (euclideanCoord (0 : EuclideanSpace ℂ (Fin 2)) 1 ^ k)) =
        fun k : ℕ ↦ (PowerSeries.X : PowerSeries ℂ) ^ k from funext hts_pow]
    refine linearIndependent_iff'.mpr fun s c hsum k hk ↦ ?_
    have hcoeff := congrArg (PowerSeries.coeff k) hsum
    rw [map_sum, map_zero, Finset.sum_eq_single k] at hcoeff
    · simpa [PowerSeries.coeff_X_pow] using hcoeff
    · intro m _ hmk; simp [PowerSeries.coeff_X_pow, hmk.symm]
    · exact fun h ↦ absurd hk h
  have hnot_fin : ¬ FiniteDimensional ℂ
      (RingTheory.MilnorAlgebra (partialDeriv 0) (z₀ ^ 2)) := fun _ ↦
    Infinite.not_finite hlin_indep.finite_of_isNoetherian
  refine ⟨hnot_fin, ?_⟩
  by_contra hne
  exact hnot_fin ((RingTheory.milnorNumber_lt_top_iff _ _).mp (lt_top_iff_ne_top.mpr hne))
end IsolatedHypersurfaceGerm
end SingularityTheory

/-! ### 4. Module of Relative Differentials `Ω_f` (`Brieskorn.RelativeDifferentials`) -/
namespace Brieskorn
section RelativeDifferentials
variable {k O : Type*} [CommRing k] [CommRing O] [Algebra k O] {n : ℕ}
/-- The `O`-module of **top relative differentials** `Ω_f = Ω^{n + 1} ⧸ (df ∧ Ωⁿ)` associated to
`δ : Fin (n + 1) → Derivation k O O` and `f : O`. -/
@[expose] def RelativeDifferentials (δ : Fin (n + 1) → Derivation k O O) (f : O) : Type _ :=
  ⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ LinearMap.range (dfWedge δ f n)
noncomputable instance instAddCommGroupRelativeDifferentials
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : AddCommGroup (RelativeDifferentials δ f) :=
  inferInstanceAs (AddCommGroup (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ LinearMap.range (dfWedge δ f n)))
noncomputable instance instModuleORelativeDifferentials
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module O (RelativeDifferentials δ f) :=
  inferInstanceAs (Module O (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ LinearMap.range (dfWedge δ f n)))
noncomputable instance instModuleKRelativeDifferentials
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k (RelativeDifferentials δ f) :=
  inferInstanceAs (Module k (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ LinearMap.range (dfWedge δ f n)))
instance instIsScalarTowerRelativeDifferentials
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : IsScalarTower k O (RelativeDifferentials δ f) :=
  inferInstanceAs
    (IsScalarTower k O (⋀[O]^(n + 1) (Fin (n + 1) → O) ⧸ LinearMap.range (dfWedge δ f n)))
/-- `Polynomial k`-module structure on `RelativeDifferentials δ f` via `P • [ω] = [P(f) • ω]`. -/
noncomputable scoped instance instModulePolyRelativeDifferentials
    (δ : Fin (n + 1) → Derivation k O O) (f : O) : Module k[X] (RelativeDifferentials δ f) :=
  Module.compHom (RelativeDifferentials δ f) (Polynomial.aeval f).toRingHom
/-- Compatibility of `k` and `k[X]` scalar actions on `RelativeDifferentials δ f`. -/
scoped instance instIsScalarTowerPolyRelativeDifferentials
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    IsScalarTower k k[X] (RelativeDifferentials δ f) where
  smul_assoc c P q := by
    change Polynomial.aeval f (c • P) • q = c • (Polynomial.aeval f P • q)
    rw [AlgHom.map_smul_of_tower, smul_assoc]
/-- Canonical `O`-linear quotient map `Ω^{n + 1} →ₗ[O] RelativeDifferentials δ f`. -/
@[expose] noncomputable def mkRelativeDifferentials (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    ⋀[O]^(n + 1) (Fin (n + 1) → O) →ₗ[O] RelativeDifferentials δ f :=
  (LinearMap.range (dfWedge δ f n)).mkQ
theorem mkRelativeDifferentials_surjective (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    Function.Surjective (mkRelativeDifferentials δ f) :=
  Submodule.mkQ_surjective _
@[simp, grind =] theorem mkRelativeDifferentials_eq_zero_iff
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    mkRelativeDifferentials δ f ω = 0 ↔ ω ∈ brieskornZPrime δ f :=
  Submodule.Quotient.mk_eq_zero _
@[simp, grind =] theorem mkRelativeDifferentials_dfWedge
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (η : ⋀[O]^n (Fin (n + 1) → O)) :
    mkRelativeDifferentials δ f (dfWedge δ f n η) = 0 :=
  (mkRelativeDifferentials_eq_zero_iff δ f _).mpr ⟨η, rfl⟩
/-- Canonical `O`-linear isomorphism `RelativeDifferentials δ f ≃ₗ[O] (O ⧸ jacobianIdeal δ f)`. -/
noncomputable def relativeDifferentialsEquivQuot (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    RelativeDifferentials δ f ≃ₗ[O] (O ⧸ RingTheory.jacobianIdeal δ f) :=
  (Submodule.Quotient.equiv _ _ (topFormEquiv (O := O) (n := n))
    (map_topFormEquiv_jacobian δ f)).symm.trans
    (Submodule.quotEquivOfEq _ _ (RingTheory.jacobianIdeal_def δ f).symm)
/-- Canonical `k`-linear isomorphism `RelativeDifferentials δ f ≃ₗ[k] RingTheory.MilnorAlgebra δ f`
sending `[g • dz₀ ∧ ⋯ ∧ dzₙ]` to `mkMilnor δ f g`. -/
noncomputable def relativeDifferentialsEquivMilnor (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    RelativeDifferentials δ f ≃ₗ[k] RingTheory.MilnorAlgebra δ f :=
  ((relativeDifferentialsEquivQuot δ f).restrictScalars k).trans
    (RingTheory.milnorAlgebraEquivQuot δ f).symm.toLinearEquiv
@[grind =] theorem relativeDifferentialsEquivMilnor_mk_volForm
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (g : O) :
    relativeDifferentialsEquivMilnor δ f (mkRelativeDifferentials δ f (g • volForm)) =
      RingTheory.mkMilnor δ f g := by
  have h1 : relativeDifferentialsEquivQuot δ f (mkRelativeDifferentials δ f (g • volForm)) =
      Ideal.Quotient.mk (RingTheory.jacobianIdeal δ f) g := by
    rw [← topFormEquiv_apply]
    have hq := (Submodule.Quotient.equiv _ _ (topFormEquiv (O := O) (n := n))
      (map_topFormEquiv_jacobian δ f)).symm_apply_apply (Submodule.Quotient.mk g)
    rw [Submodule.Quotient.equiv_apply] at hq
    exact congrArg (Submodule.quotEquivOfEq _ _ (RingTheory.jacobianIdeal_def δ f).symm) hq
  simp only [relativeDifferentialsEquivMilnor, LinearEquiv.trans_apply,
    LinearEquiv.restrictScalars_apply, h1, AlgEquiv.toLinearEquiv_apply,
    RingTheory.milnorAlgebraEquivQuot_symm_mk]
@[simp, grind =] theorem relativeDifferentialsEquivMilnor_symm_mkMilnor
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (g : O) :
    (relativeDifferentialsEquivMilnor δ f).symm (RingTheory.mkMilnor δ f g) =
      mkRelativeDifferentials δ f (g • volForm) :=
  (relativeDifferentialsEquivMilnor δ f).symm_apply_eq.mpr
    (relativeDifferentialsEquivMilnor_mk_volForm δ f g).symm
/-- Canonical `k[X]`-linear isomorphism `(H''(f) ⧸ H'(f)) ≃ₗ[k[X]] RelativeDifferentials δ f`. -/
noncomputable def brieskornQuotEquivRelativeDifferentials
    (δ : Fin (n + 1) → Derivation k O O) (f : O) :
    (BrieskornHDoublePrime δ f ⧸ LinearMap.range (brieskornIncl δ f)) ≃ₗ[k[X]]
      RelativeDifferentials δ f :=
  (brieskornQuotEquivTopQuot δ f).trans
    { toFun := fun q ↦ Quotient.liftOn' q (mkRelativeDifferentials δ f) fun a b hab ↦
        sub_eq_zero.mp <| by
          rw [← map_sub, mkRelativeDifferentials_eq_zero_iff]
          exact (Submodule.quotientRel_def _).mp hab
      invFun := fun q ↦ Quotient.liftOn' q (brieskornZPrime δ f).mkQ fun a b hab ↦
        (Submodule.Quotient.eq _).mpr ((Submodule.quotientRel_def _).mp hab)
      left_inv := fun q ↦ by obtain ⟨ω, rfl⟩ := Submodule.mkQ_surjective _ q; rfl
      right_inv := fun q ↦ by obtain ⟨ω, rfl⟩ := mkRelativeDifferentials_surjective δ f q; rfl
      map_add' := fun q₁ q₂ ↦ by
        obtain ⟨ω₁, rfl⟩ := Submodule.mkQ_surjective _ q₁
        obtain ⟨ω₂, rfl⟩ := Submodule.mkQ_surjective _ q₂
        exact map_add (mkRelativeDifferentials δ f) ω₁ ω₂
      map_smul' := fun P q ↦ by
        obtain ⟨ω, rfl⟩ := Submodule.mkQ_surjective _ q
        exact map_smul (mkRelativeDifferentials δ f) (Polynomial.aeval f P) ω }
@[simp, grind =] theorem brieskornQuotEquivRelativeDifferentials_mk
    (δ : Fin (n + 1) → Derivation k O O) (f : O) (ω : ⋀[O]^(n + 1) (Fin (n + 1) → O)) :
    brieskornQuotEquivRelativeDifferentials δ f (Submodule.Quotient.mk (mkHDoublePrime δ f ω)) =
      mkRelativeDifferentials δ f ω := by
  simp [brieskornQuotEquivRelativeDifferentials]; rfl
/-- Compatibility of `brieskornQuotEquivRelativeDifferentials` and
`relativeDifferentialsEquivMilnor` with `brieskornQuotEquivMilnor`. -/
theorem relativeDifferentialsEquivMilnor_comp_brieskornQuotEquiv
    (δ : Fin (n + 1) → Derivation k O O) (f : O)
    (q : BrieskornHDoublePrime δ f ⧸ LinearMap.range (brieskornIncl δ f)) :
    RingTheory.milnorAlgebraEquivQuot δ f
        (relativeDifferentialsEquivMilnor δ f (brieskornQuotEquivRelativeDifferentials δ f q)) =
      Submodule.quotEquivOfEq _ _ (RingTheory.jacobianIdeal_def δ f).symm
        (brieskornQuotEquivMilnor δ f q) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
  obtain ⟨ω, rfl⟩ := mkHDoublePrime_surjective δ f v
  obtain ⟨g, rfl⟩ := (topFormEquiv (O := O) (n := n)).surjective ω
  rw [topFormEquiv_apply, Submodule.mkQ_apply, brieskornQuotEquivRelativeDifferentials_mk,
    relativeDifferentialsEquivMilnor_mk_volForm, brieskornQuotEquivMilnor_mk_volForm,
    RingTheory.milnorAlgebraEquivQuot_mkMilnor]
  rfl
end RelativeDifferentials
end Brieskorn

/-! ### 5. Explicit Brieskorn–Pham and Morse Grothendieck Residue Traces -/
section BrieskornPhamResidueTraces
namespace MvPolynomial
/-- Top monomial multi-index `(a_i - 2)_{i ∈ σ}` in `∀ i : σ, Fin (a i - 1)` when `∀ i, 2 ≤ a i`. -/
def brieskornPhamSocleIndex {σ : Type*} {a : σ → ℕ} (ha : ∀ i, 2 ≤ a i) :
    ∀ i : σ, Fin (a i - 1) := fun i ↦ ⟨a i - 2, by have := ha i; omega⟩
@[simp, grind =] theorem brieskornPhamSocleIndex_val {σ : Type*} {a : σ → ℕ} (ha : ∀ i, 2 ≤ a i)
    (i : σ) : (brieskornPhamSocleIndex ha i : ℕ) = a i - 2 := by rfl
/-- **Brieskorn–Pham Grothendieck residue trace** on `MvPolynomial.MilnorAlgebra (brieskornPham a)`
over a field `k`, sending `∏_i X_i^{m_i}` (`m_i < a_i - 1`) to `(∏_i a_i)⁻¹` when
`∀ i, m_i = a_i - 2` and `0` otherwise. -/
noncomputable def brieskornPhamResidueTrace {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    MilnorAlgebra (brieskornPham a : MvPolynomial σ k) →ₗ[k] k :=
  (∏ i : σ, (a i : k))⁻¹ • (brieskornPhamMilnorBasis a ha₀).coord (brieskornPhamSocleIndex ha)
theorem brieskornPhamResidueTrace_def {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    brieskornPhamResidueTrace a ha ha₀ =
      (∏ i : σ, (a i : k))⁻¹ •
        (brieskornPhamMilnorBasis a ha₀).coord (brieskornPhamSocleIndex ha) := by rfl
theorem brieskornPhamResidueTrace_monomial {σ k : Type*} [Fintype σ] [Field k]
    (a : σ → ℕ) (ha : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) (m : ∀ i : σ, Fin (a i - 1)) :
    brieskornPhamResidueTrace a ha ha₀
        (mkMilnor (brieskornPham a) (∏ i : σ, X i ^ (m i : ℕ))) =
      if m = brieskornPhamSocleIndex ha then (∏ i : σ, (a i : k))⁻¹ else 0 := by
  classical
  rw [brieskornPhamResidueTrace_def, ← brieskornPhamMilnorBasis_apply a ha₀ m, LinearMap.smul_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp
/-- **Nondegeneracy of the Brieskorn–Pham residue trace (`MvPolynomial`)**:
`brieskornPhamResidueTrace a ha ha₀` is a `GorensteinTrace` over `k`. -/
theorem isGorensteinTrace_brieskornPhamResidueTrace {σ k : Type*} [Fintype σ] [Field k]
    (a : σ → ℕ) (ha : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    Algebra.IsGorensteinTrace (brieskornPhamResidueTrace a ha ha₀) := by
  classical
  let B := brieskornPhamMilnorBasis (k := k) a ha₀
  have : FiniteDimensional k (MilnorAlgebra (brieskornPham a : MvPolynomial σ k)) :=
    Module.Finite.of_basis B
  have hfin_eq : Module.finrank k (MilnorAlgebra (brieskornPham a : MvPolynomial σ k)) =
      Module.finrank k (MilnorAlgebra (brieskornPham a : MvPolynomial σ k) →ₗ[k] k) :=
    Subspace.dual_finrank_eq.symm
  rw [Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing]
  suffices hinj :
      Function.Injective (Algebra.gorensteinPairing (brieskornPhamResidueTrace a ha ha₀)) from
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]; by_contra hx0
  have hsupp : (B.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 ↦ hx0 (B.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨m₀, hm₀_mem, hm₀_min⟩ :=
    Finset.exists_min_image (B.repr x).support (fun m ↦ ∑ i : σ, (m i : ℕ)) hsupp
  have hm₀_ne : B.repr x m₀ ≠ 0 := Finsupp.mem_support_iff.mp hm₀_mem
  let m₀' : ∀ i : σ, Fin (a i - 1) := fun i ↦
    ⟨a i - 2 - (m₀ i : ℕ), by have := (m₀ i).isLt; have := ha i; omega⟩
  have hpair0 : brieskornPhamResidueTrace a ha ha₀ (x * B m₀') = 0 := by
    simpa using LinearMap.congr_fun hx (B m₀')
  have hprod_eq : x * B m₀' = B.repr x m₀ • B (brieskornPhamSocleIndex ha) := by
    conv_lhs => rw [← B.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i ↦ zero_smul k (B i)),
      Finset.sum_mul, Finset.sum_eq_single m₀]
    · rw [smul_mul_assoc]; congr 1; dsimp only [B]
      simp only [brieskornPhamMilnorBasis_apply, ← map_mul, ← Finset.prod_mul_distrib, ← pow_add]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1; rw [brieskornPhamSocleIndex_val]; dsimp [m₀']
      have := (m₀ i).isLt; have := ha i; omega
    · intro m _ hne
      by_cases hm : m ∈ (B.repr x).support
      · rw [smul_mul_assoc]; suffices hzero : B m * B m₀' = 0 by rw [hzero, smul_zero]
        have hnot_le : ¬ ∀ i : σ, (m i : ℕ) ≤ (m₀ i : ℕ) := fun hall ↦ by
          have hex_lt : ∃ i : σ, (m i : ℕ) < (m₀ i : ℕ) := by
            by_contra! hge; exact hne (funext fun i ↦ Fin.ext (le_antisymm (hall i) (hge i)))
          obtain ⟨i₀, hi₀⟩ := hex_lt
          exact not_le_of_gt
            (Finset.sum_lt_sum (fun i _ ↦ hall i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩) (hm₀_min m hm)
        push Not at hnot_le; obtain ⟨i₀, hi₀⟩ := hnot_le; dsimp only [B]
        simp only [brieskornPhamMilnorBasis_apply, ← map_mul, ← Finset.prod_mul_distrib, ← pow_add]
        rw [RingTheory.mkMilnor_eq_zero_iff]; change _ ∈ jacobianIdeal (brieskornPham a)
        rw [jacobianIdeal_brieskornPham ha₀]
        have hexp : a i₀ - 1 ≤ (m i₀ : ℕ) + (m₀' i₀ : ℕ) := by
          dsimp [m₀']; have := (m₀ i₀).isLt; have := ha i₀; omega
        obtain ⟨q, hq⟩ := (pow_dvd_pow (X i₀ : MvPolynomial σ k) hexp).trans
          (Finset.dvd_prod_of_mem
            (fun i ↦ (X i : MvPolynomial σ k) ^ ((m i : ℕ) + (m₀' i : ℕ)))
            (Finset.mem_univ i₀))
        rw [hq, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, rfl⟩)
      · rw [Finsupp.notMem_support_iff.mp hm, zero_smul, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ m₀) h
  rw [hprod_eq, map_smul] at hpair0; dsimp only [B] at hpair0
  rw [brieskornPhamMilnorBasis_apply, brieskornPhamResidueTrace_monomial, ite_eq_left rfl,
    smul_eq_mul] at hpair0
  exact mul_ne_zero hm₀_ne (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha₀ i)) hpair0
end MvPolynomial
namespace MvPowerSeries
private lemma coeToMvPowerSeries_algHom_self {σ k : Type*} [CommSemiring k]
    (P : MvPolynomial σ k) :
    MvPolynomial.coeToMvPowerSeries.algHom k P = (P : MvPowerSeries σ k) := by
  ext n; simp
/-- Canonical `k`-algebra isomorphism between the polynomial and formal power-series Milnor
algebras of a Brieskorn–Pham singularity. -/
noncomputable def brieskornPhamMilnorAlgEquiv {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha₀ : ∀ i, (a i : k) ≠ 0) :
    MvPolynomial.MilnorAlgebra (MvPolynomial.brieskornPham a : MvPolynomial σ k) ≃ₐ[k]
      MilnorAlgebra (brieskornPham a : MvPowerSeries σ k) := by
  let ι : MvPolynomial σ k →ₐ[k] MilnorAlgebra (brieskornPham a : MvPowerSeries σ k) :=
    (mkMilnor (brieskornPham a)).comp (MvPolynomial.coeToMvPowerSeries.algHom k)
  have hkill : ∀ i : σ, ι (MvPolynomial.pderiv i (MvPolynomial.brieskornPham a)) = 0 := fun i ↦ by
    change mkMilnor (brieskornPham a) (MvPolynomial.coeToMvPowerSeries.algHom k
      (MvPolynomial.pderiv i (MvPolynomial.brieskornPham a))) = 0
    rw [MvPolynomial.pderiv_brieskornPham, map_mul, map_pow]
    have hC : MvPolynomial.coeToMvPowerSeries.algHom k
        (MvPolynomial.C (a i : k) : MvPolynomial σ k) = (C (a i : k) : MvPowerSeries σ k) := by
      rw [coeToMvPowerSeries_algHom_self]; exact MvPolynomial.coe_C (a i : k)
    have hX : MvPolynomial.coeToMvPowerSeries.algHom k (MvPolynomial.X i : MvPolynomial σ k) =
        (X i : MvPowerSeries σ k) := by
      rw [coeToMvPowerSeries_algHom_self]; exact MvPolynomial.coe_X i
    rw [hC, hX, ← pderiv_brieskornPham]; exact RingTheory.mkMilnor_derivation _ _ i
  let φ := RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) (MvPolynomial.brieskornPham a)
    ι hkill
  let B₁ := MvPolynomial.brieskornPhamMilnorBasis (k := k) a ha₀
  let B₂ := brieskornPhamMilnorBasis (k := k) a ha₀
  have hB (m : ∀ i : σ, Fin (a i - 1)) : φ (B₁ m) = B₂ m := by
    dsimp only [B₁, B₂]
    rw [MvPolynomial.brieskornPhamMilnorBasis_apply, brieskornPhamMilnorBasis_apply,
      show φ _ = _ from RingTheory.liftMilnor_mkMilnor _ _ ι hkill _]
    simp only [ι, AlgHom.comp_apply, map_prod, map_pow, coeToMvPowerSeries_algHom_self,
      MvPolynomial.coe_X]
  have heq : φ.toLinearMap = (B₁.equiv B₂ (Equiv.refl _)).toLinearMap :=
    B₁.ext fun m ↦ (hB m).trans (by simp)
  have hbij : Function.Bijective φ.toLinearMap := by
    rw [heq]; exact (B₁.equiv B₂ (Equiv.refl _)).bijective
  exact AlgEquiv.ofBijective φ hbij
@[simp] theorem brieskornPhamMilnorAlgEquiv_mkMilnor {σ k : Type*} [Fintype σ] [Field k]
    (a : σ → ℕ) (ha₀ : ∀ i, (a i : k) ≠ 0) (P : MvPolynomial σ k) :
    brieskornPhamMilnorAlgEquiv a ha₀ (MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a) P) =
      mkMilnor (brieskornPham a) (P : MvPowerSeries σ k) := by
  change RingTheory.liftMilnor (MvPolynomial.pderiv (R := k)) (MvPolynomial.brieskornPham a)
    ((mkMilnor (brieskornPham a)).comp (MvPolynomial.coeToMvPowerSeries.algHom k)) _
    (MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a) P) = _
  rw [RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply, coeToMvPowerSeries_algHom_self]
/-- **Brieskorn–Pham Grothendieck residue trace** on `MvPowerSeries.MilnorAlgebra (brieskornPham a)`
over a field `k`. -/
noncomputable def brieskornPhamResidueTrace {σ k : Type*} [Fintype σ] [Field k] (a : σ → ℕ)
    (ha : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    MilnorAlgebra (brieskornPham a : MvPowerSeries σ k) →ₗ[k] k :=
  (MvPolynomial.brieskornPhamResidueTrace a ha ha₀).comp
    (brieskornPhamMilnorAlgEquiv a ha₀).symm.toLinearMap
theorem brieskornPhamResidueTrace_monomial {σ k : Type*} [Fintype σ] [Field k]
    (a : σ → ℕ) (ha : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) (m : ∀ i : σ, Fin (a i - 1)) :
    brieskornPhamResidueTrace a ha ha₀
        (mkMilnor (brieskornPham a) (∏ i : σ, X i ^ (m i : ℕ))) =
      if m = MvPolynomial.brieskornPhamSocleIndex ha then (∏ i : σ, (a i : k))⁻¹ else 0 := by
  have hsymm : (brieskornPhamMilnorAlgEquiv a ha₀).symm
      (mkMilnor (brieskornPham a) (∏ i : σ, X i ^ (m i : ℕ))) =
      MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a)
        (∏ i : σ, MvPolynomial.X i ^ (m i : ℕ)) := by
    apply (brieskornPhamMilnorAlgEquiv a ha₀).injective
    rw [AlgEquiv.apply_symm_apply, brieskornPhamMilnorAlgEquiv_mkMilnor]
    congr 1; rw [← coeToMvPowerSeries_algHom_self (k := k), map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, coeToMvPowerSeries_algHom_self, MvPolynomial.coe_X]
  rw [brieskornPhamResidueTrace, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hsymm,
    MvPolynomial.brieskornPhamResidueTrace_monomial]
/-- **Nondegeneracy of the Brieskorn–Pham residue trace (`MvPowerSeries`)**:
`brieskornPhamResidueTrace a ha ha₀` is a `GorensteinTrace` over `k`. -/
theorem isGorensteinTrace_brieskornPhamResidueTrace {σ k : Type*} [Fintype σ] [Field k]
    (a : σ → ℕ) (ha : ∀ i, 2 ≤ a i) (ha₀ : ∀ i, (a i : k) ≠ 0) :
    Algebra.IsGorensteinTrace (brieskornPhamResidueTrace a ha ha₀) :=
  (brieskornPhamMilnorAlgEquiv a ha₀).symm.isGorensteinTrace_comp
    (MvPolynomial.isGorensteinTrace_brieskornPhamResidueTrace a ha ha₀)
end MvPowerSeries
namespace SingularityTheory
open TauCeti TauCeti.analyticGerms
section AnalyticBrieskornPham
/-- The analytic Brieskorn–Pham germ `∑_{i=0}^n z_i^{a_i}` at `0 ∈ ℂ^{n + 1}`. -/
noncomputable def brieskornPhamGerm {n : ℕ} (a : Fin (n + 1) → ℕ) :
    analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))) :=
  ∑ i : Fin (n + 1), euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ a i
theorem brieskornPhamGerm_def {n : ℕ} (a : Fin (n + 1) → ℕ) :
    brieskornPhamGerm a =
      ∑ i : Fin (n + 1),
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ a i := by rfl
@[simp, grind =] theorem partialDeriv_brieskornPhamGerm {n : ℕ} (a : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) :
    partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) i (brieskornPhamGerm a) =
      algebraMap ℂ _ (a i : ℂ) *
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ (a i - 1) := by
  rw [brieskornPhamGerm_def, map_sum, Finset.sum_eq_single i]
  · rw [Derivation.leibniz_pow, partialDeriv_euclideanCoord, ite_eq_left rfl, smul_eq_mul,
      mul_one, nsmul_eq_mul, map_natCast]
  · intro j _ hji
    rw [Derivation.leibniz_pow, partialDeriv_euclideanCoord, ite_eq_right (Ne.symm hji),
      smul_eq_mul, mul_zero, smul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi
/-- When `∀ i, 1 ≤ a i`, the Jacobian ideal of `brieskornPhamGerm a` in `analyticGerms ℂ 0` is
`Ideal.span {z_i^{a_i - 1}}`. -/
theorem jacobianIdeal_brieskornPhamGerm {n : ℕ} {a : Fin (n + 1) → ℕ} (ha₁ : ∀ i, 1 ≤ a i) :
    RingTheory.jacobianIdeal (partialDeriv 0) (brieskornPhamGerm a) =
      Ideal.span (Set.range fun i : Fin (n + 1) ↦
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ (a i - 1)) := by
  rw [RingTheory.jacobianIdeal_def]
  refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
  · rw [partialDeriv_brieskornPhamGerm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · have hne : (a i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := ha₁ i; omega)
    have hmem : partialDeriv 0 i (brieskornPhamGerm a) ∈
        Ideal.span (Set.range fun j ↦ partialDeriv 0 j (brieskornPhamGerm a)) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [partialDeriv_brieskornPhamGerm] at hmem
    have hmul := Ideal.mul_mem_left _ (algebraMap ℂ _ (a i : ℂ)⁻¹) hmem
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul] at hmul
private noncomputable abbrev GermSpace (n : ℕ) :=
  analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))
private lemma exists_aeval_sub_mem_maximalIdeal_pow {n : ℕ} :
    ∀ (N : ℕ) (φ : GermSpace n), ∃ P : MvPolynomial (Fin (n + 1)) ℂ,
      φ - MvPolynomial.aeval (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))) P ∈
        IsLocalRing.maximalIdeal (GermSpace n) ^ N
  | 0, _ => ⟨0, by simp⟩
  | N + 1, φ => by
    let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
    let c₀ : ℂ := eval (0 : EuclideanSpace ℂ (Fin (n + 1))) φ
    have hmem : φ - algebraMap ℂ _ c₀ ∈ IsLocalRing.maximalIdeal (GermSpace n) := by
      rw [mem_maximalIdeal_iff, map_sub, eval_algebraMap, sub_self]
    rw [maximalIdeal_eq_span_euclideanCoord, Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨q, hq⟩ := hmem
    choose Q hQ using fun i ↦ exists_aeval_sub_mem_maximalIdeal_pow N (q i)
    refine ⟨MvPolynomial.C c₀ + ∑ i : Fin (n + 1), MvPolynomial.X i * Q i, ?_⟩
    have hφ : φ = algebraMap ℂ _ c₀ + ∑ i : Fin (n + 1), q i * z i :=
      (eq_add_of_sub_eq hq.symm).trans (add_comm _ _)
    have hexp : φ - MvPolynomial.aeval z
        (MvPolynomial.C c₀ + ∑ i : Fin (n + 1), MvPolynomial.X i * Q i) =
        ∑ i : Fin (n + 1), z i * (q i - MvPolynomial.aeval z (Q i)) := by
      conv_lhs => rw [hφ]
      simp only [map_add, MvPolynomial.aeval_C, map_sum, map_mul, MvPolynomial.aeval_X]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hexp, pow_succ']
    exact sum_mem fun i _ ↦ Ideal.mul_mem_mul (euclideanCoord_mem_maximalIdeal 0 i) (hQ i)
private lemma maximalIdeal_pow_le_span_euclideanCoord_pow {n : ℕ} (b : Fin (n + 1) → ℕ) :
    IsLocalRing.maximalIdeal (GermSpace n) ^ ((∑ i : Fin (n + 1), b i) + 1) ≤
      Ideal.span (Set.range fun i : Fin (n + 1) ↦
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ b i) := by
  let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  have hpow_span : ∀ k : ℕ, ∀ x ∈ IsLocalRing.maximalIdeal (GermSpace n) ^ k,
      x ∈ Ideal.span (Set.range fun r : Fin k → Fin (n + 1) ↦ ∏ m : Fin k, z (r m)) := by
    intro k; induction k with
    | zero =>
      intro x _; rw [← mul_one x]
      exact Ideal.mul_mem_left _ x (Ideal.subset_span ⟨Fin.elim0, by simp⟩)
    | succ k ih =>
      intro x hx; rw [pow_succ'] at hx
      refine Submodule.mul_induction_on hx (fun u hu v hv ↦ ?_) (fun _ _ h₁ h₂ ↦ add_mem h₁ h₂)
      rw [maximalIdeal_eq_span_euclideanCoord] at hu; have hv' := ih v hv
      refine Submodule.span_induction (fun _ hux ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) hu
      obtain ⟨i, rfl⟩ := hux
      refine Submodule.span_induction (fun _ hvy ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) hv'
      obtain ⟨r, rfl⟩ := hvy; refine Ideal.subset_span ⟨Fin.cons i r, ?_⟩
      dsimp only; rw [Fin.prod_univ_succ]; rfl
  intro x hx; refine Ideal.span_le.mpr ?_ (hpow_span ((∑ i : Fin (n + 1), b i) + 1) x hx)
  rintro _ ⟨r, rfl⟩
  let cnt : Fin (n + 1) → ℕ := fun i ↦ (Finset.univ.filter fun m ↦ r m = i).card
  have hsum_cnt : ∑ i : Fin (n + 1), cnt i = (∑ i : Fin (n + 1), b i) + 1 := by
    simpa [cnt] using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin ((∑ i, b i) + 1)))) (f := r)
      (t := Finset.univ) (fun m _ ↦ Finset.mem_univ (r m))).symm
  have hex : ∃ i : Fin (n + 1), b i ≤ cnt i := by
    by_contra! hlt
    have := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i; omega
  obtain ⟨i₀, hi₀⟩ := hex
  have hprod_eq : (∏ m : Fin ((∑ i, b i) + 1), z (r m)) = ∏ i : Fin (n + 1), z i ^ cnt i := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := r)
      (fun m _ ↦ Finset.mem_univ (r m))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun m hm ↦ show z (r m) = z i by rw [(Finset.mem_filter.mp hm).2],
      Finset.prod_const]
  dsimp only; rw [hprod_eq]
  obtain ⟨q, hq⟩ := (pow_dvd_pow (z i₀) hi₀).trans
    (Finset.dvd_prod_of_mem (fun i ↦ z i ^ cnt i) (Finset.mem_univ i₀))
  rw [hq, mul_comm]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₀, rfl⟩)
private noncomputable def listPartialDeriv {n : ℕ} (m : Fin (n + 1) → ℕ) :
    List (Fin (n + 1)) → (GermSpace n →ₗ[ℂ] GermSpace n)
  | [] => LinearMap.id
  | i :: tl => ((partialDeriv 0 i).toLinearMap ^ m i).comp (listPartialDeriv m tl)
private lemma partialDeriv_pow_mem_span_coord_pow {n : ℕ} (i j : Fin (n + 1)) :
    ∀ (k r : ℕ) {φ : GermSpace n},
      φ ∈ Ideal.span {euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ r} →
      ((partialDeriv 0 j).toLinearMap ^ k) φ ∈
        Ideal.span {euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^
          (if j = i then r - k else r)}
  | 0, r, _, hφ => by simpa using hφ
  | k + 1, r, φ, hφ => by
    let z := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
    rw [pow_succ']
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (partialDeriv_pow_mem_span_coord_pow i j k r hφ)
    change partialDeriv 0 j (((partialDeriv 0 j).toLinearMap ^ k) φ) ∈ _
    rw [hq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    set s := if j = i then r - k else r
    by_cases hji : j = i
    · subst hji; rw [show (if j = j then r - (k + 1) else r) = s - 1 by simp [s]; omega]
      rcases s with _ | s'
      · simp
      · rw [Nat.add_sub_cancel, Derivation.leibniz_pow, Nat.add_sub_cancel,
          partialDeriv_euclideanCoord, ite_eq_left rfl, smul_eq_mul, mul_one, nsmul_eq_mul]
        refine add_mem (by rw [pow_succ, mul_assoc]; exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩) ?_
        rw [show q * (↑(s' + 1) * z j ^ s') = z j ^ s' * (q * ↑(s' + 1)) by ring]
        exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [show (if j = i then r - (k + 1) else r) = s by simp [s, hji]]
      have h0 : partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) j (z i ^ s) = 0 := by
        rcases s with _ | s'
        · simp
        · rw [Derivation.leibniz_pow, partialDeriv_euclideanCoord, ite_eq_right hji,
            smul_eq_mul, mul_zero, smul_zero]
      rw [h0, mul_zero, add_zero]; exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
private lemma listPartialDeriv_mem_maximalIdeal_of_pow {n : ℕ} (m : Fin (n + 1) → ℕ)
    (i : Fin (n + 1)) :
    ∀ (l : List (Fin (n + 1))), l.Nodup → ∀ (r : ℕ) {φ : GermSpace n},
      φ ∈ Ideal.span {euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ r} →
      listPartialDeriv m l φ ∈
        Ideal.span {euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^
          (if i ∈ l then r - m i else r)}
  | [], _, r, _, hφ => by simpa [listPartialDeriv] using hφ
  | j :: tl, hnd, r, φ, hφ => by
    obtain ⟨hj_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hhd := partialDeriv_pow_mem_span_coord_pow i j (m j) (if i ∈ tl then r - m i else r)
      (listPartialDeriv_mem_maximalIdeal_of_pow m i tl hnd_tl r hφ)
    change ((partialDeriv 0 j).toLinearMap ^ m j) (listPartialDeriv m tl φ) ∈ _
    by_cases hji : j = i
    · subst hji; simpa [hj_not] using hhd
    · rwa [show (if j = i then (if i ∈ tl then r - m i else r) - m j
        else if i ∈ tl then r - m i else r) =
        if i ∈ j :: tl then r - m i else r by simp [hji, Ne.symm hji]] at hhd
private lemma partialDeriv_pow_coord_pow {n : ℕ} (i : Fin (n + 1)) :
    ∀ (k r : ℕ), ((partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) i).toLinearMap ^ k)
      (euclideanCoord 0 i ^ r) =
      algebraMap ℂ _ (Nat.descFactorial r k : ℂ) * euclideanCoord 0 i ^ (r - k)
  | 0, r => by simp
  | k + 1, r => by
    rw [pow_succ', mul_apply_eq_comp, partialDeriv_pow_coord_pow i k r]
    change partialDeriv 0 i (algebraMap ℂ (GermSpace n) (Nat.descFactorial r k : ℂ) *
      euclideanCoord 0 i ^ (r - k)) = _
    rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    rcases lt_or_ge r k with hrk | hkr
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hrk,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hrk)]; simp
    · rcases eq_or_lt_of_le hkr with rfl | hlt
      · simp
      · rw [Derivation.leibniz_pow, partialDeriv_euclideanCoord, ite_eq_left rfl, smul_eq_mul,
          mul_one, nsmul_eq_mul, Nat.sub_sub, Nat.descFactorial_succ, Nat.cast_mul, map_mul,
          map_natCast, map_natCast]; ring
private lemma partialDeriv_pow_mul_of_eq_zero {n : ℕ} (i : Fin (n + 1))
    {u : GermSpace n} (hu : partialDeriv 0 i u = 0) :
    ∀ (k : ℕ) (v : GermSpace n),
      ((partialDeriv 0 i).toLinearMap ^ k) (u * v) = u * ((partialDeriv 0 i).toLinearMap ^ k) v
  | 0, _ => rfl
  | k + 1, v => by
    rw [pow_succ', mul_apply_eq_comp, partialDeriv_pow_mul_of_eq_zero i hu k v]
    change partialDeriv 0 i (u * ((partialDeriv 0 i).toLinearMap ^ k) v) = _
    rw [Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]; rfl
private lemma partialDeriv_eq_zero_of_notMem_list_prod {n : ℕ} (i : Fin (n + 1))
    (f : Fin (n + 1) → ℂ) (e : Fin (n + 1) → ℕ) :
    ∀ (l : List (Fin (n + 1))), i ∉ l → partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) i
      ((l.map fun j ↦ algebraMap ℂ _ (f j) *
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) j ^ e j).prod) = 0
  | [], _ => by simp
  | j :: tl, hni => by
    rw [List.mem_cons, not_or] at hni; obtain ⟨hij, hntl⟩ := hni
    rw [List.map_cons, List.prod_cons, Derivation.leibniz,
      partialDeriv_eq_zero_of_notMem_list_prod i f e tl hntl, smul_zero, zero_add]
    have hj0 : partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) i
        (algebraMap ℂ _ (f j) *
          euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) j ^ e j) = 0 := by
      rw [← Algebra.smul_def, Derivation.map_smul]
      rcases e j with _ | s
      · simp
      · rw [Derivation.leibniz_pow, partialDeriv_euclideanCoord, ite_eq_right hij,
          smul_eq_mul, mul_zero, smul_zero, smul_zero]
    rw [hj0, smul_zero]
private lemma listPartialDeriv_coord_list_prod {n : ℕ} (m m' : Fin (n + 1) → ℕ) :
    ∀ (l : List (Fin (n + 1))), l.Nodup → listPartialDeriv m l
        ((l.map fun j ↦ euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) j ^ m' j).prod) =
      (l.map fun j ↦ algebraMap ℂ _ (Nat.descFactorial (m' j) (m j) : ℂ) *
        euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) j ^ (m' j - m j)).prod
  | [], _ => by simp [listPartialDeriv]
  | i :: tl, hnd => by
    obtain ⟨hi_not, hnd_tl⟩ := List.nodup_cons.mp hnd
    have hcomm_tl : ∀ l' : List (Fin (n + 1)), i ∉ l' → ∀ v, listPartialDeriv m l'
        (euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^ m' i * v) =
        euclideanCoord 0 i ^ m' i * listPartialDeriv m l' v := by
      intro l'; induction l' with
      | nil => intro _ _; rfl
      | cons j l'' ihl =>
        intro hin v; rw [List.mem_cons, not_or] at hin; obtain ⟨hij, hin'⟩ := hin
        have h0 : partialDeriv (0 : EuclideanSpace ℂ (Fin (n + 1))) j
            (euclideanCoord 0 i ^ m' i) = 0 := by
          rcases m' i with _ | s
          · simp
          · rw [Derivation.leibniz_pow, partialDeriv_euclideanCoord, ite_eq_right (Ne.symm hij),
              smul_eq_mul, mul_zero, smul_zero]
        simp only [listPartialDeriv, LinearMap.comp_apply, ihl hin' v,
          partialDeriv_pow_mul_of_eq_zero j h0]
    simp only [List.map_cons, List.prod_cons, listPartialDeriv, LinearMap.comp_apply]
    rw [hcomm_tl tl hi_not, listPartialDeriv_coord_list_prod m m' tl hnd_tl]
    have h0_tl := partialDeriv_eq_zero_of_notMem_list_prod i
      (fun j ↦ (Nat.descFactorial (m' j) (m j) : ℂ)) (fun j ↦ m' j - m j) tl hi_not
    rw [mul_comm (euclideanCoord 0 i ^ m' i), partialDeriv_pow_mul_of_eq_zero i h0_tl,
      partialDeriv_pow_coord_pow, mul_comm]
/-- Canonical `ℂ`-algebra isomorphism between the polynomial and analytic-germ Milnor algebras of
a Brieskorn–Pham singularity (`∀ i, 1 ≤ a i`). -/
noncomputable def brieskornPhamGermMilnorAlgEquiv {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) :
    MvPolynomial.MilnorAlgebra (MvPolynomial.brieskornPham a : MvPolynomial (Fin (n + 1)) ℂ) ≃ₐ[ℂ]
      RingTheory.MilnorAlgebra (partialDeriv 0) (brieskornPhamGerm a) := by
  have ha₀ : ∀ i : Fin (n + 1), (a i : ℂ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (by have := ha₁ i; omega)
  let O := analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let z : Fin (n + 1) → O := euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let ev0 : O →ₐ[ℂ] ℂ := eval (0 : EuclideanSpace ℂ (Fin (n + 1)))
  let ev : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] O := MvPolynomial.aeval z
  have hkill : ∀ i : Fin (n + 1),
      (RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)).comp ev
        (MvPolynomial.pderiv i (MvPolynomial.brieskornPham a)) = 0 := fun i ↦ by
    rw [AlgHom.comp_apply, MvPolynomial.pderiv_brieskornPham, map_mul, MvPolynomial.aeval_C,
      map_pow, MvPolynomial.aeval_X, ← partialDeriv_brieskornPhamGerm]
    exact RingTheory.mkMilnor_derivation _ _ i
  let Φ := RingTheory.liftMilnor (MvPolynomial.pderiv (R := ℂ)) (MvPolynomial.brieskornPham a)
    ((RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)).comp ev) hkill
  have hsurj : Function.Surjective Φ := fun y ↦ by
    obtain ⟨φ, rfl⟩ := RingTheory.mkMilnor_surjective (partialDeriv 0) (brieskornPhamGerm a) y
    obtain ⟨P, hP⟩ := exists_aeval_sub_mem_maximalIdeal_pow ((∑ i : Fin (n + 1), (a i - 1)) + 1) φ
    refine ⟨MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a) P, ?_⟩
    have hΦP : Φ (MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a) P) =
        RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a) (ev P) :=
      RingTheory.liftMilnor_mkMilnor _ _ _ _ P
    rw [hΦP, eq_comm, RingTheory.mkMilnor_eq_iff, jacobianIdeal_brieskornPhamGerm ha₁]
    exact maximalIdeal_pow_le_span_euclideanCoord_pow (fun i ↦ a i - 1) hP
  let B := MvPolynomial.brieskornPhamMilnorBasis (k := ℂ) a ha₀
  have hinj : Function.Injective Φ := by
    let jetMap (m : ∀ i : Fin (n + 1), Fin (a i - 1)) :
        RingTheory.MilnorAlgebra (partialDeriv 0) (brieskornPhamGerm a) →ₗ[ℂ] ℂ :=
      RingTheory.liftMilnorLinear (partialDeriv 0) (brieskornPhamGerm a)
        (ev0.toLinearMap.comp (listPartialDeriv (fun i ↦ (m i : ℕ)) (List.finRange (n + 1))))
        fun x hx ↦ by
          rw [jacobianIdeal_brieskornPhamGerm ha₁, Ideal.mem_span_range_iff_exists_fun] at hx
          obtain ⟨c, rfl⟩ := hx; rw [map_sum]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hci : c i * z i ^ (a i - 1) ∈ Ideal.span {z i ^ (a i - 1)} :=
            Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
          have hmem := listPartialDeriv_mem_maximalIdeal_of_pow (fun j ↦ (m j : ℕ)) i
            (List.finRange (n + 1)) (List.nodup_finRange (n + 1)) (a i - 1) hci
          rw [ite_eq_left (List.mem_finRange i)] at hmem
          obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
          have hexp : a i - 1 - (m i : ℕ) ≠ 0 := by have := (m i).isLt; omega
          rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hq, map_mul,
            map_pow, show ev0 (z i) = 0 from eval_euclideanCoord 0 i, zero_pow hexp, zero_mul]
    have hjet_B (m m' : ∀ i : Fin (n + 1), Fin (a i - 1)) :
        jetMap m (Φ (B m')) =
          if m = m' then ∏ j : Fin (n + 1), ((m j : ℕ).factorial : ℂ) else 0 := by
      classical
      dsimp only [B]; rw [MvPolynomial.brieskornPhamMilnorBasis_apply]
      have hΦm : Φ (MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a)
            (∏ i : Fin (n + 1), MvPolynomial.X i ^ (m' i : ℕ))) =
          RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)
            (ev (∏ i : Fin (n + 1), MvPolynomial.X i ^ (m' i : ℕ))) :=
        RingTheory.liftMilnor_mkMilnor _ _ _ _ _
      rw [hΦm]; simp only [jetMap, RingTheory.liftMilnorLinear_mkMilnor, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply]
      have hev : ev (∏ i : Fin (n + 1), MvPolynomial.X i ^ (m' i : ℕ)) =
          ((List.finRange (n + 1)).map fun j ↦ z j ^ (m' j : ℕ)).prod := by
        simp only [ev, map_prod, map_pow, MvPolynomial.aeval_X]
        rw [Fin.prod_univ_def]
      rw [hev, listPartialDeriv_coord_list_prod _ _ _ (List.nodup_finRange (n + 1)), map_list_prod,
        List.map_map]
      by_cases hmm' : m = m'
      · subst hmm'; rw [ite_eq_left rfl, ← Fin.prod_univ_def]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [ev0, Nat.descFactorial_self]
      · rw [ite_eq_right hmm']
        have hex : ∃ j : Fin (n + 1), m j ≠ m' j := by by_contra! hall; exact hmm' (funext hall)
        obtain ⟨j₀, hj₀⟩ := hex
        refine List.prod_eq_zero (List.mem_map.mpr ⟨j₀, List.mem_finRange j₀, ?_⟩)
        have hev_alg (c : ℂ) : ev0 (algebraMap ℂ O c) = c := eval_algebraMap 0 c
        dsimp only [Function.comp_apply]
        rw [map_mul, hev_alg, map_pow, show ev0 (z j₀) = 0 from eval_euclideanCoord 0 j₀]
        rcases lt_or_gt_of_ne (fun h : (m j₀ : ℕ) = (m' j₀ : ℕ) ↦ hj₀ (Fin.ext h)) with hlt | hgt
        · rw [zero_pow (by omega : (m' j₀ : ℕ) - (m j₀ : ℕ) ≠ 0), mul_zero]
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]
    change Function.Injective Φ.toLinearMap; rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx; rw [Submodule.mem_bot]; apply B.repr.injective; ext m
    rw [map_zero, Finsupp.zero_apply]
    classical
    have h0 : jetMap m (Φ x) = 0 := by
      change jetMap m (Φ.toLinearMap x) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]
    conv_lhs at h0 => rw [← B.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun i ↦ zero_smul ℂ (B i)),
      map_sum, map_sum, Finset.sum_eq_single m] at h0
    · rw [map_smul, map_smul, hjet_B m m, ite_eq_left rfl, smul_eq_mul, mul_eq_zero] at h0
      exact h0.resolve_right (Finset.prod_ne_zero_iff.mpr fun j _ ↦
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · intro m' _ hne; rw [map_smul, map_smul, hjet_B m m', ite_eq_right (Ne.symm hne), smul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ m) h
  exact AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩
@[simp] theorem brieskornPhamGermMilnorAlgEquiv_mkMilnor {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (P : MvPolynomial (Fin (n + 1)) ℂ) :
    brieskornPhamGermMilnorAlgEquiv a ha₁
        (MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a) P) =
      RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)
        (MvPolynomial.aeval (euclideanCoord 0) P) := by
  change RingTheory.liftMilnor (MvPolynomial.pderiv (R := ℂ)) (MvPolynomial.brieskornPham a)
    ((RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)).comp
      (MvPolynomial.aeval (euclideanCoord 0))) _
    (MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a) P) = _
  rw [RingTheory.liftMilnor_mkMilnor, AlgHom.comp_apply]
/-- Monomial box `ℂ`-basis of the analytic Milnor algebra of `brieskornPhamGerm a` (`1 ≤ a i`). -/
noncomputable def brieskornPhamGermMilnorBasis {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) :
    Module.Basis (∀ i : Fin (n + 1), Fin (a i - 1)) ℂ
      (RingTheory.MilnorAlgebra (partialDeriv 0) (brieskornPhamGerm a)) :=
  (MvPolynomial.brieskornPhamMilnorBasis (k := ℂ) a
    (fun i ↦ Nat.cast_ne_zero.mpr (by have := ha₁ i; omega))).map
    (brieskornPhamGermMilnorAlgEquiv a ha₁).toLinearEquiv
@[simp] theorem brieskornPhamGermMilnorBasis_apply {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha₁ : ∀ i, 1 ≤ a i) (m : ∀ i : Fin (n + 1), Fin (a i - 1)) :
    brieskornPhamGermMilnorBasis a ha₁ m =
      RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)
        (∏ i : Fin (n + 1), euclideanCoord 0 i ^ (m i : ℕ)) := by
  simp [brieskornPhamGermMilnorBasis]
/-- **Brieskorn–Pham Milnor number formula (analytic germs)**:
`milnorNumber (partialDeriv 0) (brieskornPhamGerm a) = ∏_i (a_i - 1)`. -/
theorem milnorNumber_brieskornPhamGerm {n : ℕ} (a : Fin (n + 1) → ℕ) (ha₁ : ∀ i, 1 ≤ a i) :
    RingTheory.milnorNumber (partialDeriv 0) (brieskornPhamGerm a) =
      ∏ i : Fin (n + 1), ((a i - 1 : ℕ) : ℕ∞) := by
  have ha₀ : ∀ i : Fin (n + 1), (a i : ℂ) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (by have := ha₁ i; omega)
  rw [RingTheory.milnorNumber_def,
    ← (brieskornPhamGermMilnorAlgEquiv a ha₁).toLinearEquiv.length_eq,
    ← MvPolynomial.milnorNumber_def, MvPolynomial.milnorNumber_brieskornPham a ha₀]
/-- When `∀ i, 2 ≤ a i`, `brieskornPhamGerm a` defines an isolated hypersurface singularity germ at
`0 ∈ ℂ^{n + 1}`. -/
theorem isIsolatedHypersurfaceGerm_brieskornPhamGerm {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, 2 ≤ a i) : IsIsolatedHypersurfaceGerm (brieskornPhamGerm a) := by
  have ha₁ : ∀ i, 1 ≤ a i := fun i ↦ (ha i).trans' (by decide)
  refine ⟨?_, fun i ↦ ?_, ?_⟩
  · rw [brieskornPhamGerm_def, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_pow, eval_euclideanCoord, zero_pow (by have := ha i; omega)]
  · rw [partialDeriv_brieskornPhamGerm, map_mul, eval_algebraMap, map_pow, eval_euclideanCoord,
      zero_pow (by have := ha i; omega), mul_zero]
  · rw [milnorNumber_brieskornPhamGerm a ha₁, ← Nat.cast_prod]
    exact ENat.natCast_lt_top _
/-- **Brieskorn–Pham Grothendieck residue trace** on the analytic Milnor algebra of
`brieskornPhamGerm a` (`∀ i, 2 ≤ a i`). -/
noncomputable def brieskornPhamGermResidueTrace {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, 2 ≤ a i) :
    RingTheory.MilnorAlgebra (partialDeriv 0) (brieskornPhamGerm a) →ₗ[ℂ] ℂ :=
  (MvPolynomial.brieskornPhamResidueTrace (k := ℂ) a ha
    (fun i ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega))).comp
    (brieskornPhamGermMilnorAlgEquiv a (fun i ↦ (ha i).trans' (by decide))).symm.toLinearMap
theorem brieskornPhamGermResidueTrace_monomial {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, 2 ≤ a i) (m : ∀ i : Fin (n + 1), Fin (a i - 1)) :
    brieskornPhamGermResidueTrace a ha
        (RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)
          (∏ i : Fin (n + 1), euclideanCoord 0 i ^ (m i : ℕ))) =
      if m = MvPolynomial.brieskornPhamSocleIndex ha then
        (∏ i : Fin (n + 1), (a i : ℂ))⁻¹ else 0 := by
  have ha₁ : ∀ i, 1 ≤ a i := fun i ↦ (ha i).trans' (by decide)
  have hsymm : (brieskornPhamGermMilnorAlgEquiv a ha₁).symm
      (RingTheory.mkMilnor (partialDeriv 0) (brieskornPhamGerm a)
        (∏ i : Fin (n + 1), euclideanCoord 0 i ^ (m i : ℕ))) =
      MvPolynomial.mkMilnor (MvPolynomial.brieskornPham a)
        (∏ i : Fin (n + 1), MvPolynomial.X i ^ (m i : ℕ)) := by
    apply (brieskornPhamGermMilnorAlgEquiv a ha₁).injective
    rw [AlgEquiv.apply_symm_apply, brieskornPhamGermMilnorAlgEquiv_mkMilnor]; simp
  rw [brieskornPhamGermResidueTrace, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hsymm,
    MvPolynomial.brieskornPhamResidueTrace_monomial]
/-- **Nondegeneracy of the analytic Brieskorn–Pham residue trace**:
`brieskornPhamGermResidueTrace a ha` is a `GorensteinTrace` over `ℂ`. -/
theorem isGorensteinTrace_brieskornPhamGermResidueTrace {n : ℕ} (a : Fin (n + 1) → ℕ)
    (ha : ∀ i, 2 ≤ a i) :
    Algebra.IsGorensteinTrace (brieskornPhamGermResidueTrace a ha) :=
  (brieskornPhamGermMilnorAlgEquiv a
    (fun i ↦ (ha i).trans' (by decide))).symm.isGorensteinTrace_comp
    (MvPolynomial.isGorensteinTrace_brieskornPhamResidueTrace a ha
      (fun i ↦ Nat.cast_ne_zero.mpr (by have := ha i; omega)))
end AnalyticBrieskornPham
section MorseResidueTrace
/-- Pointwise evaluation characterization of nondegeneracy of the Hessian matrix at `0`. -/
theorem isUnit_det_hessian_iff {n : ℕ}
    (f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    IsUnit (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) ↔
      eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) ≠ 0 :=
  isUnit_iff
/-- **Morse Jacobian equality**: for `f ∈ 𝔪²` in `analyticGerms ℂ 0`, the Jacobian ideal equals the
maximal ideal if and only if `det(hessian (partialDeriv 0) f)` is a unit. -/
theorem jacobianIdeal_eq_maximalIdeal_iff_isUnit_det_hessian {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : f ∈ IsLocalRing.maximalIdeal _ ^ 2) :
    RingTheory.jacobianIdeal (partialDeriv 0) f =
        IsLocalRing.maximalIdeal (analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) ↔
      IsUnit (Matrix.det (TauCeti.hessian (partialDeriv 0) f)) := by
  rw [RingTheory.jacobianIdeal_def]
  exact TauCeti.span_range_apply_eq_maximalIdeal_iff_isUnit_det_hessian
    (R := ℂ) (P := analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1))))
    (maximalIdeal_eq_span_euclideanCoord 0) (partialDeriv_euclideanCoord 0) hf
/-- Canonical `ℂ`-algebra isomorphism `MilnorAlgebra (partialDeriv 0) f ≃ₐ[ℂ] ℂ` for a
nondegenerate Morse germ (`f ∈ 𝔪²` and `IsUnit (det H(f))`). -/
noncomputable def morseMilnorAlgEquiv {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : f ∈ IsLocalRing.maximalIdeal _ ^ 2)
    (hH : IsUnit (Matrix.det (TauCeti.hessian (partialDeriv 0) f))) :
    RingTheory.MilnorAlgebra (partialDeriv 0) f ≃ₐ[ℂ] ℂ := by
  have hJ : RingTheory.jacobianIdeal (partialDeriv 0) f = IsLocalRing.maximalIdeal _ :=
    (jacobianIdeal_eq_maximalIdeal_iff_isUnit_det_hessian hf).mpr hH
  let φ := RingTheory.liftMilnor (partialDeriv 0) f
    (eval (0 : EuclideanSpace ℂ (Fin (n + 1)))) fun i ↦ by
      rw [← mem_maximalIdeal_iff, ← hJ]
      exact RingTheory.derivation_mem_jacobianIdeal _ _ i
  exact AlgEquiv.ofAlgHom φ (Algebra.ofId ℂ _)
    (AlgHom.ext fun c ↦ (φ.comp (Algebra.ofId ℂ _)).commutes c)
    (RingTheory.milnorAlgebra_algHom_ext <| AlgHom.ext fun g ↦ by
      simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply, φ,
        RingTheory.liftMilnor_mkMilnor]
      rw [← (RingTheory.mkMilnor (partialDeriv 0) f).commutes (eval 0 g),
        eq_comm, RingTheory.mkMilnor_eq_iff, hJ, mem_maximalIdeal_iff, map_sub, eval_algebraMap,
        sub_self])
@[simp] theorem morseMilnorAlgEquiv_mkMilnor {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : f ∈ IsLocalRing.maximalIdeal _ ^ 2)
    (hH : IsUnit (Matrix.det (TauCeti.hessian (partialDeriv 0) f)))
    (g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    morseMilnorAlgEquiv hf hH (RingTheory.mkMilnor (partialDeriv 0) f g) = eval 0 g := by
  unfold morseMilnorAlgEquiv
  exact RingTheory.liftMilnor_mkMilnor _ _ _ _ g
/-- Every nondegenerate Morse germ has Milnor number `1` and defines an isolated hypersurface
singularity germ. -/
theorem isIsolatedHypersurfaceGerm_and_milnorNumber_eq_one_of_morse {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : f ∈ IsLocalRing.maximalIdeal _ ^ 2)
    (hH : IsUnit (Matrix.det (TauCeti.hessian (partialDeriv 0) f))) :
    IsIsolatedHypersurfaceGerm f ∧ RingTheory.milnorNumber (partialDeriv 0) f = 1 := by
  have hμ : RingTheory.milnorNumber (partialDeriv 0) f = 1 := by
    rw [RingTheory.milnorNumber_def, (morseMilnorAlgEquiv hf hH).toLinearEquiv.length_eq,
      Module.length_eq_one]
  exact ⟨isIsolatedHypersurfaceGerm_iff_mem_maximalIdeal_sq.mpr ⟨hf, by rw [hμ]; norm_num⟩, hμ⟩
/-- **Morse Grothendieck residue trace** on `MilnorAlgebra (partialDeriv 0) f` (`f ∈ 𝔪²`), sending
`[g]` to `(eval 0 (det H(f)))⁻¹ * g(0)`. -/
noncomputable def morseResidueTrace {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : f ∈ IsLocalRing.maximalIdeal _ ^ 2) :
    RingTheory.MilnorAlgebra (partialDeriv 0) f →ₗ[ℂ] ℂ :=
  RingTheory.liftMilnorLinear (partialDeriv 0) f
    ((eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)))⁻¹ •
      (eval (0 : EuclideanSpace ℂ (Fin (n + 1)))).toLinearMap)
    fun g hg ↦ by
      have hm : eval 0 g = 0 :=
        mem_maximalIdeal_iff.mp (RingTheory.jacobianIdeal_le_of_mem_sq (partialDeriv 0) hf hg)
      simp only [LinearMap.smul_apply, AlgHom.toLinearMap_apply, hm, smul_zero]
@[simp] theorem morseResidueTrace_mkMilnor {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : f ∈ IsLocalRing.maximalIdeal _ ^ 2)
    (g : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) :
    morseResidueTrace hf (RingTheory.mkMilnor (partialDeriv 0) f g) =
      (eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)))⁻¹ * eval 0 g := by
  unfold morseResidueTrace; simp
/-- **Nondegeneracy of the Morse Grothendieck residue trace**: when `det H(f)` is a unit in
`analyticGerms ℂ 0`, `morseResidueTrace hf` is a `GorensteinTrace` over `ℂ`. -/
theorem isGorensteinTrace_morseResidueTrace {n : ℕ}
    {f : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))}
    (hf : f ∈ IsLocalRing.maximalIdeal _ ^ 2)
    (hH : IsUnit (Matrix.det (TauCeti.hessian (partialDeriv 0) f))) :
    Algebra.IsGorensteinTrace (morseResidueTrace hf) := by
  let c : ℂ := (eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) f)))⁻¹
  have hc : c ≠ 0 := inv_ne_zero (isUnit_iff.mp hH)
  have hc_tr : Algebra.IsGorensteinTrace (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) := by
    rw [Algebra.isGorensteinTrace_iff_bijective_gorensteinPairing]
    refine ⟨fun x y h ↦ ?_, fun φ ↦ ⟨c⁻¹ * φ 1, LinearMap.ext fun z ↦ ?_⟩⟩
    · simpa [Algebra.gorensteinPairing_apply, hc] using LinearMap.congr_fun h 1
    · simp only [Algebra.gorensteinPairing_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul]
      calc c * (c⁻¹ * φ 1 * z) = (c * c⁻¹) * (z * φ 1) := by ring
        _ = φ z := by rw [mul_inv_cancel₀ hc, one_mul, ← smul_eq_mul, ← map_smul, smul_eq_mul,
          mul_one]
  have heq : morseResidueTrace hf =
      (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).comp (morseMilnorAlgEquiv hf hH).toLinearMap :=
    RingTheory.milnorAlgebra_linearMap_ext (LinearMap.ext fun g ↦ by simp [c])
  rw [heq]; exact (morseMilnorAlgEquiv hf hH).isGorensteinTrace_comp hc_tr
/-- **Consistency between Morse and Brieskorn–Pham residue traces** on the standard quadric
`∑_{i=0}^n z_i²`: `morseResidueTrace` coincides identically with `brieskornPhamGermResidueTrace`. -/
theorem morseResidueTrace_eq_brieskornPhamGermResidueTrace (n : ℕ) :
    morseResidueTrace
        (isIsolatedHypersurfaceGerm_brieskornPhamGerm (n := n) (fun _ ↦ 2)
          (fun _ ↦ le_rfl)).mem_maximalIdeal_sq =
      brieskornPhamGermResidueTrace (n := n) (fun _ ↦ 2) (fun _ ↦ le_rfl) := by
  set a : Fin (n + 1) → ℕ := fun _ ↦ 2 with ha_def
  have ha : ∀ i, 2 ≤ a i := fun _ ↦ le_rfl
  have hH_diag : TauCeti.hessian (partialDeriv 0) (brieskornPhamGerm a) =
      Matrix.diagonal fun _ : Fin (n + 1) ↦
        (2 : analyticGerms ℂ (0 : EuclideanSpace ℂ (Fin (n + 1)))) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [TauCeti.hessian_apply, partialDeriv_brieskornPhamGerm, ha_def]
    dsimp only
    rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat, ← Algebra.smul_def,
      Derivation.map_smul, partialDeriv_euclideanCoord, Matrix.diagonal_apply]
    split_ifs with hij <;> simp [Algebra.smul_def, map_ofNat]
  have hdet : eval 0 (Matrix.det (TauCeti.hessian (partialDeriv 0) (brieskornPhamGerm a))) =
      (2 : ℂ) ^ (n + 1) := by rw [hH_diag, Matrix.det_diagonal, map_prod]; simp [map_ofNat]
  refine (brieskornPhamGermMilnorBasis a (fun _ ↦ by decide)).ext fun m ↦ ?_
  have hm0 : m = MvPolynomial.brieskornPhamSocleIndex ha := by
    funext i; apply Fin.ext; have hlt : (m i : ℕ) < 1 := (m i).isLt
    rw [MvPolynomial.brieskornPhamSocleIndex_val]; dsimp [a]; omega
  subst hm0
  rw [brieskornPhamGermMilnorBasis_apply, morseResidueTrace_mkMilnor,
    brieskornPhamGermResidueTrace_monomial, ite_eq_left rfl, hdet]
  have hprod1 : (∏ i : Fin (n + 1), euclideanCoord (0 : EuclideanSpace ℂ (Fin (n + 1))) i ^
      (MvPolynomial.brieskornPhamSocleIndex ha i : ℕ)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by simp [a]
  rw [hprod1, map_one, mul_one, Finset.prod_const, Finset.card_fin]; rfl
end MorseResidueTrace
end SingularityTheory
end BrieskornPhamResidueTraces
