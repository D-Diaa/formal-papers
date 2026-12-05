module

public import PaperLib.NumberTheory.HermitianLattices.AnisotropicLattices
public import PaperLib.NumberTheory.HermitianLattices.DyadicNormDefect
public import PaperLib.NumberTheory.HermitianLattices.EichlerTransvections
public import PaperLib.NumberTheory.HermitianLattices.HyperbolicPlanes
public import PaperLib.NumberTheory.HermitianLattices.InverseDifferent
public import PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
public import PaperLib.NumberTheory.HermitianLattices.ScaleNormIdeals
public import PaperLib.NumberTheory.HermitianLattices.UnimodularGram

/-!
# Inverse-Different Hyperbolic Lattices and Shimura–Jacobowitz Classification

This headline module synthesizes all Layer-1 foundations (`InvolutiveDvr`, `UnimodularGram`,
`ScaleNormIdeals`, `HyperbolicPlanes`, `EichlerTransvections`, `InverseDifferent`,
`AnisotropicLattices`) with `DyadicNormDefect` into the characteristic-free theory of
inverse-different hyperbolic lattices, isotropic plane splittings without division by `2`,
Shimura--Jacobowitz Eichler orthogonal decompositions, and unitary orbit uniqueness of maximal
integral Hermitian lattices (R. Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math.
**84** (1962), 441--465, §§2, 9--12, and G. Shimura, *Arithmetic of Quadratic Forms*, Springer
Monographs in Mathematics, 2010, §14):

1. **Canonical inverse-different hyperbolic lattices**: `invDiffHyperbolicLattice R₀ R E` and
   `scaledInvDiffHyperbolicLattice`, with scale `𝔇_{E/F}⁻¹`, diagonal surjectivity onto `R₀`, and
   `R₀`-norm maximality across characteristic `2` and dyadic wild models.
2. **Characteristic-free maximal isotropic plane splitting (Shimura §14.7)**: automatic dual bound
   `h(y, L) ≤ 𝔇_{E/F}⁻¹`, primitive attainment `h(e, w) = δ(θ)⁻¹`, isotropic completion, and
   orthogonal plane splitting preserving maximal `R₀`-norm lattices.
3. **Shimura--Jacobowitz Eichler decomposition, unitary orbit uniqueness, and dyadic synthesis**:
   inductive Eichler decomposition with unique Witt index and anisotropic kernel isometry class,
   single-orbit unitary transitivity for Witt defect `≤ 1` versus infinite lattice proliferation on
   `H_E`, and synthesis with `DyadicNormDefect`.

## Main declarations

* `invDiffHyperbolicLattice`, `scaledInvDiffHyperbolicLattice`, `ambientHyperbolicSum`,
  `ambientHyperbolicOrthSum`, `multiInvDiffLattice`,
  `ambientScaleSubmodule_invDiffHyperbolicLattice`, `one_mem_diag_invDiffHyperbolicLattice`,
  `isotropic_apply_mem_relInvDifferent`, `isMaximalNormLattice_invDiffHyperbolicLattice`,
  `charTwo_and_dyadicWild_invDiffHyperbolic_witnesses`.
* `exists_dual_inv_rootDiff_of_primitive_isotropic`, `exists_hyperbolic_pair_in_maximalNormLattice`,
  `maximalNormLattice_isotropic_plane_splitting`,
  `shimura_jacobowitz_maximal_lattice_decomposition`,
  `witt_index_and_anisotropic_kernel_isometric`, `unitary_orbit_uniqueness_of_anisotropic_unique`,
  `unitary_orbit_uniqueness_of_anisotropic_finrank_le_one`,
  `unitary_orbit_uniqueness_hyperbolic_maximal_lattices`,
  `unitary_orbit_uniqueness_hermitianHyperbolicForm`,
  `infinite_distinct_maximal_lattices_single_unitary_orbit`,
  `integral_restriction_admissible_and_window`,
  `integral_hyperbolic_cancellation_and_plane_realization`.
-/

@[expose] public section

open scoped Pointwise HermitianLattices.AnisotropicLattices HermitianLattices.DyadicNormDefect
open scoped HermitianLattices.EichlerTransvections HermitianLattices.HyperbolicPlanes
open scoped HermitianLattices.InverseDifferent
open scoped PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
open scoped HermitianLattices.ScaleNormIdeals HermitianLattices.UnimodularGram
open PaperLib.NumberTheory.HermitianLattices
namespace HermitianLattices.DyadicHermitianScale

/-! ### 1. Canonical Inverse-Different Hyperbolic Lattices and Arbitrary-Characteristic Models -/

section InverseDifferentPlanes

/-- Bridge `hermitianHyperbolicForm 1 = hermitianHyperbolicForm E`
(`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
theorem hermitianHyperbolicForm_one_eq (E : Type*) [CommRing E] [StarRing E] :
    HyperbolicPlanes.hermitianHyperbolicForm (1 : E) =
      AnisotropicLattices.hermitianHyperbolicForm E :=
  LinearMap.ext₂ fun u v ↦ by
    rw [HyperbolicPlanes.hermitianHyperbolicForm_apply,
      AnisotropicLattices.hermitianHyperbolicForm_apply, star_one, mul_one, mul_one]

/-- Lattice `𝒪_E ⊕ 𝔇_{E/F}⁻¹` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
def invDiffHyperbolicLattice (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] : Submodule R (E × E) :=
  (1 : Submodule R E).prod (InverseDifferent.relInvDifferent R₀ R E)

/-- Formula for `invDiffHyperbolicLattice` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
theorem invDiffHyperbolicLattice_def (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] : invDiffHyperbolicLattice R₀ R E =
      (1 : Submodule R E).prod (InverseDifferent.relInvDifferent R₀ R E) := rfl

/-- Membership in `invDiffHyperbolicLattice` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
@[scoped simp]
theorem mem_invDiffHyperbolicLattice_iff {R₀ R E : Type*} [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] {u : E × E} :
    u ∈ invDiffHyperbolicLattice R₀ R E ↔
      u.1 ∈ (1 : Submodule R E) ∧ u.2 ∈ InverseDifferent.relInvDifferent R₀ R E :=
  Submodule.mem_prod

/-- Scaled lattice `(a • 𝒪_E) ⊕ (a⁻¹ • 𝔇⁻¹)` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
def scaledInvDiffHyperbolicLattice (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] (a : Eˣ) : Submodule R (E × E) :=
  (invDiffHyperbolicLattice R₀ R E).map
    ((AnisotropicLattices.hyperbolicScaleEquiv a).restrictScalars R).toLinearMap

/-- `scaledInvDiffHyperbolicLattice` formula (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
theorem scaledInvDiffHyperbolicLattice_def (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] (a : Eˣ) :
    scaledInvDiffHyperbolicLattice R₀ R E a = (invDiffHyperbolicLattice R₀ R E).map
      ((AnisotropicLattices.hyperbolicScaleEquiv a).restrictScalars R).toLinearMap := rfl

/-- Scaling by `1` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
@[simp]
theorem scaledInvDiffHyperbolicLattice_one (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] :
    scaledInvDiffHyperbolicLattice R₀ R E 1 = invDiffHyperbolicLattice R₀ R E := by
  rw [scaledInvDiffHyperbolicLattice_def]
  ext ⟨u₁, u₂⟩
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
    AnisotropicLattices.hyperbolicScaleEquiv_apply, Units.val_one, inv_one, one_mul, Prod.mk.eta,
    exists_eq_right]

/-- Ambient `r`-plane sum `H_E^{⊥ r}` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
def ambientHyperbolicSum (E : Type*) [CommRing E] [StarRing E] (r : ℕ) :
    (Fin r → E × E) →ₗ⋆[E] (Fin r → E × E) →ₗ[E] E :=
  DyadicNormDefect.multiHyperbolicForm (1 : E) r

/-- Evaluation of `ambientHyperbolicSum` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
@[simp]
theorem ambientHyperbolicSum_apply {E : Type*} [CommRing E] [StarRing E] (r : ℕ)
    (f g : Fin r → E × E) : ambientHyperbolicSum E r f g =
      ∑ i : Fin r, AnisotropicLattices.hermitianHyperbolicForm E (f i) (g i) := by
  change DyadicNormDefect.multiHyperbolicForm (1 : E) r f g = _
  rw [DyadicNormDefect.multiHyperbolicForm_apply, hermitianHyperbolicForm_one_eq]

/-- Symmetry of `ambientHyperbolicSum` (`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem isSymm_ambientHyperbolicSum {E : Type*} [CommRing E] [StarRing E] (r : ℕ) :
    (ambientHyperbolicSum E r).IsSymm :=
  DyadicNormDefect.isSymm_multiHyperbolicForm (1 : E) r

/-- Orthogonal sum `H_E^{⊥ r} ⊥ h₀` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
def ambientHyperbolicOrthSum {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (r : ℕ) (h₀ : W →ₗ⋆[E] W →ₗ[E] E) :
    ((Fin r → E × E) × W) →ₗ⋆[E] ((Fin r → E × E) × W) →ₗ[E] E :=
  DyadicNormDefect.iteratedHyperbolicSum (1 : E) r h₀

/-- Formula for `ambientHyperbolicOrthSum` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
theorem ambientHyperbolicOrthSum_def {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] (r : ℕ) (h₀ : W →ₗ⋆[E] W →ₗ[E] E) :
    ambientHyperbolicOrthSum r h₀ = LinearMap.orthSumSesq (ambientHyperbolicSum E r) h₀ := rfl

/-- Evaluation of `ambientHyperbolicOrthSum` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
@[simp]
theorem ambientHyperbolicOrthSum_apply {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] (r : ℕ) (h₀ : W →ₗ⋆[E] W →ₗ[E] E) (p q : (Fin r → E × E) × W) :
    ambientHyperbolicOrthSum r h₀ p q =
      (∑ i : Fin r, AnisotropicLattices.hermitianHyperbolicForm E (p.1 i) (q.1 i)) +
        h₀ p.2 q.2 := by
  rw [ambientHyperbolicOrthSum_def, LinearMap.orthSumSesq_apply, ambientHyperbolicSum_apply]

/-- Symmetry of `H_E^{⊥ r} ⊥ h₀` (`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem isSymm_ambientHyperbolicOrthSum {E W : Type*} [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] (r : ℕ) {h₀ : W →ₗ⋆[E] W →ₗ[E] E} (hh₀ : h₀.IsSymm) :
    (ambientHyperbolicOrthSum r h₀).IsSymm :=
  DyadicNormDefect.isSymm_iteratedHyperbolicSum (1 : E) r hh₀

/-- Lattice `(𝒪_E ⊕ 𝔇⁻¹)^{⊕ r}` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
def multiInvDiffLattice (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E] [StarRing E]
    [Algebra R₀ E] [Algebra R E] (r : ℕ) : Submodule R (Fin r → E × E) :=
  Submodule.pi Set.univ fun _ : Fin r ↦ invDiffHyperbolicLattice R₀ R E

/-- Formula for `multiInvDiffLattice` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
theorem multiInvDiffLattice_def (R₀ R E : Type*) [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] (r : ℕ) : multiInvDiffLattice R₀ R E r =
      Submodule.pi Set.univ fun _ : Fin r ↦ invDiffHyperbolicLattice R₀ R E := rfl

/-- Membership in `multiInvDiffLattice` (`\label{def:dyadic-invdiff-hyperbolic-lattice}`). -/
@[scoped simp]
theorem mem_multiInvDiffLattice_iff {R₀ R E : Type*} [CommRing R₀] [CommRing R] [CommRing E]
    [StarRing E] [Algebra R₀ E] [Algebra R E] {r : ℕ} {f : Fin r → E × E} :
    f ∈ multiInvDiffLattice R₀ R E r ↔ ∀ i : Fin r, f i ∈ invDiffHyperbolicLattice R₀ R E := by
  rw [multiInvDiffLattice_def]
  exact ⟨fun hf i ↦ hf i trivial, fun hf i _ ↦ hf i⟩

private theorem quadraticStarOrder_star_algebraMap {R₀ R E : Type*} [CommRing R₀] [CommRing R]
    [Field E] [StarRing E] [Algebra R₀ E] [Algebra R E]
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) (r : R) :
    ∃ r' : R, algebraMap R E r' = star (algebraMap R E r) := by
  obtain ⟨c₀, c₁, hc⟩ := Q.exists_coords r
  obtain ⟨a₀, ha₀⟩ := Submodule.mem_one.mp (Q.algebraMap_mem_one c₀)
  obtain ⟨a₁, ha₁⟩ := Submodule.mem_one.mp (Q.algebraMap_mem_one c₁)
  obtain ⟨g', hg'⟩ := Submodule.mem_one.mp Q.star_gen_mem_one
  refine ⟨a₀ + a₁ * g', ?_⟩
  rw [hc, star_add, star_mul, (Q.isSelfAdjoint_algebraMap c₀).star_eq,
    (Q.isSelfAdjoint_algebraMap c₁).star_eq, map_add, map_mul, ha₀, ha₁, hg']
  ring

private theorem isFullLattice_smul_one {R E : Type*} [CommRing R] [Field E] [Algebra R E] {c : E}
    (hc : c ≠ 0) : AnisotropicLattices.IsFullLattice R E (c • (1 : Submodule R E)) := by
  have hspan : c • (1 : Submodule R E) = Submodule.span R {c} := by
    ext x
    rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_span_singleton]
    refine ⟨?_, fun ⟨r, hr⟩ ↦ ⟨algebraMap R E r, Submodule.mem_one.mpr ⟨r, rfl⟩, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
      exact ⟨r, by rw [Algebra.smul_def, smul_eq_mul, mul_comm]⟩
    · rw [smul_eq_mul, ← hr, Algebra.smul_def, mul_comm]
  rw [hspan]
  refine ⟨Submodule.fg_span_singleton c, eq_top_iff.mpr fun z _ ↦ ?_⟩
  rw [Submodule.span_span_of_tower, Submodule.mem_span_singleton]
  exact ⟨z * c⁻¹, by rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩

private def finConsEquiv (E α : Type*) [Semiring E] [AddCommMonoid α] [Module E α] (r : ℕ) :
    (α × (Fin r → α)) ≃ₗ[E] (Fin (r + 1) → α) :=
  { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
    left_inv := fun p ↦ Prod.ext (by simp) (funext fun i ↦ by simp), right_inv := Fin.cons_self_tail
    map_add' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    map_smul' := fun _ _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }

private def finSuccSplitEquiv (E α M : Type*) [Semiring E] [AddCommMonoid α] [Module E α]
    [AddCommMonoid M] [Module E M] (k : ℕ) :
    ((Fin (k + 1) → α) × M) ≃ₗ[E] (α × ((Fin k → α) × M)) :=
  { toFun := fun u ↦ (u.1 0, (fun i ↦ u.1 i.succ, u.2))
    invFun := fun p ↦ (Fin.cons p.1 p.2.1, p.2.2)
    left_inv := fun u ↦ Prod.ext (Fin.cons_self_tail u.1) rfl
    right_inv := fun p ↦ Prod.ext (by simp) (Prod.ext (funext fun i ↦ by simp) rfl)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
section OrderLatticeProperties
variable {R₀ R E : Type*} [CommRing R₀] [CommRing R] [Field E] [StarRing E]
  [Algebra R₀ E] [Algebra R E]

/-- Generator formula (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem invDiffHyperbolicLattice_eq_smul_prod (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    invDiffHyperbolicLattice R₀ R E = (1 : Submodule R E).prod
      ((InverseDifferent.rootDiff (algebraMap R E Q.gen))⁻¹ • (1 : Submodule R E)) := by
  rw [invDiffHyperbolicLattice_def, Q.relInvDifferent_eq_inv_rootDiff_smul_one]

/-- Fullness of `invDiffHyperbolicLattice` (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem isFullLattice_invDiffHyperbolicLattice (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    AnisotropicLattices.IsFullLattice R E (invDiffHyperbolicLattice R₀ R E) := by
  rw [invDiffHyperbolicLattice_eq_smul_prod Q]
  have h1 : AnisotropicLattices.IsFullLattice R E (1 : Submodule R E) := by
    simpa only [one_smul] using isFullLattice_smul_one (R := R) (one_ne_zero : (1 : E) ≠ 0)
  exact h1.prod (isFullLattice_smul_one (inv_ne_zero Q.rootDiff_gen_ne_zero))

/-- Fullness of scaled lattice (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem isFullLattice_scaledInvDiffHyperbolicLattice
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) (a : Eˣ) :
    AnisotropicLattices.IsFullLattice R E (scaledInvDiffHyperbolicLattice R₀ R E a) :=
  (isFullLattice_invDiffHyperbolicLattice Q).map_linearEquiv
    (AnisotropicLattices.hyperbolicScaleEquiv a)

/-- Norm-boundedness (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem isNormBounded_invDiffHyperbolicLattice (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    AnisotropicLattices.IsNormBounded (InverseDifferent.baseRingSubgroup R₀ E : Set E)
      (AnisotropicLattices.hermitianHyperbolicForm E) (invDiffHyperbolicLattice R₀ R E) := by
  intro u hu
  obtain ⟨hu1, hu2⟩ := mem_invDiffHyperbolicLattice_iff.mp hu
  obtain ⟨r, hr⟩ := Submodule.mem_one.mp hu1
  obtain ⟨r', hr'⟩ := quadraticStarOrder_star_algebraMap Q r
  have hsr' : star (algebraMap R E r') = algebraMap R E r := by rw [hr', star_star]
  have hdiag : AnisotropicLattices.hermitianHyperbolicForm E u u =
      StarAlgebra.starTrace (algebraMap R E r' * u.2) := by
    rw [AnisotropicLattices.hermitianHyperbolicForm_apply, ← hr, ← hr',
      StarAlgebra.starTrace_apply, star_mul, hsr']
  exact hdiag ▸ InverseDifferent.mem_relInvDifferent_iff_forall.mp hu2 r'

/-- Scale equals `relInvDifferent` (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem ambientScaleSubmodule_invDiffHyperbolicLattice
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    ScaleNormIdeals.ambientScaleSubmodule R (AnisotropicLattices.hermitianHyperbolicForm E)
      (invDiffHyperbolicLattice R₀ R E) = InverseDifferent.relInvDifferent R₀ R E := by
  refine le_antisymm (ScaleNormIdeals.ambientScaleSubmodule_le_iff.mpr fun x hx y hy ↦ ?_)
    fun z hz ↦ ?_
  · obtain ⟨hx1, hx2⟩ := mem_invDiffHyperbolicLattice_iff.mp hx
    obtain ⟨hy1, hy2⟩ := mem_invDiffHyperbolicLattice_iff.mp hy
    obtain ⟨rx, hrx⟩ := Submodule.mem_one.mp hx1
    obtain ⟨ry, hry⟩ := Submodule.mem_one.mp hy1
    obtain ⟨rx', hrx'⟩ := quadraticStarOrder_star_algebraMap Q rx
    have hsx2 : star x.2 ∈ InverseDifferent.relInvDifferent R₀ R E :=
      (InverseDifferent.star_mem_invDifferentSubmodule_iff
        (quadraticStarOrder_star_algebraMap Q)).mpr hx2
    rw [AnisotropicLattices.hermitianHyperbolicForm_apply, ← hrx, ← hrx', ← hry,
      mul_comm (star x.2), ← Algebra.smul_def, ← Algebra.smul_def]
    exact (InverseDifferent.relInvDifferent R₀ R E).add_mem
      ((InverseDifferent.relInvDifferent R₀ R E).smul_mem rx' hy2)
      ((InverseDifferent.relInvDifferent R₀ R E).smul_mem ry hsx2)
  · have h10 : ((1 : E), (0 : E)) ∈ invDiffHyperbolicLattice R₀ R E :=
      ⟨Submodule.mem_one.mpr ⟨1, map_one _⟩, (InverseDifferent.relInvDifferent R₀ R E).zero_mem⟩
    have h0z : ((0 : E), z) ∈ invDiffHyperbolicLattice R₀ R E := ⟨(1 : Submodule R E).zero_mem, hz⟩
    have hev : AnisotropicLattices.hermitianHyperbolicForm E (1, 0) (0, z) = z := by simp
    exact hev ▸ ScaleNormIdeals.apply_mem_ambientScaleSubmodule _ h10 h0z

/-- Attainment of norm `1` (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem one_mem_diag_invDiffHyperbolicLattice (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    ∃ u ∈ invDiffHyperbolicLattice R₀ R E,
      AnisotropicLattices.hermitianHyperbolicForm E u u = 1 := by
  let θ := algebraMap R E Q.gen
  refine ⟨(1, θ * (InverseDifferent.rootDiff θ)⁻¹),
    ⟨Submodule.mem_one.mpr ⟨1, map_one _⟩, Q.gen_mul_inv_rootDiff_mem_relInvDifferent⟩, ?_⟩
  rw [AnisotropicLattices.hermitianHyperbolicForm_apply, star_one, one_mul, mul_one,
    ← StarAlgebra.starTrace_apply]
  exact InverseDifferent.starTrace_mul_inv_rootDiff Q.star_gen_ne

/-- Diagonal norm surjectivity (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem image_diag_invDiffHyperbolicLattice (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    (fun u ↦ AnisotropicLattices.hermitianHyperbolicForm E u u) ''
        (invDiffHyperbolicLattice R₀ R E : Set (E × E)) =
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) := by
  refine Set.Subset.antisymm (fun _ ⟨u, hu, hEq⟩ ↦
    hEq ▸ isNormBounded_invDiffHyperbolicLattice Q u hu) fun c hc ↦ ?_
  rw [← Q.image_starTrace_relInvDifferent] at hc
  obtain ⟨z, hz, rfl⟩ := hc
  refine ⟨(1, z), ⟨Submodule.mem_one.mpr ⟨1, map_one _⟩, hz⟩, ?_⟩
  dsimp only
  rw [AnisotropicLattices.hermitianHyperbolicForm_apply, star_one, one_mul, mul_one,
    StarAlgebra.starTrace_apply]

/-- **Automatic Isotropic Dual Bound** (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem isotropic_apply_mem_relInvDifferent {V : Type*} [AddCommGroup V] [Module R V] [Module E V]
    [IsScalarTower R E V] (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm) {L : Submodule R V}
    (hnorm : AnisotropicLattices.IsNormBounded (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L)
    {y : V} (hy : y ∈ L) (hy0 : h y y = 0) {x : V} (hx : x ∈ L) :
    h y x ∈ InverseDifferent.relInvDifferent R₀ R E := by
  rw [InverseDifferent.mem_relInvDifferent_iff_forall]
  intro r
  obtain ⟨r', hr'⟩ := quadraticStarOrder_star_algebraMap Q r
  have hmem := (InverseDifferent.baseRingSubgroup R₀ E).sub_mem
    (hnorm (r' • y + x) (L.add_mem (L.smul_mem r' hy) hx)) (hnorm x hx)
  have hpol : h (r' • y + x) (r' • y + x) - h x x =
      StarAlgebra.starTrace (algebraMap R E r * h y x) := by
    have hxy : h x y = star (h y x) := (hsymm.eq y x).symm
    rw [← algebraMap_smul E r' y]
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply,
      starRingEnd_apply, smul_eq_mul, hy0, hxy, hr', star_star, StarAlgebra.starTrace_apply,
      star_mul, mul_zero, zero_add]
    ring
  rwa [hpol] at hmem

/-- Maximality on `H_E` (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem isMaximalNormLattice_invDiffHyperbolicLattice
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    AnisotropicLattices.IsMaximalNormLattice R E (InverseDifferent.baseRingSubgroup R₀ E : Set E)
      (AnisotropicLattices.hermitianHyperbolicForm E) (invDiffHyperbolicLattice R₀ R E) := by
  refine ⟨isFullLattice_invDiffHyperbolicLattice Q, isNormBounded_invDiffHyperbolicLattice Q, ?_⟩
  intro M _ hle hMnorm
  refine le_antisymm (fun u hu ↦ mem_invDiffHyperbolicLattice_iff.mpr ⟨?_, ?_⟩) hle
  · let δ := InverseDifferent.rootDiff (algebraMap R E Q.gen)
    have hf₀ : ((0 : E), δ⁻¹) ∈ M := hle ⟨(1 : Submodule R E).zero_mem,
      Q.relInvDifferent_eq_inv_rootDiff_smul_one ▸
        ⟨1, Submodule.mem_one.mpr ⟨1, map_one _⟩, mul_one _⟩⟩
    have hf₀_mem := isotropic_apply_mem_relInvDifferent Q
      (AnisotropicLattices.isSymm_hermitianHyperbolicForm E) hMnorm hf₀ (by simp) hu
    rw [AnisotropicLattices.hermitianHyperbolicForm_apply, star_zero, zero_mul, zero_add,
      InverseDifferent.star_inv_rootDiff, neg_mul] at hf₀_mem
    have hpos := (InverseDifferent.relInvDifferent R₀ R E).neg_mem hf₀_mem
    rwa [neg_neg, Q.mem_relInvDifferent_iff, ← mul_assoc,
      mul_inv_cancel₀ Q.rootDiff_gen_ne_zero, one_mul] at hpos
  · have he₁ : ((1 : E), (0 : E)) ∈ M := hle ⟨Submodule.mem_one.mpr ⟨1, map_one _⟩,
      (InverseDifferent.relInvDifferent R₀ R E).zero_mem⟩
    simpa only [AnisotropicLattices.hermitianHyperbolicForm_apply, star_one, star_zero, one_mul,
      zero_mul, add_zero] using isotropic_apply_mem_relInvDifferent Q
        (AnisotropicLattices.isSymm_hermitianHyperbolicForm E) hMnorm he₁ (by simp) hu

/-- Scaled maximality on `H_E` (`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem isMaximalNormLattice_scaledInvDiffHyperbolicLattice
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) {a : Eˣ} (ha : IsSelfAdjoint (a : E)) :
    AnisotropicLattices.IsMaximalNormLattice R E (InverseDifferent.baseRingSubgroup R₀ E : Set E)
      (AnisotropicLattices.hermitianHyperbolicForm E)
      (scaledInvDiffHyperbolicLattice R₀ R E a) := by
  rw [scaledInvDiffHyperbolicLattice_def,
    AnisotropicLattices.isMaximalNormLattice_map_unitaryIsometry_iff
      (AnisotropicLattices.hyperbolicScaleEquiv_mem_unitaryIsometrySubgroup ha)]
  exact isMaximalNormLattice_invDiffHyperbolicLattice Q

/-- Multi-plane norm bound (`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem isNormBounded_multiInvDiffLattice (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    (r : ℕ) : AnisotropicLattices.IsNormBounded (InverseDifferent.baseRingSubgroup R₀ E : Set E)
      (ambientHyperbolicSum E r) (multiInvDiffLattice R₀ R E r) := fun f hf ↦ by
  rw [ambientHyperbolicSum_apply]
  exact (InverseDifferent.baseRingSubgroup R₀ E).sum_mem fun i _ ↦
    isNormBounded_invDiffHyperbolicLattice Q (f i) (mem_multiInvDiffLattice_iff.mp hf i)

/-- Multi-plane fullness (`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem isFullLattice_multiInvDiffLattice (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    (r : ℕ) : AnisotropicLattices.IsFullLattice R E (multiInvDiffLattice R₀ R E r) := by
  induction r with
  | zero =>
    have hbot : multiInvDiffLattice R₀ R E 0 = ⊥ :=
      eq_bot_iff.mpr fun f _ ↦ Subsingleton.elim f 0
    exact hbot ▸ AnisotropicLattices.isFullLattice_bot_of_subsingleton R E
  | succ r ih =>
    have hmap : ((invDiffHyperbolicLattice R₀ R E).prod (multiInvDiffLattice R₀ R E r)).map
        ((finConsEquiv E (E × E) r).restrictScalars R).toLinearMap =
        multiInvDiffLattice R₀ R E (r + 1) := by
      refine le_antisymm ?_ fun f hf ↦ ?_
      · rintro _ ⟨⟨u, g⟩, ⟨hu, hg⟩, rfl⟩
        exact mem_multiInvDiffLattice_iff.mpr fun i ↦
          Fin.cases hu (fun j ↦ mem_multiInvDiffLattice_iff.mp hg j) i
      · exact ⟨(f 0, fun j ↦ f j.succ), ⟨mem_multiInvDiffLattice_iff.mp hf 0,
          mem_multiInvDiffLattice_iff.mpr fun j ↦ mem_multiInvDiffLattice_iff.mp hf j.succ⟩,
          Fin.cons_self_tail f⟩
    exact hmap ▸ ((isFullLattice_invDiffHyperbolicLattice Q).prod ih).map_linearEquiv
      (finConsEquiv E (E × E) r)

/-- `multiInvDiffLattice` is maximal on `ambientHyperbolicSum E r`
(`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem isMaximalNormLattice_multiInvDiffLattice
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) (r : ℕ) :
    AnisotropicLattices.IsMaximalNormLattice R E (InverseDifferent.baseRingSubgroup R₀ E : Set E)
      (ambientHyperbolicSum E r) (multiInvDiffLattice R₀ R E r) := by
  refine ⟨isFullLattice_multiInvDiffLattice Q r, isNormBounded_multiInvDiffLattice Q r, ?_⟩
  intro M _ hle hMnorm
  refine le_antisymm (fun g hg ↦ mem_multiInvDiffLattice_iff.mpr fun i ↦ ?_) hle
  have hsingle_mem : ∀ u ∈ invDiffHyperbolicLattice R₀ R E,
      Pi.single i u ∈ multiInvDiffLattice R₀ R E r := fun u hu ↦
    mem_multiInvDiffLattice_iff.mpr fun j ↦ by
      by_cases hij : j = i
      · exact hij ▸ by simpa only [Pi.single_eq_same] using hu
      · simpa only [Pi.single_eq_of_ne hij] using (invDiffHyperbolicLattice R₀ R E).zero_mem
  have hsingle_apply : ∀ (u : E × E) (f : Fin r → E × E),
      ambientHyperbolicSum E r (Pi.single i u) f =
        AnisotropicLattices.hermitianHyperbolicForm E u (f i) := fun u f ↦ by
    rw [ambientHyperbolicSum_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji, map_zero, LinearMap.zero_apply]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  let δ := InverseDifferent.rootDiff (algebraMap R E Q.gen)
  refine mem_invDiffHyperbolicLattice_iff.mpr ⟨?_, ?_⟩
  · have hf₀ := hle (hsingle_mem (0, δ⁻¹) ⟨(1 : Submodule R E).zero_mem,
      Q.relInvDifferent_eq_inv_rootDiff_smul_one ▸
        ⟨1, Submodule.mem_one.mpr ⟨1, map_one _⟩, mul_one _⟩⟩)
    have hmem₀ := isotropic_apply_mem_relInvDifferent Q (isSymm_ambientHyperbolicSum r)
      hMnorm hf₀ (by simp [hsingle_apply]) hg
    rw [hsingle_apply, AnisotropicLattices.hermitianHyperbolicForm_apply, star_zero, zero_mul,
      zero_add, InverseDifferent.star_inv_rootDiff, neg_mul] at hmem₀
    have hpos := (InverseDifferent.relInvDifferent R₀ R E).neg_mem hmem₀
    rwa [neg_neg, Q.mem_relInvDifferent_iff, ← mul_assoc,
      mul_inv_cancel₀ Q.rootDiff_gen_ne_zero, one_mul] at hpos
  · have he₁ := hle (hsingle_mem (1, 0) ⟨Submodule.mem_one.mpr ⟨1, map_one _⟩,
      (InverseDifferent.relInvDifferent R₀ R E).zero_mem⟩)
    simpa only [hsingle_apply, AnisotropicLattices.hermitianHyperbolicForm_apply, star_one,
      star_zero, one_mul, zero_mul, add_zero] using isotropic_apply_mem_relInvDifferent Q
        (isSymm_ambientHyperbolicSum r) hMnorm he₁ (by simp [hsingle_apply]) hg

end OrderLatticeProperties

section ConcreteWitnesses
local instance instFactArtinSchreierZMod2 :
    Fact (∀ r : ZMod 2, r ^ 2 ≠
      algebraMap (ZMod 2) (ZMod 2) 1 + algebraMap (ZMod 2) (ZMod 2) 1 * r) := ⟨by decide⟩

local instance instFactNoRootDyadicGaussian :
    Fact (∀ r : ℚ, r ^ 2 ≠
      algebraMap InverseDifferent.dyadicSubring ℚ (-1) +
        algebraMap InverseDifferent.dyadicSubring ℚ 0 * r) := ⟨fun r hr ↦ by
  have hr' : r ^ 2 = -1 + 0 * r := hr
  nlinarith [sq_nonneg r]⟩

local instance instFactNoRootDyadicSqrtTwo :
    Fact (∀ r : ℚ, r ^ 2 ≠
      algebraMap InverseDifferent.dyadicSubring ℚ 2 +
        algebraMap InverseDifferent.dyadicSubring ℚ 0 * r) := ⟨fun q hq ↦ by
  have hq2 : q ^ 2 = 2 := by
    have hq' : q ^ 2 = 2 + 0 * q := hq
    linarith
  have hmul : ((2 : ℕ) : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
    change (2 : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2
    linear_combination (q.den : ℚ) ^ 2 * hq2.symm + (q * q.den + q.num) * Rat.mul_den_eq_num q
  have hint : ((2 : ℕ) : ℤ) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by exact_mod_cast hmul
  have hnat : 2 * q.den ^ 2 = q.num.natAbs ^ 2 := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs hint
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm).pow 2 2
  have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := ⟨2, by rw [mul_comm, hnat]⟩
  have hden1 : q.den ^ 2 = 1 :=
    Nat.eq_one_of_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1, mul_one, sq] at hnat
  exact Nat.prime_two.prime.not_isSquare ⟨q.num.natAbs, hnat⟩⟩

/-- Characteristic-`2` (`𝔽₄ / 𝔽₂`) and dyadic wild (`ℤ_(2)[i]`, `ℤ_(2)[√2]`) witnesses
(`\label{prop:dyadic-invdiff-hyperbolic-properties}`). -/
theorem charTwo_and_dyadicWild_invDiffHyperbolic_witnesses :
    let E₄ := QuadraticAlgebra (ZMod 2) (algebraMap (ZMod 2) (ZMod 2) 1)
      (algebraMap (ZMod 2) (ZMod 2) 1)
    let R₄ := InverseDifferent.quadraticOrderSubring (ZMod 2) (ZMod 2) 1 1
    let E₁ := QuadraticAlgebra ℚ (algebraMap InverseDifferent.dyadicSubring ℚ (-1))
      (algebraMap InverseDifferent.dyadicSubring ℚ 0)
    let R₁ := InverseDifferent.quadraticOrderSubring InverseDifferent.dyadicSubring ℚ (-1) 0
    let E₂ := QuadraticAlgebra ℚ (algebraMap InverseDifferent.dyadicSubring ℚ 2)
      (algebraMap InverseDifferent.dyadicSubring ℚ 0)
    let R₂ := InverseDifferent.quadraticOrderSubring InverseDifferent.dyadicSubring ℚ 2 0
    AnisotropicLattices.IsMaximalNormLattice R₄ E₄
        (InverseDifferent.baseRingSubgroup (ZMod 2) E₄ : Set E₄)
        (AnisotropicLattices.hermitianHyperbolicForm E₄)
        (invDiffHyperbolicLattice (ZMod 2) R₄ E₄) ∧
      ScaleNormIdeals.ambientScaleSubmodule R₄ (AnisotropicLattices.hermitianHyperbolicForm E₄)
        (invDiffHyperbolicLattice (ZMod 2) R₄ E₄) = 1 ∧
      AnisotropicLattices.IsMaximalNormLattice R₁ E₁
        (InverseDifferent.baseRingSubgroup InverseDifferent.dyadicSubring E₁ : Set E₁)
        (AnisotropicLattices.hermitianHyperbolicForm E₁)
        (invDiffHyperbolicLattice InverseDifferent.dyadicSubring R₁ E₁) ∧
      ScaleNormIdeals.ambientScaleSubmodule R₁ (AnisotropicLattices.hermitianHyperbolicForm E₁)
        (invDiffHyperbolicLattice InverseDifferent.dyadicSubring R₁ E₁) =
        ((1 + InverseDifferent.dyadicGaussianOrder.gen).1⁻¹ ^ 2) • 1 ∧
      AnisotropicLattices.IsMaximalNormLattice R₂ E₂
        (InverseDifferent.baseRingSubgroup InverseDifferent.dyadicSubring E₂ : Set E₂)
        (AnisotropicLattices.hermitianHyperbolicForm E₂)
        (invDiffHyperbolicLattice InverseDifferent.dyadicSubring R₂ E₂) ∧
      ScaleNormIdeals.ambientScaleSubmodule R₂ (AnisotropicLattices.hermitianHyperbolicForm E₂)
        (invDiffHyperbolicLattice InverseDifferent.dyadicSubring R₂ E₂) =
        (InverseDifferent.dyadicSqrtTwoOrder.gen.1⁻¹ ^ 3) • 1 :=
  ⟨isMaximalNormLattice_invDiffHyperbolicLattice InverseDifferent.artinSchreierF4Order,
    (ambientScaleSubmodule_invDiffHyperbolicLattice InverseDifferent.artinSchreierF4Order).trans
      InverseDifferent.relInvDifferent_artinSchreierF4.2,
    isMaximalNormLattice_invDiffHyperbolicLattice InverseDifferent.dyadicGaussianOrder,
    (ambientScaleSubmodule_invDiffHyperbolicLattice InverseDifferent.dyadicGaussianOrder).trans
      InverseDifferent.relInvDifferent_dyadicGaussian.2,
    isMaximalNormLattice_invDiffHyperbolicLattice InverseDifferent.dyadicSqrtTwoOrder,
    (ambientScaleSubmodule_invDiffHyperbolicLattice InverseDifferent.dyadicSqrtTwoOrder).trans
      InverseDifferent.relInvDifferent_dyadicSqrtTwo.2⟩
end ConcreteWitnesses
end InverseDifferentPlanes

/-! ### 2. Characteristic-Free Isotropic Plane Splitting and Shimura–Jacobowitz Classification -/
private theorem isFullLattice_of_prod_right {R E V₁ V₂ : Type*} [CommRing R] [Field E]
    [AddCommGroup V₁] [Module R V₁] [Module E V₁] [AddCommGroup V₂] [Module R V₂] [Module E V₂]
    {L₁ : Submodule R V₁} {L₂ : Submodule R V₂}
    (hprod : AnisotropicLattices.IsFullLattice R E (L₁.prod L₂)) :
    AnisotropicLattices.IsFullLattice R E L₂ := by
  have hmap_snd : (L₁.prod L₂).map (LinearMap.snd R V₁ V₂) = L₂ := by
    ext y
    exact ⟨fun ⟨p, hp, hp2⟩ ↦ hp2 ▸ hp.2, fun hy ↦ ⟨(0, y), ⟨L₁.zero_mem, hy⟩, rfl⟩⟩
  refine ⟨hmap_snd ▸ hprod.1.map _, eq_top_iff.mpr fun y _ ↦ ?_⟩
  have hmem : ((0 : V₁), y) ∈ Submodule.span E ((L₁.prod L₂ : Submodule R (V₁ × V₂)) : Set _) :=
    hprod.2.symm ▸ Submodule.mem_top
  have himg := Submodule.mem_map_of_mem (f := LinearMap.snd E V₁ V₂) hmem
  rw [LinearMap.map_span] at himg
  refine Submodule.span_mono ?_ himg
  rintro _ ⟨p, hp, rfl⟩
  exact hp.2

private theorem isMaximalNormLattice_map_equiv {R E V₁ V₂ : Type*} [CommRing R] [Field E]
    [StarRing E] [Algebra R E] [AddCommGroup V₁] [Module R V₁] [Module E V₁] [IsScalarTower R E V₁]
    [AddCommGroup V₂] [Module R V₂] [Module E V₂] [IsScalarTower R E V₂] {I₀ : Set E}
    {h₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {h₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E} (φ : V₁ ≃ₗ[E] V₂)
    (hφ : ∀ x y : V₁, h₂ (φ x) (φ y) = h₁ x y) {L : Submodule R V₁}
    (hL : AnisotropicLattices.IsMaximalNormLattice R E I₀ h₁ L) :
    AnisotropicLattices.IsMaximalNormLattice R E I₀ h₂
      (L.map (φ.restrictScalars R).toLinearMap) := by
  refine ⟨hL.1.map_linearEquiv φ, fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸ (hφ x x).symm ▸ hL.2.1 x hx,
    fun M hM_full hle hM_norm ↦ ?_⟩
  let M' : Submodule R V₁ := M.map (φ.symm.restrictScalars R).toLinearMap
  have hM'_norm : AnisotropicLattices.IsNormBounded I₀ h₁ M' := fun _ ⟨y, hy, hyx⟩ ↦
    hyx ▸ ((φ.apply_symm_apply y ▸ hφ (φ.symm y) (φ.symm y)) ▸ hM_norm y hy)
  have hEq' : M' = L := hL.2.2 M' (hM_full.map_linearEquiv φ.symm)
    (fun x hx ↦ ⟨φ x, hle ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩) hM'_norm
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply]
  exact ⟨fun hy ↦ ⟨φ.symm y, hEq' ▸ ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hle ⟨x, hx, rfl⟩⟩
section DvrMaximalClassification
variable {R₀ R E : Type*} [CommRing R₀] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [StarRing R] [Field E] [StarRing E] [Algebra R₀ E] [Algebra R E] [IsFractionRing R E]
  [StarModule R E]
omit [CommRing R₀] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R₀ E] [IsFractionRing R E] in
private theorem star_algebraMap_eq (r : R) :
    star (algebraMap R E r) = algebraMap R E (star r) := by
  calc star (algebraMap R E r) = star (r • (1 : E)) := by rw [Algebra.algebraMap_eq_smul_one]
    _ = star r • (1 : E) := by rw [star_smul, star_one]
    _ = algebraMap R E (star r) := (Algebra.algebraMap_eq_smul_one (A := E) (star r)).symm

/-- **Primitive Isotropic Dual Attainment**: primitive isotropic `e ∈ L` achieves `h e w = δ⁻¹`
(`\label{thm:dyadic-maximal-isotropic-splitting}`). -/
theorem exists_dual_inv_rootDiff_of_primitive_isotropic {V : Type*} [AddCommGroup V] [Module R V]
    [Module E V] [IsScalarTower R E V] (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm) {L : Submodule R V}
    (hmax : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L)
    {e : V} (hprim : AnisotropicLattices.IsPrimitiveInLattice R E L e) (he0 : h e e = 0) :
    ∃ w ∈ L, h e w = (InverseDifferent.rootDiff (algebraMap R E Q.gen))⁻¹ := by
  let δ := InverseDifferent.rootDiff (algebraMap R E Q.gen)
  let J : Ideal R := (L.map ((h e).restrictScalars R)).comap (LinearMap.toSpanSingleton R E δ⁻¹)
  suffices hJ : J = ⊤ by
    obtain ⟨w, hw, hew⟩ : (1 : R) ∈ J := hJ.symm ▸ Submodule.mem_top
    rw [LinearMap.toSpanSingleton_apply, one_smul] at hew
    exact ⟨w, hw, hew⟩
  by_contra hJ_ne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hJ_le : J ≤ Ideal.span {ϖ} := hϖ.maximalIdeal_eq ▸ IsLocalRing.le_maximalIdeal hJ_ne
  let π : E := algebraMap R E ϖ
  have hπ_ne : π ≠ 0 := fun h0 ↦
    hϖ.ne_zero (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  have hdiv : ∀ x ∈ L, ∃ z ∈ InverseDifferent.relInvDifferent R₀ R E, h e x = π * z := by
    intro x hx
    have hmem := isotropic_apply_mem_relInvDifferent Q hsymm hmax.2.1 hprim.1 he0 hx
    rw [Q.relInvDifferent_eq_inv_rootDiff_smul_one, Submodule.mem_smul_pointwise_iff_exists] at hmem
    obtain ⟨y, hy, hy_eq⟩ := hmem
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hy
    have hrJ : r ∈ J := ⟨x, hx, by
      change h e x = (LinearMap.toSpanSingleton R E δ⁻¹) r
      rw [← hy_eq, LinearMap.toSpanSingleton_apply, smul_eq_mul, Algebra.smul_def, mul_comm]⟩
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp (hJ_le hrJ)
    refine ⟨δ⁻¹ * algebraMap R E s, ?_, ?_⟩
    · rw [Q.relInvDifferent_eq_inv_rootDiff_smul_one, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨algebraMap R E s, Submodule.mem_one.mpr ⟨s, rfl⟩, rfl⟩
    · rw [← hy_eq, smul_eq_mul, map_mul]
      ring
  obtain ⟨u, hu⟩ := DyadicNormDefect.exists_unit_star_eq_mul_of_dvr ϖ
  have hstar_π : star π = algebraMap R E (u : R) * π := by
    change star (algebraMap R E ϖ) = _
    rw [star_algebraMap_eq, hu, map_mul]
  have hsπ_ne : star π ≠ 0 := star_ne_zero.mpr hπ_ne
  have hquot : (star π)⁻¹ * π = algebraMap R E (↑u⁻¹ : R) := by
    have hu_inv : algebraMap R E (u : R) * algebraMap R E (↑u⁻¹ : R) = 1 := by
      rw [← map_mul, u.mul_inv, map_one]
    apply mul_left_cancel₀ hsπ_ne
    rw [mul_inv_cancel_left₀ hsπ_ne, hstar_π]
    linear_combination -π * hu_inv
  let M : Submodule R V := L ⊔ Submodule.span R {π⁻¹ • e}
  have hM_full : AnisotropicLattices.IsFullLattice R E M :=
    ⟨hmax.1.1.sup (Submodule.fg_span_singleton _),
      eq_top_iff.mpr (hmax.1.2 ▸ Submodule.span_mono (SetLike.coe_subset_coe.mpr le_sup_left))⟩
  have hM_norm : AnisotropicLattices.IsNormBounded
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h M := by
    intro m hm
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨z, hz, hex⟩ := hdiv x hx
    have hexpand : h (x + a • (π⁻¹ • e)) (x + a • (π⁻¹ • e)) =
        h x x + StarAlgebra.starTrace (algebraMap R E (star a * ↑u⁻¹) * z) := by
      have ha_smul : a • (π⁻¹ • e) = (algebraMap R E a * π⁻¹) • e := by
        rw [← algebraMap_smul E a, smul_smul]
      have hcross : star (algebraMap R E a * π⁻¹) * h e x = algebraMap R E (star a * ↑u⁻¹) * z := by
        rw [hex, star_mul, star_inv₀, star_algebraMap_eq a, map_mul]
        linear_combination (algebraMap R E (star a) * z) * hquot
      have hcross2 : (algebraMap R E a * π⁻¹) * h x e =
          star (algebraMap R E (star a * ↑u⁻¹) * z) := by
        rw [← hsymm.eq e x, starRingEnd_apply, ← hcross, star_mul, star_star, mul_comm]
      rw [ha_smul]
      simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, map_smul,
        LinearMap.smul_apply, starRingEnd_apply, smul_eq_mul, he0, hcross, hcross2,
        StarAlgebra.starTrace_apply, mul_zero, add_zero]
      ring
    rw [hexpand]
    exact (InverseDifferent.baseRingSubgroup R₀ E).add_mem (hmax.2.1 x hx)
      (InverseDifferent.mem_relInvDifferent_iff_forall.mp hz (star a * ↑u⁻¹))
  have hML : M = L := hmax.2.2 M hM_full le_sup_left hM_norm
  have hmem_L : π⁻¹ • e ∈ L := hML ▸ Submodule.mem_sup_right (Submodule.subset_span rfl)
  obtain ⟨r₀, hr₀⟩ := (hprim.2.2 π⁻¹).mp hmem_L
  exact hϖ.not_isUnit (IsUnit.of_mul_eq_one r₀ (IsFractionRing.injective R E <| by
    rw [map_mul, map_one, hr₀, mul_comm, inv_mul_cancel₀ hπ_ne]))

/-- **Characteristic-Free Isotropic Completion**
(`\label{thm:dyadic-maximal-isotropic-splitting}`). -/
theorem exists_hyperbolic_pair_in_maximalNormLattice {V : Type*} [AddCommGroup V] [Module R V]
    [Module E V] [IsScalarTower R E V] (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm) {L : Submodule R V}
    (hmax : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L)
    {v : V} (hv : v ≠ 0) (hiso : h v v = 0) :
    ∃ e ∈ L, ∃ f ∈ L, h e e = 0 ∧ h f f = 0 ∧
      h e f = (InverseDifferent.rootDiff (algebraMap R E Q.gen))⁻¹ := by
  obtain ⟨_, e, -, hprim, he0⟩ := hmax.1.exists_primitive_isotropic h hv hiso
  obtain ⟨w, hw, hew⟩ := exists_dual_inv_rootDiff_of_primitive_isotropic Q hsymm hmax hprim he0
  obtain ⟨r₀, hr₀⟩ := hmax.2.1 w hw
  obtain ⟨rw, hrw⟩ := Submodule.mem_one.mp (Q.algebraMap_mem_one r₀)
  have hrw_eq : algebraMap R E rw = h w w := hrw.trans hr₀
  let cf : R := star (rw * Q.gen)
  let f : V := w - cf • e
  have hef : h e f = (InverseDifferent.rootDiff (algebraMap R E Q.gen))⁻¹ := by
    rw [show f = w - (algebraMap R E cf) • e by rw [algebraMap_smul], map_sub, map_smul,
      smul_eq_mul, he0, mul_zero, sub_zero, hew]
  refine ⟨e, hprim.1, f, L.sub_mem hw (L.smul_mem cf hprim.1), he0, ?_, hef⟩
  let θ := algebraMap R E Q.gen
  let δ := InverseDifferent.rootDiff θ
  have hcf_E : algebraMap R E cf = h w w * star θ := by
    change algebraMap R E (star (rw * Q.gen)) = h w w * star θ
    rw [← star_algebraMap_eq, map_mul, star_mul, hrw_eq, ← hr₀,
      (Q.isSelfAdjoint_algebraMap r₀).star_eq]
    ring
  have hww_sa : star (h w w) = h w w := hr₀ ▸ (Q.isSelfAdjoint_algebraMap r₀).star_eq
  have hwe : h w e = -δ⁻¹ := by
    rw [← hsymm.eq e w, starRingEnd_apply, hew, InverseDifferent.star_inv_rootDiff]
  have htr1 := InverseDifferent.starTrace_mul_inv_rootDiff Q.star_gen_ne
  rw [StarAlgebra.starTrace_apply, star_mul, InverseDifferent.star_inv_rootDiff] at htr1
  rw [show f = w - (algebraMap R E cf) • e by rw [algebraMap_smul]]
  simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply,
    starRingEnd_apply, smul_eq_mul, he0, hew, hwe, hcf_E, star_mul, star_star, hww_sa, mul_zero,
    sub_zero]
  linear_combination -h w w * htr1

/-- **Characteristic-Free Maximal Isotropic Plane Splitting** (Shimura 2010, §14.7,
`\label{thm:dyadic-maximal-isotropic-splitting}`). -/
theorem maximalNormLattice_isotropic_plane_splitting {V : Type*} [AddCommGroup V] [Module R V]
    [Module E V] [IsScalarTower R E V] (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm) {L : Submodule R V}
    (hmax : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L)
    {v : V} (hv : v ≠ 0) (hiso : h v v = 0) :
    ∃ (W : Submodule E V) (L₁ : Submodule R W) (Φ : ((E × E) × W) ≃ₗ[E] V),
      let hW : W →ₗ⋆[E] W →ₗ[E] E := (h.comp W.subtype).compl₂ W.subtype
      hW.IsSymm ∧
        (∀ p q : (E × E) × W,
          h (Φ p) (Φ q) =
            LinearMap.orthSumSesq (AnisotropicLattices.hermitianHyperbolicForm E) hW p q) ∧
        ((invDiffHyperbolicLattice R₀ R E).prod L₁).map (Φ.restrictScalars R).toLinearMap = L ∧
        AnisotropicLattices.IsMaximalNormLattice R E
          (InverseDifferent.baseRingSubgroup R₀ E : Set E) hW L₁ ∧
        (∀ [FiniteDimensional E V], Module.finrank E W + 2 = Module.finrank E V) := by
  obtain ⟨e, heL, f, hfL, he0, hf0, hef⟩ :=
    exists_hyperbolic_pair_in_maximalNormLattice Q hsymm hmax hv hiso
  let δ := InverseDifferent.rootDiff (algebraMap R E Q.gen)
  have hδ : δ ≠ 0 := Q.rootDiff_gen_ne_zero
  have hfe : h f e = -δ⁻¹ := by
    rw [← hsymm.eq e f, starRingEnd_apply, hef, InverseDifferent.star_inv_rootDiff]
  let U : Submodule E V := Submodule.span E ({e, f} : Set V)
  let W : Submodule E V := U.orthogonalBilin h
  let hW : W →ₗ⋆[E] W →ₗ[E] E := (h.comp W.subtype).compl₂ W.subtype
  have heU : e ∈ U := Submodule.subset_span (Set.mem_insert e {f})
  have hfU : f ∈ U := Submodule.subset_span (Set.mem_insert_of_mem e rfl)
  have hw_orth : ∀ x : V, x - ((-δ * h f x) • e + (h e x * δ) • f) ∈ W := fun x u hu ↦ by
    refine Submodule.span_induction (p := fun u _ ↦
      h u (x - ((-δ * h f x) • e + (h e x * δ) • f)) = 0) ?_ ?_ ?_ ?_ hu
    · rintro u₀ hu₀
      rcases Set.mem_insert_iff.mp hu₀ with hu_e | hu_f
      · rw [hu_e]
        simp only [map_sub, map_add, map_smul, smul_eq_mul, he0, hef, mul_zero, zero_add]
        linear_combination -(h e x) * mul_inv_cancel₀ hδ
      · rw [Set.mem_singleton_iff.mp hu_f]
        simp only [map_sub, map_add, map_smul, smul_eq_mul, hf0, hfe, mul_zero, add_zero]
        linear_combination -(h f x) * mul_inv_cancel₀ hδ
    · rw [map_zero, LinearMap.zero_apply]
    · intro u₁ u₂ _ _ ih₁ ih₂
      rw [map_add, LinearMap.add_apply, ih₁, ih₂, add_zero]
    · intro c u₀ _ ih
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, ih, smul_zero]
  let Φ : ((E × E) × W) ≃ₗ[E] V := {
    toFun := fun p ↦ p.1.1 • e + (p.1.2 * δ) • f + (p.2 : V)
    invFun := fun x ↦ ((-δ * h f x, h e x), ⟨x - ((-δ * h f x) • e + (h e x * δ) • f), hw_orth x⟩)
    left_inv := fun p ↦ by
      have hew : h e (p.2 : V) = 0 := p.2.2 e heU
      have hfw : h f (p.2 : V) = 0 := p.2.2 f hfU
      have hz2 : h e (p.1.1 • e + (p.1.2 * δ) • f + (p.2 : V)) = p.1.2 := by
        simp only [map_add, map_smul, smul_eq_mul, he0, hef, hew, mul_zero, zero_add, add_zero]
        linear_combination p.1.2 * mul_inv_cancel₀ hδ
      have hz1 : -δ * h f (p.1.1 • e + (p.1.2 * δ) • f + (p.2 : V)) = p.1.1 := by
        simp only [map_add, map_smul, smul_eq_mul, hf0, hfe, hfw, mul_zero, add_zero]
        linear_combination p.1.1 * mul_inv_cancel₀ hδ
      refine Prod.ext (Prod.ext hz1 hz2) (Subtype.ext ?_)
      dsimp only
      rw [hz1, hz2, add_sub_cancel_left]
    right_inv := fun x ↦ add_sub_cancel _ x
    map_add' := fun p q ↦ by
      change (p.1.1 + q.1.1) • e + ((p.1.2 + q.1.2) * δ) • f + ((p.2 : V) + (q.2 : V)) =
        (p.1.1 • e + (p.1.2 * δ) • f + (p.2 : V)) + (q.1.1 • e + (q.1.2 * δ) • f + (q.2 : V))
      rw [add_mul, add_smul, add_smul]
      abel
    map_smul' := fun c p ↦ by
      dsimp only [RingHom.id_apply]
      rw [Prod.smul_fst, Prod.smul_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
        mul_assoc, Submodule.coe_smul, smul_add, smul_add, smul_smul, smul_smul] }
  have hΦ_iso : ∀ p q : (E × E) × W, h (Φ p) (Φ q) =
      LinearMap.orthSumSesq (AnisotropicLattices.hermitianHyperbolicForm E) hW p q := fun p q ↦ by
    have hpU : p.1.1 • e + (p.1.2 * δ) • f ∈ U :=
      U.add_mem (U.smul_mem _ heU) (U.smul_mem _ hfU)
    have hqU : q.1.1 • e + (q.1.2 * δ) • f ∈ U :=
      U.add_mem (U.smul_mem _ heU) (U.smul_mem _ hfU)
    have h1 : h (p.1.1 • e + (p.1.2 * δ) • f) (q.2 : V) = 0 := q.2.2 _ hpU
    have h2 : h (p.2 : V) (q.1.1 • e + (q.1.2 * δ) • f) = 0 := by
      rw [← hsymm.eq, starRingEnd_apply, p.2.2 _ hqU, star_zero]
    have hsδ : star δ = -δ := InverseDifferent.star_rootDiff _
    have hhW : hW p.2 q.2 = h (p.2 : V) (q.2 : V) := rfl
    change h ((p.1.1 • e + (p.1.2 * δ) • f) + (p.2 : V))
      ((q.1.1 • e + (q.1.2 * δ) • f) + (q.2 : V)) = _
    rw [map_add, h.map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2, add_zero, zero_add]
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, map_smul, LinearMap.smul_apply,
      starRingEnd_apply, smul_eq_mul, he0, hf0, hef, hfe, star_mul, hsδ, mul_zero, zero_add,
      add_zero, LinearMap.orthSumSesq_apply, AnisotropicLattices.hermitianHyperbolicForm_apply, hhW]
    linear_combination (star p.1.1 * q.1.2 + star p.1.2 * q.1.1) * mul_inv_cancel₀ hδ
  let L₁ : Submodule R W := L.comap (W.subtype.restrictScalars R)
  have hmap_L : ((invDiffHyperbolicLattice R₀ R E).prod L₁).map
      (Φ.restrictScalars R).toLinearMap = L := by
    refine le_antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨⟨⟨z₁, z₂⟩, w⟩, ⟨⟨hz₁, hz₂⟩, hwL⟩, rfl⟩
      obtain ⟨r₁, rfl⟩ := Submodule.mem_one.mp hz₁
      obtain ⟨r₂, hr₂⟩ := Submodule.mem_one.mp (Q.mem_relInvDifferent_iff.mp hz₂)
      change (algebraMap R E r₁) • e + (z₂ * δ) • f + (w : V) ∈ L
      rw [mul_comm z₂ δ, ← hr₂, algebraMap_smul, algebraMap_smul]
      exact L.add_mem (L.add_mem (L.smul_mem r₁ heL) (L.smul_mem r₂ hfL)) hwL
    · have hex : h e x ∈ InverseDifferent.relInvDifferent R₀ R E :=
        isotropic_apply_mem_relInvDifferent Q hsymm hmax.2.1 heL he0 hx
      have hfx : h f x ∈ InverseDifferent.relInvDifferent R₀ R E :=
        isotropic_apply_mem_relInvDifferent Q hsymm hmax.2.1 hfL hf0 hx
      have hz₁_one : -δ * h f x ∈ (1 : Submodule R E) := by
        have hneg := (InverseDifferent.relInvDifferent R₀ R E).neg_mem hfx
        rw [Q.mem_relInvDifferent_iff] at hneg
        simpa only [mul_neg, neg_mul] using hneg
      obtain ⟨r₁, hr₁⟩ := Submodule.mem_one.mp hz₁_one
      obtain ⟨r₂, hr₂⟩ := Submodule.mem_one.mp (Q.mem_relInvDifferent_iff.mp hex)
      have hp_mem : (-δ * h f x) • e + (h e x * δ) • f ∈ L := by
        rw [← hr₁, mul_comm (h e x) δ, ← hr₂, algebraMap_smul, algebraMap_smul]
        exact L.add_mem (L.smul_mem r₁ heL) (L.smul_mem r₂ hfL)
      exact ⟨Φ.symm x, ⟨⟨hz₁_one, hex⟩, L.sub_mem hx hp_mem⟩, Φ.apply_symm_apply x⟩
  have hW_symm : hW.IsSymm := ⟨fun x y ↦ hsymm.eq (x : V) (y : V)⟩
  have hprod_eq : (invDiffHyperbolicLattice R₀ R E).prod L₁ =
      L.map (Φ.symm.restrictScalars R).toLinearMap := by
    rw [← hmap_L]
    ext p
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply]
    exact ⟨fun hp ↦ ⟨Φ p, ⟨p, hp, rfl⟩, Φ.symm_apply_apply p⟩,
      fun ⟨_, ⟨q, hq, rfl⟩, hqp⟩ ↦ (Φ.symm_apply_apply q ▸ hqp) ▸ hq⟩
  have hL₁_full : AnisotropicLattices.IsFullLattice R E L₁ :=
    isFullLattice_of_prod_right (hprod_eq.symm ▸ hmax.1.map_linearEquiv Φ.symm)
  have hL₁_max : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) hW L₁ := by
    refine ⟨hL₁_full, fun w hw ↦ hmax.2.1 (w : V) hw, fun M₁ hM₁_full hle hM₁_norm ↦ ?_⟩
    let M : Submodule R V := ((invDiffHyperbolicLattice R₀ R E).prod M₁).map
      (Φ.restrictScalars R).toLinearMap
    have hM_full : AnisotropicLattices.IsFullLattice R E M :=
      ((isFullLattice_invDiffHyperbolicLattice Q).prod hM₁_full).map_linearEquiv Φ
    have hLM : L ≤ M := hmap_L ▸ Submodule.map_mono (fun p hp ↦ ⟨hp.1, hle hp.2⟩)
    have hM_norm : AnisotropicLattices.IsNormBounded
        (InverseDifferent.baseRingSubgroup R₀ E : Set E) h M := by
      rintro _ ⟨⟨u, m₁⟩, ⟨hu, hm₁⟩, rfl⟩
      change h (Φ (u, m₁)) (Φ (u, m₁)) ∈ _
      rw [hΦ_iso, LinearMap.orthSumSesq_apply]
      exact (InverseDifferent.baseRingSubgroup R₀ E).add_mem
        (isNormBounded_invDiffHyperbolicLattice Q u hu) (hM₁_norm m₁ hm₁)
    have hML : M = L := hmax.2.2 M hM_full hLM hM_norm
    refine le_antisymm (fun m₁ hm₁ ↦ ?_) hle
    have himg : Φ ((0, 0), m₁) ∈ L :=
      hML ▸ ⟨((0, 0), m₁), ⟨(invDiffHyperbolicLattice R₀ R E).zero_mem, hm₁⟩, rfl⟩
    rw [← hmap_L] at himg
    obtain ⟨q, hq, hq_eq⟩ := himg
    have hqm : q.2 = m₁ := congrArg Prod.snd (Φ.injective hq_eq)
    exact hqm ▸ hq.2
  refine ⟨W, L₁, Φ, hW_symm, hΦ_iso, hmap_L, hL₁_max, fun [FiniteDimensional E V] ↦ ?_⟩
  have hdim := LinearEquiv.finrank_eq Φ
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at hdim
  omega

private theorem shimura_jacobowitz_aux (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module R V] [Module E V] [IsScalarTower R E V]
      [FiniteDimensional E V], Module.finrank E V = n →
      ∀ {h : V →ₗ⋆[E] V →ₗ[E] E}, h.IsSymm →
      ∀ {L : Submodule R V},
        AnisotropicLattices.IsMaximalNormLattice R E
          (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L →
        ∃ (r : ℕ) (V₀ : Submodule E V) (L₀ : Submodule R V₀)
          (Ψ : ((Fin r → E × E) × V₀) ≃ₗ[E] V),
          let h₀ : V₀ →ₗ⋆[E] V₀ →ₗ[E] E := (h.comp V₀.subtype).compl₂ V₀.subtype
          2 * r + Module.finrank E V₀ = Module.finrank E V ∧
            AnisotropicLattices.IsAnisotropicHermitian h₀ ∧
            AnisotropicLattices.IsMaximalNormLattice R E
              (InverseDifferent.baseRingSubgroup R₀ E : Set E) h₀ L₀ ∧
            (∀ p q : (Fin r → E × E) × V₀, h (Ψ p) (Ψ q) = ambientHyperbolicOrthSum r h₀ p q) ∧
            ((multiInvDiffLattice R₀ R E r).prod L₀).map (Ψ.restrictScalars R).toLinearMap = L := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ _ _ hdim h hsymm L hmax
    by_cases haniso : AnisotropicLattices.IsAnisotropicHermitian h
    · let V₀ : Submodule E V := ⊤
      let e_top : V ≃ₗ[E] V₀ :=
        { toFun := fun v ↦ ⟨v, trivial⟩, invFun := fun x ↦ (x : V)
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let L₀ : Submodule R V₀ := L.map (e_top.restrictScalars R).toLinearMap
      let Ψ : ((Fin 0 → E × E) × V₀) ≃ₗ[E] V :=
        { toFun := fun p ↦ (p.2 : V), invFun := fun v ↦ (0, ⟨v, trivial⟩)
          left_inv := fun p ↦ Prod.ext (Subsingleton.elim _ _) rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hdim0 : 2 * 0 + Module.finrank E V₀ = Module.finrank E V := by
        simpa only [Nat.mul_zero, Nat.zero_add] using (LinearEquiv.finrank_eq e_top).symm
      refine ⟨0, V₀, L₀, Ψ, hdim0,
        ⟨⟨fun x y ↦ hsymm.eq (x : V) (y : V)⟩, fun x hx ↦ Subtype.ext (haniso.2 (x : V) hx)⟩,
        isMaximalNormLattice_map_equiv e_top (fun _ _ ↦ rfl) hmax, fun p q ↦ ?_, ?_⟩
      · simp only [Ψ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
          ambientHyperbolicOrthSum_apply, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
        rfl
      · refine le_antisymm ?_ fun v hv ↦ ⟨(0, e_top v),
          ⟨mem_multiInvDiffLattice_iff.mpr fun i ↦ Fin.elim0 i, ⟨v, hv, rfl⟩⟩, rfl⟩
        rintro _ ⟨⟨_, y⟩, ⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩
        exact hx
    · have hex_iso : ∃ v : V, v ≠ 0 ∧ h v v = 0 := by
        by_contra hall
        push Not at hall
        exact haniso ⟨hsymm, fun v hv ↦ by_contra fun hne ↦ hall v hne hv⟩
      obtain ⟨v, hv, hiso⟩ := hex_iso
      obtain ⟨W, L₁, Φ, hW_symm, hΦ_iso, hmap_L, hL₁_max, hdimW⟩ :=
        maximalNormLattice_isotropic_plane_splitting Q hsymm hmax hv hiso
      have hW_lt : Module.finrank E W < n := by
        have hd : Module.finrank E W + 2 = Module.finrank E V := hdimW
        omega
      obtain ⟨r', W₀, L₀', Ψ', hdim', haniso', hL₀'_max, hΨ'_iso, hmap_L₁⟩ :=
        ih (Module.finrank E W) hW_lt (rfl : Module.finrank E W = Module.finrank E W) hW_symm
          hL₁_max
      let V₀ : Submodule E V := W₀.map W.subtype
      have hy_W : ∀ y : V₀, (y : V) ∈ W := fun y ↦ by
        obtain ⟨w, -, hw⟩ := y.2
        exact hw ▸ w.2
      have hy_W₀ : ∀ y : V₀, (⟨(y : V), hy_W y⟩ : W) ∈ W₀ := fun y ↦ by
        obtain ⟨w, hw₀, hw⟩ := y.2
        exact (Subtype.ext hw.symm : (⟨(y : V), hy_W y⟩ : W) = w) ▸ hw₀
      let e₀ : W₀ ≃ₗ[E] V₀ :=
        { toFun := fun x ↦ ⟨(x.1 : V), ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨⟨(y : V), hy_W y⟩, hy_W₀ y⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let L₀ : Submodule R V₀ := L₀'.map (e₀.restrictScalars R).toLinearMap
      let Ψ : ((Fin (r' + 1) → E × E) × V₀) ≃ₗ[E] V :=
        (finSuccSplitEquiv E (E × E) V₀ r').trans
          ((LinearEquiv.prodCongr (LinearEquiv.refl E (E × E))
            ((LinearEquiv.prodCongr (LinearEquiv.refl E (Fin r' → E × E)) e₀.symm).trans Ψ')).trans
            Φ)
      have hdim_eq : 2 * (r' + 1) + Module.finrank E V₀ = Module.finrank E V := by
        have he0_dim := LinearEquiv.finrank_eq e₀
        have hd : Module.finrank E W + 2 = Module.finrank E V := hdimW
        omega
      let h₀ : V₀ →ₗ⋆[E] V₀ →ₗ[E] E := (h.comp V₀.subtype).compl₂ V₀.subtype
      have haniso₀ : AnisotropicLattices.IsAnisotropicHermitian h₀ :=
        ⟨⟨fun x y ↦ haniso'.1.eq (e₀.symm x) (e₀.symm y)⟩,
          fun x hx ↦ e₀.symm.injective ((haniso'.2 (e₀.symm x) hx).trans (map_zero _).symm)⟩
      refine ⟨r' + 1, V₀, L₀, Ψ, hdim_eq, haniso₀,
        isMaximalNormLattice_map_equiv e₀ (fun _ _ ↦ rfl) hL₀'_max, fun p q ↦ ?_, ?_⟩
      · change h (Φ (p.1 0, Ψ' (fun i ↦ p.1 i.succ, e₀.symm p.2)))
          (Φ (q.1 0, Ψ' (fun i ↦ q.1 i.succ, e₀.symm q.2))) = _
        rw [hΦ_iso, LinearMap.orthSumSesq_apply, hΨ'_iso, ambientHyperbolicOrthSum_apply,
          ambientHyperbolicOrthSum_apply, Fin.sum_univ_succ, add_assoc]
        rfl
      · refine le_antisymm ?_ fun v hv ↦ ?_
        · rintro _ ⟨⟨f, y⟩, ⟨hf, ⟨x, hx, rfl⟩⟩, rfl⟩
          have hf0 : f 0 ∈ invDiffHyperbolicLattice R₀ R E := mem_multiInvDiffLattice_iff.mp hf 0
          have hft : (fun i : Fin r' ↦ f i.succ) ∈ multiInvDiffLattice R₀ R E r' :=
            mem_multiInvDiffLattice_iff.mpr fun i ↦ mem_multiInvDiffLattice_iff.mp hf i.succ
          have hΨ'_mem : Ψ' (fun i ↦ f i.succ, x) ∈ L₁ :=
            hmap_L₁ ▸ ⟨(fun i ↦ f i.succ, x), ⟨hft, hx⟩, rfl⟩
          change Φ (f 0, Ψ' (fun i ↦ f i.succ, e₀.symm (e₀ x))) ∈ L
          rw [e₀.symm_apply_apply x, ← hmap_L]
          exact ⟨(f 0, Ψ' (fun i ↦ f i.succ, x)), ⟨hf0, hΨ'_mem⟩, rfl⟩
        · rw [← hmap_L] at hv
          obtain ⟨⟨u₀, w₁⟩, ⟨hu₀, hw₁⟩, rfl⟩ := hv
          rw [← hmap_L₁] at hw₁
          obtain ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩ := hw₁
          let fg : Fin (r' + 1) → E × E := Fin.cons u₀ g
          refine ⟨(fg, e₀ x), ⟨mem_multiInvDiffLattice_iff.mpr fun i ↦
            Fin.cases hu₀ (fun j ↦ mem_multiInvDiffLattice_iff.mp hg j) i, ⟨x, hx, rfl⟩⟩, ?_⟩
          change Φ (fg 0, Ψ' (fun j ↦ fg j.succ, e₀.symm (e₀ x))) = Φ (u₀, Ψ' (g, x))
          have hc0 : fg 0 = u₀ := by simp [fg]
          have hcs : (fun j : Fin r' ↦ fg j.succ) = g := funext fun j ↦ by simp [fg]
          rw [hc0, hcs, e₀.symm_apply_apply]

/-- **Shimura--Jacobowitz Eichler Decomposition of Maximal Hermitian Lattices**
(Shimura 2010, §14, `\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem shimura_jacobowitz_maximal_lattice_decomposition {V : Type*} [AddCommGroup V] [Module R V]
    [Module E V] [IsScalarTower R E V] [FiniteDimensional E V]
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm)
    {L : Submodule R V}
    (hmax : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L) :
    ∃ (r : ℕ) (V₀ : Submodule E V) (L₀ : Submodule R V₀)
      (Ψ : ((Fin r → E × E) × V₀) ≃ₗ[E] V),
      let h₀ : V₀ →ₗ⋆[E] V₀ →ₗ[E] E := (h.comp V₀.subtype).compl₂ V₀.subtype
      2 * r + Module.finrank E V₀ = Module.finrank E V ∧
        AnisotropicLattices.IsAnisotropicHermitian h₀ ∧
        AnisotropicLattices.IsMaximalNormLattice R E
          (InverseDifferent.baseRingSubgroup R₀ E : Set E) h₀ L₀ ∧
        (∀ p q : (Fin r → E × E) × V₀, h (Ψ p) (Ψ q) = ambientHyperbolicOrthSum r h₀ p q) ∧
        ((multiInvDiffLattice R₀ R E r).prod L₀).map (Ψ.restrictScalars R).toLinearMap = L :=
  shimura_jacobowitz_aux Q (Module.finrank E V) rfl hsymm hmax

omit [StarRing R] [StarModule R E] in
/-- Self-adjoint valuation-ball bridge `z ∈ baseRingSubgroup R₀ E ↔ z ∈ dvrValBall R E 0`
(`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem mem_baseRingSubgroup_iff_mem_dvrValBall_zero_of_isSelfAdjoint
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) {z : E} (hz : IsSelfAdjoint z) :
    z ∈ InverseDifferent.baseRingSubgroup R₀ E ↔ z ∈ AnisotropicLattices.dvrValBall R E 0 := by
  rw [AnisotropicLattices.dvrValBall_zero_eq_range_algebraMap]
  refine ⟨fun ⟨r₀, hr₀⟩ ↦ hr₀ ▸ Submodule.mem_one.mp (Q.algebraMap_mem_one r₀), fun ⟨r, hr⟩ ↦ ?_⟩
  obtain ⟨c₀, c₁, hc⟩ := Q.exists_coords r
  let θ := algebraMap R E Q.gen
  have hst : z = algebraMap R₀ E c₀ + algebraMap R₀ E c₁ * star θ := by
    have h1 := congrArg star (hr.symm.trans hc)
    rw [hz.star_eq, star_add, star_mul, (Q.isSelfAdjoint_algebraMap c₀).star_eq,
      (Q.isSelfAdjoint_algebraMap c₁).star_eq] at h1
    linear_combination h1
  have hdiff : algebraMap R₀ E c₁ * InverseDifferent.rootDiff θ = 0 := by
    rw [InverseDifferent.rootDiff_def]
    linear_combination (hr.symm.trans hc).symm.trans hst
  have hc₁0 : algebraMap R₀ E c₁ = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right Q.rootDiff_gen_ne_zero
  exact ⟨c₀, by rw [← hr, hc, hc₁0, zero_mul, add_zero]⟩

omit [StarRing R] [StarModule R E] in
/-- Equivalence of `IsMaximalNormLattice` for `baseRingSubgroup R₀ E` and `dvrValBall R E 0`
(`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem isMaximalNormLattice_baseRingSubgroup_iff_dvrValBall_zero {V : Type*} [AddCommGroup V]
    [Module R V] [Module E V] (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm) (L : Submodule R V) :
    AnisotropicLattices.IsMaximalNormLattice R E
        (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L ↔
      AnisotropicLattices.IsMaximalNormLattice R E (AnisotropicLattices.dvrValBall R E 0) h L := by
  have hnb : ∀ M : Submodule R V,
      AnisotropicLattices.IsNormBounded (InverseDifferent.baseRingSubgroup R₀ E : Set E) h M ↔
        AnisotropicLattices.IsNormBounded (AnisotropicLattices.dvrValBall R E 0) h M :=
    fun M ↦ ⟨fun hM x hx ↦ (mem_baseRingSubgroup_iff_mem_dvrValBall_zero_of_isSelfAdjoint Q
        (UnimodularGram.isSelfAdjoint_diag_of_isSymm hsymm x)).mp (hM x hx),
      fun hM x hx ↦ (mem_baseRingSubgroup_iff_mem_dvrValBall_zero_of_isSelfAdjoint Q
        (UnimodularGram.isSelfAdjoint_diag_of_isSymm hsymm x)).mpr (hM x hx)⟩
  exact ⟨fun ⟨hf, hn, hm⟩ ↦ ⟨hf, (hnb L).mp hn, fun M hfM hle hnM ↦ hm M hfM hle ((hnb M).mpr hnM)⟩,
    fun ⟨hf, hn, hm⟩ ↦ ⟨hf, (hnb L).mpr hn, fun M hfM hle hnM ↦ hm M hfM hle ((hnb M).mp hnM)⟩⟩

omit [CommRing R₀] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [StarRing R] [Algebra R₀ E]
  [Algebra R E] [IsFractionRing R E] [StarModule R E] in
/-- **Witt Index and Anisotropic Kernel Isometry Uniqueness**
(`\label{thm:dyadic-shimura-jacobowitz-classification}`). -/
theorem witt_index_and_anisotropic_kernel_isometric (hE : (2 : E) ≠ 0 ∨ ∃ x : E, star x ≠ x) :
    ∀ {r₁ r₂ : ℕ} {V₁ V₂ : Type*} [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]
      {h₁ : V₁ →ₗ⋆[E] V₁ →ₗ[E] E} {h₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E},
      AnisotropicLattices.IsAnisotropicHermitian h₁ →
      AnisotropicLattices.IsAnisotropicHermitian h₂ →
      ∀ (Ξ : ((Fin r₁ → E × E) × V₁) ≃ₗ[E] ((Fin r₂ → E × E) × V₂)),
        (∀ p q : (Fin r₁ → E × E) × V₁,
          ambientHyperbolicOrthSum r₂ h₂ (Ξ p) (Ξ q) = ambientHyperbolicOrthSum r₁ h₁ p q) →
        r₁ = r₂ ∧ ∃ θ : V₁ ≃ₗ[E] V₂, ∀ x y : V₁, h₂ (θ x) (θ y) = h₁ x y := by
  intro r₁
  induction r₁ with
  | zero =>
    intro r₂ V₁ V₂ _ _ _ _ h₁ h₂ haniso₁ haniso₂ Ξ hΞ
    rcases r₂ with _ | k₂
    · refine ⟨rfl, ⟨{
        toFun := fun x ↦ (Ξ (0, x)).2, invFun := fun y ↦ (Ξ.symm (0, y)).2
        left_inv := fun x ↦ by
          have hp : Ξ (0, x) = (0, (Ξ (0, x)).2) := Prod.ext (Subsingleton.elim _ _) rfl
          have hs := congrArg Prod.snd (Ξ.symm_apply_apply (0, x))
          rwa [hp] at hs
        right_inv := fun y ↦ by
          have hp : Ξ.symm (0, y) = (0, (Ξ.symm (0, y)).2) := Prod.ext (Subsingleton.elim _ _) rfl
          have hs := congrArg Prod.snd (Ξ.apply_symm_apply (0, y))
          rwa [hp] at hs
        map_add' := fun x y ↦ by
          have h0 : (0 : Fin 0 → E × E) + 0 = 0 := Subsingleton.elim _ _
          simpa only [Prod.mk_add_mk, h0, Prod.snd_add] using
            congrArg Prod.snd (Ξ.map_add (0, x) (0, y))
        map_smul' := fun c x ↦ by
          have h0 : c • (0 : Fin 0 → E × E) = 0 := Subsingleton.elim _ _
          simpa only [Prod.smul_mk, h0, Prod.smul_snd, RingHom.id_apply] using
            congrArg Prod.snd (Ξ.map_smul c (0, x)) }, fun x y ↦ ?_⟩⟩
      simpa only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        ambientHyperbolicOrthSum_apply, Finset.univ_eq_empty, Finset.sum_empty, zero_add] using
        hΞ (0, x) (0, y)
    · exfalso
      let p₀ : (Fin (k₂ + 1) → E × E) × V₂ := (Fin.cons (1, 0) 0, 0)
      have hp₀_ne : p₀ ≠ 0 := fun h0 ↦
        one_ne_zero (congrArg Prod.fst (congrFun (congrArg Prod.fst h0) 0))
      have hp₀_iso : ambientHyperbolicOrthSum (k₂ + 1) h₂ p₀ p₀ = 0 := by
        simp [p₀, ambientHyperbolicOrthSum_apply, Fin.sum_univ_succ]
      let q₀ := Ξ.symm p₀
      have hq₀_eq := hΞ q₀ q₀
      rw [Ξ.apply_symm_apply, hp₀_iso] at hq₀_eq
      simp only [ambientHyperbolicOrthSum_apply, Finset.univ_eq_empty, Finset.sum_empty,
        zero_add] at hq₀_eq
      have hq₀_0 : q₀ = 0 := Prod.ext (Subsingleton.elim _ _) (haniso₁.2 q₀.2 hq₀_eq.symm)
      exact hp₀_ne (Ξ.symm.injective (hq₀_0.trans (map_zero _).symm))
  | succ k₁ ih =>
    intro r₂ V₁ V₂ _ _ _ _ h₁ h₂ haniso₁ haniso₂ Ξ hΞ
    rcases r₂ with _ | k₂
    · exfalso
      let p₀ : (Fin (k₁ + 1) → E × E) × V₁ := (Fin.cons (1, 0) 0, 0)
      have hp₀_ne : p₀ ≠ 0 := fun h0 ↦
        one_ne_zero (congrArg Prod.fst (congrFun (congrArg Prod.fst h0) 0))
      have hp₀_iso : ambientHyperbolicOrthSum (k₁ + 1) h₁ p₀ p₀ = 0 := by
        simp [p₀, ambientHyperbolicOrthSum_apply, Fin.sum_univ_succ]
      have hq₀_eq := (hΞ p₀ p₀).trans hp₀_iso
      simp only [ambientHyperbolicOrthSum_apply, Finset.univ_eq_empty, Finset.sum_empty,
        zero_add] at hq₀_eq
      have hΞ0 : Ξ p₀ = 0 := Prod.ext (Subsingleton.elim _ _) (haniso₂.2 (Ξ p₀).2 hq₀_eq)
      exact hp₀_ne (Ξ.injective (hΞ0.trans (map_zero _).symm))
    · have hiso₁ := DyadicNormDefect.iteratedHyperbolicSum_succ_isometric (1 : E) k₁ h₁
      have hiso₂ := DyadicNormDefect.iteratedHyperbolicSum_succ_isometric (1 : E) k₂ h₂
      have hΞ_iso : UnimodularGram.HermitianIsometric (ambientHyperbolicOrthSum (k₁ + 1) h₁)
          (ambientHyperbolicOrthSum (k₂ + 1) h₂) := ⟨Ξ, hΞ⟩
      have hcomb : UnimodularGram.HermitianIsometric
          (LinearMap.orthSumSesq (EichlerTransvections.scaledHyperbolicForm (1 : E))
            (ambientHyperbolicOrthSum k₁ h₁))
          (LinearMap.orthSumSesq (EichlerTransvections.scaledHyperbolicForm (1 : E))
            (ambientHyperbolicOrthSum k₂ h₂)) := by
        rw [← DyadicNormDefect.hermitianHyperbolicForm_eq_scaledHyperbolicForm (1 : E)]
        exact hiso₁.symm.trans (hΞ_iso.trans hiso₂)
      rw [UnimodularGram.hermitianIsometric_def] at hcomb
      obtain ⟨Φ, hΦ⟩ := hcomb
      obtain ⟨Ξ', hΞ'⟩ := EichlerTransvections.witt_hyperbolic_cancellation_field hE
        (isSymm_ambientHyperbolicOrthSum k₂ haniso₂.1) Φ hΦ
      obtain ⟨hk, θ, hθ⟩ := ih haniso₁ haniso₂ Ξ' hΞ'
      exact ⟨congrArg Nat.succ hk, θ, hθ⟩

/-- **Unitary Isometry Orbit Uniqueness under Anisotropic Kernel Uniqueness**
(`\label{thm:dyadic-unitary-orbit-uniqueness}`). -/
theorem unitary_orbit_uniqueness_of_anisotropic_unique {V W₀ : Type*} [AddCommGroup V] [Module R V]
    [Module E V] [IsScalarTower R E V] [FiniteDimensional E V] [AddCommGroup W₀] [Module R W₀]
    [Module E W₀] [IsScalarTower R E W₀] (Q : InverseDifferent.QuadraticStarOrder R₀ R E)
    {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm) {r₀ : ℕ} {h₀ : W₀ →ₗ⋆[E] W₀ →ₗ[E] E}
    (haniso₀ : AnisotropicLattices.IsAnisotropicHermitian h₀)
    (Ψ₀ : ((Fin r₀ → E × E) × W₀) ≃ₗ[E] V)
    (hΨ₀ : ∀ p q : (Fin r₀ → E × E) × W₀, h (Ψ₀ p) (Ψ₀ q) = ambientHyperbolicOrthSum r₀ h₀ p q)
    (huniq₀ : ∀ M₁ M₂ : Submodule R W₀,
      AnisotropicLattices.IsMaximalNormLattice R E
        (InverseDifferent.baseRingSubgroup R₀ E : Set E) h₀ M₁ →
      AnisotropicLattices.IsMaximalNormLattice R E
        (InverseDifferent.baseRingSubgroup R₀ E : Set E) h₀ M₂ → M₁ = M₂)
    {L₁ L₂ : Submodule R V}
    (hmax₁ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L₁)
    (hmax₂ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L₂) :
    ∃ g ∈ h.unitaryIsometrySubgroup, L₁.map (g.restrictScalars R).toLinearMap = L₂ := by
  obtain ⟨r₁, V₁, M₁, Ψ₁, _, haniso₁, hM₁_max, hΨ₁_iso, hmap₁⟩ :=
    shimura_jacobowitz_maximal_lattice_decomposition Q hsymm hmax₁
  obtain ⟨r₂, V₂, M₂, Ψ₂, _, haniso₂, hM₂_max, hΨ₂_iso, hmap₂⟩ :=
    shimura_jacobowitz_maximal_lattice_decomposition Q hsymm hmax₂
  have hE : (2 : E) ≠ 0 ∨ ∃ x : E, star x ≠ x := Or.inr ⟨algebraMap R E Q.gen, Q.star_gen_ne⟩
  obtain ⟨hr₁, θ₁, hθ₁⟩ := witt_index_and_anisotropic_kernel_isometric hE haniso₁ haniso₀
    (Ψ₁.trans Ψ₀.symm) fun p q ↦ by
      change ambientHyperbolicOrthSum r₀ h₀ (Ψ₀.symm (Ψ₁ p)) (Ψ₀.symm (Ψ₁ q)) = _
      rw [← hΨ₀, Ψ₀.apply_symm_apply, Ψ₀.apply_symm_apply, hΨ₁_iso]
  obtain ⟨hr₂, θ₂, hθ₂⟩ := witt_index_and_anisotropic_kernel_isometric hE haniso₂ haniso₀
    (Ψ₂.trans Ψ₀.symm) fun p q ↦ by
      change ambientHyperbolicOrthSum r₀ h₀ (Ψ₀.symm (Ψ₂ p)) (Ψ₀.symm (Ψ₂ q)) = _
      rw [← hΨ₀, Ψ₀.apply_symm_apply, Ψ₀.apply_symm_apply, hΨ₂_iso]
  subst r₁
  subst r₂
  have hM_eq₀ : M₁.map (θ₁.restrictScalars R).toLinearMap =
      M₂.map (θ₂.restrictScalars R).toLinearMap :=
    huniq₀ _ _ (isMaximalNormLattice_map_equiv θ₁ hθ₁ hM₁_max)
      (isMaximalNormLattice_map_equiv θ₂ hθ₂ hM₂_max)
  let θ : V₁ ≃ₗ[E] V₂ := θ₁.trans θ₂.symm
  have hθ_iso : ∀ x y : V₁, ((h.comp V₂.subtype).compl₂ V₂.subtype) (θ x) (θ y) =
      ((h.comp V₁.subtype).compl₂ V₁.subtype) x y := fun x y ↦ by
    have h2 := hθ₂ (θ₂.symm (θ₁ x)) (θ₂.symm (θ₁ y))
    rw [θ₂.apply_symm_apply, θ₂.apply_symm_apply, hθ₁] at h2
    exact h2.symm
  have hM_eq : M₁.map (θ.restrictScalars R).toLinearMap = M₂ := by
    ext y
    simp only [θ, Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
      LinearEquiv.trans_apply]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hz_eq⟩ : θ₁ x ∈ M₂.map (θ₂.restrictScalars R).toLinearMap :=
        hM_eq₀ ▸ ⟨x, hx, rfl⟩
      change θ₂ z = θ₁ x at hz_eq
      exact (show θ₂.symm (θ₁ x) = z by rw [← hz_eq, θ₂.symm_apply_apply]) ▸ hz
    · obtain ⟨x, hx, hx_eq⟩ : θ₂ y ∈ M₁.map (θ₁.restrictScalars R).toLinearMap :=
        hM_eq₀.symm ▸ ⟨y, hy, rfl⟩
      change θ₁ x = θ₂ y at hx_eq
      exact ⟨x, hx, by rw [hx_eq, θ₂.symm_apply_apply]⟩
  let g : V ≃ₗ[E] V := Ψ₁.symm.trans ((LinearEquiv.prodCongr (LinearEquiv.refl E _) θ).trans Ψ₂)
  refine ⟨g, fun x y ↦ ?_, ?_⟩
  · dsimp only [g, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]
    rw [hΨ₂_iso, ambientHyperbolicOrthSum_apply]
    dsimp only
    rw [hθ_iso, ← ambientHyperbolicOrthSum_apply, ← hΨ₁_iso, Ψ₁.apply_symm_apply,
      Ψ₁.apply_symm_apply]
  · rw [← hmap₁, ← hmap₂, ← hM_eq]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨f, m₁⟩, ⟨hf, hm₁⟩, rfl⟩, rfl⟩
      refine ⟨(f, θ m₁), ⟨hf, ⟨m₁, hm₁, rfl⟩⟩, ?_⟩
      change Ψ₂ (f, θ m₁) = g (Ψ₁ (f, m₁))
      dsimp only [g, LinearEquiv.trans_apply]
      rw [Ψ₁.symm_apply_apply]
      rfl
    · rintro _ ⟨⟨f, m₂⟩, ⟨hf, ⟨m₁, hm₁, rfl⟩⟩, rfl⟩
      refine ⟨Ψ₁ (f, m₁), ⟨(f, m₁), ⟨hf, hm₁⟩, rfl⟩, ?_⟩
      change g (Ψ₁ (f, m₁)) = Ψ₂ (f, θ m₁)
      dsimp only [g, LinearEquiv.trans_apply]
      rw [Ψ₁.symm_apply_apply]
      rfl

/-- **Unitary Orbit Uniqueness for Witt Defect at Most One**
(`\label{thm:dyadic-unitary-orbit-uniqueness}`). -/
theorem unitary_orbit_uniqueness_of_anisotropic_finrank_le_one {V W₀ : Type*} [AddCommGroup V]
    [Module R V] [Module E V] [IsScalarTower R E V] [FiniteDimensional E V] [AddCommGroup W₀]
    [Module R W₀] [Module E W₀] [IsScalarTower R E W₀] [FiniteDimensional E W₀]
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) {h : V →ₗ⋆[E] V →ₗ[E] E} (hsymm : h.IsSymm)
    {r₀ : ℕ} {h₀ : W₀ →ₗ⋆[E] W₀ →ₗ[E] E} (haniso₀ : AnisotropicLattices.IsAnisotropicHermitian h₀)
    (hdim₀ : Module.finrank E W₀ ≤ 1) (Ψ₀ : ((Fin r₀ → E × E) × W₀) ≃ₗ[E] V)
    (hΨ₀ : ∀ p q : (Fin r₀ → E × E) × W₀, h (Ψ₀ p) (Ψ₀ q) = ambientHyperbolicOrthSum r₀ h₀ p q)
    {L₁ L₂ : Submodule R V}
    (hmax₁ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L₁)
    (hmax₂ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) h L₂) :
    ∃ g ∈ h.unitaryIsometrySubgroup, L₁.map (g.restrictScalars R).toLinearMap = L₂ := by
  refine unitary_orbit_uniqueness_of_anisotropic_unique Q hsymm haniso₀ Ψ₀ hΨ₀
    (fun M₁ M₂ hM₁ hM₂ ↦ ?_) hmax₁ hmax₂
  have hM₁' := (isMaximalNormLattice_baseRingSubgroup_iff_dvrValBall_zero Q haniso₀.1 M₁).mp hM₁
  have hM₂' := (isMaximalNormLattice_baseRingSubgroup_iff_dvrValBall_zero Q haniso₀.1 M₂).mp hM₂
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim₀ with h0 | h1
  · have _ : Subsingleton W₀ := Module.finrank_zero_iff.mp h0
    have h0_mem : (0 : E) ∈ AnisotropicLattices.dvrValBall R E 0 := by simp
    exact ((AnisotropicLattices.unique_maximalNormLattice_of_subsingleton R E h0_mem h₀ M₁).mp
      hM₁').trans
      ((AnisotropicLattices.unique_maximalNormLattice_of_subsingleton R E h0_mem h₀ M₂).mp
        hM₂').symm
  · obtain ⟨_, _, huniq⟩ :=
      AnisotropicLattices.existsUnique_maximalNormLattice_of_finrank_eq_one (R := R) h1 haniso₀ 0
    exact (huniq M₁ hM₁').trans (huniq M₂ hM₂').symm

/-- **Unitary Orbit Uniqueness on `ambientHyperbolicSum E m`**
(`\label{thm:dyadic-unitary-orbit-uniqueness}`). -/
theorem unitary_orbit_uniqueness_hyperbolic_maximal_lattices
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) (m : ℕ) {L₁ L₂ : Submodule R (Fin m → E × E)}
    (hmax₁ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) (ambientHyperbolicSum E m) L₁)
    (hmax₂ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E) (ambientHyperbolicSum E m) L₂) :
    ∃ g ∈ (ambientHyperbolicSum E m).unitaryIsometrySubgroup,
      L₁.map (g.restrictScalars R).toLinearMap = L₂ := by
  let Ψ₀ : ((Fin m → E × E) × Unit) ≃ₗ[E] (Fin m → E × E) :=
    { toFun := fun p ↦ p.1, invFun := fun f ↦ (f, ())
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have haniso₀ : AnisotropicLattices.IsAnisotropicHermitian (0 : Unit →ₗ⋆[E] Unit →ₗ[E] E) :=
    AnisotropicLattices.isAnisotropicHermitian_of_subsingleton ⟨fun _ _ ↦ by simp⟩
  have hdim0 : Module.finrank E Unit ≤ 1 := by
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le 1
  exact unitary_orbit_uniqueness_of_anisotropic_finrank_le_one Q (isSymm_ambientHyperbolicSum m)
    haniso₀ hdim0 Ψ₀ (fun p q ↦ by simp [Ψ₀]) hmax₁ hmax₂

/-- **Unitary Orbit Uniqueness on `H_E`** (`\label{thm:dyadic-unitary-orbit-uniqueness}`). -/
theorem unitary_orbit_uniqueness_hermitianHyperbolicForm
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) {L₁ L₂ : Submodule R (E × E)}
    (hmax₁ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E)
      (AnisotropicLattices.hermitianHyperbolicForm E) L₁)
    (hmax₂ : AnisotropicLattices.IsMaximalNormLattice R E
      (InverseDifferent.baseRingSubgroup R₀ E : Set E)
      (AnisotropicLattices.hermitianHyperbolicForm E) L₂) :
    ∃ g ∈ (AnisotropicLattices.hermitianHyperbolicForm E).unitaryIsometrySubgroup,
      L₁.map (g.restrictScalars R).toLinearMap = L₂ := by
  let e₁ : (Fin 1 → E × E) ≃ₗ[E] (E × E) :=
    { toFun := fun f ↦ f 0, invFun := fun u _ ↦ u
      left_inv := fun f ↦ funext fun i ↦ congrArg f (Subsingleton.elim 0 i)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have he₁_iso : ∀ u v : E × E, ambientHyperbolicSum E 1 (e₁.symm u) (e₁.symm v) =
      AnisotropicLattices.hermitianHyperbolicForm E u v := fun u v ↦ by simp [e₁]
  obtain ⟨g₀, hg₀, hmap₀⟩ := unitary_orbit_uniqueness_hyperbolic_maximal_lattices Q 1
    (isMaximalNormLattice_map_equiv e₁.symm he₁_iso hmax₁)
    (isMaximalNormLattice_map_equiv e₁.symm he₁_iso hmax₂)
  let g : (E × E) ≃ₗ[E] (E × E) := e₁.symm.trans (g₀.trans e₁)
  refine ⟨g, fun u v ↦ ?_, ?_⟩
  · dsimp only [g, LinearEquiv.trans_apply]
    rw [← he₁_iso, e₁.symm_apply_apply, e₁.symm_apply_apply, hg₀ (e₁.symm u) (e₁.symm v), he₁_iso]
  · ext w
    simp only [g, Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
      LinearEquiv.trans_apply]
    refine ⟨?_, fun hw₂ ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hy_eq⟩ : g₀ (e₁.symm x) ∈ L₂.map (e₁.symm.restrictScalars R).toLinearMap :=
        hmap₀ ▸ ⟨e₁.symm x, ⟨x, hx, rfl⟩, rfl⟩
      change e₁.symm y = g₀ (e₁.symm x) at hy_eq
      exact (show e₁ (g₀ (e₁.symm x)) = y by rw [← hy_eq, e₁.apply_symm_apply]) ▸ hy
    · obtain ⟨_, ⟨x, hx, rfl⟩, hx_eq⟩ : e₁.symm w ∈
          (L₁.map (e₁.symm.restrictScalars R).toLinearMap).map
            (g₀.restrictScalars R).toLinearMap := hmap₀.symm ▸ ⟨w, hw₂, rfl⟩
      change g₀ (e₁.symm x) = e₁.symm w at hx_eq
      exact ⟨x, hx, by rw [hx_eq, e₁.apply_symm_apply]⟩

/-- **Infinite Proliferation vs. Single Unitary Orbit on `H_E`**
(`\label{thm:dyadic-unitary-orbit-uniqueness}`). -/
theorem infinite_distinct_maximal_lattices_single_unitary_orbit
    (Q : InverseDifferent.QuadraticStarOrder R₀ R E) :
    (∃ Λ : ℕ → Submodule R (E × E),
      Function.Injective Λ ∧
        ∀ n : ℕ, AnisotropicLattices.IsMaximalNormLattice R E
          (InverseDifferent.baseRingSubgroup R₀ E : Set E)
          (AnisotropicLattices.hermitianHyperbolicForm E) (Λ n)) ∧
      ∀ L₁ L₂ : Submodule R (E × E),
        AnisotropicLattices.IsMaximalNormLattice R E
          (InverseDifferent.baseRingSubgroup R₀ E : Set E)
          (AnisotropicLattices.hermitianHyperbolicForm E) L₁ →
        AnisotropicLattices.IsMaximalNormLattice R E
          (InverseDifferent.baseRingSubgroup R₀ E : Set E)
          (AnisotropicLattices.hermitianHyperbolicForm E) L₂ →
        ∃ g ∈ (AnisotropicLattices.hermitianHyperbolicForm E).unitaryIsometrySubgroup,
          L₁.map (g.restrictScalars R).toLinearMap = L₂ := by
  refine ⟨?_, fun _ _ ↦ unitary_orbit_uniqueness_hermitianHyperbolicForm Q⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let ν : R := StarAlgebra.starNorm ϖ
  have hν_ne : ν ≠ 0 := by
    change StarAlgebra.starNorm ϖ ≠ 0
    rw [StarAlgebra.starNorm_apply]
    exact mul_ne_zero hϖ.ne_zero (star_ne_zero.mpr hϖ.ne_zero)
  have hνE_ne : algebraMap R E ν ≠ 0 := fun h0 ↦
    hν_ne (IsFractionRing.injective R E (h0.trans (map_zero _).symm))
  let a : ℕ → Eˣ := fun n ↦ Units.mk0 ((algebraMap R E ν) ^ n) (pow_ne_zero n hνE_ne)
  have ha_sa : ∀ n : ℕ, IsSelfAdjoint (a n : E) := fun n ↦ by
    have hν_sa : star (algebraMap R E ν) = algebraMap R E ν := by
      change star (algebraMap R E (StarAlgebra.starNorm ϖ)) = _
      rw [star_algebraMap_eq, (StarAlgebra.isSelfAdjoint_starNorm ϖ).star_eq]
    rw [isSelfAdjoint_iff]
    change star ((algebraMap R E ν) ^ n) = (algebraMap R E ν) ^ n
    rw [star_pow, hν_sa]
  let Λ : ℕ → Submodule R (E × E) := fun n ↦ scaledInvDiffHyperbolicLattice R₀ R E (a n)
  have hval_le : ∀ {m n : ℕ}, Λ m = Λ n → 2 * n ≤ 2 * m := fun {m n} hmn ↦ by
    have hm_mem : ((algebraMap R E ν) ^ m, (0 : E)) ∈ Λ m := ⟨(1, 0),
      ⟨Submodule.mem_one.mpr ⟨1, map_one _⟩, (InverseDifferent.relInvDifferent R₀ R E).zero_mem⟩,
      by simp [a]⟩
    rw [hmn] at hm_mem
    obtain ⟨⟨u₁, _⟩, ⟨hu₁, _⟩, heq⟩ := hm_mem
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hu₁
    have hfst := congrArg Prod.fst heq
    simp only [LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
      AnisotropicLattices.hyperbolicScaleEquiv_apply, a, Units.val_mk0] at hfst
    have hr_eq : ν ^ n * r = ν ^ m := IsFractionRing.injective R E <| by
      rw [map_mul, map_pow, map_pow, hfst]
    have hr_ne : r ≠ 0 := fun hr0 ↦ pow_ne_zero m hν_ne (by rw [← hr_eq, hr0, mul_zero])
    have hval_ν : ∀ k : ℕ, IsDiscreteValuationRing.addVal R (ν ^ k) = ((2 * k : ℕ) : ℕ∞) :=
      fun k ↦ by
        rw [IsDiscreteValuationRing.addVal_pow, InvolutiveDvr.addVal_starNorm,
          IsDiscreteValuationRing.addVal_uniformizer hϖ, mul_one, nsmul_eq_mul, mul_comm]
        rfl
    have hv := congrArg (IsDiscreteValuationRing.addVal R) hr_eq
    rw [IsDiscreteValuationRing.addVal_mul, hval_ν n, hval_ν m] at hv
    cases hr_v : IsDiscreteValuationRing.addVal R r with
    | top => exact absurd (IsDiscreteValuationRing.addVal_eq_top_iff.mp hr_v) hr_ne
    | coe d =>
      rw [hr_v] at hv
      have hnat : 2 * n + d = 2 * m := by exact_mod_cast hv
      omega
  refine ⟨Λ, fun m n hmn ↦ ?_,
    fun n ↦ isMaximalNormLattice_scaledInvDiffHyperbolicLattice Q (ha_sa n)⟩
  have h1 := hval_le hmn
  have h2 := hval_le hmn.symm
  omega

end DvrMaximalClassification

/-! ### 3. Synthesis with Dyadic Norm–Scale Windows and Hyperbolic Plane Cancellation -/
section DyadicScaleSynthesis

/-- **Ambient--Integral Norm--Scale Synthesis** (`\label{thm:dyadic-integral-synthesis}`). -/
theorem integral_restriction_admissible_and_window {R E V : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [StarRing R] [Field E] [StarRing E] [Algebra R E] [AddCommGroup V]
    [Module R V] [Module E V] (h : V →ₗ⋆[E] V →ₗ[E] E) {B : V →ₗ⋆[R] V →ₗ[R] R} (hB : B.IsSymm)
    {L : Submodule R V} (hcompat : ∀ x ∈ L, ∀ y ∈ L, h x y = algebraMap R E (B x y)) :
    DyadicNormDefect.IsAdmissibleNormScalePair R (ScaleNormIdeals.normIdeal B L)
        (ScaleNormIdeals.scaleIdeal B L) ∧
      ScaleNormIdeals.ambientScaleSubmodule R h L =
        IsLocalization.coeSubmodule E (ScaleNormIdeals.scaleIdeal B L) ∧
      ScaleNormIdeals.ambientNormSubmodule R h L =
        IsLocalization.coeSubmodule E (ScaleNormIdeals.normIdeal B L) ∧
      ∀ {e k : ℕ}, InvolutiveDvr.scaledTraceIdeal R ⊤ = IsLocalRing.maximalIdeal R ^ e →
        ScaleNormIdeals.scaleIdeal B L = IsLocalRing.maximalIdeal R ^ (2 * k) →
        IsLocalRing.maximalIdeal R ^ (2 * k + e) ≤ ScaleNormIdeals.normIdeal B L ∧
          ScaleNormIdeals.normIdeal B L ≤ IsLocalRing.maximalIdeal R ^ (2 * k) :=
  ⟨DyadicNormDefect.isAdmissibleNormScalePair_normIdeal_scaleIdeal hB L,
    ScaleNormIdeals.ambientScaleSubmodule_eq_coeSubmodule_scaleIdeal h B hcompat,
    ScaleNormIdeals.ambientNormSubmodule_eq_coeSubmodule_normIdeal h B
      (fun x hx ↦ hcompat x hx x hx),
    fun htr hscale ↦ DyadicNormDefect.dyadic_normIdeal_window_of_scaleIdeal_even_pow htr hB hscale⟩

/-- **Plane Realization and Cancellation Synthesis** (`\label{thm:dyadic-integral-synthesis}`). -/
theorem integral_hyperbolic_cancellation_and_plane_realization {R M N : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] [StarRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {a c : R} (ha : IsSelfAdjoint a)
    (hac : Ideal.span {a} ≤ Ideal.span {c})
    (htr : InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) ≤ Ideal.span {a}) :
    (DyadicNormDefect.dyadicBinaryPlane a c).IsSymm ∧
      ScaleNormIdeals.scaleIdeal (DyadicNormDefect.dyadicBinaryPlane a c) ⊤ = Ideal.span {c} ∧
      ScaleNormIdeals.normIdeal (DyadicNormDefect.dyadicBinaryPlane a c) ⊤ = Ideal.span {a} ∧
      ∀ (_ : c ≠ 0) {B_M : M →ₗ⋆[R] M →ₗ[R] R} {B_N : N →ₗ⋆[R] N →ₗ[R] R},
        B_N.IsSymm →
        ScaleNormIdeals.scaleIdeal B_N ⊤ ≤ Ideal.span {c} →
        ScaleNormIdeals.normIdeal B_N ⊤ ≤ InvolutiveDvr.scaledTraceIdeal R (Ideal.span {c}) →
        UnimodularGram.HermitianIsometric
          (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c) B_M)
          (LinearMap.orthSumSesq (HyperbolicPlanes.hermitianHyperbolicForm c) B_N) →
        UnimodularGram.HermitianIsometric B_M B_N :=
  ⟨DyadicNormDefect.isSymm_dyadicBinaryPlane ha c,
    DyadicNormDefect.scaleIdeal_dyadicBinaryPlane_dvr hac,
    DyadicNormDefect.normIdeal_dyadicBinaryPlane_of_admissible htr,
    fun hc₀ _ _ hBN hs hn hiso ↦
      DyadicNormDefect.dyadic_hyperbolic_cancellation_of_normIdeal_le hc₀ hBN hs hn hiso⟩
end DyadicScaleSynthesis
end HermitianLattices.DyadicHermitianScale
