module

public import PaperLib.NumberTheory.AutomorphicForm.RankinSelbergEmbedding
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import PaperLib.NumberTheory.Automorphic.IsobaricStrongMultiplicityOne.IsobaricEulerPole
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Whittaker Multiplicity One, Shalika Fourier Expansions, and Self-Duality Criteria

Adelic right-translation representations and global Whittaker equivariance on
$\mathrm{GL}_n(\mathbb{A}_F)$, Piatetski-Shapiro--Shalika Fourier expansions over
$U_m(F) \backslash \mathrm{GL}_m(F)$ with unconditional global Whittaker injectivity,
Shalika global Whittaker multiplicity one and strong multiplicity one for cuspidal subspaces,
and symmetric-square versus exterior-square pole-order criteria detecting self-dual and
twisted self-dual cuspidal automorphic representations.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

- `adelicRightTranslate`, `adelicRightRep`, `whittakerModelSubspace`, `adelicWhittakerRep`,
  `whittakerIntegrand_rightTranslate`, `globalWhittakerFun_rightTranslate`,
  `globalWhittakerFun_add`, `globalWhittakerFun_smul`, `globalWhittakerFun_sub`,
  `globalWhittakerFun_mem_whittakerModelSubspace`, `globalWhittakerIntertwiningMap`.
- `mirabolicEmbed_mem_maxUnipotentSubgroup`, `genericUnipotentChar_rationalGLHom`,
  `globalWhittakerFun_mirabolic_left_unipotent_invariant`, `shalikaFourierTerm`,
  `HasShalikaFourierExpansion`, `maxUnipotentSubgroup_zero`,
  `hasShalikaFourierExpansion_zero_iff`,
  `eq_of_globalWhittakerFun_eq_of_hasShalikaFourierExpansion`,
  `HasShalikaFourierExpansion.smul`, `HasShalikaFourierExpansion.add`,
  `HasShalikaFourierExpansion.rightTranslate`.
- `equiv_eq_smul_of_intertwining_rank_le_one`, `subspace_eq_of_equiv_of_intertwining_rank_le_one`,
  `equiv_eq_smul_of_intertwining_finrank_le_one`,
  `subspace_eq_of_equiv_of_intertwining_finrank_le_one`,
  `cuspidalSubspace_eq_of_equiv_of_whittaker_dim_le_one`,
  `strong_multiplicity_one_gln_of_satake_eq_outside_finset`,
  `strong_multiplicity_one_adelic_of_satake_eq_outside_finset`.
- `cusp_eq_iff_factor_pole_add_eq_one`, `selfDual_iff_sym2_add_wedge2_pole_eq_one`,
  `selfDual_iff_sym2_xor_wedge2_simple_pole`, `not_selfDual_iff_sym2_and_wedge2_pole_zero`,
  `twisted_selfDual_iff_sym2_xor_wedge2_simple_pole`.

## Literature references

- J. A. Shalika, *The multiplicity one theorem for $\mathrm{GL}_n$*, Ann. of Math. (2) 100
  (1974), 171--193.
- I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations
  and $L$-Functions*, Proc. Sympos. Pure Math. 33, Part 1, AMS, 1979, pp. 209--212.
- H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations I & II*, Amer. J. Math. 103 (1981), 499--558 and 777--815.
-/

public section

namespace PaperLib.AutomorphicForm

open _root_.AutomorphicForm

open MeasureTheory NumberField IsDedekindDomain Filter Topology

section AdelicRightTranslation

variable (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- Right translation $(R(h)\varphi)(g) = \varphi(g h)$ of a complex-valued function on
$\mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def adelicRightTranslate {n : ℕ} (h : GL (Fin n) (AdeleRing R F))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) : ℂ :=
  φ (g * h)

/-- Defining formula for `PaperLib.AutomorphicForm.adelicRightTranslate`. -/
lemma adelicRightTranslate_def {n : ℕ} (h : GL (Fin n) (AdeleRing R F))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) :
    adelicRightTranslate R F h φ = fun g ↦ φ (g * h) := by rfl

/-- Pointwise evaluation of `PaperLib.AutomorphicForm.adelicRightTranslate`. -/
@[simp, grind =]
lemma adelicRightTranslate_apply {n : ℕ} (h : GL (Fin n) (AdeleRing R F))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) :
    adelicRightTranslate R F h φ g = φ (g * h) := by rfl

/-- Right translation by the identity matrix acts trivially. -/
@[simp, grind =]
lemma adelicRightTranslate_one {n : ℕ} (φ : GL (Fin n) (AdeleRing R F) → ℂ) :
    adelicRightTranslate R F 1 φ = φ := by
  ext g; simp [adelicRightTranslate_apply]

/-- Composition law $R(h_1 h_2) = R(h_1) \circ R(h_2)$ for adelic right translation. -/
@[simp, grind =]
lemma adelicRightTranslate_mul {n : ℕ} (h₁ h₂ : GL (Fin n) (AdeleRing R F))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) :
    adelicRightTranslate R F (h₁ * h₂) φ =
      adelicRightTranslate R F h₁ (adelicRightTranslate R F h₂ φ) := by
  ext g; simp [adelicRightTranslate_apply, mul_assoc]

/-- Adelic right-translation representation of $\mathrm{GL}_n(\mathbb{A}_F)$ on the space of
complex-valued functions $\mathrm{GL}_n(\mathbb{A}_F) \to \mathbb{C}$. -/
noncomputable def adelicRightRep (n : ℕ) :
    Representation ℂ (GL (Fin n) (AdeleRing R F)) (GL (Fin n) (AdeleRing R F) → ℂ) where
  toFun h :=
    { toFun := adelicRightTranslate R F h
      map_add' := fun _ _ ↦ by ext g; simp [adelicRightTranslate_apply]
      map_smul' := fun _ _ ↦ by ext g; simp [adelicRightTranslate_apply] }
  map_one' := by ext φ g; simp [adelicRightTranslate_apply]
  map_mul' _ _ := by ext φ g; simp [adelicRightTranslate_apply, mul_assoc]

/-- Pointwise evaluation of `PaperLib.AutomorphicForm.adelicRightRep`. -/
@[simp, grind =]
lemma adelicRightRep_apply (n : ℕ) (h : GL (Fin n) (AdeleRing R F))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) :
    adelicRightRep R F n h φ g = φ (g * h) := by rfl

/-- `PaperLib.AutomorphicForm.adelicRightRep` acts as
`PaperLib.AutomorphicForm.adelicRightTranslate`. -/
lemma adelicRightRep_eq_adelicRightTranslate (n : ℕ) (h : GL (Fin n) (AdeleRing R F))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) :
    adelicRightRep R F n h φ = adelicRightTranslate R F h φ := by rfl

/-- The $\psi_U$-Whittaker model subspace
$\mathcal{W}(\psi) \le \mathrm{Fun}(\mathrm{GL}_n(\mathbb{A}_F), \mathbb{C})$, consisting of
functions $W \colon \mathrm{GL}_n(\mathbb{A}_F) \to \mathbb{C}$ satisfying
$W(u g) = \psi_U(u)\,W(g)$ for all $u \in U_n(\mathbb{A}_F)$ and
$g \in \mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def whittakerModelSubspace (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle) :
    Submodule ℂ (GL (Fin n) (AdeleRing R F) → ℂ) where
  carrier := {W | ∀ (u : maxUnipotentSubgroup (AdeleRing R F) n)
    (g : GL (Fin n) (AdeleRing R F)),
    W (u.1 * g) = (genericUnipotentChar n ψ u : ℂ) * W g}
  add_mem' := fun h₁ h₂ u g ↦ by simp [h₁ u g, h₂ u g, mul_add]
  zero_mem' := fun _ _ ↦ by simp
  smul_mem' := fun c _ h u g ↦ by simp [h u g, mul_left_comm]

/-- Membership criterion for `PaperLib.AutomorphicForm.whittakerModelSubspace`. -/
@[grind =]
lemma mem_whittakerModelSubspace_iff (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    {W : GL (Fin n) (AdeleRing R F) → ℂ} :
    W ∈ whittakerModelSubspace R F n ψ ↔
      ∀ (u : maxUnipotentSubgroup (AdeleRing R F) n) (g : GL (Fin n) (AdeleRing R F)),
        W (u.1 * g) = (genericUnipotentChar n ψ u : ℂ) * W g := by
  rfl

/-- Right-translation invariance of `PaperLib.AutomorphicForm.whittakerModelSubspace`. -/
theorem whittakerModelSubspace_rightInvariant (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (h : GL (Fin n) (AdeleRing R F)) :
    whittakerModelSubspace R F n ψ ≤
      (whittakerModelSubspace R F n ψ).comap (adelicRightRep R F n h) :=
  fun W hW u g ↦ by
    change W ((u.1 * g) * h) = (genericUnipotentChar n ψ u : ℂ) * W (g * h)
    rw [mul_assoc]
    exact hW u (g * h)

/-- The adelic right-translation representation of $\mathrm{GL}_n(\mathbb{A}_F)$ on the
$\psi_U$-Whittaker model $\mathcal{W}(\psi)$. -/
noncomputable def adelicWhittakerRep (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle) :
    Representation ℂ (GL (Fin n) (AdeleRing R F)) (whittakerModelSubspace R F n ψ) :=
  (adelicRightRep R F n).subrepresentation (whittakerModelSubspace R F n ψ)
    (whittakerModelSubspace_rightInvariant R F n ψ)

/-- Defining formula for `PaperLib.AutomorphicForm.adelicWhittakerRep`. -/
lemma adelicWhittakerRep_def (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle) :
    adelicWhittakerRep R F n ψ =
      (adelicRightRep R F n).subrepresentation (whittakerModelSubspace R F n ψ)
        (whittakerModelSubspace_rightInvariant R F n ψ) := by rfl

/-- Pointwise evaluation of `PaperLib.AutomorphicForm.adelicWhittakerRep`. -/
@[simp, grind =]
lemma adelicWhittakerRep_apply (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (h : GL (Fin n) (AdeleRing R F)) (W : whittakerModelSubspace R F n ψ)
    (g : GL (Fin n) (AdeleRing R F)) :
    (adelicWhittakerRep R F n ψ h W : GL (Fin n) (AdeleRing R F) → ℂ) g = W.1 (g * h) := by
  rfl

section WhittakerEquivariance

variable (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
  (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)

/-- Right-translation equivariance of `AutomorphicForm.whittakerIntegrand`. -/
theorem whittakerIntegrand_rightTranslate (h : GL (Fin n) (AdeleRing R F))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) :
    whittakerIntegrand R F n ψ hψ (adelicRightTranslate R F h φ) g =
      whittakerIntegrand R F n ψ hψ φ (g * h) := by
  ext z
  rw [whittakerIntegrand_def, whittakerIntegrand_def]
  have hfn :
      (fun u : maxUnipotentSubgroup (AdeleRing R F) n ↦
          adelicRightTranslate R F h φ (u.1 * g)) =
        fun u : maxUnipotentSubgroup (AdeleRing R F) n ↦ φ (u.1 * (g * h)) := by
    ext u; rw [adelicRightTranslate_apply, mul_assoc]
  rw [hfn]

/-- Right-translation equivariance of the global Whittaker function:
$W_{R(h)\varphi}(g) = W_\varphi(g h)$. -/
theorem globalWhittakerFun_rightTranslate
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)))
    (h : GL (Fin n) (AdeleRing R F)) (φ : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) :
    globalWhittakerFun R F n ψ hψ μU (adelicRightTranslate R F h φ) g =
      globalWhittakerFun R F n ψ hψ μU φ (g * h) := by
  rw [globalWhittakerFun_def, globalWhittakerFun_def, whittakerIntegrand_rightTranslate]

variable {R F n ψ}

/-- Pointwise additivity of `AutomorphicForm.whittakerIntegrand` on left
$\mathrm{GL}_n(F)$-invariant functions. -/
theorem whittakerIntegrand_add {φ₁ φ₂ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ₁ : ∀ γ : GL (Fin n) F, ∀ x, φ₁ (rationalGLHom R F n γ * x) = φ₁ x)
    (hφ₂ : ∀ γ : GL (Fin n) F, ∀ x, φ₂ (rationalGLHom R F n γ * x) = φ₂ x)
    (g : GL (Fin n) (AdeleRing R F))
    (z : RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)) :
    whittakerIntegrand R F n ψ hψ (φ₁ + φ₂) g z =
      whittakerIntegrand R F n ψ hψ φ₁ g z + whittakerIntegrand R F n ψ hψ φ₂ g z := by
  have hsum : ∀ γ : GL (Fin n) F, ∀ x, (φ₁ + φ₂) (rationalGLHom R F n γ * x) = (φ₁ + φ₂) x :=
    fun γ x ↦ by simp [hφ₁ γ x, hφ₂ γ x]
  refine Quotient.inductionOn z fun u ↦ ?_
  rw [whittakerIntegrand_mk hψ hsum, whittakerIntegrand_mk hψ hφ₁, whittakerIntegrand_mk hψ hφ₂,
    Pi.add_apply, add_mul]

/-- Pointwise scalar homogeneity of `AutomorphicForm.whittakerIntegrand` on left
$\mathrm{GL}_n(F)$-invariant functions. -/
theorem whittakerIntegrand_smul (c : ℂ) {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin n) F, ∀ x, φ (rationalGLHom R F n γ * x) = φ x)
    (g : GL (Fin n) (AdeleRing R F))
    (z : RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)) :
    whittakerIntegrand R F n ψ hψ (c • φ) g z =
      c * whittakerIntegrand R F n ψ hψ φ g z := by
  have hsmul : ∀ γ : GL (Fin n) F, ∀ x, (c • φ) (rationalGLHom R F n γ * x) = (c • φ) x :=
    fun γ x ↦ by simp [hφ γ x]
  refine Quotient.inductionOn z fun u ↦ ?_
  rw [whittakerIntegrand_mk hψ hsmul, whittakerIntegrand_mk hψ hφ, Pi.smul_apply, smul_eq_mul,
    mul_assoc]

/-- Pointwise subtraction formula for `AutomorphicForm.whittakerIntegrand` on left
$\mathrm{GL}_n(F)$-invariant functions. -/
theorem whittakerIntegrand_sub {φ₁ φ₂ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ₁ : ∀ γ : GL (Fin n) F, ∀ x, φ₁ (rationalGLHom R F n γ * x) = φ₁ x)
    (hφ₂ : ∀ γ : GL (Fin n) F, ∀ x, φ₂ (rationalGLHom R F n γ * x) = φ₂ x)
    (g : GL (Fin n) (AdeleRing R F))
    (z : RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)) :
    whittakerIntegrand R F n ψ hψ (φ₁ - φ₂) g z =
      whittakerIntegrand R F n ψ hψ φ₁ g z - whittakerIntegrand R F n ψ hψ φ₂ g z := by
  have hsub : ∀ γ : GL (Fin n) F, ∀ x, (φ₁ - φ₂) (rationalGLHom R F n γ * x) = (φ₁ - φ₂) x :=
    fun γ x ↦ by simp [hφ₁ γ x, hφ₂ γ x]
  refine Quotient.inductionOn z fun u ↦ ?_
  rw [whittakerIntegrand_mk hψ hsub, whittakerIntegrand_mk hψ hφ₁, whittakerIntegrand_mk hψ hφ₂,
    Pi.sub_apply, sub_mul]

/-- Additivity of `AutomorphicForm.globalWhittakerFun` under Bochner integrability of the
Whittaker integrands. -/
theorem globalWhittakerFun_add
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))}
    {φ₁ φ₂ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ₁ : ∀ γ : GL (Fin n) F, ∀ x, φ₁ (rationalGLHom R F n γ * x) = φ₁ x)
    (hφ₂ : ∀ γ : GL (Fin n) F, ∀ x, φ₂ (rationalGLHom R F n γ * x) = φ₂ x)
    {g : GL (Fin n) (AdeleRing R F)}
    (hint₁ : Integrable (whittakerIntegrand R F n ψ hψ φ₁ g) μU)
    (hint₂ : Integrable (whittakerIntegrand R F n ψ hψ φ₂ g) μU) :
    globalWhittakerFun R F n ψ hψ μU (φ₁ + φ₂) g =
      globalWhittakerFun R F n ψ hψ μU φ₁ g + globalWhittakerFun R F n ψ hψ μU φ₂ g := by
  rw [globalWhittakerFun_def, globalWhittakerFun_def, globalWhittakerFun_def,
    funext (whittakerIntegrand_add hψ hφ₁ hφ₂ g), integral_add hint₁ hint₂]

/-- Scalar homogeneity of `AutomorphicForm.globalWhittakerFun` on left
$\mathrm{GL}_n(F)$-invariant functions. -/
theorem globalWhittakerFun_smul
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))}
    (c : ℂ) {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin n) F, ∀ x, φ (rationalGLHom R F n γ * x) = φ x)
    (g : GL (Fin n) (AdeleRing R F)) :
    globalWhittakerFun R F n ψ hψ μU (c • φ) g =
      c * globalWhittakerFun R F n ψ hψ μU φ g := by
  rw [globalWhittakerFun_def, globalWhittakerFun_def,
    funext (whittakerIntegrand_smul hψ c hφ g), integral_const_mul]

/-- Subtraction formula for `AutomorphicForm.globalWhittakerFun` under Bochner integrability of
the Whittaker integrands. -/
theorem globalWhittakerFun_sub
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))}
    {φ₁ φ₂ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ₁ : ∀ γ : GL (Fin n) F, ∀ x, φ₁ (rationalGLHom R F n γ * x) = φ₁ x)
    (hφ₂ : ∀ γ : GL (Fin n) F, ∀ x, φ₂ (rationalGLHom R F n γ * x) = φ₂ x)
    {g : GL (Fin n) (AdeleRing R F)}
    (hint₁ : Integrable (whittakerIntegrand R F n ψ hψ φ₁ g) μU)
    (hint₂ : Integrable (whittakerIntegrand R F n ψ hψ φ₂ g) μU) :
    globalWhittakerFun R F n ψ hψ μU (φ₁ - φ₂) g =
      globalWhittakerFun R F n ψ hψ μU φ₁ g - globalWhittakerFun R F n ψ hψ μU φ₂ g := by
  rw [globalWhittakerFun_def, globalWhittakerFun_def, globalWhittakerFun_def,
    funext (whittakerIntegrand_sub hψ hφ₁ hφ₂ g), integral_sub hint₁ hint₂]

/-- Every global Whittaker function of a left $\mathrm{GL}_n(F)$-invariant function with respect
to a right-invariant measurable coset measure belongs to the $\psi_U$-Whittaker model
`PaperLib.AutomorphicForm.whittakerModelSubspace`. -/
theorem globalWhittakerFun_mem_whittakerModelSubspace
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F n) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F n) μU)
    {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin n) F, ∀ x, φ (rationalGLHom R F n γ * x) = φ x) :
    globalWhittakerFun R F n ψ hψ μU φ ∈ whittakerModelSubspace R F n ψ :=
  fun u₀ g ↦ globalWhittakerFun_unipotent_mul hψ hmeas hμU hφ u₀ g

/-- The global Whittaker transform as a bundled $\mathrm{GL}_n(\mathbb{A}_F)$-intertwining map
from any right-invariant subspace of left $\mathrm{GL}_n(F)$-invariant functions with integrable
Whittaker integrands into the $\psi_U$-Whittaker model
`PaperLib.AutomorphicForm.adelicWhittakerRep`. -/
noncomputable def globalWhittakerIntertwiningMap
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)))
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F n) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F n) μU)
    (U : Submodule ℂ (GL (Fin n) (AdeleRing R F) → ℂ))
    (hU : ∀ h, U ≤ U.comap (adelicRightRep R F n h))
    (hinv : ∀ φ ∈ U, ∀ γ : GL (Fin n) F, ∀ g, φ (rationalGLHom R F n γ * g) = φ g)
    (hint : ∀ φ ∈ U, ∀ g, Integrable (whittakerIntegrand R F n ψ hψ φ g) μU) :
    Representation.IntertwiningMap ((adelicRightRep R F n).subrepresentation U hU)
      (adelicWhittakerRep R F n ψ) where
  toFun φ :=
    ⟨globalWhittakerFun R F n ψ hψ μU φ.1,
      globalWhittakerFun_mem_whittakerModelSubspace hψ hmeas hμU (hinv φ.1 φ.2)⟩
  map_add' φ₁ φ₂ := by
    apply Subtype.ext
    ext g
    exact globalWhittakerFun_add hψ (hinv φ₁.1 φ₁.2) (hinv φ₂.1 φ₂.2)
      (hint φ₁.1 φ₁.2 g) (hint φ₂.1 φ₂.2 g)
  map_smul' c φ := by
    apply Subtype.ext
    ext g
    simpa [smul_eq_mul] using globalWhittakerFun_smul hψ c (hinv φ.1 φ.2) g
  isIntertwining' h := by
    ext φ g
    exact globalWhittakerFun_rightTranslate R F n ψ hψ μU h φ.1 g

/-- Evaluation formula for `PaperLib.AutomorphicForm.globalWhittakerIntertwiningMap`. -/
@[simp, grind =]
lemma globalWhittakerIntertwiningMap_apply
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)))
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F n) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F n) μU)
    (U : Submodule ℂ (GL (Fin n) (AdeleRing R F) → ℂ))
    (hU : ∀ h, U ≤ U.comap (adelicRightRep R F n h))
    (hinv : ∀ φ ∈ U, ∀ γ : GL (Fin n) F, ∀ g, φ (rationalGLHom R F n γ * g) = φ g)
    (hint : ∀ φ ∈ U, ∀ g, Integrable (whittakerIntegrand R F n ψ hψ φ g) μU)
    (φ : U) :
    (globalWhittakerIntertwiningMap hψ μU hmeas hμU U hU hinv hint φ :
        GL (Fin n) (AdeleRing R F) → ℂ) =
      globalWhittakerFun R F n ψ hψ μU φ.1 := by rfl

end WhittakerEquivariance

end AdelicRightTranslation

section ShalikaFourierExpansion

/-- The mirabolic embedding $u \mapsto \mathrm{diag}(u, 1)$ maps the maximal unipotent subgroup
$U_m(A)$ into $U_{m+1}(A)$. -/
theorem mirabolicEmbed_mem_maxUnipotentSubgroup {A : Type*} [CommRing A] {m : ℕ}
    {u : GL (Fin m) A} (hu : u ∈ maxUnipotentSubgroup A m) :
    mirabolicEmbed A m u ∈ maxUnipotentSubgroup A (m + 1) := by
  have hentry : ∀ {v : GL (Fin m) A}, v ∈ maxUnipotentSubgroup A m →
      (∀ i j : Fin (m + 1), i = j →
        (mirabolicEmbed A m v).val i j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) A) i j) ∧
      (∀ i j : Fin (m + 1), j < i → (mirabolicEmbed A m v).val i j = 0) := by
    intro v ⟨hvd, hvl, _, _⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · subst hij
      induction i using Fin.lastCases with
      | last => simp
      | cast i' => simpa using hvd i' i' rfl
    · induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast j' => simp
      | cast i' =>
        induction j using Fin.lastCases with
        | last => exact absurd hij (not_lt_of_ge (Fin.le_last i'.castSucc))
        | cast j' => simpa using hvl i' j' (by simpa using hij)
  have h1 := hentry hu
  have h2 := hentry (inv_mem hu)
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff]
  exact ⟨h1.1, h1.2, fun i j hij ↦ by rw [← map_inv]; exact h2.1 i j hij,
    fun i j hij ↦ by rw [← map_inv]; exact h2.2 i j hij⟩

/-- For any commutative ring $A$, the maximal unipotent subgroup $U_0(A) \le \mathrm{GL}_0(A)$ is
the entire (trivial) group. -/
@[simp, grind =]
theorem maxUnipotentSubgroup_zero (A : Type*) [CommRing A] :
    maxUnipotentSubgroup A 0 = ⊤ := by
  ext u; simp [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff]

/-- The right-coset space $U_0(A) \backslash \mathrm{GL}_0(A)$ is a subsingleton. -/
theorem subsingleton_rightCosetQuotient_maxUnipotent_zero (A : Type*) [CommRing A] :
    Subsingleton (RightCosetQuotient (maxUnipotentSubgroup A 0)) := by
  refine ⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound ?_⟩
  change QuotientGroup.rightRel (maxUnipotentSubgroup A 0) a b
  rw [QuotientGroup.rightRel_apply, maxUnipotentSubgroup_zero]
  trivial

section AdelicShalika

variable (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- Every $F$-rational maximal unipotent matrix embeds into $U_n(\mathbb{A}_F)$. -/
theorem rationalGLHom_mem_maxUnipotentSubgroup {n : ℕ} {u : GL (Fin n) F}
    (hu : u ∈ maxUnipotentSubgroup F n) :
    rationalGLHom R F n u ∈ maxUnipotentSubgroup (AdeleRing R F) n := by
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff] at hu ⊢
  rcases hu with ⟨hu1, hu2, hu3, hu4⟩
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ by simp [hu2 i j hij],
    fun i j hij ↦ ?_, fun i j hij ↦ by simp [← map_inv, hu4 i j hij]⟩
  · dsimp at hij; subst hij
    rw [rationalGLHom_val_apply, hu1 i i rfl, Matrix.one_apply_eq, map_one, Matrix.one_apply_eq]
  · dsimp at hij; subst hij
    rw [← map_inv, rationalGLHom_val_apply, hu3 i i rfl, Matrix.one_apply_eq, map_one,
      Matrix.one_apply_eq]

/-- The generic unipotent character $\psi_U$ vanishes on every rational matrix in $U_n(F)$ when
$\psi|_F = 1$. -/
theorem genericUnipotentChar_rationalGLHom {n : ℕ} {ψ : AddChar (AdeleRing R F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    {u : GL (Fin n) F} (hu : u ∈ maxUnipotentSubgroup F n) :
    genericUnipotentChar n ψ
      ⟨rationalGLHom R F n u, rationalGLHom_mem_maxUnipotentSubgroup R F hu⟩ = 1 := by
  rw [genericUnipotentChar_apply]
  have hs : superdiagSum (rationalGLHom R F n u).val =
      algebraMap F (AdeleRing R F) (superdiagSum u.val) := by
    simp only [superdiagSum_def, map_sum, rationalGLHom_val_apply]
  rw [hs, hψ]

/-- Left $U_m(F)$-invariance of the global Whittaker function along the mirabolic embedding
$\mathrm{GL}_m(F) \hookrightarrow \mathrm{GL}_{m+1}(F)$:
$W_\varphi(\iota(u \gamma) g) = W_\varphi(\iota(\gamma) g)$ for $u \in U_m(F)$. -/
theorem globalWhittakerFun_mirabolic_left_unipotent_invariant {m : ℕ}
    {ψ : AddChar (AdeleRing R F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F (m + 1)) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F (m + 1)) μU)
    {φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin (m + 1)) F, ∀ x, φ (rationalGLHom R F (m + 1) γ * x) = φ x)
    {u : GL (Fin m) F} (hu : u ∈ maxUnipotentSubgroup F m)
    (γ : GL (Fin m) F) (g : GL (Fin (m + 1)) (AdeleRing R F)) :
    globalWhittakerFun R F (m + 1) ψ hψ μU φ
        (rationalGLHom R F (m + 1) (mirabolicEmbed F m (u * γ)) * g) =
      globalWhittakerFun R F (m + 1) ψ hψ μU φ
        (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * g) := by
  have hmu := mirabolicEmbed_mem_maxUnipotentSubgroup hu
  let uA : maxUnipotentSubgroup (AdeleRing R F) (m + 1) :=
    ⟨rationalGLHom R F (m + 1) (mirabolicEmbed F m u),
      rationalGLHom_mem_maxUnipotentSubgroup R F hmu⟩
  rw [map_mul, map_mul, mul_assoc]
  have hcov := globalWhittakerFun_unipotent_mul hψ hmeas hμU hφ uA
    (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * g)
  simpa [uA, genericUnipotentChar_rationalGLHom R F hψ hmu] using hcov

/-- Individual Fourier term $W_\varphi(\iota(\gamma) g)$ descended to the right-coset space
$U_m(F) \backslash \mathrm{GL}_m(F)$ for the Piatetski-Shapiro--Shalika expansion on
$\mathrm{GL}_{m+1}(\mathbb{A}_F)$. -/
noncomputable def shalikaFourierTerm (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1))))
    (φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ) (g : GL (Fin (m + 1)) (AdeleRing R F))
    (c : RightCosetQuotient (maxUnipotentSubgroup F m)) : ℂ :=
  leftCosetEval (maxUnipotentSubgroup F m)
    (fun γ : GL (Fin m) F ↦
      globalWhittakerFun R F (m + 1) ψ hψ μU φ
        (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * g)) c

/-- Defining formula for `PaperLib.AutomorphicForm.shalikaFourierTerm`. -/
lemma shalikaFourierTerm_def (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1))))
    (φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ) (g : GL (Fin (m + 1)) (AdeleRing R F))
    (c : RightCosetQuotient (maxUnipotentSubgroup F m)) :
    shalikaFourierTerm R F m ψ hψ μU φ g c =
      leftCosetEval (maxUnipotentSubgroup F m)
        (fun γ : GL (Fin m) F ↦
          globalWhittakerFun R F (m + 1) ψ hψ μU φ
            (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * g)) c := by rfl

/-- Evaluation of `PaperLib.AutomorphicForm.shalikaFourierTerm` on a coset representative
$U_m(F)\gamma \in U_m(F) \backslash \mathrm{GL}_m(F)$. -/
theorem shalikaFourierTerm_mk {m : ℕ} {ψ : AddChar (AdeleRing R F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F (m + 1)) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F (m + 1)) μU)
    {φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin (m + 1)) F, ∀ x, φ (rationalGLHom R F (m + 1) γ * x) = φ x)
    (g : GL (Fin (m + 1)) (AdeleRing R F)) (γ : GL (Fin m) F) :
    shalikaFourierTerm R F m ψ hψ μU φ g (Quotient.mk _ γ) =
      globalWhittakerFun R F (m + 1) ψ hψ μU φ
        (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * g) :=
  leftCosetEval_mk (fun _ hu δ ↦
    globalWhittakerFun_mirabolic_left_unipotent_invariant R F hψ hmeas hμU hφ hu δ g) γ

/-- The Shalika Fourier terms of the zero function vanish identically. -/
@[simp, grind =]
lemma shalikaFourierTerm_zero (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1))))
    (g : GL (Fin (m + 1)) (AdeleRing R F))
    (c : RightCosetQuotient (maxUnipotentSubgroup F m)) :
    shalikaFourierTerm R F m ψ hψ μU 0 g c = 0 := by
  rw [shalikaFourierTerm_def,
    show (fun γ : GL (Fin m) F ↦ globalWhittakerFun R F (m + 1) ψ hψ μU 0
      (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * g)) = 0 from funext fun _ ↦ by simp,
    leftCosetEval_zero, Pi.zero_apply]

/-- Right-translation covariance of `PaperLib.AutomorphicForm.shalikaFourierTerm`. -/
theorem shalikaFourierTerm_rightTranslate (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1))))
    (h : GL (Fin (m + 1)) (AdeleRing R F)) (φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ)
    (g : GL (Fin (m + 1)) (AdeleRing R F))
    (c : RightCosetQuotient (maxUnipotentSubgroup F m)) :
    shalikaFourierTerm R F m ψ hψ μU (adelicRightTranslate R F h φ) g c =
      shalikaFourierTerm R F m ψ hψ μU φ (g * h) c := by
  rw [shalikaFourierTerm_def, shalikaFourierTerm_def]
  have hfn :
      (fun γ : GL (Fin m) F ↦
          globalWhittakerFun R F (m + 1) ψ hψ μU (adelicRightTranslate R F h φ)
            (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * g)) =
        fun γ : GL (Fin m) F ↦
          globalWhittakerFun R F (m + 1) ψ hψ μU φ
            (rationalGLHom R F (m + 1) (mirabolicEmbed F m γ) * (g * h)) := by
    ext γ; rw [globalWhittakerFun_rightTranslate, mul_assoc]
  rw [hfn]

/-- Piatetski-Shapiro--Shalika Fourier expansion predicate on $\mathrm{GL}_{m+1}(\mathbb{A}_F)$:
$\varphi(g) = \sum_{\gamma \in U_m(F) \backslash \mathrm{GL}_m(F)} W_\varphi(\iota(\gamma) g)$
for every $g \in \mathrm{GL}_{m+1}(\mathbb{A}_F)$. -/
def HasShalikaFourierExpansion (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1))))
    (φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ) : Prop :=
  ∀ g : GL (Fin (m + 1)) (AdeleRing R F),
    HasSum (fun c : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
      shalikaFourierTerm R F m ψ hψ μU φ g c) (φ g)

/-- Defining equality for `PaperLib.AutomorphicForm.HasShalikaFourierExpansion`. -/
lemma hasShalikaFourierExpansion_def (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1))))
    (φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ) :
    HasShalikaFourierExpansion R F m ψ hψ μU φ =
      (∀ g : GL (Fin (m + 1)) (AdeleRing R F),
        HasSum (fun c : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
          shalikaFourierTerm R F m ψ hψ μU φ g c) (φ g)) := by rfl

/-- Equivalence characterization for `PaperLib.AutomorphicForm.HasShalikaFourierExpansion`. -/
@[grind =]
lemma hasShalikaFourierExpansion_iff (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1))))
    (φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ) :
    HasShalikaFourierExpansion R F m ψ hψ μU φ ↔
      ∀ g : GL (Fin (m + 1)) (AdeleRing R F),
        HasSum (fun c : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
          shalikaFourierTerm R F m ψ hψ μU φ g c) (φ g) := by rfl

/-- The zero function trivially admits a Shalika Fourier expansion. -/
theorem hasShalikaFourierExpansion_zero (m : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))) :
    HasShalikaFourierExpansion R F m ψ hψ μU 0 := fun _ ↦ by
  simp [shalikaFourierTerm_zero]

/-- Base case $\mathrm{GL}_1$ ($m = 0$): the Shalika Fourier term equals the global Whittaker
function unconditionally at every coset. -/
theorem shalikaFourierTerm_zero_rank (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1)))
    (φ : GL (Fin 1) (AdeleRing R F) → ℂ) (g : GL (Fin 1) (AdeleRing R F))
    (c : RightCosetQuotient (maxUnipotentSubgroup F 0)) :
    shalikaFourierTerm R F 0 ψ hψ μU φ g c = globalWhittakerFun R F 1 ψ hψ μU φ g := by
  have hgl0 : Subsingleton (GL (Fin 0) F) :=
    ⟨fun _ _ ↦ Units.ext <| Matrix.ext fun i ↦ Fin.elim0 i⟩
  have hinv : IsLeftSubgroupInvariant (maxUnipotentSubgroup F 0)
      (fun δ : GL (Fin 0) F ↦
        globalWhittakerFun R F 1 ψ hψ μU φ
          (rationalGLHom R F 1 (mirabolicEmbed F 0 δ) * g)) :=
    fun u _ δ ↦ by rw [Subsingleton.elim (u * δ) δ]
  refine Quotient.inductionOn c fun γ ↦ ?_
  rw [shalikaFourierTerm_def, leftCosetEval_mk hinv, Subsingleton.elim γ 1, map_one, map_one,
    one_mul]

/-- Base case $\mathrm{GL}_1$ ($m = 0$): `PaperLib.AutomorphicForm.HasShalikaFourierExpansion`
reduces
identically to $\varphi(g) = W_\varphi(g)$ for all $g \in \mathrm{GL}_1(\mathbb{A}_F)$. -/
theorem hasShalikaFourierExpansion_zero_iff (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1)))
    (φ : GL (Fin 1) (AdeleRing R F) → ℂ) :
    HasShalikaFourierExpansion R F 0 ψ hψ μU φ ↔
      ∀ g : GL (Fin 1) (AdeleRing R F), φ g = globalWhittakerFun R F 1 ψ hψ μU φ g := by
  let _ : Unique (RightCosetQuotient (maxUnipotentSubgroup F 0)) :=
    { default := Quotient.mk _ 1
      uniq := fun c ↦ (subsingleton_rightCosetQuotient_maxUnipotent_zero F).elim c _ }
  rw [hasShalikaFourierExpansion_iff]
  refine forall_congr' fun g ↦ ?_
  rw [funext (shalikaFourierTerm_zero_rank R F ψ hψ μU φ g)]
  exact ⟨fun hs ↦ hs.unique (hasSum_unique _), fun heq ↦ heq ▸ hasSum_unique _⟩

/-- Positive and negative witnesses for `PaperLib.AutomorphicForm.HasShalikaFourierExpansion` at
rank $1$:
with the Dirac measure on the trivial quotient $U_1(F)\backslash U_1(\mathbb{A}_F)$, the constant
function $1$ admits a Shalika expansion, whereas with the zero measure it does not. -/
theorem exists_hasShalikaFourierExpansion_rank_one (ψ : AddChar (AdeleRing R F) Circle)
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1) :
    let _ : MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1)) := ⊤
    (∃ (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1)))
        (φ : GL (Fin 1) (AdeleRing R F) → ℂ),
        φ ≠ 0 ∧ HasShalikaFourierExpansion R F 0 ψ hψ μU φ) ∧
    (∃ (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1)))
        (φ : GL (Fin 1) (AdeleRing R F) → ℂ),
        ¬ HasShalikaFourierExpansion R F 0 ψ hψ μU φ) := by
  let _ : MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F 1)) := ⊤
  refine ⟨⟨Measure.dirac (Quotient.mk _ 1), fun _ ↦ 1,
    fun h ↦ one_ne_zero (congrFun h 1), ?_⟩, ⟨0, fun _ ↦ 1, ?_⟩⟩
  · rw [hasShalikaFourierExpansion_zero_iff]
    intro g
    rw [globalWhittakerFun_def, integral_dirac' _ _ (Measurable.of_discrete.stronglyMeasurable)]
    have hinv : ∀ γ : GL (Fin 1) F, ∀ x,
        (fun _ : GL (Fin 1) (AdeleRing R F) ↦ (1 : ℂ)) (rationalGLHom R F 1 γ * x) = 1 :=
      fun _ _ ↦ rfl
    rw [whittakerIntegrand_mk hψ hinv, map_one, Circle.coe_one, map_one, mul_one]
  · rw [hasShalikaFourierExpansion_zero_iff]
    intro h
    have h1 := h 1
    rw [globalWhittakerFun_def, integral_zero_measure] at h1
    exact one_ne_zero h1

/-- **Injectivity of the Global Whittaker Transform**: if two functions on
$\mathrm{GL}_{m+1}(\mathbb{A}_F)$ both admit a Piatetski-Shapiro--Shalika Fourier expansion and
have identical global Whittaker functions, then they are equal identically. -/
theorem eq_of_globalWhittakerFun_eq_of_hasShalikaFourierExpansion {m : ℕ}
    {ψ : AddChar (AdeleRing R F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))}
    {φ₁ φ₂ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ}
    (h₁ : HasShalikaFourierExpansion R F m ψ hψ μU φ₁)
    (h₂ : HasShalikaFourierExpansion R F m ψ hψ μU φ₂)
    (hW : globalWhittakerFun R F (m + 1) ψ hψ μU φ₁ =
      globalWhittakerFun R F (m + 1) ψ hψ μU φ₂) :
    φ₁ = φ₂ := by
  ext g
  have hterm : (fun c : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
      shalikaFourierTerm R F m ψ hψ μU φ₁ g c) =
      fun c : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
        shalikaFourierTerm R F m ψ hψ μU φ₂ g c :=
    funext fun c ↦ by rw [shalikaFourierTerm_def, shalikaFourierTerm_def, hW]
  have hs₁ := h₁ g
  rw [hterm] at hs₁
  exact hs₁.unique (h₂ g)

variable {R F}

/-- Stability of `PaperLib.AutomorphicForm.HasShalikaFourierExpansion` under adelic right
translation. -/
theorem HasShalikaFourierExpansion.rightTranslate {m : ℕ}
    {ψ : AddChar (AdeleRing R F) Circle}
    {hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1}
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))}
    {φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ}
    (hφ : HasShalikaFourierExpansion R F m ψ hψ μU φ)
    (h : GL (Fin (m + 1)) (AdeleRing R F)) :
    HasShalikaFourierExpansion R F m ψ hψ μU (adelicRightTranslate R F h φ) := fun g ↦ by
  rw [funext (shalikaFourierTerm_rightTranslate R F m ψ hψ μU h φ g), adelicRightTranslate_apply]
  exact hφ (g * h)

/-- Stability of `PaperLib.AutomorphicForm.HasShalikaFourierExpansion` under $\mathbb{C}$-scalar
multiplication on left $\mathrm{GL}_{m+1}(F)$-invariant functions. -/
theorem HasShalikaFourierExpansion.smul {m : ℕ}
    {ψ : AddChar (AdeleRing R F) Circle}
    {hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1}
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F (m + 1)) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F (m + 1)) μU)
    {φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ}
    (hinv : ∀ γ : GL (Fin (m + 1)) F, ∀ x, φ (rationalGLHom R F (m + 1) γ * x) = φ x)
    (hφ : HasShalikaFourierExpansion R F m ψ hψ μU φ) (c : ℂ) :
    HasShalikaFourierExpansion R F m ψ hψ μU (c • φ) := by
  have hinv_c : ∀ γ : GL (Fin (m + 1)) F, ∀ x,
      (c • φ) (rationalGLHom R F (m + 1) γ * x) = (c • φ) x :=
    fun γ x ↦ by simp [hinv γ x]
  intro g
  have hterm : (fun z : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
      shalikaFourierTerm R F m ψ hψ μU (c • φ) g z) =
      fun z : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
        c * shalikaFourierTerm R F m ψ hψ μU φ g z := by
    ext z
    refine Quotient.inductionOn z fun γ ↦ ?_
    rw [shalikaFourierTerm_mk R F hψ hmeas hμU hinv_c,
      shalikaFourierTerm_mk R F hψ hmeas hμU hinv, globalWhittakerFun_smul hψ c hinv]
  rw [hterm, Pi.smul_apply, smul_eq_mul]
  exact (hφ g).mul_left c

/-- Stability of `PaperLib.AutomorphicForm.HasShalikaFourierExpansion` under addition of left
$\mathrm{GL}_{m+1}(F)$-invariant functions with integrable Whittaker integrands. -/
theorem HasShalikaFourierExpansion.add {m : ℕ}
    {ψ : AddChar (AdeleRing R F) Circle}
    {hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1}
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F (m + 1)) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F (m + 1)) μU)
    {φ₁ φ₂ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ}
    (hinv₁ : ∀ γ : GL (Fin (m + 1)) F, ∀ x, φ₁ (rationalGLHom R F (m + 1) γ * x) = φ₁ x)
    (hinv₂ : ∀ γ : GL (Fin (m + 1)) F, ∀ x, φ₂ (rationalGLHom R F (m + 1) γ * x) = φ₂ x)
    (hint₁ : ∀ g, Integrable (whittakerIntegrand R F (m + 1) ψ hψ φ₁ g) μU)
    (hint₂ : ∀ g, Integrable (whittakerIntegrand R F (m + 1) ψ hψ φ₂ g) μU)
    (hφ₁ : HasShalikaFourierExpansion R F m ψ hψ μU φ₁)
    (hφ₂ : HasShalikaFourierExpansion R F m ψ hψ μU φ₂) :
    HasShalikaFourierExpansion R F m ψ hψ μU (φ₁ + φ₂) := by
  have hinv_add : ∀ γ : GL (Fin (m + 1)) F, ∀ x,
      (φ₁ + φ₂) (rationalGLHom R F (m + 1) γ * x) = (φ₁ + φ₂) x :=
    fun γ x ↦ by simp [hinv₁ γ x, hinv₂ γ x]
  intro g
  have hterm : (fun z : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
      shalikaFourierTerm R F m ψ hψ μU (φ₁ + φ₂) g z) =
      fun z : RightCosetQuotient (maxUnipotentSubgroup F m) ↦
        shalikaFourierTerm R F m ψ hψ μU φ₁ g z +
          shalikaFourierTerm R F m ψ hψ μU φ₂ g z := by
    ext z
    refine Quotient.inductionOn z fun γ ↦ ?_
    rw [shalikaFourierTerm_mk R F hψ hmeas hμU hinv_add,
      shalikaFourierTerm_mk R F hψ hmeas hμU hinv₁,
      shalikaFourierTerm_mk R F hψ hmeas hμU hinv₂,
      globalWhittakerFun_add hψ hinv₁ hinv₂ (hint₁ _) (hint₂ _)]
  rw [hterm, Pi.add_apply]
  exact (hφ₁ g).add (hφ₂ g)

end AdelicShalika

end ShalikaFourierExpansion

section WhittakerMultiplicityOne

section AbstractMultiplicityOne

variable {K G A M : Type*} [Field K] [Monoid G] [AddCommGroup A] [Module K A]
  [AddCommGroup M] [Module K M]

private lemma exists_smul_eq_of_rank_le_one {E : Type*} [AddCommGroup E] [Module K E]
    (hrank : Module.rank K E ≤ 1) {x : E} (hx : x ≠ 0) (y : E) :
    ∃ c : K, c • x = y := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent K (![x, y] : Fin 2 → E) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have h2 : g 1 • y = -(g 0 • x) := eq_neg_of_add_eq_zero_right hsum
      have hy : (-(g 1)⁻¹ * g 0) • x = y := by
        calc (-(g 1)⁻¹ * g 0) • x
            = (g 1)⁻¹ • -(g 0 • x) := by rw [smul_neg, neg_mul, neg_smul, mul_smul]
          _ = (g 1)⁻¹ • (g 1 • y) := by rw [← h2]
          _ = y := inv_smul_smul₀ h1 y
      exact hno (-(g 1)⁻¹ * g 0) hy
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hx
    intro i; fin_cases i <;> assumption
  have hcard : (2 : Cardinal) ≤ Module.rank K E := by
    simpa [Cardinal.mk_fintype] using hli.cardinal_lift_le_rank
  exact absurd (hcard.trans hrank) (by norm_num)

/-- **Scalar Rigidity under Whittaker Multiplicity One (general rank form)**: if $V_1, V_2 \le A$
are $G$-invariant subspaces linked by a $G$-equivariant isomorphism $e \colon V_1 \xrightarrow{\sim}
V_2$, $V_1 \ne 0$, an intertwining map $W \colon A \to M$ is injective on $V_1 + V_2$, and
$\dim_K \mathrm{Hom}_G(V_1, M) \le 1$, then $e$ acts by a nonzero scalar $c \in K^\times$. -/
theorem equiv_eq_smul_of_intertwining_rank_le_one
    {ρ_A : Representation K G A} {ρ_M : Representation K G M}
    {V₁ V₂ : Submodule K A}
    (hV₁ : ∀ g, V₁ ≤ V₁.comap (ρ_A g))
    (e : V₁ ≃ₗ[K] V₂)
    (he : ∀ g (v : V₁), (e ⟨ρ_A g v.1, hV₁ g v.2⟩ : A) = ρ_A g (e v : A))
    (hV₁_ne : V₁ ≠ ⊥)
    (W : Representation.IntertwiningMap ρ_A ρ_M)
    (hWinj : ∀ φ ∈ V₁ ⊔ V₂, W φ = 0 → φ = 0)
    (hrank : Module.rank K (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M) ≤
      1) :
    ∃ c : K, c ≠ 0 ∧ ∀ v : V₁, (e v : A) = c • (v : A) := by
  let W₁ : Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M :=
    { toLinearMap := W.toLinearMap.comp V₁.subtype
      isIntertwining' := fun g ↦ by
        ext v
        exact Representation.IntertwiningMap.isIntertwining ρ_A ρ_M W g v.1 }
  let W₂ : Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M :=
    { toLinearMap := W.toLinearMap.comp (V₂.subtype.comp e.toLinearMap)
      isIntertwining' := fun g ↦ by
        ext v
        change W (e ⟨ρ_A g v.1, hV₁ g v.2⟩ : A) = ρ_M g (W (e v : A))
        rw [he g v, Representation.IntertwiningMap.isIntertwining ρ_A ρ_M W] }
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ : ∃ v ∈ V₁, v ≠ 0 := by
    by_contra h; push Not at h
    exact hV₁_ne (eq_bot_iff.mpr fun v hv ↦ by simp [h v hv])
  have hW₁_ne : W₁ ≠ 0 := by
    intro h0
    have hWv : W v₀ = 0 := by
      have h := congrArg (fun f : Representation.IntertwiningMap _ _ ↦ f ⟨v₀, hv₀_mem⟩) h0
      simpa [W₁] using h
    exact hv₀_ne (hWinj v₀ (Submodule.mem_sup_left hv₀_mem) hWv)
  have hW₂_ne : W₂ ≠ 0 := by
    intro h0
    have hWe : W (e ⟨v₀, hv₀_mem⟩ : A) = 0 := by
      have h := congrArg (fun f : Representation.IntertwiningMap _ _ ↦ f ⟨v₀, hv₀_mem⟩) h0
      simpa [W₂] using h
    have hev0 : e ⟨v₀, hv₀_mem⟩ = 0 :=
      Subtype.ext (hWinj _ (Submodule.mem_sup_right (e ⟨v₀, hv₀_mem⟩).2) hWe)
    exact hv₀_ne (congrArg Subtype.val (e.injective (hev0.trans (map_zero e).symm)))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_rank_le_one hrank hW₁_ne W₂
  have hc_ne : c ≠ 0 := fun hc0 ↦ hW₂_ne (by rw [hc0, zero_smul] at hc; exact hc.symm)
  refine ⟨c, hc_ne, fun v ↦ ?_⟩
  have hmem : (e v : A) - c • (v : A) ∈ V₁ ⊔ V₂ :=
    Submodule.sub_mem _ (Submodule.mem_sup_right (e v).2)
      (Submodule.smul_mem _ c (Submodule.mem_sup_left v.2))
  have hWsub : W ((e v : A) - c • (v : A)) = 0 := by
    rw [map_sub, map_smul]
    have hcv := congrArg (fun f : Representation.IntertwiningMap _ _ ↦ f v) hc
    change c • W (v : A) = W (e v : A) at hcv
    rw [hcv, sub_self]
  exact sub_eq_zero.mp (hWinj _ hmem hWsub)

/-- **Shalika Global Multiplicity One (general rank form)**: if $V_1, V_2 \le A$ are $G$-invariant
subspaces linked by a $G$-equivariant isomorphism $e \colon V_1 \xrightarrow{\sim} V_2$, an
intertwining map $W \colon A \to M$ is injective on $V_1 + V_2$, and
$\dim_K \mathrm{Hom}_G(V_1, M) \le 1$, then $V_1 = V_2$ literally as submodules of $A$. -/
theorem subspace_eq_of_equiv_of_intertwining_rank_le_one
    {ρ_A : Representation K G A} {ρ_M : Representation K G M}
    {V₁ V₂ : Submodule K A}
    (hV₁ : ∀ g, V₁ ≤ V₁.comap (ρ_A g))
    (e : V₁ ≃ₗ[K] V₂)
    (he : ∀ g (v : V₁), (e ⟨ρ_A g v.1, hV₁ g v.2⟩ : A) = ρ_A g (e v : A))
    (W : Representation.IntertwiningMap ρ_A ρ_M)
    (hWinj : ∀ φ ∈ V₁ ⊔ V₂, W φ = 0 → φ = 0)
    (hrank : Module.rank K (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M) ≤
      1) :
    V₁ = V₂ := by
  by_cases hbot : V₁ = ⊥
  · refine le_antisymm (hbot ▸ bot_le) fun w hw ↦ ?_
    have hv : e.symm ⟨w, hw⟩ = 0 := Subtype.ext <| by
      have hmem : (e.symm ⟨w, hw⟩ : A) ∈ (⊥ : Submodule K A) := hbot ▸ (e.symm ⟨w, hw⟩).2
      simpa using hmem
    have hweq : w = 0 := congrArg Subtype.val (by simpa using congrArg e hv : (⟨w, hw⟩ : V₂) = 0)
    exact hweq ▸ Submodule.zero_mem V₁
  · obtain ⟨c, hc_ne, hce⟩ :=
      equiv_eq_smul_of_intertwining_rank_le_one hV₁ e he hbot W hWinj hrank
    refine le_antisymm ?_ ?_
    · intro u hu
      let v : V₁ := c⁻¹ • ⟨u, hu⟩
      have hev : (e v : A) = u := by
        rw [hce v]; change c • (c⁻¹ • u) = u; rw [smul_inv_smul₀ hc_ne]
      exact hev ▸ (e v).2
    · intro w hw
      let v : V₁ := e.symm ⟨w, hw⟩
      have hev : w = c • (v : A) := by simpa [v] using hce v
      exact hev ▸ Submodule.smul_mem V₁ c v.2

/-- **Scalar Rigidity under Whittaker Multiplicity One (`finrank` form)**: finite-dimensional
specialization of `PaperLib.AutomorphicForm.equiv_eq_smul_of_intertwining_rank_le_one`. -/
theorem equiv_eq_smul_of_intertwining_finrank_le_one
    {ρ_A : Representation K G A} {ρ_M : Representation K G M}
    {V₁ V₂ : Submodule K A}
    (hV₁ : ∀ g, V₁ ≤ V₁.comap (ρ_A g))
    (e : V₁ ≃ₗ[K] V₂)
    (he : ∀ g (v : V₁), (e ⟨ρ_A g v.1, hV₁ g v.2⟩ : A) = ρ_A g (e v : A))
    (hV₁_ne : V₁ ≠ ⊥)
    (W : Representation.IntertwiningMap ρ_A ρ_M)
    (hWinj : ∀ φ ∈ V₁ ⊔ V₂, W φ = 0 → φ = 0)
    [Module.Finite K (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M)]
    (hdim : Module.finrank K
      (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M) ≤ 1) :
    ∃ c : K, c ≠ 0 ∧ ∀ v : V₁, (e v : A) = c • (v : A) :=
  equiv_eq_smul_of_intertwining_rank_le_one hV₁ e he hV₁_ne W hWinj
    (by rw [← Module.finrank_eq_rank]; exact_mod_cast hdim)

/-- **Shalika Global Multiplicity One (`finrank` form)**: if $V_1, V_2 \le A$ are $G$-invariant
subspaces linked by a $G$-equivariant isomorphism $e \colon V_1 \xrightarrow{\sim} V_2$, an
intertwining map $W \colon A \to M$ is injective on $V_1 + V_2$, and
$\dim_K \mathrm{Hom}_G(V_1, M) \le 1$, then $V_1 = V_2$ literally as submodules of $A$. -/
theorem subspace_eq_of_equiv_of_intertwining_finrank_le_one
    {ρ_A : Representation K G A} {ρ_M : Representation K G M}
    {V₁ V₂ : Submodule K A}
    (hV₁ : ∀ g, V₁ ≤ V₁.comap (ρ_A g))
    (e : V₁ ≃ₗ[K] V₂)
    (he : ∀ g (v : V₁), (e ⟨ρ_A g v.1, hV₁ g v.2⟩ : A) = ρ_A g (e v : A))
    (W : Representation.IntertwiningMap ρ_A ρ_M)
    (hWinj : ∀ φ ∈ V₁ ⊔ V₂, W φ = 0 → φ = 0)
    [Module.Finite K (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M)]
    (hdim : Module.finrank K
      (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M) ≤ 1) :
    V₁ = V₂ :=
  subspace_eq_of_equiv_of_intertwining_rank_le_one hV₁ e he W hWinj
    (by rw [← Module.finrank_eq_rank]; exact_mod_cast hdim)

end AbstractMultiplicityOne

section AdelicMultiplicityOne

variable {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- **Shalika Global Whittaker Multiplicity One for $\mathrm{GL}_{m+1}(\mathbb{A}_F)$**:
two right-translation-invariant subspaces $V_1, V_2$ of left $\mathrm{GL}_{m+1}(F)$-invariant
functions admitting Piatetski-Shapiro--Shalika Fourier expansions and integrable Whittaker
integrands that are linked by a $\mathrm{GL}_{m+1}(\mathbb{A}_F)$-equivariant isomorphism
$V_1 \xrightarrow{\sim} V_2$ with $\dim_{\mathbb{C}} \mathrm{Hom}_G(V_1, \mathcal{W}(\psi)) \le 1$
must coincide identically as subspaces ($V_1 = V_2$). -/
theorem cuspidalSubspace_eq_of_equiv_of_whittaker_dim_le_one {m : ℕ}
    {ψ : AddChar (AdeleRing R F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F (m + 1)))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F (m + 1)) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F (m + 1)) μU)
    {V₁ V₂ : Submodule ℂ (GL (Fin (m + 1)) (AdeleRing R F) → ℂ)}
    (hV₁ : ∀ h, V₁ ≤ V₁.comap (adelicRightRep R F (m + 1) h))
    (hV₂ : ∀ h, V₂ ≤ V₂.comap (adelicRightRep R F (m + 1) h))
    (hinv₁ : ∀ φ ∈ V₁, ∀ γ : GL (Fin (m + 1)) F, ∀ g,
      φ (rationalGLHom R F (m + 1) γ * g) = φ g)
    (hinv₂ : ∀ φ ∈ V₂, ∀ γ : GL (Fin (m + 1)) F, ∀ g,
      φ (rationalGLHom R F (m + 1) γ * g) = φ g)
    (hint₁ : ∀ φ ∈ V₁, ∀ g, Integrable (whittakerIntegrand R F (m + 1) ψ hψ φ g) μU)
    (hint₂ : ∀ φ ∈ V₂, ∀ g, Integrable (whittakerIntegrand R F (m + 1) ψ hψ φ g) μU)
    (hsh₁ : ∀ φ ∈ V₁, HasShalikaFourierExpansion R F m ψ hψ μU φ)
    (hsh₂ : ∀ φ ∈ V₂, HasShalikaFourierExpansion R F m ψ hψ μU φ)
    (e : V₁ ≃ₗ[ℂ] V₂)
    (he : ∀ h (v : V₁),
      (e ⟨adelicRightRep R F (m + 1) h v.1, hV₁ h v.2⟩ :
          GL (Fin (m + 1)) (AdeleRing R F) → ℂ) =
        adelicRightRep R F (m + 1) h (e v : GL (Fin (m + 1)) (AdeleRing R F) → ℂ))
    [Module.Finite ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep R F (m + 1)).subrepresentation V₁ hV₁)
        (adelicWhittakerRep R F (m + 1) ψ))]
    (hdim : Module.finrank ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep R F (m + 1)).subrepresentation V₁ hV₁)
        (adelicWhittakerRep R F (m + 1) ψ)) ≤ 1) :
    V₁ = V₂ := by
  have hsup : ∀ h, V₁ ⊔ V₂ ≤ (V₁ ⊔ V₂).comap (adelicRightRep R F (m + 1) h) := fun h ↦
    sup_le ((hV₁ h).trans (Submodule.comap_mono le_sup_left))
      ((hV₂ h).trans (Submodule.comap_mono le_sup_right))
  have hinv_sup : ∀ φ ∈ V₁ ⊔ V₂, ∀ γ : GL (Fin (m + 1)) F, ∀ g,
      φ (rationalGLHom R F (m + 1) γ * g) = φ g := by
    intro φ hφ γ g
    rcases Submodule.mem_sup.mp hφ with ⟨φ₁, h₁, φ₂, h₂, rfl⟩
    simp [hinv₁ φ₁ h₁ γ g, hinv₂ φ₂ h₂ γ g]
  have hint_sup : ∀ φ ∈ V₁ ⊔ V₂, ∀ g,
      Integrable (whittakerIntegrand R F (m + 1) ψ hψ φ g) μU := by
    intro φ hφ g
    rcases Submodule.mem_sup.mp hφ with ⟨φ₁, h₁, φ₂, h₂, rfl⟩
    rw [funext (whittakerIntegrand_add hψ (hinv₁ φ₁ h₁) (hinv₂ φ₂ h₂) g)]
    exact (hint₁ φ₁ h₁ g).add (hint₂ φ₂ h₂ g)
  have hsh_sup : ∀ φ ∈ V₁ ⊔ V₂, HasShalikaFourierExpansion R F m ψ hψ μU φ := by
    intro φ hφ
    rcases Submodule.mem_sup.mp hφ with ⟨φ₁, h₁, φ₂, h₂, rfl⟩
    exact (hsh₁ φ₁ h₁).add hmeas hμU (hinv₁ φ₁ h₁) (hinv₂ φ₂ h₂)
      (hint₁ φ₁ h₁) (hint₂ φ₂ h₂) (hsh₂ φ₂ h₂)
  let ρA := (adelicRightRep R F (m + 1)).subrepresentation (V₁ ⊔ V₂) hsup
  let W := globalWhittakerIntertwiningMap hψ μU hmeas hμU (V₁ ⊔ V₂) hsup hinv_sup hint_sup
  let U₁ : Submodule ℂ ↥(V₁ ⊔ V₂) := V₁.comap (V₁ ⊔ V₂).subtype
  let U₂ : Submodule ℂ ↥(V₁ ⊔ V₂) := V₂.comap (V₁ ⊔ V₂).subtype
  have hU₁ : ∀ h, U₁ ≤ U₁.comap (ρA h) := fun h _ hx ↦ hV₁ h hx
  let i₁ : V₁ ≃ₗ[ℂ] U₁ :=
    { toFun := fun v ↦ ⟨⟨v.1, Submodule.mem_sup_left v.2⟩, v.2⟩
      invFun := fun u ↦ ⟨u.1.1, u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let i₂ : V₂ ≃ₗ[ℂ] U₂ :=
    { toFun := fun v ↦ ⟨⟨v.1, Submodule.mem_sup_right v.2⟩, v.2⟩
      invFun := fun u ↦ ⟨u.1.1, u.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e' : U₁ ≃ₗ[ℂ] U₂ := i₁.symm.trans (e.trans i₂)
  have he' : ∀ h (u : U₁), (e' ⟨ρA h u.1, hU₁ h u.2⟩ : ↥(V₁ ⊔ V₂)) = ρA h (e' u : ↥(V₁ ⊔ V₂)) :=
    fun h u ↦ Subtype.ext (he h (i₁.symm u))
  have hWinj : ∀ φ ∈ U₁ ⊔ U₂, W φ = 0 → φ = 0 := by
    intro φ _ hWφ
    apply Subtype.ext
    have hW0 : globalWhittakerFun R F (m + 1) ψ hψ μU φ.1 =
        globalWhittakerFun R F (m + 1) ψ hψ μU 0 := by
      have hval : (W φ : GL (Fin (m + 1)) (AdeleRing R F) → ℂ) = 0 := congrArg Subtype.val hWφ
      rw [← globalWhittakerIntertwiningMap_apply hψ μU hmeas hμU (V₁ ⊔ V₂) hsup hinv_sup hint_sup φ,
        hval]
      ext g; simp
    exact eq_of_globalWhittakerFun_eq_of_hasShalikaFourierExpansion R F hψ
      (hsh_sup φ.1 φ.2) (hasShalikaFourierExpansion_zero R F m ψ hψ μU) hW0
  let homEquiv :
      Representation.IntertwiningMap (ρA.subrepresentation U₁ hU₁)
          (adelicWhittakerRep R F (m + 1) ψ) ≃ₗ[ℂ]
        Representation.IntertwiningMap
          ((adelicRightRep R F (m + 1)).subrepresentation V₁ hV₁)
          (adelicWhittakerRep R F (m + 1) ψ) :=
    { toFun := fun f ↦
        { toLinearMap := f.toLinearMap.comp i₁.toLinearMap
          isIntertwining' := fun h ↦ by
            ext v g
            exact congrFun
              (congrArg Subtype.val
                (Representation.IntertwiningMap.isIntertwining _ _ f h (i₁ v))) g }
      invFun := fun f ↦
        { toLinearMap := f.toLinearMap.comp i₁.symm.toLinearMap
          isIntertwining' := fun h ↦ by
            ext u g
            exact congrFun
              (congrArg Subtype.val
                (Representation.IntertwiningMap.isIntertwining _ _ f h (i₁.symm u))) g }
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have hrank :
      Module.rank ℂ
        (Representation.IntertwiningMap (ρA.subrepresentation U₁ hU₁)
          (adelicWhittakerRep R F (m + 1) ψ)) ≤ 1 := by
    rw [homEquiv.rank_eq, ← Module.finrank_eq_rank]
    exact_mod_cast hdim
  have hUeq : U₁ = U₂ :=
    subspace_eq_of_equiv_of_intertwining_rank_le_one hU₁ e' he' W hWinj hrank
  ext φ
  constructor
  · intro hφ
    have hmem : (⟨φ, Submodule.mem_sup_left hφ⟩ : ↥(V₁ ⊔ V₂)) ∈ U₁ := hφ
    rw [hUeq] at hmem
    exact hmem
  · intro hφ
    have hmem : (⟨φ, Submodule.mem_sup_right hφ⟩ : ↥(V₁ ⊔ V₂)) ∈ U₂ := hφ
    rw [← hUeq] at hmem
    exact hmem

end AdelicMultiplicityOne

section StrongMultiplicityOne

variable {F : Type*} [Field F] [NumberField F] {ι : Type*}

/-- **Full Strong Multiplicity One for $\mathrm{GL}_n$**: if two $G$-invariant cuspidal subspaces
$V_1, V_2 \le A$ are attached to unitary cuspidal classes $a_1, a_2$ in a Rankin--Selberg isobaric
family whose unramified Satake multisets agree outside a finite set $S$ (so $a_1 = a_2$ by
Jacquet--Shalika weak strong multiplicity one, yielding a $G$-equivariant isomorphism
$V_1 \simeq V_2$), and an intertwining Whittaker map $W \colon A \to M$ is injective on $V_1 + V_2$
with $\dim_{\mathbb{C}} \mathrm{Hom}_G(V_1, M) \le 1$, then $V_1 = V_2$ literally as subspaces. -/
theorem strong_multiplicity_one_gln_of_satake_eq_outside_finset
    {G A M : Type*} [Monoid G] [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
    {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
    {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a₁ a₂ : ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → satake a₁ v = satake a₂ v)
    {ρ_A : Representation ℂ G A} {ρ_M : Representation ℂ G M}
    {V₁ V₂ : Submodule ℂ A}
    (hV₁ : ∀ g, V₁ ≤ V₁.comap (ρ_A g))
    (heq_class : a₁ = a₂ →
      ∃ e : V₁ ≃ₗ[ℂ] V₂,
        ∀ g (v : V₁), (e ⟨ρ_A g v.1, hV₁ g v.2⟩ : A) = ρ_A g (e v : A))
    (W : Representation.IntertwiningMap ρ_A ρ_M)
    (hWinj : ∀ φ ∈ V₁ ⊔ V₂, W φ = 0 → φ = 0)
    [Module.Finite ℂ (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M)]
    (hdim : Module.finrank ℂ
      (Representation.IntertwiningMap (ρ_A.subrepresentation V₁ hV₁) ρ_M) ≤ 1) :
    V₁ = V₂ := by
  obtain ⟨e, he⟩ := heq_class (cusp_eq_of_satake_eq_outside_finset hF hsat)
  exact subspace_eq_of_equiv_of_intertwining_finrank_le_one hV₁ e he W hWinj hdim

/-- **Adelic Strong Multiplicity One for $\mathrm{GL}_{m+1}(\mathbb{A}_F)$**: combining
Jacquet--Shalika weak strong multiplicity one with Shalika global Whittaker multiplicity one into
the $\psi_U$-Whittaker model $\mathcal{W}(\psi)$ and Piatetski-Shapiro--Shalika Fourier expansions
on $\mathrm{GL}_{m+1}(\mathbb{A}_F)$. -/
theorem strong_multiplicity_one_adelic_of_satake_eq_outside_finset
    {m : ℕ} {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
    {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
    {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a₁ a₂ : ι}
    (hsat : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → satake a₁ v = satake a₂ v)
    {ψ : AddChar (AdeleRing (𝓞 F) F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) x) = 1)
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup (𝓞 F) F (m + 1)) μU)
    {V₁ V₂ : Submodule ℂ (GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) → ℂ)}
    (hV₁ : ∀ h, V₁ ≤ V₁.comap (adelicRightRep (𝓞 F) F (m + 1) h))
    (hV₂ : ∀ h, V₂ ≤ V₂.comap (adelicRightRep (𝓞 F) F (m + 1) h))
    (hinv₁ : ∀ φ ∈ V₁, ∀ γ : GL (Fin (m + 1)) F, ∀ g,
      φ (rationalGLHom (𝓞 F) F (m + 1) γ * g) = φ g)
    (hinv₂ : ∀ φ ∈ V₂, ∀ γ : GL (Fin (m + 1)) F, ∀ g,
      φ (rationalGLHom (𝓞 F) F (m + 1) γ * g) = φ g)
    (hint₁ : ∀ φ ∈ V₁, ∀ g, Integrable (whittakerIntegrand (𝓞 F) F (m + 1) ψ hψ φ g) μU)
    (hint₂ : ∀ φ ∈ V₂, ∀ g, Integrable (whittakerIntegrand (𝓞 F) F (m + 1) ψ hψ φ g) μU)
    (hsh₁ : ∀ φ ∈ V₁, HasShalikaFourierExpansion (𝓞 F) F m ψ hψ μU φ)
    (hsh₂ : ∀ φ ∈ V₂, HasShalikaFourierExpansion (𝓞 F) F m ψ hψ μU φ)
    (heq_class : a₁ = a₂ →
      ∃ e : V₁ ≃ₗ[ℂ] V₂,
        ∀ h (v : V₁),
          (e ⟨adelicRightRep (𝓞 F) F (m + 1) h v.1, hV₁ h v.2⟩ :
              GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) → ℂ) =
            adelicRightRep (𝓞 F) F (m + 1) h
              (e v : GL (Fin (m + 1)) (AdeleRing (𝓞 F) F) → ℂ))
    [Module.Finite ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep (𝓞 F) F (m + 1)).subrepresentation V₁ hV₁)
        (adelicWhittakerRep (𝓞 F) F (m + 1) ψ))]
    (hdim : Module.finrank ℂ
      (Representation.IntertwiningMap
        ((adelicRightRep (𝓞 F) F (m + 1)).subrepresentation V₁ hV₁)
        (adelicWhittakerRep (𝓞 F) F (m + 1) ψ)) ≤ 1) :
    V₁ = V₂ := by
  obtain ⟨e, he⟩ := heq_class (cusp_eq_of_satake_eq_outside_finset hF hsat)
  exact cuspidalSubspace_eq_of_equiv_of_whittaker_dim_le_one hψ hmeas hμU hV₁ hV₂
    hinv₁ hinv₂ hint₁ hint₂ hsh₁ hsh₂ e he hdim

end StrongMultiplicityOne

end WhittakerMultiplicityOne

section SelfDualityCriteria

variable {F : Type*} [Field F] [NumberField F] {ι : Type*}
  {ramified : ι → Finset (HeightOneSpectrum (𝓞 F))}
  {satake : ι → HeightOneSpectrum (𝓞 F) → Multiset ℂ}
  {partialL : Finset (HeightOneSpectrum (𝓞 F)) → ι → ι → ℂ → ℂ}

private lemma partialL_factor_pole_sum_eq
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (ha : ramified a ⊆ S) (hb : ramified b ⊆ S)
    {L₁ L₂ : ℂ → ℂ} {p₁ p₂ : ℕ}
    (h₁ : HasRealPoleOrderAtOne L₁ (p₁ : ℤ))
    (h₂ : HasRealPoleOrderAtOne L₂ (p₂ : ℤ))
    (hfac : ∀ σ : ℝ, 1 < σ → partialL S a b (σ : ℂ) = L₁ (σ : ℂ) * L₂ (σ : ℂ)) :
    (let := Classical.propDecidable; if a = b then (1 : ℤ) else 0) = (p₁ : ℤ) + (p₂ : ℤ) :=
  (hasComplexPoleOrderAtOne_partialL hF ha hb).toReal.unique_of_eq_on_Ioi (h₁.mul h₂) hfac

/-- Factorization pole-order criterion for cuspidal equality: if $L^S(\sigma, \pi_a \times
\pi_b^\vee) = L_1(\sigma) L_2(\sigma)$ for $\sigma > 1$ with nonnegative real-axis pole orders
$p_1, p_2 \in \mathbb{N}$ at $s = 1$, then $a = b \iff p_1 + p_2 = 1$. -/
theorem cusp_eq_iff_factor_pole_add_eq_one
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (ha : ramified a ⊆ S) (hb : ramified b ⊆ S)
    {L₁ L₂ : ℂ → ℂ} {p₁ p₂ : ℕ}
    (h₁ : HasRealPoleOrderAtOne L₁ (p₁ : ℤ))
    (h₂ : HasRealPoleOrderAtOne L₂ (p₂ : ℤ))
    (hfac : ∀ σ : ℝ, 1 < σ → partialL S a b (σ : ℂ) = L₁ (σ : ℂ) * L₂ (σ : ℂ)) :
    a = b ↔ p₁ + p₂ = 1 := by
  classical
  have heq := partialL_factor_pole_sum_eq hF ha hb h₁ h₂ hfac
  by_cases hab : a = b
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h)] at heq
    exact ⟨fun _ ↦ by omega, fun _ ↦ hab⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)] at heq
    exact ⟨fun h ↦ absurd h hab, fun h ↦ by omega⟩

/-- **Self-Duality Pole-Sum Criterion**: for an involution $\pi \mapsto \pi^\vee$ on unitary
cuspidal classes, if $L^S(\sigma, \pi_a \times \pi_a) = L_{\mathrm{sym}}(\sigma)\,
L_{\wedge}(\sigma)$ on $\sigma > 1$ with nonnegative pole orders $p_{\mathrm{sym}}, p_{\wedge}
\in \mathbb{N}$ at $s = 1$, then $\pi_a$ is self-dual ($a = a^\vee$) if and only if
$p_{\mathrm{sym}} + p_{\wedge} = 1$. -/
theorem selfDual_iff_sym2_add_wedge2_pole_eq_one
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {dual : ι → ι} {S : Finset (HeightOneSpectrum (𝓞 F))} {a : ι}
    (ha : ramified a ⊆ S) (hda : ramified (dual a) ⊆ S)
    {L_sym L_wedge : ℂ → ℂ} {p_sym p_wedge : ℕ}
    (hsym : HasRealPoleOrderAtOne L_sym (p_sym : ℤ))
    (hwedge : HasRealPoleOrderAtOne L_wedge (p_wedge : ℤ))
    (hfac : ∀ σ : ℝ, 1 < σ →
      partialL S a (dual a) (σ : ℂ) = L_sym (σ : ℂ) * L_wedge (σ : ℂ)) :
    a = dual a ↔ p_sym + p_wedge = 1 :=
  cusp_eq_iff_factor_pole_add_eq_one hF ha hda hsym hwedge hfac

/-- **Orthogonal vs. Symplectic Self-Duality Dichotomy**: under the factorization
$L^S(\sigma, \pi_a \times \pi_a) = L_{\mathrm{sym}}(\sigma)\, L_{\wedge}(\sigma)$ on
$\sigma > 1$ with pole orders $p_{\mathrm{sym}}, p_{\wedge} \in \mathbb{N}$ at $s = 1$,
$\pi_a$ is self-dual if and only if exactly one of $L_{\mathrm{sym}}$ and $L_{\wedge}$ has a
simple pole at $s = 1$ and the other is holomorphic and nonzero at $s = 1$. -/
theorem selfDual_iff_sym2_xor_wedge2_simple_pole
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {dual : ι → ι} {S : Finset (HeightOneSpectrum (𝓞 F))} {a : ι}
    (ha : ramified a ⊆ S) (hda : ramified (dual a) ⊆ S)
    {L_sym L_wedge : ℂ → ℂ} {p_sym p_wedge : ℕ}
    (hsym : HasRealPoleOrderAtOne L_sym (p_sym : ℤ))
    (hwedge : HasRealPoleOrderAtOne L_wedge (p_wedge : ℤ))
    (hfac : ∀ σ : ℝ, 1 < σ →
      partialL S a (dual a) (σ : ℂ) = L_sym (σ : ℂ) * L_wedge (σ : ℂ)) :
    a = dual a ↔ (p_sym = 1 ∧ p_wedge = 0) ∨ (p_sym = 0 ∧ p_wedge = 1) := by
  rw [selfDual_iff_sym2_add_wedge2_pole_eq_one hF ha hda hsym hwedge hfac]
  omega

/-- **Non-Self-Duality Criterion**: $\pi_a$ fails to be self-dual if and only if both
$L_{\mathrm{sym}}$ and $L_{\wedge}$ have pole order $0$ at $s = 1$. -/
theorem not_selfDual_iff_sym2_and_wedge2_pole_zero
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {dual : ι → ι} {S : Finset (HeightOneSpectrum (𝓞 F))} {a : ι}
    (ha : ramified a ⊆ S) (hda : ramified (dual a) ⊆ S)
    {L_sym L_wedge : ℂ → ℂ} {p_sym p_wedge : ℕ}
    (hsym : HasRealPoleOrderAtOne L_sym (p_sym : ℤ))
    (hwedge : HasRealPoleOrderAtOne L_wedge (p_wedge : ℤ))
    (hfac : ∀ σ : ℝ, 1 < σ →
      partialL S a (dual a) (σ : ℂ) = L_sym (σ : ℂ) * L_wedge (σ : ℂ)) :
    a ≠ dual a ↔ p_sym = 0 ∧ p_wedge = 0 := by
  classical
  have heq := partialL_factor_pole_sum_eq hF ha hda hsym hwedge hfac
  by_cases hab : a = dual a
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hab h)] at heq
    exact ⟨fun h ↦ absurd hab h, fun ⟨h1, h2⟩ ↦ by rw [h1, h2] at heq; omega⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)] at heq
    exact ⟨fun _ ↦ by omega, fun _ ↦ hab⟩

/-- **Twisted Self-Duality Dichotomy**: for an involution `dual` on unitary cuspidal classes,
if $L^S(\sigma, \pi_a \times \pi_b) = L^S(\sigma, \pi_a \times (\pi_b^\vee)^\vee) =
L_{\mathrm{sym}}(\sigma)\, L_{\wedge}(\sigma)$ on $\sigma > 1$ with nonnegative pole orders
$p_{\mathrm{sym}}, p_{\wedge} \in \mathbb{N}$ at $s = 1$, then $b = a^\vee$ if and only if
$(p_{\mathrm{sym}}, p_{\wedge}) \in \{(1, 0), (0, 1)\}$. -/
theorem twisted_selfDual_iff_sym2_xor_wedge2_simple_pole
    (hF : IsRankinSelbergIsobaricFamily ramified satake partialL)
    {dual : ι → ι} (hdual : Function.Involutive dual)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {a b : ι}
    (ha : ramified a ⊆ S) (hdb : ramified (dual b) ⊆ S)
    {L_sym L_wedge : ℂ → ℂ} {p_sym p_wedge : ℕ}
    (hsym : HasRealPoleOrderAtOne L_sym (p_sym : ℤ))
    (hwedge : HasRealPoleOrderAtOne L_wedge (p_wedge : ℤ))
    (hfac : ∀ σ : ℝ, 1 < σ →
      partialL S a (dual b) (σ : ℂ) = L_sym (σ : ℂ) * L_wedge (σ : ℂ)) :
    b = dual a ↔ (p_sym = 1 ∧ p_wedge = 0) ∨ (p_sym = 0 ∧ p_wedge = 1) := by
  have heq_iff : b = dual a ↔ a = dual b :=
    ⟨fun h ↦ by rw [h, hdual a], fun h ↦ by rw [h, hdual b]⟩
  rw [heq_iff, cusp_eq_iff_factor_pole_add_eq_one hF ha hdb hsym hwedge hfac]
  omega

end SelfDualityCriteria

end PaperLib.AutomorphicForm
