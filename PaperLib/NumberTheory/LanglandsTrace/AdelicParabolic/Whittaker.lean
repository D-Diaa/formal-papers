module

public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.NumberTheory.NumberField.AdeleRing

import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adelic Automorphic Forms, Whittaker Covariance, and Pseudo-Eisenstein Orthogonality

Adelic $\mathrm{GL}_n(\mathbb{A}_F)$ archimedean-diagonal and rational subgroups over Dedekind
domains, central Hecke characters and $(\mathrm{GL}_n(F), \omega)$-automorphic equivariance,
Hermitian $L^2$ inner products and Cauchy--Schwarz integrability, left-$U_n(\mathbb{A}_F)$
Whittaker covariance, parabolic constant terms, pseudo-Eisenstein series and central-equivariance
obstructions, and discrete and Fubini cuspidal-versus-parabolic $L^2$ orthogonality.

## Main declarations

- `realToInfiniteAdele`, `realUnitsToIdele`, `posRealIdeleSubgroup`, `archDiagHom`,
  `archDiagSubgroup`, `rationalGLHom`, `rationalGLSubgroup`, `centralAutomorphicSubgroup`,
  `centralAutomorphicSubgroup_sup_rationalCenter`, `IsCentralHeckeChar`,
  `IsAutomorphicEquivariant`, `isLeftSubgroupInvariant_centralAutomorphic_of_equivariant`.
- `IsSquareIntegrableAutomorphic`, `automorphicL2Inner`, `integrable_automorphicL2Inner`.
- `rationalUnipotentSubgroup`, `rationalMaxUnipotentSubgroup`, `quotientGenericUnipotentChar`,
  `whittakerIntegrand`, `globalWhittakerFun`, `whittakerIntegrand_unipotent_mul`,
  `integrable_whittakerIntegrand_mul_iff`, `globalWhittakerFun_unipotent_mul`.
- `parabolicConstantTermIntegrand`, `parabolicConstantTerm`, `parabolicEisensteinSubgroup`,
  `IsArchCenterEisensteinSection`, `IsFullCenterEisensteinSection`,
  `IsFullCenterEisensteinSection.toArchCenter`, `isArchCenterEisensteinSection_iff_one`,
  `pseudoEisensteinSummand`, `pseudoEisensteinSeries`,
  `isAutomorphicEquivariant_pseudoEisensteinSeries`,
  `not_isAutomorphicEquivariant_pseudoEisenstein_of_ne_zero`.
- `finsum_mul_conj_eq_zero_of_coset_finsum_zero`,
  `integral_prod_mul_conj_eq_zero_of_fiber_zero`.
-/

@[expose] public section
namespace AutomorphicForm

section AdelicAutomorphic
open NumberField MeasureTheory
/-- Diagonal ring homomorphism $\mathbb{R} \to F_\infty$ across archimedean places of $F$. -/
noncomputable def realToInfiniteAdele (F : Type*) [Field F] : ℝ →+* InfiniteAdeleRing F :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toRingHom.comp
    (algebraMap ℝ (mixedEmbedding.mixedSpace F))

/-- Defining composition formula for `AutomorphicForm.realToInfiniteAdele`. -/
lemma realToInfiniteAdele_def (F : Type*) [Field F] : realToInfiniteAdele F =
    (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toRingHom.comp
      (algebraMap ℝ (mixedEmbedding.mixedSpace F)) := rfl

section DedekindAdelic
variable (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]
/-- Group homomorphism $\mathbb{R}^\times \to \mathbb{A}_F^\times$ diagonally at infinite places. -/
noncomputable def realUnitsToIdele : ℝˣ →* IdeleGroup R F :=
  Units.map ((realToInfiniteAdele F).toMonoidHom.prod 1)

/-- Defining formula for `AutomorphicForm.realUnitsToIdele`. -/
lemma realUnitsToIdele_def :
    realUnitsToIdele R F = Units.map ((realToInfiniteAdele F).toMonoidHom.prod 1) := rfl

/-- Infinite-adele component of `AutomorphicForm.realUnitsToIdele`. -/
@[simp, grind =] lemma realUnitsToIdele_val_fst (u : ℝˣ) :
    ((realUnitsToIdele R F u : AdeleRing R F)).1 = realToInfiniteAdele F (u : ℝ) := rfl

/-- Finite-adele component of `AutomorphicForm.realUnitsToIdele` equals $1$. -/
@[simp, grind =] lemma realUnitsToIdele_val_snd (u : ℝˣ) :
    ((realUnitsToIdele R F u : AdeleRing R F)).2 = 1 := rfl

/-- Subgroup $\iota_\infty(\mathbb{R}_{>0}) \le \mathbb{A}_F^\times$ of positive real ideles. -/
noncomputable def posRealIdeleSubgroup : Subgroup (IdeleGroup R F) :=
  (Units.posSubgroup ℝ).map (realUnitsToIdele R F)

/-- Defining formula for `AutomorphicForm.posRealIdeleSubgroup`. -/
lemma posRealIdeleSubgroup_def :
    posRealIdeleSubgroup R F = (Units.posSubgroup ℝ).map (realUnitsToIdele R F) := rfl

variable {R F} in
/-- Membership characterization for `AutomorphicForm.posRealIdeleSubgroup`. -/
@[simp, grind =] lemma mem_posRealIdeleSubgroup_iff {z : IdeleGroup R F} :
    z ∈ posRealIdeleSubgroup R F ↔ ∃ u ∈ Units.posSubgroup ℝ, realUnitsToIdele R F u = z :=
  Iff.rfl

/-- Diagonal archimedean homomorphism $\mathbb{R}_{>0} \to \mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def archDiagHom (n : ℕ) : Units.posSubgroup ℝ →* GL (Fin n) (AdeleRing R F) :=
  (Matrix.GeneralLinearGroup.scalar (Fin n)).comp
    ((realUnitsToIdele R F).comp (Units.posSubgroup ℝ).subtype)

/-- Defining composition formula for `AutomorphicForm.archDiagHom`. -/
lemma archDiagHom_def (n : ℕ) : archDiagHom R F n =
    (Matrix.GeneralLinearGroup.scalar (Fin n)).comp
      ((realUnitsToIdele R F).comp (Units.posSubgroup ℝ).subtype) := rfl

/-- Entrywise matrix evaluation of `AutomorphicForm.archDiagHom`. -/
@[simp, grind =] lemma archDiagHom_val_apply (n : ℕ) (a : Units.posSubgroup ℝ) (i j : Fin n) :
    (archDiagHom R F n a).val i j =
      Matrix.diagonal (fun _ : Fin n ↦ (realUnitsToIdele R F a.1 : AdeleRing R F)) i j := rfl

/-- Archimedean diagonal subgroup $A_{\mathrm{GL}_n} \le \mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def archDiagSubgroup (n : ℕ) : Subgroup (GL (Fin n) (AdeleRing R F)) :=
  (archDiagHom R F n).range

/-- Defining formula for `AutomorphicForm.archDiagSubgroup`. -/
lemma archDiagSubgroup_def (n : ℕ) : archDiagSubgroup R F n = (archDiagHom R F n).range := rfl

/-- Membership characterization for `AutomorphicForm.archDiagSubgroup`. -/
@[simp, grind =] lemma mem_archDiagSubgroup_iff {n : ℕ} {g : GL (Fin n) (AdeleRing R F)} :
    g ∈ archDiagSubgroup R F n ↔ ∃ a : Units.posSubgroup ℝ, archDiagHom R F n a = g := Iff.rfl

/-- Principal rational group homomorphism $\mathrm{GL}_n(F) \to \mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def rationalGLHom (n : ℕ) : GL (Fin n) F →* GL (Fin n) (AdeleRing R F) :=
  Matrix.GeneralLinearGroup.map (algebraMap F (AdeleRing R F))

/-- Defining formula for `AutomorphicForm.rationalGLHom`. -/
lemma rationalGLHom_def (n : ℕ) :
    rationalGLHom R F n = Matrix.GeneralLinearGroup.map (algebraMap F (AdeleRing R F)) := rfl

/-- Entrywise matrix evaluation of `AutomorphicForm.rationalGLHom`. -/
@[simp, grind =] lemma rationalGLHom_val_apply (n : ℕ) (γ : GL (Fin n) F) (i j : Fin n) :
    (rationalGLHom R F n γ).val i j = algebraMap F (AdeleRing R F) (γ.val i j) := rfl

/-- Principal rational subgroup $\mathrm{GL}_n(F) \hookrightarrow \mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def rationalGLSubgroup (n : ℕ) : Subgroup (GL (Fin n) (AdeleRing R F)) :=
  (rationalGLHom R F n).range

/-- Defining formula for `AutomorphicForm.rationalGLSubgroup`. -/
lemma rationalGLSubgroup_def (n : ℕ) : rationalGLSubgroup R F n = (rationalGLHom R F n).range := rfl

/-- Membership characterization for `AutomorphicForm.rationalGLSubgroup`. -/
@[simp, grind =] lemma mem_rationalGLSubgroup_iff {n : ℕ} {g : GL (Fin n) (AdeleRing R F)} :
    g ∈ rationalGLSubgroup R F n ↔ ∃ γ : GL (Fin n) F, rationalGLHom R F n γ = g := Iff.rfl

/-- Central automorphic subgroup $\Gamma_Z = A_{\mathrm{GL}_n} \vee \mathrm{GL}_n(F)$. -/
noncomputable def centralAutomorphicSubgroup (n : ℕ) : Subgroup (GL (Fin n) (AdeleRing R F)) :=
  archDiagSubgroup R F n ⊔ rationalGLSubgroup R F n

/-- Defining formula for `AutomorphicForm.centralAutomorphicSubgroup`. -/
lemma centralAutomorphicSubgroup_def (n : ℕ) :
    centralAutomorphicSubgroup R F n = archDiagSubgroup R F n ⊔ rationalGLSubgroup R F n := rfl

/-- Join identity $A_{\mathrm{GL}_n} \vee Z_n(F) \vee \mathrm{GL}_n(F) = \Gamma_Z$. -/
@[simp, grind =] theorem centralAutomorphicSubgroup_sup_rationalCenter (n : ℕ) :
    archDiagSubgroup R F n ⊔ (Subgroup.center (GL (Fin n) F)).map (rationalGLHom R F n) ⊔
      rationalGLSubgroup R F n = centralAutomorphicSubgroup R F n := by
  have hle : (Subgroup.center (GL (Fin n) F)).map (rationalGLHom R F n) ≤
      rationalGLSubgroup R F n := by rintro _ ⟨γ, _, rfl⟩; exact ⟨γ, rfl⟩
  rw [sup_assoc, sup_of_le_right hle]; rfl

/-- Central Hecke character predicate on $\omega \colon \mathbb{A}_F^\times \to \mathbb{S}^1$. -/
def IsCentralHeckeChar (ω : IdeleGroup R F →* Circle) : Prop :=
  Continuous ω ∧ (∀ x : Fˣ, ω (IdeleGroup.unitEmbedding R F x) = 1) ∧
    ∀ z ∈ posRealIdeleSubgroup R F, ω z = 1

/-- Defining equality for `AutomorphicForm.IsCentralHeckeChar`. -/
lemma isCentralHeckeChar_def (ω : IdeleGroup R F →* Circle) : IsCentralHeckeChar R F ω =
    (Continuous ω ∧ (∀ x : Fˣ, ω (IdeleGroup.unitEmbedding R F x) = 1) ∧
      ∀ z ∈ posRealIdeleSubgroup R F, ω z = 1) := rfl

/-- Equivalence characterization of `AutomorphicForm.IsCentralHeckeChar`. -/
@[simp, grind =] lemma isCentralHeckeChar_iff (ω : IdeleGroup R F →* Circle) :
    IsCentralHeckeChar R F ω ↔ Continuous ω ∧ (∀ x : Fˣ, ω (IdeleGroup.unitEmbedding R F x) = 1) ∧
      ∀ z ∈ posRealIdeleSubgroup R F, ω z = 1 := Iff.rfl

/-- $(\mathrm{GL}_n(F), \omega)$-automorphic equivariance on $\mathrm{GL}_n(\mathbb{A}_F)$. -/
def IsAutomorphicEquivariant (n : ℕ) (ω : IdeleGroup R F →* Circle)
    (f : GL (Fin n) (AdeleRing R F) → ℂ) : Prop :=
  (∀ γ : GL (Fin n) F, ∀ g, f (rationalGLHom R F n γ * g) = f g) ∧
    ∀ z : IdeleGroup R F, ∀ g,
      f (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω z : ℂ) * f g

/-- Defining equality for `AutomorphicForm.IsAutomorphicEquivariant`. -/
lemma isAutomorphicEquivariant_def (n : ℕ) (ω : IdeleGroup R F →* Circle)
    (f : GL (Fin n) (AdeleRing R F) → ℂ) : IsAutomorphicEquivariant R F n ω f =
    ((∀ γ : GL (Fin n) F, ∀ g, f (rationalGLHom R F n γ * g) = f g) ∧
      ∀ z : IdeleGroup R F, ∀ g,
        f (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω z : ℂ) * f g) := rfl

/-- Equivalence characterization of `AutomorphicForm.IsAutomorphicEquivariant`. -/
@[simp, grind =] lemma isAutomorphicEquivariant_iff (n : ℕ) (ω : IdeleGroup R F →* Circle)
    (f : GL (Fin n) (AdeleRing R F) → ℂ) : IsAutomorphicEquivariant R F n ω f ↔
    (∀ γ : GL (Fin n) F, ∀ g, f (rationalGLHom R F n γ * g) = f g) ∧
      ∀ z : IdeleGroup R F, ∀ g,
        f (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω z : ℂ) * f g :=
  Iff.rfl

variable {R F} in
/-- Every $(\mathrm{GL}_n(F), \omega)$-automorphic equivariant function for a central Hecke
character $\omega$ is left $\Gamma_Z$-invariant. -/
theorem isLeftSubgroupInvariant_centralAutomorphic_of_equivariant {n : ℕ}
    {ω : IdeleGroup R F →* Circle} (hω : IsCentralHeckeChar R F ω)
    {f : GL (Fin n) (AdeleRing R F) → ℂ} (hf : IsAutomorphicEquivariant R F n ω f) :
    IsLeftSubgroupInvariant (centralAutomorphicSubgroup R F n) f := by
  refine IsLeftSubgroupInvariant.sup ?_ fun _ ⟨γ, hγ⟩ g ↦ hγ ▸ hf.1 γ g
  rintro _ ⟨a, rfl⟩ g
  rw [show archDiagHom R F n a =
      Matrix.GeneralLinearGroup.scalar (Fin n) (realUnitsToIdele R F a.1) from rfl,
    hf.2, hω.2.2 _ ⟨a.1, a.2, rfl⟩, Circle.coe_one, one_mul]

section L2Space
variable (n : ℕ) [MeasurableSpace (RightCosetQuotient (centralAutomorphicSubgroup R F n))]
  (μ : Measure (RightCosetQuotient (centralAutomorphicSubgroup R F n)))
/-- Square-integrable automorphic form predicate on $(\Gamma_Z \backslash
\mathrm{GL}_n(\mathbb{A}_F), \mu)$. -/
def IsSquareIntegrableAutomorphic (ω : IdeleGroup R F →* Circle)
    (f : GL (Fin n) (AdeleRing R F) → ℂ) : Prop :=
  IsRightInvariantCosetMeasure (centralAutomorphicSubgroup R F n) μ ∧
    IsAutomorphicEquivariant R F n ω f ∧
    MemLp (leftCosetEval (centralAutomorphicSubgroup R F n) f) 2 μ

/-- Defining equality for `AutomorphicForm.IsSquareIntegrableAutomorphic`. -/
lemma isSquareIntegrableAutomorphic_def (ω : IdeleGroup R F →* Circle)
    (f : GL (Fin n) (AdeleRing R F) → ℂ) : IsSquareIntegrableAutomorphic R F n μ ω f =
    (IsRightInvariantCosetMeasure (centralAutomorphicSubgroup R F n) μ ∧
      IsAutomorphicEquivariant R F n ω f ∧
      MemLp (leftCosetEval (centralAutomorphicSubgroup R F n) f) 2 μ) := rfl

/-- Equivalence characterization of `AutomorphicForm.IsSquareIntegrableAutomorphic`. -/
@[simp, grind =] lemma isSquareIntegrableAutomorphic_iff (ω : IdeleGroup R F →* Circle)
    (f : GL (Fin n) (AdeleRing R F) → ℂ) : IsSquareIntegrableAutomorphic R F n μ ω f ↔
    IsRightInvariantCosetMeasure (centralAutomorphicSubgroup R F n) μ ∧
      IsAutomorphicEquivariant R F n ω f ∧
      MemLp (leftCosetEval (centralAutomorphicSubgroup R F n) f) 2 μ := Iff.rfl

/-- Hermitian $L^2$ inner product $\langle f_1, f_2 \rangle_\mu$ on $\Gamma_Z \backslash
\mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def automorphicL2Inner (f₁ f₂ : GL (Fin n) (AdeleRing R F) → ℂ) : ℂ :=
  ∫ z, leftCosetEval (centralAutomorphicSubgroup R F n) f₁ z *
    starRingEnd ℂ (leftCosetEval (centralAutomorphicSubgroup R F n) f₂ z) ∂μ

/-- Defining integral formula for `AutomorphicForm.automorphicL2Inner`. -/
lemma automorphicL2Inner_def (f₁ f₂ : GL (Fin n) (AdeleRing R F) → ℂ) :
    automorphicL2Inner R F n μ f₁ f₂ = ∫ z, leftCosetEval (centralAutomorphicSubgroup R F n) f₁ z *
      starRingEnd ℂ (leftCosetEval (centralAutomorphicSubgroup R F n) f₂ z) ∂μ := rfl

/-- Left-zero vanishing of `AutomorphicForm.automorphicL2Inner`. -/
@[simp, grind =] lemma automorphicL2Inner_zero_left (f₂ : GL (Fin n) (AdeleRing R F) → ℂ) :
    automorphicL2Inner R F n μ 0 f₂ = 0 := by simp [automorphicL2Inner]

/-- Right-zero vanishing of `AutomorphicForm.automorphicL2Inner`. -/
@[simp, grind =] lemma automorphicL2Inner_zero_right (f₁ : GL (Fin n) (AdeleRing R F) → ℂ) :
    automorphicL2Inner R F n μ f₁ 0 = 0 := by simp [automorphicL2Inner]

variable {R F n μ} in
/-- Cauchy–Schwarz integrability of the Hermitian pairing integrand on $L^2(\mu)$. -/
theorem integrable_automorphicL2Inner {ω : IdeleGroup R F →* Circle}
    {f₁ f₂ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hf₁ : IsSquareIntegrableAutomorphic R F n μ ω f₁)
    (hf₂ : IsSquareIntegrableAutomorphic R F n μ ω f₂) :
    Integrable (fun z ↦ leftCosetEval (centralAutomorphicSubgroup R F n) f₁ z *
      starRingEnd ℂ (leftCosetEval (centralAutomorphicSubgroup R F n) f₂ z)) μ :=
  hf₁.2.2.integrable_mul (Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf₂.2.2)
end L2Space
variable {R F} in
/-- Every $F$-rational unipotent-radical matrix embeds into $N_P(\mathbb{A}_F)$. -/
private lemma rational_mem_adelic_unipotent {n : ℕ} (P : ParabolicBlockPartition n)
    {u : GL (Fin n) F} (hu : u ∈ blockUnipotentSubgroup P F) :
    rationalGLHom R F n u ∈ blockUnipotentSubgroup P (AdeleRing R F) := by
  rcases hu with ⟨hu1, hu2, hu3, hu4⟩
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ by simp [hu2 i j hij],
    fun i j hij ↦ ?_, fun i j hij ↦ by simp [← map_inv, hu4 i j hij]⟩
  · simp only [rationalGLHom_val_apply, hu1 i j hij]
    rcases eq_or_ne i j with rfl | h <;> [simp; simp [Matrix.one_apply_ne h]]
  · simp only [← map_inv, rationalGLHom_val_apply, hu3 i j hij]
    rcases eq_or_ne i j with rfl | h <;> [simp; simp [Matrix.one_apply_ne h]]

/-- Rational unipotent radical $N_P(F)$ embedded as a subgroup of $N_P(\mathbb{A}_F)$. -/
noncomputable def rationalUnipotentSubgroup {n : ℕ} (P : ParabolicBlockPartition n) :
    Subgroup (blockUnipotentSubgroup P (AdeleRing R F)) :=
  (((rationalGLHom R F n).comp (blockUnipotentSubgroup P F).subtype).codRestrict
    (blockUnipotentSubgroup P (AdeleRing R F))
    fun u ↦ by exact rational_mem_adelic_unipotent P u.2).range

/-- Defining formula for `AutomorphicForm.rationalUnipotentSubgroup`. -/
lemma rationalUnipotentSubgroup_def {n : ℕ} (P : ParabolicBlockPartition n) :
    rationalUnipotentSubgroup R F P =
      (((rationalGLHom R F n).comp (blockUnipotentSubgroup P F).subtype).codRestrict
        (blockUnipotentSubgroup P (AdeleRing R F))
        fun u ↦ by exact rational_mem_adelic_unipotent P u.2).range := rfl

variable {R F} in
/-- Membership characterization for `AutomorphicForm.rationalUnipotentSubgroup`. -/
@[simp, grind =] lemma mem_rationalUnipotentSubgroup_iff {n : ℕ}
    {P : ParabolicBlockPartition n} {u : blockUnipotentSubgroup P (AdeleRing R F)} :
    u ∈ rationalUnipotentSubgroup R F P ↔
      ∃ u₀ ∈ blockUnipotentSubgroup P F, rationalGLHom R F n u₀ = u.1 :=
  ⟨fun ⟨⟨u₀, hu₀⟩, h⟩ ↦ ⟨u₀, hu₀, congrArg Subtype.val h⟩,
   fun ⟨u₀, hu₀, h⟩ ↦ ⟨⟨u₀, hu₀⟩, Subtype.ext h⟩⟩

/-- Rational maximal unipotent subgroup $U_n(F)$ embedded as a subgroup of $U_n(\mathbb{A}_F)$. -/
noncomputable abbrev rationalMaxUnipotentSubgroup (n : ℕ) :
    Subgroup (maxUnipotentSubgroup (AdeleRing R F) n) := rationalUnipotentSubgroup R F ⟨n, id⟩

/-- `AutomorphicForm.genericUnipotentChar` vanishes on $U_n(F)$ when $\psi|_F = 1$. -/
private lemma genericUnipotentChar_eq_one_of_mem_rational (n : ℕ)
    {ψ : AddChar (AdeleRing R F) Circle}
    (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
    {u : maxUnipotentSubgroup (AdeleRing R F) n} (hu : u ∈ rationalMaxUnipotentSubgroup R F n) :
    genericUnipotentChar n ψ u = 1 := by
  rcases hu with ⟨u₀, rfl⟩
  have hs : superdiagSum (rationalGLHom R F n u₀.1).val =
      algebraMap F (AdeleRing R F) (superdiagSum u₀.1.val) := by
    simp only [superdiagSum_def, map_sum]; rfl
  change ψ (superdiagSum (rationalGLHom R F n u₀.1).val) = 1; rw [hs, hψ]

section Whittaker
variable (n : ℕ) (ψ : AddChar (AdeleRing R F) Circle)
  (hψ : ∀ x : F, ψ (algebraMap F (AdeleRing R F) x) = 1)
/-- Generic unipotent character $\psi_U \colon U_n(F) \backslash U_n(\mathbb{A}_F) \to
\mathbb{S}^1$. -/
noncomputable def quotientGenericUnipotentChar :
    RightCosetQuotient (rationalMaxUnipotentSubgroup R F n) → Circle :=
  Quotient.lift (genericUnipotentChar n ψ) fun u v huv ↦ by
    have h1 := genericUnipotentChar_eq_one_of_mem_rational R F n hψ
      (QuotientGroup.rightRel_apply.mp huv)
    rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1.symm

/-- Defining quotient-lift formula for `AutomorphicForm.quotientGenericUnipotentChar`. -/
lemma quotientGenericUnipotentChar_def : quotientGenericUnipotentChar R F n ψ hψ =
    Quotient.lift (genericUnipotentChar n ψ) (fun u v huv ↦ by
      have h1 := genericUnipotentChar_eq_one_of_mem_rational R F n hψ
        (QuotientGroup.rightRel_apply.mp huv)
      rw [map_mul, map_inv, mul_inv_eq_one] at h1; exact h1.symm) := rfl

/-- Evaluation of `AutomorphicForm.quotientGenericUnipotentChar` on a coset representative. -/
@[simp, grind =] lemma quotientGenericUnipotentChar_mk
    (u : maxUnipotentSubgroup (AdeleRing R F) n) :
    quotientGenericUnipotentChar R F n ψ hψ (Quotient.mk _ u) = genericUnipotentChar n ψ u := rfl

/-- Integrand $\dot{u} \mapsto \varphi(u g)\,\overline{\psi_U(\dot{u})}$ for the global Whittaker
function. -/
noncomputable def whittakerIntegrand (φ : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) (z : RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)) :
    ℂ := leftCosetEval (rationalMaxUnipotentSubgroup R F n) (fun u ↦ φ (u.1 * g)) z *
    starRingEnd ℂ (quotientGenericUnipotentChar R F n ψ hψ z : ℂ)

/-- Defining formula for `AutomorphicForm.whittakerIntegrand`. -/
lemma whittakerIntegrand_def (φ : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F))
    (z : RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)) :
    whittakerIntegrand R F n ψ hψ φ g z =
      leftCosetEval (rationalMaxUnipotentSubgroup R F n) (fun u ↦ φ (u.1 * g)) z *
        starRingEnd ℂ (quotientGenericUnipotentChar R F n ψ hψ z : ℂ) := rfl

variable {R F n ψ} in
/-- Evaluation of `AutomorphicForm.whittakerIntegrand` on a coset representative for left
$\mathrm{GL}_n(F)$-invariant $\varphi$. -/
@[simp, grind =] lemma whittakerIntegrand_mk {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin n) F, ∀ x, φ (rationalGLHom R F n γ * x) = φ x)
    (g : GL (Fin n) (AdeleRing R F)) (u : maxUnipotentSubgroup (AdeleRing R F) n) :
    whittakerIntegrand R F n ψ hψ φ g (Quotient.mk _ u) =
      φ (u.1 * g) * starRingEnd ℂ (genericUnipotentChar n ψ u : ℂ) := by
  have hinv : IsLeftSubgroupInvariant (rationalMaxUnipotentSubgroup R F n) (fun v ↦ φ (v.1 * g)) :=
    fun h ⟨u₀, hu₀⟩ v ↦ by
      subst hu₀; change φ ((rationalGLHom R F n u₀.1 * v.1) * g) = φ (v.1 * g); rw [mul_assoc, hφ]
  rw [whittakerIntegrand, leftCosetEval_mk hinv, quotientGenericUnipotentChar_mk]

/-- The Whittaker integrand of the zero function vanishes identically. -/
@[simp, grind =] lemma whittakerIntegrand_zero (g : GL (Fin n) (AdeleRing R F)) :
    whittakerIntegrand R F n ψ hψ 0 g = 0 := by
  ext z; simp [whittakerIntegrand,
    show (fun _ : maxUnipotentSubgroup (AdeleRing R F) n ↦ (0 : ℂ)) = 0 from rfl]

/-- Global $\psi$-Whittaker function $W_\varphi(g) = \int_{U_n(F) \backslash U_n(\mathbb{A}_F)}
\varphi(u g)\,\overline{\psi_U(u)}\,\mathrm{d}\mu_U(\dot{u})$. -/
noncomputable def globalWhittakerFun
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) : ℂ :=
  ∫ z, whittakerIntegrand R F n ψ hψ φ g z ∂μU

/-- Defining integral formula for `AutomorphicForm.globalWhittakerFun`. -/
lemma globalWhittakerFun_def
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)))
    (φ : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) :
    globalWhittakerFun R F n ψ hψ μU φ g = ∫ z, whittakerIntegrand R F n ψ hψ φ g z ∂μU := rfl

/-- The global Whittaker function of the zero function vanishes. -/
@[simp, grind =] lemma globalWhittakerFun_zero
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    (μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)))
    (g : GL (Fin n) (AdeleRing R F)) : globalWhittakerFun R F n ψ hψ μU 0 g = 0 := by
  simp [globalWhittakerFun]

variable {R F n ψ} in
/-- Pointwise unipotent covariance of `AutomorphicForm.whittakerIntegrand`. -/
theorem whittakerIntegrand_unipotent_mul {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin n) F, ∀ x, φ (rationalGLHom R F n γ * x) = φ x)
    (u₀ : maxUnipotentSubgroup (AdeleRing R F) n) (g : GL (Fin n) (AdeleRing R F))
    (z : RightCosetQuotient (rationalMaxUnipotentSubgroup R F n)) :
    whittakerIntegrand R F n ψ hψ φ (u₀.1 * g) z = (genericUnipotentChar n ψ u₀ : ℂ) *
      whittakerIntegrand R F n ψ hψ φ g
        (rightMulCoset (rationalMaxUnipotentSubgroup R F n) u₀ z) := by
  refine Quotient.inductionOn z fun u ↦ ?_
  rw [rightMulCoset_mk, whittakerIntegrand_mk hψ hφ, whittakerIntegrand_mk hψ hφ,
    Subgroup.coe_mul, mul_assoc, map_mul, Circle.coe_mul, map_mul]
  have h1 : (genericUnipotentChar n ψ u₀ : ℂ) * starRingEnd ℂ (genericUnipotentChar n ψ u₀ : ℂ) =
      1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  calc φ (u.1 * (u₀.1 * g)) * starRingEnd ℂ (genericUnipotentChar n ψ u : ℂ)
      = φ (u.1 * (u₀.1 * g)) * starRingEnd ℂ (genericUnipotentChar n ψ u : ℂ) *
          ((genericUnipotentChar n ψ u₀ : ℂ) * starRingEnd ℂ (genericUnipotentChar n ψ u₀ : ℂ)) :=
        by rw [h1, mul_one]
    _ = _ := by ring

private def rightMulCosetMeasurableEquiv {G : Type*} [Group G] (H : Subgroup G)
    [MeasurableSpace (RightCosetQuotient H)] (hmeas : ∀ g : G, Measurable (rightMulCoset H g))
    (g₀ : G) : RightCosetQuotient H ≃ᵐ RightCosetQuotient H :=
  ⟨rightMulCoset H g₀, hmeas g₀, by rw [rightMulCoset_symm]; exact hmeas g₀⁻¹⟩

variable {R F n ψ} in
/-- Equivalence of $\mu_U$-integrability of `AutomorphicForm.whittakerIntegrand` at $u_0 g$ and at
$g$ under a right-invariant unipotent quotient measure $\mu_U$. -/
theorem integrable_whittakerIntegrand_mul_iff
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F n) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F n) μU)
    {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin n) F, ∀ x, φ (rationalGLHom R F n γ * x) = φ x)
    (u₀ : maxUnipotentSubgroup (AdeleRing R F) n) (g : GL (Fin n) (AdeleRing R F)) :
    Integrable (whittakerIntegrand R F n ψ hψ φ (u₀.1 * g)) μU ↔
      Integrable (whittakerIntegrand R F n ψ hψ φ g) μU := by
  let e := rightMulCosetMeasurableEquiv (rationalMaxUnipotentSubgroup R F n) hmeas u₀
  rw [funext (whittakerIntegrand_unipotent_mul hψ hφ u₀ g),
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Circle.coe_ne_zero _))]
  have hmap := e.measurableEmbedding.integrable_map_iff
    (μ := μU) (g := whittakerIntegrand R F n ψ hψ φ g)
  have heq : Measure.map e μU = μU := hμU u₀; exact (heq ▸ hmap).symm

variable {R F n ψ} in
/-- Exact left-$U_n(\mathbb{A}_F)$ covariance $W_\varphi(u_0 g) = \psi_U(u_0)\,W_\varphi(g)$ of
`AutomorphicForm.globalWhittakerFun` against a right-invariant quotient measure $\mu_U$. -/
theorem globalWhittakerFun_unipotent_mul
    [MeasurableSpace (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))]
    {μU : Measure (RightCosetQuotient (rationalMaxUnipotentSubgroup R F n))}
    (hmeas : ∀ u, Measurable (rightMulCoset (rationalMaxUnipotentSubgroup R F n) u))
    (hμU : IsRightInvariantCosetMeasure (rationalMaxUnipotentSubgroup R F n) μU)
    {φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hφ : ∀ γ : GL (Fin n) F, ∀ x, φ (rationalGLHom R F n γ * x) = φ x)
    (u₀ : maxUnipotentSubgroup (AdeleRing R F) n) (g : GL (Fin n) (AdeleRing R F)) :
    globalWhittakerFun R F n ψ hψ μU φ (u₀.1 * g) =
      (genericUnipotentChar n ψ u₀ : ℂ) * globalWhittakerFun R F n ψ hψ μU φ g := by
  let e := rightMulCosetMeasurableEquiv (rationalMaxUnipotentSubgroup R F n) hmeas u₀
  have hfun : whittakerIntegrand R F n ψ hψ φ (u₀.1 * g) =
      fun z ↦ (genericUnipotentChar n ψ u₀ : ℂ) * whittakerIntegrand R F n ψ hψ φ g (e z) :=
    funext (whittakerIntegrand_unipotent_mul hψ hφ u₀ g)
  have heq : Measure.map e μU = μU := hμU u₀
  rw [globalWhittakerFun, hfun, integral_const_mul, ← integral_map_equiv e, heq,
    ← globalWhittakerFun]
end Whittaker

section ParabolicTerms
variable {n : ℕ} (P : ParabolicBlockPartition n)
/-- Unipotent integrand $\dot{u} \mapsto f(u g)$ on $N_P(F) \backslash N_P(\mathbb{A}_F)$. -/
noncomputable def parabolicConstantTermIntegrand (f : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) : RightCosetQuotient (rationalUnipotentSubgroup R F P) → ℂ :=
  leftCosetEval (rationalUnipotentSubgroup R F P) (fun u ↦ f (u.1 * g))

/-- Defining formula for `AutomorphicForm.parabolicConstantTermIntegrand`. -/
lemma parabolicConstantTermIntegrand_def (f : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) : parabolicConstantTermIntegrand R F P f g =
      leftCosetEval (rationalUnipotentSubgroup R F P) (fun u ↦ f (u.1 * g)) := rfl

variable {R F} in
/-- Evaluation of `AutomorphicForm.parabolicConstantTermIntegrand` on a coset representative for
left $\mathrm{GL}_n(F)$-invariant $f$. -/
@[simp, grind =] lemma parabolicConstantTermIntegrand_mk {f : GL (Fin n) (AdeleRing R F) → ℂ}
    (hf : ∀ γ : GL (Fin n) F, ∀ x, f (rationalGLHom R F n γ * x) = f x)
    (g : GL (Fin n) (AdeleRing R F)) (u : blockUnipotentSubgroup P (AdeleRing R F)) :
    parabolicConstantTermIntegrand R F P f g (Quotient.mk _ u) = f (u.1 * g) := by
  refine leftCosetEval_mk (fun h hh v ↦ ?_) u; rcases hh with ⟨u₀, rfl⟩
  simpa only [Subgroup.coe_mul, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    Subgroup.coe_subtype, mul_assoc] using hf u₀.1 (v.1 * g)

/-- The parabolic constant-term integrand of the zero function vanishes identically. -/
@[simp, grind =] lemma parabolicConstantTermIntegrand_zero (g : GL (Fin n) (AdeleRing R F)) :
    parabolicConstantTermIntegrand R F P 0 g = 0 := by
  ext z; simp [parabolicConstantTermIntegrand,
    show (fun _ : blockUnipotentSubgroup P (AdeleRing R F) ↦ (0 : ℂ)) = 0 from rfl]

/-- Parabolic constant term $f_P(g) = \int_{N_P(F) \backslash N_P(\mathbb{A}_F)} f(u g)\,
\mathrm{d}\mu_N(\dot{u})$. -/
noncomputable def parabolicConstantTerm
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    (f : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) : ℂ :=
  ∫ z, parabolicConstantTermIntegrand R F P f g z ∂μN

/-- Defining integral formula for `AutomorphicForm.parabolicConstantTerm`. -/
lemma parabolicConstantTerm_def
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    (f : GL (Fin n) (AdeleRing R F) → ℂ) (g : GL (Fin n) (AdeleRing R F)) :
    parabolicConstantTerm R F P μN f g = ∫ z, parabolicConstantTermIntegrand R F P f g z ∂μN := rfl

/-- The parabolic constant term of the zero function vanishes. -/
@[simp, grind =] lemma parabolicConstantTerm_zero
    [MeasurableSpace (RightCosetQuotient (rationalUnipotentSubgroup R F P))]
    (μN : Measure (RightCosetQuotient (rationalUnipotentSubgroup R F P)))
    (g : GL (Fin n) (AdeleRing R F)) : parabolicConstantTerm R F P μN 0 g = 0 := by
  simp [parabolicConstantTerm]

/-- Subgroup $H_P = N_P(\mathbb{A}_F) \vee M_P(F) \vee A_{\mathrm{GL}_n} \le
\mathrm{GL}_n(\mathbb{A}_F)$. -/
noncomputable def parabolicEisensteinSubgroup : Subgroup (GL (Fin n) (AdeleRing R F)) :=
  blockUnipotentSubgroup P (AdeleRing R F) ⊔
    (blockLeviSubgroup P F).map (rationalGLHom R F n) ⊔ archDiagSubgroup R F n

/-- Defining subgroup join formula for `AutomorphicForm.parabolicEisensteinSubgroup`. -/
lemma parabolicEisensteinSubgroup_def : parabolicEisensteinSubgroup R F P =
    blockUnipotentSubgroup P (AdeleRing R F) ⊔
      (blockLeviSubgroup P F).map (rationalGLHom R F n) ⊔ archDiagSubgroup R F n := rfl

private lemma rational_parabolic_le_parabolicEisensteinSubgroup :
    (blockParabolicSubgroup P F).map (rationalGLHom R F n) ≤ parabolicEisensteinSubgroup R F P := by
  rintro _ ⟨p, hp, rfl⟩; obtain ⟨m, hm, u, hu, rfl⟩ := unipotent_mul_levi_eq_parabolic P hp
  rw [map_mul]; exact mul_mem
    (Subgroup.mem_sup_left (Subgroup.mem_sup_left (rational_mem_adelic_unipotent P hu)))
    (Subgroup.mem_sup_left (Subgroup.mem_sup_right ⟨m, hm, rfl⟩))

/-- Archimedean-center parabolic Eisenstein section predicate for $\omega$. -/
def IsArchCenterEisensteinSection (ω : IdeleGroup R F →* Circle)
    (Φ : GL (Fin n) (AdeleRing R F) → ℂ) : Prop :=
  Continuous Φ ∧ (∀ u ∈ blockUnipotentSubgroup P (AdeleRing R F), ∀ g, Φ (u * g) = Φ g) ∧
    (∀ m ∈ blockLeviSubgroup P F, ∀ g, Φ (rationalGLHom R F n m * g) = Φ g) ∧
    (∀ a : Units.posSubgroup ℝ, ∀ g,
      Φ (archDiagHom R F n a * g) = (ω (realUnitsToIdele R F a.1) : ℂ) * Φ g) ∧
    HasCompactSupport (leftCosetEval (parabolicEisensteinSubgroup R F P) Φ)

/-- Defining equality for `AutomorphicForm.IsArchCenterEisensteinSection`. -/
lemma isArchCenterEisensteinSection_def (ω : IdeleGroup R F →* Circle)
    (Φ : GL (Fin n) (AdeleRing R F) → ℂ) : IsArchCenterEisensteinSection R F P ω Φ =
    (Continuous Φ ∧ (∀ u ∈ blockUnipotentSubgroup P (AdeleRing R F), ∀ g, Φ (u * g) = Φ g) ∧
      (∀ m ∈ blockLeviSubgroup P F, ∀ g, Φ (rationalGLHom R F n m * g) = Φ g) ∧
      (∀ a : Units.posSubgroup ℝ, ∀ g,
        Φ (archDiagHom R F n a * g) = (ω (realUnitsToIdele R F a.1) : ℂ) * Φ g) ∧
      HasCompactSupport (leftCosetEval (parabolicEisensteinSubgroup R F P) Φ)) := rfl

/-- Equivalence characterization of `AutomorphicForm.IsArchCenterEisensteinSection`. -/
@[simp, grind =] lemma isArchCenterEisensteinSection_iff (ω : IdeleGroup R F →* Circle)
    (Φ : GL (Fin n) (AdeleRing R F) → ℂ) : IsArchCenterEisensteinSection R F P ω Φ ↔
    Continuous Φ ∧ (∀ u ∈ blockUnipotentSubgroup P (AdeleRing R F), ∀ g, Φ (u * g) = Φ g) ∧
      (∀ m ∈ blockLeviSubgroup P F, ∀ g, Φ (rationalGLHom R F n m * g) = Φ g) ∧
      (∀ a : Units.posSubgroup ℝ, ∀ g,
        Φ (archDiagHom R F n a * g) = (ω (realUnitsToIdele R F a.1) : ℂ) * Φ g) ∧
      HasCompactSupport (leftCosetEval (parabolicEisensteinSubgroup R F P) Φ) := Iff.rfl

/-- Full-center parabolic Eisenstein section predicate for $\omega$. -/
def IsFullCenterEisensteinSection (ω : IdeleGroup R F →* Circle)
    (Φ : GL (Fin n) (AdeleRing R F) → ℂ) : Prop :=
  Continuous Φ ∧ (∀ u ∈ blockUnipotentSubgroup P (AdeleRing R F), ∀ g, Φ (u * g) = Φ g) ∧
    (∀ m ∈ blockLeviSubgroup P F, ∀ g, Φ (rationalGLHom R F n m * g) = Φ g) ∧
    (∀ z : IdeleGroup R F, ∀ g,
      Φ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω z : ℂ) * Φ g) ∧
    HasCompactSupport (leftCosetEval (parabolicEisensteinSubgroup R F P) Φ)

/-- Defining equality for `AutomorphicForm.IsFullCenterEisensteinSection`. -/
lemma isFullCenterEisensteinSection_def (ω : IdeleGroup R F →* Circle)
    (Φ : GL (Fin n) (AdeleRing R F) → ℂ) : IsFullCenterEisensteinSection R F P ω Φ =
    (Continuous Φ ∧ (∀ u ∈ blockUnipotentSubgroup P (AdeleRing R F), ∀ g, Φ (u * g) = Φ g) ∧
      (∀ m ∈ blockLeviSubgroup P F, ∀ g, Φ (rationalGLHom R F n m * g) = Φ g) ∧
      (∀ z : IdeleGroup R F, ∀ g,
        Φ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω z : ℂ) * Φ g) ∧
      HasCompactSupport (leftCosetEval (parabolicEisensteinSubgroup R F P) Φ)) := rfl

/-- Equivalence characterization of `AutomorphicForm.IsFullCenterEisensteinSection`. -/
@[simp, grind =] lemma isFullCenterEisensteinSection_iff (ω : IdeleGroup R F →* Circle)
    (Φ : GL (Fin n) (AdeleRing R F) → ℂ) : IsFullCenterEisensteinSection R F P ω Φ ↔
    Continuous Φ ∧ (∀ u ∈ blockUnipotentSubgroup P (AdeleRing R F), ∀ g, Φ (u * g) = Φ g) ∧
      (∀ m ∈ blockLeviSubgroup P F, ∀ g, Φ (rationalGLHom R F n m * g) = Φ g) ∧
      (∀ z : IdeleGroup R F, ∀ g,
        Φ (Matrix.GeneralLinearGroup.scalar (Fin n) z * g) = (ω z : ℂ) * Φ g) ∧
      HasCompactSupport (leftCosetEval (parabolicEisensteinSubgroup R F P) Φ) := Iff.rfl

variable {R F P} in
/-- Every full-center Eisenstein section is an archimedean-center Eisenstein section. -/
theorem IsFullCenterEisensteinSection.toArchCenter {ω : IdeleGroup R F →* Circle}
    {Φ : GL (Fin n) (AdeleRing R F) → ℂ} (hΦ : IsFullCenterEisensteinSection R F P ω Φ) :
    IsArchCenterEisensteinSection R F P ω Φ :=
  ⟨hΦ.1, hΦ.2.1, hΦ.2.2.1, fun a g ↦ hΦ.2.2.2.1 (realUnitsToIdele R F a.1) g, hΦ.2.2.2.2⟩

variable {R F P} in
/-- Because $\omega$ vanishes on $\iota_\infty(\mathbb{R}_{>0})$, archimedean-center equivariance
for $\omega$ coincides with archimedean-center equivariance for $1$. -/
theorem isArchCenterEisensteinSection_iff_one {ω : IdeleGroup R F →* Circle}
    (hω : IsCentralHeckeChar R F ω) (Φ : GL (Fin n) (AdeleRing R F) → ℂ) :
    IsArchCenterEisensteinSection R F P ω Φ ↔ IsArchCenterEisensteinSection R F P 1 Φ := by
  simp [isArchCenterEisensteinSection_iff,
    show ∀ a : Units.posSubgroup ℝ, ω (realUnitsToIdele R F a.1) = 1 from
      fun a ↦ hω.2.2 _ ⟨a.1, a.2, rfl⟩]

variable {R F P} in
private lemma isLeftSubgroupInvariant_of_archSection {ω : IdeleGroup R F →* Circle}
    (hω : IsCentralHeckeChar R F ω) {Φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hΦ : IsArchCenterEisensteinSection R F P ω Φ) :
    IsLeftSubgroupInvariant (parabolicEisensteinSubgroup R F P) Φ := by
  refine IsLeftSubgroupInvariant.sup (IsLeftSubgroupInvariant.sup hΦ.2.1 ?_) ?_
  · rintro _ ⟨m, hm, rfl⟩ g; exact hΦ.2.2.1 m hm g
  · rintro _ ⟨a, rfl⟩ g; rw [hΦ.2.2.2.1 a g, hω.2.2 _ ⟨a.1, a.2, rfl⟩, Circle.coe_one, one_mul]

/-- Coset summand $\dot{\gamma} \mapsto \Phi(\gamma g)$ on $P(F) \backslash \mathrm{GL}_n(F)$. -/
noncomputable def pseudoEisensteinSummand (Φ : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) : RightCosetQuotient (blockParabolicSubgroup P F) → ℂ :=
  leftCosetEval (blockParabolicSubgroup P F) (fun γ ↦ Φ (rationalGLHom R F n γ * g))

/-- Defining formula for `AutomorphicForm.pseudoEisensteinSummand`. -/
lemma pseudoEisensteinSummand_def (Φ : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) : pseudoEisensteinSummand R F P Φ g =
      leftCosetEval (blockParabolicSubgroup P F) (fun γ ↦ Φ (rationalGLHom R F n γ * g)) := rfl

variable {R F P} in
/-- Evaluation of `AutomorphicForm.pseudoEisensteinSummand` on a parabolic coset representative for
an archimedean-center section. -/
lemma pseudoEisensteinSummand_mk {ω : IdeleGroup R F →* Circle} (hω : IsCentralHeckeChar R F ω)
    {Φ : GL (Fin n) (AdeleRing R F) → ℂ} (hΦ : IsArchCenterEisensteinSection R F P ω Φ)
    (g : GL (Fin n) (AdeleRing R F)) (γ : GL (Fin n) F) :
    pseudoEisensteinSummand R F P Φ g (Quotient.mk _ γ) = Φ (rationalGLHom R F n γ * g) := by
  refine leftCosetEval_mk (fun p hp δ ↦ ?_) γ; rw [map_mul, mul_assoc]
  exact isLeftSubgroupInvariant_of_archSection hω hΦ _
    (rational_parabolic_le_parabolicEisensteinSubgroup R F P ⟨p, hp, rfl⟩) _

/-- The pseudo-Eisenstein summand of the zero section vanishes identically. -/
@[simp, grind =] lemma pseudoEisensteinSummand_zero (g : GL (Fin n) (AdeleRing R F)) :
    pseudoEisensteinSummand R F P 0 g = 0 := by
  ext z; simp [pseudoEisensteinSummand, show (fun _ : GL (Fin n) F ↦ (0 : ℂ)) = 0 from rfl]

/-- Pseudo-Eisenstein series $E_\Phi(g) = \sum_{\dot{\gamma} \in P(F) \backslash \mathrm{GL}_n(F)}
\Phi(\gamma g)$. -/
noncomputable def pseudoEisensteinSeries (Φ : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) : ℂ :=
  ∑ᶠ c : RightCosetQuotient (blockParabolicSubgroup P F), pseudoEisensteinSummand R F P Φ g c

/-- Defining `finsum` formula for `AutomorphicForm.pseudoEisensteinSeries`. -/
lemma pseudoEisensteinSeries_def (Φ : GL (Fin n) (AdeleRing R F) → ℂ)
    (g : GL (Fin n) (AdeleRing R F)) : pseudoEisensteinSeries R F P Φ g =
      ∑ᶠ c : RightCosetQuotient (blockParabolicSubgroup P F),
        pseudoEisensteinSummand R F P Φ g c := rfl

/-- The pseudo-Eisenstein series of the zero section vanishes identically. -/
@[simp, grind =] lemma pseudoEisensteinSeries_zero : pseudoEisensteinSeries R F P 0 = 0 := by
  ext g; simp [pseudoEisensteinSeries]

variable {R F P} in
/-- Every full-center parabolic Eisenstein section $\Phi$ for $\omega$ produces a
$(\mathrm{GL}_n(F), \omega)$-automorphic equivariant pseudo-Eisenstein series $E_\Phi$. -/
theorem isAutomorphicEquivariant_pseudoEisensteinSeries {ω : IdeleGroup R F →* Circle}
    (hω : IsCentralHeckeChar R F ω) {Φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hΦ : IsFullCenterEisensteinSection R F P ω Φ) :
    IsAutomorphicEquivariant R F n ω (pseudoEisensteinSeries R F P Φ) := by
  have harch := hΦ.toArchCenter; refine ⟨fun δ g ↦ ?_, fun z g ↦ ?_⟩
  · symm
    rw [pseudoEisensteinSeries_def, pseudoEisensteinSeries_def,
      ← finsum_comp_equiv (rightMulCoset (blockParabolicSubgroup P F) δ)]
    refine finsum_congr fun c ↦ Quotient.inductionOn c fun γ ↦ ?_
    rw [rightMulCoset_mk, pseudoEisensteinSummand_mk hω harch,
      pseudoEisensteinSummand_mk hω harch, map_mul, mul_assoc]
  · rw [pseudoEisensteinSeries_def, pseudoEisensteinSeries_def, mul_finsum]
    refine finsum_congr fun c ↦ Quotient.inductionOn c fun γ ↦ ?_
    rw [pseudoEisensteinSummand_mk hω harch, pseudoEisensteinSummand_mk hω harch, ← mul_assoc,
      (Matrix.GeneralLinearGroup.scalar_commute z (rationalGLHom R F n γ)).symm, mul_assoc,
      hΦ.2.2.2.1 z]

variable {R F P} in
/-- Central-equivariance obstruction: if $\omega \ne 1$ and $\Phi$ is a full-center section for $1$
with $E_\Phi(g_0) \ne 0$, then $E_\Phi$ fails `AutomorphicForm.IsAutomorphicEquivariant` for
$\omega$. -/
theorem not_isAutomorphicEquivariant_pseudoEisenstein_of_ne_zero {ω : IdeleGroup R F →* Circle}
    (hω_ne : ω ≠ 1) {Φ : GL (Fin n) (AdeleRing R F) → ℂ}
    (hΦ : IsFullCenterEisensteinSection R F P 1 Φ)
    (hne : ∃ g₀, pseudoEisensteinSeries R F P Φ g₀ ≠ 0) :
    ¬ IsAutomorphicEquivariant R F n ω (pseudoEisensteinSeries R F P Φ) := by
  intro heq; rcases hne with ⟨g₀, hg₀⟩
  have heq1 := isAutomorphicEquivariant_pseudoEisensteinSeries
    ⟨continuous_const, fun _ ↦ rfl, fun _ _ ↦ rfl⟩ hΦ
  have ⟨z, hz⟩ : ∃ z, ω z ≠ 1 := by by_contra! hall; exact hω_ne (MonoidHom.ext hall)
  have hz_eq := (heq1.2 z g₀).symm.trans (heq.2 z g₀)
  rw [MonoidHom.one_apply, Circle.coe_one] at hz_eq
  exact hz (Subtype.ext (mul_right_cancel₀ hg₀ hz_eq.symm))
end ParabolicTerms
end DedekindAdelic
/-- Discrete cuspidal-versus-parabolic $L^2$ orthogonality along $N$-coset fibers. -/
theorem finsum_mul_conj_eq_zero_of_coset_finsum_zero {G : Type*} [Group G] (N : Subgroup G)
    (f Ψ : G → ℂ) (hf : (Function.support f).Finite) (hΨ : IsLeftSubgroupInvariant N Ψ)
    (hcusp : ∀ c : RightCosetQuotient N,
      (∑ᶠ g : {g : G // Quotient.mk (QuotientGroup.rightRel N) g = c}, f g.1) = 0) :
    (∑ᶠ g : G, f g * starRingEnd ℂ (Ψ g)) = 0 := by
  classical
  have hsupp : Function.support (fun g : G ↦ f g * starRingEnd ℂ (Ψ g)) ⊆ hf.toFinset :=
    fun g hg ↦ hf.mem_toFinset.mpr (left_ne_zero_of_mul hg)
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (QuotientGroup.rightRel N))
      (t := hf.toFinset.image (Quotient.mk (QuotientGroup.rightRel N)))
      (fun g hg ↦ Finset.mem_image_of_mem _ hg)]
  refine Finset.sum_eq_zero fun c _ ↦ ?_; obtain ⟨g₀, rfl⟩ := Quotient.exists_rep c
  let p : G → Prop := fun g ↦
    Quotient.mk (QuotientGroup.rightRel N) g = Quotient.mk (QuotientGroup.rightRel N) g₀
  have hconst : ∀ g ∈ hf.toFinset.filter p,
      f g * starRingEnd ℂ (Ψ g) = f g * starRingEnd ℂ (Ψ g₀) := fun g hg ↦ by
    have h1 := hΨ (g₀ * g⁻¹)
      (QuotientGroup.rightRel_apply.mp (Quotient.exact (Finset.mem_filter.mp hg).2)) g
    rw [inv_mul_cancel_right] at h1; rw [h1]
  have hsub : Function.support (fun g : {g : G // p g} ↦ f g.1) ⊆
      (hf.toFinset.filter p).subtype p := fun g hg ↦
    Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hg, g.2⟩)
  have hfib : (∑ g ∈ hf.toFinset.filter p, f g) = ∑ᶠ g : {g : G // p g}, f g.1 := by
    rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_subtype_eq_sum_filter,
      Finset.filter_filter]
    exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, hfib, hcusp _, zero_mul]

/-- Fubini product cuspidal-versus-parabolic $L^2$ orthogonality on $U \times Q$. -/
theorem integral_prod_mul_conj_eq_zero_of_fiber_zero {U Q : Type*} [MeasurableSpace U]
    [MeasurableSpace Q] (μU : Measure U) (μQ : Measure Q) [SFinite μU] [SFinite μQ]
    (f : U × Q → ℂ) (Ψ : Q → ℂ)
    (hf_int : Integrable (fun p : U × Q ↦ f p * starRingEnd ℂ (Ψ p.2)) (μU.prod μQ))
    (hcusp : ∀ q : Q, ∫ u : U, f (u, q) ∂μU = 0) :
    ∫ p : U × Q, f p * starRingEnd ℂ (Ψ p.2) ∂(μU.prod μQ) = 0 := by
  rw [integral_prod_symm _ hf_int]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  change ∫ u : U, f (u, q) * starRingEnd ℂ (Ψ q) ∂μU = 0; rw [integral_mul_const, hcusp q, zero_mul]
end AdelicAutomorphic

end AutomorphicForm
