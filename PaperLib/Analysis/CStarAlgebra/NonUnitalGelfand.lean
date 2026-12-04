module

public import PaperLib.Analysis.BanachAlgebra.NonUnitalGKZ
public import PaperLib.Topology.ContinuousMap.Ideals.GelfandKolmogorov
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.CStarAlgebra.Unitization

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.Cocompact.Order

/-!
# Non-Unital Commutative Gelfand Duality and Character Space Compactification

This module establishes Gelfand–Naimark duality for (possibly non-unital) commutative complex
$C^*$-algebras $A$, connecting the weak-$*$ character spectrum `WeakDual.characterSpace ℂ A` to the
compact Hausdorff character spectrum of the minimal unitisation `Unitization ℂ A` via the one-point
compactification `OnePoint (WeakDual.characterSpace ℂ A)`, following I. M. Gelfand and M. A. Naimark
(*On the imbedding of normed rings into the ring of operators in Hilbert space*, Mat. Sbornik
**12**(54) (1943), 197–213) and G. J. Murphy (*$C^*$-Algebras and Operator Theory*, Academic Press,
1990, Theorem 2.1.10).

## Main declarations

- Multiplicative identities in $C_0(X, \mathbb{C})$ (`namespace ZeroAtInftyContinuousMap`):
  `ZeroAtInftyContinuousMap.exists_mulIdentity_iff_compactSpace`,
  `ZeroAtInftyContinuousMap.not_exists_mulIdentity_real`,
  `ZeroAtInftyContinuousMap.exists_mulIdentity_unit`.
- Non-unital $C^*$-characters and compactification (`namespace WeakDual.CharacterSpace`):
  `WeakDual.CharacterSpace.map_star_nonUnital`,
  `WeakDual.CharacterSpace.norm_apply_le_nonUnital`,
  `WeakDual.CharacterSpace.opNorm_toCLM_nonUnital`,
  `WeakDual.CharacterSpace.equivNonzeroNonUnitalAlgHom`,
  `WeakDual.CharacterSpace.unitizationAugmentationChar`,
  `WeakDual.CharacterSpace.unitizationLiftChar`,
  `WeakDual.CharacterSpace.isOpenEmbedding_unitizationLiftChar`,
  `WeakDual.CharacterSpace.range_unitizationLiftChar`,
  `WeakDual.CharacterSpace.instLocallyCompactSpaceNonUnital`,
  `WeakDual.CharacterSpace.onePointHomeoUnitization`.
- Non-unital Gelfand transform and locally compact classification (`namespace CStarAlgebra`):
  `CStarAlgebra.nonUnitalGelfandTransform`,
  `CStarAlgebra.isometry_nonUnitalGelfandTransform`,
  `CStarAlgebra.nonUnitalGelfandStarTransform`,
  `CStarAlgebra.exists_zeroAtInfty_starAlgEquiv`,
  `CStarAlgebra.nonempty_homeomorph_of_zeroAtInfty_starAlgEquiv`.
-/

public section

open scoped NonUnitalAlgEquiv
noncomputable section

open Filter Set Topology OnePoint
open scoped CStarAlgebra ZeroAtInfty

/-! ### 1. Unitality Characterization of $C_0(X, \mathbb{C})$ -/

namespace ZeroAtInftyContinuousMap

section UnitalIffCompact

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- On a locally compact Hausdorff space $X$, the algebra $C_0(X, \mathbb{C})$ admits a two-sided
multiplicative identity if and only if $X$ is compact. -/
theorem exists_mulIdentity_iff_compactSpace :
    (∃ e : C₀(X, ℂ), ∀ f : C₀(X, ℂ), e * f = f ∧ f * e = f) ↔ CompactSpace X := by
  constructor
  · rintro ⟨e, he⟩
    have he_one : ∀ x : X, e x = 1 := fun x ↦ by
      obtain ⟨g_real, hgx, -, -⟩ :=
        exists_eqOn_one_of_isCompact_subset_isOpen (isCompact_singleton (x := x))
          isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
      let g : C₀(X, ℂ) := ofRealLI X ℂ g_real
      have hgx1 : g x = 1 := by
        simp [g, hgx (mem_singleton x)]
      have hmul : (e * g) x = g x := congrArg (fun h : C₀(X, ℂ) ↦ h x) (he g).1
      simpa [hgx1] using hmul
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by positivity)
    obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp (zero_at_infty e hball)
    refine ⟨?_⟩
    have huniv : (univ : Set X) = K := by
      refine Subset.antisymm (fun x _ ↦ ?_) (subset_univ K)
      by_contra hxK
      have hmem : e x ∈ Metric.ball (0 : ℂ) (1 / 2) := hK_sub hxK
      rw [he_one x, Metric.mem_ball, dist_zero_right, norm_one] at hmem
      linarith
    rwa [huniv]
  · intro _
    let e : C₀(X, ℂ) := ContinuousMap.liftZeroAtInfty (ContinuousMap.const X (1 : ℂ))
    refine ⟨e, fun f ↦ ⟨?_, ?_⟩⟩
    · ext x
      simp [e]
    · ext x
      simp [e]

/-- Sharpness witness: $C_0(\mathbb{R}, \mathbb{C})$ has no multiplicative identity because
$\mathbb{R}$ is non-compact. -/
theorem not_exists_mulIdentity_real :
    ¬ ∃ e : C₀(ℝ, ℂ), ∀ f : C₀(ℝ, ℂ), e * f = f ∧ f * e = f := by
  rw [exists_mulIdentity_iff_compactSpace]
  exact not_compactSpace_iff.mpr inferInstance

/-- Positive witness: $C_0(\mathrm{Unit}, \mathbb{C})$ has a multiplicative identity because
`Unit` is compact. -/
theorem exists_mulIdentity_unit :
    ∃ e : C₀(Unit, ℂ), ∀ f : C₀(Unit, ℂ), e * f = f ∧ f * e = f :=
  exists_mulIdentity_iff_compactSpace.mpr inferInstance

end UnitalIffCompact

end ZeroAtInftyContinuousMap

/-! ### 2. Non-Unital $C^*$-Characters and One-Point Unitisation Compactification -/

namespace WeakDual

namespace CharacterSpace

section NonUnitalCStarCharacters

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Every character $\chi \in \Omega(A)$ on a (possibly non-unital) complex $C^*$-algebra preserves
the involution `star`. -/
theorem map_star_nonUnital (χ : characterSpace ℂ A) (a : A) :
    χ (star a) = star (χ a) :=
  (toNonUnitalAlgHom χ).map_star_complex a

/-- Every character $\chi \in \Omega(A)$ on a (possibly non-unital) complex $C^*$-algebra is
contractive: $\|\chi(a)\| \le \|a\|$. -/
theorem norm_apply_le_nonUnital (χ : characterSpace ℂ A) (a : A) :
    ‖χ a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le (toNonUnitalAlgHom χ).toNonUnitalStarAlgHomComplex a

/-- Every character $\chi \in \Omega(A)$ on a (possibly non-unital) complex $C^*$-algebra has
continuous-linear-map operator norm $\|\chi\| = 1$. -/
theorem opNorm_toCLM_nonUnital (χ : characterSpace ℂ A) :
    ‖toCLM χ‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
    simpa using norm_apply_le_nonUnital χ a
  · have hne : ∃ x : A, χ x ≠ 0 := by
      by_contra! hall
      exact χ.prop.1 (DFunLike.ext _ _ hall)
    obtain ⟨x, hx⟩ := hne
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    have hl := CStarAlgebra.increasingApproximateUnit A
    have := hl.neBot
    have htend_mul : Tendsto (fun e : A ↦ χ (e * x)) (CStarAlgebra.approximateUnit A) (𝓝 (χ x)) :=
      ((toCLM χ).continuous.tendsto x).comp (hl.tendsto_mul_right x)
    have htend_one : Tendsto (fun e : A ↦ χ e) (CStarAlgebra.approximateUnit A) (𝓝 (1 : ℂ)) := by
      have hdiv := htend_mul.mul_const (χ x)⁻¹
      rw [mul_inv_cancel₀ hx] at hdiv
      refine hdiv.congr fun e ↦ ?_
      rw [map_mul, mul_assoc, mul_inv_cancel₀ hx, mul_one]
    have htend_norm :
        Tendsto (fun e : A ↦ ‖χ e‖) (CStarAlgebra.approximateUnit A) (𝓝 ‖(1 : ℂ)‖) :=
      (continuous_norm.tendsto 1).comp htend_one
    rw [norm_one] at htend_norm
    refine le_of_tendsto htend_norm (hl.eventually_norm.mono fun e he ↦ ?_)
    calc
      ‖(toCLM χ) e‖ ≤ ‖toCLM χ‖ * ‖e‖ := (toCLM χ).le_opNorm e
      _ ≤ ‖toCLM χ‖ * 1 := mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = ‖toCLM χ‖ := mul_one _

/-- Equivalence between weak-$*$ characters on a complex $C^*$-algebra $A$ and non-zero
non-unital algebra homomorphisms $A \to_{\mathrm{alg}} \mathbb{C}$ (which are automatically
continuous via automatic $*$-preservation). -/
def equivNonzeroNonUnitalAlgHom :
    characterSpace ℂ A ≃ {φ : A →ₙₐ[ℂ] ℂ // φ ≠ 0} where
  toFun χ :=
    ⟨toNonUnitalAlgHom χ, by
      intro h0
      apply χ.prop.1
      refine DFunLike.ext _ _ fun a ↦ ?_
      exact DFunLike.congr_fun h0 a⟩
  invFun φ :=
    ⟨StrongDual.toWeakDual
        { toLinearMap := (φ.1 : A →ₗ[ℂ] ℂ)
          cont := map_continuous φ.1.toNonUnitalStarAlgHomComplex },
      by
        refine ⟨?_, fun x y ↦ map_mul φ.1 x y⟩
        intro h0
        apply φ.2
        ext x
        exact DFunLike.congr_fun h0 x⟩
  left_inv χ := ext fun _ ↦ rfl
  right_inv φ := Subtype.ext (NonUnitalAlgHom.ext fun _ ↦ rfl)

/-- Definitional projection of `equivNonzeroNonUnitalAlgHom` onto `toNonUnitalAlgHom`. -/
theorem equivNonzeroNonUnitalAlgHom_def (χ : characterSpace ℂ A) :
    (equivNonzeroNonUnitalAlgHom χ).1 = toNonUnitalAlgHom χ := by
  simp [equivNonzeroNonUnitalAlgHom]

@[simp, grind =]
theorem equivNonzeroNonUnitalAlgHom_apply (χ : characterSpace ℂ A) (a : A) :
    (equivNonzeroNonUnitalAlgHom χ).1 a = χ a := by
  simp [equivNonzeroNonUnitalAlgHom]

@[simp, grind =]
theorem equivNonzeroNonUnitalAlgHom_symm_apply (φ : {φ : A →ₙₐ[ℂ] ℂ // φ ≠ 0}) (a : A) :
    equivNonzeroNonUnitalAlgHom.symm φ a = φ.1 a := by
  unfold equivNonzeroNonUnitalAlgHom
  rfl

variable (A) in
/-- Scalar augmentation character $\varepsilon : A^+ \to \mathbb{C}$,
$(\lambda, a) \mapsto \lambda$, on `Unitization ℂ A`. -/
def unitizationAugmentationChar :
    characterSpace ℂ (Unitization ℂ A) :=
  equivAlgHom.symm (Unitization.fstHom ℂ A)

variable (A) in
/-- Definitional unfolding of `unitizationAugmentationChar`. -/
theorem unitizationAugmentationChar_def :
    unitizationAugmentationChar A = equivAlgHom.symm (Unitization.fstHom ℂ A) := by
  simp [unitizationAugmentationChar]

@[simp, grind =]
theorem unitizationAugmentationChar_apply (u : Unitization ℂ A) :
    unitizationAugmentationChar A u = u.fst := by
  simp [unitizationAugmentationChar_def]

/-- Canonical character extension $\chi \mapsto \chi^+$ from `characterSpace ℂ A` into
`characterSpace ℂ (Unitization ℂ A)`, given by $\chi^+(\lambda, a) = \lambda + \chi(a)$. -/
def unitizationLiftChar (χ : characterSpace ℂ A) :
    characterSpace ℂ (Unitization ℂ A) :=
  equivAlgHom.symm (Unitization.lift (toNonUnitalAlgHom χ))

/-- Definitional unfolding of `unitizationLiftChar`. -/
theorem unitizationLiftChar_def (χ : characterSpace ℂ A) :
    unitizationLiftChar χ = equivAlgHom.symm (Unitization.lift (toNonUnitalAlgHom χ)) := by
  simp [unitizationLiftChar]

@[simp, grind =]
theorem unitizationLiftChar_apply (χ : characterSpace ℂ A) (u : Unitization ℂ A) :
    unitizationLiftChar χ u = u.fst + χ u.snd := by
  simp [unitizationLiftChar_def, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]

/-- Evaluation of `unitizationLiftChar` on the canonical ideal inclusion `A ↪ A⁺`. -/
@[grind =]
theorem unitizationLiftChar_inr (χ : characterSpace ℂ A) (a : A) :
    unitizationLiftChar χ (a : Unitization ℂ A) = χ a := by
  simp

theorem unitizationLiftChar_ne_augmentation (χ : characterSpace ℂ A) :
    unitizationLiftChar χ ≠ unitizationAugmentationChar A := by
  intro hEq
  apply (equivNonzeroNonUnitalAlgHom χ).2
  ext a
  have hval := congrArg (fun ψ : characterSpace ℂ (Unitization ℂ A) ↦ ψ (a : Unitization ℂ A)) hEq
  simpa using hval

theorem unitizationLiftChar_injective :
    Function.Injective (unitizationLiftChar (A := A)) := by
  intro χ₁ χ₂ hEq
  ext a
  have hval := congrArg (fun ψ : characterSpace ℂ (Unitization ℂ A) ↦ ψ (a : Unitization ℂ A)) hEq
  simpa using hval

private theorem res_inr_ne_zero_of_ne_augmentation
    {ψ : characterSpace ℂ (Unitization ℂ A)} (hne : ψ ≠ unitizationAugmentationChar A) :
    (toAlgHom ψ).toNonUnitalAlgHom.comp (Unitization.inrNonUnitalAlgHom ℂ A) ≠ 0 := by
  intro h0
  apply hne
  ext u
  have hu : u = Unitization.inl u.fst + (u.snd : Unitization ℂ A) := by
    ext <;> simp
  have hsnd : ψ (u.snd : Unitization ℂ A) = 0 := DFunLike.congr_fun h0 u.snd
  have hfst : ψ (Unitization.inl u.fst) = u.fst := by
    rw [← Unitization.algebraMap_eq_inl]
    exact AlgHomClass.commutes ψ u.fst
  conv_lhs => rw [hu]
  rw [map_add, hfst, hsnd, add_zero, unitizationAugmentationChar_apply]

variable (A) in
private def restrictComplAugmentation
    (ψ : ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A)))) :
    characterSpace ℂ A :=
  equivNonzeroNonUnitalAlgHom.symm
    ⟨(toAlgHom ψ.1).toNonUnitalAlgHom.comp (Unitization.inrNonUnitalAlgHom ℂ A),
      res_inr_ne_zero_of_ne_augmentation ψ.2⟩

private theorem restrictComplAugmentation_apply
    (ψ : ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A)))) (a : A) :
    restrictComplAugmentation A ψ a = ψ.1 (a : Unitization ℂ A) := by
  simp only [restrictComplAugmentation, equivNonzeroNonUnitalAlgHom_symm_apply]
  rfl

private theorem unitizationLiftChar_restrictComplAugmentation
    (ψ : ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A)))) :
    unitizationLiftChar (restrictComplAugmentation A ψ) = ψ.1 := by
  ext u
  have hu : u = Unitization.inl u.fst + (u.snd : Unitization ℂ A) := by
    ext <;> simp
  have hfst : ψ.1 (Unitization.inl u.fst) = u.fst := by
    rw [← Unitization.algebraMap_eq_inl]
    exact AlgHomClass.commutes ψ.1 u.fst
  rw [unitizationLiftChar_apply, restrictComplAugmentation_apply]
  conv_rhs => rw [hu]
  rw [map_add, hfst]

/-- The range of `unitizationLiftChar` in `characterSpace ℂ (Unitization ℂ A)` is the complement of
`{unitizationAugmentationChar A}`. -/
theorem range_unitizationLiftChar :
    range (unitizationLiftChar (A := A)) = {unitizationAugmentationChar A}ᶜ := by
  ext ψ
  constructor
  · rintro ⟨χ, rfl⟩
    exact unitizationLiftChar_ne_augmentation χ
  · intro hne
    exact ⟨restrictComplAugmentation A ⟨ψ, hne⟩,
      unitizationLiftChar_restrictComplAugmentation ⟨ψ, hne⟩⟩

private theorem continuous_unitizationLiftChar :
    Continuous (unitizationLiftChar (A := A)) := by
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  refine WeakDual.continuous_of_continuous_eval fun u ↦ ?_
  have heq : (fun χ : characterSpace ℂ A ↦ (unitizationLiftChar χ : WeakDual ℂ _) u) =
      fun χ : characterSpace ℂ A ↦ u.fst + χ u.snd := by
    ext χ
    exact unitizationLiftChar_apply χ u
  change Continuous fun χ : characterSpace ℂ A ↦ (unitizationLiftChar χ : WeakDual ℂ _) u
  rw [heq]
  exact continuous_const.add ((WeakDual.eval_continuous u.snd).comp continuous_subtype_val)

variable (A) in
/-- Homeomorphism between `characterSpace ℂ A` and the open punctured spectrum
`{ψ : characterSpace ℂ (Unitization ℂ A) // ψ ≠ unitizationAugmentationChar A}`. -/
private def homeoComplAugmentation :
    characterSpace ℂ A ≃ₜ
      ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A))) where
  toFun χ := ⟨unitizationLiftChar χ, unitizationLiftChar_ne_augmentation χ⟩
  invFun := restrictComplAugmentation A
  left_inv χ := ext fun a ↦ by simp [restrictComplAugmentation_apply]
  right_inv ψ := Subtype.ext (unitizationLiftChar_restrictComplAugmentation ψ)
  continuous_toFun := continuous_unitizationLiftChar.subtype_mk _
  continuous_invFun := by
    rw [Topology.IsInducing.subtypeVal.continuous_iff]
    refine WeakDual.continuous_of_continuous_eval fun a ↦ ?_
    have heq :
        (fun ψ : ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A))) ↦
            (restrictComplAugmentation A ψ : WeakDual ℂ A) a) =
          fun ψ ↦ ψ.1 (a : Unitization ℂ A) := by
      ext ψ
      exact restrictComplAugmentation_apply ψ a
    change Continuous fun ψ ↦ (restrictComplAugmentation A ψ : WeakDual ℂ A) a
    rw [heq]
    exact (WeakDual.eval_continuous (a : Unitization ℂ A)).comp
      (continuous_subtype_val.comp continuous_subtype_val)

/-- The canonical lift $\chi \mapsto \chi^+$ is an open topological embedding of
`characterSpace ℂ A` into `characterSpace ℂ (Unitization ℂ A)`. -/
theorem isOpenEmbedding_unitizationLiftChar :
    IsOpenEmbedding (unitizationLiftChar (A := A)) := by
  have hcomp : (unitizationLiftChar (A := A)) = Subtype.val ∘ homeoComplAugmentation A := rfl
  rw [hcomp]
  have hopen :
      IsOpen ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A))) :=
    isClosed_singleton.isOpen_compl
  exact hopen.isOpenEmbedding_subtypeVal.comp (homeoComplAugmentation A).isOpenEmbedding

/-- The weak-$*$ character space of any (possibly non-unital) complex $C^*$-algebra is locally
compact, since it embeds as an open subset of the compact Hausdorff space
`characterSpace ℂ (Unitization ℂ A)`. -/
instance instLocallyCompactSpaceNonUnital : LocallyCompactSpace (characterSpace ℂ A) := by
  have hopen :
      IsOpen ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A))) :=
    isClosed_singleton.isOpen_compl
  have : LocallyCompactSpace
      ({unitizationAugmentationChar A}ᶜ : Set (characterSpace ℂ (Unitization ℂ A))) :=
    hopen.locallyCompactSpace
  exact (homeoComplAugmentation A).isClosedEmbedding.locallyCompactSpace

variable (A) in
/-- Canonical homeomorphism `OnePoint (characterSpace ℂ A) ≃ₜ characterSpace ℂ (Unitization ℂ A)`
sending $\infty$ to `unitizationAugmentationChar A` and $\chi \in \Omega(A)$ to
`unitizationLiftChar χ`. -/
def onePointHomeoUnitization :
    OnePoint (characterSpace ℂ A) ≃ₜ characterSpace ℂ (Unitization ℂ A) :=
  let f : OnePoint (characterSpace ℂ A) → characterSpace ℂ (Unitization ℂ A) :=
    fun p ↦ p.elim (unitizationAugmentationChar A) unitizationLiftChar
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      induction x using OnePoint.rec <;> induction y using OnePoint.rec
      · rfl
      · exfalso
        exact (unitizationLiftChar_ne_augmentation _) hxy.symm
      · exfalso
        exact (unitizationLiftChar_ne_augmentation _) hxy
      · exact congrArg OnePoint.some (unitizationLiftChar_injective hxy)
    · intro ψ
      by_cases hψ : ψ = unitizationAugmentationChar A
      · exact ⟨∞, hψ.symm⟩
      · exact ⟨(restrictComplAugmentation A ⟨ψ, hψ⟩ : OnePoint (characterSpace ℂ A)),
          unitizationLiftChar_restrictComplAugmentation ⟨ψ, hψ⟩⟩
  have hf_cont : Continuous f := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_, continuous_unitizationLiftChar⟩
    intro s hs
    obtain ⟨U, hUs, hU_open, haugU⟩ := mem_nhds_iff.mp hs
    have hUc_closed : IsClosed Uᶜ := hU_open.isClosed_compl
    have hUc_comp : IsCompact Uᶜ := hUc_closed.isCompact
    have hUc_sub : Uᶜ ⊆ range (unitizationLiftChar (A := A)) := by
      rw [range_unitizationLiftChar]
      intro ψ hψ hEq
      exact hψ (hEq ▸ haugU)
    let K : Set (characterSpace ℂ A) := unitizationLiftChar ⁻¹' Uᶜ
    have hK_closed : IsClosed K := hUc_closed.preimage continuous_unitizationLiftChar
    have hK_comp : IsCompact K :=
      isOpenEmbedding_unitizationLiftChar.isInducing.isCompact_preimage' hUc_comp hUc_sub
    refine hasBasis_coclosedCompact.mem_iff.mpr ⟨K, ⟨hK_closed, hK_comp⟩, fun χ hχ ↦ ?_⟩
    have hmemU : unitizationLiftChar χ ∈ U := not_not.mp hχ
    exact hUs hmemU
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont

/-- Definitional evaluation of `onePointHomeoUnitization` at $\infty$. -/
@[simp, grind =]
theorem onePointHomeoUnitization_infty :
    onePointHomeoUnitization A ∞ = unitizationAugmentationChar A := by
  unfold onePointHomeoUnitization
  rfl

/-- Definitional evaluation of `onePointHomeoUnitization` at a character $\chi \in \Omega(A)$. -/
@[simp, grind =]
theorem onePointHomeoUnitization_coe (χ : characterSpace ℂ A) :
    onePointHomeoUnitization A (χ : OnePoint (characterSpace ℂ A)) = unitizationLiftChar χ := by
  unfold onePointHomeoUnitization
  rfl

end NonUnitalCStarCharacters

end CharacterSpace

end WeakDual

/-! ### 3. Non-Unital Commutative Gelfand–Naimark Theorem -/

namespace CStarAlgebra

section NonUnitalGelfandDuality

universe u

variable (A : Type u) [NonUnitalCommCStarAlgebra A]

/-- Auxiliary unital $*$-algebra isomorphism
`Unitization ℂ A ≃⋆ₐ[ℂ] Unitization ℂ C₀(WeakDual.characterSpace ℂ A, ℂ)` transporting
`gelfandStarTransform (Unitization ℂ A)` across `onePointHomeoUnitization A` and
`ZeroAtInftyContinuousMap.unitizationStarAlgEquiv`. -/
private def unitizationGelfandEquiv :
    Unitization ℂ A ≃⋆ₐ[ℂ] Unitization ℂ C₀(WeakDual.characterSpace ℂ A, ℂ) :=
  (gelfandStarTransform (Unitization ℂ A)).trans
    (((WeakDual.CharacterSpace.onePointHomeoUnitization A).compStarAlgEquiv' ℂ ℂ).trans
      (ZeroAtInftyContinuousMap.unitizationStarAlgEquiv
        (WeakDual.characterSpace ℂ A) ℂ ℂ).symm)

private theorem unitizationGelfandEquiv_fst_inr (a : A) :
    (unitizationGelfandEquiv A (a : Unitization ℂ A)).fst = 0 := by
  change (gelfandStarTransform (Unitization ℂ A) (a : Unitization ℂ A))
      (WeakDual.CharacterSpace.onePointHomeoUnitization A ∞) = 0
  simp

private theorem unitizationGelfandEquiv_snd_inr_apply
    (a : A) (χ : WeakDual.characterSpace ℂ A) :
    (unitizationGelfandEquiv A (a : Unitization ℂ A)).snd χ = χ a := by
  change (gelfandStarTransform (Unitization ℂ A) (a : Unitization ℂ A))
      (WeakDual.CharacterSpace.onePointHomeoUnitization A χ) -
    (gelfandStarTransform (Unitization ℂ A) (a : Unitization ℂ A))
      (WeakDual.CharacterSpace.onePointHomeoUnitization A ∞) = χ a
  simp

private theorem unitizationGelfandEquiv_inr (a : A) :
    unitizationGelfandEquiv A (a : Unitization ℂ A) =
      ((unitizationGelfandEquiv A (a : Unitization ℂ A)).snd :
        Unitization ℂ C₀(WeakDual.characterSpace ℂ A, ℂ)) := by
  ext
  · exact unitizationGelfandEquiv_fst_inr A a
  · simp

/-- The **non-unital Gelfand transform** $A \to^{\star} C_0(\Omega(A), \mathbb{C})$ sending
$a \in A$ to the continuous function vanishing at infinity $\widehat{a}(\chi) = \chi(a)$. -/
def nonUnitalGelfandTransform :
    A →⋆ₙₐ[ℂ] C₀(WeakDual.characterSpace ℂ A, ℂ) where
  toFun a := (unitizationGelfandEquiv A (a : Unitization ℂ A)).snd
  map_smul' c a := by
    ext χ
    simp [unitizationGelfandEquiv_snd_inr_apply]
  map_zero' := by
    ext χ
    simp
  map_add' a b := by
    ext χ
    simp [unitizationGelfandEquiv_snd_inr_apply]
  map_mul' a b := by
    ext χ
    simp [unitizationGelfandEquiv_snd_inr_apply, unitizationGelfandEquiv_fst_inr]
  map_star' a := by
    ext χ
    rw [unitizationGelfandEquiv_snd_inr_apply, ZeroAtInftyContinuousMap.star_apply,
      unitizationGelfandEquiv_snd_inr_apply, WeakDual.CharacterSpace.map_star_nonUnital]

/-- Definitional characterization of `nonUnitalGelfandTransform` as character evaluation. -/
theorem nonUnitalGelfandTransform_def (a : A) :
    ⇑(nonUnitalGelfandTransform A a) = fun χ : WeakDual.characterSpace ℂ A ↦ χ a := by
  ext χ
  exact unitizationGelfandEquiv_snd_inr_apply A a χ

/-- Evaluating `nonUnitalGelfandTransform A a` at a character $\chi \in \Omega(A)$ returns
$\chi(a)$. -/
@[simp, grind =]
theorem nonUnitalGelfandTransform_apply (a : A) (χ : WeakDual.characterSpace ℂ A) :
    nonUnitalGelfandTransform A a χ = χ a :=
  unitizationGelfandEquiv_snd_inr_apply A a χ

/-- The non-unital Gelfand transform `nonUnitalGelfandTransform A` is an isometry. -/
theorem isometry_nonUnitalGelfandTransform :
    Isometry (nonUnitalGelfandTransform A) := by
  refine AddMonoidHomClass.isometry_of_norm (nonUnitalGelfandTransform A) fun a ↦ ?_
  have hdef : nonUnitalGelfandTransform A a =
      (unitizationGelfandEquiv A (a : Unitization ℂ A)).snd := rfl
  calc
    ‖nonUnitalGelfandTransform A a‖
      = ‖((nonUnitalGelfandTransform A a : C₀(WeakDual.characterSpace ℂ A, ℂ)) :
          Unitization ℂ C₀(WeakDual.characterSpace ℂ A, ℂ))‖ :=
          (Unitization.norm_inr _).symm
    _ = ‖unitizationGelfandEquiv A (a : Unitization ℂ A)‖ := by
          rw [hdef, ← unitizationGelfandEquiv_inr]
    _ = ‖(a : Unitization ℂ A)‖ := StarAlgEquiv.norm_map (unitizationGelfandEquiv A) _
    _ = ‖a‖ := Unitization.norm_inr a

private theorem bijective_nonUnitalGelfandTransform :
    Function.Bijective (nonUnitalGelfandTransform A) := by
  refine ⟨(isometry_nonUnitalGelfandTransform A).injective, fun f ↦ ?_⟩
  let u : Unitization ℂ A :=
    (unitizationGelfandEquiv A).symm
      (f : Unitization ℂ C₀(WeakDual.characterSpace ℂ A, ℂ))
  have h_eq : unitizationGelfandEquiv A u =
      (f : Unitization ℂ C₀(WeakDual.characterSpace ℂ A, ℂ)) :=
    (unitizationGelfandEquiv A).apply_symm_apply _
  have hu_fst : u.fst = 0 := by
    have haug : WeakDual.CharacterSpace.unitizationAugmentationChar A u = 0 := by
      have h1 : gelfandStarTransform (Unitization ℂ A) u
          (WeakDual.CharacterSpace.onePointHomeoUnitization A ∞) =
          (ZeroAtInftyContinuousMap.unitizationStarAlgEquiv
            (WeakDual.characterSpace ℂ A) ℂ ℂ
            (f : Unitization ℂ C₀(WeakDual.characterSpace ℂ A, ℂ))) ∞ := by
        have h2 := congrArg
          (ZeroAtInftyContinuousMap.unitizationStarAlgEquiv (WeakDual.characterSpace ℂ A) ℂ ℂ) h_eq
        simpa [unitizationGelfandEquiv] using congrArg (fun g : C(OnePoint _, ℂ) ↦ g ∞) h2
      simpa using h1
    simpa using haug
  have hu_inr : u = (u.snd : Unitization ℂ A) := by
    ext
    · exact hu_fst
    · simp
  refine ⟨u.snd, ?_⟩
  change (unitizationGelfandEquiv A (u.snd : Unitization ℂ A)).snd = f
  rw [← hu_inr, h_eq]
  simp

/-- **Non-unital Gelfand–Naimark $*$-isomorphism**: every (possibly non-unital) commutative complex
$C^*$-algebra $A$ is $*$-isomorphic (hence isometrically isomorphic) via the Gelfand map to
$C_0(\Omega(A), \mathbb{C})$ on its locally compact Hausdorff character space
`WeakDual.characterSpace ℂ A`. -/
def nonUnitalGelfandStarTransform :
    A ≃⋆ₐ[ℂ] C₀(WeakDual.characterSpace ℂ A, ℂ) :=
  StarAlgEquiv.ofBijective (nonUnitalGelfandTransform A) (bijective_nonUnitalGelfandTransform A)

/-- Definitional unfolding of `nonUnitalGelfandStarTransform` on elements. -/
theorem nonUnitalGelfandStarTransform_def (a : A) :
    nonUnitalGelfandStarTransform A a = nonUnitalGelfandTransform A a := by
  simp [nonUnitalGelfandStarTransform]

/-- Evaluating `nonUnitalGelfandStarTransform A a` at $\chi \in \Omega(A)$ returns $\chi(a)$. -/
@[simp, grind =]
theorem nonUnitalGelfandStarTransform_apply (a : A) (χ : WeakDual.characterSpace ℂ A) :
    nonUnitalGelfandStarTransform A a χ = χ a := by
  simp [nonUnitalGelfandStarTransform_def]

/-- **Commutative Gelfand–Naimark classification (existence)**: every commutative complex
$C^*$-algebra $A : \mathrm{Type}\ u$ is isometrically $*$-isomorphic to $C_0(X, \mathbb{C})$ for
some locally compact Hausdorff space $X : \mathrm{Type}\ u$. -/
theorem exists_zeroAtInfty_starAlgEquiv :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : LocallyCompactSpace X) (_ : T2Space X)
      (Φ : A ≃⋆ₐ[ℂ] C₀(X, ℂ)), Isometry Φ :=
  ⟨WeakDual.characterSpace ℂ A, inferInstance, inferInstance, inferInstance,
    nonUnitalGelfandStarTransform A, StarAlgEquiv.isometry (nonUnitalGelfandStarTransform A)⟩

end NonUnitalGelfandDuality

/-- **Commutative Gelfand–Naimark classification (uniqueness up to homeomorphism)**: if a
commutative complex $C^*$-algebra $A$ is $*$-isomorphic to both $C_0(X, \mathbb{C})$ and
$C_0(Y, \mathbb{C})$ for locally compact Hausdorff spaces $X$ and $Y$, then $X$ and $Y$ are
homeomorphic. -/
theorem nonempty_homeomorph_of_zeroAtInfty_starAlgEquiv
    {A : Type*} [NonUnitalCommCStarAlgebra A]
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
    (eX : A ≃⋆ₐ[ℂ] C₀(X, ℂ)) (eY : A ≃⋆ₐ[ℂ] C₀(Y, ℂ)) :
    Nonempty (X ≃ₜ Y) :=
  let eXY : C₀(X, ℂ) ≃ₙₐ[ℂ] C₀(Y, ℂ) := { eX.symm.trans eY with }
  ⟨(ZeroAtInftyContinuousMap.homeomorphOfNonUnitalAlgEquiv eXY).symm⟩

end CStarAlgebra
