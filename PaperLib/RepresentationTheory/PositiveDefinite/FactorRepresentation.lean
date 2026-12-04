module

public import PaperLib.RepresentationTheory.PositiveDefinite.Commutant
public import PaperLib.RepresentationTheory.PositiveDefinite.InvariantCharacter

/-!
# Equivariant Commutant Criteria and Factor Unitary Representations

This module establishes the equivariant Gelfand–Naimark–Segal (GNS) Radon–Nikodym bijection for
automorphism-invariant functions of positive type, characterizes extremal automorphism-invariant
characters $\varphi \in \mathrm{Char}(\Gamma, G)$ by scalarity of $\mathcal{M}_\varphi'$ (deducing
unimodularity on $G$-fixed central elements), and develops the tracial vector state,
right-translation commutant operators, Tomita modular conjugation $J_\varphi$, the von Neumann
center identity $\mathcal{M}_\varphi' = Z(\pi(\Gamma)'')$, the factor representation criterion for
Thoma group characters $\varphi \in \mathrm{Char}(\Gamma)$, and factor and non-factor unitary
representation witnesses on arbitrary nontrivial groups.

## Main declarations

* `ContRepresentation.IsFactor`: predicate that $Z(\pi(\Gamma)'')$ consists solely of complex
  scalar multiples of the identity operator.
* `Group.GNSTriple.mem_equivariantCommutant_iff_isAutInvariant`,
  `Group.GNSTriple.equivariantCommutantIntervalEquivDominated`,
  `Group.GNSTriple.existsUnique_equivariantCommutant_of_dominated`: $G$-invariance criterion for
  $\mathcal{M}_\varphi'$ and the equivariant Loewner-interval Radon–Nikodym bijection.
* `Group.GNSTriple.isInvariantCharacter_iff_equivariantCommutant_eq_range`,
  `Group.IsInvariantCharacter.norm_eq_one_of_mem_center`,
  `Group.IsGroupCharacter.norm_eq_one_of_mem_center`: scalarity criterion for $\mathrm{Char}(\Gamma,
  G)$ and unimodularity on central elements.
* `Group.GNSTriple.rightTranslation`, `Group.GNSTriple.modularConjugation`,
  `Group.GNSTriple.innerPositiveLinearMap_ξ_adjoint_comp_self_eq_zero_iff`,
  `Group.GNSTriple.equivariantCommutant_eq_vonNeumannCenter`,
  `Group.GNSTriple.isGroupCharacter_iff_isFactor`: right translations, modular conjugation
  $J_\varphi$, faithfulness on $\pi(\Gamma)''$, center identity, and factor criterion.
* `Group.midpointGroupTrace`, `ContRepresentation.exists_isUnitary_isFactor`,
  `ContRepresentation.exists_isUnitary_not_isFactor`: midpoint group trace and existence of factor
  and non-factor unitary representations on nontrivial groups.

## Source correspondence

* Section (`sec:factor_representations`): equivariant commutants and factor representations.
* Theorem (`thm:equivariant_radon_nikodym_bijection`):
  `Group.GNSTriple.mem_equivariantCommutant_iff_isAutInvariant`,
  `Group.GNSTriple.radonNikodymOp_mem_equivariantCommutant`,
  `Group.GNSTriple.equivariantCommutantIntervalEquivDominated`,
  `Group.GNSTriple.existsUnique_equivariantCommutant_of_dominated`.
* Theorem (`thm:commutant_criterion_and_factor_center`): `ContRepresentation.IsFactor`,
  `ContRepresentation.isFactor_iff_forall`, `ContRepresentation.isFactor_congr`,
  `Group.GNSTriple.isInvariantCharacter_iff_forall_equivariantCommutant`,
  `Group.GNSTriple.isInvariantCharacter_iff_equivariantCommutant_eq_range`,
  `Group.GNSTriple.π_eq_smul_id_of_mem_center`,
  `Group.IsInvariantCharacter.norm_eq_one_of_mem_center`,
  `Group.GNSTriple.π_eq_smul_id_of_isGroupCharacter_of_mem_center`,
  `Group.IsGroupCharacter.norm_eq_one_of_mem_center`,
  `Group.GNSTriple.innerPositiveLinearMap_ξ_one`,
  `Group.GNSTriple.innerPositiveLinearMap_ξ_π_comp_comm`, `Group.GNSTriple.rightTranslation`,
  `Group.GNSTriple.ext_of_mem_bicommutant`,
  `Group.GNSTriple.innerPositiveLinearMap_ξ_adjoint_comp_self_eq_zero_iff`,
  `Group.GNSTriple.modularConjugation`, `Group.GNSTriple.modularConjugation_unique`,
  `Group.GNSTriple.inner_modularConjugation`, `Group.GNSTriple.modularConjugation_commutant_ξ`,
  `Group.GNSTriple.modularConjugation_equivariantCommutant_apply`,
  `Group.GNSTriple.equivariantCommutant_eq_vonNeumannCenter`,
  `Group.GNSTriple.isGroupCharacter_iff_isFactor`, `Group.GNSTriple.isFactor_of_isGroupCharacter`,
  `Group.isFactor_gnsTriple_const_one`, `Group.midpointGroupTrace`,
  `Group.isGroupTrace_midpointGroupTrace`, `Group.not_isGroupCharacter_midpointGroupTrace`,
  `Group.not_isFactor_gnsTriple_midpointGroupTrace`,
  `ContRepresentation.exists_isUnitary_isFactor`,
  `ContRepresentation.exists_isUnitary_not_isFactor`.
-/

public section

open scoped ComplexOrder InnerProductSpace

namespace ContRepresentation

section Factor

variable {Γ E F : Type*} [Monoid Γ]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

lemma zero_mem_bicommutant (π : ContRepresentation ℂ Γ E) : (0 : E →L[ℂ] E) ∈ π.bicommutant := by
  rw [mem_bicommutant_iff]; intro A _; simp

lemma smul_id_mem_bicommutant (π : ContRepresentation ℂ Γ E) (c : ℂ) :
    c • ContinuousLinearMap.id ℂ E ∈ π.bicommutant := by
  rw [mem_bicommutant_iff]; intro A _; ext x; simp

lemma smul_id_mem_vonNeumannCenter (π : ContRepresentation ℂ Γ E) (c : ℂ) :
    c • ContinuousLinearMap.id ℂ E ∈ π.vonNeumannCenter :=
  mem_vonNeumannCenter_iff.mpr ⟨π.smul_id_mem_bicommutant c, π.smul_id_mem_commutant c⟩

/-- A continuous complex representation $\pi$ of $\Gamma$ on $E$ is a *factor representation* if
its von Neumann center $Z(\pi(\Gamma)'') = \pi(\Gamma)'' \cap \pi(\Gamma)'$ consists solely
of complex scalar multiples of the identity operator. -/
def IsFactor (π : ContRepresentation ℂ Γ E) : Prop :=
  π.vonNeumannCenter = Set.range fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ E

lemma isFactor_def (π : ContRepresentation ℂ Γ E) : π.IsFactor =
    (π.vonNeumannCenter = Set.range fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ E) := by rfl

@[simp, grind =]
lemma isFactor_iff (π : ContRepresentation ℂ Γ E) : π.IsFactor ↔
    π.vonNeumannCenter = Set.range fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ E := by rfl

/-- Elementwise characterization of `ContRepresentation.IsFactor`: every operator in the von Neumann
center $Z(\pi(\Gamma)'')$ is a complex scalar multiple of the identity operator. -/
lemma isFactor_iff_forall (π : ContRepresentation ℂ Γ E) :
    π.IsFactor ↔ ∀ A ∈ π.vonNeumannCenter, ∃ c : ℂ, A = c • ContinuousLinearMap.id ℂ E := by
  rw [isFactor_iff, Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hsub, _⟩ A hA ↦ ?_, fun h ↦ ⟨fun A hA ↦ ?_, ?_⟩⟩
  · rcases hsub hA with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rcases h A hA with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro _ ⟨c, rfl⟩; exact π.smul_id_mem_vonNeumannCenter c

private lemma conj_mem_commutant {π : ContRepresentation ℂ Γ E} {π' : ContRepresentation ℂ Γ F}
    (e : E ≃L[ℂ] F) (hπ : ∀ (γ : Γ) (x : E), e (π γ x) = π' γ (e x))
    {A : E →L[ℂ] E} (hA : A ∈ π.commutant) :
    e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap) ∈ π'.commutant := by
  rw [mem_commutant_iff_apply]; intro γ y
  have hsymm (z : F) : e.symm (π' γ z) = π γ (e.symm z) := e.injective (by simp [hπ])
  simp [hsymm, mem_commutant_iff_apply.mp hA γ, hπ]

private lemma conj_mem_vonNeumannCenter {π : ContRepresentation ℂ Γ E}
    {π' : ContRepresentation ℂ Γ F} (e : E ≃L[ℂ] F)
    (hπ : ∀ (γ : Γ) (x : E), e (π γ x) = π' γ (e x))
    {A : E →L[ℂ] E} (hA : A ∈ π.vonNeumannCenter) :
    e.toContinuousLinearMap.comp (A.comp e.symm.toContinuousLinearMap) ∈ π'.vonNeumannCenter := by
  have hsymm (γ : Γ) (z : F) : e.symm (π' γ z) = π γ (e.symm z) := e.injective (by simp [hπ])
  rcases mem_vonNeumannCenter_iff.mp hA with ⟨hbi, hcomm⟩
  refine mem_vonNeumannCenter_iff.mpr ⟨?_, conj_mem_commutant e hπ hcomm⟩
  rw [mem_bicommutant_iff]; intro B hB
  have hcommAB := mem_bicommutant_iff.mp hbi _ (conj_mem_commutant e.symm hsymm hB)
  ext y; simpa using congrArg e (DFunLike.congr_fun hcommAB (e.symm y))

/-- Invariance of `ContRepresentation.IsFactor` across intertwining continuous $\mathbb{C}$-linear
equivalences. -/
theorem isFactor_congr {π : ContRepresentation ℂ Γ E} {π' : ContRepresentation ℂ Γ F}
    (e : E ≃L[ℂ] F) (hπ : ∀ (γ : Γ) (x : E), e (π γ x) = π' γ (e x)) :
    π.IsFactor ↔ π'.IsFactor := by
  have hsymm (γ : Γ) (z : F) : e.symm (π' γ z) = π γ (e.symm z) := e.injective (by simp [hπ])
  simp only [isFactor_iff_forall]
  refine ⟨fun h B hB ↦ ?_, fun h A hA ↦ ?_⟩
  · obtain ⟨c, hc⟩ := h _ (conj_mem_vonNeumannCenter e.symm hsymm hB)
    refine ⟨c, ?_⟩; ext y; simpa using congrArg e (DFunLike.congr_fun hc (e.symm y))
  · obtain ⟨c, hc⟩ := h _ (conj_mem_vonNeumannCenter e hπ hA)
    refine ⟨c, ?_⟩; ext x; simpa using congrArg e.symm (DFunLike.congr_fun hc (e x))

end Factor

end ContRepresentation

namespace Group

namespace GNSTriple

section EquivariantRadonNikodym

variable {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ] {φ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Conjugating an operator $A \in \pi(\Gamma)'$ by the equivariant unitary $U_g$ keeps it inside
`T.π.commutant`. -/
lemma conj_equivariantUnitaryCLM_mem_commutant (T : GNSTriple φ H) (hinv : IsAutInvariant G φ)
    {A : H →L[ℂ] H} (hA : A ∈ T.π.commutant) (g : G) :
    (T.equivariantUnitaryCLM hinv g⁻¹).comp (A.comp (T.equivariantUnitaryCLM hinv g)) ∈
      T.π.commutant := by
  rw [ContRepresentation.mem_commutant_iff_apply]; intro γ x
  simp only [ContinuousLinearMap.comp_apply, equivariantUnitaryCLM_apply]
  rw [T.equivariantUnitary_π hinv g γ x, ContRepresentation.mem_commutant_iff_apply.mp hA (g • γ),
    T.equivariantUnitary_π hinv g⁻¹ (g • γ), inv_smul_smul]

/-- Conjugating $A \in \mathcal{B}(H)$ by $U_g$ shifts its commutant matrix coefficient along the
$G$-action: $\psi_{U_{g^{-1}} A U_g}(\gamma) = \psi_A(g \cdot \gamma)$. -/
lemma commutantMatrixCoeff_conj_equivariantUnitaryCLM (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ) (A : H →L[ℂ] H) (g : G) (γ : Γ) :
    T.commutantMatrixCoeff
      ((T.equivariantUnitaryCLM hinv g⁻¹).comp (A.comp (T.equivariantUnitaryCLM hinv g))) γ =
        T.commutantMatrixCoeff A (g • γ) := by
  rw [commutantMatrixCoeff_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    equivariantUnitaryCLM_apply, equivariantUnitaryCLM_apply, T.equivariantUnitary_π_ξ hinv g γ,
    T.equivariantUnitary_inv hinv g, ← LinearIsometryEquiv.inner_map_eq_flip,
    T.equivariantUnitary_ξ hinv g, commutantMatrixCoeff_apply]

/-- An operator $A \in \pi(\Gamma)'$ belongs to the equivariant commutant $\mathcal{M}_\varphi'$
if and only if its commutant matrix coefficient $\psi_A$ is $G$-invariant. -/
theorem mem_equivariantCommutant_iff_isAutInvariant (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ) {A : H →L[ℂ] H} (hA : A ∈ T.π.commutant) :
    A ∈ T.equivariantCommutant hinv ↔ IsAutInvariant G (T.commutantMatrixCoeff A) := by
  rw [mem_equivariantCommutant_iff, isAutInvariant_iff]
  refine ⟨fun ⟨_, hcomm⟩ g γ ↦ ?_, fun hψ ↦ ⟨hA, fun g ↦ ?_⟩⟩
  · rw [← T.commutantMatrixCoeff_conj_equivariantUnitaryCLM hinv A g γ]
    have hconj :
        (T.equivariantUnitaryCLM hinv g⁻¹).comp (A.comp (T.equivariantUnitaryCLM hinv g)) = A := by
      rw [hcomm g]; ext x; simp [equivariantUnitaryCLM_apply, T.equivariantUnitary_inv]
    rw [hconj]
  · have hconj :
        (T.equivariantUnitaryCLM hinv g⁻¹).comp (A.comp (T.equivariantUnitaryCLM hinv g)) = A :=
      T.commutantMatrixCoeff_injOn (T.conj_equivariantUnitaryCLM_mem_commutant hinv hA g) hA <|
        funext fun γ ↦ by rw [T.commutantMatrixCoeff_conj_equivariantUnitaryCLM hinv A g γ, hψ g γ]
    ext x
    simpa [equivariantUnitaryCLM_apply, T.equivariantUnitary_inv] using
      congrArg (T.equivariantUnitary hinv g) (DFunLike.congr_fun hconj x)

/-- For every operator $A \in \mathcal{M}_\varphi'$, its commutant matrix coefficient $\psi_A$
is $G$-invariant. -/
lemma isAutInvariant_commutantMatrixCoeff (T : GNSTriple φ H) (hinv : IsAutInvariant G φ)
    {A : H →L[ℂ] H} (hA : A ∈ T.equivariantCommutant hinv) :
    IsAutInvariant G (T.commutantMatrixCoeff A) :=
  (T.mem_equivariantCommutant_iff_isAutInvariant hinv (mem_equivariantCommutant_iff.mp hA).1).mp hA

/-- If $\psi$ is $G$-invariant, of positive type, and dominated by a $G$-invariant $\varphi$, then
its GNS Radon–Nikodym operator `T.radonNikodymOp hψ` belongs to `T.equivariantCommutant hinv`. -/
theorem radonNikodymOp_mem_equivariantCommutant (T : GNSTriple φ H) (hinv : IsAutInvariant G φ)
    {ψ : Γ → ℂ} (hψ : IsPositiveType ψ) (hdom : IsPositiveTypeDominated φ ψ)
    (hψ_inv : IsAutInvariant G ψ) : T.radonNikodymOp hψ ∈ T.equivariantCommutant hinv := by
  refine (T.mem_equivariantCommutant_iff_isAutInvariant hinv
    (T.radonNikodymOp_mem_commutant hψ hdom)).mpr ?_
  rwa [T.commutantMatrixCoeff_radonNikodymOp hψ hdom]

/-- **Equivariant GNS Radon–Nikodym bijection**: for any cyclic unitary group GNS triple $T$ for a
$G$-invariant function $\varphi : \Gamma \to \mathbb{C}$, the assignment $A \mapsto \psi_A$
restricts to a canonical bijection between $\{A \in \mathcal{M}_\varphi' \mid 0 \le A \le 1\}$
and the order interval of $G$-invariant functions of positive type dominated by $\varphi$. -/
noncomputable def equivariantCommutantIntervalEquivDominated (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ) :
    {A : H →L[ℂ] H // A ∈ T.equivariantCommutant hinv ∧ 0 ≤ A ∧ A ≤ 1} ≃
      {ψ : Γ → ℂ // IsPositiveType ψ ∧ IsPositiveTypeDominated φ ψ ∧ IsAutInvariant G ψ} where
  toFun A := ⟨T.commutantMatrixCoeff A.1,
    T.isPositiveType_commutantMatrixCoeff (mem_equivariantCommutant_iff.mp A.2.1).1 A.2.2.1,
    T.isDominated_commutantMatrixCoeff (mem_equivariantCommutant_iff.mp A.2.1).1 A.2.2.2,
    T.isAutInvariant_commutantMatrixCoeff hinv A.2.1⟩
  invFun ψ := ⟨T.radonNikodymOp ψ.2.1,
    T.radonNikodymOp_mem_equivariantCommutant hinv ψ.2.1 ψ.2.2.1 ψ.2.2.2,
    T.radonNikodymOp_nonneg ψ.2.1, T.radonNikodymOp_le_one ψ.2.1 ψ.2.2.1⟩
  left_inv A := by
    let hA_comm := (mem_equivariantCommutant_iff.mp A.2.1).1
    let hpos := T.isPositiveType_commutantMatrixCoeff hA_comm A.2.2.1
    let hdom := T.isDominated_commutantMatrixCoeff hA_comm A.2.2.2
    exact Subtype.ext <| T.commutantMatrixCoeff_injOn
      (T.radonNikodymOp_mem_commutant hpos hdom) hA_comm
      (T.commutantMatrixCoeff_radonNikodymOp hpos hdom)
  right_inv ψ := Subtype.ext (T.commutantMatrixCoeff_radonNikodymOp ψ.2.1 ψ.2.2.1)

@[simp, grind =]
lemma equivariantCommutantIntervalEquivDominated_apply (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ)
    (A : {A : H →L[ℂ] H // A ∈ T.equivariantCommutant hinv ∧ 0 ≤ A ∧ A ≤ 1}) :
    (T.equivariantCommutantIntervalEquivDominated hinv A).1 = T.commutantMatrixCoeff A.1 := by rfl

@[simp, grind =]
lemma equivariantCommutantIntervalEquivDominated_symm_apply (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ)
    (ψ : {ψ : Γ → ℂ // IsPositiveType ψ ∧ IsPositiveTypeDominated φ ψ ∧ IsAutInvariant G ψ}) :
    ((T.equivariantCommutantIntervalEquivDominated hinv).symm ψ).1 =
      T.radonNikodymOp ψ.2.1 := by rfl

/-- **Existence and uniqueness of the equivariant GNS Radon–Nikodym operator**: for every
$G$-invariant function $\psi : \Gamma \to \mathbb{C}$ of positive type dominated by a
$G$-invariant $\varphi$, there exists a unique operator $A \in \mathcal{M}_\varphi'$ satisfying
$0 \le A \le 1$ in the Loewner order and $\psi_A = \psi$. -/
theorem existsUnique_equivariantCommutant_of_dominated (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ)
    (hdom : IsPositiveTypeDominated φ ψ) (hψ_inv : IsAutInvariant G ψ) :
    ∃! A : H →L[ℂ] H,
      A ∈ T.equivariantCommutant hinv ∧ (0 ≤ A ∧ A ≤ 1) ∧ T.commutantMatrixCoeff A = ψ := by
  refine ⟨T.radonNikodymOp hψ,
    ⟨T.radonNikodymOp_mem_equivariantCommutant hinv hψ hdom hψ_inv,
      ⟨T.radonNikodymOp_nonneg hψ, T.radonNikodymOp_le_one hψ hdom⟩,
      T.commutantMatrixCoeff_radonNikodymOp hψ hdom⟩, fun A ⟨hA, _, hcoeff⟩ ↦ ?_⟩
  exact T.commutantMatrixCoeff_injOn (mem_equivariantCommutant_iff.mp hA).1
    (T.radonNikodymOp_mem_commutant hψ hdom)
    (hcoeff.trans (T.commutantMatrixCoeff_radonNikodymOp hψ hdom).symm)

end EquivariantRadonNikodym

section EquivariantCommutantCriterion

variable {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ] {φ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma rescale_selfAdjoint_mem_interval {S : H →L[ℂ] H} (hS : IsSelfAdjoint S) :
    let M : ℝ := ‖S‖ + 1
    let c : ℝ := (2 * M)⁻¹
    let A : H →L[ℂ] H := (c : ℂ) • (S + (M : ℂ) • (1 : H →L[ℂ] H))
    0 ≤ A ∧ A ≤ 1 := by
  intro M c A
  have hM_pos : 0 < M := by positivity
  have hc_nonneg : (0 : ℂ) ≤ (c : ℂ) := RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr (by linarith))
  have hsa_M : IsSelfAdjoint ((M : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  have h_re_abs (x : H) : |RCLike.re ⟪S x, x⟫_ℂ| ≤ ‖S‖ * ‖x‖ ^ 2 :=
    (RCLike.abs_re_le_norm _).trans <| (norm_inner_le_norm _ _).trans <| by
      simpa [sq, mul_assoc] using mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg x)
  have hMx (x : H) : RCLike.re ⟪((M : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ = M * ‖x‖ ^ 2 := by
    change RCLike.re ⟪(M : ℂ) • x, x⟫_ℂ = M * ‖x‖ ^ 2
    rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]; simp [sq]
  have hP₁ : (S + (M : ℂ) • (1 : H →L[ℂ] H)).IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hS.add hsa_M, fun x ↦ ?_⟩
    have hbd := (abs_le.mp (h_re_abs x)).1
    have hquad : (S + (M : ℂ) • (1 : H →L[ℂ] H)).reApplyInnerSelf x =
        RCLike.re ⟪S x, x⟫_ℂ + M * ‖x‖ ^ 2 := by
      change RCLike.re ⟪S x + ((M : ℂ) • (1 : H →L[ℂ] H)) x, x⟫_ℂ = _
      rw [inner_add_left, map_add, hMx]
    rw [hquad]; dsimp only [M]; nlinarith [sq_nonneg ‖x‖]
  have hP₂ : ((M : ℂ) • (1 : H →L[ℂ] H) - S).IsPositive := by
    refine ContinuousLinearMap.isPositive_def'.mpr ⟨hsa_M.sub hS, fun x ↦ ?_⟩
    have hbd := (abs_le.mp (h_re_abs x)).2
    have hquad : ((M : ℂ) • (1 : H →L[ℂ] H) - S).reApplyInnerSelf x =
        M * ‖x‖ ^ 2 - RCLike.re ⟪S x, x⟫_ℂ := by
      change RCLike.re ⟪((M : ℂ) • (1 : H →L[ℂ] H)) x - S x, x⟫_ℂ = _
      rw [inner_sub_left, map_sub, hMx]
    rw [hquad]; dsimp only [M]; nlinarith [sq_nonneg ‖x‖]
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr (hP₁.smul_of_nonneg hc_nonneg), ?_⟩
  rw [ContinuousLinearMap.le_def]
  have h_sub : (1 : H →L[ℂ] H) - A = (c : ℂ) • ((M : ℂ) • (1 : H →L[ℂ] H) - S) := by
    dsimp only [A]
    have hscalar : (1 : ℂ) - (c : ℂ) * (M : ℂ) = (c : ℂ) * (M : ℂ) := by
      have hreal : (1 : ℝ) - c * M = c * M := by
        dsimp only [c]; have hM_ne : M ≠ 0 := hM_pos.ne'; field_simp; ring
      exact_mod_cast hreal
    rw [smul_add, smul_sub, smul_smul]
    calc
      (1 : H →L[ℂ] H) - ((c : ℂ) • S + ((c : ℂ) * (M : ℂ)) • (1 : H →L[ℂ] H))
        = ((1 : ℂ) - (c : ℂ) * (M : ℂ)) • (1 : H →L[ℂ] H) - (c : ℂ) • S := by
          rw [sub_smul, one_smul, sub_add_eq_sub_sub, sub_right_comm]
      _ = ((c : ℂ) * (M : ℂ)) • (1 : H →L[ℂ] H) - (c : ℂ) • S := by rw [hscalar]
  rw [h_sub]; exact hP₂.smul_of_nonneg hc_nonneg

/-- Scalarity of `T.equivariantCommutant hinv` as a set equality versus elementwise existence of a
complex scalar multiple of the identity operator. -/
lemma equivariantCommutant_eq_range_iff_forall (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) :
    T.equivariantCommutant hinv = Set.range (fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ H) ↔
      ∀ A ∈ T.equivariantCommutant hinv, ∃ c : ℂ, A = c • ContinuousLinearMap.id ℂ H := by
  rw [Set.Subset.antisymm_iff]
  refine ⟨fun ⟨hsub, _⟩ A hA ↦ ?_, fun h ↦ ⟨fun A hA ↦ ?_, ?_⟩⟩
  · rcases hsub hA with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rcases h A hA with ⟨c, rfl⟩; exact ⟨c, rfl⟩
  · rintro _ ⟨c, rfl⟩; exact T.smul_id_mem_equivariantCommutant hinv c

/-- Elementwise equivariant commutant criterion for extremal $G$-invariant characters
$\varphi \in \mathrm{Char}(\Gamma, G)$. -/
theorem isInvariantCharacter_iff_forall_equivariantCommutant (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ) :
    IsInvariantCharacter G φ ↔
      ∀ A ∈ T.equivariantCommutant hinv, ∃ c : ℂ, A = c • ContinuousLinearMap.id ℂ H := by
  constructor
  · intro hchar
    have h_sa : ∀ S ∈ T.equivariantCommutant hinv, IsSelfAdjoint S →
        ∃ c : ℂ, S = c • ContinuousLinearMap.id ℂ H := by
      intro S hS hsa
      let M : ℝ := ‖S‖ + 1; let c : ℝ := (2 * M)⁻¹
      let A : H →L[ℂ] H := (c : ℂ) • (S + (M : ℂ) • (1 : H →L[ℂ] H))
      have hA_mem : A ∈ T.equivariantCommutant hinv := T.smul_mem_equivariantCommutant
        (T.add_mem_equivariantCommutant hS (T.smul_id_mem_equivariantCommutant hinv (M : ℂ))) _
      obtain ⟨hA0, hA1⟩ := rescale_selfAdjoint_mem_interval hsa
      have hA_comm : A ∈ T.π.commutant := (mem_equivariantCommutant_iff.mp hA_mem).1
      have hprop := hchar.eq_re_one_smul_of_dominated
        (T.isPositiveType_commutantMatrixCoeff hA_comm hA0)
        (T.isAutInvariant_commutantMatrixCoeff hinv hA_mem)
        (T.isDominated_commutantMatrixCoeff hA_comm hA1)
      set r : ℝ := (T.commutantMatrixCoeff A 1).re
      have hA_eq : A = (r : ℂ) • ContinuousLinearMap.id ℂ H :=
        T.commutantMatrixCoeff_injOn hA_comm (T.π.smul_id_mem_commutant (r : ℂ)) <| by
          rw [T.commutantMatrixCoeff_smul_id, hprop]; ext γ; simp [Complex.real_smul]
      have h2Mc : ((2 * M : ℝ) : ℂ) * (c : ℂ) = 1 := by
        have hM_pos : 0 < M := by positivity
        exact_mod_cast (mul_inv_cancel₀ (by positivity : 2 * M ≠ 0))
      have h2MA : ((2 * M : ℝ) : ℂ) • A = S + (M : ℂ) • ContinuousLinearMap.id ℂ H := by
        dsimp only [A]; rw [smul_smul, h2Mc, one_smul]; rfl
      exact ⟨((2 * M : ℝ) : ℂ) * (r : ℂ) - (M : ℂ), by
        rw [eq_sub_of_add_eq h2MA.symm, hA_eq, smul_smul, sub_smul]⟩
    intro B hB
    let B₁ : H →L[ℂ] H := ((2⁻¹ : ℝ) : ℂ) • (B + ContinuousLinearMap.adjoint B)
    let B₂ : H →L[ℂ] H := (-Complex.I * ((2⁻¹ : ℝ) : ℂ)) • (B - ContinuousLinearMap.adjoint B)
    have hB_adj : ContinuousLinearMap.adjoint B ∈ T.equivariantCommutant hinv :=
      T.adjoint_mem_equivariantCommutant hB
    have hB₁_sa : IsSelfAdjoint B₁ := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; dsimp only [B₁]
      rw [map_smulₛₗ, Complex.conj_ofReal, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
    have hB₂_sa : IsSelfAdjoint B₂ := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; dsimp only [B₂]
      rw [map_smulₛₗ, map_sub, ContinuousLinearMap.adjoint_adjoint]
      have hconj :
          starRingEnd ℂ (-Complex.I * ((2⁻¹ : ℝ) : ℂ)) = Complex.I * ((2⁻¹ : ℝ) : ℂ) := by
        rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
      rw [hconj, ← neg_sub B (ContinuousLinearMap.adjoint B), smul_neg, ← neg_smul, neg_mul]
    obtain ⟨c₁, hc₁⟩ := h_sa B₁
      (T.smul_mem_equivariantCommutant (T.add_mem_equivariantCommutant hB hB_adj) _) hB₁_sa
    obtain ⟨c₂, hc₂⟩ := h_sa B₂
      (T.smul_mem_equivariantCommutant (T.sub_mem_equivariantCommutant hB hB_adj) _) hB₂_sa
    have hB_decomp : B = B₁ + Complex.I • B₂ := by
      dsimp only [B₁, B₂]
      have hI : Complex.I * (-Complex.I * ((2⁻¹ : ℝ) : ℂ)) = ((2⁻¹ : ℝ) : ℂ) := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      have hhalf : ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) = 1 := by norm_num
      rw [smul_smul, hI, smul_add, smul_sub, add_add_sub_cancel, ← add_smul, hhalf, one_smul]
    exact ⟨c₁ + Complex.I * c₂, by rw [hB_decomp, hc₁, hc₂, smul_smul, add_smul]⟩
  · intro hscal
    rw [isInvariantCharacter_iff_dominated_proportional]
    refine ⟨(isInvariantTrace_iff G φ).mpr ⟨T.isPositiveType, T.map_one, hinv⟩,
      fun ψ hψ hψ_inv hdom ↦ ?_⟩
    obtain ⟨c, hc⟩ := hscal (T.radonNikodymOp hψ)
      (T.radonNikodymOp_mem_equivariantCommutant hinv hψ hdom hψ_inv)
    have hψ_eq : ψ = c • φ := by
      rw [← T.commutantMatrixCoeff_radonNikodymOp hψ hdom, hc, T.commutantMatrixCoeff_smul_id]
    have hc_val : c = ((ψ 1).re : ℂ) := by
      have h1 := congrFun hψ_eq 1
      rwa [Pi.smul_apply, T.map_one, smul_eq_mul, mul_one, ← hψ.coe_re_one, eq_comm] at h1
    nth_rw 1 [hψ_eq]; rw [hc_val]; ext γ; simp [Complex.real_smul]

/-- **Equivariant commutant criterion for characters**: for any cyclic unitary group GNS triple $T$
for a $G$-invariant function $\varphi : \Gamma \to \mathbb{C}$, one has
$\varphi \in \mathrm{Char}(\Gamma, G)$ if and only if
$\mathcal{M}_\varphi' = \mathbb{C} \cdot I_H$. -/
theorem isInvariantCharacter_iff_equivariantCommutant_eq_range (T : GNSTriple φ H)
    (hinv : IsAutInvariant G φ) :
    IsInvariantCharacter G φ ↔
      T.equivariantCommutant hinv = Set.range fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ H := by
  rw [T.equivariantCommutant_eq_range_iff_forall hinv,
    T.isInvariantCharacter_iff_forall_equivariantCommutant hinv]

/-- Any $G$-fixed central element $z \in Z(\Gamma)$ acts via $\pi(z)$ inside the equivariant
commutant $\mathcal{M}_\varphi'$. -/
lemma π_mem_equivariantCommutant_of_mem_center (T : GNSTriple φ H) (hinv : IsAutInvariant G φ)
    {z : Γ} (hz : z ∈ Subgroup.center Γ) (hfix : ∀ g : G, g • z = z) :
    T.π z ∈ T.equivariantCommutant hinv := by
  rw [mem_equivariantCommutant_iff]
  refine ⟨ContRepresentation.mem_commutant_iff_apply.mpr fun γ x ↦ ?_, fun g ↦ ?_⟩
  · rw [← T.π_mul_apply, ← T.π_mul_apply, Subgroup.mem_center_iff.mp hz γ]
  · ext x; simp [equivariantUnitaryCLM_apply, T.equivariantUnitary_π, hfix g]

/-- If $\varphi \in \mathrm{Char}(\Gamma, G)$ and $z \in Z(\Gamma)$ is fixed by $G$, then
$\pi(z) = \varphi(z) \cdot I_H$ in any cyclic unitary group GNS triple $T$ for $\varphi$. -/
theorem π_eq_smul_id_of_mem_center (T : GNSTriple φ H) (hφ : IsInvariantCharacter G φ)
    {z : Γ} (hz : z ∈ Subgroup.center Γ) (hfix : ∀ g : G, g • z = z) :
    T.π z = φ z • ContinuousLinearMap.id ℂ H := by
  obtain ⟨c, hc⟩ := (T.isInvariantCharacter_iff_forall_equivariantCommutant
    hφ.isInvariantTrace.autInvariant).mp hφ (T.π z)
    (T.π_mem_equivariantCommutant_of_mem_center hφ.isInvariantTrace.autInvariant hz hfix)
  have hc_eq : c = φ z := by
    have hinner := T.inner_π_ξ z
    have happly : T.π z T.ξ = c • T.ξ := by simpa using DFunLike.congr_fun hc T.ξ
    rwa [happly, inner_smul_right, T.inner_ξ_self, mul_one] at hinner
  rwa [hc_eq] at hc

/-- If $\varphi \in \mathrm{Char}(\Gamma)$ and $z \in Z(\Gamma)$, then
$\pi(z) = \varphi(z) \cdot I_H$ in any cyclic unitary group GNS triple $T$ for $\varphi$. -/
theorem π_eq_smul_id_of_isGroupCharacter_of_mem_center (T : GNSTriple φ H)
    (hφ : IsGroupCharacter φ) {z : Γ} (hz : z ∈ Subgroup.center Γ) :
    T.π z = φ z • ContinuousLinearMap.id ℂ H :=
  T.π_eq_smul_id_of_mem_center ((isGroupCharacter_iff φ).mp hφ) hz fun g ↦ by
    rw [ConjAct.smul_def, Subgroup.mem_center_iff.mp hz (ConjAct.ofConjAct g), mul_assoc,
      mul_inv_cancel, mul_one]

end EquivariantCommutantCriterion

section TracialStateAndFactorCenter

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Normalization $\omega_\xi(1) = 1$ of the GNS vector state at $\xi$. -/
lemma innerPositiveLinearMap_ξ_one (T : GNSTriple φ H) :
    ContinuousLinearMap.innerPositiveLinearMap ℂ T.ξ 1 = 1 := by
  rw [ContinuousLinearMap.innerPositiveLinearMap_one, T.norm_ξ_eq_one]; norm_num

/-- Evaluating the GNS vector state $\omega_\xi$ at $S^\dagger S$ yields $\|S\xi\|^2$. -/
lemma innerPositiveLinearMap_ξ_adjoint_comp_self (T : GNSTriple φ H) (S : H →L[ℂ] H) :
    ContinuousLinearMap.innerPositiveLinearMap ℂ T.ξ
      ((ContinuousLinearMap.adjoint S).comp S) = ((‖S T.ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.innerPositiveLinearMap_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; norm_cast

/-- When $\varphi \in \mathrm{Tr}(\Gamma)$, the GNS vector state $\omega_\xi$ is tracial on
$\pi(\Gamma)$: $\omega_\xi(\pi(\alpha)\pi(\beta)) =
\omega_\xi(\pi(\beta)\pi(\alpha))$. -/
theorem innerPositiveLinearMap_ξ_π_comp_comm (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (α β : Γ) :
    ContinuousLinearMap.innerPositiveLinearMap ℂ T.ξ ((T.π α).comp (T.π β)) =
      ContinuousLinearMap.innerPositiveLinearMap ℂ T.ξ ((T.π β).comp (T.π α)) := by
  simp only [ContinuousLinearMap.innerPositiveLinearMap_apply, ContinuousLinearMap.comp_apply,
    ← T.π_mul_apply, T.inner_π_ξ]
  exact hφ.map_mul_comm α β

/-- Right-translation unitary operator $\rho(\gamma) = \pi(\gamma^{-1}) U_\gamma \in
\pi(\Gamma)'$ associated to a cyclic unitary group GNS triple $T$ for a group trace $\varphi \in
\mathrm{Tr}(\Gamma)$. -/
noncomputable def rightTranslation (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ : Γ) : H →L[ℂ] H :=
  (T.π γ⁻¹).comp (T.equivariantUnitaryCLM hφ.autInvariant (ConjAct.toConjAct γ))

lemma rightTranslation_def (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ : Γ) :
    T.rightTranslation hφ γ =
      (T.π γ⁻¹).comp (T.equivariantUnitaryCLM hφ.autInvariant (ConjAct.toConjAct γ)) := by rfl

/-- Pointwise evaluation of `Group.GNSTriple.rightTranslation`. -/
lemma rightTranslation_apply (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ : Γ) (x : H) :
    T.rightTranslation hφ γ x =
      T.π γ⁻¹ (T.equivariantUnitary hφ.autInvariant (ConjAct.toConjAct γ) x) := by rfl

@[simp, grind =]
lemma rightTranslation_π_ξ (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ α : Γ) :
    T.rightTranslation hφ γ (T.π α T.ξ) = T.π (α * γ⁻¹) T.ξ := by
  rw [rightTranslation_apply, T.equivariantUnitary_π_ξ, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, ← T.π_mul_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]

@[simp, grind =]
lemma rightTranslation_ξ (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ : Γ) :
    T.rightTranslation hφ γ T.ξ = T.π γ⁻¹ T.ξ := by
  rw [rightTranslation_apply, T.equivariantUnitary_ξ]

/-- For every $\gamma \in \Gamma$, `T.rightTranslation hφ γ` belongs to `T.π.commutant`. -/
lemma rightTranslation_mem_commutant (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ : Γ) :
    T.rightTranslation hφ γ ∈ T.π.commutant := by
  rw [ContRepresentation.mem_commutant_iff_apply]; intro β x
  rw [rightTranslation_apply, rightTranslation_apply, T.equivariantUnitary_π, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, ← T.π_mul_apply, ← T.π_mul_apply]
  have hgrp : γ⁻¹ * (γ * β * γ⁻¹) = β * γ⁻¹ := by group
  rw [hgrp]

/-- Reconstructing the conjugation unitary $U_\gamma$ as $\pi(\gamma)\rho(\gamma)$. -/
lemma π_comp_rightTranslation (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ : Γ) :
    (T.π γ).comp (T.rightTranslation hφ γ) =
      T.equivariantUnitaryCLM hφ.autInvariant (ConjAct.toConjAct γ) := by
  ext x; simp [rightTranslation_apply]

/-- When $\varphi \in \mathrm{Tr}(\Gamma)$, the cyclic vector $\xi$ is separating for the
bicommutant `T.π.bicommutant`: two operators in $\pi(\Gamma)''$ agreeing at $\xi$ are equal. -/
lemma ext_of_mem_bicommutant (T : GNSTriple φ H) (hφ : IsGroupTrace φ) {S₁ S₂ : H →L[ℂ] H}
    (hS₁ : S₁ ∈ T.π.bicommutant) (hS₂ : S₂ ∈ T.π.bicommutant) (hξ : S₁ T.ξ = S₂ T.ξ) :
    S₁ = S₂ := by
  refine T.ext_of_cyclic fun γ ↦ ?_
  have hρ := T.rightTranslation_mem_commutant hφ γ⁻¹
  have hγ : T.π γ T.ξ = T.rightTranslation hφ γ⁻¹ T.ξ := by rw [T.rightTranslation_ξ, inv_inv]
  have h1 := DFunLike.congr_fun (ContRepresentation.mem_bicommutant_iff.mp hS₁ _ hρ) T.ξ
  have h2 := DFunLike.congr_fun (ContRepresentation.mem_bicommutant_iff.mp hS₂ _ hρ) T.ξ
  simp only [ContinuousLinearMap.comp_apply] at h1 h2; rw [hγ, h1, hξ, ← h2]

/-- **Faithfulness of the GNS vector state $\omega_\xi$ on $\pi(\Gamma)''$**: when $\varphi \in
\mathrm{Tr}(\Gamma)$, an operator $S \in \pi(\Gamma)''$ satisfies $\omega_\xi(S^\dagger S) =
0$ if and only if $S = 0$. -/
theorem innerPositiveLinearMap_ξ_adjoint_comp_self_eq_zero_iff (T : GNSTriple φ H)
    (hφ : IsGroupTrace φ) {S : H →L[ℂ] H} (hS : S ∈ T.π.bicommutant) :
    ContinuousLinearMap.innerPositiveLinearMap ℂ T.ξ
      ((ContinuousLinearMap.adjoint S).comp S) = 0 ↔ S = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [T.innerPositiveLinearMap_ξ_adjoint_comp_self] at h0
  have hsq : ‖S T.ξ‖ ^ 2 = 0 := by exact_mod_cast h0
  exact T.ext_of_mem_bicommutant hφ hS T.π.zero_mem_bicommutant
    (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- For any $\varphi \in \mathrm{Tr}(\Gamma)$, the von Neumann center $Z(\pi(\Gamma)'')$ is
contained in the conjugation-equivariant commutant $\mathcal{M}_\varphi'$. -/
lemma vonNeumannCenter_subset_equivariantCommutant (T : GNSTriple φ H) (hφ : IsGroupTrace φ) :
    T.π.vonNeumannCenter ⊆ T.equivariantCommutant hφ.autInvariant := by
  intro A hA
  rcases ContRepresentation.mem_vonNeumannCenter_iff.mp hA with ⟨hbi, hcomm⟩
  refine mem_equivariantCommutant_iff.mpr ⟨hcomm, fun g ↦ ?_⟩
  let γ : Γ := ConjAct.ofConjAct g
  have hg : g = ConjAct.toConjAct γ := rfl
  rw [hg, ← T.π_comp_rightTranslation hφ γ, ← ContinuousLinearMap.comp_assoc,
    ContRepresentation.mem_commutant_iff.mp hcomm γ, ContinuousLinearMap.comp_assoc,
    ContRepresentation.mem_bicommutant_iff.mp hbi _ (T.rightTranslation_mem_commutant hφ γ),
    ← ContinuousLinearMap.comp_assoc]

variable (Γ) in
private noncomputable def finsuppStarInv : (Γ →₀ ℂ) ≃ₛₗ[starRingEnd ℂ] (Γ →₀ ℂ) where
  toFun c := Finsupp.equivCongrLeft (Equiv.inv Γ) (c.mapRange (starRingEnd ℂ) (map_zero _))
  invFun c := Finsupp.equivCongrLeft (Equiv.inv Γ) (c.mapRange (starRingEnd ℂ) (map_zero _))
  left_inv c := by ext γ; simp
  right_inv c := by ext γ; simp
  map_add' x y := by ext γ; simp
  map_smul' a x := by ext γ; simp

private lemma finsuppStarInv_single (γ : Γ) (a : ℂ) :
    finsuppStarInv Γ (Finsupp.single γ a) = Finsupp.single γ⁻¹ (starRingEnd ℂ a) := by
  ext β; simp only [finsuppStarInv, LinearEquiv.coe_mk, Finsupp.equivCongrLeft_apply]
  by_cases h : γ = β⁻¹
  · subst h; simp
  · simp [show γ⁻¹ ≠ β from fun h_eq ↦ h (by rw [← h_eq, inv_inv])]

private lemma inner_orbitLinearCombination_finsuppStarInv (T : GNSTriple φ H)
    (hφ : IsGroupTrace φ) (c d : Γ →₀ ℂ) :
    ⟪T.π.orbitLinearCombination T.ξ (finsuppStarInv Γ c),
      T.π.orbitLinearCombination T.ξ (finsuppStarInv Γ d)⟫_ℂ =
        ⟪T.π.orbitLinearCombination T.ξ d, T.π.orbitLinearCombination T.ξ c⟫_ℂ := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, inner_add_left, inner_add_right, hx, hy]
  | single α a =>
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => simp only [map_add, inner_add_right, inner_add_left, hu, hv]
    | single β b =>
      simp only [finsuppStarInv_single, ContRepresentation.orbitLinearCombination_single,
        inner_smul_left, inner_smul_right, RingHomCompTriple.comp_apply, RingHom.id_apply,
        T.inner_π_ξ_π_ξ, inv_inv]
      rw [hφ.map_mul_comm α β⁻¹]; ring

private lemma norm_orbitLinearCombination_finsuppStarInv (T : GNSTriple φ H)
    (hφ : IsGroupTrace φ) (c : Γ →₀ ℂ) :
    ‖T.π.orbitLinearCombination T.ξ (finsuppStarInv Γ c)‖ =
      ‖T.π.orbitLinearCombination T.ξ c‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    T.inner_orbitLinearCombination_finsuppStarInv hφ c c]

/-- **Tomita modular conjugation $J_\varphi$**: for a cyclic unitary group GNS triple $T$ of a
group trace $\varphi \in \mathrm{Tr}(\Gamma)$, the unique conjugate-linear isometric equivalence
$J_\varphi : H \simeq_{\overline{\mathbb{C}}} H$ mapping $\pi(\gamma)\xi \mapsto
\pi(\gamma^{-1})\xi$ for all $\gamma \in \Gamma$. -/
noncomputable def modularConjugation (T : GNSTriple φ H) (hφ : IsGroupTrace φ) :
    H ≃ₛₗᵢ[starRingEnd ℂ] H :=
  (finsuppStarInv Γ).extendOfIsometry
    (T.π.orbitLinearCombination T.ξ) (T.π.orbitLinearCombination T.ξ)
    T.denseRange_orbitLinearCombination T.denseRange_orbitLinearCombination
    (T.norm_orbitLinearCombination_finsuppStarInv hφ)

@[simp, grind =]
lemma modularConjugation_π_ξ (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (γ : Γ) :
    T.modularConjugation hφ (T.π γ T.ξ) = T.π γ⁻¹ T.ξ := by
  simpa [modularConjugation, finsuppStarInv_single] using
    LinearEquiv.extendOfIsometry_eq (finsuppStarInv Γ)
      (T.π.orbitLinearCombination T.ξ) (T.π.orbitLinearCombination T.ξ)
      T.denseRange_orbitLinearCombination T.denseRange_orbitLinearCombination
      (T.norm_orbitLinearCombination_finsuppStarInv hφ) (Finsupp.single γ 1)

@[simp, grind =]
lemma modularConjugation_ξ (T : GNSTriple φ H) (hφ : IsGroupTrace φ) :
    T.modularConjugation hφ T.ξ = T.ξ := by
  simpa [T.π_one_apply] using T.modularConjugation_π_ξ hφ 1

/-- Antiunitarity of `Group.GNSTriple.modularConjugation`:
$\langle J_\varphi x, J_\varphi y \rangle_{\mathbb{C}} = \langle y, x \rangle_{\mathbb{C}}$. -/
lemma inner_modularConjugation (T : GNSTriple φ H) (hφ : IsGroupTrace φ) (x y : H) :
    ⟪T.modularConjugation hφ x, T.modularConjugation hφ y⟫_ℂ = ⟪y, x⟫_ℂ := by
  let J := T.modularConjugation hφ
  have h1 : ‖J x + J y‖ = ‖y + x‖ := by rw [← map_add, J.norm_map, add_comm]
  have h2 : ‖J x - J y‖ = ‖y - x‖ := by rw [← map_sub, J.norm_map, norm_sub_rev]
  have hI_pos : Complex.I • J y = J ((-Complex.I) • y) := by
    rw [map_smulₛₗ, map_neg, Complex.conj_I, neg_neg]
  have h3 : ‖J x - Complex.I • J y‖ = ‖y - Complex.I • x‖ := by
    rw [hI_pos, ← map_sub, J.norm_map, neg_smul, sub_neg_eq_add]
    have h_eq : x + Complex.I • y = Complex.I • (y - Complex.I • x) := by
      rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    rw [h_eq, norm_smul, Complex.norm_I, one_mul]
  have h4 : ‖J x + Complex.I • J y‖ = ‖y + Complex.I • x‖ := by
    rw [hI_pos, ← map_add, J.norm_map]
    have h_eq : x + (-Complex.I) • y = (-Complex.I) • (y + Complex.I • x) := by
      rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, add_comm]
    rw [h_eq, norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [inner_eq_sum_norm_sq_div_four (J x) (J y), inner_eq_sum_norm_sq_div_four y x]
  simp only [RCLike.I_to_complex, h1, h2, h3, h4]

@[simp, grind =]
lemma modularConjugation_apply_modularConjugation (T : GNSTriple φ H) (hφ : IsGroupTrace φ)
    (x : H) : T.modularConjugation hφ (T.modularConjugation hφ x) = x := by
  refine T.eq_of_inner_π_ξ_eq fun β ↦ ?_
  have hβ : T.π β T.ξ = T.modularConjugation hφ (T.π β⁻¹ T.ξ) := by
    rw [T.modularConjugation_π_ξ hφ β⁻¹, inv_inv]
  rw [hβ, T.inner_modularConjugation hφ, ← T.modularConjugation_π_ξ hφ β,
    T.inner_modularConjugation hφ]; simp [T.modularConjugation_π_ξ]

@[simp, grind =]
lemma modularConjugation_symm (T : GNSTriple φ H) (hφ : IsGroupTrace φ) :
    (T.modularConjugation hφ).symm = T.modularConjugation hφ :=
  LinearIsometryEquiv.ext fun x ↦ (T.modularConjugation hφ).symm_apply_eq.mpr
    (T.modularConjugation_apply_modularConjugation hφ x).symm

/-- Uniqueness of `Group.GNSTriple.modularConjugation` from its action on the $\pi(\Gamma)$-orbit
of $\xi$. -/
lemma modularConjugation_unique (T : GNSTriple φ H) (hφ : IsGroupTrace φ)
    (J : H ≃ₛₗᵢ[starRingEnd ℂ] H) (hJ : ∀ γ : Γ, J (T.π γ T.ξ) = T.π γ⁻¹ T.ξ) :
    J = T.modularConjugation hφ := by
  have h := T.ext_of_cyclic_semilinear (S₁ := J.toLinearIsometry.toContinuousLinearMap)
    (S₂ := (T.modularConjugation hφ).toLinearIsometry.toContinuousLinearMap)
    fun γ ↦ by dsimp; rw [hJ γ, T.modularConjugation_π_ξ]
  ext x; exact DFunLike.congr_fun h x

/-- `Group.GNSTriple.modularConjugation` commutes with the conjugation unitaries $U_g$ for all
$g \in \mathrm{ConjAct}\,\Gamma$. -/
lemma modularConjugation_equivariantUnitary (T : GNSTriple φ H) (hφ : IsGroupTrace φ)
    (g : ConjAct Γ) (x : H) :
    T.modularConjugation hφ (T.equivariantUnitary hφ.autInvariant g x) =
      T.equivariantUnitary hφ.autInvariant g (T.modularConjugation hφ x) := by
  refine T.eq_of_inner_π_ξ_eq fun β ↦ ?_
  have hβ : T.π β T.ξ = T.modularConjugation hφ (T.π β⁻¹ T.ξ) := by
    rw [T.modularConjugation_π_ξ hφ β⁻¹, inv_inv]
  let U := T.equivariantUnitary hφ.autInvariant g
  have hU_flip : ⟪T.π β⁻¹ T.ξ, U x⟫_ℂ = ⟪T.π (g⁻¹ • β)⁻¹ T.ξ, x⟫_ℂ :=
    (U.symm.inner_map_eq_flip _ _).symm.trans <| by
      rw [← T.equivariantUnitary_inv, T.equivariantUnitary_π_ξ, smul_inv']
  rw [hβ, T.inner_modularConjugation hφ, ← hβ, hU_flip,
    ← T.modularConjugation_π_ξ hφ (g⁻¹ • β), ← T.modularConjugation_apply_modularConjugation hφ x,
    T.inner_modularConjugation hφ, T.modularConjugation_apply_modularConjugation,
    ← T.equivariantUnitary_π_ξ hφ.autInvariant g⁻¹ β, T.equivariantUnitary_inv hφ.autInvariant g]
  exact (U.inner_map_eq_flip _ _).symm

/-- For every operator $A \in \pi(\Gamma)'$, `T.modularConjugation hφ` maps $A\xi$ to
$A^\dagger \xi$. -/
theorem modularConjugation_commutant_ξ (T : GNSTriple φ H) (hφ : IsGroupTrace φ)
    {A : H →L[ℂ] H} (hA : A ∈ T.π.commutant) :
    T.modularConjugation hφ (A T.ξ) = ContinuousLinearMap.adjoint A T.ξ := by
  refine T.eq_of_inner_π_ξ_eq fun γ ↦ ?_
  have hγ : T.π γ T.ξ = T.modularConjugation hφ (T.π γ⁻¹ T.ξ) := by
    rw [T.modularConjugation_π_ξ hφ γ⁻¹, inv_inv]
  rw [hγ, T.inner_modularConjugation hφ, ← hγ, T.inner_π_left, inv_inv,
    ← ContRepresentation.mem_commutant_iff_apply.mp hA γ T.ξ,
    ContinuousLinearMap.adjoint_inner_left]

/-- For every operator $S \in \mathcal{M}_\varphi'$, `T.modularConjugation hφ` intertwines $S$
with $S^\dagger$: $J_\varphi(Sx) = S^\dagger(J_\varphi x)$ for all $x \in H$. -/
theorem modularConjugation_equivariantCommutant_apply (T : GNSTriple φ H) (hφ : IsGroupTrace φ)
    {S : H →L[ℂ] H} (hS : S ∈ T.equivariantCommutant hφ.autInvariant) (x : H) :
    T.modularConjugation hφ (S x) =
      ContinuousLinearMap.adjoint S (T.modularConjugation hφ x) := by
  have hS_comm : S ∈ T.π.commutant := (mem_equivariantCommutant_iff.mp hS).1
  have hS_adj_comm : ContinuousLinearMap.adjoint S ∈ T.π.commutant :=
    T.isUnitary.adjoint_mem_commutant hS_comm
  have hψ_tr : ∀ α β : Γ, T.commutantMatrixCoeff S (α * β) = T.commutantMatrixCoeff S (β * α) :=
    isAutInvariant_conjAct_iff.mp (T.isAutInvariant_commutantMatrixCoeff hφ.autInvariant hS)
  have h_orb (γ : Γ) :
      T.modularConjugation hφ (S (T.π γ T.ξ)) = ContinuousLinearMap.adjoint S (T.π γ⁻¹ T.ξ) := by
    refine T.eq_of_inner_π_ξ_eq fun β ↦ ?_
    have hβ : T.π β T.ξ = T.modularConjugation hφ (T.π β⁻¹ T.ξ) := by
      rw [T.modularConjugation_π_ξ hφ β⁻¹, inv_inv]
    have hlhs : ⟪T.modularConjugation hφ (S (T.π γ T.ξ)), T.π β T.ξ⟫_ℂ =
        T.commutantMatrixCoeff S (β * γ) := by
      rw [hβ, T.inner_modularConjugation hφ, T.inner_π_left, inv_inv,
        ← ContRepresentation.mem_commutant_iff_apply.mp hS_comm β, ← T.π_mul_apply,
        ← commutantMatrixCoeff_apply]
    have hrhs : ⟪ContinuousLinearMap.adjoint S (T.π γ⁻¹ T.ξ), T.π β T.ξ⟫_ℂ =
        T.commutantMatrixCoeff S (γ * β) := by
      rw [ContRepresentation.mem_commutant_iff_apply.mp hS_adj_comm γ⁻¹ T.ξ, T.inner_π_left,
        inv_inv, ← T.π_mul_apply, ContinuousLinearMap.adjoint_inner_left,
        ← commutantMatrixCoeff_apply]
    rw [hlhs, hrhs, hψ_tr β γ]
  refine T.eq_of_inner_π_ξ_eq fun β ↦ ?_
  have hβ : T.π β T.ξ = T.modularConjugation hφ (T.π β⁻¹ T.ξ) := by
    rw [T.modularConjugation_π_ξ hφ β⁻¹, inv_inv]
  rw [hβ, T.inner_modularConjugation hφ, ← hβ, ← ContinuousLinearMap.adjoint_inner_left S,
    ← h_orb β, ContinuousLinearMap.adjoint_inner_left S]
  nth_rw 1 [← T.modularConjugation_apply_modularConjugation hφ x]
  rw [T.inner_modularConjugation hφ]

/-- **Von Neumann center identity for group traces**: for any cyclic unitary group GNS triple $T$
of a group trace $\varphi \in \mathrm{Tr}(\Gamma)$, the conjugation-equivariant commutant
$\mathcal{M}_\varphi'$ coincides with the von Neumann center $Z(\pi(\Gamma)'')$. -/
theorem equivariantCommutant_eq_vonNeumannCenter (T : GNSTriple φ H) (hφ : IsGroupTrace φ) :
    T.equivariantCommutant hφ.autInvariant = T.π.vonNeumannCenter := by
  refine Set.Subset.antisymm (fun S hS ↦ ?_) (T.vonNeumannCenter_subset_equivariantCommutant hφ)
  have hS_comm : S ∈ T.π.commutant := (mem_equivariantCommutant_iff.mp hS).1
  refine ContRepresentation.mem_vonNeumannCenter_iff.mpr ⟨?_, hS_comm⟩
  rw [ContRepresentation.mem_bicommutant_iff]; intro A hA
  have hSA_comm : S.comp A ∈ T.π.commutant := ContRepresentation.comp_mem_commutant hS_comm hA
  have hAS_comm : A.comp S ∈ T.π.commutant := ContRepresentation.comp_mem_commutant hA hS_comm
  have h_adj_ξ : ContinuousLinearMap.adjoint (S.comp A) T.ξ =
      ContinuousLinearMap.adjoint (A.comp S) T.ξ := by
    rw [← T.modularConjugation_commutant_ξ hφ hSA_comm, ContinuousLinearMap.comp_apply,
      T.modularConjugation_equivariantCommutant_apply hφ hS (A T.ξ),
      T.modularConjugation_commutant_ξ hφ hA, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply]
  have h_adj_eq := T.ext_of_mem_commutant (T.isUnitary.adjoint_mem_commutant hSA_comm)
    (T.isUnitary.adjoint_mem_commutant hAS_comm) h_adj_ξ
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    congrArg ContinuousLinearMap.adjoint h_adj_eq

/-- **Factor representation criterion for Thoma group characters**: for any cyclic unitary group
GNS triple $T = (\pi, \xi)$ of a group trace $\varphi \in \mathrm{Tr}(\Gamma)$, one has
$\varphi \in \mathrm{Char}(\Gamma)$ if and only if $\pi$ is a factor representation. -/
theorem isGroupCharacter_iff_isFactor (T : GNSTriple φ H) (hφ : IsGroupTrace φ) :
    IsGroupCharacter φ ↔ T.π.IsFactor := by
  rw [isGroupCharacter_iff,
    T.isInvariantCharacter_iff_equivariantCommutant_eq_range hφ.autInvariant,
    T.equivariantCommutant_eq_vonNeumannCenter hφ, ContRepresentation.isFactor_iff]

/-- In any cyclic unitary group GNS triple $T = (\pi, \xi)$ of a Thoma group character
$\varphi \in \mathrm{Char}(\Gamma)$, the representation $\pi$ is a factor representation. -/
theorem isFactor_of_isGroupCharacter (T : GNSTriple φ H) (hφ : IsGroupCharacter φ) :
    T.π.IsFactor := (T.isGroupCharacter_iff_isFactor hφ.isGroupTrace).mp hφ

end TracialStateAndFactorCenter

end GNSTriple

section CenterUnimodularity

/-- Every $G$-fixed central element $z \in Z(\Gamma)$ satisfies $\|\varphi(z)\| = 1$ for every
extremal $G$-invariant character $\varphi \in \mathrm{Char}(\Gamma, G)$. -/
theorem IsInvariantCharacter.norm_eq_one_of_mem_center {Γ G : Type*} [Group Γ] [Group G]
    [MulDistribMulAction G Γ] {φ : Γ → ℂ} (hφ : IsInvariantCharacter G φ)
    {z : Γ} (hz : z ∈ Subgroup.center Γ) (hfix : ∀ g : G, g • z = z) : ‖φ z‖ = 1 := by
  let T := hφ.isInvariantTrace.isPositiveType.gnsTriple hφ.isInvariantTrace.map_one
  have h_apply : T.π z T.ξ = φ z • T.ξ := by
    simpa using DFunLike.congr_fun (T.π_eq_smul_id_of_mem_center hφ hz hfix) T.ξ
  have hnorm : ‖T.π z T.ξ‖ = 1 := by
    rw [(ContRepresentation.isUnitary_iff_norm_map T.π).mp T.isUnitary z T.ξ, T.norm_ξ_eq_one]
  rwa [h_apply, norm_smul, T.norm_ξ_eq_one, mul_one] at hnorm

/-- Every central element $z \in Z(\Gamma)$ satisfies $\|\varphi(z)\| = 1$ for every Thoma group
character $\varphi \in \mathrm{Char}(\Gamma)$. -/
theorem IsGroupCharacter.norm_eq_one_of_mem_center {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
    (hφ : IsGroupCharacter φ) {z : Γ} (hz : z ∈ Subgroup.center Γ) : ‖φ z‖ = 1 :=
  ((isGroupCharacter_iff φ).mp hφ).norm_eq_one_of_mem_center hz fun g ↦ by
    rw [ConjAct.smul_def, Subgroup.mem_center_iff.mp hz (ConjAct.ofConjAct g), mul_assoc,
      mul_inv_cancel, mul_one]

end CenterUnimodularity

section FactorWitnesses

universe u

/-- On any group $\Gamma$, the canonical GNS unitary representation of the trivial character $1$ is
a factor representation. -/
theorem isFactor_gnsTriple_const_one (Γ : Type u) [Group Γ] :
    ((IsPositiveType.const_one (Γ := Γ)).gnsTriple rfl).π.IsFactor :=
  ((IsPositiveType.const_one (Γ := Γ)).gnsTriple rfl).isFactor_of_isGroupCharacter
    isGroupCharacter_const_one

/-- The midpoint group trace $\frac{1}{2}(1 + \delta_1) : \Gamma \to \mathbb{C}$ averaging the
trivial character $1$ and the Dirac indicator $\delta_1$. -/
noncomputable def midpointGroupTrace (Γ : Type*) [Group Γ] : Γ → ℂ :=
  (2⁻¹ : ℝ) • (fun _ : Γ ↦ (1 : ℂ)) + (2⁻¹ : ℝ) • (diracIndicator Γ : Γ → ℂ)

lemma midpointGroupTrace_def (Γ : Type*) [Group Γ] :
    midpointGroupTrace Γ =
      (2⁻¹ : ℝ) • (fun _ : Γ ↦ (1 : ℂ)) + (2⁻¹ : ℝ) • (diracIndicator Γ : Γ → ℂ) := by rfl

@[simp, grind =]
lemma midpointGroupTrace_apply {Γ : Type*} [Group Γ] (γ : Γ) :
    midpointGroupTrace Γ γ =
      ((2⁻¹ : ℝ) : ℂ) + ((2⁻¹ : ℝ) : ℂ) * (diracIndicator Γ γ : ℂ) := by
  simp [midpointGroupTrace_def, Complex.real_smul]

/-- For every group $\Gamma$, `Group.midpointGroupTrace Γ` belongs to $\mathrm{Tr}(\Gamma)$. -/
theorem isGroupTrace_midpointGroupTrace (Γ : Type*) [Group Γ] :
    IsGroupTrace (midpointGroupTrace Γ) :=
  mem_groupTraceSet_iff.mp <| convex_groupTraceSet
    (mem_groupTraceSet_iff.mpr isGroupCharacter_const_one.isGroupTrace)
    (mem_groupTraceSet_iff.mpr isGroupTrace_diracIndicator)
    (by positivity) (by positivity) (by norm_num)

/-- On any nontrivial group $\Gamma$, the midpoint trace `Group.midpointGroupTrace Γ` is not an
extremal Thoma group character. -/
theorem not_isGroupCharacter_midpointGroupTrace (Γ : Type*) [Group Γ] [Nontrivial Γ] :
    ¬ IsGroupCharacter (midpointGroupTrace Γ) := by
  intro hchar
  rw [isGroupCharacter_iff, isInvariantCharacter_iff, ← groupTraceSet_def] at hchar
  have hseg : midpointGroupTrace Γ ∈
      openSegment ℝ (fun _ : Γ ↦ (1 : ℂ)) (diracIndicator Γ : Γ → ℂ) :=
    ⟨2⁻¹, 2⁻¹, by positivity, by positivity, by norm_num, rfl⟩
  have h_eq : (fun _ : Γ ↦ (1 : ℂ)) = midpointGroupTrace Γ :=
    hchar.2 (mem_groupTraceSet_iff.mpr isGroupCharacter_const_one.isGroupTrace)
      (mem_groupTraceSet_iff.mpr isGroupTrace_diracIndicator) hseg
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
  have hval := congrFun h_eq γ
  rw [midpointGroupTrace_apply, diracIndicator_of_ne_one hγ] at hval; norm_num at hval

/-- On any nontrivial group $\Gamma$, the canonical GNS unitary representation of
`Group.midpointGroupTrace Γ` is not a factor representation. -/
theorem not_isFactor_gnsTriple_midpointGroupTrace (Γ : Type u) [Group Γ] [Nontrivial Γ] :
    ¬ ((isGroupTrace_midpointGroupTrace Γ).isPositiveType.gnsTriple
      (isGroupTrace_midpointGroupTrace Γ).map_one).π.IsFactor := by
  rw [← ((isGroupTrace_midpointGroupTrace Γ).isPositiveType.gnsTriple
    (isGroupTrace_midpointGroupTrace Γ).map_one).isGroupCharacter_iff_isFactor
    (isGroupTrace_midpointGroupTrace Γ)]
  exact not_isGroupCharacter_midpointGroupTrace Γ

end FactorWitnesses

end Group

namespace ContRepresentation

universe u

/-- On every group $\Gamma$, there exists a nontrivial complex Hilbert space carrying a factor
unitary representation of $\Gamma$. -/
theorem exists_isUnitary_isFactor (Γ : Type u) [Group Γ] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (π : ContRepresentation ℂ Γ H), π.IsUnitary ∧ π.IsFactor := by
  let T := (Group.IsPositiveType.const_one (Γ := Γ)).gnsTriple rfl
  exact ⟨_, inferInstance, inferInstance, inferInstance, T.nontrivial, T.π, T.isUnitary,
    Group.isFactor_gnsTriple_const_one Γ⟩

/-- On every nontrivial group $\Gamma$, there exists a nontrivial complex Hilbert space carrying a
non-factor unitary representation of $\Gamma$. -/
theorem exists_isUnitary_not_isFactor (Γ : Type u) [Group Γ] [Nontrivial Γ] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : Nontrivial H) (π : ContRepresentation ℂ Γ H), π.IsUnitary ∧ ¬ π.IsFactor := by
  let hmid := Group.isGroupTrace_midpointGroupTrace Γ
  let T := hmid.isPositiveType.gnsTriple hmid.map_one
  exact ⟨_, inferInstance, inferInstance, inferInstance, T.nontrivial, T.π, T.isUnitary,
    Group.not_isFactor_gnsTriple_midpointGroupTrace Γ⟩

end ContRepresentation
