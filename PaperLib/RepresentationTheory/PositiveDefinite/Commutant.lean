module

public import PaperLib.RepresentationTheory.PositiveDefinite.Defs
public import TauCeti.Analysis.InnerProductSpace.Positive.VectorFunctional

import TauCeti.Analysis.InnerProductSpace.LinearCombination
import TauCeti.Analysis.InnerProductSpace.Positive.Basic

/-!
# Equivariant Representation Commutants and the GNS Radon–Nikodym Correspondence

This module develops formal orbit linear combination maps, diagonal vector matrix coefficients,
representation commutants $\pi(\Gamma)'$, bicommutants $\pi(\Gamma)''$, and von Neumann centers
$Z(\pi(\Gamma)'') = \pi(\Gamma)'' \cap \pi(\Gamma)'$ for continuous complex representations, along
with intertwining unitary equivalences, automorphism-twisted triples, equivariant unitaries $U_g$,
equivariant commutants $\mathcal{M}_\varphi'$, commutant matrix coefficients $\psi_A$, and the
Loewner-interval Gelfand–Naimark–Segal (GNS) Radon–Nikodym bijection for cyclic unitary group GNS
triples.

## Main declarations

* `ContRepresentation.orbitLinearCombination`, `ContRepresentation.diagMatrixCoeff`: formal
  $\mathbb{C}$-linear orbit map $(\Gamma \to_0 \mathbb{C}) \to_{\mathbb{C}} E$ and discrete diagonal
  matrix coefficient $\gamma \mapsto \langle v, \pi(\gamma) v \rangle_{\mathbb{C}}$.
* `ContRepresentation.commutant`, `ContRepresentation.bicommutant`,
  `ContRepresentation.vonNeumannCenter`: representation commutant $\pi(\Gamma)'$, bicommutant
  $\pi(\Gamma)''$, and von Neumann center $Z(\pi(\Gamma)'') = \pi(\Gamma)'' \cap \pi(\Gamma)'$.
* `Group.GNSTriple.intertwiningEquiv`, `Group.GNSTriple.twist`,
  `Group.GNSTriple.equivariantUnitary`, `Group.GNSTriple.equivariantUnitaryCLM`,
  `Group.GNSTriple.equivariantCommutant`: canonical GNS intertwiners, $g$-twisted triples,
  equivariant unitaries $U_g$, and the equivariant commutant $\mathcal{M}_\varphi'$.
* `Group.GNSTriple.commutantMatrixCoeff`, `Group.GNSTriple.radonNikodymIntertwiner`,
  `Group.GNSTriple.radonNikodymOp`, `Group.GNSTriple.commutantIntervalEquivDominated`,
  `Group.GNSTriple.existsUnique_commutant_of_dominated`: commutant matrix coefficients, the
  contracting intertwiner into `TauCeti`'s Kolmogorov GNS space, $A_\psi = J_\psi^\dagger J_\psi$,
  and the bijection between $\{A \in \pi(\Gamma)' \mid 0 \le A \le 1\}$ and dominated functions.

## Source correspondence

* Section (`sec:radon_nikodym_commutant`): module scope and GNS Radon–Nikodym correspondence.
* Definition (`def:cyclic_unitary_rep_and_commutants`):
  `ContRepresentation.orbitLinearCombination`, `ContRepresentation.commutant`,
  `ContRepresentation.bicommutant`, `ContRepresentation.vonNeumannCenter`,
  `Group.GNSTriple.intertwiningEquiv`, `Group.GNSTriple.twist`,
  `Group.GNSTriple.equivariantUnitary`, `Group.GNSTriple.equivariantUnitaryCLM`,
  `Group.GNSTriple.equivariantCommutant`.
* Proposition (`prop:equivariant_unitary_and_commutant_closure`):
  `ContRepresentation.id_mem_commutant`, `ContRepresentation.one_mem_commutant`,
  `ContRepresentation.smul_id_mem_commutant`, `ContRepresentation.add_mem_commutant`,
  `ContRepresentation.sub_mem_commutant`, `ContRepresentation.smul_mem_commutant`,
  `ContRepresentation.comp_mem_commutant`, `ContRepresentation.IsUnitary.adjoint_mem_commutant`,
  `Group.GNSTriple.denseRange_orbitLinearCombination`, `Group.GNSTriple.ext_of_cyclic`,
  `Group.GNSTriple.ext_of_cyclic_semilinear`, `Group.GNSTriple.eq_of_inner_π_ξ_eq`,
  `Group.GNSTriple.inner_orbitLinearCombination_ξ`,
  `Group.GNSTriple.norm_orbitLinearCombination_eq`,
  `Group.GNSTriple.intertwiningEquiv_intertwines`, `Group.GNSTriple.intertwiningEquiv_unique`,
  `Group.GNSTriple.ext_of_mem_commutant`, `Group.GNSTriple.equivariantUnitary_π_ξ`,
  `Group.GNSTriple.equivariantUnitary_ξ`, `Group.GNSTriple.equivariantUnitary_π`,
  `Group.GNSTriple.equivariantUnitary_unique`, `Group.GNSTriple.equivariantUnitary_one`,
  `Group.GNSTriple.equivariantUnitary_mul`, `Group.GNSTriple.equivariantUnitary_inv`,
  `Group.GNSTriple.id_mem_equivariantCommutant`, `Group.GNSTriple.one_mem_equivariantCommutant`,
  `Group.GNSTriple.smul_id_mem_equivariantCommutant`,
  `Group.GNSTriple.add_mem_equivariantCommutant`, `Group.GNSTriple.sub_mem_equivariantCommutant`,
  `Group.GNSTriple.smul_mem_equivariantCommutant`, `Group.GNSTriple.comp_mem_equivariantCommutant`,
  `Group.GNSTriple.adjoint_mem_equivariantCommutant`.
* Definition (`def:matrix_coefficients_and_domination`): `ContRepresentation.diagMatrixCoeff`,
  `ContRepresentation.diagMatrixCoeff_eq_innerPositiveLinearMap`,
  `ContRepresentation.diagMatrixCoeff_one`,
  `ContRepresentation.IsUnitary.isPositiveType_diagMatrixCoeff`,
  `ContRepresentation.IsUnitary.inner_orbitLinearCombination`,
  `Group.GNSTriple.diagMatrixCoeff_ξ`, `Group.GNSTriple.commutantMatrixCoeff`,
  `Group.GNSTriple.commutantMatrixCoeff_eq_innerPositiveLinearMap`,
  `Group.GNSTriple.commutantMatrixCoeff_smul_id`, `Group.GNSTriple.commutantMatrixCoeff_one`.
* Theorem (`thm:gns_radon_nikodym_bijection`):
  `Group.GNSTriple.diagMatrixCoeff_apply_ξ_eq_commutantMatrixCoeff`,
  `Group.GNSTriple.isPositiveType_commutantMatrixCoeff`,
  `Group.GNSTriple.isDominated_commutantMatrixCoeff`, `Group.GNSTriple.commutantMatrixCoeff_injOn`,
  `Group.GNSTriple.radonNikodymIntertwiner`, `Group.GNSTriple.radonNikodymIntertwiner_π_ξ`,
  `Group.GNSTriple.radonNikodymIntertwiner_intertwines`,
  `Group.GNSTriple.norm_radonNikodymIntertwiner_le_one`, `Group.GNSTriple.radonNikodymOp`,
  `Group.GNSTriple.radonNikodymOp_mem_commutant`, `Group.GNSTriple.radonNikodymOp_nonneg`,
  `Group.GNSTriple.radonNikodymOp_le_one`, `Group.GNSTriple.commutantMatrixCoeff_radonNikodymOp`,
  `Group.GNSTriple.commutantIntervalEquivDominated`,
  `Group.GNSTriple.commutantIntervalEquivDominated_apply`,
  `Group.GNSTriple.commutantIntervalEquivDominated_symm_apply`,
  `Group.GNSTriple.existsUnique_commutant_of_dominated`,
  `ContRepresentation.exists_not_mem_commutant_zmod2`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace ContRepresentation

section OrbitAndMatrixCoeff

variable {Γ E : Type*} [Monoid Γ] [NormedAddCommGroup E]

section NormedSpace

variable [NormedSpace ℂ E]

/-- Formal $\mathbb{C}$-linear orbit map $(\Gamma \to_0 \mathbb{C}) \to_{\mathbb{C}} E$ sending
$c$ to $\sum_{\gamma \in \Gamma} c(\gamma)\pi(\gamma) v$. -/
noncomputable def orbitLinearCombination (π : ContRepresentation ℂ Γ E) (v : E) :
    (Γ →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ fun γ : Γ ↦ π γ v

lemma orbitLinearCombination_def (π : ContRepresentation ℂ Γ E) (v : E) :
    π.orbitLinearCombination v = Finsupp.linearCombination ℂ fun γ : Γ ↦ π γ v := rfl

@[simp, grind =]
lemma orbitLinearCombination_single (π : ContRepresentation ℂ Γ E) (v : E) (γ : Γ) (a : ℂ) :
    π.orbitLinearCombination v (Finsupp.single γ a) = a • π γ v :=
  Finsupp.linearCombination_single _ _ _

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℂ E]

/-- Discrete diagonal vector matrix coefficient $\varphi_{\pi, v}(\gamma) = \langle v, \pi(\gamma) v
\rangle_{\mathbb{C}}$ of a continuous complex representation $\pi$ of $\Gamma$ on $E$ at $v$. -/
def diagMatrixCoeff (π : ContRepresentation ℂ Γ E) (v : E) (γ : Γ) : ℂ := ⟪v, π γ v⟫_ℂ

lemma diagMatrixCoeff_def (π : ContRepresentation ℂ Γ E) (v : E) :
    π.diagMatrixCoeff v = fun γ : Γ ↦ ⟪v, π γ v⟫_ℂ := rfl

@[simp, grind =]
lemma diagMatrixCoeff_apply (π : ContRepresentation ℂ Γ E) (v : E) (γ : Γ) :
    π.diagMatrixCoeff v γ = ⟪v, π γ v⟫_ℂ := rfl

/-- Expresses `ContRepresentation.diagMatrixCoeff` via
`ContinuousLinearMap.innerPositiveLinearMap ℂ v`. -/
lemma diagMatrixCoeff_eq_innerPositiveLinearMap (π : ContRepresentation ℂ Γ E) (v : E) (γ : Γ) :
    π.diagMatrixCoeff v γ = ContinuousLinearMap.innerPositiveLinearMap ℂ v (π γ) := by simp

/-- Evaluating `ContRepresentation.diagMatrixCoeff` at $1 \in \Gamma$ yields $\|v\|^2$. -/
lemma diagMatrixCoeff_one (π : ContRepresentation ℂ Γ E) (v : E) :
    π.diagMatrixCoeff v 1 = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [diagMatrixCoeff_eq_innerPositiveLinearMap, map_one,
    ContinuousLinearMap.innerPositiveLinearMap_one]; push_cast; rfl

end InnerProductSpace

end OrbitAndMatrixCoeff

section UnitaryOrbitAndCoeff

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {π : ContRepresentation ℂ Γ E}

/-- For any unitary representation $\pi$ of a group $\Gamma$ on $E$ and any $v \in E$,
`π.diagMatrixCoeff v` is of positive type on $\Gamma$. -/
theorem IsUnitary.isPositiveType_diagMatrixCoeff (hπ : π.IsUnitary) (v : E) :
    Group.IsPositiveType (π.diagMatrixCoeff v) := hπ.isPositiveType_inner v

/-- Inner product of two formal orbit linear combinations along a unitary group representation. -/
lemma IsUnitary.inner_orbitLinearCombination (hπ : π.IsUnitary) (v : E) (c d : Γ →₀ ℂ) :
    ⟪π.orbitLinearCombination v c, π.orbitLinearCombination v d⟫_ℂ =
      c.sum fun α a ↦ d.sum fun β b ↦ star a * b * π.diagMatrixCoeff v (α⁻¹ * β) := by
  have h_orb (α β : Γ) : ⟪π α v, π β v⟫_ℂ = π.diagMatrixCoeff v (α⁻¹ * β) := by
    rw [diagMatrixCoeff_apply, hπ.inner_map_inv_mul]
  simp only [orbitLinearCombination_def, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
    inner_sum, inner_smul_left, inner_smul_right, h_orb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Complex.star_def]; ring

end UnitaryOrbitAndCoeff

section Commutant

variable {Γ E : Type*} [Monoid Γ] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The *representation commutant* $\pi(\Gamma)'$ of a continuous complex representation $\pi$ of
$\Gamma$ on $E$, consisting of bounded operators commuting with $\pi(\gamma)$ for all $\gamma$. -/
def commutant (π : ContRepresentation ℂ Γ E) : Set (E →L[ℂ] E) :=
  {A | ∀ γ : Γ, A.comp (π γ) = (π γ).comp A}

lemma commutant_def (π : ContRepresentation ℂ Γ E) :
    π.commutant = {A | ∀ γ : Γ, A.comp (π γ) = (π γ).comp A} := rfl

@[simp, grind =]
lemma mem_commutant_iff {π : ContRepresentation ℂ Γ E} {A : E →L[ℂ] E} :
    A ∈ π.commutant ↔ ∀ γ : Γ, A.comp (π γ) = (π γ).comp A := Iff.rfl

/-- Pointwise characterization of membership in `ContRepresentation.commutant`. -/
lemma mem_commutant_iff_apply {π : ContRepresentation ℂ Γ E} {A : E →L[ℂ] E} :
    A ∈ π.commutant ↔ ∀ (γ : Γ) (x : E), A (π γ x) = π γ (A x) :=
  ⟨fun h γ x ↦ DFunLike.congr_fun (h γ) x, fun h γ ↦ ContinuousLinearMap.ext (h γ)⟩

/-- The identity continuous linear map belongs to `π.commutant`. -/
lemma id_mem_commutant (π : ContRepresentation ℂ Γ E) :
    ContinuousLinearMap.id ℂ E ∈ π.commutant := fun _ ↦ rfl

/-- The multiplicative identity operator `1 : E →L[ℂ] E` belongs to `π.commutant`. -/
lemma one_mem_commutant (π : ContRepresentation ℂ Γ E) :
    (1 : E →L[ℂ] E) ∈ π.commutant := π.id_mem_commutant

/-- Every complex scalar multiple of the identity operator belongs to `π.commutant`. -/
lemma smul_id_mem_commutant (π : ContRepresentation ℂ Γ E) (c : ℂ) :
    c • ContinuousLinearMap.id ℂ E ∈ π.commutant := fun _ ↦ by ext x; simp

/-- The representation commutant `π.commutant` is closed under addition. -/
lemma add_mem_commutant {π : ContRepresentation ℂ Γ E} {A B : E →L[ℂ] E}
    (hA : A ∈ π.commutant) (hB : B ∈ π.commutant) : A + B ∈ π.commutant := fun γ ↦ by
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hA γ, hB γ]

/-- The representation commutant `π.commutant` is closed under subtraction. -/
lemma sub_mem_commutant {π : ContRepresentation ℂ Γ E} {A B : E →L[ℂ] E}
    (hA : A ∈ π.commutant) (hB : B ∈ π.commutant) : A - B ∈ π.commutant := fun γ ↦ by
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hA γ, hB γ]

/-- The representation commutant `π.commutant` is closed under complex scalar multiplication. -/
lemma smul_mem_commutant {π : ContRepresentation ℂ Γ E} {A : E →L[ℂ] E}
    (hA : A ∈ π.commutant) (c : ℂ) : c • A ∈ π.commutant := fun γ ↦ by
  ext x; simpa using congrArg (c • ·) (DFunLike.congr_fun (hA γ) x)

/-- The representation commutant `π.commutant` is closed under operator composition. -/
lemma comp_mem_commutant {π : ContRepresentation ℂ Γ E} {A B : E →L[ℂ] E}
    (hA : A ∈ π.commutant) (hB : B ∈ π.commutant) : A.comp B ∈ π.commutant := fun γ ↦ by
  rw [ContinuousLinearMap.comp_assoc, hB γ, ← ContinuousLinearMap.comp_assoc, hA γ,
    ContinuousLinearMap.comp_assoc]

/-- The *bicommutant* $\pi(\Gamma)'' = (\pi(\Gamma)')'$ of a continuous complex representation $\pi$
of $\Gamma$ on $E$. -/
def bicommutant (π : ContRepresentation ℂ Γ E) : Set (E →L[ℂ] E) :=
  {S | ∀ A ∈ π.commutant, S.comp A = A.comp S}

lemma bicommutant_def (π : ContRepresentation ℂ Γ E) :
    π.bicommutant = {S | ∀ A ∈ π.commutant, S.comp A = A.comp S} := rfl

@[simp, grind =]
lemma mem_bicommutant_iff {π : ContRepresentation ℂ Γ E} {S : E →L[ℂ] E} :
    S ∈ π.bicommutant ↔ ∀ A ∈ π.commutant, S.comp A = A.comp S := Iff.rfl

/-- The *von Neumann center* $Z(\pi(\Gamma)'') = \pi(\Gamma)'' \cap \pi(\Gamma)'$ of a continuous
complex representation $\pi$ of $\Gamma$ on $E$. -/
def vonNeumannCenter (π : ContRepresentation ℂ Γ E) : Set (E →L[ℂ] E) :=
  π.bicommutant ∩ π.commutant

lemma vonNeumannCenter_def (π : ContRepresentation ℂ Γ E) :
    π.vonNeumannCenter = π.bicommutant ∩ π.commutant := rfl

@[simp, grind =]
lemma mem_vonNeumannCenter_iff {π : ContRepresentation ℂ Γ E} {A : E →L[ℂ] E} :
    A ∈ π.vonNeumannCenter ↔ A ∈ π.bicommutant ∧ A ∈ π.commutant := Iff.rfl

end Commutant

section UnitaryCommutant

variable {Γ H : Type*} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : ContRepresentation ℂ Γ H}

/-- For a unitary representation $\pi$ of a group $\Gamma$ on a complex Hilbert space $H$,
`π.commutant` is closed under taking Hilbert-space adjoints. -/
lemma IsUnitary.adjoint_mem_commutant (hπ : π.IsUnitary) {A : H →L[ℂ] H} (hA : A ∈ π.commutant) :
    ContinuousLinearMap.adjoint A ∈ π.commutant := fun γ ↦ by
  simpa [ContinuousLinearMap.adjoint_comp, hπ.adjoint_eq_inv] using
    (congrArg ContinuousLinearMap.adjoint (hA γ⁻¹)).symm

end UnitaryCommutant

end ContRepresentation

namespace Group

namespace GNSTriple

section CyclicAndIntertwiner

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  {H'' : Type*} [NormedAddCommGroup H''] [InnerProductSpace ℂ H''] [CompleteSpace H'']

@[simp, grind =]
lemma diagMatrixCoeff_ξ (T : GNSTriple φ H) : T.π.diagMatrixCoeff T.ξ = φ := funext T.inner_π_ξ

/-- For any cyclic unitary group GNS triple $T$, `T.π.orbitLinearCombination T.ξ` has dense range
in $H$. -/
lemma denseRange_orbitLinearCombination (T : GNSTriple φ H) :
    DenseRange (T.π.orbitLinearCombination T.ξ) := by
  rw [DenseRange, ← LinearMap.coe_range, ContRepresentation.orbitLinearCombination_def,
    Finsupp.range_linearCombination, Submodule.dense_iff_topologicalClosure_eq_top]
  exact T.cyclic

/-- Two continuous semilinear maps out of $H$ agreeing on the $\pi(\Gamma)$-orbit of $\xi$ are
equal. -/
lemma ext_of_cyclic_semilinear (T : GNSTriple φ H) {σ : ℂ →+* ℂ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {S₁ S₂ : H →SL[σ] F}
    (h : ∀ γ : Γ, S₁ (T.π γ T.ξ) = S₂ (T.π γ T.ξ)) : S₁ = S₂ := by
  apply DFunLike.coe_injective
  refine T.denseRange_orbitLinearCombination.equalizer S₁.continuous S₂.continuous ?_
  ext c; simp only [Function.comp_apply]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single γ a => simp [map_smulₛₗ, h γ]

/-- Two continuous $\mathbb{C}$-linear maps out of $H$ agreeing on the $\pi(\Gamma)$-orbit of $\xi$
are equal. -/
lemma ext_of_cyclic (T : GNSTriple φ H) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A B : H →L[ℂ] F} (h : ∀ γ : Γ, A (T.π γ T.ξ) = B (T.π γ T.ξ)) : A = B :=
  T.ext_of_cyclic_semilinear h

/-- Two vectors in $H$ having identical inner products against every orbit vector $\pi(\gamma)\xi$
are equal. -/
lemma eq_of_inner_π_ξ_eq (T : GNSTriple φ H) {v₁ v₂ : H}
    (h : ∀ γ : Γ, ⟪v₁, T.π γ T.ξ⟫_ℂ = ⟪v₂, T.π γ T.ξ⟫_ℂ) : v₁ = v₂ :=
  ext_inner_right ℂ fun x ↦ DFunLike.congr_fun
    (T.ext_of_cyclic (A := innerSL ℂ v₁) (B := innerSL ℂ v₂) h) x

/-- Inner product of two formal orbit linear combinations in a GNS triple $T$ for $\varphi$. -/
lemma inner_orbitLinearCombination_ξ (T : GNSTriple φ H) (c d : Γ →₀ ℂ) :
    ⟪T.π.orbitLinearCombination T.ξ c, T.π.orbitLinearCombination T.ξ d⟫_ℂ =
      c.sum fun α a ↦ d.sum fun β b ↦ star a * b * φ (α⁻¹ * β) := by
  rw [T.isUnitary.inner_orbitLinearCombination T.ξ c d, T.diagMatrixCoeff_ξ]

/-- Any two cyclic unitary group GNS triples $T$ and $T'$ for $\varphi$ assign the same norm to
every formal orbit linear combination $c : \Gamma \to_0 \mathbb{C}$. -/
lemma norm_orbitLinearCombination_eq (T : GNSTriple φ H) (T' : GNSTriple φ H') (c : Γ →₀ ℂ) :
    ‖T'.π.orbitLinearCombination T'.ξ c‖ = ‖T.π.orbitLinearCombination T.ξ c‖ := by
  rw [ContRepresentation.orbitLinearCombination_def, ContRepresentation.orbitLinearCombination_def]
  exact Finsupp.norm_linearCombination_eq_of_inner_eq c fun α β ↦ by
    rw [T'.inner_π_ξ_π_ξ, T.inner_π_ξ_π_ξ]

/-- Canonical intertwining $\mathbb{C}$-linear isometric equivalence between two cyclic unitary
group GNS triples $T$ and $T'$ for $\varphi$, sending $\pi(\gamma)\xi \mapsto \pi'(\gamma)\xi'$. -/
noncomputable def intertwiningEquiv (T : GNSTriple φ H) (T' : GNSTriple φ H') : H ≃ₗᵢ[ℂ] H' :=
  (LinearEquiv.refl ℂ (Γ →₀ ℂ)).extendOfIsometry
    (T.π.orbitLinearCombination T.ξ) (T'.π.orbitLinearCombination T'.ξ)
    T.denseRange_orbitLinearCombination T'.denseRange_orbitLinearCombination
    (T.norm_orbitLinearCombination_eq T')

@[simp, grind =]
lemma intertwiningEquiv_π_ξ (T : GNSTriple φ H) (T' : GNSTriple φ H') (γ : Γ) :
    T.intertwiningEquiv T' (T.π γ T.ξ) = T'.π γ T'.ξ := by
  simpa [intertwiningEquiv] using LinearEquiv.extendOfIsometry_eq
    (LinearEquiv.refl ℂ (Γ →₀ ℂ)) (T.π.orbitLinearCombination T.ξ)
    (T'.π.orbitLinearCombination T'.ξ) T.denseRange_orbitLinearCombination
    T'.denseRange_orbitLinearCombination (T.norm_orbitLinearCombination_eq T')
    (Finsupp.single γ 1)

@[simp, grind =]
lemma intertwiningEquiv_ξ (T : GNSTriple φ H) (T' : GNSTriple φ H') :
    T.intertwiningEquiv T' T.ξ = T'.ξ := by
  simpa [T.π_one_apply, T'.π_one_apply] using T.intertwiningEquiv_π_ξ T' 1

/-- `Group.GNSTriple.intertwiningEquiv` intertwines the unitary representations of $T$ and $T'$. -/
lemma intertwiningEquiv_intertwines (T : GNSTriple φ H) (T' : GNSTriple φ H') (γ : Γ) (x : H) :
    T.intertwiningEquiv T' (T.π γ x) = T'.π γ (T.intertwiningEquiv T' x) := by
  let U : H →L[ℂ] H' := (T.intertwiningEquiv T').toLinearIsometry.toContinuousLinearMap
  have h_eq : U.comp (T.π γ) = (T'.π γ).comp U := T.ext_of_cyclic fun α ↦ by
    dsimp [U]
    rw [← T.π_mul_apply, T.intertwiningEquiv_π_ξ, T.intertwiningEquiv_π_ξ, T'.π_mul_apply]
  exact DFunLike.congr_fun h_eq x

/-- Uniqueness of the intertwining $\mathbb{C}$-linear isometric equivalence between $T$ and
$T'$. -/
lemma intertwiningEquiv_unique (T : GNSTriple φ H) (T' : GNSTriple φ H') (U : H ≃ₗᵢ[ℂ] H')
    (hξ : U T.ξ = T'.ξ) (hπ : ∀ (γ : Γ) (x : H), U (T.π γ x) = T'.π γ (U x)) :
    U = T.intertwiningEquiv T' := by
  have h_clm : U.toLinearIsometry.toContinuousLinearMap =
      (T.intertwiningEquiv T').toLinearIsometry.toContinuousLinearMap :=
    T.ext_of_cyclic fun γ ↦ by dsimp; rw [hπ γ T.ξ, hξ, T.intertwiningEquiv_π_ξ]
  ext x; exact DFunLike.congr_fun h_clm x

@[simp, grind =]
lemma intertwiningEquiv_refl (T : GNSTriple φ H) :
    T.intertwiningEquiv T = LinearIsometryEquiv.refl ℂ H :=
  (T.intertwiningEquiv_unique T (LinearIsometryEquiv.refl ℂ H) rfl fun _ _ ↦ rfl).symm

@[simp, grind =]
lemma intertwiningEquiv_symm (T : GNSTriple φ H) (T' : GNSTriple φ H') :
    (T.intertwiningEquiv T').symm = T'.intertwiningEquiv T := by
  refine T'.intertwiningEquiv_unique T (T.intertwiningEquiv T').symm ?_ fun γ x ↦ ?_
  · rw [LinearIsometryEquiv.symm_apply_eq, T.intertwiningEquiv_ξ]
  · rw [LinearIsometryEquiv.symm_apply_eq, T.intertwiningEquiv_intertwines,
      LinearIsometryEquiv.apply_symm_apply]

/-- Functorial composition law for `Group.GNSTriple.intertwiningEquiv`. -/
lemma intertwiningEquiv_trans (T : GNSTriple φ H) (T' : GNSTriple φ H') (T'' : GNSTriple φ H'') :
    (T.intertwiningEquiv T').trans (T'.intertwiningEquiv T'') = T.intertwiningEquiv T'' :=
  T.intertwiningEquiv_unique T'' ((T.intertwiningEquiv T').trans (T'.intertwiningEquiv T''))
    (by simp) fun _ _ ↦ by simp [intertwiningEquiv_intertwines]

/-- The cyclic vector $\xi$ is separating for `T.π.commutant`: two operators in `T.π.commutant`
agreeing at $\xi$ are equal. -/
lemma ext_of_mem_commutant (T : GNSTriple φ H) {A B : H →L[ℂ] H}
    (hA : A ∈ T.π.commutant) (hB : B ∈ T.π.commutant) (hξ : A T.ξ = B T.ξ) : A = B :=
  T.ext_of_cyclic fun γ ↦ by
    rw [ContRepresentation.mem_commutant_iff_apply.mp hA γ T.ξ,
      ContRepresentation.mem_commutant_iff_apply.mp hB γ T.ξ, hξ]

end CyclicAndIntertwiner

section EquivariantUnitaryAndCommutant

variable {Γ G : Type*} [Group Γ] [Group G] [MulDistribMulAction G Γ] {φ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Given a cyclic unitary group GNS triple $T = (\pi, \xi)$ for a $G$-invariant function $\varphi$
and $g \in G$, the *$g$-twisted GNS triple* $T^g$ restricts $\pi$ along $\gamma \mapsto g \cdot
\gamma$ while keeping $\xi$. -/
def twist (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) : GNSTriple φ H where
  π := T.π.restrict (MulDistribMulAction.toMonoidHom Γ g)
  ξ := T.ξ
  isUnitary := T.isUnitary.restrict (MulDistribMulAction.toMonoidHom Γ g)
  norm_ξ := T.norm_ξ
  cyclic := by
    have h_range :
        (Set.range fun γ : Γ ↦ T.π.restrict (MulDistribMulAction.toMonoidHom Γ g) γ T.ξ) =
          Set.range fun γ : Γ ↦ T.π γ T.ξ := by
      ext v; simp only [Set.mem_range, ContRepresentation.restrict_apply_apply,
        MulDistribMulAction.toMonoidHom_apply]
      exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨g • γ, hγ⟩, fun ⟨γ, hγ⟩ ↦ ⟨g⁻¹ • γ, by rw [smul_inv_smul, hγ]⟩⟩
    rw [h_range]; exact T.cyclic
  inner_π_ξ γ := by
    rw [ContRepresentation.restrict_apply_apply, MulDistribMulAction.toMonoidHom_apply,
      T.inner_π_ξ, (isAutInvariant_iff G φ).mp hinv g γ]

@[simp, grind =]
lemma twist_π_apply (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) (γ : Γ) :
    (T.twist hinv g).π γ = T.π (g • γ) := rfl

@[simp, grind =]
lemma twist_ξ (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) :
    (T.twist hinv g).ξ = T.ξ := rfl

/-- Canonical $G$-equivariant unitary $U_g$ associated to a cyclic unitary group GNS triple $T$ for
a $G$-invariant function $\varphi$, defined as `T.intertwiningEquiv (T.twist hinv g)`. -/
noncomputable def equivariantUnitary (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) :
    H ≃ₗᵢ[ℂ] H := T.intertwiningEquiv (T.twist hinv g)

@[simp, grind =]
lemma equivariantUnitary_π_ξ (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) (γ : Γ) :
    T.equivariantUnitary hinv g (T.π γ T.ξ) = T.π (g • γ) T.ξ :=
  T.intertwiningEquiv_π_ξ (T.twist hinv g) γ

@[simp, grind =]
lemma equivariantUnitary_ξ (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) :
    T.equivariantUnitary hinv g T.ξ = T.ξ := T.intertwiningEquiv_ξ (T.twist hinv g)

/-- Covariance identity $U_g(\pi(\gamma)x) = \pi(g \cdot \gamma)(U_g x)$ for
`Group.GNSTriple.equivariantUnitary`. -/
lemma equivariantUnitary_π (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) (γ : Γ)
    (x : H) : T.equivariantUnitary hinv g (T.π γ x) = T.π (g • γ) (T.equivariantUnitary hinv g x) :=
  T.intertwiningEquiv_intertwines (T.twist hinv g) γ x

/-- Uniqueness of the equivariant unitary $U_g$ fixing $\xi$ and intertwining $\pi(\gamma)$ with
$\pi(g \cdot \gamma)$. -/
lemma equivariantUnitary_unique (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G)
    (U : H ≃ₗᵢ[ℂ] H) (hξ : U T.ξ = T.ξ)
    (hπ : ∀ (γ : Γ) (x : H), U (T.π γ x) = T.π (g • γ) (U x)) :
    U = T.equivariantUnitary hinv g := T.intertwiningEquiv_unique (T.twist hinv g) U hξ hπ

@[simp, grind =]
lemma equivariantUnitary_one (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) :
    T.equivariantUnitary hinv (1 : G) = LinearIsometryEquiv.refl ℂ H :=
  (T.equivariantUnitary_unique hinv 1 (LinearIsometryEquiv.refl ℂ H) rfl
    fun _ _ ↦ by simp [one_smul]).symm

/-- Multiplicativity $U_{g_1 g_2}(x) = U_{g_1}(U_{g_2} x)$ of
`Group.GNSTriple.equivariantUnitary`. -/
lemma equivariantUnitary_mul (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g₁ g₂ : G) :
    T.equivariantUnitary hinv (g₁ * g₂) =
      (T.equivariantUnitary hinv g₂).trans (T.equivariantUnitary hinv g₁) :=
  (T.equivariantUnitary_unique hinv (g₁ * g₂)
    ((T.equivariantUnitary hinv g₂).trans (T.equivariantUnitary hinv g₁)) (by simp)
    fun _ _ ↦ by simp [equivariantUnitary_π, mul_smul]).symm

@[simp, grind =]
lemma equivariantUnitary_inv (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) :
    T.equivariantUnitary hinv g⁻¹ = (T.equivariantUnitary hinv g).symm := by
  symm
  refine T.equivariantUnitary_unique hinv g⁻¹ (T.equivariantUnitary hinv g).symm ?_ fun γ x ↦ ?_
  · rw [LinearIsometryEquiv.symm_apply_eq, T.equivariantUnitary_ξ]
  · rw [LinearIsometryEquiv.symm_apply_eq, T.equivariantUnitary_π, smul_inv_smul,
      LinearIsometryEquiv.apply_symm_apply]

/-- Continuous linear operator underlying `Group.GNSTriple.equivariantUnitary`. -/
noncomputable def equivariantUnitaryCLM (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) :
    H →L[ℂ] H := (T.equivariantUnitary hinv g).toLinearIsometry.toContinuousLinearMap

lemma equivariantUnitaryCLM_def (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) :
    T.equivariantUnitaryCLM hinv g =
      (T.equivariantUnitary hinv g).toLinearIsometry.toContinuousLinearMap := rfl

@[simp, grind =]
lemma equivariantUnitaryCLM_apply (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) (x : H) :
    T.equivariantUnitaryCLM hinv g x = T.equivariantUnitary hinv g x := rfl

@[simp, grind =]
lemma adjoint_equivariantUnitaryCLM (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (g : G) :
    ContinuousLinearMap.adjoint (T.equivariantUnitaryCLM hinv g) =
      T.equivariantUnitaryCLM hinv g⁻¹ := by
  ext y; refine ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, equivariantUnitaryCLM_apply,
    equivariantUnitaryCLM_apply, T.equivariantUnitary_inv]
  exact (T.equivariantUnitary hinv g).inner_map_eq_flip x y

/-- The *equivariant commutant* $\mathcal{M}_\varphi' = (\pi(\Gamma) \cup U(G))'$ of a cyclic
unitary group GNS triple $T$ for a $G$-invariant function $\varphi$. -/
def equivariantCommutant (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) : Set (H →L[ℂ] H) :=
  {A | A ∈ T.π.commutant ∧
    ∀ g : G, A.comp (T.equivariantUnitaryCLM hinv g) = (T.equivariantUnitaryCLM hinv g).comp A}

lemma equivariantCommutant_def (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) :
    T.equivariantCommutant hinv =
      {A | A ∈ T.π.commutant ∧
        ∀ g : G, A.comp (T.equivariantUnitaryCLM hinv g) =
          (T.equivariantUnitaryCLM hinv g).comp A} := rfl

@[simp, grind =]
lemma mem_equivariantCommutant_iff {T : GNSTriple φ H} {hinv : IsAutInvariant G φ}
    {A : H →L[ℂ] H} :
    A ∈ T.equivariantCommutant hinv ↔
      A ∈ T.π.commutant ∧
        ∀ g : G, A.comp (T.equivariantUnitaryCLM hinv g) =
          (T.equivariantUnitaryCLM hinv g).comp A := Iff.rfl

/-- The identity continuous linear map belongs to `T.equivariantCommutant hinv`. -/
lemma id_mem_equivariantCommutant (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) :
    ContinuousLinearMap.id ℂ H ∈ T.equivariantCommutant hinv := ⟨T.π.id_mem_commutant, fun _ ↦ rfl⟩

/-- The multiplicative identity operator `1 : H →L[ℂ] H` belongs to
`T.equivariantCommutant hinv`. -/
lemma one_mem_equivariantCommutant (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) :
    (1 : H →L[ℂ] H) ∈ T.equivariantCommutant hinv := T.id_mem_equivariantCommutant hinv

/-- Every complex scalar multiple of the identity operator belongs to
`T.equivariantCommutant hinv`. -/
lemma smul_id_mem_equivariantCommutant (T : GNSTriple φ H) (hinv : IsAutInvariant G φ) (c : ℂ) :
    c • ContinuousLinearMap.id ℂ H ∈ T.equivariantCommutant hinv :=
  ⟨T.π.smul_id_mem_commutant c, fun _ ↦ by ext x; simp⟩

/-- The equivariant commutant `T.equivariantCommutant hinv` is closed under addition. -/
lemma add_mem_equivariantCommutant {T : GNSTriple φ H} {hinv : IsAutInvariant G φ}
    {A B : H →L[ℂ] H} (hA : A ∈ T.equivariantCommutant hinv)
    (hB : B ∈ T.equivariantCommutant hinv) : A + B ∈ T.equivariantCommutant hinv :=
  ⟨ContRepresentation.add_mem_commutant hA.1 hB.1, fun g ↦ by
    rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hA.2 g, hB.2 g]⟩

/-- The equivariant commutant `T.equivariantCommutant hinv` is closed under subtraction. -/
lemma sub_mem_equivariantCommutant {T : GNSTriple φ H} {hinv : IsAutInvariant G φ}
    {A B : H →L[ℂ] H} (hA : A ∈ T.equivariantCommutant hinv)
    (hB : B ∈ T.equivariantCommutant hinv) : A - B ∈ T.equivariantCommutant hinv :=
  ⟨ContRepresentation.sub_mem_commutant hA.1 hB.1, fun g ↦ by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hA.2 g, hB.2 g]⟩

/-- The equivariant commutant `T.equivariantCommutant hinv` is closed under complex scalar
multiplication. -/
lemma smul_mem_equivariantCommutant {T : GNSTriple φ H} {hinv : IsAutInvariant G φ}
    {A : H →L[ℂ] H} (hA : A ∈ T.equivariantCommutant hinv) (c : ℂ) :
    c • A ∈ T.equivariantCommutant hinv :=
  ⟨ContRepresentation.smul_mem_commutant hA.1 c, fun g ↦ by
    ext x; simpa using congrArg (c • ·) (DFunLike.congr_fun (hA.2 g) x)⟩

/-- The equivariant commutant `T.equivariantCommutant hinv` is closed under operator composition. -/
lemma comp_mem_equivariantCommutant {T : GNSTriple φ H} {hinv : IsAutInvariant G φ}
    {A B : H →L[ℂ] H} (hA : A ∈ T.equivariantCommutant hinv)
    (hB : B ∈ T.equivariantCommutant hinv) : A.comp B ∈ T.equivariantCommutant hinv :=
  ⟨ContRepresentation.comp_mem_commutant hA.1 hB.1, fun g ↦ by
    rw [ContinuousLinearMap.comp_assoc, hB.2 g, ← ContinuousLinearMap.comp_assoc, hA.2 g,
      ContinuousLinearMap.comp_assoc]⟩

/-- The equivariant commutant `T.equivariantCommutant hinv` is closed under Hilbert-space
adjoints. -/
lemma adjoint_mem_equivariantCommutant {T : GNSTriple φ H} {hinv : IsAutInvariant G φ}
    {A : H →L[ℂ] H} (hA : A ∈ T.equivariantCommutant hinv) :
    ContinuousLinearMap.adjoint A ∈ T.equivariantCommutant hinv :=
  ⟨T.isUnitary.adjoint_mem_commutant hA.1, fun g ↦ by
    simpa [ContinuousLinearMap.adjoint_comp, T.adjoint_equivariantUnitaryCLM hinv] using
      (congrArg ContinuousLinearMap.adjoint (hA.2 g⁻¹)).symm⟩

end EquivariantUnitaryAndCommutant

section RadonNikodym

variable {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Commutant matrix coefficient
$\psi_A(\gamma) = \langle \xi, A(\pi(\gamma)\xi) \rangle_{\mathbb{C}}$ of $A \in \mathcal{B}(H)$
with respect to a cyclic unitary group GNS triple $T = (\pi, \xi)$. -/
def commutantMatrixCoeff (T : GNSTriple φ H) (A : H →L[ℂ] H) (γ : Γ) : ℂ := ⟪T.ξ, A (T.π γ T.ξ)⟫_ℂ

lemma commutantMatrixCoeff_def (T : GNSTriple φ H) (A : H →L[ℂ] H) :
    T.commutantMatrixCoeff A = fun γ : Γ ↦ ⟪T.ξ, A (T.π γ T.ξ)⟫_ℂ := rfl

@[simp, grind =]
lemma commutantMatrixCoeff_apply (T : GNSTriple φ H) (A : H →L[ℂ] H) (γ : Γ) :
    T.commutantMatrixCoeff A γ = ⟪T.ξ, A (T.π γ T.ξ)⟫_ℂ := rfl

/-- Expresses `Group.GNSTriple.commutantMatrixCoeff` via
`ContinuousLinearMap.innerPositiveLinearMap ℂ T.ξ`. -/
lemma commutantMatrixCoeff_eq_innerPositiveLinearMap (T : GNSTriple φ H) (A : H →L[ℂ] H) (γ : Γ) :
    T.commutantMatrixCoeff A γ =
      ContinuousLinearMap.innerPositiveLinearMap ℂ T.ξ (A.comp (T.π γ)) := by simp

/-- For any operator $A \in \pi(\Gamma)'$, the diagonal matrix coefficient at $A\xi$ coincides with
the commutant matrix coefficient of $A^\dagger A$. -/
lemma diagMatrixCoeff_apply_ξ_eq_commutantMatrixCoeff (T : GNSTriple φ H) {A : H →L[ℂ] H}
    (hA : A ∈ T.π.commutant) :
    T.π.diagMatrixCoeff (A T.ξ) =
      T.commutantMatrixCoeff ((ContinuousLinearMap.adjoint A).comp A) := by
  ext γ
  rw [ContRepresentation.diagMatrixCoeff_apply, commutantMatrixCoeff_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContRepresentation.mem_commutant_iff_apply.mp hA γ T.ξ]

/-- Evaluating `Group.GNSTriple.commutantMatrixCoeff` on $c \cdot I_H$ yields $c \cdot \varphi$. -/
lemma commutantMatrixCoeff_smul_id (T : GNSTriple φ H) (c : ℂ) :
    T.commutantMatrixCoeff (c • ContinuousLinearMap.id ℂ H) = c • φ := by
  ext γ; simp [commutantMatrixCoeff_apply, inner_smul_right, T.inner_π_ξ]

@[simp, grind =]
lemma commutantMatrixCoeff_one (T : GNSTriple φ H) : T.commutantMatrixCoeff 1 = φ := by
  ext γ; simp [commutantMatrixCoeff_apply, T.inner_π_ξ]

/-- If $A \in \pi(\Gamma)'$ satisfies $0 \le A$ in the Loewner order, then $\psi_A$ is of positive
type on $\Gamma$. -/
theorem isPositiveType_commutantMatrixCoeff (T : GNSTriple φ H) {A : H →L[ℂ] H}
    (hA : A ∈ T.π.commutant) (hpos : 0 ≤ A) : IsPositiveType (T.commutantMatrixCoeff A) := by
  rw [isPositiveType_iff]; intro n g c
  have hApos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hpos
  have h_sum :
      (∑ i : Fin n, ∑ j : Fin n, c i * star (c j) * T.commutantMatrixCoeff A ((g j)⁻¹ * g i)) =
        ⟪∑ i : Fin n, c i • T.π (g i) T.ξ, A (∑ i : Fin n, c i • T.π (g i) T.ξ)⟫_ℂ := by
    rw [map_sum, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h_comm : T.commutantMatrixCoeff A ((g j)⁻¹ * g i) =
        ⟪T.π (g j) T.ξ, A (T.π (g i) T.ξ)⟫_ℂ := by
      rw [commutantMatrixCoeff_apply, T.inner_π_left,
        ← ContRepresentation.mem_commutant_iff_apply.mp hA (g j)⁻¹, ← T.π_mul_apply]
    simp only [map_smul, inner_smul_left, inner_smul_right, h_comm, Complex.star_def]; ring
  rw [h_sum]
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp (hApos.inner_nonneg_right _)
  exact ⟨him.symm, hre⟩

/-- If $A \in \pi(\Gamma)'$ satisfies $A \le 1$ in the Loewner order, then $\psi_A$ is dominated by
$\varphi$ in the positive-type order. -/
theorem isDominated_commutantMatrixCoeff (T : GNSTriple φ H) {A : H →L[ℂ] H}
    (hA : A ∈ T.π.commutant) (hle : A ≤ 1) :
    IsPositiveTypeDominated φ (T.commutantMatrixCoeff A) := by
  have h_sub : φ - T.commutantMatrixCoeff A = T.commutantMatrixCoeff (1 - A) := by
    ext γ; simp [commutantMatrixCoeff_apply, inner_sub_right, T.inner_π_ξ]
  rw [isPositiveTypeDominated_iff, h_sub]
  exact T.isPositiveType_commutantMatrixCoeff
    (ContRepresentation.sub_mem_commutant T.π.one_mem_commutant hA) (sub_nonneg.mpr hle)

/-- The assignment $A \mapsto \psi_A$ is injective on `T.π.commutant`. -/
theorem commutantMatrixCoeff_injOn (T : GNSTriple φ H) :
    Set.InjOn T.commutantMatrixCoeff T.π.commutant := by
  intro A₁ hA₁ A₂ hA₂ h_eq
  refine T.ext_of_mem_commutant hA₁ hA₂ (T.eq_of_inner_π_ξ_eq fun γ ↦ ?_)
  rw [← inner_conj_symm (A₁ T.ξ), ← inner_conj_symm (A₂ T.ξ), T.inner_π_left, T.inner_π_left,
    ← ContRepresentation.mem_commutant_iff_apply.mp hA₁ γ⁻¹ T.ξ,
    ← ContRepresentation.mem_commutant_iff_apply.mp hA₂ γ⁻¹ T.ξ]
  exact congrArg (starRingEnd ℂ) (congrFun h_eq γ⁻¹)

/-- Contracting GNS Radon–Nikodym intertwiner $J_\psi : H \to_L[\mathbb{C}] \mathcal{H}_\psi$ from
$T$ into `TauCeti`'s Kolmogorov GNS Hilbert space `hψ.gnsSpace`, extending
$\pi(\gamma)\xi \mapsto k_\gamma^\psi$. -/
noncomputable def radonNikodymIntertwiner (T : GNSTriple φ H) {ψ : Γ → ℂ}
    (hψ : IsPositiveType ψ) : H →L[ℂ] hψ.gnsSpace :=
  (Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector).extendOfNorm
    (T.π.orbitLinearCombination T.ξ)

lemma radonNikodymIntertwiner_def (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ) :
    T.radonNikodymIntertwiner hψ =
      (Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector).extendOfNorm
        (T.π.orbitLinearCombination T.ξ) := rfl

private lemma norm_gnsVector_linearCombination_le (T : GNSTriple φ H) {ψ : Γ → ℂ}
    (hψ : IsPositiveType ψ) (hdom : IsPositiveTypeDominated φ ψ) (c : Γ →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector c‖ ≤
      1 * ‖T.π.orbitLinearCombination T.ξ c‖ := by
  have h_in_ψ : ⟪Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector c,
        Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector c⟫_ℂ =
        c.sum fun α a ↦ c.sum fun β b ↦ star a * b * ψ (α⁻¹ * β) := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, Matrix.PosSemidef.inner_gnsVector, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [Complex.star_def]; ring
  have hre_sub : 0 ≤ (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * (φ - ψ) (α⁻¹ * β)).re := by
    have h_eq : (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * (φ - ψ) (α⁻¹ * β)) =
        c.sum fun α a ↦ c.sum fun β b ↦ star a * (φ - ψ) (α⁻¹ * β) * b :=
      Finsupp.sum_congr fun _ _ ↦ Finsupp.sum_congr fun _ _ ↦ by ring
    exact h_eq ▸ (Complex.nonneg_iff.mp
      (((isPositiveTypeDominated_iff φ ψ).mp hdom).posSemidef_inv_mul.2 c)).1
  have h_decomp : (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * φ (α⁻¹ * β)) =
      (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * ψ (α⁻¹ * β)) +
        (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * (φ - ψ) (α⁻¹ * β)) := by
    rw [← Finsupp.sum_add]; refine Finsupp.sum_congr fun _ _ ↦ ?_
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ ↦ by simp only [Pi.sub_apply]; ring
  have h_sq_ψ : ‖Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector c‖ ^ 2 =
      (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * ψ (α⁻¹ * β)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h_in_ψ]; rfl
  have h_sq_φ : ‖T.π.orbitLinearCombination T.ξ c‖ ^ 2 =
      (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * φ (α⁻¹ * β)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), T.inner_orbitLinearCombination_ξ]; rfl
  rw [one_mul]
  have h_sq_le : ‖Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector c‖ ^ 2 ≤
      ‖T.π.orbitLinearCombination T.ξ c‖ ^ 2 := by
    rw [h_sq_ψ, h_sq_φ, h_decomp, Complex.add_re]; linarith
  nlinarith [norm_nonneg (Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector c),
    norm_nonneg (T.π.orbitLinearCombination T.ξ c)]

/-- When $\psi$ is dominated by $\varphi$, `T.radonNikodymIntertwiner hψ` maps each orbit vector
$\pi(\gamma)\xi$ to the Kolmogorov GNS feature vector `gnsVector γ`. -/
lemma radonNikodymIntertwiner_π_ξ (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ)
    (hdom : IsPositiveTypeDominated φ ψ) (γ : Γ) :
    T.radonNikodymIntertwiner hψ (T.π γ T.ξ) = hψ.posSemidef_inv_mul.gnsVector γ := by
  simpa [radonNikodymIntertwiner_def] using
    (Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector).extendOfNorm_eq
      T.denseRange_orbitLinearCombination
      ⟨1, T.norm_gnsVector_linearCombination_le hψ hdom⟩ (Finsupp.single γ 1)

/-- When $\psi$ is dominated by $\varphi$, `T.radonNikodymIntertwiner hψ` intertwines $\pi$ with
`hψ.posSemidef_inv_mul.gnsRepresentation`. -/
lemma radonNikodymIntertwiner_intertwines (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ)
    (hdom : IsPositiveTypeDominated φ ψ) (γ : Γ) :
    (T.radonNikodymIntertwiner hψ).comp (T.π γ) =
      (hψ.posSemidef_inv_mul.gnsRepresentation γ).comp (T.radonNikodymIntertwiner hψ) :=
  T.ext_of_cyclic fun _ ↦ by
    simp only [ContinuousLinearMap.comp_apply, ← T.π_mul_apply,
      T.radonNikodymIntertwiner_π_ξ hψ hdom, Matrix.PosSemidef.gnsRepresentation_gnsVector]

/-- When $\psi$ is dominated by $\varphi$, `T.radonNikodymIntertwiner hψ` is a contraction. -/
lemma norm_radonNikodymIntertwiner_le_one (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ)
    (hdom : IsPositiveTypeDominated φ ψ) : ‖T.radonNikodymIntertwiner hψ‖ ≤ 1 :=
  (Finsupp.linearCombination ℂ hψ.posSemidef_inv_mul.gnsVector).opNorm_extendOfNorm_le
    T.denseRange_orbitLinearCombination zero_le_one
    (T.norm_gnsVector_linearCombination_le hψ hdom)

/-- The GNS *Radon–Nikodym operator* $A_\psi = J_\psi^\dagger J_\psi \in \mathcal{B}(H)$ associated
to a function $\psi : \Gamma \to \mathbb{C}$ of positive type with respect to $T$. -/
noncomputable def radonNikodymOp (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ) :
    H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint (T.radonNikodymIntertwiner hψ)).comp
    (T.radonNikodymIntertwiner hψ)

lemma radonNikodymOp_def (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ) :
    T.radonNikodymOp hψ =
      (ContinuousLinearMap.adjoint (T.radonNikodymIntertwiner hψ)).comp
        (T.radonNikodymIntertwiner hψ) := rfl

/-- For $\psi$ of positive type and dominated by $\varphi$, `T.radonNikodymOp hψ` belongs to
`T.π.commutant`. -/
theorem radonNikodymOp_mem_commutant (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ)
    (hdom : IsPositiveTypeDominated φ ψ) : T.radonNikodymOp hψ ∈ T.π.commutant := by
  let f : ContIntertwiningMap T.π hψ.posSemidef_inv_mul.gnsRepresentation :=
    { toContinuousLinearMap := T.radonNikodymIntertwiner hψ
      isIntertwining' := T.radonNikodymIntertwiner_intertwines hψ hdom }
  let g := (f.adjoint T.isUnitary hψ.posSemidef_inv_mul.isUnitary_gnsRepresentation).comp f
  intro γ; simpa [g, f, radonNikodymOp_def] using g.isIntertwining' γ

/-- The GNS Radon–Nikodym operator `T.radonNikodymOp hψ` satisfies $0 \le A_\psi$ in the Loewner
partial order. -/
theorem radonNikodymOp_nonneg (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ) :
    0 ≤ T.radonNikodymOp hψ :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.isPositive_adjoint_comp_self (T.radonNikodymIntertwiner hψ))

/-- For $\psi$ of positive type and dominated by $\varphi$, `T.radonNikodymOp hψ` satisfies
$A_\psi \le 1$ in the Loewner partial order. -/
theorem radonNikodymOp_le_one (T : GNSTriple φ H) {ψ : Γ → ℂ} (hψ : IsPositiveType ψ)
    (hdom : IsPositiveTypeDominated φ ψ) : T.radonNikodymOp hψ ≤ 1 := by
  have h_adj_norm : ‖ContinuousLinearMap.adjoint (T.radonNikodymIntertwiner hψ)‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact T.norm_radonNikodymIntertwiner_le_one hψ hdom
  simpa [radonNikodymOp_def, ContinuousLinearMap.adjoint_adjoint] using
    (ContinuousLinearMap.self_comp_adjoint_le_one_iff
      (ContinuousLinearMap.adjoint (T.radonNikodymIntertwiner hψ))).mpr h_adj_norm

/-- For $\psi$ of positive type and dominated by $\varphi$, the commutant matrix coefficient of
`T.radonNikodymOp hψ` reproduces $\psi$. -/
theorem commutantMatrixCoeff_radonNikodymOp (T : GNSTriple φ H) {ψ : Γ → ℂ}
    (hψ : IsPositiveType ψ) (hdom : IsPositiveTypeDominated φ ψ) :
    T.commutantMatrixCoeff (T.radonNikodymOp hψ) = ψ := by
  ext γ
  rw [commutantMatrixCoeff_apply, radonNikodymOp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  have h1 := T.radonNikodymIntertwiner_π_ξ hψ hdom 1
  rw [T.π_one_apply] at h1
  rw [h1, T.radonNikodymIntertwiner_π_ξ hψ hdom γ, Matrix.PosSemidef.inner_gnsVector, inv_one,
    one_mul]

/-- **Loewner-interval GNS Radon–Nikodym bijection**: for any cyclic unitary group GNS triple $T$
for $\varphi : \Gamma \to \mathbb{C}$, the assignment $A \mapsto \psi_A$ restricts to a canonical
bijection between $\{A \in \pi(\Gamma)' \mid 0 \le A \le 1\}$ and the order interval of functions of
positive type on $\Gamma$ dominated by $\varphi$. -/
noncomputable def commutantIntervalEquivDominated (T : GNSTriple φ H) :
    {A : H →L[ℂ] H // A ∈ T.π.commutant ∧ 0 ≤ A ∧ A ≤ 1} ≃
      {ψ : Γ → ℂ // IsPositiveType ψ ∧ IsPositiveTypeDominated φ ψ} where
  toFun A := ⟨T.commutantMatrixCoeff A.1,
    T.isPositiveType_commutantMatrixCoeff A.2.1 A.2.2.1,
    T.isDominated_commutantMatrixCoeff A.2.1 A.2.2.2⟩
  invFun ψ := ⟨T.radonNikodymOp ψ.2.1,
    T.radonNikodymOp_mem_commutant ψ.2.1 ψ.2.2,
    T.radonNikodymOp_nonneg ψ.2.1,
    T.radonNikodymOp_le_one ψ.2.1 ψ.2.2⟩
  left_inv A := Subtype.ext <| T.commutantMatrixCoeff_injOn
    (T.radonNikodymOp_mem_commutant
      (T.isPositiveType_commutantMatrixCoeff A.2.1 A.2.2.1)
      (T.isDominated_commutantMatrixCoeff A.2.1 A.2.2.2)) A.2.1
    (T.commutantMatrixCoeff_radonNikodymOp
      (T.isPositiveType_commutantMatrixCoeff A.2.1 A.2.2.1)
      (T.isDominated_commutantMatrixCoeff A.2.1 A.2.2.2))
  right_inv ψ := Subtype.ext (T.commutantMatrixCoeff_radonNikodymOp ψ.2.1 ψ.2.2)

@[simp, grind =]
lemma commutantIntervalEquivDominated_apply (T : GNSTriple φ H)
    (A : {A : H →L[ℂ] H // A ∈ T.π.commutant ∧ 0 ≤ A ∧ A ≤ 1}) :
    (T.commutantIntervalEquivDominated A).1 = T.commutantMatrixCoeff A.1 := rfl

@[simp, grind =]
lemma commutantIntervalEquivDominated_symm_apply (T : GNSTriple φ H)
    (ψ : {ψ : Γ → ℂ // IsPositiveType ψ ∧ IsPositiveTypeDominated φ ψ}) :
    (T.commutantIntervalEquivDominated.symm ψ).1 = T.radonNikodymOp ψ.2.1 := rfl

/-- **Existence and uniqueness of the GNS Radon–Nikodym operator**: for every function
$\psi : \Gamma \to \mathbb{C}$ of positive type dominated by $\varphi$, there exists a unique
operator $A \in \pi(\Gamma)'$ satisfying $0 \le A \le 1$ in the Loewner order and
$\psi_A = \psi$. -/
theorem existsUnique_commutant_of_dominated (T : GNSTriple φ H) {ψ : Γ → ℂ}
    (hψ : IsPositiveType ψ) (hdom : IsPositiveTypeDominated φ ψ) :
    ∃! A : H →L[ℂ] H,
      A ∈ T.π.commutant ∧ (0 ≤ A ∧ A ≤ 1) ∧ T.commutantMatrixCoeff A = ψ := by
  refine ⟨T.radonNikodymOp hψ,
    ⟨T.radonNikodymOp_mem_commutant hψ hdom,
      ⟨T.radonNikodymOp_nonneg hψ, T.radonNikodymOp_le_one hψ hdom⟩,
      T.commutantMatrixCoeff_radonNikodymOp hψ hdom⟩, ?_⟩
  rintro A ⟨hA, _, hcoeff⟩
  exact T.commutantMatrixCoeff_injOn hA (T.radonNikodymOp_mem_commutant hψ hdom)
    (hcoeff.trans (T.commutantMatrixCoeff_radonNikodymOp hψ hdom).symm)

end RadonNikodym

end GNSTriple

end Group

section Witnesses

/-- Non-tautology witness on the two-dimensional complex Hilbert space
$\mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,2)$: there exist a unitary representation of
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ and a bounded linear operator outside its
commutant. -/
lemma ContRepresentation.exists_not_mem_commutant_zmod2 :
    ∃ (π : ContRepresentation ℂ (Multiplicative (ZMod 2)) (EuclideanSpace ℂ (Fin 2)))
      (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      π.IsUnitary ∧ A ∉ π.commutant := by
  let e : EuclideanSpace ℂ (Fin 2) ≃L[ℂ] (Fin 2 → ℂ) := PiLp.continuousLinearEquiv 2 ℂ _
  let S₀ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.proj 0 else -(ContinuousLinearMap.proj 1)
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp (S₀.comp e.toContinuousLinearMap)
  have hS_sq : S.comp S = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    ext v i; fin_cases i <;> simp [S, S₀, e]
  let π : ContRepresentation ℂ (Multiplicative (ZMod 2)) (EuclideanSpace ℂ (Fin 2)) := .ofMonoidHom
      { toFun g := if Multiplicative.toAdd g = 0 then ContinuousLinearMap.id ℂ _ else S
        map_one' := rfl
        map_mul' g h := by
          have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
          have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          rcases h2 (Multiplicative.toAdd g) with hg | hg <;>
            rcases h2 (Multiplicative.toAdd h) with hh | hh <;>
            simp [toAdd_mul, hg, hh, h11, ContinuousLinearMap.mul_def, hS_sq] }
  let A₀ : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) :=
    ContinuousLinearMap.pi fun i ↦
      if i = 0 then ContinuousLinearMap.proj 1 else ContinuousLinearMap.proj 0
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    e.symm.toContinuousLinearMap.comp (A₀.comp e.toContinuousLinearMap)
  refine ⟨π, A, (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦ ?_, fun hcomm ↦ ?_⟩
  · have hπg : π g = if Multiplicative.toAdd g = 0 then ContinuousLinearMap.id ℂ _ else S := rfl
    rw [hπg]; split_ifs
    · simp
    · rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, S, S₀, e]
  · have h1 := DFunLike.congr_fun (hcomm (Multiplicative.ofAdd 1))
      (e.symm fun i ↦ if i = 0 then 1 else 0)
    have hπ1 : π (Multiplicative.ofAdd 1) = S := by
      have hne : (1 : ZMod 2) ≠ 0 := by decide
      change (if (1 : ZMod 2) = 0 then ContinuousLinearMap.id ℂ _ else S) = S; simp [hne]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hπ1] at h1
    have h2 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) h1
    simp [S, S₀, A, A₀, e] at h2; norm_num at h2

end Witnesses
