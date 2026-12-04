module

public import PaperLib.Analysis.VonNeumannAlgebra.NormalTraceTomita

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Hardy-Space Orthogonal Decomposition and Arveson's Canonical Subdiagonal Envelope

This module develops **under standard Lean axioms** the diagonal $*$-subalgebra `subdiagonalDiag`,
the mean-zero
ideal `subdiagonalZero`, the tracial GNS Hardy and diagonal subspaces (`gnsHardySpace`,
`gnsHardyZeroSpace`, `gnsDiagSpace`, `gnsHardyZeroConjSpace`), the three-summand Hardy orthogonal
decomposition of $L^2(M, \tau)$, and Arveson's canonical maximal subdiagonal envelope
`subdiagonalEnvelope` / `subdiagonalEnvelopeSubalgebra` (Arveson, *Analyticity in operator
algebras*, Amer. J. Math. **89** (1967), 578–642, Section 2.2 and Section 4.1–4.2).

## Main declarations

* `VonNeumannAlgebra.subdiagonalDiag`, `VonNeumannAlgebra.subdiagonalZero`:
  the diagonal $*$-subalgebra $\mathcal{D} = \mathcal{A} \cap \mathcal{A}^*$ and mean-zero
  two-sided $\mathcal{A}$-ideal $\mathcal{A}_0 = \{a \in \mathcal{A} : \Phi(a) = 0\}$.
* `VonNeumannAlgebra.gnsHardySpace`, `VonNeumannAlgebra.gnsHardyZeroSpace`,
  `VonNeumannAlgebra.gnsDiagSpace`, `VonNeumannAlgebra.gnsHardyZeroConjSpace`:
  the closed GNS subspaces $H^2$, $H^2_0$, $L^2(\mathcal{D})$, and
  $\overline{\{L(y^*)\Omega : y \in \mathcal{A}_0\}}$ in a tracial GNS representation.
* `VonNeumannAlgebra.map_gnsHardyZeroSpace_eq_gnsHardyZeroConjSpace`,
  `VonNeumannAlgebra.gnsHardySpace_eq_sup`,
  `VonNeumannAlgebra.gnsDiagSpace_sup_gnsHardyZeroSpace_sup_conj_eq_top`,
  `VonNeumannAlgebra.orthogonal_gnsHardySpace_eq`,
  `VonNeumannAlgebra.orthogonal_gnsHardyZeroSpace_eq`,
  `VonNeumannAlgebra.starProjection_gnsDiagSpace_orbit`:
  pairwise orthogonality and direct-sum decompositions of $L^2(\mathcal{D})$, $H^2_0$, and
  $J(H^2_0)$, orthogonal-complement identifications $(H^2)^\perp = J(H^2_0)$ and
  $(H^2_0)^\perp = J(H^2)$, and $e_{\mathcal{D}}(L(x)\Omega) = L(\Phi(x))\Omega$.
* `VonNeumannAlgebra.subdiagonalEnvelope`, `VonNeumannAlgebra.subdiagonalEnvelopeSubalgebra`,
  `VonNeumannAlgebra.mem_subdiagonalEnvelope_iff_gns_mapsTo`:
  Arveson's canonical algebraic envelope $\mathcal{A}_{\max}$ and its GNS invariant-subspace
  characterization $L(x)(H^2) \subseteq H^2 \land L(x)(H^2_0) \subseteq H^2_0$.
* `VonNeumannAlgebra.isMaximalSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra`,
  `VonNeumannAlgebra.isMaximalSubdiagonalAlgebra_iff_eq_subdiagonalEnvelope`,
  `VonNeumannAlgebra.existsUnique_isMaximalSubdiagonalAlgebra_le`,
  `VonNeumannAlgebra.isUltraweakClosed_max_of_isFiniteSubdiagonalAlgebra`:
  ultraweak closedness, diagonal range inclusion, uniqueness of the maximal subdiagonal envelope,
  and the characterization $\mathcal{A}$ maximal $\iff \mathcal{A} = \mathcal{A}_{\max}$.
-/

@[expose] public section

open Filter Topology TauCeti
open scoped InnerProductSpace InnerProduct ComplexOrder ENNReal NNReal Pointwise Ring

namespace VonNeumannAlgebra

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Diagonal $*$-Subalgebra, Mean-Zero Ideal, and Algebraic Envelope -/

section AlgebraicDefinitions

variable {M : VonNeumannAlgebra H}

/-- The diagonal unital $*$-subalgebra $\mathcal{D} = \mathcal{A} \cap \mathcal{A}^*$ of a unital
subalgebra `A : Subalgebra ℂ M` of a concrete von Neumann algebra `M`. -/
noncomputable def subdiagonalDiag (A : Subalgebra ℂ M) : StarSubalgebra ℂ M where
  toSubalgebra :=
    { carrier := {d : M | d ∈ A ∧ star d ∈ A}
      one_mem' := ⟨one_mem A, by simp⟩
      mul_mem' := fun hx hy ↦ ⟨mul_mem hx.1 hy.1, by rw [star_mul]; exact mul_mem hy.2 hx.2⟩
      zero_mem' := ⟨zero_mem A, by simp⟩
      add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, by rw [star_add]; exact add_mem hx.2 hy.2⟩
      algebraMap_mem' := fun c ↦
        ⟨A.algebraMap_mem c, by
          rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one,
            ← Algebra.algebraMap_eq_smul_one]
          exact A.algebraMap_mem (star c)⟩ }
  star_mem' hx := ⟨hx.2, by simpa using hx.1⟩

theorem subdiagonalDiag_def (A : Subalgebra ℂ M) :
    (M.subdiagonalDiag A : Set M) = {d : M | d ∈ A ∧ star d ∈ A} := rfl

@[simp, grind =] theorem mem_subdiagonalDiag_iff {A : Subalgebra ℂ M} {d : M} :
    d ∈ M.subdiagonalDiag A ↔ d ∈ A ∧ star d ∈ A := Iff.rfl

/-- The diagonal $*$-subalgebra `M.subdiagonalDiag A` is contained in `A`. -/
theorem subdiagonalDiag_le (A : Subalgebra ℂ M) :
    (M.subdiagonalDiag A).toSubalgebra ≤ A := fun _ hd ↦ hd.1

/-- Monotonicity of `subdiagonalDiag` under inclusion of subalgebras. -/
theorem subdiagonalDiag_mono {A B : Subalgebra ℂ M} (h : A ≤ B) :
    M.subdiagonalDiag A ≤ M.subdiagonalDiag B := fun _ hd ↦ ⟨h hd.1, h hd.2⟩

/-- If `A` is norm-closed in `M`, then `M.subdiagonalDiag A` is norm-closed in `M`. -/
theorem isClosed_subdiagonalDiag {A : Subalgebra ℂ M} (hA : IsClosed (A : Set M)) :
    IsClosed (M.subdiagonalDiag A : Set M) := hA.inter (hA.preimage continuous_star)

/-- If `A` is ultraweakly closed in `M`, then `M.subdiagonalDiag A` is ultraweakly closed in `M`. -/
theorem isUltraweakClosed_subdiagonalDiag {A : Subalgebra ℂ M}
    (hA : M.IsUltraweakClosed (A : Set M)) : M.IsUltraweakClosed (M.subdiagonalDiag A : Set M) :=
  hA.inter (hA.preimage continuous_star)

/-- For any subdiagonal algebra `(M, Φ, A)`, `Φ` maps `A` into `M.subdiagonalDiag A`. -/
theorem IsSubdiagonalAlgebra.map_mem_subdiagonalDiag {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M}
    (hA : M.IsSubdiagonalAlgebra Φ A) {a : M} (ha : a ∈ A) : Φ a ∈ M.subdiagonalDiag A :=
  hA.2.2.2 a ha

/-- For any subdiagonal algebra `(M, Φ, A)`, `Φ` fixes every element of `M.subdiagonalDiag A`. -/
theorem IsSubdiagonalAlgebra.apply_eq_self_of_mem_subdiagonalDiag {Φ : M →ₚ[ℂ] M}
    {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A) {d : M}
    (hd : d ∈ M.subdiagonalDiag A) : Φ d = d :=
  hA.apply_eq_self_of_mem_diag hd.1 hd.2

/-- When `M.subdiagonalDiag A` is ultraweakly closed in `M`, `Set.range Φ = M.subdiagonalDiag A`. -/
theorem IsSubdiagonalAlgebra.range_eq_subdiagonalDiag_of_isUltraweakClosed {Φ : M →ₚ[ℂ] M}
    {A : Subalgebra ℂ M} (hA : M.IsSubdiagonalAlgebra Φ A)
    (hclosed : M.IsUltraweakClosed (M.subdiagonalDiag A : Set M)) :
    Set.range Φ = (M.subdiagonalDiag A : Set M) := by
  refine Set.Subset.antisymm ?_ fun d hd ↦ ⟨d, hA.apply_eq_self_of_mem_subdiagonalDiag hd⟩
  rintro _ ⟨x, rfl⟩
  exact closure_minimal (fun _ h ↦ h) hclosed (hA.apply_mem_ultraweakClosure_diag x)

/-- The mean-zero subspace $\mathcal{A}_0 = \{a \in \mathcal{A} : \Phi(a) = 0\}$ of `A` wrt `Φ`. -/
noncomputable def subdiagonalZero (Φ : M →ₚ[ℂ] M) (A : Subalgebra ℂ M) : Submodule ℂ M where
  carrier := {a : M | a ∈ A ∧ Φ a = 0}
  zero_mem' := ⟨zero_mem A, map_zero Φ⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
  smul_mem' c a ha := ⟨A.smul_mem ha.1 c, by rw [map_smul, ha.2, smul_zero]⟩

theorem subdiagonalZero_def (Φ : M →ₚ[ℂ] M) (A : Subalgebra ℂ M) :
    (M.subdiagonalZero Φ A : Set M) = {a : M | a ∈ A ∧ Φ a = 0} := rfl

@[simp, grind =] theorem mem_subdiagonalZero_iff {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} {a : M} :
    a ∈ M.subdiagonalZero Φ A ↔ a ∈ A ∧ Φ a = 0 := Iff.rfl

/-- The mean-zero subspace `M.subdiagonalZero Φ A` is contained in `A`. -/
theorem subdiagonalZero_le (Φ : M →ₚ[ℂ] M) (A : Subalgebra ℂ M) :
    M.subdiagonalZero Φ A ≤ A.toSubmodule := fun _ ha ↦ ha.1

/-- Monotonicity of `subdiagonalZero` under inclusion of subalgebras. -/
theorem subdiagonalZero_mono {Φ : M →ₚ[ℂ] M} {A B : Subalgebra ℂ M} (h : A ≤ B) :
    M.subdiagonalZero Φ A ≤ M.subdiagonalZero Φ B := fun _ ha ↦ ⟨h ha.1, ha.2⟩

/-- Left ideal stability of `M.subdiagonalZero Φ A` under multiplication by elements of `A`. -/
theorem IsSubdiagonalAlgebra.mul_mem_subdiagonalZero_left {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M}
    (hA : M.IsSubdiagonalAlgebra Φ A) {a y : M} (ha : a ∈ A) (hy : y ∈ M.subdiagonalZero Φ A) :
    a * y ∈ M.subdiagonalZero Φ A :=
  ⟨A.mul_mem ha hy.1, by rw [hA.2.2.1 a ha y hy.1, hy.2, mul_zero]⟩

/-- Right ideal stability of `M.subdiagonalZero Φ A` under multiplication by elements of `A`. -/
theorem IsSubdiagonalAlgebra.mul_mem_subdiagonalZero_right {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M}
    (hA : M.IsSubdiagonalAlgebra Φ A) {y a : M} (hy : y ∈ M.subdiagonalZero Φ A) (ha : a ∈ A) :
    y * a ∈ M.subdiagonalZero Φ A :=
  ⟨A.mul_mem hy.1 ha, by rw [hA.2.2.1 y hy.1 a ha, hy.2, zero_mul]⟩

/-- Every `a ∈ A` of a subdiagonal algebra satisfies `a - Φ a ∈ M.subdiagonalZero Φ A`. -/
theorem IsSubdiagonalAlgebra.sub_apply_mem_subdiagonalZero {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M}
    (hA : M.IsSubdiagonalAlgebra Φ A) {a : M} (ha : a ∈ A) : a - Φ a ∈ M.subdiagonalZero Φ A :=
  ⟨sub_mem ha (hA.2.2.2 a ha).1, by rw [map_sub, hA.1.2.1, sub_self]⟩

/-- Arveson's canonical subdiagonal envelope
$\mathcal{A}_{\max} = \{x \in M : (\forall a \in \mathcal{A},\, \forall y \in \mathcal{A}_0,\,
\Phi(y x a) = 0) \land (\forall y \in \mathcal{A}_0,\, \Phi(x y) = 0)\}$. -/
def subdiagonalEnvelope (Φ : M →ₚ[ℂ] M) (A : Subalgebra ℂ M) : Set M :=
  {x : M | (∀ a ∈ A, ∀ y ∈ M.subdiagonalZero Φ A, Φ (y * x * a) = 0) ∧
    (∀ y ∈ M.subdiagonalZero Φ A, Φ (x * y) = 0)}

theorem subdiagonalEnvelope_def (Φ : M →ₚ[ℂ] M) (A : Subalgebra ℂ M) :
    M.subdiagonalEnvelope Φ A =
      {x : M | (∀ a ∈ A, ∀ y ∈ M.subdiagonalZero Φ A, Φ (y * x * a) = 0) ∧
        (∀ y ∈ M.subdiagonalZero Φ A, Φ (x * y) = 0)} := rfl

@[simp, grind =] theorem mem_subdiagonalEnvelope_iff {Φ : M →ₚ[ℂ] M} {A : Subalgebra ℂ M} {x : M} :
    x ∈ M.subdiagonalEnvelope Φ A ↔
      (∀ a ∈ A, ∀ y ∈ M.subdiagonalZero Φ A, Φ (y * x * a) = 0) ∧
        (∀ y ∈ M.subdiagonalZero Φ A, Φ (x * y) = 0) := Iff.rfl

/-- Every subdiagonal algebra `B` wrt `Φ` containing `A` lies in `M.subdiagonalEnvelope Φ A`. -/
theorem IsSubdiagonalAlgebra.coe_subset_subdiagonalEnvelope_of_le {Φ : M →ₚ[ℂ] M}
    {A B : Subalgebra ℂ M} (hB : M.IsSubdiagonalAlgebra Φ B) (hAB : A ≤ B) :
    (B : Set M) ⊆ M.subdiagonalEnvelope Φ A := fun _ hx ↦
  ⟨fun _ ha _ hy ↦ (hB.mul_mem_subdiagonalZero_right
      (hB.mul_mem_subdiagonalZero_right (subdiagonalZero_mono hAB hy) hx) (hAB ha)).2,
   fun _ hy ↦ (hB.mul_mem_subdiagonalZero_left hx (subdiagonalZero_mono hAB hy)).2⟩

/-- For any faithful normal projection `Φ`, `M.subdiagonalEnvelope Φ A` is ultraweakly closed. -/
theorem isUltraweakClosed_subdiagonalEnvelope {Φ : M →ₚ[ℂ] M}
    (hΦ : M.IsFaithfulNormalProjection Φ) (A : Subalgebra ℂ M) :
    M.IsUltraweakClosed (M.subdiagonalEnvelope Φ A) := by
  have hcont := hΦ.2.2.2
  let S : Set (Ultraweak M) :=
    (⋂ (a : A) (y : M.subdiagonalZero Φ A),
      {u : Ultraweak M | Ultraweak.ofElem (Φ ((y : M) * u.toElem * (a : M))) = 0}) ∩
    (⋂ y : M.subdiagonalZero Φ A,
      {u : Ultraweak M | Ultraweak.ofElem (Φ (u.toElem * (y : M))) = 0})
  have hset : (Ultraweak.toElem ⁻¹' M.subdiagonalEnvelope Φ A : Set (Ultraweak M)) = S := by
    ext u
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨Set.mem_iInter.mpr fun a ↦ Set.mem_iInter.mpr fun y ↦ ?_,
        Set.mem_iInter.mpr fun y ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun a ha y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
    · change Ultraweak.ofElem (Φ ((y : M) * u.toElem * (a : M))) = 0; rw [h1 a.1 a.2 y.1 y.2]; rfl
    · change Ultraweak.ofElem (Φ (u.toElem * (y : M))) = 0; rw [h2 y.1 y.2]; rfl
    · exact congrArg Ultraweak.toElem (Set.mem_iInter.mp (Set.mem_iInter.mp h1 ⟨a, ha⟩) ⟨y, hy⟩)
    · exact congrArg Ultraweak.toElem (Set.mem_iInter.mp h2 ⟨y, hy⟩)
  rw [isUltraweakClosed_iff, hset]
  refine IsClosed.inter (isClosed_iInter fun a ↦ isClosed_iInter fun y ↦ ?_)
    (isClosed_iInter fun y ↦ ?_)
  · exact isClosed_eq (f := fun u : Ultraweak M ↦ Ultraweak.ofElem
        (Φ (((Ultraweak.ofElem (y : M) * u) * Ultraweak.ofElem (a : M)).toElem)))
      (hcont.comp ((continuous_mul_const _).comp (continuous_const_mul _))) continuous_const
  · exact isClosed_eq (f := fun u : Ultraweak M ↦
        Ultraweak.ofElem (Φ ((u * Ultraweak.ofElem (y : M)).toElem)))
      (hcont.comp (continuous_mul_const _)) continuous_const

end AlgebraicDefinitions

/-! ### Closed GNS Hardy and Diagonal Subspaces and Orthogonal Decomposition -/

private lemma orthogonal_three_projections_residual {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (S₁ S₂ S₃ : Submodule ℂ K)
    [S₁.HasOrthogonalProjection] [S₂.HasOrthogonalProjection] [S₃.HasOrthogonalProjection]
    (h₁₂ : S₁ ≤ S₂ᗮ) (h₁₃ : S₁ ≤ S₃ᗮ) (h₂₃ : S₂ ≤ S₃ᗮ) (ξ : K) :
    (∀ v ∈ S₁,
      ⟪ξ - (S₁.starProjection ξ + S₂.starProjection ξ + S₃.starProjection ξ), v⟫_ℂ = 0) ∧
    (∀ v ∈ S₂,
      ⟪ξ - (S₁.starProjection ξ + S₂.starProjection ξ + S₃.starProjection ξ), v⟫_ℂ = 0) ∧
    (∀ v ∈ S₃,
      ⟪ξ - (S₁.starProjection ξ + S₂.starProjection ξ + S₃.starProjection ξ), v⟫_ℂ = 0) := by
  let P₁ := S₁.starProjection; let P₂ := S₂.starProjection; let P₃ := S₃.starProjection
  let ζ := ξ - (P₁ ξ + P₂ ξ + P₃ ξ)
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have h₂v := Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ ξ)
      (h₁₂ hv)
    have h₃v := Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ ξ)
      (h₁₃ hv)
    have h₁v := Submodule.inner_left_of_mem_orthogonal hv
      (Submodule.sub_starProjection_mem_orthogonal ξ)
    change ⟪ζ, v⟫_ℂ = 0
    rw [show ζ = (ξ - P₁ ξ) - P₂ ξ - P₃ ξ by dsimp [ζ]; abel,
      inner_sub_left, inner_sub_left, h₁v, h₂v, h₃v, sub_zero, sub_zero]
  · have h₁v := Submodule.inner_left_of_mem_orthogonal hv
      (h₁₂ (Submodule.starProjection_apply_mem _ ξ))
    have h₃v := Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ ξ)
      (h₂₃ hv)
    have h₂v := Submodule.inner_left_of_mem_orthogonal hv
      (Submodule.sub_starProjection_mem_orthogonal ξ)
    change ⟪ζ, v⟫_ℂ = 0
    rw [show ζ = (ξ - P₂ ξ) - P₁ ξ - P₃ ξ by dsimp [ζ]; abel,
      inner_sub_left, inner_sub_left, h₂v, h₁v, h₃v, sub_zero, sub_zero]
  · have h₁v := Submodule.inner_left_of_mem_orthogonal hv
      (h₁₃ (Submodule.starProjection_apply_mem _ ξ))
    have h₂v := Submodule.inner_left_of_mem_orthogonal hv
      (h₂₃ (Submodule.starProjection_apply_mem _ ξ))
    have h₃v := Submodule.inner_left_of_mem_orthogonal hv
      (Submodule.sub_starProjection_mem_orthogonal ξ)
    change ⟪ζ, v⟫_ℂ = 0
    rw [show ζ = (ξ - P₃ ξ) - P₁ ξ - P₂ ξ by dsimp [ζ]; abel,
      inner_sub_left, inner_sub_left, h₃v, h₁v, h₂v, sub_zero, sub_zero]

section GNSHardyDecomposition

variable {M : VonNeumannAlgebra H}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The closed GNS Hardy subspace $H^2 = \overline{\{L(a)\Omega : a \in \mathcal{A}\}}$ associated
to a unital subalgebra `A : Subalgebra ℂ M` and GNS cyclic vector `Ω`. -/
noncomputable def gnsHardySpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : Submodule ℂ K :=
  (A.toSubmodule.map ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp
    L.toLinearMap)).topologicalClosure

theorem gnsHardySpace_def (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    M.gnsHardySpace L Ω A = (A.toSubmodule.map
      ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap)).topologicalClosure :=
  rfl

theorem coe_gnsHardySpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    (M.gnsHardySpace L Ω A : Set K) = closure ((fun a : M ↦ L a Ω) '' (A : Set M)) := by
  rw [gnsHardySpace, Submodule.topologicalClosure_coe, Submodule.map_coe]; rfl

@[simp, grind =]
theorem mem_gnsHardySpace_iff (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) {ξ : K} :
    ξ ∈ M.gnsHardySpace L Ω A ↔ ξ ∈ closure ((fun a : M ↦ L a Ω) '' (A : Set M)) := by
  rw [← SetLike.mem_coe, coe_gnsHardySpace]

/-- The GNS Hardy subspace `M.gnsHardySpace L Ω A` is closed in `K`. -/
instance isClosed_gnsHardySpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    IsClosed (M.gnsHardySpace L Ω A : Set K) := Submodule.isClosed_topologicalClosure _

/-- Every orbit vector `L a Ω` with `a ∈ A` belongs to `M.gnsHardySpace L Ω A`. -/
theorem orbit_mem_gnsHardySpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) {A : Subalgebra ℂ M}
    {a : M} (ha : a ∈ A) : L a Ω ∈ M.gnsHardySpace L Ω A :=
  Submodule.le_topologicalClosure _ ⟨a, ha, rfl⟩

/-- The closed GNS diagonal subspace $L^2(\mathcal{D}) = \overline{\{L(d)\Omega : d \in
\mathcal{D}\}}$ associated to `M.subdiagonalDiag A`. -/
noncomputable def gnsDiagSpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : Submodule ℂ K :=
  ((M.subdiagonalDiag A).toSubalgebra.toSubmodule.map
    ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap)).topologicalClosure

theorem gnsDiagSpace_def (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    M.gnsDiagSpace L Ω A = ((M.subdiagonalDiag A).toSubalgebra.toSubmodule.map
      ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap)).topologicalClosure :=
  rfl

theorem coe_gnsDiagSpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    (M.gnsDiagSpace L Ω A : Set K) =
      closure ((fun d : M ↦ L d Ω) '' (M.subdiagonalDiag A : Set M)) := by
  rw [gnsDiagSpace, Submodule.topologicalClosure_coe, Submodule.map_coe]; rfl

@[simp, grind =]
theorem mem_gnsDiagSpace_iff (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) {ξ : K} :
    ξ ∈ M.gnsDiagSpace L Ω A ↔
      ξ ∈ closure ((fun d : M ↦ L d Ω) '' (M.subdiagonalDiag A : Set M)) := by
  rw [← SetLike.mem_coe, coe_gnsDiagSpace]

/-- The GNS diagonal subspace `M.gnsDiagSpace L Ω A` is closed in `K`. -/
instance isClosed_gnsDiagSpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    IsClosed (M.gnsDiagSpace L Ω A : Set K) := Submodule.isClosed_topologicalClosure _

/-- Every diagonal orbit vector `L d Ω` with `d ∈ M.subdiagonalDiag A` belongs to
`M.gnsDiagSpace L Ω A`. -/
theorem orbit_mem_gnsDiagSpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) {A : Subalgebra ℂ M}
    {d : M} (hd : d ∈ M.subdiagonalDiag A) : L d Ω ∈ M.gnsDiagSpace L Ω A :=
  Submodule.le_topologicalClosure _ ⟨d, hd, rfl⟩

/-- The cyclic vector `Ω = L 1 Ω` always belongs to `M.gnsDiagSpace L Ω A`. -/
theorem one_mem_gnsDiagSpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    Ω ∈ M.gnsDiagSpace L Ω A := by
  simpa using orbit_mem_gnsDiagSpace L Ω (one_mem (M.subdiagonalDiag A))

/-- Inclusion $L^2(\mathcal{D}) \subseteq H^2$. -/
theorem gnsDiagSpace_le_gnsHardySpace (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (A : Subalgebra ℂ M) :
    M.gnsDiagSpace L Ω A ≤ M.gnsHardySpace L Ω A :=
  Submodule.topologicalClosure_mono (Submodule.map_mono fun _ hd ↦ hd.1)

/-- The closed mean-zero GNS Hardy subspace $H^2_0 = \overline{\{L(y)\Omega : y \in
\mathcal{A}_0\}}$. -/
noncomputable def gnsHardyZeroSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : Submodule ℂ K :=
  ((M.subdiagonalZero Φ A).map
    ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap)).topologicalClosure

theorem gnsHardyZeroSpace_def (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) :
    M.gnsHardyZeroSpace Φ L Ω A = ((M.subdiagonalZero Φ A).map
      ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap)).topologicalClosure :=
  rfl

theorem coe_gnsHardyZeroSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : (M.gnsHardyZeroSpace Φ L Ω A : Set K) =
      closure ((fun y : M ↦ L y Ω) '' (M.subdiagonalZero Φ A : Set M)) := by
  rw [gnsHardyZeroSpace, Submodule.topologicalClosure_coe, Submodule.map_coe]; rfl

@[simp, grind =]
theorem mem_gnsHardyZeroSpace_iff (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) {ξ : K} :
    ξ ∈ M.gnsHardyZeroSpace Φ L Ω A ↔
      ξ ∈ closure ((fun y : M ↦ L y Ω) '' (M.subdiagonalZero Φ A : Set M)) := by
  rw [← SetLike.mem_coe, coe_gnsHardyZeroSpace]

/-- The mean-zero GNS Hardy subspace `M.gnsHardyZeroSpace Φ L Ω A` is closed in `K`. -/
instance isClosed_gnsHardyZeroSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : IsClosed (M.gnsHardyZeroSpace Φ L Ω A : Set K) :=
  Submodule.isClosed_topologicalClosure _

/-- Every mean-zero orbit vector `L y Ω` with `y ∈ M.subdiagonalZero Φ A` belongs to
`M.gnsHardyZeroSpace Φ L Ω A`. -/
theorem orbit_mem_gnsHardyZeroSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    {A : Subalgebra ℂ M} {y : M} (hy : y ∈ M.subdiagonalZero Φ A) :
    L y Ω ∈ M.gnsHardyZeroSpace Φ L Ω A := Submodule.le_topologicalClosure _ ⟨y, hy, rfl⟩

/-- Inclusion $H^2_0 \subseteq H^2$. -/
theorem gnsHardyZeroSpace_le_gnsHardySpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : M.gnsHardyZeroSpace Φ L Ω A ≤ M.gnsHardySpace L Ω A :=
  Submodule.topologicalClosure_mono (Submodule.map_mono fun _ hy ↦ hy.1)

/-- The closed conjugate mean-zero GNS subspace $\overline{\{L(y^*)\Omega : y \in
\mathcal{A}_0\}}$. -/
noncomputable def gnsHardyZeroConjSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : Submodule ℂ K :=
  (((M.subdiagonalZero Φ A).map (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap).map
    ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap)).topologicalClosure

theorem gnsHardyZeroConjSpace_def (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) :
    M.gnsHardyZeroConjSpace Φ L Ω A =
      (((M.subdiagonalZero Φ A).map (starLinearEquiv ℂ : M ≃ₗ⋆[ℂ] M).toLinearMap).map
        ((ContinuousLinearMap.apply ℂ K Ω).toLinearMap.comp L.toLinearMap)).topologicalClosure :=
  rfl

theorem coe_gnsHardyZeroConjSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : (M.gnsHardyZeroConjSpace Φ L Ω A : Set K) =
      closure ((fun y : M ↦ L (star y) Ω) '' (M.subdiagonalZero Φ A : Set M)) := by
  rw [gnsHardyZeroConjSpace, Submodule.topologicalClosure_coe, Submodule.map_coe,
    Submodule.map_coe, ← Set.image_comp]; rfl

@[simp, grind =]
theorem mem_gnsHardyZeroConjSpace_iff (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) {ξ : K} :
    ξ ∈ M.gnsHardyZeroConjSpace Φ L Ω A ↔
      ξ ∈ closure ((fun y : M ↦ L (star y) Ω) '' (M.subdiagonalZero Φ A : Set M)) := by
  rw [← SetLike.mem_coe, coe_gnsHardyZeroConjSpace]

/-- The conjugate mean-zero GNS subspace `M.gnsHardyZeroConjSpace Φ L Ω A` is closed in `K`. -/
instance isClosed_gnsHardyZeroConjSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (A : Subalgebra ℂ M) : IsClosed (M.gnsHardyZeroConjSpace Φ L Ω A : Set K) :=
  Submodule.isClosed_topologicalClosure _

/-- Every conjugate mean-zero orbit vector `L (star y) Ω` with `y ∈ M.subdiagonalZero Φ A`
belongs to `M.gnsHardyZeroConjSpace Φ L Ω A`. -/
theorem orbit_star_mem_gnsHardyZeroConjSpace (Φ : M →ₚ[ℂ] M) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    {A : Subalgebra ℂ M} {y : M} (hy : y ∈ M.subdiagonalZero Φ A) :
    L (star y) Ω ∈ M.gnsHardyZeroConjSpace Φ L Ω A :=
  Submodule.le_topologicalClosure _ ⟨star y, ⟨y, hy, rfl⟩, rfl⟩

private lemma involutive_standardJ (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (Ω : K)
    (hdense : DenseRange (fun a : M ↦ L a Ω))
    (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω) (ξ : K) :
    J (J ξ) = ξ := by
  refine hdense.induction ?_ (isClosed_eq (J.continuous.comp J.continuous) continuous_id) ξ
  rintro _ ⟨a, rfl⟩
  rw [hJ_L, hJ_L, star_star]

private lemma inner_standardJ_map {τ : M →ₚ[ℂ] ℂ} (htr : τ.IsTracialState)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω))
    (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω) (ξ η : K) :
    ⟪J ξ, J η⟫_ℂ = ⟪η, ξ⟫_ℂ := by
  refine hdense.induction ?_
    (isClosed_eq (J.continuous.inner continuous_const) (continuous_const.inner continuous_id)) ξ
  rintro _ ⟨a, rfl⟩
  refine hdense.induction ?_
    (isClosed_eq (continuous_const.inner J.continuous) (continuous_id.inner continuous_const)) η
  rintro _ ⟨b, rfl⟩
  rw [hJ_L, hJ_L, hinner, hinner, star_star, htr.map_mul_comm]

/-- In any standard GNS representation `(K, L, J, Ω)`, the anti-unitary involution `J` maps
`M.gnsHardyZeroSpace Φ L Ω A` onto `M.gnsHardyZeroConjSpace Φ L Ω A`. -/
theorem map_gnsHardyZeroSpace_eq_gnsHardyZeroConjSpace (Φ : M →ₚ[ℂ] M)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (Ω : K)
    (hdense : DenseRange (fun a : M ↦ L a Ω))
    (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω) (A : Subalgebra ℂ M) :
    (M.gnsHardyZeroSpace Φ L Ω A).map J.toLinearMap = M.gnsHardyZeroConjSpace Φ L Ω A := by
  have hJ_inv := involutive_standardJ L J Ω hdense hJ_L
  let C_conj : Submodule ℂ K :=
    (M.gnsHardyZeroConjSpace Φ L Ω A).comap J.toLinearMap
  let C_zero : Submodule ℂ K :=
    (M.gnsHardyZeroSpace Φ L Ω A).comap J.toLinearMap
  refine le_antisymm ?_ ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    refine Submodule.topologicalClosure_minimal (t := C_conj) _ ?_
      ((isClosed_gnsHardyZeroConjSpace Φ L Ω A).preimage J.continuous) hξ
    rintro _ ⟨y, hy, rfl⟩
    change J (L y Ω) ∈ M.gnsHardyZeroConjSpace Φ L Ω A
    rw [hJ_L]
    exact orbit_star_mem_gnsHardyZeroConjSpace Φ L Ω hy
  · intro η hη
    refine ⟨J η, ?_, hJ_inv η⟩
    refine Submodule.topologicalClosure_minimal (t := C_zero) _ ?_
      ((isClosed_gnsHardyZeroSpace Φ L Ω A).preimage J.continuous) hη
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    change J (L (star y) Ω) ∈ M.gnsHardyZeroSpace Φ L Ω A
    rw [hJ_L, star_star]
    exact orbit_mem_gnsHardyZeroSpace Φ L Ω hy

section FiniteHardyDecomposition

variable {Φ : M →ₚ[ℂ] M} {τ : M →ₚ[ℂ] ℂ} {A : Subalgebra ℂ M}

/-- For any finite subdiagonal algebra `(M, Φ, τ, A)`, `L^2(\mathcal{D}) ⊥ H^2_0`. -/
theorem gnsDiagSpace_le_orthogonal_gnsHardyZeroSpace (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)) :
    M.gnsDiagSpace L Ω A ≤ (M.gnsHardyZeroSpace Φ L Ω A)ᗮ := by
  rcases hfin with ⟨hA, -, -, -, hτΦ⟩
  rw [gnsHardyZeroSpace, Submodule.orthogonal_closure]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  rintro _ ⟨d, hd, rfl⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨y, hy, rfl⟩
  change ⟪L y Ω, L d Ω⟫_ℂ = 0
  rw [← inner_eq_zero_symm, hinner, ← hτΦ,
    hA.map_mul_of_mem_diag_left hd.2 (by simpa using hd.1), hy.2, mul_zero, map_zero]

/-- For any finite subdiagonal algebra `(M, Φ, τ, A)`, `H^2 ⊥ M.gnsHardyZeroConjSpace Φ L Ω A`. -/
theorem gnsHardySpace_le_orthogonal_gnsHardyZeroConjSpace
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)) :
    M.gnsHardySpace L Ω A ≤ (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ := by
  rcases hfin with ⟨hA, -, -, -, hτΦ⟩
  rw [gnsHardyZeroConjSpace, Submodule.orthogonal_closure]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  rintro _ ⟨a, ha, rfl⟩
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  change ⟪L (star y) Ω, L a Ω⟫_ℂ = 0
  rw [hinner, star_star, ← hτΦ, (hA.mul_mem_subdiagonalZero_right hy ha).2, map_zero]

/-- For any finite subdiagonal algebra `(M, Φ, τ, A)`, `L^2(\mathcal{D})` is orthogonal to
`M.gnsHardyZeroConjSpace Φ L Ω A`. -/
theorem gnsDiagSpace_le_orthogonal_gnsHardyZeroConjSpace
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)) :
    M.gnsDiagSpace L Ω A ≤ (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ :=
  (gnsDiagSpace_le_gnsHardySpace L Ω A).trans
    (gnsHardySpace_le_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner)

/-- For any finite subdiagonal algebra `(M, Φ, τ, A)`, `H^2_0` is orthogonal to
`M.gnsHardyZeroConjSpace Φ L Ω A`. -/
theorem gnsHardyZeroSpace_le_orthogonal_gnsHardyZeroConjSpace
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b)) :
    M.gnsHardyZeroSpace Φ L Ω A ≤ (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ :=
  (gnsHardyZeroSpace_le_gnsHardySpace Φ L Ω A).trans
    (gnsHardySpace_le_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner)

/-- In any tracial GNS representation of a finite subdiagonal algebra `(M, Φ, τ, A)`, the
orthogonal projections onto `L^2(\mathcal{D})`, `H^2_0`, and `M.gnsHardyZeroConjSpace Φ L Ω A`
sum to `1`. -/
theorem starProjection_gnsDiagSpace_add_eq_one (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    (M.gnsDiagSpace L Ω A).starProjection + (M.gnsHardyZeroSpace Φ L Ω A).starProjection +
      (M.gnsHardyZeroConjSpace Φ L Ω A).starProjection = 1 := by
  let D2 := M.gnsDiagSpace L Ω A
  let H2₀ := M.gnsHardyZeroSpace Φ L Ω A
  let H2n := M.gnsHardyZeroConjSpace Φ L Ω A
  have h₁₂ := gnsDiagSpace_le_orthogonal_gnsHardyZeroSpace hfin L Ω hinner
  have h₁₃ := gnsDiagSpace_le_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner
  have h₂₃ := gnsHardyZeroSpace_le_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner
  rcases hfin with ⟨hA, -, -, hτ_cont, -⟩
  ext ξ
  change (D2.starProjection ξ + H2₀.starProjection ξ) + H2n.starProjection ξ = ξ
  suffices hζ0 : ξ - (D2.starProjection ξ + H2₀.starProjection ξ + H2n.starProjection ξ) = 0 from
    (sub_eq_zero.mp hζ0).symm
  let ζ := ξ - (D2.starProjection ξ + H2₀.starProjection ξ + H2n.starProjection ξ)
  obtain ⟨hζ_D, hζ_0, hζ_n⟩ := orthogonal_three_projections_residual D2 H2₀ H2n h₁₂ h₁₃ h₂₃ ξ
  have hζ_M : ∀ x : M, ⟪ζ, L x Ω⟫_ℂ = 0 := fun x ↦ by
    have hcont_ζ := continuous_ultraweak_inner_rep τ hτ_cont L Ω hinner hdense ζ Ω
    refine hA.2.1.induction (P := fun u ↦ ⟪ζ, L u.toElem Ω⟫_ℂ = 0) ?_
      (isClosed_eq hcont_ζ continuous_const) (Ultraweak.ofElem x)
    rintro u ⟨a, ha, b, hb, hab⟩
    rw [← hab]
    have hdecomp : a + star b = Φ a + (a - Φ a) + star (Φ b) + star (b - Φ b) := by
      rw [star_sub]; abel
    have hL1 := orbit_mem_gnsDiagSpace L Ω (hA.map_mem_subdiagonalDiag ha)
    have hL2 := orbit_mem_gnsHardyZeroSpace Φ L Ω (hA.sub_apply_mem_subdiagonalZero ha)
    have hL3 := orbit_mem_gnsDiagSpace L Ω (star_mem (hA.map_mem_subdiagonalDiag hb))
    have hL4 := orbit_star_mem_gnsHardyZeroConjSpace Φ L Ω (hA.sub_apply_mem_subdiagonalZero hb)
    rw [hdecomp, map_add, map_add, map_add, add_apply, add_apply, add_apply,
      inner_add_right, inner_add_right, inner_add_right,
      hζ_D _ hL1, hζ_0 _ hL2, hζ_D _ hL3, hζ_n _ hL4, add_zero, add_zero, add_zero]
  have hζ_all : ∀ η : K, ⟪ζ, η⟫_ℂ = 0 := fun η ↦
    hdense.induction (by rintro _ ⟨x, rfl⟩; exact hζ_M x)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) η
  exact inner_self_eq_zero.mp (hζ_all ζ)

/-- In any tracial GNS representation of a finite subdiagonal algebra,
`H^2 = (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ`. -/
theorem gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    M.gnsHardySpace L Ω A = (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ := by
  refine le_antisymm (gnsHardySpace_le_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner)
    fun ξ hξ ↦ ?_
  have hsum := congrArg (fun T : K →L[ℂ] K ↦ T ξ)
    (starProjection_gnsDiagSpace_add_eq_one hfin L Ω hinner hdense)
  simp only [add_apply, one_apply_eq_self] at hsum
  rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr hξ, add_zero] at hsum; rw [← hsum]
  exact add_mem (gnsDiagSpace_le_gnsHardySpace L Ω A (Submodule.starProjection_apply_mem _ _))
    (gnsHardyZeroSpace_le_gnsHardySpace Φ L Ω A (Submodule.starProjection_apply_mem _ _))

/-- Orthogonal decomposition $H^2 = L^2(\mathcal{D}) \oplus H^2_0$. -/
theorem gnsHardySpace_eq_sup (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    M.gnsHardySpace L Ω A = M.gnsDiagSpace L Ω A ⊔ M.gnsHardyZeroSpace Φ L Ω A := by
  refine le_antisymm (fun ξ hξ ↦ ?_)
    (sup_le (gnsDiagSpace_le_gnsHardySpace L Ω A) (gnsHardyZeroSpace_le_gnsHardySpace Φ L Ω A))
  have hξ' := gnsHardySpace_le_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner hξ
  have hsum := congrArg (fun T : K →L[ℂ] K ↦ T ξ)
    (starProjection_gnsDiagSpace_add_eq_one hfin L Ω hinner hdense)
  simp only [add_apply, one_apply_eq_self] at hsum
  rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr hξ', add_zero] at hsum; rw [← hsum]
  exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem _ _)
    (Submodule.starProjection_apply_mem _ _)

/-- Three-summand orthogonal decomposition $\mathcal{K} = L^2(\mathcal{D}) \oplus H^2_0 \oplus
J(H^2_0)$. -/
theorem gnsDiagSpace_sup_gnsHardyZeroSpace_sup_conj_eq_top
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω) :
    M.gnsDiagSpace L Ω A ⊔ M.gnsHardyZeroSpace Φ L Ω A ⊔
      (M.gnsHardyZeroSpace Φ L Ω A).map J.toLinearMap = ⊤ := by
  rw [map_gnsHardyZeroSpace_eq_gnsHardyZeroConjSpace Φ L J Ω hdense hJ_L A]
  refine top_unique fun ξ _ ↦ ?_
  have hsum := congrArg (fun T : K →L[ℂ] K ↦ T ξ)
    (starProjection_gnsDiagSpace_add_eq_one hfin L Ω hinner hdense)
  simp only [add_apply, one_apply_eq_self] at hsum; rw [← hsum]
  exact Submodule.add_mem_sup
    (Submodule.add_mem_sup (Submodule.starProjection_apply_mem _ _)
      (Submodule.starProjection_apply_mem _ _))
    (Submodule.starProjection_apply_mem _ _)

/-- Orthogonal complement identification $(H^2)^\perp = J(H^2_0)$. -/
theorem orthogonal_gnsHardySpace_eq (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω) :
    (M.gnsHardySpace L Ω A)ᗮ = (M.gnsHardyZeroSpace Φ L Ω A).map J.toLinearMap := by
  rw [map_gnsHardyZeroSpace_eq_gnsHardyZeroConjSpace Φ L J Ω hdense hJ_L A,
    gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner hdense,
    Submodule.orthogonal_orthogonal]

/-- Orthogonal complement identification $(H^2_0)^\perp = J(H^2)$. -/
theorem orthogonal_gnsHardyZeroSpace_eq (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (J : K →ₗᵢ⋆[ℂ] K) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (hJ_L : ∀ a : M, J (L a Ω) = L (star a) Ω) :
    (M.gnsHardyZeroSpace Φ L Ω A)ᗮ = (M.gnsHardySpace L Ω A).map J.toLinearMap := by
  have hJ_inv := involutive_standardJ L J Ω hdense hJ_L
  have hJ_in := inner_standardJ_map hfin.2.1 L J Ω hinner hdense hJ_L
  have hH2 := gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner hdense
  have hmap := map_gnsHardyZeroSpace_eq_gnsHardyZeroConjSpace Φ L J Ω hdense hJ_L A
  ext ξ; constructor
  · intro hξ
    refine ⟨J ξ, ?_, hJ_inv ξ⟩
    change J ξ ∈ M.gnsHardySpace L Ω A
    rw [hH2, ← hmap, Submodule.mem_orthogonal]
    rintro _ ⟨η, hη, rfl⟩
    change ⟪J η, J ξ⟫_ℂ = 0
    rw [hJ_in, Submodule.inner_left_of_mem_orthogonal hη hξ]
  · rintro ⟨ζ, hζ, rfl⟩
    change ζ ∈ M.gnsHardySpace L Ω A at hζ
    rw [hH2, ← hmap, Submodule.mem_orthogonal] at hζ
    rw [Submodule.mem_orthogonal]
    intro η hη
    change ⟪η, J ζ⟫_ℂ = 0
    rw [← hJ_in (J ζ) η, hJ_inv ζ]
    exact inner_eq_zero_symm.mp (hζ (J η) ⟨η, hη, rfl⟩)

/-- For any finite subdiagonal algebra `(M, Φ, τ, A)` and `x : M`,
`L (Φ x) Ω ∈ M.gnsDiagSpace L Ω A`. -/
theorem orbit_map_mem_gnsDiagSpace (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (x : M) :
    L (Φ x) Ω ∈ M.gnsDiagSpace L Ω A := by
  rcases hfin with ⟨hA, -, -, hτ_cont, -⟩
  rw [← (M.gnsDiagSpace L Ω A).orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro ζ hζ
  have hcont_ζ := continuous_ultraweak_inner_rep τ hτ_cont L Ω hinner hdense ζ Ω
  have hsub : Ultraweak.toElem ⁻¹' {d : M | d ∈ A ∧ star d ∈ A} ⊆
      {u : Ultraweak M | ⟪ζ, L u.toElem Ω⟫_ℂ = 0} := fun u hd ↦
    Submodule.inner_left_of_mem_orthogonal (orbit_mem_gnsDiagSpace L Ω hd) hζ
  exact closure_minimal hsub (isClosed_eq hcont_ζ continuous_const)
    (hA.apply_mem_ultraweakClosure_diag x)

/-- In any tracial GNS representation of a finite subdiagonal algebra `(M, Φ, τ, A)`, the
orthogonal projection onto `L^2(\mathcal{D})` satisfies `e_D (L x Ω) = L (Φ x) Ω` for `x : M`. -/
theorem starProjection_gnsDiagSpace_orbit (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) (x : M) :
    (M.gnsDiagSpace L Ω A).starProjection (L x Ω) = L (Φ x) Ω := by
  have hmem := orbit_map_mem_gnsDiagSpace hfin L Ω hinner hdense x
  rcases hfin with ⟨hA, -, -, -, hτΦ⟩
  have horth : L x Ω - L (Φ x) Ω ∈ (M.gnsDiagSpace L Ω A)ᗮ := by
    have hcl : M.gnsDiagSpace L Ω A ≤ (Submodule.span ℂ {L x Ω - L (Φ x) Ω})ᗮ := by
      refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
      rintro _ ⟨d, hd, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      change ⟪L d Ω, L x Ω - L (Φ x) Ω⟫_ℂ = 0
      rw [inner_sub_right, hinner, hinner, ← hτΦ (star d * x),
        hA.map_mul_of_mem_diag_left hd.2 (by simpa using hd.1), sub_self]
    rw [Submodule.mem_orthogonal]
    exact fun v hv ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hcl hv)
  have hsplit : L x Ω = L (Φ x) Ω + (L x Ω - L (Φ x) Ω) := by abel
  rw [hsplit, map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr horth, add_zero]

end FiniteHardyDecomposition

end GNSHardyDecomposition

/-! ### GNS Invariant-Subspace Characterization and Maximality of the Canonical Envelope -/

section CanonicalEnvelope

variable {M : VonNeumannAlgebra H} {Φ : M →ₚ[ℂ] M} {τ : M →ₚ[ℂ] ℂ} {A : Subalgebra ℂ M}

private lemma apply_eq_zero_iff_forall_diag_trace_eq_zero
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (z : M) :
    Φ z = 0 ↔ ∀ d ∈ M.subdiagonalDiag A, τ (star d * z) = 0 := by
  refine ⟨fun hz d hd ↦ ?_, fun h ↦ ?_⟩
  · rw [← hfin.2.2.2.2, hfin.1.map_mul_of_mem_diag_left hd.2 (by simpa using hd.1),
      hz, mul_zero, map_zero]
  · obtain ⟨K, _, _, _, L, _, _, Ω, hinner, hdense, _, _⟩ :=
      exists_standardRep_of_isTracialState hfin.2.1
    have hmem := orbit_map_mem_gnsDiagSpace hfin L Ω hinner hdense z
    have horth : L (Φ z) Ω ∈ (M.gnsDiagSpace L Ω A)ᗮ := by
      have hcl : M.gnsDiagSpace L Ω A ≤ (Submodule.span ℂ {L (Φ z) Ω})ᗮ := by
        refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
        rintro _ ⟨d, hd, rfl⟩
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
        change ⟪L d Ω, L (Φ z) Ω⟫_ℂ = 0
        rw [hinner, ← hfin.1.map_mul_of_mem_diag_left hd.2 (by simpa using hd.1),
          hfin.2.2.2.2, h d hd]
      rw [Submodule.mem_orthogonal]
      exact fun v hv ↦ Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hcl hv)
    have h0 : L (Φ z) Ω = 0 :=
      (M.gnsDiagSpace L Ω A).orthogonal_disjoint.eq_bot.le ⟨hmem, horth⟩
    exact hfin.2.2.1 (Φ z) (by rw [← hinner, h0, inner_zero_left])

private lemma gnsHardyZeroSpace_eq_inf_orthogonal (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    M.gnsHardyZeroSpace Φ L Ω A =
      (M.gnsDiagSpace L Ω A)ᗮ ⊓ (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ := by
  have h₁₂ := gnsDiagSpace_le_orthogonal_gnsHardyZeroSpace hfin L Ω hinner
  have h₂₃ := gnsHardyZeroSpace_le_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner
  have h₁₂' : M.gnsHardyZeroSpace Φ L Ω A ≤ (M.gnsDiagSpace L Ω A)ᗮ :=
    fun ξ hξ ↦ (Submodule.mem_orthogonal _ _).mpr fun d hd ↦
      Submodule.inner_left_of_mem_orthogonal hξ (h₁₂ hd)
  refine le_antisymm (le_inf h₁₂' h₂₃) fun ξ ⟨hD, hn⟩ ↦ ?_
  have hsum := congrArg (fun T : K →L[ℂ] K ↦ T ξ)
    (starProjection_gnsDiagSpace_add_eq_one hfin L Ω hinner hdense)
  simp only [add_apply, one_apply_eq_self] at hsum
  rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr hD,
    (Submodule.starProjection_apply_eq_zero_iff _).mpr hn, zero_add, add_zero] at hsum
  rw [← hsum]
  exact Submodule.starProjection_apply_mem _ _

/-- **GNS invariant-subspace characterization of Arveson's canonical envelope**: for any finite
subdiagonal algebra `(M, Φ, τ, A)` and tracial GNS representation `(K, L, Ω)`, an element `x : M`
belongs to `M.subdiagonalEnvelope Φ A` if and only if `L x` maps both `M.gnsHardySpace L Ω A` and
`M.gnsHardyZeroSpace Φ L Ω A` into themselves. -/
theorem mem_subdiagonalEnvelope_iff_gns_mapsTo (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) {x : M} :
    x ∈ M.subdiagonalEnvelope Φ A ↔
      (∀ ξ ∈ M.gnsHardySpace L Ω A, L x ξ ∈ M.gnsHardySpace L Ω A) ∧
      (∀ ξ ∈ M.gnsHardyZeroSpace Φ L Ω A, L x ξ ∈ M.gnsHardyZeroSpace Φ L Ω A) := by
  have hH2 := gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner hdense
  have hH2₀ := gnsHardyZeroSpace_eq_inf_orthogonal hfin L Ω hinner hdense
  have horth_conj : ∀ z : M, L z Ω ∈ (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ ↔
      ∀ y ∈ M.subdiagonalZero Φ A, τ (y * z) = 0 := fun z ↦ by
    rw [gnsHardyZeroConjSpace, Submodule.orthogonal_closure]
    refine ⟨fun hz y hy ↦ ?_, fun hz ζ hζ ↦ ?_⟩
    · have h0 := hz (L (star y) Ω) ⟨star y, ⟨y, hy, rfl⟩, rfl⟩
      rwa [hinner, star_star] at h0
    · rcases hζ with ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change ⟪L (star y) Ω, L z Ω⟫_ℂ = 0
      rw [hinner, star_star, hz y hy]
  have horth_diag : ∀ z : M, L z Ω ∈ (M.gnsDiagSpace L Ω A)ᗮ ↔
      ∀ d ∈ M.subdiagonalDiag A, τ (star d * z) = 0 := fun z ↦ by
    rw [gnsDiagSpace, Submodule.orthogonal_closure]
    refine ⟨fun hz d hd ↦ ?_, fun hz ζ hζ ↦ ?_⟩
    · have h0 := hz (L d Ω) ⟨d, hd, rfl⟩
      rwa [hinner] at h0
    · rcases hζ with ⟨d, hd, rfl⟩
      change ⟪L d Ω, L z Ω⟫_ℂ = 0
      rw [hinner, hz d hd]
  have hmaps_H2 : (∀ ξ ∈ M.gnsHardySpace L Ω A, L x ξ ∈ M.gnsHardySpace L Ω A) ↔
      ∀ a ∈ A, ∀ y ∈ M.subdiagonalZero Φ A, Φ (y * x * a) = 0 := by
    refine ⟨fun h a ha y hy ↦ ?_, fun h ξ hξ ↦ ?_⟩
    · rw [apply_eq_zero_iff_forall_diag_trace_eq_zero hfin]
      intro d hd
      have hdy := hfin.1.mul_mem_subdiagonalZero_left hd.2 hy
      have hmem : L (x * a) Ω ∈ (M.gnsHardyZeroConjSpace Φ L Ω A)ᗮ := by
        rw [← hH2, map_mul, mul_apply_eq_comp]; exact h _ (orbit_mem_gnsHardySpace L Ω ha)
      simpa [mul_assoc] using (horth_conj (x * a)).mp hmem (star d * y) hdy
    · refine Submodule.topologicalClosure_minimal
        (t := (M.gnsHardySpace L Ω A).comap (L x).toLinearMap) _ ?_
        ((isClosed_gnsHardySpace L Ω A).preimage (L x).continuous) hξ
      rintro _ ⟨a, ha, rfl⟩
      change L x (L a Ω) ∈ M.gnsHardySpace L Ω A
      rw [← mul_apply_eq_comp, ← map_mul, hH2, horth_conj]
      exact fun y hy ↦ by rw [← mul_assoc, ← hfin.2.2.2.2, h a ha y hy, map_zero]
  rw [mem_subdiagonalEnvelope_iff, hmaps_H2]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ξ hξ ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun y hy ↦ ?_⟩⟩
  · refine Submodule.topologicalClosure_minimal
      (t := (M.gnsHardyZeroSpace Φ L Ω A).comap (L x).toLinearMap) _ ?_
      ((isClosed_gnsHardyZeroSpace Φ L Ω A).preimage (L x).continuous) hξ
    rintro _ ⟨y, hy, rfl⟩
    change L x (L y Ω) ∈ M.gnsHardyZeroSpace Φ L Ω A
    rw [← mul_apply_eq_comp, ← map_mul, hH2₀, Submodule.mem_inf, horth_diag, horth_conj]
    exact ⟨(apply_eq_zero_iff_forall_diag_trace_eq_zero hfin (x * y)).mp (h2 y hy),
      fun w hw ↦ by rw [← mul_assoc, ← hfin.2.2.2.2, h1 y hy.1 w hw, map_zero]⟩
  · rw [apply_eq_zero_iff_forall_diag_trace_eq_zero hfin, ← horth_diag]
    have hmem : L (x * y) Ω ∈ M.gnsHardyZeroSpace Φ L Ω A := by
      rw [map_mul, mul_apply_eq_comp]; exact h2 _ (orbit_mem_gnsHardyZeroSpace Φ L Ω hy)
    exact (hH2₀ ▸ hmem).1

/-- Arveson's canonical subdiagonal envelope upgraded to a unital subalgebra `Subalgebra ℂ M` for
any finite subdiagonal algebra `(M, Φ, τ, A)`. -/
noncomputable def subdiagonalEnvelopeSubalgebra
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) : Subalgebra ℂ M where
  carrier := M.subdiagonalEnvelope Φ A
  one_mem' := ⟨fun a ha y hy ↦ by
      rw [mul_one]; exact (hfin.1.mul_mem_subdiagonalZero_right hy ha).2,
    fun y hy ↦ by rw [one_mul]; exact hy.2⟩
  mul_mem' {x₁ x₂} hx₁ hx₂ := by
    obtain ⟨K, _, _, _, L, _, _, Ω, hinner, hdense, _, _⟩ :=
      exists_standardRep_of_isTracialState hfin.2.1
    rw [mem_subdiagonalEnvelope_iff_gns_mapsTo hfin L Ω hinner hdense] at hx₁ hx₂ ⊢
    exact ⟨fun ξ hξ ↦ by rw [map_mul, mul_apply_eq_comp]; exact hx₁.1 _ (hx₂.1 ξ hξ),
      fun ξ hξ ↦ by rw [map_mul, mul_apply_eq_comp]; exact hx₁.2 _ (hx₂.2 ξ hξ)⟩
  zero_mem' := ⟨fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  add_mem' {x₁ x₂} hx₁ hx₂ :=
    ⟨fun a ha y hy ↦ by rw [mul_add, add_mul, map_add, hx₁.1 a ha y hy, hx₂.1 a ha y hy, add_zero],
     fun y hy ↦ by rw [add_mul, map_add, hx₁.2 y hy, hx₂.2 y hy, add_zero]⟩
  algebraMap_mem' c :=
    ⟨fun a ha y hy ↦ by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, map_smul,
        (hfin.1.mul_mem_subdiagonalZero_right hy ha).2, smul_zero],
     fun y hy ↦ by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, hy.2, smul_zero]⟩

theorem subdiagonalEnvelopeSubalgebra_def (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    (M.subdiagonalEnvelopeSubalgebra hfin : Set M) = M.subdiagonalEnvelope Φ A := rfl

@[simp]
theorem coe_subdiagonalEnvelopeSubalgebra (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    (M.subdiagonalEnvelopeSubalgebra hfin : Set M) = M.subdiagonalEnvelope Φ A := rfl

@[simp, grind =]
theorem mem_subdiagonalEnvelopeSubalgebra_iff (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) {x : M} :
    x ∈ M.subdiagonalEnvelopeSubalgebra hfin ↔ x ∈ M.subdiagonalEnvelope Φ A := Iff.rfl

/-- Every subdiagonal algebra `B` with respect to `Φ` containing `A` satisfies
`B ≤ M.subdiagonalEnvelopeSubalgebra hfin`. -/
theorem le_subdiagonalEnvelopeSubalgebra_of_isSubdiagonalAlgebra {B : Subalgebra ℂ M}
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (hB : M.IsSubdiagonalAlgebra Φ B) (hAB : A ≤ B) :
    B ≤ M.subdiagonalEnvelopeSubalgebra hfin :=
  hB.coe_subset_subdiagonalEnvelope_of_le hAB

/-- Every finite subdiagonal algebra `A` is contained in `M.subdiagonalEnvelopeSubalgebra hfin`. -/
theorem le_subdiagonalEnvelopeSubalgebra (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    A ≤ M.subdiagonalEnvelopeSubalgebra hfin :=
  le_subdiagonalEnvelopeSubalgebra_of_isSubdiagonalAlgebra hfin hfin.1 le_rfl

/-- `M.subdiagonalEnvelopeSubalgebra hfin` is ultraweakly closed in `M`. -/
theorem isUltraweakClosed_subdiagonalEnvelopeSubalgebra
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    M.IsUltraweakClosed (M.subdiagonalEnvelopeSubalgebra hfin : Set M) :=
  isUltraweakClosed_subdiagonalEnvelope hfin.1.1 A

/-- `M.subdiagonalEnvelopeSubalgebra hfin` is norm-closed in `M`. -/
theorem isClosed_subdiagonalEnvelopeSubalgebra (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    IsClosed (M.subdiagonalEnvelopeSubalgebra hfin : Set M) := by
  obtain ⟨K, _, _, _, L, _, _, Ω, hinner, hdense, _, _⟩ :=
    exists_standardRep_of_isTracialState hfin.2.1
  have hL_cont : Continuous L :=
    NonUnitalStarAlgHom.instContinuousLinearMapClassComplex.map_continuous L
  let H2 := M.gnsHardySpace L Ω A; let H2₀ := M.gnsHardyZeroSpace Φ L Ω A
  have hset : (M.subdiagonalEnvelopeSubalgebra hfin : Set M) =
      (⋂ ξ : H2, {m : M | L m (ξ : K) ∈ H2}) ∩ (⋂ ξ : H2₀, {m : M | L m (ξ : K) ∈ H2₀}) := by
    ext m
    simp only [coe_subdiagonalEnvelopeSubalgebra,
      mem_subdiagonalEnvelope_iff_gns_mapsTo hfin L Ω hinner hdense,
      Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Set.mem_ofPred_eq]
    rfl
  rw [hset]
  exact IsClosed.inter
    (isClosed_iInter fun ξ ↦ (isClosed_gnsHardySpace L Ω A).preimage
      ((ContinuousLinearMap.apply ℂ K (ξ : K)).continuous.comp hL_cont))
    (isClosed_iInter fun ξ ↦ (isClosed_gnsHardyZeroSpace Φ L Ω A).preimage
      ((ContinuousLinearMap.apply ℂ K (ξ : K)).continuous.comp hL_cont))

/-- For any finite subdiagonal algebra `(M, Φ, τ, A)`, `Φ(M)` is contained in the diagonal
`M.subdiagonalDiag (M.subdiagonalEnvelopeSubalgebra hfin)`. -/
theorem apply_mem_subdiagonalDiag_subdiagonalEnvelopeSubalgebra
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (x : M) :
    Φ x ∈ M.subdiagonalDiag (M.subdiagonalEnvelopeSubalgebra hfin) := by
  have hdiag_closed :=
    isUltraweakClosed_subdiagonalDiag (isUltraweakClosed_subdiagonalEnvelopeSubalgebra hfin)
  have hsub : Ultraweak.toElem ⁻¹' {d : M | d ∈ A ∧ star d ∈ A} ⊆
      Ultraweak.toElem ⁻¹' (M.subdiagonalDiag (M.subdiagonalEnvelopeSubalgebra hfin) : Set M) :=
    fun _ hd ↦ subdiagonalDiag_mono (le_subdiagonalEnvelopeSubalgebra hfin) hd
  exact closure_minimal hsub hdiag_closed (hfin.1.apply_mem_ultraweakClosure_diag x)

/-- Arveson's canonical envelope `M.subdiagonalEnvelopeSubalgebra hfin` is a subdiagonal algebra
with respect to `Φ`. -/
theorem isSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    M.IsSubdiagonalAlgebra Φ (M.subdiagonalEnvelopeSubalgebra hfin) := by
  have hle := le_subdiagonalEnvelopeSubalgebra hfin
  refine ⟨hfin.1.1, ?_, ?_,
    fun a _ ↦ apply_mem_subdiagonalDiag_subdiagonalEnvelopeSubalgebra hfin a⟩
  · refine hfin.1.2.1.mono ?_
    rintro u ⟨a, ha, b, hb, hab⟩
    exact ⟨a, hle ha, b, hle hb, hab⟩
  · intro m₁ hm₁ m₂ hm₂
    obtain ⟨K, _, _, _, L, _, _, Ω, hinner, hdense, _, _⟩ :=
      exists_standardRep_of_isTracialState hfin.2.1
    rw [mem_subdiagonalEnvelopeSubalgebra_iff,
      mem_subdiagonalEnvelope_iff_gns_mapsTo hfin L Ω hinner hdense] at hm₁ hm₂
    have hH2₀ := gnsHardyZeroSpace_eq_inf_orthogonal hfin L Ω hinner hdense
    have hH2 := gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner hdense
    have hm₂_Ω : L m₂ Ω ∈ M.gnsHardySpace L Ω A := by
      simpa using hm₂.1 Ω (gnsDiagSpace_le_gnsHardySpace L Ω A (one_mem_gnsDiagSpace L Ω A))
    have hη₂_H2 : L (m₂ - Φ m₂) Ω ∈ M.gnsHardySpace L Ω A := by
      rw [map_sub, sub_apply]
      exact sub_mem hm₂_Ω
        (gnsDiagSpace_le_gnsHardySpace L Ω A (orbit_map_mem_gnsDiagSpace hfin L Ω hinner hdense m₂))
    have hη₂_PD : (M.gnsDiagSpace L Ω A).starProjection (L (m₂ - Φ m₂) Ω) = 0 := by
      rw [map_sub, sub_apply, map_sub, starProjection_gnsDiagSpace_orbit hfin L Ω hinner hdense m₂,
        Submodule.starProjection_eq_self_iff.mpr
          (orbit_map_mem_gnsDiagSpace hfin L Ω hinner hdense m₂), sub_self]
    have hη₂_H2₀ : L (m₂ - Φ m₂) Ω ∈ M.gnsHardyZeroSpace Φ L Ω A := by
      rw [hH2₀]; exact ⟨(Submodule.starProjection_apply_eq_zero_iff _).mp hη₂_PD, hH2 ▸ hη₂_H2⟩
    have hm₁_η₂ : L (m₁ * (m₂ - Φ m₂)) Ω ∈ M.gnsHardyZeroSpace Φ L Ω A := by
      rw [map_mul, mul_apply_eq_comp]; exact hm₁.2 _ hη₂_H2₀
    have hm₁_η₂_PD : (M.gnsDiagSpace L Ω A).starProjection (L (m₁ * (m₂ - Φ m₂)) Ω) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr ((hH2₀ ▸ hm₁_η₂).1)
    have hL_eq : L (Φ (m₁ * m₂)) Ω = L (Φ m₁ * Φ m₂) Ω := by
      calc L (Φ (m₁ * m₂)) Ω
          = (M.gnsDiagSpace L Ω A).starProjection (L (m₁ * m₂) Ω) :=
              (starProjection_gnsDiagSpace_orbit hfin L Ω hinner hdense _).symm
        _ = (M.gnsDiagSpace L Ω A).starProjection (L (m₁ * Φ m₂ + m₁ * (m₂ - Φ m₂)) Ω) := by
              rw [← mul_add, add_sub_cancel]
        _ = L (Φ (m₁ * Φ m₂)) Ω := by
              rw [map_add, add_apply, map_add, hm₁_η₂_PD, add_zero,
                starProjection_gnsDiagSpace_orbit hfin L Ω hinner hdense]
        _ = L (Φ m₁ * Φ m₂) Ω := by rw [hfin.1.map_mul_apply_right]
    exact sub_eq_zero.mp (hfin.2.2.1 _
      (by rw [← hinner, map_sub, sub_apply, hL_eq, sub_self, inner_zero_left]))

/-- Arveson's canonical envelope `M.subdiagonalEnvelopeSubalgebra hfin` is a finite subdiagonal
algebra with respect to `(Φ, τ)`. -/
theorem isFiniteSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    M.IsFiniteSubdiagonalAlgebra Φ τ (M.subdiagonalEnvelopeSubalgebra hfin) :=
  ⟨isSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin, hfin.2⟩

/-- Arveson's canonical envelope `M.subdiagonalEnvelopeSubalgebra hfin` is a maximal subdiagonal
algebra with respect to `Φ`. -/
theorem isMaximalSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    M.IsMaximalSubdiagonalAlgebra Φ (M.subdiagonalEnvelopeSubalgebra hfin) :=
  ⟨isSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin, fun B hB hle ↦
    le_antisymm (le_subdiagonalEnvelopeSubalgebra_of_isSubdiagonalAlgebra (B := B) hfin hB
      ((le_subdiagonalEnvelopeSubalgebra hfin).trans hle)) hle⟩

/-- A finite subdiagonal algebra `(M, Φ, τ, A)` is maximal with respect to `Φ` if and only if its
underlying set equals Arveson's canonical envelope `M.subdiagonalEnvelope Φ A`. -/
theorem isMaximalSubdiagonalAlgebra_iff_eq_subdiagonalEnvelope
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    M.IsMaximalSubdiagonalAlgebra Φ A ↔ (A : Set M) = M.subdiagonalEnvelope Φ A := by
  refine ⟨fun hmax ↦ ?_, fun heq ↦ ?_⟩
  · rw [← coe_subdiagonalEnvelopeSubalgebra hfin,
      hmax.2 _ (isSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin)
        (le_subdiagonalEnvelopeSubalgebra hfin)]
  · have heq' : (A : Set M) = (M.subdiagonalEnvelopeSubalgebra hfin : Set M) := heq
    rw [SetLike.coe_injective heq']
    exact isMaximalSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin

/-- **Existence and uniqueness of the maximal subdiagonal envelope**: every finite subdiagonal
algebra `(M, Φ, τ, A)` is contained in a unique maximal subdiagonal algebra `A_max` wrt `Φ`. -/
theorem existsUnique_isMaximalSubdiagonalAlgebra_le (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) :
    ∃! A_max : Subalgebra ℂ M, M.IsMaximalSubdiagonalAlgebra Φ A_max ∧ A ≤ A_max :=
  ⟨M.subdiagonalEnvelopeSubalgebra hfin,
    ⟨isMaximalSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin,
      le_subdiagonalEnvelopeSubalgebra hfin⟩,
    fun B ⟨hB_max, hAB⟩ ↦ (hB_max.2 _ (isSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin)
      (le_subdiagonalEnvelopeSubalgebra_of_isSubdiagonalAlgebra (B := B) hfin hB_max.1 hAB)).symm⟩

/-- Every maximal finite subdiagonal algebra `(M, Φ, τ, A)` is ultraweakly closed in `M` and
satisfies `Φ x ∈ A ∩ star A` for all `x : M`. -/
theorem isUltraweakClosed_max_of_isFiniteSubdiagonalAlgebra
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (hmax : M.IsMaximalSubdiagonalAlgebra Φ A) :
    M.IsUltraweakClosed (A : Set M) ∧ ∀ x : M, Φ x ∈ A ∧ star (Φ x) ∈ A := by
  have heq : (A : Set M) = (M.subdiagonalEnvelopeSubalgebra hfin : Set M) :=
    (isMaximalSubdiagonalAlgebra_iff_eq_subdiagonalEnvelope hfin).mp hmax
  rw [SetLike.coe_injective heq]
  exact ⟨isUltraweakClosed_subdiagonalEnvelopeSubalgebra hfin,
    fun x ↦ apply_mem_subdiagonalDiag_subdiagonalEnvelopeSubalgebra hfin x⟩

section EnvelopeGNSSpaces

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Passing from `A` to `M.subdiagonalEnvelopeSubalgebra hfin` preserves `H^2`. -/
theorem gnsHardySpace_subdiagonalEnvelopeSubalgebra_eq (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    M.gnsHardySpace L Ω (M.subdiagonalEnvelopeSubalgebra hfin) = M.gnsHardySpace L Ω A := by
  refine le_antisymm ?_
    (Submodule.topologicalClosure_mono (Submodule.map_mono (le_subdiagonalEnvelopeSubalgebra hfin)))
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_gnsHardySpace L Ω A)
  rintro _ ⟨m, hm, rfl⟩
  change m ∈ M.subdiagonalEnvelope Φ A at hm
  rw [mem_subdiagonalEnvelope_iff_gns_mapsTo hfin L Ω hinner hdense] at hm
  simpa using hm.1 Ω (gnsDiagSpace_le_gnsHardySpace L Ω A (one_mem_gnsDiagSpace L Ω A))

/-- Passing from `A` to `M.subdiagonalEnvelopeSubalgebra hfin` preserves `H^2_0`. -/
theorem gnsHardyZeroSpace_subdiagonalEnvelopeSubalgebra_eq
    (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A) (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K)
    (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    M.gnsHardyZeroSpace Φ L Ω (M.subdiagonalEnvelopeSubalgebra hfin) =
      M.gnsHardyZeroSpace Φ L Ω A := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_mono
    (Submodule.map_mono (subdiagonalZero_mono (le_subdiagonalEnvelopeSubalgebra hfin))))
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_gnsHardyZeroSpace Φ L Ω A)
  rintro _ ⟨m, ⟨hm, hΦm⟩, rfl⟩
  rw [mem_subdiagonalEnvelopeSubalgebra_iff,
    mem_subdiagonalEnvelope_iff_gns_mapsTo hfin L Ω hinner hdense] at hm
  have hm_H2 : L m Ω ∈ M.gnsHardySpace L Ω A := by
    simpa using hm.1 Ω (gnsDiagSpace_le_gnsHardySpace L Ω A (one_mem_gnsDiagSpace L Ω A))
  have hm_PD : (M.gnsDiagSpace L Ω A).starProjection (L m Ω) = 0 := by
    rw [starProjection_gnsDiagSpace_orbit hfin L Ω hinner hdense m, hΦm, map_zero, zero_apply]
  rw [gnsHardyZeroSpace_eq_inf_orthogonal hfin L Ω hinner hdense]
  exact ⟨(Submodule.starProjection_apply_eq_zero_iff _).mp hm_PD,
    gnsHardySpace_eq_orthogonal_gnsHardyZeroConjSpace hfin L Ω hinner hdense ▸ hm_H2⟩

/-- Passing from `A` to `M.subdiagonalEnvelopeSubalgebra hfin` preserves `L^2(\mathcal{D})`. -/
theorem gnsDiagSpace_subdiagonalEnvelopeSubalgebra_eq (hfin : M.IsFiniteSubdiagonalAlgebra Φ τ A)
    (L : M →⋆ₐ[ℂ] (K →L[ℂ] K)) (Ω : K) (hinner : ∀ a b : M, ⟪L a Ω, L b Ω⟫_ℂ = τ (star a * b))
    (hdense : DenseRange (fun a : M ↦ L a Ω)) :
    M.gnsDiagSpace L Ω (M.subdiagonalEnvelopeSubalgebra hfin) = M.gnsDiagSpace L Ω A := by
  refine le_antisymm ?_ (Submodule.topologicalClosure_mono
    (Submodule.map_mono (subdiagonalDiag_mono (le_subdiagonalEnvelopeSubalgebra hfin))))
  refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_gnsDiagSpace L Ω A)
  rintro _ ⟨d, hd, rfl⟩
  have hd_fix :=
    (isSubdiagonalAlgebra_subdiagonalEnvelopeSubalgebra hfin).apply_eq_self_of_mem_subdiagonalDiag
      hd
  change L d Ω ∈ M.gnsDiagSpace L Ω A
  rw [← hd_fix]
  exact orbit_map_mem_gnsDiagSpace hfin L Ω hinner hdense d

end EnvelopeGNSSpaces

end CanonicalEnvelope

end VonNeumannAlgebra
