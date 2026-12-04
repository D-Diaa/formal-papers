module

public import PaperLib.RepresentationTheory.PositiveDefinite.Commutant
public import PaperLib.RepresentationTheory.PositiveDefinite.TraceKernelQuotient

import PaperLib.RepresentationTheory.PositiveDefinite.FactorRepresentation

/-!
# Projective-Kernel Center Containment, Intertwined Pullbacks, and Normal-Subgroup Restriction

This module deduces projective-kernel containment of $G$-fixed central elements for extremal
automorphism-invariant characters and $Z(\Gamma) \le P_\varphi$ for Thoma group characters, proves
that conjugation-fixed vectors in any cyclic unitary group GNS triple of a Thoma character lie in
$\mathbb{C}\xi$, establishes invariance and extremality of character pullbacks along group
homomorphisms intertwined with automorphism actions, and derives normal-subgroup restriction
$\psi|_N \in \mathrm{Char}(N, \mathrm{ConjAct}\,\Gamma)$ and binary product coordinate-marginal
character theorems.

## Main declarations

* `Group.IsInvariantCharacter.mem_posTypeProjKernel_of_mem_center`,
  `Group.IsGroupCharacter.center_le_posTypeProjKernel`: $G$-fixed central elements lie in the
  projective kernel $P_\varphi$ of $\varphi \in \mathrm{Char}(\Gamma, G)$, and
  $Z(\Gamma) \le P_\varphi$ for every $\varphi \in \mathrm{Char}(\Gamma)$.
* `Group.GNSTriple.exists_smul_ξ_of_equivariantUnitary_fixed`: in any cyclic unitary group GNS
  triple $T = (\pi, \xi)$ of $\psi \in \mathrm{Char}(\Gamma)$, every vector fixed by all
  conjugation unitaries $U_g$ ($g \in \mathrm{ConjAct}\,\Gamma$) is a scalar multiple of $\xi$.
* `Group.IsGroupTrace.comp_monoidHom_of_intertwined`,
  `Group.IsGroupCharacter.comp_monoidHom_of_intertwined`,
  `Group.comp_monoidHom_mem_invariantCharacterSet_of_intertwined`: pulling back a group trace or
  Thoma character along a group homomorphism $f : \Lambda \to^* \Gamma$ intertwined with an
  automorphism action $G \curvearrowright \Lambda$ yields an invariant trace or character in
  $\mathrm{Char}(\Lambda, G)$.
* `Group.IsGroupTrace.restrict_normal`, `Group.IsGroupCharacter.restrict_normal`,
  `Group.restrict_normal_mem_invariantCharacterSet`: restricting a group trace or Thoma character
  $\psi \in \mathrm{Char}(\Gamma)$ to a normal subgroup $N \trianglelefteq \Gamma$ yields an
  extremal $\mathrm{ConjAct}\,\Gamma$-invariant character on $N$.
* `Group.IsGroupCharacter.fst_marginal`, `Group.IsGroupCharacter.snd_marginal`: coordinate marginal
  Thoma characters on binary direct product groups $\Gamma_1 \times \Gamma_2$.

## Source correspondence

* Section (`sec:factor_representations`): equivariant commutants and factor representations.
* Theorem (`thm:commutant_criterion_and_factor_center`):
  `Group.IsInvariantCharacter.mem_posTypeProjKernel_of_mem_center`,
  `Group.IsGroupCharacter.mem_posTypeProjKernel_of_mem_center`,
  `Group.IsGroupCharacter.center_le_posTypeProjKernel`.
* Section (`sec:product_characters`): normal-subgroup restriction and product marginal characters.
* Theorem (`thm:product_group_character_factorization`):
  `Group.GNSTriple.exists_smul_ξ_of_equivariantUnitary_fixed`,
  `Group.IsGroupTrace.comp_monoidHom_of_intertwined`,
  `Group.comp_monoidHom_mem_invariantTraceSet_of_intertwined`,
  `Group.IsGroupCharacter.comp_monoidHom_of_intertwined`,
  `Group.comp_monoidHom_mem_invariantCharacterSet_of_intertwined`,
  `Group.IsGroupTrace.restrict_normal`, `Group.restrict_normal_mem_invariantTraceSet`,
  `Group.IsGroupCharacter.restrict_normal`, `Group.restrict_normal_mem_invariantCharacterSet`,
  `Group.IsGroupCharacter.fst_marginal`, `Group.IsGroupCharacter.snd_marginal`,
  `Group.fst_marginal_mem_groupCharacterSet`, `Group.snd_marginal_mem_groupCharacterSet`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace Group

section CenterProjKernel

/-- Every $G$-fixed central element $z \in Z(\Gamma)$ belongs to the projective kernel $P_\varphi$
of any extremal $G$-invariant character $\varphi \in \mathrm{Char}(\Gamma, G)$. -/
theorem IsInvariantCharacter.mem_posTypeProjKernel_of_mem_center {Γ G : Type*} [Group Γ]
    [Group G] [MulDistribMulAction G Γ] {φ : Γ → ℂ} (hφ : IsInvariantCharacter G φ)
    {z : Γ} (hz : z ∈ Subgroup.center Γ) (hfix : ∀ g : G, g • z = z) :
    z ∈ posTypeProjKernel φ hφ.isInvariantTrace.isPositiveType hφ.isInvariantTrace.map_one :=
  mem_posTypeProjKernel_iff.mpr (hφ.norm_eq_one_of_mem_center hz hfix)

/-- Every central element $z \in Z(\Gamma)$ belongs to the projective kernel $P_\varphi$ of any
Thoma group character $\varphi \in \mathrm{Char}(\Gamma)$. -/
theorem IsGroupCharacter.mem_posTypeProjKernel_of_mem_center {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
    (hφ : IsGroupCharacter φ) {z : Γ} (hz : z ∈ Subgroup.center Γ) :
    z ∈ posTypeProjKernel φ hφ.isGroupTrace.isPositiveType hφ.isGroupTrace.map_one :=
  mem_posTypeProjKernel_iff.mpr (hφ.norm_eq_one_of_mem_center hz)

/-- The group center $Z(\Gamma)$ is contained in the projective kernel $P_\varphi$ of every Thoma
group character $\varphi \in \mathrm{Char}(\Gamma)$. -/
theorem IsGroupCharacter.center_le_posTypeProjKernel {Γ : Type*} [Group Γ] {φ : Γ → ℂ}
    (hφ : IsGroupCharacter φ) :
    Subgroup.center Γ ≤
      posTypeProjKernel φ hφ.isGroupTrace.isPositiveType hφ.isGroupTrace.map_one :=
  le_posTypeProjKernel_iff.mpr fun _ hz ↦ hφ.norm_eq_one_of_mem_center hz

end CenterProjKernel

namespace GNSTriple

section ConjugationFixedVectors

variable {Γ : Type*} [Group Γ] {ψ : Γ → ℂ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isAutInvariant_diagMatrixCoeff_of_equivariantUnitary_fixed {G : Type*} [Group G]
    [MulDistribMulAction G Γ] (T : GNSTriple ψ H) (hinv : IsAutInvariant G ψ) {v : H}
    (hv : ∀ g : G, T.equivariantUnitary hinv g v = v) :
    IsAutInvariant G (T.π.diagMatrixCoeff v) := by
  refine (isAutInvariant_iff G _).mpr fun g γ ↦ ?_
  rw [ContRepresentation.diagMatrixCoeff_apply, ContRepresentation.diagMatrixCoeff_apply]
  calc
    ⟪v, T.π (g • γ) v⟫_ℂ
      = ⟪T.equivariantUnitary hinv g v,
          T.π (g • γ) (T.equivariantUnitary hinv g v)⟫_ℂ := by rw [hv g]
    _ = ⟪T.equivariantUnitary hinv g v,
          T.equivariantUnitary hinv g (T.π γ v)⟫_ℂ := by rw [← T.equivariantUnitary_π]
    _ = ⟪v, T.π γ v⟫_ℂ := (T.equivariantUnitary hinv g).inner_map_map v (T.π γ v)

private lemma orbitExtend_spec {G : Type*} [Group G] [MulDistribMulAction G Γ] {θ : Γ → ℂ}
    {Hθ : Type*} [NormedAddCommGroup Hθ] [InnerProductSpace ℂ Hθ] [CompleteSpace Hθ]
    (T : GNSTriple ψ H) (hinv : IsAutInvariant G ψ) (Tθ : GNSTriple θ Hθ)
    (hinvθ : IsAutInvariant G θ) {w : H} (hw_fix : ∀ g : G, T.equivariantUnitary hinv g w = w)
    (hw_bdd : ∃ C : ℝ, ∀ c : Γ →₀ ℂ,
      ‖T.π.orbitLinearCombination w c‖ ≤ C * ‖Tθ.π.orbitLinearCombination Tθ.ξ c‖) :
    let p : Hθ →L[ℂ] H :=
      (T.π.orbitLinearCombination w).extendOfNorm (Tθ.π.orbitLinearCombination Tθ.ξ)
    (∀ γ : Γ, p (Tθ.π γ Tθ.ξ) = T.π γ w) ∧ p Tθ.ξ = w ∧
      (∀ γ : Γ, p.comp (Tθ.π γ) = (T.π γ).comp p) ∧
      (∀ g : G, p.comp (Tθ.equivariantUnitaryCLM hinvθ g) =
        (T.equivariantUnitaryCLM hinv g).comp p) := by
  intro p
  have hp_orb (γ : Γ) : p (Tθ.π γ Tθ.ξ) = T.π γ w := by
    simpa only [p, ContRepresentation.orbitLinearCombination_single, one_smul] using
      (T.π.orbitLinearCombination w).extendOfNorm_eq
        Tθ.denseRange_orbitLinearCombination hw_bdd (Finsupp.single γ 1)
  have hp_ξ : p Tθ.ξ = w := by simpa only [Tθ.π_one_apply, T.π_one_apply] using hp_orb 1
  refine ⟨hp_orb, hp_ξ, fun γ ↦ Tθ.ext_of_cyclic fun α ↦ ?_, fun g ↦ Tθ.ext_of_cyclic fun γ ↦ ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, ← Tθ.π_mul_apply, hp_orb, T.π_mul_apply]
  · simp only [ContinuousLinearMap.comp_apply, equivariantUnitaryCLM_apply,
      Tθ.equivariantUnitary_π_ξ, hp_orb, T.equivariantUnitary_π, hw_fix g]

private lemma comp_adjoint_mem_equivariantCommutant {G : Type*} [Group G] [MulDistribMulAction G Γ]
    {θ : Γ → ℂ} {Hθ : Type*} [NormedAddCommGroup Hθ] [InnerProductSpace ℂ Hθ] [CompleteSpace Hθ]
    (T : GNSTriple ψ H) (hinv : IsAutInvariant G ψ) (Tθ : GNSTriple θ Hθ)
    (hinvθ : IsAutInvariant G θ) {q₁ q₂ : Hθ →L[ℂ] H}
    (hq₁_π : ∀ γ : Γ, q₁.comp (Tθ.π γ) = (T.π γ).comp q₁)
    (hq₂_π : ∀ γ : Γ, q₂.comp (Tθ.π γ) = (T.π γ).comp q₂)
    (hq₁_U : ∀ g : G, q₁.comp (Tθ.equivariantUnitaryCLM hinvθ g) =
      (T.equivariantUnitaryCLM hinv g).comp q₁)
    (hq₂_U : ∀ g : G, q₂.comp (Tθ.equivariantUnitaryCLM hinvθ g) =
      (T.equivariantUnitaryCLM hinv g).comp q₂) :
    q₁.comp (ContinuousLinearMap.adjoint q₂) ∈ T.equivariantCommutant hinv := by
  refine mem_equivariantCommutant_iff.mpr
    ⟨ContRepresentation.mem_commutant_iff.mpr fun γ ↦ ?_, fun g ↦ ?_⟩
  · have hadj : (ContinuousLinearMap.adjoint q₂).comp (T.π γ) =
        (Tθ.π γ).comp (ContinuousLinearMap.adjoint q₂) := by
      simpa only [ContinuousLinearMap.adjoint_comp, Tθ.adjoint_π, T.adjoint_π, inv_inv] using
        (congrArg ContinuousLinearMap.adjoint (hq₂_π γ⁻¹)).symm
    rw [ContinuousLinearMap.comp_assoc, hadj, ← ContinuousLinearMap.comp_assoc, hq₁_π γ,
      ContinuousLinearMap.comp_assoc]
  · have hadj : (ContinuousLinearMap.adjoint q₂).comp (T.equivariantUnitaryCLM hinv g) =
        (Tθ.equivariantUnitaryCLM hinvθ g).comp (ContinuousLinearMap.adjoint q₂) := by
      simpa only [ContinuousLinearMap.adjoint_comp, Tθ.adjoint_equivariantUnitaryCLM,
        T.adjoint_equivariantUnitaryCLM, inv_inv] using
        (congrArg ContinuousLinearMap.adjoint (hq₂_U g⁻¹)).symm
    rw [ContinuousLinearMap.comp_assoc, hadj, ← ContinuousLinearMap.comp_assoc, hq₁_U g,
      ContinuousLinearMap.comp_assoc]

/-- In any cyclic unitary group GNS triple $T = (\pi, \xi)$ of a Thoma group character
$\psi \in \mathrm{Char}(\Gamma)$, every vector $v \in H$ fixed by all conjugation unitaries
$U_g$ ($g \in \mathrm{ConjAct}\,\Gamma$) is a complex scalar multiple of $\xi$. -/
theorem exists_smul_ξ_of_equivariantUnitary_fixed (T : GNSTriple ψ H) (hψ : IsGroupCharacter ψ)
    {v : H} (hv : ∀ g : ConjAct Γ, T.equivariantUnitary hψ.isGroupTrace.autInvariant g v = v) :
    ∃ c : ℂ, v = c • T.ξ := by
  have hinv_ψ : IsAutInvariant (ConjAct Γ) ψ := hψ.isGroupTrace.autInvariant
  have hinv_v : IsAutInvariant (ConjAct Γ) (T.π.diagMatrixCoeff v) :=
    T.isAutInvariant_diagMatrixCoeff_of_equivariantUnitary_fixed hinv_ψ hv
  let r : ℝ := 1 + ‖v‖ ^ 2
  have hr : 0 < r := by positivity
  let θ : Γ → ℂ := r⁻¹ • (ψ + T.π.diagMatrixCoeff v)
  have hθ_mul (γ : Γ) : (r : ℂ) * θ γ = ψ γ + T.π.diagMatrixCoeff v γ := by
    dsimp only [θ]
    rw [Pi.smul_apply, Pi.add_apply, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  have hθ : IsGroupTrace θ := by
    rw [isGroupTrace_iff_isInvariantTrace, isInvariantTrace_iff]
    refine ⟨(hψ.isGroupTrace.isPositiveType.add
        (T.isUnitary.isPositiveType_diagMatrixCoeff v)).smul_of_nonneg (by positivity), ?_,
      (isAutInvariant_iff (ConjAct Γ) θ).mpr fun g γ ↦ ?_⟩
    · dsimp only [θ, r]
      rw [Pi.smul_apply, Pi.add_apply, hψ.isGroupTrace.map_one,
        ContRepresentation.diagMatrixCoeff_one, Complex.real_smul, ← Complex.ofReal_one,
        ← Complex.ofReal_add, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne']
    · dsimp only [θ]
      rw [Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.add_apply,
        (isAutInvariant_iff (ConjAct Γ) ψ).mp hinv_ψ g γ,
        (isAutInvariant_iff (ConjAct Γ) _).mp hinv_v g γ]
  let Tθ := hθ.isPositiveType.gnsTriple hθ.map_one
  have hnorm_sq (c : Γ →₀ ℂ) :
      ‖T.π.orbitLinearCombination T.ξ c‖ ^ 2 + ‖T.π.orbitLinearCombination v c‖ ^ 2 =
        (Real.sqrt r * ‖Tθ.π.orbitLinearCombination Tθ.ξ c‖) ^ 2 := by
    have hsq_ξ : ‖T.π.orbitLinearCombination T.ξ c‖ ^ 2 =
        (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * ψ (α⁻¹ * β)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), T.inner_orbitLinearCombination_ξ]; rfl
    have hsq_v : ‖T.π.orbitLinearCombination v c‖ ^ 2 =
        (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * T.π.diagMatrixCoeff v (α⁻¹ * β)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), T.isUnitary.inner_orbitLinearCombination]; rfl
    have hsq_θ : ‖Tθ.π.orbitLinearCombination Tθ.ξ c‖ ^ 2 =
        (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * θ (α⁻¹ * β)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Tθ.inner_orbitLinearCombination_ξ]; rfl
    have hsum_eq :
        (r : ℂ) * (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * θ (α⁻¹ * β)) =
          (c.sum fun α a ↦ c.sum fun β b ↦ star a * b * ψ (α⁻¹ * β)) +
            (c.sum fun α a ↦ c.sum fun β b ↦
              star a * b * T.π.diagMatrixCoeff v (α⁻¹ * β)) := by
      rw [Finsupp.mul_sum, ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun α _ ↦ ?_
      rw [Finsupp.mul_sum, ← Finsupp.sum_add]
      refine Finsupp.sum_congr fun β _ ↦ ?_
      calc
        (r : ℂ) * (star (c α) * c β * θ (α⁻¹ * β))
          = star (c α) * c β * ((r : ℂ) * θ (α⁻¹ * β)) := by ring
        _ = star (c α) * c β * ψ (α⁻¹ * β) +
              star (c α) * c β * T.π.diagMatrixCoeff v (α⁻¹ * β) := by rw [hθ_mul, mul_add]
    have hre := congrArg Complex.re hsum_eq
    rw [Complex.re_ofReal_mul, Complex.add_re, ← hsq_θ, ← hsq_ξ, ← hsq_v] at hre
    rw [mul_pow, Real.sq_sqrt hr.le, hre]
  have hbdd_ξ : ∃ C : ℝ, ∀ c : Γ →₀ ℂ,
      ‖T.π.orbitLinearCombination T.ξ c‖ ≤ C * ‖Tθ.π.orbitLinearCombination Tθ.ξ c‖ :=
    ⟨Real.sqrt r, fun c ↦ by
      nlinarith [hnorm_sq c, norm_nonneg (T.π.orbitLinearCombination T.ξ c),
        mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg (Tθ.π.orbitLinearCombination Tθ.ξ c)),
        sq_nonneg ‖T.π.orbitLinearCombination v c‖]⟩
  have hbdd_v : ∃ C : ℝ, ∀ c : Γ →₀ ℂ,
      ‖T.π.orbitLinearCombination v c‖ ≤ C * ‖Tθ.π.orbitLinearCombination Tθ.ξ c‖ :=
    ⟨Real.sqrt r, fun c ↦ by
      nlinarith [hnorm_sq c, norm_nonneg (T.π.orbitLinearCombination v c),
        mul_nonneg (Real.sqrt_nonneg r) (norm_nonneg (Tθ.π.orbitLinearCombination Tθ.ξ c)),
        sq_nonneg ‖T.π.orbitLinearCombination T.ξ c‖]⟩
  let p₁ := (T.π.orbitLinearCombination T.ξ).extendOfNorm (Tθ.π.orbitLinearCombination Tθ.ξ)
  let p₂ := (T.π.orbitLinearCombination v).extendOfNorm (Tθ.π.orbitLinearCombination Tθ.ξ)
  obtain ⟨hp₁_orb, hp₁_ξ, hp₁_π, hp₁_U⟩ :=
    T.orbitExtend_spec hinv_ψ Tθ hθ.autInvariant (T.equivariantUnitary_ξ hinv_ψ) hbdd_ξ
  obtain ⟨hp₂_orb, hp₂_ξ, hp₂_π, hp₂_U⟩ :=
    T.orbitExtend_spec hinv_ψ Tθ hθ.autInvariant hv hbdd_v
  have hchar_inv : IsInvariantCharacter (ConjAct Γ) ψ := (isGroupCharacter_iff ψ).mp hψ
  obtain ⟨a, ha⟩ := (T.isInvariantCharacter_iff_forall_equivariantCommutant hinv_ψ).mp hchar_inv _
    (T.comp_adjoint_mem_equivariantCommutant hinv_ψ Tθ hθ.autInvariant hp₁_π hp₁_π hp₁_U hp₁_U)
  obtain ⟨b, hb⟩ := (T.isInvariantCharacter_iff_forall_equivariantCommutant hinv_ψ).mp hchar_inv _
    (T.comp_adjoint_mem_equivariantCommutant hinv_ψ Tθ hθ.autInvariant hp₁_π hp₂_π hp₁_U hp₂_U)
  have hsum_Tθ :
      ContinuousLinearMap.adjoint p₁ (p₁ Tθ.ξ) + ContinuousLinearMap.adjoint p₂ (p₂ Tθ.ξ) =
        (r : ℂ) • Tθ.ξ := Tθ.eq_of_inner_π_ξ_eq fun γ ↦ by
    rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, hp₁_ξ, hp₁_orb γ, hp₂_ξ, hp₂_orb γ, T.inner_π_ξ,
      ← ContRepresentation.diagMatrixCoeff_apply, ← hθ_mul γ, inner_smul_left,
      Complex.conj_ofReal, Tθ.inner_π_ξ]
  have hlin : a • T.ξ + b • v = (r : ℂ) • T.ξ := by
    have hp₁_sum := congrArg p₁ hsum_Tθ
    rw [map_add, map_smul, hp₁_ξ, hp₂_ξ] at hp₁_sum
    have ha_ξ : p₁ (ContinuousLinearMap.adjoint p₁ T.ξ) = a • T.ξ := by
      simpa only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply] using DFunLike.congr_fun ha T.ξ
    have hb_v : p₁ (ContinuousLinearMap.adjoint p₂ v) = b • v := by
      simpa only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply] using DFunLike.congr_fun hb v
    rwa [ha_ξ, hb_v] at hp₁_sum
  by_cases hb0 : b = 0
  · subst hb0
    rw [zero_smul, add_zero] at hlin
    have ha_eq : a = (r : ℂ) := by
      have hin := congrArg (⟪T.ξ, ·⟫_ℂ) hlin
      rwa [inner_smul_right, inner_smul_right, T.inner_ξ_self, mul_one, mul_one] at hin
    have ha_ne : a ≠ 0 := ha_eq ▸ Complex.ofReal_ne_zero.mpr hr.ne'
    let J := T.modularConjugation hψ.isGroupTrace
    have hadj_J : ContinuousLinearMap.adjoint p₂ T.ξ = ContinuousLinearMap.adjoint p₁ (J v) :=
      Tθ.eq_of_inner_π_ξ_eq fun γ ↦ by
        have hγ : T.π γ T.ξ = J (T.π γ⁻¹ T.ξ) := by
          rw [T.modularConjugation_π_ξ hψ.isGroupTrace γ⁻¹, inv_inv]
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
          hp₂_orb γ, hp₁_orb γ, hγ, T.inner_modularConjugation hψ.isGroupTrace v (T.π γ⁻¹ T.ξ),
          T.inner_π_left, inv_inv]
    have hp₁_J := congrArg p₁ hadj_J
    have hb_ξ : p₁ (ContinuousLinearMap.adjoint p₂ T.ξ) = 0 := by
      simpa only [ContinuousLinearMap.comp_apply, zero_smul, zero_apply] using
        DFunLike.congr_fun hb T.ξ
    have ha_Jv : p₁ (ContinuousLinearMap.adjoint p₁ (J v)) = a • J v := by
      simpa only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply] using DFunLike.congr_fun ha (J v)
    rw [hb_ξ, ha_Jv, eq_comm, smul_eq_zero] at hp₁_J
    have hJv0 : J v = 0 := hp₁_J.resolve_left ha_ne
    refine ⟨0, ?_⟩
    rw [zero_smul, ← T.modularConjugation_apply_modularConjugation hψ.isGroupTrace v, hJv0,
      map_zero]
  · refine ⟨b⁻¹ * ((r : ℂ) - a), ?_⟩
    have hbv : b • v = ((r : ℂ) - a) • T.ξ := by rw [sub_smul, eq_sub_iff_add_eq', hlin]
    rw [← one_smul ℂ v, ← inv_mul_cancel₀ hb0, mul_smul, hbv, smul_smul]

end ConjugationFixedVectors

end GNSTriple

section IntertwinedPullback

variable {Γ Λ G : Type*} [Group Γ] [Group Λ] [Group G] [MulDistribMulAction G Λ]

/-- Pulling back a group trace $\psi \in \mathrm{Tr}(\Gamma)$ along a group homomorphism
$f : \Lambda \to^* \Gamma$ satisfying $f(h \cdot x) = s(h) f(x) s(h)^{-1}$ yields a
$G$-invariant trace $\psi \circ f \in \mathrm{Tr}(\Lambda, G)$. -/
theorem IsGroupTrace.comp_monoidHom_of_intertwined {ψ : Γ → ℂ} (hψ : IsGroupTrace ψ)
    (f : Λ →* Γ) (s : G → Γ) (hs : ∀ (h : G) (x : Λ), f (h • x) = s h * f x * (s h)⁻¹) :
    IsInvariantTrace G (ψ ∘ f) := by
  refine (isInvariantTrace_iff G (ψ ∘ f)).mpr
    ⟨hψ.isPositiveType.comp_monoidHom f, (congrArg ψ f.map_one).trans hψ.map_one,
      (isAutInvariant_iff G (ψ ∘ f)).mpr fun h x ↦ ?_⟩
  simp only [Function.comp_apply, hs h x]
  have hconj :=
    (isAutInvariant_iff (ConjAct Γ) ψ).mp hψ.autInvariant (ConjAct.toConjAct (s h)) (f x)
  simpa only [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct] using hconj

/-- Set-membership form of `Group.IsGroupTrace.comp_monoidHom_of_intertwined`. -/
theorem comp_monoidHom_mem_invariantTraceSet_of_intertwined (f : Λ →* Γ) (s : G → Γ)
    (hs : ∀ (h : G) (x : Λ), f (h • x) = s h * f x * (s h)⁻¹) {ψ : Γ → ℂ}
    (hψ : ψ ∈ groupTraceSet Γ) :
    ψ ∘ f ∈ invariantTraceSet Λ G :=
  mem_invariantTraceSet_iff.mpr ((mem_groupTraceSet_iff.mp hψ).comp_monoidHom_of_intertwined f s hs)

/-- **Intertwined homomorphism pullback of Thoma group characters**: if $\psi \in
\mathrm{Char}(\Gamma)$ and $f : \Lambda \to^* \Gamma$ is intertwined with $G \curvearrowright
\Lambda$ via maps $s : G \to \Gamma$ and $q : \Gamma \to G$ satisfying
$f(h \cdot x) = s(h) f(x) s(h)^{-1}$ and $\gamma f(x) \gamma^{-1} = f(q(\gamma) \cdot x)$,
then $\psi \circ f \in \mathrm{Char}(\Lambda, G)$. -/
theorem IsGroupCharacter.comp_monoidHom_of_intertwined {ψ : Γ → ℂ} (hψ : IsGroupCharacter ψ)
    (f : Λ →* Γ) (s : G → Γ) (q : Γ → G)
    (hs : ∀ (h : G) (x : Λ), f (h • x) = s h * f x * (s h)⁻¹)
    (hq : ∀ (γ : Γ) (x : Λ), γ * f x * γ⁻¹ = f (q γ • x)) :
    IsInvariantCharacter G (ψ ∘ f) := by
  have htr : IsInvariantTrace G (ψ ∘ f) := hψ.isGroupTrace.comp_monoidHom_of_intertwined f s hs
  let T := hψ.isGroupTrace.isPositiveType.gnsTriple hψ.isGroupTrace.map_one
  let TΛ := htr.isPositiveType.gnsTriple htr.map_one
  have hcoeff : ∀ x : Λ, ⟪T.ξ, (T.π.restrict f) x T.ξ⟫_ℂ = (ψ ∘ f) x := fun x ↦ by
    rw [ContRepresentation.restrict_apply_apply, T.inner_π_ξ, Function.comp_apply]
  let ι := htr.isPositiveType.posSemidef_inv_mul.gnsIsometry (T.isUnitary.restrict f) hcoeff
  have hι_orb (x : Λ) : ι (TΛ.π x TΛ.ξ) = T.π (f x) T.ξ := by
    have hvec : TΛ.π x TΛ.ξ = htr.isPositiveType.posSemidef_inv_mul.gnsVector x := by
      rw [IsPositiveType.gnsTriple_π, IsPositiveType.gnsTriple_ξ,
        Matrix.PosSemidef.gnsRepresentation_gnsVector_one]
    rw [hvec, Matrix.PosSemidef.gnsIsometry_gnsVector, ContRepresentation.restrict_apply_apply]
  have hι_ξ : ι TΛ.ξ = T.ξ := by
    have h1 := hι_orb 1; rwa [TΛ.π_one_apply, f.map_one, T.π_one_apply] at h1
  have hι_intertwine (γ : Γ) (y : htr.isPositiveType.gnsSpace) :
      T.equivariantUnitary hψ.isGroupTrace.autInvariant (ConjAct.toConjAct γ) (ι y) =
        ι (TΛ.equivariantUnitary htr.autInvariant (q γ) y) := by
    have hclm :
        (T.equivariantUnitaryCLM hψ.isGroupTrace.autInvariant (ConjAct.toConjAct γ)).comp
          ι.toContinuousLinearMap =
        ι.toContinuousLinearMap.comp (TΛ.equivariantUnitaryCLM htr.autInvariant (q γ)) := by
      refine TΛ.ext_of_cyclic fun x ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        GNSTriple.equivariantUnitaryCLM_apply, hι_orb x, T.equivariantUnitary_π_ξ,
        ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, hq γ x, TΛ.equivariantUnitary_π_ξ,
        hι_orb (q γ • x)]
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      GNSTriple.equivariantUnitaryCLM_apply] using DFunLike.congr_fun hclm y
  refine (TΛ.isInvariantCharacter_iff_forall_equivariantCommutant htr.autInvariant).mpr
    fun A hA ↦ ?_
  have hfixed (g : ConjAct Γ) :
      T.equivariantUnitary hψ.isGroupTrace.autInvariant g (ι (A TΛ.ξ)) = ι (A TΛ.ξ) := by
    let γ : Γ := ConjAct.ofConjAct g
    have hg : g = ConjAct.toConjAct γ := rfl
    have hcomm := DFunLike.congr_fun
      ((GNSTriple.mem_equivariantCommutant_iff.mp hA).2 (q γ)) TΛ.ξ
    simp only [ContinuousLinearMap.comp_apply, GNSTriple.equivariantUnitaryCLM_apply,
      TΛ.equivariantUnitary_ξ] at hcomm
    rw [hg, hι_intertwine γ (A TΛ.ξ), ← hcomm]
  obtain ⟨c, hc⟩ := T.exists_smul_ξ_of_equivariantUnitary_fixed hψ hfixed
  have hA_ξ : A TΛ.ξ = (c • ContinuousLinearMap.id ℂ _) TΛ.ξ := by
    apply ι.injective
    rw [hc, smul_apply, ContinuousLinearMap.id_apply, map_smul, hι_ξ]
  exact ⟨c, TΛ.ext_of_mem_commutant (GNSTriple.mem_equivariantCommutant_iff.mp hA).1
    (TΛ.π.smul_id_mem_commutant c) hA_ξ⟩

/-- Set-membership form of `Group.IsGroupCharacter.comp_monoidHom_of_intertwined`. -/
theorem comp_monoidHom_mem_invariantCharacterSet_of_intertwined (f : Λ →* Γ) (s : G → Γ)
    (q : Γ → G) (hs : ∀ (h : G) (x : Λ), f (h • x) = s h * f x * (s h)⁻¹)
    (hq : ∀ (γ : Γ) (x : Λ), γ * f x * γ⁻¹ = f (q γ • x)) {ψ : Γ → ℂ}
    (hψ : ψ ∈ groupCharacterSet Γ) :
    ψ ∘ f ∈ invariantCharacterSet Λ G :=
  mem_invariantCharacterSet_iff.mpr
    ((mem_groupCharacterSet_iff.mp hψ).comp_monoidHom_of_intertwined f s q hs hq)

end IntertwinedPullback

section NormalSubgroupRestriction

variable {Γ : Type*} [Group Γ]

/-- Restricting a group trace $\psi \in \mathrm{Tr}(\Gamma)$ to a normal subgroup
$N \trianglelefteq \Gamma$ yields a $\mathrm{ConjAct}\,\Gamma$-invariant trace on $N$. -/
theorem IsGroupTrace.restrict_normal {ψ : Γ → ℂ} (hψ : IsGroupTrace ψ)
    (N : Subgroup Γ) [N.Normal] :
    IsInvariantTrace (ConjAct Γ) (fun n : N ↦ ψ n.1) :=
  hψ.comp_monoidHom_of_intertwined N.subtype ConjAct.ofConjAct fun _ _ ↦ rfl

/-- Set-membership form of `Group.IsGroupTrace.restrict_normal`. -/
theorem restrict_normal_mem_invariantTraceSet (N : Subgroup Γ) [N.Normal] {ψ : Γ → ℂ}
    (hψ : ψ ∈ groupTraceSet Γ) :
    (fun n : N ↦ ψ n.1) ∈ invariantTraceSet N (ConjAct Γ) :=
  mem_invariantTraceSet_iff.mpr ((mem_groupTraceSet_iff.mp hψ).restrict_normal N)

/-- **Normal-subgroup restriction of Thoma group characters**: restricting any Thoma character
$\psi \in \mathrm{Char}(\Gamma)$ to a normal subgroup $N \trianglelefteq \Gamma$ yields an
extremal $\mathrm{ConjAct}\,\Gamma$-invariant character in
$\mathrm{Char}(N, \mathrm{ConjAct}\,\Gamma)$. -/
theorem IsGroupCharacter.restrict_normal {ψ : Γ → ℂ} (hψ : IsGroupCharacter ψ)
    (N : Subgroup Γ) [N.Normal] :
    IsInvariantCharacter (ConjAct Γ) (fun n : N ↦ ψ n.1) :=
  hψ.comp_monoidHom_of_intertwined N.subtype ConjAct.ofConjAct ConjAct.toConjAct
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Set-membership form of `Group.IsGroupCharacter.restrict_normal`. -/
theorem restrict_normal_mem_invariantCharacterSet (N : Subgroup Γ) [N.Normal] {ψ : Γ → ℂ}
    (hψ : ψ ∈ groupCharacterSet Γ) :
    (fun n : N ↦ ψ n.1) ∈ invariantCharacterSet N (ConjAct Γ) :=
  mem_invariantCharacterSet_iff.mpr ((mem_groupCharacterSet_iff.mp hψ).restrict_normal N)

end NormalSubgroupRestriction

section ProductMarginals

variable {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]

/-- **First-coordinate marginal character theorem**: for any Thoma group character
$\varphi \in \mathrm{Char}(\Gamma_1 \times \Gamma_2)$, the marginal
$\gamma_1 \mapsto \varphi(\gamma_1, 1)$ belongs to $\mathrm{Char}(\Gamma_1)$. -/
theorem IsGroupCharacter.fst_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsGroupCharacter φ) :
    IsGroupCharacter (fun γ₁ : Γ₁ ↦ φ (γ₁, 1)) :=
  (isGroupCharacter_iff _).mpr <|
    hφ.comp_monoidHom_of_intertwined (MonoidHom.inl Γ₁ Γ₂)
      (fun h ↦ (ConjAct.ofConjAct h, 1)) (fun g ↦ ConjAct.toConjAct g.1)
      (fun _ _ ↦ by simp only [MonoidHom.inl_apply, ConjAct.smul_def, Prod.mk_mul_mk, mul_one,
        Prod.inv_mk, inv_one])
      (fun _ _ ↦ by ext <;> simp only [MonoidHom.inl_apply, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv,
        mul_one, mul_inv_cancel])

/-- **Second-coordinate marginal character theorem**: for any Thoma group character
$\varphi \in \mathrm{Char}(\Gamma_1 \times \Gamma_2)$, the marginal
$\gamma_2 \mapsto \varphi(1, \gamma_2)$ belongs to $\mathrm{Char}(\Gamma_2)$. -/
theorem IsGroupCharacter.snd_marginal {φ : Γ₁ × Γ₂ → ℂ} (hφ : IsGroupCharacter φ) :
    IsGroupCharacter (fun γ₂ : Γ₂ ↦ φ (1, γ₂)) :=
  (isGroupCharacter_iff _).mpr <|
    hφ.comp_monoidHom_of_intertwined (MonoidHom.inr Γ₁ Γ₂)
      (fun h ↦ (1, ConjAct.ofConjAct h)) (fun g ↦ ConjAct.toConjAct g.2)
      (fun _ _ ↦ by simp only [MonoidHom.inr_apply, ConjAct.smul_def, Prod.mk_mul_mk, mul_one,
        Prod.inv_mk, inv_one])
      (fun _ _ ↦ by ext <;> simp only [MonoidHom.inr_apply, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul, Prod.snd_inv,
        mul_one, mul_inv_cancel])

/-- Set-membership form of `Group.IsGroupCharacter.fst_marginal`. -/
theorem fst_marginal_mem_groupCharacterSet {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : φ ∈ groupCharacterSet (Γ₁ × Γ₂)) :
    (fun γ₁ : Γ₁ ↦ φ (γ₁, 1)) ∈ groupCharacterSet Γ₁ :=
  mem_groupCharacterSet_iff.mpr (mem_groupCharacterSet_iff.mp hφ).fst_marginal

/-- Set-membership form of `Group.IsGroupCharacter.snd_marginal`. -/
theorem snd_marginal_mem_groupCharacterSet {φ : Γ₁ × Γ₂ → ℂ}
    (hφ : φ ∈ groupCharacterSet (Γ₁ × Γ₂)) :
    (fun γ₂ : Γ₂ ↦ φ (1, γ₂)) ∈ groupCharacterSet Γ₂ :=
  mem_groupCharacterSet_iff.mpr (mem_groupCharacterSet_iff.mp hφ).snd_marginal

end ProductMarginals

end Group
