module

public import PaperLib.Dynamics.Teichmuller.BorderedCharacterSpace
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Thurston's Asymmetric Metric and the Weil--Petersson Automorphic Cometric

Thurston's asymmetric hyperbolic-length Lipschitz stretch metric, character-space descent, and
explicit strict-asymmetry witness together with the $\mathrm{PSL}_2(\mathbb{R})$-invariant
Weil--Petersson automorphic cometric and harmonic Beltrami duality under standard Lean axioms
(`namespace Fuchsian`):

1. **Thurston's asymmetric metric and character descent**: `Fuchsian.thurstonStretchRatio`,
   `Fuchsian.thurstonAsymDist`, `Fuchsian.thurstonSymDist`, directed triangle inequality
   `Fuchsian.thurstonAsymDist_triangle`, reciprocity non-negativity
   `Fuchsian.thurstonAsymDist_nonneg_of_reciprocity`, $\mathrm{PSL}_2(\mathbb{R})$-conjugation
   invariance (`Fuchsian.thurstonStretchRatio_conj`, `Fuchsian.thurstonAsymDist_conj`),
   character-space descent (`Fuchsian.psl2ConjThurstonAsymDist`,
   `Fuchsian.characterThurstonAsymDist`), and the explicit strict-asymmetry witness on $F_2$
   (`Fuchsian.exists_thurstonAsymDist_ne_symm`).
2. **Weil--Petersson cometric and harmonic Beltrami duality**: weight-$2$ holomorphic Jacobian
   cocycle `Fuchsian.automorphicFactor2` (`Fuchsian.norm_automorphicFactor2`), weight-$4$
   automorphic quadratic differentials `Fuchsian.IsAutomorphicQuadDiff4` (with parabolic constant
   witness `Fuchsian.isAutomorphicQuadDiff4_const_zpowers_upperRightHom`), pointwise and
   integrated Weil--Petersson Hermitian pairings (`Fuchsian.weilPeterssonPointwise`,
   `Fuchsian.weilPeterssonPairing`), harmonic Beltrami differentials `Fuchsian.harmonicBeltrami`
   (`Fuchsian.harmonicBeltrami_duality`, `Fuchsian.harmonicBeltrami_smul`), and
   $\Gamma$-invariance (`Fuchsian.weilPeterssonPointwise_smul`,
   `Fuchsian.weilPeterssonPairing_smul_domain`).

## Main declarations

- `Fuchsian.thurstonStretchRatio`, `Fuchsian.thurstonAsymDist`, `Fuchsian.thurstonSymDist`,
  `Fuchsian.thurstonSymDist_symm`, `Fuchsian.thurstonStretchRatio_self`,
  `Fuchsian.thurstonAsymDist_self`, `Fuchsian.thurstonSymDist_self`,
  `Fuchsian.thurstonStretchRatio_pos`, `Fuchsian.thurstonStretchRatio_mul_le`,
  `Fuchsian.thurstonAsymDist_triangle`, `Fuchsian.thurstonAsymDist_nonneg_of_reciprocity`,
  `Fuchsian.thurstonStretchRatio_conj`, `Fuchsian.thurstonAsymDist_conj`,
  `Fuchsian.exists_thurstonAsymDist_ne_symm`
- `Fuchsian.psl2ConjThurstonAsymDist`, `Fuchsian.psl2ConjThurstonAsymDist_mk`,
  `Fuchsian.characterThurstonAsymDist`, `Fuchsian.characterThurstonAsymDist_mk`
- `Fuchsian.automorphicFactor2`, `Fuchsian.automorphicFactor2_mk`,
  `Fuchsian.automorphicFactor2_mul`, `Fuchsian.norm_automorphicFactor2`
- `Fuchsian.IsAutomorphicQuadDiff4`,
  `Fuchsian.isAutomorphicQuadDiff4_const_zpowers_upperRightHom`,
  `Fuchsian.weilPeterssonPointwise`, `Fuchsian.harmonicBeltrami`,
  `Fuchsian.weilPeterssonPointwise_smul`, `Fuchsian.star_weilPeterssonPointwise`,
  `Fuchsian.weilPeterssonPointwise_self_eq`, `Fuchsian.weilPeterssonPointwise_self_re_nonneg`,
  `Fuchsian.harmonicBeltrami_duality`, `Fuchsian.harmonicBeltrami_smul`,
  `Fuchsian.weilPeterssonPairing`, `Fuchsian.star_weilPeterssonPairing`,
  `Fuchsian.weilPeterssonPairing_self_re_nonneg`, `Fuchsian.weilPeterssonPairing_smul_domain`
-/

public section
noncomputable section

open MeasureTheory Set UpperHalfPlane
open scoped MatrixGroups Pointwise UpperHalfPlane

/-! ### 1. Thurston's Asymmetric Metric, Character-Space Descent, and Strict Asymmetry -/

namespace Fuchsian
open Matrix.ProjectiveSpecialLinearGroup (translationLength translationLength_conj
  translationLength_dilation translationLength_nonneg)
open Matrix.SpecialLinearGroup (dilation)

section ThurstonAsymmetricMetric
variable {G : Type*} [Group G]

/-- **Thurston's asymmetric stretch ratio** $R_{\mathrm{Th}}(S_{\mathrm{hyp}}; \rho_1, \rho_2) =
\sup_{\gamma \in S_{\mathrm{hyp}}} \ell_{\rho_2}(\gamma) / \ell_{\rho_1}(\gamma)$. -/
def thurstonStretchRatio (S_hyp : Set G) (ρ₁ ρ₂ : G →* PSL(2, ℝ)) : ℝ :=
  sSup ((fun γ ↦ translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) '' S_hyp)

theorem thurstonStretchRatio_def (S_hyp : Set G) (ρ₁ ρ₂ : G →* PSL(2, ℝ)) :
    thurstonStretchRatio S_hyp ρ₁ ρ₂ =
      sSup ((fun γ ↦ translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) '' S_hyp) := by rfl

/-- **Thurston's asymmetric Lipschitz metric** $d_{\mathrm{Th}}(S_{\mathrm{hyp}}; \rho_1, \rho_2) =
\log R_{\mathrm{Th}}(S_{\mathrm{hyp}}; \rho_1, \rho_2)$. -/
def thurstonAsymDist (S_hyp : Set G) (ρ₁ ρ₂ : G →* PSL(2, ℝ)) : ℝ :=
  Real.log (thurstonStretchRatio S_hyp ρ₁ ρ₂)

theorem thurstonAsymDist_def (S_hyp : Set G) (ρ₁ ρ₂ : G →* PSL(2, ℝ)) :
    thurstonAsymDist S_hyp ρ₁ ρ₂ = Real.log (thurstonStretchRatio S_hyp ρ₁ ρ₂) := by rfl

/-- Symmetrized length-spectrum distance $\max(d_{\mathrm{Th}}(\rho_1, \rho_2),
d_{\mathrm{Th}}(\rho_2, \rho_1))$. -/
def thurstonSymDist (S_hyp : Set G) (ρ₁ ρ₂ : G →* PSL(2, ℝ)) : ℝ :=
  max (thurstonAsymDist S_hyp ρ₁ ρ₂) (thurstonAsymDist S_hyp ρ₂ ρ₁)

theorem thurstonSymDist_def (S_hyp : Set G) (ρ₁ ρ₂ : G →* PSL(2, ℝ)) :
    thurstonSymDist S_hyp ρ₁ ρ₂ =
      max (thurstonAsymDist S_hyp ρ₁ ρ₂) (thurstonAsymDist S_hyp ρ₂ ρ₁) := by rfl

/-- Symmetry of `thurstonSymDist`. -/
theorem thurstonSymDist_symm (S_hyp : Set G) (ρ₁ ρ₂ : G →* PSL(2, ℝ)) :
    thurstonSymDist S_hyp ρ₁ ρ₂ = thurstonSymDist S_hyp ρ₂ ρ₁ := max_comm _ _

/-- On any nonempty hyperbolic test set `S_hyp`, `thurstonStretchRatio S_hyp ρ₁ ρ₁ = 1`. -/
theorem thurstonStretchRatio_self {S_hyp : Set G} {ρ₁ : G →* PSL(2, ℝ)}
    (hne : S_hyp.Nonempty) (hpos : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ)) :
    thurstonStretchRatio S_hyp ρ₁ ρ₁ = 1 := by
  have himg : ((fun γ ↦ translationLength (ρ₁ γ) / translationLength (ρ₁ γ)) '' S_hyp) = {1} := by
    ext r; simp only [mem_image, mem_singleton_iff]
    refine ⟨fun ⟨γ, hγ, hr⟩ ↦ hr ▸ div_self (hpos γ hγ).ne', fun hr ↦ ?_⟩
    obtain ⟨γ₀, hγ₀⟩ := hne; exact ⟨γ₀, hγ₀, hr ▸ div_self (hpos γ₀ hγ₀).ne'⟩
  rw [thurstonStretchRatio_def, himg, csSup_singleton]

/-- On any nonempty hyperbolic test set `S_hyp`, `thurstonAsymDist S_hyp ρ₁ ρ₁ = 0`. -/
theorem thurstonAsymDist_self {S_hyp : Set G} {ρ₁ : G →* PSL(2, ℝ)}
    (hne : S_hyp.Nonempty) (hpos : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ)) :
    thurstonAsymDist S_hyp ρ₁ ρ₁ = 0 := by
  rw [thurstonAsymDist_def, thurstonStretchRatio_self hne hpos, Real.log_one]

/-- On any nonempty hyperbolic test set `S_hyp`, `thurstonSymDist S_hyp ρ₁ ρ₁ = 0`. -/
theorem thurstonSymDist_self {S_hyp : Set G} {ρ₁ : G →* PSL(2, ℝ)}
    (hne : S_hyp.Nonempty) (hpos : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ)) :
    thurstonSymDist S_hyp ρ₁ ρ₁ = 0 := by
  rw [thurstonSymDist_def, thurstonAsymDist_self hne hpos, max_self]

/-- Strict positivity of `thurstonStretchRatio` on a nonempty hyperbolic test set. -/
theorem thurstonStretchRatio_pos {S_hyp : Set G} {ρ₁ ρ₂ : G →* PSL(2, ℝ)}
    (hne : S_hyp.Nonempty) (h₁ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ))
    (h₂ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₂ γ))
    (hbdd : BddAbove ((fun γ ↦ translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) '' S_hyp)) :
    0 < thurstonStretchRatio S_hyp ρ₁ ρ₂ := by
  obtain ⟨γ₀, hγ₀⟩ := hne
  exact lt_of_lt_of_le (div_pos (h₂ γ₀ hγ₀) (h₁ γ₀ hγ₀)) (le_csSup hbdd ⟨γ₀, hγ₀, rfl⟩)

private lemma thurstonRatio_pointwise_le {S_hyp : Set G} {ρ₁ ρ₂ ρ₃ : G →* PSL(2, ℝ)}
    (hne : S_hyp.Nonempty) (h₁ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ))
    (h₂ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₂ γ))
    (h₃ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₃ γ))
    (hbdd₁₂ : BddAbove ((fun γ ↦ translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) '' S_hyp))
    (hbdd₂₃ : BddAbove ((fun γ ↦ translationLength (ρ₃ γ) / translationLength (ρ₂ γ)) '' S_hyp))
    {γ : G} (hγ : γ ∈ S_hyp) :
    translationLength (ρ₃ γ) / translationLength (ρ₁ γ) ≤
      thurstonStretchRatio S_hyp ρ₁ ρ₂ * thurstonStretchRatio S_hyp ρ₂ ρ₃ := by
  have hpos₁₂ := thurstonStretchRatio_pos hne h₁ h₂ hbdd₁₂
  have hsplit : translationLength (ρ₃ γ) / translationLength (ρ₁ γ) =
      (translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) *
        (translationLength (ρ₃ γ) / translationLength (ρ₂ γ)) := by
    field_simp [(h₁ γ hγ).ne', (h₂ γ hγ).ne']
  rw [hsplit]
  exact mul_le_mul (le_csSup hbdd₁₂ ⟨γ, hγ, rfl⟩) (le_csSup hbdd₂₃ ⟨γ, hγ, rfl⟩)
    (div_pos (h₃ γ hγ) (h₂ γ hγ)).le hpos₁₂.le

/-- Submultiplicativity of `thurstonStretchRatio` across three representations. -/
theorem thurstonStretchRatio_mul_le {S_hyp : Set G} {ρ₁ ρ₂ ρ₃ : G →* PSL(2, ℝ)}
    (hne : S_hyp.Nonempty) (h₁ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ))
    (h₂ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₂ γ))
    (h₃ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₃ γ))
    (hbdd₁₂ : BddAbove ((fun γ ↦ translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) '' S_hyp))
    (hbdd₂₃ : BddAbove ((fun γ ↦ translationLength (ρ₃ γ) / translationLength (ρ₂ γ)) '' S_hyp)) :
    thurstonStretchRatio S_hyp ρ₁ ρ₃ ≤
      thurstonStretchRatio S_hyp ρ₁ ρ₂ * thurstonStretchRatio S_hyp ρ₂ ρ₃ :=
  csSup_le (hne.image _) fun _ ⟨_, hγ, hr⟩ ↦
    hr ▸ thurstonRatio_pointwise_le hne h₁ h₂ h₃ hbdd₁₂ hbdd₂₃ hγ

/-- **Directed triangle inequality for Thurston's asymmetric metric**:
$d_{\mathrm{Th}}(\rho_1, \rho_3) \le d_{\mathrm{Th}}(\rho_1, \rho_2) +
d_{\mathrm{Th}}(\rho_2, \rho_3)$. -/
theorem thurstonAsymDist_triangle {S_hyp : Set G} {ρ₁ ρ₂ ρ₃ : G →* PSL(2, ℝ)}
    (hne : S_hyp.Nonempty) (h₁ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ))
    (h₂ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₂ γ))
    (h₃ : ∀ γ ∈ S_hyp, 0 < translationLength (ρ₃ γ))
    (hbdd₁₂ : BddAbove ((fun γ ↦ translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) '' S_hyp))
    (hbdd₂₃ : BddAbove ((fun γ ↦ translationLength (ρ₃ γ) / translationLength (ρ₂ γ)) '' S_hyp)) :
    thurstonAsymDist S_hyp ρ₁ ρ₃ ≤
      thurstonAsymDist S_hyp ρ₁ ρ₂ + thurstonAsymDist S_hyp ρ₂ ρ₃ := by
  have hpos₁₂ := thurstonStretchRatio_pos hne h₁ h₂ hbdd₁₂
  have hpos₂₃ := thurstonStretchRatio_pos hne h₂ h₃ hbdd₂₃
  have hbdd₁₃ : BddAbove ((fun γ ↦ translationLength (ρ₃ γ) / translationLength (ρ₁ γ)) '' S_hyp) :=
    ⟨thurstonStretchRatio S_hyp ρ₁ ρ₂ * thurstonStretchRatio S_hyp ρ₂ ρ₃,
      fun _ ⟨_, hγ, hr⟩ ↦ hr ▸ thurstonRatio_pointwise_le hne h₁ h₂ h₃ hbdd₁₂ hbdd₂₃ hγ⟩
  have hpos₁₃ := thurstonStretchRatio_pos hne h₁ h₃ hbdd₁₃
  rw [thurstonAsymDist_def, thurstonAsymDist_def, thurstonAsymDist_def,
    ← Real.log_mul hpos₁₂.ne' hpos₂₃.ne']
  exact Real.log_le_log hpos₁₃ (thurstonStretchRatio_mul_le hne h₁ h₂ h₃ hbdd₁₂ hbdd₂₃)

/-- **Reciprocity non-negativity criterion**: if $(\ell_2(\alpha) / \ell_1(\alpha)) \cdot
(\ell_2(\beta) / \ell_1(\beta)) \ge 1$ for $\alpha, \beta \in S_{\mathrm{hyp}}$, then $0 \le
d_{\mathrm{Th}}(S_{\mathrm{hyp}}; \rho_1, \rho_2)$. -/
theorem thurstonAsymDist_nonneg_of_reciprocity {S_hyp : Set G} {ρ₁ ρ₂ : G →* PSL(2, ℝ)}
    (hbdd : BddAbove ((fun γ ↦ translationLength (ρ₂ γ) / translationLength (ρ₁ γ)) '' S_hyp))
    (hrec : ∃ α ∈ S_hyp, ∃ β ∈ S_hyp,
      0 < translationLength (ρ₁ α) ∧ 0 < translationLength (ρ₁ β) ∧
        1 ≤ (translationLength (ρ₂ α) / translationLength (ρ₁ α)) *
          (translationLength (ρ₂ β) / translationLength (ρ₁ β))) :
    0 ≤ thurstonAsymDist S_hyp ρ₁ ρ₂ := by
  obtain ⟨α, hα, β, hβ, hα_pos, hβ_pos, hmul⟩ := hrec
  set rα := translationLength (ρ₂ α) / translationLength (ρ₁ α)
  set rβ := translationLength (ρ₂ β) / translationLength (ρ₁ β)
  have hrα_nn : 0 ≤ rα := div_nonneg (translationLength_nonneg _) hα_pos.le
  have hrβ_nn : 0 ≤ rβ := div_nonneg (translationLength_nonneg _) hβ_pos.le
  have hmax : 1 ≤ rα ∨ 1 ≤ rβ := by by_contra! hlt; nlinarith [hlt.1, hlt.2]
  have h1 : 1 ≤ thurstonStretchRatio S_hyp ρ₁ ρ₂ :=
    hmax.elim (fun h ↦ h.trans (le_csSup hbdd ⟨α, hα, rfl⟩))
      (fun h ↦ h.trans (le_csSup hbdd ⟨β, hβ, rfl⟩))
  rw [thurstonAsymDist_def]; exact Real.log_nonneg h1

/-- Conjugating `ρ₁` or `ρ₂` in `PSL(2, ℝ)` leaves `thurstonStretchRatio` unchanged. -/
@[simp, grind =] theorem thurstonStretchRatio_conj (S_hyp : Set G) (h₁ h₂ : PSL(2, ℝ))
    (ρ₁ ρ₂ : G →* PSL(2, ℝ)) :
    thurstonStretchRatio S_hyp ((↑(MulAut.conj h₁) : PSL(2, ℝ) →* PSL(2, ℝ)).comp ρ₁)
      ((↑(MulAut.conj h₂) : PSL(2, ℝ) →* PSL(2, ℝ)).comp ρ₂) =
        thurstonStretchRatio S_hyp ρ₁ ρ₂ := by
  simp [thurstonStretchRatio_def, MulAut.conj_apply]

/-- Conjugating `ρ₁` or `ρ₂` in `PSL(2, ℝ)` leaves `thurstonAsymDist` unchanged. -/
@[simp, grind =] theorem thurstonAsymDist_conj (S_hyp : Set G) (h₁ h₂ : PSL(2, ℝ))
    (ρ₁ ρ₂ : G →* PSL(2, ℝ)) :
    thurstonAsymDist S_hyp ((↑(MulAut.conj h₁) : PSL(2, ℝ) →* PSL(2, ℝ)).comp ρ₁)
      ((↑(MulAut.conj h₂) : PSL(2, ℝ) →* PSL(2, ℝ)).comp ρ₂) = thurstonAsymDist S_hyp ρ₁ ρ₂ := by
  rw [thurstonAsymDist_def, thurstonStretchRatio_conj, ← thurstonAsymDist_def]
end ThurstonAsymmetricMetric

section AsymmetryWitness
private def freeDilationRep (ℓ₀ ℓ₁ : ℝ) : FreeGroup (Fin 2) →* PSL(2, ℝ) :=
  FreeGroup.lift
    ![((dilation ℓ₀ : SL(2, ℝ)) : PSL(2, ℝ)), ((dilation ℓ₁ : SL(2, ℝ)) : PSL(2, ℝ))]

private def freeTwoGenSet : Set (FreeGroup (Fin 2)) := {FreeGroup.of 0, FreeGroup.of 1}

private lemma csSup_pair_real (a b : ℝ) : sSup ({a, b} : Set ℝ) = max a b := by
  refine le_antisymm (csSup_le ⟨a, mem_insert a {b}⟩ fun x hx ↦ ?_) (max_le ?_ ?_)
  · rcases mem_insert_iff.mp hx with hxa | hxb
    · rw [hxa]; exact le_max_left a b
    · rw [mem_singleton_iff.mp hxb]; exact le_max_right a b
  · exact le_csSup (Set.finite_insert.mpr (Set.finite_singleton b)).bddAbove (mem_insert a {b})
  · exact le_csSup (Set.finite_insert.mpr (Set.finite_singleton b)).bddAbove
      (mem_insert_of_mem a (mem_singleton b))

/-- **Explicit strict asymmetry witness for Thurston's metric**: on `FreeGroup (Fin 2)` with
dilation representations `(1, 1)` vs `(2, 3)`, $d_{\mathrm{Th}}(\rho_1, \rho_2) = \log 3 \ne
-\log 2 = d_{\mathrm{Th}}(\rho_2, \rho_1)$. -/
theorem exists_thurstonAsymDist_ne_symm :
    ∃ (S_hyp : Set (FreeGroup (Fin 2))) (ρ₁ ρ₂ : FreeGroup (Fin 2) →* PSL(2, ℝ)),
      S_hyp.Nonempty ∧
      (∀ γ ∈ S_hyp, 0 < translationLength (ρ₁ γ) ∧ 0 < translationLength (ρ₂ γ)) ∧
      thurstonAsymDist S_hyp ρ₁ ρ₂ = Real.log 3 ∧
      thurstonAsymDist S_hyp ρ₂ ρ₁ = -Real.log 2 ∧
      thurstonAsymDist S_hyp ρ₁ ρ₂ ≠ thurstonAsymDist S_hyp ρ₂ ρ₁ := by
  refine ⟨freeTwoGenSet, freeDilationRep 1 1, freeDilationRep 2 3,
    ⟨FreeGroup.of 0, mem_insert _ _⟩, ?_, ?_, ?_, ?_⟩
  · rintro γ (rfl | rfl) <;> simp [freeDilationRep]
  · have hfwd : thurstonStretchRatio freeTwoGenSet (freeDilationRep 1 1)
        (freeDilationRep 2 3) = 3 := by
      rw [thurstonStretchRatio_def, freeTwoGenSet, image_pair, csSup_pair_real]
      simp [freeDilationRep]; norm_num
    rw [thurstonAsymDist_def, hfwd]
  · have hbwd : thurstonStretchRatio freeTwoGenSet (freeDilationRep 2 3)
        (freeDilationRep 1 1) = 1 / 2 := by
      rw [thurstonStretchRatio_def, freeTwoGenSet, image_pair, csSup_pair_real]
      simp [freeDilationRep]; norm_num
    rw [thurstonAsymDist_def, hbwd, one_div, Real.log_inv]
  · have hfwd : thurstonStretchRatio freeTwoGenSet (freeDilationRep 1 1)
        (freeDilationRep 2 3) = 3 := by
      rw [thurstonStretchRatio_def, freeTwoGenSet, image_pair, csSup_pair_real]
      simp [freeDilationRep]; norm_num
    have hbwd : thurstonStretchRatio freeTwoGenSet (freeDilationRep 2 3)
        (freeDilationRep 1 1) = 1 / 2 := by
      rw [thurstonStretchRatio_def, freeTwoGenSet, image_pair, csSup_pair_real]
      simp [freeDilationRep]; norm_num
    rw [thurstonAsymDist_def, thurstonAsymDist_def, hfwd, hbwd]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3),
      Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
end AsymmetryWitness

section CharacterThurstonMetric

/-- Descent of `Fuchsian.thurstonAsymDist` to `PSL2ConjClass G` via conjugation invariance. -/
def psl2ConjThurstonAsymDist {G : Type*} [Group G] (S_hyp : Set G)
    (q₁ q₂ : PSL2ConjClass G) : ℝ :=
  Quotient.liftOn₂ q₁ q₂ (Fuchsian.thurstonAsymDist S_hyp) fun _ _ _ _ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ ↦ by
    subst hh₁; subst hh₂; simp

/-- Evaluation of `Fuchsian.psl2ConjThurstonAsymDist` on quotient representatives. -/
@[simp, grind =] theorem psl2ConjThurstonAsymDist_mk {G : Type*} [Group G] (S_hyp : Set G)
    (ρ₁ ρ₂ : G →* PSL(2, ℝ)) :
    psl2ConjThurstonAsymDist S_hyp (Quotient.mk (psl2ConjSetoid G) ρ₁)
      (Quotient.mk (psl2ConjSetoid G) ρ₂) = Fuchsian.thurstonAsymDist S_hyp ρ₁ ρ₂ := by rfl

/-- Thurston's asymmetric metric on `BorderedCharacterSpace g n L` over a test set `S_hyp`. -/
def characterThurstonAsymDist {g n : ℕ} {L : Fin n → ℝ}
    (S_hyp : Set (TauCeti.SurfaceGroup.Orientable g n))
    (x₁ x₂ : BorderedCharacterSpace g n L) : ℝ := psl2ConjThurstonAsymDist S_hyp x₁.1 x₂.1

/-- Definitional unfolding of `Fuchsian.characterThurstonAsymDist`. -/
theorem characterThurstonAsymDist_def {g n : ℕ} {L : Fin n → ℝ}
    (S_hyp : Set (TauCeti.SurfaceGroup.Orientable g n))
    (x₁ x₂ : BorderedCharacterSpace g n L) :
    characterThurstonAsymDist S_hyp x₁ x₂ = psl2ConjThurstonAsymDist S_hyp x₁.1 x₂.1 := by rfl

/-- Evaluation of `Fuchsian.characterThurstonAsymDist` on bordered Fuchsian representatives. -/
@[simp, grind =] theorem characterThurstonAsymDist_mk {g n : ℕ} {L : Fin n → ℝ}
    (S_hyp : Set (TauCeti.SurfaceGroup.Orientable g n))
    (ρ₁ ρ₂ : TauCeti.SurfaceGroup.Orientable g n →* PSL(2, ℝ))
    (h₁ : IsBorderedFuchsianRep g n L ρ₁) (h₂ : IsBorderedFuchsianRep g n L ρ₂) :
    characterThurstonAsymDist S_hyp ⟨Quotient.mk _ ρ₁, h₁⟩ ⟨Quotient.mk _ ρ₂, h₂⟩ =
      Fuchsian.thurstonAsymDist S_hyp ρ₁ ρ₂ := by rfl
end CharacterThurstonMetric
end Fuchsian

/-! ### 2. Weil--Petersson Cometric, Harmonic Beltrami Duality, and $\mathrm{PSL}_2(\mathbb{R})$
Invariance -/

namespace Fuchsian
open Matrix.ProjectiveSpecialLinearGroup (smulDeriv smulDeriv_mul smulDeriv_ne_zero upperRightHom)
open Matrix.SpecialLinearGroup (mapGL)

section WeilPeterssonAndBeltrami
/-- Weight-$2$ holomorphic Jacobian factor $\gamma'(z) = (c z + d)^{-2}$ of $g \in
\mathrm{PSL}_2(\mathbb{R})$ at $z \in \mathbb{H}$
(`Matrix.ProjectiveSpecialLinearGroup.smulDeriv`). -/
abbrev automorphicFactor2 : PSL(2, ℝ) → ℍ → ℂ := smulDeriv

/-- On an $\mathrm{SL}_2(\mathbb{R})$ representative $A$, `automorphicFactor2` evaluates to
$((A_{1,0} z + A_{1,1})^2)^{-1}$. -/
theorem automorphicFactor2_mk (A : SL(2, ℝ)) (z : ℍ) :
    automorphicFactor2 (A : PSL(2, ℝ)) z = (((A 1 0 : ℂ) * (z : ℂ) + (A 1 1 : ℂ)) ^ 2)⁻¹ := by
  change smulDeriv (A : PSL(2, ℝ)) z = _; rw [Matrix.SpecialLinearGroup.smulDeriv_coe]
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

/-- Chain-rule cocycle law $\gamma_1'(\gamma_2 \cdot z)\,\gamma_2'(z) = (\gamma_1 \gamma_2)'(z)$. -/
theorem automorphicFactor2_mul (g h : PSL(2, ℝ)) (z : ℍ) :
    automorphicFactor2 (g * h) z = automorphicFactor2 g (h • z) * automorphicFactor2 h z :=
  smulDeriv_mul g h z

/-- Hyperbolic imaginary-part Jacobian identity $\|\gamma'(z)\| = \mathrm{Im}(\gamma \cdot z) /
\mathrm{Im}\,z$. -/
theorem norm_automorphicFactor2 (g : PSL(2, ℝ)) (z : ℍ) :
    ‖automorphicFactor2 g z‖ = (g • z).im / z.im := by
  induction g using QuotientGroup.induction_on with | _ A =>
  have him : (((A : PSL(2, ℝ)) • z : ℍ).im) =
      z.im / Complex.normSq (UpperHalfPlane.denom (mapGL ℝ A) (z : ℂ)) := by
    rw [UpperHalfPlane.pslMk_smul, ← Matrix.SpecialLinearGroup.mapGL_smul,
      UpperHalfPlane.im_smul_eq_div_normSq]; simp
  change ‖smulDeriv (A : PSL(2, ℝ)) z‖ = ((A : PSL(2, ℝ)) • z).im / z.im
  rw [him, Matrix.SpecialLinearGroup.smulDeriv_coe, norm_inv, norm_pow,
    Complex.normSq_eq_norm_sq]
  field_simp [z.im_pos.ne']

/-- Automorphic weight-$4$ quadratic differential predicate for $\Gamma \le
\mathrm{PSL}_2(\mathbb{R})$: $\phi(\gamma \cdot z)\,\gamma'(z)^2 = \phi(z)$. -/
def IsAutomorphicQuadDiff4 (Γ : Subgroup PSL(2, ℝ)) (φ : ℍ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ z : ℍ, φ (γ • z) * (automorphicFactor2 γ z) ^ 2 = φ z

theorem isAutomorphicQuadDiff4_def (Γ : Subgroup PSL(2, ℝ)) (φ : ℍ → ℂ) :
    IsAutomorphicQuadDiff4 Γ φ =
      (∀ γ ∈ Γ, ∀ z : ℍ, φ (γ • z) * (automorphicFactor2 γ z) ^ 2 = φ z) := by rfl

@[simp, grind =] theorem isAutomorphicQuadDiff4_iff {Γ : Subgroup PSL(2, ℝ)} {φ : ℍ → ℂ} :
    IsAutomorphicQuadDiff4 Γ φ ↔
      ∀ γ ∈ Γ, ∀ z : ℍ, φ (γ • z) * (automorphicFactor2 γ z) ^ 2 = φ z := by rfl

/-- Constant functions are weight-$4$ automorphic quadratic differentials for any parabolic
translation subgroup $\langle z \mapsto z + w \rangle \le \mathrm{PSL}_2(\mathbb{R})$. -/
theorem isAutomorphicQuadDiff4_const_zpowers_upperRightHom (w : ℝ) (c : ℂ) :
    IsAutomorphicQuadDiff4 (Subgroup.zpowers (upperRightHom w)) (fun _ : ℍ ↦ c) := by
  intro γ hγ z; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hγ
  have hpow : upperRightHom w ^ n = upperRightHom (n • w) :=
    (AddChar.map_zsmul_eq_zpow upperRightHom n w).symm
  change c * smulDeriv (upperRightHom w ^ n) z ^ 2 = c
  rw [hpow, TauCeti.UpperHalfPlane.smulDeriv_upperRightHom, one_pow, mul_one]

/-- Pointwise Weil--Petersson Hermitian cometric density $(\mathrm{Im}\,z)^4\,\phi(z)\,
\overline{\psi(z)}$ on $\mathbb{H}$. -/
def weilPeterssonPointwise (φ ψ : ℍ → ℂ) (z : ℍ) : ℂ := ((z.im : ℂ) ^ 4) * φ z * star (ψ z)

theorem weilPeterssonPointwise_def (φ ψ : ℍ → ℂ) (z : ℍ) :
    weilPeterssonPointwise φ ψ z = ((z.im : ℂ) ^ 4) * φ z * star (ψ z) := by rfl

/-- Harmonic Beltrami differential $\mu_{\mathrm{harm}}(\psi)(z) = (\mathrm{Im}\,z)^2\,
\overline{\psi(z)}$ dual to $\psi$. -/
def harmonicBeltrami (ψ : ℍ → ℂ) (z : ℍ) : ℂ := ((z.im : ℂ) ^ 2) * star (ψ z)

theorem harmonicBeltrami_def (ψ : ℍ → ℂ) (z : ℍ) :
    harmonicBeltrami ψ z = ((z.im : ℂ) ^ 2) * star (ψ z) := by rfl

/-- **$\Gamma$-invariance of the pointwise Weil--Petersson density** for $\phi, \psi \in
Q_4(\Gamma)$ and $\gamma \in \Gamma$. -/
theorem weilPeterssonPointwise_smul {Γ : Subgroup PSL(2, ℝ)} {φ ψ : ℍ → ℂ}
    (hφ : IsAutomorphicQuadDiff4 Γ φ) (hψ : IsAutomorphicQuadDiff4 Γ ψ)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (z : ℍ) :
    weilPeterssonPointwise φ ψ (γ • z) = weilPeterssonPointwise φ ψ z := by
  set J : ℂ := automorphicFactor2 γ z
  have him : (γ • z).im = ‖J‖ * z.im :=
    ((eq_div_iff z.im_pos.ne').mp (norm_automorphicFactor2 γ z)).symm
  have hJ_norm : ((‖J‖ : ℂ) ^ 4) = J ^ 2 * star (J ^ 2) := by
    have hsq : ((‖J‖ : ℂ) ^ 2) = J * star J := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    calc ((‖J‖ : ℂ) ^ 4) = ((‖J‖ : ℂ) ^ 2) ^ 2 := by ring
      _ = (J * star J) ^ 2 := by rw [hsq]
      _ = J ^ 2 * star (J ^ 2) := by rw [star_pow]; ring
  calc weilPeterssonPointwise φ ψ (γ • z)
      = ((((γ • z).im : ℝ) : ℂ) ^ 4) * φ (γ • z) * star (ψ (γ • z)) := by
          rw [weilPeterssonPointwise_def]
    _ = ((‖J‖ : ℂ) ^ 4 * (z.im : ℂ) ^ 4) * φ (γ • z) * star (ψ (γ • z)) := by
        rw [him, Complex.ofReal_mul, mul_pow]
    _ = ((z.im : ℂ) ^ 4) * (φ (γ • z) * J ^ 2) * star (ψ (γ • z) * J ^ 2) := by
        rw [hJ_norm, star_mul]; ring
    _ = weilPeterssonPointwise φ ψ z := by
        rw [hφ γ hγ z, hψ γ hγ z, weilPeterssonPointwise_def]

/-- Hermitian conjugate symmetry of `weilPeterssonPointwise`. -/
@[simp] theorem star_weilPeterssonPointwise (φ ψ : ℍ → ℂ) (z : ℍ) :
    star (weilPeterssonPointwise φ ψ z) = weilPeterssonPointwise ψ φ z := by
  simp only [weilPeterssonPointwise_def, star_mul, star_pow, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_conj]; ring

/-- Self-pairing formula `weilPeterssonPointwise φ φ z = (z.im ^ 4 * ‖φ z‖ ^ 2 : ℂ)`. -/
theorem weilPeterssonPointwise_self_eq (φ : ℍ → ℂ) (z : ℍ) :
    weilPeterssonPointwise φ φ z = ((z.im ^ 4 * ‖φ z‖ ^ 2 : ℝ) : ℂ) := by
  rw [weilPeterssonPointwise_def, mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]; push_cast; ring

/-- Pointwise non-negativity $0 \le \mathrm{Re}\,\langle \phi, \phi \rangle_{\mathrm{WP}, z}$. -/
theorem weilPeterssonPointwise_self_re_nonneg (φ : ℍ → ℂ) (z : ℍ) :
    0 ≤ (weilPeterssonPointwise φ φ z).re := by
  rw [weilPeterssonPointwise_self_eq, Complex.ofReal_re]; positivity

/-- **Harmonic Beltrami duality**: $\phi(z)\,\mu_{\mathrm{harm}}(\psi)(z)\,(\mathrm{Im}\,z)^2 =
\langle \phi, \psi \rangle_{\mathrm{WP}, z}$. -/
theorem harmonicBeltrami_duality (φ ψ : ℍ → ℂ) (z : ℍ) :
    φ z * harmonicBeltrami ψ z * ((z.im : ℂ) ^ 2) = weilPeterssonPointwise φ ψ z := by
  rw [harmonicBeltrami_def, weilPeterssonPointwise_def]; ring

/-- Automorphic $(-1, 1)$ Beltrami transformation law $\mu_{\mathrm{harm}}(\psi)(\gamma \cdot z)\,
\overline{\gamma'(z)} / \gamma'(z) = \mu_{\mathrm{harm}}(\psi)(z)$ for $\psi \in Q_4(\Gamma)$. -/
theorem harmonicBeltrami_smul {Γ : Subgroup PSL(2, ℝ)} {ψ : ℍ → ℂ}
    (hψ : IsAutomorphicQuadDiff4 Γ ψ) {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (z : ℍ) :
    harmonicBeltrami ψ (γ • z) * (star (automorphicFactor2 γ z) / automorphicFactor2 γ z) =
      harmonicBeltrami ψ z := by
  set J : ℂ := automorphicFactor2 γ z
  have hJ_ne : J ≠ 0 := smulDeriv_ne_zero γ z
  have him : (γ • z).im = ‖J‖ * z.im :=
    ((eq_div_iff z.im_pos.ne').mp (norm_automorphicFactor2 γ z)).symm
  have hsq : ((‖J‖ : ℂ) ^ 2) = J * star J := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hstar : star (ψ (γ • z)) * star (J ^ 2) = star (ψ z) := by
    rw [mul_comm, ← star_mul, hψ γ hγ z]
  rw [harmonicBeltrami_def, harmonicBeltrami_def, him, Complex.ofReal_mul, mul_pow, hsq]
  calc (J * star J * (z.im : ℂ) ^ 2) * star (ψ (γ • z)) * (star J / J)
      = ((z.im : ℂ) ^ 2) * (star (ψ (γ • z)) * star (J ^ 2)) * (J / J) := by
          rw [star_pow]; ring
    _ = ((z.im : ℂ) ^ 2) * star (ψ z) := by rw [hstar, div_self hJ_ne, mul_one]

/-- **Weil--Petersson Hermitian inner product** over $D \subseteq \mathbb{H}$ with respect to the
hyperbolic area measure `volume : Measure ℍ` ($dx\,dy / y^2$). -/
def weilPeterssonPairing (D : Set ℍ) (φ ψ : ℍ → ℂ) : ℂ :=
  ∫ z in D, weilPeterssonPointwise φ ψ z ∂(volume : Measure ℍ)

theorem weilPeterssonPairing_def (D : Set ℍ) (φ ψ : ℍ → ℂ) :
    weilPeterssonPairing D φ ψ =
      ∫ z in D, weilPeterssonPointwise φ ψ z ∂(volume : Measure ℍ) := by rfl

/-- Hermitian conjugate symmetry of `weilPeterssonPairing`. -/
theorem star_weilPeterssonPairing (D : Set ℍ) (φ ψ : ℍ → ℂ) :
    star (weilPeterssonPairing D φ ψ) = weilPeterssonPairing D ψ φ := by
  rw [weilPeterssonPairing_def, weilPeterssonPairing_def, Complex.star_def, ← integral_conj]
  simp_rw [← Complex.star_def, star_weilPeterssonPointwise]

/-- Non-negativity $0 \le \mathrm{Re}\,\langle \phi, \phi \rangle_{\mathrm{WP}, D}$ for any domain
$D \subseteq \mathbb{H}$. -/
theorem weilPeterssonPairing_self_re_nonneg (D : Set ℍ) (φ : ℍ → ℂ) :
    0 ≤ (weilPeterssonPairing D φ φ).re := by
  have hcongr : (fun z : ℍ ↦ weilPeterssonPointwise φ φ z) =
      fun z : ℍ ↦ (RCLike.ofReal (z.im ^ 4 * ‖φ z‖ ^ 2) : ℂ) :=
    funext (weilPeterssonPointwise_self_eq φ)
  rw [weilPeterssonPairing_def, hcongr, integral_ofReal, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_re]
  exact integral_nonneg fun z ↦ by positivity

/-- **Fundamental-domain invariance of `weilPeterssonPairing`** under $\gamma \in \Gamma$. -/
theorem weilPeterssonPairing_smul_domain {Γ : Subgroup PSL(2, ℝ)} {φ ψ : ℍ → ℂ}
    (hφ : IsAutomorphicQuadDiff4 Γ φ) (hψ : IsAutomorphicQuadDiff4 Γ ψ)
    {γ : PSL(2, ℝ)} (hγ : γ ∈ Γ) (D : Set ℍ) :
    weilPeterssonPairing (γ • D) φ ψ = weilPeterssonPairing D φ ψ := by
  have hemb : MeasurableEmbedding (fun z : ℍ ↦ γ • z) :=
    (Homeomorph.smul γ).measurableEmbedding
  have hmp : MeasurePreserving (fun z : ℍ ↦ γ • z) (volume : Measure ℍ)
      (volume : Measure ℍ) :=
    measurePreserving_smul γ (volume : Measure ℍ)
  rw [weilPeterssonPairing_def, ← Set.image_smul, hmp.setIntegral_image_emb hemb]
  simp_rw [weilPeterssonPointwise_smul hφ hψ hγ, weilPeterssonPairing_def]
end WeilPeterssonAndBeltrami
end Fuchsian
