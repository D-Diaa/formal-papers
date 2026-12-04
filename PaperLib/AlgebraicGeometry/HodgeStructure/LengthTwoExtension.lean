module

public import PaperLib.AlgebraicGeometry.HodgeStructure.IntermediateJacobian.Carlson
public import TauCeti.Geometry.Hodge.Mixed.Strictness

import PaperLib.Geometry.Hodge.MixedNumber
import Mathlib.Algebra.Module.Projective
import TauCeti.Geometry.Hodge.Mixed.Bigrading
import TauCeti.Geometry.Hodge.Mixed.Prod

/-!
# Length-Two Mixed Hodge Extensions and Deligne Splitting Symmetry

Domain-agnostic Hodge-theoretic infrastructure under standard Lean axioms for general Carlson
two-step extensions of pure Hodge structures and exact conjugate symmetry of Deligne's canonical
bigrading in weight length two:

1. **General Carlson two-step extensions ($0 \to A \to B \to C \to 0$)**:
   `carlsonHomWeightFiltration`, `carlsonHomShearEquiv`, `carlsonHomHodgeFiltration`,
   `carlsonHomExtension`, `carlsonHomInl`, `carlsonHomSnd`, framed integral isomorphism and
   integral/rational splitting criteria in $J^0(\underline{\mathrm{Hom}}(C, A))$, unconditional
   existence of complex Hodge sections `MixedHodgeStructure.Hom.exists_hodgeSection_of_surjective`,
   and the canonical Carlson extension class `carlsonExtensionClass` of any integral short exact
   sequence of mixed Hodge structures with pure kernel and quotient.
2. **Exact conjugate symmetry of Deligne's splitting in length two**:
   `MixedHodgeStructure.map_latticeConj_deligneSplitting_eq_of_length_two` proving
   $\overline{I^{p, q}} = I^{q, p}$ for all $p, q \in \mathbb{Z}$ whenever $W_{n - 1} = 0$ and
   $W_{n + 1} = V$, explicit intersection formulas $I^{p, q} = F^p \cap \overline{F}^q$ at top
   weight $p + q = n + 1$, and length-three sharpness counterexamples on weights `{0, 2}` and
   `{-2, 0}`.

## Main declarations

* `TauCeti.Hodge.carlsonHomWeightFiltration`, `TauCeti.Hodge.carlsonHomShearEquiv`,
  `TauCeti.Hodge.carlsonHomHodgeFiltration`, `TauCeti.Hodge.carlsonHomExtension`,
  `TauCeti.Hodge.carlsonHomInl`, `TauCeti.Hodge.carlsonHomSnd`,
  `TauCeti.Hodge.exists_framedIntEquiv_carlsonHomExtension_iff_intermediateJacobianMk_eq`,
  `TauCeti.Hodge.exists_intSection_carlsonHomSnd_iff`,
  `TauCeti.Hodge.exists_section_carlsonHomSnd_iff`,
  `TauCeti.Hodge.MixedHodgeStructure.Hom.exists_hodgeSection_of_surjective`,
  `TauCeti.Hodge.carlsonExtensionClass`,
  `TauCeti.Hodge.carlsonExtensionClass_eq_mk_of_sections`.
* `TauCeti.Hodge.MixedHodgeStructure.map_latticeConj_deligneSplitting_eq_of_length_two`,
  `TauCeti.Hodge.MixedHodgeStructure.deligneSplitting_eq_F_inf_conjF_of_length_two_add_eq_succ`,
  `TauCeti.Hodge.carlsonHomExtension_tate_zero_neg_one_deligneSplitting_conj_ne`,
  `TauCeti.Hodge.carlsonExtension_tate_one_I_deligneSplitting_conj_ne`.
-/

public section

namespace TauCeti.Hodge

open IsBaseChange

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ uT

/-! ### 1. General Carlson two-step extensions of integral pure Hodge structures -/

section CarlsonHomExtension

variable {Aℤ : Type u₁} {Aℚ : Type v₁} {Aℂ : Type w₁}
  {Cℤ : Type u₂} {Cℚ : Type v₂} {Cℂ : Type w₂}
  [AddCommGroup Aℤ] [AddCommGroup Aℚ] [Module ℚ Aℚ] [AddCommGroup Aℂ] [Module ℂ Aℂ]
  [AddCommGroup Cℤ] [AddCommGroup Cℚ] [Module ℚ Cℚ] [AddCommGroup Cℂ] [Module ℂ Cℂ]
  {ιAℚ : Aℤ →ₗ[ℤ] Aℚ} {ιAℂ : Aℤ →ₗ[ℤ] Aℂ} {ιCℚ : Cℤ →ₗ[ℤ] Cℚ} {ιCℂ : Cℤ →ₗ[ℤ] Cℂ}

variable (Aℚ Cℚ) in
/-- Increasing rational weight filtration on `Aℚ × Cℚ` for a two-step extension of weight-`nC`
`hsC` by weight-`nA` `hsA` (`nA < nC`). -/
def carlsonHomWeightFiltration (nA nC k : ℤ) : Submodule ℚ (Aℚ × Cℚ) :=
  if k < nA then ⊥ else if k < nC then (⊤ : Submodule ℚ Aℚ).prod ⊥ else ⊤

variable (Aℚ Cℚ) in
/-- Unfolding identity for `carlsonHomWeightFiltration`. -/
theorem carlsonHomWeightFiltration_def (nA nC k : ℤ) :
    carlsonHomWeightFiltration Aℚ Cℚ nA nC k =
      if k < nA then ⊥ else if k < nC then (⊤ : Submodule ℚ Aℚ).prod ⊥ else ⊤ := by
  rw [carlsonHomWeightFiltration]

/-- Below weight `nA`, `carlsonHomWeightFiltration Aℚ Cℚ nA nC k` is `⊥`. -/
@[simp] theorem carlsonHomWeightFiltration_of_lt {nA nC k : ℤ} (h : k < nA) :
    carlsonHomWeightFiltration Aℚ Cℚ nA nC k = ⊥ := by
  rw [carlsonHomWeightFiltration_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- For `nA ≤ k < nC`, `carlsonHomWeightFiltration Aℚ Cℚ nA nC k` is `⊤ × ⊥`. -/
@[simp] theorem carlsonHomWeightFiltration_of_ge_of_lt {nA nC k : ℤ} (hA : nA ≤ k) (hC : k < nC) :
    carlsonHomWeightFiltration Aℚ Cℚ nA nC k = (⊤ : Submodule ℚ Aℚ).prod ⊥ := by
  rw [carlsonHomWeightFiltration_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hA),
    ite_eq_left_iff.mpr fun h ↦ absurd hC h]

/-- For `nA < nC` and `nC ≤ k`, `carlsonHomWeightFiltration Aℚ Cℚ nA nC k` is `⊤`. -/
@[simp] theorem carlsonHomWeightFiltration_of_ge {nA nC k : ℤ} (hn : nA < nC) (hC : nC ≤ k) :
    carlsonHomWeightFiltration Aℚ Cℚ nA nC k = ⊤ := by
  rw [carlsonHomWeightFiltration_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hC)]

/-- Unipotent `ℂ`-linear shear equivalence $\tau_\psi(a, c) = (a + \psi(c), c)$ on `Aℂ × Cℂ`. -/
def carlsonHomShearEquiv (ψ : Cℂ →ₗ[ℂ] Aℂ) : (Aℂ × Cℂ) ≃ₗ[ℂ] (Aℂ × Cℂ) where
  toFun x := (x.1 + ψ x.2, x.2)
  invFun x := (x.1 - ψ x.2, x.2)
  map_add' x y := Prod.ext (by simp; abel) rfl
  map_smul' r x := Prod.ext (by simp [smul_add]) rfl
  left_inv x := Prod.ext (by simp) rfl
  right_inv x := Prod.ext (by simp) rfl

/-- Evaluation of `carlsonHomShearEquiv ψ` at `x : Aℂ × Cℂ`. -/
@[simp, grind =] theorem carlsonHomShearEquiv_apply (ψ : Cℂ →ₗ[ℂ] Aℂ) (x : Aℂ × Cℂ) :
    carlsonHomShearEquiv ψ x = (x.1 + ψ x.2, x.2) := by rfl

/-- Evaluation of `(carlsonHomShearEquiv ψ).symm` at `x : Aℂ × Cℂ`. -/
@[simp, grind =] theorem carlsonHomShearEquiv_symm_apply (ψ : Cℂ →ₗ[ℂ] Aℂ) (x : Aℂ × Cℂ) :
    (carlsonHomShearEquiv ψ).symm x = (x.1 - ψ x.2, x.2) := by rfl

/-- Decreasing complex Hodge filtration
$F_\psi^p = \{(a + \psi(c), c) \mid a \in F^p A_{\mathbb{C}},\, c \in F^p C_{\mathbb{C}}\}$
on `Aℂ × Cℂ`. -/
noncomputable def carlsonHomHodgeFiltration {hAℂ : IsBaseChange ℂ ιAℂ}
    {hCℂ : IsBaseChange ℂ ιCℂ} {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA)
    (hsC : HodgeStructure hCℂ nC) (ψ : Cℂ →ₗ[ℂ] Aℂ) (p : ℤ) : Submodule ℂ (Aℂ × Cℂ) :=
  ((hsA.F p).prod (hsC.F p)).map (carlsonHomShearEquiv ψ).toLinearMap

/-- Unfolding identity for `carlsonHomHodgeFiltration`. -/
theorem carlsonHomHodgeFiltration_def {hAℂ : IsBaseChange ℂ ιAℂ} {hCℂ : IsBaseChange ℂ ιCℂ}
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) (p : ℤ) :
    carlsonHomHodgeFiltration hsA hsC ψ p =
      ((hsA.F p).prod (hsC.F p)).map (carlsonHomShearEquiv ψ).toLinearMap := by rfl

/-- Existential membership criterion for `carlsonHomHodgeFiltration`. -/
@[simp, grind =] theorem mem_carlsonHomHodgeFiltration_iff {hAℂ : IsBaseChange ℂ ιAℂ}
    {hCℂ : IsBaseChange ℂ ιCℂ} {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA)
    (hsC : HodgeStructure hCℂ nC) (ψ : Cℂ →ₗ[ℂ] Aℂ) (p : ℤ) (x : Aℂ × Cℂ) :
    x ∈ carlsonHomHodgeFiltration hsA hsC ψ p ↔
      ∃ a ∈ hsA.F p, ∃ c ∈ hsC.F p, (a + ψ c, c) = x := by
  rw [carlsonHomHodgeFiltration_def]
  exact ⟨fun ⟨⟨a, c⟩, ⟨ha, hc⟩, h⟩ ↦ ⟨a, ha, c, hc, by simpa using h⟩,
    fun ⟨a, ha, c, hc, h⟩ ↦ ⟨(a, c), ⟨ha, hc⟩, by simpa using h⟩⟩

/-- Coordinate membership criterion `x.1 - ψ x.2 ∈ hsA.F p ∧ x.2 ∈ hsC.F p` for
`carlsonHomHodgeFiltration`. -/
theorem mem_carlsonHomHodgeFiltration_iff_sub {hAℂ : IsBaseChange ℂ ιAℂ}
    {hCℂ : IsBaseChange ℂ ιCℂ} {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA)
    (hsC : HodgeStructure hCℂ nC) (ψ : Cℂ →ₗ[ℂ] Aℂ) (p : ℤ) (x : Aℂ × Cℂ) :
    x ∈ carlsonHomHodgeFiltration hsA hsC ψ p ↔ x.1 - ψ x.2 ∈ hsA.F p ∧ x.2 ∈ hsC.F p := by
  rw [mem_carlsonHomHodgeFiltration_iff]
  refine ⟨fun ⟨a, ha, c, hc, h⟩ ↦ ?_, fun ⟨ha, hc⟩ ↦ ⟨x.1 - ψ x.2, ha, x.2, hc, ?_⟩⟩
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    exact ⟨by rw [← h1, add_sub_cancel_right]; exact ha, hc⟩
  · exact Prod.ext (sub_add_cancel x.1 (ψ x.2)) rfl

private theorem isHodgeBigrading_carlsonHom (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    IsHodgeBigrading (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
      (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) (carlsonHomWeightFiltration Aℚ Cℚ nA nC)
      (carlsonHomHodgeFiltration hsA hsC ψ)
      (fun pq ↦ (((MixedHodgeStructure.ofPure hAℚ hAℂ hsA).deligneSplittingFamily pq).prod
        ((MixedHodgeStructure.ofPure hCℚ hCℂ hsC).deligneSplittingFamily pq)).map
        (carlsonHomShearEquiv ψ).toLinearMap) := by
  let mhsA := MixedHodgeStructure.ofPure hAℚ hAℂ hsA
  let mhsC := MixedHodgeStructure.ofPure hCℚ hCℂ hsC
  let h0 := mhsA.isHodgeBigrading_deligneSplittingFamily.prod
    mhsC.isHodgeBigrading_deligneSplittingFamily
  let τ := (carlsonHomShearEquiv ψ).toLinearMap
  have hWQ : ∀ k, (mhsA.WQ k).prod (mhsC.WQ k) = carlsonHomWeightFiltration Aℚ Cℚ nA nC k :=
    fun k ↦ by
      rw [MixedHodgeStructure.ofPure_WQ, MixedHodgeStructure.ofPure_WQ, carlsonHomWeightFiltration]
      split_ifs with hkA hkC
      · rw [concentratedWeightFiltration_of_lt hkA, concentratedWeightFiltration_of_lt (by omega),
          Submodule.prod_bot]
      · rw [concentratedWeightFiltration_of_le (not_lt.mp hkA),
          concentratedWeightFiltration_of_lt hkC]
      · rw [concentratedWeightFiltration_of_le (not_lt.mp hkA),
          concentratedWeightFiltration_of_le (not_lt.mp hkC), Submodule.prod_top]
  have hshear_WC : ∀ k, (rationalToComplexSubmodule (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
      (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)
      (carlsonHomWeightFiltration Aℚ Cℚ nA nC k)).map τ =
      rationalToComplexSubmodule (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
        (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)
        (carlsonHomWeightFiltration Aℚ Cℚ nA nC k) := fun k ↦ by
    simp only [carlsonHomWeightFiltration]; split_ifs
    · rw [rationalToComplexSubmodule_bot, Submodule.map_bot]
    · rw [rationalToComplexSubmodule_prod hAℚ hAℂ hCℚ hCℂ, rationalToComplexSubmodule_top,
        rationalToComplexSubmodule_bot]
      refine le_antisymm ?_ fun ⟨a, c⟩ ⟨_, hc⟩ ↦ ?_
      · rintro _ ⟨⟨a, c⟩, ⟨_, hc⟩, rfl⟩; have hc0 : c = 0 := hc; subst hc0
        exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
      · have hc0 : c = 0 := hc; subst hc0
        exact ⟨(a, 0), ⟨Submodule.mem_top, Submodule.zero_mem _⟩, by simp [τ]⟩
    · rw [rationalToComplexSubmodule_top, Submodule.map_top, LinearMap.range_eq_top]
      exact (carlsonHomShearEquiv ψ).surjective
  refine ⟨fun pq ↦ ?_, fun k ↦ ?_, fun p ↦ ?_, fun pq ↦ ?_⟩
  · rw [disjoint_iff]
    have heq : (⨆ j, ⨆ (_ : j ≠ pq),
        ((mhsA.deligneSplittingFamily j).prod (mhsC.deligneSplittingFamily j)).map τ) =
        (⨆ j, ⨆ (_ : j ≠ pq),
          (mhsA.deligneSplittingFamily j).prod (mhsC.deligneSplittingFamily j)).map τ := by
      rw [Submodule.map_iSup]; exact iSup_congr fun _ ↦ (Submodule.map_iSup _ _).symm
    rw [heq, ← Submodule.map_inf _ (carlsonHomShearEquiv ψ).injective,
      disjoint_iff.mp (h0.iSupIndep pq), Submodule.map_bot]
  · rw [← hshear_WC k, ← hWQ k, h0.rationalToComplexSubmodule_eq_iSup k, Submodule.map_iSup]
    exact iSup_congr fun _ ↦ Submodule.map_iSup _ _
  · rw [carlsonHomHodgeFiltration, ← congrFun (MixedHodgeStructure.ofPure_F hAℚ hAℂ hsA) p,
      ← congrFun (MixedHodgeStructure.ofPure_F hCℚ hCℂ hsC) p, h0.F_eq_iSup p, Submodule.map_iSup]
    exact iSup_congr fun _ ↦ Submodule.map_iSup _ _
  · rintro _ ⟨_, ⟨⟨a, c⟩, ⟨ha, hc⟩, rfl⟩, rfl⟩
    change latticeConj _ (a + ψ c, c) ∈ _
    rw [latticeConj_prodMap hAℂ hCℂ, map_add]
    by_cases hpqC : pq.1 + pq.2 = nC
    · have hc_piece : c ∈ hsC.piece pq.1 := by
        rwa [MixedHodgeStructure.deligneSplittingFamily_apply,
          MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hCℚ hCℂ hsC hpqC] at hc
      have hc_conj : latticeConj hCℂ c ∈ mhsC.deligneSplittingFamily pq.swap := by
        rw [MixedHodgeStructure.deligneSplittingFamily_apply, Prod.fst_swap, Prod.snd_swap,
          MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hCℚ hCℂ hsC (by omega),
          show pq.2 = nC - pq.1 by omega, ← latticeConjugation_toEquiv_apply]
        exact hsC.conj_mem_piece hc_piece
      have hmid : (latticeConj hAℂ a + latticeConj hAℂ (ψ c) - ψ (latticeConj hCℂ c), (0 : Cℂ)) ∈
          rationalToComplexSubmodule (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
            (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)
            (carlsonHomWeightFiltration Aℚ Cℚ nA nC (pq.1 + pq.2 - 1)) := by
        rw [carlsonHomWeightFiltration_of_ge_of_lt (by omega) (by omega),
          rationalToComplexSubmodule_prod hAℚ hAℂ hCℚ hCℂ, rationalToComplexSubmodule_top,
          rationalToComplexSubmodule_bot]
        exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
      have htot : (latticeConj hAℂ a + latticeConj hAℂ (ψ c), latticeConj hCℂ c) =
          τ (0, latticeConj hCℂ c) +
            (latticeConj hAℂ a + latticeConj hAℂ (ψ c) - ψ (latticeConj hCℂ c), 0) :=
        Prod.ext (by simp [τ]) (by simp [τ])
      rw [htot]
      exact Submodule.add_mem_sup ⟨(0, latticeConj hCℂ c), ⟨Submodule.zero_mem _, hc_conj⟩, rfl⟩
        hmid
    · have hc0 : c = 0 := by
        simp only [MixedHodgeStructure.deligneSplittingFamily_apply,
          MixedHodgeStructure.ofPure_deligneSplitting_eq_bot_of_add_ne hCℚ hCℂ hsC hpqC] at hc
        exact hc
      subst hc0; simp only [map_zero, add_zero]
      by_cases hpqA : pq.1 + pq.2 = nA
      · have ha_piece : a ∈ hsA.piece pq.1 := by
          rwa [MixedHodgeStructure.deligneSplittingFamily_apply,
            MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hAℚ hAℂ hsA hpqA] at ha
        have ha_conj : latticeConj hAℂ a ∈ mhsA.deligneSplittingFamily pq.swap := by
          rw [MixedHodgeStructure.deligneSplittingFamily_apply, Prod.fst_swap, Prod.snd_swap,
            MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hAℚ hAℂ hsA (by omega),
            show pq.2 = nA - pq.1 by omega, ← latticeConjugation_toEquiv_apply]
          exact hsA.conj_mem_piece ha_piece
        exact Submodule.mem_sup_left ⟨(latticeConj hAℂ a, 0),
          ⟨ha_conj, Submodule.zero_mem _⟩, by simp⟩
      · have ha0 : a = 0 := by
          simp only [MixedHodgeStructure.deligneSplittingFamily_apply,
            MixedHodgeStructure.ofPure_deligneSplitting_eq_bot_of_add_ne hAℚ hAℂ hsA hpqA] at ha
          exact ha
        subst ha0; rw [map_zero]; exact Submodule.zero_mem _

/-- **Carlson's general two-step mixed Hodge extension** $0 \to A \to B_\psi \to C \to 0$ on
`(Aℤ × Cℤ, Aℚ × Cℚ, Aℂ × Cℂ)` attached to `hsA` (weight `nA`), `hsC` (weight `nC`, `nA < nC`),
and `ψ : Cℂ →ₗ[ℂ] Aℂ`. -/
noncomputable def carlsonHomExtension (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    MixedHodgeStructure (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
      (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) :=
  MixedHodgeStructure.ofIsHodgeBigrading
    (isHodgeBigrading_carlsonHom hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ)
    ⟨nC, carlsonHomWeightFiltration_of_ge hn le_rfl⟩
    ⟨nA - 1, carlsonHomWeightFiltration_of_lt (by omega)⟩
    (by
      obtain ⟨pA, hpA⟩ := hsA.F_top; obtain ⟨pC, hpC⟩ := hsC.F_top
      refine ⟨min pA pC, ?_⟩
      rw [carlsonHomHodgeFiltration_def, hsA.F_eq_top_of_le hpA (min_le_left _ _),
        hsC.F_eq_top_of_le hpC (min_le_right _ _), Submodule.prod_top, Submodule.map_top,
        LinearMap.range_eq_top]
      exact (carlsonHomShearEquiv ψ).surjective)
    (by
      obtain ⟨pA, hpA⟩ := hsA.F_bot; obtain ⟨pC, hpC⟩ := hsC.F_bot
      refine ⟨max pA pC, ?_⟩
      rw [carlsonHomHodgeFiltration_def, hsA.F_eq_bot_of_le hpA (le_max_left _ _),
        hsC.F_eq_bot_of_le hpC (le_max_right _ _), Submodule.prod_bot, Submodule.map_bot])

/-- The rational weight filtration of `carlsonHomExtension` is `carlsonHomWeightFiltration`. -/
@[simp] theorem carlsonHomExtension_WQ (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).WQ =
      carlsonHomWeightFiltration Aℚ Cℚ nA nC := by
  rw [carlsonHomExtension, MixedHodgeStructure.ofIsHodgeBigrading_WQ]

/-- The complex Hodge filtration of `carlsonHomExtension` is `carlsonHomHodgeFiltration`. -/
@[simp] theorem carlsonHomExtension_F (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).F =
      carlsonHomHodgeFiltration hsA hsC ψ := by
  rw [carlsonHomExtension, MixedHodgeStructure.ofIsHodgeBigrading_F]

/-- Canonical mixed Hodge inclusion $f : A \to B_\psi$ (`a ↦ (a, 0)`). -/
noncomputable def carlsonHomInl (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA)
      (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ) where
  toRatLinearMap := LinearMap.inl ℚ Aℚ Cℚ
  map_mem_WQ k a ha := by
    rw [MixedHodgeStructure.ofPure_WQ] at ha
    rcases lt_or_ge k nA with hkA | hkA
    · rw [concentratedWeightFiltration_of_lt hkA, Submodule.mem_bot] at ha
      subst ha; exact Submodule.zero_mem _
    · rw [carlsonHomExtension_WQ, carlsonHomWeightFiltration_def,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hkA)]
      split_ifs <;> [exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩; exact Submodule.mem_top]
  map_mem_F p a ha := by
    rw [MixedHodgeStructure.ofPure_F] at ha
    rw [rationalMapToComplex_inl hAℚ hAℂ hCℚ hCℂ, carlsonHomExtension_F,
      mem_carlsonHomHodgeFiltration_iff]
    exact ⟨a, ha, 0, Submodule.zero_mem _, by simp⟩

/-- The underlying rational linear map of `carlsonHomInl` is `LinearMap.inl ℚ Aℚ Cℚ`. -/
@[simp, grind =] theorem carlsonHomInl_toRatLinearMap (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (carlsonHomInl hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toRatLinearMap = LinearMap.inl ℚ Aℚ Cℚ := by rfl

/-- The complex linear map of `carlsonHomInl` is `LinearMap.inl ℂ Aℂ Cℂ`. -/
@[simp] theorem carlsonHomInl_toLinearMap (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (carlsonHomInl hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toLinearMap = LinearMap.inl ℂ Aℂ Cℂ := by
  rw [MixedHodgeStructure.Hom.toLinearMap_def, carlsonHomInl_toRatLinearMap,
    rationalMapToComplex_inl hAℚ hAℂ hCℚ hCℂ]

/-- Evaluation of `carlsonHomInl` on complex vectors `a : Aℂ`. -/
@[grind =] theorem carlsonHomInl_apply (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) (a : Aℂ) :
    carlsonHomInl hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ a = (a, 0) := by
  change (carlsonHomInl hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toLinearMap a = (a, 0)
  rw [carlsonHomInl_toLinearMap]; rfl

/-- Canonical mixed Hodge projection $g : B_\psi \to C$ (`(a, c) ↦ c`). -/
noncomputable def carlsonHomSnd (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    MixedHodgeStructure.Hom (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ)
      (MixedHodgeStructure.ofPure hCℚ hCℂ hsC) where
  toRatLinearMap := LinearMap.snd ℚ Aℚ Cℚ
  map_mem_WQ k x hx := by
    rw [MixedHodgeStructure.ofPure_WQ]
    rcases lt_or_ge k nC with hkC | hkC
    · rw [concentratedWeightFiltration_of_lt hkC, Submodule.mem_bot]
      rw [carlsonHomExtension_WQ, carlsonHomWeightFiltration_def] at hx
      split_ifs at hx with hkA
      · exact (Prod.ext_iff.mp ((Submodule.mem_bot _).mp hx)).2
      · exact hx.2
    · rw [concentratedWeightFiltration_of_le hkC]; exact Submodule.mem_top
  map_mem_F p x hx := by
    rw [MixedHodgeStructure.ofPure_F, rationalMapToComplex_snd hAℚ hAℂ hCℚ hCℂ]
    exact ((mem_carlsonHomHodgeFiltration_iff_sub hsA hsC ψ p x).mp
      (carlsonHomExtension_F hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ ▸ hx)).2

/-- The underlying rational linear map of `carlsonHomSnd` is `LinearMap.snd ℚ Aℚ Cℚ`. -/
@[simp, grind =] theorem carlsonHomSnd_toRatLinearMap (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toRatLinearMap = LinearMap.snd ℚ Aℚ Cℚ := by rfl

/-- The complex linear map of `carlsonHomSnd` is `LinearMap.snd ℂ Aℂ Cℂ`. -/
@[simp] theorem carlsonHomSnd_toLinearMap (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toLinearMap = LinearMap.snd ℂ Aℂ Cℂ := by
  rw [MixedHodgeStructure.Hom.toLinearMap_def, carlsonHomSnd_toRatLinearMap,
    rationalMapToComplex_snd hAℚ hAℂ hCℚ hCℂ]

/-- Evaluation of `carlsonHomSnd` on complex vectors `x : Aℂ × Cℂ`. -/
@[grind =] theorem carlsonHomSnd_apply (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) (x : Aℂ × Cℂ) :
    carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ x = x.2 := by
  change (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toLinearMap x = x.2
  rw [carlsonHomSnd_toLinearMap]; rfl

/-- Exactness at `B_ψ`: the composite `carlsonHomSnd ∘ carlsonHomInl` vanishes. -/
@[simp] theorem carlsonHomSnd_comp_carlsonHomInl (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).comp
      (carlsonHomInl hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ) = 0 := by
  ext a; simp

/-- Rational exactness `range carlsonHomInl = ker carlsonHomSnd` of the Carlson extension. -/
theorem range_carlsonHomInl_eq_ker_carlsonHomSnd (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    LinearMap.range (carlsonHomInl hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toRatLinearMap =
      LinearMap.ker (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).toRatLinearMap := by
  rw [carlsonHomInl_toRatLinearMap, carlsonHomSnd_toRatLinearMap, LinearMap.ker_snd]

/-- Canonical complex Hodge section $\mu_F(c) = (\psi(c), c)$ of `carlsonHomSnd`. -/
def carlsonHomHodgeSection (ψ : Cℂ →ₗ[ℂ] Aℂ) : Cℂ →ₗ[ℂ] Aℂ × Cℂ :=
  ψ.prod LinearMap.id

/-- Evaluation of `carlsonHomHodgeSection ψ` at `c : Cℂ`. -/
@[simp, grind =] theorem carlsonHomHodgeSection_apply (ψ : Cℂ →ₗ[ℂ] Aℂ) (c : Cℂ) :
    carlsonHomHodgeSection ψ c = (ψ c, c) := by rfl

/-- `carlsonHomHodgeSection ψ` preserves the Hodge filtration from `hsC` to
`carlsonHomExtension`. -/
theorem map_F_carlsonHomHodgeSection_le {hAℂ : IsBaseChange ℂ ιAℂ} {hCℂ : IsBaseChange ℂ ιCℂ}
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) (p : ℤ) :
    (hsC.F p).map (carlsonHomHodgeSection ψ) ≤ carlsonHomHodgeFiltration hsA hsC ψ p := by
  rintro _ ⟨c, hc, rfl⟩
  rw [carlsonHomHodgeSection_apply, mem_carlsonHomHodgeFiltration_iff_sub]
  exact ⟨by simp, hc⟩

/-- Subtracting the canonical integral section `c ↦ (0, c)` from `carlsonHomHodgeSection ψ`
recovers `inl ∘ₗ ψ`. -/
theorem carlsonHomHodgeSection_sub_inr (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    carlsonHomHodgeSection ψ - LinearMap.inr ℂ Aℂ Cℂ = LinearMap.inl ℂ Aℂ Cℂ ∘ₗ ψ := by
  ext c <;> simp

private def intHomShearEquiv (l : Cℤ →ₗ[ℤ] Aℤ) : (Aℤ × Cℤ) ≃ₗ[ℤ] (Aℤ × Cℤ) where
  toFun y := (y.1 + l y.2, y.2)
  invFun y := (y.1 - l y.2, y.2)
  map_add' x y := Prod.ext (by simp; abel) rfl
  map_smul' m y := Prod.ext (by simp [smul_add]) rfl
  left_inv y := Prod.ext (by simp) rfl
  right_inv y := Prod.ext (by simp) rfl

private theorem integralMapToComplex_framed_hom_apply (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℂ : IsBaseChange ℂ ιCℂ) {Φ : (Aℤ × Cℤ) ≃ₗ[ℤ] (Aℤ × Cℤ)}
    (hfix : ∀ a : Aℤ, Φ (a, 0) = (a, 0)) (hsnd : ∀ y : Aℤ × Cℤ, (Φ y).2 = y.2)
    (z : Aℂ × Cℂ) :
    integralMapToComplex (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) (ιAℂ.prodMap ιCℂ)
        Φ.toLinearMap z =
      (z.1 + integralMapToComplex hCℂ ιAℂ
        (LinearMap.fst ℤ Aℤ Cℤ ∘ₗ Φ.toLinearMap ∘ₗ LinearMap.inr ℤ Aℤ Cℤ) z.2, z.2) := by
  let l : Cℤ →ₗ[ℤ] Aℤ := LinearMap.fst ℤ Aℤ Cℤ ∘ₗ Φ.toLinearMap ∘ₗ LinearMap.inr ℤ Aℤ Cℤ
  let θ : (Aℂ × Cℂ) →ₗ[ℂ] (Aℂ × Cℂ) :=
    { toFun := fun w ↦ (w.1 + integralMapToComplex hCℂ ιAℂ l w.2, w.2)
      map_add' := fun x y ↦ Prod.ext (by simp; abel) rfl
      map_smul' := fun r x ↦ Prod.ext (by simp [smul_add]) rfl }
  refine DFunLike.congr_fun ((IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ).algHom_ext _ θ
    fun ⟨a, c⟩ ↦ ?_) z
  rw [integralMapToComplex_apply_ι, LinearEquiv.coe_coe]
  have hΦ : Φ (a, c) = (a + l c, c) := by
    calc Φ (a, c) = Φ ((a, 0) + (0, c)) := congrArg Φ (Prod.ext (by simp) (by simp))
      _ = (a, 0) + Φ (0, c) := by rw [map_add, hfix a]
      _ = (a + l c, c) := Prod.ext (by simp [l]) (by simp [hsnd (0, c)])
  rw [hΦ]
  exact Prod.ext (by simp [θ, map_add]) (by simp [θ])

/-- **Carlson's general framed integral isomorphism criterion**: two extension parameters
`ψ₁, ψ₂ : Cℂ →ₗ[ℂ] Aℂ` define integrally isomorphic framed extensions of `hsC` by `hsA` if and only
if `ψ₁ - ψ₂ ∈ F^0 Hom_ℂ(C, A) + im(homLatticeMap hCℂ ιAℂ)`. -/
theorem exists_framedIntEquiv_carlsonHomExtension_iff (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ₁ ψ₂ : Cℂ →ₗ[ℂ] Aℂ) :
    (∃ Φ : (Aℤ × Cℤ) ≃ₗ[ℤ] (Aℤ × Cℤ),
        (∀ a : Aℤ, Φ (a, 0) = (a, 0)) ∧ (∀ y : Aℤ × Cℤ, (Φ y).2 = y.2) ∧
        ∀ p : ℤ,
          ((carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ₁).F p).map
            (integralMapToComplex (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)
              (ιAℂ.prodMap ιCℂ) Φ.toLinearMap) =
          (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ₂).F p) ↔
      ψ₁ - ψ₂ ∈ ((HodgeStructureOn.internalHom hsC hsA).F 0).toAddSubgroup ⊔
        (homLatticeMap hCℂ ιAℂ).toAddMonoidHom.range := by
  refine ⟨fun ⟨Φ, hfix, hsnd, hF⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · let l : Cℤ →ₗ[ℤ] Aℤ := LinearMap.fst ℤ Aℤ Cℤ ∘ₗ Φ.toLinearMap ∘ₗ LinearMap.inr ℤ Aℤ Cℤ
    let lℂ := integralMapToComplex hCℂ ιAℂ l
    have hu : ψ₁ - ψ₂ + lℂ ∈ (HodgeStructureOn.internalHom hsC hsA).F 0 := by
      rw [HodgeStructureOn.mem_internalHom_F_iff]
      intro p c hc
      rw [zero_add]
      have hm1 : (ψ₁ c, c) ∈ (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ₁).F p := by
        rw [carlsonHomExtension_F]
        exact map_F_carlsonHomHodgeSection_le hsA hsC ψ₁ p ⟨c, hc, rfl⟩
      have hm2 : integralMapToComplex (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) (ιAℂ.prodMap ιCℂ)
          Φ.toLinearMap (ψ₁ c, c) ∈
          (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ₂).F p :=
        hF p ▸ Submodule.mem_map_of_mem hm1
      rw [integralMapToComplex_framed_hom_apply hAℂ hCℂ hfix hsnd, carlsonHomExtension_F,
        mem_carlsonHomHodgeFiltration_iff_sub] at hm2
      convert hm2.1 using 1; simp [lℂ]; abel
    rw [AddSubgroup.mem_sup]
    exact ⟨ψ₁ - ψ₂ + lℂ, hu, -lℂ, ⟨-l, by simp [lℂ]⟩, by abel⟩
  · rw [AddSubgroup.mem_sup] at hmem
    obtain ⟨u, hu, _, ⟨l, hl⟩, hul⟩ := hmem
    change homLatticeMap hCℂ ιAℂ l = _ at hl; rw [homLatticeMap_apply] at hl; subst hl
    let lℂ := integralMapToComplex hCℂ ιAℂ l
    have hfix : ∀ a : Aℤ, intHomShearEquiv (-l) (a, 0) = (a, 0) :=
      fun a ↦ Prod.ext (by simp [intHomShearEquiv]) rfl
    have hsnd : ∀ y : Aℤ × Cℤ, (intHomShearEquiv (-l) y).2 = y.2 := fun _ ↦ rfl
    have hl0 : LinearMap.fst ℤ Aℤ Cℤ ∘ₗ (intHomShearEquiv (-l)).toLinearMap ∘ₗ
        LinearMap.inr ℤ Aℤ Cℤ = -l := by ext c; simp [intHomShearEquiv]
    have hu_apply : ∀ (p : ℤ) {c : Cℂ}, c ∈ hsC.F p → u c ∈ hsA.F p := fun p c hc ↦ by
      simpa only [zero_add] using
        (HodgeStructureOn.mem_internalHom_F_iff hsC hsA u).mp hu p c hc
    have hrel : ψ₁ - lℂ - ψ₂ = u := by
      have hval : u + lℂ = ψ₁ - ψ₂ := hul
      calc ψ₁ - lℂ - ψ₂ = (ψ₁ - ψ₂) - lℂ := by abel
        _ = (u + lℂ) - lℂ := by rw [← hval]
        _ = u := by abel
    refine ⟨intHomShearEquiv (-l), hfix, hsnd, fun p ↦ ?_⟩
    rw [carlsonHomExtension_F, carlsonHomExtension_F]
    refine le_antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [integralMapToComplex_framed_hom_apply hAℂ hCℂ hfix hsnd, hl0, integralMapToComplex_neg,
        mem_carlsonHomHodgeFiltration_iff_sub]
      obtain ⟨hx1, hx2⟩ := (mem_carlsonHomHodgeFiltration_iff_sub hsA hsC ψ₁ p x).mp hx
      refine ⟨?_, hx2⟩
      have hcalc : x.1 + (-lℂ) x.2 - ψ₂ x.2 = (x.1 - ψ₁ x.2) + (ψ₁ - lℂ - ψ₂) x.2 := by
        simp [lℂ]; abel
      rw [hcalc, hrel]
      exact Submodule.add_mem _ hx1 (hu_apply p hx2)
    · obtain ⟨hy1, hy2⟩ := (mem_carlsonHomHodgeFiltration_iff_sub hsA hsC ψ₂ p y).mp hy
      refine ⟨(y.1 + lℂ y.2, y.2),
        (mem_carlsonHomHodgeFiltration_iff_sub hsA hsC ψ₁ p _).mpr ⟨?_, hy2⟩, ?_⟩
      · have hcalc : y.1 + lℂ y.2 - ψ₁ y.2 = (y.1 - ψ₂ y.2) - (ψ₁ - lℂ - ψ₂) y.2 := by
          simp [lℂ]; abel
        rw [hcalc, hrel]
        exact Submodule.sub_mem _ hy1 (hu_apply p hy2)
      · rw [integralMapToComplex_framed_hom_apply hAℂ hCℂ hfix hsnd, hl0, integralMapToComplex_neg]
        exact Prod.ext (by simp [lℂ]) rfl

/-- **Carlson's extension isomorphism in $J^0(\underline{\mathrm{Hom}}(C, A))$**: when `Cℤ` is
finitely generated and free over `ℤ`, framed integral equivalence of `carlsonHomExtension ψ₁` and
`carlsonHomExtension ψ₂` holds iff `ψ₁` and `ψ₂` represent the same class in
`IntermediateJacobian (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0`. -/
theorem exists_framedIntEquiv_carlsonHomExtension_iff_intermediateJacobianMk_eq
    [Module.Free ℤ Cℤ] [Module.Finite ℤ Cℤ] (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ₁ ψ₂ : Cℂ →ₗ[ℂ] Aℂ) :
    (∃ Φ : (Aℤ × Cℤ) ≃ₗ[ℤ] (Aℤ × Cℤ),
        (∀ a : Aℤ, Φ (a, 0) = (a, 0)) ∧ (∀ y : Aℤ × Cℤ, (Φ y).2 = y.2) ∧
        ∀ p : ℤ,
          ((carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ₁).F p).map
            (integralMapToComplex (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)
              (ιAℂ.prodMap ιCℂ) Φ.toLinearMap) =
          (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ₂).F p) ↔
      intermediateJacobianMk (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 ψ₁ =
        intermediateJacobianMk (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 ψ₂ := by
  rw [exists_framedIntEquiv_carlsonHomExtension_iff, intermediateJacobianMk_eq_iff,
    intermediateJacobianSubgroup_def, HodgeStructure.internalHom_F]

/-- Framed integral triviality criterion (`ψ₂ = 0`) in $J^0(\underline{\mathrm{Hom}}(C, A))$. -/
theorem exists_framedIntEquiv_carlsonHomExtension_zero_iff
    [Module.Free ℤ Cℤ] [Module.Finite ℤ Cℤ] (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (∃ Φ : (Aℤ × Cℤ) ≃ₗ[ℤ] (Aℤ × Cℤ),
        (∀ a : Aℤ, Φ (a, 0) = (a, 0)) ∧ (∀ y : Aℤ × Cℤ, (Φ y).2 = y.2) ∧
        ∀ p : ℤ,
          ((carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).F p).map
            (integralMapToComplex (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)
              (ιAℂ.prodMap ιCℂ) Φ.toLinearMap) =
          (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn 0).F p) ↔
      intermediateJacobianMk
        (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 ψ = 0 := by
  rw [exists_framedIntEquiv_carlsonHomExtension_iff_intermediateJacobianMk_eq, map_zero]

private theorem rationalMapToComplex_lift_int {Bℤ : Type u₃} {Bℚ : Type v₃} {Bℂ : Type w₃}
    [AddCommGroup Bℤ] [AddCommGroup Bℚ] [Module ℚ Bℚ] [AddCommGroup Bℂ] [Module ℂ Bℂ]
    {ιBℚ : Bℤ →ₗ[ℤ] Bℚ} {ιBℂ : Bℤ →ₗ[ℤ] Bℂ} (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hBℚ : IsBaseChange ℚ ιBℚ) (hBℂ : IsBaseChange ℂ ιBℂ)
    (fℤ : Aℤ →ₗ[ℤ] Bℤ) :
    rationalMapToComplex hAℚ hAℂ hBℚ hBℂ (hAℚ.lift (ιBℚ ∘ₗ fℤ)) =
      integralMapToComplex hAℂ ιBℂ fℤ := by
  refine hAℂ.algHom_ext _ _ fun a ↦ ?_
  rw [← rationalToComplexMap_apply_ι hAℚ ιAℂ a, rationalMapToComplex_rationalToComplexMap,
    hAℚ.lift_eq (ιBℚ ∘ₗ fℤ) a, LinearMap.comp_apply, rationalToComplexMap_apply_ι hBℚ ιBℂ (fℤ a),
    rationalToComplexMap_apply_ι hAℚ ιAℂ a, integralMapToComplex_apply_ι]

private theorem rationalMapToComplex_to_prod_apply (hAℚ : IsBaseChange ℚ ιAℚ)
    (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ)
    (s : Cℚ →ₗ[ℚ] Aℚ × Cℚ) (z : Cℂ) :
    rationalMapToComplex hCℚ hCℂ (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
        (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) s z =
      (rationalMapToComplex hCℚ hCℂ hAℚ hAℂ (LinearMap.fst ℚ Aℚ Cℚ ∘ₗ s) z,
        rationalMapToComplex hCℚ hCℂ hCℚ hCℂ (LinearMap.snd ℚ Aℚ Cℚ ∘ₗ s) z) := by
  refine Prod.ext ?_ ?_
  · rw [rationalMapToComplex_comp hCℚ hCℂ (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
      (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) hAℚ hAℂ,
      rationalMapToComplex_fst hAℚ hAℂ hCℚ hCℂ]
    rfl
  · rw [rationalMapToComplex_comp hCℚ hCℂ (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
      (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) hCℚ hCℂ,
      rationalMapToComplex_snd hAℚ hAℂ hCℚ hCℂ]
    rfl

/-- **Integral section splitting criterion**: when `Cℤ` is finitely generated and free over `ℤ`,
`carlsonHomSnd` admits an integral mixed-Hodge section `ofPure hsC → carlsonHomExtension ψ` iff
`intermediateJacobianMk _ (hsC.internalHom hsA) 0 ψ = 0`. -/
theorem exists_intSection_carlsonHomSnd_iff [Module.Free ℤ Cℤ] [Module.Finite ℤ Cℤ]
    (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (∃ s : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hCℚ hCℂ hsC)
          (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ),
        (∃ sℤ : Cℤ →ₗ[ℤ] Aℤ × Cℤ,
          LinearMap.snd ℤ Aℤ Cℤ ∘ₗ sℤ = LinearMap.id ∧
            s.toRatLinearMap = hCℚ.lift ((ιAℚ.prodMap ιCℚ) ∘ₗ sℤ)) ∧
        (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).comp s =
          MixedHodgeStructure.Hom.id (MixedHodgeStructure.ofPure hCℚ hCℂ hsC)) ↔
      intermediateJacobianMk
        (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 ψ = 0 := by
  rw [intermediateJacobianMk_eq_zero_iff, mem_intermediateJacobianSubgroup_iff,
    HodgeStructure.internalHom_F]
  refine ⟨fun ⟨s, ⟨sℤ, hsℤ_snd, hs_rat⟩, _⟩ ↦ ?_, fun ⟨u, hu, l, hul⟩ ↦ ?_⟩
  · let l : Cℤ →ₗ[ℤ] Aℤ := LinearMap.fst ℤ Aℤ Cℤ ∘ₗ sℤ
    let lℂ := integralMapToComplex hCℂ ιAℂ l
    have hs_eq : ∀ z : Cℂ, s.toLinearMap z = (lℂ z, z) := fun z ↦ by
      rw [MixedHodgeStructure.Hom.toLinearMap_def, hs_rat,
        rationalMapToComplex_lift_int hCℚ hCℂ (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
          (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) sℤ]
      refine DFunLike.congr_fun (hCℂ.algHom_ext _
        (lℂ.prod LinearMap.id) fun c ↦ ?_) z
      have hsc : sℤ c = (l c, c) := Prod.ext rfl (DFunLike.congr_fun hsℤ_snd c)
      rw [integralMapToComplex_apply_ι, hsc]; simp [lℂ]
    have hmem : lℂ - ψ ∈ (HodgeStructureOn.internalHom hsC hsA).F 0 := by
      rw [HodgeStructureOn.mem_internalHom_F_iff]
      intro p c hc; rw [zero_add]
      have hF := s.map_mem_F p c (by simpa using hc)
      rw [← MixedHodgeStructure.Hom.toLinearMap_def, hs_eq c, carlsonHomExtension_F,
        mem_carlsonHomHodgeFiltration_iff_sub] at hF
      exact hF.1
    refine ⟨-(lℂ - ψ), Submodule.neg_mem _ hmem, l, ?_⟩
    rw [homLatticeMap_apply]; change -(lℂ - ψ) + lℂ = ψ; abel
  · rw [homLatticeMap_apply] at hul
    let lℂ := integralMapToComplex hCℂ ιAℂ l
    let sℤ : Cℤ →ₗ[ℤ] Aℤ × Cℤ := l.prod LinearMap.id
    have hsℤ_snd : LinearMap.snd ℤ Aℤ Cℤ ∘ₗ sℤ = LinearMap.id := by ext c; rfl
    let sℚ : Cℚ →ₗ[ℚ] Aℚ × Cℚ := hCℚ.lift ((ιAℚ.prodMap ιCℚ) ∘ₗ sℤ)
    have hs_snd : LinearMap.snd ℚ Aℚ Cℚ ∘ₗ sℚ = LinearMap.id :=
      hCℚ.algHom_ext _ _ fun c ↦ by simp [sℚ, sℤ, hCℚ.lift_eq]
    have hs_complex : ∀ z : Cℂ,
        rationalMapToComplex hCℚ hCℂ (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
          (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) sℚ z = (lℂ z, z) := fun z ↦ by
      rw [rationalMapToComplex_lift_int hCℚ hCℂ (IsBaseChange.prodMap ιAℚ ιCℚ hAℚ hCℚ)
        (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ) sℤ]
      refine DFunLike.congr_fun (hCℂ.algHom_ext _ (lℂ.prod LinearMap.id) fun c ↦ ?_) z
      rw [integralMapToComplex_apply_ι]; simp [sℤ, lℂ]
    refine ⟨{
      toRatLinearMap := sℚ
      map_mem_WQ := fun k q hq ↦ by
        rw [MixedHodgeStructure.ofPure_WQ] at hq
        rcases lt_or_ge k nC with hkC | hkC
        · rw [concentratedWeightFiltration_of_lt hkC, Submodule.mem_bot] at hq
          subst hq; rw [map_zero]; exact Submodule.zero_mem _
        · rw [carlsonHomExtension_WQ, carlsonHomWeightFiltration_of_ge hn hkC]
          exact Submodule.mem_top
      map_mem_F := fun p c hc ↦ by
        rw [MixedHodgeStructure.ofPure_F] at hc
        rw [hs_complex c, carlsonHomExtension_F, mem_carlsonHomHodgeFiltration_iff_sub]
        refine ⟨?_, hc⟩
        have hsub : lℂ c - ψ c = -u c := by
          have hval : u c + lℂ c = ψ c := DFunLike.congr_fun hul c
          calc lℂ c - ψ c = lℂ c - (u c + lℂ c) := by rw [hval]
            _ = -u c := by abel
        rw [hsub]
        exact Submodule.neg_mem _ (by
          simpa only [zero_add] using
            (HodgeStructureOn.mem_internalHom_F_iff hsC hsA u).mp hu p c hc) },
      ⟨sℤ, hsℤ_snd, rfl⟩, ?_⟩
    ext q; rw [MixedHodgeStructure.Hom.comp_toRatLinearMap,
      MixedHodgeStructure.Hom.id_toRatLinearMap]; exact DFunLike.congr_fun hs_snd q

/-- **Rational section splitting criterion**: `carlsonHomSnd` admits a rational mixed-Hodge section
iff `ψ ∈ F^0 Hom_ℂ(C, A) + im(rationalMapToComplexHom)`. -/
theorem exists_section_carlsonHomSnd_iff (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nA < nC)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    (∃ s : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hCℚ hCℂ hsC)
          (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ),
        (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ).comp s =
          MixedHodgeStructure.Hom.id (MixedHodgeStructure.ofPure hCℚ hCℂ hsC)) ↔
      ψ ∈ ((HodgeStructureOn.internalHom hsC hsA).F 0).toAddSubgroup ⊔
        (rationalMapToComplexHom (ι'ℂ := ιAℂ) hCℚ hCℂ hAℚ).toAddMonoidHom.range := by
  refine ⟨fun ⟨s, hs_sec⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · have hsnd_id : LinearMap.snd ℚ Aℚ Cℚ ∘ₗ s.toRatLinearMap = LinearMap.id := by
      simpa [MixedHodgeStructure.Hom.comp_toRatLinearMap,
        MixedHodgeStructure.Hom.id_toRatLinearMap] using
        congrArg MixedHodgeStructure.Hom.toRatLinearMap hs_sec
    let lℚ : Cℚ →ₗ[ℚ] Aℚ := LinearMap.fst ℚ Aℚ Cℚ ∘ₗ s.toRatLinearMap
    let lℂ := rationalMapToComplex hCℚ hCℂ hAℚ hAℂ lℚ
    have hmemF : lℂ - ψ ∈ (HodgeStructureOn.internalHom hsC hsA).F 0 := by
      rw [HodgeStructureOn.mem_internalHom_F_iff]
      intro p c hc; rw [zero_add]
      have hF := s.map_mem_F p c (by simpa using hc)
      rw [rationalMapToComplex_to_prod_apply hAℚ hAℂ hCℚ hCℂ, hsnd_id, rationalMapToComplex_id,
        LinearMap.id_apply, carlsonHomExtension_F, mem_carlsonHomHodgeFiltration_iff_sub] at hF
      exact hF.1
    rw [AddSubgroup.mem_sup]
    refine ⟨-(lℂ - ψ), Submodule.neg_mem _ hmemF, lℂ,
      ⟨lℚ, rationalMapToComplexHom_apply hCℚ hCℂ hAℚ hAℂ lℚ⟩, ?_⟩
    change -(lℂ - ψ) + lℂ = ψ; abel
  · rw [AddSubgroup.mem_sup] at hmem
    obtain ⟨u, hu, _, ⟨lℚ, hl⟩, hul⟩ := hmem
    change rationalMapToComplexHom (ι'ℂ := ιAℂ) hCℚ hCℂ hAℚ lℚ = _ at hl
    rw [rationalMapToComplexHom_apply hCℚ hCℂ hAℚ hAℂ] at hl; subst hl
    let lℂ := rationalMapToComplex hCℚ hCℂ hAℚ hAℂ lℚ
    let sℚ : Cℚ →ₗ[ℚ] Aℚ × Cℚ := lℚ.prod LinearMap.id
    refine ⟨{
      toRatLinearMap := sℚ
      map_mem_WQ := fun k q hq ↦ by
        rw [MixedHodgeStructure.ofPure_WQ] at hq
        rcases lt_or_ge k nC with hkC | hkC
        · rw [concentratedWeightFiltration_of_lt hkC, Submodule.mem_bot] at hq
          subst hq; rw [map_zero]; exact Submodule.zero_mem _
        · rw [carlsonHomExtension_WQ, carlsonHomWeightFiltration_of_ge hn hkC]
          exact Submodule.mem_top
      map_mem_F := fun p c hc ↦ by
        rw [MixedHodgeStructure.ofPure_F] at hc
        rw [rationalMapToComplex_to_prod_apply hAℚ hAℂ hCℚ hCℂ,
          show LinearMap.fst ℚ Aℚ Cℚ ∘ₗ sℚ = lℚ by ext; rfl,
          show LinearMap.snd ℚ Aℚ Cℚ ∘ₗ sℚ = LinearMap.id by ext; rfl,
          rationalMapToComplex_id, LinearMap.id_apply, carlsonHomExtension_F,
          mem_carlsonHomHodgeFiltration_iff_sub]
        refine ⟨?_, hc⟩
        have hsub : lℂ c - ψ c = -u c := by
          have hval : u c + lℂ c = ψ c := DFunLike.congr_fun hul c
          calc lℂ c - ψ c = lℂ c - (u c + lℂ c) := by rw [hval]
            _ = -u c := by abel
        rw [hsub]
        exact Submodule.neg_mem _ (by
          simpa only [zero_add] using
            (HodgeStructureOn.mem_internalHom_F_iff hsC hsA u).mp hu p c hc) }, ?_⟩
    ext q; simp [sℚ]

/-- Every surjective morphism of mixed Hodge structures onto a pure target `ofPure hsC`
unconditionally admits a `ℂ`-linear Hodge section preserving every Hodge filtration step (without
any finite-dimensionality hypothesis). -/
theorem MixedHodgeStructure.Hom.exists_hodgeSection_of_surjective
    {Bℤ : Type u₃} {Bℚ : Type v₃} {Bℂ : Type w₃}
    [AddCommGroup Bℤ] [AddCommGroup Bℚ] [Module ℚ Bℚ] [AddCommGroup Bℂ] [Module ℂ Bℂ]
    {ιBℚ : Bℤ →ₗ[ℤ] Bℚ} {ιBℂ : Bℤ →ₗ[ℤ] Bℂ} {hBℚ : IsBaseChange ℚ ιBℚ}
    {hBℂ : IsBaseChange ℂ ιBℂ} {hCℚ : IsBaseChange ℚ ιCℚ} {hCℂ : IsBaseChange ℂ ιCℂ}
    {mhsB : MixedHodgeStructure hBℚ hBℂ} {nC : ℤ} {hsC : HodgeStructure hCℂ nC}
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    (hg : Function.Surjective g.toRatLinearMap) :
    ∃ μ_F : Cℂ →ₗ[ℂ] Bℂ,
      g.toLinearMap ∘ₗ μ_F = LinearMap.id ∧ ∀ p : ℤ, (hsC.F p).map μ_F ≤ mhsB.F p := by
  classical
  have hrange : LinearMap.range g.toLinearMap = ⊤ := by
    rw [g.range_toLinearMap, LinearMap.range_eq_top.mpr hg, rationalToComplexSubmodule_top]
  have hpiece_surj : ∀ a : ℤ,
      ∃ σ : hsC.piece a →ₗ[ℂ] mhsB.deligneSplitting a (nC - a),
        ∀ y : hsC.piece a, g.toLinearMap (σ y : Bℂ) = y.1 := fun a ↦ by
    have hstrict := g.range_inf_iSup_deligneSplittingFamily_eq_map_iSup
      (fun pq ↦ pq = (a, nC - a))
    simp only [hrange, top_inf_eq, iSup_iSup_eq_left,
      MixedHodgeStructure.deligneSplittingFamily_apply,
      MixedHodgeStructure.ofPure_deligneSplitting_eq_piece_of_add_eq hCℚ hCℂ hsC
        (p := a) (q := nC - a) (by omega)] at hstrict
    let L : mhsB.deligneSplitting a (nC - a) →ₗ[ℂ] hsC.piece a :=
      (g.toLinearMap ∘ₗ (mhsB.deligneSplitting a (nC - a)).subtype).codRestrict (hsC.piece a)
        fun x ↦ hstrict ▸ Submodule.mem_map_of_mem x.2
    have hL_surj : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr fun y ↦ by
      have hy_map : y.1 ∈ Submodule.map g.toLinearMap (mhsB.deligneSplitting a (nC - a)) := by
        rw [← hstrict]
        exact y.2
      obtain ⟨x, hx, hxy⟩ := hy_map
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    obtain ⟨σ, hσ⟩ := L.exists_rightInverse_of_surjective hL_surj
    exact ⟨σ, fun y ↦ congrArg Subtype.val (DFunLike.congr_fun hσ y)⟩
  choose σ hσ using hpiece_surj
  let μ_F : Cℂ →ₗ[ℂ] Bℂ := ∑ a ∈ hsC.hodgeSupport,
    (mhsB.deligneSplitting a (nC - a)).subtype ∘ₗ σ a ∘ₗ
      (hsC.proj a).codRestrict (hsC.piece a) (hsC.proj_mem a)
  refine ⟨μ_F, LinearMap.ext fun c ↦ ?_, fun p ↦ ?_⟩
  · simp only [μ_F, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      Submodule.coe_subtype, hσ, LinearMap.codRestrict_apply, LinearMap.id_apply]
    exact hsC.sum_hodgeSupport_proj c
  · rintro _ ⟨c, hc, rfl⟩
    simp only [μ_F, LinearMap.sum_apply, LinearMap.comp_apply, Submodule.coe_subtype]
    refine Submodule.sum_mem _ fun a _ ↦ ?_
    rcases lt_or_ge a p with hap | hpa
    · have h0 : (hsC.proj a).codRestrict (hsC.piece a) (hsC.proj_mem a) c = 0 :=
        Subtype.ext (hsC.proj_eq_zero_of_mem_F_of_lt hc hap)
      rw [h0, map_zero, Submodule.coe_zero]; exact Submodule.zero_mem _
    · exact mhsB.F_antitone hpa (mhsB.deligneSplitting_le_F a (nC - a) (σ a _).2)

section AbstractCarlsonClass

variable {Bℤ : Type u₃} {Bℚ : Type v₃} {Bℂ : Type w₃}
  [AddCommGroup Bℤ] [AddCommGroup Bℚ] [Module ℚ Bℚ] [AddCommGroup Bℂ] [Module ℂ Bℂ]
  {ιBℚ : Bℤ →ₗ[ℤ] Bℚ} {ιBℂ : Bℤ →ₗ[ℤ] Bℂ}
  {hAℚ : IsBaseChange ℚ ιAℚ} {hAℂ : IsBaseChange ℂ ιAℂ}
  {hBℚ : IsBaseChange ℚ ιBℚ} {hBℂ : IsBaseChange ℂ ιBℂ}
  {hCℚ : IsBaseChange ℚ ιCℚ} {hCℂ : IsBaseChange ℂ ιCℂ}
  [Module.Free ℤ Cℤ] [Module.Finite ℤ Cℤ]

private theorem injective_and_strict_of_hom {nA : ℤ} {hsA : HodgeStructure hAℂ nA}
    {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (hf_inj : Function.Injective f.toRatLinearMap) :
    Function.Injective f.toLinearMap ∧
      ∀ (p : ℤ) (a : Aℂ), f.toLinearMap a ∈ mhsB.F p ↔ a ∈ hsA.F p := by
  have hinjC : Function.Injective f.toLinearMap := LinearMap.ker_eq_bot.mp <| by
    rw [f.ker_toLinearMap, LinearMap.ker_eq_bot.mpr hf_inj, rationalToComplexSubmodule_bot]
  refine ⟨hinjC, fun p a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
  · have hmem : f.toLinearMap a ∈ LinearMap.range f.toLinearMap ⊓ mhsB.F p :=
      ⟨LinearMap.mem_range_self _ a, ha⟩
    rw [f.range_inf_F_eq_map_F, MixedHodgeStructure.ofPure_F] at hmem
    obtain ⟨a', ha', heq⟩ := hmem
    exact hinjC heq ▸ ha'
  · rw [MixedHodgeStructure.Hom.toLinearMap_def]
    exact f.map_mem_F p a (by rw [MixedHodgeStructure.ofPure_F]; exact ha)

omit [Module.Free ℤ Cℤ] [Module.Finite ℤ Cℤ] in
private theorem surjective_toRat_of_int {mhsB : MixedHodgeStructure hBℚ hBℂ}
    {nC : ℤ} {hsC : HodgeStructure hCℂ nC}
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    {gℤ : Bℤ →ₗ[ℤ] Cℤ} (hg_int : integralMapToComplex hBℂ ιCℂ gℤ = g.toLinearMap)
    (hg_surj : Function.Surjective gℤ) :
    Function.Surjective g.toRatLinearMap := by
  rw [← LinearMap.range_eq_top, ← top_le_iff,
    ← rationalToComplexSubmodule_le_iff hCℚ hCℂ, rationalToComplexSubmodule_top,
    ← g.range_toLinearMap, top_le_iff]
  have htop : ∀ z : Cℂ, z ∈ LinearMap.range g.toLinearMap := fun z ↦ by
    induction z using hCℂ.inductionOn with
    | tmul c =>
      obtain ⟨b, rfl⟩ := hg_surj c
      exact ⟨ιBℂ b, by rw [← hg_int, integralMapToComplex_apply_ι]⟩
    | smul r x hx => exact Submodule.smul_mem _ r hx
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  exact LinearMap.range_eq_top.mpr htop

omit [Module.Finite ℤ Cℤ] in
private theorem exact_complex_of_int_exact {nA nC : ℤ} {hsA : HodgeStructure hAℂ nA}
    {hsC : HodgeStructure hCℂ nC} {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    {fℤ : Aℤ →ₗ[ℤ] Bℤ} {gℤ : Bℤ →ₗ[ℤ] Cℤ}
    (hf_int : integralMapToComplex hAℂ ιBℂ fℤ = f.toLinearMap)
    (hg_int : integralMapToComplex hBℂ ιCℂ gℤ = g.toLinearMap)
    (hf_inj : Function.Injective fℤ) (hg_surj : Function.Surjective gℤ)
    (hexact : LinearMap.range fℤ = LinearMap.ker gℤ) :
    LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap := by
  obtain ⟨μ_ℤ, hμ_ℤ⟩ := gℤ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg_surj)
  have hsub_mem : ∀ b : Bℤ, b - μ_ℤ (gℤ b) ∈ LinearMap.range fℤ := fun b ↦ by
    rw [hexact, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hμ_ℤ, LinearMap.id_apply,
      sub_self]
  let pℤ : Bℤ →ₗ[ℤ] Aℤ :=
    (LinearEquiv.ofInjective fℤ hf_inj).symm.toLinearMap ∘ₗ
      (LinearMap.id - μ_ℤ ∘ₗ gℤ).codRestrict (LinearMap.range fℤ) hsub_mem
  have hfp : fℤ ∘ₗ pℤ = LinearMap.id - μ_ℤ ∘ₗ gℤ := LinearMap.ext fun b ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective fℤ hf_inj).apply_symm_apply ⟨_, hsub_mem b⟩)
  have hgf : gℤ ∘ₗ fℤ = 0 := LinearMap.ext fun a ↦ by
    have hmem : fℤ a ∈ LinearMap.ker gℤ := hexact ▸ LinearMap.mem_range_self fℤ a
    exact LinearMap.mem_ker.mp hmem
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, ← hf_int, ← hg_int, ← LinearMap.comp_apply,
      ← integralMapToComplex_comp hAℂ hBℂ ιCℂ, hgf, integralMapToComplex_zero,
      LinearMap.zero_apply]
  · have hfpC : f.toLinearMap ∘ₗ integralMapToComplex hBℂ ιAℂ pℤ =
        LinearMap.id - integralMapToComplex hCℂ ιBℂ μ_ℤ ∘ₗ g.toLinearMap := by
      rw [← hf_int, ← hg_int, ← integralMapToComplex_comp hBℂ hAℂ ιBℂ,
        ← integralMapToComplex_comp hBℂ hCℂ ιBℂ, ← integralMapToComplex_id hBℂ,
        ← integralMapToComplex_sub, hfp]
    refine ⟨integralMapToComplex hBℂ ιAℂ pℤ x, ?_⟩
    have hx0 : g.toLinearMap x = 0 := LinearMap.mem_ker.mp hx
    simpa [LinearMap.comp_apply, hx0] using DFunLike.congr_fun hfpC x

/-- **Canonical Carlson class** in $J^0(\underline{\mathrm{Hom}}(C, A))$ of an integral short exact
sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ of mixed Hodge structures with $A$ and
$C$ pure (`Cℤ` finitely generated and free over `ℤ`). -/
noncomputable def carlsonExtensionClass {nA nC : ℤ} {hsA : HodgeStructure hAℂ nA}
    {hsC : HodgeStructure hCℂ nC} {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    (fℤ : Aℤ →ₗ[ℤ] Bℤ) (gℤ : Bℤ →ₗ[ℤ] Cℤ)
    (hf_int : integralMapToComplex hAℂ ιBℂ fℤ = f.toLinearMap)
    (hg_int : integralMapToComplex hBℂ ιCℂ gℤ = g.toLinearMap)
    (hf_inj : Function.Injective fℤ) (hg_surj : Function.Surjective gℤ)
    (hexact : LinearMap.range fℤ = LinearMap.ker gℤ) :
    IntermediateJacobian (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 := by
  let hμF := g.exists_hodgeSection_of_surjective (surjective_toRat_of_int g hg_int hg_surj)
  let μ_F := Classical.choose hμF
  let hμℤ := gℤ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg_surj)
  let μ_ℤ := Classical.choose hμℤ
  have hinjC : Function.Injective f.toLinearMap :=
    hf_int ▸ integralMapToComplex_injective hAℂ hBℂ hf_inj
  have hexactC := exact_complex_of_int_exact f g hf_int hg_int hf_inj hg_surj hexact
  have hmem : ∀ c : Cℂ,
      (μ_F - integralMapToComplex hCℂ ιBℂ μ_ℤ) c ∈ LinearMap.range f.toLinearMap := fun c ↦ by
    rw [hexactC, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply,
      (Classical.choose_spec hμF).1, ← hg_int, ← LinearMap.comp_apply,
      ← integralMapToComplex_comp hCℂ hBℂ ιCℂ, Classical.choose_spec hμℤ, integralMapToComplex_id,
      LinearMap.id_apply, sub_self]
  let e : Cℂ →ₗ[ℂ] Aℂ :=
    (LinearEquiv.ofInjective f.toLinearMap hinjC).symm.toLinearMap ∘ₗ
      (μ_F - integralMapToComplex hCℂ ιBℂ μ_ℤ).codRestrict (LinearMap.range f.toLinearMap) hmem
  exact intermediateJacobianMk (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 e

/-- **Section independence of `carlsonExtensionClass`**: for *any* complex Hodge section `μ_F`
(`g_ℂ ∘ μ_F = id`, `μ_F(F^p C) ⊆ F^p B`), *any* integral section `μ_ℤ` (`gℤ ∘ μ_ℤ = id`), and any
`e : Cℂ →ₗ[ℂ] Aℂ` satisfying `μ_F - (μ_ℤ)_ℂ = f_ℂ ∘ e`, the class of `e` in
$J^0(\underline{\mathrm{Hom}}(C, A))$ coincides with `carlsonExtensionClass`. -/
theorem carlsonExtensionClass_eq_mk_of_sections {nA nC : ℤ} {hsA : HodgeStructure hAℂ nA}
    {hsC : HodgeStructure hCℂ nC} {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    (fℤ : Aℤ →ₗ[ℤ] Bℤ) (gℤ : Bℤ →ₗ[ℤ] Cℤ)
    (hf_int : integralMapToComplex hAℂ ιBℂ fℤ = f.toLinearMap)
    (hg_int : integralMapToComplex hBℂ ιCℂ gℤ = g.toLinearMap)
    (hf_inj : Function.Injective fℤ) (hg_surj : Function.Surjective gℤ)
    (hexact : LinearMap.range fℤ = LinearMap.ker gℤ)
    {μ_F : Cℂ →ₗ[ℂ] Bℂ} (hμ_F_sec : g.toLinearMap ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ mhsB.F p)
    {μ_ℤ : Cℤ →ₗ[ℤ] Bℤ} (hμ_ℤ_sec : gℤ ∘ₗ μ_ℤ = LinearMap.id)
    {e : Cℂ →ₗ[ℂ] Aℂ} (he : μ_F - integralMapToComplex hCℂ ιBℂ μ_ℤ = f.toLinearMap ∘ₗ e) :
    carlsonExtensionClass f g fℤ gℤ hf_int hg_int hf_inj hg_surj hexact =
      intermediateJacobianMk (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 e := by
  let hμF₀ := g.exists_hodgeSection_of_surjective (surjective_toRat_of_int g hg_int hg_surj)
  let μ_F₀ := Classical.choose hμF₀
  let hμℤ₀ := gℤ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hg_surj)
  let μ_ℤ₀ := Classical.choose hμℤ₀
  have hinjC : Function.Injective f.toLinearMap :=
    hf_int ▸ integralMapToComplex_injective hAℂ hBℂ hf_inj
  have hf_strict : ∀ (p : ℤ) (a : Aℂ), f.toLinearMap a ∈ mhsB.F p ↔ a ∈ hsA.F p := fun p a ↦ by
    refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hmem : f.toLinearMap a ∈ LinearMap.range f.toLinearMap ⊓ mhsB.F p :=
        ⟨LinearMap.mem_range_self _ a, ha⟩
      rw [f.range_inf_F_eq_map_F, MixedHodgeStructure.ofPure_F] at hmem
      obtain ⟨a', ha', heq⟩ := hmem
      exact hinjC heq ▸ ha'
    · rw [MixedHodgeStructure.Hom.toLinearMap_def]
      exact f.map_mem_F p a (by rw [MixedHodgeStructure.ofPure_F]; exact ha)
  have hexactC := exact_complex_of_int_exact f g hf_int hg_int hf_inj hg_surj hexact
  have hmem₀ : ∀ c : Cℂ,
      (μ_F₀ - integralMapToComplex hCℂ ιBℂ μ_ℤ₀) c ∈ LinearMap.range f.toLinearMap := fun c ↦ by
    rw [hexactC, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply,
      (Classical.choose_spec hμF₀).1, ← hg_int, ← LinearMap.comp_apply,
      ← integralMapToComplex_comp hCℂ hBℂ ιCℂ, Classical.choose_spec hμℤ₀,
      integralMapToComplex_id, LinearMap.id_apply, sub_self]
  let e₀ : Cℂ →ₗ[ℂ] Aℂ :=
    (LinearEquiv.ofInjective f.toLinearMap hinjC).symm.toLinearMap ∘ₗ
      (μ_F₀ - integralMapToComplex hCℂ ιBℂ μ_ℤ₀).codRestrict (LinearMap.range f.toLinearMap) hmem₀
  have he₀ : f.toLinearMap ∘ₗ e₀ = μ_F₀ - integralMapToComplex hCℂ ιBℂ μ_ℤ₀ :=
    LinearMap.ext fun c ↦ congrArg Subtype.val
      ((LinearEquiv.ofInjective f.toLinearMap hinjC).apply_symm_apply ⟨_, hmem₀ c⟩)
  change intermediateJacobianMk _ _ 0 e₀ = intermediateJacobianMk _ _ 0 e
  rw [intermediateJacobianMk_eq_iff, mem_intermediateJacobianSubgroup_iff,
    HodgeStructure.internalHom_F]
  have hdiffF : ∀ c : Cℂ, (μ_F₀ - μ_F) c ∈ LinearMap.range f.toLinearMap := fun c ↦ by
    rw [hexactC, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply,
      (Classical.choose_spec hμF₀).1, ← LinearMap.comp_apply, hμ_F_sec, sub_self]
  let u : Cℂ →ₗ[ℂ] Aℂ :=
    (LinearEquiv.ofInjective f.toLinearMap hinjC).symm.toLinearMap ∘ₗ
      (μ_F₀ - μ_F).codRestrict (LinearMap.range f.toLinearMap) hdiffF
  have hu_eq : f.toLinearMap ∘ₗ u = μ_F₀ - μ_F := LinearMap.ext fun c ↦
    congrArg Subtype.val
      ((LinearEquiv.ofInjective f.toLinearMap hinjC).apply_symm_apply ⟨_, hdiffF c⟩)
  have hu_mem : u ∈ (HodgeStructureOn.internalHom hsC hsA).F 0 := by
    rw [HodgeStructureOn.mem_internalHom_F_iff]; intro p c hc; rw [zero_add, ← hf_strict]
    change (f.toLinearMap ∘ₗ u) c ∈ mhsB.F p; rw [hu_eq, LinearMap.sub_apply]
    exact Submodule.sub_mem _ ((Classical.choose_spec hμF₀).2 p ⟨c, hc, rfl⟩) (hμ_F p ⟨c, hc, rfl⟩)
  have hdiffℤ : ∀ c : Cℤ, (μ_ℤ - μ_ℤ₀) c ∈ LinearMap.range fℤ := fun c ↦ by
    rw [hexact, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply, hμ_ℤ_sec,
      ← LinearMap.comp_apply, Classical.choose_spec hμℤ₀, sub_self]
  let l : Cℤ →ₗ[ℤ] Aℤ :=
    (LinearEquiv.ofInjective fℤ hf_inj).symm.toLinearMap ∘ₗ
      (μ_ℤ - μ_ℤ₀).codRestrict (LinearMap.range fℤ) hdiffℤ
  have hl_eq : fℤ ∘ₗ l = μ_ℤ - μ_ℤ₀ := LinearMap.ext fun c ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective fℤ hf_inj).apply_symm_apply ⟨_, hdiffℤ c⟩)
  have hlC : f.toLinearMap ∘ₗ integralMapToComplex hCℂ ιAℂ l =
      integralMapToComplex hCℂ ιBℂ μ_ℤ - integralMapToComplex hCℂ ιBℂ μ_ℤ₀ := by
    rw [← hf_int, ← integralMapToComplex_comp hCℂ hAℂ ιBℂ, hl_eq, integralMapToComplex_sub]
  refine ⟨u, hu_mem, l, ?_⟩
  rw [homLatticeMap_apply]
  refine LinearMap.ext fun c ↦ hinjC ?_
  have hcalc : f.toLinearMap ((u + integralMapToComplex hCℂ ιAℂ l) c) =
      f.toLinearMap ((e₀ - e) c) := by
    calc f.toLinearMap ((u + integralMapToComplex hCℂ ιAℂ l) c)
        = (f.toLinearMap ∘ₗ u) c + (f.toLinearMap ∘ₗ integralMapToComplex hCℂ ιAℂ l) c := by simp
      _ = (μ_F₀ - μ_F) c +
          (integralMapToComplex hCℂ ιBℂ μ_ℤ - integralMapToComplex hCℂ ιBℂ μ_ℤ₀) c := by
            rw [hu_eq, hlC]
      _ = (μ_F₀ - integralMapToComplex hCℂ ιBℂ μ_ℤ₀) c -
          (μ_F - integralMapToComplex hCℂ ιBℂ μ_ℤ) c := by simp; abel
      _ = (f.toLinearMap ∘ₗ e₀) c - (f.toLinearMap ∘ₗ e) c := by rw [he₀, ← he]
      _ = f.toLinearMap ((e₀ - e) c) := by simp
  exact hcalc

end AbstractCarlsonClass

/-- On `carlsonHomExtension ψ`, `carlsonExtensionClass` recovers
`intermediateJacobianMk _ _ 0 ψ`. -/
@[simp]
theorem carlsonExtensionClass_carlsonHomExtension [Module.Free ℤ Cℤ] [Module.Finite ℤ Cℤ]
    (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ) (hCℚ : IsBaseChange ℚ ιCℚ)
    (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ} (hsA : HodgeStructure hAℂ nA)
    (hsC : HodgeStructure hCℂ nC) (hn : nA < nC) (ψ : Cℂ →ₗ[ℂ] Aℂ) :
    carlsonExtensionClass (carlsonHomInl hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ)
      (carlsonHomSnd hAℚ hAℂ hCℚ hCℂ hsA hsC hn ψ) (LinearMap.inl ℤ Aℤ Cℤ)
      (LinearMap.snd ℤ Aℤ Cℤ)
      (by
        rw [carlsonHomInl_toLinearMap]
        exact hAℂ.algHom_ext _ _ fun a ↦ by simp [integralMapToComplex_apply_ι])
      (by
        rw [carlsonHomSnd_toLinearMap]
        refine (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ).algHom_ext _ _ fun x ↦ ?_
        obtain ⟨a, c⟩ := x
        rw [integralMapToComplex_apply_ι (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)]
        simp)
      LinearMap.inl_injective (fun c ↦ ⟨(0, c), rfl⟩)
      (by rw [LinearMap.ker_snd]) =
      intermediateJacobianMk (isBaseChange_homLatticeMap hCℂ hAℂ) (hsC.internalHom hsA) 0 ψ := by
  refine carlsonExtensionClass_eq_mk_of_sections _ _ _ _ _ _ _ _ _
    (μ_F := carlsonHomHodgeSection ψ) (μ_ℤ := LinearMap.inr ℤ Aℤ Cℤ)
    (by rw [carlsonHomSnd_toLinearMap]; ext c; simp)
    (fun p ↦ by rw [carlsonHomExtension_F]; exact map_F_carlsonHomHodgeSection_le hsA hsC ψ p)
    (by ext c; rfl) ?_
  rw [carlsonHomInl_toLinearMap]
  have hinr : integralMapToComplex hCℂ (ιAℂ.prodMap ιCℂ) (LinearMap.inr ℤ Aℤ Cℤ) =
      LinearMap.inr ℂ Aℂ Cℂ :=
    hCℂ.algHom_ext _ _ fun c ↦ by simp [integralMapToComplex_apply_ι]
  rw [hinr, carlsonHomHodgeSection_sub_inr]

end CarlsonHomExtension

/-! ### 2. Exact conjugate symmetry of Deligne's splitting on length-two mixed Hodge structures -/

section LengthTwoDeligne

namespace MixedHodgeStructure

variable {Vℤ : Type u₁} {Vℚ : Type v₁} {Vℂ : Type w₁}
  [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ} {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- **Exact conjugate symmetry of Deligne's splitting in weight length two**: if the complexified
weight filtration of `mhs` is supported in `{n, n + 1}` (`WC (n - 1) = ⊥` and `WC (n + 1) = ⊤`),
then $\overline{I^{p, q}} = I^{q, p}$ holds identically for *all* $p, q \in \mathbb{Z}$. -/
theorem map_latticeConj_deligneSplitting_eq_of_length_two (mhs : MixedHodgeStructure hℚ hℂ)
    {n : ℤ} (hbot : mhs.WC (n - 1) = ⊥) (htop : mhs.WC (n + 1) = ⊤) (p q : ℤ) :
    (mhs.deligneSplitting p q).map (latticeConj hℂ) = mhs.deligneSplitting q p := by
  rcases le_or_gt (p + q) (n + 1) with hle | hgt
  · refine mhs.map_latticeConj_deligneSplitting_eq_of_WC_eq_bot ?_
    exact le_bot_iff.mp ((mhs.WC_monotone (by omega : p + q - 2 ≤ n - 1)).trans_eq hbot)
  · rw [mhs.deligneSplitting_eq_bot_of_WC_eq_top htop hgt,
      mhs.deligneSplitting_eq_bot_of_WC_eq_top htop (by omega : n + 1 < q + p), Submodule.map_bot]

/-- Rational weight-filtration form of `map_latticeConj_deligneSplitting_eq_of_length_two`. -/
theorem map_latticeConj_deligneSplitting_eq_of_WQ_length_two (mhs : MixedHodgeStructure hℚ hℂ)
    {n : ℤ} (hbot : mhs.WQ (n - 1) = ⊥) (htop : mhs.WQ (n + 1) = ⊤) (p q : ℤ) :
    (mhs.deligneSplitting p q).map (latticeConj hℂ) = mhs.deligneSplitting q p :=
  mhs.map_latticeConj_deligneSplitting_eq_of_length_two
    (by rw [WC_def, hbot, rationalToComplexSubmodule_bot])
    (by rw [WC_def, htop, rationalToComplexSubmodule_top]) p q

/-- On a length-two mixed Hodge structure (`WC (n - 1) = ⊥`, `WC (n + 1) = ⊤`), the top-weight
Deligne components (`p + q = n + 1`) are simply $I^{p, q} = F^p \cap \overline{F}^q$. -/
theorem deligneSplitting_eq_F_inf_conjF_of_length_two_add_eq_succ
    (mhs : MixedHodgeStructure hℚ hℂ) {n p q : ℤ} (hbot : mhs.WC (n - 1) = ⊥)
    (htop : mhs.WC (n + 1) = ⊤) (hpq : p + q = n + 1) :
    mhs.deligneSplitting p q = mhs.F p ⊓ mhs.conjF q := by
  rw [mhs.deligneSplitting_eq_F_inf_conjF_inf_WC_of_WC_eq_bot
    (by simpa [show p + q - 2 = n - 1 by omega] using hbot), hpq, htop, inf_top_eq]

/-- On a length-two mixed Hodge structure (`WC (n - 1) = ⊥`), the bottom-weight Deligne components
(`p + q = n`) satisfy $I^{p, q} = F^p \cap \overline{F}^q \cap W_n$. -/
theorem deligneSplitting_eq_F_inf_conjF_inf_WC_of_length_two_add_eq
    (mhs : MixedHodgeStructure hℚ hℂ) {n p q : ℤ} (hbot : mhs.WC (n - 1) = ⊥)
    (hpq : p + q = n) :
    mhs.deligneSplitting p q = mhs.F p ⊓ mhs.conjF q ⊓ mhs.WC n := by
  rw [mhs.deligneSplitting_eq_F_inf_conjF_inf_WC_of_WC_eq_bot
    (le_bot_iff.mp ((mhs.WC_monotone (by omega : p + q - 2 ≤ n - 1)).trans_eq hbot)), hpq]

end MixedHodgeStructure

/-- Any adjacent-weight Carlson extension (`nC = nA + 1`) enjoys exact conjugate symmetry of
Deligne's splitting $\overline{I^{p, q}} = I^{q, p}$ for all $p, q \in \mathbb{Z}$. -/
theorem carlsonHomExtension_map_latticeConj_deligneSplitting_eq
    {Aℤ : Type u₁} {Aℚ : Type v₁} {Aℂ : Type w₁} {Cℤ : Type u₂} {Cℚ : Type v₂} {Cℂ : Type w₂}
    [AddCommGroup Aℤ] [AddCommGroup Aℚ] [Module ℚ Aℚ] [AddCommGroup Aℂ] [Module ℂ Aℂ]
    [AddCommGroup Cℤ] [AddCommGroup Cℚ] [Module ℚ Cℚ] [AddCommGroup Cℂ] [Module ℂ Cℂ]
    {ιAℚ : Aℤ →ₗ[ℤ] Aℚ} {ιAℂ : Aℤ →ₗ[ℤ] Aℂ} {ιCℚ : Cℤ →ₗ[ℤ] Cℚ} {ιCℂ : Cℤ →ₗ[ℤ] Cℂ}
    (hAℚ : IsBaseChange ℚ ιAℚ) (hAℂ : IsBaseChange ℂ ιAℂ)
    (hCℚ : IsBaseChange ℚ ιCℚ) (hCℂ : IsBaseChange ℂ ιCℂ) {nA nC : ℤ}
    (hsA : HodgeStructure hAℂ nA) (hsC : HodgeStructure hCℂ nC) (hn : nC = nA + 1)
    (ψ : Cℂ →ₗ[ℂ] Aℂ) (p q : ℤ) :
    ((carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC (by omega) ψ).deligneSplitting p q).map
        (latticeConj (IsBaseChange.prodMap ιAℂ ιCℂ hAℂ hCℂ)) =
      (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC (by omega) ψ).deligneSplitting q p :=
  (carlsonHomExtension hAℚ hAℂ hCℚ hCℂ hsA hsC (by omega) ψ)
    |>.map_latticeConj_deligneSplitting_eq_of_WQ_length_two (n := nA)
      (by simp) (by rw [carlsonHomExtension_WQ, carlsonHomWeightFiltration_of_ge (by omega)
        (by omega)]) p q

/-- **Length-three sharpness witness (weights `0` and `2`)**: for the Carlson extension of
`ℤ(-1)` (weight `2`) by `ℤ(0)` (weight `0`) with imaginary extension parameter `Complex.I • id`,
conjugate symmetry fails at `(1, 1)`: $\overline{I^{1, 1}} \ne I^{1, 1}$. -/
theorem carlsonHomExtension_tate_zero_neg_one_deligneSplitting_conj_ne :
    let mhs := carlsonHomExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 0) (tate (-1)) (by decide)
      (Complex.I • LinearMap.id)
    (mhs.deligneSplitting 1 1).map
      (latticeConj (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)) ≠
      mhs.deligneSplitting 1 1 := by
  intro mhs hEq
  dsimp only [mhs] at hEq ⊢
  have hmem : ((Complex.I, (1 : ℂ)) : ℂ × ℂ) ∈
      (carlsonHomExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 0) (tate (-1))
        (by decide) (Complex.I • LinearMap.id)).deligneSplitting 1 1 := by
    rw [MixedHodgeStructure.mem_deligneSplitting_iff]
    have hF1 : ((Complex.I, (1 : ℂ)) : ℂ × ℂ) ∈
        (carlsonHomExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 0) (tate (-1))
          (by decide) (Complex.I • LinearMap.id)).F 1 := by
      rw [carlsonHomExtension_F, mem_carlsonHomHodgeFiltration_iff_sub]
      exact ⟨by simp [tate_F], by simp [tate_F]⟩
    have hWC2 : ∀ x : ℂ × ℂ, x ∈
        (carlsonHomExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 0) (tate (-1))
          (by decide) (Complex.I • LinearMap.id)).WC (1 + 1) := fun _ ↦ by
      rw [MixedHodgeStructure.WC_def, carlsonHomExtension_WQ,
        carlsonHomWeightFiltration_of_ge (by decide) (by decide), rationalToComplexSubmodule_top]
      trivial
    refine ⟨hF1, hWC2 _, ?_⟩
    have hsplit : ((Complex.I, (1 : ℂ)) : ℂ × ℂ) = (-Complex.I, 1) + (2 * Complex.I, 0) :=
      Prod.ext (by simp; ring) (by simp)
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨?_, hWC2 _⟩ (Submodule.mem_iSup_of_mem 0 ⟨?_, ?_⟩)
    · rw [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff,
        latticeConj_prodMap (hℂ := isBaseChange_tateLatticeMap)
          (h'ℂ := isBaseChange_tateLatticeMap)]
      simp only [latticeConj_tateLatticeMap, map_neg, Complex.conj_I, map_one, neg_neg]
      exact hF1
    · rw [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff,
        latticeConj_prodMap (hℂ := isBaseChange_tateLatticeMap)
          (h'ℂ := isBaseChange_tateLatticeMap),
        show (1 : ℤ) - (0 : ℕ) - 1 = 0 by ring,
        carlsonHomExtension_F, mem_carlsonHomHodgeFiltration_iff_sub]
      simp only [latticeConj_tateLatticeMap, map_zero]
      exact ⟨by simp [tate_F], by simp [tate_F]⟩
    · rw [show (1 : ℤ) + 1 - (0 : ℕ) - 2 = 0 by ring, MixedHodgeStructure.WC_def,
        carlsonHomExtension_WQ,
        carlsonHomWeightFiltration_of_ge_of_lt (by decide) (by decide),
        rationalToComplexSubmodule_prod (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap,
        rationalToComplexSubmodule_top, rationalToComplexSubmodule_bot]
      exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  have hconj_mem : ((-Complex.I, (1 : ℂ)) : ℂ × ℂ) ∈
      (carlsonHomExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 0) (tate (-1))
        (by decide) (Complex.I • LinearMap.id)).deligneSplitting 1 1 := by
    rw [← hEq]
    refine ⟨(Complex.I, 1), hmem, ?_⟩
    rw [latticeConj_prodMap (hℂ := isBaseChange_tateLatticeMap)
      (h'ℂ := isBaseChange_tateLatticeMap)]
    simp [latticeConj_tateLatticeMap]
  have hF := MixedHodgeStructure.deligneSplitting_le_F _ 1 1 hconj_mem
  rw [carlsonHomExtension_F, mem_carlsonHomHodgeFiltration_iff_sub,
    show (tate 0).F 1 = ⊥ by simp [tate_F], Submodule.mem_bot] at hF
  have him := congrArg Complex.im hF.1
  simp at him; linarith

/-- **Length-three sharpness witness (weights `-2` and `0`)**: for Carlson's extension of `ℤ(0)` by
`ℤ(1)` with imaginary extension parameter `Complex.I`, $\overline{I^{0, 0}} \ne I^{0, 0}$. -/
theorem carlsonExtension_tate_one_I_deligneSplitting_conj_ne :
    let mhs := carlsonExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (tate 1) (by decide) Complex.I
    (mhs.deligneSplitting 0 0).map
      (latticeConj (IsBaseChange.prodMap tateLatticeMap tateLatticeMap
        isBaseChange_tateLatticeMap isBaseChange_tateLatticeMap)) ≠
      mhs.deligneSplitting 0 0 := by
  intro mhs hEq
  dsimp only [mhs] at hEq ⊢
  have hmem : ((-Complex.I, (1 : ℂ)) : ℂ × ℂ) ∈
      (carlsonExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tate 1) (by decide) Complex.I).deligneSplitting 0 0 := by
    rw [MixedHodgeStructure.mem_deligneSplitting_iff]
    have hF0 : ((-Complex.I, (1 : ℂ)) : ℂ × ℂ) ∈
        (carlsonExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (tate 1) (by decide) Complex.I).F 0 := by
      rw [carlsonExtension_F, mem_carlsonHodgeFiltration_iff]
      exact ⟨0, Submodule.zero_mem _, 1, by simp [tate_F], by simp⟩
    have hWC0 : ∀ x : ℂ × ℂ, x ∈
        (carlsonExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (tate 1) (by decide) Complex.I).WC (0 + 0) := fun _ ↦ by
      rw [MixedHodgeStructure.WC_def, carlsonExtension_WQ,
        carlsonWeightFiltration_of_nonneg (by decide) (by decide), rationalToComplexSubmodule_top]
      trivial
    refine ⟨hF0, hWC0 _, ?_⟩
    have hsplit : ((-Complex.I, (1 : ℂ)) : ℂ × ℂ) = (Complex.I, 1) + (-2 * Complex.I, 0) :=
      Prod.ext (by simp; ring) (by simp)
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨?_, hWC0 _⟩ (Submodule.mem_iSup_of_mem 0 ⟨?_, ?_⟩)
    · rw [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff,
        latticeConj_prodMap (hℂ := isBaseChange_tateLatticeMap)
          (h'ℂ := isBaseChange_tateLatticeMap)]
      simp only [latticeConj_tateLatticeMap, Complex.conj_I, map_one]
      exact hF0
    · rw [SetLike.mem_coe, MixedHodgeStructure.mem_conjF_iff,
        latticeConj_prodMap (hℂ := isBaseChange_tateLatticeMap)
          (h'ℂ := isBaseChange_tateLatticeMap),
        show (0 : ℤ) - (0 : ℕ) - 1 = -1 by ring,
        carlsonExtension_F, mem_carlsonHodgeFiltration_iff]
      exact ⟨2 * Complex.I, by simp [tate_F], 0, Submodule.zero_mem _, by
        simp [latticeConj_tateLatticeMap, map_ofNat]⟩
    · rw [show (0 : ℤ) + 0 - (0 : ℕ) - 2 = -2 by ring, MixedHodgeStructure.WC_def,
        carlsonExtension_WQ,
        carlsonWeightFiltration_of_ge_of_neg (by decide) (by decide),
        rationalToComplexSubmodule_prod (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap,
        rationalToComplexSubmodule_top, rationalToComplexSubmodule_bot]
      exact ⟨Submodule.mem_top, Submodule.zero_mem _⟩
  have hconj_mem : ((Complex.I, (1 : ℂ)) : ℂ × ℂ) ∈
      (carlsonExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (tate 1) (by decide) Complex.I).deligneSplitting 0 0 := by
    rw [← hEq]
    refine ⟨(-Complex.I, 1), hmem, ?_⟩
    rw [latticeConj_prodMap (hℂ := isBaseChange_tateLatticeMap)
      (h'ℂ := isBaseChange_tateLatticeMap)]
    simp [latticeConj_tateLatticeMap]
  have hF := mhs.deligneSplitting_le_F 0 0 hconj_mem
  rw [carlsonExtension_F, mem_carlsonHodgeFiltration_iff] at hF
  obtain ⟨w, hw, c, _, heq⟩ := hF
  have hw0 : w = 0 := by rwa [show (tate 1).F 0 = ⊥ by simp [tate_F], Submodule.mem_bot] at hw
  subst hw0; obtain ⟨hfst, rfl⟩ := Prod.mk.inj heq
  have him := congrArg Complex.im hfst
  simp at him; linarith

end LengthTwoDeligne

end TauCeti.Hodge
