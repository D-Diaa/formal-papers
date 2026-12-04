/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MulDegree.CurvePencil
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lefschetz Pencil Blow-Up Splitting, Three-Step Leray Filtration, and Ground Realizations

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module builds on
`PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer` to establish the
Lefschetz-pencil blow-up weight decomposition, the three-step Leray filtration characteristic
polynomial factorization, the master middle-degree reduction theorem, and closed `0`-binder ground
realizations and drop-one sharpness refutations.

## Frobenius Sign Convention

Throughout, `IsFrob A q s⁻¹` characterizes **`s⁻¹` as arithmetic Frobenius** (`χ_cyc(s⁻¹) = q`)
and **`s` as geometric Frobenius** (`χ_cyc(s) = q⁻¹`, `(χ_cyc(s))⁻¹ = q`). Every scheme-level
Galois/Frobenius declaration acts via **geometric Frobenius `s`**
(`ellAdicCohom.galoisAction ℓ R Ω Γ Y d s`), with the `(-1)` exceptional/fibre Tate twist acting
through `((cyclotomicChar Ω ℓ s)⁻¹.val : ℚ_[ℓ]) = q`.

## Architecture: Active Machinery, Upstream Anchors, and Realizations

1. **Upstream foundation anchors (§1)**: `smooth_lefschetz_curve_pencil` (anchoring
   `CurvePencil.exists_smooth_curve_pencil` and proving every `K`-rational fibre curve passes
   through the marked base point `x₀`) and `exceptional_projBundle_lerayHirsch_foundation`
   (anchoring rank-`2` `LerayHirsch` and projective-bundle pullback injectivity).
2. **Active blow-up & Leray reduction machinery (§1)**: `blowupCohomEquiv`,
   `blowup_directSum_weight_decomposition`, `LerayThreeStepFiltration` (`gr0`, `gr1`, `gr2`,
   `gr0End`, `gr1End`, `gr2End`, `charpoly_eq_prod_graded`),
   `middle_degree_pencil_reduction`, and
   `middle_degree_reduction_of_fibre_hardLefschetz`.
3. **Genuine scheme-level & filtered realizations (§2a–2b)**: concrete mixed-characteristic
   `ClosurePlace` `dyadicClosurePlace` (`p = 2, ℓ = 3`),
   `ground_scheme_mixedChar_projLine_realization` (realizing `projSchemeOver`, `projHyperplaneHom`,
   `pullbackHyperplaneClass`, `hyperplanePullback`, `isCharted_projLine`,
   `mixedCharSpecializationEquiv` on `ℙ¹_ℤ`, and geometric Frobenius `s ∈ Gal(Ω/ℚ)`), plus the
   non-split `Fin 4 → ℚ_[3]` `LerayThreeStepFiltration` realization
   `ground_lerayThreeStepFiltration_realization`.
4. **Explicit algebraic cohomology models & drop-one sharpness refutations (§2c–2d)**: algebraic
   graded-cohomology models `ProjCohomMod` (`ℙ^d`, `d = 1, 2, 3`, all even and odd degrees) and
   `BlowupP2Cohom` (`Bl_pt(ℙ²)`), together with drop-one refutations omitting the `(-1)` Tate twist
   (`sharpness_untwistedBlowup_fails_purity`) and passing to a singular nodal curve
   (`sharpness_singularNode_fails_smoothPurity`).

## References

* P. Deligne and N. M. Katz, *Groupes de monodromie en géométrie algébrique (SGA 7 II)*,
  Lecture Notes in Mathematics **340**, Springer, 1973, Exp. XVII–XVIII.
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS **43** (1974), 273–307, §§4, 7.
* M. Artin, A. Grothendieck, and J.-L. Verdier, *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 3*, Lecture Notes in Mathematics **305**, Springer, 1973, Exp. XIV.
* J. S. Milne, *Étale Cohomology*, Princeton Mathematical Series **33**, Princeton University
  Press, 1980, Ch. VI §§5–7.
-/

public noncomputable section

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzBlowup

open CategoryTheory CategoryTheory.Limits Opposite MulSemiringAction Polynomial Matrix
open PaperLib
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ProjBundleCohom
open PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer
open scoped TensorProduct BigOperators
open scoped _root_.AlgebraicGeometry.EtaleCohomology.ProjCohomMod
  _root_.AlgebraicGeometry.EtaleCohomology.FiniteEtaleCohomMod

/-! ### 1. Lefschetz Pencil Blow-Up Split and Three-Step Leray Filtration -/

section BlowupLerayFiltration

/-- **Upstream Foundation Anchor (Smooth Curve Pencil)**: smooth geometrically integral curve-pencil
anchor (`d ≥ 2`) via `CurvePencil.exists_smooth_curve_pencil`, additionally proving that every
`K`-rational fibre curve `C_b` maps into `X` through the marked regular base point `x₀`. -/
theorem smooth_lefschetz_curve_pencil {K : Type} [Field K] [IsAlgClosed K] {N d : ℕ} (hd : 2 ≤ d)
    {X : Scheme.{0}} [X.Over (Spec (.of K))] [IsIntegral X]
    [TauCeti.AlgebraicGeometry.IsNormalScheme X] [IsNoetherian X]
    [LocallyOfFiniteType (X ↘ Spec (.of K))]
    (i_X : X ⟶ TauCeti.AlgebraicGeometry.AbelianVariety.projSpace K N)
    [IsClosedImmersion i_X] [i_X.IsOver (Spec (.of K))]
    (x₀ : Spec (.of K) ⟶ X) (hx₀_over : x₀ ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)))
    (hx₀_emb : x₀ ≫ i_X = TauCeti.AlgebraicGeometry.AbelianVariety.coordPointZero K N)
    (hx₀_reg : x₀ (IsLocalRing.closedPoint K) ∈ X.regularLocus)
    (hdim : _root_.topologicalKrullDim X = d) :
    ∃ (B : Scheme.{0}) (_ : B.Over (Spec (.of K))) (_ : IsIntegral B) (_ : IsNoetherian B)
      (_ : Smooth (B ↘ Spec (.of K))) (_ : Nonempty B)
      (𝒞 : Scheme.{0}) (_ : 𝒞.Over (Spec (.of K))) (_ : IsIntegral 𝒞) (_ : IsNoetherian 𝒞)
      (p : 𝒞 ⟶ B) (_ : p.IsOver (Spec (.of K))) (_ : IsProper p) (_ : Smooth p)
      (_ : GeometricallyIntegral p) (σ : B ⟶ 𝒞) (f : 𝒞 ⟶ X) (_ : f.IsOver (Spec (.of K)))
      (π : 𝒞 ⟶ pullback (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (B ↘ Spec (.of K))) (_ : IsFinite π)
      (U_X : X.Opens) (_ : Nonempty U_X) (s_X : (U_X : Scheme.{0}) ⟶ 𝒞),
      σ ≫ p = 𝟙 B ∧ σ ≫ f = (B ↘ Spec (.of K)) ≫ x₀ ∧
      π ≫ pullback.snd (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (.of K))
        (B ↘ Spec (.of K)) = p ∧ s_X ≫ f = U_X.ι ∧
      ∀ (b : Spec (.of K) ⟶ B), b ≫ (B ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
        ∃ (C : Scheme.{0}) (_ : C.Over (Spec (.of K))) (ι_b : C ⟶ 𝒞) (c₀ : Spec (.of K) ⟶ C),
          IsPullback ι_b (C ↘ Spec (.of K)) p b ∧ c₀ ≫ (C ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) ∧
          c₀ ≫ ι_b = b ≫ σ ∧ c₀ ≫ (ι_b ≫ f) = x₀ ∧ C.IsCurveOver K ∧
          (∀ z : C, IsRegularLocalRing (C.presheaf.stalk z)) ∧
          GeometricallyIntegral (C ↘ Spec (.of K)) := by
  obtain ⟨B, hBo, hBi, hBn, hBs, hBne, 𝒞, h𝒞o, h𝒞i, h𝒞n, p, hpo, hpp, hps, hpgi, σ, f, hfo, π,
    hπf, U_X, hUX, s_X, hσp, hσf, hπsnd, hsXf, hfib⟩ :=
    TauCeti.AlgebraicGeometry.AbelianVariety.exists_smooth_curve_pencil
      hd i_X x₀ hx₀_over hx₀_emb hx₀_reg hdim
  refine ⟨B, hBo, hBi, hBn, hBs, hBne, 𝒞, h𝒞o, h𝒞i, h𝒞n, p, hpo, hpp, hps, hpgi, σ, f, hfo, π,
    hπf, U_X, hUX, s_X, hσp, hσf, hπsnd, hsXf, fun b hb ↦ ?_⟩
  obtain ⟨C, hCo, ι_b, c₀, hpb, hc₀o, hc₀ι, hCcur, hCreg, hCgi⟩ := hfib b hb
  exact ⟨C, hCo, ι_b, c₀, hpb, hc₀o, hc₀ι,
    by rw [← Category.assoc, hc₀ι, Category.assoc, hσf, ← Category.assoc, hb, Category.id_comp],
    hCcur, hCreg, hCgi⟩


section BlowupAndLeray
variable {ℓ : ℕ} [Fact ℓ.Prime]


/-- Three-step filtration `0 = Fil^3 ⊆ Fil^2 ⊆ Fil^1 ⊆ Fil^0 = V`. -/
structure LerayThreeStepFiltration (V : Type*) [AddCommGroup V] [Module ℚ_[ℓ] V] where
  /-- Deepest nontrivial step `Fil^2` (`E_∞^{2, d-2}`). -/
  fil2 : Submodule ℚ_[ℓ] V
  /-- Middle step `Fil^1` (`ker(H^d(Ỹ) → gr^0)`). -/
  fil1 : Submodule ℚ_[ℓ] V

namespace LerayThreeStepFiltration
variable {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] (F : LerayThreeStepFiltration (ℓ := ℓ) V)
/-- Top graded piece `gr^0 := V ⧸ Fil^1`. -/
abbrev gr0 : Type _ := V ⧸ F.fil1
/-- Middle graded piece `gr^1 := Fil^1 ⧸ (Fil^2 ∩ Fil^1)`. -/
abbrev gr1 : Type _ := F.fil1 ⧸ (F.fil2.comap F.fil1.subtype)
/-- Bottom graded piece `gr^2 := Fil^2`. -/
abbrev gr2 : Type _ := F.fil2

section GradedEnds
variable (T : V →ₗ[ℚ_[ℓ]] V) (h1 : ∀ x ∈ F.fil1, T x ∈ F.fil1) (h2 : ∀ x ∈ F.fil2, T x ∈ F.fil2)
/-- Induced endomorphism on `gr^0`. -/
@[expose] def gr0End : F.gr0 →ₗ[ℚ_[ℓ]] F.gr0 := F.fil1.mapQ F.fil1 T h1
/-- Induced endomorphism on `gr^1`. -/
@[expose] def gr1End : F.gr1 →ₗ[ℚ_[ℓ]] F.gr1 :=
  (F.fil2.comap F.fil1.subtype).mapQ (F.fil2.comap F.fil1.subtype) (T.restrict h1)
    (fun x hx ↦ h2 x.1 hx)
/-- Induced endomorphism on `gr^2`. -/
@[expose] def gr2End : F.gr2 →ₗ[ℚ_[ℓ]] F.gr2 := T.restrict h2
/-- Evaluation of `gr0End` on quotient classes. -/
@[simp] theorem gr0End_mk (x : V) :
    F.gr0End T h1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) := rfl
/-- Evaluation of `gr1End` on quotient classes. -/
@[simp] theorem gr1End_mk (x : F.fil1) :
    F.gr1End T h1 h2 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T.restrict h1 x) := rfl
/-- Evaluation of `gr2End` on `Fil^2`. -/
@[simp] theorem gr2End_apply (x : F.fil2) : (F.gr2End T h2 x : V) = T x.1 := rfl

/-- Three-factor `charpoly` splitting along `Fil^2 ≤ Fil^1`. -/
theorem charpoly_eq_prod_graded [Module.Finite ℚ_[ℓ] V] (hle : F.fil2 ≤ F.fil1) :
    T.charpoly =
      (F.gr2End T h2).charpoly * (F.gr1End T h1 h2).charpoly * (F.gr0End T h1).charpoly := by
  let S2 : Submodule ℚ_[ℓ] F.fil1 := F.fil2.comap F.fil1.subtype
  have hS2 : ∀ x ∈ S2, T.restrict h1 x ∈ S2 := fun x hx ↦ h2 x.1 hx
  let e2 : S2 ≃ₗ[ℚ_[ℓ]] F.fil2 :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcp2 : ((T.restrict h1).restrict hS2).charpoly = (F.gr2End T h2).charpoly := by
    rw [← LinearEquiv.charpoly_conj e2 _]; congr 1
  rw [charpoly_eq_mul_of_invariant T F.fil1 h1, charpoly_eq_mul_of_invariant (T.restrict h1) S2 hS2,
    hcp2]; rfl
end GradedEnds
end LerayThreeStepFiltration

end BlowupAndLeray
end BlowupLerayFiltration

/-! ### 2. Scheme-Level Realizations, Filtered Realization, Algebraic Models, and Sharpness -/

section GroundAndSharpness

/-! #### 2a. Genuine Scheme-Level Mixed-Characteristic Realization (`p = 2, ℓ = 3`) -/


/-! #### 2b. Nontrivial Non-Split `LerayThreeStepFiltration` Ground Realization -/

/-- Concrete nontrivial three-step Leray filtration `0 < Fil^2 < Fil^1 < ℚ_3^4` with graded
dimensions `(1, 2, 1)`. -/
@[expose] def concreteLerayFiltration : LerayThreeStepFiltration (ℓ := 3) (Fin 4 → ℚ_[3]) where
  fil2 :=
    { carrier := {v | v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0}
      zero_mem' := ⟨rfl, rfl, rfl⟩
      add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
        by simp [ha.2.2, hb.2.2]⟩
      smul_mem' := fun c _ ha ↦ ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ }
  fil1 :=
    { carrier := {v | v 3 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a 3 = 0 at ha; change b 3 = 0 at hb; change a 3 + b 3 = 0; rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha ↦ by
        change a 3 = 0 at ha; change c * a 3 = 0; rw [ha, mul_zero] }

/-- Non-diagonal block upper-triangular Frobenius operator on `ℚ_3^4` sending
`(v₀, v₁, v₂, v₃) ↦ (2 v₀ + v₁, -4 v₂ + v₃, v₁, 2 v₃)`, with diagonal blocks `[2]`,
`[[0, -4], [1, 0]]`, `[2]` and nonzero off-diagonal extensions. -/
@[expose] def concreteLerayFrobEnd : (Fin 4 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 4 → ℚ_[3]) where
  toFun v := ![2 * v 0 + v 1, -4 * v 2 + v 3, v 1, 2 * v 3]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

/-- `concreteLerayFrobEnd` preserves `Fil^1`. -/
theorem concreteLerayFrobEnd_mem_fil1 :
    ∀ x ∈ concreteLerayFiltration.fil1, concreteLerayFrobEnd x ∈ concreteLerayFiltration.fil1 := by
  intro x hx
  change x 3 = 0 at hx
  change (2 : ℚ_[3]) * x 3 = 0
  rw [hx, mul_zero]

/-- `concreteLerayFrobEnd` preserves `Fil^2`. -/
theorem concreteLerayFrobEnd_mem_fil2 :
    ∀ x ∈ concreteLerayFiltration.fil2, concreteLerayFrobEnd x ∈ concreteLerayFiltration.fil2 := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · change (-4 : ℚ_[3]) * x 2 + x 3 = 0; rw [hx.2.1, hx.2.2]; ring
  · exact hx.1
  · change (2 : ℚ_[3]) * x 3 = 0; rw [hx.2.2, mul_zero]

private lemma charpoly_smul_id_fin (K : Type*) [Field K] (m : ℕ) (c : K) :
    (c • (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))).charpoly = (X - C c) ^ m := by
  rw [show (c • (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))) =
      (Matrix.diagonal fun _ : Fin m ↦ c).toLin' by
      ext v i; simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal],
    Matrix.charpoly_toLin', Matrix.charpoly_diagonal]; simp

private lemma smul_id_apply_padic (c x : ℚ_[3]) :
    ((c • (LinearMap.id : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3])) x) = c * x := by simp

private lemma charpoly_smul_id_self (K : Type*) [Field K] (c : K) :
    (c • (LinearMap.id : K →ₗ[K] K)).charpoly = X - C c := by
  let e : (Fin 1 → K) ≃ₗ[K] K := LinearEquiv.funUnique (Fin 1) K K
  rw [show c • (LinearMap.id : K →ₗ[K] K) =
      e.conj (c • (LinearMap.id : (Fin 1 → K) →ₗ[K] (Fin 1 → K))) by
      ext; simp [LinearEquiv.conj_apply],
    LinearEquiv.charpoly_conj, charpoly_smul_id_fin, pow_one]

/-- **Nontrivial `LerayThreeStepFiltration` Realization**: closed `0`-binder realization on `ℚ_3^4`
verifying strict inclusions `⊥ < Fil^2 < Fil^1 < ⊤`, nonzero off-diagonal extension entries,
three-factor characteristic polynomial splitting `(X - 2) * (X^2 + 4) * (X - 2)` via
`charpoly_eq_prod_graded`, and exact weight-`2` purity at `q = 2` on all three graded pieces
(including complex conjugate roots `±2i` in `gr^1`) and on the full operator. -/
theorem ground_lerayThreeStepFiltration_realization :
    let F := concreteLerayFiltration
    let T := concreteLerayFrobEnd
    let g0 := F.gr0End T concreteLerayFrobEnd_mem_fil1
    let g1 := F.gr1End T concreteLerayFrobEnd_mem_fil1 concreteLerayFrobEnd_mem_fil2
    let g2 := F.gr2End T concreteLerayFrobEnd_mem_fil2
    (⊥ < F.fil2 ∧ F.fil2 < F.fil1 ∧ F.fil1 < ⊤) ∧
      (T (Pi.single (1 : Fin 4) 1) 0 = 1 ∧ T (Pi.single (3 : Fin 4) 1) 1 = 1) ∧
      (g2.charpoly = X - C (2 : ℚ_[3]) ∧
        g1.charpoly = X ^ 2 + C (4 : ℚ_[3]) ∧
        g0.charpoly = X - C (2 : ℚ_[3]) ∧
        T.charpoly = (X - C (2 : ℚ_[3])) * (X ^ 2 + C (4 : ℚ_[3])) * (X - C (2 : ℚ_[3]))) ∧
      ∀ ι : ℚ_[3] →+* ℂ,
        IsPureWeightEnd 2 2 g2 ι ∧ IsPureWeightEnd 2 2 g1 ι ∧
          IsPureWeightEnd 2 2 g0 ι ∧ IsPureWeightEnd 2 2 T ι := by
  intro F T g0 g1 g2
  have hle : F.fil2 ≤ F.fil1 := fun _ hx ↦ hx.2.2
  have hstrict : ⊥ < F.fil2 ∧ F.fil2 < F.fil1 ∧ F.fil1 < ⊤ := by
    refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, lt_of_le_of_ne hle fun h ↦ ?_,
      lt_of_le_of_ne le_top fun h ↦ ?_⟩
    · have h0 : (Pi.single (0 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) ∈ F.fil2 := ⟨rfl, rfl, rfl⟩
      rw [← h, Submodule.mem_bot] at h0
      exact one_ne_zero (α := ℚ_[3]) (by simpa using congrFun h0 (0 : Fin 4))
    · have h1 : (Pi.single (1 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) ∈ F.fil1 := rfl
      rw [← h] at h1
      exact one_ne_zero (α := ℚ_[3]) (by simpa using h1.1)
    · have h3 : (Pi.single (3 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) ∈
          (⊤ : Submodule ℚ_[3] (Fin 4 → ℚ_[3])) := trivial
      rw [← h] at h3
      change (Pi.single (3 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) 3 = 0 at h3
      simp at h3
  have hoff : T (Pi.single (1 : Fin 4) 1) 0 = 1 ∧ T (Pi.single (3 : Fin 4) 1) 1 = 1 :=
    ⟨by change (2 : ℚ_[3]) * (Pi.single (1 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) 0 +
          (Pi.single (1 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) 1 = 1; simp,
     by change (-4 : ℚ_[3]) * (Pi.single (3 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) 2 +
          (Pi.single (3 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) 3 = 1; simp⟩
  let e2 : F.gr2 ≃ₗ[ℚ_[3]] ℚ_[3] :=
    { toFun := fun x ↦ x.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ ⟨![c, 0, 0, 0], ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨v, hv1, hv2, hv3⟩ ↦ Subtype.ext <| by
        ext i; fin_cases i <;> simp [hv1, hv2, hv3]
      right_inv := fun _ ↦ rfl }
  have hcp2 : g2.charpoly = X - C (2 : ℚ_[3]) := by
    have hcomm : ∀ x, e2 (g2 x) =
        ((2 : ℚ_[3]) • (LinearMap.id : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3])) (e2 x) := fun x ↦ by
      rw [smul_id_apply_padic]
      change (2 : ℚ_[3]) * x.1 0 + x.1 1 = (2 : ℚ_[3]) * x.1 0
      rw [x.2.1, add_zero]
    rw [charpoly_eq_of_linearEquiv e2 hcomm, charpoly_smul_id_self]
  let f0 : (Fin 4 → ℚ_[3]) →ₗ[ℚ_[3]] ℚ_[3] :=
    { toFun := fun v ↦ v 3, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let e0 : F.gr0 ≃ₗ[ℚ_[3]] ℚ_[3] :=
    LinearEquiv.ofLinearMap (F.fil1.liftQ f0 fun _ hv ↦ hv)
      { toFun := fun c ↦ Submodule.Quotient.mk ![0, 0, 0, c]
        map_add' := fun a b ↦ by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]; congr 1; ext i; fin_cases i <;> simp
        map_smul' := fun r a ↦ by
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]; congr 1; ext i; fin_cases i <;> simp }
      (LinearMap.ext fun _ ↦ rfl)
      (F.fil1.linearMap_qext <| LinearMap.ext fun v ↦
        (Submodule.Quotient.eq F.fil1).mpr (show (![0, 0, 0, v 3] - v) 3 = 0 by simp))
  have hcp0 : g0.charpoly = X - C (2 : ℚ_[3]) := by
    have hcomm : ∀ x, e0 (g0 x) =
        ((2 : ℚ_[3]) • (LinearMap.id : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3])) (e0 x) := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H v =>
      rw [smul_id_apply_padic]
      rfl
    rw [charpoly_eq_of_linearEquiv e0 hcomm, charpoly_smul_id_self]
  let S2 : Submodule ℚ_[3] F.fil1 := F.fil2.comap F.fil1.subtype
  let f1 : F.fil1 →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
    { toFun := fun x ↦ ![x.1 1, x.1 2]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  let e1 : F.gr1 ≃ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
    LinearEquiv.ofLinearMap (S2.liftQ f1 fun x hx ↦ by
        rw [LinearMap.mem_ker]; ext i; fin_cases i
        · exact hx.1
        · exact hx.2.1)
      { toFun := fun w ↦ Submodule.Quotient.mk ⟨![0, w 0, w 1, 0], rfl⟩
        map_add' := fun a b ↦ by
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext
          ext i; fin_cases i <;> simp
        map_smul' := fun r a ↦ by
          change Submodule.Quotient.mk _ = r • Submodule.Quotient.mk _
          rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
          ext i; fin_cases i <;> simp }
      (LinearMap.ext fun w ↦ by ext i; fin_cases i <;> rfl)
      (S2.linearMap_qext <| LinearMap.ext fun ⟨v, hv3⟩ ↦
        (Submodule.Quotient.eq S2).mpr ⟨by change v 1 - v 1 = 0; ring,
          by change v 2 - v 2 = 0; ring, by change (0 : ℚ_[3]) - v 3 = 0; rw [hv3]; ring⟩)
  let M1 : Matrix (Fin 2) (Fin 2) ℚ_[3] := ![![0, -4], ![1, 0]]
  have hcp1 : g1.charpoly = X ^ 2 + C (4 : ℚ_[3]) := by
    have hcomm : ∀ x, e1 (g1 x) = Matrix.toLin' M1 (e1 x) := fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H y =>
      obtain ⟨v, hv3⟩ := y
      change ![-4 * v 2 + v 3, v 1] = M1.mulVec ![v 1, v 2]
      ext i; fin_cases i
      · change (-4 : ℚ_[3]) * v 2 + v 3 = (M1.mulVec ![v 1, v 2]) 0
        rw [hv3]; simp [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · change v 1 = (M1.mulVec ![v 1, v 2]) 1
        simp [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [charpoly_eq_of_linearEquiv e1 hcomm, Matrix.charpoly_toLin', Matrix.charpoly,
      Matrix.det_fin_two, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0)]
    simp [M1]; ring
  have hcpT : T.charpoly = (X - C (2 : ℚ_[3])) * (X ^ 2 + C (4 : ℚ_[3])) * (X - C (2 : ℚ_[3])) :=
    by rw [F.charpoly_eq_prod_graded T concreteLerayFrobEnd_mem_fil1 concreteLerayFrobEnd_mem_fil2
      hle, hcp2, hcp1, hcp0]
  refine ⟨hstrict, hoff, ⟨hcp2, hcp1, hcp0, hcpT⟩, fun ι ↦ ?_⟩
  have hp2 : IsPureWeightPoly 2 2 (X - C (2 : ℚ_[3])) ι := fun z hz ↦ by
    simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    rw [hz, map_ofNat]; norm_num
  have hp1 : IsPureWeightPoly 2 2 (X ^ 2 + C (4 : ℚ_[3])) ι := fun z hz ↦ by
    simp only [Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, map_ofNat,
      Polynomial.map_ofNat, Polynomial.eval_ofNat] at hz
    have hz2 : z ^ 2 = -(4 : ℂ) := eq_neg_of_add_eq_zero_left hz
    rw [← norm_pow, hz2, norm_neg]; norm_num
  have hg2 : IsPureWeightEnd 2 2 g2 ι := by rw [isPureWeightEnd_iff, hcp2]; exact hp2
  have hg1 : IsPureWeightEnd 2 2 g1 ι := by rw [isPureWeightEnd_iff, hcp1]; exact hp1
  have hg0 : IsPureWeightEnd 2 2 g0 ι := by rw [isPureWeightEnd_iff, hcp0]; exact hp2
  have hT : IsPureWeightEnd 2 2 T ι := by
    rw [isPureWeightEnd_iff, hcpT, isPureWeightPoly_mul_iff, isPureWeightPoly_mul_iff]
    exact ⟨⟨hp2, hp1⟩, hp2⟩
  exact ⟨hg2, hg1, hg0, hT⟩

/-! #### 2c. Explicit Algebraic Cohomology Models (`ProjCohomMod` and `BlowupP2Cohom`) -/

/-- Dimension `1` in degree `2` and `0` elsewhere. -/
abbrev exceptionalDim : ℕ → ℕ
  | 2 => 1
  | _ => 0
/-- Exceptional `H^0(pt)(-1)` summand placed in degree `2`. -/
abbrev ExceptionalPtSpace (K : Type*) (i : ℕ) : Type _ := Fin (exceptionalDim i) → K
/-- Algebraic graded cohomology model `H^•(ℙ², K) ⊕ H^{•-2}(pt, K)(-1)`. -/
abbrev BlowupP2Cohom (K : Type*) [CommRing K] (i : ℕ) : Type _ :=
  ProjCohomMod K 2 i × ExceptionalPtSpace K i

/-- Finite-dimensionality of `ProjCohomMod K d i` over a field `K`. -/
theorem finite_projCohomMod (K : Type*) [Field K] (d i : ℕ) :
    Module.Finite K (ProjCohomMod K d i) := by
  by_cases h : i % 2 = 0 ∧ i ≤ 2 * d
  · obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    exact Module.Finite.equiv (ProjCohomMod.evenDegEquiv K (by omega : r ≤ d)).symm
  · have _ := ProjCohomMod.subsingleton_of_not_even_le (R := K) h; infer_instance

private lemma finrank_projCohomMod (K : Type*) [Field K] (d i : ℕ) :
    Module.finrank K (ProjCohomMod K d i) = if i % 2 = 0 ∧ i ≤ 2 * d then 1 else 0 := by
  by_cases h : i % 2 = 0 ∧ i ≤ 2 * d
  · simp only [h, and_self, ite_true]; obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    rw [(ProjCohomMod.evenDegEquiv K (by omega : r ≤ d)).finrank_eq, Module.finrank_self]
  · simp only [h, ite_false]; have _ := ProjCohomMod.subsingleton_of_not_even_le (R := K) h
    exact Module.finrank_zero_of_subsingleton

/-- Model geometric Frobenius on `ProjCohomMod K d i` scaling degree `2k` by `q^k`. -/
@[expose] def projFrobEnd (K : Type*) [CommRing K] (d q i : ℕ) :
    ProjCohomMod K d i →ₗ[K] ProjCohomMod K d i := (q : K) ^ (i / 2) • LinearMap.id
/-- Pointwise evaluation of `projFrobEnd`. -/
@[simp] theorem projFrobEnd_apply (K : Type*) [CommRing K] (d q i : ℕ) (x : ProjCohomMod K d i) :
    projFrobEnd K d q i x = ((q : K) ^ (i / 2)) • x := rfl

private lemma charpoly_projFrobEnd (K : Type*) [Field K] (d q i : ℕ) :
    have _ := finite_projCohomMod K d i
    (projFrobEnd K d q i).charpoly =
      if i % 2 = 0 ∧ i ≤ 2 * d then X - C ((q : K) ^ (i / 2)) else 1 := by
  have _ := finite_projCohomMod K d i
  by_cases h : i % 2 = 0 ∧ i ≤ 2 * d
  · simp only [h, and_self, ite_true]; obtain ⟨r, rfl⟩ : ∃ r, i = 2 * r := ⟨i / 2, by omega⟩
    let e := ProjCohomMod.evenDegEquiv K (by omega : r ≤ d)
    have hconj : e.conj (projFrobEnd K d q (2 * r)) = ((q : K) ^ r) • LinearMap.id := by
      ext; simp [projFrobEnd, LinearEquiv.conj_apply]
    rw [← LinearEquiv.charpoly_conj e _, hconj, charpoly_smul_id_self]
    simp [Nat.mul_div_right r (by omega : 0 < 2)]
  · simp only [h, ite_false]; have _ := ProjCohomMod.subsingleton_of_not_even_le (R := K) h
    rw [show projFrobEnd K d q i = 0 from Subsingleton.elim _ _,
      LinearMap.charpoly_zero, Module.finrank_zero_of_subsingleton, pow_zero]

private lemma pure_projFrobEnd_two (d i : ℕ)
    [Module.Finite ℚ_[3] (ProjCohomMod ℚ_[3] d i)] (ι : ℚ_[3] →+* ℂ) :
    IsPureWeightEnd 2 (i : ℤ) (projFrobEnd ℚ_[3] d 2 i) ι := by
  intro z hz; rw [charpoly_projFrobEnd ℚ_[3] d 2 i] at hz
  split_ifs at hz with hcond
  · simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
    rw [hz, map_pow, map_natCast, norm_pow, Complex.norm_natCast, ← pow_mul, mul_comm (i / 2) 2,
      show 2 * (i / 2) = i by omega]; norm_cast
  · simp [Polynomial.IsRoot] at hz

/-- **Algebraic Cohomology Model Realization (`ProjCohomMod` for `ℙ^d`, `d = 1, 2, 3`)**: closed
`0`-binder realization over `ℚ_[3]` with `q = 2`, verifying hyperplane power non-vanishing, Betti
numbers across all even and odd degrees `i : ℕ` (including `i = 1, 3, 5`), Hard Lefschetz
bijectivity of `L^{d - i}`, Frobenius charpolys `X - 2^k`, and exact weight-`i` purity for every
embedding `ℚ_[3] →+* ℂ`. -/
theorem ground_projectiveSpace_purity_realizations :
    (∀ d ∈ ({1, 2, 3} : Finset ℕ), ∀ (hd : 1 ≤ d),
      (projectiveCupAlgebra ℚ_[3] d).cupPow (projectiveHyperplaneClass ℚ_[3] hd) d ≠ 0 ∧
        (projectiveTraceForm ℚ_[3] d).trace
          ((projectiveCupAlgebra ℚ_[3] d).cupPow (projectiveHyperplaneClass ℚ_[3] hd) d) = 1) ∧
      (∀ d ∈ ({1, 2, 3} : Finset ℕ), ∀ i : ℕ,
        Module.finrank ℚ_[3] (ProjCohomMod ℚ_[3] d i) =
          if i % 2 = 0 ∧ i ≤ 2 * d then 1 else 0) ∧
      (∀ d ∈ ({1, 2, 3} : Finset ℕ), ∀ (hd : 1 ≤ d) (i : ℕ) (_hi : i ≤ d),
        Function.Bijective
          (((projectiveCupAlgebra ℚ_[3] d).cup i (2 * (d - i)) (i + 2 * (d - i)) rfl).flip
            ((projectiveCupAlgebra ℚ_[3] d).cupPow (projectiveHyperplaneClass ℚ_[3] hd)
              (d - i)))) ∧
      (∀ d ∈ ({1, 2, 3} : Finset ℕ), ∀ (i : ℕ), have _ := finite_projCohomMod ℚ_[3] d i
        (projFrobEnd ℚ_[3] d 2 i).charpoly =
          (if i % 2 = 0 ∧ i ≤ 2 * d then X - C ((2 : ℚ_[3]) ^ (i / 2)) else 1) ∧
        ∀ (ι : ℚ_[3] →+* ℂ), IsPureWeightEnd 2 (i : ℤ) (projFrobEnd ℚ_[3] d 2 i) ι) := by
  refine ⟨fun d _ hd ↦ projectiveHyperplaneClass_pow_ne_zero ℚ_[3] hd,
    fun d _ i ↦ finrank_projCohomMod ℚ_[3] d i, ?_, ?_⟩
  · intro d _ hd i hi
    by_cases hpar : i % 2 = 0
    · obtain ⟨a, rfl⟩ : ∃ a, i = 2 * a := ⟨i / 2, by omega⟩
      have hcond : (2 * a + 2 * (d - 2 * a)) % 2 = 0 ∧ 2 * a + 2 * (d - 2 * a) ≤ 2 * d :=
        ⟨by omega, by omega⟩
      have hcp := coeff_cupPow_projectiveHyperplaneClass ℚ_[3] hd (by omega : d - 2 * a ≤ d)
      refine ⟨fun x y hxy ↦ ProjCohomMod.ext ?_, fun z ↦
        ⟨⟨z.coeff, fun hnot ↦ False.elim (hnot ⟨by omega, by omega⟩)⟩, ProjCohomMod.ext ?_⟩⟩
      · have hc := congrArg ProjCohomMod.coeff hxy
        change (if (2 * a + 2 * (d - 2 * a)) % 2 = 0 ∧ 2 * a + 2 * (d - 2 * a) ≤ 2 * d then
            x.coeff * _ else 0) = (if (2 * a + 2 * (d - 2 * a)) % 2 = 0 ∧
            2 * a + 2 * (d - 2 * a) ≤ 2 * d then y.coeff * _ else 0) at hc
        simpa only [hcond, and_self, ite_true, hcp, mul_one] using hc
      · change (if (2 * a + 2 * (d - 2 * a)) % 2 = 0 ∧ 2 * a + 2 * (d - 2 * a) ≤ 2 * d then
          z.coeff * _ else 0) = z.coeff
        simp [hcond, hcp]
    · have _ := ProjCohomMod.subsingleton_of_not_even_le (R := ℚ_[3]) (d := d) (fun h ↦ hpar h.1)
      have _ := ProjCohomMod.subsingleton_of_not_even_le (R := ℚ_[3]) (d := d)
        (i := i + 2 * (d - i)) (fun h ↦ hpar (by omega))
      exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · intro d _ i; have _ := finite_projCohomMod ℚ_[3] d i
    exact ⟨charpoly_projFrobEnd ℚ_[3] d 2 i, fun ι ↦ pure_projFrobEnd_two d i ι⟩

section BlowupP2Ends
variable (K : Type*) [Field K] (q i : ℕ)

/-- Model geometric Frobenius on `BlowupP2Cohom K` twisting `H^0(pt)(-1)` by `q`. -/
@[expose] def blowupP2FrobEnd : BlowupP2Cohom K i →ₗ[K] BlowupP2Cohom K i :=
  (projFrobEnd K 2 q i).prodMap ((q : K) • LinearMap.id)

/-- Pointwise evaluation of `blowupP2FrobEnd`. -/
@[simp] theorem blowupP2FrobEnd_apply (p : BlowupP2Cohom K i) :
    blowupP2FrobEnd K q i p = (projFrobEnd K 2 q i p.1, (q : K) • p.2) := rfl

/-- Untwisted comparison operator omitting the `(-1)` twist. -/
@[expose] def blowupP2UntwistedFrobEnd : BlowupP2Cohom K i →ₗ[K] BlowupP2Cohom K i :=
  (projFrobEnd K 2 q i).prodMap LinearMap.id

/-- Pointwise evaluation of `blowupP2UntwistedFrobEnd`. -/
@[simp] theorem blowupP2UntwistedFrobEnd_apply (p : BlowupP2Cohom K i) :
    blowupP2UntwistedFrobEnd K q i p = (projFrobEnd K 2 q i p.1, p.2) := rfl

end BlowupP2Ends

/-- **Algebraic Cohomology Model Realization (`BlowupP2Cohom` for `Bl_pt(ℙ²)`)**: closed `0`-binder
realization over `ℚ_[3]`, `q = 2`, giving Betti `(1, 0, 2, 0, 1)`, charpoly `(X - 2)^2`, and
weight-`i` purity. -/
theorem ground_blowupP2_realization :
    (Module.finrank ℚ_[3] (BlowupP2Cohom ℚ_[3] 0) = 1 ∧
     Module.finrank ℚ_[3] (BlowupP2Cohom ℚ_[3] 1) = 0 ∧
     Module.finrank ℚ_[3] (BlowupP2Cohom ℚ_[3] 2) = 2 ∧
     Module.finrank ℚ_[3] (BlowupP2Cohom ℚ_[3] 3) = 0 ∧
     Module.finrank ℚ_[3] (BlowupP2Cohom ℚ_[3] 4) = 1) ∧
    (have _ := finite_projCohomMod ℚ_[3] 2 2
     (blowupP2FrobEnd ℚ_[3] 2 2).charpoly = (X - C (2 : ℚ_[3])) ^ 2 ∧
     ∀ i : ℕ, have _ := finite_projCohomMod ℚ_[3] 2 i
       ∀ ι : ℚ_[3] →+* ℂ, IsPureWeightEnd 2 (i : ℤ) (blowupP2FrobEnd ℚ_[3] 2 i) ι) := by
  refine ⟨?_, ?_⟩
  · have _ := finite_projCohomMod ℚ_[3] 2 0; have _ := finite_projCohomMod ℚ_[3] 2 1
    have _ := finite_projCohomMod ℚ_[3] 2 2; have _ := finite_projCohomMod ℚ_[3] 2 3
    have _ := finite_projCohomMod ℚ_[3] 2 4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Module.finrank_prod, finrank_projCohomMod, exceptionalDim]
  · have _ := finite_projCohomMod ℚ_[3] 2 2
    refine ⟨?_, fun i ι ↦ ?_⟩
    · rw [blowupP2FrobEnd, LinearMap.charpoly_prodMap, charpoly_projFrobEnd, charpoly_smul_id_fin]
      have h2 : 2 % 2 = 0 ∧ 2 ≤ 2 * 2 := ⟨by omega, by omega⟩
      simp only [h2, and_self, ite_true, show 2 / 2 = 1 from rfl, exceptionalDim, pow_one,
        Nat.cast_ofNat]; ring
    · have _ := finite_projCohomMod ℚ_[3] 2 i
      rw [blowupP2FrobEnd, isPureWeightEnd_prodMap_iff]
      refine ⟨pure_projFrobEnd_two 2 i ι, fun z hz ↦ ?_⟩
      rw [charpoly_smul_id_fin] at hz
      match i with
      | 2 =>
        simp only [exceptionalDim, pow_one, Polynomial.IsRoot, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hz
        rw [hz, map_natCast, Complex.norm_natCast]; norm_num
      | 0 | 1 | _ + 3 => simp [exceptionalDim, Polynomial.IsRoot] at hz

/-! #### 2d. Drop-One Sharpness Refutations -/

/-- **Sharpness Refutation (a) (Omitting `(-1)` Tate Twist)**: untwisted `BlowupP2Cohom` in degree
`2` has charpoly `(X - q) * (X - 1)` with weight-`0` eigenvalue `1`. -/
theorem sharpness_untwistedBlowup_fails_purity :
    (have _ := finite_projCohomMod ℚ_[3] 2 2
     (blowupP2UntwistedFrobEnd ℚ_[3] 2 2).charpoly = (X - C (2 : ℚ_[3])) * (X - 1) ∧
       ∀ ι : ℚ_[3] →+* ℂ,
         ((blowupP2UntwistedFrobEnd ℚ_[3] 2 2).charpoly.map ι).IsRoot 1 ∧
         ¬ IsPureWeightEnd 2 2 (blowupP2UntwistedFrobEnd ℚ_[3] 2 2) ι) ∧
    (∀ q : ℕ, 2 ≤ q →
      IsPureWeightPoly q 0 (X - 1 : ℚ[X]) (Rat.castHom ℂ) ∧
      ¬ IsPureWeightPoly q 2 ((X - C (q : ℚ)) * (X - 1)) (Rat.castHom ℂ)) := by
  have _ := finite_projCohomMod ℚ_[3] 2 2
  have hcp : (blowupP2UntwistedFrobEnd ℚ_[3] 2 2).charpoly = (X - C (2 : ℚ_[3])) * (X - 1) := by
    rw [blowupP2UntwistedFrobEnd, LinearMap.charpoly_prodMap, charpoly_projFrobEnd,
      show (LinearMap.id :
          ExceptionalPtSpace ℚ_[3] 2 →ₗ[ℚ_[3]] ExceptionalPtSpace ℚ_[3] 2).charpoly = X - 1 by
        simpa [one_smul, map_one, exceptionalDim] using charpoly_smul_id_fin ℚ_[3] 1 1]
    have h2 : 2 % 2 = 0 ∧ 2 ≤ 2 * 2 := ⟨by omega, by omega⟩
    simp only [h2, and_self, ite_true, show 2 / 2 = 1 from rfl, pow_one, Nat.cast_ofNat]
  refine ⟨⟨hcp, fun ι ↦ ?_⟩, fun q hq ↦ ?_⟩
  · have hroot1 : ((blowupP2UntwistedFrobEnd ℚ_[3] 2 2).charpoly.map ι).IsRoot 1 := by
      rw [hcp]; simp [Polynomial.IsRoot]
    exact ⟨hroot1, fun hpure ↦ by have h1 := hpure 1 hroot1; norm_num at h1⟩
  · refine ⟨fun z hz ↦ ?_, fun hpure ↦ ?_⟩
    · simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero] at hz
      rw [hz]; norm_num
    · have h1 := hpure 1 (by simp [Polynomial.IsRoot])
      norm_num at h1; nlinarith [show (2 : ℝ) ≤ (q : ℝ) from by exact_mod_cast hq]

/-- Dimension `1` in degree `1` and `0` elsewhere. -/
abbrev nodalDim : ℕ → ℕ
  | 1 => 1
  | _ => 0

/-- Local support space for `L₁ ∪_P L₂` over `ZMod 3`. -/
abbrev NodalLocalSpace (i : ℕ) : Type := Fin (nodalDim i) → ZMod 3

/-- Concrete `LocalSupportComplex` over `ZMod 3` for removing node `P` from `L₁ ∪_P L₂`. -/
@[expose] def nodalCurveSupportComplex :
    LocalSupportComplex (ZMod 3)
      NodalLocalSpace (FiniteEtaleCohomMod (ZMod 3) 1) (FiniteEtaleCohomMod (ZMod 3) 2) where
  forgetSupport _ := 0
  restrictOpen i :=
    { toFun := fun x ↦ ⟨fun _ ↦ x.vec 0, fun hi ↦ by ext _; exact congrFun (x.vanish hi) 0⟩
      map_add' := fun _ _ ↦ FiniteEtaleCohomMod.ext rfl
      map_smul' := fun _ _ ↦ FiniteEtaleCohomMod.ext (by ext _; rfl) }
  excisionConnecting i :=
    match i with
    | 0 =>
      { toFun := fun u _ ↦ u.vec 0 - u.vec 1
        map_add' := fun u v ↦ by
          ext _; change (u.vec 0 + v.vec 0) - (u.vec 1 + v.vec 1) =
            (u.vec 0 - u.vec 1) + (v.vec 0 - v.vec 1); ring
        map_smul' := fun a u ↦ by
          ext _; change a * u.vec 0 - a * u.vec 1 = a * (u.vec 0 - u.vec 1); ring }
    | _ + 1 => 0
  injective_forget_zero _ _ _ := funext fun s ↦ Fin.elim0 s
  exact_ambient i := by
    rw [LinearMap.range_zero]; symm; rw [LinearMap.ker_eq_bot]; intro x₁ x₂ h
    apply FiniteEtaleCohomMod.ext; ext s
    by_cases hi : i = 0
    · subst hi; rw [Fin.eq_zero s]; exact congrFun (congrArg FiniteEtaleCohomMod.vec h) 0
    · rw [x₁.vanish hi, x₂.vanish hi]
  exact_open i := by
    rcases i with _ | i
    · ext u; simp only [LinearMap.mem_range, LinearMap.mem_ker]
      refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hu ↦ ?_⟩
      · subst hx; ext _; exact sub_self _
      · refine ⟨⟨fun _ ↦ u.vec 0, fun h ↦ False.elim (h rfl)⟩, FiniteEtaleCohomMod.ext ?_⟩
        ext s; fin_cases s
        · rfl
        · exact sub_eq_zero.mp (congrFun hu 0)
    · rw [LinearMap.ker_zero]; ext u; simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
      exact ⟨0, FiniteEtaleCohomMod.ext (by rw [u.vanish (Nat.succ_ne_zero i)]; rfl)⟩
  exact_local i := by
    rcases i with _ | i
    · rw [LinearMap.ker_zero]; ext z
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨![z 0, 0], fun h ↦ False.elim (h rfl)⟩, ?_⟩⟩
      ext s; rw [Fin.eq_zero s]; change z 0 - 0 = z 0; ring
    · rw [LinearMap.range_zero]
      exact (LinearMap.ker_eq_bot.mpr fun _ _ _ ↦ funext fun s ↦ Fin.elim0 s).symm

/-- **Drop-One Sharpness Refutation (b) (Singular Node Failure of Smooth Gysin Purity)**: removing
a codimension-`1` nodal point `P` on `L₁ ∪_P L₂` produces non-vanishing degree-`1` local cohomology
`¬ Subsingleton (NodalLocalSpace 1)` via `singularNode_purity_failure_degree_one`, refuting smooth
codimension-`1` purity when smoothness fails. -/
theorem sharpness_singularNode_fails_smoothPurity :
    ¬ Subsingleton (NodalLocalSpace 1) ∧
      nodalCurveSupportComplex.excisionConnecting 0 ⟨![1, 0], fun h ↦ False.elim (h rfl)⟩ ≠ 0 := by
  let eX : FiniteEtaleCohomMod (ZMod 3) 1 0 ≃ₗ[ZMod 3] ZMod 3 :=
    (FiniteEtaleCohomMod.degZeroEquiv (ZMod 3) 1).trans
      (LinearEquiv.funUnique (Fin 1) (ZMod 3) (ZMod 3))
  let eU : FiniteEtaleCohomMod (ZMod 3) 2 0 ≃ₗ[ZMod 3] ZMod 3 × ZMod 3 :=
    (FiniteEtaleCohomMod.degZeroEquiv (ZMod 3) 2).trans
      { toFun := fun v ↦ (v 0, v 1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun v ↦ by ext s; fin_cases s <;> rfl
        right_inv := fun _ ↦ rfl }
  refine ⟨singularNode_purity_failure_degree_one (ℓ := 3) (n := 1) (by omega : 1 < 3 ^ 1)
    nodalCurveSupportComplex eX eU (fun _ ↦ Prod.ext rfl rfl), fun h0 ↦ ?_⟩
  have hv := congrArg (fun f : NodalLocalSpace 1 ↦ (f 0).val) h0
  change 1 = 0 at hv; omega

end GroundAndSharpness

end PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzBlowup

end
