/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.CuspidalModulus
public import PaperLib.NumberTheory.Automorphic.GodementJacquetZeta.MellinContinuation
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicMatrixPoisson
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicModulusQuotient
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicSiegelDecay
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.SmoothCuspForm

import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicHaarUnimodular

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice

/-!
# Adelic Godement–Jacquet Matrix Theta Majorants and Contragredient Cuspidal Decay

For a number field $F$, matrix rank $n \ge 1$, unitary cuspidal automorphic representation
$(\omega, \pi)$ of $\mathrm{GL}_n(\mathbb{A}_F)$, smoothed cusp form $F_0 = F_{\psi, K_f}(v)$, and
matrix Schwartz–Bruhat function $\Phi \in \mathcal{S}(M_n(\mathbb{A}_F))$, this module proves:
1. `adelicMatTranspose` and `adelicMatFourier_eq_vecFourier_transpose` ($X \mapsto X^{\mathsf{T}}$).
2. `IsCuspidalDecayProfile` and `isCuspidalDecayProfile_smoothCuspForm` for $F_0$ and
   $F_0 \circ \widetilde{(\cdot)}$ via order-reversing permutation conjugation in
   $\mathrm{GL}_n(F)$.
3. Siegel-domain matrix lattice majorants `exists_matTheta_mahler_bounds` and
   `exists_leftMat_mahler_bound` at `godementConvAbscissa F n`.

## Main declarations

- `AutomorphicForm.RankinSelberg.CuspidalStandardL.godementConvAbscissa`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.adelicMatTranspose`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.IsCuspidalDecayProfile`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.isCuspidalDecayProfile_smoothCuspForm`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_matTheta_mahler_bounds`
- `AutomorphicForm.RankinSelberg.CuspidalStandardL.exists_leftMat_mahler_bound`

## Source correspondence

Godement–Jacquet (1972), §11–§13: rapid Mahler-height decay of smoothed cusp forms and their
contragredients together with adelic matrix lattice theta majorants.

## Source clarifications

None.
-/

public noncomputable section

open AutomorphicForm
open PaperLib.AutomorphicForm hiding
  glOfAdicCompletion_val_apply glOfAdicCompletion_val_snd_of_ne
  glOfCompletion_val_apply glOfCompletion_val_fst_of_ne

open Complex Filter Function IsDedekindDomain Matrix MeasureTheory Measure Module NumberField
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding Set
open TauCeti TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding Topology
open PaperLib.GodementJacquet.MellinContinuation PaperLib.GodementJacquet.StandardL
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal NumberField NumberField.AdeleRing
open scoped NumberField.AdelicTheta.Global Pointwise RealInnerProductSpace SchwartzMap
open scoped nonZeroDivisors

namespace PaperLib

open AutomorphicForm.RankinSelberg

namespace AutomorphicForm.RankinSelberg.CuspidalStandardL

/-- Classical `Fintype` instance on real infinite places of `F`. -/
noncomputable local instance instFintypeIsRealGTD {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical `Fintype` instance on complex infinite places of `F`. -/
noncomputable local instance instFintypeIsComplexGTD {F : Type*} [Field F] [NumberField F] :
    Fintype {w : InfinitePlace F // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Classical decidable equality on infinite places of `F`. -/
noncomputable local instance instDecidableEqInfPlaceGTD {F : Type*} [Field F] :
    DecidableEq (InfinitePlace F) := Classical.typeDecidableEq _

/-- Second-countable topology on `ℂ` via `ℝ × ℝ`. -/
noncomputable local instance instSecondCountableComplexGTD : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

/-- Second-countable topology on `euclidean.mixedSpace F`. -/
noncomputable local instance instSecondCountableMixedGTD {F : Type*} [Field F] [NumberField F] :
    SecondCountableTopology (euclidean.mixedSpace F) :=
  (euclidean.toMixed F).toHomeomorph.secondCountableTopology

/-- Borel space structure on `euclidean.mixedSpace F`. -/
noncomputable local instance instBorelSpaceMixedGTD {F : Type*} [Field F] [NumberField F] :
    BorelSpace (euclidean.mixedSpace F) := inferInstance

/-- Canonical real convergence abscissa `dim_ℝ M_n(F_∞) + 1` for global adelic Godement–Jacquet
matrix zeta integrals over `GL_n(𝔸_F)`. -/
@[expose] def godementConvAbscissa (F : Type*) [Field F] (n : ℕ) : ℝ :=
  ((Module.finrank ℝ (Fin (n * n) → mixedSpace F) + 1 : ℕ) : ℝ)

/-! ### 1. Adelic Matrix Transpose Action and Trace-Fourier Bridge -/

section TransposeAction

/-- Matrix transpose action `X ↦ Φ (matToVec Xᵀ)` on `AdelicVecSchwartz F (n * n)`. -/
def adelicMatTranspose {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicVecSchwartz F (n * n)) : AdelicVecSchwartz F (n * n) :=
  Φ.mulVecAction (transposePermGL (AdeleRing (𝓞 F) F) n)

/-- Pointwise evaluation of `adelicMatTranspose Φ` on `matToVec X`. -/
@[simp]
theorem adelicMatTranspose_apply {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Φ : AdelicVecSchwartz F (n * n)) (X : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicMatTranspose Φ (matToVec X) = Φ (matToVec X.transpose) := by
  rw [adelicMatTranspose, AdelicVecSchwartz.mulVecAction_apply, vecMul_transposePermGL,
    vecToMat_matToVec]

/-- Identification of the matrix trace-Fourier transform `adelicMatFourier` with the vector
dot-product Fourier transform `adelicVecFourier` evaluated at the transposed matrix. -/
theorem adelicMatFourier_eq_vecFourier_transpose {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (Φ : AdelicVecSchwartz F (n * n)) (Y : Matrix (Fin n) (Fin n) (AdeleRing (𝓞 F) F)) :
    adelicMatFourier Φ (matToVec Y) = adelicVecFourier Φ (matToVec Y.transpose) := by
  rw [adelicMatFourier_apply, adelicVecFourier_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine congrArg (· * Φ x) (congrArg (adelicChar F) (congrArg Neg.neg ?_))
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).symm
  change (∑ j : Fin n, x (finProdFinEquiv (i, j)) *
      matToVec Y.transpose (finProdFinEquiv (i, j))) = (vecToMat x * Y) i i
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [matToVec_apply, finProdFinEquiv.symm_apply_apply, Matrix.transpose_apply, vecToMat_apply]

end TransposeAction

/-! ### 2. Contragredient Cuspidality and Uniform Radial Mahler-Height Decay -/

section ContragredientCuspidalProfile

private def revPermGL_gtd (R : Type*) [CommRing R] (n : ℕ) : GL (Fin n) R :=
  let P : Matrix (Fin n) (Fin n) R := Matrix.of fun i j ↦ if i.rev = j then 1 else 0
  have hPP : P * P = 1 := Matrix.ext fun i j ↦ by
    change (∑ k : Fin n, (if i.rev = k then (1 : R) else 0) *
      (if k.rev = j then 1 else 0)) = (1 : Matrix (Fin n) (Fin n) R) i j
    rw [Finset.sum_eq_single i.rev]
    · rw [ite_eq_left rfl, one_mul, Fin.rev_rev]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro k _ hk; rw [ite_eq_right (Ne.symm hk), zero_mul]
    · exact fun habs ↦ (habs (Finset.mem_univ _)).elim
  { val := P, inv := P, val_inv := hPP, inv_val := hPP }

private def flipBlockEquiv_gtd {n r : ℕ} (hrn : r < n) :
    Fin (n - r) × Fin (n - (n - r)) ≃ Fin r × Fin (n - r) where
  toFun p := (⟨r - 1 - p.2.1, by have := p.2.2; omega⟩,
    ⟨(n - r) - 1 - p.1.1, by have := p.1.2; omega⟩)
  invFun q := (⟨(n - r) - 1 - q.2.1, by have := q.2.2; omega⟩,
    ⟨r - 1 - q.1.1, by have := q.1.2; omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp only; have := p.1.2; omega))
    (Fin.ext (by dsimp only; have := p.2.2; omega))
  right_inv q := Prod.ext (Fin.ext (by dsimp only; have := q.1.2; omega))
    (Fin.ext (by dsimp only; have := q.2.2; omega))

private lemma revPermGL_conj_contragredient_twoBlock_gtd {n r : ℕ} (hrn : r < n)
    {A : Type*} [CommRing A] (X : Fin r × Fin (n - r) → A) :
    revPermGL_gtd A n * contragredientGL (twoBlockUnipotentGL hrn.le X) * revPermGL_gtd A n =
      twoBlockUnipotentGL (Nat.sub_le n r) (fun p ↦ -X (flipBlockEquiv_gtd hrn p)) := by
  apply Units.ext
  refine Matrix.ext fun i j ↦ ?_
  let M := (contragredientGL (twoBlockUnipotentGL hrn.le X)).val
  have hconj : (revPermGL_gtd A n * contragredientGL (twoBlockUnipotentGL hrn.le X) *
      revPermGL_gtd A n).val i j = M i.rev j.rev := by
    change (∑ a : Fin n, (∑ b : Fin n, (if i.rev = b then (1 : A) else 0) * M b a) *
      (if a.rev = j then 1 else 0)) = M i.rev j.rev
    rw [Finset.sum_eq_single j.rev]
    · rw [Fin.rev_rev, ite_eq_left rfl, mul_one, Finset.sum_eq_single i.rev]
      · rw [ite_eq_left rfl, one_mul]
      · intro b _ hb; rw [ite_eq_right (Ne.symm hb), zero_mul]
      · exact fun habs ↦ (habs (Finset.mem_univ _)).elim
    · intro a _ ha
      have hne : a.rev ≠ j := fun h ↦ ha (by rw [← h, Fin.rev_rev])
      rw [ite_eq_right hne, mul_zero]
    · exact fun habs ↦ (habs (Finset.mem_univ _)).elim
  rw [hconj]; dsimp only [M]
  rw [coe_contragredientGL, Matrix.transpose_apply, twoBlockUnipotentGL_inv_apply,
    twoBlockUnipotentGL_val_apply]
  have heq_rev : (j.rev = i.rev) ↔ (i = j) :=
    ⟨fun h ↦ Fin.rev_injective h.symm, fun h ↦ h ▸ rfl⟩
  have hcond1 : ((j.rev).1 < r) ↔ (n - r ≤ j.1) := by rw [Fin.val_rev]; have := j.2; omega
  have hcond2 : (r ≤ (i.rev).1) ↔ (i.1 < n - r) := by rw [Fin.val_rev]; have := i.2; omega
  by_cases hi : i.1 < n - r
  · have hir : r ≤ (i.rev).1 := hcond2.mpr hi
    by_cases hj : n - r ≤ j.1
    · have hjr : (j.rev).1 < r := hcond1.mpr hj
      have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
      rw [ite_eq_right (mt heq_rev.mp hij), ite_eq_right hij, dite_eq_left hjr, dite_eq_left hir,
        dite_eq_left hi, dite_eq_left hj, zero_sub, zero_add]
      congr 1; apply congrArg X
      exact Prod.ext
        (Fin.ext (by
          change (j.rev).1 = r - 1 - (j.1 - (n - r)); rw [Fin.val_rev]; have := j.2; omega))
        (Fin.ext (by
          change (i.rev).1 - r = (n - r) - 1 - i.1; rw [Fin.val_rev]; have := i.2; omega))
    · rw [dite_eq_right (mt hcond1.mp hj), dite_eq_left hi, dite_eq_right hj, sub_zero, add_zero]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right (mt heq_rev.mp hij), ite_eq_right hij]
  · have hir : ¬ (r ≤ (i.rev).1) := mt hcond2.mp hi
    rw [dite_eq_right hi, add_zero]
    by_cases hjr : (j.rev).1 < r <;> [rw [dite_eq_left hjr, dite_eq_right hir, sub_zero];
      rw [dite_eq_right hjr, sub_zero]] <;>
    (by_cases hij : i = j; · { subst hij; simp };
      · rw [ite_eq_right (mt heq_rev.mp hij), ite_eq_right hij])

/-- Analytical cuspidal-and-rapid-decay profile for a continuous function
`φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ`: left `GL_n(F)`-invariance, vanishing of all proper
two-block unipotent periods, and uniform rapid Mahler-height decay along `adelicRadialSection`. -/
@[expose] def IsCuspidalDecayProfile {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ) : Prop :=
  Continuous φ ∧
  (∀ (γ : GL (Fin n) F) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
    φ (rationalGLHom (𝓞 F) F n γ * g) = φ g) ∧
  (∀ (r : ℕ) (_hr1 : 1 ≤ r) (hrn : r < n) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
    let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    ∃ Ψ : (Fin r × Fin (n - r) → AdelicAddQuotient F) → ℂ,
      (∀ X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F,
        Ψ (fun p ↦ QuotientAddGroup.mk (X p)) = φ (twoBlockUnipotentGL hrn.le X * g)) ∧
      Continuous Ψ ∧
      (∫ q, Ψ q ∂Measure.pi (fun _ ↦ adelicAddQuotientProbMeasure F)) = 0) ∧
  (∀ N : ℕ, ∃ C_N : ℝ, 0 < C_N ∧ ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n),
    ‖φ (adelicRadialSection F n x * g₁.1)‖ ≤ C_N * (((mahlerHeight g₁.1) ^ N)⁻¹))

private lemma exists_descended_twoBlock_gtd {F : Type*} [Field F] [NumberField F] {n r : ℕ}
    (hrn : r < n) {φ : GL (Fin n) (AdeleRing (𝓞 F) F) → ℂ} (hφ_cont : Continuous φ)
    (hφ_rat : ∀ (γ : GL (Fin n) F) g, φ (rationalGLHom (𝓞 F) F n γ * g) = φ g)
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    ∃ Ψ : (Fin r × Fin (n - r) → AdelicAddQuotient F) → ℂ,
      (∀ X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F,
        Ψ (fun p ↦ QuotientAddGroup.mk (X p)) = φ (twoBlockUnipotentGL hrn.le X * g₀)) ∧
      Continuous Ψ ∧
      (∀ q : Fin r × Fin (n - r) → AdelicAddQuotient F,
        Ψ q = φ (twoBlockUnipotentGL hrn.le (fun p ↦ Quotient.out (q p)) * g₀)) := by
  have hall_rat : ∀ X₁ X₂ : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F,
      (∀ p, QuotientAddGroup.leftRel (AdeleRing.principalSubgroup (𝓞 F) F) (X₁ p) (X₂ p)) →
      φ (twoBlockUnipotentGL hrn.le X₁ * g₀) = φ (twoBlockUnipotentGL hrn.le X₂ * g₀) := by
    intro X₁ X₂ hrel
    have hex_q : ∀ p, ∃ q_p : F, X₂ p = algebraMap F (AdeleRing (𝓞 F) F) q_p + X₁ p := fun p ↦ by
      obtain ⟨q_p, hq_p⟩ := QuotientAddGroup.leftRel_apply.mp (hrel p)
      exact ⟨q_p, by
        calc X₂ p = (-X₁ p + X₂ p) + X₁ p := by abel
          _ = algebraMap F (AdeleRing (𝓞 F) F) q_p + X₁ p := by rw [← hq_p]⟩
    choose q_vec hq_vec using hex_q
    have hX₂ : X₂ = (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (q_vec p)) + X₁ := funext hq_vec
    have hrat_v : twoBlockUnipotentGL hrn.le (fun p ↦ algebraMap F (AdeleRing (𝓞 F) F) (q_vec p)) =
        rationalGLHom (𝓞 F) F n (twoBlockUnipotentGL hrn.le q_vec) := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [twoBlockUnipotentGL_val_apply, rationalGLHom_val_apply, twoBlockUnipotentGL_val_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i.1 < r <;> [simp [hi, show ¬ (r ≤ i.1) by omega]; simp [hi]]
      · simp only [hij, ↓reduceIte, zero_add]
        by_cases hi : i.1 < r
        · by_cases hj : r ≤ j.1 <;> simp [hi, hj]
        · simp [hi]
    rw [hX₂, twoBlockUnipotentGL_add, mul_assoc, hrat_v, hφ_rat]
  let Ψ : (Fin r × Fin (n - r) → AdelicAddQuotient F) → ℂ := fun q ↦
    φ (twoBlockUnipotentGL hrn.le (fun p ↦ Quotient.out (q p)) * g₀)
  have hΨ_mk : ∀ X, Ψ (fun p ↦ QuotientAddGroup.mk (X p)) =
      φ (twoBlockUnipotentGL hrn.le X * g₀) := fun X ↦
    hall_rat _ X fun p ↦ QuotientAddGroup.leftRel_apply.mpr
      (QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (QuotientAddGroup.mk (X p))))
  have hq_pi : Topology.IsQuotientMap
      (fun (X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F) p ↦
        (QuotientAddGroup.mk (X p) : AdelicAddQuotient F)) := by
    have hopen_mk : IsOpenMap (QuotientAddGroup.mk : AdeleRing (𝓞 F) F → AdelicAddQuotient F) :=
      QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
    refine IsOpenMap.isQuotientMap ?_
      (continuous_pi fun p ↦ continuous_quot_mk.comp (continuous_apply p))
      (fun q ↦ ⟨fun p ↦ Quotient.out (q p), funext fun p ↦ QuotientAddGroup.out_eq' (q p)⟩)
    intro U hU
    rw [isOpen_pi_iff] at hU ⊢
    intro q ⟨X, hXU, hXq⟩; subst hXq
    obtain ⟨J, V_p, hVp_op, hbox⟩ := hU X hXU
    refine ⟨J, fun p ↦ QuotientAddGroup.mk '' V_p p,
      fun p hp ↦ ⟨hopen_mk _ (hVp_op p hp).1, ⟨X p, (hVp_op p hp).2, rfl⟩⟩, fun q' hq' ↦ ?_⟩
    have hex_y : ∀ p, ∃ y_p : AdeleRing (𝓞 F) F,
        (p ∈ J → y_p ∈ V_p p) ∧ (QuotientAddGroup.mk y_p : AdelicAddQuotient F) = q' p := fun p ↦ by
      by_cases hp : p ∈ J
      · obtain ⟨y_p, hy_p, hy_eq⟩ := hq' p hp; exact ⟨y_p, fun _ ↦ hy_p, hy_eq⟩
      · exact ⟨Quotient.out (q' p), fun h ↦ absurd h hp, QuotientAddGroup.out_eq' (q' p)⟩
    choose y_vec hy_in hy_mk using hex_y
    exact ⟨y_vec, hbox fun p hp ↦ hy_in p hp, funext hy_mk⟩
  have hΨ_cont : Continuous Ψ := by
    rw [hq_pi.continuous_iff]
    have hc : Ψ ∘ (fun X p ↦ (QuotientAddGroup.mk (X p) : AdelicAddQuotient F)) =
        fun X ↦ φ (twoBlockUnipotentGL hrn.le X * g₀) := funext hΨ_mk
    rw [hc]
    exact hφ_cont.comp ((continuous_twoBlockUnipotentGL hrn.le).mul continuous_const)
  exact ⟨Ψ, hΨ_mk, hΨ_cont, fun _ ↦ rfl⟩

/-- Both `smoothCuspForm ω π ψ Kf v` and its contragredient `g ↦ smoothCuspForm ω π ψ Kf v g̃`
satisfy `IsCuspidalDecayProfile` for any unitary cuspidal automorphic representation `(ω, π)`. -/
theorem isCuspidalDecayProfile_smoothCuspForm {F : Type*} [Field F] [NumberField F]
    {n : ℕ} (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (v : H) :
    IsCuspidalDecayProfile (smoothCuspForm ω π ψ Kf v) ∧
      IsCuspidalDecayProfile (fun g ↦ smoothCuspForm ω π ψ Kf v (contragredientGL g)) := by
  let F₀ := smoothCuspForm ω π ψ Kf v
  have hF₀_cont : Continuous F₀ := continuous_smoothCuspForm hπ hψ hKf v
  have hF₀_rat : ∀ (γ : GL (Fin n) F) g, F₀ (rationalGLHom (𝓞 F) F n γ * g) = F₀ g :=
    smoothCuspForm_rationalGL_mul hπ hψ hKf v
  have hrat_map : ∀ γ : GL (Fin n) F,
      rationalGLHom (𝓞 F) F n γ =
        Matrix.GeneralLinearGroup.map (algebraMap F (AdeleRing (𝓞 F) F)) γ :=
    fun γ ↦ Units.ext (Matrix.ext fun i j ↦ rationalGLHom_val_apply (𝓞 F) F n γ i j)
  have hcontra_rat_mul : ∀ (γ : GL (Fin n) F) (g' : GL (Fin n) (AdeleRing (𝓞 F) F)),
      F₀ (contragredientGL (rationalGLHom (𝓞 F) F n γ * g')) = F₀ (contragredientGL g') := by
    intro γ g'
    rw [map_mul, hrat_map γ, (contragredientGL_map (algebraMap F (AdeleRing (𝓞 F) F)) γ).symm,
      ← hrat_map (contragredientGL γ), hF₀_rat]
  have hF₀_rad_norm : ∀ (x : Set.Ioi (0 : ℝ)) (g : GL (Fin n) (AdeleRing (𝓞 F) F)),
      ‖F₀ (adelicRadialSection F n x * g)‖ = ‖F₀ g‖ := by
    intro x g
    obtain ⟨z, hz⟩ := adelicRadialSection_mem_scalarRange F hn x
    dsimp only [F₀]
    rw [← hz, smoothCuspForm_scalar_mul hπ hψ hKf v, norm_mul,
      HeckeCharacter.norm_apply_eq_rpow_shift, hπ.2.1, Real.rpow_zero, one_mul]
  have hcoe_inv_ad : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ (g⁻¹).val) :=
    Units.continuous_coe_inv
  have h_cont_contra : Continuous (contragredientGL :
      GL (Fin n) (AdeleRing (𝓞 F) F) → GL (Fin n) (AdeleRing (𝓞 F) F)) := by
    rw [Units.isEmbedding_embedProduct.continuous_iff]
    have hval : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ (contragredientGL g).val) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (continuous_apply i).comp ((continuous_apply j).comp hcoe_inv_ad)
    have hinv : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦
        MulOpposite.op ((contragredientGL g)⁻¹).val) := by
      have hf : (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ ((contragredientGL g)⁻¹).val) =
          fun g ↦ (contragredientGL g⁻¹).val := funext fun g ↦ by rw [← map_inv]
      rw [show (fun g ↦ MulOpposite.op ((contragredientGL g)⁻¹).val) =
        MulOpposite.op ∘ fun g ↦ ((contragredientGL g)⁻¹).val from rfl, hf]
      exact MulOpposite.continuous_op.comp (hval.comp continuous_inv)
    exact hval.prodMk hinv
  have h1 : IsCuspidalDecayProfile F₀ := by
    refine ⟨hF₀_cont, hF₀_rat, fun r hr1 hrn g ↦ ?_, fun N ↦ ?_⟩
    · intro
      obtain ⟨Ψ, hΨ_mk, hΨ_cont, hΨ_eq⟩ := exists_descended_twoBlock_gtd hrn hF₀_cont hF₀_rat g
      exact ⟨Ψ, hΨ_mk, hΨ_cont, by
        simp_rw [hΨ_eq]; exact integral_twoBlockUnipotent_eq_zero hr1 hrn hπ hψ hKf v g⟩
    · obtain ⟨C_N, hCN, hdec⟩ := norm_smoothCuspForm_le_mahlerHeight_inv_pow hπ hψ hKf v N
      refine ⟨C_N, hCN, fun x g₁ ↦ ?_⟩
      rw [hF₀_rad_norm]
      exact (hdec g₁.1).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hCN.le)
  refine ⟨h1, hF₀_cont.comp h_cont_contra, hcontra_rat_mul, fun r hr1 hrn g ↦ ?_, fun N ↦ ?_⟩
  · let _ : MeasurableSpace (AdelicAddQuotient F) := borel (AdelicAddQuotient F)
    have _ : BorelSpace (AdelicAddQuotient F) := ⟨rfl⟩
    have _ : SecondCountableTopology (AdelicAddQuotient F) := by
      have _ : SecondCountableTopology (AdeleRing (𝓞 F) F) := secondCountableTopology_adeleRing F
      exact QuotientAddGroup.isOpenQuotientMap_mk.secondCountableTopology
    have _ : IsProbabilityMeasure (adelicAddQuotientProbMeasure F) :=
      isProbabilityMeasure_adelicAddQuotientProbMeasure F
    have _ : Measure.IsAddHaarMeasure (adelicAddQuotientProbMeasure F) :=
      isAddHaarMeasure_adelicAddQuotientProbMeasure F
    obtain ⟨Ψ_c, hΨc_mk, hΨc_cont, _⟩ :=
      exists_descended_twoBlock_gtd hrn (hF₀_cont.comp h_cont_contra) hcontra_rat_mul g
    let s : ℕ := n - r
    have hs1 : 1 ≤ s := by omega
    have hsn : s < n := by omega
    let J_rat : GL (Fin n) F := revPermGL_gtd F n
    let J_ad : GL (Fin n) (AdeleRing (𝓞 F) F) := rationalGLHom (𝓞 F) F n J_rat
    have hJ_ad_eq : J_ad = revPermGL_gtd (AdeleRing (𝓞 F) F) n := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [rationalGLHom_val_apply]
      change algebraMap F (AdeleRing (𝓞 F) F) (if i.rev = j then 1 else 0) =
        if i.rev = j then 1 else 0
      by_cases h : i.rev = j <;> simp [h]
    have hJJ : J_ad * J_ad = 1 := by
      rw [← map_mul, show J_rat * J_rat = 1 from Units.ext J_rat.val_inv, map_one]
    obtain ⟨Ψ_s, hΨs_mk, hΨs_cont, hΨs_eq⟩ :=
      exists_descended_twoBlock_gtd hsn hF₀_cont hF₀_rat (J_ad * contragredientGL g)
    have hΨs_zero : (∫ q', Ψ_s q' ∂Measure.pi (fun _ ↦ adelicAddQuotientProbMeasure F)) = 0 := by
      simp_rw [hΨs_eq]
      exact integral_twoBlockUnipotent_eq_zero hs1 hsn hπ hψ hKf v (J_ad * contragredientGL g)
    let e_idx := (flipBlockEquiv_gtd hrn).symm
    let T_pi : (Fin r × Fin (n - r) → AdelicAddQuotient F) →
        (Fin s × Fin (n - s) → AdelicAddQuotient F) :=
      (fun a p ↦ -(a p)) ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ AdelicAddQuotient F) e_idx
    have hmp_pi : MeasurePreserving T_pi
        (Measure.pi fun _ : Fin r × Fin (n - r) ↦ adelicAddQuotientProbMeasure F)
        (Measure.pi fun _ : Fin s × Fin (n - s) ↦ adelicAddQuotientProbMeasure F) :=
      (MeasureTheory.measurePreserving_pi
        (fun _ : Fin s × Fin (n - s) ↦ adelicAddQuotientProbMeasure F)
        (fun _ : Fin s × Fin (n - s) ↦ adelicAddQuotientProbMeasure F)
        (f := fun _ (x : AdelicAddQuotient F) ↦ -x)
        fun _ ↦ Measure.measurePreserving_neg (adelicAddQuotientProbMeasure F)).comp
      (MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin s × Fin (n - s) ↦ adelicAddQuotientProbMeasure F) e_idx)
    have hrel_Ψ : ∀ q, Ψ_c q = Ψ_s (T_pi q) := fun q ↦ by
      let X : Fin r × Fin (n - r) → AdeleRing (𝓞 F) F := fun p ↦ Quotient.out (q p)
      have hq : q = fun p ↦ QuotientAddGroup.mk (X p) :=
        funext fun p ↦ (QuotientAddGroup.out_eq' (q p)).symm
      have hTq : T_pi q = fun p ↦ QuotientAddGroup.mk (-X (flipBlockEquiv_gtd hrn p)) := by
        funext p
        have hp : p = e_idx (flipBlockEquiv_gtd hrn p) :=
          ((flipBlockEquiv_gtd hrn).symm_apply_apply p).symm
        have hstep : T_pi q p = -(q (flipBlockEquiv_gtd hrn p)) := by
          dsimp only [T_pi, Function.comp_apply]
          conv_lhs => rw [hp]
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
        rw [hstep, congrFun hq, ← QuotientAddGroup.mk_neg]
      rw [hTq]; conv_lhs => rw [hq]
      rw [hΨc_mk, hΨs_mk]; dsimp only [Function.comp_apply]
      rw [map_mul, ← hF₀_rat J_rat]
      have hins : J_ad * (contragredientGL (twoBlockUnipotentGL hrn.le X) * contragredientGL g) =
          (J_ad * contragredientGL (twoBlockUnipotentGL hrn.le X) * J_ad) *
            (J_ad * contragredientGL g) := by
        calc J_ad * (contragredientGL (twoBlockUnipotentGL hrn.le X) * contragredientGL g)
            = J_ad * contragredientGL (twoBlockUnipotentGL hrn.le X) * (J_ad * J_ad) *
                contragredientGL g := by rw [hJJ, mul_one, mul_assoc]
          _ = _ := by group
      rw [hins, hJ_ad_eq, revPermGL_conj_contragredient_twoBlock_gtd hrn X, ← hJ_ad_eq]
    refine ⟨Ψ_c, hΨc_mk, hΨc_cont, ?_⟩
    simp_rw [hrel_Ψ]
    rw [← integral_map hmp_pi.measurable.aemeasurable hΨs_cont.aestronglyMeasurable,
      hmp_pi.map_eq, hΨs_zero]
  · obtain ⟨C_N, hCN, hdec⟩ := norm_smoothCuspForm_le_mahlerHeight_inv_pow hπ hψ hKf v N
    refine ⟨C_N, hCN, fun x g₁ ↦ ?_⟩
    dsimp only; rw [map_mul, contragredientGL_adelicRadialSection, hF₀_rad_norm]
    have hc_dec := hdec (contragredientGL g₁.1)
    rw [contragredientGL_apply_contragredientGL] at hc_dec
    exact hc_dec.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hCN.le)

end ContragredientCuspidalProfile

/-! ### 3. Siegel-Domain Matrix Lattice Majorants -/

section SiegelMatrixMajorants

private abbrev EuclideanMixedVec_gtd (F : Type*) [Field F] (m : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin m ↦ euclidean.mixedSpace F)

private def toMixedVecCLE_gtd (F : Type*) [Field F] [NumberField F] (m : ℕ) :
    EuclideanMixedVec_gtd F m ≃L[ℝ] (Fin m → mixedSpace F) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ euclidean.mixedSpace F)).trans
    (ContinuousLinearEquiv.piCongrRight fun _ : Fin m ↦ euclidean.toMixed F)

private lemma toMixed_ofLp_symm_toMixedVecCLE_gtd {F : Type*} [Field F] [NumberField F]
    {m : ℕ} (v : Fin m → mixedSpace F) (p : Fin m) :
    (euclidean.toMixed F).toLinearMap (((toMixedVecCLE_gtd F m).symm v).ofLp p) = v p := by
  have h1 : ∀ z : EuclideanMixedVec_gtd F m,
      toMixedVecCLE_gtd F m z p = (euclidean.toMixed F).toLinearMap (z.ofLp p) := fun z ↦ by
    rw [toMixedVecCLE_gtd, ContinuousLinearEquiv.trans_apply,
      ContinuousLinearEquiv.piCongrRight_apply, PiLp.continuousLinearEquiv_apply]
    rfl
  rw [← h1, (toMixedVecCLE_gtd F m).apply_symm_apply]

private def euclideanVecLattice_gtd {F : Type*} [Field F] [NumberField F] (m : ℕ)
    (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Submodule ℤ (EuclideanMixedVec_gtd F m) where
  carrier := { z | ∀ i : Fin m,
    z.ofLp i ∈ ZLattice.comap ℝ (idealLattice F I) (euclidean.toMixed F).toLinearMap }
  add_mem' ha hb i := Submodule.add_mem _ (ha i) (hb i)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ ha i := Submodule.smul_mem _ c (ha i)

/-- Discrete topology on `euclideanVecLattice_gtd m I`. -/
private local instance instDiscreteEuclideanVecLatticeGTD {F : Type*} [Field F] [NumberField F]
    (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    DiscreteTopology (euclideanVecLattice_gtd m I) := by
  classical
  let L₁ := ZLattice.comap ℝ (idealLattice F I) (euclidean.toMixed F).toLinearMap
  have _ : DiscreteTopology L₁ := inferInstance
  obtain ⟨δ, hδ_pos, hball₁⟩ :=
    Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L₁)) 0 (Set.mem_singleton 0)
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_iff]
  intro x hx; rw [Set.mem_singleton_iff.mp hx]
  refine ⟨δ, hδ_pos, fun z hz ↦ Set.mem_singleton_iff.mpr ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right] at hz
  ext i
  refine congrArg Subtype.val (@hball₁ ⟨z.1.ofLp i, z.2 i⟩ ?_)
  rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
  exact (PiLp.norm_apply_le z.1 i).trans_lt hz

/-- `ℤ`-lattice structure on `euclideanVecLattice_gtd m I`. -/
private local instance instIsZLatticeEuclideanVecLatticeGTD {F : Type*} [Field F] [NumberField F]
    (m : ℕ) (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    IsZLattice ℝ (euclideanVecLattice_gtd m I) where
  span_top := by
    classical
    rw [eq_top_iff]; intro z _
    let L₁ := ZLattice.comap ℝ (idealLattice F I) (euclidean.toMixed F).toLinearMap
    have hspan₁ : Submodule.span ℝ (L₁ : Set (euclidean.mixedSpace F)) = ⊤ := IsZLattice.span_top
    rw [show z = ∑ i : Fin m, WithLp.toLp 2 (Pi.single i (z.ofLp i)) from by
      ext i; simp [WithLp.ofLp_sum]]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let f_i : euclidean.mixedSpace F →ₗ[ℝ] EuclideanMixedVec_gtd F m :=
      (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
        (LinearMap.single ℝ (fun _ : Fin m ↦ euclidean.mixedSpace F) i)
    refine Submodule.span_induction (fun u hu ↦ Submodule.subset_span fun j ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by change f_i (a + b) ∈ _; rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r a _ ha ↦ by change f_i (r • a) ∈ _; rw [map_smul]; exact Submodule.smul_mem _ r ha)
      (hspan₁ ▸ trivial : z.ofLp i ∈ Submodule.span ℝ (L₁ : Set (euclidean.mixedSpace F)))
    change (Pi.single (M := fun _ : Fin m ↦ euclidean.mixedSpace F) i u) j ∈ L₁
    by_cases hij : j = i
    · subst hij; rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hij]; exact L₁.zero_mem

private lemma siegel_torus_step_gtd {n : ℕ} {c' : ℝ} (hc'_pos : 0 < c')
    {t : Fin n → ℝ≥0ˣ}
    (hrat : ∀ (r : ℕ) (hr : r + 1 < n),
      c' ≤ ((t ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ≥0) : ℝ) / ((t ⟨r + 1, hr⟩ : ℝ≥0) : ℝ)) :
    ∀ (k a : ℕ) (hak : a + k < n),
      c' ^ k * ((t ⟨a + k, hak⟩ : ℝ≥0) : ℝ) ≤ ((t ⟨a, by omega⟩ : ℝ≥0) : ℝ)
  | 0, _, _ => by simp
  | k + 1, a, hak => by
    have hk_lt : a + k < n := Nat.lt_of_succ_lt hak
    have ih := siegel_torus_step_gtd hc'_pos hrat k a hk_lt
    have hpos_next : (0 : ℝ) < ((t ⟨a + k + 1, hak⟩ : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (t _).ne_zero.bot_lt
    have hmul_step := (le_div_iff₀ hpos_next).mp (hrat (a + k) hak)
    calc c' ^ (k + 1) * ((t ⟨a + (k + 1), hak⟩ : ℝ≥0) : ℝ)
        = c' ^ k * (c' * ((t ⟨a + k + 1, hak⟩ : ℝ≥0) : ℝ)) := by rw [pow_succ, mul_assoc]; rfl
      _ ≤ c' ^ k * ((t ⟨a + k, hk_lt⟩ : ℝ≥0) : ℝ) :=
          mul_le_mul_of_nonneg_left hmul_step (pow_nonneg hc'_pos.le k)
      _ ≤ ((t ⟨a, by omega⟩ : ℝ≥0) : ℝ) := ih

private def archMixHom_gtd (F : Type*) [Field F] [NumberField F] :
    AdeleRing (𝓞 F) F →+* mixedSpace F :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom.comp
    (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F))

private lemma exists_siegel_normOne_inv_bound_gtd (F : Type*) [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) :
    ∃ (K_fin : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) (C_sieg : ℝ),
      IsCompact K_fin ∧ 1 ≤ C_sieg ∧
      ∀ g₁ : adelicNormOneGL F n,
        ∃ (γ : GL (Fin n) F) (g_red : GL (Fin n) (AdeleRing (𝓞 F) F)),
          g₁.1 = rationalGLHom (𝓞 F) F n γ * g_red ∧
          glFinProj F n g_red ∈ K_fin ∧
          ∀ i j : Fin n,
            ‖(Matrix.GeneralLinearGroup.map (archMixHom_gtd F) g_red⁻¹).val i j‖ ≤
              C_sieg * (mahlerHeight g₁.1) ^ n := by
  obtain ⟨c_n, Ω_U, Ω_K, hc_pos, hU_comp, hK_comp, hU_unip, hK_det, hsieg⟩ :=
    exists_siegel_representative F n
  have hfin_cont : Continuous (glFinProj F n) := continuous_glFinProj F n
  let K_fin : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :=
    (fun p : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
      p.1 * p.2) '' ((glFinProj F n '' Ω_U) ×ˢ (glFinProj F n '' Ω_K))
  have hKfin_comp : IsCompact K_fin :=
    ((hU_comp.image hfin_cont).prod (hK_comp.image hfin_cont)).image continuous_mul
  have htoMix_cont : Continuous (archMixHom_gtd F) := by
    rw [archMixHom_gtd]
    exact (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace F).comp continuous_fst
  have hcoe_inv_ad : Continuous (fun g : GL (Fin n) (AdeleRing (𝓞 F) F) ↦ (g⁻¹).val) :=
    Units.continuous_coe_inv
  obtain ⟨e_fn, he_fn⟩ : ∃ ef : GL (Fin n) (AdeleRing (𝓞 F) F) → Fin n → Fin n → ℝ,
      (∀ g i j, 0 ≤ ef g i j) ∧
      ∀ g i j, ef g i j = ‖archMixHom_gtd F ((g⁻¹).val i j)‖ :=
    ⟨_, fun _ _ _ ↦ norm_nonneg _, fun _ _ _ ↦ rfl⟩
  have hentry_inv_bdd : ∀ {S : Set (GL (Fin n) (AdeleRing (𝓞 F) F))}, IsCompact S →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ g ∈ S, ∀ i j : Fin n, ‖archMixHom_gtd F ((g⁻¹).val i j)‖ ≤ B := by
    intro S hS
    let f_sup : GL (Fin n) (AdeleRing (𝓞 F) F) → ℝ := fun g ↦
      ∑ i : Fin n, ∑ j : Fin n, e_fn g i j
    have hf_cont : Continuous f_sup := by
      refine continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_
      simp_rw [he_fn.2]
      exact continuous_norm.comp (htoMix_cont.comp ((continuous_apply j).comp
        ((continuous_apply i).comp hcoe_inv_ad)))
    obtain ⟨B₀, hB₀⟩ := hS.bddAbove_image hf_cont.continuousOn
    refine ⟨max 1 B₀, le_max_left 1 B₀, fun g hg i j ↦ ?_⟩
    rw [← he_fn.2]
    have h1 : e_fn g i j ≤ ∑ j' : Fin n, e_fn g i j' := by
      refine Finset.single_le_sum (fun j' _ ↦ he_fn.1 g i j') (Finset.mem_univ j)
    have h2 : ∑ j' : Fin n, e_fn g i j' ≤ f_sup g := by
      refine Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ he_fn.1 g i' j')
        (Finset.mem_univ i)
    exact (h1.trans h2).trans ((hB₀ ⟨g, hg, rfl⟩).trans (le_max_right 1 B₀))
  obtain ⟨B_U, hBU1, hBU⟩ := hentry_inv_bdd hU_comp
  obtain ⟨B_K, hBK1, hBK⟩ := hentry_inv_bdd hK_comp
  let c' : ℝ := min c_n 1
  have hc'_pos : 0 < c' := lt_min hc_pos zero_lt_one
  have hc'_le1 : c' ≤ 1 := min_le_right c_n 1
  let C_m1 : ℝ := (c'⁻¹) ^ n
  have : 1 ≤ C_m1 := one_le_pow₀ ((one_le_inv₀ hc'_pos).mpr hc'_le1)
  let M_unit : mixedSpace F := mixedSpaceOfRealSpace (fun _ ↦ 1)
  let C_diag : ℝ := max 1 ‖M_unit‖ * (2 * C_m1 ^ n)
  let C_sieg : ℝ := (n : ℝ) ^ 2 * B_K * C_diag * B_U + 1
  have hCs_ge1 : 1 ≤ C_sieg := by
    have : 0 ≤ (n : ℝ) ^ 2 * B_K * C_diag * B_U := by
      have : 0 ≤ C_diag := by dsimp [C_diag]; positivity
      have : 0 ≤ B_K := zero_le_one.trans hBK1
      have : 0 ≤ B_U := zero_le_one.trans hBU1
      positivity
    dsimp only [C_sieg]; linarith
  refine ⟨K_fin, C_sieg, hKfin_comp, hCs_ge1, fun g₁ ↦ ?_⟩
  obtain ⟨γ, u, t, k, hu, hk, hg_eq, hrat, hmah_fn⟩ := hsieg g₁.1
  obtain ⟨_, hmah_eq⟩ := hmah_fn hn
  let g_red := u * realArchDiagGL t * k
  have hg₁_eq : g₁.1 = rationalGLHom (𝓞 F) F n γ * g_red := by
    dsimp only [g_red]; rw [hg_eq]; group
  have hrad_fin1 : glFinProj F n (realArchDiagGL (F := F) t) = 1 := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    rw [glFinProj_def F n]
    change ((realArchDiagGL (F := F) t).val i j).2 =
      ((1 : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)).val i j)
    rw [coe_realArchDiagGL]
    by_cases hij : i = j
    · subst hij; rw [Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq]
      change (radialIdele F (t i) : AdeleRing (𝓞 F) F).2 = 1
      rw [← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_radialIdele, Units.val_one]
    · rw [Matrix.diagonal_apply_ne _ hij]; simp [Matrix.one_apply_ne hij]
  have hgred_fin : glFinProj F n g_red ∈ K_fin := by
    dsimp only [g_red]; rw [map_mul, map_mul, hrad_fin1, mul_one]
    exact ⟨(glFinProj F n u, glFinProj F n k), ⟨⟨u, hu, rfl⟩, ⟨k, hk, rfl⟩⟩, rfl⟩
  have hprod_t : ∏ i : Fin n, t i = 1 := by
    have hdet_γ : ideleNorm (Matrix.GeneralLinearGroup.det (rationalGLHom (𝓞 F) F n γ)) = 1 :=
      (glAdelicNorm_apply F _).symm.trans (glAdelicNorm_rationalGL F γ)
    have hdet_u : Matrix.GeneralLinearGroup.det u = 1 := by
      obtain ⟨hud, hul⟩ := (isUpperUnipotent_iff u).mp (hU_unip u hu)
      apply Units.ext; change u.val.det = 1
      rw [Matrix.det_of_isUpperTriangular (fun i j hji ↦ hul i j hji)]
      exact Finset.prod_eq_one fun i _ ↦ hud i
    have hdet_t : ideleNorm (Matrix.GeneralLinearGroup.det (realArchDiagGL (F := F) t)) =
        ∏ i : Fin n, t i := by
      have h1 : Matrix.GeneralLinearGroup.det (realArchDiagGL (F := F) t) =
          ∏ i : Fin n, radialIdele F (t i) := by
        apply Units.ext
        change (realArchDiagGL (F := F) t).val.det =
          (Units.coeHom (AdeleRing (𝓞 F) F)) (∏ i : Fin n, radialIdele F (t i))
        rw [coe_realArchDiagGL, Matrix.det_diagonal, map_prod]; rfl
      rw [h1, map_prod]
      exact Finset.prod_congr rfl fun i _ ↦ ideleNorm_radialIdele F (t i)
    have hdet_g₁ : ideleNorm (Matrix.GeneralLinearGroup.det g₁.1) = 1 :=
      (glAdelicNorm_apply F g₁.1).symm.trans (mem_adelicNormOneGL_iff.mp g₁.2)
    rw [hg_eq, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hdet_γ, hdet_u, map_one,
      hdet_t, hK_det k hk, one_mul, one_mul, mul_one] at hdet_g₁
    exact hdet_g₁
  have hmah_inv : mahlerHeight g₁.1 =
      (((t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ≥0) : ℝ))⁻¹ := by
    rw [hmah_eq, hprod_t, Units.val_one, NNReal.coe_one, Real.one_rpow, one_div]
  have hrat' : ∀ (r : ℕ) (hr : r + 1 < n),
      c' ≤ ((t ⟨r, Nat.lt_of_succ_lt hr⟩ : ℝ≥0) : ℝ) / ((t ⟨r + 1, hr⟩ : ℝ≥0) : ℝ) :=
    fun r hr ↦ (min_le_left c_n 1).trans (hrat r hr)
  have ht_inv_le : ∀ i : Fin n, (((t i : ℝ≥0) : ℝ))⁻¹ ≤ C_m1 * mahlerHeight g₁.1 := by
    intro i
    have hk_lt : i.1 + (n - 1 - i.1) < n := by have := i.2; omega
    have hstep := siegel_torus_step_gtd hc'_pos hrat' (n - 1 - i.1) i.1 hk_lt
    have hlast_eq : (⟨i.1 + (n - 1 - i.1), hk_lt⟩ : Fin n) =
        ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext (by dsimp only; have := i.2; omega)
    rw [hlast_eq] at hstep
    have hpow_le : c' ^ n ≤ c' ^ (n - 1 - i.1) :=
      pow_le_pow_of_le_one hc'_pos.le hc'_le1 (by omega)
    have hti_ge : c' ^ n * ((t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ≥0) : ℝ) ≤
        ((t i : ℝ≥0) : ℝ) :=
      (mul_le_mul_of_nonneg_right hpow_le (NNReal.coe_nonneg _)).trans hstep
    have ht_last_pos : (0 : ℝ) < ((t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (t _).ne_zero.bot_lt
    have hinv := inv_anti₀ (mul_pos (pow_pos hc'_pos n) ht_last_pos) hti_ge
    rwa [mul_inv, ← inv_pow, ← hmah_inv] at hinv
  have h1_le_mah : 1 ≤ C_m1 * mahlerHeight g₁.1 := by
    have hprod_real : ∏ i : Fin n, ((t i : ℝ≥0) : ℝ) = 1 := by
      have hc2 : (((∏ i : Fin n, t i : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
          ∏ i : Fin n, ((t i : ℝ≥0) : ℝ) := by
        change ((Units.coeHom ℝ≥0) (∏ i : Fin n, t i) : ℝ) = _
        rw [map_prod, NNReal.coe_prod]; rfl
      rw [← hc2, hprod_t, Units.val_one, NNReal.coe_one]
    have hle_pow : (1 : ℝ) ≤ (C_m1 * mahlerHeight g₁.1) ^ n := by
      calc (1 : ℝ) = ∏ i : Fin n, (((t i : ℝ≥0) : ℝ))⁻¹ := by
            rw [Finset.prod_inv_distrib, hprod_real, inv_one]
        _ ≤ ∏ _i : Fin n, (C_m1 * mahlerHeight g₁.1) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (NNReal.coe_nonneg _))
              fun i _ ↦ ht_inv_le i
        _ = (C_m1 * mahlerHeight g₁.1) ^ n := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    by_contra! hlt
    have hnn : 0 ≤ C_m1 * mahlerHeight g₁.1 := by have := mahlerHeight_pos g₁.1; positivity
    have hlt_pow := pow_lt_pow_left₀ hlt hnn (Nat.one_le_iff_ne_zero.mp hn)
    linarith [one_pow n (M := ℝ)]
  have hd_pos : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt Module.finrank_pos)
  have hdiag_inv_le : ∀ a : Fin n,
      ‖archMixHom_gtd F ((radialIdele F (t a)⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F)‖ ≤
        C_diag * (mahlerHeight g₁.1) ^ n := by
    intro a
    let d : ℕ := Module.finrank ℚ F
    let r_u : ℝ := (((t a)⁻¹ : ℝ≥0ˣ) : ℝ≥0)
    have hru_pos : 0 < r_u := NNReal.coe_pos.mpr ((t a)⁻¹).ne_zero.bot_lt
    have hru_le : r_u ≤ (C_m1 * mahlerHeight g₁.1) ^ n := by
      dsimp only [r_u]; rw [Units.val_inv_eq_inv_val, NNReal.coe_inv]
      exact (ht_inv_le a).trans (le_self_pow₀ h1_le_mah (Nat.one_le_iff_ne_zero.mp hn))
    have hmix_eq : archMixHom_gtd F
        ((radialIdele F (t a)⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) =
        (r_u ^ ((d : ℝ)⁻¹)) • M_unit := by
      dsimp only [archMixHom_gtd]
      change InfiniteAdeleRing.ringEquiv_mixedSpace F
        (radialIdele F (t a)⁻¹ : AdeleRing (𝓞 F) F).1 = _
      rw [ringEquiv_mixedSpace_radialIdele]
      refine Prod.ext (funext fun w' ↦ ?_) (funext fun w' ↦ ?_)
      · simp [M_unit, mixedSpaceOfRealSpace_apply, r_u, d]
      · simp [M_unit, mixedSpaceOfRealSpace_apply, Complex.real_smul, r_u, d]
    have hrpow_le : r_u ^ ((d : ℝ)⁻¹) ≤ r_u + 1 := by
      by_cases h1 : r_u ≤ 1
      · exact (Real.rpow_le_one hru_pos.le h1 (inv_nonneg.mpr (Nat.cast_nonneg d))).trans
          (by linarith)
      · push Not at h1
        have hler := Real.rpow_le_rpow_of_exponent_le h1.le (inv_le_one_of_one_le₀ hd_pos)
        rw [Real.rpow_one] at hler; linarith
    have hsum_le : r_u + 1 ≤ 2 * (C_m1 * mahlerHeight g₁.1) ^ n := by
      linarith [one_le_pow₀ h1_le_mah (n := n)]
    rw [hmix_eq, _root_.norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hru_pos.le _)]
    calc r_u ^ ((d : ℝ)⁻¹) * ‖M_unit‖
        ≤ (2 * (C_m1 * mahlerHeight g₁.1) ^ n) * max 1 ‖M_unit‖ :=
          mul_le_mul (hrpow_le.trans hsum_le) (le_max_right 1 _) (norm_nonneg _) (by positivity)
      _ = C_diag * (mahlerHeight g₁.1) ^ n := by dsimp only [C_diag]; rw [mul_pow]; ring
  refine ⟨γ, g_red, hg₁_eq, hgred_fin, fun i j ↦ ?_⟩
  have hinv_red : g_red⁻¹ = k⁻¹ * (realArchDiagGL t)⁻¹ * u⁻¹ := by dsimp only [g_red]; group
  have hdiag_inv : ∀ a b : Fin n, ((realArchDiagGL (F := F) t)⁻¹).val a b =
      (Matrix.diagonal fun l ↦ ((radialIdele F (t l)⁻¹ : IdeleGroup (𝓞 F) F) :
        AdeleRing (𝓞 F) F)) a b := by
    intro a b
    have hm : realArchDiagGL (F := F) t * diagonalGL (fun l ↦ radialIdele F (t l)⁻¹) = 1 := by
      apply Units.ext; refine Matrix.ext fun p q ↦ ?_
      rw [Units.val_mul, coe_realArchDiagGL, coe_diagonalGL, Matrix.diagonal_mul_diagonal]
      by_cases hpq : p = q
      · subst hpq; simp only [Matrix.diagonal_apply_eq]
        rw [Units.val_one, Matrix.one_apply_eq, ← Units.val_mul, ← map_mul, mul_inv_cancel,
          map_one, Units.val_one]
      · simp [Matrix.diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
    rw [inv_eq_of_mul_eq_one_right hm, coe_diagonalGL]
  have hentry_eq : (Matrix.GeneralLinearGroup.map (archMixHom_gtd F) g_red⁻¹).val i j =
      (((archMixHom_gtd F).mapMatrix (k⁻¹).val *
        (archMixHom_gtd F).mapMatrix ((realArchDiagGL t)⁻¹).val) *
        (archMixHom_gtd F).mapMatrix (u⁻¹).val) i j := by
    rw [hinv_red, map_mul, map_mul]; rfl
  rw [hentry_eq, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ b : Fin n, ‖((archMixHom_gtd F).mapMatrix (k⁻¹).val *
          (archMixHom_gtd F).mapMatrix ((realArchDiagGL t)⁻¹).val) i b *
          archMixHom_gtd F ((u⁻¹).val b j)‖
      ≤ ∑ _b : Fin n, ((n : ℝ) * B_K * (C_diag * (mahlerHeight g₁.1) ^ n)) * B_U := by
        refine Finset.sum_le_sum fun b _ ↦ (norm_mul_le _ _).trans ?_
        refine mul_le_mul ?_ (hBU u hu b j) (norm_nonneg _) (by
          have := mahlerHeight_pos g₁.1; have := zero_le_one.trans hBK1
          have : 0 ≤ C_diag := by dsimp [C_diag]; positivity
          positivity)
        rw [Matrix.mul_apply]; refine (norm_sum_le _ _).trans ?_
        calc ∑ a : Fin n, ‖archMixHom_gtd F ((k⁻¹).val i a) *
              archMixHom_gtd F (((realArchDiagGL t)⁻¹).val a b)‖
            ≤ ∑ _a : Fin n, B_K * (C_diag * (mahlerHeight g₁.1) ^ n) := by
              refine Finset.sum_le_sum fun a _ ↦ (norm_mul_le _ _).trans ?_
              refine mul_le_mul (hBK k hk i a) ?_ (norm_nonneg _) (zero_le_one.trans hBK1)
              rw [hdiag_inv]
              by_cases hab : a = b
              · subst hab; rw [Matrix.diagonal_apply_eq]; exact hdiag_inv_le a
              · rw [Matrix.diagonal_apply_ne _ hab, map_zero, norm_zero]
                have := mahlerHeight_pos g₁.1; dsimp [C_diag]; positivity
          _ = (n : ℝ) * B_K * (C_diag * (mahlerHeight g₁.1) ^ n) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ C_sieg * (mahlerHeight g₁.1) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        dsimp only [C_sieg]; have := pow_nonneg (mahlerHeight_pos g₁.1).le n; linarith

/-- Siegel-domain matrix lattice majorants for `Φ : AdelicVecSchwartz F (n * n)`:
1. Rapid polynomial radial decay `x^{-N}` on `1 ≤ x` times a power of `mahlerHeight g₁.1`.
2. Polynomial radial control `x^{-(godementConvAbscissa F n)}` on `0 < x ≤ 1` times a power of
   `mahlerHeight g₁.1`.
3. Local uniform summable majorant over `{M : Matrix (Fin n) (Fin n) F // M ≠ 0}` for `r₀ ≤ x`
   at any fixed `g₁ : adelicNormOneGL F n` and `r₀ > 0`. -/
theorem exists_matTheta_mahler_bounds {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) (Φ : AdelicVecSchwartz F (n * n)) :
    let r_lat : ℕ := Module.finrank ℝ (Fin (n * n) → mixedSpace F) + 1
    (∀ N : ℕ, ∃ C > 0, ∃ K : ℕ, ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n),
      1 ≤ x.1 →
        (∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
          ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
            (adelicRadialSection F n x * g₁.1).val))‖) ≤
          C * (mahlerHeight g₁.1) ^ K * ((x.1 ^ N)⁻¹)) ∧
    (∃ C₀ > 0, ∃ K₀ : ℕ, ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n),
      x.1 ≤ 1 →
        (∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
          ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
            (adelicRadialSection F n x * g₁.1).val))‖) ≤
          C₀ * (mahlerHeight g₁.1) ^ K₀ * ((x.1 ^ r_lat)⁻¹)) ∧
    (∀ (g₁ : adelicNormOneGL F n) (r₀ : Set.Ioi (0 : ℝ)),
      ∃ w : {M : Matrix (Fin n) (Fin n) F // M ≠ 0} → ℝ, Summable w ∧
        ∀ (x : Set.Ioi (0 : ℝ)), r₀.1 ≤ x.1 → ∀ X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
          ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
            (adelicRadialSection F n x * g₁.1).val))‖ ≤ w X) := by
  intro r_lat
  obtain ⟨K_fin, C_sieg, hKfin_comp, hCs1, hsieg_g₁⟩ := exists_siegel_normOne_inv_bound_gtd F hn
  obtain ⟨I_Φ, J_Φ, hlev⟩ := Φ.exists_hasLevel
  obtain ⟨R_Φ, -, -, -, hΦ_decomp⟩ := Φ.exists_finite_coset_decomp hlev
  rcases (AdelicVecSchwartz.hasLevel_iff Φ I_Φ J_Φ).mp hlev with ⟨_, hsupp_J, _⟩
  have hcoe_inv_fin : Continuous (fun g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦ (g⁻¹).val) :=
    Units.continuous_coe_inv
  let prodSet : Set (FiniteAdeleRing (𝓞 F) F) :=
    ⋃ (i : Fin n) (j : Fin n),
      (fun p : FiniteAdeleRing (𝓞 F) F × GL (Fin n) (FiniteAdeleRing (𝓞 F) F) ↦
        p.1 * (p.2⁻¹).val i j) '' ((finiteIdealSubgroup F J_Φ : Set _) ×ˢ K_fin)
  have hprod_comp : IsCompact prodSet :=
    isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
      ((isCompact_finiteIdealSubgroup F J_Φ).prod hKfin_comp).image
        (continuous_fst.mul ((continuous_apply j).comp
          ((continuous_apply i).comp (hcoe_inv_fin.comp continuous_snd))))
  have hsum_comp : IsCompact ((fun f : Fin n → FiniteAdeleRing (𝓞 F) F ↦ ∑ k : Fin n, f k) ''
      (Set.univ.pi fun _ : Fin n ↦ prodSet)) :=
    (isCompact_univ_pi fun _ ↦ hprod_comp).image
      (continuous_finsetSum Finset.univ fun k _ ↦ continuous_apply k)
  obtain ⟨J₁, hJ₁_sub⟩ := exists_subset_finiteIdealSubgroup_of_isCompact F hsum_comp
  have hfin_sum_mem : ∀ f : Fin n → FiniteAdeleRing (𝓞 F) F,
      (∀ k : Fin n, f k ∈ prodSet) → (∑ k : Fin n, f k) ∈ finiteIdealSubgroup F J₁ :=
    fun f hf ↦ hJ₁_sub ⟨f, fun k _ ↦ hf k, rfl⟩
  let L_mat := euclideanVecLattice_gtd (n * n) J₁
  have hrank_lt : Module.finrank ℤ L_mat < r_lat := by
    rw [ZLattice.rank ℝ L_mat, (toMixedVecCLE_gtd F (n * n)).toLinearEquiv.finrank_eq]
    exact Nat.lt_succ_self _
  have hsum_L : Summable (fun v : L_mat ↦ ‖(v : EuclideanMixedVec_gtd F (n * n))‖⁻¹ ^ r_lat) :=
    ZLattice.summable_norm_pow_inv L_mat r_lat hrank_lt
  obtain ⟨δ₀, hδ₀_pos, hball₀⟩ :=
    Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L_mat)) 0 (Set.mem_singleton 0)
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hδ_le : ∀ v : L_mat, v ≠ 0 → δ ≤ ‖(v : EuclideanMixedVec_gtd F (n * n))‖ := by
    intro v hv
    by_contra! hlt
    refine hv (Set.mem_singleton_iff.mp (hball₀ ?_))
    rw [Metric.mem_ball, Subtype.dist_eq, Submodule.coe_zero, dist_zero_right]
    dsimp only [δ] at hlt; linarith
  have hsemi_Φ : ∀ (k : ℕ) (z : Fin (n * n) → AdeleRing (𝓞 F) F),
      ‖fun p ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (z p).1‖ ^ k * ‖Φ z‖ ≤
        max 1 (∑ q ∈ R_Φ, SchwartzMap.seminorm ℝ k 0
          (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p)))) := by
    intro k z
    let u_z : Fin (n * n) → mixedSpace F :=
      fun p ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (z p).1
    have hΦz_le : ‖Φ z‖ ≤ ∑ q ∈ R_Φ,
        ‖Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p)) u_z‖ := by
      conv_lhs => rw [hΦ_decomp]
      rw [AdelicVecSchwartz.sum_apply]
      refine (norm_sum_le R_Φ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      rw [AdelicVecSchwartz.pureTensor_apply, norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      by_cases hmem : (fun p ↦ (z p).2) ∈ Set.univ.pi fun p ↦
          algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p) +ᵥ
            (finiteIdealSubgroup F I_Φ : Set (FiniteAdeleRing (𝓞 F) F))
      · simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem hmem]
    refine ((mul_le_mul_of_nonneg_left hΦz_le (by positivity)).trans ?_).trans (le_max_right 1 _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hs := SchwartzMap.le_seminorm ℝ k 0
      (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p))) u_z
    rwa [norm_iteratedFDeriv_zero] at hs
  let d : ℕ := Module.finrank ℚ F
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let e_cle := (toMixedVecCLE_gtd F (n * n)).symm
  let C_op : ℝ := max 1 (‖e_cle.toContinuousLinearMap‖ * ((n : ℝ) * C_sieg))
  let S_lat : ℝ := ∑' v : L_mat, ‖(v : EuclideanMixedVec_gtd F (n * n))‖⁻¹ ^ r_lat
  have : 0 ≤ S_lat := tsum_nonneg fun _ ↦ by positivity
  let S_mem : Set {M : Matrix (Fin n) (Fin n) F // M ≠ 0} :=
    {X | ∀ i j : Fin n, X.1 i j ∈ (J₁ : Set F)}
  obtain ⟨inj_X, hinj_X, hval_inj⟩ : ∃ f : S_mem → L_mat, Function.Injective f ∧
      ∀ X : S_mem, (f X : EuclideanMixedVec_gtd F (n * n)) =
        e_cle (fun p ↦ mixedEmbedding F (matToVec X.1.1 p)) := by
    let f : S_mem → L_mat := fun X ↦
      ⟨e_cle (fun p ↦ mixedEmbedding F (matToVec X.1.1 p)), fun p ↦ by
        rw [ZLattice.mem_comap, toMixed_ofLp_symm_toMixedVecCLE_gtd]
        exact (mem_idealLattice F J₁).mpr ⟨matToVec X.1.1 p,
          by rw [matToVec_apply]; exact X.2 _ _, rfl⟩⟩
    refine ⟨f, fun X₁ X₂ h ↦ Subtype.ext <| Subtype.ext ?_, fun _ ↦ rfl⟩
    have hv := e_cle.injective (congrArg Subtype.val h)
    have hm : matToVec X₁.1.1 = matToVec X₂.1.1 :=
      funext fun p ↦ mixedEmbedding_injective F (congrFun hv p)
    rw [← vecToMat_matToVec X₁.1.1, ← vecToMat_matToVec X₂.1.1, hm]
  let mulRatEquiv (γ : GL (Fin n) F) :
      {M : Matrix (Fin n) (Fin n) F // M ≠ 0} ≃ {M : Matrix (Fin n) (Fin n) F // M ≠ 0} :=
    { toFun := fun X ↦ ⟨X.1 * γ.val, fun h0 ↦ X.2 <| by
        calc X.1 = (X.1 * γ.val) * (γ⁻¹).val := by rw [Matrix.mul_assoc, Units.mul_inv, mul_one]
          _ = 0 := by rw [h0, zero_mul]⟩
      invFun := fun X ↦ ⟨X.1 * (γ⁻¹).val, fun h0 ↦ X.2 <| by
        calc X.1 = (X.1 * (γ⁻¹).val) * γ.val := by rw [Matrix.mul_assoc, Units.inv_mul, mul_one]
          _ = 0 := by rw [h0, zero_mul]⟩
      left_inv := fun X ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mul_assoc, Units.mul_inv, mul_one])
      right_inv := fun X ↦ Subtype.ext (by
        dsimp only; rw [Matrix.mul_assoc, Units.inv_mul, mul_one]) }
  have hmulRat_eq : ∀ (γ : GL (Fin n) F) (x : Set.Ioi (0 : ℝ))
      (g_red : GL (Fin n) (AdeleRing (𝓞 F) F)) (X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0}),
      (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
        (adelicRadialSection F n x * (rationalGLHom (𝓞 F) F n γ * g_red)).val =
      (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (mulRatEquiv γ X).1 *
        (adelicRadialSection F n x * g_red).val := fun γ x g_red X ↦ by
    have hcomm : adelicRadialSection F n x * (rationalGLHom (𝓞 F) F n γ * g_red) =
        rationalGLHom (𝓞 F) F n γ * (adelicRadialSection F n x * g_red) := by
      rw [← mul_assoc, adelicRadialSection_comm, mul_assoc]
    have hmap_mul : (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (X.1 * γ.val) =
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 * (rationalGLHom (𝓞 F) F n γ).val := by
      rw [(RingHom.mapMatrix (algebraMap F (AdeleRing (𝓞 F) F))).map_mul X.1 γ.val]
      congr 1
    rw [hcomm]; dsimp only [mulRatEquiv, Units.val_mul]; rw [← Matrix.mul_assoc, ← hmap_mul]; rfl
  obtain ⟨coeffB, hcoeffB_eq⟩ :
      ∃ cb : ℕ → Set.Ioi (0 : ℝ) → adelicNormOneGL F n → ℝ,
        ∀ m_exp x g₁, cb m_exp x g₁ =
          max 1 (∑ q ∈ R_Φ, SchwartzMap.seminorm ℝ (m_exp + r_lat) 0
            (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p)))) *
            C_op ^ (m_exp + r_lat) * (δ⁻¹ ^ m_exp) *
            (mahlerHeight g₁.1) ^ (n * (m_exp + r_lat)) *
            (((x.1 ^ ((n * d : ℝ)⁻¹)) ^ m_exp *
              min 1 ((x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat))⁻¹) := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨baseMaj, hbase_sum, hbase_eq⟩ :
      ∃ bm : {M : Matrix (Fin n) (Fin n) F // M ≠ 0} → ℝ,
        Summable bm ∧ (∑' X, bm X) ≤ S_lat ∧ (∀ X, 0 ≤ bm X) ∧
        (∀ X, bm X = S_mem.indicator
          (fun Y ↦ ‖e_cle (fun p ↦ mixedEmbedding F (matToVec Y.1 p))‖⁻¹ ^ r_lat) X) := by
    let g_bm : {M : Matrix (Fin n) (Fin n) F // M ≠ 0} → ℝ := fun Y ↦
      ‖e_cle (fun p ↦ mixedEmbedding F (matToVec Y.1 p))‖⁻¹ ^ r_lat
    let bm := S_mem.indicator g_bm
    have hsub : Summable (g_bm ∘ (Subtype.val : S_mem → _)) :=
      (hsum_L.comp_injective hinj_X).congr fun X ↦ by
        dsimp only [Function.comp_apply, g_bm]; rw [hval_inj X]
    have hbm_sum : Summable bm := summable_subtype_iff_indicator.mp hsub
    have hbm_le : (∑' X, bm X) ≤ S_lat := by
      dsimp only [bm]; rw [← tsum_subtype S_mem g_bm]
      have heq_t : (fun z : S_mem ↦ g_bm z.1) =
          fun z : S_mem ↦ ‖(inj_X z : EuclideanMixedVec_gtd F (n * n))‖⁻¹ ^ r_lat :=
        funext fun z ↦ by dsimp only [g_bm]; rw [hval_inj z]
      rw [heq_t]
      exact Summable.tsum_le_tsum_of_inj inj_X hinj_X (fun _ _ ↦ by positivity)
        (fun _ ↦ le_rfl) (hsum_L.comp_injective hinj_X) hsum_L
    exact ⟨bm, hbm_sum, hbm_le,
      fun X ↦ Set.indicator_nonneg (fun _ _ ↦ by dsimp [g_bm]; positivity) X, fun _ ↦ rfl⟩
  have hterm_red : ∀ (m_exp : ℕ) (x : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n)
      {g_red : GL (Fin n) (AdeleRing (𝓞 F) F)}
      (_hfin : glFinProj F n g_red ∈ K_fin)
      (_hinv : ∀ i j : Fin n, ‖(Matrix.GeneralLinearGroup.map (archMixHom_gtd F) g_red⁻¹).val i j‖ ≤
        C_sieg * (mahlerHeight g₁.1) ^ n)
      (X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0}),
      ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
        (adelicRadialSection F n x * g_red).val))‖ ≤ coeffB m_exp x g₁ * baseMaj X := by
    intro m_exp x g₁ g_red hgred_fin hginv_mix X
    let k := m_exp + r_lat
    let C_arch_k := max 1 (∑ q ∈ R_Φ, SchwartzMap.seminorm ℝ k 0
      (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p))))
    let s_x : ℝ := x.1 ^ ((n * d : ℝ)⁻¹)
    have hsx_pos : 0 < s_x := Real.rpow_pos_of_pos x.2 _
    have : 0 < C_op := zero_lt_one.trans_le (le_max_left 1 _)
    have : 0 < C_arch_k := zero_lt_one.trans_le (le_max_left 1 _)
    let z_X := matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
      (adelicRadialSection F n x * g_red).val)
    by_cases hz_J : ∀ p : Fin (n * n), (z_X p).2 ∈ finiteIdealSubgroup F J_Φ
    · have hX_mem : X ∈ S_mem := by
        intro i j
        rw [← algebraMap_mem_finiteIdealSubgroup_iff F]
        have hrad_eq : adelicRadialSection F n x = Matrix.GeneralLinearGroup.scalar (Fin n)
            (radialIdele F (posUnitsRpow n (posRealToUnits x))) :=
          adelicRadialSection_of_one_le F hn x
        have hrad_snd : (adelicRadialSection F n x).val.map Prod.snd = 1 := by
          rw [hrad_eq]
          refine Matrix.ext fun a b ↦ ?_
          rw [Matrix.map_apply, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
          by_cases hab : a = b
          · subst hab
            rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
              ← IdeleGroup.coe_toFiniteIdele, toFiniteIdele_radialIdele, Units.val_one]
          · rw [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]; rfl
        let X_fin : Matrix (Fin n) (Fin n) (FiniteAdeleRing (𝓞 F) F) :=
          (algebraMap F (FiniteAdeleRing (𝓞 F) F)).mapMatrix X.1
        have hz_fin : ∀ a b : Fin n,
            (X_fin * (glFinProj F n g_red).val) a b ∈ finiteIdealSubgroup F J_Φ := by
          intro a b
          have hp := hz_J (finProdFinEquiv (a, b))
          have heq_ab : (z_X (finProdFinEquiv (a, b))).2 =
              (X_fin * (glFinProj F n g_red).val) a b := by
            dsimp only [z_X]
            rw [matToVec_apply, finProdFinEquiv.symm_apply_apply]
            let sndHom : AdeleRing (𝓞 F) F →+* FiniteAdeleRing (𝓞 F) F := RingHom.snd _ _
            change sndHom.mapMatrix ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
              ((adelicRadialSection F n x).val * g_red.val)) a b = _
            rw [RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
            have h1 : ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1).map sndHom = X_fin :=
              Matrix.ext fun _ _ ↦ rfl
            have h2 : (adelicRadialSection F n x).val.map sndHom = 1 := hrad_snd
            have h3 : g_red.val.map sndHom = (glFinProj F n g_red).val := by
              rw [glFinProj_def F n]; rfl
            rw [h1, h2, h3, one_mul]
          rwa [← heq_ab]
        have hid : algebraMap F (FiniteAdeleRing (𝓞 F) F) (X.1 i j) =
            ∑ b : Fin n, (X_fin * (glFinProj F n g_red).val) i b *
              ((glFinProj F n g_red)⁻¹).val b j := by
          have h1 : X_fin * (glFinProj F n g_red).val * ((glFinProj F n g_red)⁻¹).val = X_fin := by
            rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
          calc algebraMap F (FiniteAdeleRing (𝓞 F) F) (X.1 i j)
              = X_fin i j := rfl
            _ = (X_fin * (glFinProj F n g_red).val * ((glFinProj F n g_red)⁻¹).val) i j := by
                rw [h1]
            _ = _ := by rw [Matrix.mul_apply]
        rw [hid]
        exact hfin_sum_mem _ fun b ↦ Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨j,
          ⟨((X_fin * (glFinProj F n g_red).val) i b, glFinProj F n g_red),
            ⟨hz_fin i b, hgred_fin⟩, rfl⟩⟩⟩
      rw [hbase_eq.2.2 X, Set.indicator_of_mem hX_mem]
      let v_lat : L_mat := inj_X ⟨X, hX_mem⟩
      have hv_val : (v_lat : EuclideanMixedVec_gtd F (n * n)) =
          e_cle (fun p ↦ mixedEmbedding F (matToVec X.1 p)) := hval_inj ⟨X, hX_mem⟩
      have hv_ne : v_lat ≠ 0 := fun h0 ↦ by
        have hv0 : e_cle (fun p ↦ mixedEmbedding F (matToVec X.1 p)) = e_cle 0 :=
          hv_val.symm.trans ((congrArg Subtype.val h0).trans (map_zero e_cle).symm)
        have hm0 : matToVec X.1 = 0 := funext fun p ↦
          mixedEmbedding_injective F ((congrFun (e_cle.injective hv0) p).trans (map_zero _).symm)
        apply X.2; rw [← vecToMat_matToVec X.1, hm0]; exact Matrix.ext fun _ _ ↦ by
          rw [vecToMat_apply]; rfl
      have hv_ge_δ : δ ≤ ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ := hδ_le v_lat hv_ne
      let u_arch : Fin (n * n) → mixedSpace F :=
        fun p ↦ InfiniteAdeleRing.ringEquiv_mixedSpace F (z_X p).1
      let U_mat : Matrix (Fin n) (Fin n) (mixedSpace F) := vecToMat u_arch
      let g_mix : GL (Fin n) (mixedSpace F) :=
        Matrix.GeneralLinearGroup.map (archMixHom_gtd F) g_red
      have hrad_eq : adelicRadialSection F n x = Matrix.GeneralLinearGroup.scalar (Fin n)
          (radialIdele F (posUnitsRpow n (posRealToUnits x))) :=
        adelicRadialSection_of_one_le F hn x
      have hrad_mix : ∀ z : mixedSpace F,
          archMixHom_gtd F ((adelicRadialSection F n x).val ⟨0, hn⟩ ⟨0, hn⟩) * z = s_x • z := by
        intro z
        rw [hrad_eq]; dsimp only [archMixHom_gtd]
        change InfiniteAdeleRing.ringEquiv_mixedSpace F
          (radialIdele F _ : AdeleRing (𝓞 F) F).1 * z = s_x • z
        rw [ringEquiv_mixedSpace_radialIdele, mul_comm]
        have hrp : (x.1 ^ ((n : ℝ)⁻¹)) ^ ((d : ℝ)⁻¹) = s_x := by
          rw [← Real.rpow_mul x.2.le, ← mul_inv]
        refine Prod.ext (funext fun w' ↦ ?_) (funext fun w' ↦ ?_)
        · change z.1 w' * ((x.1 ^ ((n : ℝ)⁻¹)) ^ ((d : ℝ)⁻¹)) = s_x * z.1 w'
          rw [hrp, mul_comm]
        · change z.2 w' * (((x.1 ^ ((n : ℝ)⁻¹)) ^ ((d : ℝ)⁻¹) : ℝ) : ℂ) = (s_x : ℂ) * z.2 w'
          rw [hrp, mul_comm]
      have hU_eq : U_mat = s_x • ((Matrix.of fun i j ↦ mixedEmbedding F (X.1 i j)) *
          g_mix.val) := by
        refine Matrix.ext fun i j ↦ ?_
        dsimp only [U_mat, u_arch, z_X]
        rw [vecToMat_apply, matToVec_apply, finProdFinEquiv.symm_apply_apply]
        change ((archMixHom_gtd F).mapMatrix ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
          ((adelicRadialSection F n x).val * g_red.val))) i j = _
        have hrad_diag : (adelicRadialSection F n x).val =
            Matrix.diagonal fun _ : Fin n ↦ (adelicRadialSection F n x).val ⟨0, hn⟩ ⟨0, hn⟩ := by
          rw [hrad_eq]; rfl
        rw [hrad_diag, (RingHom.mapMatrix (archMixHom_gtd F)).map_mul,
          (RingHom.mapMatrix (archMixHom_gtd F)).map_mul, Matrix.mul_apply, Matrix.smul_apply,
          Matrix.mul_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hd_val : ((archMixHom_gtd F).mapMatrix (Matrix.diagonal fun _ : Fin n ↦
            (adelicRadialSection F n x).val ⟨0, hn⟩ ⟨0, hn⟩) *
            (archMixHom_gtd F).mapMatrix g_red.val) b j =
            archMixHom_gtd F ((adelicRadialSection F n x).val ⟨0, hn⟩ ⟨0, hn⟩) *
            archMixHom_gtd F (g_red.val b j) := by
          rw [Matrix.mul_apply, Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [Matrix.diagonal_apply_ne _ (Ne.symm hb')]
          · exact fun habs ↦ (habs (Finset.mem_univ b)).elim
        change archMixHom_gtd F (algebraMap F _ (X.1 i b)) * _ = _
        rw [hd_val, hrad_mix]
        have hmix_X : archMixHom_gtd F (algebraMap F (AdeleRing (𝓞 F) F) (X.1 i b)) =
            mixedEmbedding F (X.1 i b) := by
          dsimp only [archMixHom_gtd]
          change InfiniteAdeleRing.ringEquiv_mixedSpace F
            (algebraMap F (AdeleRing (𝓞 F) F) (X.1 i b)).1 = _
          rw [AdeleRing.algebraMap_fst_def, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
        rw [hmix_X]
        refine Prod.ext (funext fun w' ↦ ?_) (funext fun w' ↦ ?_)
        · change (mixedEmbedding F (X.1 i b)).1 w' *
              (s_x * (archMixHom_gtd F (g_red.val b j)).1 w') =
            s_x * ((mixedEmbedding F (X.1 i b)).1 w' * (archMixHom_gtd F (g_red.val b j)).1 w')
          ring
        · change (mixedEmbedding F (X.1 i b)).2 w' *
              ((s_x : ℂ) * (archMixHom_gtd F (g_red.val b j)).2 w') =
            (s_x : ℂ) *
              ((mixedEmbedding F (X.1 i b)).2 w' * (archMixHom_gtd F (g_red.val b j)).2 w')
          ring
      have hX_from_U : (fun p ↦ mixedEmbedding F (matToVec X.1 p)) =
          (s_x⁻¹) • matToVec (U_mat * (g_mix⁻¹).val) := by
        have hmat_X : (Matrix.of fun i j ↦ mixedEmbedding F (X.1 i j)) =
            (s_x⁻¹) • (U_mat * (g_mix⁻¹).val) := by
          rw [hU_eq, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one,
            smul_smul, inv_mul_cancel₀ hsx_pos.ne', one_smul]
        funext p
        rw [matToVec_apply, Pi.smul_apply, matToVec_apply]
        simpa using congrFun (congrFun hmat_X (finProdFinEquiv.symm p).1)
          (finProdFinEquiv.symm p).2
      have hvec_norm : ‖matToVec (U_mat * (g_mix⁻¹).val)‖ ≤
          (n : ℝ) * C_sieg * (mahlerHeight g₁.1) ^ n * ‖u_arch‖ := by
        refine (pi_norm_le_iff_of_nonneg (by
          have := mahlerHeight_pos g₁.1; have := zero_le_one.trans hCs1; positivity)).mpr fun p ↦ ?_
        rw [matToVec_apply, Matrix.mul_apply]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ b : Fin n, ‖U_mat (finProdFinEquiv.symm p).1 b *
              (g_mix⁻¹).val b (finProdFinEquiv.symm p).2‖
            ≤ ∑ _b : Fin n, ‖u_arch‖ * (C_sieg * (mahlerHeight g₁.1) ^ n) := by
              refine Finset.sum_le_sum fun b _ ↦ (norm_mul_le _ _).trans ?_
              have hU_le : ‖U_mat (finProdFinEquiv.symm p).1 b‖ ≤ ‖u_arch‖ := by
                dsimp only [U_mat]; rw [vecToMat_apply]
                exact norm_le_pi_norm u_arch (finProdFinEquiv ((finProdFinEquiv.symm p).1, b))
              have hginv_b : ‖(g_mix⁻¹).val b (finProdFinEquiv.symm p).2‖ ≤
                  C_sieg * (mahlerHeight g₁.1) ^ n := by
                rw [← map_inv]; exact hginv_mix b (finProdFinEquiv.symm p).2
              exact mul_le_mul hU_le hginv_b (norm_nonneg _) (norm_nonneg _)
          _ = (n : ℝ) * C_sieg * (mahlerHeight g₁.1) ^ n * ‖u_arch‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hv_sx_le : ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ * s_x ≤
          C_op * (mahlerHeight g₁.1) ^ n * ‖u_arch‖ := by
        have hv_eq : (v_lat : EuclideanMixedVec_gtd F (n * n)) =
            (s_x⁻¹) • e_cle (matToVec (U_mat * (g_mix⁻¹).val)) := by
          rw [hv_val, hX_from_U, map_smul]
        rw [hv_eq, _root_.norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsx_pos.le)]
        have hop := ContinuousLinearMap.le_opNorm e_cle.toContinuousLinearMap
          (matToVec (U_mat * (g_mix⁻¹).val))
        have hcop_le : ‖e_cle.toContinuousLinearMap‖ * ((n : ℝ) * C_sieg) ≤ C_op := le_max_right 1 _
        calc (s_x⁻¹ * ‖e_cle (matToVec (U_mat * (g_mix⁻¹).val))‖) * s_x
            = ‖e_cle.toContinuousLinearMap (matToVec (U_mat * (g_mix⁻¹).val))‖ *
                (s_x⁻¹ * s_x) := by
              change (s_x⁻¹ * ‖e_cle.toContinuousLinearMap _‖) * s_x = _; ring
          _ = ‖e_cle.toContinuousLinearMap (matToVec (U_mat * (g_mix⁻¹).val))‖ := by
              rw [inv_mul_cancel₀ hsx_pos.ne', mul_one]
          _ ≤ ‖e_cle.toContinuousLinearMap‖ *
                ((n : ℝ) * C_sieg * (mahlerHeight g₁.1) ^ n * ‖u_arch‖) :=
              hop.trans (mul_le_mul_of_nonneg_left hvec_norm (norm_nonneg _))
          _ = (‖e_cle.toContinuousLinearMap‖ * ((n : ℝ) * C_sieg)) *
                (mahlerHeight g₁.1) ^ n * ‖u_arch‖ := by ring
          _ ≤ C_op * (mahlerHeight g₁.1) ^ n * ‖u_arch‖ := by
              have := mahlerHeight_pos g₁.1
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcop_le (by positivity)) (norm_nonneg _)
      have hv_pos : 0 < ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ :=
        lt_of_lt_of_le hδ_pos hv_ge_δ
      have : 0 < min 1 (s_x ^ r_lat) := lt_min zero_lt_one (pow_pos hsx_pos r_lat)
      have hden_pos : 0 < (s_x ^ m_exp * min 1 (s_x ^ r_lat)) *
          (δ ^ m_exp * ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ ^ r_lat) := by positivity
      have hlow : (s_x ^ m_exp * min 1 (s_x ^ r_lat)) *
          (δ ^ m_exp * ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ ^ r_lat) ≤
          (C_op * (mahlerHeight g₁.1) ^ n) ^ k * ‖u_arch‖ ^ k := by
        calc (s_x ^ m_exp * min 1 (s_x ^ r_lat)) *
              (δ ^ m_exp * ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ ^ r_lat)
            ≤ (s_x ^ m_exp * s_x ^ r_lat) *
                (‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ ^ m_exp *
                  ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ ^ r_lat) := by
              have h1 : min 1 (s_x ^ r_lat) ≤ s_x ^ r_lat := min_le_right _ _
              have h2 := pow_le_pow_left₀ hδ_pos.le hv_ge_δ m_exp
              gcongr
          _ = (‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ * s_x) ^ k := by
              dsimp only [k]; rw [mul_pow, pow_add, pow_add]; ring
          _ ≤ (C_op * (mahlerHeight g₁.1) ^ n * ‖u_arch‖) ^ k :=
              pow_le_pow_left₀ (by positivity) hv_sx_le k
          _ = (C_op * (mahlerHeight g₁.1) ^ n) ^ k * ‖u_arch‖ ^ k := mul_pow _ _ _
      have h1 : ‖Φ z_X‖ * ((s_x ^ m_exp * min 1 (s_x ^ r_lat)) *
          (δ ^ m_exp * ‖(v_lat : EuclideanMixedVec_gtd F (n * n))‖ ^ r_lat)) ≤
          C_arch_k * (C_op * (mahlerHeight g₁.1) ^ n) ^ k := by
        calc ‖Φ z_X‖ * _
            ≤ ‖Φ z_X‖ * ((C_op * (mahlerHeight g₁.1) ^ n) ^ k * ‖u_arch‖ ^ k) :=
              mul_le_mul_of_nonneg_left hlow (norm_nonneg _)
          _ = (C_op * (mahlerHeight g₁.1) ^ n) ^ k * (‖u_arch‖ ^ k * ‖Φ z_X‖) := by ring
          _ ≤ (C_op * (mahlerHeight g₁.1) ^ n) ^ k * C_arch_k :=
              mul_le_mul_of_nonneg_left (hsemi_Φ k z_X) (by
                have := mahlerHeight_pos g₁.1; positivity)
          _ = C_arch_k * (C_op * (mahlerHeight g₁.1) ^ n) ^ k := mul_comm _ _
      refine ((le_div_iff₀ hden_pos).mpr h1).trans_eq ?_
      rw [hcoeffB_eq]; dsimp only [k, C_arch_k, s_x]
      rw [← hv_val, div_eq_mul_inv, mul_pow, ← pow_mul, mul_inv, mul_inv, inv_pow, inv_pow]
      ring
    · push Not at hz_J
      rw [hsupp_J z_X hz_J, norm_zero]
      have hcb_nn : 0 ≤ coeffB m_exp x g₁ := by
        have := mahlerHeight_pos g₁.1
        have hfac : 0 ≤ ((s_x ^ m_exp * min 1 (s_x ^ r_lat))⁻¹) :=
          inv_nonneg.mpr (mul_nonneg (pow_nonneg hsx_pos.le _)
            (le_min zero_le_one (pow_nonneg hsx_pos.le _)))
        rw [hcoeffB_eq]; exact mul_nonneg (by positivity) hfac
      exact mul_nonneg hcb_nn (hbase_eq.2.1 X)
  have hcore_red : ∀ m_exp : ℕ,
      let k := m_exp + r_lat
      let C_k := max 1 (∑ q ∈ R_Φ, SchwartzMap.seminorm ℝ k 0
        (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p)))) *
        C_op ^ k * (δ⁻¹ ^ m_exp) * (S_lat + 1)
      0 < C_k ∧ ∀ (x : Set.Ioi (0 : ℝ)) (g₁ : adelicNormOneGL F n),
        (∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
          ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
            (adelicRadialSection F n x * g₁.1).val))‖) ≤
          C_k * (mahlerHeight g₁.1) ^ (n * k) *
            (((x.1 ^ ((n * d : ℝ)⁻¹)) ^ m_exp *
              min 1 ((x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat))⁻¹) := by
    intro m_exp k C_k
    have : 0 < C_op := zero_lt_one.trans_le (le_max_left 1 _)
    refine ⟨by dsimp [C_k]; positivity, fun x g₁ ↦ ?_⟩
    obtain ⟨γ, g_red, hg₁_eq, hgred_fin, hginv_mix⟩ := hsieg_g₁ g₁
    have hshift : (∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
        ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
          (adelicRadialSection F n x * (rationalGLHom (𝓞 F) F n γ * g_red)).val))‖) =
        ∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
          ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
            (adelicRadialSection F n x * g_red).val))‖ := by
      conv_rhs => rw [← (mulRatEquiv γ).tsum_eq]
      exact tsum_congr fun X ↦ congrArg (‖Φ ·‖) (congrArg matToVec (hmulRat_eq γ x g_red X))
    conv_lhs => rw [hg₁_eq, hshift]
    have hcb_nn : 0 ≤ coeffB m_exp x g₁ := by
      have := mahlerHeight_pos g₁.1
      have hsx_pos : 0 < x.1 ^ ((n * d : ℝ)⁻¹) := Real.rpow_pos_of_pos x.2 _
      have : 0 < max 1 (∑ q ∈ R_Φ, SchwartzMap.seminorm ℝ (m_exp + r_lat) 0
        (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p)))) :=
        zero_lt_one.trans_le (le_max_left 1 _)
      have : 0 ≤ (((x.1 ^ ((n * d : ℝ)⁻¹)) ^ m_exp *
          min 1 ((x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat))⁻¹) :=
        inv_nonneg.mpr (mul_nonneg (pow_nonneg hsx_pos.le _)
          (le_min zero_le_one (pow_nonneg hsx_pos.le _)))
      rw [hcoeffB_eq]; positivity
    obtain ⟨term_fn, hterm_fn⟩ : ∃ tf : {M : Matrix (Fin n) (Fin n) F // M ≠ 0} → ℝ,
        ∀ X, tf X = ‖Φ (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
          (adelicRadialSection F n x * g_red).val))‖ := ⟨_, fun _ ↦ rfl⟩
    have hsum_X : Summable term_fn :=
      ((summable_norm_adelicMatSchwartz_bimul Φ 1
        (adelicRadialSection F n x * g_red)).comp_injective Subtype.val_injective).congr
          fun X ↦ by rw [hterm_fn]; simp
    have hle_X : ∀ X, term_fn X ≤ coeffB m_exp x g₁ * baseMaj X := fun X ↦ by
      rw [hterm_fn]; exact hterm_red m_exp x g₁ hgred_fin hginv_mix X
    simp_rw [← hterm_fn]
    calc (∑' X, term_fn X)
        ≤ ∑' X, coeffB m_exp x g₁ * baseMaj X := by
          exact hsum_X.tsum_le_tsum hle_X (hbase_sum.mul_left (coeffB m_exp x g₁))
      _ = coeffB m_exp x g₁ * ∑' X, baseMaj X := tsum_mul_left
      _ ≤ coeffB m_exp x g₁ * (S_lat + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hbase_eq.1]) hcb_nn
      _ = C_k * (mahlerHeight g₁.1) ^ (n * k) *
            (((x.1 ^ ((n * d : ℝ)⁻¹)) ^ m_exp *
              min 1 ((x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat))⁻¹) := by
          rw [hcoeffB_eq]; dsimp only [C_k, k]; ring
  refine ⟨fun N ↦ ?_, ?_, fun g₁ r₀ ↦ ?_⟩
  · obtain ⟨hCk, hspec⟩ := hcore_red (n * d * N)
    refine ⟨_, hCk, n * (n * d * N + r_lat), fun x g₁ hx1 ↦ (hspec x g₁).trans_eq ?_⟩
    have hsx_ge1 : 1 ≤ x.1 ^ ((n * d : ℝ)⁻¹) :=
      Real.one_le_rpow hx1 (inv_nonneg.mpr (mul_pos hn_pos hd_pos).le)
    have hmin1 : min 1 ((x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat) = 1 := min_eq_left (one_le_pow₀ hsx_ge1)
    have hpow_x : (x.1 ^ ((n * d : ℝ)⁻¹)) ^ (n * d * N) = x.1 ^ N := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_mul, ← Real.rpow_mul x.2.le,
        inv_mul_cancel_left₀ (mul_pos hn_pos hd_pos).ne', Real.rpow_natCast]
    rw [hmin1, mul_one, hpow_x]
  · obtain ⟨hCk, hspec⟩ := hcore_red 0
    refine ⟨_, hCk, n * (0 + r_lat), fun x g₁ hx1 ↦ (hspec x g₁).trans ?_⟩
    have hsx_le1 : x.1 ^ ((n * d : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one x.2.le hx1 (inv_nonneg.mpr (mul_pos hn_pos hd_pos).le)
    have hmin_eq : min 1 ((x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat) =
        (x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat :=
      min_eq_right (pow_le_one₀ (Real.rpow_nonneg x.2.le _) hsx_le1)
    rw [pow_zero (x.1 ^ ((n * d : ℝ)⁻¹)), one_mul, hmin_eq, ← inv_pow]
    have hinv_le : (x.1 ^ ((n * d : ℝ)⁻¹))⁻¹ ≤ x.1⁻¹ := by
      have hy_ge1 : 1 ≤ x.1⁻¹ := (one_le_inv₀ x.2).mpr hx1
      have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h2 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt Module.finrank_pos)
        nlinarith
      calc (x.1 ^ ((n * d : ℝ)⁻¹))⁻¹
          = (x.1⁻¹) ^ ((n * d : ℝ)⁻¹) := (Real.inv_rpow x.2.le _).symm
        _ ≤ (x.1⁻¹) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hy_ge1 (inv_le_one_of_one_le₀ hnd_ge1)
        _ = x.1⁻¹ := Real.rpow_one _
    rw [← inv_pow]
    have := mahlerHeight_pos g₁.1
    have : 0 ≤ (x.1 ^ ((n * d : ℝ)⁻¹))⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg x.2.le _)
    gcongr
  · obtain ⟨γ, g_red, hg₁_eq, hgred_fin, hginv_mix⟩ := hsieg_g₁ g₁
    refine ⟨fun X ↦ coeffB 0 r₀ g₁ * baseMaj (mulRatEquiv γ X),
      (hbase_sum.comp_injective (mulRatEquiv γ).injective).mul_left (coeffB 0 r₀ g₁),
      fun x hrx X ↦ ?_⟩
    rw [hg₁_eq, hmulRat_eq γ x g_red X]
    refine (hterm_red 0 x g₁ hgred_fin hginv_mix (mulRatEquiv γ X)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (hbase_eq.2.1 _)
    have hsr_pos : 0 < r₀.1 ^ ((n * d : ℝ)⁻¹) := Real.rpow_pos_of_pos r₀.2 _
    have hs_le : r₀.1 ^ ((n * d : ℝ)⁻¹) ≤ x.1 ^ ((n * d : ℝ)⁻¹) :=
      Real.rpow_le_rpow r₀.2.le hrx (inv_nonneg.mpr (mul_pos hn_pos hd_pos).le)
    have hmin_le : min 1 ((r₀.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat) ≤
        min 1 ((x.1 ^ ((n * d : ℝ)⁻¹)) ^ r_lat) :=
      min_le_min_left 1 (pow_le_pow_left₀ hsr_pos.le hs_le r_lat)
    rw [hcoeffB_eq, hcoeffB_eq]
    have hpref : 0 ≤ max 1 (∑ q ∈ R_Φ, SchwartzMap.seminorm ℝ (0 + r_lat) 0
        (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p)))) *
        C_op ^ (0 + r_lat) * (δ⁻¹ ^ 0) * (mahlerHeight g₁.1) ^ (n * (0 + r_lat)) := by
      have := mahlerHeight_pos g₁.1
      have : 0 < max 1 (∑ q ∈ R_Φ, SchwartzMap.seminorm ℝ (0 + r_lat) 0
        (Φ.archSlice (fun p ↦ algebraMap F (FiniteAdeleRing (𝓞 F) F) (q p)))) :=
        zero_lt_one.trans_le (le_max_left 1 _)
      have : 0 < C_op := zero_lt_one.trans_le (le_max_left 1 _)
      positivity
    refine mul_le_mul_of_nonneg_left ?_ hpref
    simpa only [pow_zero, one_mul] using
      inv_anti₀ (lt_min zero_lt_one (pow_pos hsr_pos r_lat)) hmin_le

/-- Polynomial Mahler-height majorant for the left-translated rational matrix sum
`∑_Y ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val * Y))‖` at any fixed radius `r > 0`,
obtained via matrix transposition and `contragredientNormOneGL`. -/
theorem exists_leftMat_mahler_bound {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (hn : 1 ≤ n) (Ψ : AdelicVecSchwartz F (n * n)) (r : Set.Ioi (0 : ℝ)) :
    ∃ C > 0, ∃ K : ℕ, ∀ g₁ : adelicNormOneGL F n,
      (∑' Y : Matrix (Fin n) (Fin n) F,
        ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
          (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y))‖) ≤
        C * (mahlerHeight g₁.1) ^ K := by
  let Ψ_r := (adelicMatTranspose Ψ).mulVecAction
    (rightMatMulGL (adelicRadialSection F n (posInv r)))
  obtain ⟨C₁, hC₁, K₁, hspec₁⟩ := (exists_matTheta_mahler_bounds hn Ψ_r).1 0
  obtain ⟨c_m, hcm_pos, hcm_le⟩ := mahlerHeight_ge_pos_const F n
  obtain ⟨C_con, hCcon_pos, hcon_le⟩ := mahlerHeight_contragredientGL_le F n
  let C_mi : ℝ := max 1 (c_m⁻¹)
  have h1_le_mc : ∀ g : GL (Fin n) (AdeleRing (𝓞 F) F), 1 ≤ C_mi * mahlerHeight g := fun g ↦ by
    calc (1 : ℝ) = c_m⁻¹ * c_m := (inv_mul_cancel₀ hcm_pos.ne').symm
      _ ≤ C_mi * mahlerHeight g :=
          mul_le_mul (le_max_right 1 _) (hcm_le g) hcm_pos.le (zero_le_one.trans (le_max_left 1 _))
  let C_tot : ℝ := (‖Ψ 0‖ + 1) * (C_mi ^ (n * K₁)) + C₁ * (C_con ^ K₁)
  refine ⟨C_tot, by positivity, n * K₁, fun g₁ ↦ ?_⟩
  let g₁_c := contragredientNormOneGL F n g₁
  have hsum_all : Summable (fun Y : Matrix (Fin n) (Fin n) F ↦
      ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y))‖) :=
    (summable_norm_adelicMatSchwartz_bimul Ψ (adelicRadialSection F n r * g₁.1)⁻¹ 1).congr
      fun Y ↦ by simp
  let S₀ : Finset (Matrix (Fin n) (Fin n) F) := {0}
  rw [← hsum_all.sum_add_tsum_compl (s := S₀), Finset.sum_singleton]
  have h0_eq : ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
      (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (0 : Matrix (Fin n) (Fin n) F)))‖ = ‖Ψ 0‖ := by
    have hz : ((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix (0 : Matrix (Fin n) (Fin n) F) = 0 := by simp
    rw [hz, matToVec_zero]
  let e_tr : (↑(S₀ : Set (Matrix (Fin n) (Fin n) F))ᶜ : Type _) ≃
      {M : Matrix (Fin n) (Fin n) F // M ≠ 0} :=
    { toFun := fun Y ↦ ⟨Y.1.transpose, fun h0 ↦ Y.2 <| Finset.mem_coe.mpr <|
        Finset.mem_singleton.mpr <| by
          rw [← Matrix.transpose_transpose Y.1, h0, Matrix.transpose_zero]⟩
      invFun := fun X ↦ ⟨X.1.transpose, fun h0 ↦ X.2 <| by
        rw [← Matrix.transpose_transpose X.1,
          Finset.mem_singleton.mp (Finset.mem_coe.mp h0), Matrix.transpose_zero]⟩
      left_inv := fun Y ↦ Subtype.ext (Matrix.transpose_transpose Y.1)
      right_inv := fun X ↦ Subtype.ext (Matrix.transpose_transpose X.1) }
  have hnz_eq : (∑' Y : (↑(S₀ : Set (Matrix (Fin n) (Fin n) F))ᶜ : Type _),
      ‖Ψ (matToVec (((adelicRadialSection F n r * g₁.1)⁻¹).val *
        (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y.1))‖) =
      ∑' X : {M : Matrix (Fin n) (Fin n) F // M ≠ 0},
        ‖Ψ_r (matToVec ((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix X.1 *
          (adelicRadialSection F n ⟨1, zero_lt_one⟩ * g₁_c.1).val))‖ := by
    rw [← e_tr.tsum_eq]
    refine tsum_congr fun Y ↦ ?_
    dsimp only [Ψ_r]
    rw [AdelicVecSchwartz.mulVecAction_apply, vecMul_rightMatMulGL, adelicMatTranspose_apply,
      adelicRadialSection_one, one_mul]
    have he_Y : (e_tr Y).1 = Y.1.transpose := rfl
    rw [he_Y]
    refine congrArg (‖Ψ ·‖) (congrArg matToVec ?_)
    have hcontra : contragredientGL (adelicRadialSection F n r * g₁.1) =
        g₁_c.1 * adelicRadialSection F n (posInv r) := by
      rw [map_mul, contragredientGL_adelicRadialSection, adelicRadialSection_comm,
        coe_contragredientNormOneGL]
    have htr_map : (((algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y.1.transpose * g₁_c.1.val) *
        (adelicRadialSection F n (posInv r)).val).transpose =
        ((adelicRadialSection F n r * g₁.1)⁻¹).val *
          (algebraMap F (AdeleRing (𝓞 F) F)).mapMatrix Y.1 := by
      rw [Matrix.mul_assoc, ← Units.val_mul, ← hcontra, Matrix.transpose_mul,
        coe_contragredientGL, Matrix.transpose_transpose]
      rfl
    exact htr_map.symm
  rw [h0_eq, hnz_eq]
  have h1_spec := hspec₁ ⟨1, zero_lt_one⟩ g₁_c le_rfl
  rw [pow_zero, inv_one, mul_one] at h1_spec
  have hmc_pow : (mahlerHeight g₁_c.1) ^ K₁ ≤ (C_con ^ K₁) * (mahlerHeight g₁.1) ^ (n * K₁) := by
    rw [coe_contragredientNormOneGL]
    calc (mahlerHeight (contragredientGL g₁.1)) ^ K₁
        ≤ (C_con * (mahlerHeight g₁.1) ^ n) ^ K₁ :=
          pow_le_pow_left₀ (mahlerHeight_pos _).le (hcon_le g₁.1) K₁
      _ = (C_con ^ K₁) * (mahlerHeight g₁.1) ^ (n * K₁) := by rw [mul_pow, ← pow_mul]
  have h1_pow : 1 ≤ (C_mi ^ (n * K₁)) * (mahlerHeight g₁.1) ^ (n * K₁) := by
    rw [← mul_pow]; exact one_le_pow₀ (h1_le_mc g₁.1)
  calc ‖Ψ 0‖ + _
      ≤ (‖Ψ 0‖ + 1) * ((C_mi ^ (n * K₁)) * (mahlerHeight g₁.1) ^ (n * K₁)) +
          C₁ * ((C_con ^ K₁) * (mahlerHeight g₁.1) ^ (n * K₁)) := by
        have hp1 := mul_le_mul_of_nonneg_left h1_pow (by positivity : 0 ≤ ‖Ψ 0‖ + 1)
        have hp2 := h1_spec.trans (mul_le_mul_of_nonneg_left hmc_pow hC₁.le)
        linarith [pow_nonneg (mahlerHeight_pos g₁.1).le (n * K₁)]
    _ = C_tot * (mahlerHeight g₁.1) ^ (n * K₁) := by dsimp only [C_tot]; ring

end SiegelMatrixMajorants

end AutomorphicForm.RankinSelberg.CuspidalStandardL

end PaperLib
