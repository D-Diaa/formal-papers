module

public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.EllipticEndoscopicUnitary
public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.TwistedNormBijection
public import PaperLib.RepresentationTheory.QuasiSplitUnitaryEndoscopy.WeilRestrictionEndoscopy
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endoscopic Norm Data and Classification Summary for $U_{E/F}(n)$

This module serves as the unified entry point for quasi-split unitary endoscopy, combining the
dual-side elliptic classification, the twisted norm bijection, and the Weil-restriction twisted
endoscopic embeddings under standard Lean axioms:

1. **Endoscopic norm correspondence ($U(n_1) \times U(n_2) \to U(n)$) & classification summary**:
   defines $(G, H)$-regular semisimplicity (`IsGHRegularSemisimple`), the product stable
   conjugacy setoid (`stableProdUnitarySetoid`), the endoscopic norm transfer map
   (`endoscopicNormTransfer`) and its characteristic-polynomial matching, swap symmetry, and
   base-change matching along `stableThetaNormEquivStableUnitary`, together with the principal
   versus proper `EndoscopicOut` dichotomy summary
   (`ellipticEndoscopic_principal_and_proper_dichotomy`).
2. **Concrete non-vacuity and instantiated sanity witnesses**:
   provides complete workouts for $U_{E/F}(2)$ (`u2_endoscopic_classification_witness`) and
   $U_{E/F}(3)$ (`u3_endoscopic_classification_witness`), the rank-$1$ isomorphism
   $U_{E/F}(1) \simeq^* \mathrm{normOneUnits}\,\sigma$ (`u1EquivNormOneUnits`) and Hilbert 90
   norm surjectivity (`u1_hilbert90_norm_matching`, `u1_hilbert90_norm_matching_witness`), and the
   explicit compact torus embedding `u2CompactTorusEmbed` into $U(2)$ realizing an anisotropic
   endoscopic transfer witness (`u2_anisotropic_torus_endoscopic_matching_witness`).
-/

public section

open Matrix Polynomial
open scoped BigOperators

namespace UnitaryEndoscopy

/-! ### 1. Endoscopic Norm Correspondence ($U(n_1) \times U(n_2) \to U(n)$) & Classification -/

section EndoscopicNormCorrespondence

/-- An element $\gamma = (\gamma_1, \gamma_2) \in U_{E/F}(n_1)(F) \times U_{E/F}(n_2)(F)$ is
*$(G, H)$-regular semisimple* if the product characteristic polynomial
$P_{\gamma_1} P_{\gamma_2} \in E[X]$ is separable. -/
@[expose] def IsGHRegularSemisimple {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    (γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂) : Prop :=
  (((γ.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
    ((γ.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly).Separable

/-- Definitional formula for `IsGHRegularSemisimple`. -/
theorem isGHRegularSemisimple_def {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    (γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂) :
    IsGHRegularSemisimple γ =
      (((γ.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
        ((γ.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly).Separable :=
  rfl

/-- Characterization of `IsGHRegularSemisimple`. -/
@[simp, grind =]
theorem isGHRegularSemisimple_iff {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    (γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂) :
    IsGHRegularSemisimple γ ↔
      (((γ.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
        ((γ.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly).Separable :=
  Iff.rfl

/-- Splitting characterization of `IsGHRegularSemisimple`: $P_{\gamma_1} P_{\gamma_2}$ is
separable if and only if $P_{\gamma_1}$ and $P_{\gamma_2}$ are separately separable and coprime. -/
theorem isGHRegularSemisimple_iff_separable_coprime {E : Type*} [Field E] {σ : E →+* E}
    {n₁ n₂ : ℕ} (γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂) :
    IsGHRegularSemisimple γ ↔
      ((γ.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly.Separable ∧
      ((γ.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly.Separable ∧
      IsCoprime
        ((γ.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly
        ((γ.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  rw [isGHRegularSemisimple_iff]
  exact ⟨fun h ↦ ⟨h.of_mul_left, h.of_mul_right, h.isCoprime⟩,
    fun ⟨h1, h2, hc⟩ ↦ h1.mul h2 hc⟩

private lemma isRegularSemisimpleUnitary_of_gh {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    {γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂}
    (hγ : IsGHRegularSemisimple γ) :
    IsRegularSemisimpleUnitary γ.1 ∧ IsRegularSemisimpleUnitary γ.2 := by
  obtain ⟨h1, h2, _⟩ := (isGHRegularSemisimple_iff_separable_coprime γ).mp hγ
  exact ⟨(isRegularSemisimpleUnitary_iff γ.1).mpr ((isStronglyRegularSemisimple_iff _).mpr h1),
    (isRegularSemisimpleUnitary_iff γ.2).mpr ((isStronglyRegularSemisimple_iff _).mpr h2)⟩

/-- `IsGHRegularSemisimple` is invariant under componentwise stable conjugacy. -/
theorem isGHRegularSemisimple_of_isStablyConjugate {E : Type*} [Field E] {σ : E →+* E}
    {n₁ n₂ : ℕ} {γ γ' : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂}
    (h₁ : IsStablyConjugateUnitary γ.1 γ'.1) (h₂ : IsStablyConjugateUnitary γ.2 γ'.2)
    (hγ : IsGHRegularSemisimple γ) : IsGHRegularSemisimple γ' := by
  obtain ⟨hr₁, hr₂⟩ := isRegularSemisimpleUnitary_of_gh hγ
  have hc₁ := (isStablyConjugateUnitary_iff_charpoly_eq hr₁).mp h₁
  have hc₂ := (isStablyConjugateUnitary_iff_charpoly_eq hr₂).mp h₂
  rw [isGHRegularSemisimple_iff] at hγ ⊢
  rwa [← hc₁, ← hc₂]

/-- Swapping factors preserves `IsGHRegularSemisimple`. -/
theorem isGHRegularSemisimple_swap_iff {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    (γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂) :
    IsGHRegularSemisimple γ.swap ↔ IsGHRegularSemisimple γ := by
  simp only [isGHRegularSemisimple_iff, Prod.fst_swap, Prod.snd_swap, mul_comm]

/-- Setoid of componentwise stable conjugacy on $(G, H)$-regular semisimple elements of
$U_{E/F}(n_1)(F) \times U_{E/F}(n_2)(F)$. -/
def stableProdUnitarySetoid {E : Type*} [Field E] (σ : E →+* E) (n₁ n₂ : ℕ) :
    Setoid {γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂ //
      IsGHRegularSemisimple γ} where
  r γ γ' := IsStablyConjugateUnitary γ.1.1 γ'.1.1 ∧ IsStablyConjugateUnitary γ.1.2 γ'.1.2
  iseqv :=
    { refl := fun γ ↦
        ⟨(equivalence_isStablyConjugateUnitary σ n₁).refl γ.1.1,
         (equivalence_isStablyConjugateUnitary σ n₂).refl γ.1.2⟩
      symm := fun ⟨h1, h2⟩ ↦
        ⟨(equivalence_isStablyConjugateUnitary σ n₁).symm h1,
         (equivalence_isStablyConjugateUnitary σ n₂).symm h2⟩
      trans := fun ⟨h12, k12⟩ ⟨h23, k23⟩ ↦
        ⟨(equivalence_isStablyConjugateUnitary σ n₁).trans h12 h23,
         (equivalence_isStablyConjugateUnitary σ n₂).trans k12 k23⟩ }

/-- Relation of `stableProdUnitarySetoid` is componentwise `IsStablyConjugateUnitary`. -/
@[simp, grind =]
theorem stableProdUnitarySetoid_iff {E : Type*} [Field E] (σ : E →+* E) (n₁ n₂ : ℕ)
    (γ γ' : {γ : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂ //
      IsGHRegularSemisimple γ}) :
    (stableProdUnitarySetoid σ n₁ n₂).r γ γ' ↔
      IsStablyConjugateUnitary γ.1.1 γ'.1.1 ∧ IsStablyConjugateUnitary γ.1.2 γ'.1.2 := by
  unfold stableProdUnitarySetoid; rfl

/-- Componentwise stable conjugacy on $(G, H)$-regular semisimple pairs holds if and only if
both factor characteristic polynomials match. -/
theorem isStablyConjugate_prod_iff_charpoly_eq {E : Type*} [Field E] {σ : E →+* E} {n₁ n₂ : ℕ}
    {γ γ' : quasiSplitUnitaryGroup σ n₁ × quasiSplitUnitaryGroup σ n₂}
    (hγ : IsGHRegularSemisimple γ) :
    IsStablyConjugateUnitary γ.1 γ'.1 ∧ IsStablyConjugateUnitary γ.2 γ'.2 ↔
      ((γ.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly =
        ((γ'.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly ∧
      ((γ.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly =
        ((γ'.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  obtain ⟨hr₁, hr₂⟩ := isRegularSemisimpleUnitary_of_gh hγ
  rw [isStablyConjugateUnitary_iff_charpoly_eq hr₁, isStablyConjugateUnitary_iff_charpoly_eq hr₂]

private noncomputable def unitaryRepOfProd {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = n)
    (γ_H : {γ : quasiSplitUnitaryGroup σ.toRingHom n₁ × quasiSplitUnitaryGroup σ.toRingHom n₂ //
      IsGHRegularSemisimple γ}) :
    {γ : quasiSplitUnitaryGroup σ.toRingHom n // IsRegularSemisimpleUnitary γ} :=
  let hssr₁ := charpoly_isSigmaSelfReciprocal_of_mem_quasiSplitUnitaryGroup γ_H.1.1.2
  let hssr₂ := charpoly_isSigmaSelfReciprocal_of_mem_quasiSplitUnitaryGroup γ_H.1.2.2
  let hssr : IsSigmaSelfReciprocal σ.toRingHom n
      (((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
        ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly) :=
    hsum ▸ hssr₁.mul hssr₂
  let hsep :
      (((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
        ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly).Separable :=
    (isGHRegularSemisimple_iff γ_H.1).mp γ_H.2
  let hex := exists_unitary_charpoly_eq F E hσ hssr hsep
  ⟨⟨hex.choose, hex.choose_spec.1⟩, by
    rw [isRegularSemisimpleUnitary_iff, isStronglyRegularSemisimple_iff, hex.choose_spec.2]
    exact hsep⟩

private lemma charpoly_unitaryRepOfProd {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = n)
    (γ_H : {γ : quasiSplitUnitaryGroup σ.toRingHom n₁ × quasiSplitUnitaryGroup σ.toRingHom n₂ //
      IsGHRegularSemisimple γ}) :
    (((unitaryRepOfProd hσ hsum γ_H).1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly =
      ((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
        ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  let hssr₁ := charpoly_isSigmaSelfReciprocal_of_mem_quasiSplitUnitaryGroup γ_H.1.1.2
  let hssr₂ := charpoly_isSigmaSelfReciprocal_of_mem_quasiSplitUnitaryGroup γ_H.1.2.2
  let hssr : IsSigmaSelfReciprocal σ.toRingHom n
      (((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
        ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly) :=
    hsum ▸ hssr₁.mul hssr₂
  let hsep :
      (((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
        ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly).Separable :=
    (isGHRegularSemisimple_iff γ_H.1).mp γ_H.2
  exact (exists_unitary_charpoly_eq F E hσ hssr hsep).choose_spec.2

/-- **Endoscopic norm transfer map** $U_{E/F}(n_1)(F) \times U_{E/F}(n_2)(F) \to U_{E/F}(n)(F)$
on $(G, H)$-regular semisimple stable conjugacy classes, sending $[(\gamma_1, \gamma_2)]$ to
the unique regular semisimple stable class $[\gamma_G]$ realizing $P_{\gamma_1} P_{\gamma_2}$. -/
noncomputable def endoscopicNormTransfer (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = n) :
    Quotient (stableProdUnitarySetoid σ.toRingHom n₁ n₂) →
      Quotient (stableUnitaryConjSetoid σ.toRingHom n) :=
  Quotient.lift (fun γ_H ↦ Quotient.mk _ (unitaryRepOfProd hσ hsum γ_H)) fun γ₁ γ₂ h ↦ by
    apply Quotient.sound
    change (stableUnitaryConjSetoid σ.toRingHom n).r _ _
    rw [stableUnitaryConjSetoid_iff,
      isStablyConjugateUnitary_iff_charpoly_eq (unitaryRepOfProd hσ hsum γ₁).2,
      charpoly_unitaryRepOfProd hσ hsum γ₁, charpoly_unitaryRepOfProd hσ hsum γ₂]
    obtain ⟨h1, h2⟩ := (isStablyConjugate_prod_iff_charpoly_eq γ₁.2).mp
      ((stableProdUnitarySetoid_iff σ.toRingHom n₁ n₂ γ₁ γ₂).mp h)
    rw [h1, h2]

/-- **Characteristic-polynomial characterization of endoscopic norm transfer**:
`endoscopicNormTransfer` sends $[\gamma_H]$ to $[\gamma_G]$ if and only if
$P_{\gamma_G} = P_{\gamma_1} P_{\gamma_2}$. -/
theorem charpoly_endoscopicNormTransfer (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = n)
    (γ_H : {γ : quasiSplitUnitaryGroup σ.toRingHom n₁ × quasiSplitUnitaryGroup σ.toRingHom n₂ //
      IsGHRegularSemisimple γ})
    (γ_G : {γ : quasiSplitUnitaryGroup σ.toRingHom n // IsRegularSemisimpleUnitary γ}) :
    endoscopicNormTransfer F E hσ hsum
        (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) γ_H) =
        Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n) γ_G ↔
      ((γ_G.1 : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).charpoly =
        ((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
          ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  change Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n) (unitaryRepOfProd hσ hsum γ_H) =
      Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n) γ_G ↔ _
  rw [Quotient.eq, stableUnitaryConjSetoid_iff,
    isStablyConjugateUnitary_iff_charpoly_eq (unitaryRepOfProd hσ hsum γ_H).2,
    charpoly_unitaryRepOfProd hσ hsum γ_H, eq_comm]

/-- **Collision criterion for endoscopic norm transfer**: two $(G, H)$-regular semisimple
endoscopic classes map to the same target stable class in $U_{E/F}(n)(F)$ if and only if the
products of their component characteristic polynomials coincide. -/
theorem endoscopicNormTransfer_eq_iff (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = n)
    (γ_H γ_H' :
      {γ : quasiSplitUnitaryGroup σ.toRingHom n₁ × quasiSplitUnitaryGroup σ.toRingHom n₂ //
        IsGHRegularSemisimple γ}) :
    endoscopicNormTransfer F E hσ hsum
        (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) γ_H) =
      endoscopicNormTransfer F E hσ hsum
        (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) γ_H') ↔
      ((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
          ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly =
        ((γ_H'.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
          ((γ_H'.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  change endoscopicNormTransfer F E hσ hsum
      (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) γ_H) =
    Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n) (unitaryRepOfProd hσ hsum γ_H') ↔ _
  rw [charpoly_endoscopicNormTransfer, charpoly_unitaryRepOfProd, eq_comm]

/-- **Swap symmetry of endoscopic norm transfer**: exchanging $(\gamma_1, \gamma_2)$ with
$(\gamma_2, \gamma_1)$ yields the exact same target stable conjugacy class in $U_{E/F}(n)(F)$. -/
theorem endoscopicNormTransfer_swap (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = n) (hsum' : n₂ + n₁ = n)
    (γ₁ : quasiSplitUnitaryGroup σ.toRingHom n₁) (γ₂ : quasiSplitUnitaryGroup σ.toRingHom n₂)
    (hγ : IsGHRegularSemisimple (γ₁, γ₂)) :
    endoscopicNormTransfer F E hσ hsum'
        (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₂ n₁)
          ⟨(γ₂, γ₁), (isGHRegularSemisimple_swap_iff (γ₁, γ₂)).mpr hγ⟩) =
      endoscopicNormTransfer F E hσ hsum
        (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) ⟨(γ₁, γ₂), hγ⟩) := by
  change endoscopicNormTransfer F E hσ hsum'
      (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₂ n₁)
        ⟨(γ₂, γ₁), (isGHRegularSemisimple_swap_iff (γ₁, γ₂)).mpr hγ⟩) =
    Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n)
      (unitaryRepOfProd hσ hsum ⟨(γ₁, γ₂), hγ⟩)
  rw [charpoly_endoscopicNormTransfer, charpoly_unitaryRepOfProd, mul_comm]

/-- Exact characterization of base-change matching under `stableThetaNormEquivStableUnitary`:
`[\delta]` matches `endoscopicNormTransfer [γ_H]` if and only if
$P_{N_2(\delta)} = P_{\gamma_1} P_{\gamma_2}$. -/
theorem endoscopicNormTransfer_baseChange_match_iff (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    {n n₁ n₂ : ℕ} (hsum : n₁ + n₂ = n)
    (γ_H : {γ : quasiSplitUnitaryGroup σ.toRingHom n₁ × quasiSplitUnitaryGroup σ.toRingHom n₂ //
      IsGHRegularSemisimple γ})
    (δ : {δ : GL (Fin n) E // IsRegularSemisimpleDelta σ.toRingHom n δ}) :
    (stableThetaNormEquivStableUnitary F E hσ n).symm
        (endoscopicNormTransfer F E hσ hsum
          (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) γ_H)) =
        Quotient.mk (stableThetaConjSetoid F E σ n) δ ↔
      (pinnedTwistedNorm σ.toRingHom n δ.1 : Matrix (Fin n) (Fin n) E).charpoly =
        ((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
          ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  rw [(stableThetaNormEquivStableUnitary F E hσ n).symm_apply_eq, eq_comm]
  change (stableThetaNormEquivStableUnitary F E hσ n)
      (Quotient.mk (stableThetaConjSetoid F E σ n) δ) =
      Quotient.mk (stableUnitaryConjSetoid σ.toRingHom n)
        (unitaryRepOfProd hσ hsum γ_H) ↔ _
  rw [charpoly_stableThetaNormEquivStableUnitary F E hσ δ,
    charpoly_unitaryRepOfProd hσ hsum γ_H, eq_comm]

/-- **Base-change matching along `stableThetaNormEquivStableUnitary`**: every $(G, H)$-regular
semisimple endoscopic class $[\gamma_H]$ matches a strongly regular semisimple stable
$\theta$-conjugacy class $[\delta]$ in $\mathrm{GL}_n(E)$ satisfying
$P_{N_2(\delta)} = P_{\gamma_1} P_{\gamma_2}$. -/
theorem endoscopicNormTransfer_baseChange_match (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) {n n₁ n₂ : ℕ}
    (hsum : n₁ + n₂ = n)
    (γ_H : {γ : quasiSplitUnitaryGroup σ.toRingHom n₁ × quasiSplitUnitaryGroup σ.toRingHom n₂ //
      IsGHRegularSemisimple γ}) :
    ∃ (δ : GL (Fin n) E) (hδ : IsRegularSemisimpleDelta σ.toRingHom n δ),
      (stableThetaNormEquivStableUnitary F E hσ n).symm
          (endoscopicNormTransfer F E hσ hsum
            (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) γ_H)) =
        Quotient.mk (stableThetaConjSetoid F E σ n) ⟨δ, hδ⟩ ∧
      (pinnedTwistedNorm σ.toRingHom n δ : Matrix (Fin n) (Fin n) E).charpoly =
        ((γ_H.1.1 : GL (Fin n₁) E) : Matrix (Fin n₁) (Fin n₁) E).charpoly *
          ((γ_H.1.2 : GL (Fin n₂) E) : Matrix (Fin n₂) (Fin n₂) E).charpoly := by
  obtain ⟨δ, hδ⟩ := Quotient.exists_rep
    ((stableThetaNormEquivStableUnitary F E hσ n).symm
      (endoscopicNormTransfer F E hσ hsum
        (Quotient.mk (stableProdUnitarySetoid σ.toRingHom n₁ n₂) γ_H)))
  refine ⟨δ.1, δ.2, hδ.symm, ?_⟩
  exact (endoscopicNormTransfer_baseChange_match_iff F E hσ hsum γ_H δ).mp hδ.symm

/-- **Classification and outer-automorphism dichotomy summary** for $U_{E/F}(n)$:
the principal elliptic class $(0, n)$ has $\mathrm{card}(\mathrm{Out}) = 1$, and every proper
elliptic endoscopic class $(p_1, p_2)$ ($1 \le p_1 \le p_2$, $p_1 + p_2 = n$) has
$\mathrm{card}(\mathrm{Out}(H, s, \xi)) = 2 \iff p_1 = p_2$ and $= 1 \iff p_1 < p_2$. -/
theorem ellipticEndoscopic_principal_and_proper_dichotomy (n : ℕ) :
    ((ellipticEndoscopicClassEquiv n
        (Quotient.mk (areIsoEndoscopicTriplesSetoid n)
          (canonicalEllipticTriple 0 n (zero_add n)))).1 = (0, n) ∧
      Nat.card (EndoscopicOut 0 n) = 1) ∧
    (∀ p₁ p₂ : ℕ, 1 ≤ p₁ → p₁ ≤ p₂ → ∀ hsum : p₁ + p₂ = n,
      (ellipticEndoscopicClassEquiv n
          (Quotient.mk (areIsoEndoscopicTriplesSetoid n)
            (canonicalEllipticTriple p₁ p₂ hsum))).1 = (p₁, p₂) ∧
      (Nat.card (EndoscopicOut p₁ p₂) = 2 ↔ p₁ = p₂) ∧
      (Nat.card (EndoscopicOut p₁ p₂) = 1 ↔ p₁ < p₂)) ∧
    (∀ c : EllipticEndoscopicClass n,
      let p := (ellipticEndoscopicClassEquiv n c).1
      (p = (0, n) ∧ Nat.card (EndoscopicOut p.1 p.2) = 1) ∨
      (1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 = n ∧
        ((p.1 = p.2 ∧ Nat.card (EndoscopicOut p.1 p.2) = 2) ∨
         (p.1 < p.2 ∧ Nat.card (EndoscopicOut p.1 p.2) = 1)))) := by
  have hprinc : Nat.card (EndoscopicOut 0 n) = 1 := by
    by_cases hn : n = 0
    · subst hn
      exact (unitaryEndoscopicOut_dichotomy 0 0).1 (Or.inr ⟨rfl, rfl⟩) |>.2.2
    · exact (unitaryEndoscopicOut_dichotomy 0 n).1 (Or.inl (Ne.symm hn)) |>.2.2
  have hproper : ∀ p₁ p₂ : ℕ, 1 ≤ p₁ → p₁ ≤ p₂ →
      (Nat.card (EndoscopicOut p₁ p₂) = 2 ↔ p₁ = p₂) ∧
      (Nat.card (EndoscopicOut p₁ p₂) = 1 ↔ p₁ < p₂) := by
    intro p₁ p₂ hp₁ hp₁₂
    constructor
    · constructor
      · intro hcard
        by_contra hne
        have h1 := ((unitaryEndoscopicOut_dichotomy p₁ p₂).1 (Or.inl hne)).2.2
        omega
      · intro heq
        exact ((unitaryEndoscopicOut_dichotomy p₁ p₂).2 ⟨heq, hp₁⟩).2
    · constructor
      · intro hcard
        have hne : p₁ ≠ p₂ := by
          rintro rfl
          have h2 := ((unitaryEndoscopicOut_dichotomy p₁ p₁).2 ⟨rfl, hp₁⟩).2
          omega
        exact lt_of_le_of_ne hp₁₂ hne
      · intro hlt
        exact ((unitaryEndoscopicOut_dichotomy p₁ p₂).1 (Or.inl (ne_of_lt hlt))).2.2
  refine ⟨⟨?_, hprinc⟩, fun p₁ p₂ hp₁ hp₁₂ hsum ↦ ⟨?_, hproper p₁ p₂ hp₁ hp₁₂⟩, fun c ↦ ?_⟩
  · rw [ellipticEndoscopicClassEquiv_apply, canonicalEllipticTriple_n₁, canonicalEllipticTriple_n₂,
      min_eq_left (Nat.zero_le n), max_eq_right (Nat.zero_le n)]
  · rw [ellipticEndoscopicClassEquiv_apply, canonicalEllipticTriple_n₁, canonicalEllipticTriple_n₂,
      min_eq_left hp₁₂, max_eq_right hp₁₂]
  · rcases ellipticEndoscopicClassEquiv n c with ⟨⟨p₁, p₂⟩, hp₁₂, hsum⟩
    dsimp only at hp₁₂ hsum ⊢
    rcases Nat.eq_zero_or_pos p₁ with rfl | hp₁
    · left
      have hp2 : p₂ = n := by omega
      subst hp2
      exact ⟨rfl, hprinc⟩
    · right
      refine ⟨hp₁, hp₁₂, hsum, ?_⟩
      rcases lt_or_eq_of_le hp₁₂ with hlt | rfl
      · right; exact ⟨hlt, (hproper p₁ p₂ hp₁ hp₁₂).2.mpr hlt⟩
      · left; exact ⟨rfl, (hproper p₁ p₁ hp₁ (le_refl _)).1.mpr rfl⟩

end EndoscopicNormCorrespondence

/-! ### 2. Concrete Non-Vacuity & Instantiated Sanity Witnesses -/

section ConcreteWitnesses

private def zmodTwoSignChar : Multiplicative (ZMod 2) →* ℤˣ where
  toFun x := if Multiplicative.toAdd x = 0 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    have h : ∀ a b : ZMod 2,
        (if a + b = 0 then (1 : ℤˣ) else -1) =
          (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
    simpa [toAdd_mul] using h (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private def zmodFourToZModTwo : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd (if (Multiplicative.toAdd x).val % 2 = 0 then 0 else 1)
  map_one' := by decide
  map_mul' x y := by
    have h : ∀ a b : ZMod 4,
        (if (a + b).val % 2 = 0 then (0 : ZMod 2) else 1) =
          (if a.val % 2 = 0 then 0 else 1) + (if b.val % 2 = 0 then 0 else 1) := by decide
    simpa [toAdd_mul, ← ofAdd_add] using h (Multiplicative.toAdd x) (Multiplicative.toAdd y)

private lemma mem_ker_zmodFour_iff (a : ZMod 4) :
    Multiplicative.ofAdd a ∈ (zmodTwoSignChar.comp zmodFourToZModTwo).ker ↔ a = 0 ∨ a = 2 := by
  have h : ∀ x : ZMod 4,
      (if (if x.val % 2 = 0 then (0 : ZMod 2) else 1) = 0 then (1 : ℤˣ) else -1) = 1 ↔
        x = 0 ∨ x = 2 := by decide
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
  dsimp only [zmodTwoSignChar, zmodFourToZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [toAdd_ofAdd, toAdd_ofAdd]
  exact h a

private def zmodFourSign : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℤˣ where
  toFun v := if Multiplicative.toAdd v.1 = 0 then 1 else -1
  map_one' := by simp
  map_mul' u v := by
    have h : ∀ a b : ZMod 4, a = 0 ∨ a = 2 → b = 0 ∨ b = 2 →
        (if a + b = 0 then (1 : ℤˣ) else -1) =
          (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
    have ha := (mem_ker_zmodFour_iff (Multiplicative.toAdd u.1)).mp
      (by simpa only [ofAdd_toAdd] using u.2)
    have hb := (mem_ker_zmodFour_iff (Multiplicative.toAdd v.1)).mp
      (by simpa only [ofAdd_toAdd] using v.2)
    simpa [toAdd_mul] using h (Multiplicative.toAdd u.1) (Multiplicative.toAdd v.1) ha hb

private noncomputable def zmodFourEndoscopicChar :
    (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ :=
  (Units.map (Int.castRingHom ℂ).toMonoidHom).comp zmodFourSign

private lemma zmodFour_w0_sq_ne_one :
    (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 ≠ 1 := fun hsq ↦ by
  have h' := congrArg Multiplicative.toAdd hsq
  revert h'
  decide

private lemma zmodFour_w0_ne_one :
    zmodTwoSignChar (zmodFourToZModTwo (Multiplicative.ofAdd (1 : ZMod 4))) ≠ 1 := by
  dsimp only [zmodTwoSignChar, zmodFourToZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]
  decide

private lemma zmodFour_w0_eq_neg_one :
    zmodTwoSignChar (zmodFourToZModTwo (Multiplicative.ofAdd (1 : ZMod 4))) = -1 := by
  dsimp only [zmodTwoSignChar, zmodFourToZModTwo, MonoidHom.coe_mk, OneHom.coe_mk]
  decide

private lemma zmodFourEndoscopicChar_conj_inv
    (v : (zmodTwoSignChar.comp zmodFourToZModTwo).ker) :
    let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    zmodFourEndoscopicChar ⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
      w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ =
      (zmodFourEndoscopicChar v)⁻¹ := by
  let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hcomm : (⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
      w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ :
      (zmodTwoSignChar.comp zmodFourToZModTwo).ker) = v := by
    apply Subtype.ext
    change w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹ = v.1
    rw [mul_comm w₀ v.1, mul_assoc, mul_inv_cancel, mul_one]
  change zmodFourEndoscopicChar
      ⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
        w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ =
    (zmodFourEndoscopicChar v)⁻¹
  rw [hcomm]
  have hu : zmodFourSign v = 1 ∨ zmodFourSign v = -1 := Int.units_eq_one_or _
  rcases hu with h1 | hm1
  · simp [zmodFourEndoscopicChar, h1]
  · simp [zmodFourEndoscopicChar, hm1]

private lemma zmodFourEndoscopicChar_w0_sq :
    let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
    zmodFourEndoscopicChar
      ⟨w₀ ^ 2, w0_sq_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀⟩ = (-1 : ℂˣ) := by
  let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hs : zmodFourSign
      ⟨w₀ ^ 2, w0_sq_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀⟩ = -1 := by
    dsimp only [zmodFourSign, w₀, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [toAdd_pow, toAdd_ofAdd]
    decide
  change (Units.map (Int.castRingHom ℂ).toMonoidHom)
      (zmodFourSign ⟨w₀ ^ 2, w0_sq_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀⟩) = -1
  rw [hs]
  exact Units.ext (by simp)

/-- **Complete $U_{E/F}(2)$ endoscopic classification and $L$-embedding witness**:
1. $\mathrm{card}(\mathcal{E}_2) = 2$, represented by the non-isomorphic triples $(0, 2)$ ($U(2)$)
   and $(1, 1)$ ($U(1) \times U(1)$);
2. $\mathrm{card}(\mathrm{Out}_{0, 2}) = 1$ and $\mathrm{card}(\mathrm{Out}_{1, 1}) = 2$;
3. Over $\Gamma = \mathbb{Z}/2\mathbb{Z}$, $W = \mathbb{Z}/4\mathbb{Z}$, and $w_0 = 1$,
   the nontrivial character $\mu$ ($\mu(w_0^2) = -1$) gives a crossed cocycle for
   $U(1) \times U(1) \to U(2)$ while $(1, 1)$ fails, $(1, 1)$ gives a crossed cocycle for
   principal $U(2) \to U(2)$ ($(2, 0)$), and in $(\mathrm{Res}_{E/F}\mathrm{GL}_2, \theta, \omega)$,
   both $\kappa = 1$ ($\varepsilon = 1, \mu = 1$) and $\kappa = \chi$ ($\varepsilon = 1, \mu$
   nontrivial) are valid crossed cocycles. -/
theorem u2_endoscopic_classification_witness :
    Nat.card (EllipticEndoscopicClass 2) = 2 ∧
    ¬ AreIsoEndoscopicTriples (canonicalEllipticTriple 0 2 rfl)
        (canonicalEllipticTriple 1 1 rfl) ∧
    Nat.card (EndoscopicOut 0 2) = 1 ∧
    Nat.card (EndoscopicOut 1 1) = 2 ∧
    ∃ (χ : Multiplicative (ZMod 2) →* ℤˣ)
      (π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2))
      (w₀ : Multiplicative (ZMod 4)) (hw₀ : χ (π w₀) ≠ 1)
      (μ : (χ.comp π).ker →* ℂˣ),
      w₀ = Multiplicative.ofAdd 1 ∧
      w₀ ^ 2 ≠ 1 ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = -1 ∧
      SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction _ χ 2) π
        (unitaryEndoscopicCocycle π χ 1 1 hw₀ μ μ) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction _ χ 2) π
        (unitaryEndoscopicCocycle π χ 1 1 hw₀ 1 1) ∧
      SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction _ χ 2) π
        (unitaryEndoscopicCocycle π χ 2 0 hw₀ 1 1) ∧
      SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (unitaryToResCocycle π χ 1 2 hw₀ 1 1) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (unitaryToResCocycle π χ 1 2 hw₀ 1 μ) ∧
      SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (unitaryToResCocycle π χ χ 2 hw₀ 1 μ) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (weilResDualGaloisAction _ χ 2) π
        (unitaryToResCocycle π χ χ 2 hw₀ 1 1) := by
  let e : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.1 + p.2 = 2 } ≃ Fin 2 :=
    { toFun := fun p ↦ if p.1.1 = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨(0, 2), by omega⟩ else ⟨(1, 1), by omega⟩
      left_inv := fun ⟨⟨a, b⟩, h1, h2⟩ ↦ by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
        · have hb : b = 2 := by omega
          subst hb; rfl
        · have hb : b = 1 := by omega
          subst hb; simp
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcard : Nat.card (EllipticEndoscopicClass 2) = 2 := by
    rw [Nat.card_congr ((ellipticEndoscopicClassEquiv 2).trans e), Nat.card_fin]
  have hnoniso : ¬ AreIsoEndoscopicTriples (canonicalEllipticTriple 0 2 rfl)
      (canonicalEllipticTriple 1 1 rfl) := by
    rw [areIsoEndoscopicTriples_iff_pair]
    simp only [canonicalEllipticTriple_n₁, canonicalEllipticTriple_n₂]
    omega
  have hout02 : Nat.card (EndoscopicOut 0 2) = 1 :=
    (ellipticEndoscopic_principal_and_proper_dichotomy 2).1.2
  have hout11 : Nat.card (EndoscopicOut 1 1) = 2 :=
    ((ellipticEndoscopic_principal_and_proper_dichotomy 2).2.1 1 1
      (le_refl 1) (le_refl 1) rfl).2.1.mpr rfl
  let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have h1_inv : ∀ v : (zmodTwoSignChar.comp zmodFourToZModTwo).ker,
      (1 : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ)
        ⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
          w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ =
      ((1 : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ) v)⁻¹ := by simp
  refine ⟨hcard, hnoniso, hout02, hout11, zmodTwoSignChar, zmodFourToZModTwo, w₀,
    zmodFour_w0_ne_one, zmodFourEndoscopicChar, rfl, zmodFour_w0_sq_ne_one,
    zmodFourEndoscopicChar_w0_sq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SemidirectProduct.IsCrossedCocycle
      (unitaryDualGaloisAction _ zmodTwoSignChar (1 + 1)) zmodFourToZModTwo
      (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 1 1 zmodFour_w0_ne_one
        zmodFourEndoscopicChar zmodFourEndoscopicChar)
    rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
    exact ⟨fun _ ↦ ⟨zmodFourEndoscopicChar_conj_inv, by simp [zmodFourEndoscopicChar_w0_sq]⟩,
      fun _ ↦ ⟨zmodFourEndoscopicChar_conj_inv, by simp [zmodFourEndoscopicChar_w0_sq]⟩⟩
  · change ¬ SemidirectProduct.IsCrossedCocycle
      (unitaryDualGaloisAction _ zmodTwoSignChar (1 + 1)) zmodFourToZModTwo
      (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 1 1 zmodFour_w0_ne_one 1 1)
    rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
    intro h
    have hb := congrArg Units.val (h.1 (le_refl 1)).2
    simp only [MonoidHom.one_apply, pow_one, Units.val_one, Units.val_neg] at hb
    norm_num at hb
  · change SemidirectProduct.IsCrossedCocycle
      (unitaryDualGaloisAction _ zmodTwoSignChar (2 + 0)) zmodFourToZModTwo
      (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 2 0 zmodFour_w0_ne_one 1 1)
    rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
    exact ⟨fun _ ↦ ⟨h1_inv, by simp⟩, fun h0 ↦ absurd h0 (by omega)⟩
  · rw [isCrossedCocycle_unitaryToResCocycle_iff]
    exact fun _ ↦ ⟨h1_inv, by simp⟩
  · rw [isCrossedCocycle_unitaryToResCocycle_iff]
    intro h
    have hb := congrArg Units.val (h (by omega)).2
    rw [zmodFourEndoscopicChar_w0_sq, MonoidHom.one_apply, mul_one, map_one] at hb
    norm_num at hb
  · rw [isCrossedCocycle_unitaryToResCocycle_iff]
    intro _
    refine ⟨zmodFourEndoscopicChar_conj_inv, ?_⟩
    rw [zmodFourEndoscopicChar_w0_sq, one_mul, zmodFour_w0_eq_neg_one]
    exact Units.ext (by simp)
  · rw [isCrossedCocycle_unitaryToResCocycle_iff]
    intro h
    have hb := congrArg Units.val (h (by omega)).2
    rw [MonoidHom.one_apply, one_mul, zmodFour_w0_eq_neg_one] at hb
    norm_num at hb

/-- **Complete $U_{E/F}(3)$ endoscopic classification and $L$-embedding witness**:
1. $\mathrm{card}(\mathcal{E}_3) = 2$, represented by the non-isomorphic triples $(0, 3)$ ($U(3)$)
   and $(1, 2)$ ($U(1) \times U(2)$);
2. $\mathrm{card}(\mathrm{Out}_{0, 3}) = \mathrm{card}(\mathrm{Out}_{1, 2}) =
   \mathrm{card}(\mathrm{Out}_{2, 1}) = 1$;
3. Over $\Gamma = \mathbb{Z}/2\mathbb{Z}$, $W = \mathbb{Z}/4\mathbb{Z}$, and $w_0 = 1$, for
   $U(2) \times U(1) \to U(3)$ ($n_1 = 2, n_2 = 1$), $(\mu_1, \mu_2) = (\mu, 1)$ gives a valid
   crossed cocycle (showing the trivial character $1$ is allowed on the $U(1)$ factor since
   $(-1)^{3 - 1} = 1$, while $\mu(w_0^2) = -1$ handles $U(2)$), whereas $(1, 1)$ fails on $U(2)$;
   for principal $U(3) \to U(3)$ ($(3, 0)$), trivial $(1, 1)$ is allowed. -/
theorem u3_endoscopic_classification_witness :
    Nat.card (EllipticEndoscopicClass 3) = 2 ∧
    ¬ AreIsoEndoscopicTriples (canonicalEllipticTriple 0 3 rfl)
        (canonicalEllipticTriple 1 2 rfl) ∧
    Nat.card (EndoscopicOut 0 3) = 1 ∧
    Nat.card (EndoscopicOut 1 2) = 1 ∧
    Nat.card (EndoscopicOut 2 1) = 1 ∧
    ∃ (χ : Multiplicative (ZMod 2) →* ℤˣ)
      (π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2))
      (w₀ : Multiplicative (ZMod 4)) (hw₀ : χ (π w₀) ≠ 1)
      (μ : (χ.comp π).ker →* ℂˣ),
      w₀ = Multiplicative.ofAdd 1 ∧
      w₀ ^ 2 ≠ 1 ∧
      μ ⟨w₀ ^ 2, w0_sq_mem_ker π χ w₀⟩ = -1 ∧
      SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction _ χ 3) π
        (unitaryEndoscopicCocycle π χ 2 1 hw₀ μ 1) ∧
      ¬ SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction _ χ 3) π
        (unitaryEndoscopicCocycle π χ 2 1 hw₀ 1 1) ∧
      SemidirectProduct.IsCrossedCocycle (unitaryDualGaloisAction _ χ 3) π
        (unitaryEndoscopicCocycle π χ 3 0 hw₀ 1 1) := by
  let e : { p : ℕ × ℕ // p.1 ≤ p.2 ∧ p.1 + p.2 = 3 } ≃ Fin 2 :=
    { toFun := fun p ↦ if p.1.1 = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨(0, 3), by omega⟩ else ⟨(1, 2), by omega⟩
      left_inv := fun ⟨⟨a, b⟩, h1, h2⟩ ↦ by
        rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
        · have hb : b = 3 := by omega
          subst hb; rfl
        · have hb : b = 2 := by omega
          subst hb; simp
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcard : Nat.card (EllipticEndoscopicClass 3) = 2 := by
    rw [Nat.card_congr ((ellipticEndoscopicClassEquiv 3).trans e), Nat.card_fin]
  have hnoniso : ¬ AreIsoEndoscopicTriples (canonicalEllipticTriple 0 3 rfl)
      (canonicalEllipticTriple 1 2 rfl) := by
    rw [areIsoEndoscopicTriples_iff_pair]
    simp only [canonicalEllipticTriple_n₁, canonicalEllipticTriple_n₂]
    omega
  have hout03 : Nat.card (EndoscopicOut 0 3) = 1 :=
    (ellipticEndoscopic_principal_and_proper_dichotomy 3).1.2
  have hout12 : Nat.card (EndoscopicOut 1 2) = 1 :=
    ((ellipticEndoscopic_principal_and_proper_dichotomy 3).2.1 1 2
      (le_refl 1) (by omega) rfl).2.2.mpr (by omega)
  have hout21 : Nat.card (EndoscopicOut 2 1) = 1 :=
    ((unitaryEndoscopicOut_dichotomy 2 1).1 (Or.inl (by omega))).2.2
  let w₀ : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have h1_inv : ∀ v : (zmodTwoSignChar.comp zmodFourToZModTwo).ker,
      (1 : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ)
        ⟨w₀ * (v : Multiplicative (ZMod 4)) * w₀⁻¹,
          w0_conj_mem_ker zmodFourToZModTwo zmodTwoSignChar w₀ v⟩ =
      ((1 : (zmodTwoSignChar.comp zmodFourToZModTwo).ker →* ℂˣ) v)⁻¹ := by simp
  refine ⟨hcard, hnoniso, hout03, hout12, hout21, zmodTwoSignChar, zmodFourToZModTwo, w₀,
    zmodFour_w0_ne_one, zmodFourEndoscopicChar, rfl, zmodFour_w0_sq_ne_one,
    zmodFourEndoscopicChar_w0_sq, ?_, ?_, ?_⟩
  · change SemidirectProduct.IsCrossedCocycle
      (unitaryDualGaloisAction _ zmodTwoSignChar (2 + 1)) zmodFourToZModTwo
      (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 2 1 zmodFour_w0_ne_one
        zmodFourEndoscopicChar 1)
    rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
    exact ⟨fun _ ↦ ⟨zmodFourEndoscopicChar_conj_inv, by simp [zmodFourEndoscopicChar_w0_sq]⟩,
      fun _ ↦ ⟨h1_inv, by simp⟩⟩
  · change ¬ SemidirectProduct.IsCrossedCocycle
      (unitaryDualGaloisAction _ zmodTwoSignChar (2 + 1)) zmodFourToZModTwo
      (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 2 1 zmodFour_w0_ne_one 1 1)
    rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
    intro h
    have hb := congrArg Units.val (h.1 (by omega)).2
    simp only [MonoidHom.one_apply, pow_one, Units.val_one, Units.val_neg] at hb
    norm_num at hb
  · change SemidirectProduct.IsCrossedCocycle
      (unitaryDualGaloisAction _ zmodTwoSignChar (3 + 0)) zmodFourToZModTwo
      (unitaryEndoscopicCocycle zmodFourToZModTwo zmodTwoSignChar 3 0 zmodFour_w0_ne_one 1 1)
    rw [isCrossedCocycle_unitaryEndoscopicCocycle_iff]
    exact ⟨fun _ ↦ ⟨h1_inv, by simp⟩, fun h0 ↦ absurd h0 (by omega)⟩

/-- Norm-one unit subgroup $\{u \in E^\times \mid \sigma(u) u = 1\}$ attached to a ring
endomorphism $\sigma : E \to+* E$. -/
def normOneUnits {E : Type*} [CommRing E] (σ : E →+* E) : Subgroup Eˣ where
  carrier := {u : Eˣ | σ (u : E) * (u : E) = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul] at ha hb ⊢
    calc σ (a : E) * σ (b : E) * ((a : E) * (b : E))
        = (σ (a : E) * (a : E)) * (σ (b : E) * (b : E)) := by ring
      _ = 1 := by rw [ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have hmul : (σ ((a⁻¹ : Eˣ) : E) * ((a⁻¹ : Eˣ) : E)) * (σ (a : E) * (a : E)) = 1 := by
      calc (σ ((a⁻¹ : Eˣ) : E) * ((a⁻¹ : Eˣ) : E)) * (σ (a : E) * (a : E))
          = (σ ((a⁻¹ : Eˣ) : E) * σ (a : E)) * (((a⁻¹ : Eˣ) : E) * (a : E)) := by ring
        _ = σ (((a⁻¹ : Eˣ) : E) * (a : E)) * (((a⁻¹ : Eˣ) : E) * (a : E)) := by rw [← map_mul]
        _ = σ 1 * 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        _ = 1 := by simp
    simpa [ha] using hmul

/-- Membership characterization for `normOneUnits`. -/
@[simp, grind =]
theorem mem_normOneUnits_iff {E : Type*} [CommRing E] (σ : E →+* E) (u : Eˣ) :
    u ∈ normOneUnits σ ↔ σ (u : E) * (u : E) = 1 :=
  Iff.rfl

private lemma gl1_val_mul_inv {E : Type*} [CommRing E] (g : GL (Fin 1) E) :
    (g : Matrix (Fin 1) (Fin 1) E) 0 0 *
      ((g⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 = 1 := by
  have h := congrFun (congrFun g.val_inv 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_one] using h

private lemma gl1_inv_mul_val {E : Type*} [CommRing E] (g : GL (Fin 1) E) :
    ((g⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 *
      (g : Matrix (Fin 1) (Fin 1) E) 0 0 = 1 := by
  have h := congrFun (congrFun g.inv_val 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_one] using h

private lemma gl1_mul_00 {E : Type*} [CommRing E] (g h : GL (Fin 1) E) :
    ((g * h : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 =
      (g : Matrix (Fin 1) (Fin 1) E) 0 0 * (h : Matrix (Fin 1) (Fin 1) E) 0 0 := by
  simp [Matrix.mul_apply]

/-- Canonical multiplicative isomorphism $U_{E/F}(1) \simeq^* \mathrm{normOneUnits}\,\sigma$
sending a $1 \times 1$ unitary matrix to its $(0, 0)$-entry. -/
def u1EquivNormOneUnits {E : Type*} [CommRing E] (σ : E →+* E) :
    quasiSplitUnitaryGroup σ 1 ≃* normOneUnits σ where
  toFun γ :=
    ⟨⟨((γ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0,
      (((γ : GL (Fin 1) E)⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0,
      gl1_val_mul_inv (γ : GL (Fin 1) E), gl1_inv_mul_val (γ : GL (Fin 1) E)⟩, by
      have hm := (mem_quasiSplitUnitaryGroup_iff σ 1 (γ : GL (Fin 1) E)).mp γ.2
      have h00 := congrFun (congrFun hm 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_one, pinnedAntidiagMatrix_apply] using h00⟩
  invFun u :=
    ⟨TauCeti.diagGL (fun _ ↦ (u : Eˣ)), by
      rw [mem_quasiSplitUnitaryGroup_iff]
      ext i j
      fin_cases i; fin_cases j
      have hu := (mem_normOneUnits_iff σ u.1).mp u.2
      simpa [Matrix.mul_apply, Fin.sum_univ_one, TauCeti.diagGL_coe,
        pinnedAntidiagMatrix_apply] using hu⟩
  left_inv γ := by
    apply Subtype.ext; apply Units.ext; ext i j
    fin_cases i; fin_cases j
    simp
  right_inv u := by
    apply Subtype.ext; apply Units.ext
    simp
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext; apply Units.ext
    exact gl1_mul_00 (γ₁ : GL (Fin 1) E) (γ₂ : GL (Fin 1) E)

/-- Evaluation of `u1EquivNormOneUnits` on the $(0, 0)$-entry. -/
@[simp, grind =]
theorem coe_u1EquivNormOneUnits {E : Type*} [CommRing E] (σ : E →+* E)
    (γ : quasiSplitUnitaryGroup σ 1) :
    (((u1EquivNormOneUnits σ γ : normOneUnits σ) : Eˣ) : E) =
      ((γ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 := by
  unfold u1EquivNormOneUnits
  rfl

/-- Inverse of `u1EquivNormOneUnits` acts by `TauCeti.diagGL`. -/
@[simp, grind =]
theorem coe_u1EquivNormOneUnits_symm {E : Type*} [CommRing E] (σ : E →+* E)
    (u : normOneUnits σ) :
    (((u1EquivNormOneUnits σ).symm u : quasiSplitUnitaryGroup σ 1) : GL (Fin 1) E) =
      TauCeti.diagGL (fun _ : Fin 1 ↦ (u : Eˣ)) := by
  unfold u1EquivNormOneUnits
  rfl

/-- **Rank-$1$ Hilbert 90 norm matching** (valid in all characteristics):
1. For every $\delta \in \mathrm{GL}_1(E)$, $(N_2(\delta))_{0,0} = \delta_{0,0} /
\sigma(\delta_{0,0})$;
2. Every $\gamma \in U_{E/F}(1)(F)$ equals $N_2(\delta)$ for some $\delta \in \mathrm{GL}_1(E)$. -/
theorem u1_hilbert90_norm_matching (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1) :
    (∀ δ : GL (Fin 1) E,
      (pinnedTwistedNorm σ.toRingHom 1 δ : Matrix (Fin 1) (Fin 1) E) 0 0 =
        (δ : Matrix (Fin 1) (Fin 1) E) 0 0 / σ ((δ : Matrix (Fin 1) (Fin 1) E) 0 0)) ∧
    (∀ γ ∈ quasiSplitUnitaryGroup σ.toRingHom 1,
      ∃ δ : GL (Fin 1) E, pinnedTwistedNorm σ.toRingHom 1 δ = γ) := by
  constructor
  · intro δ
    rw [pinnedTwistedNorm_def, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one,
      pinnedTheta_apply]
    have hinv : ((δ⁻¹ : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) 0 0 =
        ((δ : Matrix (Fin 1) (Fin 1) E) 0 0)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (gl1_inv_mul_val δ)
    simp [Fin.rev_zero, hinv, div_eq_mul_inv]
  · intro γ hγ
    refine exists_delta_twistedNorm_eq_of_mem_quasiSplitUnitaryGroup F E hσ hγ ?_
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    exact Polynomial.separable_X_sub_C

/-- **Concrete $\mathbb{C}/\mathbb{R}$ rank-$1$ Hilbert 90 witness**: $\delta = (1 + i)$ maps to
$\gamma = (i) \in U(1)(\mathbb{R})$ with $N_2(\delta) = \gamma$ and
`stableThetaNormEquivStableUnitary` matching $[\delta] \mapsto [\gamma]$. -/
theorem u1_hilbert90_norm_matching_witness :
    ∃ (hq : Algebra.IsQuadraticExtension ℝ ℂ) (hσ : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1)
      (δ : GL (Fin 1) ℂ) (γ : quasiSplitUnitaryGroup (starRingEnd ℂ) 1)
      (hδ : IsRegularSemisimpleDelta (starRingEnd ℂ) 1 δ)
      (hγ : IsRegularSemisimpleUnitary γ),
      let : Algebra.IsQuadraticExtension ℝ ℂ := hq
      (δ : Matrix (Fin 1) (Fin 1) ℂ) = !![1 + Complex.I] ∧
      ((γ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) = !![Complex.I] ∧
      pinnedTwistedNorm (starRingEnd ℂ) 1 δ = (γ : GL (Fin 1) ℂ) ∧
      stableThetaNormEquivStableUnitary ℝ ℂ hσ 1
          (Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 1) ⟨δ, hδ⟩) =
        Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 1) ⟨γ, hγ⟩ := by
  obtain ⟨hq, hσ, δ₁, γ₁, hδ₁, hγ₁, _, _, _, _, _, _, _, _,
    hδ_eq, hγ_eq, hnorm, hbij, _⟩ :=
    twistedNormBijection_u1_u2_witness
  exact ⟨hq, hσ, δ₁, γ₁, hδ₁, hγ₁, hδ_eq, hγ_eq, hnorm, hbij⟩

private noncomputable def u2TorusMatrix (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) •
    !![a + b, Complex.I * (a - b);
       -Complex.I * (a - b), a + b]

private lemma u2TorusMatrix_one : u2TorusMatrix 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u2TorusMatrix] <;> norm_num

private lemma u2TorusMatrix_mul (a₁ a₂ b₁ b₂ : ℂ) :
    u2TorusMatrix a₁ a₂ * u2TorusMatrix b₁ b₂ = u2TorusMatrix (a₁ * b₁) (a₂ * b₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u2TorusMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf
  all_goals
    simp [Complex.I_sq]
    ring

private lemma u2TorusMatrix_conj_transpose (a b : ℂ) :
    ((u2TorusMatrix a b).map (starRingEnd ℂ))ᵀ =
      u2TorusMatrix (starRingEnd ℂ a) (starRingEnd ℂ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [u2TorusMatrix, map_ofNat, Complex.conj_I]

private lemma u2TorusMatrix_comm_antidiag (a b : ℂ) :
    u2TorusMatrix a b * pinnedAntidiagMatrix ℂ 2 =
      pinnedAntidiagMatrix ℂ 2 * u2TorusMatrix a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [u2TorusMatrix, Matrix.mul_apply, Fin.sum_univ_two, pinnedAntidiagMatrix_apply]

/-- Explicit injective torus embedding
$U(1)(\mathbb{R}) \times U(1)(\mathbb{R}) \hookrightarrow U_{\mathbb{C}/\mathbb{R}}(2)(\mathbb{R})$
sending $(z_1, z_2)$ to $\frac{1}{2}\begin{pmatrix} z_1 + z_2 & i(z_1 - z_2) \\
-i(z_1 - z_2) & z_1 + z_2 \end{pmatrix}$. -/
noncomputable def u2CompactTorusEmbed :
    normOneUnits (starRingEnd ℂ) × normOneUnits (starRingEnd ℂ) →*
      quasiSplitUnitaryGroup (starRingEnd ℂ) 2 where
  toFun z :=
    let g : GL (Fin 2) ℂ :=
      { val := u2TorusMatrix ((z.1 : ℂˣ) : ℂ) ((z.2 : ℂˣ) : ℂ)
        inv := u2TorusMatrix (((z.1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) (((z.2 : ℂˣ)⁻¹ : ℂˣ) : ℂ)
        val_inv := by rw [u2TorusMatrix_mul]; simp [u2TorusMatrix_one]
        inv_val := by rw [u2TorusMatrix_mul]; simp [u2TorusMatrix_one] }
    ⟨g, by
      rw [mem_quasiSplitUnitaryGroup_iff]
      have hz1 : starRingEnd ℂ ((z.1 : ℂˣ) : ℂ) = (((z.1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) := by
        rw [Units.val_inv_eq_inv_val]
        exact eq_inv_of_mul_eq_one_left ((mem_normOneUnits_iff _ _).mp z.1.2)
      have hz2 : starRingEnd ℂ ((z.2 : ℂˣ) : ℂ) = (((z.2 : ℂˣ)⁻¹ : ℂˣ) : ℂ) := by
        rw [Units.val_inv_eq_inv_val]
        exact eq_inv_of_mul_eq_one_left ((mem_normOneUnits_iff _ _).mp z.2.2)
      change ((u2TorusMatrix ((z.1 : ℂˣ) : ℂ) ((z.2 : ℂˣ) : ℂ)).map (starRingEnd ℂ))ᵀ *
          pinnedAntidiagMatrix ℂ 2 * u2TorusMatrix ((z.1 : ℂˣ) : ℂ) ((z.2 : ℂˣ) : ℂ) =
        pinnedAntidiagMatrix ℂ 2
      rw [u2TorusMatrix_conj_transpose, hz1, hz2, Matrix.mul_assoc,
        ← u2TorusMatrix_comm_antidiag, ← Matrix.mul_assoc,
        u2TorusMatrix_mul, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel,
        Units.val_one, u2TorusMatrix_one, Matrix.one_mul]⟩
  map_one' := by
    apply Subtype.ext; apply Units.ext
    exact u2TorusMatrix_one
  map_mul' z w := by
    apply Subtype.ext; apply Units.ext
    exact (u2TorusMatrix_mul ((z.1 : ℂˣ) : ℂ) ((z.2 : ℂˣ) : ℂ)
      ((w.1 : ℂˣ) : ℂ) ((w.2 : ℂˣ) : ℂ)).symm

/-- Matrix evaluation of `u2CompactTorusEmbed`. -/
@[simp, grind =]
theorem coe_u2CompactTorusEmbed
    (z : normOneUnits (starRingEnd ℂ) × normOneUnits (starRingEnd ℂ)) :
    ((u2CompactTorusEmbed z : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (1 / 2 : ℂ) •
        !![((z.1 : ℂˣ) : ℂ) + ((z.2 : ℂˣ) : ℂ),
           Complex.I * (((z.1 : ℂˣ) : ℂ) - ((z.2 : ℂˣ) : ℂ));
           -Complex.I * (((z.1 : ℂˣ) : ℂ) - ((z.2 : ℂˣ) : ℂ)),
           ((z.1 : ℂˣ) : ℂ) + ((z.2 : ℂˣ) : ℂ)] := by
  unfold u2CompactTorusEmbed u2TorusMatrix
  rfl

/-- `u2CompactTorusEmbed` is injective. -/
theorem u2CompactTorusEmbed_injective : Function.Injective u2CompactTorusEmbed := by
  rintro ⟨z₁, z₂⟩ ⟨w₁, w₂⟩ heq
  have hm := congrArg
    (fun g : quasiSplitUnitaryGroup (starRingEnd ℂ) 2 ↦
      ((g : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) heq
  have h00 := congrFun (congrFun hm 0) 0
  have h01 := congrFun (congrFun hm 0) 1
  simp only [coe_u2CompactTorusEmbed, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at h00 h01
  have hsum : ((z₁ : ℂˣ) : ℂ) + ((z₂ : ℂˣ) : ℂ) = ((w₁ : ℂˣ) : ℂ) + ((w₂ : ℂˣ) : ℂ) := by
    linear_combination 2 * h00
  have hdiff_i : Complex.I * (((z₁ : ℂˣ) : ℂ) - ((z₂ : ℂˣ) : ℂ)) =
      Complex.I * (((w₁ : ℂˣ) : ℂ) - ((w₂ : ℂˣ) : ℂ)) := by
    linear_combination 2 * h01
  have hdiff : ((z₁ : ℂˣ) : ℂ) - ((z₂ : ℂˣ) : ℂ) = ((w₁ : ℂˣ) : ℂ) - ((w₂ : ℂˣ) : ℂ) :=
    mul_left_cancel₀ Complex.I_ne_zero hdiff_i
  have hz1 : ((z₁ : ℂˣ) : ℂ) = ((w₁ : ℂˣ) : ℂ) := by linear_combination (hsum + hdiff) / 2
  have hz2 : ((z₂ : ℂˣ) : ℂ) = ((w₂ : ℂˣ) : ℂ) := by linear_combination (hsum - hdiff) / 2
  exact Prod.ext (Subtype.ext (Units.ext hz1)) (Subtype.ext (Units.ext hz2))

/-- Characteristic polynomial of `u2CompactTorusEmbed (z₁, z₂)` is
$(X - z_1)(X - z_2)$. -/
theorem charpoly_u2CompactTorusEmbed
    (z : normOneUnits (starRingEnd ℂ) × normOneUnits (starRingEnd ℂ)) :
    ((u2CompactTorusEmbed z : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (X - C ((z.1 : ℂˣ) : ℂ)) * (X - C ((z.2 : ℂˣ) : ℂ)) := by
  rw [coe_u2CompactTorusEmbed, Matrix.charpoly_fin_two]
  let M : Matrix (Fin 2) (Fin 2) ℂ :=
    (1 / 2 : ℂ) •
      !![((z.1 : ℂˣ) : ℂ) + ((z.2 : ℂˣ) : ℂ),
         Complex.I * (((z.1 : ℂˣ) : ℂ) - ((z.2 : ℂˣ) : ℂ));
         -Complex.I * (((z.1 : ℂˣ) : ℂ) - ((z.2 : ℂˣ) : ℂ)),
         ((z.1 : ℂˣ) : ℂ) + ((z.2 : ℂˣ) : ℂ)]
  have htr : M.trace = ((z.1 : ℂˣ) : ℂ) + ((z.2 : ℂˣ) : ℂ) := by
    simp [M, Matrix.trace, Fin.sum_univ_two]
    ring
  have hdt : M.det = ((z.1 : ℂˣ) : ℂ) * ((z.2 : ℂˣ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  change X ^ 2 - C M.trace * X + C M.det = _
  rw [htr, hdt, map_add, map_mul]
  ring

private lemma separable_mul_linear_of_ne_loc {E : Type*} [Field E] {a b : E} (hab : a ≠ b) :
    ((X - C a) * (X - C b)).Separable := by
  refine (Polynomial.separable_X_sub_C).mul (Polynomial.separable_X_sub_C) ?_
  refine ⟨C (b - a)⁻¹, -C (b - a)⁻¹, ?_⟩
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  calc C (b - a)⁻¹ * (X - C a) + -C (b - a)⁻¹ * (X - C b)
      = C (b - a)⁻¹ * C (b - a) := by rw [map_sub]; ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hba, C_1]

/-- **Concrete anisotropic torus endoscopic matching witness** over $\mathbb{C}/\mathbb{R}$:
evaluating `u2CompactTorusEmbed` at $(i, (3 + 4i)/5)$ produces $\gamma_1, \gamma_2 \in U(1)$ with
$(\gamma_1, \gamma_2)$ $(G, H)$-regular semisimple, $\gamma_G = \mathrm{u2CompactTorusEmbed}(z_1,
z_2) \in U(2)$, and $\delta = \begin{pmatrix} 3 + 2i & -i \\ i & 3 + 2i \end{pmatrix}$ such that
1. $N_2(\delta) = \gamma_G$,
2. `endoscopicNormTransfer` maps $[(\gamma_1, \gamma_2)]$ to $[\gamma_G]$ with
   $P_{\gamma_G} = P_{\gamma_1} P_{\gamma_2} = (X - i)(X - (3 + 4i)/5)$,
3. `(stableThetaNormEquivStableUnitary hσ 2).symm [γ_G] = [δ]`,
4. $[(\gamma_1, \gamma_2)] \ne [(\gamma_1, 1)]$ in `Quotient (stableProdUnitarySetoid _ 1 1)`. -/
theorem u2_anisotropic_torus_endoscopic_matching_witness :
    ∃ (hq : Algebra.IsQuadraticExtension ℝ ℂ) (hσ : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1)
      (z₁ z₂ : normOneUnits (starRingEnd ℂ))
      (γ₁ γ₂ : quasiSplitUnitaryGroup (starRingEnd ℂ) 1)
      (hGH : IsGHRegularSemisimple (γ₁, γ₂))
      (hGH' : IsGHRegularSemisimple (γ₁, (1 : quasiSplitUnitaryGroup (starRingEnd ℂ) 1)))
      (γ_G : quasiSplitUnitaryGroup (starRingEnd ℂ) 2)
      (hγ_G : IsRegularSemisimpleUnitary γ_G)
      (δ : GL (Fin 2) ℂ)
      (hδ : IsRegularSemisimpleDelta (starRingEnd ℂ) 2 δ),
      let : Algebra.IsQuadraticExtension ℝ ℂ := hq
      ((z₁ : ℂˣ) : ℂ) = Complex.I ∧
      ((z₂ : ℂˣ) : ℂ) = (3 + 4 * Complex.I) / 5 ∧
      γ₁ = (u1EquivNormOneUnits (starRingEnd ℂ)).symm z₁ ∧
      γ₂ = (u1EquivNormOneUnits (starRingEnd ℂ)).symm z₂ ∧
      γ_G = u2CompactTorusEmbed (z₁, z₂) ∧
      (δ : Matrix (Fin 2) (Fin 2) ℂ) =
        !![3 + 2 * Complex.I, -Complex.I; Complex.I, 3 + 2 * Complex.I] ∧
      pinnedTwistedNorm (starRingEnd ℂ) 2 δ = (γ_G : GL (Fin 2) ℂ) ∧
      endoscopicNormTransfer ℝ ℂ hσ (by norm_num : 1 + 1 = 2)
          (Quotient.mk (stableProdUnitarySetoid (starRingEnd ℂ) 1 1) ⟨(γ₁, γ₂), hGH⟩) =
        Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 2) ⟨γ_G, hγ_G⟩ ∧
      ((γ_G : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        ((γ₁ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).charpoly *
          ((γ₂ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).charpoly ∧
      ((γ_G : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        (X - C Complex.I) * (X - C ((3 + 4 * Complex.I) / 5)) ∧
      (stableThetaNormEquivStableUnitary ℝ ℂ hσ 2).symm
          (Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 2) ⟨γ_G, hγ_G⟩) =
        Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ, hδ⟩ ∧
      Quotient.mk (stableProdUnitarySetoid (starRingEnd ℂ) 1 1) ⟨(γ₁, γ₂), hGH⟩ ≠
        Quotient.mk (stableProdUnitarySetoid (starRingEnd ℂ) 1 1) ⟨(γ₁, 1), hGH'⟩ := by
  obtain ⟨hq, hσ, _, _, _, _, δ₂, _, γ₂_w, _, hδ₂, hγ₂_w, _, _,
    _, _, _, _, _, hδ₂_eq, hγ₂_w_eq, hnorm₂, _, _, _, _, _, _, _, _, _⟩ :=
    twistedNormBijection_u1_u2_witness
  let : Algebra.IsQuadraticExtension ℝ ℂ := hq
  have hz1_norm : starRingEnd ℂ Complex.I * Complex.I = 1 := by
    rw [Complex.conj_I]; ring_nf; simp [Complex.I_sq]
  have hz2_ne : (3 + 4 * Complex.I) / 5 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hz2_norm : starRingEnd ℂ ((3 + 4 * Complex.I) / 5) * ((3 + 4 * Complex.I) / 5) = 1 := by
    simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    norm_num
  let z₁ : normOneUnits (starRingEnd ℂ) := ⟨Units.mk0 Complex.I Complex.I_ne_zero, hz1_norm⟩
  let z₂ : normOneUnits (starRingEnd ℂ) := ⟨Units.mk0 ((3 + 4 * Complex.I) / 5) hz2_ne, hz2_norm⟩
  let γ₁ : quasiSplitUnitaryGroup (starRingEnd ℂ) 1 := (u1EquivNormOneUnits (starRingEnd ℂ)).symm z₁
  let γ₂ : quasiSplitUnitaryGroup (starRingEnd ℂ) 1 := (u1EquivNormOneUnits (starRingEnd ℂ)).symm z₂
  have hγ₁_char : ((γ₁ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).charpoly = X - C Complex.I := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    simp [γ₁, z₁]
  have hγ₂_char : ((γ₂ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).charpoly =
      X - C ((3 + 4 * Complex.I) / 5) := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    simp [γ₂, z₂]
  have h1_char : (((1 : quasiSplitUnitaryGroup (starRingEnd ℂ) 1) : GL (Fin 1) ℂ) :
      Matrix (Fin 1) (Fin 1) ℂ).charpoly = X - C 1 := by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
    simp
  have heig_ne : Complex.I ≠ (3 + 4 * Complex.I) / 5 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have heig_one : Complex.I ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
  have hGH : IsGHRegularSemisimple (γ₁, γ₂) := by
    rw [isGHRegularSemisimple_iff, hγ₁_char, hγ₂_char]
    exact separable_mul_linear_of_ne_loc heig_ne
  have hGH' : IsGHRegularSemisimple (γ₁, (1 : quasiSplitUnitaryGroup (starRingEnd ℂ) 1)) := by
    rw [isGHRegularSemisimple_iff, hγ₁_char, h1_char]
    exact separable_mul_linear_of_ne_loc heig_one
  let γ_G : quasiSplitUnitaryGroup (starRingEnd ℂ) 2 := u2CompactTorusEmbed (z₁, z₂)
  have hγ_G_char : ((γ_G : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      (X - C Complex.I) * (X - C ((3 + 4 * Complex.I) / 5)) :=
    charpoly_u2CompactTorusEmbed (z₁, z₂)
  have hγ_G_char_prod : ((γ_G : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
      ((γ₁ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).charpoly *
        ((γ₂ : GL (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ).charpoly := by
    rw [hγ_G_char, hγ₁_char, hγ₂_char]
  have hγ_G_srs : IsRegularSemisimpleUnitary γ_G := by
    rw [isRegularSemisimpleUnitary_iff, isStronglyRegularSemisimple_iff, hγ_G_char]
    exact separable_mul_linear_of_ne_loc heig_ne
  have hγ_G_eq_w : (γ_G : GL (Fin 2) ℂ) = (γ₂_w : GL (Fin 2) ℂ) := by
    apply Units.ext
    rw [hγ₂_w_eq]
    ext i j
    change ((u2CompactTorusEmbed (z₁, z₂) : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) i j = _
    rw [coe_u2CompactTorusEmbed]
    fin_cases i <;> fin_cases j <;>
      simp [z₁, z₂] <;>
      ring_nf
    all_goals simp [Complex.I_sq]; ring
  have hnorm_G : pinnedTwistedNorm (starRingEnd ℂ) 2 δ₂ = (γ_G : GL (Fin 2) ℂ) :=
    hnorm₂.trans hγ_G_eq_w.symm
  have htrans : endoscopicNormTransfer ℝ ℂ hσ (by norm_num : 1 + 1 = 2)
      (Quotient.mk (stableProdUnitarySetoid (starRingEnd ℂ) 1 1) ⟨(γ₁, γ₂), hGH⟩) =
      Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 2) ⟨γ_G, hγ_G_srs⟩ :=
    (charpoly_endoscopicNormTransfer ℝ ℂ hσ (by norm_num : 1 + 1 = 2)
      ⟨(γ₁, γ₂), hGH⟩ ⟨γ_G, hγ_G_srs⟩).mpr hγ_G_char_prod
  have hmatch : (stableThetaNormEquivStableUnitary ℝ ℂ hσ 2).symm
      (Quotient.mk (stableUnitaryConjSetoid (starRingEnd ℂ) 2) ⟨γ_G, hγ_G_srs⟩) =
      Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂, hδ₂⟩ := by
    rw [← htrans]
    have hδ₂' : IsRegularSemisimpleDelta Complex.conjAe.toRingHom 2 δ₂ := hδ₂
    change _ = Quotient.mk (stableThetaConjSetoid ℝ ℂ Complex.conjAe 2) ⟨δ₂, hδ₂'⟩
    refine (endoscopicNormTransfer_baseChange_match_iff ℝ ℂ hσ (by norm_num : 1 + 1 = 2)
      ⟨(γ₁, γ₂), hGH⟩ ⟨δ₂, hδ₂'⟩).mpr ?_
    change (pinnedTwistedNorm (starRingEnd ℂ) 2 δ₂ : Matrix (Fin 2) (Fin 2) ℂ).charpoly = _
    rw [hnorm_G, hγ_G_char_prod]
  have hne : Quotient.mk (stableProdUnitarySetoid (starRingEnd ℂ) 1 1) ⟨(γ₁, γ₂), hGH⟩ ≠
      Quotient.mk (stableProdUnitarySetoid (starRingEnd ℂ) 1 1) ⟨(γ₁, 1), hGH'⟩ := by
    intro hqeq
    have hst := (stableProdUnitarySetoid_iff (starRingEnd ℂ) 1 1 _ _).mp (Quotient.exact hqeq)
    have hch := ((isStablyConjugate_prod_iff_charpoly_eq hGH).mp hst).2
    rw [hγ₂_char, h1_char] at hch
    have hev := congrArg (Polynomial.eval (1 : ℂ)) hch
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self] at hev
    have him := congrArg Complex.im hev
    simp at him
  exact ⟨hq, hσ, z₁, z₂, γ₁, γ₂, hGH, hGH', γ_G, hγ_G_srs, δ₂, hδ₂,
    rfl, rfl, rfl, rfl, rfl, hδ₂_eq, hnorm_G, htrans, hγ_G_char_prod, hγ_G_char, hmatch, hne⟩

end ConcreteWitnesses

end UnitaryEndoscopy
