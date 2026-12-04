module

public import PaperLib.NumberTheory.UnitaryShimura.RallisPolarization

import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Doubling Double Cosets, Anisotropic Single-Orbit Decomposition, and Sharpness

Building on `PaperLib.NumberTheory.UnitaryShimura.RallisPolarization`, this module establishes
the orbital decomposition of $P_{\mathrm{Sieg}} \backslash \mathrm{U}(W \oplus W^-) / (\mathrm{U}(W)
\times \mathrm{U}(W))$ following S. Rallis (1984, *Compositio Mathematica* 51, 333-399) and
I. Piatetski-Shapiro and S. Rallis (1987, *Lecture Notes in Mathematics* 1254, Springer-Verlag,
Part A, Section 1):

1. Double coset kernel and range isomorphisms for the lower-left block $C(g)$, canonical open
   Bruhat cell factorization $g = p \cdot w_{\mathrm{Sieg}} \cdot u_{\mathrm{Sieg}}(C^{-1} D)$ and
   uniqueness, and right-coset uniqueness on the open doubling cell.
2. Unitary graph characterization of factor-transverse maximal isotropic subspaces, radical
   vanishing on both factors when $(E^n, J)$ is anisotropic, and the single double coset theorem
   $\mathrm{U}_\sigma(J^\square) = P_{W^\Delta} \cdot \iota_J(\mathrm{U}_\sigma(J) \times
   \mathrm{U}_\sigma(J))$ for anisotropic forms.
3. Concrete definite ground producers over $(\mathbb{C}, \overline{\,\cdot\,})$ and split hyperbolic
   multi-orbit sharpness when anisotropy is dropped.

## Main declarations

* `UnitaryShimura.RallisDoubling.siegelWeylMatrix`, `UnitaryShimura.RallisDoubling.graphSubspace`,
  `UnitaryShimura.RallisDoubling.IsAnisotropicForm`,
  `UnitaryShimura.RallisDoubling.lowerLeftBlock_parabolic_mul`,
  `UnitaryShimura.RallisDoubling.kerLowerLeftBlockEquiv`,
  `UnitaryShimura.RallisDoubling.rangeLowerLeftBlockEquiv`.
* `UnitaryShimura.RallisDoubling.openBruhat_factorization`,
  `UnitaryShimura.RallisDoubling.openBruhat_unique`,
  `UnitaryShimura.RallisDoubling.openDoubling_rightCoset_unique`.
* `UnitaryShimura.RallisDoubling.isotropic_graph_characterization`,
  `UnitaryShimura.RallisDoubling.anisotropic_inter_firstFactor_eq_bot`,
  `UnitaryShimura.RallisDoubling.anisotropic_inter_secondFactor_eq_bot`,
  `UnitaryShimura.RallisDoubling.anisotropic_maximal_isotropic_eq_graph`,
  `UnitaryShimura.RallisDoubling.anisotropic_single_double_coset`.
* `UnitaryShimura.RallisDoubling.weightedRankTwoGram`,
  `UnitaryShimura.RallisDoubling.isAnisotropicForm_unitRankOneGram`,
  `UnitaryShimura.RallisDoubling.isAnisotropicForm_weightedRankTwoGram`,
  `UnitaryShimura.RallisDoubling.hyperbolicRankTwoGram`,
  `UnitaryShimura.RallisDoubling.hyperbolicBoundaryMatrix`,
  `UnitaryShimura.RallisDoubling.isUnitaryMatrix_hyperbolicBoundaryMatrix`,
  `UnitaryShimura.RallisDoubling.hyperbolicBoundaryMatrix_not_in_openDoublingOrbit`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace UnitaryShimura.RallisDoubling

/-! ### 1. Double Coset Orbit Invariants, Open Bruhat Cell, and Right-Coset Uniqueness -/

variable {E : Type*} [CommRing E]

/-- The Siegel Weyl involution $w_{\mathrm{Sieg}} = \begin{psmallmatrix} 0 & I \\ I & 0
\end{psmallmatrix}$. -/
def siegelWeylMatrix (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks 0 1 1 0

/-- Definitional formula for `UnitaryShimura.RallisDoubling.siegelWeylMatrix`. -/
theorem siegelWeylMatrix_def (n : Type*) [DecidableEq n] :
    siegelWeylMatrix (E := E) n = Matrix.fromBlocks 0 1 1 0 := rfl

/-- Involution identity $w_{\mathrm{Sieg}}^2 = I$ and unitary preservation of `splitSiegelGram J`.
-/
theorem siegelWeylMatrix_mul_self_and_unitary {n : Type*} [Fintype n] [DecidableEq n]
    (σ : E →+* E) (J : Matrix n n E) :
    siegelWeylMatrix (E := E) n * siegelWeylMatrix (E := E) n = 1 ∧
      IsUnitaryMatrix σ (splitSiegelGram J) (siegelWeylMatrix (E := E) n) := by
  constructor
  · rw [siegelWeylMatrix_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.mul_zero, add_zero]
    exact Matrix.fromBlocks_one
  · rw [isUnitaryMatrix_iff, splitSiegelGram_def, siegelWeylMatrix_def,
      sigmaConjTranspose_fromBlocks, sigmaConjTranspose_zero, sigmaConjTranspose_one,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

/-- Graph subspace $\Gamma(T) = \{\mathrm{Sum.elim}(w, T w) : w \in E^n\} \le E^{n \oplus n}$ of a
matrix $T \in \mathrm{Mat}_{n \times n}(E)$. -/
def graphSubspace {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n E) :
    Submodule E (n ⊕ n → E) :=
  Submodule.map (Matrix.mulVecLin (diagBlockMatrix 1 T)) (diagSubspace (E := E) (n := n))

/-- Membership characterization for `UnitaryShimura.RallisDoubling.graphSubspace`. -/
@[scoped simp, scoped grind =]
theorem mem_graphSubspace_iff {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n E)
    {z : n ⊕ n → E} :
    z ∈ graphSubspace T ↔ z ∘ Sum.inr = T.mulVec (z ∘ Sum.inl) := by
  rw [graphSubspace, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw⟩ := (LinearMap.mem_range).mp hy
    rw [← hw, diagEmbed_apply]
    change ((diagBlockMatrix 1 T).mulVec (Sum.elim w w)) ∘ Sum.inr =
      T.mulVec (((diagBlockMatrix 1 T).mulVec (Sum.elim w w)) ∘ Sum.inl)
    rw [diagBlockMatrix_def, Matrix.fromBlocks_mulVec]
    simp
  · intro hz
    have hd : diagEmbed (z ∘ Sum.inl) ∈ diagSubspace (E := E) (n := n) := by
      rw [mem_diagSubspace_iff, diagEmbed_apply]
      simp
    refine ⟨diagEmbed (z ∘ Sum.inl), hd, ?_⟩
    rw [Matrix.mulVecLin_apply, diagEmbed_apply, diagBlockMatrix_def, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero, zero_add]
    ext k
    cases k with
    | inl _ => rfl
    | inr i => exact (congrFun hz i).symm

/-- Predicate that $(E^n, J)$ is anisotropic: every nonzero vector has nonzero self-pairing. -/
def IsAnisotropicForm {n : Type*} [Fintype n] (σ : E →+* E) (J : Matrix n n E) : Prop :=
  ∀ w : n → E, w ≠ 0 → sesqPairing σ J w w ≠ 0

/-- Under left and right multiplication by Siegel parabolic block matrices, the lower-left block
transforms by $C(p_1 g p_2) = D_1 C(g) A_2$. -/
theorem lowerLeftBlock_parabolic_mul {n : Type*} [Fintype n]
    (A₁ B₁ D₁ A₂ B₂ D₂ : Matrix n n E) (g : Matrix (n ⊕ n) (n ⊕ n) E) :
    lowerLeftBlock
        (Matrix.fromBlocks A₁ B₁ 0 D₁ * g * Matrix.fromBlocks A₂ B₂ 0 D₂) =
      D₁ * lowerLeftBlock g * A₂ := by
  ext i j
  simp [lowerLeftBlock_apply, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_mul]

/-- Double-coset kernel invariance: when $\det D_1, \det A_2 \in E^\times$, right multiplication by
$A_2$ gives a canonical $E$-linear isomorphism $\ker(D_1 C A_2) \simeq_E \ker C$. -/
noncomputable def kerLowerLeftBlockEquiv {n : Type*} [Fintype n] [DecidableEq n]
    {D₁ A₂ : Matrix n n E} (hD₁ : IsUnit D₁.det) (hA₂ : IsUnit A₂.det) (C : Matrix n n E) :
    LinearMap.ker (Matrix.mulVecLin (D₁ * C * A₂)) ≃ₗ[E] LinearMap.ker (Matrix.mulVecLin C) where
  toFun v :=
    ⟨A₂.mulVec v.1, by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hv : (D₁ * (C * A₂)).mulVec v.1 = 0 := by
        rw [← Matrix.mul_assoc]
        exact LinearMap.mem_ker.mp v.2
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hv
      calc
        C.mulVec (A₂.mulVec v.1) = (D₁⁻¹ * D₁).mulVec (C.mulVec (A₂.mulVec v.1)) := by
          rw [Matrix.nonsing_inv_mul D₁ hD₁, Matrix.one_mulVec]
        _ = D₁⁻¹.mulVec (D₁.mulVec (C.mulVec (A₂.mulVec v.1))) := by
          rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero]⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add A₂ x.1 y.1)
  map_smul' r x := Subtype.ext (Matrix.mulVec_smul A₂ r x.1)
  invFun w :=
    ⟨A₂⁻¹.mulVec w.1, by
      have hw : C.mulVec w.1 = 0 := LinearMap.mem_ker.mp w.2
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      calc
        (D₁ * C * A₂).mulVec (A₂⁻¹.mulVec w.1)
          = ((D₁ * C) * (A₂ * A₂⁻¹)).mulVec w.1 := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = D₁.mulVec (C.mulVec w.1) := by
          rw [Matrix.mul_nonsing_inv A₂ hA₂, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw, Matrix.mulVec_zero]⟩
  left_inv v := by
    apply Subtype.ext
    change A₂⁻¹.mulVec (A₂.mulVec v.1) = v.1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A₂ hA₂, Matrix.one_mulVec]
  right_inv w := by
    apply Subtype.ext
    change A₂.mulVec (A₂⁻¹.mulVec w.1) = w.1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A₂ hA₂, Matrix.one_mulVec]

/-- Double-coset range invariance: when $\det D_1, \det A_2 \in E^\times$, left multiplication by
$D_1$ gives a canonical $E$-linear isomorphism $\mathrm{im}\,C \simeq_E \mathrm{im}(D_1 C A_2)$. -/
noncomputable def rangeLowerLeftBlockEquiv {n : Type*} [Fintype n] [DecidableEq n]
    {D₁ A₂ : Matrix n n E} (hD₁ : IsUnit D₁.det) (hA₂ : IsUnit A₂.det) (C : Matrix n n E) :
    LinearMap.range (Matrix.mulVecLin C) ≃ₗ[E]
      LinearMap.range (Matrix.mulVecLin (D₁ * C * A₂)) where
  toFun y :=
    ⟨D₁.mulVec y.1, by
      rcases y.2 with ⟨x, hx⟩
      refine ⟨A₂⁻¹.mulVec x, ?_⟩
      change (D₁ * C * A₂).mulVec (A₂⁻¹.mulVec x) = D₁.mulVec y.1
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv A₂ hA₂, Matrix.mul_one, ← Matrix.mulVec_mulVec, ← hx]
      rfl⟩
  map_add' x y := Subtype.ext (Matrix.mulVec_add D₁ x.1 y.1)
  map_smul' r x := Subtype.ext (Matrix.mulVec_smul D₁ r x.1)
  invFun z :=
    ⟨D₁⁻¹.mulVec z.1, by
      rcases z.2 with ⟨x, hx⟩
      refine ⟨A₂.mulVec x, ?_⟩
      change C.mulVec (A₂.mulVec x) = D₁⁻¹.mulVec z.1
      calc
        C.mulVec (A₂.mulVec x)
          = (D₁⁻¹ * D₁ * C * A₂).mulVec x := by
          rw [Matrix.nonsing_inv_mul D₁ hD₁, Matrix.one_mul, ← Matrix.mulVec_mulVec]
        _ = D₁⁻¹.mulVec ((D₁ * C * A₂).mulVec x) := by
          rw [Matrix.mul_assoc D₁⁻¹ D₁ C, Matrix.mul_assoc D₁⁻¹ (D₁ * C) A₂,
            ← Matrix.mulVec_mulVec]
        _ = D₁⁻¹.mulVec z.1 := by rw [← hx, Matrix.mulVecLin_apply]⟩
  left_inv y := by
    apply Subtype.ext
    change D₁⁻¹.mulVec (D₁.mulVec y.1) = y.1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D₁ hD₁, Matrix.one_mulVec]
  right_inv z := by
    apply Subtype.ext
    change D₁.mulVec (D₁⁻¹.mulVec z.1) = z.1
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D₁ hD₁, Matrix.one_mulVec]

/-- **Open Bruhat Cell Factorization**: every $g = \begin{psmallmatrix} A & B \\ C & D
\end{psmallmatrix} \in \mathrm{U}_\sigma(J_{\mathrm{split}})$ with $\det C \in E^\times$ factors
canonically as $g = p \cdot w_{\mathrm{Sieg}} \cdot u_{\mathrm{Sieg}}(C^{-1} D)$ with $p$ Siegel
block upper-triangular and unitary. -/
theorem openBruhat_factorization {n : Type*} [Fintype n] [DecidableEq n] {σ : E ≃+* E}
    {J A B C D : Matrix n n E} (hdetJ : IsUnit J.det) (hdetC : IsUnit C.det)
    (hg : IsUnitaryMatrix (σ : E →+* E) (splitSiegelGram J) (Matrix.fromBlocks A B C D)) :
    let U := C⁻¹ * D
    let p := Matrix.fromBlocks (B - A * U) A 0 C
    Matrix.fromBlocks A B C D = p * siegelWeylMatrix n * siegelUnipotentMatrix U ∧
      IsSiegelParabolicBlock p ∧
      IsUnitaryMatrix (σ : E →+* E) (splitSiegelGram J) p ∧
      J * U + sigmaConjTranspose (σ : E →+* E) U * J = 0 := by
  intro U p
  have hS_inv : splitSiegelGram J * Matrix.fromBlocks 0 J⁻¹ J⁻¹ 0 = 1 := by
    rw [splitSiegelGram_def, Matrix.fromBlocks_multiply]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_nonsing_inv J hdetJ]
    exact Matrix.fromBlocks_one
  set g := Matrix.fromBlocks A B C D
  have hg_inv_S : g * Matrix.fromBlocks 0 J⁻¹ J⁻¹ 0 * sigmaConjTranspose (σ : E →+* E) g =
      Matrix.fromBlocks 0 J⁻¹ J⁻¹ 0 := by
    set Sinv := Matrix.fromBlocks (0 : Matrix n n E) J⁻¹ J⁻¹ 0
    have hleft : (sigmaConjTranspose (σ : E →+* E) g * splitSiegelGram J) * (g * Sinv) = 1 := by
      calc
        (sigmaConjTranspose (σ : E →+* E) g * splitSiegelGram J) * (g * Sinv)
          = (sigmaConjTranspose (σ : E →+* E) g * splitSiegelGram J * g) * Sinv := by
          simp only [Matrix.mul_assoc]
        _ = splitSiegelGram J * Sinv := by rw [(isUnitaryMatrix_iff _ _ _).mp hg]
        _ = 1 := hS_inv
    have hright : (g * Sinv) * (sigmaConjTranspose (σ : E →+* E) g * splitSiegelGram J) = 1 :=
      mul_eq_one_comm.mp hleft
    calc
      g * Sinv * sigmaConjTranspose (σ : E →+* E) g
        = g * Sinv * sigmaConjTranspose (σ : E →+* E) g * (splitSiegelGram J * Sinv) := by
        rw [hS_inv, Matrix.mul_one]
      _ = ((g * Sinv) * (sigmaConjTranspose (σ : E →+* E) g * splitSiegelGram J)) * Sinv := by
        simp only [Matrix.mul_assoc]
      _ = Sinv := by rw [hright, Matrix.one_mul]
  have hCD : C * J⁻¹ * sigmaConjTranspose (σ : E →+* E) D +
      D * J⁻¹ * sigmaConjTranspose (σ : E →+* E) C = 0 := by
    rw [sigmaConjTranspose_fromBlocks, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply] at hg_inv_S
    simp only [Matrix.mul_zero, zero_add, add_zero] at hg_inv_S
    ext i j
    simpa [Matrix.fromBlocks, add_comm] using congrFun (congrFun hg_inv_S (Sum.inr i)) (Sum.inr j)
  have hU_skew : J * U + sigmaConjTranspose (σ : E →+* E) U * J = 0 := by
    have hCstar_det : IsUnit (sigmaConjTranspose (σ : E →+* E) C).det := by
      rw [det_sigmaConjTranspose]
      exact hdetC.map (σ : E →+* E)
    set Cstar := sigmaConjTranspose (σ : E →+* E) C
    have hstep : J * C⁻¹ * (C * J⁻¹ * sigmaConjTranspose (σ : E →+* E) D +
        D * J⁻¹ * Cstar) * Cstar⁻¹ * J = 0 := by
      rw [hCD, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul] at hstep
    have h1 : J * C⁻¹ * (C * J⁻¹ * sigmaConjTranspose (σ : E →+* E) D) * Cstar⁻¹ * J =
        sigmaConjTranspose (σ : E →+* E) U * J := by
      calc
        J * C⁻¹ * (C * J⁻¹ * sigmaConjTranspose (σ : E →+* E) D) * Cstar⁻¹ * J
          = J * (C⁻¹ * C) * J⁻¹ *
              (sigmaConjTranspose (σ : E →+* E) D * sigmaConjTranspose (σ : E →+* E) C⁻¹) * J := by
          rw [← sigmaConjTranspose_nonsing_inv σ C hdetC]
          simp only [Matrix.mul_assoc]
        _ = (J * J⁻¹) * sigmaConjTranspose (σ : E →+* E) U * J := by
          rw [Matrix.nonsing_inv_mul C hdetC, Matrix.mul_one, ← sigmaConjTranspose_mul]
        _ = sigmaConjTranspose (σ : E →+* E) U * J := by
          rw [Matrix.mul_nonsing_inv J hdetJ, Matrix.one_mul]
    have h2 : J * C⁻¹ * (D * J⁻¹ * Cstar) * Cstar⁻¹ * J = J * U := by
      calc
        J * C⁻¹ * (D * J⁻¹ * Cstar) * Cstar⁻¹ * J
          = J * U * J⁻¹ * (Cstar * Cstar⁻¹) * J := by simp only [U, Matrix.mul_assoc]
        _ = J * U * (J⁻¹ * J) := by
          rw [Matrix.mul_nonsing_inv Cstar hCstar_det, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
        _ = J * U := by rw [Matrix.nonsing_inv_mul J hdetJ, Matrix.mul_one]
    rw [h1, h2, add_comm] at hstep
    exact hstep
  have hfac : g = p * siegelWeylMatrix n * siegelUnipotentMatrix U := by
    dsimp only [g, p, U]
    rw [siegelWeylMatrix_def, siegelUnipotentMatrix_def, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add, add_zero]
    have hCU : C * (C⁻¹ * D) = D := by
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv C hdetC, Matrix.one_mul]
    rw [hCU, add_sub_cancel]
  have hp_eq : p = g * siegelUnipotentMatrix (-U) * siegelWeylMatrix n := by
    calc
      p = p * (siegelWeylMatrix n * siegelWeylMatrix n) := by
        rw [(siegelWeylMatrix_mul_self_and_unitary (σ : E →+* E) J).1, Matrix.mul_one]
      _ = ((p * siegelWeylMatrix n * siegelUnipotentMatrix U) * siegelUnipotentMatrix (-U)) *
            siegelWeylMatrix n := by
        rw [Matrix.mul_assoc (p * siegelWeylMatrix n), ← siegelUnipotentMatrix_add,
          add_neg_cancel, siegelUnipotentMatrix_zero, Matrix.mul_one, Matrix.mul_assoc]
      _ = g * siegelUnipotentMatrix (-U) * siegelWeylMatrix n := by rw [← hfac]
  have hu_neg : IsUnitaryMatrix (σ : E →+* E) (splitSiegelGram J) (siegelUnipotentMatrix (-U)) := by
    rw [isUnitaryMatrix_siegelUnipotentMatrix_iff, Matrix.mul_neg, sigmaConjTranspose_neg,
      Matrix.neg_mul, ← neg_add, hU_skew, neg_zero]
  refine ⟨hfac, (isSiegelParabolicBlock_iff _).mpr fun _ _ ↦ rfl, ?_, hU_skew⟩
  rw [hp_eq]
  exact (hg.mul hu_neg).mul (siegelWeylMatrix_mul_self_and_unitary (σ : E →+* E) J).2

/-- **Uniqueness of the Open Bruhat Factorization**: if
$p_1 w_{\mathrm{Sieg}} u_{\mathrm{Sieg}}(U_1) = p_2 w_{\mathrm{Sieg}} u_{\mathrm{Sieg}}(U_2)$
with $p_1, p_2$ block upper-triangular and invertible, then $U_1 = U_2$ and $p_1 = p_2$. -/
theorem openBruhat_unique {n : Type*} [Fintype n] [DecidableEq n]
    {A₁ B₁ D₁ A₂ B₂ D₂ U₁ U₂ : Matrix n n E} (hA₂ : IsUnit A₂.det) (hD₂ : IsUnit D₂.det)
    (heq : Matrix.fromBlocks A₁ B₁ 0 D₁ * siegelWeylMatrix n * siegelUnipotentMatrix U₁ =
      Matrix.fromBlocks A₂ B₂ 0 D₂ * siegelWeylMatrix n * siegelUnipotentMatrix U₂) :
    U₁ = U₂ ∧ Matrix.fromBlocks A₁ B₁ 0 D₁ = Matrix.fromBlocks A₂ B₂ 0 D₂ := by
  set p₁ := Matrix.fromBlocks A₁ B₁ 0 D₁
  set p₂ := Matrix.fromBlocks A₂ B₂ 0 D₂
  set p₂inv := Matrix.fromBlocks A₂⁻¹ (-A₂⁻¹ * B₂ * D₂⁻¹) 0 D₂⁻¹
  have hp₂_inv : p₂inv * p₂ = 1 := by
    dsimp only [p₂inv, p₂]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add,
      Matrix.nonsing_inv_mul A₂ hA₂, Matrix.nonsing_inv_mul D₂ hD₂]
    have htop : A₂⁻¹ * B₂ + -A₂⁻¹ * B₂ * D₂⁻¹ * D₂ = 0 := by
      rw [Matrix.mul_assoc (-A₂⁻¹ * B₂) D₂⁻¹ D₂, Matrix.nonsing_inv_mul D₂ hD₂, Matrix.mul_one,
        Matrix.neg_mul, add_neg_cancel]
    rw [htop]
    exact Matrix.fromBlocks_one
  have hrel : p₂inv * p₁ =
      siegelWeylMatrix n * siegelUnipotentMatrix (U₂ - U₁) * siegelWeylMatrix n := by
    have hmul := congrArg (fun M ↦ p₂inv * M * siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n) heq
    dsimp only [p₁, p₂] at hmul
    have hu1 : siegelUnipotentMatrix U₁ * siegelUnipotentMatrix (-U₁) = 1 := by
      rw [← siegelUnipotentMatrix_add, add_neg_cancel, siegelUnipotentMatrix_zero]
    have hu2 : siegelUnipotentMatrix U₂ * siegelUnipotentMatrix (-U₁) =
        siegelUnipotentMatrix (U₂ - U₁) := by
      rw [← siegelUnipotentMatrix_add, sub_eq_add_neg]
    have hw : siegelWeylMatrix (E := E) n * siegelWeylMatrix (E := E) n = 1 :=
      (siegelWeylMatrix_mul_self_and_unitary (RingHom.id E) 0).1
    have hlhs : p₂inv * (p₁ * siegelWeylMatrix n * siegelUnipotentMatrix U₁) *
        siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n = p₂inv * p₁ := by
      calc
        p₂inv * (p₁ * siegelWeylMatrix n * siegelUnipotentMatrix U₁) *
            siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n
          = p₂inv * p₁ * siegelWeylMatrix n *
              (siegelUnipotentMatrix U₁ * siegelUnipotentMatrix (-U₁)) * siegelWeylMatrix n := by
          simp only [Matrix.mul_assoc]
        _ = p₂inv * p₁ * (siegelWeylMatrix n * siegelWeylMatrix n) := by
          rw [hu1, Matrix.mul_one, Matrix.mul_assoc]
        _ = p₂inv * p₁ := by rw [hw, Matrix.mul_one]
    have hrhs : p₂inv * (p₂ * siegelWeylMatrix n * siegelUnipotentMatrix U₂) *
        siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n =
          siegelWeylMatrix n * siegelUnipotentMatrix (U₂ - U₁) * siegelWeylMatrix n := by
      calc
        p₂inv * (p₂ * siegelWeylMatrix n * siegelUnipotentMatrix U₂) *
            siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n
          = (p₂inv * p₂) * siegelWeylMatrix n *
              (siegelUnipotentMatrix U₂ * siegelUnipotentMatrix (-U₁)) * siegelWeylMatrix n := by
          simp only [Matrix.mul_assoc]
        _ = siegelWeylMatrix n * siegelUnipotentMatrix (U₂ - U₁) * siegelWeylMatrix n := by
          rw [hp₂_inv, Matrix.one_mul, hu2]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hU : U₁ = U₂ := by
    have hlow := congrArg lowerLeftBlock hrel
    dsimp only [p₂inv, p₁] at hlow
    rw [Matrix.fromBlocks_multiply, lowerLeftBlock_fromBlocks, siegelWeylMatrix_def,
      siegelUnipotentMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply,
      lowerLeftBlock_fromBlocks] at hlow
    simp only [Matrix.zero_mul, add_zero, Matrix.one_mul, Matrix.mul_zero, Matrix.mul_one,
      zero_add] at hlow
    exact (sub_eq_zero.mp hlow.symm).symm
  refine ⟨hU, ?_⟩
  subst hU
  have hright_inv : (siegelWeylMatrix n * siegelUnipotentMatrix U₁) *
      (siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n) = 1 := by
    calc
      (siegelWeylMatrix n * siegelUnipotentMatrix U₁) *
          (siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n)
        = siegelWeylMatrix n * (siegelUnipotentMatrix U₁ * siegelUnipotentMatrix (-U₁)) *
            siegelWeylMatrix n := by
        simp only [Matrix.mul_assoc]
      _ = siegelWeylMatrix n * siegelWeylMatrix n := by
        rw [← siegelUnipotentMatrix_add, add_neg_cancel, siegelUnipotentMatrix_zero, Matrix.mul_one]
      _ = 1 := (siegelWeylMatrix_mul_self_and_unitary (RingHom.id E) 0).1
  calc
    p₁ = (p₁ * siegelWeylMatrix n * siegelUnipotentMatrix U₁) *
          (siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n) := by
      rw [Matrix.mul_assoc p₁, Matrix.mul_assoc p₁, hright_inv, Matrix.mul_one]
    _ = (p₂ * siegelWeylMatrix n * siegelUnipotentMatrix U₁) *
          (siegelUnipotentMatrix (-U₁) * siegelWeylMatrix n) := by rw [heq]
    _ = p₂ := by rw [Matrix.mul_assoc p₂, Matrix.mul_assoc p₂, hright_inv, Matrix.mul_one]

end UnitaryShimura.RallisDoubling

/-! ### 2. Anisotropic Single-Orbit Theorem and Hyperbolic Sharpness -/

namespace UnitaryShimura.RallisDoubling

variable {E : Type*} [Field E]

/-- Over a field $E$, any invertible matrix mapping $W^\Delta$ into $W^\Delta$ maps $W^\Delta$
bijectively onto $W^\Delta$, so $p z \in W^\Delta \iff z \in W^\Delta$. -/
private lemma mem_diagSubspace_mulVec_iff_of_stabilizes {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix.GeneralLinearGroup (n ⊕ n) E}
    (hp : ∀ z ∈ diagSubspace (E := E) (n := n),
      (p : Matrix (n ⊕ n) (n ⊕ n) E).mulVec z ∈ diagSubspace (E := E) (n := n))
    (z : n ⊕ n → E) :
    (p : Matrix (n ⊕ n) (n ⊕ n) E).mulVec z ∈ diagSubspace (E := E) (n := n) ↔
      z ∈ diagSubspace (E := E) (n := n) := by
  refine ⟨?_, hp z⟩
  intro hpz
  let pMat : Matrix (n ⊕ n) (n ⊕ n) E := p
  let pinvMat : Matrix (n ⊕ n) (n ⊕ n) E := ↑p⁻¹
  have hinv_p : pinvMat * pMat = 1 := Units.inv_mul p
  let f : (n → E) →ₗ[E] (n → E) :=
    { toFun := fun w ↦ (pMat.mulVec (diagEmbed w)) ∘ Sum.inl
      map_add' := fun u v ↦ by
        ext i
        change (pMat.mulVec (diagEmbed (u + v))) (Sum.inl i) =
          (pMat.mulVec (diagEmbed u)) (Sum.inl i) + (pMat.mulVec (diagEmbed v)) (Sum.inl i)
        rw [map_add, Matrix.mulVec_add, Pi.add_apply]
      map_smul' := fun c u ↦ by
        ext i
        change (pMat.mulVec (diagEmbed (c • u))) (Sum.inl i) =
          c • (pMat.mulVec (diagEmbed u)) (Sum.inl i)
        rw [map_smul, Matrix.mulVec_smul, Pi.smul_apply] }
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hmem : pMat.mulVec (diagEmbed w) ∈ diagSubspace (E := E) (n := n) :=
      hp (diagEmbed w) ⟨w, rfl⟩
    have hinr : (pMat.mulVec (diagEmbed w)) ∘ Sum.inr = 0 := by
      rw [← mem_diagSubspace_iff.mp hmem]
      exact hw
    have hp0 : pMat.mulVec (diagEmbed w) = 0 := by
      ext k
      cases k with
      | inl i => exact congrFun hw i
      | inr i => exact congrFun hinr i
    have hdw0 : diagEmbed w = 0 := by
      calc
        diagEmbed w = (pinvMat * pMat).mulVec (diagEmbed w) := by rw [hinv_p, Matrix.one_mulVec]
        _ = pinvMat.mulVec (pMat.mulVec (diagEmbed w)) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hp0, Matrix.mulVec_zero]
    ext i
    have h0 := congrFun hdw0 (Sum.inl i)
    rw [diagEmbed_apply] at h0
    exact h0
  have hpz_eq := mem_diagSubspace_iff.mp hpz
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hfinj ((pMat.mulVec z) ∘ Sum.inl)
  have hmem_w : pMat.mulVec (diagEmbed w) ∈ diagSubspace (E := E) (n := n) :=
    hp (diagEmbed w) ⟨w, rfl⟩
  have hpeq : pMat.mulVec (diagEmbed w) = pMat.mulVec z := by
    ext k
    cases k with
    | inl i => exact congrFun hw i
    | inr i =>
      have hw_inl : (pMat.mulVec (diagEmbed w)) (Sum.inl i) = (pMat.mulVec z) (Sum.inl i) :=
        congrFun hw i
      have hw_inr : (pMat.mulVec (diagEmbed w)) (Sum.inr i) =
          (pMat.mulVec (diagEmbed w)) (Sum.inl i) :=
        (congrFun (mem_diagSubspace_iff.mp hmem_w) i).symm
      have hz_inr : (pMat.mulVec z) (Sum.inr i) = (pMat.mulVec z) (Sum.inl i) :=
        (congrFun hpz_eq i).symm
      exact hw_inr.trans (hw_inl.trans hz_inr.symm)
  have hzeq : z = diagEmbed w := by
    calc
      z = (pinvMat * pMat).mulVec z := by rw [hinv_p, Matrix.one_mulVec]
      _ = pinvMat.mulVec (pMat.mulVec z) := by rw [← Matrix.mulVec_mulVec]
      _ = pinvMat.mulVec (pMat.mulVec (diagEmbed w)) := by rw [hpeq]
      _ = diagEmbed w := by rw [Matrix.mulVec_mulVec, hinv_p, Matrix.one_mulVec]
  rw [hzeq, mem_diagSubspace_iff, diagEmbed_apply]
  simp

/-- **Right-Coset Uniqueness on the Open Doubling Cell**: if $p_1, p_2 \in \mathrm{GL}_{2n}(E)$
stabilize $W^\Delta$ and $p_1 \iota_{\mathrm{mat}}(1, -1) \iota_{\mathrm{mat}}(h_1, 1) =
p_2 \iota_{\mathrm{mat}}(1, -1) \iota_{\mathrm{mat}}(h_2, 1)$ for $h_1, h_2 \in \mathrm{GL}_n(E)$,
then $h_1 = h_2$. -/
theorem openDoubling_rightCoset_unique {n : Type*} [Fintype n] [DecidableEq n]
    {p₁ p₂ : Matrix.GeneralLinearGroup (n ⊕ n) E} {h₁ h₂ : Matrix.GeneralLinearGroup n E}
    (hp₁ : ∀ z ∈ diagSubspace (E := E) (n := n),
      (p₁ : Matrix (n ⊕ n) (n ⊕ n) E).mulVec z ∈ diagSubspace (E := E) (n := n))
    (hp₂ : ∀ z ∈ diagSubspace (E := E) (n := n),
      (p₂ : Matrix (n ⊕ n) (n ⊕ n) E).mulVec z ∈ diagSubspace (E := E) (n := n))
    (heq : (p₁ : Matrix (n ⊕ n) (n ⊕ n) E) * diagBlockMatrix 1 (-1) *
        diagBlockMatrix (h₁ : Matrix n n E) 1 =
      (p₂ : Matrix (n ⊕ n) (n ⊕ n) E) * diagBlockMatrix 1 (-1) *
        diagBlockMatrix (h₂ : Matrix n n E) 1) :
    h₁ = h₂ := by
  have hprod : (p₁ : Matrix (n ⊕ n) (n ⊕ n) E) *
      diagBlockMatrix ((h₁ : Matrix n n E) * (↑h₂⁻¹ : Matrix n n E)) 1 =
        (p₂ : Matrix (n ⊕ n) (n ⊕ n) E) := by
    have hmul := congrArg (fun M ↦ M * diagBlockMatrix (↑h₂⁻¹ : Matrix n n E) 1 *
      diagBlockMatrix 1 (-1)) heq
    have hlhs : ((p₁ : Matrix (n ⊕ n) (n ⊕ n) E) * diagBlockMatrix 1 (-1) *
        diagBlockMatrix (h₁ : Matrix n n E) 1) *
        diagBlockMatrix (↑h₂⁻¹ : Matrix n n E) 1 * diagBlockMatrix 1 (-1) =
          (p₁ : Matrix (n ⊕ n) (n ⊕ n) E) *
            diagBlockMatrix ((h₁ : Matrix n n E) * (↑h₂⁻¹ : Matrix n n E)) 1 := by
      calc
        ((p₁ : Matrix (n ⊕ n) (n ⊕ n) E) * diagBlockMatrix 1 (-1) *
            diagBlockMatrix (h₁ : Matrix n n E) 1) *
            diagBlockMatrix (↑h₂⁻¹ : Matrix n n E) 1 * diagBlockMatrix 1 (-1)
          = (p₁ : Matrix (n ⊕ n) (n ⊕ n) E) *
              (diagBlockMatrix 1 (-1) * diagBlockMatrix (h₁ : Matrix n n E) 1 *
                diagBlockMatrix (↑h₂⁻¹ : Matrix n n E) 1 * diagBlockMatrix 1 (-1)) := by
          simp only [Matrix.mul_assoc]
        _ = (p₁ : Matrix (n ⊕ n) (n ⊕ n) E) *
              diagBlockMatrix ((h₁ : Matrix n n E) * (↑h₂⁻¹ : Matrix n n E)) 1 := by
          rw [← diagBlockMatrix_mul, ← diagBlockMatrix_mul, ← diagBlockMatrix_mul]
          simp
    have hrhs : ((p₂ : Matrix (n ⊕ n) (n ⊕ n) E) * diagBlockMatrix 1 (-1) *
        diagBlockMatrix (h₂ : Matrix n n E) 1) *
        diagBlockMatrix (↑h₂⁻¹ : Matrix n n E) 1 * diagBlockMatrix 1 (-1) =
          (p₂ : Matrix (n ⊕ n) (n ⊕ n) E) := by
      calc
        ((p₂ : Matrix (n ⊕ n) (n ⊕ n) E) * diagBlockMatrix 1 (-1) *
            diagBlockMatrix (h₂ : Matrix n n E) 1) *
            diagBlockMatrix (↑h₂⁻¹ : Matrix n n E) 1 * diagBlockMatrix 1 (-1)
          = (p₂ : Matrix (n ⊕ n) (n ⊕ n) E) *
              (diagBlockMatrix 1 (-1) * diagBlockMatrix (h₂ : Matrix n n E) 1 *
                diagBlockMatrix (↑h₂⁻¹ : Matrix n n E) 1 * diagBlockMatrix 1 (-1)) := by
          simp only [Matrix.mul_assoc]
        _ = (p₂ : Matrix (n ⊕ n) (n ⊕ n) E) := by
          rw [← diagBlockMatrix_mul, ← diagBlockMatrix_mul, ← diagBlockMatrix_mul]
          simp [diagBlockMatrix_one]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hstab : ∀ z ∈ diagSubspace (E := E) (n := n),
      (diagBlockMatrix ((h₁ : Matrix n n E) * (↑h₂⁻¹ : Matrix n n E)) 1).mulVec z ∈
        diagSubspace (E := E) (n := n) := by
    intro z hz
    rw [← mem_diagSubspace_mulVec_iff_of_stabilizes hp₁, Matrix.mulVec_mulVec, hprod]
    exact hp₂ z hz
  have hh_mat : (h₁ : Matrix n n E) * (↑h₂⁻¹ : Matrix n n E) = 1 :=
    (diagBlockMatrix_stabilizes_diagSubspace_iff _ _).mp hstab
  apply Units.ext
  calc
    (h₁ : Matrix n n E) = ((h₁ : Matrix n n E) * (↑h₂⁻¹ : Matrix n n E)) * (h₂ : Matrix n n E) := by
      rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    _ = (h₂ : Matrix n n E) := by rw [hh_mat, Matrix.one_mul]

/-- **Graph Characterization of Factor-Transverse Maximal Isotropic Subspaces**: every totally
isotropic subspace $L \le E^{n \oplus n}$ isomorphic to $E^n$ with $L \cap (\{0\} \oplus E^n) =
\{0\}$ equals $\Gamma(T)$ for a unique $T \in \mathrm{Mat}_{n \times n}(E)$, and $T$ is unitary and
nonsingular with $L \cap (E^n \oplus \{0\}) = \{0\}$. -/
theorem isotropic_graph_characterization {n : Type*} [Fintype n] [DecidableEq n] (σ : E →+* E)
    {J : Matrix n n E} (hdetJ : IsUnit J.det) {L : Submodule E (n ⊕ n → E)}
    (e : (n → E) ≃ₗ[E] L)
    (hiso : ∀ x ∈ L, ∀ y ∈ L, sesqPairing σ (doubledGram J) x y = 0)
    (htrans₂ : ∀ z ∈ L, z ∘ Sum.inl = 0 → z = 0) :
    ∃! T : Matrix n n E, L = graphSubspace T ∧ IsUnitaryMatrix σ J T ∧ IsUnit T.det ∧
      ∀ z ∈ L, z ∘ Sum.inr = 0 → z = 0 := by
  let proj₁ : (n ⊕ n → E) →ₗ[E] (n → E) :=
    { toFun := fun z ↦ z ∘ Sum.inl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let proj₂ : (n ⊕ n → E) →ₗ[E] (n → E) :=
    { toFun := fun z ↦ z ∘ Sum.inr
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let p₁ : (n → E) →ₗ[E] (n → E) := proj₁.comp (L.subtype.comp e.toLinearMap)
  have hp₁_inj : Function.Injective p₁ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hex0 : (e x).1 = (e 0).1 := by
      rw [map_zero]
      exact htrans₂ (e x).1 (e x).2 hx
    exact e.injective (Subtype.ext hex0)
  let p₁Equiv : (n → E) ≃ₗ[E] (n → E) :=
    LinearEquiv.ofBijective p₁ ⟨hp₁_inj, LinearMap.injective_iff_surjective.mp hp₁_inj⟩
  let τ : (n → E) →ₗ[E] (n → E) := (proj₂.comp (L.subtype.comp e.toLinearMap)).comp
    p₁Equiv.symm.toLinearMap
  let T : Matrix n n E := LinearMap.toMatrix' τ
  have hT_mulVec : ∀ u : n → E, T.mulVec u = τ u := fun u ↦ LinearMap.toMatrix'_mulVec τ u
  have hmem_graph : ∀ u : n → E, Sum.elim u (T.mulVec u) ∈ L := fun u ↦ by
    let x := p₁Equiv.symm u
    have hx1 : (e x).1 ∘ Sum.inl = u := p₁Equiv.apply_symm_apply u
    have hx2 : (e x).1 ∘ Sum.inr = T.mulVec u := (hT_mulVec u).symm
    have hsum : Sum.elim u (T.mulVec u) = (e x).1 := by
      ext k
      cases k with
      | inl i => exact (congrFun hx1 i).symm
      | inr i => exact (congrFun hx2 i).symm
    rw [hsum]
    exact (e x).2
  have hL_eq : L = graphSubspace T := by
    ext z
    rw [mem_graphSubspace_iff]
    constructor
    · intro hz
      let y : L := ⟨z, hz⟩
      let x : n → E := e.symm y
      have hy : (e x).1 = z := congrArg Subtype.val (e.apply_symm_apply y)
      have hx_symm : p₁Equiv.symm (z ∘ Sum.inl) = x := by
        apply p₁Equiv.injective
        rw [p₁Equiv.apply_symm_apply]
        have hp1x : p₁Equiv x = (e x).1 ∘ Sum.inl := rfl
        rw [hp1x, hy]
      rw [hT_mulVec]
      change z ∘ Sum.inr = (e (p₁Equiv.symm (z ∘ Sum.inl))).1 ∘ Sum.inr
      rw [hx_symm, hy]
    · intro hz
      have hsum : z = Sum.elim (z ∘ Sum.inl) (T.mulVec (z ∘ Sum.inl)) := by
        ext k
        cases k with
        | inl _ => rfl
        | inr i => exact congrFun hz i
      rw [hsum]
      exact hmem_graph (z ∘ Sum.inl)
  have hT_unit : IsUnitaryMatrix σ J T := by
    rw [isUnitaryMatrix_iff_preserves_sesqPairing]
    intro u v
    have h0 := hiso _ (hmem_graph u) _ (hmem_graph v)
    rw [sesqPairing_doubledGram_sumElim, doubledPairing_apply, sub_eq_zero] at h0
    exact h0.symm
  have hT_det : IsUnit T.det := hT_unit.isUnit_det hdetJ
  have htrans₁ : ∀ z ∈ L, z ∘ Sum.inr = 0 → z = 0 := fun z hz hinr ↦ by
    have hgr := (mem_graphSubspace_iff T).mp (hL_eq ▸ hz)
    rw [hinr] at hgr
    have hinl : z ∘ Sum.inl = 0 := by
      calc
        z ∘ Sum.inl = (T⁻¹ * T).mulVec (z ∘ Sum.inl) := by
          rw [Matrix.nonsing_inv_mul T hT_det, Matrix.one_mulVec]
        _ = T⁻¹.mulVec (T.mulVec (z ∘ Sum.inl)) := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [← hgr, Matrix.mulVec_zero]
    ext k
    cases k with
    | inl i => exact congrFun hinl i
    | inr i => exact congrFun hinr i
  refine ⟨T, ⟨hL_eq, hT_unit, hT_det, htrans₁⟩, ?_⟩
  rintro T' ⟨hL_eq', _, _, _⟩
  have hgraphs : graphSubspace T' = graphSubspace T := hL_eq'.symm.trans hL_eq
  ext i j
  have hmem_single : Sum.elim (Pi.single j (1 : E)) (T'.mulVec (Pi.single j 1)) ∈
      graphSubspace T := by
    rw [← hgraphs, mem_graphSubspace_iff]
    simp
  have heq_vec := congrFun ((mem_graphSubspace_iff T).mp hmem_single) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using heq_vec

/-- **Anisotropic First-Factor Radical Vanishing**: if $(E^n, J)$ is anisotropic and $L$ is totally
isotropic for $J^\square$, then $L \cap (E^n \oplus \{0\}) = \{0\}$. -/
theorem anisotropic_inter_firstFactor_eq_bot {n : Type*} [Fintype n] {σ : E →+* E}
    {J : Matrix n n E} (hani : IsAnisotropicForm σ J) {L : Submodule E (n ⊕ n → E)}
    (hiso : ∀ x ∈ L, ∀ y ∈ L, sesqPairing σ (doubledGram J) x y = 0)
    {z : n ⊕ n → E} (hz : z ∈ L) (hinr : z ∘ Sum.inr = 0) :
    z = 0 := by
  have hsum : z = Sum.elim (z ∘ Sum.inl) (0 : n → E) := by
    ext k
    cases k with
    | inl _ => rfl
    | inr i => exact congrFun hinr i
  have h0 := hiso z hz z hz
  rw [hsum, sesqPairing_doubledGram_sumElim, doubledPairing_apply, sesqPairing_zero_left,
    sub_zero] at h0
  by_contra hzne
  refine hani (z ∘ Sum.inl) (fun hinl ↦ hzne ?_) h0
  rw [hsum, hinl]
  ext k
  cases k with
  | inl _ => rfl
  | inr _ => rfl

/-- **Anisotropic Second-Factor Radical Vanishing**: if $(E^n, J)$ is anisotropic and $L$ is
totally isotropic for $J^\square$, then $L \cap (\{0\} \oplus E^n) = \{0\}$. -/
theorem anisotropic_inter_secondFactor_eq_bot {n : Type*} [Fintype n] {σ : E →+* E}
    {J : Matrix n n E} (hani : IsAnisotropicForm σ J) {L : Submodule E (n ⊕ n → E)}
    (hiso : ∀ x ∈ L, ∀ y ∈ L, sesqPairing σ (doubledGram J) x y = 0)
    {z : n ⊕ n → E} (hz : z ∈ L) (hinl : z ∘ Sum.inl = 0) :
    z = 0 := by
  have hsum : z = Sum.elim (0 : n → E) (z ∘ Sum.inr) := by
    ext k
    cases k with
    | inl i => exact congrFun hinl i
    | inr _ => rfl
  have h0 := hiso z hz z hz
  rw [hsum, sesqPairing_doubledGram_sumElim, doubledPairing_apply, sesqPairing_zero_left, zero_sub,
    neg_eq_zero] at h0
  by_contra hzne
  refine hani (z ∘ Sum.inr) (fun hinr ↦ hzne ?_) h0
  rw [hsum, hinr]
  ext k
  cases k with
  | inl _ => rfl
  | inr _ => rfl

/-- Every anisotropic form over a field is nonsingular ($\det J \in E^\times$). -/
private lemma isUnit_det_of_isAnisotropicForm {n : Type*} [Fintype n] [DecidableEq n]
    {σ : E →+* E} {J : Matrix n n E} (hani : IsAnisotropicForm σ J) :
    IsUnit J.det := by
  refine (sesqPairing_nondegenerate_iff_isUnit_det σ J).mp fun v hv ↦ ?_
  by_contra hvne
  exact hani v hvne (hv v)

/-- **Anisotropic Maximal Isotropic Graph Theorem**: when $(E^n, J)$ is anisotropic, *every*
totally isotropic subspace $L \le E^{n \oplus n}$ isomorphic to $E^n$ is the graph $\Gamma(T)$ of a
unique unitary matrix $T \in \mathrm{U}_\sigma(J)$. -/
theorem anisotropic_maximal_isotropic_eq_graph {n : Type*} [Fintype n] [DecidableEq n]
    (σ : E ≃+* E) {J : Matrix n n E} (hani : IsAnisotropicForm (σ : E →+* E) J)
    {L : Submodule E (n ⊕ n → E)} (e : (n → E) ≃ₗ[E] L)
    (hiso : ∀ x ∈ L, ∀ y ∈ L, sesqPairing (σ : E →+* E) (doubledGram J) x y = 0) :
    ∃! t : unitarySubgroup σ J, L = graphSubspace (t.1 : Matrix n n E) := by
  have hdetJ : IsUnit J.det := isUnit_det_of_isAnisotropicForm hani
  have htrans₂ : ∀ z ∈ L, z ∘ Sum.inl = 0 → z = 0 :=
    fun _ hz hinl ↦ anisotropic_inter_secondFactor_eq_bot hani hiso hz hinl
  obtain ⟨T, ⟨hL, hT_unit, hT_det, _⟩, hT_uniq⟩ :=
    isotropic_graph_characterization (σ : E →+* E) hdetJ e hiso htrans₂
  let t₀ : unitarySubgroup σ J := ⟨Matrix.GeneralLinearGroup.mk'' T hT_det, hT_unit⟩
  refine ⟨t₀, hL, fun t' ht' ↦ Subtype.ext (Units.ext ?_)⟩
  have ht'_trans₁ : ∀ z ∈ L, z ∘ Sum.inr = 0 → z = 0 :=
    fun _ hz hinr ↦ anisotropic_inter_firstFactor_eq_bot hani hiso hz hinr
  exact hT_uniq (t'.1 : Matrix n n E) ⟨ht', t'.2, t'.1.det.isUnit, ht'_trans₁⟩

/-- **Anisotropic Single Double Coset Theorem** (Rallis 1984 and Piatetski-Shapiro--Rallis 1987):
when $(E^n, J)$ is anisotropic, every element $g \in \mathrm{U}_\sigma(J^\square)$ factors uniquely
as $g = p \cdot \iota_J(1, h)$ with $p \in \mathrm{U}_\sigma(J^\square)$ stabilizing $W^\Delta$ and
$h \in \mathrm{U}_\sigma(J)$. -/
theorem anisotropic_single_double_coset {n : Type*} [Fintype n] [DecidableEq n] (σ : E ≃+* E)
    {J : Matrix n n E} (hani : IsAnisotropicForm (σ : E →+* E) J)
    (g : unitarySubgroup σ (doubledGram J)) :
    ∃! h : unitarySubgroup σ J, ∃ p : unitarySubgroup σ (doubledGram J),
      (∀ z ∈ diagSubspace (E := E) (n := n),
        (p.1 : Matrix (n ⊕ n) (n ⊕ n) E).mulVec z ∈ diagSubspace (E := E) (n := n)) ∧
      g = p * diagUnitaryHom σ J (1, h) := by
  let ginv_mat : Matrix (n ⊕ n) (n ⊕ n) E := ((g⁻¹).1 : Matrix (n ⊕ n) (n ⊕ n) E)
  let g_mat : Matrix (n ⊕ n) (n ⊕ n) E := (g.1 : Matrix (n ⊕ n) (n ⊕ n) E)
  let L : Submodule E (n ⊕ n → E) :=
    Submodule.map (Matrix.mulVecLin ginv_mat) (diagSubspace (E := E) (n := n))
  have hd_mem : ∀ w : n → E, diagEmbed w ∈ diagSubspace (E := E) (n := n) := fun w ↦ by
    rw [mem_diagSubspace_iff, diagEmbed_apply]
    simp
  let toL : (n → E) →ₗ[E] L :=
    { toFun := fun w ↦ ⟨ginv_mat.mulVec (diagEmbed w), ⟨diagEmbed w, hd_mem w, rfl⟩⟩
      map_add' := fun u v ↦ by
        apply Subtype.ext
        change ginv_mat.mulVec (diagEmbed (u + v)) =
          ginv_mat.mulVec (diagEmbed u) + ginv_mat.mulVec (diagEmbed v)
        rw [map_add, Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        apply Subtype.ext
        change ginv_mat.mulVec (diagEmbed (c • u)) = c • ginv_mat.mulVec (diagEmbed u)
        rw [map_smul, Matrix.mulVec_smul] }
  have htoL_bij : Function.Bijective toL := by
    refine ⟨fun u v huv ↦ ?_, ?_⟩
    · have hval : ginv_mat.mulVec (diagEmbed u) = ginv_mat.mulVec (diagEmbed v) :=
        congrArg Subtype.val huv
      have hmul : g_mat * ginv_mat = 1 := Units.mul_inv g.1
      have hd : diagEmbed u = diagEmbed v := by
        calc
          diagEmbed u = (g_mat * ginv_mat).mulVec (diagEmbed u) := by rw [hmul, Matrix.one_mulVec]
          _ = g_mat.mulVec (ginv_mat.mulVec (diagEmbed u)) := by rw [← Matrix.mulVec_mulVec]
          _ = g_mat.mulVec (ginv_mat.mulVec (diagEmbed v)) := by rw [hval]
          _ = diagEmbed v := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
      ext i
      have hi := congrFun hd (Sum.inl i)
      rw [diagEmbed_apply, diagEmbed_apply] at hi
      exact hi
    · rintro ⟨_, y, hy, rfl⟩
      refine ⟨y ∘ Sum.inl, Subtype.ext ?_⟩
      change ginv_mat.mulVec (diagEmbed (y ∘ Sum.inl)) = ginv_mat.mulVec y
      congr 1
      have hy_eq := mem_diagSubspace_iff.mp hy
      ext k
      cases k with
      | inl _ => rfl
      | inr i => exact congrFun hy_eq i
  let eL : (n → E) ≃ₗ[E] L := LinearEquiv.ofBijective toL htoL_bij
  have hisoL : ∀ x ∈ L, ∀ y ∈ L, sesqPairing (σ : E →+* E) (doubledGram J) x y = 0 := by
    rintro _ ⟨x₀, hx₀, rfl⟩ _ ⟨y₀, hy₀, rfl⟩
    have hpres := (isUnitaryMatrix_iff_preserves_sesqPairing (σ : E →+* E) (doubledGram J)
      ginv_mat).mp (mem_unitarySubgroup_iff σ (doubledGram J) (g⁻¹).1 |>.mp (g⁻¹).2) x₀ y₀
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hpres]
    exact diagSubspace_isotropic (σ : E →+* E) J hx₀ hy₀
  obtain ⟨t, ht_eq, ht_uniq⟩ := anisotropic_maximal_isotropic_eq_graph σ hani eL hisoL
  let h : unitarySubgroup σ J := t⁻¹
  let p : unitarySubgroup σ (doubledGram J) := g * diagUnitaryHom σ J (1, t)
  have hp_stab : ∀ z ∈ diagSubspace (E := E) (n := n),
      (p.1 : Matrix (n ⊕ n) (n ⊕ n) E).mulVec z ∈ diagSubspace (E := E) (n := n) := by
    intro z hz
    have hmem_gt : (diagBlockMatrix 1 (t.1 : Matrix n n E)).mulVec z ∈ L := by
      rw [ht_eq]
      exact ⟨z, hz, rfl⟩
    rcases hmem_gt with ⟨w, hw, hw_eq⟩
    have hp_coe : (p.1 : Matrix (n ⊕ n) (n ⊕ n) E) =
        g_mat * diagBlockMatrix 1 (t.1 : Matrix n n E) := rfl
    have hmul : g_mat * ginv_mat = 1 := Units.mul_inv g.1
    rw [hp_coe, ← Matrix.mulVec_mulVec, ← hw_eq, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      hmul, Matrix.one_mulVec]
    exact hw
  have hg_fac : g = p * diagUnitaryHom σ J (1, h) := by
    dsimp only [p, h]
    rw [mul_assoc, ← map_mul, Prod.mk_mul_mk, mul_one, mul_inv_cancel, Prod.mk_one_one, map_one,
      mul_one]
  refine ⟨h, ⟨p, hp_stab, hg_fac⟩, ?_⟩
  rintro h' ⟨p', hp'_stab, hg'_fac⟩
  set h'invMat : Matrix n n E := ((h'⁻¹).1 : Matrix n n E)
  set p'invMat : Matrix (n ⊕ n) (n ⊕ n) E := ((p'⁻¹).1 : Matrix (n ⊕ n) (n ⊕ n) E)
  set p'Mat : Matrix (n ⊕ n) (n ⊕ n) E := (p'.1 : Matrix (n ⊕ n) (n ⊕ n) E)
  have ht'_graph : L = graphSubspace h'invMat := by
    have hginv_eq : ginv_mat = diagBlockMatrix 1 h'invMat * p'invMat := by
      have hinv_grp : g⁻¹ = diagUnitaryHom σ J (1, h'⁻¹) * p'⁻¹ := by
        have h1 := congrArg Inv.inv hg'_fac
        rw [_root_.mul_inv_rev, ← map_inv] at h1
        simpa using h1
      exact congrArg (fun x : unitarySubgroup σ (doubledGram J) ↦
        (x.1 : Matrix (n ⊕ n) (n ⊕ n) E)) hinv_grp
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [Matrix.mulVecLin_apply, hginv_eq, ← Matrix.mulVec_mulVec]
      have hp'inv_w : p'invMat.mulVec w ∈ diagSubspace (E := E) (n := n) := by
        rw [← mem_diagSubspace_mulVec_iff_of_stabilizes hp'_stab, Matrix.mulVec_mulVec]
        have hmul : p'Mat * p'invMat = 1 := Units.mul_inv p'.1
        rw [hmul, Matrix.one_mulVec]
        exact hw
      exact ⟨_, hp'inv_w, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨p'Mat.mulVec w, hp'_stab w hw, ?_⟩
      have hmul : p'invMat * p'Mat = 1 := Units.inv_mul p'.1
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, hginv_eq, Matrix.mulVec_mulVec,
        Matrix.mul_assoc, hmul, Matrix.mul_one]
  have hinv_eq : h'⁻¹ = t := ht_uniq h'⁻¹ ht'_graph
  calc
    h' = (h'⁻¹)⁻¹ := (inv_inv h').symm
    _ = t⁻¹ := by rw [hinv_eq]
    _ = h := rfl

end UnitaryShimura.RallisDoubling

/-! ### 3. Concrete Definite Ground Producers and Split Hyperbolic Sharpness -/

namespace UnitaryShimura.RallisDoubling

/-- Rank-$2$ weighted definite Hermitian Gram matrix $J_2 = \mathrm{diag}(1, 2) \in
\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
def weightedRankTwoGram : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, 2]]

private lemma mat2_ext {M N : Matrix (Fin 2) (Fin 2) ℂ} (h00 : M 0 0 = N 0 0)
    (h01 : M 0 1 = N 0 1) (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma mat2_eq_iff (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h00, h01, h10, h11⟩ ↦ mat2_ext h00 h01 h10 h11⟩
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Concrete ground producer 1: `unitRankOneGram` is $1$-Hermitian, nonsingular, and anisotropic. -/
theorem isAnisotropicForm_unitRankOneGram :
    IsEpsHermitian (complexConjEquiv : ℂ →+* ℂ) 1 unitRankOneGram ∧
      IsUnit unitRankOneGram.det ∧
      IsAnisotropicForm (complexConjEquiv : ℂ →+* ℂ) unitRankOneGram := by
  refine ⟨isEpsHermitian_unitRankOneGram.1, isEpsHermitian_unitRankOneGram.2, ?_⟩
  intro w hw hpair
  have h1 : sesqPairing (complexConjEquiv : ℂ →+* ℂ) unitRankOneGram w w =
      (starRingEnd ℂ) (w 0) * w 0 := by
    simp [unitRankOneGram_def, sesqPairing_def, dotProduct]
  rw [h1] at hpair
  have hw0 : w 0 = 0 := by
    rcases mul_eq_zero.mp hpair with h0 | h0
    · exact (starRingEnd ℂ).injective (by rw [h0, map_zero])
    · exact h0
  apply hw
  ext i
  fin_cases i
  exact hw0

/-- Concrete ground producer 2: `weightedRankTwoGram` is $1$-Hermitian, nonsingular, and
anisotropic. -/
theorem isAnisotropicForm_weightedRankTwoGram :
    IsEpsHermitian (complexConjEquiv : ℂ →+* ℂ) 1 weightedRankTwoGram ∧
      IsUnit weightedRankTwoGram.det ∧
      IsAnisotropicForm (complexConjEquiv : ℂ →+* ℂ) weightedRankTwoGram := by
  have hc2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  refine ⟨?_, ?_, ?_⟩
  · rw [isEpsHermitian_iff, one_smul, mat2_eq_iff]
    simp [weightedRankTwoGram, hc2]
  · have hdet : weightedRankTwoGram.det = 2 := by simp [weightedRankTwoGram, Matrix.det_fin_two]
    rw [hdet]
    exact Ne.isUnit (by norm_num)
  · intro w hw hpair
    have hre : (sesqPairing (complexConjEquiv : ℂ →+* ℂ) weightedRankTwoGram w w).re =
        Complex.normSq (w 0) + 2 * Complex.normSq (w 1) := by
      simp only [sesqPairing_def, weightedRankTwoGram, dotProduct, Matrix.mulVec,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add,
        RingEquiv.coe_toRingHom, complexConjEquiv_apply]
      have h0 : (starRingEnd ℂ) (w 0) * w 0 = (Complex.normSq (w 0) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      have h1 : (starRingEnd ℂ) (w 1) * (2 * w 1) = (2 * Complex.normSq (w 1) : ℂ) := by
        calc
          (starRingEnd ℂ) (w 1) * (2 * w 1) = 2 * (w 1 * (starRingEnd ℂ) (w 1)) := by ring
          _ = (2 * Complex.normSq (w 1) : ℂ) := by rw [Complex.mul_conj]
      rw [h0, h1]
      simp [Complex.add_re, Complex.ofReal_re]
    rw [hpair, Complex.zero_re] at hre
    have hn0 : Complex.normSq (w 0) = 0 := by
      nlinarith [Complex.normSq_nonneg (w 0), Complex.normSq_nonneg (w 1)]
    have hn1 : Complex.normSq (w 1) = 0 := by
      nlinarith [Complex.normSq_nonneg (w 0), Complex.normSq_nonneg (w 1)]
    apply hw
    ext i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp hn0
    · exact Complex.normSq_eq_zero.mp hn1

/-- Rank-$2$ isotropic split hyperbolic Gram matrix $H_2 = \begin{psmallmatrix} 0 & 1 \\ 1 & 0
\end{psmallmatrix} \in \mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
def hyperbolicRankTwoGram : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

/-- Explicit $4 \times 4$ boundary unitary matrix $g_{\mathrm{bdry}} \in
\mathrm{U}(\mathrm{doubledGram}\,H_2)$ sending $W^\Delta$ to the boundary subspace spanned by
$e_0$ and $f_0$. -/
noncomputable def hyperbolicBoundaryMatrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks
    (Matrix.of ![![(2 : ℂ)⁻¹, 0], ![0, 1]])
    (Matrix.of ![![(2 : ℂ)⁻¹, 0], ![0, -1]])
    (Matrix.of ![![0, (2 : ℂ)⁻¹], ![-1, 0]])
    (Matrix.of ![![0, (2 : ℂ)⁻¹], ![1, 0]])

/-- `hyperbolicBoundaryMatrix` belongs to the doubling unitary group of `hyperbolicRankTwoGram`. -/
theorem isUnitaryMatrix_hyperbolicBoundaryMatrix :
    IsUnitaryMatrix (complexConjEquiv : ℂ →+* ℂ) (doubledGram hyperbolicRankTwoGram)
      hyperbolicBoundaryMatrix := by
  have hc2 : (starRingEnd ℂ) 2 = 2 := map_ofNat (starRingEnd ℂ) 2
  have h2pos : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  have h2neg : -(2 : ℂ)⁻¹ + -(2 : ℂ)⁻¹ = -1 := by norm_num
  rw [isUnitaryMatrix_iff, hyperbolicBoundaryMatrix, doubledGram_def, sigmaConjTranspose_fromBlocks,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj, mat2_eq_iff,
    mat2_eq_iff, mat2_eq_iff, mat2_eq_iff]
  simp [hyperbolicRankTwoGram, Matrix.mul_apply, Fin.sum_univ_two, hc2, h2pos, h2neg]

/-- **Sharpness of the Anisotropy Hypothesis**: for the isotropic split hyperbolic form $H_2$, the
unitary element `hyperbolicBoundaryMatrix` cannot be written as $\iota_{\mathrm{mat}}(g_1, g_2)\,p$
for any $g_1, g_2 \in \mathrm{GL}_2(\mathbb{C})$ and any $p$ stabilizing $W^\Delta$, demonstrating
the existence of multiple double cosets when anisotropy is dropped. -/
theorem hyperbolicBoundaryMatrix_not_in_openDoublingOrbit :
    ¬ ∃ (g₁ g₂ : Matrix.GeneralLinearGroup (Fin 2) ℂ)
        (p : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ),
        (∀ z ∈ diagSubspace (E := ℂ) (n := Fin 2),
          p.mulVec z ∈ diagSubspace (E := ℂ) (n := Fin 2)) ∧
        hyperbolicBoundaryMatrix =
          diagBlockMatrix (g₁ : Matrix (Fin 2) (Fin 2) ℂ) (g₂ : Matrix (Fin 2) (Fin 2) ℂ) * p := by
  rintro ⟨g₁, g₂, p, hp, hfac⟩
  let e₀ : Fin 2 → ℂ := ![1, 0]
  have hd₀ : diagEmbed e₀ ∈ diagSubspace (E := ℂ) (n := Fin 2) := by
    rw [mem_diagSubspace_iff, diagEmbed_apply]
    simp
  have hp₀ := mem_diagSubspace_iff.mp (hp (diagEmbed e₀) hd₀)
  let w : Fin 2 → ℂ := (p.mulVec (diagEmbed e₀)) ∘ Sum.inl
  have hw : p.mulVec (diagEmbed e₀) = Sum.elim w w := by
    ext k
    cases k with
    | inl _ => rfl
    | inr i => exact (congrFun hp₀ i).symm
  have hact : hyperbolicBoundaryMatrix.mulVec (diagEmbed e₀) =
      Sum.elim ((g₁ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w)
        ((g₂ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) := by
    have h1 := congrArg (fun M ↦ M.mulVec (diagEmbed e₀)) hfac
    rw [← Matrix.mulVec_mulVec, hw, diagBlockMatrix_def, Matrix.fromBlocks_mulVec] at h1
    simpa using h1
  have hbdry_inl : (hyperbolicBoundaryMatrix.mulVec (diagEmbed e₀)) (Sum.inl 0) = 1 := by
    rw [diagEmbed_apply, hyperbolicBoundaryMatrix, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, Pi.add_apply, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, e₀, mul_one, mul_zero, add_zero]
    norm_num
  have hbdry_inr : (hyperbolicBoundaryMatrix.mulVec (diagEmbed e₀)) ∘ Sum.inr = 0 := by
    ext i
    rw [Function.comp_apply, diagEmbed_apply, hyperbolicBoundaryMatrix, Matrix.fromBlocks_mulVec]
    fin_cases i
    · simp [e₀]
    · simp [e₀]
  have hg₂w : (g₂ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w = 0 := by
    have hcomp := congrArg (· ∘ Sum.inr) hact
    rw [hbdry_inr, Sum.elim_comp_inr] at hcomp
    exact hcomp.symm
  have hw0 : w = 0 := by
    have hmul : (↑g₂⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * (g₂ : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
      Units.inv_mul g₂
    calc
      w = ((↑g₂⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) * (g₂ : Matrix (Fin 2) (Fin 2) ℂ)).mulVec w := by
        rw [hmul, Matrix.one_mulVec]
      _ = (↑g₂⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).mulVec ((g₂ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) := by
        rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hg₂w, Matrix.mulVec_zero]
  have hg₁w : ((g₁ : Matrix (Fin 2) (Fin 2) ℂ).mulVec w) 0 = 1 := by
    have hinl := congrFun hact (Sum.inl 0)
    rw [hbdry_inl, Sum.elim_inl] at hinl
    exact hinl.symm
  rw [hw0, Matrix.mulVec_zero, Pi.zero_apply] at hg₁w
  exact zero_ne_one hg₁w

end UnitaryShimura.RallisDoubling
